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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1402_5827.Defs
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Example 1: Skate (Knife Edge) on an Inclined Plane

Formalization of the skate (knife edge) on an inclined plane comparing modified vakonomic
mechanics (MVM) and the vakonomic model, proved under standard Lean axioms.

## Source correspondence (`arXiv:1402.5827v1`, Section 6, Example 1, lines 2103--2384)

- Setup & `\eqref{skate}`: `skateFullLagrangian`, `skateLagrangian`, `skateConstraint`,
  `skateAuxL2`, `skateAuxL3`, `skateExtendedLagrangian_equiv_vakonomic`.
- MVM study (`W₁`, `Ω₁`, `A = W₁⁻¹ Ω₁`, Eqs. (51), (52), (54), (33)):
  `velocityJacobian_skateConstraintFam`, `det_skateW1`,
  `eulerLagrangeMatrix_skateConstraintFam`, `skateW1_inv_mul_skateOmega1`, `skateMVM_iff_vvvv`,
  `skateTranspositionalRel_iff`, `skate_deriv_lambda_of_constraint`, `skateMVM_reduced_system`,
  `skate_constraint_preserved_of_reduced`, `skate_MVM_iff_lagrangeMultipliers`.
- MVM solutions (Cases `(i)`--`(iii)`): `skate_caseI_rotated_solution`, `skateCaseISol_solves_MVM`,
  `skateCaseIISol_solves_MVM`, `skateCaseIIICircleSol_solves_MVM`,
  `skateCaseIIILineSol_solves_MVM`.
- Vakonomic study (Eqs. (3), (56)--(58)):
  `skateVakonomicEL_iff`, `skateVakonomic_first_integrals`, `skateVakonomicCurve`,
  `exists_skateVakonomic_solution`, `skateVakonomic_zeroPhase_spec`,
  `skateVakonomic_nonuniqueness`, `skateVakonomic_nonuniqueness_witness`.

## Formalization notes (`arXiv:1402.5827v1`, Example 1)

- Entry `(2, 3)` of `Ω₁` (line 2183) prints `-L₁` instead of `E_φ L₂ = +L₁`; with `+L₁`,
  `W₁⁻¹ Ω₁ = A` holds unconditionally without restricting to `L₁ = 0`.
- Eq. (52) (lines 2209--2216) flips rows 1--2 relative to Eq. (13) and prints `(Aᵀ δx)₃` in
  row 3; Eqs. (54) (line 2252) and (55) (line 2286) print `x''` for `y''`.
- Case `(i)` (line 2262) prints `X = cos φ₀ x - sin φ₀ y` instead of `X = sin φ₀ x - cos φ₀ y`.
- Case `(ii)` (lines 2291--2292) omits `sin α` in the linear term of `y` and omits
  `+ g sin α / (4 ω²)` in `x` needed for `x(0) = 0`.
- Case `(iii)` (lines 2302--2307) omits `1 / ω` in `x, y`, prints `+ ẏ₀ cos φ` instead of
  `- (ẋ₀ / ω) cos φ` in `y`, and states `(ẋ₀² + ẏ₀²) / ω²` (squared radius) as the radius.
- The Eq. (33) comparison (lines 2315--2319) prints `-φ̇ ẋ` in the second equation and
  `μ = λ̇`, whereas true Eq. (33) holds with `μ = λ̇ - φ̇ L₂`.
- Vakonomic Eq. (56) (line 2341) drops the minus sign from
  `φ'' = -λ (ẋ cos φ + ẏ sin φ)`, and Eqs. (57)--(58) (lines 2351--2372) omit the
  phase shift `θ₀` and print mismatched integrands for `x` and `y`.
-/

public section

open Filter Function Matrix MeasureTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_1402_5827

/-! ### 1. Skate Configuration Vectors, Lagrangians, and Partial Derivatives -/

/-- Configuration or velocity vector `(x, y, φ)` in `EuclideanSpace ℝ (Fin 3)`. -/
def skateVec (x y φ : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, φ]

/-- Definitional formula for `skateVec`. -/
theorem skateVec_def (x y φ : ℝ) : skateVec x y φ = WithLp.toLp 2 ![x, y, φ] := by rfl

/-- First coordinate of `skateVec`. -/
@[simp, grind =] theorem skateVec_zero (x y φ : ℝ) : skateVec x y φ 0 = x := by rfl

/-- Second coordinate of `skateVec`. -/
@[simp, grind =] theorem skateVec_one (x y φ : ℝ) : skateVec x y φ 1 = y := by rfl

/-- Third coordinate of `skateVec`. -/
@[simp, grind =] theorem skateVec_two (x y φ : ℝ) : skateVec x y φ 2 = φ := by rfl

private theorem skateVec_eq_sum (x y φ : ℝ) :
    skateVec x y φ =
      x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        φ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [skateVec_def]

private theorem hasDerivAt_skateVec {x y φ : ℝ → ℝ} {t x' y' φ' : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ skateVec (x s) (y s) (φ s)) (skateVec x' y' φ') t := by
  simp_rw [skateVec_eq_sum]
  exact ((hx.smul_const _).fun_add (hy.smul_const _)).fun_add (hφ.smul_const _)

private theorem contDiff_skateVec {n : WithTop ℕ∞} {x y φ : ℝ → ℝ}
    (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (fun s ↦ skateVec (x s) (y s) (φ s)) := by
  simp_rw [skateVec_eq_sum]
  exact ((hx.smul contDiff_const).add (hy.smul contDiff_const)).add (hφ.smul contDiff_const)

private theorem hasFDerivAt_proj (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt

private theorem coord_hasDerivAt {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (k : Fin 3) :
    HasDerivAt (fun s ↦ γ s k) (deriv γ t k) t :=
  (hasFDerivAt_proj k (γ t)).comp_hasDerivAt t hγ.hasDerivAt

private theorem deriv_coord_differentiableAt {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (k : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ deriv γ s k) t :=
  ((hasFDerivAt_proj k (deriv γ t)).comp_hasDerivAt t
    ((hγ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).differentiableAt

/-- Unreduced Lagrangian of a skate of mass `m` and moment of inertia `J` on an inclined plane of
angle `α` under gravity `g`. -/
noncomputable def skateFullLagrangian (m J g α : ℝ)
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (m / 2) * (xv.2 0 ^ 2 + xv.2 1 ^ 2) + (J / 2) * xv.2 2 ^ 2 + m * g * xv.1 0 * sin α

/-- Evaluation of `skateFullLagrangian`. -/
@[simp, grind =] theorem skateFullLagrangian_apply (m J g α t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    skateFullLagrangian m J g α t (x, v) =
      (m / 2) * (v 0 ^ 2 + v 1 ^ 2) + (J / 2) * v 2 ^ 2 + m * g * x 0 * sin α := by rfl

/-- Reduced Lagrangian `L₀ = (v₀² + v₁² + v₂²) / 2 + x₀ g sin α` in rescaled units (`m = J = 1`). -/
noncomputable def skateLagrangian (g α : ℝ)
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2 + xv.2 2 ^ 2) + xv.1 0 * g * sin α

/-- Evaluation of `skateLagrangian`. -/
@[simp, grind =] theorem skateLagrangian_apply (g α t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    skateLagrangian g α t (x, v) =
      (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + x 0 * g * sin α := by rfl

/-- Setting `m = 1` and `J = 1` reduces `skateFullLagrangian` to `skateLagrangian`. -/
theorem skateFullLagrangian_one_one (g α t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    skateFullLagrangian 1 1 g α t (x, v) = skateLagrangian g α t (x, v) := by
  rw [skateFullLagrangian_apply, skateLagrangian_apply]; ring

/-- Nonintegrable knife-edge constraint `L₁ = v₀ sin φ - v₁ cos φ`. -/
noncomputable def skateConstraint
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  xv.2 0 * sin (xv.1 2) - xv.2 1 * cos (xv.1 2)

/-- Evaluation of `skateConstraint`. -/
@[simp, grind =] theorem skateConstraint_apply (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    skateConstraint t (x, v) = v 0 * sin (x 2) - v 1 * cos (x 2) := by rfl

/-- First auxiliary velocity function `L₂ = v₀ cos φ + v₁ sin φ` (forward speed along the blade). -/
noncomputable def skateAuxL2
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  xv.2 0 * cos (xv.1 2) + xv.2 1 * sin (xv.1 2)

/-- Evaluation of `skateAuxL2`. -/
@[simp, grind =] theorem skateAuxL2_apply (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    skateAuxL2 t (x, v) = v 0 * cos (x 2) + v 1 * sin (x 2) := by rfl

/-- Second auxiliary velocity function `L₃ = v₂` (angular velocity of the blade). -/
noncomputable def skateAuxL3
    (_t : ℝ) (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ := xv.2 2

/-- Evaluation of `skateAuxL3`. -/
@[simp, grind =] theorem skateAuxL3_apply (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    skateAuxL3 t (x, v) = v 2 := by rfl

/-- Complete family `(L₁, L₂, L₃)` completing the constraint to a regular velocity frame. -/
noncomputable def skateConstraintFam :
    Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
  ![skateConstraint, skateAuxL2, skateAuxL3]

/-- Component `0` of `skateConstraintFam`. -/
@[simp] theorem skateConstraintFam_zero : skateConstraintFam 0 = skateConstraint := by rfl

/-- Component `1` of `skateConstraintFam`. -/
@[simp] theorem skateConstraintFam_one : skateConstraintFam 1 = skateAuxL2 := by rfl

/-- Component `2` of `skateConstraintFam`. -/
@[simp] theorem skateConstraintFam_two : skateConstraintFam 2 = skateAuxL3 := by rfl

/-- Vakonomic Lagrangian `L = L₀ - λ(t) L₁` for the skate. -/
noncomputable def skateVakonomicLagrangian (g α : ℝ) (lam : ℝ → ℝ)
    (t : ℝ) (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  skateLagrangian g α t xv - lam t * skateConstraint t xv

/-- Definitional formula for `skateVakonomicLagrangian`. -/
theorem skateVakonomicLagrangian_def (g α : ℝ) (lam : ℝ → ℝ) :
    skateVakonomicLagrangian g α lam = fun t xv ↦
      skateLagrangian g α t xv - lam t * skateConstraint t xv := by rfl

/-- Evaluation of `skateVakonomicLagrangian`. -/
@[simp, grind =] theorem skateVakonomicLagrangian_apply (g α : ℝ) (lam : ℝ → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    skateVakonomicLagrangian g α lam t (x, v) =
      skateLagrangian g α t (x, v) - lam t * skateConstraint t (x, v) := by rfl

/-- Extended Lagrangian `L₀ - λ(t) L₁ - λ⁰₃ L₃` with auxiliary constant multiplier `λ⁰₃`. -/
noncomputable def skateExtendedLagrangian (g α lam03 : ℝ) (lam : ℝ → ℝ)
    (t : ℝ) (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  extendedLagrangian (by decide : 1 ≤ 3) (skateLagrangian g α) skateConstraintFam
    (fun _ ↦ lam) ![0, 0, lam03] t xv

/-- Explicit expansion of `skateExtendedLagrangian`. -/
theorem skateExtendedLagrangian_apply (g α lam03 : ℝ) (lam : ℝ → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    skateExtendedLagrangian g α lam03 lam t (x, v) =
      skateVakonomicLagrangian g α lam t (x, v) - lam03 * v 2 := by
  have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ 1 ≤ j.1) = ({1, 2} : Finset (Fin 3)) := by decide
  change extendedLagrangian (by decide : 1 ≤ 3) (skateLagrangian g α) skateConstraintFam
    (fun _ ↦ lam) ![0, 0, lam03] t (x, v) = _
  rw [extendedLagrangian_def, hfilt]
  simp [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), skateVakonomicLagrangian_apply]

/-- The extended skate Lagrangian `L₀ - λ L₁ - λ⁰₃ φ'` is gauge-equivalent to `L₀ - λ L₁`. -/
theorem skateExtendedLagrangian_equiv_vakonomic (g α lam03 : ℝ) (lam : ℝ → ℝ) :
    LagrangianEquiv (skateExtendedLagrangian g α lam03 lam) (skateVakonomicLagrangian g α lam) := by
  refine ⟨fun _ x ↦ -lam03 * x 2, contDiff_const.mul
    ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd), fun t x v ↦ ?_⟩
  rw [skateExtendedLagrangian_apply, totalTimeDeriv_def, deriv_const]
  have hpart : ∀ j : Fin 3,
      partialDeriv (fun y : EuclideanSpace ℝ (Fin 3) ↦ -lam03 * y 2) x j =
        if j = 2 then -lam03 else 0 := fun j ↦ by
    rw [partialDeriv_apply, ((hasFDerivAt_proj 2 x).const_mul (-lam03)).fderiv]
    fin_cases j <;> simp
  simp only [hpart, Fin.sum_univ_three]
  norm_num

/-- Position partial derivatives of `skateLagrangian`. -/
theorem posPartial_skateLagrangian (g α t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    posPartial (skateLagrangian g α) t x v k = if k = 0 then g * sin α else 0 := by
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 * g * sin α)
      ((g * sin α) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
    refine (((hasFDerivAt_proj 0 x).mul_const g).mul_const (sin α)).congr_fderiv ?_
    ext u; simp [smul_apply, PiLp.proj_apply]; ring
  have hfd : HasFDerivAt (fun y ↦ skateLagrangian g α t (y, v))
      (0 + (g * sin α) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      x := by
    simp_rw [skateLagrangian_apply]; exact (hasFDerivAt_const _ x).fun_add h2
  rw [posPartial_apply, hfd.fderiv]; fin_cases k <;> simp

/-- Velocity partial derivatives of `skateLagrangian`. -/
theorem velPartial_skateLagrangian (g α t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    velPartial (skateLagrangian g α) t x v k = v k := by
  have hsq : ∀ j : Fin 3, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u j ^ 2)
      ((2 * v j) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v := fun j ↦ by
    refine ((hasFDerivAt_proj j v).pow 2).congr_fderiv ?_
    ext u; simp [smul_apply, PiLp.proj_apply]
  have hfd : HasFDerivAt (fun u ↦ skateLagrangian g α t (x, u))
      ((1 / 2 : ℝ) •
        (((2 * v 0) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          (2 * v 1) • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
         (2 * v 2) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) + 0)
      v := by
    simp_rw [skateLagrangian_apply]
    exact ((((hsq 0).fun_add (hsq 1)).fun_add (hsq 2)).const_mul (1 / 2 : ℝ)).fun_add
      (hasFDerivAt_const _ v)
  rw [velPartial_apply, hfd.fderiv]; fin_cases k <;> simp

/-- Position partial derivatives of `skateConstraint`. -/
theorem posPartial_skateConstraint (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    posPartial skateConstraint t x v k = if k = 2 then skateAuxL2 t (x, v) else 0 := by
  have hfd := (((hasFDerivAt_proj 2 x).sin).const_mul (v 0)).fun_sub
    (((hasFDerivAt_proj 2 x).cos).const_mul (v 1))
  rw [posPartial_apply]
  simp_rw [skateConstraint_apply]
  rw [hfd.fderiv]; fin_cases k <;> simp [skateAuxL2_apply]

/-- Velocity partial derivatives of `skateConstraint`. -/
theorem velPartial_skateConstraint (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    velPartial skateConstraint t x v k = ![sin (x 2), -cos (x 2), 0] k := by
  have hfd := ((hasFDerivAt_proj 0 v).mul_const (sin (x 2))).fun_sub
    ((hasFDerivAt_proj 1 v).mul_const (cos (x 2)))
  rw [velPartial_apply]; simp_rw [skateConstraint_apply]; rw [hfd.fderiv]
  fin_cases k <;> simp

/-- Position partial derivatives of `skateAuxL2`. -/
theorem posPartial_skateAuxL2 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    posPartial skateAuxL2 t x v k = if k = 2 then -skateConstraint t (x, v) else 0 := by
  have hfd := (((hasFDerivAt_proj 2 x).cos).const_mul (v 0)).fun_add
    (((hasFDerivAt_proj 2 x).sin).const_mul (v 1))
  rw [posPartial_apply]; simp_rw [skateAuxL2_apply]; rw [hfd.fderiv]
  fin_cases k <;> simp [skateConstraint_apply]; ring

/-- Velocity partial derivatives of `skateAuxL2`. -/
theorem velPartial_skateAuxL2 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    velPartial skateAuxL2 t x v k = ![cos (x 2), sin (x 2), 0] k := by
  have hfd := ((hasFDerivAt_proj 0 v).mul_const (cos (x 2))).fun_add
    ((hasFDerivAt_proj 1 v).mul_const (sin (x 2)))
  rw [velPartial_apply]; simp_rw [skateAuxL2_apply]; rw [hfd.fderiv]
  fin_cases k <;> simp

/-- Position partial derivatives of `skateAuxL3` vanish identically. -/
theorem posPartial_skateAuxL3 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    posPartial skateAuxL3 t x v k = 0 := by
  rw [posPartial_apply]; simp_rw [skateAuxL3_apply]; simp

/-- Velocity partial derivatives of `skateAuxL3`. -/
theorem velPartial_skateAuxL3 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    velPartial skateAuxL3 t x v k = ![(0 : ℝ), 0, 1] k := by
  rw [velPartial_apply]; simp_rw [skateAuxL3_apply]; rw [(hasFDerivAt_proj 2 v).fderiv]
  fin_cases k <;> simp

/-- Coordinate Euler--Lagrange derivatives of `skateLagrangian`. -/
theorem eulerLagrange_skateLagrangian (g α : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (ν : Fin 3) :
    eulerLagrange (skateLagrangian g α) γ t ν =
      deriv (fun s ↦ deriv γ s ν) t - if ν = 0 then g * sin α else 0 := by
  rw [eulerLagrange_def]; simp only [velPartial_skateLagrangian, posPartial_skateLagrangian]

/-! ### 2. MVM Matrices `W₁`, `Ω₁`, `A = W₁⁻¹ Ω₁`, and Equations of Motion -/

/-- Orthogonal velocity Jacobian matrix `W₁(φ)` of `(L₁, L₂, L₃)`. -/
noncomputable def skateW1 (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![sin φ, -cos φ, 0; cos φ, sin φ, 0; 0, 0, 1]

/-- Definitional formula for `skateW1`. -/
theorem skateW1_def (φ : ℝ) :
    skateW1 φ = !![sin φ, -cos φ, 0; cos φ, sin φ, 0; 0, 0, 1] := by rfl

/-- The velocity Jacobian of `skateConstraintFam` equals `skateW1 (x 2)`. -/
theorem velocityJacobian_skateConstraintFam (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    velocityJacobian skateConstraintFam t x v = skateW1 (x 2) := by
  ext i j
  rw [velocityJacobian_apply, skateW1_def]
  match i with
  | 0 => rw [skateConstraintFam_zero, velPartial_skateConstraint]; fin_cases j <;> simp
  | 1 => rw [skateConstraintFam_one, velPartial_skateAuxL2]; fin_cases j <;> simp
  | 2 => rw [skateConstraintFam_two, velPartial_skateAuxL3]; fin_cases j <;> simp

/-- The velocity Jacobian `skateW1 φ` has unit determinant everywhere. -/
theorem det_skateW1 (φ : ℝ) : (skateW1 φ).det = 1 := by
  simp only [skateW1_def, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.head_fin_const, Matrix.cons_val_fin_one]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- `skateW1 φ` is orthogonal: `W₁ᵀ W₁ = I`. -/
theorem skateW1_transpose_mul (φ : ℝ) : (skateW1 φ)ᵀ * skateW1 φ = 1 := by
  ext i j; rw [skateW1_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.sin_sq_add_cos_sq φ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq φ

/-- The inverse of `skateW1 φ` equals its transpose. -/
theorem skateW1_inv_eq_transpose (φ : ℝ) : (skateW1 φ)⁻¹ = (skateW1 φ)ᵀ :=
  Matrix.inv_eq_left_inv (skateW1_transpose_mul φ)

/-- Exact Euler--Lagrange matrix `Ω₁` of `(L₁, L₂, L₃)` along a curve `γ` at time `t`, with
entry `(1, 2)` equal to `E₂ L₂ = +L₁`. -/
noncomputable def skateOmega1 (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![deriv γ t 2 * cos (γ t 2),  deriv γ t 2 * sin (γ t 2), -skateAuxL2 t (γ t, deriv γ t);
    -deriv γ t 2 * sin (γ t 2),  deriv γ t 2 * cos (γ t 2),  skateConstraint t (γ t, deriv γ t);
     0,                          0,                          0]

/-- Definitional formula for `skateOmega1`. -/
theorem skateOmega1_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    skateOmega1 γ t =
      !![deriv γ t 2 * cos (γ t 2),  deriv γ t 2 * sin (γ t 2), -skateAuxL2 t (γ t, deriv γ t);
        -deriv γ t 2 * sin (γ t 2),  deriv γ t 2 * cos (γ t 2),  skateConstraint t (γ t, deriv γ t);
         0,                          0,                          0] := by rfl

/-- The Euler--Lagrange matrix of `skateConstraintFam` along a differentiable curve `γ` equals
`skateOmega1 γ t`. -/
theorem eulerLagrangeMatrix_skateConstraintFam {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    eulerLagrangeMatrix skateConstraintFam γ t = skateOmega1 γ t := by
  have hφ := coord_hasDerivAt hγ 2
  have hsin : deriv (fun s ↦ sin (γ s 2)) t = deriv γ t 2 * cos (γ t 2) := by
    rw [hφ.sin.deriv]; ring
  have hcos : deriv (fun s ↦ cos (γ s 2)) t = -deriv γ t 2 * sin (γ t 2) := by
    rw [hφ.cos.deriv]; ring
  have hnegcos : deriv (fun s ↦ -cos (γ s 2)) t = deriv γ t 2 * sin (γ t 2) := by
    rw [hφ.cos.fun_neg.deriv]; ring
  ext i j
  rw [eulerLagrangeMatrix_apply, skateOmega1_def]
  match i with
  | 0 =>
    rw [skateConstraintFam_zero, eulerLagrange_def]
    simp only [velPartial_skateConstraint, posPartial_skateConstraint]
    fin_cases j <;> simp [hsin, hnegcos]
  | 1 =>
    rw [skateConstraintFam_one, eulerLagrange_def]
    simp only [velPartial_skateAuxL2, posPartial_skateAuxL2]
    fin_cases j <;> simp [hsin, hcos]
  | 2 =>
    rw [skateConstraintFam_two, eulerLagrange_def]
    simp only [velPartial_skateAuxL3, posPartial_skateAuxL3]
    fin_cases j <;> simp

/-- Transpositional matrix `A = W₁⁻¹ Ω₁` for the skate along a curve `γ`. -/
noncomputable def skateTranspMatrix (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, deriv γ t 2, -deriv γ t 1; -deriv γ t 2, 0, deriv γ t 0; 0, 0, 0]

/-- Definitional formula for `skateTranspMatrix`. -/
theorem skateTranspMatrix_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    skateTranspMatrix γ t =
      !![0, deriv γ t 2, -deriv γ t 1; -deriv γ t 2, 0, deriv γ t 0; 0, 0, 0] := by rfl

/-- Exact matrix equation `W₁ A = Ω₁` holding identically (even without imposing `L₁ = 0`). -/
theorem skateW1_mul_skateTranspMatrix (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    skateW1 (γ t 2) * skateTranspMatrix γ t = skateOmega1 γ t := by
  ext i j; rw [skateW1_def, skateTranspMatrix_def, skateOmega1_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, skateAuxL2_apply, skateConstraint_apply] <;> ring

/-- Exact identity `W₁⁻¹ Ω₁ = A` holding identically everywhere. -/
theorem skateW1_inv_mul_skateOmega1 (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (skateW1 (γ t 2))⁻¹ * skateOmega1 γ t = skateTranspMatrix γ t := by
  rw [← skateW1_mul_skateTranspMatrix γ t, ← Matrix.mul_assoc, skateW1_inv_eq_transpose,
    skateW1_transpose_mul, Matrix.one_mul]

/-- Explicit coordinate evaluation of the modified Euler--Lagrange operator `D_ν L₀`. -/
theorem modifiedEulerLagrange_skateLagrangian (g α : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ν : Fin 3) :
    modifiedEulerLagrange (skateTranspMatrix γ) (skateLagrangian g α) γ t ν =
      ![deriv (fun s ↦ deriv γ s 0) t + deriv γ t 2 * deriv γ t 1 - g * sin α,
        deriv (fun s ↦ deriv γ s 1) t - deriv γ t 2 * deriv γ t 0,
        deriv (fun s ↦ deriv γ s 2) t] ν := by
  rw [modifiedEulerLagrange_def]
  simp only [eulerLagrange_skateLagrangian, velPartial_skateLagrangian, skateTranspMatrix_def,
    Fin.sum_univ_three]
  fin_cases ν <;> simp <;> ring

/-- Equivalence between the MVM equations `D_ν L₀ = λ' ∂L₁/∂v_ν` and the explicit second-order
system with multiplier `λ'`. -/
theorem skateMVM_iff_vvvv (g α : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (lam : ℝ → ℝ) (t : ℝ) :
    (∀ ν : Fin 3,
      modifiedEulerLagrange (skateTranspMatrix γ) (skateLagrangian g α) γ t ν =
        deriv lam t * velPartial skateConstraint t (γ t) (deriv γ t) ν) ↔
      deriv (fun s ↦ deriv γ s 0) t + deriv γ t 2 * deriv γ t 1 =
          g * sin α + deriv lam t * sin (γ t 2) ∧
        deriv (fun s ↦ deriv γ s 1) t - deriv γ t 2 * deriv γ t 0 =
          -(deriv lam t * cos (γ t 2)) ∧
        deriv (fun s ↦ deriv γ s 2) t = 0 := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [modifiedEulerLagrange_skateLagrangian, velPartial_skateConstraint] at h0 h1 h2
    simp at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ ν
    simp only [modifiedEulerLagrange_skateLagrangian, velPartial_skateConstraint]
    fin_cases ν <;> simp <;> linarith

/-- Componentwise form of the linear transpositional relations `δv - d(δx)/dt = A δx`. -/
theorem skateTranspositionalRel_iff (γ δx δv : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    SatisfiesTranspositionalRel (skateTranspMatrix γ) δx δv t ↔
      δv t 0 - deriv δx t 0 = deriv γ t 2 * δx t 1 - deriv γ t 1 * δx t 2 ∧
        δv t 1 - deriv δx t 1 = -(deriv γ t 2 * δx t 0) + deriv γ t 0 * δx t 2 ∧
        δv t 2 - deriv δx t 2 = 0 := by
  rw [satisfiesTranspositionalRel_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [skateTranspMatrix_def, Fin.sum_univ_three] at h0 h1 h2
    simp at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ j
    simp only [skateTranspMatrix_def, Fin.sum_univ_three]
    fin_cases j <;> simp <;> linarith

/-- Explicit form of the Lagrange--Chetaev condition `sin φ δx₀ - cos φ δx₁ = 0`. -/
theorem skateChetaev_iff (t : ℝ) (x v w : EuclideanSpace ℝ (Fin 3)) :
    ChetaevCondition (fun _ : Fin 1 ↦ skateConstraint) t x v w ↔
      sin (x 2) * w 0 - cos (x 2) * w 1 = 0 := by
  simp only [chetaevCondition_iff, Fin.forall_fin_one, Fin.sum_univ_three,
    velPartial_skateConstraint, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_mul, zero_mul, add_zero]
  constructor <;> intro h <;> linarith

/-- On the constraint manifold `L₁ = 0`, the third component of `Aᵀ w` equals
`-L₂ (sin φ w₀ - cos φ w₁)`, hence vanishes for every Chetaev virtual displacement `w`. -/
theorem skateTranspMatrix_transpose_two_eq (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) (hL1 : skateConstraint t (γ t, deriv γ t) = 0) :
    ((skateTranspMatrix γ t)ᵀ *ᵥ w.ofLp) 2 =
      -skateAuxL2 t (γ t, deriv γ t) * (sin (γ t 2) * w 0 - cos (γ t 2) * w 1) := by
  simp only [skateConstraint_apply] at hL1
  simp [Matrix.mulVec, dotProduct, skateTranspMatrix_def, Fin.sum_univ_three, skateAuxL2_apply]
  linear_combination (cos (γ t 2) * w 0 + sin (γ t 2) * w 1) * hL1 +
    (deriv γ t 1 * w 0 - deriv γ t 0 * w 1) * Real.sin_sq_add_cos_sq (γ t 2)

/-- Differentiating `L₁ = 0` along any MVM solution determines `λ'(t) = -g sin α sin φ(t)`. -/
theorem skate_deriv_lambda_of_constraint {g α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {lam : ℝ → ℝ} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL1 : ∀ᶠ s in 𝓝 t, skateConstraint s (γ s, deriv γ s) = 0)
    (hMVM : ∀ ν : Fin 3,
      modifiedEulerLagrange (skateTranspMatrix γ) (skateLagrangian g α) γ t ν =
        deriv lam t * velPartial skateConstraint t (γ t) (deriv γ t) ν) :
    deriv lam t = -(g * sin α * sin (γ t 2)) := by
  have hφ := coord_hasDerivAt (hγ.differentiableAt two_ne_zero) 2
  have hconstr := ((deriv_coord_differentiableAt hγ 0).hasDerivAt.fun_mul hφ.sin).fun_sub
    ((deriv_coord_differentiableAt hγ 1).hasDerivAt.fun_mul hφ.cos)
  have hzero : deriv (fun s ↦ skateConstraint s (γ s, deriv γ s)) t = 0 := by
    have hev : (fun s ↦ skateConstraint s (γ s, deriv γ s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := hL1
    rw [hev.deriv_eq, deriv_const]
  simp_rw [skateConstraint_apply] at hzero
  rw [hconstr.deriv] at hzero
  obtain ⟨hx, hy, _⟩ := (skateMVM_iff_vvvv g α γ lam t).mp hMVM
  linear_combination hzero - sin (γ t 2) * hx + cos (γ t 2) * hy -
    deriv lam t * Real.sin_sq_add_cos_sq (γ t 2)

/-- Substituting `λ' = -g sin α sin φ` into the MVM equations yields the reduced second-order
system for the skate. -/
theorem skateMVM_reduced_system {g α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {lam : ℝ → ℝ} {t : ℝ}
    (hMVM : ∀ ν : Fin 3,
      modifiedEulerLagrange (skateTranspMatrix γ) (skateLagrangian g α) γ t ν =
        deriv lam t * velPartial skateConstraint t (γ t) (deriv γ t) ν)
    (hlam : deriv lam t = -(g * sin α * sin (γ t 2))) :
    deriv (fun s ↦ deriv γ s 0) t + deriv γ t 2 * deriv γ t 1 =
        g * sin α * cos (γ t 2) ^ 2 ∧
      deriv (fun s ↦ deriv γ s 1) t - deriv γ t 2 * deriv γ t 0 =
        g * sin α * sin (γ t 2) * cos (γ t 2) ∧
      deriv (fun s ↦ deriv γ s 2) t = 0 := by
  obtain ⟨hx, hy, hφ⟩ := (skateMVM_iff_vvvv g α γ lam t).mp hMVM
  rw [hlam] at hx hy
  exact ⟨by linear_combination hx - (g * sin α) * Real.sin_sq_add_cos_sq (γ t 2),
    by linear_combination hy, hφ⟩

/-- The nonholonomic constraint `L₁ = 0` is an exact first integral of the reduced skate system. -/
theorem skate_constraint_preserved_of_reduced {g α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 2 γ)
    (hODE : ∀ t,
      deriv (fun s ↦ deriv γ s 0) t + deriv γ t 2 * deriv γ t 1 =
          g * sin α * cos (γ t 2) ^ 2 ∧
        deriv (fun s ↦ deriv γ s 1) t - deriv γ t 2 * deriv γ t 0 =
          g * sin α * sin (γ t 2) * cos (γ t 2))
    (h0 : skateConstraint 0 (γ 0, deriv γ 0) = 0) (t : ℝ) :
    skateConstraint t (γ t, deriv γ t) = 0 := by
  have hf_deriv : ∀ s, HasDerivAt (fun r ↦ skateConstraint r (γ r, deriv γ r)) 0 s := fun s ↦ by
    have hγs := hγ.contDiffAt (x := s)
    have hφ := coord_hasDerivAt (hγs.differentiableAt two_ne_zero) 2
    have hd := ((deriv_coord_differentiableAt hγs 0).hasDerivAt.fun_mul hφ.sin).fun_sub
      ((deriv_coord_differentiableAt hγs 1).hasDerivAt.fun_mul hφ.cos)
    simp_rw [skateConstraint_apply]
    refine hd.congr_deriv ?_
    obtain ⟨hx, hy⟩ := hODE s
    linear_combination sin (γ s 2) * hx - cos (γ s 2) * hy
  exact (is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
    (fun s ↦ (hf_deriv s).deriv) t 0).trans h0

/-- On the constraint manifold `L₁ = 0`, the MVM equations for the skate are equivalent to the
classical d'Alembert--Lagrange equations with multiplier `μ = λ' - φ' L₂`. -/
theorem skate_MVM_iff_lagrangeMultipliers {g α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {lam : ℝ → ℝ} {t : ℝ} (hL1 : skateConstraint t (γ t, deriv γ t) = 0) :
    (∀ ν : Fin 3,
      modifiedEulerLagrange (skateTranspMatrix γ) (skateLagrangian g α) γ t ν =
        deriv lam t * velPartial skateConstraint t (γ t) (deriv γ t) ν) ↔
      (∀ ν : Fin 3,
        eulerLagrange (skateLagrangian g α) γ t ν =
          (deriv lam t - deriv γ t 2 * skateAuxL2 t (γ t, deriv γ t)) *
            velPartial skateConstraint t (γ t) (deriv γ t) ν) := by
  simp only [skateConstraint_apply] at hL1
  have htrig := Real.sin_sq_add_cos_sq (γ t 2)
  constructor <;> intro h ν
  · have hν := h ν
    rw [modifiedEulerLagrange_skateLagrangian, velPartial_skateConstraint] at hν
    rw [eulerLagrange_skateLagrangian, velPartial_skateConstraint]
    match ν with
    | 0 =>
      simp only [skateAuxL2_apply, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte] at hν ⊢
      linear_combination hν + (deriv γ t 2 * cos (γ t 2)) * hL1 +
        (deriv γ t 2 * deriv γ t 1) * htrig
    | 1 =>
      simp only [skateAuxL2_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.reduceEq, ↓reduceIte, sub_zero] at hν ⊢
      linear_combination hν + (deriv γ t 2 * sin (γ t 2)) * hL1 -
        (deriv γ t 2 * deriv γ t 0) * htrig
    | 2 =>
      simpa only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val, mul_zero] using hν
  · have hν := h ν
    rw [eulerLagrange_skateLagrangian, velPartial_skateConstraint] at hν
    rw [modifiedEulerLagrange_skateLagrangian, velPartial_skateConstraint]
    match ν with
    | 0 =>
      simp only [skateAuxL2_apply, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte] at hν ⊢
      linear_combination hν - (deriv γ t 2 * cos (γ t 2)) * hL1 -
        (deriv γ t 2 * deriv γ t 1) * htrig
    | 1 =>
      simp only [skateAuxL2_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.reduceEq, ↓reduceIte, sub_zero] at hν ⊢
      linear_combination hν - (deriv γ t 2 * sin (γ t 2)) * hL1 +
        (deriv γ t 2 * deriv γ t 0) * htrig
    | 2 =>
      simpa only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val, mul_zero] using hν

/-! ### 3. Explicit MVM Solutions: Cases `(i)`, `(ii)`, and `(iii)` -/

/-- Case `(i)` (`ω = 0`): for any `C²` solution of the reduced skate system satisfying `L₁ = 0`
with `φ(0) = φ₀` and `φ'(0) = 0`, the rotated coordinates `X = sin φ₀ x - cos φ₀ y` and
`Y = cos φ₀ x + sin φ₀ y` satisfy `φ(t) = φ₀`, `X(t) = X(0)`, and
`Y(t) = (g sin α cos φ₀ / 2) t² + Y'(0) t + Y(0)`. -/
theorem skate_caseI_rotated_solution {g α φ₀ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 2 γ)
    (hODE : ∀ t,
      deriv (fun s ↦ deriv γ s 0) t + deriv γ t 2 * deriv γ t 1 =
          g * sin α * cos (γ t 2) ^ 2 ∧
        deriv (fun s ↦ deriv γ s 1) t - deriv γ t 2 * deriv γ t 0 =
          g * sin α * sin (γ t 2) * cos (γ t 2) ∧
        deriv (fun s ↦ deriv γ s 2) t = 0)
    (hL1 : ∀ t, skateConstraint t (γ t, deriv γ t) = 0)
    (hφ0 : γ 0 2 = φ₀) (hω0 : deriv γ 0 2 = 0) (t : ℝ) :
    γ t 2 = φ₀ ∧
      sin φ₀ * γ t 0 - cos φ₀ * γ t 1 = sin φ₀ * γ 0 0 - cos φ₀ * γ 0 1 ∧
      cos φ₀ * γ t 0 + sin φ₀ * γ t 1 =
        (g * sin α * cos φ₀) * (t ^ 2 / 2) +
          (cos φ₀ * deriv γ 0 0 + sin φ₀ * deriv γ 0 1) * t +
          (cos φ₀ * γ 0 0 + sin φ₀ * γ 0 1) := by
  have hd : ∀ k : Fin 3, Differentiable ℝ (fun s ↦ deriv γ s k) :=
    fun k s ↦ deriv_coord_differentiableAt (hγ.contDiffAt (x := s)) k
  have hcoord : ∀ k : Fin 3, ∀ s, HasDerivAt (fun r ↦ γ r k) (deriv γ s k) s :=
    fun k s ↦ coord_hasDerivAt ((hγ.contDiffAt (x := s)).differentiableAt two_ne_zero) k
  have hφ'_zero : ∀ s, deriv γ s 2 = 0 := fun s ↦
    (is_const_of_deriv_eq_zero (hd 2) (fun r ↦ (hODE r).2.2) s 0).trans hω0
  have hφ_const : ∀ s, γ s 2 = φ₀ := fun s ↦
    (is_const_of_deriv_eq_zero (fun r ↦ (hcoord 2 r).differentiableAt)
      (fun r ↦ by rw [(hcoord 2 r).deriv, hφ'_zero r]) s 0).trans hφ0
  have hX' : ∀ s, HasDerivAt (fun r ↦ sin φ₀ * γ r 0 - cos φ₀ * γ r 1) 0 s := fun s ↦ by
    refine (((hcoord 0 s).const_mul (sin φ₀)).fun_sub
      ((hcoord 1 s).const_mul (cos φ₀))).congr_deriv ?_
    have hc := hL1 s; simp only [skateConstraint_apply, hφ_const s] at hc; linarith
  let a0 : ℝ := g * sin α * cos φ₀
  have hY'' : ∀ s, HasDerivAt
      (fun r ↦ (cos φ₀ * deriv γ r 0 + sin φ₀ * deriv γ r 1) - a0 * r) 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ a0 * r) a0 s := by
      simpa using (hasDerivAt_id' s).const_mul a0
    refine ((((hd 0 s).hasDerivAt.const_mul (cos φ₀)).fun_add
      ((hd 1 s).hasDerivAt.const_mul (sin φ₀))).fun_sub hlin).congr_deriv ?_
    obtain ⟨hx, hy, _⟩ := hODE s; rw [hφ'_zero s, hφ_const s] at hx hy; dsimp [a0]
    linear_combination cos φ₀ * hx + sin φ₀ * hy + (g * sin α * cos φ₀) * Real.sin_sq_add_cos_sq φ₀
  have hY'_eq : ∀ s, (cos φ₀ * deriv γ s 0 + sin φ₀ * deriv γ s 1) - a0 * s =
      cos φ₀ * deriv γ 0 0 + sin φ₀ * deriv γ 0 1 := fun s ↦ by
    simpa using is_const_of_deriv_eq_zero (fun r ↦ (hY'' r).differentiableAt)
      (fun r ↦ (hY'' r).deriv) s 0
  let Y0' : ℝ := cos φ₀ * deriv γ 0 0 + sin φ₀ * deriv γ 0 1
  have hZ' : ∀ s, HasDerivAt
      (fun r ↦ (cos φ₀ * γ r 0 + sin φ₀ * γ r 1) - (a0 * (r ^ 2 / 2) + Y0' * r)) 0 s := fun s ↦ by
    have hsq : HasDerivAt (fun r : ℝ ↦ a0 * (r ^ 2 / 2)) (a0 * s) s := by
      refine (((hasDerivAt_pow 2 s).div_const (2 : ℝ)).const_mul a0).congr_deriv ?_; ring
    have hlin : HasDerivAt (fun r : ℝ ↦ Y0' * r) Y0' s := by
      simpa using (hasDerivAt_id' s).const_mul Y0'
    refine ((((hcoord 0 s).const_mul (cos φ₀)).fun_add
      ((hcoord 1 s).const_mul (sin φ₀))).fun_sub (hsq.fun_add hlin)).congr_deriv ?_
    linarith [hY'_eq s]
  have hZc := is_const_of_deriv_eq_zero (fun r ↦ (hZ' r).differentiableAt)
    (fun r ↦ (hZ' r).deriv) t 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    add_zero, sub_zero] at hZc
  exact ⟨hφ_const t, is_const_of_deriv_eq_zero (fun r ↦ (hX' r).differentiableAt)
    (fun r ↦ (hX' r).deriv) t 0, by linarith⟩

/-- Explicit straight-line trajectory for Case `(i)` (`ω = 0`). -/
noncomputable def skateCaseISol (g α x₀ y₀ φ₀ v₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let Y : ℝ := g * sin α * cos φ₀ * (t ^ 2 / 2) + v₀ * t
  skateVec (x₀ + Y * cos φ₀) (y₀ + Y * sin φ₀) φ₀

/-- Definitional formula for `skateCaseISol`. -/
theorem skateCaseISol_def (g α x₀ y₀ φ₀ v₀ : ℝ) :
    skateCaseISol g α x₀ y₀ φ₀ v₀ = fun t ↦
      let Y : ℝ := g * sin α * cos φ₀ * (t ^ 2 / 2) + v₀ * t
      skateVec (x₀ + Y * cos φ₀) (y₀ + Y * sin φ₀) φ₀ := by rfl

/-- `skateCaseISol` is `C²` and solves the constraint and MVM equations with
`λ(t) = -(g sin α sin φ₀) t`. -/
theorem skateCaseISol_solves_MVM (g α x₀ y₀ φ₀ v₀ : ℝ) :
    let γ := skateCaseISol g α x₀ y₀ φ₀ v₀
    let lam : ℝ → ℝ := fun t ↦ -(g * sin α * sin φ₀) * t
    ContDiff ℝ 2 γ ∧
      γ 0 = skateVec x₀ y₀ φ₀ ∧
      deriv γ 0 = skateVec (v₀ * cos φ₀) (v₀ * sin φ₀) 0 ∧
      (∀ t, skateConstraint t (γ t, deriv γ t) = 0) ∧
      (∀ t ν, modifiedEulerLagrange (skateTranspMatrix γ) (skateLagrangian g α) γ t ν =
        deriv lam t * velPartial skateConstraint t (γ t) (deriv γ t) ν) := by
  intro γ lam
  have hY : ∀ t, HasDerivAt (fun s ↦ g * sin α * cos φ₀ * (s ^ 2 / 2) + v₀ * s)
      (g * sin α * cos φ₀ * t + v₀) t := fun t ↦ by
    refine ((((hasDerivAt_pow 2 t).div_const (2 : ℝ)).const_mul (g * sin α * cos φ₀)).fun_add
      ((hasDerivAt_id' t).const_mul v₀)).congr_deriv ?_; ring
  have hγ' : ∀ t, HasDerivAt γ (skateVec ((g * sin α * cos φ₀ * t + v₀) * cos φ₀)
      ((g * sin α * cos φ₀ * t + v₀) * sin φ₀) 0) t := fun t ↦
    hasDerivAt_skateVec (by simpa using (hasDerivAt_const t x₀).fun_add ((hY t).mul_const (cos φ₀)))
      (by simpa using (hasDerivAt_const t y₀).fun_add ((hY t).mul_const (sin φ₀)))
      (hasDerivAt_const t φ₀)
  have hYc : ContDiff ℝ 2 (fun s ↦ g * sin α * cos φ₀ * (s ^ 2 / 2) + v₀ * s) :=
    (contDiff_const.mul ((contDiff_id.pow 2).div_const 2)).add (contDiff_const.mul contDiff_id)
  refine ⟨contDiff_skateVec (contDiff_const.add (hYc.mul contDiff_const))
    (contDiff_const.add (hYc.mul contDiff_const)) contDiff_const,
    by ext i; fin_cases i <;> simp [γ, skateCaseISol], by rw [(hγ' 0).deriv]; simp,
    fun t ↦ by rw [(hγ' t).deriv]; simp [γ, skateCaseISol, skateConstraint_apply]; ring, fun t ↦ ?_⟩
  rw [skateMVM_iff_vvvv]
  have hdeq : ∀ r, deriv γ r = skateVec ((g * sin α * cos φ₀ * r + v₀) * cos φ₀)
      ((g * sin α * cos φ₀ * r + v₀) * sin φ₀) 0 := fun r ↦ (hγ' r).deriv
  have hlam' : deriv lam t = -(g * sin α * sin φ₀) := by
    rw [show lam = fun s ↦ -(g * sin α * sin φ₀) * s from rfl,
      ((hasDerivAt_id' t).const_mul (-(g * sin α * sin φ₀))).deriv]; ring
  have hx'' : deriv (fun s ↦ deriv γ s 0) t = g * sin α * cos φ₀ ^ 2 := by
    simp_rw [hdeq, skateVec_zero]
    rw [((((hasDerivAt_id' t).const_mul (g * sin α * cos φ₀)).add_const v₀).mul_const
      (cos φ₀)).deriv]; ring
  have hy'' : deriv (fun s ↦ deriv γ s 1) t = g * sin α * sin φ₀ * cos φ₀ := by
    simp_rw [hdeq, skateVec_one]
    rw [((((hasDerivAt_id' t).const_mul (g * sin α * cos φ₀)).add_const v₀).mul_const
      (sin φ₀)).deriv]; ring
  have hφ'' : deriv (fun s ↦ deriv γ s 2) t = 0 := by
    simp_rw [hdeq, skateVec_two]; exact deriv_const t 0
  rw [hx'', hy'', hφ'', hdeq t, hlam']
  simp only [γ, skateCaseISol, skateVec_zero, skateVec_one, skateVec_two]
  exact ⟨by linear_combination (g * sin α) * Real.sin_sq_add_cos_sq φ₀, by ring, trivial⟩

/-- Explicit cycloid trajectory for Case `(ii)` (`ω ≠ 0`, zero initial position and translational
velocity). -/
noncomputable def skateCaseIISol (g α ω t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let c : ℝ := g * sin α / (4 * ω ^ 2)
  skateVec (c * (1 - cos (2 * ω * t))) (c * (2 * ω * t - sin (2 * ω * t))) (ω * t)

/-- Definitional formula for `skateCaseIISol`. -/
theorem skateCaseIISol_def (g α ω : ℝ) :
    skateCaseIISol g α ω = fun t ↦
      let c : ℝ := g * sin α / (4 * ω ^ 2)
      skateVec (c * (1 - cos (2 * ω * t))) (c * (2 * ω * t - sin (2 * ω * t))) (ω * t) := by rfl

/-- For `ω ≠ 0`, `skateCaseIISol g α ω` is a `C²` cycloid solving the MVM equations and constraint
with zero initial position and translational velocity, bounded in the downhill coordinate `x`. -/
theorem skateCaseIISol_solves_MVM {g α ω : ℝ} (hω : ω ≠ 0) :
    let γ := skateCaseIISol g α ω
    let lam : ℝ → ℝ := fun t ↦ (g * sin α / ω) * cos (ω * t)
    ContDiff ℝ 2 γ ∧
      γ 0 = skateVec 0 0 0 ∧
      deriv γ 0 = skateVec 0 0 ω ∧
      (∀ t, skateConstraint t (γ t, deriv γ t) = 0) ∧
      (∀ t ν, modifiedEulerLagrange (skateTranspMatrix γ) (skateLagrangian g α) γ t ν =
        deriv lam t * velPartial skateConstraint t (γ t) (deriv γ t) ν) ∧
      (∀ t, |γ t 0| ≤ |g * sin α| / (2 * ω ^ 2)) := by
  intro γ lam
  let c : ℝ := g * sin α / (4 * ω ^ 2)
  have h2ω : ∀ t, HasDerivAt (fun s : ℝ ↦ 2 * ω * s) (2 * ω) t := fun t ↦ by
    simpa using (hasDerivAt_id' t).const_mul (2 * ω)
  have hωt : ∀ t, HasDerivAt (fun s : ℝ ↦ ω * s) ω t := fun t ↦ by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hγ' : ∀ t, HasDerivAt γ
      (skateVec (2 * c * ω * sin (2 * ω * t)) (2 * c * ω * (1 - cos (2 * ω * t))) ω) t := fun t ↦
    hasDerivAt_skateVec ((((h2ω t).cos.const_sub 1).const_mul c).congr_deriv (by ring))
      ((((h2ω t).fun_sub (h2ω t).sin).const_mul c).congr_deriv (by ring)) (hωt t)
  have hlin : ContDiff ℝ 2 (fun s : ℝ ↦ 2 * ω * s) := contDiff_const.mul contDiff_id
  have hsin2 : ∀ t, sin (2 * ω * t) = 2 * sin (ω * t) * cos (ω * t) := fun t ↦ by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul]
  have hcos2 : ∀ t, cos (2 * ω * t) = 1 - 2 * sin (ω * t) ^ 2 := fun t ↦ by
    rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul']
    linear_combination Real.sin_sq_add_cos_sq (ω * t)
  refine ⟨contDiff_skateVec
    (contDiff_const.mul (contDiff_const.sub (Real.contDiff_cos.comp hlin)))
    (contDiff_const.mul (hlin.sub (Real.contDiff_sin.comp hlin))) (contDiff_const.mul contDiff_id),
    by ext i; fin_cases i <;> simp [γ, skateCaseIISol], by rw [(hγ' 0).deriv]; simp, ?_, ?_, ?_⟩
  · intro t; rw [(hγ' t).deriv]
    simp only [γ, skateCaseIISol, skateConstraint_apply, skateVec_zero, skateVec_one, skateVec_two,
      hsin2 t, hcos2 t]; ring
  · intro t; rw [skateMVM_iff_vvvv]
    have hdeq : ∀ r, deriv γ r =
        skateVec (2 * c * ω * sin (2 * ω * r)) (2 * c * ω * (1 - cos (2 * ω * r))) ω :=
      fun r ↦ (hγ' r).deriv
    have hlam' : deriv lam t = -(g * sin α * sin (ω * t)) := by
      rw [show lam = fun s ↦ (g * sin α / ω) * cos (ω * s) from rfl,
        (((hωt t).cos).const_mul (g * sin α / ω)).deriv]; field_simp [hω]
    have hx'' : deriv (fun s ↦ deriv γ s 0) t = 4 * c * ω ^ 2 * cos (2 * ω * t) := by
      simp_rw [hdeq, skateVec_zero]; rw [((h2ω t).sin.const_mul (2 * c * ω)).deriv]; ring
    have hy'' : deriv (fun s ↦ deriv γ s 1) t = 4 * c * ω ^ 2 * sin (2 * ω * t) := by
      simp_rw [hdeq, skateVec_one]
      rw [(((h2ω t).cos.const_sub 1).const_mul (2 * c * ω)).deriv]; ring
    have hφ'' : deriv (fun s ↦ deriv γ s 2) t = 0 := by
      simp_rw [hdeq, skateVec_two]; exact deriv_const t ω
    have hc4 : 4 * c * ω ^ 2 = g * sin α := by dsimp [c]; field_simp [hω]
    rw [hx'', hy'', hφ'', hdeq t, hlam']
    simp only [γ, skateCaseIISol, skateVec_zero, skateVec_one, skateVec_two, hsin2 t, hcos2 t]
    exact ⟨by linear_combination (1 - sin (ω * t) ^ 2) * hc4,
      by linear_combination (sin (ω * t) * cos (ω * t)) * hc4, trivial⟩
  · intro t; simp only [γ, skateCaseIISol, skateVec_zero]
    have hcos : |1 - cos (2 * ω * t)| ≤ 2 := by
      rw [abs_le]; constructor <;>
        linarith [Real.neg_one_le_cos (2 * ω * t), Real.cos_le_one (2 * ω * t)]
    have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    calc |g * sin α / (4 * ω ^ 2) * (1 - cos (2 * ω * t))|
        = |g * sin α / (4 * ω ^ 2)| * |1 - cos (2 * ω * t)| := abs_mul _ _
      _ ≤ |g * sin α / (4 * ω ^ 2)| * 2 := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = |g * sin α| / (2 * ω ^ 2) := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * ω ^ 2)]; field_simp [hω]; ring

/-- Explicit circular trajectory for Case `(iii)` (`α = 0`, `ω ≠ 0`). -/
noncomputable def skateCaseIIICircleSol (x₀ y₀ φ₀ vx₀ vy₀ ω t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  skateVec
    ((vx₀ / ω) * sin (ω * t) + (vy₀ / ω) * cos (ω * t) + (x₀ - vy₀ / ω))
    (-(vx₀ / ω) * cos (ω * t) + (vy₀ / ω) * sin (ω * t) + (y₀ + vx₀ / ω))
    (φ₀ + ω * t)

/-- Definitional formula for `skateCaseIIICircleSol`. -/
theorem skateCaseIIICircleSol_def (x₀ y₀ φ₀ vx₀ vy₀ ω : ℝ) :
    skateCaseIIICircleSol x₀ y₀ φ₀ vx₀ vy₀ ω = fun t ↦
      skateVec
        ((vx₀ / ω) * sin (ω * t) + (vy₀ / ω) * cos (ω * t) + (x₀ - vy₀ / ω))
        (-(vx₀ / ω) * cos (ω * t) + (vy₀ / ω) * sin (ω * t) + (y₀ + vx₀ / ω))
        (φ₀ + ω * t) := by rfl

/-- For `α = 0` and `ω ≠ 0`, `skateCaseIIICircleSol` is a `C²` MVM solution tracing a circle with
center `(x₀ - vy₀ / ω, y₀ + vx₀ / ω)` and radius `√(vx₀² + vy₀²) / |ω|`. -/
theorem skateCaseIIICircleSol_solves_MVM {g x₀ y₀ φ₀ vx₀ vy₀ ω : ℝ} (hω : ω ≠ 0)
    (hic : sin φ₀ * vx₀ - cos φ₀ * vy₀ = 0) :
    let γ := skateCaseIIICircleSol x₀ y₀ φ₀ vx₀ vy₀ ω
    let a : ℝ := x₀ - vy₀ / ω
    let b : ℝ := y₀ + vx₀ / ω
    ContDiff ℝ 2 γ ∧
      γ 0 = skateVec x₀ y₀ φ₀ ∧
      deriv γ 0 = skateVec vx₀ vy₀ ω ∧
      (∀ t, skateConstraint t (γ t, deriv γ t) = 0) ∧
      (∀ t ν, modifiedEulerLagrange (skateTranspMatrix γ) (skateLagrangian g 0) γ t ν = 0) ∧
      (∀ t, (γ t 0 - a) ^ 2 + (γ t 1 - b) ^ 2 = (√(vx₀ ^ 2 + vy₀ ^ 2) / |ω|) ^ 2) := by
  intro γ a b
  have hωt : ∀ t, HasDerivAt (fun s : ℝ ↦ ω * s) ω t := fun t ↦ by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hγ' : ∀ t, HasDerivAt γ (skateVec (vx₀ * cos (ω * t) - vy₀ * sin (ω * t))
      (vx₀ * sin (ω * t) + vy₀ * cos (ω * t)) ω) t := fun t ↦
    hasDerivAt_skateVec
      (((((hωt t).sin.const_mul (vx₀ / ω)).fun_add
        ((hωt t).cos.const_mul (vy₀ / ω))).add_const a).congr_deriv (by field_simp [hω]; ring))
      (((((hωt t).cos.const_mul (-(vx₀ / ω))).fun_add
        ((hωt t).sin.const_mul (vy₀ / ω))).add_const b).congr_deriv (by field_simp [hω]))
      (by simpa using (hasDerivAt_const t φ₀).fun_add (hωt t))
  have hlin : ContDiff ℝ 2 (fun s : ℝ ↦ ω * s) := contDiff_const.mul contDiff_id
  refine ⟨contDiff_skateVec
    (((contDiff_const.mul (Real.contDiff_sin.comp hlin)).add
      (contDiff_const.mul (Real.contDiff_cos.comp hlin))).add contDiff_const)
    (((contDiff_const.mul (Real.contDiff_cos.comp hlin)).add
      (contDiff_const.mul (Real.contDiff_sin.comp hlin))).add contDiff_const)
    (contDiff_const.add hlin),
    by ext i; fin_cases i <;> simp [γ, skateCaseIIICircleSol], by rw [(hγ' 0).deriv]; simp,
    ?_, ?_, ?_⟩
  · intro t; rw [(hγ' t).deriv]
    simp only [γ, skateCaseIIICircleSol, skateConstraint_apply, skateVec_zero, skateVec_one,
      skateVec_two, Real.sin_add, Real.cos_add]
    calc (vx₀ * cos (ω * t) - vy₀ * sin (ω * t)) *
            (sin φ₀ * cos (ω * t) + cos φ₀ * sin (ω * t)) -
          (vx₀ * sin (ω * t) + vy₀ * cos (ω * t)) *
            (cos φ₀ * cos (ω * t) - sin φ₀ * sin (ω * t))
        = (sin φ₀ * vx₀ - cos φ₀ * vy₀) * (sin (ω * t) ^ 2 + cos (ω * t) ^ 2) := by ring
      _ = 0 := by rw [hic, zero_mul]
  · intro t ν
    have hdeq : ∀ r, deriv γ r = skateVec (vx₀ * cos (ω * r) - vy₀ * sin (ω * r))
        (vx₀ * sin (ω * r) + vy₀ * cos (ω * r)) ω := fun r ↦ (hγ' r).deriv
    have hx'' : deriv (fun s ↦ deriv γ s 0) t = -ω * (vx₀ * sin (ω * t) + vy₀ * cos (ω * t)) := by
      simp_rw [hdeq, skateVec_zero]
      rw [(((hωt t).cos.const_mul vx₀).fun_sub ((hωt t).sin.const_mul vy₀)).deriv]; ring
    have hy'' : deriv (fun s ↦ deriv γ s 1) t = ω * (vx₀ * cos (ω * t) - vy₀ * sin (ω * t)) := by
      simp_rw [hdeq, skateVec_one]
      rw [(((hωt t).sin.const_mul vx₀).fun_add ((hωt t).cos.const_mul vy₀)).deriv]; ring
    have hφ'' : deriv (fun s ↦ deriv γ s 2) t = 0 := by
      simp_rw [hdeq, skateVec_two]; exact deriv_const t ω
    rw [modifiedEulerLagrange_skateLagrangian, hx'', hy'', hφ'', hdeq t]
    fin_cases ν <;> simp [Real.sin_zero]
  · intro t
    simp only [γ, skateCaseIIICircleSol, skateVec_zero, skateVec_one, a, b]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ vx₀ ^ 2 + vy₀ ^ 2), sq_abs]
    field_simp [hω]
    linear_combination (vx₀ ^ 2 + vy₀ ^ 2) * Real.sin_sq_add_cos_sq (ω * t)

/-- Straight-line trajectory for Case `(iii)` when `α = 0` and `ω = 0`. -/
def skateCaseIIILineSol (x₀ y₀ φ₀ vx₀ vy₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  skateVec (vx₀ * t + x₀) (vy₀ * t + y₀) φ₀

/-- For `α = 0` and `ω = 0`, `skateCaseIIILineSol` solves the MVM equations and constraint. -/
theorem skateCaseIIILineSol_solves_MVM {g x₀ y₀ φ₀ vx₀ vy₀ : ℝ}
    (hic : sin φ₀ * vx₀ - cos φ₀ * vy₀ = 0) :
    let γ := skateCaseIIILineSol x₀ y₀ φ₀ vx₀ vy₀
    ContDiff ℝ 2 γ ∧
      γ 0 = skateVec x₀ y₀ φ₀ ∧
      deriv γ 0 = skateVec vx₀ vy₀ 0 ∧
      (∀ t, skateConstraint t (γ t, deriv γ t) = 0) ∧
      (∀ t ν, modifiedEulerLagrange (skateTranspMatrix γ) (skateLagrangian g 0) γ t ν = 0) := by
  intro γ
  have hγ' : ∀ t, HasDerivAt γ (skateVec vx₀ vy₀ 0) t := fun t ↦
    hasDerivAt_skateVec (by simpa using ((hasDerivAt_id' t).const_mul vx₀).add_const x₀)
      (by simpa using ((hasDerivAt_id' t).const_mul vy₀).add_const y₀) (hasDerivAt_const t φ₀)
  refine ⟨contDiff_skateVec ((contDiff_const.mul contDiff_id).add contDiff_const)
      ((contDiff_const.mul contDiff_id).add contDiff_const) contDiff_const,
    by ext i; fin_cases i <;> simp [γ, skateCaseIIILineSol], (hγ' 0).deriv,
    fun t ↦ by rw [(hγ' t).deriv]; simp only [γ, skateCaseIIILineSol, skateConstraint_apply,
      skateVec_zero, skateVec_one, skateVec_two]; linarith,
    fun t ν ↦ by
      have hdeq : ∀ r, deriv γ r = skateVec vx₀ vy₀ 0 := fun r ↦ (hγ' r).deriv
      rw [modifiedEulerLagrange_skateLagrangian]; simp_rw [hdeq]
      fin_cases ν <;> simp [deriv_const, Real.sin_zero]⟩

/-! ### 4. Vakonomic Model for the Skate (`α = 0`): First Integrals and Jacobi Elliptic Solutions -/

/-- Exact coordinate Euler--Lagrange equations of `skateVakonomicLagrangian 0 0 lam`. -/
theorem skateVakonomicEL_iff {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {lam : ℝ → ℝ} {t : ℝ} :
    (∀ ν : Fin 3, eulerLagrange (skateVakonomicLagrangian 0 0 lam) γ t ν = 0) ↔
      deriv (fun s ↦ deriv γ s 0 - lam s * sin (γ s 2)) t = 0 ∧
        deriv (fun s ↦ deriv γ s 1 + lam s * cos (γ s 2)) t = 0 ∧
        deriv (fun s ↦ deriv γ s 2) t =
          -(lam t * (deriv γ t 0 * cos (γ t 2) + deriv γ t 1 * sin (γ t 2))) := by
  have hvel : ∀ s (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3),
      velPartial (skateVakonomicLagrangian 0 0 lam) s x v k =
        ![v 0 - lam s * sin (x 2), v 1 + lam s * cos (x 2), v 2] k := fun s x v k ↦ by
    have hL0 : DifferentiableAt ℝ (fun u ↦ skateLagrangian 0 0 s (x, u)) v := by
      simp_rw [skateLagrangian_apply]
      have hsq : ∀ j : Fin 3, DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 3) ↦ u j ^ 2) v :=
        fun j ↦ ((hasFDerivAt_proj j v).pow 2).differentiableAt
      exact ((((hsq 0).fun_add (hsq 1)).fun_add (hsq 2)).const_mul (1 / 2 : ℝ)).fun_add
        (differentiableAt_const _)
    have hL1 : DifferentiableAt ℝ (fun u ↦ skateConstraint s (x, u)) v := by
      simp_rw [skateConstraint_apply]
      exact ((hasFDerivAt_proj 0 v).differentiableAt.mul_const (sin (x 2))).fun_sub
        ((hasFDerivAt_proj 1 v).differentiableAt.mul_const (cos (x 2)))
    rw [skateVakonomicLagrangian_def, velPartial_sub hL0 (hL1.const_mul (lam s)) k,
      velPartial_mul_timeFn lam hL1 k, velPartial_skateLagrangian, velPartial_skateConstraint]
    fin_cases k <;> simp
  have hpos : ∀ s (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3),
      posPartial (skateVakonomicLagrangian 0 0 lam) s x v k =
        if k = 2 then -(lam s * skateAuxL2 s (x, v)) else 0 := fun s x v k ↦ by
    have hL0 : DifferentiableAt ℝ (fun y ↦ skateLagrangian 0 0 s (y, v)) x := by
      simp_rw [skateLagrangian_apply]
      exact (differentiableAt_const _).fun_add
        (((hasFDerivAt_proj 0 x).differentiableAt.mul_const 0).mul_const (sin 0))
    have hL1 : DifferentiableAt ℝ (fun y ↦ skateConstraint s (y, v)) x := by
      simp_rw [skateConstraint_apply]
      exact (((hasFDerivAt_proj 2 x).sin).differentiableAt.const_mul (v 0)).fun_sub
        (((hasFDerivAt_proj 2 x).cos).differentiableAt.const_mul (v 1))
    rw [skateVakonomicLagrangian_def, posPartial_sub hL0 (hL1.const_mul (lam s)) k,
      posPartial_mul_timeFn lam hL1 k, posPartial_skateLagrangian, posPartial_skateConstraint]
    fin_cases k <;> simp
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [eulerLagrange_def, hvel, hpos, skateAuxL2_apply] at h0 h1 h2
    simp at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ ν
    simp only [eulerLagrange_def, hvel, hpos, skateAuxL2_apply]
    fin_cases ν <;> simp <;> linarith

/-- Exact first integrals and reduced angular ODE for any `C²` vakonomic solution `(γ, lam)` of
the horizontal skate (`α = 0`). -/
theorem skateVakonomic_first_integrals {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {lam : ℝ → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hlam : Differentiable ℝ lam)
    (hEL : ∀ t ν, eulerLagrange (skateVakonomicLagrangian 0 0 lam) γ t ν = 0)
    (hL1 : ∀ t, skateConstraint t (γ t, deriv γ t) = 0) (t : ℝ) :
    let a : ℝ := deriv γ 0 0 - lam 0 * sin (γ 0 2)
    let b : ℝ := deriv γ 0 1 + lam 0 * cos (γ 0 2)
    lam t = b * cos (γ t 2) - a * sin (γ t 2) ∧
      deriv γ t 0 = cos (γ t 2) * (a * cos (γ t 2) + b * sin (γ t 2)) ∧
      deriv γ t 1 = sin (γ t 2) * (a * cos (γ t 2) + b * sin (γ t 2)) ∧
      deriv (fun s ↦ deriv γ s 2) t =
        -(b * cos (γ t 2) - a * sin (γ t 2)) * (a * cos (γ t 2) + b * sin (γ t 2)) ∧
      deriv γ t 2 ^ 2 + (a * cos (γ t 2) + b * sin (γ t 2)) ^ 2 =
        deriv γ 0 2 ^ 2 + (a * cos (γ 0 2) + b * sin (γ 0 2)) ^ 2 := by
  intro a b
  have hd : ∀ k : Fin 3, Differentiable ℝ (fun s ↦ deriv γ s k) :=
    fun k s ↦ deriv_coord_differentiableAt (hγ.contDiffAt (x := s)) k
  have hφ_d : ∀ s, HasDerivAt (fun r ↦ γ r 2) (deriv γ s 2) s :=
    fun s ↦ coord_hasDerivAt ((hγ.contDiffAt (x := s)).differentiableAt two_ne_zero) 2
  have hpx : ∀ s, deriv γ s 0 - lam s * sin (γ s 2) = a := fun s ↦
    is_const_of_deriv_eq_zero
      (fun r ↦ (hd 0 r).fun_sub ((hlam r).fun_mul (hφ_d r).sin.differentiableAt))
      (fun r ↦ (skateVakonomicEL_iff.mp (hEL r)).1) s 0
  have hpy : ∀ s, deriv γ s 1 + lam s * cos (γ s 2) = b := fun s ↦
    is_const_of_deriv_eq_zero
      (fun r ↦ (hd 1 r).fun_add ((hlam r).fun_mul (hφ_d r).cos.differentiableAt))
      (fun r ↦ (skateVakonomicEL_iff.mp (hEL r)).2.1) s 0
  have halg : ∀ s,
      lam s = b * cos (γ s 2) - a * sin (γ s 2) ∧
        deriv γ s 0 = cos (γ s 2) * (a * cos (γ s 2) + b * sin (γ s 2)) ∧
        deriv γ s 1 = sin (γ s 2) * (a * cos (γ s 2) + b * sin (γ s 2)) ∧
        deriv (fun r ↦ deriv γ r 2) s =
          -(b * cos (γ s 2) - a * sin (γ s 2)) * (a * cos (γ s 2) + b * sin (γ s 2)) := by
    intro s
    have h1 := hpx s; have h2 := hpy s; have hc := hL1 s
    have hφ'' := (skateVakonomicEL_iff.mp (hEL s)).2.2
    have htrig := Real.sin_sq_add_cos_sq (γ s 2)
    simp only [skateConstraint_apply] at hc
    have hlam_s : lam s = b * cos (γ s 2) - a * sin (γ s 2) := by
      linear_combination hc - sin (γ s 2) * h1 + cos (γ s 2) * h2 - lam s * htrig
    have hx_s : deriv γ s 0 = cos (γ s 2) * (a * cos (γ s 2) + b * sin (γ s 2)) := by
      linear_combination h1 + sin (γ s 2) * hlam_s - a * htrig
    have hy_s : deriv γ s 1 = sin (γ s 2) * (a * cos (γ s 2) + b * sin (γ s 2)) := by
      linear_combination h2 - cos (γ s 2) * hlam_s - b * htrig
    have hdot : deriv γ s 0 * cos (γ s 2) + deriv γ s 1 * sin (γ s 2) =
        a * cos (γ s 2) + b * sin (γ s 2) := by
      linear_combination cos (γ s 2) * hx_s + sin (γ s 2) * hy_s +
        (a * cos (γ s 2) + b * sin (γ s 2)) * htrig
    exact ⟨hlam_s, hx_s, hy_s, by rw [hφ'', hlam_s, hdot]; ring⟩
  have hE' : ∀ s, HasDerivAt
      (fun r ↦ deriv γ r 2 ^ 2 + (a * cos (γ r 2) + b * sin (γ r 2)) ^ 2) 0 s := fun s ↦ by
    have h1 := (hd 2 s).hasDerivAt.pow 2
    have h2 := (((hφ_d s).cos.const_mul a).fun_add ((hφ_d s).sin.const_mul b)).pow 2
    refine (h1.fun_add h2).congr_deriv ?_
    linear_combination (2 * deriv γ s 2) * (halg s).2.2.2
  exact ⟨(halg t).1, (halg t).2.1, (halg t).2.2.1, (halg t).2.2.2,
    is_const_of_deriv_eq_zero (fun s ↦ (hE' s).differentiableAt) (fun s ↦ (hE' s).deriv) t 0⟩

private theorem exists_polar_sin_cos (a b : ℝ) :
    ∃ θ₀ : ℝ, √(a ^ 2 + b ^ 2) * sin θ₀ = a ∧ √(a ^ 2 + b ^ 2) * cos θ₀ = b := by
  by_cases hR : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    exact ⟨0, by simp [ha, hb], by simp [ha, hb]⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hR)
    have hRpos : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hpos
    have hRsq : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    have hle : |b / √(a ^ 2 + b ^ 2)| ≤ 1 := by
      have hsq : (b / √(a ^ 2 + b ^ 2)) ^ 2 ≤ 1 := by
        rw [div_pow, hRsq, div_le_one hpos]; linarith [sq_nonneg a]
      rw [abs_le]; constructor <;> nlinarith
    have hcos_a := Real.cos_arccos (abs_le.mp hle).1 (abs_le.mp hle).2
    have hsin_a : sin (arccos (b / √(a ^ 2 + b ^ 2))) = |a| / √(a ^ 2 + b ^ 2) := by
      rw [Real.sin_arccos, div_pow, hRsq,
        show 1 - b ^ 2 / (a ^ 2 + b ^ 2) = a ^ 2 / (a ^ 2 + b ^ 2) by field_simp [hpos.ne']; ring,
        Real.sqrt_div (sq_nonneg a), Real.sqrt_sq_eq_abs]
    by_cases ha : 0 ≤ a
    · exact ⟨arccos (b / √(a ^ 2 + b ^ 2)),
        by rw [hsin_a, abs_of_nonneg ha]; field_simp [hRpos.ne'],
        by rw [hcos_a]; field_simp [hRpos.ne']⟩
    · exact ⟨-arccos (b / √(a ^ 2 + b ^ 2)),
        by rw [Real.sin_neg, hsin_a, abs_of_neg (not_le.mp ha)]; field_simp [hRpos.ne'],
        by rw [Real.cos_neg, hcos_a]; field_simp [hRpos.ne']⟩

private theorem contDiff_two_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) :
    ContDiff ℝ 2 (TauCeti.Real.jacobiAm k) := by
  have hd1 := TauCeti.Real.hasDerivAt_jacobiAm hk
  have hd2 := TauCeti.Real.hasDerivAt_jacobiDn hk
  have hdn_c1 : ContDiff ℝ 1 (TauCeti.Real.jacobiDn k) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (hd2 u).differentiableAt, ?_⟩
    rw [show deriv (TauCeti.Real.jacobiDn k) =
      fun u ↦ -k ^ 2 * TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiCn k u from
      funext fun u ↦ (hd2 u).deriv]
    exact (continuous_const.mul (TauCeti.Real.continuous_jacobiSn k)).mul
      (TauCeti.Real.continuous_jacobiCn k)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hd1 u).differentiableAt, by simp, ?_⟩
  simpa [show deriv (TauCeti.Real.jacobiAm k) = TauCeti.Real.jacobiDn k from
    funext fun u ↦ (hd1 u).deriv] using hdn_c1

/-- Phase-shifted Jacobi amplitude angle `φ(t) = am(k, u₀ + c t) - θ₀` for the vakonomic skate. -/
noncomputable def skateVakonomicAngle (k u₀ c θ₀ t : ℝ) : ℝ :=
  TauCeti.Real.jacobiAm k (u₀ + c * t) - θ₀

/-- Evaluation of `skateVakonomicAngle`. -/
@[simp, grind =] theorem skateVakonomicAngle_apply (k u₀ c θ₀ t : ℝ) :
    skateVakonomicAngle k u₀ c θ₀ t = TauCeti.Real.jacobiAm k (u₀ + c * t) - θ₀ := by rfl

/-- Vakonomic multiplier `λ(t) = b cos φ(t) - a sin φ(t)` along `skateVakonomicAngle`. -/
noncomputable def skateVakonomicMultiplier (a b k u₀ c θ₀ t : ℝ) : ℝ :=
  b * cos (skateVakonomicAngle k u₀ c θ₀ t) - a * sin (skateVakonomicAngle k u₀ c θ₀ t)

/-- Explicit Jacobi elliptic vakonomic trajectory `(x(t), y(t), φ(t))` of the horizontal skate. -/
noncomputable def skateVakonomicCurve (x₀ y₀ a b k u₀ c θ₀ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let φ := skateVakonomicAngle k u₀ c θ₀
  skateVec
    (x₀ + ∫ s in (0 : ℝ)..t, cos (φ s) * (a * cos (φ s) + b * sin (φ s)))
    (y₀ + ∫ s in (0 : ℝ)..t, sin (φ s) * (a * cos (φ s) + b * sin (φ s))) (φ t)

/-- `skateVakonomicCurve` and `skateVakonomicMultiplier` form a `C²` solution of the vakonomic
Euler--Lagrange equations, the constraint, and the Legendre elliptic integral relation. -/
theorem skateVakonomicCurve_solves_EL_and_constraint
    {x₀ y₀ a b R k u₀ c θ₀ : ℝ}
    (hk : k ^ 2 < 1) (hck : c ^ 2 * k ^ 2 = R ^ 2)
    (ha : R * sin θ₀ = a) (hb : R * cos θ₀ = b) :
    let γ := skateVakonomicCurve x₀ y₀ a b k u₀ c θ₀
    let lam := skateVakonomicMultiplier a b k u₀ c θ₀
    let φ := skateVakonomicAngle k u₀ c θ₀
    ContDiff ℝ 2 γ ∧
      Differentiable ℝ lam ∧
      (∀ t, deriv γ t =
        skateVec (cos (φ t) * (a * cos (φ t) + b * sin (φ t)))
          (sin (φ t) * (a * cos (φ t) + b * sin (φ t)))
          (c * TauCeti.Real.jacobiDn k (u₀ + c * t))) ∧
      (∀ t, skateConstraint t (γ t, deriv γ t) = 0) ∧
      (∀ t ν, eulerLagrange (skateVakonomicLagrangian 0 0 lam) γ t ν = 0) ∧
      (∀ t, TauCeti.Real.legendreF (φ t + θ₀) k = u₀ + c * t) := by
  intro γ lam φ
  have hφ_c2 : ContDiff ℝ 2 φ :=
    ((contDiff_two_jacobiAm hk).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).sub
      contDiff_const
  have hφ1 : ContDiff ℝ 1 φ := hφ_c2.of_le one_le_two
  have hfx_c1 : ContDiff ℝ 1 (fun s ↦ cos (φ s) * (a * cos (φ s) + b * sin (φ s))) :=
    (Real.contDiff_cos.comp hφ1).mul
      ((contDiff_const.mul (Real.contDiff_cos.comp hφ1)).add
        (contDiff_const.mul (Real.contDiff_sin.comp hφ1)))
  have hfy_c1 : ContDiff ℝ 1 (fun s ↦ sin (φ s) * (a * cos (φ s) + b * sin (φ s))) :=
    (Real.contDiff_sin.comp hφ1).mul
      ((contDiff_const.mul (Real.contDiff_cos.comp hφ1)).add
        (contDiff_const.mul (Real.contDiff_sin.comp hφ1)))
  have hlin' : ∀ t, HasDerivAt (fun s : ℝ ↦ u₀ + c * s) c t := fun t ↦ by
    simpa using (hasDerivAt_const t u₀).fun_add ((hasDerivAt_id' t).const_mul c)
  have hφ' : ∀ t, HasDerivAt φ (c * TauCeti.Real.jacobiDn k (u₀ + c * t)) t := fun t ↦ by
    have h : HasDerivAt (fun s ↦ TauCeti.Real.jacobiAm k (u₀ + c * s))
        (TauCeti.Real.jacobiDn k (u₀ + c * t) * c) t :=
      (TauCeti.Real.hasDerivAt_jacobiAm hk (u₀ + c * t)).comp t (hlin' t)
    exact (h.sub_const θ₀).congr_deriv (by ring)
  have hx' : ∀ t, HasDerivAt
      (fun r ↦ x₀ + ∫ s in (0 : ℝ)..r, cos (φ s) * (a * cos (φ s) + b * sin (φ s)))
      (cos (φ t) * (a * cos (φ t) + b * sin (φ t))) t := fun t ↦ by
    simpa using (hasDerivAt_const t x₀).fun_add
      (intervalIntegral.integral_hasDerivAt_right (hfx_c1.continuous.intervalIntegrable 0 t)
        (hfx_c1.continuous.stronglyMeasurableAtFilter _ _) hfx_c1.continuous.continuousAt)
  have hy' : ∀ t, HasDerivAt
      (fun r ↦ y₀ + ∫ s in (0 : ℝ)..r, sin (φ s) * (a * cos (φ s) + b * sin (φ s)))
      (sin (φ t) * (a * cos (φ t) + b * sin (φ t))) t := fun t ↦ by
    simpa using (hasDerivAt_const t y₀).fun_add
      (intervalIntegral.integral_hasDerivAt_right (hfy_c1.continuous.intervalIntegrable 0 t)
        (hfy_c1.continuous.stronglyMeasurableAtFilter _ _) hfy_c1.continuous.continuousAt)
  have hγ_deriv : ∀ t, deriv γ t =
      skateVec (cos (φ t) * (a * cos (φ t) + b * sin (φ t)))
        (sin (φ t) * (a * cos (φ t) + b * sin (φ t)))
        (c * TauCeti.Real.jacobiDn k (u₀ + c * t)) :=
    fun t ↦ (hasDerivAt_skateVec (hx' t) (hy' t) (hφ' t)).deriv
  have hx_c2 : ContDiff ℝ 2
      (fun r ↦ x₀ + ∫ s in (0 : ℝ)..r, cos (φ s) * (a * cos (φ s) + b * sin (φ s))) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hx' t).differentiableAt, by simp, ?_⟩
    simpa [show deriv (fun r ↦ x₀ + ∫ s in (0 : ℝ)..r,
        cos (φ s) * (a * cos (φ s) + b * sin (φ s))) =
      fun t ↦ cos (φ t) * (a * cos (φ t) + b * sin (φ t)) from funext fun t ↦ (hx' t).deriv]
      using hfx_c1
  have hy_c2 : ContDiff ℝ 2
      (fun r ↦ y₀ + ∫ s in (0 : ℝ)..r, sin (φ s) * (a * cos (φ s) + b * sin (φ s))) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hy' t).differentiableAt, by simp, ?_⟩
    simpa [show deriv (fun r ↦ y₀ + ∫ s in (0 : ℝ)..r,
        sin (φ s) * (a * cos (φ s) + b * sin (φ s))) =
      fun t ↦ sin (φ t) * (a * cos (φ t) + b * sin (φ t)) from funext fun t ↦ (hy' t).deriv]
      using hfy_c1
  refine ⟨contDiff_skateVec hx_c2 hy_c2 hφ_c2,
    fun t ↦ (((hφ' t).cos.const_mul b).fun_sub ((hφ' t).sin.const_mul a)).differentiableAt,
    hγ_deriv,
    fun t ↦ by rw [hγ_deriv t]; simp only [γ, skateVakonomicCurve, skateConstraint_apply,
      skateVec_zero, skateVec_one, skateVec_two]; ring,
    ?_, fun t ↦ by rw [show φ t + θ₀ = TauCeti.Real.jacobiAm k (u₀ + c * t) by simp [φ],
      TauCeti.Real.legendreF_jacobiAm hk]⟩
  intro t
  rw [skateVakonomicEL_iff]
  have hpx : (fun s ↦ deriv γ s 0 - lam s * sin (γ s 2)) = fun _ ↦ a := by
    ext s; rw [hγ_deriv s]
    change cos (φ s) * (a * cos (φ s) + b * sin (φ s)) -
      (b * cos (φ s) - a * sin (φ s)) * sin (φ s) = a
    linear_combination a * Real.sin_sq_add_cos_sq (φ s)
  have hpy : (fun s ↦ deriv γ s 1 + lam s * cos (γ s 2)) = fun _ ↦ b := by
    ext s; rw [hγ_deriv s]
    change sin (φ s) * (a * cos (φ s) + b * sin (φ s)) +
      (b * cos (φ s) - a * sin (φ s)) * cos (φ s) = b
    linear_combination b * Real.sin_sq_add_cos_sq (φ s)
  refine ⟨by rw [hpx, deriv_const], by rw [hpy, deriv_const], ?_⟩
  have hφ'' : deriv (fun s ↦ deriv γ s 2) t =
      -(c ^ 2 * k ^ 2) * TauCeti.Real.jacobiSn k (u₀ + c * t) *
        TauCeti.Real.jacobiCn k (u₀ + c * t) := by
    simp_rw [hγ_deriv, skateVec_two]
    have h : HasDerivAt (fun s ↦ c * TauCeti.Real.jacobiDn k (u₀ + c * s))
        (c * (-k ^ 2 * TauCeti.Real.jacobiSn k (u₀ + c * t) *
          TauCeti.Real.jacobiCn k (u₀ + c * t) * c)) t :=
      ((TauCeti.Real.hasDerivAt_jacobiDn hk (u₀ + c * t)).comp t (hlin' t)).const_mul c
    rw [h.deriv]; ring
  rw [hφ'', hck, hγ_deriv t]
  change -(R ^ 2) * TauCeti.Real.jacobiSn k (u₀ + c * t) *
      TauCeti.Real.jacobiCn k (u₀ + c * t) =
    -((b * cos (φ t) - a * sin (φ t)) *
      (cos (φ t) * (a * cos (φ t) + b * sin (φ t)) * cos (φ t) +
        sin (φ t) * (a * cos (φ t) + b * sin (φ t)) * sin (φ t)))
  rw [TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiCn_def,
    show TauCeti.Real.jacobiAm k (u₀ + c * t) = φ t + θ₀ by simp [φ], Real.sin_add, Real.cos_add]
  have h1 : R * (sin (φ t) * cos θ₀ + cos (φ t) * sin θ₀) = a * cos (φ t) + b * sin (φ t) := by
    linear_combination cos (φ t) * ha + sin (φ t) * hb
  have h2 : R * (cos (φ t) * cos θ₀ - sin (φ t) * sin θ₀) = b * cos (φ t) - a * sin (φ t) := by
    linear_combination -sin (φ t) * ha + cos (φ t) * hb
  linear_combination -(R * (cos (φ t) * cos θ₀ - sin (φ t) * sin θ₀)) * h1 -
    (a * cos (φ t) + b * sin (φ t)) * h2 +
    (b * cos (φ t) - a * sin (φ t)) * (a * cos (φ t) + b * sin (φ t)) *
      Real.sin_sq_add_cos_sq (φ t)

/-- Existence of a global `C²` Jacobi elliptic vakonomic solution for any admissible initial
state `(x₀, y₀, φ₀, vx₀, vy₀, ω₀)` and any initial multiplier `lam₀` with `lam₀² < ω₀²`. -/
theorem exists_skateVakonomic_solution {x₀ y₀ φ₀ vx₀ vy₀ ω₀ lam₀ : ℝ}
    (hic : sin φ₀ * vx₀ - cos φ₀ * vy₀ = 0) (hlam : lam₀ ^ 2 < ω₀ ^ 2) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (lam : ℝ → ℝ),
      ContDiff ℝ 2 γ ∧
        Differentiable ℝ lam ∧
        γ 0 = skateVec x₀ y₀ φ₀ ∧
        deriv γ 0 = skateVec vx₀ vy₀ ω₀ ∧
        lam 0 = lam₀ ∧
        (∀ t, skateConstraint t (γ t, deriv γ t) = 0) ∧
        (∀ t ν, eulerLagrange (skateVakonomicLagrangian 0 0 lam) γ t ν = 0) := by
  let a : ℝ := vx₀ - lam₀ * sin φ₀
  let b : ℝ := vy₀ + lam₀ * cos φ₀
  let v₀ : ℝ := vx₀ * cos φ₀ + vy₀ * sin φ₀
  have htrig0 := Real.sin_sq_add_cos_sq φ₀
  have hab_dot : a * cos φ₀ + b * sin φ₀ = v₀ := by dsimp [a, b, v₀]; ring
  have hab_lam : b * cos φ₀ - a * sin φ₀ = lam₀ := by
    dsimp [a, b]; linear_combination -hic + lam₀ * htrig0
  have hab_sq : a ^ 2 + b ^ 2 = v₀ ^ 2 + lam₀ ^ 2 := by
    rw [← hab_dot, ← hab_lam]; linear_combination -(a ^ 2 + b ^ 2) * htrig0
  have hω0_ne : ω₀ ≠ 0 := fun h0 ↦ by rw [h0] at hlam; nlinarith [sq_nonneg lam₀]
  have hEpos : 0 < ω₀ ^ 2 + v₀ ^ 2 := by positivity
  let cAbs : ℝ := √(ω₀ ^ 2 + v₀ ^ 2)
  have hcAbs_pos : 0 < cAbs := Real.sqrt_pos.mpr hEpos
  let c : ℝ := if 0 < ω₀ then cAbs else -cAbs
  have hc_sq : c ^ 2 = ω₀ ^ 2 + v₀ ^ 2 := by
    dsimp [c, cAbs]; split_ifs <;> simp [Real.sq_sqrt hEpos.le]
  let R : ℝ := √(a ^ 2 + b ^ 2)
  have hRsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  let k : ℝ := R / cAbs
  have hk_sq : k ^ 2 = (a ^ 2 + b ^ 2) / (ω₀ ^ 2 + v₀ ^ 2) := by
    dsimp [k, cAbs]; rw [div_pow, hRsq, Real.sq_sqrt hEpos.le]
  have hk : k ^ 2 < 1 := by rw [hk_sq, div_lt_one hEpos]; linarith
  have hck : c ^ 2 * k ^ 2 = R ^ 2 := by rw [hc_sq, hk_sq, hRsq]; field_simp [hEpos.ne']
  obtain ⟨θ₀, ha, hb⟩ := exists_polar_sin_cos a b
  let u₀ : ℝ := TauCeti.Real.legendreF (φ₀ + θ₀) k
  let γ := skateVakonomicCurve x₀ y₀ a b k u₀ c θ₀
  let lam := skateVakonomicMultiplier a b k u₀ c θ₀
  obtain ⟨hcd, hlam_d, hγ', hconstr, hEL, _⟩ :=
    skateVakonomicCurve_solves_EL_and_constraint (x₀ := x₀) (y₀ := y₀) (u₀ := u₀) hk hck ha hb
  have hφ0 : skateVakonomicAngle k u₀ c θ₀ 0 = φ₀ := by
    simp only [skateVakonomicAngle_apply, mul_zero, add_zero, u₀,
      TauCeti.Real.jacobiAm_legendreF hk]; ring
  have hdn0 : c * TauCeti.Real.jacobiDn k (u₀ + c * 0) = ω₀ := by
    simp only [mul_zero, add_zero]
    have hsn0 : TauCeti.Real.jacobiSn k u₀ = sin (φ₀ + θ₀) := by
      rw [TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiAm_legendreF hk]
    have hRsin : R * sin (φ₀ + θ₀) = v₀ := by
      rw [Real.sin_add]; linear_combination cos φ₀ * ha + sin φ₀ * hb + hab_dot
    have hdn_sq : (c * TauCeti.Real.jacobiDn k u₀) ^ 2 = ω₀ ^ 2 := by
      rw [mul_pow, TauCeti.Real.jacobiDn_sq hk.le, hsn0]
      linear_combination hc_sq - sin (φ₀ + θ₀) ^ 2 * hck - (R * sin (φ₀ + θ₀) + v₀) * hRsin
    have hdn_pos : 0 < TauCeti.Real.jacobiDn k u₀ := TauCeti.Real.jacobiDn_pos hk u₀
    by_cases hpos : 0 < ω₀
    · have hcpos : 0 < c := by dsimp [c]; simp [hpos, hcAbs_pos]
      nlinarith only [hdn_sq, mul_pos hcpos hdn_pos, hpos]
    · have hneg : ω₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hω0_ne
      have hcneg : c < 0 := by dsimp [c]; simp [hpos, hcAbs_pos]
      nlinarith only [hdn_sq, mul_neg_of_neg_of_pos hcneg hdn_pos, hneg]
  have hx0 : cos φ₀ * v₀ = vx₀ := by
    dsimp [v₀]; linear_combination -sin φ₀ * hic + vx₀ * htrig0
  have hy0 : sin φ₀ * v₀ = vy₀ := by
    dsimp [v₀]; linear_combination cos φ₀ * hic + vy₀ * htrig0
  refine ⟨γ, lam, hcd, hlam_d, ?_, ?_, by simp only [lam, skateVakonomicMultiplier, hφ0, hab_lam],
    hconstr, hEL⟩
  · ext i; match i with
    | 0 => simp [γ, skateVakonomicCurve]
    | 1 => simp [γ, skateVakonomicCurve]
    | 2 => simpa only [γ, skateVakonomicCurve, skateVec_two] using hφ0
  · rw [hγ' 0, hφ0, hdn0, hab_dot, hx0, hy0]

/-- Zero-phase-shift specialization (`x'(0) = y'(0) = φ(0) = 0`, `φ'(0) = c > |lam₀|`): the
angle satisfies `φ(t) = am(k, c t)` and `legendreF (φ t) k = c t` directly, with `x, y` given
by Jacobi elliptic integrals. -/
theorem skateVakonomic_zeroPhase_spec {x₀ y₀ c lam₀ : ℝ} (hc : 0 < c) (hlam : |lam₀| < c) :
    let k : ℝ := |lam₀| / c
    let γ := skateVakonomicCurve x₀ y₀ 0 lam₀ k 0 c 0
    let lam := skateVakonomicMultiplier 0 lam₀ k 0 c 0
    k ^ 2 < 1 ∧
      (∀ t, γ t 2 = TauCeti.Real.jacobiAm k (c * t)) ∧
      (∀ t, TauCeti.Real.legendreF (γ t 2) k = c * t) ∧
      (∀ t, γ t 0 = x₀ + ∫ s in (0 : ℝ)..t,
        lam₀ * TauCeti.Real.jacobiCn k (c * s) * TauCeti.Real.jacobiSn k (c * s)) ∧
      (∀ t, γ t 1 = y₀ + ∫ s in (0 : ℝ)..t,
        lam₀ * TauCeti.Real.jacobiSn k (c * s) ^ 2) ∧
      (∀ t, skateConstraint t (γ t, deriv γ t) = 0) ∧
      (∀ t ν, eulerLagrange (skateVakonomicLagrangian 0 0 lam) γ t ν = 0) := by
  intro k γ lam
  have hk_sq : k ^ 2 = lam₀ ^ 2 / c ^ 2 := by dsimp [k]; rw [div_pow, sq_abs]
  have hk : k ^ 2 < 1 := by
    rw [hk_sq, div_lt_one (sq_pos_of_pos hc)]; nlinarith [abs_nonneg lam₀, sq_abs lam₀]
  have hck : c ^ 2 * k ^ 2 = lam₀ ^ 2 := by rw [hk_sq]; field_simp [hc.ne']
  obtain ⟨_, _, _, hconstr, hEL, hleg⟩ :=
    skateVakonomicCurve_solves_EL_and_constraint (x₀ := x₀) (y₀ := y₀) (a := 0) (b := lam₀)
      (R := lam₀) (u₀ := 0) (θ₀ := 0) hk hck (by simp) (by simp)
  refine ⟨hk, fun t ↦ by simp [γ, skateVakonomicCurve],
    fun t ↦ by simpa [γ, skateVakonomicCurve] using hleg t, ?_, ?_, hconstr, hEL⟩
  · intro t
    simp only [γ, skateVakonomicCurve, skateVec_zero, skateVakonomicAngle_apply, zero_add,
      sub_zero, zero_mul, TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiCn_def]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring
  · intro t
    simp only [γ, skateVakonomicCurve, skateVec_one, skateVakonomicAngle_apply, zero_add,
      sub_zero, zero_mul, TauCeti.Real.jacobiSn_def]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Failure of the principle of determinacy in the vakonomic skate model: for any admissible
initial state with `ω₀ ≠ 0` and `vx₀ cos φ₀ + vy₀ sin φ₀ ≠ 0`, there exist two distinct `C²`
vakonomic trajectories with identical initial position and velocity. -/
theorem skateVakonomic_nonuniqueness {x₀ y₀ φ₀ vx₀ vy₀ ω₀ : ℝ}
    (hic : sin φ₀ * vx₀ - cos φ₀ * vy₀ = 0)
    (hv₀ : vx₀ * cos φ₀ + vy₀ * sin φ₀ ≠ 0) (hω₀ : ω₀ ≠ 0) :
    ∃ (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (lam₁ lam₂ : ℝ → ℝ),
      ContDiff ℝ 2 γ₁ ∧ ContDiff ℝ 2 γ₂ ∧
        Differentiable ℝ lam₁ ∧ Differentiable ℝ lam₂ ∧
        γ₁ 0 = skateVec x₀ y₀ φ₀ ∧ γ₂ 0 = skateVec x₀ y₀ φ₀ ∧
        deriv γ₁ 0 = skateVec vx₀ vy₀ ω₀ ∧ deriv γ₂ 0 = skateVec vx₀ vy₀ ω₀ ∧
        (∀ t, skateConstraint t (γ₁ t, deriv γ₁ t) = 0) ∧
        (∀ t, skateConstraint t (γ₂ t, deriv γ₂ t) = 0) ∧
        (∀ t ν, eulerLagrange (skateVakonomicLagrangian 0 0 lam₁) γ₁ t ν = 0) ∧
        (∀ t ν, eulerLagrange (skateVakonomicLagrangian 0 0 lam₂) γ₂ t ν = 0) ∧
        γ₁ ≠ γ₂ := by
  obtain ⟨γ₁, lam₁, hcd₁, hd₁, hγ₁0, hγ₁'0, hlam₁0, hL₁, hEL₁⟩ :=
    exists_skateVakonomic_solution (x₀ := x₀) (y₀ := y₀) hic
      (by simpa using sq_pos_of_ne_zero hω₀ : (0 : ℝ) ^ 2 < ω₀ ^ 2)
  obtain ⟨γ₂, lam₂, hcd₂, hd₂, hγ₂0, hγ₂'0, hlam₂0, hL₂, hEL₂⟩ :=
    exists_skateVakonomic_solution (x₀ := x₀) (y₀ := y₀) hic
      (by nlinarith [sq_pos_of_ne_zero hω₀] : (ω₀ / 2) ^ 2 < ω₀ ^ 2)
  refine ⟨γ₁, γ₂, lam₁, lam₂, hcd₁, hcd₂, hd₁, hd₂, hγ₁0, hγ₂0, hγ₁'0, hγ₂'0,
    hL₁, hL₂, hEL₁, hEL₂, fun heq ↦ ?_⟩
  have h1 := (skateVakonomicEL_iff.mp (hEL₁ 0)).2.2
  have h2 := (skateVakonomicEL_iff.mp (hEL₂ 0)).2.2
  rw [hγ₁0, hγ₁'0, hlam₁0] at h1; rw [hγ₂0, hγ₂'0, hlam₂0] at h2
  simp only [skateVec_zero, skateVec_one, skateVec_two, zero_mul, neg_zero] at h1 h2
  rw [heq] at h1
  rcases mul_eq_zero.mp (show (ω₀ / 2) * (vx₀ * cos φ₀ + vy₀ * sin φ₀) = 0 by linarith) with
    h | h
  · exact hω₀ (by linarith)
  · exact hv₀ h

/-- Concrete non-uniqueness witness at `(0, 0, 0)` with velocity `(1, 0, 2)` and `λ₀ = 0, 1`. -/
theorem skateVakonomic_nonuniqueness_witness :
    ∃ (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (lam₁ lam₂ : ℝ → ℝ),
      ContDiff ℝ 2 γ₁ ∧ ContDiff ℝ 2 γ₂ ∧
        γ₁ 0 = skateVec 0 0 0 ∧ γ₂ 0 = skateVec 0 0 0 ∧
        deriv γ₁ 0 = skateVec 1 0 2 ∧ deriv γ₂ 0 = skateVec 1 0 2 ∧
        lam₁ 0 = 0 ∧ lam₂ 0 = 1 ∧
        (∀ t, skateConstraint t (γ₁ t, deriv γ₁ t) = 0) ∧
        (∀ t, skateConstraint t (γ₂ t, deriv γ₂ t) = 0) ∧
        (∀ t ν, eulerLagrange (skateVakonomicLagrangian 0 0 lam₁) γ₁ t ν = 0) ∧
        (∀ t ν, eulerLagrange (skateVakonomicLagrangian 0 0 lam₂) γ₂ t ν = 0) ∧
        ∃ t, γ₁ t ≠ γ₂ t := by
  have hic : sin 0 * 1 - cos 0 * 0 = 0 := by simp
  obtain ⟨γ₁, lam₁, hcd₁, _, hγ₁0, hγ₁'0, hlam₁0, hL₁, hEL₁⟩ :=
    exists_skateVakonomic_solution (x₀ := 0) (y₀ := 0) (ω₀ := 2) (lam₀ := 0) hic (by norm_num)
  obtain ⟨γ₂, lam₂, hcd₂, _, hγ₂0, hγ₂'0, hlam₂0, hL₂, hEL₂⟩ :=
    exists_skateVakonomic_solution (x₀ := 0) (y₀ := 0) (ω₀ := 2) (lam₀ := 1) hic (by norm_num)
  refine ⟨γ₁, γ₂, lam₁, lam₂, hcd₁, hcd₂, hγ₁0, hγ₂0, hγ₁'0, hγ₂'0, hlam₁0, hlam₂0,
    hL₁, hL₂, hEL₁, hEL₂, ?_⟩
  rw [← Function.ne_iff]; intro heq
  have h1 := (skateVakonomicEL_iff.mp (hEL₁ 0)).2.2
  have h2 := (skateVakonomicEL_iff.mp (hEL₂ 0)).2.2
  rw [hγ₁0, hγ₁'0, hlam₁0] at h1; rw [hγ₂0, hγ₂'0, hlam₂0] at h2
  simp only [skateVec_zero, skateVec_one, skateVec_two, Real.cos_zero, Real.sin_zero] at h1 h2
  rw [heq] at h1; linarith

/-! ### 5. Counterexamples to Printed Formula Discrepancies -/

/-- The unrotated formula `X = cos φ₀ x - sin φ₀ y` fails `X'' = 0` at
`g = 1, α = π / 2, φ₀ = 0`. -/
theorem skate_erratum_caseI_printed_X :
    let γ := skateCaseISol 1 (π / 2) 0 0 0 0
    deriv (fun t ↦ deriv (fun s ↦ cos 0 * γ s 0 - sin 0 * γ s 1) t) 0 = 1 := by
  intro γ
  rw [show (fun s ↦ cos 0 * γ s 0 - sin 0 * γ s 1) = fun s ↦ s ^ 2 / 2 by
    ext s; simp [γ, skateCaseISol],
    show deriv (fun s : ℝ ↦ s ^ 2 / 2) = fun t ↦ t from funext fun t ↦ by
      rw [((hasDerivAt_pow 2 t).div_const (2 : ℝ)).deriv]; ring, deriv_id'']

/-- Omitting `sin α` from the linear term of `y` in Case `(ii)` violates `L₁(0) = 0` at
`g = 1, α = 0, ω = 1`. -/
theorem skate_erratum_caseII_printed_y :
    let γp : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      skateVec (-(1 * sin 0 / (4 * 1 ^ 2)) * cos (2 * 1 * t))
        (-(1 * sin 0 / (4 * 1 ^ 2)) * sin (2 * 1 * t) + (1 / (2 * 1 ^ 2)) * (1 * t)) (1 * t)
    skateConstraint 0 (γp 0, deriv γp 0) = -(1 / 2 : ℝ) := by
  intro γp
  have hEq : γp = fun t ↦ skateVec 0 ((1 / 2 : ℝ) * t) t := by
    ext t i; fin_cases i <;> simp [γp, Real.sin_zero]
  rw [hEq]
  have hd : HasDerivAt (fun t ↦ skateVec 0 ((1 / 2 : ℝ) * t) t) (skateVec 0 (1 / 2 : ℝ) 1) 0 :=
    hasDerivAt_skateVec (hasDerivAt_const 0 0)
      (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (1 / 2 : ℝ)) (hasDerivAt_id' 0)
  rw [hd.deriv]; simp [skateConstraint_apply]

/-- For `vx₀ = 2, vy₀ = 0, ω = 1`, the circle radius is `2`, whereas `(vx₀² + vy₀²) / ω² = 4`. -/
theorem skate_erratum_caseIII_radius_vs_sq :
    √((2 : ℝ) ^ 2 + 0 ^ 2) / |(1 : ℝ)| = 2 ∧ ((2 : ℝ) ^ 2 + 0 ^ 2) / (1 : ℝ) ^ 2 = 4 := by
  refine ⟨?_, by norm_num⟩
  rw [show ((2 : ℝ) ^ 2 + 0 ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- At `a = b = 1`, the vakonomic ODE gives `φ''(0) = -1`, whereas `(b cos 0 - a sin 0)
(a cos 0 + b sin 0) = 1` and `(am(k, c ·))''(0) = 0`. -/
theorem skate_erratum_vakonomic_sign_and_shift {k c : ℝ} (hk : k ^ 2 < 1) :
    -((1 : ℝ) * cos 0 - 1 * sin 0) * (1 * cos 0 + 1 * sin 0) = -1 ∧
      ((1 : ℝ) * cos 0 - 1 * sin 0) * (1 * cos 0 + 1 * sin 0) = 1 ∧
      deriv (fun t ↦ deriv (fun s ↦ TauCeti.Real.jacobiAm k (c * s)) t) 0 = 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hlin : ∀ t, HasDerivAt (fun s : ℝ ↦ c * s) c t := fun t ↦ by
    simpa using (hasDerivAt_id' t).const_mul c
  have hd1 : deriv (fun s ↦ TauCeti.Real.jacobiAm k (c * s)) =
      fun t ↦ c * TauCeti.Real.jacobiDn k (c * t) := funext fun t ↦ by
    have h : HasDerivAt (fun s ↦ TauCeti.Real.jacobiAm k (c * s))
        (TauCeti.Real.jacobiDn k (c * t) * c) t :=
      (TauCeti.Real.hasDerivAt_jacobiAm hk (c * t)).comp t (hlin t)
    rw [h.deriv]; ring
  rw [hd1]
  have h2 : HasDerivAt (fun t ↦ c * TauCeti.Real.jacobiDn k (c * t))
      (c * (-k ^ 2 * TauCeti.Real.jacobiSn k (c * 0) * TauCeti.Real.jacobiCn k (c * 0) * c)) 0 :=
    ((TauCeti.Real.hasDerivAt_jacobiDn hk (c * 0)).comp 0 (hlin 0)).const_mul c
  rw [h2.deriv]; simp [TauCeti.Real.jacobiSn_zero]

end Papers.arxiv_1402_5827
