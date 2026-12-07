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
public import Papers.arxiv_1402_5827.Defs
public import Papers.arxiv_1402_5827.MainTheorems

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The Appell--Hamel Nonlinear Nonholonomic Mechanical System

Complete formalization of the Appell--Hamel constrained Lagrangian system on
`EuclideanSpace ℝ (Fin 3)` with `L₀ = (1/2)(ẋ² + ẏ² + ż²) - g z` and nonlinear velocity
constraint `L₁ = ż - a √(ẋ² + ẏ²) = 0`: classical multiplier equations, closed-form multiplier
`μ = g / (1 + a²)` and reduced ODEs, both modified vakonomic realizations (`L₂ = arctan(ẋ/ẏ),
L₃ = L₀` and `L₂ = ẏ, L₃ = ẋ`), transpositional relations, gauge equivalence, admissible
variations, acceleration-dependent force `F₁`, determinacy matrix `G` (`det G = 1 + a²`), the
Appell--Hamel equivalence corollary, and smooth trajectory witnesses under standard Lean axioms.

## Source correspondence (`arXiv:1402.5827v1`)

- Section 5.1 and Section 9 `(I)(c)` & `(II)`: `appellHamelLagrangian`, `appellHamelConstraint`,
  `appellHamelCurvature`, `AppellHamelClassicalEq`, `AppellHamelReducedEq`,
  `dAlembertLagrange_iff_appellHamelClassicalEq`, `appellHamelClassicalEq_iff_reducedEq`,
  `appellHamelArctanAux`, `appellHamelFamilyTwo`, `appellHamelMatrixTwoOnConstraint`,
  `appellHamel_realization_two`, `appellHamel_printed_matrix_two_counterexample`,
  `appellHamelFamilyOne`, `AppellHamelModifiedEq`, `appellHamel_realization_one`,
  `appellHamelModifiedEq_iff_classicalEq`, `appellHamel_familyOne_lagrangianEquiv`,
  `appellHamelAccelForce`, `appellHamelDeterminacyMatrix`, `appellHamelForceOffset`,
  `det_appellHamelDeterminacyMatrix`, `appellHamelDeterminacy_iff_modifiedEq`,
  `appellHamel_printed_accelForce_counterexample`, `appellHamel_equivalence_pointwise`,
  `appellHamel_equivalence_Icc`, and `appellHamelRadialCurve_solves_all`.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_1402_5827

/-! ### 1. Appell--Hamel Lagrangian, Nonlinear Constraint, and Derivatives -/

private lemma hasFDerivAt_coord3 (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
private lemma hasFDerivAt_coord3_sq (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u k ^ 2)
      ((2 * v k) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v := by
  simpa [pow_one, mul_comm] using (hasFDerivAt_coord3 k v).pow 2
private lemma hasDerivAt_coord3 {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (k : Fin 3) : HasDerivAt (fun s ↦ f s k) (deriv f t k) t :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    hf.hasDerivAt
private lemma hasDerivAt_coord3_sq {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (k : Fin 3) :
    HasDerivAt (fun s ↦ f s k ^ 2) (2 * f t k * deriv f t k) t := by
  convert (hasDerivAt_coord3 hf k).pow 2 using 1; ring
private lemma diffAt_deriv_of_contDiffAt2 {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) : DifferentiableAt ℝ (deriv γ) t :=
  (hγ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
private lemma contAt_deriv_of_contDiffAt2 {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) : ContinuousAt (deriv γ) t :=
  (hγ.derivWithin (m := 1) le_rfl).continuousAt
private lemma toLp_vec3_eq_sum (x y z : ℝ) : (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3)) =
    x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
      z • EuclideanSpace.single 2 1 := by
  ext k; fin_cases k <;> simp [EuclideanSpace.single]
private lemma contDiff_toLp_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {n : WithTop ℕ∞}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun t ↦ (WithLp.toLp 2 ![f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) := by
  simp_rw [toLp_vec3_eq_sum]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)
private lemma hasDerivAt_toLp_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  simp_rw [toLp_vec3_eq_sum]
  exact ((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)

/-- The Appell--Hamel Lagrangian `L₀(t, x, v) = (1/2)(v₀² + v₁² + v₂²) - g x₂` on `ℝ³`. -/
noncomputable def appellHamelLagrangian (g : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun _ xv ↦ (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2 + xv.2 2 ^ 2) - g * xv.1 2
theorem appellHamelLagrangian_def (g : ℝ) : appellHamelLagrangian g =
    fun _ xv ↦ (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2 + xv.2 2 ^ 2) - g * xv.1 2 := by rfl
@[simp, grind =] theorem appellHamelLagrangian_apply (g t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    appellHamelLagrangian g t xv =
      (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2 + xv.2 2 ^ 2) - g * xv.1 2 := by rfl
/-- Smoothness of `appellHamelLagrangian g` of any order `n`. -/
theorem contDiff_appellHamelLagrangian (g : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (uncurry (appellHamelLagrangian g)) := by
  have hv (k : Fin 3) : ContDiff ℝ n
      (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦ p.2.2 k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  have hx2 : ContDiff ℝ n
      (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦ p.2.1 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  exact (contDiff_const.mul (((hv 0).pow 2).add ((hv 1).pow 2) |>.add ((hv 2).pow 2))).sub
    (contDiff_const.mul hx2)
/-- Position partial derivatives of `appellHamelLagrangian g`: `(0, 0, -g)`. -/
theorem posPartial_appellHamelLagrangian (g t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    posPartial (appellHamelLagrangian g) t x v k = if k = 2 then -g else 0 := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - g * y 2)
      (0 - g • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_const ((1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) x).sub
      ((hasFDerivAt_coord3 2 x).const_mul g)
  rw [posPartial_apply]; simp_rw [appellHamelLagrangian_apply]; rw [hfd.fderiv]
  fin_cases k <;> simp [EuclideanSpace.single]
/-- Velocity partial derivatives of `appellHamelLagrangian g`: `∂L₀/∂v_k = v_k`. -/
theorem velPartial_appellHamelLagrangian (g t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    velPartial (appellHamelLagrangian g) t x v k = v k := by
  have hsum : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - g * x 2)
      ((1 / 2 : ℝ) • (((2 * v 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          (2 * v 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
        (2 * v 2) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) - 0) v :=
    ((((hasFDerivAt_coord3_sq 0 v).add (hasFDerivAt_coord3_sq 1 v)).add
      (hasFDerivAt_coord3_sq 2 v)).const_mul (1 / 2 : ℝ)).sub (hasFDerivAt_const (g * x 2) v)
  rw [velPartial_apply]; simp_rw [appellHamelLagrangian_apply]; rw [hsum.fderiv]
  fin_cases k <;> simp [EuclideanSpace.single]
/-- Velocity gradient of `appellHamelLagrangian g`: `velGrad L₀ t x v = (v₀, v₁, v₂)`. -/
theorem velGrad_appellHamelLagrangian (g t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    velGrad (appellHamelLagrangian g) t x v = fun k ↦ v k :=
  funext fun k ↦ velPartial_appellHamelLagrangian g t x v k
/-- Euler--Lagrange derivative of `appellHamelLagrangian g`: `E L₀ = (ẍ, ÿ, z̈ + g)`. -/
theorem eulerLagrange_appellHamelLagrangian (g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (ν : Fin 3) :
    eulerLagrange (appellHamelLagrangian g) γ t ν =
      ![deriv (deriv γ) t 0, deriv (deriv γ) t 1, deriv (deriv γ) t 2 + g] ν := by
  rw [eulerLagrange_def]; dsimp only
  simp_rw [velPartial_appellHamelLagrangian, posPartial_appellHamelLagrangian]
  rw [(hasDerivAt_coord3 (diffAt_deriv_of_contDiffAt2 hγ) ν).deriv]
  fin_cases ν <;> simp [sub_neg_eq_add]
/-- The Appell--Hamel nonlinear velocity constraint `L₁(t, x, v) = v₂ - a √(v₀² + v₁²)`. -/
noncomputable def appellHamelConstraint (a : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun _ xv ↦ xv.2 2 - a * √(xv.2 0 ^ 2 + xv.2 1 ^ 2)
theorem appellHamelConstraint_def (a : ℝ) :
    appellHamelConstraint a = fun _ xv ↦ xv.2 2 - a * √(xv.2 0 ^ 2 + xv.2 1 ^ 2) := by rfl
@[simp, grind =] theorem appellHamelConstraint_apply (a t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    appellHamelConstraint a t xv = xv.2 2 - a * √(xv.2 0 ^ 2 + xv.2 1 ^ 2) := by rfl
/-- Smoothness of `appellHamelConstraint a` at any jet `(t, (x, v))` with `v₀² + v₁² ≠ 0`. -/
theorem contDiffAt_appellHamelConstraint (a : ℝ) {n : WithTop ℕ∞} {t : ℝ}
    {x v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ^ 2 + v 1 ^ 2 ≠ 0) :
    ContDiffAt ℝ n (uncurry (appellHamelConstraint a)) (t, (x, v)) := by
  have hu (k : Fin 3) : ContDiffAt ℝ n
      (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦ p.2.2 k) (t, (x, v)) :=
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact (hu 2).sub (contDiffAt_const.mul (((hu 0).pow 2 |>.add ((hu 1).pow 2)).sqrt hv))
/-- Position partial derivatives of `appellHamelConstraint a` vanish identically. -/
theorem posPartial_appellHamelConstraint (a t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    posPartial (appellHamelConstraint a) t x v k = 0 := by
  simp [posPartial_apply, appellHamelConstraint_apply]

/-- Velocity partial derivatives of `appellHamelConstraint a` on `0 < v₀² + v₁²`. -/
theorem velPartial_appellHamelConstraint (a t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < v 0 ^ 2 + v 1 ^ 2) (k : Fin 3) :
    velPartial (appellHamelConstraint a) t x v k =
      ![-a * v 0 / √(v 0 ^ 2 + v 1 ^ 2), -a * v 1 / √(v 0 ^ 2 + v 1 ^ 2), 1] k := by
  have hr : 0 < √(v 0 ^ 2 + v 1 ^ 2) := Real.sqrt_pos.mpr hv
  have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0 ^ 2 + u 1 ^ 2)
      ((2 * v 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (2 * v 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v :=
    (hasFDerivAt_coord3_sq 0 v).add (hasFDerivAt_coord3_sq 1 v)
  have hfd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2 - a * √(u 0 ^ 2 + u 1 ^ 2))
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        a • ((1 / (2 * √(v 0 ^ 2 + v 1 ^ 2))) •
          ((2 * v 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
            (2 * v 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))) v :=
    (hasFDerivAt_coord3 2 v).sub ((hsq.sqrt hv.ne').const_mul a)
  rw [velPartial_apply]; simp_rw [appellHamelConstraint_apply]; rw [hfd.fderiv]
  fin_cases k <;> simp [EuclideanSpace.single] <;> field_simp [hr.ne']

/-- The planar curvature factor `q(t) = a (ẋ ÿ - ẏ ẍ) / √(ẋ² + ẏ²)³`. -/
noncomputable def appellHamelCurvature (a : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  a * (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0) /
    √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3
theorem appellHamelCurvature_def (a : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    appellHamelCurvature a γ = fun t ↦
      a * (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0) /
        √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 := by rfl
@[simp, grind =] theorem appellHamelCurvature_apply (a : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : appellHamelCurvature a γ t =
      a * (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0) /
        √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 := by rfl

private lemma eventually_horiz_speed_pos {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :
    ∀ᶠ s in 𝓝 t, 0 < deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2 := by
  have hc (k : Fin 3) := (EuclideanSpace.proj k).continuous.continuousAt.comp
    (contAt_deriv_of_contDiffAt2 hγ)
  exact (((hc 0).pow 2).add ((hc 1).pow 2)).eventually (isOpen_Ioi.mem_nhds hv)
private lemma hasDerivAt_horiz_speed {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :
    HasDerivAt (fun s ↦ √(deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2))
      ((deriv γ t 0 * deriv (deriv γ) t 0 + deriv γ t 1 * deriv (deriv γ) t 1) /
        √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) t := by
  have hd := diffAt_deriv_of_contDiffAt2 hγ; have hr := Real.sqrt_pos.mpr hv
  exact (((hasDerivAt_coord3_sq hd 0).add (hasDerivAt_coord3_sq hd 1)).sqrt hv.ne').congr_deriv
    (by dsimp only [Pi.add_apply]; field_simp [hr.ne'])

/-- Euler--Lagrange derivative of `appellHamelConstraint a` on `0 < ẋ² + ẏ²`:
`E L₁ = (ẏ q, -ẋ q, 0)` where `q = appellHamelCurvature a γ t`. -/
theorem eulerLagrange_appellHamelConstraint (a : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) (ν : Fin 3) :
    eulerLagrange (appellHamelConstraint a) γ t ν =
      ![deriv γ t 1 * appellHamelCurvature a γ t,
        -deriv γ t 0 * appellHamelCurvature a γ t, 0] ν := by
  have hd := diffAt_deriv_of_contDiffAt2 hγ; have hr := Real.sqrt_pos.mpr hv
  have hr_sq : √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2 = deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 :=
    Real.sq_sqrt hv.le
  have hr3 : √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 =
      √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := by
    rw [show √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 =
      √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) * √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2 by ring,
      hr_sq]
  have hsqrt := hasDerivAt_horiz_speed hγ hv
  have hev : (fun s ↦ velPartial (appellHamelConstraint a) s (γ s) (deriv γ s) ν) =ᶠ[𝓝 t]
      fun s ↦ ![-a * deriv γ s 0 / √(deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2),
        -a * deriv γ s 1 / √(deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2), 1] ν := by
    filter_upwards [eventually_horiz_speed_pos hγ hv] with s hs
    exact velPartial_appellHamelConstraint a s (γ s) hs ν
  rw [eulerLagrange_def]; dsimp only
  rw [posPartial_appellHamelConstraint, sub_zero, hev.deriv_eq]
  fin_cases ν
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, appellHamelCurvature_apply, hr3]
    have hd0 : deriv (fun s ↦ -a * deriv γ s 0 / √(deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2)) t = _ :=
      (((hasDerivAt_coord3 hd 0).const_mul (-a)).div hsqrt hr.ne').deriv
    rw [hd0]; field_simp [hr.ne', hv.ne']; ring_nf; rw [hr_sq]; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      appellHamelCurvature_apply, hr3]
    have hd1 : deriv (fun s ↦ -a * deriv γ s 1 / √(deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2)) t = _ :=
      (((hasDerivAt_coord3 hd 1).const_mul (-a)).div hsqrt hr.ne').deriv
    rw [hd1]; field_simp [hr.ne', hv.ne']; ring_nf; rw [hr_sq]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    exact deriv_const t (1 : ℝ)

/-- Time derivative of `appellHamelConstraint a` along a `C²` curve `γ` with `0 < ẋ² + ẏ²`. -/
theorem hasDerivAt_appellHamelConstraint_along (a : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :
    HasDerivAt (fun s ↦ appellHamelConstraint a s (γ s, deriv γ s))
      (deriv (deriv γ) t 2 -
        a * ((deriv γ t 0 * deriv (deriv γ) t 0 + deriv γ t 1 * deriv (deriv γ) t 1) /
          √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2))) t :=
  (hasDerivAt_coord3 (diffAt_deriv_of_contDiffAt2 hγ) 2).sub
    ((hasDerivAt_horiz_speed hγ hv).const_mul a)

/-! ### 2. Classical Multiplier Equations, Multiplier `μ = g / (1 + a²)`, and Reduced ODEs -/

/-- Classical d'Alembert--Lagrange equations of motion for the Appell--Hamel system with `μ`. -/
def AppellHamelClassicalEq (a g : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (μ t : ℝ) : Prop :=
  deriv (deriv γ) t 0 = -(a * deriv γ t 0 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * μ ∧
  deriv (deriv γ) t 1 = -(a * deriv γ t 1 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * μ ∧
  deriv (deriv γ) t 2 = -g + μ
theorem appellHamelClassicalEq_def (a g : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (μ t : ℝ) :
    AppellHamelClassicalEq a g γ μ t =
      (deriv (deriv γ) t 0 = -(a * deriv γ t 0 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * μ ∧
       deriv (deriv γ) t 1 = -(a * deriv γ t 1 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * μ ∧
       deriv (deriv γ) t 2 = -g + μ) := by rfl
@[simp] theorem appellHamelClassicalEq_iff {a g : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {μ t : ℝ} :
    AppellHamelClassicalEq a g γ μ t ↔
      deriv (deriv γ) t 0 = -(a * deriv γ t 0 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * μ ∧
      deriv (deriv γ) t 1 = -(a * deriv γ t 1 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * μ ∧
      deriv (deriv γ) t 2 = -g + μ := by rfl

/-- Reduced multiplier-free Appell--Hamel ODEs obtained after eliminating `μ = g / (1 + a²)`. -/
def AppellHamelReducedEq (a g : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Prop :=
  deriv (deriv γ) t 0 =
    -(a * g / (1 + a ^ 2)) * (deriv γ t 0 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) ∧
  deriv (deriv γ) t 1 =
    -(a * g / (1 + a ^ 2)) * (deriv γ t 1 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) ∧
  deriv (deriv γ) t 2 = -(a ^ 2 * g) / (1 + a ^ 2)
theorem appellHamelReducedEq_def (a g : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    AppellHamelReducedEq a g γ t =
      (deriv (deriv γ) t 0 =
        -(a * g / (1 + a ^ 2)) * (deriv γ t 0 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) ∧
       deriv (deriv γ) t 1 =
        -(a * g / (1 + a ^ 2)) * (deriv γ t 1 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) ∧
       deriv (deriv γ) t 2 = -(a ^ 2 * g) / (1 + a ^ 2)) := by rfl
@[simp] theorem appellHamelReducedEq_iff {a g : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    AppellHamelReducedEq a g γ t ↔
      deriv (deriv γ) t 0 =
        -(a * g / (1 + a ^ 2)) * (deriv γ t 0 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) ∧
      deriv (deriv γ) t 1 =
        -(a * g / (1 + a ^ 2)) * (deriv γ t 1 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) ∧
      deriv (deriv γ) t 2 = -(a ^ 2 * g) / (1 + a ^ 2) := by rfl

/-- Equivalence between `E_ν L₀ = μ ∂L₁/∂v_ν` (and the d'Alembert--Lagrange principle) and
`AppellHamelClassicalEq` on `0 < ẋ² + ẏ²`. -/
theorem dAlembertLagrange_iff_appellHamelClassicalEq (a g : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :
    (∀ μ : Fin 1 → ℝ,
      (∀ ν : Fin 3, eulerLagrange (appellHamelLagrangian g) γ t ν =
        ∑ α : Fin 1,
          μ α * velPartial ((fun _ : Fin 1 ↦ appellHamelConstraint a) α) t (γ t) (deriv γ t) ν) ↔
      AppellHamelClassicalEq a g γ (μ 0) t) ∧
    ((∀ w : EuclideanSpace ℝ (Fin 3),
        ChetaevCondition (fun _ : Fin 1 ↦ appellHamelConstraint a) t (γ t) (deriv γ t) w →
          ∑ j : Fin 3, eulerLagrange (appellHamelLagrangian g) γ t j * w j = 0) ↔
      ∃ μ : ℝ, AppellHamelClassicalEq a g γ μ t) := by
  have hcoord (μ : ℝ) :
      (∀ ν : Fin 3, eulerLagrange (appellHamelLagrangian g) γ t ν =
        μ * velPartial (appellHamelConstraint a) t (γ t) (deriv γ t) ν) ↔
      AppellHamelClassicalEq a g γ μ t := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.isValue, eulerLagrange_appellHamelLagrangian g hγ,
      velPartial_appellHamelConstraint a t (γ t) hv, appellHamelClassicalEq_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linear_combination h0, by linear_combination h1, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linear_combination h0, by linear_combination h1, by linarith⟩⟩
  refine ⟨fun μ ↦ by simpa only [Fin.sum_univ_one] using hcoord (μ 0), ?_⟩
  rw [dAlembertLagrange_iff_multipliers_at (appellHamelLagrangian g)
    (fun _ : Fin 1 ↦ appellHamelConstraint a) γ t]
  exact ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ 0, (hcoord (μ 0)).mp fun ν ↦ by simpa only [Fin.sum_univ_one] using hμ ν⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨fun _ ↦ μ, fun ν ↦ by
      have hm := (hcoord μ).mpr hμ ν; simpa only [Fin.sum_univ_one] using hm⟩⟩

/-- Under `AppellHamelClassicalEq a g γ μ t`, `dL₁/dt = -g + (1 + a²) μ`. -/
theorem deriv_appellHamelConstraint_of_classicalEq {a g μ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) (heq : AppellHamelClassicalEq a g γ μ t) :
    deriv (fun s ↦ appellHamelConstraint a s (γ s, deriv γ s)) t = -g + (1 + a ^ 2) * μ := by
  obtain ⟨h0, h1, h2⟩ := heq
  have hr : 0 < √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := Real.sqrt_pos.mpr hv
  rw [(hasDerivAt_appellHamelConstraint_along a hγ hv).deriv, h0, h1, h2]
  field_simp [hr.ne']; rw [Real.sq_sqrt hv.le]; ring

/-- When `dL₁/dt = 0`, `AppellHamelClassicalEq` holds iff `μ = g / (1 + a²)` and
`AppellHamelReducedEq` holds. -/
theorem appellHamelClassicalEq_iff_reducedEq_of_deriv_zero {a g μ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)
    (hd0 : deriv (fun s ↦ appellHamelConstraint a s (γ s, deriv γ s)) t = 0) :
    AppellHamelClassicalEq a g γ μ t ↔ μ = g / (1 + a ^ 2) ∧ AppellHamelReducedEq a g γ t := by
  have ha : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hrel := deriv_appellHamelConstraint_of_classicalEq hγ hv heq; rw [hd0] at hrel
    have hμ : μ = g / (1 + a ^ 2) := by rw [eq_div_iff ha]; linarith
    obtain ⟨h0, h1, h2⟩ := heq; rw [hμ] at h0 h1 h2
    exact ⟨hμ, by linear_combination h0, by linear_combination h1,
      by rw [h2]; field_simp [ha]; ring⟩
  · rintro ⟨rfl, r0, r1, r2⟩
    exact ⟨by linear_combination r0, by linear_combination r1, by rw [r2]; field_simp [ha]; ring⟩

/-- Neighborhood version: if `L₁ = 0` holds eventually near `t`, then `AppellHamelClassicalEq`
holds iff `μ = g / (1 + a²)` and `AppellHamelReducedEq` holds. -/
theorem appellHamelClassicalEq_iff_reducedEq {a g μ : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)
    (hconstr : ∀ᶠ s in 𝓝 t, appellHamelConstraint a s (γ s, deriv γ s) = 0) :
    AppellHamelClassicalEq a g γ μ t ↔ μ = g / (1 + a ^ 2) ∧ AppellHamelReducedEq a g γ t := by
  have hev : (fun s ↦ appellHamelConstraint a s (γ s, deriv γ s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := hconstr
  exact appellHamelClassicalEq_iff_reducedEq_of_deriv_zero hγ hv
    (by rw [hev.deriv_eq, deriv_const])

/-! ### 3. Second Modified Vakonomic Realization (`L₂ = arctan(ẋ/ẏ)`, `L₃ = L₀`) -/

/-- Auxiliary angular velocity function `L₂(t, x, v) = arctan(v₀ / v₁)`. -/
noncomputable def appellHamelArctanAux :
    ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun _ xv ↦ Real.arctan (xv.2 0 / xv.2 1)
theorem appellHamelArctanAux_def :
    appellHamelArctanAux = fun _ xv ↦ Real.arctan (xv.2 0 / xv.2 1) := by rfl
@[simp, grind =] theorem appellHamelArctanAux_apply (t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    appellHamelArctanAux t xv = Real.arctan (xv.2 0 / xv.2 1) := by rfl

/-- Smoothness of `appellHamelArctanAux` at any jet `(t, (x, v))` with `v₁ ≠ 0`. -/
theorem contDiffAt_appellHamelArctanAux {n : WithTop ℕ∞} {t : ℝ} {x v : EuclideanSpace ℝ (Fin 3)}
    (hv1 : v 1 ≠ 0) : ContDiffAt ℝ n (uncurry appellHamelArctanAux) (t, (x, v)) := by
  have hu (k : Fin 3) : ContDiffAt ℝ n
      (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦ p.2.2 k) (t, (x, v)) :=
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact Real.contDiff_arctan.contDiffAt.comp (t, (x, v)) ((hu 0).div (hu 1) hv1)

/-- Position partial derivatives of `appellHamelArctanAux` vanish identically. -/
theorem posPartial_appellHamelArctanAux (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    posPartial appellHamelArctanAux t x v k = 0 := by
  simp [posPartial_apply, appellHamelArctanAux_apply]

/-- Velocity partial derivatives of `appellHamelArctanAux` for `v₁ ≠ 0`. -/
theorem velPartial_appellHamelArctanAux (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {v : EuclideanSpace ℝ (Fin 3)} (hv1 : v 1 ≠ 0) (k : Fin 3) :
    velPartial appellHamelArctanAux t x v k =
      ![v 1 / (v 0 ^ 2 + v 1 ^ 2), -v 0 / (v 0 ^ 2 + v 1 ^ 2), 0] k := by
  have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by have := sq_pos_of_ne_zero hv1; positivity
  have hden : 1 + (v 0 * (v 1)⁻¹) ^ 2 ≠ 0 := by positivity
  have hinv := HasDerivAt.comp_hasFDerivAt v (hasDerivAt_inv hv1) (hasFDerivAt_coord3 1 v)
  have hmul := (hasFDerivAt_coord3 0 v).mul hinv
  have hfd0 := (HasDerivAt.comp_hasFDerivAt v (Real.hasDerivAt_arctan (v 0 * (v 1)⁻¹)) hmul).fderiv
  have hfd : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 3) ↦ Real.arctan (u 0 * (u 1)⁻¹)) v = _ := hfd0
  rw [velPartial_apply]; simp_rw [appellHamelArctanAux_apply, div_eq_mul_inv]; rw [hfd]
  fin_cases k <;> simp [EuclideanSpace.single] <;> field_simp [hv1, hv_pos.ne', hden] <;> ring

/-- Euler--Lagrange derivative of `appellHamelArctanAux` along a `C²` curve `γ` with `ẏ ≠ 0`. -/
theorem eulerLagrange_appellHamelArctanAux {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hv1 : deriv γ t 1 ≠ 0) (ν : Fin 3) :
    eulerLagrange appellHamelArctanAux γ t ν =
      ![(deriv (deriv γ) t 1 * (deriv γ t 0 ^ 2 - deriv γ t 1 ^ 2) -
          2 * deriv γ t 0 * deriv γ t 1 * deriv (deriv γ) t 0) /
          (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2,
        (deriv (deriv γ) t 0 * (deriv γ t 0 ^ 2 - deriv γ t 1 ^ 2) +
          2 * deriv γ t 0 * deriv γ t 1 * deriv (deriv γ) t 1) /
          (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2, 0] ν := by
  have hd := diffAt_deriv_of_contDiffAt2 hγ
  have hv_pos : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
    have := sq_pos_of_ne_zero hv1; positivity
  have hc1 := (EuclideanSpace.proj (1 : Fin 3)).continuous.continuousAt.comp
    (contAt_deriv_of_contDiffAt2 hγ)
  have hev : (fun s ↦ velPartial appellHamelArctanAux s (γ s) (deriv γ s) ν) =ᶠ[𝓝 t]
      fun s ↦ ![deriv γ s 1 / (deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2),
        -deriv γ s 0 / (deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2), 0] ν := by
    filter_upwards [hc1.eventually_ne hv1] with s hs
    exact velPartial_appellHamelArctanAux s (γ s) hs ν
  have hr2 : HasDerivAt (fun s ↦ deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2)
      (2 * deriv γ t 0 * deriv (deriv γ) t 0 + 2 * deriv γ t 1 * deriv (deriv γ) t 1) t :=
    (hasDerivAt_coord3_sq hd 0).add (hasDerivAt_coord3_sq hd 1)
  rw [eulerLagrange_def]; dsimp only
  rw [posPartial_appellHamelArctanAux, sub_zero, hev.deriv_eq]
  fin_cases ν
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    change deriv ((fun s ↦ deriv γ s 1) / fun s ↦ deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2) t = _
    rw [((hasDerivAt_coord3 hd 1).div hr2 hv_pos.ne').deriv]; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    change deriv ((-fun s ↦ deriv γ s 0) / fun s ↦ deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2) t = _
    rw [((hasDerivAt_coord3 hd 0).neg.div hr2 hv_pos.ne').deriv]; dsimp only [Pi.neg_apply]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, deriv_const]

/-- Family `(L₁, L₂, L₃) = (ż - a √(ẋ² + ẏ²), arctan(ẋ/ẏ), L₀)` for the second realization. -/
noncomputable def appellHamelFamilyTwo (a g : ℝ) :
    Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
  ![appellHamelConstraint a, appellHamelArctanAux, appellHamelLagrangian g]
theorem appellHamelFamilyTwo_def (a g : ℝ) : appellHamelFamilyTwo a g =
    ![appellHamelConstraint a, appellHamelArctanAux, appellHamelLagrangian g] := by rfl
@[simp, grind =] theorem appellHamelFamilyTwo_apply (a g : ℝ) (i : Fin 3) :
    appellHamelFamilyTwo a g i =
      ![appellHamelConstraint a, appellHamelArctanAux, appellHamelLagrangian g] i := by rfl

/-- Explicit velocity Jacobian `W₂` of `appellHamelFamilyTwo a g` at `(t, x, v)` with `v₁ ≠ 0`. -/
theorem velocityJacobian_appellHamelFamilyTwo (a g t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {v : EuclideanSpace ℝ (Fin 3)} (hv1 : v 1 ≠ 0) :
    velocityJacobian (appellHamelFamilyTwo a g) t x v =
      Matrix.of ![![-a * v 0 / √(v 0 ^ 2 + v 1 ^ 2), -a * v 1 / √(v 0 ^ 2 + v 1 ^ 2), 1],
        ![v 1 / (v 0 ^ 2 + v 1 ^ 2), -v 0 / (v 0 ^ 2 + v 1 ^ 2), 0], ![v 0, v 1, v 2] ] := by
  have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by have := sq_pos_of_ne_zero hv1; positivity
  ext i j; rw [velocityJacobian_apply, appellHamelFamilyTwo_apply]
  fin_cases i
  · exact velPartial_appellHamelConstraint a t x hv_pos j
  · exact velPartial_appellHamelArctanAux t x hv1 j
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, velPartial_appellHamelLagrangian]
    fin_cases j <;> simp

/-- Determinant of `W₂`: `det W₂ = 1 + a v₂ / √(v₀² + v₁²)` whenever `v₁ ≠ 0`. -/
theorem det_velocityJacobian_appellHamelFamilyTwo (a g t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {v : EuclideanSpace ℝ (Fin 3)} (hv1 : v 1 ≠ 0) :
    (velocityJacobian (appellHamelFamilyTwo a g) t x v).det =
      1 + a * v 2 / √(v 0 ^ 2 + v 1 ^ 2) := by
  have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by have := sq_pos_of_ne_zero hv1; positivity
  have hr : 0 < √(v 0 ^ 2 + v 1 ^ 2) := Real.sqrt_pos.mpr hv_pos
  rw [velocityJacobian_appellHamelFamilyTwo a g t x hv1, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp [hr.ne', hv_pos.ne']; ring

/-- On `L₁(t, x, v) = 0` with `v₁ ≠ 0`, `det W₂ = 1 + a²`. -/
theorem det_velocityJacobian_appellHamelFamilyTwo_of_constraint (a g t : ℝ)
    {x v : EuclideanSpace ℝ (Fin 3)} (hv1 : v 1 ≠ 0)
    (hconstr : appellHamelConstraint a t (x, v) = 0) :
    (velocityJacobian (appellHamelFamilyTwo a g) t x v).det = 1 + a ^ 2 := by
  have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by have := sq_pos_of_ne_zero hv1; positivity
  have hr : 0 < √(v 0 ^ 2 + v 1 ^ 2) := Real.sqrt_pos.mpr hv_pos
  rw [det_velocityJacobian_appellHamelFamilyTwo a g t x hv1, sub_eq_zero.mp hconstr]
  field_simp [hr.ne']

/-- Explicit inverse `W₂⁻¹` on `L₁(t, x, v) = 0` (`v₁ ≠ 0`). -/
theorem inv_velocityJacobian_appellHamelFamilyTwo_of_constraint (a g t : ℝ)
    {x v : EuclideanSpace ℝ (Fin 3)} (hv1 : v 1 ≠ 0)
    (hconstr : appellHamelConstraint a t (x, v) = 0) :
    (velocityJacobian (appellHamelFamilyTwo a g) t x v)⁻¹ =
      Matrix.of
        ![![-a * v 0 / (√(v 0 ^ 2 + v 1 ^ 2) * (1 + a ^ 2)), v 1,
            v 0 / ((v 0 ^ 2 + v 1 ^ 2) * (1 + a ^ 2))],
          ![-a * v 1 / (√(v 0 ^ 2 + v 1 ^ 2) * (1 + a ^ 2)), -v 0,
            v 1 / ((v 0 ^ 2 + v 1 ^ 2) * (1 + a ^ 2))],
          ![1 / (1 + a ^ 2), 0, a / (√(v 0 ^ 2 + v 1 ^ 2) * (1 + a ^ 2))] ] := by
  have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by have := sq_pos_of_ne_zero hv1; positivity
  have hr : 0 < √(v 0 ^ 2 + v 1 ^ 2) := Real.sqrt_pos.mpr hv_pos
  have ha : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
  refine Matrix.inv_eq_right_inv ?_
  rw [velocityJacobian_appellHamelFamilyTwo a g t x hv1, sub_eq_zero.mp hconstr]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hr.ne', hv_pos.ne', ha] <;> (try rw [Real.sq_sqrt hv_pos.le]) <;> ring

/-- Explicit matrix `Ω₂` (`eulerLagrangeMatrixZeroLast`) for `appellHamelFamilyTwo a g`. -/
theorem eulerLagrangeMatrixZeroLast_appellHamelFamilyTwo (a g : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (hv1 : deriv γ t 1 ≠ 0) :
    eulerLagrangeMatrixZeroLast (appellHamelFamilyTwo a g) γ t =
      Matrix.of
        ![![deriv γ t 1 * appellHamelCurvature a γ t,
            -deriv γ t 0 * appellHamelCurvature a γ t, 0],
          ![(deriv (deriv γ) t 1 * (deriv γ t 0 ^ 2 - deriv γ t 1 ^ 2) -
              2 * deriv γ t 0 * deriv γ t 1 * deriv (deriv γ) t 0) /
              (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2,
            (deriv (deriv γ) t 0 * (deriv γ t 0 ^ 2 - deriv γ t 1 ^ 2) +
              2 * deriv γ t 0 * deriv γ t 1 * deriv (deriv γ) t 1) /
              (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2, 0], ![0, 0, 0] ] := by
  have hv_pos : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
    have := sq_pos_of_ne_zero hv1; positivity
  ext i j; rw [eulerLagrangeMatrixZeroLast_apply, appellHamelFamilyTwo_apply]
  fin_cases i <;> fin_cases j <;> simp [eulerLagrange_appellHamelConstraint a hγ hv_pos,
    eulerLagrange_appellHamelArctanAux hγ hv1]

/-- Exact transpositional matrix `A|_{L₁=0} = W₂⁻¹ Ω₂` of the second Appell--Hamel realization. -/
noncomputable def appellHamelMatrixTwoOnConstraint (a : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let vx := deriv γ t 0; let vy := deriv γ t 1
  let ax := deriv (deriv γ) t 0; let ay := deriv (deriv γ) t 1; let r2 := vx ^ 2 + vy ^ 2
  Matrix.of ![![vy * ((vx ^ 2 - (1 + a ^ 2) * vy ^ 2) * ay - (2 + a ^ 2) * vx * vy * ax) /
      ((1 + a ^ 2) * r2 ^ 2), (vy * (vx ^ 2 - (1 + a ^ 2) * vy ^ 2) * ax +
      vx * (a ^ 2 * vx ^ 2 + 2 * (1 + a ^ 2) * vy ^ 2) * ay) / ((1 + a ^ 2) * r2 ^ 2), 0],
    ![(vy * (a ^ 2 * vy ^ 2 + 2 * (1 + a ^ 2) * vx ^ 2) * ax -
      vx * ((1 + a ^ 2) * vx ^ 2 - vy ^ 2) * ay) / ((1 + a ^ 2) * r2 ^ 2),
      -vx * (((1 + a ^ 2) * vx ^ 2 - vy ^ 2) * ax + (2 + a ^ 2) * vx * vy * ay) /
      ((1 + a ^ 2) * r2 ^ 2), 0],
    ![a * vy * (vx * ay - vy * ax) / ((1 + a ^ 2) * √r2 ^ 3),
      -a * vx * (vx * ay - vy * ax) / ((1 + a ^ 2) * √r2 ^ 3), 0] ]
theorem appellHamelMatrixTwoOnConstraint_def (a : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : appellHamelMatrixTwoOnConstraint a γ t =
      let vx := deriv γ t 0; let vy := deriv γ t 1
      let ax := deriv (deriv γ) t 0; let ay := deriv (deriv γ) t 1; let r2 := vx ^ 2 + vy ^ 2
      Matrix.of ![![vy * ((vx ^ 2 - (1 + a ^ 2) * vy ^ 2) * ay - (2 + a ^ 2) * vx * vy * ax) /
          ((1 + a ^ 2) * r2 ^ 2), (vy * (vx ^ 2 - (1 + a ^ 2) * vy ^ 2) * ax +
          vx * (a ^ 2 * vx ^ 2 + 2 * (1 + a ^ 2) * vy ^ 2) * ay) / ((1 + a ^ 2) * r2 ^ 2), 0],
        ![(vy * (a ^ 2 * vy ^ 2 + 2 * (1 + a ^ 2) * vx ^ 2) * ax -
          vx * ((1 + a ^ 2) * vx ^ 2 - vy ^ 2) * ay) / ((1 + a ^ 2) * r2 ^ 2),
          -vx * (((1 + a ^ 2) * vx ^ 2 - vy ^ 2) * ax + (2 + a ^ 2) * vx * vy * ay) /
          ((1 + a ^ 2) * r2 ^ 2), 0],
        ![a * vy * (vx * ay - vy * ax) / ((1 + a ^ 2) * √r2 ^ 3),
          -a * vx * (vx * ay - vy * ax) / ((1 + a ^ 2) * √r2 ^ 3), 0] ] := by rfl
@[simp, grind =] theorem appellHamelMatrixTwoOnConstraint_apply (a : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) :
    appellHamelMatrixTwoOnConstraint a γ t i j =
      (let vx := deriv γ t 0; let vy := deriv γ t 1
       let ax := deriv (deriv γ) t 0; let ay := deriv (deriv γ) t 1; let r2 := vx ^ 2 + vy ^ 2
       ![![vy * ((vx ^ 2 - (1 + a ^ 2) * vy ^ 2) * ay - (2 + a ^ 2) * vx * vy * ax) /
           ((1 + a ^ 2) * r2 ^ 2), (vy * (vx ^ 2 - (1 + a ^ 2) * vy ^ 2) * ax +
           vx * (a ^ 2 * vx ^ 2 + 2 * (1 + a ^ 2) * vy ^ 2) * ay) / ((1 + a ^ 2) * r2 ^ 2), 0],
         ![(vy * (a ^ 2 * vy ^ 2 + 2 * (1 + a ^ 2) * vx ^ 2) * ax -
           vx * ((1 + a ^ 2) * vx ^ 2 - vy ^ 2) * ay) / ((1 + a ^ 2) * r2 ^ 2),
           -vx * (((1 + a ^ 2) * vx ^ 2 - vy ^ 2) * ax + (2 + a ^ 2) * vx * vy * ay) /
           ((1 + a ^ 2) * r2 ^ 2), 0],
         ![a * vy * (vx * ay - vy * ax) / ((1 + a ^ 2) * √r2 ^ 3),
           -a * vx * (vx * ay - vy * ax) / ((1 + a ^ 2) * √r2 ^ 3), 0] ] i j) := by rfl

/-- Exact identity `W₂⁻¹ * Ω₂ = appellHamelMatrixTwoOnConstraint a γ t` on `L₁ = 0` (`ẏ ≠ 0`) and
vertical transpositional formula `(A *ᵥ w) 2`. -/
theorem inv_mul_zeroLast_appellHamelFamilyTwo_of_constraint (a g : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hv1 : deriv γ t 1 ≠ 0) (hconstr : appellHamelConstraint a t (γ t, deriv γ t) = 0) :
    (velocityJacobian (appellHamelFamilyTwo a g) t (γ t) (deriv γ t))⁻¹ *
        eulerLagrangeMatrixZeroLast (appellHamelFamilyTwo a g) γ t =
      appellHamelMatrixTwoOnConstraint a γ t ∧
    (∀ w : Fin 3 → ℝ, (appellHamelMatrixTwoOnConstraint a γ t *ᵥ w) 2 =
      a * (deriv γ t 1 * deriv (deriv γ) t 0 - deriv γ t 0 * deriv (deriv γ) t 1) *
        (deriv γ t 0 * w 1 - deriv γ t 1 * w 0) /
        ((1 + a ^ 2) * √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3)) := by
  have hv_pos : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
    have := sq_pos_of_ne_zero hv1; positivity
  have hr : 0 < √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := Real.sqrt_pos.mpr hv_pos
  have hr3 : √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 =
      √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := by
    rw [show √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 =
      √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) * √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2 by ring,
      Real.sq_sqrt hv_pos.le]
  have ha : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [inv_velocityJacobian_appellHamelFamilyTwo_of_constraint a g t hv1 hconstr,
      eulerLagrangeMatrixZeroLast_appellHamelFamilyTwo a g hγ hv1]
    ext i j; rw [appellHamelMatrixTwoOnConstraint_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, appellHamelCurvature_apply, hr3] <;>
      field_simp [hr.ne', hv_pos.ne', ha] <;> ring_nf <;> rw [Real.sq_sqrt (by positivity)] <;> ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      appellHamelMatrixTwoOnConstraint_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

private noncomputable def appellHamelHelix (a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t, a * t]
private lemma contDiff_appellHamelHelix (a : ℝ) : ContDiff ℝ 2 (appellHamelHelix a) :=
  contDiff_toLp_vec3 Real.contDiff_cos Real.contDiff_sin (contDiff_const.mul contDiff_id)
private lemma deriv_appellHamelHelix (a : ℝ) :
    deriv (appellHamelHelix a) = fun t ↦ WithLp.toLp 2 ![-Real.sin t, Real.cos t, a] :=
  funext fun t ↦ (hasDerivAt_toLp_vec3 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
    (by simpa using (hasDerivAt_id t).const_mul a)).deriv
private lemma deriv2_appellHamelHelix (a t : ℝ) :
    deriv (deriv (appellHamelHelix a)) t = WithLp.toLp 2 ![-Real.cos t, -Real.sin t, 0] := by
  rw [deriv_appellHamelHelix]
  exact (hasDerivAt_toLp_vec3 (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)
    (hasDerivAt_const t a)).deriv
private lemma appellHamelConstraint_helix (a t : ℝ) :
    appellHamelConstraint a t (appellHamelHelix a t, deriv (appellHamelHelix a) t) = 0 := by
  simp [appellHamelConstraint_apply, deriv_appellHamelHelix, Real.sin_sq_add_cos_sq]

/-- Smooth admissible helix witness (`a = 1, g = 1`, `L₁ = 0`, `ẏ(0) = 1 ≠ 0`) demonstrating the
entry discrepancies between `W₂⁻¹ * Ω₂` and the displayed `A|_{L₁=0}` as well as a non-zero
horizontal transpositional defect. -/
theorem appellHamel_printed_matrix_two_counterexample :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 2 γ ∧ (∀ t : ℝ, appellHamelConstraint 1 t (γ t, deriv γ t) = 0) ∧
      deriv γ 0 1 ≠ 0 ∧ 0 < deriv γ 0 0 ^ 2 + deriv γ 0 1 ^ 2 ∧
      (let vx := deriv γ 0 0; let vy := deriv γ 0 1
       let ax := deriv (deriv γ) 0 0; let ay := deriv (deriv γ) 0 1
       let Atrue := (velocityJacobian (appellHamelFamilyTwo 1 1) 0 (γ 0) (deriv γ 0))⁻¹ *
         eulerLagrangeMatrixZeroLast (appellHamelFamilyTwo 1 1) γ 0
       Atrue 0 1 ≠ ((1 ^ 2 * vx ^ 2 + (1 ^ 2 + 1) * (vy ^ 2 + vx ^ 2) ^ 2) * vy * ax -
         1 ^ 2 * vx ^ 3 * ay) / ((1 + 1 ^ 2) * (vx ^ 2 + vy ^ 2) ^ 2) ∧
       Atrue 2 0 ≠ vy * 1 * (vy * ax - vx * ay) / ((1 + 1 ^ 2) * √(vx ^ 2 + vy ^ 2) ^ 3) ∧
       (Atrue *ᵥ ![0, 1, 0]) 0 ≠ 0) := by
  refine ⟨appellHamelHelix 1, contDiff_appellHamelHelix 1, appellHamelConstraint_helix 1,
    by simp [deriv_appellHamelHelix], by simp [deriv_appellHamelHelix], ?_⟩
  have hγ0 : ContDiffAt ℝ 2 (appellHamelHelix 1) 0 := (contDiff_appellHamelHelix 1).contDiffAt
  have hv1 : deriv (appellHamelHelix 1) 0 1 ≠ 0 := by simp [deriv_appellHamelHelix]
  dsimp only
  rw [(inv_mul_zeroLast_appellHamelFamilyTwo_of_constraint 1 1 hγ0 hv1
    (appellHamelConstraint_helix 1 0)).1]
  refine ⟨?_, ?_, ?_⟩
  · rw [appellHamelMatrixTwoOnConstraint_apply,
    deriv2_appellHamelHelix]; simp [deriv_appellHamelHelix]; norm_num
  · rw [appellHamelMatrixTwoOnConstraint_apply,
    deriv2_appellHamelHelix]; simp [deriv_appellHamelHelix]; norm_num
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    appellHamelMatrixTwoOnConstraint_apply, deriv2_appellHamelHelix]
    simp [deriv_appellHamelHelix]

/-- Complete second modified vakonomic realization for the Appell--Hamel system
(`L₂ = arctan(ẋ/ẏ)`, `L₃ = L₀`): on `L₁ = 0` (`ẏ ≠ 0`), `det W₂ = 1 + a²`, `A(t) = W₂⁻¹ Ω₂`,
`D_ν L₀ = E_ν L₀`, the modified equations coincide with `AppellHamelClassicalEq`, and the closed
extended Lagrangian and transpositional relations hold. -/
theorem appellHamel_realization_two (a g : ℝ) {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {lam : Fin 1 → ℝ → ℝ} {lam0 : Fin 3 → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hlam0 : lam0 2 = 0) (hγ : ContDiffAt ℝ 2 γ t) (hv1 : deriv γ t 1 ≠ 0)
    (hconstr : appellHamelConstraint a t (γ t, deriv γ t) = 0)
    (hWA : velocityJacobian (appellHamelFamilyTwo a g) t (γ t) (deriv γ t) * A t =
      eulerLagrangeMatrixZeroLast (appellHamelFamilyTwo a g) γ t) :
    let hMN : 1 < 3 := by omega
    let W₂ := velocityJacobian (appellHamelFamilyTwo a g) t (γ t) (deriv γ t)
    let Ω₂ := eulerLagrangeMatrixZeroLast (appellHamelFamilyTwo a g) γ t
    W₂.det = 1 + a ^ 2 ∧ A t = W₂⁻¹ * Ω₂ ∧ A t = appellHamelMatrixTwoOnConstraint a γ t ∧
    (∀ ν : Fin 3, modifiedEulerLagrange A (appellHamelLagrangian g) γ t ν =
      eulerLagrange (appellHamelLagrangian g) γ t ν) ∧
    ((∀ ν : Fin 3,
        modifiedEulerLagrange A (appellHamelLagrangian g) γ t ν =
          (∑ α : Fin 1,
            (lam α t * modifiedEulerLagrange A (appellHamelFamilyTwo a g (Fin.castLE hMN.le α))
                γ t ν +
              deriv (lam α) t *
                velPartial (appellHamelFamilyTwo a g (Fin.castLE hMN.le α)) t (γ t)
                  (deriv γ t) ν)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.1),
            lam0 j * modifiedEulerLagrange A (appellHamelFamilyTwo a g j) γ t ν) ↔
      AppellHamelClassicalEq a g γ (deriv (lam 0) t) t) ∧
    (∀ C : ℝ, ∀ xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      extendedLagrangian hMN.le (appellHamelLagrangian g) (appellHamelFamilyTwo a g)
        (fun _ s ↦ g * (s + C) / (1 + a ^ 2)) lam0 t xv =
        (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2 + xv.2 2 ^ 2) - g * xv.1 2 -
          (g * (t + C) / (1 + a ^ 2)) * (xv.2 2 - a * √(xv.2 0 ^ 2 + xv.2 1 ^ 2)) -
          lam0 1 * Real.arctan (xv.2 0 / xv.2 1)) ∧
    (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin 3),
      SatisfiesTranspositionalRel A δx δv t ↔
        ∀ j : Fin 3, transpositionalDefect δx δv t j =
          (appellHamelMatrixTwoOnConstraint a γ t *ᵥ (δx t).ofLp) j) ∧
    (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin 3),
      SatisfiesTranspositionalRel A δx δv t →
        transpositionalDefect δx δv t 2 =
          appellHamelCurvature a γ t * (deriv γ t 1 * δx t 0 - deriv γ t 0 * δx t 1) +
            (a * deriv γ t 0 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
              transpositionalDefect δx δv t 0 +
            (a * deriv γ t 1 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
              transpositionalDefect δx δv t 1) := by
  intro hMN W₂ Ω₂
  have hv_pos : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
    have := sq_pos_of_ne_zero hv1; positivity
  have hdet : W₂.det = 1 + a ^ 2 :=
    det_velocityJacobian_appellHamelFamilyTwo_of_constraint a g t hv1 hconstr
  have hW₂_unit : IsUnit W₂.det := by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by positivity)
  have hlast (i : Fin 3) (hi : i.1 + 1 = 3) : appellHamelFamilyTwo a g i =
    appellHamelLagrangian g := by
    have : i = 2 := Fin.ext (by omega); subst this; rfl
  have hlam0' (i : Fin 3) (hi : i.1 + 1 = 3) : lam0 i = 0 := by
    have : i = 2 := Fin.ext (by omega); subst this; exact hlam0
  obtain ⟨hAeq, hDL0, hEqv, hTrans⟩ := theorem_A2 hMN lam hlast hlam0' hW₂_unit hWA
  have hAmat : A t = appellHamelMatrixTwoOnConstraint a γ t :=
    hAeq.trans (inv_mul_zeroLast_appellHamelFamilyTwo_of_constraint a g hγ hv1 hconstr).1
  have hClass : (eulerLagrangeVec (appellHamelLagrangian g) γ t =
      W₂ᵀ *ᵥ padMultipliers hMN.le (fun α ↦ deriv (lam α) t)) ↔
      AppellHamelClassicalEq a g γ (deriv (lam 0) t) t := by
    rw [← ((dAlembertLagrange_iff_appellHamelClassicalEq a g hγ hv_pos).1
      (fun α ↦ deriv (lam α) t))]
    refine ⟨fun h ν ↦ ?_, fun h ↦ funext fun ν ↦ ?_⟩
    · have hν := congrFun h ν
      rw [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers hMN.le W₂, Fin.sum_univ_one] at hν
      simpa [W₂, velocityJacobian_apply, appellHamelFamilyTwo_apply] using hν
    · rw [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers hMN.le W₂, Fin.sum_univ_one]
      simpa [W₂, velocityJacobian_apply, appellHamelFamilyTwo_apply] using h ν
  refine ⟨hdet, hAeq, hAmat, hDL0, hEqv.trans hClass, fun C xv ↦ ?_,
    fun δx δv ↦ (hTrans δx δv).trans (by simp only [← hAeq, hAmat]), fun δx δv hrel ↦ ?_⟩
  · rw [extendedLagrangian_eq_of_lam0_last_eq_zero hMN hlam0']
    have hfilt : (Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.1 ∧ j.1 + 1 < 3)) = {1} := by decide
    rw [hfilt, Fin.sum_univ_one, Finset.sum_singleton]
    simp [appellHamelLagrangian_apply, appellHamelFamilyTwo_apply, appellHamelConstraint_apply,
      appellHamelArctanAux_apply]
  · have hrow0 : (W₂ *ᵥ (transpositionalDefect δx δv t).ofLp) 0 = (Ω₂ *ᵥ (δx t).ofLp) 0 := by
      rw [show (transpositionalDefect δx δv t).ofLp = A t *ᵥ (δx t).ofLp from funext fun j ↦ hrel j,
        Matrix.mulVec_mulVec, hWA]
    simp only [W₂, Ω₂, velocityJacobian_appellHamelFamilyTwo a g t (γ t) hv1,
      eulerLagrangeMatrixZeroLast_appellHamelFamilyTwo a g hγ hv1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hrow0
    linear_combination hrow0

/-! ### 4. First Modified Vakonomic Realization (`L₂ = ẏ`, `L₃ = ẋ`) and Gauge Equivalence -/

/-- Family `(L₁, L₂, L₃) = (ż - a √(ẋ² + ẏ²), ẏ, ẋ)` for the first realization. -/
noncomputable def appellHamelFamilyOne (a : ℝ) :
    Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
  ![appellHamelConstraint a, coordVelLagrangian 1, coordVelLagrangian 0]
theorem appellHamelFamilyOne_def (a : ℝ) : appellHamelFamilyOne a =
    ![appellHamelConstraint a, coordVelLagrangian 1, coordVelLagrangian 0] := by rfl
@[simp, grind =] theorem appellHamelFamilyOne_apply (a : ℝ) (i : Fin 3) :
    appellHamelFamilyOne a i =
      ![appellHamelConstraint a, coordVelLagrangian 1, coordVelLagrangian 0] i := by rfl

/-- Velocity Jacobian `W₁` of `appellHamelFamilyOne a` on `0 < v₀² + v₁²`. -/
theorem velocityJacobian_appellHamelFamilyOne (a t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < v 0 ^ 2 + v 1 ^ 2) :
    velocityJacobian (appellHamelFamilyOne a) t x v =
      Matrix.of ![![-a * v 0 / √(v 0 ^ 2 + v 1 ^ 2), -a * v 1 / √(v 0 ^ 2 + v 1 ^ 2), 1],
        ![0, 1, 0], ![1, 0, 0] ] := by
  ext i j; rw [velocityJacobian_apply, appellHamelFamilyOne_apply]
  fin_cases i
  · exact velPartial_appellHamelConstraint a t x hv j
  · have h := congrFun (congrFun (velocityJacobian_coordVelLagrangian (N := 3) t x v) 1) j
    rw [velocityJacobian_apply] at h; fin_cases j <;> simpa [Matrix.one_apply] using h
  · have h := congrFun (congrFun (velocityJacobian_coordVelLagrangian (N := 3) t x v) 0) j
    rw [velocityJacobian_apply] at h; fin_cases j <;> simpa [Matrix.one_apply] using h

/-- Determinant of `W₁` is identically `-1` everywhere on `0 < v₀² + v₁²`. -/
theorem det_velocityJacobian_appellHamelFamilyOne (a t : ℝ) {x v : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 < v 0 ^ 2 + v 1 ^ 2) : (velocityJacobian (appellHamelFamilyOne a) t x v).det = -1 := by
  rw [velocityJacobian_appellHamelFamilyOne a t x hv, Matrix.det_fin_three]; simp

/-- Explicit inverse `W₁⁻¹` on `0 < v₀² + v₁²`. -/
theorem inv_velocityJacobian_appellHamelFamilyOne (a t : ℝ) {x v : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 < v 0 ^ 2 + v 1 ^ 2) : (velocityJacobian (appellHamelFamilyOne a) t x v)⁻¹ =
      Matrix.of ![![0, 0, 1], ![0, 1, 0],
        ![1, a * v 1 / √(v 0 ^ 2 + v 1 ^ 2), a * v 0 / √(v 0 ^ 2 + v 1 ^ 2)] ] := by
  refine Matrix.inv_eq_right_inv ?_; rw [velocityJacobian_appellHamelFamilyOne a t x hv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Euler--Lagrange matrix `Ω₁` of `appellHamelFamilyOne a` on `0 < ẋ² + ẏ²`. -/
theorem eulerLagrangeMatrix_appellHamelFamilyOne (a : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :
    eulerLagrangeMatrix (appellHamelFamilyOne a) γ t =
      Matrix.of ![![deriv γ t 1 * appellHamelCurvature a γ t,
          -deriv γ t 0 * appellHamelCurvature a γ t, 0], ![0, 0, 0], ![0, 0, 0] ] := by
  have h0 := eulerLagrangeMatrix_coordVelLagrangian (N := 3) (hγ.differentiableAt two_ne_zero)
  ext i j; rw [eulerLagrangeMatrix_apply, appellHamelFamilyOne_apply]
  fin_cases i
  · exact eulerLagrange_appellHamelConstraint a hγ hv j
  · have h := congrFun (congrFun h0 1) j; rw [eulerLagrangeMatrix_apply] at h
    fin_cases j <;> simpa using h
  · have h := congrFun (congrFun h0 0) j; rw [eulerLagrangeMatrix_apply] at h
    fin_cases j <;> simpa using h

/-- Exact transpositional matrix `W₁⁻¹ * Ω₁` for the first Appell--Hamel realization. -/
theorem inv_mul_eulerLagrangeMatrix_appellHamelFamilyOne (a : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :
    (velocityJacobian (appellHamelFamilyOne a) t (γ t) (deriv γ t))⁻¹ *
        eulerLagrangeMatrix (appellHamelFamilyOne a) γ t =
      Matrix.of ![![0, 0, 0], ![0, 0, 0],
        ![deriv γ t 1 * appellHamelCurvature a γ t,
          -deriv γ t 0 * appellHamelCurvature a γ t, 0] ] := by
  rw [inv_velocityJacobian_appellHamelFamilyOne a t hv,
    eulerLagrangeMatrix_appellHamelFamilyOne a hγ hv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Acceleration-coupled equations obtained from `D_ν L₀ = λ̇ ∂L₁/∂v_ν` in the first realization. -/
def AppellHamelModifiedEq (a g : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (dlam t : ℝ) : Prop :=
  deriv (deriv γ) t 0 = -(a ^ 2 * deriv γ t 1 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
      (deriv γ t 1 * deriv (deriv γ) t 0 - deriv γ t 0 * deriv (deriv γ) t 1) -
      (a * dlam / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * deriv γ t 0 ∧
  deriv (deriv γ) t 1 = -(a ^ 2 * deriv γ t 0 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
      (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0) -
      (a * dlam / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * deriv γ t 1 ∧
  deriv (deriv γ) t 2 = -g + dlam
theorem appellHamelModifiedEq_def (a g : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (dlam t : ℝ) :
    AppellHamelModifiedEq a g γ dlam t =
      (deriv (deriv γ) t 0 = -(a ^ 2 * deriv γ t 1 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
        (deriv γ t 1 * deriv (deriv γ) t 0 - deriv γ t 0 * deriv (deriv γ) t 1) -
        (a * dlam / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * deriv γ t 0 ∧
      deriv (deriv γ) t 1 = -(a ^ 2 * deriv γ t 0 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
        (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0) -
        (a * dlam / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * deriv γ t 1 ∧
      deriv (deriv γ) t 2 = -g + dlam) := by rfl
@[simp] theorem appellHamelModifiedEq_iff
    {a g : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {dlam t : ℝ} :
    AppellHamelModifiedEq a g γ dlam t ↔
      deriv (deriv γ) t 0 = -(a ^ 2 * deriv γ t 1 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
        (deriv γ t 1 * deriv (deriv γ) t 0 - deriv γ t 0 * deriv (deriv γ) t 1) -
        (a * dlam / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * deriv γ t 0 ∧
      deriv (deriv γ) t 1 = -(a ^ 2 * deriv γ t 0 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
        (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0) -
        (a * dlam / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) * deriv γ t 1 ∧
      deriv (deriv γ) t 2 = -g + dlam := by rfl

/-- Complete first modified vakonomic realization for the Appell--Hamel system (`L₂ = ẏ`,
`L₃ = ẋ`): `det W₁ = -1`, `A(t) = W₁⁻¹ Ω₁`, `D_ν L₀ = λ̇ ∂L₁/∂v_ν ↔ AppellHamelModifiedEq` on
`L₁ = 0`, and exact transpositional and admissible-variation identities. -/
theorem appellHamel_realization_one (a g : ℝ) {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {lam : Fin 1 → ℝ → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)
    (hWA : velocityJacobian (appellHamelFamilyOne a) t (γ t) (deriv γ t) * A t =
      eulerLagrangeMatrix (appellHamelFamilyOne a) γ t) :
    let hMN : 1 ≤ 3 := by omega
    let W₁ := velocityJacobian (appellHamelFamilyOne a) t (γ t) (deriv γ t)
    let Ω₁ := eulerLagrangeMatrix (appellHamelFamilyOne a) γ t
    W₁.det = -1 ∧ A t = W₁⁻¹ * Ω₁ ∧
    A t = Matrix.of ![![0, 0, 0], ![0, 0, 0],
      ![deriv γ t 1 * appellHamelCurvature a γ t,
        -deriv γ t 0 * appellHamelCurvature a γ t, 0] ] ∧
    (appellHamelConstraint a t (γ t, deriv γ t) = 0 →
      ((∀ ν : Fin 3,
          modifiedEulerLagrange A (appellHamelLagrangian g) γ t ν =
            ∑ α : Fin 1, deriv (lam α) t *
              velPartial (appellHamelFamilyOne a (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) ↔
        AppellHamelModifiedEq a g γ (deriv (lam 0) t) t)) ∧
    (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin 3),
      SatisfiesTranspositionalRel A δx δv t ↔
        transpositionalDefect δx δv t 0 = 0 ∧ transpositionalDefect δx δv t 1 = 0 ∧
        transpositionalDefect δx δv t 2 =
          appellHamelCurvature a γ t * (deriv γ t 1 * δx t 0 - deriv γ t 0 * δx t 1)) ∧
    (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin 3),
      SatisfiesTranspositionalRel A δx δv t →
        transpositionalDefect δx δv t 2 =
          appellHamelCurvature a γ t * (deriv γ t 1 * δx t 0 - deriv γ t 0 * δx t 1) +
            (a * deriv γ t 0 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
              transpositionalDefect δx δv t 0 +
            (a * deriv γ t 1 / √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
              transpositionalDefect δx δv t 1) := by
  intro hMN W₁ Ω₁
  have hr : 0 < √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := Real.sqrt_pos.mpr hv
  have hr3 : √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 =
      √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := by
    rw [show √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 =
      √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) * √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2 by ring,
      Real.sq_sqrt hv.le]
  have hdet : W₁.det = -1 := det_velocityJacobian_appellHamelFamilyOne a t hv
  have hW₁_unit : IsUnit W₁.det := by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  obtain ⟨hAeq, _, hVec, hTrans, _⟩ :=
    theorem_A1 (L₀ := appellHamelLagrangian g) hMN lam 0 hW₁_unit hWA
  have hAmat : A t = Matrix.of ![![0, 0, 0], ![0, 0, 0],
      ![deriv γ t 1 * appellHamelCurvature a γ t,
        -deriv γ t 0 * appellHamelCurvature a γ t, 0] ] :=
    hAeq.trans (inv_mul_eulerLagrangeMatrix_appellHamelFamilyOne a hγ hv)
  have hTrans' (δx δv : ℝ → EuclideanSpace ℝ (Fin 3)) :
      SatisfiesTranspositionalRel A δx δv t ↔
        transpositionalDefect δx δv t 0 = 0 ∧ transpositionalDefect δx δv t 1 = 0 ∧
        transpositionalDefect δx δv t 2 =
          appellHamelCurvature a γ t * (deriv γ t 1 * δx t 0 - deriv γ t 0 * δx t 1) := by
    rw [hTrans δx δv, ← hAeq, hAmat, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linear_combination h0, by linear_combination h1,
        by linear_combination h2⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linear_combination h0, by linear_combination h1,
        by linear_combination h2⟩⟩
  refine ⟨hdet, hAeq, hAmat, fun hconstr ↦ hVec.trans ?_, hTrans', fun δx δv hrel ↦ ?_⟩
  · have hv2 : deriv γ t 2 = a * √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := sub_eq_zero.mp hconstr
    rw [funext_iff]; simp_rw [Pi.add_apply, transpose_mulVec_padMultipliers hMN, Fin.sum_univ_one]
    rw [inv_mul_eulerLagrangeMatrix_appellHamelFamilyOne a hγ hv,
      velocityJacobian_appellHamelFamilyOne a t (γ t) hv, velGrad_appellHamelLagrangian,
      Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      eulerLagrangeVec_apply, eulerLagrange_appellHamelLagrangian g hγ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Fin.castLE_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hv2, appellHamelCurvature_apply, appellHamelModifiedEq_iff, hr3]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;>
      exact ⟨h0.trans (by field_simp [hr.ne', hv.ne']; ring),
        h1.trans (by field_simp [hr.ne', hv.ne']; ring), by linarith⟩
  · obtain ⟨h0, h1, h2⟩ := (hTrans' δx δv).mp hrel; rw [h0, h1, h2]; ring

/-- Algebraic decoupling of `AppellHamelModifiedEq`: on `0 < ẋ² + ẏ²`, every solution satisfies
`ẋ ÿ - ẏ ẍ = 0` (`q = 0`) and `AppellHamelModifiedEq ↔ AppellHamelClassicalEq`. -/
theorem appellHamelModifiedEq_iff_classicalEq {a g dlam : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :
    (AppellHamelModifiedEq a g γ dlam t ↔ AppellHamelClassicalEq a g γ dlam t) ∧
    (AppellHamelModifiedEq a g γ dlam t →
      deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0 = 0 ∧
      appellHamelCurvature a γ t = 0) := by
  have ha : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
  have hcross (hmod : AppellHamelModifiedEq a g γ dlam t) :
      deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0 = 0 := by
    obtain ⟨h0, h1, _⟩ := hmod
    have hsub : (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0) *
        (1 + a ^ 2 * ((deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) /
          (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2))) = 0 := by
      linear_combination deriv γ t 0 * h1 - deriv γ t 1 * h0
    rw [div_self hv.ne', mul_one] at hsub; exact (mul_eq_zero.mp hsub).resolve_right ha
  refine ⟨⟨fun hmod ↦ ?_, fun hcl ↦ ?_⟩, fun hmod ↦ ⟨hcross hmod, by
    rw [appellHamelCurvature_apply, hcross hmod, mul_zero, zero_div]⟩⟩
  · have hc0 := hcross hmod
    have hc0' : deriv γ t 1 * deriv (deriv γ) t 0 - deriv γ t 0 * deriv (deriv γ) t 1 = 0 := by
      linarith
    obtain ⟨h0, h1, h2⟩ := hmod
    rw [hc0', mul_zero, zero_sub] at h0; rw [hc0, mul_zero, zero_sub] at h1
    exact ⟨by linear_combination h0, by linear_combination h1, h2⟩
  · obtain ⟨h0, h1, h2⟩ := hcl
    have hc0 : deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0 = 0 := by
      rw [h0, h1]; ring
    have hc0' : deriv γ t 1 * deriv (deriv γ) t 0 - deriv γ t 0 * deriv (deriv γ) t 1 = 0 := by
      linarith
    exact ⟨by rw [hc0', mul_zero, zero_sub, h0]; ring,
      by rw [hc0, mul_zero, zero_sub, h1]; ring, h2⟩

/-- Gauge equivalence `L ≃ L₀ - λ L₁` in the first Appell--Hamel realization. -/
theorem appellHamel_familyOne_lagrangianEquiv (a g : ℝ) (lam : Fin 1 → ℝ → ℝ)
    (lam0 : Fin 3 → ℝ) :
    let hMN : 1 ≤ 3 := by omega
    LagrangianEquiv
      (extendedLagrangian hMN (appellHamelLagrangian g) (appellHamelFamilyOne a) lam lam0)
      (extendedLagrangian hMN (appellHamelLagrangian g) (appellHamelFamilyOne a) lam 0) ∧
    (∀ C t : ℝ, ∀ xv : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      extendedLagrangian hMN (appellHamelLagrangian g) (appellHamelFamilyOne a)
        (fun _ s ↦ g * (s + C) / (1 + a ^ 2)) lam0 t xv =
        (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2 + xv.2 2 ^ 2) - g * xv.1 2 -
          (g * (t + C) / (1 + a ^ 2)) * (xv.2 2 - a * √(xv.2 0 ^ 2 + xv.2 1 ^ 2)) -
          lam0 1 * xv.2 1 - lam0 2 * xv.2 0) := by
  intro hMN
  refine ⟨extendedLagrangian_lagrangianEquiv_classical hMN (appellHamelLagrangian g)
    (appellHamelFamilyOne a) lam lam0 fun j hj ↦ ?_, fun C t xv ↦ ?_⟩
  · fin_cases j
    · simp at hj
    · exact Or.inr ⟨fun _ x ↦ x 1, (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd,
        coordVelLagrangian_eq_totalTimeDeriv 1⟩
    · exact Or.inr ⟨fun _ x ↦ x 0, (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd,
        coordVelLagrangian_eq_totalTimeDeriv 0⟩
  · rw [extendedLagrangian_def]
    have hfilt : (Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.1)) = {1, 2} := by decide
    rw [hfilt, Fin.sum_univ_one]
    simp only [Fin.isValue, Fin.castLE_zero, appellHamelLagrangian_apply,
      appellHamelFamilyOne_apply, Matrix.cons_val_zero, appellHamelConstraint_apply,
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))), Finset.sum_singleton,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      coordVelLagrangian_apply]; ring

/-! ### 5. Acceleration-Dependent Force `F₁`, Determinacy Matrix `G`, and Equivalence Corollary -/

/-- Acceleration-dependent constraint force `F₁(t) = (W₁⁻¹ Ω₁)ᵀ ∂_v L₀`. -/
noncomputable def appellHamelAccelForce (a g : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Fin 3 → ℝ :=
  ((velocityJacobian (appellHamelFamilyOne a) t (γ t) (deriv γ t))⁻¹ *
      eulerLagrangeMatrix (appellHamelFamilyOne a) γ t)ᵀ *ᵥ
    velGrad (appellHamelLagrangian g) t (γ t) (deriv γ t)
theorem appellHamelAccelForce_def (a g : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    appellHamelAccelForce a g γ t =
      ((velocityJacobian (appellHamelFamilyOne a) t (γ t) (deriv γ t))⁻¹ *
          eulerLagrangeMatrix (appellHamelFamilyOne a) γ t)ᵀ *ᵥ
        velGrad (appellHamelLagrangian g) t (γ t) (deriv γ t) := by rfl
@[simp, grind =] theorem appellHamelAccelForce_apply (a g : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ν : Fin 3) :
    appellHamelAccelForce a g γ t ν =
      (((velocityJacobian (appellHamelFamilyOne a) t (γ t) (deriv γ t))⁻¹ *
          eulerLagrangeMatrix (appellHamelFamilyOne a) γ t)ᵀ *ᵥ
        velGrad (appellHamelLagrangian g) t (γ t) (deriv γ t)) ν := by rfl

/-- Explicit coordinates of `appellHamelAccelForce` off-shell and on `L₁ = 0`. -/
theorem appellHamelAccelForce_eq_of_constraint (a g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :
    appellHamelAccelForce a g γ t = appellHamelAccelForce a 0 γ t ∧
    appellHamelAccelForce a g γ t =
      ![deriv γ t 2 * deriv γ t 1 * appellHamelCurvature a γ t,
        -deriv γ t 2 * deriv γ t 0 * appellHamelCurvature a γ t, 0] ∧
    (appellHamelConstraint a t (γ t, deriv γ t) = 0 →
      appellHamelAccelForce a g γ t =
        ![a ^ 2 * deriv γ t 1 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) *
            (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0),
          -(a ^ 2 * deriv γ t 0 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
            (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0), 0]) := by
  have hr : 0 < √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := Real.sqrt_pos.mpr hv
  have hr3 : √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 =
      √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) := by
    rw [show √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 3 =
      √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) * √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) ^ 2 by ring,
      Real.sq_sqrt hv.le]
  have hoff (g' : ℝ) : appellHamelAccelForce a g' γ t =
      ![deriv γ t 2 * deriv γ t 1 * appellHamelCurvature a γ t,
        -deriv γ t 2 * deriv γ t 0 * appellHamelCurvature a γ t, 0] := by
    ext ν; rw [appellHamelAccelForce_apply,
      inv_mul_eulerLagrangeMatrix_appellHamelFamilyOne a hγ hv, velGrad_appellHamelLagrangian]
    fin_cases ν <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  refine ⟨(hoff g).trans (hoff 0).symm, hoff g, fun hconstr ↦ ?_⟩
  rw [hoff g, sub_eq_zero.mp hconstr]; ext ν; fin_cases ν
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, appellHamelCurvature_apply, hr3]
    field_simp [hr.ne', hv.ne']
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, appellHamelCurvature_apply, hr3]
    field_simp [hr.ne', hv.ne']
  · simp

/-- Off-shell non-membership of `F₁` in `span{∂_v L₁}` whenever `a ≠ 0` and `ẋ ÿ - ẏ ẍ ≠ 0`. -/
theorem appellHamelAccelForce_not_mem_span_of_ne_zero {a g : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ha : a ≠ 0) (hγ : ContDiffAt ℝ 2 γ t)
    (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)
    (hconstr : appellHamelConstraint a t (γ t, deriv γ t) = 0)
    (hcurv : deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0 ≠ 0) :
    appellHamelAccelForce a g γ t ∉
      Submodule.span ℝ (Set.range fun α : Fin 1 ↦ fun j : Fin 3 ↦
        velocityJacobian (appellHamelFamilyOne a) t (γ t) (deriv γ t)
          (Fin.castLE (by omega : 1 ≤ 3) α) j) := by
  have hF := (appellHamelAccelForce_eq_of_constraint a g hγ hv).2.2 hconstr
  intro hmem; rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
  have hc2 := congrFun hc 2; rw [hF, Fin.sum_univ_one] at hc2
  simp only [Fin.isValue, Fin.castLE_zero, Pi.smul_apply, smul_eq_mul,
    velocityJacobian_appellHamelFamilyOne a t (γ t) hv, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one] at hc2
  have hc0 (j : Fin 3) : appellHamelAccelForce a g γ t j = 0 := by
    have hj := congrFun hc j; rw [Fin.sum_univ_one] at hj; simpa [hc2] using hj.symm
  have h0 := hc0 0; have h1 := hc0 1
  simp only [hF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsq0 : (a ^ 2 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
      (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0) ≠ 0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero 2 ha) hv.ne') hcurv
  have vy0 : deriv γ t 1 = 0 := (mul_eq_zero.mp (by linear_combination h0 :
    deriv γ t 1 * ((a ^ 2 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
      (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0)) = 0)).resolve_right
    hsq0
  have vx0 : deriv γ t 0 = 0 := (mul_eq_zero.mp (by linear_combination -h1 :
    deriv γ t 0 * ((a ^ 2 / (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
      (deriv γ t 0 * deriv (deriv γ) t 1 - deriv γ t 1 * deriv (deriv γ) t 0)) = 0)).resolve_right
    hsq0
  rw [vx0, vy0] at hv; norm_num at hv

/-- Smooth admissible helix witness showing `appellHamelAccelForce 1 1 γ 0 = (1, 0, 0)` whereas
the coordinate-swapped formula evaluates to `(0, 1, 0) ≠ (1, 0, 0)`. -/
theorem appellHamel_printed_accelForce_counterexample :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 2 γ ∧ (∀ t : ℝ, appellHamelConstraint 1 t (γ t, deriv γ t) = 0) ∧
      0 < deriv γ 0 0 ^ 2 + deriv γ 0 1 ^ 2 ∧ appellHamelAccelForce 1 1 γ 0 = ![1, 0, 0] ∧
      appellHamelAccelForce 1 1 γ 0 ≠
        ![-(1 ^ 2 * deriv γ 0 0 / (deriv γ 0 0 ^ 2 + deriv γ 0 1 ^ 2)) *
            (deriv γ 0 0 * deriv (deriv γ) 0 1 - deriv γ 0 1 * deriv (deriv γ) 0 0),
          1 ^ 2 * deriv γ 0 1 / (deriv γ 0 0 ^ 2 + deriv γ 0 1 ^ 2) *
            (deriv γ 0 0 * deriv (deriv γ) 0 1 - deriv γ 0 1 * deriv (deriv γ) 0 0), 0] := by
  have hγ0 : ContDiffAt ℝ 2 (appellHamelHelix 1) 0 := (contDiff_appellHamelHelix 1).contDiffAt
  have hv : 0 < deriv (appellHamelHelix 1) 0 0 ^ 2 + deriv (appellHamelHelix 1) 0 1 ^ 2 := by
    simp [deriv_appellHamelHelix]
  have hF := (appellHamelAccelForce_eq_of_constraint 1 1 hγ0 hv).2.2
    (appellHamelConstraint_helix 1 0)
  refine ⟨appellHamelHelix 1, contDiff_appellHamelHelix 1, appellHamelConstraint_helix 1, hv, ?_,
    fun heq ↦ ?_⟩
  · rw [hF, deriv2_appellHamelHelix]; ext k; fin_cases k <;> simp [deriv_appellHamelHelix]
  · have h0 := congrFun (hF.symm.trans heq) 0
    rw [deriv2_appellHamelHelix] at h0; simp [deriv_appellHamelHelix] at h0

/-- The `3 × 3` determinacy matrix `G` multiplying `(ẍ, ÿ, z̈)` in `G ẍ + f = 0`. -/
noncomputable def appellHamelDeterminacyMatrix (a : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r2 := v 0 ^ 2 + v 1 ^ 2
  Matrix.of ![![1 + a ^ 2 * v 1 ^ 2 / r2, -(a ^ 2 * v 0 * v 1) / r2, 0],
    ![-(a ^ 2 * v 0 * v 1) / r2, 1 + a ^ 2 * v 0 ^ 2 / r2, 0], ![0, 0, 1] ]
theorem appellHamelDeterminacyMatrix_def (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    appellHamelDeterminacyMatrix a v =
      let r2 := v 0 ^ 2 + v 1 ^ 2
      Matrix.of ![![1 + a ^ 2 * v 1 ^ 2 / r2, -(a ^ 2 * v 0 * v 1) / r2, 0],
        ![-(a ^ 2 * v 0 * v 1) / r2, 1 + a ^ 2 * v 0 ^ 2 / r2, 0], ![0, 0, 1] ] := by rfl
@[simp, grind =] theorem appellHamelDeterminacyMatrix_apply (a : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    appellHamelDeterminacyMatrix a v i j =
      (let r2 := v 0 ^ 2 + v 1 ^ 2
       ![![1 + a ^ 2 * v 1 ^ 2 / r2, -(a ^ 2 * v 0 * v 1) / r2, 0],
         ![-(a ^ 2 * v 0 * v 1) / r2, 1 + a ^ 2 * v 0 ^ 2 / r2, 0], ![0, 0, 1] ] i j) := by rfl

/-- Force offset vector `f(v, dlam) = ((a v₀ / r) dlam, (a v₁ / r) dlam, g - dlam)`. -/
noncomputable def appellHamelForceOffset (a g dlam : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![(a * v 0 / √(v 0 ^ 2 + v 1 ^ 2)) * dlam, (a * v 1 / √(v 0 ^ 2 + v 1 ^ 2)) * dlam, g - dlam]
theorem appellHamelForceOffset_def (a g dlam : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    appellHamelForceOffset a g dlam v =
      ![(a * v 0 / √(v 0 ^ 2 + v 1 ^ 2)) * dlam,
        (a * v 1 / √(v 0 ^ 2 + v 1 ^ 2)) * dlam, g - dlam] := by rfl
@[simp, grind =] theorem appellHamelForceOffset_apply (a g dlam : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    appellHamelForceOffset a g dlam v k =
      ![(a * v 0 / √(v 0 ^ 2 + v 1 ^ 2)) * dlam,
        (a * v 1 / √(v 0 ^ 2 + v 1 ^ 2)) * dlam, g - dlam] k := by rfl

/-- Principle of determinacy: `det G = 1 + a² > 0` on `0 < v₀² + v₁²`. -/
theorem det_appellHamelDeterminacyMatrix (a : ℝ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 < v 0 ^ 2 + v 1 ^ 2) :
    (appellHamelDeterminacyMatrix a v).det = 1 + a ^ 2 ∧
    0 < (appellHamelDeterminacyMatrix a v).det ∧
    IsUnit (appellHamelDeterminacyMatrix a v).det := by
  have hdet : (appellHamelDeterminacyMatrix a v).det = 1 + a ^ 2 := by
    rw [appellHamelDeterminacyMatrix_def, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hv.ne']; ring
  exact ⟨hdet, by rw [hdet]; positivity,
    by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by positivity)⟩

/-- Equivalence between `G ẍ + f = 0`, `ẍ = -G⁻¹ f`, `AppellHamelModifiedEq`, and
`AppellHamelClassicalEq` on `0 < ẋ² + ẏ²`. -/
theorem appellHamelDeterminacy_iff_modifiedEq (a g dlam : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) :
    let G := appellHamelDeterminacyMatrix a (deriv γ t)
    let f := appellHamelForceOffset a g dlam (deriv γ t)
    let acc : Fin 3 → ℝ := fun k ↦ deriv (deriv γ) t k
    (G *ᵥ acc + f = 0 ↔ AppellHamelModifiedEq a g γ dlam t) ∧
    (G *ᵥ acc + f = 0 ↔ acc = -(G⁻¹ *ᵥ f)) ∧
    (G *ᵥ acc + f = 0 ↔ AppellHamelClassicalEq a g γ dlam t) := by
  intro G f acc
  have hunit : IsUnit G.det := (det_appellHamelDeterminacyMatrix a hv).2.2
  have hiff1 : G *ᵥ acc + f = 0 ↔ AppellHamelModifiedEq a g γ dlam t := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, G, f, acc,
      appellHamelDeterminacyMatrix_apply, appellHamelForceOffset_apply, appellHamelModifiedEq_iff,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linear_combination h0, by linear_combination h1, by linarith⟩,
      fun ⟨h0, h1, h2⟩ ↦ ⟨by linear_combination h0, by linear_combination h1, by linarith⟩⟩
  have hiff2 : G *ᵥ acc + f = 0 ↔ acc = -(G⁻¹ *ᵥ f) :=
    ⟨fun h ↦ by calc acc = 1 *ᵥ acc := (Matrix.one_mulVec _).symm
        _ = (G⁻¹ * G) *ᵥ acc := by rw [Matrix.nonsing_inv_mul G hunit]
        _ = G⁻¹ *ᵥ (G *ᵥ acc) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = -(G⁻¹ *ᵥ f) := by rw [eq_neg_of_add_eq_zero_left h, Matrix.mulVec_neg],
     fun h ↦ by rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hunit,
        Matrix.one_mulVec, neg_add_cancel]⟩
  exact ⟨hiff1, hiff2, hiff1.trans (appellHamelModifiedEq_iff_classicalEq hv).1⟩

/-- **Corollary 20 (Appell--Hamel equivalence, Eq. (42), `main.tex:1855--1863`, pointwise).**
Along any `C²` curve `γ` with `L₁ = 0` and `0 < ẋ² + ẏ²`, the first modified vakonomic equation
(`W₁ A₁ = Ω₁`), the classical multiplier equation, and (when `ẏ ≠ 0`) the second modified equation
(`modifiedEulerLagrange A₂`, with `W₂ A₂ = Ω₂`) are equivalent. -/
theorem appellHamel_equivalence_pointwise (a g : ℝ) {A₁ A₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)
    (hconstr : appellHamelConstraint a t (γ t, deriv γ t) = 0)
    (hWA₁ : velocityJacobian (appellHamelFamilyOne a) t (γ t) (deriv γ t) * A₁ t =
      eulerLagrangeMatrix (appellHamelFamilyOne a) γ t) :
    let hMN : 1 ≤ 3 := by omega
    ((∃ dlam : Fin 1 → ℝ, ∀ ν : Fin 3, modifiedEulerLagrange A₁ (appellHamelLagrangian g) γ t ν =
        ∑ α : Fin 1, dlam α * velPartial (appellHamelFamilyOne a (Fin.castLE hMN α))
          t (γ t) (deriv γ t) ν) ↔
      (∃ μ : Fin 1 → ℝ, ∀ ν : Fin 3, eulerLagrange (appellHamelLagrangian g) γ t ν =
        ∑ α : Fin 1, μ α * velPartial ((fun _ : Fin 1 ↦ appellHamelConstraint a) α)
          t (γ t) (deriv γ t) ν)) ∧
    (deriv γ t 1 ≠ 0 → velocityJacobian (appellHamelFamilyTwo a g) t (γ t) (deriv γ t) *
        A₂ t = eulerLagrangeMatrixZeroLast (appellHamelFamilyTwo a g) γ t →
      ((∃ dlam : Fin 1 → ℝ, ∀ ν : Fin 3, modifiedEulerLagrange A₁ (appellHamelLagrangian g) γ t ν =
          ∑ α : Fin 1, dlam α * velPartial (appellHamelFamilyOne a (Fin.castLE hMN α))
            t (γ t) (deriv γ t) ν) ↔
        (∃ dlamTilde : Fin 1 → ℝ, ∀ ν : Fin 3,
          modifiedEulerLagrange A₂ (appellHamelLagrangian g) γ t ν =
            ∑ α : Fin 1, dlamTilde α * velPartial (appellHamelFamilyTwo a g
              (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν))) := by
  intro hMN
  have h1 (c : ℝ) :
      (∀ ν : Fin 3, modifiedEulerLagrange A₁ (appellHamelLagrangian g) γ t ν =
        ∑ α : Fin 1, (fun _ : Fin 1 ↦ c) α *
          velPartial (appellHamelFamilyOne a (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) ↔
      AppellHamelClassicalEq a g γ c t := by
    have hR1 := (appellHamel_realization_one a g (lam := fun _ s ↦ c * s) hγ hv hWA₁).2.2.2.1
      hconstr
    have hdc : deriv (fun s : ℝ ↦ c * s) t = c := by simp
    simpa only [hdc] using hR1.trans (appellHamelModifiedEq_iff_classicalEq hv).1
  have hcl := (dAlembertLagrange_iff_appellHamelClassicalEq a g hγ hv).1
  refine ⟨⟨fun ⟨dlam, hd⟩ ↦ ⟨dlam, (hcl dlam).mpr ((h1 (dlam 0)).mp fun ν ↦ by
      simpa only [Fin.sum_univ_one] using hd ν)⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨μ, fun ν ↦ by
      have hm := (h1 (μ 0)).mpr ((hcl μ).mp hμ) ν; simpa only [Fin.sum_univ_one] using hm⟩⟩,
    fun hvy hWA₂ ↦ ?_⟩
  have h2 (c : ℝ) :
      (∀ ν : Fin 3, modifiedEulerLagrange A₂ (appellHamelLagrangian g) γ t ν =
        ∑ α : Fin 1, (fun _ : Fin 1 ↦ c) α *
          velPartial (appellHamelFamilyTwo a g (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) ↔
      AppellHamelClassicalEq a g γ c t := by
    have hD0 := ((velocityJacobian_mul_eq_zeroLast_iff (L₀ := appellHamelLagrangian g) A₂
      (fun i hi ↦ by have : i = 2 := Fin.ext (by omega); subst this; rfl) γ t).mp hWA₂).1 0
      (by decide)
    have hdc : deriv (fun s : ℝ ↦ c * s) t = c := by simp
    have hR2 : (∀ ν : Fin 3, modifiedEulerLagrange A₂ (appellHamelLagrangian g) γ t ν =
          (∑ α : Fin 1, ((c * t) * modifiedEulerLagrange A₂ (appellHamelFamilyTwo a g
              (Fin.castLE (by omega : 1 < 3).le α)) γ t ν +
            c * velPartial (appellHamelFamilyTwo a g (Fin.castLE (by omega : 1 < 3).le α))
              t (γ t) (deriv γ t) ν)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.1),
            (0 : ℝ) * modifiedEulerLagrange A₂ (appellHamelFamilyTwo a g j) γ t ν) ↔
        AppellHamelClassicalEq a g γ c t := by
      simpa only [hdc] using (appellHamel_realization_two a g (lam := fun _ s ↦ c * s)
        (lam0 := fun _ ↦ 0) rfl hγ hvy hconstr hWA₂).2.2.2.2.1
    refine (forall_congr' fun ν ↦ ?_).trans hR2
    simp only [Fin.sum_univ_one, Fin.isValue, Fin.castLE_zero, zero_mul,
      Finset.sum_const_zero, add_zero, hD0 ν, mul_zero, zero_add]
  exact ⟨fun ⟨dlam, hd⟩ ↦ ⟨dlam, (h2 (dlam 0)).mpr ((h1 (dlam 0)).mp fun ν ↦ by
      simpa only [Fin.sum_univ_one] using hd ν)⟩,
   fun ⟨dlamTilde, hd⟩ ↦ ⟨dlamTilde, fun ν ↦ by
      have hm := (h1 (dlamTilde 0)).mpr ((h2 (dlamTilde 0)).mp fun k ↦ by
        simpa only [Fin.sum_univ_one] using hd k) ν
      simpa only [Fin.sum_univ_one] using hm⟩⟩

/-- **Corollary 20 (Appell--Hamel equivalence, Eq. (42), `main.tex:1855--1863`, interval version).**
On `[t₀, t₁]` (`t₀ < t₁`) with `0 < ẋ² + ẏ²`, `ẏ ≠ 0`, `L₁ = 0`, `W₁ A₁ = Ω₁`, and `W₂ A₂ = Ω₂`,
`C¹` solutions of both modified systems (`modifiedEulerLagrange A₁` and `modifiedEulerLagrange A₂`),
continuous classical multiplier solutions, and `AppellHamelReducedEq` are equivalent
(`λ̇ = λ̃' = μ = g/(1+a²)`). -/
theorem appellHamel_equivalence_Icc (a g : ℝ) {A₁ A₂ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hγ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hv : ∀ t ∈ Icc t₀ t₁, 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)
    (hvy : ∀ t ∈ Icc t₀ t₁, deriv γ t 1 ≠ 0)
    (hconstr : ∀ t ∈ Icc t₀ t₁, appellHamelConstraint a t (γ t, deriv γ t) = 0)
    (hWA₁ : ∀ t ∈ Icc t₀ t₁, velocityJacobian (appellHamelFamilyOne a) t (γ t) (deriv γ t) *
        A₁ t = eulerLagrangeMatrix (appellHamelFamilyOne a) γ t)
    (hWA₂ : ∀ t ∈ Icc t₀ t₁, velocityJacobian (appellHamelFamilyTwo a g) t (γ t) (deriv γ t) *
        A₂ t = eulerLagrangeMatrixZeroLast (appellHamelFamilyTwo a g) γ t) :
    let hMN : 1 ≤ 3 := by omega
    ((∃ lam : Fin 1 → ℝ → ℝ, (∀ α, ContDiff ℝ 1 (lam α)) ∧ ∀ t ∈ Icc t₀ t₁, ∀ ν : Fin 3,
        modifiedEulerLagrange A₁ (appellHamelLagrangian g) γ t ν = ∑ α : Fin 1,
          deriv (lam α) t * velPartial (appellHamelFamilyOne a (Fin.castLE hMN α))
            t (γ t) (deriv γ t) ν) ↔
      (∃ lamTilde : Fin 1 → ℝ → ℝ, (∀ α, ContDiff ℝ 1 (lamTilde α)) ∧ ∀ t ∈ Icc t₀ t₁,
        ∀ ν : Fin 3, modifiedEulerLagrange A₂ (appellHamelLagrangian g) γ t ν = ∑ α : Fin 1,
          deriv (lamTilde α) t * velPartial (appellHamelFamilyTwo a g (Fin.castLE hMN α))
            t (γ t) (deriv γ t) ν)) ∧
    ((∃ lamTilde : Fin 1 → ℝ → ℝ, (∀ α, ContDiff ℝ 1 (lamTilde α)) ∧ ∀ t ∈ Icc t₀ t₁,
        ∀ ν : Fin 3, modifiedEulerLagrange A₂ (appellHamelLagrangian g) γ t ν = ∑ α : Fin 1,
          deriv (lamTilde α) t * velPartial (appellHamelFamilyTwo a g (Fin.castLE hMN α))
            t (γ t) (deriv γ t) ν) ↔
      (∃ μ : ℝ → Fin 1 → ℝ, (∀ α, ContinuousOn (fun t ↦ μ t α) (Icc t₀ t₁)) ∧
        ∀ t ∈ Icc t₀ t₁, AppellHamelClassicalEq a g γ (μ t 0) t)) ∧
    ((∃ μ : ℝ → Fin 1 → ℝ, (∀ α, ContinuousOn (fun t ↦ μ t α) (Icc t₀ t₁)) ∧
        ∀ t ∈ Icc t₀ t₁, AppellHamelClassicalEq a g γ (μ t 0) t) ↔
      ∀ t ∈ Icc t₀ t₁, AppellHamelReducedEq a g γ t) := by
  intro hMN
  have h2_iff (lamTilde : Fin 1 → ℝ → ℝ) :
      (∀ t ∈ Icc t₀ t₁, ∀ ν : Fin 3,
        modifiedEulerLagrange A₂ (appellHamelLagrangian g) γ t ν = ∑ α : Fin 1,
          deriv (lamTilde α) t * velPartial (appellHamelFamilyTwo a g (Fin.castLE hMN α))
            t (γ t) (deriv γ t) ν) ↔
      (∀ t ∈ Icc t₀ t₁, ∀ ν : Fin 3, eulerLagrange (appellHamelLagrangian g) γ t ν = ∑ α : Fin 1,
          deriv (lamTilde α) t * velPartial (appellHamelFamilyTwo a g (Fin.castLE hMN α))
            t (γ t) (deriv γ t) ν) :=
    forall₂_congr fun t htI ↦ by
      have hD0 := ((velocityJacobian_mul_eq_zeroLast_iff (L₀ := appellHamelLagrangian g) A₂
        (fun i hi ↦ by have : i = 2 := Fin.ext (by omega); subst this; rfl) γ t).mp
        (hWA₂ t htI)).1 0 (by decide)
      have hR2 := (appellHamel_realization_two a g (lam := lamTilde)
        (lam0 := fun _ ↦ 0) rfl (hγ t htI) (hvy t htI) (hconstr t htI) (hWA₂ t htI)).2.2.2.2.1
      have hR2' : (∀ ν : Fin 3, modifiedEulerLagrange A₂ (appellHamelLagrangian g) γ t ν =
            ∑ α : Fin 1, deriv (lamTilde α) t * velPartial (appellHamelFamilyTwo a g
              (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) ↔
          AppellHamelClassicalEq a g γ (deriv (lamTilde 0) t) t := by
        refine (forall_congr' fun ν ↦ ?_).trans hR2
        simp only [Fin.sum_univ_one, Fin.isValue, Fin.castLE_zero, zero_mul,
          Finset.sum_const_zero, add_zero, hD0 ν, mul_zero, zero_add]
      exact hR2'.trans <| ((dAlembertLagrange_iff_appellHamelClassicalEq a g (hγ t htI)
        (hv t htI)).1 (fun α ↦ deriv (lamTilde α) t)).symm.trans (forall_congr' fun ν ↦ by rfl)
  have h1_iff (lam : Fin 1 → ℝ → ℝ) :
      (∀ t ∈ Icc t₀ t₁, ∀ ν : Fin 3,
        modifiedEulerLagrange A₁ (appellHamelLagrangian g) γ t ν = ∑ α : Fin 1,
          deriv (lam α) t * velPartial (appellHamelFamilyOne a (Fin.castLE hMN α))
            t (γ t) (deriv γ t) ν) ↔
      (∀ t ∈ Icc t₀ t₁, ∀ ν : Fin 3,
        modifiedEulerLagrange A₂ (appellHamelLagrangian g) γ t ν = ∑ α : Fin 1,
          deriv (lam α) t * velPartial (appellHamelFamilyTwo a g (Fin.castLE hMN α))
            t (γ t) (deriv γ t) ν) :=
    (forall₂_congr fun t htI ↦ ((appellHamel_realization_one a g (lam := lam) (hγ t htI)
        (hv t htI) (hWA₁ t htI)).2.2.2.1 (hconstr t htI)).trans <|
      (appellHamelModifiedEq_iff_classicalEq (hv t htI)).1.trans <|
      ((dAlembertLagrange_iff_appellHamelClassicalEq a g (hγ t htI) (hv t htI)).1
        (fun α ↦ deriv (lam α) t)).symm.trans <|
      forall_congr' fun ν ↦ by rfl).trans (h2_iff lam).symm
  have hHHH := remark_R1_HHH_Icc (L₀ := appellHamelLagrangian g)
    (Lfam := appellHamelFamilyTwo a g) (γ := γ) hMN ht.le
  refine ⟨exists_congr fun lam ↦ and_congr_right fun _ ↦ h1_iff lam,
    (exists_congr fun lamTilde ↦ and_congr_right fun _ ↦ h2_iff lamTilde).trans
      ⟨fun ⟨lamTilde, hcd, heq⟩ ↦ by
        obtain ⟨μ, hμ, hμeq⟩ := hHHH.mp ⟨lamTilde, hcd, fun t htI ↦ by
          ext ν; simpa [eulerLagrangeVec_apply, transpose_mulVec_padMultipliers] using heq t htI ν⟩
        exact ⟨μ, hμ, fun t htI ↦ ((dAlembertLagrange_iff_appellHamelClassicalEq a g (hγ t htI)
          (hv t htI)).1 (μ t)).mp fun ν ↦ by simpa [appellHamelFamilyTwo_apply] using hμeq t htI ν⟩,
       fun ⟨μ, hμ, heq⟩ ↦ by
        obtain ⟨lamTilde, hcd, hleq⟩ := hHHH.mpr ⟨μ, hμ, fun t htI ν ↦ by
          simpa [appellHamelFamilyTwo_apply] using ((dAlembertLagrange_iff_appellHamelClassicalEq
            a g (hγ t htI) (hv t htI)).1 (μ t)).mpr (heq t htI) ν⟩
        exact ⟨lamTilde, hcd, fun t htI ν ↦ by
          simpa [eulerLagrangeVec_apply,
            transpose_mulVec_padMultipliers] using congrFun (hleq t htI) ν⟩⟩,
    ⟨fun ⟨μ, _, heq⟩ t htI ↦ by
      have hd := (hasDerivAt_appellHamelConstraint_along a (hγ t htI) (hv t htI)).differentiableAt
      have hd0 : deriv (fun s ↦ appellHamelConstraint a s (γ s, deriv γ s)) t = 0 := by
        rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht t htI),
          derivWithin_congr (fun s hs ↦ hconstr s hs) (hconstr t htI)]; simp
      exact ((appellHamelClassicalEq_iff_reducedEq_of_deriv_zero (hγ t htI) (hv t htI) hd0).mp
        (heq t htI)).2,
     fun hred ↦ ⟨fun _ _ ↦ g / (1 + a ^ 2), fun _ ↦ continuousOn_const, fun t htI ↦ by
      have ha : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
      obtain ⟨r0, r1, r2⟩ := hred t htI
      exact ⟨by linear_combination r0, by linear_combination r1,
        by rw [r2]; field_simp [ha]; ring⟩⟩⟩⟩

/-! ### 6. Explicit Smooth Trajectory Solving All Appell--Hamel Systems (Non-Vacuity) -/

/-- Smooth planar-cone trajectory `γ(t) = ((3/5) s(t), (4/5) s(t), a s(t))` solving the
Appell--Hamel equations on `[0, 1]` for every `a > 0, g > 0`. -/
noncomputable def appellHamelRadialCurve (a g t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let c := a * g / (1 + a ^ 2); let s := (1 + c) * t - (1 / 2 : ℝ) * c * t ^ 2
  WithLp.toLp 2 ![(3 / 5 : ℝ) * s, (4 / 5 : ℝ) * s, a * s]
theorem appellHamelRadialCurve_def (a g : ℝ) : appellHamelRadialCurve a g = fun t ↦
    let c := a * g / (1 + a ^ 2); let s := (1 + c) * t - (1 / 2 : ℝ) * c * t ^ 2
    WithLp.toLp 2 ![(3 / 5 : ℝ) * s, (4 / 5 : ℝ) * s, a * s] := by rfl
@[simp, grind =] theorem appellHamelRadialCurve_apply (a g t : ℝ) (k : Fin 3) :
    appellHamelRadialCurve a g t k = (let c := a * g / (1 + a ^ 2)
      let s := (1 + c) * t - (1 / 2 : ℝ) * c * t ^ 2
      ![(3 / 5 : ℝ) * s, (4 / 5 : ℝ) * s, a * s] k) := by rfl

private lemma deriv_appellHamelRadialCurve (a g : ℝ) :
    deriv (appellHamelRadialCurve a g) = fun t ↦ let c := a * g / (1 + a ^ 2)
      let ds := (1 + c) - c * t; WithLp.toLp 2 ![(3 / 5 : ℝ) * ds, (4 / 5 : ℝ) * ds, a * ds] := by
  funext t; let c := a * g / (1 + a ^ 2)
  have h1 : HasDerivAt (fun r : ℝ ↦ (1 + c) * r) (1 + c) t := by
    simpa using (hasDerivAt_id t).const_mul (1 + c)
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * c * r ^ 2) (c * t) t :=
    (((hasDerivAt_id t).pow 2).const_mul ((1 / 2 : ℝ) * c)).congr_deriv (by simp [pow_one]; ring)
  exact (hasDerivAt_toLp_vec3 ((h1.sub h2).const_mul (3 / 5 : ℝ))
    ((h1.sub h2).const_mul (4 / 5 : ℝ)) ((h1.sub h2).const_mul a)).deriv

private lemma deriv2_appellHamelRadialCurve (a g t : ℝ) : let c := a * g / (1 + a ^ 2)
    deriv (deriv (appellHamelRadialCurve a g)) t =
      WithLp.toLp 2 ![-(3 / 5 : ℝ) * c, -(4 / 5 : ℝ) * c, -a * c] := by
  intro c; rw [deriv_appellHamelRadialCurve]
  have hds : HasDerivAt (fun r : ℝ ↦ (1 + c) - c * r) (-c) t :=
    ((hasDerivAt_const t (1 + c)).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  exact (hasDerivAt_toLp_vec3 (by simpa [neg_mul] using hds.const_mul (3 / 5 : ℝ))
    (by simpa [neg_mul] using hds.const_mul (4 / 5 : ℝ))
    (by simpa [neg_mul] using hds.const_mul a)).deriv

/-- Joint non-vacuity of the Appell--Hamel formalization: for all `a > 0, g > 0`,
`appellHamelRadialCurve a g` is `C²`, satisfies `ẋ > 0`, `ẏ > 0`, `0 < ẋ² + ẏ²`, and `L₁ = 0` on
`[0, 1]`, and solves all classical, reduced, modified, and variational Appell--Hamel systems. -/
theorem appellHamelRadialCurve_solves_all {a g : ℝ} (ha : 0 < a) (hg : 0 < g) :
    let hMN : 1 ≤ 3 := by omega
    let γ := appellHamelRadialCurve a g
    let lam : Fin 1 → ℝ → ℝ := fun _ t ↦ g * t / (1 + a ^ 2)
    ContDiff ℝ 2 γ ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      0 < deriv γ t 0 ∧ 0 < deriv γ t 1 ∧ 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 ∧
      appellHamelConstraint a t (γ t, deriv γ t) = 0 ∧ AppellHamelReducedEq a g γ t ∧
      AppellHamelClassicalEq a g γ (g / (1 + a ^ 2)) t ∧
      AppellHamelModifiedEq a g γ (g / (1 + a ^ 2)) t) ∧
    (∀ (δx δv : ℝ → EuclideanSpace ℝ (Fin 3)) (δlam : Fin 1 → ℝ → ℝ),
      ContDiff ℝ 2 δx → ContinuousOn δv (Icc 0 1) → (∀ α, ContinuousOn (δlam α) (Icc 0 1)) →
      δx 0 = 0 → δx 1 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, SatisfiesTranspositionalRel (fun _ ↦ 0) δx δv t) →
      ∫ t in (0 : ℝ)..1, extendedLagrangianVariation hMN (appellHamelLagrangian g)
        (appellHamelFamilyOne a) lam 0 γ δx δv δlam t = 0 ∧
      ∫ t in (0 : ℝ)..1, extendedLagrangianVariation hMN (appellHamelLagrangian g)
        (appellHamelFamilyTwo a g) lam 0 γ δx δv δlam t = 0) := by
  intro hMN γ lam
  let c := a * g / (1 + a ^ 2)
  have hs_cd : ContDiff ℝ 2 (fun t : ℝ ↦ (1 + c) * t - (1 / 2 : ℝ) * c * t ^ 2) :=
    (contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 2))
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_toLp_vec3 (contDiff_const.mul hs_cd)
    (contDiff_const.mul hs_cd) (contDiff_const.mul hs_cd)
  have hds_pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 + c) - c * t := by
    have : c * t ≤ c * 1 := mul_le_mul_of_nonneg_left ht.2 (by positivity); linarith
  have hsqrt_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      √(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) = (1 + c) - c * t := by
    rw [show deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 = ((1 + c) - c * t) ^ 2 from by
      simp [γ, deriv_appellHamelRadialCurve]; ring, Real.sqrt_sq (hds_pos t ht).le]
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < deriv γ t 0 ∧ 0 < deriv γ t 1 ∧ 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 ∧
      appellHamelConstraint a t (γ t, deriv γ t) = 0 ∧ AppellHamelReducedEq a g γ t ∧
      AppellHamelClassicalEq a g γ (g / (1 + a ^ 2)) t ∧
      AppellHamelModifiedEq a g γ (g / (1 + a ^ 2)) t := by
    have hds := hds_pos t ht
    have hv0 : 0 < deriv γ t 0 := by simp [γ, deriv_appellHamelRadialCurve]; linarith
    have hv1 : 0 < deriv γ t 1 := by simp [γ, deriv_appellHamelRadialCurve]; linarith
    have hv : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by positivity
    have hcon : appellHamelConstraint a t (γ t, deriv γ t) = 0 := by
      rw [appellHamelConstraint_apply, hsqrt_eq t ht]; simp [γ, deriv_appellHamelRadialCurve]; ring
    have hred : AppellHamelReducedEq a g γ t := by
      rw [appellHamelReducedEq_iff, deriv2_appellHamelRadialCurve, hsqrt_eq t ht]
      simp only [γ, deriv_appellHamelRadialCurve, PiLp.toLp_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      have h35 : (3 / 5 : ℝ) * (1 + c - c * t) / (1 + c - c * t) = 3 / 5 := by field_simp [hds.ne']
      have h45 : (4 / 5 : ℝ) * (1 + c - c * t) / (1 + c - c * t) = 4 / 5 := by field_simp [hds.ne']
      exact ⟨by rw [h35]; ring, by rw [h45]; ring, by ring⟩
    have ha2 : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
    have hcl : AppellHamelClassicalEq a g γ (g / (1 + a ^ 2)) t := by
      obtain ⟨r0, r1, r2⟩ := hred
      exact ⟨by linear_combination r0, by linear_combination r1, by rw [r2]; field_simp [ha2]; ring⟩
    exact ⟨hv0, hv1, hv, hcon, hred, hcl, (appellHamelModifiedEq_iff_classicalEq hv).1.mpr hcl⟩
  have hlam_cd (α : Fin 1) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 2 (lam α) t :=
    ((contDiff_const.mul contDiff_id).div_const (1 + a ^ 2)).contDiffAt
  have hlam_deriv (t : ℝ) : deriv (lam 0) t = g / (1 + a ^ 2) :=
    (((hasDerivAt_id t).const_mul g).div_const (1 + a ^ 2)).deriv.trans (by ring)
  have hcoord_cd (k : Fin 3) : ContDiff ℝ 2 (uncurry (coordVelLagrangian k)) := by
    have heq : uncurry (coordVelLagrangian k) =
        fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦ p.2.2 k := by
      ext ⟨s, x, v⟩; simp
    rw [heq]; exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  have hvar (Lfam : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
      (h0eq : Lfam 0 = appellHamelConstraint a)
      (hLf : ∀ j t, t ∈ Icc (0 : ℝ) 1 → ContDiffAt ℝ 2 (uncurry (Lfam j)) (t, (γ t, deriv γ t)))
      (δx δv : ℝ → EuclideanSpace ℝ (Fin 3)) (δlam : Fin 1 → ℝ → ℝ)
      (hδx : ContDiff ℝ 2 δx) (hδv : ContinuousOn δv (Icc 0 1))
      (hδlam : ∀ α, ContinuousOn (δlam α) (Icc 0 1)) (h0 : δx 0 = 0) (h1 : δx 1 = 0)
      (hrel : ∀ t ∈ Icc (0 : ℝ) 1, SatisfiesTranspositionalRel (fun _ ↦ 0) δx δv t) :
      ∫ t in (0 : ℝ)..1, extendedLagrangianVariation hMN (appellHamelLagrangian g)
        Lfam lam 0 γ δx δv δlam t = 0 := by
    refine (theorem_A hMN (A := fun _ ↦ 0) (0 : Fin 3 → ℝ) zero_lt_one
      (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ hγ_cd.contDiffAt)
      (fun _ _ ↦ (contDiff_appellHamelLagrangian g).contDiffAt) hLf hlam_cd).mpr
      (fun t ht ↦ ⟨fun ν ↦ ?_, fun α ↦ by
        fin_cases α; simp only [Fin.zero_eta, Fin.isValue, Fin.castLE_zero, h0eq]
        exact (hpt t ht).2.2.2.1⟩) δx δv δlam hδx hδv hδlam h0 h1 hrel
    rw [modifiedEulerLagrange_extendedLagrangian_eq_zero_iff hMN (fun _ ↦ 0) 0 hγ_cd.contDiffAt
      (contDiff_appellHamelLagrangian g).contDiffAt (fun j ↦ hLf j t ht) (fun α ↦ hlam_cd α t ht)]
    simp only [modifiedEulerLagrange_zero_matrix, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, Fin.sum_univ_one, Fin.isValue, Fin.castLE_zero, h0eq, hlam_deriv t]
    have hq0 : appellHamelCurvature a γ t = 0 :=
      ((appellHamelModifiedEq_iff_classicalEq (hpt t ht).2.2.1).2 (hpt t ht).2.2.2.2.2.2).2
    have hEL1 : eulerLagrange (appellHamelConstraint a) γ t ν = 0 := by
      rw [eulerLagrange_appellHamelConstraint a hγ_cd.contDiffAt (hpt t ht).2.2.1 ν, hq0]
      fin_cases ν <;> simp
    rw [hEL1, mul_zero, zero_add]
    simpa only [Fin.sum_univ_one] using ((dAlembertLagrange_iff_appellHamelClassicalEq a g
      hγ_cd.contDiffAt (hpt t ht).2.2.1).1 (fun _ ↦ g / (1 + a ^ 2))).mpr
      (hpt t ht).2.2.2.2.2.1 ν
  refine ⟨hγ_cd, hpt, fun δx δv δlam hδx hδv hδlam h0 h1 hrel ↦ ⟨?_, ?_⟩⟩
  · refine hvar _ rfl (fun j t ht ↦ ?_) δx δv δlam hδx hδv hδlam h0 h1 hrel
    fin_cases j
    · exact contDiffAt_appellHamelConstraint a (hpt t ht).2.2.1.ne'
    · exact (hcoord_cd 1).contDiffAt
    · exact (hcoord_cd 0).contDiffAt
  · refine hvar _ rfl (fun j t ht ↦ ?_) δx δv δlam hδx hδv hδlam h0 h1 hrel
    fin_cases j
    · exact contDiffAt_appellHamelConstraint a (hpt t ht).2.2.1.ne'
    · exact contDiffAt_appellHamelArctanAux (hpt t ht).2.1.ne'
    · exact (contDiff_appellHamelLagrangian g).contDiffAt

end Papers.arxiv_1402_5827
