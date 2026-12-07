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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Examples 2 and 3: Planar Circle and Gantmacher's 4D Rod System

Formalization of Examples 2 and 3 from Section 7.2 of Llibre, Ramírez, and Sadovskaia
(`arXiv:1402.5827v1`), proving all matrix computations (`W₁`, `det W₁`, `Ω₁`, `A = W₁⁻¹ Ω₁`),
MVM equations (Eq. (12)), transpositional relations (Eq. (13)), admissibility conditions (Eq. (34)),
and equivalences with classical d'Alembert--Lagrange equations (Eq. (33)).

## Formalization notes (`arXiv:1402.5827v1`)

- **Example 2(a)**: `|W₁| = 2(x² + y²)` equals `2` only on `x² + y² = 1` (where denominators
  `x² + y²` in Eqs. (12) and (59) drop). Under `L₁ = 0`, `2 ẏ(y ẋ - x ẏ) + 2 x λ̇ =
  2 x(λ̇ - (ẋ² + ẏ²)/(x² + y²))`, not `x(λ̇ - 2(ẋ² + ẏ²))`; hence the classical multiplier in
  Eq. (33) (`ẍ = -∂_x U + 2 x μ`) is `μ = λ̇ - (ẋ² + ẏ²)/(x² + y²)` (`λ̇ - (ẋ² + ẏ²)` on
  `x² + y² = 1`), verified on free circular motion `γ(t) = (cos t, sin t)`.
- **Example 3**:
  - `x₂ = (r₂ - r₁)/2` transforms the second constraint to `4(x₁ ẋ₃ - x₂ ẋ₄)` (whereas
    `x₂ = (r₁ - r₂)/2` yields `4(x₁ ẋ₃ + x₂ ẋ₄)`), and `(1/2) ∑ (q̇_i² + ṙ_i²) - g(r₁ + r₂)
    = 2 L̃` (note `main.tex:L2549` prints `-g/2(r₁ + r₂)` for `2 m` equal unit-mass particles,
    which corresponds to `-(g/2) x₃` rather than `-g x₃` at `main.tex:L2566`).
  - Row 3 of `Ω₁` is `(2 ẋ₂, -2 ẋ₁, 0, 0)` (opposite sign from the printed row, though rows
    1--2 of `A` match the true row 3), and `det W₁ = (x₁² + x₂²)² = l⁴/16` on `x₁² + x₂² = l²/4`
    (source omits squaring `l²/4`).
  - Row 4 of `A = W₁⁻¹ Ω₁` has entries `(x₂ ẋ₃ - x₁ ẋ₄)/r²`, `-(x₁ ẋ₃ + x₂ ẋ₄)/r²`,
    `(x₁ ẋ₂ - x₂ ẋ₁)/r²`, `(x₁ ẋ₁ + x₂ ẋ₂)/r²` (columns 1--3 had sign typos in the printed
    matrix, while Eq. (64) matches the exact matrix `A`).
  - In Eq. (63), constrained `ẍ₃, ẍ₄` have signs `-ẋ₄(x₂ ẋ₁ - x₁ ẋ₂)/r²` and
    `+ẋ₃(x₂ ẋ₁ - x₁ ẋ₂)/r²`, the intermediate `ẍ₂` line had a sign typo,
    `λ̇₁ = μ₁ + (2 ẋ₁² + 2 ẋ₂² + ẋ₃² + ẋ₄²)/r²`, and the substituted `ẍ₂` carries a leading
    minus sign.
-/

public section

open Filter Function Matrix Set
open scoped ContDiff Topology

namespace Papers.arxiv_1402_5827

/-! ### Coordinate Derivative Helpers -/

section CoordHelpers

variable {N : ℕ}

private noncomputable abbrev projCLM (k : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) k

private theorem hasFDerivAt_coord (k : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y k) (projCLM k) x :=
  (projCLM k).hasFDerivAt

/-- The time derivative of the `k`-th coordinate of a differentiable curve `γ` equals the
`k`-th coordinate of `deriv γ t`. -/
theorem deriv_coord_eq {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (k : Fin N) :
    deriv (fun s ↦ γ s k) t = deriv γ t k :=
  ((hasFDerivAt_coord k (γ t)).comp_hasDerivAt t hγ.hasDerivAt).deriv

/-- The second time derivative of the `k`-th coordinate of a `C²` curve `γ` equals the `k`-th
coordinate of `deriv (deriv γ) t`. -/
theorem deriv_deriv_coord_eq {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (k : Fin N) :
    deriv (deriv (fun s ↦ γ s k)) t = deriv (deriv γ) t k := by
  have hev : deriv (fun s ↦ γ s k) =ᶠ[𝓝 t] fun s ↦ deriv γ s k := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_coord_eq (hs.differentiableAt two_ne_zero) k
  have hd : DifferentiableAt ℝ (deriv γ) t :=
    (hγ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [hev.deriv_eq, deriv_coord_eq hd k]

private theorem hasDerivAt_coord {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (k : Fin N) : HasDerivAt (fun s ↦ γ s k) (deriv γ t k) t :=
  (hasFDerivAt_coord k (γ t)).comp_hasDerivAt t hγ.hasDerivAt

private theorem hasDerivAt_deriv_coord {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (k : Fin N) :
    HasDerivAt (fun s ↦ deriv γ s k) (deriv (deriv γ) t k) t :=
  hasDerivAt_coord ((hγ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero) k

private theorem hasFDerivAt_coord_sq (k : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y k ^ 2) ((2 * x k) • projCLM k) x := by
  have h := (hasFDerivAt_coord k x).fun_mul (hasFDerivAt_coord k x)
  have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ y k * y k) = fun y ↦ y k ^ 2 := by ext y; ring
  rw [hfun] at h
  refine h.congr_fderiv ?_; ext w; simp [projCLM, PiLp.proj_apply]; ring

private theorem hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x := by
    simpa [Function.comp_def] using (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul := hf.fun_mul hinv
  have hfun : (fun y ↦ f y * (g y)⁻¹) = fun y ↦ f y / g y := by ext y; rw [div_eq_mul_inv]
  rw [hfun] at hmul
  refine hmul.congr_fderiv ?_
  ext w; simp [smul_apply, add_apply, sub_apply, smul_eq_mul]; field_simp [hg0]; ring

private theorem velPartial_lin2 (a b : ℝ) (i j : Fin N) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    velPartial (fun _ xv ↦ a * xv.2 i + b * xv.2 j) t x v k =
      (if k = i then a else 0) + (if k = j then b else 0) := by
  have h := ((hasFDerivAt_coord i v).const_mul a).fun_add ((hasFDerivAt_coord j v).const_mul b)
  rw [velPartial_apply]
  change fderiv ℝ (fun u : EuclideanSpace ℝ (Fin N) ↦ a * u i + b * u j) v _ = _
  rw [h.fderiv]; simp [projCLM, PiLp.proj_apply, PiLp.single_apply, eq_comm]

private theorem posPartial_lin2 (a b : ℝ) (i j : Fin N) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    posPartial (fun _ xv ↦ xv.1 i * a + xv.1 j * b) t x v k =
      (if k = i then a else 0) + (if k = j then b else 0) := by
  have h := ((hasFDerivAt_coord i x).mul_const a).fun_add ((hasFDerivAt_coord j x).mul_const b)
  rw [posPartial_apply]
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ y i * a + y j * b) x _ = _
  rw [h.fderiv]; simp [projCLM, PiLp.proj_apply, PiLp.single_apply, eq_comm]

private theorem inv_mul_eq_of_det_ne_zero {n : ℕ} {W A Ω : Matrix (Fin n) (Fin n) ℝ}
    (hdet : W.det ≠ 0) (hmul : W * A = Ω) : W⁻¹ * Ω = A := by
  rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mul]

private theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

end CoordHelpers

/-! ### Example 2: Planar Circle Constraint System (`main.tex` L2440--2525) -/

section Example2

/-- Kinetic-minus-potential Lagrangian `L₀(t, x, v) = (v₀² + v₁²) / 2 - U(x)` on `ℝ²`. -/
noncomputable def ex2L0 (U : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ xv ↦ (xv.2 0 ^ 2 + xv.2 1 ^ 2) / 2 - U xv.1

/-- Evaluation of `ex2L0`. -/
@[simp] theorem ex2L0_apply (U : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ex2L0 U t xv = (xv.2 0 ^ 2 + xv.2 1 ^ 2) / 2 - U xv.1 := by rfl

/-- Holonomic circle constraint `L₁(t, x, v) = 2(x₀ v₀ + x₁ v₁)` on `ℝ²`. -/
def ex2L1 : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ xv ↦ 2 * (xv.1 0 * xv.2 0 + xv.1 1 * xv.2 1)

/-- Evaluation of `ex2L1`. -/
@[simp] theorem ex2L1_apply (t : ℝ) (xv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ex2L1 t xv = 2 * (xv.1 0 * xv.2 0 + xv.1 1 * xv.2 1) := by rfl

/-- Auxiliary function `L₂ = -y ẋ + x ẏ` for Example 2(a). -/
def ex2L2a : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ xv ↦ -xv.1 1 * xv.2 0 + xv.1 0 * xv.2 1

/-- Evaluation of `ex2L2a`. -/
@[simp] theorem ex2L2a_apply (t : ℝ) (xv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ex2L2a t xv = -xv.1 1 * xv.2 0 + xv.1 0 * xv.2 1 := by rfl

/-- Auxiliary function `L₂ = (y ẋ - x ẏ) / (x² + y²)` for Example 2(b). -/
noncomputable def ex2L2b : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ xv ↦ (xv.1 1 * xv.2 0 - xv.1 0 * xv.2 1) / (xv.1 0 ^ 2 + xv.1 1 ^ 2)

/-- Evaluation of `ex2L2b`. -/
@[simp] theorem ex2L2b_apply (t : ℝ) (xv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ex2L2b t xv = (xv.1 1 * xv.2 0 - xv.1 0 * xv.2 1) / (xv.1 0 ^ 2 + xv.1 1 ^ 2) := by rfl

/-- Constraint and auxiliary function family `(L₁, L₂)` for Example 2(a). -/
def ex2FamA : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![ex2L1, ex2L2a]

/-- Definitional formula for `ex2FamA`. -/
theorem ex2FamA_def : ex2FamA = ![ex2L1, ex2L2a] := by rfl

/-- Constraint and auxiliary function family `(L₁, L₂)` for Example 2(b). -/
noncomputable def ex2FamB : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![ex2L1, ex2L2b]

/-- Definitional formula for `ex2FamB`. -/
theorem ex2FamB_def : ex2FamB = ![ex2L1, ex2L2b] := by rfl

/-- Transpositional matrix `A = W₁⁻¹ Ω₁` for Example 2(a):
`A(t) = (2 / (x² + y²)) * [[y ẏ, -y ẋ], [-x ẏ, x ẋ]]`. -/
noncomputable def ex2MatA (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r2 := γ t 0 ^ 2 + γ t 1 ^ 2
  Matrix.of
    ![![2 * γ t 1 * deriv γ t 1 / r2, -2 * γ t 1 * deriv γ t 0 / r2],
      ![-2 * γ t 0 * deriv γ t 1 / r2, 2 * γ t 0 * deriv γ t 0 / r2]]

/-- Definitional formula for `ex2MatA`. -/
theorem ex2MatA_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ex2MatA γ t =
      let r2 := γ t 0 ^ 2 + γ t 1 ^ 2
      Matrix.of
        ![![2 * γ t 1 * deriv γ t 1 / r2, -2 * γ t 1 * deriv γ t 0 / r2],
          ![-2 * γ t 0 * deriv γ t 1 / r2, 2 * γ t 0 * deriv γ t 0 / r2]] := by rfl

/-- Velocity partial derivatives of `ex2L0`: `∂L₀/∂v_k = v_k`. -/
theorem velPartial_ex2L0 (U : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) : velPartial (ex2L0 U) t x v k = v k := by
  have hsum := (hasFDerivAt_coord_sq (0 : Fin 2) v).fun_add (hasFDerivAt_coord_sq (1 : Fin 2) v)
  have hmul := (hsum.mul_const (2 : ℝ)⁻¹).fun_sub (hasFDerivAt_const (U x) v)
  have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 ^ 2 + u 1 ^ 2) * (2 : ℝ)⁻¹ - U x) =
      fun u ↦ (u 0 ^ 2 + u 1 ^ 2) / 2 - U x := by ext u; rw [div_eq_mul_inv]
  rw [hfun] at hmul; rw [velPartial_apply]
  change fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0 ^ 2 + u 1 ^ 2) / 2 - U x) v _ = v k
  rw [hmul.fderiv]; fin_cases k <;> simp [projCLM, PiLp.proj_apply]

/-- Position partial derivatives of `ex2L0`: `∂L₀/∂x_k = -∂U/∂x_k`. -/
theorem posPartial_ex2L0 (U : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    posPartial (ex2L0 U) t x v k = -partialDeriv U x k := by
  rw [posPartial_apply, partialDeriv_apply]
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (v 0 ^ 2 + v 1 ^ 2) / 2 - U y) x _ = _
  rw [fderiv_const_sub, neg_apply]

/-- Euler--Lagrange derivative of `ex2L0`: `E_k L₀ = ẍ_k + ∂U/∂x_k`. -/
theorem eulerLagrange_ex2L0 (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (k : Fin 2) :
    eulerLagrange (ex2L0 U) γ t k =
      deriv (deriv γ) t k + partialDeriv U (γ t) k := by
  rw [eulerLagrange_def]; simp only [velPartial_ex2L0, posPartial_ex2L0, sub_neg_eq_add]
  rw [deriv_coord_eq ((hγ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero) k]

/-- Velocity partial derivatives of `ex2L1`: `∂L₁/∂v_k = 2 x_k`. -/
theorem velPartial_ex2L1 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    velPartial ex2L1 t x v k = 2 * x k := by
  have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ ex2L1 t (x, u)) =
      fun u ↦ (2 * x 0) * u 0 + (2 * x 1) * u 1 := by ext u; simp [ex2L1_apply]; ring
  rw [velPartial_apply, heq]
  have h := velPartial_lin2 (2 * x 0) (2 * x 1) (0 : Fin 2) 1 t x v k
  rw [velPartial_apply] at h; rw [h]; fin_cases k <;> simp

/-- Position partial derivatives of `ex2L1`: `∂L₁/∂x_k = 2 v_k`. -/
theorem posPartial_ex2L1 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    posPartial ex2L1 t x v k = 2 * v k := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex2L1 t (y, v)) =
      fun y ↦ y 0 * (2 * v 0) + y 1 * (2 * v 1) := by ext y; simp [ex2L1_apply]; ring
  rw [posPartial_apply, heq]
  have h := posPartial_lin2 (2 * v 0) (2 * v 1) (0 : Fin 2) 1 t x v k
  rw [posPartial_apply] at h; rw [h]; fin_cases k <;> simp

/-- The constraint `L₁ = 2(x ẋ + y ẏ)` is the total time derivative of `x² + y²`. -/
theorem ex2L1_eq_totalTimeDeriv (t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ex2L1 t xv =
      totalTimeDeriv (fun _ (q : EuclideanSpace ℝ (Fin 2)) ↦ q 0 ^ 2 + q 1 ^ 2) t xv := by
  rw [ex2L1_apply, totalTimeDeriv_def, deriv_const, zero_add, Fin.sum_univ_two]
  have hf :=
    (hasFDerivAt_coord_sq (0 : Fin 2) xv.1).fun_add (hasFDerivAt_coord_sq (1 : Fin 2) xv.1)
  simp only [partialDeriv_apply, hf.fderiv, add_apply, smul_apply, projCLM,
    PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
  norm_num; ring

/-- The Euler--Lagrange derivative of `L₁` vanishes identically along any differentiable curve. -/
theorem eulerLagrange_ex2L1 {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (k : Fin 2) : eulerLagrange ex2L1 γ t k = 0 := by
  rw [eulerLagrange_def]; simp only [velPartial_ex2L1, posPartial_ex2L1]
  rw [((hasDerivAt_coord hγ k).const_mul 2).deriv, sub_self]

/-- Velocity partial derivatives of `ex2L2a`: `∂L₂/∂ẋ = -y`, `∂L₂/∂ẏ = x`. -/
theorem velPartial_ex2L2a (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    velPartial ex2L2a t x v k = if k = 0 then -x 1 else x 0 := by
  have h := velPartial_lin2 (-x 1) (x 0) (0 : Fin 2) 1 t x v k
  rw [velPartial_apply] at h ⊢
  change fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ -x 1 * u 0 + x 0 * u 1) v _ = _
  rw [h]; fin_cases k <;> simp

/-- Position partial derivatives of `ex2L2a`: `∂L₂/∂x = ẏ`, `∂L₂/∂y = -ẋ`. -/
theorem posPartial_ex2L2a (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    posPartial ex2L2a t x v k = if k = 0 then v 1 else -v 0 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex2L2a t (y, v)) =
      fun y ↦ y 1 * (-v 0) + y 0 * v 1 := by ext y; simp [ex2L2a_apply]
  rw [posPartial_apply, heq]
  have h := posPartial_lin2 (-v 0) (v 1) (1 : Fin 2) 0 t x v k
  rw [posPartial_apply] at h; rw [h]; fin_cases k <;> simp

/-- Euler--Lagrange derivative of `ex2L2a`: `E_x L₂ = -2 ẏ`, `E_y L₂ = 2 ẋ`. -/
theorem eulerLagrange_ex2L2a {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (k : Fin 2) :
    eulerLagrange ex2L2a γ t k = if k = 0 then -2 * deriv γ t 1 else 2 * deriv γ t 0 := by
  rw [eulerLagrange_def]; simp only [velPartial_ex2L2a, posPartial_ex2L2a]
  fin_cases k
  · simp only [Fin.zero_eta, ↓reduceIte]; rw [(hasDerivAt_coord hγ 1).fun_neg.deriv]; ring
  · have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte]; rw [(hasDerivAt_coord hγ 0).deriv]; ring

/-- Velocity Jacobian `W₁` for Example 2(a): `[[2x, 2y], [-y, x]]`. -/
theorem ex2A_velocityJacobian (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    velocityJacobian ex2FamA t x v = Matrix.of ![![2 * x 0, 2 * x 1], ![-x 1, x 0]] := by
  ext i j; rw [velocityJacobian_apply, ex2FamA_def]
  fin_cases i <;> fin_cases j <;> simp [-velPartial_apply, velPartial_ex2L1, velPartial_ex2L2a]

/-- Determinant of `W₁` for Example 2(a): `det W₁ = 2(x² + y²)`. -/
theorem ex2A_det_velocityJacobian (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    (velocityJacobian ex2FamA t x v).det = 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [ex2A_velocityJacobian, Matrix.det_fin_two]; simp; ring

/-- Unit-circle specialization of Example 2(a): on `x² + y² = 1`, `det W₁ = 2`. -/
theorem ex2A_det_velocityJacobian_unit (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2))
    (hunit : x 0 ^ 2 + x 1 ^ 2 = 1) : (velocityJacobian ex2FamA t x v).det = 2 := by
  rw [ex2A_det_velocityJacobian, hunit, mul_one]

/-- Euler--Lagrange matrix `Ω₁` for Example 2(a): `[[0, 0], [-2 ẏ, 2 ẋ]]`. -/
theorem ex2A_eulerLagrangeMatrix {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    eulerLagrangeMatrix ex2FamA γ t =
      Matrix.of ![![0, 0], ![-2 * deriv γ t 1, 2 * deriv γ t 0]] := by
  ext i j; rw [eulerLagrangeMatrix_apply, ex2FamA_def]
  fin_cases i <;> fin_cases j <;> simp [eulerLagrange_ex2L1 hγ, eulerLagrange_ex2L2a hγ]

/-- Matrix equation `W₁ * A = Ω₁` for Example 2(a) away from the origin `x² + y² ≠ 0`. -/
theorem ex2A_matrix_mul {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) :
    velocityJacobian ex2FamA t (γ t) (deriv γ t) * ex2MatA γ t =
      eulerLagrangeMatrix ex2FamA γ t := by
  rw [ex2A_velocityJacobian, ex2A_eulerLagrangeMatrix hγ, ex2MatA_def]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hr] <;> ring

/-- Explicit inverse formula `A = W₁⁻¹ * Ω₁` for Example 2(a) when `x² + y² ≠ 0`. -/
theorem ex2A_matrix_eq_inv_mul {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) :
    (velocityJacobian ex2FamA t (γ t) (deriv γ t))⁻¹ * eulerLagrangeMatrix ex2FamA γ t =
      ex2MatA γ t := by
  refine inv_mul_eq_of_det_ne_zero ?_ (ex2A_matrix_mul hγ hr)
  rw [ex2A_det_velocityJacobian]; exact mul_ne_zero two_ne_zero hr

/-- Explicit MVM equations (Eq. (12)) for Example 2(a) prior to imposing `L₁ = 0`. -/
theorem ex2A_mvm_equations (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    (∀ ν : Fin 2, modifiedEulerLagrange (ex2MatA γ) (ex2L0 U) γ t ν =
      deriv lam t * velPartial ex2L1 t (γ t) (deriv γ t) ν) ↔
    (deriv (deriv γ) t 0 = -partialDeriv U (γ t) 0 +
        2 * deriv γ t 1 * (γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1) /
          (γ t 0 ^ 2 + γ t 1 ^ 2) + 2 * γ t 0 * deriv lam t ∧
      deriv (deriv γ) t 1 = -partialDeriv U (γ t) 1 -
        2 * deriv γ t 0 * (γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1) /
          (γ t 0 ^ 2 + γ t 1 ^ 2) + 2 * γ t 1 * deriv lam t) := by
  simp only [Fin.forall_fin_two, modifiedEulerLagrange_def, eulerLagrange_ex2L0 U hγ,
    velPartial_ex2L0, velPartial_ex2L1, Fin.sum_univ_two, ex2MatA_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linear_combination h0, by linear_combination h1⟩

/-- Constrained MVM equations (Eq. (12)) for Example 2(a) under `L₁ = 0` are equivalent to the
classical multiplier equations (Eq. (33)) with `μ = λ̇ - (ẋ² + ẏ²) / (x² + y²)`. -/
theorem ex2A_mvm_iff_classical (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → ℝ} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0)
    (hL1 : ex2L1 t (γ t, deriv γ t) = 0) :
    (∀ ν : Fin 2, modifiedEulerLagrange (ex2MatA γ) (ex2L0 U) γ t ν =
      deriv lam t * velPartial ex2L1 t (γ t) (deriv γ t) ν) ↔
    (∀ ν : Fin 2, eulerLagrange (ex2L0 U) γ t ν =
      (deriv lam t - (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) / (γ t 0 ^ 2 + γ t 1 ^ 2)) *
        velPartial ex2L1 t (γ t) (deriv γ t) ν) := by
  have hc : γ t 0 * deriv γ t 0 + γ t 1 * deriv γ t 1 = 0 := by
    rw [ex2L1_apply] at hL1; linarith
  rw [ex2A_mvm_equations U hγ]
  simp only [Fin.forall_fin_two, eulerLagrange_ex2L0 U hγ, velPartial_ex2L1]
  have hid0 : 2 * deriv γ t 1 * (γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1) /
      (γ t 0 ^ 2 + γ t 1 ^ 2) =
      -2 * γ t 0 * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) / (γ t 0 ^ 2 + γ t 1 ^ 2) := by
    field_simp [hr]; linear_combination deriv γ t 0 * hc
  have hid1 : -(2 * deriv γ t 0 * (γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1) /
      (γ t 0 ^ 2 + γ t 1 ^ 2)) =
      -2 * γ t 1 * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) / (γ t 0 ^ 2 + γ t 1 ^ 2) := by
    field_simp [hr]; linear_combination deriv γ t 1 * hc
  constructor <;> rintro ⟨h0, h1⟩
  · exact ⟨by linear_combination h0 + hid0, by linear_combination h1 + hid1⟩
  · exact ⟨by linear_combination h0 - hid0, by linear_combination h1 - hid1⟩

/-- Unit-circle specialization of `ex2A_mvm_iff_classical`: on `x² + y² = 1`,
`μ = λ̇ - (ẋ² + ẏ²)`. -/
theorem ex2A_mvm_iff_classical_unit (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → ℝ} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : γ t 0 ^ 2 + γ t 1 ^ 2 = 1)
    (hL1 : ex2L1 t (γ t, deriv γ t) = 0) :
    (∀ ν : Fin 2, modifiedEulerLagrange (ex2MatA γ) (ex2L0 U) γ t ν =
      deriv lam t * velPartial ex2L1 t (γ t) (deriv γ t) ν) ↔
    (∀ ν : Fin 2, eulerLagrange (ex2L0 U) γ t ν =
      (deriv lam t - (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2)) *
        velPartial ex2L1 t (γ t) (deriv γ t) ν) := by
  have hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0 := by rw [hunit]; exact one_ne_zero
  simpa [hunit] using ex2A_mvm_iff_classical U hγ hr hL1

/-- Free unit-circle trajectory `γ(t) = (cos t, sin t)` (`U = 0`, `λ(t) = t / 2`) witnesses
non-vacuity of Example 2(a) and verifies that the classical multiplier is `μ = λ̇ - (ẋ² + ẏ²)
= -1/2`, strictly different from the printed expression `λ̇ - 2(ẋ² + ẏ²) = -3/2`. -/
theorem ex2A_unit_circle_witness :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Real.cos s • e0 + Real.sin s • e1
    let lam : ℝ → ℝ := fun s ↦ s / 2
    (∀ t, γ t 0 ^ 2 + γ t 1 ^ 2 = 1 ∧ ex2L1 t (γ t, deriv γ t) = 0 ∧
      ∀ ν : Fin 2, modifiedEulerLagrange (ex2MatA γ) (ex2L0 0) γ t ν =
        deriv lam t * velPartial ex2L1 t (γ t) (deriv γ t) ν) ∧
    eulerLagrange (ex2L0 0) γ 0 0 ≠
      (deriv lam 0 - 2 * (deriv γ 0 0 ^ 2 + deriv γ 0 1 ^ 2)) *
        velPartial ex2L1 0 (γ 0) (deriv γ 0) 0 := by
  intro e0 e1 γ lam
  have hdγ : ∀ s, HasDerivAt γ ((-Real.sin s) • e0 + Real.cos s • e1) s := fun s ↦
    ((Real.hasDerivAt_cos s).smul_const e0).fun_add ((Real.hasDerivAt_sin s).smul_const e1)
  have hderiv : deriv γ = fun s ↦ (-Real.sin s) • e0 + Real.cos s • e1 :=
    funext fun s ↦ (hdγ s).deriv
  have hd2γ : ∀ s, HasDerivAt (deriv γ) ((-Real.cos s) • e0 + (-Real.sin s) • e1) s := fun s ↦ by
    rw [hderiv]
    exact (((Real.hasDerivAt_sin s).fun_neg).smul_const e0).fun_add
      ((Real.hasDerivAt_cos s).smul_const e1)
  have hcd : ∀ s, ContDiffAt ℝ 2 γ s := fun s ↦
    ((Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const)).contDiffAt
  have hlam : ∀ s, deriv lam s = 1 / 2 := fun s ↦ by simp [lam]; norm_num
  have hU : ∀ x ν, partialDeriv (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x ν = 0 := by
    intro x ν; simp [partialDeriv_apply]
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hunit : γ t 0 ^ 2 + γ t 1 ^ 2 = 1 := by simp [γ, e0, e1, Real.cos_sq_add_sin_sq]
    have hL1 : ex2L1 t (γ t, deriv γ t) = 0 := by
      rw [hderiv]; simp [γ, e0, e1]; ring
    refine ⟨hunit, hL1, (ex2A_mvm_iff_classical_unit 0 (hcd t) hunit hL1).mpr fun ν ↦ ?_⟩
    rw [eulerLagrange_ex2L0 0 (hcd t), velPartial_ex2L1, (hd2γ t).deriv, hderiv, hlam t, hU]
    fin_cases ν <;> simp [γ, e0, e1] <;> nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [eulerLagrange_ex2L0 0 (hcd 0), velPartial_ex2L1, (hd2γ 0).deriv, hderiv, hlam 0, hU]
    norm_num [γ, e0, e1]

/-- Transpositional relations (Eq. (59)) for Example 2(a):
`δẋ - (δx)' = 2 y (ẏ δx - ẋ δy) / (x² + y²)`,
`δẏ - (δy)' = -2 x (ẏ δx - ẋ δy) / (x² + y²)`. -/
theorem ex2A_transpositionalRel_iff (γ δx δv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesTranspositionalRel (ex2MatA γ) δx δv t ↔
      (δv t 0 - deriv δx t 0 =
          2 * γ t 1 * (deriv γ t 1 * δx t 0 - deriv γ t 0 * δx t 1) /
            (γ t 0 ^ 2 + γ t 1 ^ 2) ∧
        δv t 1 - deriv δx t 1 =
          -2 * γ t 0 * (deriv γ t 1 * δx t 0 - deriv γ t 0 * δx t 1) /
            (γ t 0 ^ 2 + γ t 1 ^ 2)) := by
  rw [satisfiesTranspositionalRel_iff, Fin.forall_fin_two]
  simp only [Fin.sum_univ_two, ex2MatA_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linear_combination h0, by linear_combination h1⟩

/-- Condition Eq. (34) holds identically for Eq. (59):
`x (δẋ - (δx)') + y (δẏ - (δy)') = 0`. -/
theorem ex2A_nat1 {γ δx δv : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hrel : SatisfiesTranspositionalRel (ex2MatA γ) δx δv t) :
    γ t 0 * (δv t 0 - deriv δx t 0) + γ t 1 * (δv t 1 - deriv δx t 1) = 0 := by
  obtain ⟨h0, h1⟩ := (ex2A_transpositionalRel_iff γ δx δv t).mp hrel; rw [h0, h1]; ring

/-- Velocity partials of `ex2L2b`: `∂L₂/∂ẋ = y / (x² + y²)`, `∂L₂/∂ẏ = -x / (x² + y²)`. -/
theorem velPartial_ex2L2b (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    velPartial ex2L2b t x v k =
      if k = 0 then x 1 / (x 0 ^ 2 + x 1 ^ 2) else -x 0 / (x 0 ^ 2 + x 1 ^ 2) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ ex2L2b t (x, u)) =
      fun u ↦ (x 1 / (x 0 ^ 2 + x 1 ^ 2)) * u 0 + (-x 0 / (x 0 ^ 2 + x 1 ^ 2)) * u 1 := by
    ext u; simp [ex2L2b_apply]; ring
  rw [velPartial_apply, heq]
  have h := velPartial_lin2 (x 1 / (x 0 ^ 2 + x 1 ^ 2)) (-x 0 / (x 0 ^ 2 + x 1 ^ 2))
    (0 : Fin 2) 1 t x v k
  rw [velPartial_apply] at h; rw [h]; fin_cases k <;> simp

/-- Position partial derivatives of `ex2L2b` away from the origin `x² + y² ≠ 0`. -/
theorem posPartial_ex2L2b (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hr : x 0 ^ 2 + x 1 ^ 2 ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    posPartial ex2L2b t x v k =
      if k = 0 then ((x 0 ^ 2 - x 1 ^ 2) * v 1 - 2 * x 0 * x 1 * v 0) / (x 0 ^ 2 + x 1 ^ 2) ^ 2
      else ((x 0 ^ 2 - x 1 ^ 2) * v 0 + 2 * x 0 * x 1 * v 1) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  have hnum := ((hasFDerivAt_coord (1 : Fin 2) x).mul_const (v 0)).fun_sub
    ((hasFDerivAt_coord (0 : Fin 2) x).mul_const (v 1))
  have hden := (hasFDerivAt_coord_sq (0 : Fin 2) x).fun_add (hasFDerivAt_coord_sq (1 : Fin 2) x)
  rw [posPartial_apply]
  change fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 * v 0 - y 0 * v 1) / (y 0 ^ 2 + y 1 ^ 2)) x _ = _
  rw [(hasFDerivAt_div_real hnum hden hr).fderiv]
  fin_cases k <;> simp [projCLM, PiLp.proj_apply] <;> field_simp [hr] <;> ring

/-- Where `y ≠ 0`, `ex2L2b` equals the total time derivative `d/dt arctan(x/y)`. -/
theorem ex2L2b_eq_totalTimeDeriv_arctan (t : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hy : x 1 ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    ex2L2b t (x, v) =
      totalTimeDeriv
        (fun _ (q : EuclideanSpace ℝ (Fin 2)) ↦ Real.arctan (q 0 / q 1)) t (x, v) := by
  have hr : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (x 0)]
  have hdiv := hasFDerivAt_div_real (hasFDerivAt_coord (0 : Fin 2) x)
    (hasFDerivAt_coord (1 : Fin 2) x) hy
  have harctan : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (q 0 / q 1))
      ((1 + (x 0 / x 1) ^ 2)⁻¹ •
        ((x 1 ^ 2)⁻¹ • (x 1 • projCLM (0 : Fin 2) - x 0 • projCLM (1 : Fin 2)))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (x 0 / x 1)).comp_hasFDerivAt x hdiv
  rw [ex2L2b_apply, totalTimeDeriv_def, deriv_const, zero_add, Fin.sum_univ_two]
  simp only [partialDeriv_apply, harctan.fderiv, smul_apply, sub_apply, projCLM,
    PiLp.proj_apply, PiLp.single_apply, smul_eq_mul]
  have hdenom : 1 + (x 0 / x 1) ^ 2 ≠ 0 := by positivity
  norm_num; field_simp [hy, hr, hdenom]; ring

/-- Euler--Lagrange derivative of `ex2L2b` vanishes everywhere on `x² + y² ≠ 0`. -/
theorem eulerLagrange_ex2L2b {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) (k : Fin 2) :
    eulerLagrange ex2L2b γ t k = 0 := by
  have hx := hasDerivAt_coord hγ 0; have hy := hasDerivAt_coord hγ 1
  have hr2 : HasDerivAt (fun s ↦ γ s 0 ^ 2 + γ s 1 ^ 2)
      (2 * γ t 0 * deriv γ t 0 + 2 * γ t 1 * deriv γ t 1) t := by
    simpa [Nat.cast_ofNat, pow_one, mul_assoc] using (hx.fun_pow 2).fun_add (hy.fun_pow 2)
  rw [eulerLagrange_def]; simp only [velPartial_ex2L2b, posPartial_ex2L2b t hr]
  fin_cases k
  · simp only [Fin.zero_eta, ↓reduceIte]; rw [(hy.fun_div hr2 hr).deriv]; field_simp [hr]; ring
  · have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte]
    rw [(hx.fun_neg.fun_div hr2 hr).deriv]; field_simp [hr]; ring

/-- Velocity Jacobian `W₁` for Example 2(b): `[[2x, 2y], [y/(x²+y²), -x/(x²+y²)]]`. -/
theorem ex2B_velocityJacobian (t : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    velocityJacobian ex2FamB t x v =
      Matrix.of ![![2 * x 0, 2 * x 1],
        ![x 1 / (x 0 ^ 2 + x 1 ^ 2), -x 0 / (x 0 ^ 2 + x 1 ^ 2)]] := by
  ext i j; rw [velocityJacobian_apply, ex2FamB_def]
  fin_cases i <;> fin_cases j <;> simp [-velPartial_apply, velPartial_ex2L1, velPartial_ex2L2b]

/-- Determinant of `W₁` for Example 2(b) is identically `-2` on `x² + y² ≠ 0`. -/
theorem ex2B_det_velocityJacobian (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hr : x 0 ^ 2 + x 1 ^ 2 ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    (velocityJacobian ex2FamB t x v).det = -2 := by
  rw [ex2B_velocityJacobian, Matrix.det_fin_two]; simp; field_simp [hr]; ring

/-- Euler--Lagrange matrix `Ω₁` for Example 2(b) vanishes on `x² + y² ≠ 0`. -/
theorem ex2B_eulerLagrangeMatrix {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) :
    eulerLagrangeMatrix ex2FamB γ t = 0 := by
  ext i j; rw [eulerLagrangeMatrix_apply, ex2FamB_def]
  fin_cases i <;> simp [eulerLagrange_ex2L1 hγ, eulerLagrange_ex2L2b hγ hr]

/-- Transpositional matrix `A = W₁⁻¹ Ω₁ = 0` for Example 2(b). -/
theorem ex2B_matrix_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) :
    (velocityJacobian ex2FamB t (γ t) (deriv γ t))⁻¹ * eulerLagrangeMatrix ex2FamB γ t = 0 := by
  rw [ex2B_eulerLagrangeMatrix hγ hr, Matrix.mul_zero]

/-- MVM equations for Example 2(b) coincide directly with the classical equations (Eq. (33))
with `μ = λ̇`: `ẍ = -∂_x U + 2 x λ̇`, `ÿ = -∂_y U + 2 y λ̇`. -/
theorem ex2B_mvm_equations (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    (∀ ν : Fin 2, modifiedEulerLagrange (fun _ ↦ 0) (ex2L0 U) γ t ν =
      deriv lam t * velPartial ex2L1 t (γ t) (deriv γ t) ν) ↔
    (deriv (deriv γ) t 0 = -partialDeriv U (γ t) 0 + 2 * γ t 0 * deriv lam t ∧
      deriv (deriv γ) t 1 =
        -partialDeriv U (γ t) 1 + 2 * γ t 1 * deriv lam t) := by
  simp only [modifiedEulerLagrange_zero_matrix, Fin.forall_fin_two, eulerLagrange_ex2L0 U hγ,
    velPartial_ex2L1]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Transpositional relations (Eq. (60)) for Example 2(b) vanish identically. -/
theorem ex2B_transpositionalRel_iff (δx δv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    SatisfiesTranspositionalRel (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) δx δv t ↔
      (δv t 0 - deriv δx t 0 = 0 ∧ δv t 1 - deriv δx t 1 = 0) := by
  simp [satisfiesTranspositionalRel_iff, Fin.forall_fin_two]

/-- Condition Eq. (34) holds trivially for Eq. (60). -/
theorem ex2B_nat1 {δx δv : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hrel : SatisfiesTranspositionalRel (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) δx δv t) :
    γ t 0 * (δv t 0 - deriv δx t 0) + γ t 1 * (δv t 1 - deriv δx t 1) = 0 := by
  obtain ⟨h0, h1⟩ := (ex2B_transpositionalRel_iff δx δv t).mp hrel; rw [h0, h1]; ring

end Example2

/-! ### Example 3: Gantmacher's 4D Rod System (`main.tex` L2528--2700) -/

section Example3

/-- Coordinate change from particle coordinates `q = (q₁, r₁, q₂, r₂)` to relative/midpoint
coordinates `x = ((q₂ - q₁)/2, (r₂ - r₁)/2, (r₁ + r₂)/2, (q₁ + q₂)/2)`. -/
noncomputable def gantmacherCoordToX (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(q 2 - q 0) / 2, (q 3 - q 1) / 2, (q 1 + q 3) / 2, (q 0 + q 2) / 2]

/-- Inverse coordinate change `(x₁, x₂, x₃, x₄) ↦ (x₄ - x₁, x₃ - x₂, x₄ + x₁, x₃ + x₂)`. -/
noncomputable def gantmacherXToCoord (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 3 - x 0, x 2 - x 1, x 3 + x 0, x 2 + x 1]

/-- `gantmacherXToCoord` is a left inverse to `gantmacherCoordToX`. -/
theorem gantmacherXToCoord_coordToX (q : EuclideanSpace ℝ (Fin 4)) :
    gantmacherXToCoord (gantmacherCoordToX q) = q := by
  ext i; fin_cases i <;> simp [gantmacherXToCoord, gantmacherCoordToX] <;> ring

/-- `gantmacherXToCoord` is a right inverse to `gantmacherCoordToX`. -/
theorem gantmacherCoordToX_xToCoord (x : EuclideanSpace ℝ (Fin 4)) :
    gantmacherCoordToX (gantmacherXToCoord x) = x := by
  ext i; fin_cases i <;> simp [gantmacherXToCoord, gantmacherCoordToX]

/-- Reduced Lagrangian `L̃ = (1/2) ∑ ẋ_j² - g x₃` for Gantmacher's system on `ℝ⁴`. -/
noncomputable def gantmacherL0 (g : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
  fun _ xv ↦ (xv.2 0 ^ 2 + xv.2 1 ^ 2 + xv.2 2 ^ 2 + xv.2 3 ^ 2) / 2 - g * xv.1 2

/-- Evaluation of `gantmacherL0`. -/
@[simp] theorem gantmacherL0_apply (g t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    gantmacherL0 g t xv =
      (xv.2 0 ^ 2 + xv.2 1 ^ 2 + xv.2 2 ^ 2 + xv.2 3 ^ 2) / 2 - g * xv.1 2 := by rfl

/-- First constraint `L₁ = x₁ ẋ₁ + x₂ ẋ₂` (fixed rod length). -/
def gantmacherL1 : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
  fun _ xv ↦ xv.1 0 * xv.2 0 + xv.1 1 * xv.2 1

/-- Evaluation of `gantmacherL1`. -/
@[simp] theorem gantmacherL1_apply (t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    gantmacherL1 t xv = xv.1 0 * xv.2 0 + xv.1 1 * xv.2 1 := by rfl

/-- Second constraint `L₂ = x₁ ẋ₃ - x₂ ẋ₄` (midpoint velocity aligned along the rod). -/
def gantmacherL2 : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
  fun _ xv ↦ xv.1 0 * xv.2 2 - xv.1 1 * xv.2 3

/-- Evaluation of `gantmacherL2`. -/
@[simp] theorem gantmacherL2_apply (t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    gantmacherL2 t xv = xv.1 0 * xv.2 2 - xv.1 1 * xv.2 3 := by rfl

/-- First auxiliary function `L₃ = -x₁ ẋ₂ + x₂ ẋ₁`. -/
def gantmacherL3 : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
  fun _ xv ↦ -xv.1 0 * xv.2 1 + xv.1 1 * xv.2 0

/-- Evaluation of `gantmacherL3`. -/
@[simp] theorem gantmacherL3_apply (t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    gantmacherL3 t xv = -xv.1 0 * xv.2 1 + xv.1 1 * xv.2 0 := by rfl

/-- Second auxiliary function `L₄ = x₂ ẋ₃ + x₁ ẋ₄`. -/
def gantmacherL4 : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
  fun _ xv ↦ xv.1 1 * xv.2 2 + xv.1 0 * xv.2 3

/-- Evaluation of `gantmacherL4`. -/
@[simp] theorem gantmacherL4_apply (t : ℝ)
    (xv : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    gantmacherL4 t xv = xv.1 1 * xv.2 2 + xv.1 0 * xv.2 3 := by rfl

/-- Complete family `(L₁, L₂, L₃, L₄)` for Example 3. -/
def gantmacherFam : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
  ![gantmacherL1, gantmacherL2, gantmacherL3, gantmacherL4]

/-- Definitional formula for `gantmacherFam`. -/
theorem gantmacherFam_def :
    gantmacherFam = ![gantmacherL1, gantmacherL2, gantmacherL3, gantmacherL4] := by rfl

/-- Transformation of rod length, equal-mass Lagrangian, and constraints under
`gantmacherCoordToX`. -/
theorem gantmacher_coord_transform (g t : ℝ) (q v : EuclideanSpace ℝ (Fin 4)) :
    let x := gantmacherCoordToX q
    let w := gantmacherCoordToX v
    (x 0 ^ 2 + x 1 ^ 2 = ((q 0 - q 2) ^ 2 + (q 1 - q 3) ^ 2) / 4) ∧
    ((v 0 ^ 2 + v 2 ^ 2 + v 1 ^ 2 + v 3 ^ 2) / 2 - g * (q 1 + q 3) =
      2 * gantmacherL0 g t (x, w)) ∧
    ((q 2 - q 0) * (v 2 - v 0) + (q 3 - q 1) * (v 3 - v 1) = 4 * gantmacherL1 t (x, w)) ∧
    ((q 2 - q 0) * (v 3 + v 1) - (q 3 - q 1) * (v 2 + v 0) = 4 * gantmacherL2 t (x, w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gantmacherCoordToX] <;> ring

/-- Under the printed sign `x₂ = (r₁ - r₂)/2`, the second constraint transforms to
`4(x₁ ẋ₃ + x₂ ẋ₄) = 4 L₂ + 8 x₂ ẋ₄` rather than `4 L₂ = 4(x₁ ẋ₃ - x₂ ẋ₄)`. -/
theorem gantmacher_printed_coord_sign (t : ℝ) (q v : EuclideanSpace ℝ (Fin 4)) :
    let x : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![(q 2 - q 0) / 2, (q 1 - q 3) / 2, (q 1 + q 3) / 2, (q 0 + q 2) / 2]
    let w : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![(v 2 - v 0) / 2, (v 1 - v 3) / 2, (v 1 + v 3) / 2, (v 0 + v 2) / 2]
    (q 2 - q 0) * (v 3 + v 1) - (q 3 - q 1) * (v 2 + v 0) =
      4 * gantmacherL2 t (x, w) + 8 * x 1 * w 3 := by
  simp [gantmacherL2_apply]; ring

/-- Exact transpositional matrix `A = W₁⁻¹ Ω₁` for Gantmacher's system along a curve `γ`. -/
noncomputable def gantmacherMatA (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let x1 := γ t 0; let x2 := γ t 1
  let v1 := deriv γ t 0; let v2 := deriv γ t 1; let v3 := deriv γ t 2; let v4 := deriv γ t 3
  let r2 := x1 ^ 2 + x2 ^ 2
  Matrix.of
    ![![2 * x2 * v2 / r2, -2 * x2 * v1 / r2, 0, 0],
      ![-2 * x1 * v2 / r2, 2 * x1 * v1 / r2, 0, 0],
      ![-(x1 * v3 + x2 * v4) / r2, (x1 * v4 - x2 * v3) / r2,
        (x1 * v1 + x2 * v2) / r2, (x2 * v1 - x1 * v2) / r2],
      ![(x2 * v3 - x1 * v4) / r2, -(x1 * v3 + x2 * v4) / r2,
        (x1 * v2 - x2 * v1) / r2, (x1 * v1 + x2 * v2) / r2]]

/-- Definitional formula for `gantmacherMatA`. -/
theorem gantmacherMatA_def (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    gantmacherMatA γ t =
      let x1 := γ t 0; let x2 := γ t 1
      let v1 := deriv γ t 0; let v2 := deriv γ t 1; let v3 := deriv γ t 2; let v4 := deriv γ t 3
      let r2 := x1 ^ 2 + x2 ^ 2
      Matrix.of
        ![![2 * x2 * v2 / r2, -2 * x2 * v1 / r2, 0, 0],
          ![-2 * x1 * v2 / r2, 2 * x1 * v1 / r2, 0, 0],
          ![-(x1 * v3 + x2 * v4) / r2, (x1 * v4 - x2 * v3) / r2,
            (x1 * v1 + x2 * v2) / r2, (x2 * v1 - x1 * v2) / r2],
          ![(x2 * v3 - x1 * v4) / r2, -(x1 * v3 + x2 * v4) / r2,
            (x1 * v2 - x2 * v1) / r2, (x1 * v1 + x2 * v2) / r2]] := by rfl

/-- Velocity partial derivatives of `gantmacherL0`: `∂L̃/∂v_k = v_k`. -/
theorem velPartial_gantmacherL0 (g t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    velPartial (gantmacherL0 g) t x v k = v k := by
  have hsum := (((hasFDerivAt_coord_sq (0 : Fin 4) v).fun_add
    (hasFDerivAt_coord_sq (1 : Fin 4) v)).fun_add
    (hasFDerivAt_coord_sq (2 : Fin 4) v)).fun_add (hasFDerivAt_coord_sq (3 : Fin 4) v)
  have hmul := (hsum.mul_const (2 : ℝ)⁻¹).fun_sub (hasFDerivAt_const (g * x 2) v)
  have hfun : (fun u : EuclideanSpace ℝ (Fin 4) ↦
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (2 : ℝ)⁻¹ - g * x 2) =
      fun u ↦ (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) / 2 - g * x 2 := by
    ext u; rw [div_eq_mul_inv]
  rw [hfun] at hmul; rw [velPartial_apply]
  change fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 4) ↦
    (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) / 2 - g * x 2) v _ = v k
  rw [hmul.fderiv]; fin_cases k <;> simp [projCLM, PiLp.proj_apply]

/-- Position partial derivatives of `gantmacherL0`: `-g` in coordinate `x₃` and `0` elsewhere. -/
theorem posPartial_gantmacherL0 (g t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    posPartial (gantmacherL0 g) t x v k = if k = 2 then -g else 0 := by
  have h := (hasFDerivAt_const ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2) x).fun_sub
    ((hasFDerivAt_coord (2 : Fin 4) x).const_mul g)
  rw [posPartial_apply]
  change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
    (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 - g * y 2) x _ = _
  rw [h.fderiv]; fin_cases k <;> simp [projCLM, PiLp.proj_apply]

/-- Euler--Lagrange derivative of `gantmacherL0`: `(ẍ₁, ẍ₂, ẍ₃ + g, ẍ₄)`. -/
theorem eulerLagrange_gantmacherL0 (g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (k : Fin 4) :
    eulerLagrange (gantmacherL0 g) γ t k = deriv (deriv γ) t k + if k = 2 then g else 0 := by
  rw [eulerLagrange_def]; simp only [velPartial_gantmacherL0, posPartial_gantmacherL0]
  rw [deriv_coord_eq ((hγ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero) k]
  split_ifs <;> ring

/-- Velocity partials of `L₁ = x₁ ẋ₁ + x₂ ẋ₂`. -/
theorem velPartial_gantmacherL1 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    velPartial gantmacherL1 t x v k = (if k = 0 then x 0 else 0) + (if k = 1 then x 1 else 0) :=
  velPartial_lin2 (x 0) (x 1) 0 1 t x v k

/-- Velocity partials of `L₂ = x₁ ẋ₃ - x₂ ẋ₄`. -/
theorem velPartial_gantmacherL2 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    velPartial gantmacherL2 t x v k =
      (if k = 2 then x 0 else 0) + (if k = 3 then -x 1 else 0) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin 4) ↦ gantmacherL2 t (x, u)) =
      fun u ↦ x 0 * u 2 + (-x 1) * u 3 := by ext u; simp [gantmacherL2_apply]; ring
  rw [velPartial_apply, heq]
  simpa [velPartial_apply] using velPartial_lin2 (x 0) (-x 1) 2 3 t x v k

/-- Velocity partials of `L₃ = -x₁ ẋ₂ + x₂ ẋ₁`. -/
theorem velPartial_gantmacherL3 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    velPartial gantmacherL3 t x v k = (if k = 1 then -x 0 else 0) + (if k = 0 then x 1 else 0) :=
  velPartial_lin2 (-x 0) (x 1) 1 0 t x v k

/-- Velocity partials of `L₄ = x₂ ẋ₃ + x₁ ẋ₄`. -/
theorem velPartial_gantmacherL4 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    velPartial gantmacherL4 t x v k = (if k = 2 then x 1 else 0) + (if k = 3 then x 0 else 0) :=
  velPartial_lin2 (x 1) (x 0) 2 3 t x v k

private theorem posPartial_gantmacherL1 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    posPartial gantmacherL1 t x v k = (if k = 0 then v 0 else 0) + (if k = 1 then v 1 else 0) :=
  posPartial_lin2 (v 0) (v 1) 0 1 t x v k

private theorem posPartial_gantmacherL2 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    posPartial gantmacherL2 t x v k =
      (if k = 0 then v 2 else 0) + (if k = 1 then -v 3 else 0) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 4) ↦ gantmacherL2 t (y, v)) =
      fun y ↦ y 0 * v 2 + y 1 * (-v 3) := by ext y; simp [gantmacherL2_apply]; ring
  rw [posPartial_apply, heq]
  simpa [posPartial_apply] using posPartial_lin2 (v 2) (-v 3) 0 1 t x v k

private theorem posPartial_gantmacherL3 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    posPartial gantmacherL3 t x v k =
      (if k = 0 then -v 1 else 0) + (if k = 1 then v 0 else 0) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 4) ↦ gantmacherL3 t (y, v)) =
      fun y ↦ y 0 * (-v 1) + y 1 * v 0 := by ext y; simp [gantmacherL3_apply]
  rw [posPartial_apply, heq]
  simpa [posPartial_apply] using posPartial_lin2 (-v 1) (v 0) 0 1 t x v k

private theorem posPartial_gantmacherL4 (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    posPartial gantmacherL4 t x v k = (if k = 1 then v 2 else 0) + (if k = 0 then v 3 else 0) :=
  posPartial_lin2 (v 2) (v 3) 1 0 t x v k

/-- Velocity Jacobian `W₁` for Gantmacher's system. -/
theorem gantmacher_velocityJacobian (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) :
    velocityJacobian gantmacherFam t x v =
      Matrix.of ![![x 0, x 1, 0, 0], ![0, 0, x 0, -x 1],
        ![x 1, -x 0, 0, 0], ![0, 0, x 1, x 0]] := by
  ext i j; rw [velocityJacobian_apply, gantmacherFam_def]
  fin_cases i <;> fin_cases j <;>
    simp [-velPartial_apply, velPartial_gantmacherL1, velPartial_gantmacherL2,
      velPartial_gantmacherL3, velPartial_gantmacherL4]

/-- Determinant of `W₁` for Gantmacher's system: `det W₁ = (x₁² + x₂²)²`. -/
theorem gantmacher_det_velocityJacobian (t : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) :
    (velocityJacobian gantmacherFam t x v).det = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
  rw [gantmacher_velocityJacobian, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]; ring

/-- On the fixed-length rod locus `x₁² + x₂² = l² / 4`, `det W₁ = l⁴ / 16`
(nonzero for `l ≠ 0`). -/
theorem gantmacher_det_velocityJacobian_rod (t l : ℝ) (x v : EuclideanSpace ℝ (Fin 4))
    (hrod : x 0 ^ 2 + x 1 ^ 2 = l ^ 2 / 4) :
    (velocityJacobian gantmacherFam t x v).det = l ^ 4 / 16 := by
  rw [gantmacher_det_velocityJacobian, hrod]; ring

/-- Euler--Lagrange matrix `Ω₁` for Gantmacher's system along any differentiable curve `γ`. -/
theorem gantmacher_eulerLagrangeMatrix {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    eulerLagrangeMatrix gantmacherFam γ t =
      Matrix.of
        ![![0, 0, 0, 0],
          ![-deriv γ t 2, deriv γ t 3, deriv γ t 0, -deriv γ t 1],
          ![2 * deriv γ t 1, -2 * deriv γ t 0, 0, 0],
          ![-deriv γ t 3, -deriv γ t 2, deriv γ t 1, deriv γ t 0]] := by
  have hd0 := hasDerivAt_coord hγ 0; have hd1 := hasDerivAt_coord hγ 1
  ext i j; rw [eulerLagrangeMatrix_apply, gantmacherFam_def]
  fin_cases i <;> fin_cases j <;>
    simp only [eulerLagrange_def, velPartial_gantmacherL1, velPartial_gantmacherL2,
      velPartial_gantmacherL3, velPartial_gantmacherL4, posPartial_gantmacherL1,
      posPartial_gantmacherL2, posPartial_gantmacherL3, posPartial_gantmacherL4,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Nat.succ_eq_add_one, Nat.reduceAdd, add_zero, zero_add, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val, cons_val_fin_one, deriv_const']
  all_goals try rw [hd0.deriv]
  all_goals try rw [hd1.deriv]
  all_goals try rw [hd0.fun_neg.deriv]
  all_goals try rw [hd1.fun_neg.deriv]
  all_goals ring

/-- Matrix equation `W₁ * A = Ω₁` for Gantmacher's system whenever `x₁² + x₂² ≠ 0`. -/
theorem gantmacher_matrix_mul {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) :
    velocityJacobian gantmacherFam t (γ t) (deriv γ t) * gantmacherMatA γ t =
      eulerLagrangeMatrix gantmacherFam γ t := by
  rw [gantmacher_velocityJacobian, gantmacher_eulerLagrangeMatrix hγ, gantmacherMatA_def]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hr] <;> ring

/-- Explicit inverse formula `A = W₁⁻¹ * Ω₁` for Gantmacher's system whenever `x₁² + x₂² ≠ 0`. -/
theorem gantmacher_matrix_eq_inv_mul {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) :
    (velocityJacobian gantmacherFam t (γ t) (deriv γ t))⁻¹ *
      eulerLagrangeMatrix gantmacherFam γ t = gantmacherMatA γ t := by
  refine inv_mul_eq_of_det_ne_zero ?_ (gantmacher_matrix_mul hγ hr)
  rw [gantmacher_det_velocityJacobian]; exact pow_ne_zero 2 hr

private theorem gantmacher_constraint_derivs {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hdL1 : deriv (fun s ↦ gantmacherL1 s (γ s, deriv γ s)) t = 0)
    (hdL2 : deriv (fun s ↦ gantmacherL2 s (γ s, deriv γ s)) t = 0) :
    (deriv γ t 0 * deriv γ t 0 + γ t 0 * deriv (deriv γ) t 0 +
      (deriv γ t 1 * deriv γ t 1 + γ t 1 * deriv (deriv γ) t 1) = 0) ∧
    (deriv γ t 0 * deriv γ t 2 + γ t 0 * deriv (deriv γ) t 2 -
      (deriv γ t 1 * deriv γ t 3 + γ t 1 * deriv (deriv γ) t 3) = 0) := by
  have hdγ := hγ.differentiableAt two_ne_zero
  have hx0 := hasDerivAt_coord hdγ 0; have hx1 := hasDerivAt_coord hdγ 1
  have hv0 := hasDerivAt_deriv_coord hγ 0; have hv1 := hasDerivAt_deriv_coord hγ 1
  have hv2 := hasDerivAt_deriv_coord hγ 2; have hv3 := hasDerivAt_deriv_coord hγ 3
  exact ⟨by rw [← ((hx0.fun_mul hv0).fun_add (hx1.fun_mul hv1)).deriv]; exact hdL1,
    by rw [← ((hx0.fun_mul hv2).fun_sub (hx1.fun_mul hv3)).deriv]; exact hdL2⟩

/-- Classical d'Alembert--Lagrange equations (Eq. (33)) for Gantmacher's system coincide with
Eq. (61): `ẍ₁ = μ₁ x₁`, `ẍ₂ = μ₁ x₂`, `ẍ₃ = -g + μ₂ x₁`, `ẍ₄ = -μ₂ x₂`. -/
theorem gantmacher_classical_iff (g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {μ : Fin 2 → ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    (∀ ν : Fin 4, eulerLagrange (gantmacherL0 g) γ t ν =
      ∑ α : Fin 2, μ α *
        velPartial (gantmacherFam (Fin.castLE (by omega : 2 ≤ 4) α)) t (γ t) (deriv γ t) ν) ↔
    (deriv (deriv γ) t 0 = μ 0 * γ t 0 ∧ deriv (deriv γ) t 1 = μ 0 * γ t 1 ∧
      deriv (deriv γ) t 2 = -g + μ 1 * γ t 0 ∧ deriv (deriv γ) t 3 = -μ 1 * γ t 1) := by
  have hc0 : Fin.castLE (by omega : 2 ≤ 4) 0 = 0 := rfl
  have hc1 : Fin.castLE (by omega : 2 ≤ 4) 1 = 1 := rfl
  simp only [forall_fin_four, eulerLagrange_gantmacherL0 g hγ, Fin.sum_univ_two, hc0, hc1,
    gantmacherFam_def, Matrix.cons_val_zero, Matrix.cons_val_one, velPartial_gantmacherL1,
    velPartial_gantmacherL2, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, mul_zero]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Differentiating `L₁ = 0` and `L₂ = 0` along a solution of Eq. (61) yields the classical
multipliers (Eq. (62)). -/
theorem gantmacher_classical_multipliers (g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {μ : Fin 2 → ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0)
    (heq : ∀ ν : Fin 4, eulerLagrange (gantmacherL0 g) γ t ν =
      ∑ α : Fin 2, μ α *
        velPartial (gantmacherFam (Fin.castLE (by omega : 2 ≤ 4) α)) t (γ t) (deriv γ t) ν)
    (hdL1 : deriv (fun s ↦ gantmacherL1 s (γ s, deriv γ s)) t = 0)
    (hdL2 : deriv (fun s ↦ gantmacherL2 s (γ s, deriv γ s)) t = 0) :
    μ 0 = -(deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) / (γ t 0 ^ 2 + γ t 1 ^ 2) ∧
      μ 1 = (deriv γ t 1 * deriv γ t 3 - deriv γ t 0 * deriv γ t 2 + g * γ t 0) /
        (γ t 0 ^ 2 + γ t 1 ^ 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := (gantmacher_classical_iff g hγ).mp heq
  obtain ⟨hL1', hL2'⟩ := gantmacher_constraint_derivs hγ hdL1 hdL2
  exact ⟨by field_simp [hr]; linear_combination hL1' - γ t 0 * h0 - γ t 1 * h1,
    by field_simp [hr]; linear_combination hL2' - γ t 0 * h2 + γ t 1 * h3⟩

/-- Constrained MVM equations (Eq. (63)) for Gantmacher's system on `L₁ = 0`. -/
theorem gantmacher_mvm_equations (g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {lam : Fin 2 → ℝ → ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0) (hL1 : gantmacherL1 t (γ t, deriv γ t) = 0) :
    (∀ ν : Fin 4, modifiedEulerLagrange (gantmacherMatA γ) (gantmacherL0 g) γ t ν =
      ∑ α : Fin 2, deriv (lam α) t *
        velPartial (gantmacherFam (Fin.castLE (by omega : 2 ≤ 4) α)) t (γ t) (deriv γ t) ν) ↔
    (deriv (deriv γ) t 0 = γ t 0 * (deriv (lam 0) t -
        (2 * deriv γ t 0 ^ 2 + 2 * deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2 + deriv γ t 3 ^ 2) /
          (γ t 0 ^ 2 + γ t 1 ^ 2)) ∧
      deriv (deriv γ) t 1 = γ t 1 * (deriv (lam 0) t -
        (2 * deriv γ t 0 ^ 2 + 2 * deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2 + deriv γ t 3 ^ 2) /
          (γ t 0 ^ 2 + γ t 1 ^ 2)) ∧
      deriv (deriv γ) t 2 = -deriv γ t 3 * (γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1) /
        (γ t 0 ^ 2 + γ t 1 ^ 2) + γ t 0 * deriv (lam 1) t - g ∧
      deriv (deriv γ) t 3 = deriv γ t 2 * (γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1) /
        (γ t 0 ^ 2 + γ t 1 ^ 2) - γ t 1 * deriv (lam 1) t) := by
  have hc0 : Fin.castLE (by omega : 2 ≤ 4) 0 = 0 := rfl
  have hc1 : Fin.castLE (by omega : 2 ≤ 4) 1 = 1 := rfl
  rw [gantmacherL1_apply] at hL1
  simp only [forall_fin_four, modifiedEulerLagrange_def, eulerLagrange_gantmacherL0 g hγ,
    velPartial_gantmacherL0, Fin.sum_univ_four, Fin.sum_univ_two, hc0, hc1, gantmacherMatA_def,
    gantmacherFam_def, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, Nat.succ_eq_add_one,
    Nat.reduceAdd, neg_mul, neg_add_rev, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, cons_val, velPartial_gantmacherL1, velPartial_gantmacherL2, zero_mul, zero_add]
  set x1 := γ t 0; set x2 := γ t 1; set v1 := deriv γ t 0; set v2 := deriv γ t 1
  set v3 := deriv γ t 2; set v4 := deriv γ t 3; set r2 := x1 ^ 2 + x2 ^ 2
  have hid0 : 2 * x2 * v2 / r2 * v1 + -2 * x1 * v2 / r2 * v2 + -(x1 * v3 + x2 * v4) / r2 * v3 +
      (x2 * v3 - x1 * v4) / r2 * v4 =
      -x1 * (2 * v1 ^ 2 + 2 * v2 ^ 2 + v3 ^ 2 + v4 ^ 2) / r2 := by
    field_simp [hr]; linear_combination 2 * v1 * hL1
  have hid1 : -2 * x2 * v1 / r2 * v1 + 2 * x1 * v1 / r2 * v2 + (x1 * v4 - x2 * v3) / r2 * v3 +
      -(x1 * v3 + x2 * v4) / r2 * v4 =
      -x2 * (2 * v1 ^ 2 + 2 * v2 ^ 2 + v3 ^ 2 + v4 ^ 2) / r2 := by
    field_simp [hr]; linear_combination 2 * v2 * hL1
  have hid2 : (x1 * v1 + x2 * v2) / r2 * v3 + (x1 * v2 - x2 * v1) / r2 * v4 =
      -v4 * (x2 * v1 - x1 * v2) / r2 := by field_simp [hr]; linear_combination v3 * hL1
  have hid3 : (x2 * v1 - x1 * v2) / r2 * v3 + (x1 * v1 + x2 * v2) / r2 * v4 =
      v3 * (x2 * v1 - x1 * v2) / r2 := by field_simp [hr]; linear_combination v4 * hL1
  constructor <;> rintro ⟨h0, h1, h2, h3⟩
  · exact ⟨by linear_combination h0 + hid0, by linear_combination h1 + hid1,
      by linear_combination h2 + hid2, by linear_combination h3 + hid3⟩
  · exact ⟨by linear_combination h0 - hid0, by linear_combination h1 - hid1,
      by linear_combination h2 - hid2, by linear_combination h3 - hid3⟩

/-- Differentiating `L₁ = 0` and `L₂ = 0` along a solution of Eq. (63) uniquely determines the
MVM multiplier derivatives `λ̇₁` and `λ̇₂`. -/
theorem gantmacher_mvm_multipliers (g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {lam : Fin 2 → ℝ → ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0)
    (hL1 : gantmacherL1 t (γ t, deriv γ t) = 0)
    (heq : ∀ ν : Fin 4, modifiedEulerLagrange (gantmacherMatA γ) (gantmacherL0 g) γ t ν =
      ∑ α : Fin 2, deriv (lam α) t *
        velPartial (gantmacherFam (Fin.castLE (by omega : 2 ≤ 4) α)) t (γ t) (deriv γ t) ν)
    (hdL1 : deriv (fun s ↦ gantmacherL1 s (γ s, deriv γ s)) t = 0)
    (hdL2 : deriv (fun s ↦ gantmacherL2 s (γ s, deriv γ s)) t = 0) :
    deriv (lam 0) t =
        (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2 + deriv γ t 3 ^ 2) /
          (γ t 0 ^ 2 + γ t 1 ^ 2) ∧
      deriv (lam 1) t = g * γ t 0 / (γ t 0 ^ 2 + γ t 1 ^ 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := (gantmacher_mvm_equations g hγ hr hL1).mp heq
  obtain ⟨hL1', hL2'⟩ := gantmacher_constraint_derivs hγ hdL1 hdL2
  rw [gantmacherL1_apply] at hL1
  constructor
  · rw [h0, h1] at hL1'; field_simp [hr] at hL1' ⊢
    have hfac : (γ t 0 ^ 2 + γ t 1 ^ 2) * (deriv (lam 0) t * (γ t 0 ^ 2 + γ t 1 ^ 2) -
        (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2 + deriv γ t 3 ^ 2)) = 0 := by
      linear_combination hL1'
    linarith [(mul_eq_zero.mp hfac).resolve_left hr]
  · rw [h2, h3] at hL2'
    have hprod : (γ t 0 * deriv γ t 0 + γ t 1 * deriv γ t 1) *
        (γ t 0 * deriv γ t 2 - γ t 1 * deriv γ t 3) = 0 := by rw [hL1, zero_mul]
    field_simp [hr] at hL2' ⊢
    have hfac : (γ t 0 ^ 2 + γ t 1 ^ 2) *
        (deriv (lam 1) t * (γ t 0 ^ 2 + γ t 1 ^ 2) - g * γ t 0) = 0 := by
      linear_combination hL2' - hprod
    linarith [(mul_eq_zero.mp hfac).resolve_left hr]

/-- Substituting `λ̇₁, λ̇₂` into Eq. (63) recovers the exact classical acceleration equations
Eqs. (61)--(62) everywhere on `x₁² + x₂² ≠ 0`. -/
theorem gantmacher_mvm_eq_classical (g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {lam : Fin 2 → ℝ → ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0)
    (hL1 : gantmacherL1 t (γ t, deriv γ t) = 0) (hL2 : gantmacherL2 t (γ t, deriv γ t) = 0)
    (heq : ∀ ν : Fin 4, modifiedEulerLagrange (gantmacherMatA γ) (gantmacherL0 g) γ t ν =
      ∑ α : Fin 2, deriv (lam α) t *
        velPartial (gantmacherFam (Fin.castLE (by omega : 2 ≤ 4) α)) t (γ t) (deriv γ t) ν)
    (hdL1 : deriv (fun s ↦ gantmacherL1 s (γ s, deriv γ s)) t = 0)
    (hdL2 : deriv (fun s ↦ gantmacherL2 s (γ s, deriv γ s)) t = 0) :
    deriv (deriv γ) t 0 = -γ t 0 * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) /
        (γ t 0 ^ 2 + γ t 1 ^ 2) ∧
      deriv (deriv γ) t 1 = -γ t 1 * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) /
        (γ t 0 ^ 2 + γ t 1 ^ 2) ∧
      deriv (deriv γ) t 2 = -g + γ t 0 *
        (deriv γ t 1 * deriv γ t 3 - deriv γ t 0 * deriv γ t 2 + g * γ t 0) /
          (γ t 0 ^ 2 + γ t 1 ^ 2) ∧
      deriv (deriv γ) t 3 = -γ t 1 *
        (deriv γ t 1 * deriv γ t 3 - deriv γ t 0 * deriv γ t 2 + g * γ t 0) /
          (γ t 0 ^ 2 + γ t 1 ^ 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := (gantmacher_mvm_equations g hγ hr hL1).mp heq
  obtain ⟨hl1, hl2⟩ := gantmacher_mvm_multipliers g hγ hr hL1 heq hdL1 hdL2
  rw [gantmacherL2_apply] at hL2
  exact ⟨by rw [h0, hl1]; field_simp [hr]; ring,
    by rw [h1, hl1]; field_simp [hr]; ring,
    by rw [h2, hl2]; field_simp [hr]; linear_combination deriv γ t 0 * hL2,
    by rw [h3, hl2]; field_simp [hr]; linear_combination -deriv γ t 1 * hL2⟩

/-- Direct equivalence between MVM (Eq. (12)) and classical (Eq. (33)) on `L₁ = L₂ = 0` via
`μ₁ = λ̇₁ - (2 ẋ₁² + 2 ẋ₂² + ẋ₃² + ẋ₄²)/(x₁² + x₂²)`,
`μ₂ = λ̇₂ - (ẋ₁ ẋ₃ - ẋ₂ ẋ₄)/(x₁² + x₂²)`. -/
theorem gantmacher_mvm_iff_classical (g : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {lam : Fin 2 → ℝ → ℝ} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0)
    (hL1 : gantmacherL1 t (γ t, deriv γ t) = 0) (hL2 : gantmacherL2 t (γ t, deriv γ t) = 0) :
    (∀ ν : Fin 4, modifiedEulerLagrange (gantmacherMatA γ) (gantmacherL0 g) γ t ν =
      ∑ α : Fin 2, deriv (lam α) t *
        velPartial (gantmacherFam (Fin.castLE (by omega : 2 ≤ 4) α)) t (γ t) (deriv γ t) ν) ↔
    (∀ ν : Fin 4, eulerLagrange (gantmacherL0 g) γ t ν =
      ∑ α : Fin 2,
        (![deriv (lam 0) t -
            (2 * deriv γ t 0 ^ 2 + 2 * deriv γ t 1 ^ 2 + deriv γ t 2 ^ 2 + deriv γ t 3 ^ 2) /
              (γ t 0 ^ 2 + γ t 1 ^ 2),
          deriv (lam 1) t -
            (deriv γ t 0 * deriv γ t 2 - deriv γ t 1 * deriv γ t 3) /
              (γ t 0 ^ 2 + γ t 1 ^ 2)] α) *
        velPartial (gantmacherFam (Fin.castLE (by omega : 2 ≤ 4) α)) t (γ t) (deriv γ t) ν) := by
  rw [gantmacher_mvm_equations g hγ hr hL1, gantmacher_classical_iff g hγ]
  rw [gantmacherL2_apply] at hL2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hid2 : -deriv γ t 3 * (γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1) /
        (γ t 0 ^ 2 + γ t 1 ^ 2) + γ t 0 * deriv (lam 1) t - g =
      -g + (deriv (lam 1) t - (deriv γ t 0 * deriv γ t 2 - deriv γ t 1 * deriv γ t 3) /
        (γ t 0 ^ 2 + γ t 1 ^ 2)) * γ t 0 := by
    field_simp [hr]; linear_combination deriv γ t 0 * hL2
  have hid3 : deriv γ t 2 * (γ t 1 * deriv γ t 0 - γ t 0 * deriv γ t 1) /
        (γ t 0 ^ 2 + γ t 1 ^ 2) - γ t 1 * deriv (lam 1) t =
      -(deriv (lam 1) t - (deriv γ t 0 * deriv γ t 2 - deriv γ t 1 * deriv γ t 3) /
        (γ t 0 ^ 2 + γ t 1 ^ 2)) * γ t 1 := by
    field_simp [hr]; linear_combination -deriv γ t 1 * hL2
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;>
    exact ⟨by rw [h0]; ring, by rw [h1]; ring, by rw [h2, hid2], by rw [h3, hid3]⟩

/-- Transpositional relations (Eq. (64)) for Gantmacher's system. -/
theorem gantmacher_transpositionalRel_iff (γ δx δv : ℝ → EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    SatisfiesTranspositionalRel (gantmacherMatA γ) δx δv t ↔
      let x1 := γ t 0; let x2 := γ t 1; let r2 := x1 ^ 2 + x2 ^ 2
      let v1 := deriv γ t 0; let v2 := deriv γ t 1; let v3 := deriv γ t 2; let v4 := deriv γ t 3
      let p1 := v1 * δx t 2 - v3 * δx t 0 + v4 * δx t 1 - v2 * δx t 3
      let p2 := v1 * δx t 3 - v4 * δx t 0 + v2 * δx t 2 - v3 * δx t 1
      (δv t 0 - deriv δx t 0 = -2 * x2 / r2 * (v1 * δx t 1 - v2 * δx t 0) ∧
        δv t 1 - deriv δx t 1 = 2 * x1 / r2 * (v1 * δx t 1 - v2 * δx t 0) ∧
        δv t 2 - deriv δx t 2 = x1 / r2 * p1 + x2 / r2 * p2 ∧
        δv t 3 - deriv δx t 3 = -x2 / r2 * p1 + x1 / r2 * p2) := by
  rw [satisfiesTranspositionalRel_iff, forall_fin_four]
  simp only [Fin.sum_univ_four, gantmacherMatA_def, Fin.isValue, Nat.succ_eq_add_one,
    Nat.reduceAdd, neg_mul, neg_add_rev, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, cons_val, zero_mul, add_zero]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;>
    exact ⟨by linear_combination h0, by linear_combination h1,
      by linear_combination h2, by linear_combination h3⟩

/-- Condition Eq. (34) holds identically for both constraints `L₁, L₂` under Eq. (64)
whenever `x₁² + x₂² ≠ 0`. -/
theorem gantmacher_nat1 {γ δx δv : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hr : γ t 0 ^ 2 + γ t 1 ^ 2 ≠ 0)
    (hrel : SatisfiesTranspositionalRel (gantmacherMatA γ) δx δv t) :
    (γ t 0 * (δv t 0 - deriv δx t 0) + γ t 1 * (δv t 1 - deriv δx t 1) = 0) ∧
      (γ t 0 * (δv t 2 - deriv δx t 2) - γ t 1 * (δv t 3 - deriv δx t 3) =
        -deriv γ t 2 * δx t 0 + deriv γ t 3 * δx t 1 +
          deriv γ t 0 * δx t 2 - deriv γ t 1 * δx t 3) := by
  obtain ⟨h0, h1, h2, h3⟩ := (gantmacher_transpositionalRel_iff γ δx δv t).mp hrel
  exact ⟨by rw [h0, h1]; ring, by rw [h2, h3]; field_simp [hr]; ring⟩

end Example3

end Papers.arxiv_1402_5827
