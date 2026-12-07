module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada and Sajad Salami,
"On $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v2),
https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.EllipticCurve.SplitTwoDescent
public import PaperLib.AlgebraicGeometry.Surface.EllipticSurface.WeierstrassPencil
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

/-!
# Split Cubic Elliptic Curves, Two-Torsion, and Two-Divisibility

This module develops the `2`-torsion and `2`-divisibility arithmetic of the canonical split cubic
Weierstrass curve `WeierstrassCurve.splitCubic α₁ α₂ α₃` (`y ^ 2 = (x - α₁) * (x - α₂) * (x - α₃)`),
reusing `PaperLib`'s `WeierstrassCurve.splitCubic` model and Knapp's `2`-divisibility /
halving infrastructure. It establishes the `2`-torsion subgroup `E[2](F) ≃+ ZMod 2 × ZMod 2`,
explicit duplication and `2`-torsion translation formulas, the `2`-divisibility criterion
(`P₀ ∈ 2 • E(F)` if and only if each `x₀ - αᵢ` is a square), the coordinate and four-point
descriptions of `4`-torsion fibers above `(α₃, 0)`, and the canonical `2`-torsion coset
representative bound over a linearly ordered field with `α₁ < α₂ < α₃`.

## Main declarations

* `rootPoint₁`, `rootPoint₂`, `rootPoint₃`:
  the three nonzero `2`-torsion points `(α₁, 0)`, `(α₂, 0)`, `(α₃, 0)` on
  `WeierstrassCurve.splitCubic α₁ α₂ α₃` (with defining equations `rootPoint₁_def`,
  `rootPoint₂_def`, `rootPoint₃_def`).
* `two_nsmul_eq_zero_splitCubicCurve_iff` and
  `twoTorsionSplitCubicCurveAddEquiv`: classification of `2`-torsion points on
  `WeierstrassCurve.splitCubic α₁ α₂ α₃` and explicit group isomorphism with `ZMod 2 × ZMod 2`.
* `sub_first_of_two_nsmul_some_eq_some`,
  `sub_second_of_two_nsmul_some_eq_some`, and
  `sub_third_of_two_nsmul_some_eq_some`: explicit duplication abscissa formulas.
* `exists_two_nsmul_eq_some_splitCubicCurve_iff` and
  `exists_two_nsmul_eq_some_splitCubicCurve_numberField_iff`: characterization of
  rational points divisible by `2` via squareness of `x₀ - α₁`, `x₀ - α₂`, `x₀ - α₃`,
  derived from `WeierstrassCurve.exists_eq_two_smul_splitCubic_iff`.
* `two_nsmul_eq_rootPoint₃_iff` and
  `two_nsmul_eq_rootPoint₃_iff_of_sq`: coordinate and explicit four-point
  descriptions of the `2`-division fiber above `(α₃, 0)` (with constructors `halveRootPoint₃Add`
  and `halveRootPoint₃Sub` built from `WeierstrassCurve.splitCubicHalvingX`/`Y` and defining
  equations `halveRootPoint₃Add_def`, `halveRootPoint₃Sub_def`).
* `not_exists_two_nsmul_eq_rootPoint₁`,
  `not_exists_two_nsmul_eq_rootPoint₂`,
  `exists_add_twoTorsion_abscissa_ge`, and
  `duplication_numerators_nonneg`: non-divisibility of the first two `2`-torsion
  points, existence of a `2`-torsion translate with `α₃ < x` and
  `(α₃ - α₁)(α₃ - α₂) ≤ (x - α₃) ^ 2` over a linearly ordered field with `α₁ < α₂ < α₃`, and
  nonnegativity of the corresponding duplication numerators.

## Source correspondence

* `main.tex`, Theorem 2.3 (Knapp, Theorem 4.2, lines 215–225):
  `exists_two_nsmul_eq_some_splitCubicCurve_iff` and
  `exists_two_nsmul_eq_some_splitCubicCurve_numberField_iff`.
* `main.tex`, proof of Proposition 3.1 (lines 305–322): `2`-torsion structure
  (`two_nsmul_eq_zero_splitCubicCurve_iff`,
  `twoTorsionSplitCubicCurveAddEquiv`), ordered-field exclusion of `(α₁, 0)` and
  `(α₂, 0)` from `2 • E(F)` (`not_exists_two_nsmul_eq_rootPoint₁`,
  `not_exists_two_nsmul_eq_rootPoint₂`), and `4`-torsion fibers above `(α₃, 0)`
  (`two_nsmul_eq_rootPoint₃_iff`,
  `two_nsmul_eq_rootPoint₃_iff_of_sq`).
* `main.tex`, proof of Theorem 1.2 (lines 348–360): `2`-torsion coset normalization and
  duplication abscissa formulas (`exists_add_twoTorsion_abscissa_ge`,
  `xCoord_two_nsmul_some_sub_first`,
  `xCoord_two_nsmul_some_sub_second`,
  `xCoord_two_nsmul_some_sub_third`,
  `duplication_numerators_nonneg`).

## Formalization notes

* In `main.tex` (arXiv:1412.3258v2), line 354 states that translating a non-`2`-torsion point `P`
  by `E_{n,θ}[2](K)` achieves `x > [(r + s) + √(2r(r - s))] n`. Translating across `(α₃, 0)` with
  `α₁ = -(r + s)n`, `α₂ = 0`, `α₃ = (r - s)n` inverts `x - α₃` around `(α₃ - α₁)(α₃ - α₂)`, which
  yields the sharp lower bound `(x - α₃) ^ 2 ≥ (α₃ - α₁)(α₃ - α₂)` with `x > α₃`, i.e.,
  `x ≥ [(r - s) + √(2r(r - s))] n` (`exists_add_twoTorsion_abscissa_ge`).
-/

public section

namespace Papers.arxiv_1412_3258

open PaperLib.WeierstrassCurve

open WeierstrassCurve

open WeierstrassCurve.Affine

/-! ### Two-torsion classification and explicit duplication formulas -/

section SplitCubicField

variable {F : Type*} [Field F]

private lemma ringChar_ne_two_of_two_ne_zero (h2 : (2 : F) ≠ 0) : ringChar F ≠ 2 := by
  intro hchar
  apply h2
  rw [← Nat.cast_two, CharP.cast_eq_zero_iff F (ringChar F), hchar]

private lemma equation_first_zero (α₁ α₂ α₃ : F) :
    (splitCubic α₁ α₂ α₃).toAffine.Equation α₁ 0 := by
  rw [splitCubic_equation_iff]
  ring

private lemma equation_second_zero (α₁ α₂ α₃ : F) :
    (splitCubic α₁ α₂ α₃).toAffine.Equation α₂ 0 := by
  rw [splitCubic_equation_iff]
  ring

private lemma equation_third_zero (α₁ α₂ α₃ : F) :
    (splitCubic α₁ α₂ α₃).toAffine.Equation α₃ 0 := by
  rw [splitCubic_equation_iff]
  ring

private lemma evalEval_polynomialX_first_zero (α₁ α₂ α₃ : F) :
    (splitCubic α₁ α₂ α₃).toAffine.polynomialX.evalEval α₁ 0 =
      -((α₁ - α₂) * (α₁ - α₃)) := by
  rw [Affine.evalEval_polynomialX]
  simp only [a₁_of_isCharNeTwoNF, splitCubic_a₂, splitCubic_a₄]
  ring

private lemma evalEval_polynomialX_second_zero (α₁ α₂ α₃ : F) :
    (splitCubic α₁ α₂ α₃).toAffine.polynomialX.evalEval α₂ 0 =
      -((α₂ - α₁) * (α₂ - α₃)) := by
  rw [Affine.evalEval_polynomialX]
  simp only [a₁_of_isCharNeTwoNF, splitCubic_a₂, splitCubic_a₄]
  ring

private lemma evalEval_polynomialX_third_zero (α₁ α₂ α₃ : F) :
    (splitCubic α₁ α₂ α₃).toAffine.polynomialX.evalEval α₃ 0 =
      -((α₃ - α₁) * (α₃ - α₂)) := by
  rw [Affine.evalEval_polynomialX]
  simp only [a₁_of_isCharNeTwoNF, splitCubic_a₂, splitCubic_a₄]
  ring

private lemma evalEval_polynomialY_splitCubic (α₁ α₂ α₃ x y : F) :
    (splitCubic α₁ α₂ α₃).toAffine.polynomialY.evalEval x y = 2 * y := by
  rw [Affine.evalEval_polynomialY]
  simp only [a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  ring

/-- Nonsingularity of `(α₁, 0)` on `splitCubic α₁ α₂ α₃` when `α₁ ≠ α₂` and `α₁ ≠ α₃`. -/
theorem nonsingular_first_zero {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) :
    (splitCubic α₁ α₂ α₃).toAffine.Nonsingular α₁ 0 := by
  refine ⟨equation_first_zero α₁ α₂ α₃, Or.inl ?_⟩
  rw [evalEval_polynomialX_first_zero, neg_ne_zero]
  exact mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)

/-- Nonsingularity of `(α₂, 0)` on `splitCubic α₁ α₂ α₃` when `α₁ ≠ α₂` and `α₂ ≠ α₃`. -/
theorem nonsingular_second_zero {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) :
    (splitCubic α₁ α₂ α₃).toAffine.Nonsingular α₂ 0 := by
  refine ⟨equation_second_zero α₁ α₂ α₃, Or.inl ?_⟩
  rw [evalEval_polynomialX_second_zero, neg_ne_zero]
  exact mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h23)

/-- Nonsingularity of `(α₃, 0)` on `splitCubic α₁ α₂ α₃` when `α₁ ≠ α₃` and `α₂ ≠ α₃`. -/
theorem nonsingular_third_zero {α₁ α₂ α₃ : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    (splitCubic α₁ α₂ α₃).toAffine.Nonsingular α₃ 0 := by
  refine ⟨equation_third_zero α₁ α₂ α₃, Or.inl ?_⟩
  rw [evalEval_polynomialX_third_zero, neg_ne_zero]
  exact mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm)

/-- The `2`-torsion affine point `(α₁, 0)` on `splitCubic α₁ α₂ α₃`. -/
@[expose]
def rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) :
    (splitCubic α₁ α₂ α₃).toAffine.Point :=
  Point.some α₁ 0 (nonsingular_first_zero h12 h13)

/-- The `2`-torsion affine point `(α₂, 0)` on `splitCubic α₁ α₂ α₃`. -/
@[expose]
def rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) :
    (splitCubic α₁ α₂ α₃).toAffine.Point :=
  Point.some α₂ 0 (nonsingular_second_zero h12 h23)

/-- The `2`-torsion affine point `(α₃, 0)` on `splitCubic α₁ α₂ α₃`. -/
@[expose]
def rootPoint₃ {α₁ α₂ α₃ : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    (splitCubic α₁ α₂ α₃).toAffine.Point :=
  Point.some α₃ 0 (nonsingular_third_zero h13 h23)

/-- Unfolding equation for `rootPoint₁`. -/
theorem rootPoint₁_def {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) :
    rootPoint₁ h12 h13 = Point.some α₁ 0 (nonsingular_first_zero h12 h13) :=
  rfl

/-- Unfolding equation for `rootPoint₂`. -/
theorem rootPoint₂_def {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) :
    rootPoint₂ h12 h23 = Point.some α₂ 0 (nonsingular_second_zero h12 h23) :=
  rfl

/-- Unfolding equation for `rootPoint₃`. -/
theorem rootPoint₃_def {α₁ α₂ α₃ : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    rootPoint₃ h13 h23 = Point.some α₃ 0 (nonsingular_third_zero h13 h23) :=
  rfl

/-- The `x`-coordinate of `rootPoint₁` is `α₁`. -/
@[simp]
theorem xCoord_rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) :
    (rootPoint₁ h12 h13).xCoord = α₁ := by
  rw [rootPoint₁_def, Point.xCoord_some]

/-- The `y`-coordinate of `rootPoint₁` is `0`. -/
@[simp]
theorem yCoord_rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) :
    (rootPoint₁ h12 h13).yCoord = 0 := by
  rw [rootPoint₁_def, Point.yCoord_some]

/-- The `x`-coordinate of `rootPoint₂` is `α₂`. -/
@[simp]
theorem xCoord_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) :
    (rootPoint₂ h12 h23).xCoord = α₂ := by
  rw [rootPoint₂_def, Point.xCoord_some]

/-- The `y`-coordinate of `rootPoint₂` is `0`. -/
@[simp]
theorem yCoord_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) :
    (rootPoint₂ h12 h23).yCoord = 0 := by
  rw [rootPoint₂_def, Point.yCoord_some]

/-- The `x`-coordinate of `rootPoint₃` is `α₃`. -/
@[simp]
theorem xCoord_rootPoint₃ {α₁ α₂ α₃ : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    (rootPoint₃ h13 h23).xCoord = α₃ := by
  rw [rootPoint₃_def, Point.xCoord_some]

/-- The `y`-coordinate of `rootPoint₃` is `0`. -/
@[simp]
theorem yCoord_rootPoint₃ {α₁ α₂ α₃ : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    (rootPoint₃ h13 h23).yCoord = 0 := by
  rw [rootPoint₃_def, Point.yCoord_some]

/-- The affine root point `(α₁, 0)` is distinct from the point at infinity `0`. -/
@[simp]
theorem rootPoint₁_ne_zero {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) :
    rootPoint₁ h12 h13 ≠ 0 :=
  Point.some_ne_zero _

/-- The affine root point `(α₂, 0)` is distinct from the point at infinity `0`. -/
@[simp]
theorem rootPoint₂_ne_zero {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) :
    rootPoint₂ h12 h23 ≠ 0 :=
  Point.some_ne_zero _

/-- The affine root point `(α₃, 0)` is distinct from the point at infinity `0`. -/
@[simp]
theorem rootPoint₃_ne_zero {α₁ α₂ α₃ : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    rootPoint₃ h13 h23 ≠ 0 :=
  Point.some_ne_zero _

/-- Negation fixes `rootPoint₁ = (α₁, 0)`. -/
@[simp]
theorem neg_rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) :
    -rootPoint₁ h12 h13 = rootPoint₁ h12 h13 := by
  simp [rootPoint₁_def]

/-- Negation fixes `rootPoint₂ = (α₂, 0)`. -/
@[simp]
theorem neg_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) :
    -rootPoint₂ h12 h23 = rootPoint₂ h12 h23 := by
  simp [rootPoint₂_def]

/-- Negation fixes `rootPoint₃ = (α₃, 0)`. -/
@[simp]
theorem neg_rootPoint₃ {α₁ α₂ α₃ : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    -rootPoint₃ h13 h23 = rootPoint₃ h13 h23 := by
  simp [rootPoint₃_def]

/-- The root points `(α₁, 0)` and `(α₂, 0)` are distinct. -/
theorem rootPoint₁_ne_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) : rootPoint₁ h12 h13 ≠ rootPoint₂ h12 h23 := by
  intro h
  have hx := congrArg Point.xCoord h
  rw [xCoord_rootPoint₁, xCoord_rootPoint₂] at hx
  exact h12 hx

/-- The root points `(α₁, 0)` and `(α₃, 0)` are distinct. -/
theorem rootPoint₁_ne_rootPoint₃ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) : rootPoint₁ h12 h13 ≠ rootPoint₃ h13 h23 := by
  intro h
  have hx := congrArg Point.xCoord h
  rw [xCoord_rootPoint₁, xCoord_rootPoint₃] at hx
  exact h13 hx

/-- The root points `(α₂, 0)` and `(α₃, 0)` are distinct. -/
theorem rootPoint₂_ne_rootPoint₃ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) : rootPoint₂ h12 h23 ≠ rootPoint₃ h13 h23 := by
  intro h
  have hx := congrArg Point.xCoord h
  rw [xCoord_rootPoint₂, xCoord_rootPoint₃] at hx
  exact h23 hx

end SplitCubicField

section SplitCubicDecidable

variable {F : Type*} [Field F] [DecidableEq F]

/-- Doubling `rootPoint₁ = (α₁, 0)` via `+` gives `0`. -/
@[simp]
theorem add_self_rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) :
    rootPoint₁ h12 h13 + rootPoint₁ h12 h13 = 0 := by
  rw [rootPoint₁_def]
  exact Point.add_self_of_Y_eq (by simp)

/-- Doubling `rootPoint₂ = (α₂, 0)` via `+` gives `0`. -/
@[simp]
theorem add_self_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) :
    rootPoint₂ h12 h23 + rootPoint₂ h12 h23 = 0 := by
  rw [rootPoint₂_def]
  exact Point.add_self_of_Y_eq (by simp)

/-- Doubling `rootPoint₃ = (α₃, 0)` via `+` gives `0`. -/
@[simp]
theorem add_self_rootPoint₃ {α₁ α₂ α₃ : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    rootPoint₃ h13 h23 + rootPoint₃ h13 h23 = 0 := by
  rw [rootPoint₃_def]
  exact Point.add_self_of_Y_eq (by simp)

/-- `rootPoint₁ = (α₁, 0)` is killed by `2`. -/
@[simp]
theorem two_nsmul_rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) :
    2 • rootPoint₁ h12 h13 = 0 := by
  rw [two_nsmul, add_self_rootPoint₁]

/-- `rootPoint₂ = (α₂, 0)` is killed by `2`. -/
@[simp]
theorem two_nsmul_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃) :
    2 • rootPoint₂ h12 h23 = 0 := by
  rw [two_nsmul, add_self_rootPoint₂]

/-- `rootPoint₃ = (α₃, 0)` is killed by `2`. -/
@[simp]
theorem two_nsmul_rootPoint₃ {α₁ α₂ α₃ : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    2 • rootPoint₃ h13 h23 = 0 := by
  rw [two_nsmul, add_self_rootPoint₃]

/-- On `splitCubic α₁ α₂ α₃`, `(α₁, 0) + (α₂, 0) = (α₃, 0)`. -/
@[simp]
theorem rootPoint₁_add_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) :
    rootPoint₁ h12 h13 + rootPoint₂ h12 h23 = rootPoint₃ h13 h23 := by
  rw [rootPoint₁_def, rootPoint₂_def, rootPoint₃_def, Point.add_of_X_ne h12, Point.some.injEq]
  refine ⟨?_, ?_⟩
  · simp only [Affine.slope_of_X_ne h12, Affine.addX, a₁_of_isCharNeTwoNF, splitCubic_a₂]
    ring
  · simp only [Affine.slope_of_X_ne h12, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      a₁_of_isCharNeTwoNF, splitCubic_a₂, a₃_of_isCharNeTwoNF]
    ring

/-- On `splitCubic α₁ α₂ α₃`, `(α₂, 0) + (α₁, 0) = (α₃, 0)`. -/
@[simp]
theorem rootPoint₂_add_rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) :
    rootPoint₂ h12 h23 + rootPoint₁ h12 h13 = rootPoint₃ h13 h23 := by
  rw [add_comm, rootPoint₁_add_rootPoint₂]

/-- On `splitCubic α₁ α₂ α₃`, `(α₁, 0) + (α₃, 0) = (α₂, 0)`. -/
@[simp]
theorem rootPoint₁_add_rootPoint₃ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) :
    rootPoint₁ h12 h13 + rootPoint₃ h13 h23 = rootPoint₂ h12 h23 := by
  rw [← rootPoint₁_add_rootPoint₂ h12 h13 h23, ← add_assoc, add_self_rootPoint₁, zero_add]

/-- On `splitCubic α₁ α₂ α₃`, `(α₃, 0) + (α₁, 0) = (α₂, 0)`. -/
@[simp]
theorem rootPoint₃_add_rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) :
    rootPoint₃ h13 h23 + rootPoint₁ h12 h13 = rootPoint₂ h12 h23 := by
  rw [add_comm, rootPoint₁_add_rootPoint₃]

/-- On `splitCubic α₁ α₂ α₃`, `(α₂, 0) + (α₃, 0) = (α₁, 0)`. -/
@[simp]
theorem rootPoint₂_add_rootPoint₃ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) :
    rootPoint₂ h12 h23 + rootPoint₃ h13 h23 = rootPoint₁ h12 h13 := by
  rw [← rootPoint₁_add_rootPoint₂ h12 h13 h23, add_comm (rootPoint₁ h12 h13), ← add_assoc,
    add_self_rootPoint₂, zero_add]

/-- On `splitCubic α₁ α₂ α₃`, `(α₃, 0) + (α₂, 0) = (α₁, 0)`. -/
@[simp]
theorem rootPoint₃_add_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) :
    rootPoint₃ h13 h23 + rootPoint₂ h12 h23 = rootPoint₁ h12 h13 := by
  rw [add_comm, rootPoint₂_add_rootPoint₃]

/-- Over a field of characteristic different from `2` with pairwise distinct `α₁`, `α₂`, `α₃`,
the `2`-torsion points of `splitCubic α₁ α₂ α₃` are precisely `0`, `(α₁, 0)`, `(α₂, 0)`,
and `(α₃, 0)`. -/
theorem two_nsmul_eq_zero_splitCubicCurve_iff (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (P : (splitCubic α₁ α₂ α₃).toAffine.Point) :
    2 • P = 0 ↔
      P = 0 ∨ P = rootPoint₁ h12 h13 ∨ P = rootPoint₂ h12 h23 ∨ P = rootPoint₃ h13 h23 := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · rcases P with _ | ⟨x, y, h⟩
    · exact Or.inl rfl
    rw [two_nsmul, Point.some_add_self_eq_zero_iff, evalEval_polynomialY_splitCubic,
      mul_eq_zero] at hP
    have hy : y = 0 := hP.resolve_left h2
    subst hy
    have heq := (splitCubic_equation_iff α₁ α₂ α₃ x 0).mp h.1
    rw [sq, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      sub_eq_zero] at heq
    rcases heq with (rfl | rfl) | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma val_add_nsmul_of_two_nsmul_eq_zero {G : Type*} [AddCommMonoid G] {T : G}
    (hT : 2 • T = 0) (a b : ZMod 2) :
    (a + b).val • T = a.val • T + b.val • T := by
  rw [ZMod.val_add, ← nsmul_eq_mod_nsmul _ hT, add_nsmul]

private lemma mem_torsionBy_two_of_two_nsmul_eq_zero {G : Type*} [AddCommGroup G] {x : G}
    (hx : 2 • x = 0) : x ∈ AddSubgroup.torsionBy G 2 :=
  (ofNat_zsmul x 2).trans hx

private lemma two_nsmul_eq_zero_of_mem_torsionBy_two {G : Type*} [AddCommGroup G] {x : G}
    (hx : x ∈ AddSubgroup.torsionBy G 2) : 2 • x = 0 :=
  (ofNat_zsmul x 2).symm.trans hx

private def zmodTwoProdToTwoTorsion {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h23 : α₂ ≠ α₃) :
    ZMod 2 × ZMod 2 →+
      AddSubgroup.torsionBy (splitCubic α₁ α₂ α₃).toAffine.Point 2 where
  toFun ab :=
    ⟨ab.1.val • rootPoint₁ h12 h13 + ab.2.val • rootPoint₂ h12 h23,
      mem_torsionBy_two_of_two_nsmul_eq_zero <| by
        rw [smul_add, smul_comm, two_nsmul_rootPoint₁, smul_zero,
          smul_comm 2 ab.2.val, two_nsmul_rootPoint₂, smul_zero, add_zero]⟩
  map_zero' := by
    ext
    simp
  map_add' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    ext
    simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add,
      val_add_nsmul_of_two_nsmul_eq_zero (two_nsmul_rootPoint₁ h12 h13),
      val_add_nsmul_of_two_nsmul_eq_zero (two_nsmul_rootPoint₂ h12 h23)]
    abel

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_val_one : (1 : ZMod 2).val = 1 := rfl

/-- Explicit additive group isomorphism between the `2`-torsion subgroup of
`splitCubic α₁ α₂ α₃` and `ZMod 2 × ZMod 2`, sending `(α₁, 0)` to `(1, 0)`, `(α₂, 0)` to
`(0, 1)`, and `(α₃, 0)` to `(1, 1)`. -/
def twoTorsionSplitCubicCurveAddEquiv (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    AddSubgroup.torsionBy (splitCubic α₁ α₂ α₃).toAffine.Point 2 ≃+
      ZMod 2 × ZMod 2 :=
  AddEquiv.symm
    { toFun := zmodTwoProdToTwoTorsion h12 h13 h23
      invFun := fun P ↦
        if (P : (splitCubic α₁ α₂ α₃).toAffine.Point) = 0 then (0, 0)
        else if (P : (splitCubic α₁ α₂ α₃).toAffine.Point).xCoord = α₁ then (1, 0)
        else if (P : (splitCubic α₁ α₂ α₃).toAffine.Point).xCoord = α₂ then (0, 1)
        else (1, 1)
      left_inv := by
        rintro ⟨a, b⟩
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one b with rfl | rfl
        · simp [zmodTwoProdToTwoTorsion]
        · simp [zmodTwoProdToTwoTorsion, zmod_two_val_one, h12.symm]
        · simp [zmodTwoProdToTwoTorsion, zmod_two_val_one]
        · simp [zmodTwoProdToTwoTorsion, zmod_two_val_one, rootPoint₁_add_rootPoint₂ h12 h13 h23,
            h13.symm, h23.symm]
      right_inv := by
        rintro ⟨P, hP⟩
        have hP' := (two_nsmul_eq_zero_splitCubicCurve_iff h2 h12 h13 h23 P).mp
          (two_nsmul_eq_zero_of_mem_torsionBy_two hP)
        rcases hP' with rfl | rfl | rfl | rfl
        · apply Subtype.ext
          simp [zmodTwoProdToTwoTorsion]
        · apply Subtype.ext
          simp [zmodTwoProdToTwoTorsion, zmod_two_val_one]
        · apply Subtype.ext
          simp [zmodTwoProdToTwoTorsion, zmod_two_val_one, h12.symm]
        · apply Subtype.ext
          simp [zmodTwoProdToTwoTorsion, zmod_two_val_one, rootPoint₁_add_rootPoint₂ h12 h13 h23,
            h13.symm, h23.symm]
      map_add' := (zmodTwoProdToTwoTorsion h12 h13 h23).map_add' }

/-- Inverse evaluation of `twoTorsionSplitCubicCurveAddEquiv` as a linear combination of
`rootPoint₁` and `rootPoint₂`. -/
@[simp]
theorem twoTorsionSplitCubicCurveAddEquiv_symm_apply (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) (ab : ZMod 2 × ZMod 2) :
    ((twoTorsionSplitCubicCurveAddEquiv h2 h12 h13 h23).symm ab :
        (splitCubic α₁ α₂ α₃).toAffine.Point) =
      ab.1.val • rootPoint₁ h12 h13 + ab.2.val • rootPoint₂ h12 h23 := by
  simp [twoTorsionSplitCubicCurveAddEquiv, zmodTwoProdToTwoTorsion]

/-- `twoTorsionSplitCubicCurveAddEquiv` sends `0` to `(0, 0)`. -/
@[simp]
theorem twoTorsionSplitCubicCurveAddEquiv_zero (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    twoTorsionSplitCubicCurveAddEquiv h2 h12 h13 h23 ⟨0, zero_mem _⟩ = (0, 0) :=
  map_zero _

/-- `twoTorsionSplitCubicCurveAddEquiv` sends `(α₁, 0)` to `(1, 0)`. -/
@[simp]
theorem twoTorsionSplitCubicCurveAddEquiv_rootPoint₁ (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    twoTorsionSplitCubicCurveAddEquiv h2 h12 h13 h23
        ⟨rootPoint₁ h12 h13,
          (ofNat_zsmul _ 2).trans (two_nsmul_rootPoint₁ h12 h13)⟩ =
      (1, 0) := by
  simp [twoTorsionSplitCubicCurveAddEquiv, -ZeroMemClass.coe_eq_zero]

/-- `twoTorsionSplitCubicCurveAddEquiv` sends `(α₂, 0)` to `(0, 1)`. -/
@[simp]
theorem twoTorsionSplitCubicCurveAddEquiv_rootPoint₂ (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    twoTorsionSplitCubicCurveAddEquiv h2 h12 h13 h23
        ⟨rootPoint₂ h12 h23,
          (ofNat_zsmul _ 2).trans (two_nsmul_rootPoint₂ h12 h23)⟩ =
      (0, 1) := by
  simp [twoTorsionSplitCubicCurveAddEquiv, h12.symm, -ZeroMemClass.coe_eq_zero]

/-- `twoTorsionSplitCubicCurveAddEquiv` sends `(α₃, 0)` to `(1, 1)`. -/
@[simp]
theorem twoTorsionSplitCubicCurveAddEquiv_rootPoint₃ (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) :
    twoTorsionSplitCubicCurveAddEquiv h2 h12 h13 h23
        ⟨rootPoint₃ h13 h23,
          (ofNat_zsmul _ 2).trans (two_nsmul_rootPoint₃ h13 h23)⟩ =
      (1, 1) := by
  simp [twoTorsionSplitCubicCurveAddEquiv, h13.symm, h23.symm, -ZeroMemClass.coe_eq_zero]

private lemma yCoord_add_some_zero_mul_sub {α₁ α₂ α₃ e x y : F}
    (hT : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular e 0)
    (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y) (hx : x ≠ e) :
    (Point.some x y h + Point.some e 0 hT).yCoord * (x - e) =
      -y * ((Point.some x y h + Point.some e 0 hT).xCoord - e) := by
  have key : y / (x - e) * (x - e) = y := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  rw [Point.add_of_X_ne hx, Point.xCoord_some, Point.yCoord_some, Affine.slope_of_X_ne hx]
  simp_rw [sub_zero]
  set ℓ := y / (x - e)
  simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, a₁_of_isCharNeTwoNF,
    a₃_of_isCharNeTwoNF]
  linear_combination -(ℓ ^ 2 - (splitCubic α₁ α₂ α₃).a₂ - 2 * x - e) * key

/-- Translating an affine point `(x, y)` with `x ≠ α₁` by `(α₁, 0)` satisfies
`((P + (α₁, 0)).xCoord - α₁) * (x - α₁) = (α₁ - α₂) * (α₁ - α₃)`. -/
theorem xCoord_add_rootPoint₁_sub_mul_sub {α₁ α₂ α₃ x y : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y) (hx : x ≠ α₁) :
    ((Point.some x y h + rootPoint₁ h12 h13).xCoord - α₁) * (x - α₁) =
      (α₁ - α₂) * (α₁ - α₃) := by
  rw [rootPoint₁_def, Point.xCoord_add_sub_mul_sub (nonsingular_first_zero h12 h13)
    (by simp [evalEval_polynomialY_splitCubic]) h hx, evalEval_polynomialX_first_zero,
    neg_neg]

/-- Translating an affine point `(x, y)` with `x ≠ α₂` by `(α₂, 0)` satisfies
`((P + (α₂, 0)).xCoord - α₂) * (x - α₂) = (α₂ - α₁) * (α₂ - α₃)`. -/
theorem xCoord_add_rootPoint₂_sub_mul_sub {α₁ α₂ α₃ x y : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃)
    (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y) (hx : x ≠ α₂) :
    ((Point.some x y h + rootPoint₂ h12 h23).xCoord - α₂) * (x - α₂) =
      (α₂ - α₁) * (α₂ - α₃) := by
  rw [rootPoint₂_def, Point.xCoord_add_sub_mul_sub (nonsingular_second_zero h12 h23)
    (by simp [evalEval_polynomialY_splitCubic]) h hx, evalEval_polynomialX_second_zero,
    neg_neg]

/-- Translating an affine point `(x, y)` with `x ≠ α₃` by `(α₃, 0)` satisfies
`((P + (α₃, 0)).xCoord - α₃) * (x - α₃) = (α₃ - α₁) * (α₃ - α₂)`. -/
theorem xCoord_add_rootPoint₃_sub_mul_sub {α₁ α₂ α₃ x y : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y) (hx : x ≠ α₃) :
    ((Point.some x y h + rootPoint₃ h13 h23).xCoord - α₃) * (x - α₃) =
      (α₃ - α₁) * (α₃ - α₂) := by
  rw [rootPoint₃_def, Point.xCoord_add_sub_mul_sub (nonsingular_third_zero h13 h23)
    (by simp [evalEval_polynomialY_splitCubic]) h hx, evalEval_polynomialX_third_zero,
    neg_neg]

/-- Ordinate transformation under translation by `(α₁, 0)` for `x ≠ α₁`:
`(P + (α₁, 0)).yCoord * (x - α₁) = -y * ((P + (α₁, 0)).xCoord - α₁)`. -/
theorem yCoord_add_rootPoint₁_mul_sub {α₁ α₂ α₃ x y : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃)
    (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y) (hx : x ≠ α₁) :
    (Point.some x y h + rootPoint₁ h12 h13).yCoord * (x - α₁) =
      -y * ((Point.some x y h + rootPoint₁ h12 h13).xCoord - α₁) := by
  rw [rootPoint₁_def]
  exact yCoord_add_some_zero_mul_sub (nonsingular_first_zero h12 h13) h hx

/-- Ordinate transformation under translation by `(α₂, 0)` for `x ≠ α₂`:
`(P + (α₂, 0)).yCoord * (x - α₂) = -y * ((P + (α₂, 0)).xCoord - α₂)`. -/
theorem yCoord_add_rootPoint₂_mul_sub {α₁ α₂ α₃ x y : F} (h12 : α₁ ≠ α₂) (h23 : α₂ ≠ α₃)
    (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y) (hx : x ≠ α₂) :
    (Point.some x y h + rootPoint₂ h12 h23).yCoord * (x - α₂) =
      -y * ((Point.some x y h + rootPoint₂ h12 h23).xCoord - α₂) := by
  rw [rootPoint₂_def]
  exact yCoord_add_some_zero_mul_sub (nonsingular_second_zero h12 h23) h hx

/-- Ordinate transformation under translation by `(α₃, 0)` for `x ≠ α₃`:
`(P + (α₃, 0)).yCoord * (x - α₃) = -y * ((P + (α₃, 0)).xCoord - α₃)`. -/
theorem yCoord_add_rootPoint₃_mul_sub {α₁ α₂ α₃ x y : F} (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y) (hx : x ≠ α₃) :
    (Point.some x y h + rootPoint₃ h13 h23).yCoord * (x - α₃) =
      -y * ((Point.some x y h + rootPoint₃ h13 h23).xCoord - α₃) := by
  rw [rootPoint₃_def]
  exact yCoord_add_some_zero_mul_sub (nonsingular_third_zero h13 h23) h hx

private lemma xCoord_two_nsmul_some_sub_of_equation_zero (h2 : (2 : F) ≠ 0)
    {α₁ α₂ α₃ e c x₁ y₁ : F}
    (he : (splitCubic α₁ α₂ α₃).toAffine.Equation e 0)
    (hc : (splitCubic α₁ α₂ α₃).toAffine.polynomialX.evalEval e 0 = -c)
    (h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁) (hy₁ : y₁ ≠ 0) :
    (2 • Point.some x₁ y₁ h₁).xCoord - e = ((x₁ - e) ^ 2 - c) ^ 2 / (4 * y₁ ^ 2) := by
  have hψ : (splitCubic α₁ α₂ α₃).toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
    rw [evalEval_polynomialY_splitCubic]
    exact mul_ne_zero h2 hy₁
  have hsq := Point.xCoord_add_self_sub_mul_sq he
    (by simp [evalEval_polynomialY_splitCubic]) h₁ hψ
  rw [evalEval_polynomialY_splitCubic, hc] at hsq
  have h4y : 4 * y₁ ^ 2 ≠ 0 := mul_ne_zero (by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2) (pow_ne_zero 2 hy₁)
  rw [two_nsmul, eq_div_iff h4y]
  linear_combination hsq

/-- Explicit duplication formula for `(x(2 P₁) - α₁)` when `P₁ = (x₁, y₁)` has `y₁ ≠ 0`. -/
theorem xCoord_two_nsmul_some_sub_first (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ x₁ y₁ : F}
    (h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁) (hy₁ : y₁ ≠ 0) :
    (2 • Point.some x₁ y₁ h₁).xCoord - α₁ =
      ((x₁ - α₁) ^ 2 - (α₂ - α₁) * (α₃ - α₁)) ^ 2 / (4 * y₁ ^ 2) :=
  xCoord_two_nsmul_some_sub_of_equation_zero h2 (equation_first_zero α₁ α₂ α₃)
    (by rw [evalEval_polynomialX_first_zero]; ring) h₁ hy₁

/-- Explicit duplication formula for `(x(2 P₁) - α₂)` when `P₁ = (x₁, y₁)` has `y₁ ≠ 0`. -/
theorem xCoord_two_nsmul_some_sub_second (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ x₁ y₁ : F}
    (h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁) (hy₁ : y₁ ≠ 0) :
    (2 • Point.some x₁ y₁ h₁).xCoord - α₂ =
      ((x₁ - α₂) ^ 2 - (α₁ - α₂) * (α₃ - α₂)) ^ 2 / (4 * y₁ ^ 2) :=
  xCoord_two_nsmul_some_sub_of_equation_zero h2 (equation_second_zero α₁ α₂ α₃)
    (by rw [evalEval_polynomialX_second_zero]; ring) h₁ hy₁

/-- Explicit duplication formula for `(x(2 P₁) - α₃)` when `P₁ = (x₁, y₁)` has `y₁ ≠ 0`. -/
theorem xCoord_two_nsmul_some_sub_third (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ x₁ y₁ : F}
    (h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁) (hy₁ : y₁ ≠ 0) :
    (2 • Point.some x₁ y₁ h₁).xCoord - α₃ =
      ((x₁ - α₃) ^ 2 - (α₁ - α₃) * (α₂ - α₃)) ^ 2 / (4 * y₁ ^ 2) :=
  xCoord_two_nsmul_some_sub_of_equation_zero h2 (equation_third_zero α₁ α₂ α₃)
    (by rw [evalEval_polynomialX_third_zero]; ring) h₁ hy₁

private lemma two_mul_ne_zero_of_two_nsmul_some_eq_some {α₁ α₂ α₃ x₁ y₁ x₀ y₀ : F}
    {h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁}
    {h₀ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₀ y₀}
    (hdouble : 2 • Point.some x₁ y₁ h₁ = Point.some x₀ y₀ h₀) :
    2 * y₁ ≠ 0 := by
  intro h0
  rw [two_nsmul, Point.add_self_of_Y_eq] at hdouble
  · exact Point.some_ne_zero h₀ hdouble.symm
  · simp only [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero]
    linear_combination h0

/-- If `2 • (x₁, y₁) = (x₀, y₀)` is a finite affine point on `splitCubic`, then `y₁ ≠ 0`. -/
theorem y_ne_zero_of_two_nsmul_some_eq_some {α₁ α₂ α₃ x₁ y₁ x₀ y₀ : F}
    {h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁}
    {h₀ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₀ y₀}
    (hdouble : 2 • Point.some x₁ y₁ h₁ = Point.some x₀ y₀ h₀) :
    y₁ ≠ 0 :=
  right_ne_zero_of_mul (two_mul_ne_zero_of_two_nsmul_some_eq_some hdouble)

/-- If `2 • (x₁, y₁) = (x₀, y₀)` on `splitCubic α₁ α₂ α₃`, then
`x₀ - α₁ = ((x₁ - α₁) ^ 2 - (α₂ - α₁) * (α₃ - α₁)) ^ 2 / (4 * y₁ ^ 2)`. -/
theorem sub_first_of_two_nsmul_some_eq_some {α₁ α₂ α₃ x₁ y₁ x₀ y₀ : F}
    {h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁}
    {h₀ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₀ y₀}
    (hdouble : 2 • Point.some x₁ y₁ h₁ = Point.some x₀ y₀ h₀) :
    x₀ - α₁ = ((x₁ - α₁) ^ 2 - (α₂ - α₁) * (α₃ - α₁)) ^ 2 / (4 * y₁ ^ 2) := by
  have h2y := two_mul_ne_zero_of_two_nsmul_some_eq_some hdouble
  have hx := congrArg Point.xCoord hdouble
  rw [Point.xCoord_some] at hx
  rw [← hx]
  exact xCoord_two_nsmul_some_sub_first (left_ne_zero_of_mul h2y) h₁ (right_ne_zero_of_mul h2y)

/-- If `2 • (x₁, y₁) = (x₀, y₀)` on `splitCubic α₁ α₂ α₃`, then
`x₀ - α₂ = ((x₁ - α₂) ^ 2 - (α₁ - α₂) * (α₃ - α₂)) ^ 2 / (4 * y₁ ^ 2)`. -/
theorem sub_second_of_two_nsmul_some_eq_some {α₁ α₂ α₃ x₁ y₁ x₀ y₀ : F}
    {h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁}
    {h₀ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₀ y₀}
    (hdouble : 2 • Point.some x₁ y₁ h₁ = Point.some x₀ y₀ h₀) :
    x₀ - α₂ = ((x₁ - α₂) ^ 2 - (α₁ - α₂) * (α₃ - α₂)) ^ 2 / (4 * y₁ ^ 2) := by
  have h2y := two_mul_ne_zero_of_two_nsmul_some_eq_some hdouble
  have hx := congrArg Point.xCoord hdouble
  rw [Point.xCoord_some] at hx
  rw [← hx]
  exact xCoord_two_nsmul_some_sub_second (left_ne_zero_of_mul h2y) h₁ (right_ne_zero_of_mul h2y)

/-- If `2 • (x₁, y₁) = (x₀, y₀)` on `splitCubic α₁ α₂ α₃`, then
`x₀ - α₃ = ((x₁ - α₃) ^ 2 - (α₁ - α₃) * (α₂ - α₃)) ^ 2 / (4 * y₁ ^ 2)`. -/
theorem sub_third_of_two_nsmul_some_eq_some {α₁ α₂ α₃ x₁ y₁ x₀ y₀ : F}
    {h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁}
    {h₀ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₀ y₀}
    (hdouble : 2 • Point.some x₁ y₁ h₁ = Point.some x₀ y₀ h₀) :
    x₀ - α₃ = ((x₁ - α₃) ^ 2 - (α₁ - α₃) * (α₂ - α₃)) ^ 2 / (4 * y₁ ^ 2) := by
  have h2y := two_mul_ne_zero_of_two_nsmul_some_eq_some hdouble
  have hx := congrArg Point.xCoord hdouble
  rw [Point.xCoord_some] at hx
  rw [← hx]
  exact xCoord_two_nsmul_some_sub_third (left_ne_zero_of_mul h2y) h₁ (right_ne_zero_of_mul h2y)

private lemma y_ne_zero_of_two_nsmul_ne_zero {α₁ α₂ α₃ x y : F}
    {h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y}
    (hP : 2 • Point.some x y h ≠ 0) : y ≠ 0 := by
  rintro rfl
  apply hP
  rw [two_nsmul]
  exact Point.add_self_of_Y_eq (by simp)

/-! ### Two-divisibility criterion on a split cubic curve -/

/-- Over a field `F` of characteristic different from `2` with pairwise distinct `α₁`, `α₂`, `α₃`,
an `F`-rational affine point `(x₀, y₀)` on `y ^ 2 = (x - α₁)(x - α₂)(x - α₃)` lies in `2 • E(F)`
if and only if `x₀ - α₁`, `x₀ - α₂`, and `x₀ - α₃` are squares in `F`. -/
theorem exists_two_nsmul_eq_some_splitCubicCurve_iff (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {x₀ y₀ : F}
    (h₀ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₀ y₀) :
    (∃ P₁ : (splitCubic α₁ α₂ α₃).toAffine.Point,
      2 • P₁ = WeierstrassCurve.Affine.Point.some x₀ y₀ h₀) ↔
      IsSquare (x₀ - α₁) ∧ IsSquare (x₀ - α₂) ∧ IsSquare (x₀ - α₃) := by
  rw [← exists_eq_two_smul_splitCubic_iff (ringChar_ne_two_of_two_ne_zero h2) h12 h13 h23 h₀]
  exact exists_congr fun _ ↦ eq_comm

/-- Number-field specialization of the `2`-divisibility criterion on
`y ^ 2 = (x - α₁)(x - α₂)(x - α₃)`. -/
theorem exists_two_nsmul_eq_some_splitCubicCurve_numberField_iff [NumberField F] {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {x₀ y₀ : F}
    (h₀ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₀ y₀) :
    (∃ P₁ : (splitCubic α₁ α₂ α₃).toAffine.Point,
      2 • P₁ = WeierstrassCurve.Affine.Point.some x₀ y₀ h₀) ↔
      IsSquare (x₀ - α₁) ∧ IsSquare (x₀ - α₂) ∧ IsSquare (x₀ - α₃) :=
  exists_two_nsmul_eq_some_splitCubicCurve_iff two_ne_zero h12 h13 h23 h₀

/-! ### Four-torsion fibers above `rootPoint₃` -/

/-- Exact coordinate characterization of points `P` on `splitCubic α₁ α₂ α₃` satisfying
`2 • P = (α₃, 0)`. -/
theorem two_nsmul_eq_rootPoint₃_iff (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (P : (splitCubic α₁ α₂ α₃).toAffine.Point) :
    2 • P = rootPoint₃ h13 h23 ↔
      ∃ (x y : F) (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y),
        P = WeierstrassCurve.Affine.Point.some x y h ∧
          (x - α₃) ^ 2 = (α₃ - α₁) * (α₃ - α₂) ∧
          y ^ 2 = (x - α₁) * (x - α₂) * (x - α₃) := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · rcases P with _ | ⟨x, y, h⟩
    · rw [← Point.zero_def, nsmul_zero] at hP
      exact False.elim (rootPoint₃_ne_zero h13 h23 hP.symm)
    rw [rootPoint₃_def] at hP
    have hy : y ≠ 0 := y_ne_zero_of_two_nsmul_some_eq_some hP
    have hsub := sub_third_of_two_nsmul_some_eq_some hP
    have h4y : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by
      rw [show (4 : F) = 2 ^ 2 by norm_num]
      exact pow_ne_zero 2 h2) (pow_ne_zero 2 hy)
    rw [sub_self, eq_comm, div_eq_zero_iff] at hsub
    have hnum : (x - α₃) ^ 2 - (α₁ - α₃) * (α₂ - α₃) = 0 :=
      pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp (hsub.resolve_right h4y)
    refine ⟨x, y, h, rfl, ?_, (splitCubic_equation_iff α₁ α₂ α₃ x y).mp h.1⟩
    linear_combination hnum
  · rintro ⟨x, y, h, rfl, hx, hy⟩
    have hy_ne : y ≠ 0 := by
      rintro rfl
      rw [sq, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
        sub_eq_zero] at hy
      rcases hy with (hx_eq | hx_eq) | hx_eq
      · subst hx_eq
        apply h12
        apply mul_left_cancel₀ (sub_ne_zero.mpr h13)
        linear_combination hx
      · subst hx_eq
        apply h12
        apply mul_left_cancel₀ (sub_ne_zero.mpr h23)
        linear_combination -hx
      · subst hx_eq
        apply h13
        have hmul : (x - α₁) * (x - α₂) = 0 := by linear_combination -hx
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact (sub_eq_zero.mp h0).symm
        · exact False.elim (h23 (sub_eq_zero.mp h0).symm)
    have hne : y ≠ (splitCubic α₁ α₂ α₃).toAffine.negY x y := by
      intro hneg
      apply mul_ne_zero h2 hy_ne
      simp only [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, zero_mul, sub_zero] at hneg
      linear_combination hneg
    have h2P_ne : 2 • Point.some x y h ≠ 0 := by
      rw [two_nsmul, Point.add_self_of_Y_ne hne]
      exact Point.some_ne_zero _
    have hxCoord : (2 • Point.some x y h).xCoord = α₃ := by
      have hsub := xCoord_two_nsmul_some_sub_third h2 h hy_ne
      have hnum : (x - α₃) ^ 2 - (α₁ - α₃) * (α₂ - α₃) = 0 := by linear_combination hx
      rw [hnum, zero_pow (by decide), zero_div, sub_eq_zero] at hsub
      exact hsub
    have hyCoord : (2 • Point.some x y h).yCoord = 0 := by
      have hns := Point.nonsingular_coords h2P_ne
      have heq := (splitCubic_equation_iff α₁ α₂ α₃ _ _).mp hns.1
      rw [hxCoord, sub_self, mul_zero, sq_eq_zero_iff] at heq
      exact heq
    exact Point.eq_of_coords h2P_ne (rootPoint₃_ne_zero h13 h23)
      (hxCoord.trans (xCoord_rootPoint₃ h13 h23).symm)
      (hyCoord.trans (yCoord_rootPoint₃ h13 h23).symm)

end SplitCubicDecidable

section HalveRootPoint₃

variable {F : Type*} [Field F]

/-- The `4`-torsion point `(α₃ + u * v, u * v * (u + v))` halving `(α₃, 0)` when
`u ^ 2 = α₃ - α₁` and `v ^ 2 = α₃ - α₂`, built from `splitCubicHalvingX`/`Y` at `w = 0`. -/
def halveRootPoint₃Add (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    (splitCubic α₁ α₂ α₃).toAffine.Point :=
  Point.some (splitCubicHalvingX α₃ u v 0) (splitCubicHalvingY u v 0)
    (nonsingular_splitCubicHalving (ringChar_ne_two_of_two_ne_zero h2) h12 h13 h23 hu hv
      (by simp))

/-- The `4`-torsion point `(α₃ - u * v, u * v * (u - v))` halving `(α₃, 0)` when
`u ^ 2 = α₃ - α₁` and `v ^ 2 = α₃ - α₂`, built from `splitCubicHalvingX`/`Y` at `w = 0`. -/
def halveRootPoint₃Sub (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    (splitCubic α₁ α₂ α₃).toAffine.Point :=
  Point.some (splitCubicHalvingX α₃ (-u) v 0) (splitCubicHalvingY (-u) v 0)
    (nonsingular_splitCubicHalving (ringChar_ne_two_of_two_ne_zero h2) h12 h13 h23
      (by rw [neg_sq]; exact hu) hv (by simp))

/-- Coordinates of `halveRootPoint₃Add` as `Point.some`. -/
theorem halveRootPoint₃Add_def (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    ∃ h, halveRootPoint₃Add h2 h12 h13 h23 hu hv =
      Point.some (α₃ + u * v) (u * v * (u + v)) h := by
  have hx : splitCubicHalvingX α₃ u v 0 = α₃ + u * v := by
    rw [splitCubicHalvingX_def]
    ring
  have hy : splitCubicHalvingY u v 0 = u * v * (u + v) := by
    rw [splitCubicHalvingY_def]
    ring
  have hns := nonsingular_splitCubicHalving (ringChar_ne_two_of_two_ne_zero h2)
    h12 h13 h23 hu hv (by ring : (0 : F) ^ 2 = α₃ - α₃)
  rw [hx, hy] at hns
  refine ⟨hns, ?_⟩
  rw [halveRootPoint₃Add, Point.some.injEq]
  exact ⟨hx, hy⟩

/-- Coordinates of `halveRootPoint₃Sub` as `Point.some`. -/
theorem halveRootPoint₃Sub_def (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    ∃ h, halveRootPoint₃Sub h2 h12 h13 h23 hu hv =
      Point.some (α₃ - u * v) (u * v * (u - v)) h := by
  have hx : splitCubicHalvingX α₃ (-u) v 0 = α₃ - u * v := by
    rw [splitCubicHalvingX_def]
    ring
  have hy : splitCubicHalvingY (-u) v 0 = u * v * (u - v) := by
    rw [splitCubicHalvingY_def]
    ring
  have hns := nonsingular_splitCubicHalving (ringChar_ne_two_of_two_ne_zero h2)
    h12 h13 h23 (by rw [neg_sq]; exact hu) hv (by ring : (0 : F) ^ 2 = α₃ - α₃)
  rw [hx, hy] at hns
  refine ⟨hns, ?_⟩
  rw [halveRootPoint₃Sub, Point.some.injEq]
  exact ⟨hx, hy⟩

/-- The `x`-coordinate of `halveRootPoint₃Add` is `α₃ + u * v`. -/
@[simp]
theorem xCoord_halveRootPoint₃Add (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    (halveRootPoint₃Add h2 h12 h13 h23 hu hv).xCoord = α₃ + u * v := by
  rw [halveRootPoint₃Add, Point.xCoord_some, splitCubicHalvingX_def]
  ring

/-- The `y`-coordinate of `halveRootPoint₃Add` is `u * v * (u + v)`. -/
@[simp]
theorem yCoord_halveRootPoint₃Add (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    (halveRootPoint₃Add h2 h12 h13 h23 hu hv).yCoord = u * v * (u + v) := by
  rw [halveRootPoint₃Add, Point.yCoord_some, splitCubicHalvingY_def]
  ring

/-- The `x`-coordinate of `halveRootPoint₃Sub` is `α₃ - u * v`. -/
@[simp]
theorem xCoord_halveRootPoint₃Sub (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    (halveRootPoint₃Sub h2 h12 h13 h23 hu hv).xCoord = α₃ - u * v := by
  rw [halveRootPoint₃Sub, Point.xCoord_some, splitCubicHalvingX_def]
  ring

/-- The `y`-coordinate of `halveRootPoint₃Sub` is `u * v * (u - v)`. -/
@[simp]
theorem yCoord_halveRootPoint₃Sub (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    (halveRootPoint₃Sub h2 h12 h13 h23 hu hv).yCoord = u * v * (u - v) := by
  rw [halveRootPoint₃Sub, Point.yCoord_some, splitCubicHalvingY_def]
  ring

/-- `halveRootPoint₃Add` is distinct from the point at infinity `0`. -/
@[simp]
theorem halveRootPoint₃Add_ne_zero (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    halveRootPoint₃Add h2 h12 h13 h23 hu hv ≠ 0 :=
  Point.some_ne_zero _

/-- `halveRootPoint₃Sub` is distinct from the point at infinity `0`. -/
@[simp]
theorem halveRootPoint₃Sub_ne_zero (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂) :
    halveRootPoint₃Sub h2 h12 h13 h23 hu hv ≠ 0 :=
  Point.some_ne_zero _

end HalveRootPoint₃

section HalveRootPoint₃Decidable

variable {F : Type*} [Field F] [DecidableEq F]

/-- When `u ^ 2 = α₃ - α₁` and `v ^ 2 = α₃ - α₂`, the solutions to `2 • P = (α₃, 0)` are
precisely the four points `(α₃ + u * v, ± u * v * (u + v))` and
`(α₃ - u * v, ± u * v * (u - v))`. -/
theorem two_nsmul_eq_rootPoint₃_iff_coords_of_sq (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂)
    (P : (splitCubic α₁ α₂ α₃).toAffine.Point) :
    2 • P = rootPoint₃ h13 h23 ↔
      ∃ (x y : F) (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y),
        P = WeierstrassCurve.Affine.Point.some x y h ∧
          ((x = α₃ + u * v ∧ (y = u * v * (u + v) ∨ y = -(u * v * (u + v)))) ∨
            (x = α₃ - u * v ∧ (y = u * v * (u - v) ∨ y = -(u * v * (u - v))))) := by
  rw [two_nsmul_eq_rootPoint₃_iff h2 h12 h13 h23]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, h, rfl, hx, hy⟩
    refine ⟨x, y, h, rfl, ?_⟩
    have hx_sq : (x - α₃) ^ 2 = (u * v) ^ 2 := by
      linear_combination hx - (α₃ - α₂) * hu - u ^ 2 * hv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx_sq with hx' | hx'
    · left
      have hx_eq : x = α₃ + u * v := by linear_combination hx'
      subst hx_eq
      have hy_sq : y ^ 2 = (u * v * (u + v)) ^ 2 := by
        linear_combination hy - (α₃ + u * v - α₂) * (u * v) * hu - u * (u + v) * (u * v) * hv
      exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq⟩
    · right
      have hx_eq : x = α₃ - u * v := by linear_combination hx'
      subst hx_eq
      have hy_sq : y ^ 2 = (u * v * (u - v)) ^ 2 := by
        linear_combination hy + (α₃ - u * v - α₂) * (u * v) * hu + u * (u - v) * (u * v) * hv
      exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq⟩
  · rintro ⟨x, y, h, rfl, (⟨rfl, hy | hy⟩ | ⟨rfl, hy | hy⟩)⟩
    all_goals
      subst hy
      refine ⟨_, _, h, rfl, ?_, (splitCubic_equation_iff α₁ α₂ α₃ _ _).mp h.1⟩
      linear_combination (α₃ - α₂) * hu + u ^ 2 * hv

/-- Point-level classification of the fiber `2 • P = (α₃, 0)` when `u ^ 2 = α₃ - α₁` and
`v ^ 2 = α₃ - α₂`, proved via `two_nsmul_splitCubicHalving` and
`two_nsmul_neg_splitCubicHalving`. -/
theorem two_nsmul_eq_rootPoint₃_iff_of_sq (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F}
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) {u v : F}
    (hu : u ^ 2 = α₃ - α₁) (hv : v ^ 2 = α₃ - α₂)
    (P : (splitCubic α₁ α₂ α₃).toAffine.Point) :
    2 • P = rootPoint₃ h13 h23 ↔
      P = halveRootPoint₃Add h2 h12 h13 h23 hu hv ∨
        P = -halveRootPoint₃Add h2 h12 h13 h23 hu hv ∨
        P = halveRootPoint₃Sub h2 h12 h13 h23 hu hv ∨
        P = -halveRootPoint₃Sub h2 h12 h13 h23 hu hv := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_two_ne_zero h2
  refine ⟨fun hP ↦ ?_, ?_⟩
  · rw [two_nsmul_eq_rootPoint₃_iff_coords_of_sq h2 h12 h13 h23 hu hv] at hP
    rcases hP with ⟨x, y, h, rfl, (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)⟩
    · exact Or.inl (Point.eq_of_coords (Point.some_ne_zero _)
        (halveRootPoint₃Add_ne_zero h2 h12 h13 h23 hu hv) (by simp) (by simp))
    · exact Or.inr (Or.inl (Point.eq_of_coords (Point.some_ne_zero _)
        (neg_ne_zero.mpr (halveRootPoint₃Add_ne_zero h2 h12 h13 h23 hu hv))
        (by simp) (by simp)))
    · exact Or.inr (Or.inr (Or.inl (Point.eq_of_coords (Point.some_ne_zero _)
        (halveRootPoint₃Sub_ne_zero h2 h12 h13 h23 hu hv) (by simp) (by simp))))
    · exact Or.inr (Or.inr (Or.inr (Point.eq_of_coords (Point.some_ne_zero _)
        (neg_ne_zero.mpr (halveRootPoint₃Sub_ne_zero h2 h12 h13 h23 hu hv))
        (by simp) (by simp))))
  · have hu' : (-u) ^ 2 = α₃ - α₁ := by rw [neg_sq]; exact hu
    have hw : (0 : F) ^ 2 = α₃ - α₃ := by simp
    rintro (rfl | rfl | rfl | rfl)
    · have hP0 : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular α₃ (u * v * 0) := by
        simpa only [mul_zero] using nonsingular_third_zero h13 h23
      have h2Q := two_nsmul_splitCubicHalving hchar h12 h13 h23 hu hv hw
        (nonsingular_splitCubicHalving hchar h12 h13 h23 hu hv hw) hP0
      refine h2Q.trans ?_
      rw [rootPoint₃_def, Point.some.injEq]
      exact ⟨rfl, by ring⟩
    · have hQ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular
          (splitCubicHalvingX α₃ u v 0) (-splitCubicHalvingY u v 0) := by
        rw [nonsingular_splitCubic_iff hchar h12 h13 h23]
        have heq := (nonsingular_splitCubicHalving hchar h12 h13 h23 hu hv hw).1
        rw [splitCubic_equation_iff] at heq
        linear_combination heq
      have hP0 : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular α₃ (-(u * v * 0)) := by
        simpa only [mul_zero, neg_zero] using nonsingular_third_zero h13 h23
      have hneg : -halveRootPoint₃Add h2 h12 h13 h23 hu hv = Point.some _ _ hQ := by
        rw [halveRootPoint₃Add, Point.neg_some, Point.some.injEq]
        exact ⟨rfl, by simp⟩
      rw [hneg]
      have h2Q := two_nsmul_neg_splitCubicHalving hchar h12 h13 h23 hu hv hw hQ hP0
      refine h2Q.trans ?_
      rw [rootPoint₃_def, Point.some.injEq]
      exact ⟨rfl, by ring⟩
    · have hP0 : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular α₃ ((-u) * v * 0) := by
        simpa only [mul_zero] using nonsingular_third_zero h13 h23
      have h2Q := two_nsmul_splitCubicHalving hchar h12 h13 h23 hu' hv hw
        (nonsingular_splitCubicHalving hchar h12 h13 h23 hu' hv hw) hP0
      refine h2Q.trans ?_
      rw [rootPoint₃_def, Point.some.injEq]
      exact ⟨rfl, by ring⟩
    · have hQ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular
          (splitCubicHalvingX α₃ (-u) v 0) (-splitCubicHalvingY (-u) v 0) := by
        rw [nonsingular_splitCubic_iff hchar h12 h13 h23]
        have heq := (nonsingular_splitCubicHalving hchar h12 h13 h23 hu' hv hw).1
        rw [splitCubic_equation_iff] at heq
        linear_combination heq
      have hP0 : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular α₃ (-((-u) * v * 0)) := by
        simpa only [mul_zero, neg_zero] using nonsingular_third_zero h13 h23
      have hneg : -halveRootPoint₃Sub h2 h12 h13 h23 hu hv = Point.some _ _ hQ := by
        rw [halveRootPoint₃Sub, Point.neg_some, Point.some.injEq]
        exact ⟨rfl, by simp⟩
      rw [hneg]
      have h2Q := two_nsmul_neg_splitCubicHalving hchar h12 h13 h23 hu' hv hw hQ hP0
      refine h2Q.trans ?_
      rw [rootPoint₃_def, Point.some.injEq]
      exact ⟨rfl, by ring⟩

end HalveRootPoint₃Decidable

/-! ### Ordered-field exclusion of `rootPoint₁`, `rootPoint₂` and `2`-torsion coset bound -/

section OrderedField

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [DecidableEq F]

/-- Over a linearly ordered field with `α₁ < α₂ < α₃`, the `2`-torsion point `(α₁, 0)` is never
in `2 • E(F)`. -/
theorem not_exists_two_nsmul_eq_rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ < α₂) (h23 : α₂ < α₃) :
    ¬∃ P : (splitCubic α₁ α₂ α₃).toAffine.Point,
      2 • P = rootPoint₁ h12.ne (h12.trans h23).ne := by
  rw [rootPoint₁_def,
    exists_two_nsmul_eq_some_splitCubicCurve_iff two_ne_zero h12.ne (h12.trans h23).ne h23.ne]
  rintro ⟨_, _, ⟨r, hr⟩⟩
  have hlt : α₁ - α₃ < 0 := sub_lt_zero.mpr (h12.trans h23)
  linarith [mul_self_nonneg r]

/-- Over a linearly ordered field with `α₁ < α₂ < α₃`, `2 • P ≠ (α₁, 0)` for every rational
point `P`. -/
theorem two_nsmul_ne_rootPoint₁ {α₁ α₂ α₃ : F} (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    (P : (splitCubic α₁ α₂ α₃).toAffine.Point) :
    2 • P ≠ rootPoint₁ h12.ne (h12.trans h23).ne := fun h ↦
  not_exists_two_nsmul_eq_rootPoint₁ h12 h23 ⟨P, h⟩

/-- Over a linearly ordered field with `α₁ < α₂ < α₃`, the `2`-torsion point `(α₂, 0)` is never
in `2 • E(F)`. -/
theorem not_exists_two_nsmul_eq_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ < α₂) (h23 : α₂ < α₃) :
    ¬∃ P : (splitCubic α₁ α₂ α₃).toAffine.Point,
      2 • P = rootPoint₂ h12.ne h23.ne := by
  rw [rootPoint₂_def,
    exists_two_nsmul_eq_some_splitCubicCurve_iff two_ne_zero h12.ne (h12.trans h23).ne h23.ne]
  rintro ⟨_, _, ⟨r, hr⟩⟩
  have hlt : α₂ - α₃ < 0 := sub_lt_zero.mpr h23
  linarith [mul_self_nonneg r]

/-- Over a linearly ordered field with `α₁ < α₂ < α₃`, `2 • P ≠ (α₂, 0)` for every rational
point `P`. -/
theorem two_nsmul_ne_rootPoint₂ {α₁ α₂ α₃ : F} (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    (P : (splitCubic α₁ α₂ α₃).toAffine.Point) :
    2 • P ≠ rootPoint₂ h12.ne h23.ne := fun h ↦
  not_exists_two_nsmul_eq_rootPoint₂ h12 h23 ⟨P, h⟩

/-- Over a linearly ordered field with `α₁ < α₂ < α₃`, every point `P` with `2 • P ≠ 0` admits a
`2`-torsion translate `P + T = (x, y)` satisfying `α₃ < x`, `y ≠ 0`, and
`(α₃ - α₁) * (α₃ - α₂) ≤ (x - α₃) ^ 2`. -/
theorem exists_add_twoTorsion_abscissa_ge {α₁ α₂ α₃ : F} (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    {P : (splitCubic α₁ α₂ α₃).toAffine.Point} (hP : 2 • P ≠ 0) :
    ∃ T : (splitCubic α₁ α₂ α₃).toAffine.Point, 2 • T = 0 ∧
      ∃ (x y : F) (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y),
        P + T = WeierstrassCurve.Affine.Point.some x y h ∧
          α₃ < x ∧ y ≠ 0 ∧ (α₃ - α₁) * (α₃ - α₂) ≤ (x - α₃) ^ 2 := by
  have h13 : α₁ < α₃ := h12.trans h23
  -- First translate `P` by `{0, (α₂, 0)}` to achieve `α₃ < x₁`.
  have hstep₁ : ∃ T₁ : (splitCubic α₁ α₂ α₃).toAffine.Point, 2 • T₁ = 0 ∧
      ∃ (x₁ y₁ : F) (h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁),
        P + T₁ = Point.some x₁ y₁ h₁ ∧ α₃ < x₁ ∧ y₁ ≠ 0 := by
    rcases P with _ | ⟨x₀, y₀, h₀⟩
    · exact False.elim (hP (nsmul_zero 2))
    have hy₀ : y₀ ≠ 0 := y_ne_zero_of_two_nsmul_ne_zero hP
    have hy₀_pos : 0 < y₀ ^ 2 := sq_pos_of_ne_zero hy₀
    have heq₀ : (x₀ - α₁) * (x₀ - α₂) * (x₀ - α₃) = y₀ ^ 2 :=
      ((splitCubic_equation_iff α₁ α₂ α₃ x₀ y₀).mp h₀.1).symm
    have hprod_pos : 0 < (x₀ - α₁) * (x₀ - α₂) * (x₀ - α₃) := heq₀ ▸ hy₀_pos
    rcases lt_trichotomy x₀ α₃ with hx₀_lt | rfl | hx₀_gt
    · have h12_neg : (x₀ - α₁) * (x₀ - α₂) < 0 := by
        by_contra hge
        push Not at hge
        have hle : (x₀ - α₁) * (x₀ - α₂) * (x₀ - α₃) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hge (sub_nonpos.mpr hx₀_lt.le)
        linarith
      have hx₀_gt₁ : α₁ < x₀ := by
        by_contra hle
        push Not at hle
        have hnonneg : 0 ≤ (x₀ - α₁) * (x₀ - α₂) :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
            (sub_nonpos.mpr (hle.trans_lt h12).le)
        linarith
      have hx₀_lt₂ : x₀ < α₂ := by
        by_contra hge
        push Not at hge
        have hnonneg : 0 ≤ (x₀ - α₁) * (x₀ - α₂) :=
          mul_nonneg (sub_nonneg.mpr (h12.le.trans hge)) (sub_nonneg.mpr hge)
        linarith
      have hPT₂_ne : Point.some x₀ y₀ h₀ + rootPoint₂ h12.ne h23.ne ≠ 0 := by
        rw [rootPoint₂_def, Point.add_of_X_ne hx₀_lt₂.ne]
        exact Point.some_ne_zero _
      obtain ⟨x₁, y₁, h₁, hPT₂⟩ := Point.exists_eq_some_of_ne_zero hPT₂_ne
      have h2PT₂ : 2 • Point.some x₁ y₁ h₁ ≠ 0 := by
        rw [← hPT₂, smul_add, two_nsmul_rootPoint₂, add_zero]
        exact hP
      have hy₁ : y₁ ≠ 0 := y_ne_zero_of_two_nsmul_ne_zero h2PT₂
      have htrans := xCoord_add_rootPoint₂_sub_mul_sub h12.ne h23.ne h₀ hx₀_lt₂.ne
      rw [hPT₂, Point.xCoord_some] at htrans
      have hrel : (x₁ - α₃) * (α₂ - x₀) = (α₃ - α₂) * (x₀ - α₁) := by
        linear_combination -htrans
      have hrhs_pos : 0 < (α₃ - α₂) * (x₀ - α₁) :=
        mul_pos (sub_pos.mpr h23) (sub_pos.mpr hx₀_gt₁)
      have hx₁_gt : α₃ < x₁ := by
        by_contra hle
        push Not at hle
        have hnonpos : (x₁ - α₃) * (α₂ - x₀) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr hx₀_lt₂.le)
        linarith
      exact ⟨rootPoint₂ h12.ne h23.ne, two_nsmul_rootPoint₂ h12.ne h23.ne,
        x₁, y₁, h₁, hPT₂, hx₁_gt, hy₁⟩
    · simp only [sub_self, mul_zero, lt_self_iff_false] at hprod_pos
    · exact ⟨0, nsmul_zero 2, x₀, y₀, h₀, add_zero _, hx₀_gt, hy₀⟩
  obtain ⟨T₁, hT₁, x₁, y₁, h₁, hPT₁, hx₁, hy₁⟩ := hstep₁
  -- Next, either `(x₁ - α₃) ^ 2 ≥ c` already, or translating further by `(α₃, 0)` achieves it.
  by_cases hbound : (α₃ - α₁) * (α₃ - α₂) ≤ (x₁ - α₃) ^ 2
  · exact ⟨T₁, hT₁, x₁, y₁, h₁, hPT₁, hx₁, hy₁, hbound⟩
  · push Not at hbound
    have hQT₃_ne : Point.some x₁ y₁ h₁ + rootPoint₃ h13.ne h23.ne ≠ 0 := by
      rw [rootPoint₃_def, Point.add_of_X_ne hx₁.ne']
      exact Point.some_ne_zero _
    obtain ⟨x₂, y₂, h₂, hQT₃⟩ := Point.exists_eq_some_of_ne_zero hQT₃_ne
    have hPT : P + (T₁ + rootPoint₃ h13.ne h23.ne) = Point.some x₂ y₂ h₂ := by
      rw [← add_assoc, hPT₁, hQT₃]
    have h2T : 2 • (T₁ + rootPoint₃ h13.ne h23.ne) = 0 := by
      rw [smul_add, hT₁, two_nsmul_rootPoint₃, add_zero]
    have h2PT : 2 • Point.some x₂ y₂ h₂ ≠ 0 := by
      rw [← hPT, smul_add, h2T, add_zero]
      exact hP
    have hy₂ : y₂ ≠ 0 := y_ne_zero_of_two_nsmul_ne_zero h2PT
    have htrans := xCoord_add_rootPoint₃_sub_mul_sub h13.ne h23.ne h₁ hx₁.ne'
    rw [hQT₃, Point.xCoord_some] at htrans
    have hc_pos : 0 < (α₃ - α₁) * (α₃ - α₂) := mul_pos (sub_pos.mpr h13) (sub_pos.mpr h23)
    have hz₁_pos : 0 < x₁ - α₃ := sub_pos.mpr hx₁
    have hx₂_gt : α₃ < x₂ := by
      by_contra hle
      push Not at hle
      have hnonpos : (x₂ - α₃) * (x₁ - α₃) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hz₁_pos.le
      linarith
    have hge₂ : (α₃ - α₁) * (α₃ - α₂) ≤ (x₂ - α₃) ^ 2 := by
      by_contra hlt₂
      push Not at hlt₂
      have hsq_prod : (x₂ - α₃) ^ 2 * (x₁ - α₃) ^ 2 = ((α₃ - α₁) * (α₃ - α₂)) ^ 2 := by
        linear_combination ((x₂ - α₃) * (x₁ - α₃) + (α₃ - α₁) * (α₃ - α₂)) * htrans
      nlinarith [sq_nonneg (x₂ - α₃), sq_nonneg (x₁ - α₃)]
    exact ⟨T₁ + rootPoint₃ h13.ne h23.ne, h2T, x₂, y₂, h₂, hPT, hx₂_gt, hy₂, hge₂⟩

end OrderedField

section OrderedNumerators

variable {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Positivity of the three duplication numerators `(x - αᵢ) ^ 2 - (αⱼ - αᵢ)(αₖ - αᵢ)` when
`α₁ < α₂ < α₃ < x` and `(α₃ - α₁)(α₃ - α₂) ≤ (x - α₃) ^ 2`. -/
theorem duplication_numerators_nonneg {α₁ α₂ α₃ x : F} (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    (hx : α₃ < x) (hge : (α₃ - α₁) * (α₃ - α₂) ≤ (x - α₃) ^ 2) :
    0 < (x - α₁) ^ 2 - (α₂ - α₁) * (α₃ - α₁) ∧
      0 < (x - α₂) ^ 2 - (α₁ - α₂) * (α₃ - α₂) ∧
      0 ≤ (x - α₃) ^ 2 - (α₁ - α₃) * (α₂ - α₃) := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · linarith [show (α₁ - α₃) * (α₂ - α₃) = (α₃ - α₁) * (α₃ - α₂) by ring]

end OrderedNumerators

end Papers.arxiv_1412_3258
