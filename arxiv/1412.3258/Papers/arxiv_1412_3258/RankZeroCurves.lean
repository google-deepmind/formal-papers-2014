module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada and Sajad Salami,
"On $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v2),
https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import PaperLib.AlgebraicGeometry.EllipticCurve.SplitTwoDescent
public import Papers.arxiv_1412_3258.Defs

import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Papers.arxiv_1412_3258.TwoDivisibility
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# Split-Cubic `2`-Descent and Rank-Zero Rational `θ`-Congruent Elliptic Curves

This module develops elementary `2`-descent over `ℚ` on split cubic elliptic curves
`splitCubic α₁ α₂ α₃ : y² = (x - α₁)(x - α₂)(x - α₃)` (`α₁ < α₂ < α₃` integers) and
establishes `Module.finrank ℤ E_{n, θ}(ℚ) = 0` for the five rational `θ`-congruent elliptic
curves appearing in `arXiv:1412.3258v2` (the `n = 1` counterexample over `ℚ(√3)` at `θ = 2π/3`
together with key `θ ∈ {π/3, 2π/3, arccos(-1/8)}` rank-zero curves):

1. **General finitely-generated `2`-descent criterion
   (`finrank_eq_zero_of_forall_exists_torsion_add_two_nsmul`)**: if every point `P`
   in a finitely generated abelian group `G` decomposes as `T + 2 • Q` with `IsOfFinAddOrder T`,
   then `Module.finrank ℤ G = 0`.
2. **Split-cubic collinearity square-class identity**:
   `mul_sub_addX_eq_sq_splitCubicCurve`,
   `exists_two_nsmul_eq_add_of_isSquare_mul`, and
   `isSquare_mul_of_two_nsmul_eq_add_splitCubicCurve`, giving explicit criteria for
   sums of two finite points to lie in `2 • E(F)` and conversely.
3. **Square-free core decomposition and congruence descent over `ℚ`**: integer numerator/denominator
   representation `x = a / d²`, `y = b / d³`, square-free core factorization
   `a - αᵢ d² = sᵢ uᵢ²` with `s₁ s₂ s₃` a square and `cᵢ = |sᵢ|` dividing `(αⱼ - αᵢ)(αₖ - αᵢ)`,
   prime-parity filtering, and local modulo-`3` / modulo-`8` obstructions eliminating non-trivial
   `2`-Selmer classes.
4. **Rank-zero rational `θ`-congruent curves**: `Module.finrank ℤ E_{n, θ}(ℚ) = 0` for
   `E_{1, 2π/3}(ℚ)`, `E_{3, 2π/3}(ℚ)`, `E_{1, π/3}(ℚ)`, `E_{5, π/3}(ℚ)`, and
   `E_{1, arccos(-1/8)}(ℚ)`.

## Main declarations

* `finrank_eq_zero_of_forall_exists_torsion_add_two_nsmul`: `2`-descent rank-`0`
  criterion for finitely generated abelian groups.
* `mul_sub_addX_eq_sq_splitCubicCurve`,
  `exists_two_nsmul_eq_add_of_isSquare_mul`,
  `isSquare_mul_of_two_nsmul_eq_add_splitCubicCurve`: split-cubic collinearity
  square-class identity and `2`-descent sum criterion.
* `finrank_thetaCongruentCurve_two_neg_one_one`: rank `0` for `E_{1, 2π/3}(ℚ)`.
* `finrank_thetaCongruentCurve_two_neg_one_three`: rank `0` for `E_{3, 2π/3}(ℚ)`.
* `finrank_thetaCongruentCurve_two_one_one`: rank `0` for `E_{1, π/3}(ℚ)`.
* `finrank_thetaCongruentCurve_two_one_five`: rank `0` for `E_{5, π/3}(ℚ)`.
* `finrank_thetaCongruentCurve_eight_neg_one_one`: rank `0` for
  `E_{1, arccos(-1/8)}(ℚ)`.

## Source correspondence

`main.tex` (`arXiv:1412.3258v2`):

* Section 1, lines 131–137 (`rank(E_{1, 2π/3}(ℚ)) = rank(E_{3, 2π/3}(ℚ)) = 0` counterexample for
  `m = 3 = sqf(2r(r - s))`): `finrank_thetaCongruentCurve_two_neg_one_one`,
  `finrank_thetaCongruentCurve_two_neg_one_three`.
* Section 1 and Section 3 (`E_{n, θ}(ℚ)` rank-`0` instances at `θ ∈ {π/3, 2π/3, arccos(-1/8)}`):
  `finrank_thetaCongruentCurve_two_one_one`,
  `finrank_thetaCongruentCurve_two_one_five`,
  `finrank_thetaCongruentCurve_eight_neg_one_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1412_3258

open PaperLib.Nat

open PaperLib.WeierstrassCurve

open WeierstrassCurve

open WeierstrassCurve.Affine

/-! ### Section 1: General finitely-generated `2`-descent rank-`0` lemma -/

section RankZeroOfTwoDescent

/-- If every element of a finitely generated abelian group `G` decomposes as `T + 2 • Q` with `T`
of finite additive order, then `Module.finrank ℤ G = 0`. -/
theorem finrank_eq_zero_of_forall_exists_torsion_add_two_nsmul
    {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (h : ∀ P : G, ∃ T Q : G, IsOfFinAddOrder T ∧ P = T + 2 • Q) :
    Module.finrank ℤ G = 0 := by
  let N := Submodule.torsion ℤ G
  let M := G ⧸ N
  have hfree : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  have hrk : Module.finrank ℤ M = Module.finrank ℤ G :=
    finrank_quotient_eq_of_le_torsion le_rfl
  rw [← hrk]
  by_contra hpos
  let b := Module.Free.chooseBasis ℤ M
  have hcard : 0 < Fintype.card (Module.Free.ChooseBasisIndex ℤ M) := by
    have := Module.finrank_eq_card_basis b
    omega
  have hne : Nonempty (Module.Free.ChooseBasisIndex ℤ M) := Fintype.card_pos_iff.mp hcard
  let i₀ := Classical.arbitrary (Module.Free.ChooseBasisIndex ℤ M)
  obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective N (b i₀)
  obtain ⟨T, Q, hT, rfl⟩ := h P
  have hT_mem : T ∈ N := by
    change T ∈ (Submodule.torsion ℤ G).toAddSubgroup
    rw [Submodule.torsion_int]
    exact (AddCommGroup.mem_torsion T).mpr hT
  have hmk : (Submodule.Quotient.mk (T + 2 • Q) : M) = 2 • (Submodule.Quotient.mk Q : M) := by
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N).mpr hT_mem, zero_add]
    rfl
  rw [hmk] at hP
  have hcoord := congrArg (fun m ↦ b.coord i₀ m) hP
  simp only [map_nsmul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at hcoord
  change 2 * ((b.repr (Submodule.Quotient.mk Q)) i₀) = 1 at hcoord
  omega

end RankZeroOfTwoDescent

/-! ### Section 2: Split-cubic collinearity square-class identity and `2`-descent corollaries -/

section SplitCubicCollinearity

private lemma mul_sub_addX_eq_sq_of_equation_splitCubicCurve {F : Type*} [Field F] [DecidableEq F]
    {α₁ α₂ α₃ x₁ y₁ x₂ y₂ : F}
    (h₁ : (splitCubic α₁ α₂ α₃).toAffine.Equation x₁ y₁)
    (h₂ : (splitCubic α₁ α₂ α₃).toAffine.Equation x₂ y₂)
    (hx : x₁ ≠ x₂) {α : F} (hα : α ∈ ({α₁, α₂, α₃} : Set F)) :
    let ℓ := (splitCubic α₁ α₂ α₃).toAffine.slope x₁ x₂ y₁ y₂
    (x₁ - α) * (x₂ - α) * ((splitCubic α₁ α₂ α₃).toAffine.addX x₁ x₂ ℓ - α) =
      (ℓ * (α - x₁) + y₁) ^ 2 := by
  dsimp only
  set ℓ := (splitCubic α₁ α₂ α₃).toAffine.slope x₁ x₂ y₁ y₂
  have hslope : ℓ * (x₁ - x₂) = y₁ - y₂ := by
    change (splitCubic α₁ α₂ α₃).toAffine.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂
    rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  have heq₁ := (splitCubic_equation_iff α₁ α₂ α₃ x₁ y₁).mp h₁
  have heq₂ := (splitCubic_equation_iff α₁ α₂ α₃ x₂ y₂).mp h₂
  have hy₂ : y₂ = y₁ - ℓ * (x₁ - x₂) := by linear_combination hslope
  have heq₂' : (y₁ - ℓ * (x₁ - x₂)) ^ 2 = (x₂ - α₁) * (x₂ - α₂) * (x₂ - α₃) := by
    rwa [← hy₂]
  have haddX : (splitCubic α₁ α₂ α₃).toAffine.addX x₁ x₂ ℓ =
      ℓ ^ 2 + (α₁ + α₂ + α₃) - x₁ - x₂ := by
    simp only [Affine.addX, a₁_of_isCharNeTwoNF, splitCubic_a₂]
    ring
  rw [haddX]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
  rcases hα with hα₁ | hα₂ | hα₃
  · subst hα₁
    linear_combination -(x₁ - α) * heq₂' + (x₂ - α) * heq₁
  · subst hα₂
    linear_combination -(x₁ - α) * heq₂' + (x₂ - α) * heq₁
  · subst hα₃
    linear_combination -(x₁ - α) * heq₂' + (x₂ - α) * heq₁

/-- **Split-cubic collinearity square-class identity**: on `splitCubic α₁ α₂ α₃` over any field
`F`, if `(x₁, y₁)` and `(x₂, y₂)` are nonsingular affine points with `x₁ ≠ x₂` and
`x₃ = addX x₁ x₂ (slope x₁ x₂ y₁ y₂)`, then for every root `α ∈ {α₁, α₂, α₃}`,
`(x₁ - α) * (x₂ - α) * (x₃ - α) = (slope x₁ x₂ y₁ y₂ * (α - x₁) + y₁) ^ 2`. -/
theorem mul_sub_addX_eq_sq_splitCubicCurve {F : Type*} [Field F] [DecidableEq F]
    {α₁ α₂ α₃ x₁ y₁ x₂ y₂ : F}
    (h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁)
    (h₂ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) {α : F} (hα : α ∈ ({α₁, α₂, α₃} : Set F)) :
    let ℓ := (splitCubic α₁ α₂ α₃).toAffine.slope x₁ x₂ y₁ y₂
    (x₁ - α) * (x₂ - α) * ((splitCubic α₁ α₂ α₃).toAffine.addX x₁ x₂ ℓ - α) =
      (ℓ * (α - x₁) + y₁) ^ 2 :=
  mul_sub_addX_eq_sq_of_equation_splitCubicCurve h₁.1 h₂.1 hx hα

private lemma isSquare_of_isSquare_mul_eq_sq {F : Type*} [Field F] {a b c : F}
    (ha : a ≠ 0) (hsq : IsSquare a) (heq : a * b = c ^ 2) : IsSquare b := by
  obtain ⟨u, rfl⟩ := hsq
  have hu : u ≠ 0 := fun h0 ↦ ha (by rw [h0, mul_zero])
  refine ⟨c / u, ?_⟩
  rw [div_mul_div_comm, ← sq, ← heq, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hu)]

private lemma sub_roots_ne_zero_of_y_ne_zero {F : Type*} [Field F] {α₁ α₂ α₃ x y : F}
    (h : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    x - α₁ ≠ 0 ∧ x - α₂ ≠ 0 ∧ x - α₃ ≠ 0 := by
  have heq := (splitCubic_equation_iff α₁ α₂ α₃ x y).mp h.1
  have hprod : (x - α₁) * (x - α₂) * (x - α₃) ≠ 0 := heq ▸ pow_ne_zero 2 hy
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hprod),
    right_ne_zero_of_mul (left_ne_zero_of_mul hprod),
    right_ne_zero_of_mul hprod⟩

/-- On `splitCubic α₁ α₂ α₃` over a field `F` with `(2 : F) ≠ 0` and pairwise distinct roots,
if `P₁ = (x₁, y₁)` and `P₂ = (x₂, y₂)` have `y₁ ≠ 0`, `y₂ ≠ 0`, and `(x₁ - αᵢ) * (x₂ - αᵢ)` is a
square in `F` for `i = 1, 2, 3`, then `P₁ + P₂` lies in `2 • E(F)`. -/
theorem exists_two_nsmul_eq_add_of_isSquare_mul {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    {x₁ y₁ x₂ y₂ : F}
    (h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁)
    (h₂ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₂ y₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hsq₁ : IsSquare ((x₁ - α₁) * (x₂ - α₁)))
    (hsq₂ : IsSquare ((x₁ - α₂) * (x₂ - α₂)))
    (hsq₃ : IsSquare ((x₁ - α₃) * (x₂ - α₃))) :
    ∃ R : (splitCubic α₁ α₂ α₃).toAffine.Point,
      2 • R = Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ := by
  by_cases hx : x₁ = x₂
  · rcases Point.eq_or_eq_neg_of_xCoord_eq (Point.some_ne_zero h₁) (Point.some_ne_zero h₂)
        (by simp [hx]) with hEq | hNeg
    · exact ⟨Point.some x₂ y₂ h₂, by rw [hEq, two_nsmul]⟩
    · exact ⟨0, by rw [hNeg, neg_add_cancel, nsmul_zero]⟩
  · obtain ⟨h1a, h1b, h1c⟩ := sub_roots_ne_zero_of_y_ne_zero h₁ hy₁
    obtain ⟨h2a, h2b, h2c⟩ := sub_roots_ne_zero_of_y_ne_zero h₂ hy₂
    have hid₁ := mul_sub_addX_eq_sq_of_equation_splitCubicCurve h₁.1 h₂.1 hx
      (show α₁ ∈ ({α₁, α₂, α₃} : Set F) by simp)
    have hid₂ := mul_sub_addX_eq_sq_of_equation_splitCubicCurve h₁.1 h₂.1 hx
      (show α₂ ∈ ({α₁, α₂, α₃} : Set F) by simp)
    have hid₃ := mul_sub_addX_eq_sq_of_equation_splitCubicCurve h₁.1 h₂.1 hx
      (show α₃ ∈ ({α₁, α₂, α₃} : Set F) by simp)
    rw [Point.add_of_X_ne hx]
    exact (exists_two_nsmul_eq_some_splitCubicCurve_iff h2 h12 h13 h23 _).mpr
      ⟨isSquare_of_isSquare_mul_eq_sq (mul_ne_zero h1a h2a) hsq₁ hid₁,
        isSquare_of_isSquare_mul_eq_sq (mul_ne_zero h1b h2b) hsq₂ hid₂,
        isSquare_of_isSquare_mul_eq_sq (mul_ne_zero h1c h2c) hsq₃ hid₃⟩

/-- If `Q = 2 • P` is a finite non-`2`-torsion point `(x₁, y₁)` (`y₁ ≠ 0`) on
`splitCubic α₁ α₂ α₃` over a field `F` (`(2 : F) ≠ 0`, `αᵢ` pairwise distinct), and
`Q = A + B` for finite affine points `A = (x₂, y₂)` and `B = (x₃, y₃)`, then
`(x₂ - αᵢ) * (x₃ - αᵢ)` is a square in `F` for `i = 1, 2, 3`. -/
theorem isSquare_mul_of_two_nsmul_eq_add_splitCubicCurve {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {α₁ α₂ α₃ : F} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    {P : (splitCubic α₁ α₂ α₃).toAffine.Point}
    {x₁ y₁ x₂ y₂ x₃ y₃ : F}
    (h₁ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₁ y₁)
    (h₂ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₂ y₂)
    (h₃ : (splitCubic α₁ α₂ α₃).toAffine.Nonsingular x₃ y₃)
    (hy₁ : y₁ ≠ 0)
    (h2P : 2 • P = Point.some x₁ y₁ h₁)
    (hsum : Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃) :
    IsSquare ((x₂ - α₁) * (x₃ - α₁)) ∧
      IsSquare ((x₂ - α₂) * (x₃ - α₂)) ∧
      IsSquare ((x₂ - α₃) * (x₃ - α₃)) := by
  obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩⟩ :=
    (exists_two_nsmul_eq_some_splitCubicCurve_iff h2 h12 h13 h23 h₁).mp ⟨P, h2P⟩
  obtain ⟨h1a, h1b, h1c⟩ := sub_roots_ne_zero_of_y_ne_zero h₁ hy₁
  have hB : Point.some x₃ y₃ h₃ = Point.some x₁ y₁ h₁ + (-Point.some x₂ y₂ h₂) := by
    rw [hsum, add_comm (Point.some x₂ y₂ h₂), add_neg_cancel_right]
  by_cases hx12 : x₁ = x₂
  · rcases Point.eq_or_eq_neg_of_xCoord_eq (Point.some_ne_zero h₁) (Point.some_ne_zero h₂)
        (by rw [Point.xCoord_some, Point.xCoord_some, hx12]) with hEq | hNeg
    · rw [hEq, add_neg_cancel] at hB
      exact False.elim (Point.some_ne_zero h₃ hB)
    · have h2A : 2 • (-Point.some x₂ y₂ h₂) = Point.some x₃ y₃ h₃ := by
        rw [two_nsmul, hB, hNeg]
      obtain ⟨hsq₃₁, hsq₃₂, hsq₃₃⟩ :=
        (exists_two_nsmul_eq_some_splitCubicCurve_iff h2 h12 h13 h23 h₃).mp ⟨_, h2A⟩
      subst hx12
      exact ⟨IsSquare.mul ⟨u₁, hu₁⟩ hsq₃₁, IsSquare.mul ⟨u₂, hu₂⟩ hsq₃₂,
        IsSquare.mul ⟨u₃, hu₃⟩ hsq₃₃⟩
  · have hneg₂_ne : -Point.some x₂ y₂ h₂ ≠ 0 := neg_ne_zero.mpr (Point.some_ne_zero h₂)
    obtain ⟨xn₂, yn₂, hns_neg₂, hsome_neg₂⟩ := Point.exists_eq_some_of_ne_zero hneg₂_ne
    have hxn₂ : x₂ = xn₂ := by
      have hc := congrArg Point.xCoord hsome_neg₂
      rw [Point.xCoord_neg, Point.xCoord_some, Point.xCoord_some] at hc
      exact hc
    subst hxn₂
    rw [hsome_neg₂, Point.add_of_X_ne hx12] at hB
    set ℓ := (splitCubic α₁ α₂ α₃).toAffine.slope x₁ x₂ y₁ yn₂
    have hx₃_eq : x₃ = (splitCubic α₁ α₂ α₃).toAffine.addX x₁ x₂ ℓ := (Point.some.inj hB).1
    have hid₁ := mul_sub_addX_eq_sq_of_equation_splitCubicCurve h₁.1 hns_neg₂.1 hx12
      (show α₁ ∈ ({α₁, α₂, α₃} : Set F) by simp)
    have hid₂ := mul_sub_addX_eq_sq_of_equation_splitCubicCurve h₁.1 hns_neg₂.1 hx12
      (show α₂ ∈ ({α₁, α₂, α₃} : Set F) by simp)
    have hid₃ := mul_sub_addX_eq_sq_of_equation_splitCubicCurve h₁.1 hns_neg₂.1 hx12
      (show α₃ ∈ ({α₁, α₂, α₃} : Set F) by simp)
    dsimp only at hid₁ hid₂ hid₃
    rw [← hx₃_eq] at hid₁ hid₂ hid₃
    exact ⟨isSquare_of_isSquare_mul_eq_sq (c := ℓ * (α₁ - x₁) + y₁) h1a ⟨u₁, hu₁⟩
        (by linear_combination hid₁),
      isSquare_of_isSquare_mul_eq_sq (c := ℓ * (α₂ - x₁) + y₁) h1b ⟨u₂, hu₂⟩
        (by linear_combination hid₂),
      isSquare_of_isSquare_mul_eq_sq (c := ℓ * (α₃ - x₁) + y₁) h1c ⟨u₃, hu₃⟩
        (by linear_combination hid₃)⟩

end SplitCubicCollinearity

/-! ### Section 3: Rational split-cubic square-free core decomposition and congruence filters -/

section RationalSplitCubicDescent

private lemma gcd_sub_mul_natCast_eq_one {a c : ℤ} {q : ℕ} (hcop : Int.gcd a q = 1) :
    Int.gcd (a - c * (q : ℤ)) q = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← hcop]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
  have h1 : (Int.gcd (a - c * (q : ℤ)) q : ℤ) ∣ a - c * (q : ℤ) := Int.gcd_dvd_left _ _
  have h2 : (Int.gcd (a - c * (q : ℤ)) q : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right _ _
  have ha : (Int.gcd (a - c * (q : ℤ)) q : ℤ) ∣ a := by
    have := dvd_add h1 (dvd_mul_of_dvd_right h2 c)
    rwa [sub_add_cancel] at this
  exact Int.natCast_dvd.mp ha

private lemma exists_sq_eq_of_cube_eq_sq {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (heq : q ^ 3 = m ^ 2) :
    ∃ d : ℕ, 0 < d ∧ q = d ^ 2 ∧ m = d ^ 3 := by
  have hdvd : q ^ 2 ∣ m ^ 2 := ⟨q, by rw [← heq]; ring⟩
  obtain ⟨d, hd⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd
  have hd_pos : 0 < d := by
    rcases eq_or_ne d 0 with rfl | hne
    · rw [mul_zero] at hd; omega
    · exact Nat.pos_of_ne_zero hne
  have hq_eq : q = d ^ 2 := by
    have h1 : q ^ 3 = q ^ 2 * d ^ 2 := by rw [heq, hd]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq 2) (by linear_combination h1)
  refine ⟨d, hd_pos, hq_eq, ?_⟩
  rw [hd, hq_eq]
  ring

private lemma exists_int_num_sq_den_of_equation_splitCubicCurve
    {α₁ α₂ α₃ : ℤ} {x y : ℚ}
    (heq : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Equation x y) :
    ∃ (a : ℤ) (d : ℕ), 0 < d ∧ Int.gcd a d = 1 ∧
      x = (a : ℚ) / (d : ℚ) ^ 2 ∧
      ∃ b : ℤ, y = (b : ℚ) / (d : ℚ) ^ 3 ∧
        b ^ 2 = (a - α₁ * (d : ℤ) ^ 2) * (a - α₂ * (d : ℤ) ^ 2) * (a - α₃ * (d : ℤ) ^ 2) := by
  have heq' := (splitCubic_equation_iff (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ) x y).mp heq
  let p : ℤ := x.num
  let q : ℕ := x.den
  have hq_pos : 0 < q := x.pos
  have hpq_cop : Int.gcd p q = 1 := x.reduced
  have hx_eq : x = (p : ℚ) / (q : ℚ) := (Rat.num_div_den x).symm
  let N : ℤ := (p - α₁ * q) * (p - α₂ * q) * (p - α₃ * q)
  have hN_cop : Nat.Coprime N.natAbs (q ^ 3) := by
    have hc1 : Nat.Coprime (p - α₁ * q).natAbs q := gcd_sub_mul_natCast_eq_one hpq_cop
    have hc2 : Nat.Coprime (p - α₂ * q).natAbs q := gcd_sub_mul_natCast_eq_one hpq_cop
    have hc3 : Nat.Coprime (p - α₃ * q).natAbs q := gcd_sub_mul_natCast_eq_one hpq_cop
    have h12 : Nat.Coprime ((p - α₁ * q) * (p - α₂ * q)).natAbs q := by
      rw [Int.natAbs_mul]; exact Nat.Coprime.mul_left hc1 hc2
    have h123 : Nat.Coprime N.natAbs q := by
      dsimp only [N]; rw [Int.natAbs_mul]; exact Nat.Coprime.mul_left h12 hc3
    exact Nat.Coprime.pow_right 3 h123
  let b : ℤ := y.num
  let m : ℕ := y.den
  have hm_pos : 0 < m := y.pos
  have hbm_cop : Nat.Coprime b.natAbs m := y.reduced
  have hy_eq : y = (b : ℚ) / (m : ℚ) := (Rat.num_div_den y).symm
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hrat : (b : ℚ) ^ 2 / (m : ℚ) ^ 2 = (N : ℚ) / (q : ℚ) ^ 3 := by
    calc (b : ℚ) ^ 2 / (m : ℚ) ^ 2 = y ^ 2 := by rw [hy_eq, div_pow]
      _ = (x - α₁) * (x - α₂) * (x - α₃) := heq'
      _ = (N : ℚ) / (q : ℚ) ^ 3 := by
        rw [hx_eq]; dsimp only [N]; push_cast; field_simp
  have hint_eq : b ^ 2 * (q : ℤ) ^ 3 = N * (m : ℤ) ^ 2 := by
    have hcross : (b : ℚ) ^ 2 * (q : ℚ) ^ 3 = (N : ℚ) * (m : ℚ) ^ 2 :=
      (div_eq_div_iff (pow_ne_zero 2 hmQ) (pow_ne_zero 3 hqQ)).mp hrat
    exact_mod_cast hcross
  have hnat_eq : b.natAbs ^ 2 * q ^ 3 = N.natAbs * m ^ 2 := by
    have := congrArg Int.natAbs hint_eq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hbm2_cop : Nat.Coprime (b.natAbs ^ 2) (m ^ 2) :=
    (hbm_cop.pow_left 2).pow_right 2
  have hm2_dvd_q3 : m ^ 2 ∣ q ^ 3 :=
    hbm2_cop.symm.dvd_of_dvd_mul_left ⟨N.natAbs, by linarith⟩
  have hq3_dvd_m2 : q ^ 3 ∣ m ^ 2 :=
    hN_cop.symm.dvd_of_dvd_mul_left ⟨b.natAbs ^ 2, by linarith⟩
  obtain ⟨d, hd_pos, hq_eq, hm_eq⟩ :=
    exists_sq_eq_of_cube_eq_sq hq_pos hm_pos (Nat.dvd_antisymm hq3_dvd_m2 hm2_dvd_q3)
  have had_cop : Int.gcd p d = 1 := by
    have hpq_nat : Nat.Coprime p.natAbs q := hpq_cop
    rw [hq_eq] at hpq_nat
    change Nat.Coprime p.natAbs d
    exact Nat.Coprime.coprime_dvd_right ⟨d, sq d⟩ hpq_nat
  refine ⟨p, d, hd_pos, had_cop, ?_, b, ?_, ?_⟩
  · rw [hx_eq, hq_eq]; push_cast; rfl
  · rw [hy_eq, hm_eq]; push_cast; rfl
  · have hN_eq : N = (p - α₁ * (d : ℤ) ^ 2) * (p - α₂ * (d : ℤ) ^ 2) *
        (p - α₃ * (d : ℤ) ^ 2) := by
      dsimp only [N]; rw [hq_eq]; push_cast; rfl
    have hqm_eq : (q : ℤ) ^ 3 = (m : ℤ) ^ 2 := by
      rw [hq_eq, hm_eq]; push_cast; ring
    have hm2_ne : (m : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm_pos.ne')
    rw [hqm_eq, hN_eq] at hint_eq
    exact mul_right_cancel₀ hm2_ne hint_eq

private lemma sqfreeCore_dvd_of_coprime_diff {u v δ : ℤ} {d : ℕ}
    (hud : Int.gcd u d = 1) (hdiff : u - v = δ * (d : ℤ) ^ 2)
    {p : ℕ} (hp : p.Prime) (hp_u : p ∣ (sqfreeCore u.natAbs)) (hp_v : p ∣ (sqfreeCore v.natAbs)) :
    p ∣ δ.natAbs := by
  have hp_un : p ∣ u.natAbs :=
    dvd_trans hp_u ⟨(sqfreeRoot u.natAbs) ^ 2, by
      rw [mul_comm]; exact (sqfreeRoot_sq_mul_sqfreeCore u.natAbs).symm⟩
  have hp_vn : p ∣ v.natAbs :=
    dvd_trans hp_v ⟨(sqfreeRoot v.natAbs) ^ 2, by
      rw [mul_comm]; exact (sqfreeRoot_sq_mul_sqfreeCore v.natAbs).symm⟩
  have hp_uz : (p : ℤ) ∣ u := Int.natCast_dvd.mpr hp_un
  have hp_vz : (p : ℤ) ∣ v := Int.natCast_dvd.mpr hp_vn
  have hp_prod : (p : ℤ) ∣ δ * (d : ℤ) ^ 2 := hdiff ▸ dvd_sub hp_uz hp_vz
  have hp_prod_nat : p ∣ δ.natAbs * d ^ 2 := by
    have := Int.natCast_dvd.mp hp_prod
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  rcases hp.dvd_mul.mp hp_prod_nat with hδ | hd2
  · exact hδ
  · have hp_d : p ∣ d := hp.dvd_of_dvd_pow hd2
    have hp_gcd : p ∣ Int.gcd u d := Nat.dvd_gcd hp_un hp_d
    rw [hud] at hp_gcd
    exact False.elim (hp.not_dvd_one hp_gcd)

private lemma dvd_of_squarefree_of_forall_prime_dvd {c M : ℕ} (hc : Squarefree c)
    (h : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ M) : c ∣ M := by
  induction c using Nat.strong_induction_on generalizing M with
  | ind c ih =>
    by_cases hc1 : c = 1
    · subst hc1; exact one_dvd M
    · obtain ⟨p, hp, hp_c⟩ := Nat.exists_prime_and_dvd hc1
      obtain ⟨c', rfl⟩ := hp_c
      have hp_M : p ∣ M := h p hp (dvd_mul_right p c')
      obtain ⟨M', rfl⟩ := hp_M
      have hcop : Nat.Coprime p c' := by
        rw [hp.coprime_iff_not_dvd]
        intro hp_c'
        exact hp.not_isUnit (hc p (mul_dvd_mul_left p hp_c'))
      have hc'_sqf : Squarefree c' := hc.of_mul_right
      have hc'_lt : c' < p * c' := by
        have hc'_pos : 0 < c' := Nat.pos_of_ne_zero hc'_sqf.ne_zero
        exact lt_mul_of_one_lt_left hc'_pos hp.one_lt
      refine mul_dvd_mul_left p (ih c' hc'_lt hc'_sqf fun q hq hq_c' ↦ ?_)
      have hq_pM' : q ∣ p * M' := h q hq (dvd_mul_of_dvd_right hq_c' p)
      rcases hq.dvd_mul.mp hq_pM' with hq_p | hq_M'
      · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_p
        subst hqp
        exact False.elim (hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq_c'))
      · exact hq_M'

private lemma isSquare_sqfreeCore_triple {n₁ n₂ n₃ : ℤ}
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hn₃ : n₃ ≠ 0)
    (hprod_sq : IsSquare (n₁.natAbs * n₂.natAbs * n₃.natAbs)) :
    IsSquare ((sqfreeCore n₁.natAbs) * (sqfreeCore n₂.natAbs) * (sqfreeCore n₃.natAbs)) := by
  obtain ⟨r, hr⟩ := hprod_sq
  let b₁ := sqfreeRoot n₁.natAbs
  let b₂ := sqfreeRoot n₂.natAbs
  let b₃ := sqfreeRoot n₃.natAbs
  have hb_pos : 0 < b₁ * b₂ * b₃ := mul_pos
    (mul_pos (sqfreeRoot_pos (Int.natAbs_pos.mpr hn₁))
      (sqfreeRoot_pos (Int.natAbs_pos.mpr hn₂)))
    (sqfreeRoot_pos (Int.natAbs_pos.mpr hn₃))
  have hmul_eq : (b₁ * b₂ * b₃) ^ 2 *
      ((sqfreeCore n₁.natAbs) * (sqfreeCore n₂.natAbs) * (sqfreeCore n₃.natAbs)) = r ^ 2 := by
    calc (b₁ * b₂ * b₃) ^ 2 *
          ((sqfreeCore n₁.natAbs) * (sqfreeCore n₂.natAbs) * (sqfreeCore n₃.natAbs))
      _ = (b₁ ^ 2 * (sqfreeCore n₁.natAbs)) * (b₂ ^ 2 * (sqfreeCore n₂.natAbs)) *
          (b₃ ^ 2 * (sqfreeCore n₃.natAbs)) := by ring
      _ = n₁.natAbs * n₂.natAbs * n₃.natAbs := by
          rw [sqfreeRoot_sq_mul_sqfreeCore, sqfreeRoot_sq_mul_sqfreeCore,
            sqfreeRoot_sq_mul_sqfreeCore]
      _ = r * r := hr
      _ = r ^ 2 := (sq r).symm
  obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_, hmul_eq.symm⟩
  refine ⟨k, ?_⟩
  rw [← sq]
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hb_pos 2)
  rw [hmul_eq, hk]; ring

private lemma sqfreeCore_dvd_mul_diffs {n₁ n₂ n₃ δ₁₂ δ₁₃ : ℤ} {d : ℕ}
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hn₃ : n₃ ≠ 0) (hd_cop : Int.gcd n₁ d = 1)
    (h12 : n₁ - n₂ = δ₁₂ * (d : ℤ) ^ 2) (h13 : n₁ - n₃ = δ₁₃ * (d : ℤ) ^ 2)
    (hprod_sq : IsSquare (n₁.natAbs * n₂.natAbs * n₃.natAbs)) :
    (sqfreeCore n₁.natAbs) ∣ δ₁₂.natAbs * δ₁₃.natAbs := by
  have hc1_sqf : Squarefree (sqfreeCore n₁.natAbs) := squarefree_sqfreeCore _
  obtain ⟨t, ht⟩ := isSquare_sqfreeCore_triple hn₁ hn₂ hn₃ hprod_sq
  refine dvd_of_squarefree_of_forall_prime_dvd hc1_sqf fun p hp hp_c1 ↦ ?_
  have hp_t2 : p ∣ t * t := by rw [← ht, mul_assoc]; exact dvd_mul_of_dvd_left hp_c1 _
  have hp_t : p ∣ t := hp.dvd_of_dvd_pow (by rwa [sq])
  have hp2_prod :
      p * p ∣ (sqfreeCore n₁.natAbs) * ((sqfreeCore n₂.natAbs) * (sqfreeCore n₃.natAbs)) := by
    rw [← mul_assoc, ht]; exact mul_dvd_mul hp_t hp_t
  obtain ⟨k, hk⟩ := hp_c1
  have hp_rem : p ∣ k * ((sqfreeCore n₂.natAbs) * (sqfreeCore n₃.natAbs)) := by
    rw [hk, mul_assoc] at hp2_prod; exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2_prod
  have hp_c1' : p ∣ (sqfreeCore n₁.natAbs) := ⟨k, hk⟩
  rcases hp.dvd_mul.mp hp_rem with hp_k | hp_23
  · exact False.elim (hp.not_isUnit (hc1_sqf p (hk ▸ mul_dvd_mul_left p hp_k)))
  · rcases hp.dvd_mul.mp hp_23 with hp_c2 | hp_c3
    · exact dvd_mul_of_dvd_left (sqfreeCore_dvd_of_coprime_diff hd_cop h12 hp hp_c1' hp_c2) _
    · exact dvd_mul_of_dvd_right (sqfreeCore_dvd_of_coprime_diff hd_cop h13 hp hp_c1' hp_c3) _

private lemma int_eq_sign_sqfreeCore_mul_sq {n : ℤ} (hn : n ≠ 0) :
    let c := (sqfreeCore n.natAbs)
    let u : ℤ := sqfreeRoot n.natAbs
    0 < u ∧ ((0 < n ∧ n = (c : ℤ) * u ^ 2) ∨ (n < 0 ∧ n = -(c : ℤ) * u ^ 2)) := by
  dsimp only
  have hu_pos : 0 < (sqfreeRoot n.natAbs : ℤ) :=
    Int.natCast_pos.mpr (sqfreeRoot_pos (Int.natAbs_pos.mpr hn))
  have hnat : (sqfreeCore n.natAbs : ℤ) * (sqfreeRoot n.natAbs : ℤ) ^ 2 =
      (n.natAbs : ℤ) := by
    calc (sqfreeCore n.natAbs : ℤ) * (sqfreeRoot n.natAbs : ℤ) ^ 2
      _ = (((sqfreeRoot n.natAbs) ^ 2 * sqfreeCore n.natAbs : ℕ) : ℤ) := by push_cast; ring
      _ = (n.natAbs : ℤ) := congrArg (Nat.cast (R := ℤ)) (sqfreeRoot_sq_mul_sqfreeCore _)
  refine ⟨hu_pos, ?_⟩
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · right; exact ⟨hneg, by have := Int.ofNat_natAbs_of_nonpos hneg.le; linarith⟩
  · left; exact ⟨hpos, by have := Int.natAbs_of_nonneg hpos.le; linarith⟩

/-- Square-free core decomposition for any finite non-`2`-torsion rational point `(x, y)` on
`splitCubic α₁ α₂ α₃` with integer roots `α₁ < α₂ < α₃`. -/
private lemma exists_sqfree_triple_of_nonsingular_rat
    {α₁ α₂ α₃ : ℤ} (h12 : α₁ < α₂) (h23 : α₂ < α₃) {x y : ℚ}
    (hns : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x y)
    (hy : y ≠ 0) :
    ∃ (c₁ c₂ c₃ : ℕ) (s₁ s₂ s₃ u₁ u₂ u₃ : ℤ) (a : ℤ) (d : ℕ),
      0 < d ∧ Int.gcd a d = 1 ∧ x = (a : ℚ) / (d : ℚ) ^ 2 ∧
      c₁ ∣ (α₂ - α₁).natAbs * (α₃ - α₁).natAbs ∧
      c₂ ∣ (α₂ - α₁).natAbs * (α₃ - α₂).natAbs ∧
      c₃ ∣ (α₃ - α₁).natAbs * (α₃ - α₂).natAbs ∧
      Squarefree c₁ ∧ Squarefree c₂ ∧ Squarefree c₃ ∧
      IsSquare (c₁ * c₂ * c₃) ∧
      ((s₁ = (c₁ : ℤ) ∧ s₂ = (c₂ : ℤ) ∧ s₃ = (c₃ : ℤ)) ∨
        (s₁ = (c₁ : ℤ) ∧ s₂ = -(c₂ : ℤ) ∧ s₃ = -(c₃ : ℤ))) ∧
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₃ ≠ 0 ∧
      a - α₁ * (d : ℤ) ^ 2 = s₁ * u₁ ^ 2 ∧
      a - α₂ * (d : ℤ) ^ 2 = s₂ * u₂ ^ 2 ∧
      a - α₃ * (d : ℤ) ^ 2 = s₃ * u₃ ^ 2 := by
  obtain ⟨a, d, hd_pos, had_cop, hx_eq, b, hy_eq, hb_sq⟩ :=
    exists_int_num_sq_den_of_equation_splitCubicCurve hns.1
  have hb_ne : b ≠ 0 := fun hb0 ↦ hy (by rw [hy_eq, hb0]; simp)
  set n₁ : ℤ := a - α₁ * (d : ℤ) ^ 2
  set n₂ : ℤ := a - α₂ * (d : ℤ) ^ 2
  set n₃ : ℤ := a - α₃ * (d : ℤ) ^ 2
  have hb_pos : 0 < n₁ * n₂ * n₃ := hb_sq ▸ sq_pos_of_ne_zero hb_ne
  have hn₁_ne : n₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hb_pos.ne')
  have hn₂_ne : n₂ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hb_pos.ne')
  have hn₃_ne : n₃ ≠ 0 := right_ne_zero_of_mul hb_pos.ne'
  have hn1_cop : Int.gcd n₁ d = 1 := by
    have h := gcd_sub_mul_natCast_eq_one (c := α₁ * (d : ℤ)) had_cop
    rwa [show a - α₁ * (d : ℤ) * (d : ℤ) = n₁ by dsimp only [n₁]; ring] at h
  have hn2_cop : Int.gcd n₂ d = 1 := by
    have h := gcd_sub_mul_natCast_eq_one (c := α₂ * (d : ℤ)) had_cop
    rwa [show a - α₂ * (d : ℤ) * (d : ℤ) = n₂ by dsimp only [n₂]; ring] at h
  have hn3_cop : Int.gcd n₃ d = 1 := by
    have h := gcd_sub_mul_natCast_eq_one (c := α₃ * (d : ℤ)) had_cop
    rwa [show a - α₃ * (d : ℤ) * (d : ℤ) = n₃ by dsimp only [n₃]; ring] at h
  have hprod_nat_sq : IsSquare (n₁.natAbs * n₂.natAbs * n₃.natAbs) := ⟨b.natAbs, by
    have := congrArg Int.natAbs hb_sq
    simpa [Int.natAbs_mul, sq] using this.symm⟩
  let c₁ := (sqfreeCore n₁.natAbs)
  let c₂ := (sqfreeCore n₂.natAbs)
  let c₃ := (sqfreeCore n₃.natAbs)
  have hc1_dvd : c₁ ∣ (α₂ - α₁).natAbs * (α₃ - α₁).natAbs :=
    sqfreeCore_dvd_mul_diffs hn₁_ne hn₂_ne hn₃_ne hn1_cop
      (by dsimp only [n₁, n₂]; ring) (by dsimp only [n₁, n₃]; ring) hprod_nat_sq
  have hc2_dvd : c₂ ∣ (α₂ - α₁).natAbs * (α₃ - α₂).natAbs := by
    have h := sqfreeCore_dvd_mul_diffs hn₂_ne hn₁_ne hn₃_ne hn2_cop
      (δ₁₂ := α₁ - α₂) (δ₁₃ := α₃ - α₂)
      (by dsimp only [n₁, n₂]; ring) (by dsimp only [n₂, n₃]; ring)
      (by rwa [Nat.mul_comm n₂.natAbs n₁.natAbs])
    rwa [show (α₁ - α₂).natAbs = (α₂ - α₁).natAbs by rw [← Int.natAbs_neg, neg_sub]] at h
  have hc3_dvd : c₃ ∣ (α₃ - α₁).natAbs * (α₃ - α₂).natAbs := by
    have h := sqfreeCore_dvd_mul_diffs hn₃_ne hn₁_ne hn₂_ne hn3_cop
      (δ₁₂ := α₁ - α₃) (δ₁₃ := α₂ - α₃)
      (by dsimp only [n₁, n₃]; ring) (by dsimp only [n₂, n₃]; ring)
      (by rwa [show n₃.natAbs * n₁.natAbs * n₂.natAbs = n₁.natAbs * n₂.natAbs * n₃.natAbs by ring])
    have habs13 : (α₁ - α₃).natAbs = (α₃ - α₁).natAbs := by rw [← Int.natAbs_neg, neg_sub]
    have habs23 : (α₂ - α₃).natAbs = (α₃ - α₂).natAbs := by rw [← Int.natAbs_neg, neg_sub]
    rwa [habs13, habs23] at h
  have hc_prod_sq : IsSquare (c₁ * c₂ * c₃) :=
    isSquare_sqfreeCore_triple hn₁_ne hn₂_ne hn₃_ne hprod_nat_sq
  have hd2_pos : (0 : ℤ) < (d : ℤ) ^ 2 := pow_pos (Int.natCast_pos.mpr hd_pos) 2
  have hn21 : n₂ < n₁ := by
    have : 0 < (α₂ - α₁) * (d : ℤ) ^ 2 := mul_pos (sub_pos.mpr h12) hd2_pos
    dsimp only [n₁, n₂]; linarith
  have hn32 : n₃ < n₂ := by
    have : 0 < (α₃ - α₂) * (d : ℤ) ^ 2 := mul_pos (sub_pos.mpr h23) hd2_pos
    dsimp only [n₂, n₃]; linarith
  obtain ⟨hu₁_pos, hsign₁⟩ := int_eq_sign_sqfreeCore_mul_sq hn₁_ne
  obtain ⟨hu₂_pos, hsign₂⟩ := int_eq_sign_sqfreeCore_mul_sq hn₂_ne
  obtain ⟨hu₃_pos, hsign₃⟩ := int_eq_sign_sqfreeCore_mul_sq hn₃_ne
  rcases hsign₁ with ⟨hn₁_pos, hn₁_eq⟩ | ⟨hn₁_neg, _⟩
  · rcases hsign₃ with ⟨hn₃_pos, hn₃_eq⟩ | ⟨hn₃_neg, hn₃_eq⟩
    · have hn₂_pos : 0 < n₂ := hn₃_pos.trans hn32
      rcases hsign₂ with ⟨_, hn₂_eq⟩ | ⟨hn₂_neg, _⟩
      · exact ⟨c₁, c₂, c₃, c₁, c₂, c₃, _, _, _, a, d, hd_pos, had_cop, hx_eq,
          hc1_dvd, hc2_dvd, hc3_dvd, squarefree_sqfreeCore _, squarefree_sqfreeCore _,
          squarefree_sqfreeCore _, hc_prod_sq, Or.inl ⟨rfl, rfl, rfl⟩,
          hu₁_pos.ne', hu₂_pos.ne', hu₃_pos.ne', hn₁_eq, hn₂_eq, hn₃_eq⟩
      · linarith
    · rcases hsign₂ with ⟨hn₂_pos, _⟩ | ⟨_, hn₂_eq⟩
      · exfalso
        have h12_pos : 0 < n₁ * n₂ := mul_pos hn₁_pos hn₂_pos
        have : n₁ * n₂ * n₃ < 0 := mul_neg_of_pos_of_neg h12_pos hn₃_neg
        linarith
      · exact ⟨c₁, c₂, c₃, c₁, -c₂, -c₃, _, _, _, a, d, hd_pos, had_cop, hx_eq,
          hc1_dvd, hc2_dvd, hc3_dvd, squarefree_sqfreeCore _, squarefree_sqfreeCore _,
          squarefree_sqfreeCore _, hc_prod_sq, Or.inr ⟨rfl, rfl, rfl⟩,
          hu₁_pos.ne', hu₂_pos.ne', hu₃_pos.ne', hn₁_eq, hn₂_eq, hn₃_eq⟩
  · exfalso
    have hn₂_neg : n₂ < 0 := hn21.trans hn₁_neg
    have hn₃_neg : n₃ < 0 := hn32.trans hn₂_neg
    have h12_pos : 0 < n₁ * n₂ := mul_pos_of_neg_of_neg hn₁_neg hn₂_neg
    have : n₁ * n₂ * n₃ < 0 := mul_neg_of_pos_of_neg h12_pos hn₃_neg
    linarith

private lemma emod3_sq_eq (u : ℤ) : u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1 := by
  have h0 : 0 ≤ u % 3 := Int.emod_nonneg u (by decide)
  have hlt : u % 3 < 3 := Int.emod_lt_of_pos u (by decide)
  have hmul : u ^ 2 % 3 = (u % 3) * (u % 3) % 3 := by rw [sq, Int.mul_emod]
  interval_cases (u % 3) <;> omega

private lemma emod8_sq_eq (u : ℤ) :
    u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have h0 : 0 ≤ u % 8 := Int.emod_nonneg u (by decide)
  have hlt : u % 8 < 8 := Int.emod_lt_of_pos u (by decide)
  have hmul : u ^ 2 % 8 = (u % 8) * (u % 8) % 8 := by rw [sq, Int.mul_emod]
  interval_cases (u % 8) <;> omega

private lemma emod_linear_sub_eq {s₁ s₂ δ u v w m : ℤ} :
    (s₁ * (u % m) - s₂ * (v % m) - δ * (w % m)) % m = (s₁ * u - s₂ * v - δ * w) % m := by
  have h1 : (s₁ * (u % m) - s₂ * (v % m)) % m = (s₁ * u - s₂ * v) % m := by
    rw [Int.sub_emod, Int.mul_emod s₁, Int.emod_emod, ← Int.mul_emod,
      Int.mul_emod s₂, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]
  rw [Int.sub_emod, h1, Int.mul_emod δ, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]

private lemma emod_linear_add_eq {A B C u v w m : ℤ} :
    (A * (u % m) + B * (v % m) - C * (w % m)) % m = (A * u + B * v - C * w) % m := by
  have h1 : (A * (u % m) + B * (v % m)) % m = (A * u + B * v) % m := by
    rw [Int.add_emod, Int.mul_emod A, Int.emod_emod, ← Int.mul_emod,
      Int.mul_emod B, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
  rw [Int.sub_emod, h1, Int.mul_emod C, Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]

private lemma dvd_two_of_sq_emod8_even {z : ℤ} (hz : (z ^ 2 % 8) % 2 = 0) : (2 : ℤ) ∣ z := by
  by_contra hndvd
  have h0 : 0 ≤ z % 8 := Int.emod_nonneg z (by decide)
  have hlt : z % 8 < 8 := Int.emod_lt_of_pos z (by decide)
  have hodd : z % 2 = 1 := by omega
  have hmul : z ^ 2 % 8 = (z % 8) * (z % 8) % 8 := by rw [sq, Int.mul_emod]
  have hrem2 : (z % 8) % 2 = 1 := by omega
  rcases (show z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 by omega) with h | h | h | h <;>
    (rw [h] at hmul; rw [hmul] at hz; norm_num at hz)

private lemma not_coprime_system_mod3 {s₁ s₂ s₃ δ₁₂ δ₂₃ a u₁ u₂ u₃ : ℤ} {d : ℕ}
    (hcop : Int.gcd a d = 1) (ha : a = s₂ * u₂ ^ 2)
    (heq₁ : s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 = δ₁₂ * (d : ℤ) ^ 2)
    (heq₂ : s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 = δ₂₃ * (d : ℤ) ^ 2)
    (hcheck : ∀ x₁ ∈ ([0, 1] : List ℤ), ∀ x₂ ∈ ([0, 1] : List ℤ),
      ∀ x₃ ∈ ([0, 1] : List ℤ), ∀ z ∈ ([0, 1] : List ℤ),
      ¬((s₂ * x₂) % 3 = 0 ∧ z = 0) →
      ¬((s₁ * x₁ - s₂ * x₂ - δ₁₂ * z) % 3 = 0 ∧
        (s₂ * x₂ - s₃ * x₃ - δ₂₃ * z) % 3 = 0)) : False := by
  let x₁ := u₁ ^ 2 % 3
  let x₂ := u₂ ^ 2 % 3
  let x₃ := u₃ ^ 2 % 3
  let z := (d : ℤ) ^ 2 % 3
  have hx₁ : x₁ ∈ ([0, 1] : List ℤ) := by
    rcases emod3_sq_eq u₁ with h | h <;> simp [x₁, h]
  have hx₂ : x₂ ∈ ([0, 1] : List ℤ) := by
    rcases emod3_sq_eq u₂ with h | h <;> simp [x₂, h]
  have hx₃ : x₃ ∈ ([0, 1] : List ℤ) := by
    rcases emod3_sq_eq u₃ with h | h <;> simp [x₃, h]
  have hz : z ∈ ([0, 1] : List ℤ) := by
    rcases emod3_sq_eq (d : ℤ) with h | h <;> simp [z, h]
  have hnot_both : ¬((s₂ * x₂) % 3 = 0 ∧ z = 0) := by
    rintro ⟨h1, h2⟩
    have ha3 : (3 : ℤ) ∣ a := by
      rw [ha]
      exact Int.dvd_of_emod_eq_zero (by
        dsimp only [x₂] at h1
        rwa [Int.mul_emod, Int.emod_emod, ← Int.mul_emod] at h1)
    have hd3_sq : (3 : ℤ) ∣ (d : ℤ) ^ 2 := Int.dvd_of_emod_eq_zero h2
    have hd3 : 3 ∣ d := Nat.prime_three.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hd3_sq)
    have hgcd : 3 ∣ Int.gcd a d := Nat.dvd_gcd (Int.natCast_dvd.mp ha3) hd3
    rw [hcop] at hgcd
    exact Nat.prime_three.not_dvd_one hgcd
  have hm1 : (s₁ * x₁ - s₂ * x₂ - δ₁₂ * z) % 3 = 0 := by
    dsimp only [x₁, x₂, z]
    rw [emod_linear_sub_eq, show s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 - δ₁₂ * (d : ℤ) ^ 2 = 0 by linarith]
    rfl
  have hm2 : (s₂ * x₂ - s₃ * x₃ - δ₂₃ * z) % 3 = 0 := by
    dsimp only [x₂, x₃, z]
    rw [emod_linear_sub_eq, show s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 - δ₂₃ * (d : ℤ) ^ 2 = 0 by linarith]
    rfl
  exact hcheck x₁ hx₁ x₂ hx₂ x₃ hx₃ z hz hnot_both ⟨hm1, hm2⟩

private lemma not_coprime_system_mod8 {s₁ s₂ s₃ δ₁₂ δ₂₃ a u₁ u₂ u₃ : ℤ} {d : ℕ}
    (hcop : Int.gcd a d = 1) (ha : a = s₂ * u₂ ^ 2)
    (heq₁ : s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 = δ₁₂ * (d : ℤ) ^ 2)
    (heq₂ : s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 = δ₂₃ * (d : ℤ) ^ 2)
    (hcheck : ∀ x₁ ∈ ([0, 1, 4] : List ℤ), ∀ x₂ ∈ ([0, 1, 4] : List ℤ),
      ∀ x₃ ∈ ([0, 1, 4] : List ℤ), ∀ z ∈ ([0, 1, 4] : List ℤ),
      ¬((s₂ * x₂) % 2 = 0 ∧ z % 2 = 0) →
      ¬((s₁ * x₁ - s₂ * x₂ - δ₁₂ * z) % 8 = 0 ∧
        (s₂ * x₂ - s₃ * x₃ - δ₂₃ * z) % 8 = 0)) : False := by
  let x₁ := u₁ ^ 2 % 8
  let x₂ := u₂ ^ 2 % 8
  let x₃ := u₃ ^ 2 % 8
  let z := (d : ℤ) ^ 2 % 8
  have hx₁ : x₁ ∈ ([0, 1, 4] : List ℤ) := by
    rcases emod8_sq_eq u₁ with h | h | h <;> simp [x₁, h]
  have hx₂ : x₂ ∈ ([0, 1, 4] : List ℤ) := by
    rcases emod8_sq_eq u₂ with h | h | h <;> simp [x₂, h]
  have hx₃ : x₃ ∈ ([0, 1, 4] : List ℤ) := by
    rcases emod8_sq_eq u₃ with h | h | h <;> simp [x₃, h]
  have hz : z ∈ ([0, 1, 4] : List ℤ) := by
    rcases emod8_sq_eq (d : ℤ) with h | h | h <;> simp [z, h]
  have hnot_both : ¬((s₂ * x₂) % 2 = 0 ∧ z % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have hd2_int : (2 : ℤ) ∣ (d : ℤ) := dvd_two_of_sq_emod8_even h2
    have hd2 : 2 ∣ d := Int.natCast_dvd_natCast.mp hd2_int
    have ha2 : (2 : ℤ) ∣ a := by
      rw [ha]
      by_cases hs₂ : (2 : ℤ) ∣ s₂
      · exact dvd_mul_of_dvd_left hs₂ _
      · have hs₂_odd : s₂ % 2 = 1 := by omega
        have hx₂_even : x₂ % 2 = 0 := by
          rw [Int.mul_emod, hs₂_odd, one_mul, Int.emod_emod] at h1
          exact h1
        exact dvd_mul_of_dvd_right (dvd_pow (dvd_two_of_sq_emod8_even hx₂_even) (by decide)) _
    have hgcd : 2 ∣ Int.gcd a d := Nat.dvd_gcd (Int.natCast_dvd.mp ha2) hd2
    rw [hcop] at hgcd
    exact Nat.prime_two.not_dvd_one hgcd
  have hm1 : (s₁ * x₁ - s₂ * x₂ - δ₁₂ * z) % 8 = 0 := by
    dsimp only [x₁, x₂, z]
    rw [emod_linear_sub_eq, show s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 - δ₁₂ * (d : ℤ) ^ 2 = 0 by linarith]
    rfl
  have hm2 : (s₂ * x₂ - s₃ * x₃ - δ₂₃ * z) % 8 = 0 := by
    dsimp only [x₂, x₃, z]
    rw [emod_linear_sub_eq, show s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 - δ₂₃ * (d : ℤ) ^ 2 = 0 by linarith]
    rfl
  exact hcheck x₁ hx₁ x₂ hx₂ x₃ hx₃ z hz hnot_both ⟨hm1, hm2⟩

private lemma mod3_false {s₁ s₂ s₃ δ₁₂ δ₂₃ a u₁ u₂ u₃ : ℤ} {d : ℕ}
    (hcop : Int.gcd a d = 1) (ha : a = s₂ * u₂ ^ 2)
    (heq₁ : s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 = δ₁₂ * (d : ℤ) ^ 2)
    (heq₂ : s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 = δ₂₃ * (d : ℤ) ^ 2)
    (hcheck : ∀ x₁ ∈ ([0, 1] : List ℤ), ∀ x₂ ∈ ([0, 1] : List ℤ),
      ∀ x₃ ∈ ([0, 1] : List ℤ), ∀ z ∈ ([0, 1] : List ℤ),
      ¬((s₂ * x₂) % 3 = 0 ∧ z = 0) →
      ¬((s₁ * x₁ - s₂ * x₂ - δ₁₂ * z) % 3 = 0 ∧
        (s₂ * x₂ - s₃ * x₃ - δ₂₃ * z) % 3 = 0))
    {P : Prop} : P :=
  False.elim (not_coprime_system_mod3 hcop ha heq₁ heq₂ hcheck)

private lemma mod8_false {s₁ s₂ s₃ δ₁₂ δ₂₃ a u₁ u₂ u₃ : ℤ} {d : ℕ}
    (hcop : Int.gcd a d = 1) (ha : a = s₂ * u₂ ^ 2)
    (heq₁ : s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 = δ₁₂ * (d : ℤ) ^ 2)
    (heq₂ : s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 = δ₂₃ * (d : ℤ) ^ 2)
    (hcheck : ∀ x₁ ∈ ([0, 1, 4] : List ℤ), ∀ x₂ ∈ ([0, 1, 4] : List ℤ),
      ∀ x₃ ∈ ([0, 1, 4] : List ℤ), ∀ z ∈ ([0, 1, 4] : List ℤ),
      ¬((s₂ * x₂) % 2 = 0 ∧ z % 2 = 0) →
      ¬((s₁ * x₁ - s₂ * x₂ - δ₁₂ * z) % 8 = 0 ∧
        (s₂ * x₂ - s₃ * x₃ - δ₂₃ * z) % 8 = 0))
    {P : Prop} : P :=
  False.elim (not_coprime_system_mod8 hcop ha heq₁ heq₂ hcheck)

private lemma not_conic_mod8 {A B C : ℤ}
    (hcheck : ∀ x ∈ ([0, 1, 4] : List ℤ), ∀ y ∈ ([0, 1, 4] : List ℤ),
      ∀ z ∈ ([0, 1, 4] : List ℤ),
      ¬(x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) →
      (A * x + B * y - C * z) % 8 ≠ 0)
    {u v w : ℤ} (hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (heq : A * u ^ 2 + B * v ^ 2 = C * w ^ 2) : False := by
  suffices ∀ n : ℕ, ∀ u v w : ℤ, u.natAbs + v.natAbs + w.natAbs = n →
      (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) → A * u ^ 2 + B * v ^ 2 = C * w ^ 2 → False from
    this (u.natAbs + v.natAbs + w.natAbs) u v w rfl hne heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v w hn hne heq
    have hpos : 0 < n := by
      rcases hne with h | h | h
      · have := Int.natAbs_pos.mpr h; omega
      · have := Int.natAbs_pos.mpr h; omega
      · have := Int.natAbs_pos.mpr h; omega
    by_cases heven : (2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v ∧ (2 : ℤ) ∣ w
    · obtain ⟨⟨u', rfl⟩, ⟨v', rfl⟩, ⟨w', rfl⟩⟩ := heven
      have hne' : u' ≠ 0 ∨ v' ≠ 0 ∨ w' ≠ 0 := by
        rcases hne with h | h | h
        · exact Or.inl (fun h0 ↦ h (by rw [h0, mul_zero]))
        · exact Or.inr (Or.inl (fun h0 ↦ h (by rw [h0, mul_zero])))
        · exact Or.inr (Or.inr (fun h0 ↦ h (by rw [h0, mul_zero])))
      have heq' : A * u' ^ 2 + B * v' ^ 2 = C * w' ^ 2 := by linarith
      have hlt : u'.natAbs + v'.natAbs + w'.natAbs < n := by
        have h1 : (2 * u').natAbs = 2 * u'.natAbs := by simp [Int.natAbs_mul]
        have h2 : (2 * v').natAbs = 2 * v'.natAbs := by simp [Int.natAbs_mul]
        have h3 : (2 * w').natAbs = 2 * w'.natAbs := by simp [Int.natAbs_mul]
        omega
      exact ih _ hlt u' v' w' rfl hne' heq'
    · let x := u ^ 2 % 8
      let y := v ^ 2 % 8
      let z := w ^ 2 % 8
      have hx : x ∈ ([0, 1, 4] : List ℤ) := by
        rcases emod8_sq_eq u with h | h | h <;> simp [x, h]
      have hy : y ∈ ([0, 1, 4] : List ℤ) := by
        rcases emod8_sq_eq v with h | h | h <;> simp [y, h]
      have hz : z ∈ ([0, 1, 4] : List ℤ) := by
        rcases emod8_sq_eq w with h | h | h <;> simp [z, h]
      have hnot_even : ¬(x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) := fun ⟨hx2, hy2, hz2⟩ ↦
        heven ⟨dvd_two_of_sq_emod8_even hx2, dvd_two_of_sq_emod8_even hy2,
          dvd_two_of_sq_emod8_even hz2⟩
      have hm : (A * x + B * y - C * z) % 8 = 0 := by
        dsimp only [x, y, z]
        rw [emod_linear_add_eq, show A * u ^ 2 + B * v ^ 2 - C * w ^ 2 = 0 by linarith]
        rfl
      exact hcheck x hx y hy z hz hnot_even hm

private lemma dvd_of_squarefree_of_dvd_pow {c M R k : ℕ} (hc : Squarefree c)
    (hdvd : c ∣ M) (hM : M ∣ R ^ k) : c ∣ R :=
  dvd_of_squarefree_of_forall_prime_dvd hc fun _ hp hpc ↦
    hp.dvd_of_dvd_pow (hpc.trans (hdvd.trans hM))

private lemma mem_sqfree_list_of_dvd {N : ℕ} (hN : 0 < N) {c : ℕ} (hd : c ∣ N)
    (hs : Squarefree c) :
    c ∈ (List.range (N + 1)).filter
      (fun k ↦ decide (0 < k ∧ N % k = 0) &&
        ([2, 3, 5, 7] : List ℕ).all (fun p ↦ decide (k % (p * p) ≠ 0))) := by
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN hd),
    ⟨Nat.pos_of_ne_zero hs.ne_zero, Nat.mod_eq_zero_of_dvd hd⟩, fun p hp ↦ ?_⟩
  rw [decide_eq_true_eq]
  intro hmod
  have hp_not_unit : ¬IsUnit p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  exact hp_not_unit (hs p (Nat.dvd_of_mod_eq_zero hmod))

private lemma factorization_sqfree_eq_ite {c p : ℕ} (hs : Squarefree c) (hp : p.Prime) :
    c.factorization p = if c % p = 0 then 1 else 0 := by
  by_cases hdiv : p ∣ c
  · simp only [Nat.mod_eq_zero_of_dvd hdiv, ↓reduceIte]
    have hle := hs.natFactorization_le_one p
    have hpos : 0 < c.factorization p := hp.factorization_pos_of_dvd hs.ne_zero hdiv
    omega
  · simp only [show c % p ≠ 0 from fun h ↦ hdiv (Nat.dvd_of_mod_eq_zero h), ↓reduceIte]
    exact Nat.factorization_eq_zero_of_not_dvd hdiv

private lemma mem_product_square_candidates (N₁ N₂ N₃ : ℕ) (L : List (ℕ × ℕ × ℕ))
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃)
    (hL₁ : ∀ c₁ ∈ (List.range (N₁ + 1)).filter
        (fun k ↦ decide (0 < k ∧ N₁ % k = 0) &&
          ([2, 3, 5, 7] : List ℕ).all (fun p ↦ decide (k % (p * p) ≠ 0))),
      ∀ c₂ ∈ (List.range (N₂ + 1)).filter
        (fun k ↦ decide (0 < k ∧ N₂ % k = 0) &&
          ([2, 3, 5, 7] : List ℕ).all (fun p ↦ decide (k % (p * p) ≠ 0))),
      ∀ c₃ ∈ (List.range (N₃ + 1)).filter
        (fun k ↦ decide (0 < k ∧ N₃ % k = 0) &&
          ([2, 3, 5, 7] : List ℕ).all (fun p ↦ decide (k % (p * p) ≠ 0))),
      (∀ p ∈ [2, 3, 5, 7],
        ((if c₁ % p = 0 then 1 else 0) + (if c₂ % p = 0 then 1 else 0) +
          (if c₃ % p = 0 then 1 else 0)) % 2 = 0) →
      (c₁, c₂, c₃) ∈ L)
    {c₁ c₂ c₃ : ℕ}
    (hd₁ : c₁ ∣ N₁) (hd₂ : c₂ ∣ N₂) (hd₃ : c₃ ∣ N₃)
    (hs₁ : Squarefree c₁) (hs₂ : Squarefree c₂) (hs₃ : Squarefree c₃)
    (hsq : IsSquare (c₁ * c₂ * c₃)) :
    (c₁, c₂, c₃) ∈ L := by
  have hm₁ := mem_sqfree_list_of_dvd hN₁ hd₁ hs₁
  have hm₂ := mem_sqfree_list_of_dvd hN₂ hd₂ hs₂
  have hm₃ := mem_sqfree_list_of_dvd hN₃ hd₃ hs₃
  obtain ⟨r, hr⟩ := hsq
  have hr_ne : r ≠ 0 := fun hr0 ↦ by
    subst hr0; simp [hs₁.ne_zero, hs₂.ne_zero, hs₃.ne_zero] at hr
  refine hL₁ c₁ hm₁ c₂ hm₂ c₃ hm₃ fun p hp ↦ ?_
  have hp_prime : Nat.Prime p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hr.symm
  rw [Nat.factorization_mul (mul_ne_zero hs₁.ne_zero hs₂.ne_zero) hs₃.ne_zero,
    Nat.factorization_mul hs₁.ne_zero hs₂.ne_zero,
    Nat.factorization_mul hr_ne hr_ne] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply] at hfac
  rw [← factorization_sqfree_eq_ite hs₁ hp_prime, ← factorization_sqfree_eq_ite hs₂ hp_prime,
    ← factorization_sqfree_eq_ite hs₃ hp_prime, ← hfac]
  omega

private lemma isSquare_rat_of_int_num_sq_den {n s u : ℤ} {d : ℕ} {α : ℤ}
    (hd : 0 < d) (heq : n - α * (d : ℤ) ^ 2 = s * u ^ 2) :
    ((n : ℚ) / (d : ℚ) ^ 2 - (α : ℚ)) = (s : ℚ) * ((u : ℚ) / (d : ℚ)) ^ 2 := by
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have heqQ : (n : ℚ) - (α : ℚ) * (d : ℚ) ^ 2 = (s : ℚ) * (u : ℚ) ^ 2 := by
    exact_mod_cast heq
  field_simp
  linear_combination heqQ

private lemma exists_two_nsmul_eq_some_of_ones {α₁ α₂ α₃ : ℤ}
    (h12 : α₁ < α₂) (h23 : α₂ < α₃) {x y : ℚ}
    (hns : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x y)
    {a u₁ u₂ u₃ : ℤ} {d : ℕ} (hd : 0 < d) (hx : x = (a : ℚ) / (d : ℚ) ^ 2)
    (heq₁ : a - α₁ * (d : ℤ) ^ 2 = 1 * u₁ ^ 2)
    (heq₂ : a - α₂ * (d : ℤ) ^ 2 = 1 * u₂ ^ 2)
    (heq₃ : a - α₃ * (d : ℤ) ^ 2 = 1 * u₃ ^ 2) :
    ∃ Q : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Point,
      Point.some x y hns = 0 + 2 • Q := by
  have h12Q : (α₁ : ℚ) ≠ (α₂ : ℚ) := by exact_mod_cast h12.ne
  have h13Q : (α₁ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast (h12.trans h23).ne
  have h23Q : (α₂ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast h23.ne
  obtain ⟨Q, hQ⟩ := (exists_two_nsmul_eq_some_splitCubicCurve_iff
    (by norm_num : (2 : ℚ) ≠ 0) h12Q h13Q h23Q hns).mpr
    ⟨⟨(u₁ : ℚ) / (d : ℚ), by
        rw [hx, isSquare_rat_of_int_num_sq_den hd heq₁]; ring⟩,
     ⟨(u₂ : ℚ) / (d : ℚ), by
        rw [hx, isSquare_rat_of_int_num_sq_den hd heq₂]; ring⟩,
     ⟨(u₃ : ℚ) / (d : ℚ), by
        rw [hx, isSquare_rat_of_int_num_sq_den hd heq₃]; ring⟩⟩
  exact ⟨Q, by rw [zero_add, hQ]⟩

private lemma addX_root_sub_self_and_other {α β γ x y : ℚ}
    (heq : y ^ 2 = (x - α) * (x - β) * (x - γ)) (hx_ne : x ≠ α)
    {sα sβ sγ uα uβ uγ : ℚ} (hsα : sα ≠ 0) (huα : uα ≠ 0)
    (hxα : x - α = sα * uα ^ 2) (hxβ : x - β = sβ * uβ ^ 2) (hxγ : x - γ = sγ * uγ ^ 2)
    (hsq_self : IsSquare ((α - β) * (α - γ) * sα))
    (hsq_β : IsSquare ((α - β) * sγ * sα))
    (hsq_γ : IsSquare ((α - γ) * sβ * sα)) :
    let x' := (y / (x - α)) ^ 2 + (α + β + γ) - x - α
    IsSquare (x' - α) ∧ IsSquare (x' - β) ∧ IsSquare (x' - γ) := by
  dsimp only
  have hxa : x - α ≠ 0 := sub_ne_zero.mpr hx_ne
  have hx'_expr : (y / (x - α)) ^ 2 + (α + β + γ) - x - α =
      (α * x + β * γ - α * β - α * γ) / (x - α) := by
    apply eq_div_of_mul_eq hxa
    have hmul : (y / (x - α)) ^ 2 * (x - α) = (x - β) * (x - γ) := by
      rw [div_pow, heq]; field_simp [hxa]
    linear_combination hmul
  rw [hx'_expr]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hsq_self
    refine ⟨w / (sα * uα), ?_⟩
    have hsub : (α * x + β * γ - α * β - α * γ) / (x - α) - α =
        (α - β) * (α - γ) / (x - α) := by field_simp [hxa]; ring
    rw [hsub, hxα]; field_simp [hsα, huα]; linear_combination hw
  · obtain ⟨w, hw⟩ := hsq_β
    refine ⟨w * uγ / (sα * uα), ?_⟩
    have hsub : (α * x + β * γ - α * β - α * γ) / (x - α) - β =
        (α - β) * (x - γ) / (x - α) := by field_simp [hxa]; ring
    rw [hsub, hxα, hxγ]; field_simp [hsα, huα]; linear_combination hw * uγ ^ 2
  · obtain ⟨w, hw⟩ := hsq_γ
    refine ⟨w * uβ / (sα * uα), ?_⟩
    have hsub : (α * x + β * γ - α * β - α * γ) / (x - α) - γ =
        (α - γ) * (x - β) / (x - α) := by field_simp [hxa]; ring
    rw [hsub, hxα, hxβ]; field_simp [hsα, huα]; linear_combination hw * uβ ^ 2

private lemma exists_two_nsmul_add_twoTorsion_of_sq {α₁ α₂ α₃ : ℤ}
    (h12Q : (α₁ : ℚ) ≠ (α₂ : ℚ)) (h13Q : (α₁ : ℚ) ≠ (α₃ : ℚ)) (h23Q : (α₂ : ℚ) ≠ (α₃ : ℚ))
    {x y x' y' : ℚ}
    (hns : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x y)
    (hns' : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x' y')
    {T : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Point}
    (h2T : 2 • T = 0) (hsum : Point.some x y hns + T = Point.some x' y' hns')
    (h1' : IsSquare (x' - (α₁ : ℚ))) (h2' : IsSquare (x' - (α₂ : ℚ)))
    (h3' : IsSquare (x' - (α₃ : ℚ))) :
    ∃ Q : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Point,
      Point.some x y hns = T + 2 • Q := by
  obtain ⟨Q, hQ⟩ := (exists_two_nsmul_eq_some_splitCubicCurve_iff
    (by norm_num : (2 : ℚ) ≠ 0) h12Q h13Q h23Q hns').mpr ⟨h1', h2', h3'⟩
  refine ⟨Q, ?_⟩
  rw [← hsum] at hQ
  calc Point.some x y hns = Point.some x y hns + 2 • T := by rw [h2T, add_zero]
    _ = T + (Point.some x y hns + T) := by rw [two_nsmul]; abel
    _ = T + 2 • Q := by rw [← hQ]

private lemma exists_two_nsmul_add_rootPoint₁ {α₁ α₂ α₃ : ℤ}
    (h12 : α₁ < α₂) (h23 : α₂ < α₃) {x y : ℚ}
    (hns : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x y)
    (hy : y ≠ 0) {a s₁ s₂ s₃ u₁ u₂ u₃ : ℤ} {d : ℕ}
    (hd : 0 < d) (hx : x = (a : ℚ) / (d : ℚ) ^ 2) (hu₁ : u₁ ≠ 0)
    (heq₁ : a - α₁ * (d : ℤ) ^ 2 = s₁ * u₁ ^ 2)
    (heq₂ : a - α₂ * (d : ℤ) ^ 2 = s₂ * u₂ ^ 2)
    (heq₃ : a - α₃ * (d : ℤ) ^ 2 = s₃ * u₃ ^ 2)
    (hsq₁ : IsSquare (((α₁ - α₂ : ℤ) * (α₁ - α₃ : ℤ) * s₁ : ℤ) : ℚ))
    (hsq₂ : IsSquare (((α₁ - α₂ : ℤ) * s₃ * s₁ : ℤ) : ℚ))
    (hsq₃ : IsSquare (((α₁ - α₃ : ℤ) * s₂ * s₁ : ℤ) : ℚ)) :
    ∃ Q : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Point,
      Point.some x y hns =
        rootPoint₁ (α₁ := (α₁ : ℚ)) (α₂ := (α₂ : ℚ)) (α₃ := (α₃ : ℚ))
          (by exact_mod_cast h12.ne) (by exact_mod_cast (h12.trans h23).ne) + 2 • Q := by
  have h12Q : (α₁ : ℚ) ≠ (α₂ : ℚ) := by exact_mod_cast h12.ne
  have h13Q : (α₁ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast (h12.trans h23).ne
  have h23Q : (α₂ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast h23.ne
  obtain ⟨hxa₁, _, _⟩ := sub_roots_ne_zero_of_y_ne_zero hns hy
  have hx_ne : x ≠ (α₁ : ℚ) := sub_ne_zero.mp hxa₁
  let T := rootPoint₁ (α₁ := (α₁ : ℚ)) (α₂ := (α₂ : ℚ)) (α₃ := (α₃ : ℚ)) h12Q h13Q
  have hsum_ne : Point.some x y hns + T ≠ 0 := by
    dsimp only [T]; rw [rootPoint₁_def, Point.add_of_X_ne hx_ne]; exact Point.some_ne_zero _
  obtain ⟨x', y', hns', hsum_eq⟩ := Point.exists_eq_some_of_ne_zero hsum_ne
  have hx'_eq : x' = (y / (x - (α₁ : ℚ))) ^ 2 + ((α₁ : ℚ) + α₂ + α₃) - x - α₁ := by
    have hc := hsum_eq; dsimp only [T] at hc
    rw [rootPoint₁_def, Point.add_of_X_ne hx_ne] at hc
    rw [← (Point.some.inj hc).1, Affine.slope_of_X_ne hx_ne, sub_zero, Affine.addX,
      a₁_of_isCharNeTwoNF, splitCubic_a₂]; ring
  have hs₁_ne : (s₁ : ℚ) ≠ 0 := fun hs0 ↦ hxa₁ (by
    rw [hx, isSquare_rat_of_int_num_sq_den hd heq₁, hs0, zero_mul])
  obtain ⟨h1', h2', h3'⟩ := addX_root_sub_self_and_other
    ((splitCubic_equation_iff (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ) x y).mp hns.1)
    hx_ne hs₁_ne (div_ne_zero (Int.cast_ne_zero.mpr hu₁) (Nat.cast_ne_zero.mpr hd.ne'))
    (hx ▸ isSquare_rat_of_int_num_sq_den hd heq₁) (hx ▸ isSquare_rat_of_int_num_sq_den hd heq₂)
    (hx ▸ isSquare_rat_of_int_num_sq_den hd heq₃) (by push_cast at hsq₁; exact hsq₁)
    (by push_cast at hsq₂; exact hsq₂) (by push_cast at hsq₃; exact hsq₃)
  rw [← hx'_eq] at h1' h2' h3'
  exact exists_two_nsmul_add_twoTorsion_of_sq h12Q h13Q h23Q hns hns'
    (two_nsmul_rootPoint₁ h12Q h13Q) hsum_eq h1' h2' h3'

private lemma exists_two_nsmul_add_rootPoint₂ {α₁ α₂ α₃ : ℤ} (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    {x y : ℚ} (hns : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x y)
    (hy : y ≠ 0) {a s₁ s₂ s₃ u₁ u₂ u₃ : ℤ} {d : ℕ} (hd : 0 < d) (hx : x = (a : ℚ) / (d : ℚ) ^ 2)
    (hu₂ : u₂ ≠ 0) (heq₁ : a - α₁ * (d : ℤ) ^ 2 = s₁ * u₁ ^ 2)
    (heq₂ : a - α₂ * (d : ℤ) ^ 2 = s₂ * u₂ ^ 2) (heq₃ : a - α₃ * (d : ℤ) ^ 2 = s₃ * u₃ ^ 2)
    (hsq₁ : IsSquare (((α₂ - α₁ : ℤ) * s₃ * s₂ : ℤ) : ℚ))
    (hsq₂ : IsSquare (((α₂ - α₁ : ℤ) * (α₂ - α₃ : ℤ) * s₂ : ℤ) : ℚ))
    (hsq₃ : IsSquare (((α₂ - α₃ : ℤ) * s₁ * s₂ : ℤ) : ℚ)) :
    ∃ Q : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Point,
      Point.some x y hns = rootPoint₂ (α₁ := (α₁ : ℚ)) (α₂ := (α₂ : ℚ)) (α₃ := (α₃ : ℚ))
        (by exact_mod_cast h12.ne) (by exact_mod_cast h23.ne) + 2 • Q := by
  have h12Q : (α₁ : ℚ) ≠ (α₂ : ℚ) := by exact_mod_cast h12.ne
  have h13Q : (α₁ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast (h12.trans h23).ne
  have h23Q : (α₂ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast h23.ne
  obtain ⟨_, hxa₂, _⟩ := sub_roots_ne_zero_of_y_ne_zero hns hy
  have hx_ne : x ≠ (α₂ : ℚ) := sub_ne_zero.mp hxa₂
  let T := rootPoint₂ (α₁ := (α₁ : ℚ)) (α₂ := (α₂ : ℚ)) (α₃ := (α₃ : ℚ)) h12Q h23Q
  have hsum_ne : Point.some x y hns + T ≠ 0 := by
    dsimp only [T]; rw [rootPoint₂_def, Point.add_of_X_ne hx_ne]; exact Point.some_ne_zero _
  obtain ⟨x', y', hns', hsum_eq⟩ := Point.exists_eq_some_of_ne_zero hsum_ne
  have hx'_eq : x' = (y / (x - (α₂ : ℚ))) ^ 2 + ((α₂ : ℚ) + α₁ + α₃) - x - α₂ := by
    have hc := hsum_eq; dsimp only [T] at hc
    rw [rootPoint₂_def, Point.add_of_X_ne hx_ne] at hc
    rw [← (Point.some.inj hc).1, Affine.slope_of_X_ne hx_ne, sub_zero, Affine.addX,
      a₁_of_isCharNeTwoNF, splitCubic_a₂]; ring
  have hs₂_ne : (s₂ : ℚ) ≠ 0 := fun hs0 ↦ hxa₂ (by
    rw [hx, isSquare_rat_of_int_num_sq_den hd heq₂, hs0, zero_mul])
  have heq_perm : y ^ 2 = (x - (α₂ : ℚ)) * (x - (α₁ : ℚ)) * (x - (α₃ : ℚ)) := by
    linear_combination (splitCubic_equation_iff (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ) x y).mp hns.1
  obtain ⟨h2', h1', h3'⟩ := addX_root_sub_self_and_other heq_perm hx_ne hs₂_ne
    (div_ne_zero (Int.cast_ne_zero.mpr hu₂) (Nat.cast_ne_zero.mpr hd.ne'))
    (hx ▸ isSquare_rat_of_int_num_sq_den hd heq₂) (hx ▸ isSquare_rat_of_int_num_sq_den hd heq₁)
    (hx ▸ isSquare_rat_of_int_num_sq_den hd heq₃) (by push_cast at hsq₂; exact hsq₂)
    (by push_cast at hsq₁; exact hsq₁) (by push_cast at hsq₃; exact hsq₃)
  rw [← hx'_eq] at h1' h2' h3'
  exact exists_two_nsmul_add_twoTorsion_of_sq h12Q h13Q h23Q hns hns'
    (two_nsmul_rootPoint₂ h12Q h23Q) hsum_eq h1' h2' h3'

private lemma exists_two_nsmul_add_rootPoint₃ {α₁ α₂ α₃ : ℤ} (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    {x y : ℚ} (hns : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x y)
    (hy : y ≠ 0) {a s₁ s₂ s₃ u₁ u₂ u₃ : ℤ} {d : ℕ} (hd : 0 < d) (hx : x = (a : ℚ) / (d : ℚ) ^ 2)
    (hu₃ : u₃ ≠ 0) (heq₁ : a - α₁ * (d : ℤ) ^ 2 = s₁ * u₁ ^ 2)
    (heq₂ : a - α₂ * (d : ℤ) ^ 2 = s₂ * u₂ ^ 2) (heq₃ : a - α₃ * (d : ℤ) ^ 2 = s₃ * u₃ ^ 2)
    (hsq₁ : IsSquare (((α₃ - α₁ : ℤ) * s₂ * s₃ : ℤ) : ℚ))
    (hsq₂ : IsSquare (((α₃ - α₂ : ℤ) * s₁ * s₃ : ℤ) : ℚ))
    (hsq₃ : IsSquare (((α₃ - α₁ : ℤ) * (α₃ - α₂ : ℤ) * s₃ : ℤ) : ℚ)) :
    ∃ Q : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Point,
      Point.some x y hns = rootPoint₃ (α₁ := (α₁ : ℚ)) (α₂ := (α₂ : ℚ)) (α₃ := (α₃ : ℚ))
        (by exact_mod_cast (h12.trans h23).ne) (by exact_mod_cast h23.ne) + 2 • Q := by
  have h12Q : (α₁ : ℚ) ≠ (α₂ : ℚ) := by exact_mod_cast h12.ne
  have h13Q : (α₁ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast (h12.trans h23).ne
  have h23Q : (α₂ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast h23.ne
  obtain ⟨_, _, hxa₃⟩ := sub_roots_ne_zero_of_y_ne_zero hns hy
  have hx_ne : x ≠ (α₃ : ℚ) := sub_ne_zero.mp hxa₃
  let T := rootPoint₃ (α₁ := (α₁ : ℚ)) (α₂ := (α₂ : ℚ)) (α₃ := (α₃ : ℚ)) h13Q h23Q
  have hsum_ne : Point.some x y hns + T ≠ 0 := by
    dsimp only [T]; rw [rootPoint₃_def, Point.add_of_X_ne hx_ne]; exact Point.some_ne_zero _
  obtain ⟨x', y', hns', hsum_eq⟩ := Point.exists_eq_some_of_ne_zero hsum_ne
  have hx'_eq : x' = (y / (x - (α₃ : ℚ))) ^ 2 + ((α₃ : ℚ) + α₁ + α₂) - x - α₃ := by
    have hc := hsum_eq; dsimp only [T] at hc
    rw [rootPoint₃_def, Point.add_of_X_ne hx_ne] at hc
    rw [← (Point.some.inj hc).1, Affine.slope_of_X_ne hx_ne, sub_zero, Affine.addX,
      a₁_of_isCharNeTwoNF, splitCubic_a₂]; ring
  have hs₃_ne : (s₃ : ℚ) ≠ 0 := fun hs0 ↦ hxa₃ (by
    rw [hx, isSquare_rat_of_int_num_sq_den hd heq₃, hs0, zero_mul])
  have heq_perm : y ^ 2 = (x - (α₃ : ℚ)) * (x - (α₁ : ℚ)) * (x - (α₂ : ℚ)) := by
    linear_combination (splitCubic_equation_iff (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ) x y).mp hns.1
  obtain ⟨h3', h1', h2'⟩ := addX_root_sub_self_and_other heq_perm hx_ne hs₃_ne
    (div_ne_zero (Int.cast_ne_zero.mpr hu₃) (Nat.cast_ne_zero.mpr hd.ne'))
    (hx ▸ isSquare_rat_of_int_num_sq_den hd heq₃) (hx ▸ isSquare_rat_of_int_num_sq_den hd heq₁)
    (hx ▸ isSquare_rat_of_int_num_sq_den hd heq₂) (by push_cast at hsq₃; exact hsq₃)
    (by push_cast at hsq₁; exact hsq₁) (by push_cast at hsq₂; exact hsq₂)
  rw [← hx'_eq] at h1' h2' h3'
  exact exists_two_nsmul_add_twoTorsion_of_sq h12Q h13Q h23Q hns hns'
    (two_nsmul_rootPoint₃ h13Q h23Q) hsum_eq h1' h2' h3'

private lemma exists_two_nsmul_add_torsion_some {α₁ α₂ α₃ : ℤ} (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    {x y x₀ y₀ : ℚ} (hns : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x y)
    (hns₀ : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x₀ y₀)
    (hy : y ≠ 0) (hy₀ : y₀ ≠ 0) {a s₁ s₂ s₃ u₁ u₂ u₃ : ℤ} {d : ℕ} (hd : 0 < d)
    (hx : x = (a : ℚ) / (d : ℚ) ^ 2) (heq₁ : a - α₁ * (d : ℤ) ^ 2 = s₁ * u₁ ^ 2)
    (heq₂ : a - α₂ * (d : ℤ) ^ 2 = s₂ * u₂ ^ 2) (heq₃ : a - α₃ * (d : ℤ) ^ 2 = s₃ * u₃ ^ 2)
    (hsq₁ : IsSquare ((s₁ : ℚ) * (x₀ - (α₁ : ℚ))))
    (hsq₂ : IsSquare ((s₂ : ℚ) * (x₀ - (α₂ : ℚ))))
    (hsq₃ : IsSquare ((s₃ : ℚ) * (x₀ - (α₃ : ℚ)))) :
    ∃ Q : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Point,
      Point.some x y hns = -Point.some x₀ y₀ hns₀ + 2 • Q := by
  have h12Q : (α₁ : ℚ) ≠ (α₂ : ℚ) := by exact_mod_cast h12.ne
  have h13Q : (α₁ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast (h12.trans h23).ne
  have h23Q : (α₂ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast h23.ne
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  obtain ⟨w₁, hw₁⟩ := hsq₁
  obtain ⟨w₂, hw₂⟩ := hsq₂
  obtain ⟨w₃, hw₃⟩ := hsq₃
  obtain ⟨Q, hQ⟩ := exists_two_nsmul_eq_add_of_isSquare_mul (by norm_num : (2 : ℚ) ≠ 0)
    h12Q h13Q h23Q hns hns₀ hy hy₀
    ⟨w₁ * (u₁ : ℚ) / d, by
      rw [hx, isSquare_rat_of_int_num_sq_den hd heq₁]; field_simp [hdQ]
      linear_combination hw₁ * (u₁ : ℚ) ^ 2⟩
    ⟨w₂ * (u₂ : ℚ) / d, by
      rw [hx, isSquare_rat_of_int_num_sq_den hd heq₂]; field_simp [hdQ]
      linear_combination hw₂ * (u₂ : ℚ) ^ 2⟩
    ⟨w₃ * (u₃ : ℚ) / d, by
      rw [hx, isSquare_rat_of_int_num_sq_den hd heq₃]; field_simp [hdQ]
      linear_combination hw₃ * (u₃ : ℚ) ^ 2⟩
  exact ⟨Q, by rw [hQ]; abel⟩

private lemma isOfFinAddOrder_zero_elem {G : Type*} [AddCommGroup G] : IsOfFinAddOrder (0 : G) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, by decide, nsmul_zero 1⟩

private lemma isOfFinAddOrder_of_two_nsmul_eq_zero {G : Type*} [AddCommGroup G] {T : G}
    (h : 2 • T = 0) : IsOfFinAddOrder T :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, h⟩

private lemma isOfFinAddOrder_of_four_nsmul_eq_zero {G : Type*} [AddCommGroup G] {T : G}
    (h : 4 • T = 0) : IsOfFinAddOrder T :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, h⟩

private lemma isOfFinAddOrder_some_of_y_eq_zero {α₁ α₂ α₃ : ℤ} {x : ℚ}
    (hns : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x 0) :
    IsOfFinAddOrder (Point.some x 0 hns) :=
  isOfFinAddOrder_of_two_nsmul_eq_zero <| by
    rw [two_nsmul]
    exact Point.add_of_Y_eq rfl (by simp [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF])

private lemma isOfFinAddOrder_four_torsion_some {α₁ α₂ α₃ : ℤ} (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    {x₀ y₀ : ℚ} (hns₀ : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x₀ y₀)
    (hx₀ : (x₀ - (α₃ : ℚ)) ^ 2 = ((α₃ : ℚ) - (α₁ : ℚ)) * ((α₃ : ℚ) - (α₂ : ℚ))) :
    IsOfFinAddOrder (-Point.some x₀ y₀ hns₀) := by
  have h12Q : (α₁ : ℚ) ≠ (α₂ : ℚ) := by exact_mod_cast h12.ne
  have h13Q : (α₁ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast (h12.trans h23).ne
  have h23Q : (α₂ : ℚ) ≠ (α₃ : ℚ) := by exact_mod_cast h23.ne
  have h2P : 2 • Point.some x₀ y₀ hns₀ =
      rootPoint₃ (α₁ := (α₁ : ℚ)) (α₂ := (α₂ : ℚ)) (α₃ := (α₃ : ℚ)) h13Q h23Q :=
    (two_nsmul_eq_rootPoint₃_iff (by norm_num : (2 : ℚ) ≠ 0) h12Q h13Q h23Q _).mpr
      ⟨x₀, y₀, hns₀, rfl, hx₀,
        (splitCubic_equation_iff (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ) x₀ y₀).mp hns₀.1⟩
  refine isOfFinAddOrder_of_four_nsmul_eq_zero ?_
  have h4 : (4 : ℕ) • (-Point.some x₀ y₀ hns₀) = -(2 • (2 • Point.some x₀ y₀ hns₀)) := by
    have h4_eq : (4 : ℕ) • (-Point.some x₀ y₀ hns₀) =
        (-Point.some x₀ y₀ hns₀) + (-Point.some x₀ y₀ hns₀) +
        ((-Point.some x₀ y₀ hns₀) + (-Point.some x₀ y₀ hns₀)) := by
      simp only [succ_nsmul, zero_nsmul, zero_add]; abel
    rw [h4_eq, two_nsmul, two_nsmul]; abel
  rw [h4, h2P, two_nsmul_rootPoint₃, neg_zero]

private lemma thetaCongruentCurve_eq_splitCubicCurve_int (r s : ℤ) (n : ℕ) :
    thetaCongruentCurve r s n = splitCubic ((-(r + s) * (n : ℤ) : ℤ) : ℚ) ((0 : ℤ) : ℚ)
      (((r - s) * (n : ℤ) : ℤ) : ℚ) := by
  rw [thetaCongruentCurve_def, splitCubic_def]; ext <;> push_cast <;> ring

private lemma moduleFinite_point_thetaCongruentCurve {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) :
    Module.Finite ℤ (thetaCongruentCurve r s n).toAffine.Point := by
  have : (thetaCongruentCurve r s n).IsElliptic := isElliptic_thetaCongruentCurve hrs hn
  exact Affine.moduleFinite_point_of_numberField (F := ℚ)
    (W := (thetaCongruentCurve r s n).toAffine)

private lemma finrank_thetaCongruentCurve_eq_zero_of_split {r s : ℤ} {n : ℕ}
    (hrs : IsRationalCosinePair r s) (hn : 0 < n) {α₁ α₂ α₃ : ℤ} (h12 : α₁ < α₂) (h23 : α₂ < α₃)
    (hcurve : thetaCongruentCurve r s n = splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ))
    (hstep : ∀ (c₁ c₂ c₃ : ℕ) (s₁ s₂ s₃ u₁ u₂ u₃ a : ℤ) (d : ℕ)
      (x y : ℚ) (hns : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Nonsingular x y),
      y ≠ 0 → 0 < d → Int.gcd a d = 1 → x = (a : ℚ) / (d : ℚ) ^ 2 →
      c₁ ∣ (α₂ - α₁).natAbs * (α₃ - α₁).natAbs →
      c₂ ∣ (α₂ - α₁).natAbs * (α₃ - α₂).natAbs →
      c₃ ∣ (α₃ - α₁).natAbs * (α₃ - α₂).natAbs →
      Squarefree c₁ → Squarefree c₂ → Squarefree c₃ → IsSquare (c₁ * c₂ * c₃) →
      ((s₁ = (c₁ : ℤ) ∧ s₂ = (c₂ : ℤ) ∧ s₃ = (c₃ : ℤ)) ∨
        (s₁ = (c₁ : ℤ) ∧ s₂ = -(c₂ : ℤ) ∧ s₃ = -(c₃ : ℤ))) →
      u₁ ≠ 0 → u₂ ≠ 0 → u₃ ≠ 0 →
      a - α₁ * (d : ℤ) ^ 2 = s₁ * u₁ ^ 2 →
      a - α₂ * (d : ℤ) ^ 2 = s₂ * u₂ ^ 2 →
      a - α₃ * (d : ℤ) ^ 2 = s₃ * u₃ ^ 2 →
      ∃ T Q : (splitCubic (α₁ : ℚ) (α₂ : ℚ) (α₃ : ℚ)).toAffine.Point,
        IsOfFinAddOrder T ∧ Point.some x y hns = T + 2 • Q) :
    Module.finrank ℤ (thetaCongruentCurve r s n).toAffine.Point = 0 := by
  have hfin : Module.Finite ℤ (thetaCongruentCurve r s n).toAffine.Point :=
    moduleFinite_point_thetaCongruentCurve hrs hn
  rw [hcurve] at hfin ⊢
  apply finrank_eq_zero_of_forall_exists_torsion_add_two_nsmul
  intro P
  rcases P with _ | ⟨x, y, hns⟩
  · exact ⟨0, 0, isOfFinAddOrder_zero_elem, by rw [← Point.zero_def, zero_add, nsmul_zero]⟩
  by_cases hy : y = 0
  · subst hy
    exact ⟨Point.some x 0 hns, 0, isOfFinAddOrder_some_of_y_eq_zero hns,
      by rw [nsmul_zero, add_zero]⟩
  obtain ⟨c₁, c₂, c₃, s₁, s₂, s₃, u₁, u₂, u₃, a, d, hd, hcop, hx,
      hd₁, hd₂, hd₃, hs₁, hs₂, hs₃, hsq, hsigns, hu₁, hu₂, hu₃, heq₁, heq₂, heq₃⟩ :=
    exists_sqfree_triple_of_nonsingular_rat h12 h23 hns hy
  exact hstep c₁ c₂ c₃ s₁ s₂ s₃ u₁ u₂ u₃ a d x y hns hy hd hcop hx hd₁ hd₂ hd₃
    hs₁ hs₂ hs₃ hsq hsigns hu₁ hu₂ hu₃ heq₁ heq₂ heq₃

end RationalSplitCubicDescent

/-! ### Section 4: Rank-zero rational `θ`-congruent elliptic curves -/

section RankZeroCurves

private lemma isRationalCosinePair_two_neg_one : IsRationalCosinePair 2 (-1) := by
  rw [isRationalCosinePair_iff]; exact ⟨by norm_num, by norm_num, ⟨1, 1, by norm_num⟩⟩

private lemma isRationalCosinePair_two_one : IsRationalCosinePair 2 1 := by
  rw [isRationalCosinePair_iff]; exact ⟨by norm_num, by norm_num, ⟨0, 1, by norm_num⟩⟩

private lemma isRationalCosinePair_eight_neg_one : IsRationalCosinePair 8 (-1) := by
  rw [isRationalCosinePair_iff]; exact ⟨by norm_num, by norm_num, ⟨0, -1, by norm_num⟩⟩

/-- `E_{1, 2π/3}(ℚ)` (`y² = x(x + 1)(x - 3)`) has Mordell–Weil rank `0`. -/
theorem finrank_thetaCongruentCurve_two_neg_one_one :
    Module.finrank ℤ (thetaCongruentCurve 2 (-1) 1).toAffine.Point = 0 := by
  refine finrank_thetaCongruentCurve_eq_zero_of_split isRationalCosinePair_two_neg_one (by decide)
    (α₁ := -1) (α₂ := 0) (α₃ := 3) (by decide) (by decide)
    (by rw [thetaCongruentCurve_eq_splitCubicCurve_int]; norm_num) ?_
  intro c₁ c₂ c₃ s₁ s₂ s₃ u₁ u₂ u₃ a d x y hns hy hd hcop hx
    hd₁ hd₂ hd₃ hs₁ hs₂ hs₃ hsq hsigns hu₁ hu₂ hu₃ heq₁ heq₂ heq₃
  have hcand : (c₁, c₂, c₃) ∈ ([(1, 1, 1), (1, 3, 3), (2, 1, 2), (2, 3, 6)] :
      List (ℕ × ℕ × ℕ)) :=
    mem_product_square_candidates 4 3 12 _ (by decide) (by decide) (by decide) (by decide)
      hd₁ hd₂ hd₃ hs₁ hs₂ hs₃ hsq
  have hsys1 : s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 = 1 * (d : ℤ) ^ 2 := by linarith
  have hsys2 : s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 = 3 * (d : ℤ) ^ 2 := by linarith
  have ha_s2 : a = s₂ * u₂ ^ 2 := by linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcand
  rcases hsigns with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_eq_some_of_ones (by decide) (by decide) hns hd hx
        heq₁ heq₂ heq₃
      exact ⟨0, Q, isOfFinAddOrder_zero_elem, hQ⟩
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₃ (by decide) (by decide) hns hy hd hx hu₃
        heq₁ heq₂ heq₃ ⟨6, by norm_num⟩ ⟨3, by norm_num⟩ ⟨6, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₃ _ _), hQ⟩
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₁ (by decide) (by decide) hns hy hd hx hu₁
        heq₁ heq₂ heq₃ ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₁ _ _), hQ⟩
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₂ (by decide) (by decide) hns hy hd hx hu₂
        heq₁ heq₂ heq₃ ⟨3, by norm_num⟩ ⟨3, by norm_num⟩ ⟨3, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₂ _ _), hQ⟩
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)

/-- `E_{3, 2π/3}(ℚ)` (`y² = x(x + 3)(x - 9)`) has Mordell–Weil rank `0`. -/
theorem finrank_thetaCongruentCurve_two_neg_one_three :
    Module.finrank ℤ (thetaCongruentCurve 2 (-1) 3).toAffine.Point = 0 := by
  refine finrank_thetaCongruentCurve_eq_zero_of_split isRationalCosinePair_two_neg_one (by decide)
    (α₁ := -3) (α₂ := 0) (α₃ := 9) (by decide) (by decide)
    (by rw [thetaCongruentCurve_eq_splitCubicCurve_int]; norm_num) ?_
  intro c₁ c₂ c₃ s₁ s₂ s₃ u₁ u₂ u₃ a d x y hns hy hd hcop hx
    hd₁ hd₂ hd₃ hs₁ hs₂ hs₃ hsq hsigns hu₁ hu₂ hu₃ heq₁ heq₂ heq₃
  have hd₁' : c₁ ∣ 6 := dvd_of_squarefree_of_dvd_pow hs₁ hd₁ (k := 2) (by decide)
  have hd₂' : c₂ ∣ 3 := dvd_of_squarefree_of_dvd_pow hs₂ hd₂ (k := 3) (by decide)
  have hd₃' : c₃ ∣ 6 := dvd_of_squarefree_of_dvd_pow hs₃ hd₃ (k := 3) (by decide)
  have hcand : (c₁, c₂, c₃) ∈ ([(1, 1, 1), (1, 3, 3), (2, 1, 2), (2, 3, 6),
      (3, 1, 3), (3, 3, 1), (6, 1, 6), (6, 3, 2)] : List (ℕ × ℕ × ℕ)) :=
    mem_product_square_candidates 6 3 6 _ (by decide) (by decide) (by decide) (by decide)
      hd₁' hd₂' hd₃' hs₁ hs₂ hs₃ hsq
  have hsys1 : s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 = 3 * (d : ℤ) ^ 2 := by linarith
  have hsys2 : s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 = 9 * (d : ℤ) ^ 2 := by linarith
  have ha_s2 : a = s₂ * u₂ ^ 2 := by linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcand
  rcases hsigns with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_eq_some_of_ones (by decide) (by decide) hns hd hx
        heq₁ heq₂ heq₃
      exact ⟨0, Q, isOfFinAddOrder_zero_elem, hQ⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₃ (by decide) (by decide) hns hy hd hx hu₃
        heq₁ heq₂ heq₃ ⟨6, by norm_num⟩ ⟨9, by norm_num⟩ ⟨18, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₃ _ _), hQ⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact False.elim (not_conic_mod8 (A := 3) (B := -1) (C := 6) (u := u₁) (v := u₃)
        (w := (d : ℤ)) (by decide) (Or.inl hu₁) (by
          have h13 : (6 : ℤ) * u₁ ^ 2 - (2 : ℤ) * u₃ ^ 2 = 12 * (d : ℤ) ^ 2 := by
            linear_combination -heq₁ + heq₃
          linarith))
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₁ (by decide) (by decide) hns hy hd hx hu₁
        heq₁ heq₂ heq₃ ⟨6, by norm_num⟩ ⟨3, by norm_num⟩ ⟨6, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₁ _ _), hQ⟩
    · exact False.elim (not_conic_mod8 (A := 1) (B := 1) (C := 6) (u := u₁) (v := u₃)
        (w := (d : ℤ)) (by decide) (Or.inl hu₁) (by
          have h13 : (2 : ℤ) * u₁ ^ 2 + (2 : ℤ) * u₃ ^ 2 = 12 * (d : ℤ) ^ 2 := by
            linear_combination -heq₁ + heq₃
          linarith))
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₂ (by decide) (by decide) hns hy hd hx hu₂
        heq₁ heq₂ heq₃ ⟨3, by norm_num⟩ ⟨9, by norm_num⟩ ⟨9, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₂ _ _), hQ⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)

/-- `E_{1, π/3}(ℚ)` (`y² = x(x + 3)(x - 1)`) has Mordell–Weil rank `0`. -/
theorem finrank_thetaCongruentCurve_two_one_one :
    Module.finrank ℤ (thetaCongruentCurve 2 1 1).toAffine.Point = 0 := by
  refine finrank_thetaCongruentCurve_eq_zero_of_split isRationalCosinePair_two_one (by decide)
    (α₁ := -3) (α₂ := 0) (α₃ := 1) (by decide) (by decide)
    (by rw [thetaCongruentCurve_eq_splitCubicCurve_int]; norm_num) ?_
  intro c₁ c₂ c₃ s₁ s₂ s₃ u₁ u₂ u₃ a d x y hns hy hd hcop hx
    hd₁ hd₂ hd₃ hs₁ hs₂ hs₃ hsq hsigns _ hu₂ _ heq₁ heq₂ heq₃
  have hns_pos : (splitCubic ((-3 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((1 : ℤ) : ℚ)).toAffine.Nonsingular
      3 6 := by
    rw [nonsingular_splitCubic_iff (by simp) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hns_neg : (splitCubic ((-3 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((1 : ℤ) : ℚ)).toAffine.Nonsingular
      (-1) 2 := by
    rw [nonsingular_splitCubic_iff (by simp) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hcand : (c₁, c₂, c₃) ∈ ([(1, 1, 1), (2, 1, 2), (3, 3, 1), (6, 3, 2)] :
      List (ℕ × ℕ × ℕ)) :=
    mem_product_square_candidates 12 3 4 _ (by decide) (by decide) (by decide) (by decide)
      hd₁ hd₂ hd₃ hs₁ hs₂ hs₃ hsq
  have hsys1 : s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 = 3 * (d : ℤ) ^ 2 := by linarith
  have hsys2 : s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 = 1 * (d : ℤ) ^ 2 := by linarith
  have ha_s2 : a = s₂ * u₂ ^ 2 := by linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcand
  rcases hsigns with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_eq_some_of_ones (by decide) (by decide) hns hd hx
        heq₁ heq₂ heq₃
      exact ⟨0, Q, isOfFinAddOrder_zero_elem, hQ⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_torsion_some (by decide) (by decide) hns hns_pos hy
        (by norm_num) hd hx heq₁ heq₂ heq₃ ⟨6, by norm_num⟩ ⟨3, by norm_num⟩ ⟨2, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_four_torsion_some (by decide) (by decide) hns_pos (by norm_num),
        hQ⟩
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_torsion_some (by decide) (by decide) hns hns_neg hy
        (by norm_num) hd hx heq₁ heq₂ heq₃ ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ ⟨2, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_four_torsion_some (by decide) (by decide) hns_neg (by norm_num),
        hQ⟩
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₂ (by decide) (by decide) hns hy hd hx hu₂
        heq₁ heq₂ heq₃ ⟨3, by norm_num⟩ ⟨3, by norm_num⟩ ⟨3, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₂ _ _), hQ⟩
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)

/-- `E_{5, π/3}(ℚ)` (`y² = x(x + 15)(x - 5)`) has Mordell–Weil rank `0`. -/
theorem finrank_thetaCongruentCurve_two_one_five :
    Module.finrank ℤ (thetaCongruentCurve 2 1 5).toAffine.Point = 0 := by
  refine finrank_thetaCongruentCurve_eq_zero_of_split isRationalCosinePair_two_one (by decide)
    (α₁ := -15) (α₂ := 0) (α₃ := 5) (by decide) (by decide)
    (by rw [thetaCongruentCurve_eq_splitCubicCurve_int]; norm_num) ?_
  intro c₁ c₂ c₃ s₁ s₂ s₃ u₁ u₂ u₃ a d x y hns hy hd hcop hx
    hd₁ hd₂ hd₃ hs₁ hs₂ hs₃ hsq hsigns hu₁ hu₂ hu₃ heq₁ heq₂ heq₃
  have hd₁' : c₁ ∣ 30 := dvd_of_squarefree_of_dvd_pow hs₁ hd₁ (k := 2) (by decide)
  have hd₂' : c₂ ∣ 15 := dvd_of_squarefree_of_dvd_pow hs₂ hd₂ (k := 2) (by decide)
  have hd₃' : c₃ ∣ 10 := dvd_of_squarefree_of_dvd_pow hs₃ hd₃ (k := 2) (by decide)
  have hcand : (c₁, c₂, c₃) ∈ ([(1, 1, 1), (1, 5, 5), (2, 1, 2), (2, 5, 10),
      (3, 3, 1), (3, 15, 5), (5, 1, 5), (5, 5, 1),
      (6, 3, 2), (6, 15, 10), (10, 1, 10), (10, 5, 2),
      (15, 3, 5), (15, 15, 1), (30, 3, 10), (30, 15, 2)] : List (ℕ × ℕ × ℕ)) :=
    mem_product_square_candidates 30 15 10 _ (by decide) (by decide) (by decide) (by decide)
      hd₁' hd₂' hd₃' hs₁ hs₂ hs₃ hsq
  have hsys1 : s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 = 15 * (d : ℤ) ^ 2 := by linarith
  have hsys2 : s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 = 5 * (d : ℤ) ^ 2 := by linarith
  have ha_s2 : a = s₂ * u₂ ^ 2 := by linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcand
  rcases hsigns with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_eq_some_of_ones (by decide) (by decide) hns hd hx
        heq₁ heq₂ heq₃
      exact ⟨0, Q, isOfFinAddOrder_zero_elem, hQ⟩
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₃ (by decide) (by decide) hns hy hd hx hu₃
        heq₁ heq₂ heq₃ ⟨10, by norm_num⟩ ⟨5, by norm_num⟩ ⟨10, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₃ _ _), hQ⟩
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact False.elim (not_conic_mod8 (A := 3) (B := -5) (C := 10) (u := u₁) (v := u₃)
        (w := (d : ℤ)) (by decide) (Or.inl hu₁) (by
          have h13 : (6 : ℤ) * u₁ ^ 2 - (10 : ℤ) * u₃ ^ 2 = 20 * (d : ℤ) ^ 2 := by
            linear_combination -heq₁ + heq₃
          linarith))
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₁ (by decide) (by decide) hns hy hd hx hu₁
        heq₁ heq₂ heq₃ ⟨30, by norm_num⟩ ⟨15, by norm_num⟩ ⟨30, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₁ _ _), hQ⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact False.elim (not_conic_mod8 (A := 5) (B := 1) (C := 10) (u := u₁) (v := u₃)
        (w := (d : ℤ)) (by decide) (Or.inl hu₁) (by
          have h13 : (10 : ℤ) * u₁ ^ 2 + (2 : ℤ) * u₃ ^ 2 = 20 * (d : ℤ) ^ 2 := by
            linear_combination -heq₁ + heq₃
          linarith))
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₂ (by decide) (by decide) hns hy hd hx hu₂
        heq₁ heq₂ heq₃ ⟨15, by norm_num⟩ ⟨15, by norm_num⟩ ⟨15, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₂ _ _), hQ⟩
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)

/-- `E_{1, arccos(-1/8)}(ℚ)` (`y² = x(x + 7)(x - 9)`) has Mordell–Weil rank `0`. -/
theorem finrank_thetaCongruentCurve_eight_neg_one_one :
    Module.finrank ℤ (thetaCongruentCurve 8 (-1) 1).toAffine.Point = 0 := by
  refine finrank_thetaCongruentCurve_eq_zero_of_split isRationalCosinePair_eight_neg_one (by decide)
    (α₁ := -7) (α₂ := 0) (α₃ := 9) (by decide) (by decide)
    (by rw [thetaCongruentCurve_eq_splitCubicCurve_int]; norm_num) ?_
  intro c₁ c₂ c₃ s₁ s₂ s₃ u₁ u₂ u₃ a d x y hns hy hd hcop hx
    hd₁ hd₂ hd₃ hs₁ hs₂ hs₃ hsq hsigns _ hu₂ _ heq₁ heq₂ heq₃
  have hns_pos : (splitCubic ((-7 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((9 : ℤ) : ℚ)).toAffine.Nonsingular
      21 84 := by
    rw [nonsingular_splitCubic_iff (by simp) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hns_neg : (splitCubic ((-7 : ℤ) : ℚ) ((0 : ℤ) : ℚ) ((9 : ℤ) : ℚ)).toAffine.Nonsingular
      (-3) 12 := by
    rw [nonsingular_splitCubic_iff (by simp) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hd₁' : c₁ ∣ 14 := dvd_of_squarefree_of_dvd_pow hs₁ hd₁ (k := 4) (by decide)
  have hd₂' : c₂ ∣ 21 := dvd_of_squarefree_of_dvd_pow hs₂ hd₂ (k := 2) (by decide)
  have hd₃' : c₃ ∣ 6 := dvd_of_squarefree_of_dvd_pow hs₃ hd₃ (k := 4) (by decide)
  have hcand : (c₁, c₂, c₃) ∈ ([(1, 1, 1), (1, 3, 3), (2, 1, 2), (2, 3, 6),
      (7, 7, 1), (7, 21, 3), (14, 7, 2), (14, 21, 6)] : List (ℕ × ℕ × ℕ)) :=
    mem_product_square_candidates 14 21 6 _ (by decide) (by decide) (by decide) (by decide)
      hd₁' hd₂' hd₃' hs₁ hs₂ hs₃ hsq
  have hsys1 : s₁ * u₁ ^ 2 - s₂ * u₂ ^ 2 = 7 * (d : ℤ) ^ 2 := by linarith
  have hsys2 : s₂ * u₂ ^ 2 - s₃ * u₃ ^ 2 = 9 * (d : ℤ) ^ 2 := by linarith
  have ha_s2 : a = s₂ * u₂ ^ 2 := by linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcand
  rcases hsigns with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_eq_some_of_ones (by decide) (by decide) hns hd hx
        heq₁ heq₂ heq₃
      exact ⟨0, Q, isOfFinAddOrder_zero_elem, hQ⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_torsion_some (by decide) (by decide) hns hns_pos hy
        (by norm_num) hd hx heq₁ heq₂ heq₃ ⟨14, by norm_num⟩ ⟨21, by norm_num⟩ ⟨6, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_four_torsion_some (by decide) (by decide) hns_pos (by norm_num),
        hQ⟩
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
  · rcases hcand with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_torsion_some (by decide) (by decide) hns hns_neg hy
        (by norm_num) hd hx heq₁ heq₂ heq₃ ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ ⟨6, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_four_torsion_some (by decide) (by decide) hns_neg (by norm_num),
        hQ⟩
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · obtain ⟨Q, hQ⟩ := exists_two_nsmul_add_rootPoint₂ (by decide) (by decide) hns hy hd hx hu₂
        heq₁ heq₂ heq₃ ⟨7, by norm_num⟩ ⟨21, by norm_num⟩ ⟨21, by norm_num⟩
      exact ⟨_, Q, isOfFinAddOrder_of_two_nsmul_eq_zero (two_nsmul_rootPoint₂ _ _), hQ⟩
    · exact mod8_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)
    · exact mod3_false hcop ha_s2 hsys1 hsys2 (by decide)

end RankZeroCurves

end Papers.arxiv_1412_3258

end
