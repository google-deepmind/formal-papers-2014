module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali S. Janfada and Sajad Salami,
"On $\theta$-congruent numbers on real quadratic number fields", arXiv:1412.3258 (v1),
https://arxiv.org/abs/1412.3258. Original paper copyright (c) 2014 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Real.QuadraticSubfield
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_1412_3258.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange

import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Quadratic Twists, Mordell–Weil Rank Additivity, and Kwon's Torsion Embedding over `ℚ(√m)`

For a Weierstrass curve `E : y² = x³ + a₂ x² + a₄ x + a₆` in characteristic-`≠ 2` normal form
(`a₁ = a₃ = 0`), this module defines the short quadratic twist `shortQuadTwist E m` given by
`y² = x³ + a₂ m x² + a₄ m² x + a₆ m³`, establishes its discriminant scaling `Δ(E^m) = m⁶ Δ(E)`
and ellipticity for `m ≠ 0`, and develops the Galois descent and Mordell–Weil structure of `E`
over the concrete real quadratic subfield `K = Real.ratSqrtSubfield m` (`ℚ(√m) ⊆ ℝ`) for a
squarefree integer `m > 1`:

1. **Galois action and fixed / anti-fixed subgroups**: the `ℚ`-automorphism action
   `galoisPointEquiv` on `(E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point`,
   the injective base-change homomorphisms `ratToQuadPointHom` and
   `ratToQuadTorsionHom` identifying `E(ℚ)` with the Galois-fixed subgroup of
   `E(ℚ(√m))`, and the explicit `AddEquiv` `antiFixedPointAddEquiv` identifying
   the Galois anti-fixed subgroup `{P ∈ E(ℚ(√m)) | σ(P) = -P}` with `E^m(ℚ)` via the coordinate
   change `(x, y) ↦ (m x, m √m y)`.
2. **Mordell–Weil rank additivity**: for any elliptic curve `E` over `ℚ` with `[E.IsCharNeTwoNF]`
   and any squarefree `m > 1`,
   `Module.finrank ℤ E(ℚ(√m)) = Module.finrank ℤ E(ℚ) + Module.finrank ℤ E^m(ℚ)`.
3. **Kwon's torsion quotient embedding and `4`-torsion bound**: the explicit group homomorphism
   `kwonTorsionQuotHom : T(E, ℚ(√m)) / T(E, ℚ) →+ T(E^m, ℚ)` induced by
   `P ↦ P - σ(P)` (transported along `antiFixedPointAddEquiv`) is injective, and consequently if
   both `T(E, ℚ)` and `T(E^m, ℚ)` are `2`-torsion then every torsion point of `E(ℚ(√m))` satisfies
   `4 • P = 0`.

## Main declarations

* `shortQuadTwist`, `shortQuadTwist_def`,
  `a₁_shortQuadTwist` .. `a₆_shortQuadTwist`,
  `instIsCharNeTwoNFShortQuadTwist`, `map_shortQuadTwist`,
  `baseChange_shortQuadTwist`,
  `equation_shortQuadTwist_iff`, `Δ_shortQuadTwist`,
  `isElliptic_shortQuadTwist`: short quadratic twist `E^m` and its invariants.
* `galoisPointEquiv`, `ratToQuadPointHom`,
  `ratToQuadTorsionHom`, `range_ratToQuadPointHom`,
  `instAddCommGroupAntiFixedPoint`, `antiFixedPointAddEquiv`,
  `ratToQuadPointHom_antiFixedPointAddEquiv_xCoord`,
  `ratToQuadPointHom_antiFixedPointAddEquiv_yCoord`: Galois action on
  `E(ℚ(√m))`, rational-point fixed locus, and anti-fixed isomorphism onto `E^m(ℚ)`.
* `rank_baseChange_ratSqrtSubfield_eq_add`: Mordell–Weil rank additivity over
  `ℚ(√m)`.
* `ne_refl_of_zpowers_eq_top_ratSqrtSubfield`,
  `isOfFinAddOrder_antiFixedPointAddEquiv_sub`,
  `kwonTorsionQuotHom`, `kwonTorsionQuotHom_mk`,
  `coe_kwonTorsionQuotHom_mk`, `kwonTorsionQuotHom_injective`,
  `four_nsmul_eq_zero_of_torsion_ratSqrtSubfield`: Kwon's injective torsion
  quotient homomorphism and the `4`-torsion corollary.

## Source correspondence

`main.tex` (`arXiv:1412.3258v1`, Section 2 and Section 3):

* Section 2, lines 195–196 (`m`-twist `E^m` of `E`): `shortQuadTwist`,
  `equation_shortQuadTwist_iff`, `Δ_shortQuadTwist`,
  `isElliptic_shortQuadTwist`.
* Theorem 2.1 (`\label{A}`, lines 198–201):
  `rank_baseChange_ratSqrtSubfield_eq_add`.
* Proposition 2.2 (`\label{B}`, lines 207–213): `kwonTorsionQuotHom`,
  `kwonTorsionQuotHom_mk`, `kwonTorsionQuotHom_injective`.
* Section 3, lines 312–315 (torsion exponent step in Proposition 3.1, `\label{p1}`):
  `four_nsmul_eq_zero_of_torsion_ratSqrtSubfield`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1412_3258

open WeierstrassCurve

/-! ### Section 1: Short quadratic twist `E^m` -/

section ShortQuadTwist

variable {R : Type*} [CommRing R]

/-- Short quadratic twist `E^m` of a Weierstrass curve `E` by `m : R`, with coefficients
`(0, a₂ * m, 0, a₄ * m ^ 2, a₆ * m ^ 3)` corresponding to the equation
`y² = x³ + a₂ m x² + a₄ m² x + a₆ m³`. -/
def shortQuadTwist (E : WeierstrassCurve R) (m : R) : WeierstrassCurve R :=
  ⟨0, E.a₂ * m, 0, E.a₄ * m ^ 2, E.a₆ * m ^ 3⟩

/-- Definitional unfolding of `shortQuadTwist`. -/
theorem shortQuadTwist_def (E : WeierstrassCurve R) (m : R) :
    shortQuadTwist E m = ⟨0, E.a₂ * m, 0, E.a₄ * m ^ 2, E.a₆ * m ^ 3⟩ := by
  rfl

/-- The `a₁` coefficient of `shortQuadTwist E m` vanishes. -/
@[grind =]
theorem a₁_shortQuadTwist (E : WeierstrassCurve R) (m : R) :
    (shortQuadTwist E m).a₁ = 0 := by
  rfl

/-- The `a₂` coefficient of `shortQuadTwist E m` is `E.a₂ * m`. -/
@[simp, grind =]
theorem a₂_shortQuadTwist (E : WeierstrassCurve R) (m : R) :
    (shortQuadTwist E m).a₂ = E.a₂ * m := by
  rfl

/-- The `a₃` coefficient of `shortQuadTwist E m` vanishes. -/
@[grind =]
theorem a₃_shortQuadTwist (E : WeierstrassCurve R) (m : R) :
    (shortQuadTwist E m).a₃ = 0 := by
  rfl

/-- The `a₄` coefficient of `shortQuadTwist E m` is `E.a₄ * m ^ 2`. -/
@[simp, grind =]
theorem a₄_shortQuadTwist (E : WeierstrassCurve R) (m : R) :
    (shortQuadTwist E m).a₄ = E.a₄ * m ^ 2 := by
  rfl

/-- The `a₆` coefficient of `shortQuadTwist E m` is `E.a₆ * m ^ 3`. -/
@[simp, grind =]
theorem a₆_shortQuadTwist (E : WeierstrassCurve R) (m : R) :
    (shortQuadTwist E m).a₆ = E.a₆ * m ^ 3 := by
  rfl

/-- Every short quadratic twist `shortQuadTwist E m` lies in characteristic-`≠ 2` normal form
(`a₁ = a₃ = 0`). -/
scoped instance instIsCharNeTwoNFShortQuadTwist (E : WeierstrassCurve R) (m : R) :
    (shortQuadTwist E m).IsCharNeTwoNF where
  a₁ := rfl
  a₃ := rfl

/-- Mapping coefficients of `shortQuadTwist E m` along a ring homomorphism commutes with twisting.
-/
@[simp]
theorem map_shortQuadTwist {S : Type*} [CommRing S] (f : R →+* S) (E : WeierstrassCurve R)
    (m : R) :
    (shortQuadTwist E m).map f = shortQuadTwist (E.map f) (f m) := by
  ext <;> simp

/-- Base-changing `shortQuadTwist E m` to an `R`-algebra `A` commutes with twisting. -/
@[simp]
theorem baseChange_shortQuadTwist {A : Type*} [CommRing A] [Algebra R A] (E : WeierstrassCurve R)
    (m : R) :
    (shortQuadTwist E m).baseChange A = shortQuadTwist (E.baseChange A) (algebraMap R A m) := by
  simp [WeierstrassCurve.baseChange]

/-- Affine Weierstrass equation of `shortQuadTwist E m`. -/
theorem equation_shortQuadTwist_iff (E : WeierstrassCurve R) (m x y : R) :
    (shortQuadTwist E m).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + E.a₂ * m * x ^ 2 + E.a₄ * m ^ 2 * x + E.a₆ * m ^ 3 := by
  rw [Affine.equation_iff]
  simp only [a₁_shortQuadTwist, a₂_shortQuadTwist, a₃_shortQuadTwist, a₄_shortQuadTwist,
    a₆_shortQuadTwist, zero_mul, add_zero]

/-- When `E` is in characteristic-`≠ 2` normal form (`a₁ = a₃ = 0`), the discriminant of
`shortQuadTwist E m` equals `m ^ 6 * E.Δ`. -/
theorem Δ_shortQuadTwist (E : WeierstrassCurve R) [E.IsCharNeTwoNF] (m : R) :
    (shortQuadTwist E m).Δ = m ^ 6 * E.Δ := by
  rw [Δ_of_isCharNeTwoNF, Δ_of_isCharNeTwoNF, a₂_shortQuadTwist, a₄_shortQuadTwist,
    a₆_shortQuadTwist]
  ring

/-- Over a field `F`, the short quadratic twist `shortQuadTwist E m` of an elliptic curve `E` in
characteristic-`≠ 2` normal form by any nonzero `m : F` is elliptic. -/
theorem isElliptic_shortQuadTwist {F : Type*} [Field F] (E : WeierstrassCurve F)
    [E.IsCharNeTwoNF] [E.IsElliptic] {m : F} (hm : m ≠ 0) :
    (shortQuadTwist E m).IsElliptic := by
  rw [isElliptic_iff, Δ_shortQuadTwist]
  exact ((isUnit_iff_ne_zero.mpr hm).pow 6).mul E.isUnit_Δ

end ShortQuadTwist

/-! ### Private group helper -/

section PrivateQuadHelpers

private noncomputable def addEquivRangeOfInjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) : A ≃+ f.range :=
  { Equiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩ with
    map_add' := map_add f.rangeRestrict }

@[simp]
private lemma coe_addEquivRangeOfInjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) (x : A) :
    (addEquivRangeOfInjective f hf x : B) = f x :=
  rfl

end PrivateQuadHelpers

/-! ### Section 2: Galois action, fixed subgroup, and anti-fixed isomorphism over `ℚ(√m)` -/

section GaloisAndAntiFixed

/-- Additive automorphism on `(E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point` induced by a
`ℚ`-algebra automorphism `σ` of `Real.ratSqrtSubfield m`. -/
noncomputable def galoisPointEquiv (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) :
    (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
      (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point where
  toFun := Affine.Point.map (W' := E.toAffine) σ.toAlgHom
  invFun := Affine.Point.map (W' := E.toAffine) σ.symm.toAlgHom
  left_inv P := by
    rw [Affine.Point.map_map]
    have hcomp : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id ℚ (Real.ratSqrtSubfield m) :=
      AlgHom.ext fun x ↦ σ.symm_apply_apply x
    rw [hcomp]
    rcases P <;> rfl
  right_inv P := by
    rw [Affine.Point.map_map]
    have hcomp : σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id ℚ (Real.ratSqrtSubfield m) :=
      AlgHom.ext fun x ↦ σ.apply_symm_apply x
    rw [hcomp]
    rcases P <;> rfl
  map_add' := map_add (Affine.Point.map (W' := E.toAffine) σ.toAlgHom)

/-- Definitional unfolding of `galoisPointEquiv` on a point `P`. -/
theorem galoisPointEquiv_def (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    galoisPointEquiv E σ P = Affine.Point.map (W' := E.toAffine) σ.toAlgHom P := by
  rfl

/-- `galoisPointEquiv` fixes `0`. -/
theorem galoisPointEquiv_zero (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) :
    galoisPointEquiv E σ 0 = 0 := by
  rfl

/-- `galoisPointEquiv` acts coordinatewise by `σ` on affine points `.some x y h`.
-/
@[simp]
theorem galoisPointEquiv_some (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    {x y : Real.ratSqrtSubfield m}
    (h : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Nonsingular x y) :
    galoisPointEquiv E σ (.some x y h) =
      .some (σ x) (σ y)
        (show (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Nonsingular (σ x) (σ y) from
          (Affine.baseChange_nonsingular E.toAffine σ.toAlgHom.injective x y).mpr h) := by
  rfl

/-- `x`-coordinate of `galoisPointEquiv E σ P`. -/
@[simp]
theorem xCoord_galoisPointEquiv (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    Affine.Point.xCoord (galoisPointEquiv E σ P) = σ (Affine.Point.xCoord P) :=
  Affine.Point.xCoord_map σ.toAlgHom P

/-- `y`-coordinate of `galoisPointEquiv E σ P`. -/
@[simp]
theorem yCoord_galoisPointEquiv (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    Affine.Point.yCoord (galoisPointEquiv E σ P) = σ (Affine.Point.yCoord P) :=
  Affine.Point.yCoord_map σ.toAlgHom P

/-- Inverse of `galoisPointEquiv E σ` is `galoisPointEquiv E σ.symm`. -/
@[simp]
theorem galoisPointEquiv_symm (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) :
    (galoisPointEquiv E σ).symm = galoisPointEquiv E σ.symm := by
  rfl

/-- `galoisPointEquiv` at `AlgEquiv.refl` is the identity `AddEquiv`. -/
@[simp]
theorem galoisPointEquiv_refl (E : WeierstrassCurve ℚ) (m : ℕ) :
    galoisPointEquiv E (AlgEquiv.refl : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) =
      AddEquiv.refl _ := by
  ext P
  rcases P <;> rfl

/-- Every `ℚ`-automorphism `σ` of `Real.ratSqrtSubfield m` acts involutively on `E(ℚ(√m))`. -/
@[simp]
theorem galoisPointEquiv_apply_apply (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    galoisPointEquiv E σ (galoisPointEquiv E σ P) = P := by
  rw [galoisPointEquiv_def, galoisPointEquiv_def, Affine.Point.map_map]
  have hcomp : σ.toAlgHom.comp σ.toAlgHom = AlgHom.id ℚ (Real.ratSqrtSubfield m) := by
    refine AlgHom.ext fun x ↦ ?_
    by_cases hd : IsSquare m
    · obtain ⟨k, rfl⟩ := hd
      obtain ⟨a, b, hx⟩ := Real.isRatSqrt_iff.mp (Real.mem_ratSqrtSubfield.mp x.2)
      have hq : x = algebraMap ℚ (Real.ratSqrtSubfield (k * k)) (a + b * (k : ℚ)) := by
        apply Subtype.ext
        change (x : ℝ) = ((a + b * (k : ℚ) : ℚ) : ℝ)
        rw [hx]
        push_cast
        rw [Real.sqrt_mul_self (Nat.cast_nonneg k)]
      rw [hq]
      simp
    · rcases algEquiv_ratSqrtSubfield_eq_refl_or_conj hd σ with rfl | rfl
      · rfl
      · exact ratSqrtConjAlgEquiv_apply_apply hd x
  rw [hcomp]
  rcases P <;> rfl

/-- Canonical base-change additive group homomorphism from `E(ℚ)` into `E(ℚ(√m))`. -/
noncomputable def ratToQuadPointHom (E : WeierstrassCurve ℚ) (m : ℕ) :
    E.toAffine.Point →+ (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
  (Affine.Point.map (W' := E.toAffine) (Algebra.ofId ℚ (Real.ratSqrtSubfield m))).comp
    (Affine.Point.equivBaseChangeSelf E.toAffine).toAddMonoidHom

/-- Definitional unfolding of `ratToQuadPointHom`. -/
theorem ratToQuadPointHom_def (E : WeierstrassCurve ℚ) (m : ℕ) :
    ratToQuadPointHom E m =
      (Affine.Point.map (W' := E.toAffine) (Algebra.ofId ℚ (Real.ratSqrtSubfield m))).comp
        (Affine.Point.equivBaseChangeSelf E.toAffine).toAddMonoidHom := by
  rfl

/-- `ratToQuadPointHom` maps affine coordinates via `algebraMap ℚ ℚ(√m)`. -/
@[simp]
theorem ratToQuadPointHom_some (E : WeierstrassCurve ℚ) (m : ℕ) {x y : ℚ}
    (h : E.toAffine.Nonsingular x y) :
    ratToQuadPointHom E m (.some x y h) =
      .some (algebraMap ℚ (Real.ratSqrtSubfield m) x)
        (algebraMap ℚ (Real.ratSqrtSubfield m) y)
        (show (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Nonsingular
            (algebraMap ℚ (Real.ratSqrtSubfield m) x)
            (algebraMap ℚ (Real.ratSqrtSubfield m) y) from
          (Affine.baseChange_nonsingular E.toAffine
            (Algebra.ofId ℚ (Real.ratSqrtSubfield m)).injective x y).mpr
            ((Affine.baseChange_self E.toAffine).symm ▸ h)) := by
  rw [ratToQuadPointHom_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Affine.Point.equivBaseChangeSelf_some, Affine.Point.map_some]
  rfl

/-- `x`-coordinate of `ratToQuadPointHom E m P`. -/
@[simp]
theorem xCoord_ratToQuadPointHom (E : WeierstrassCurve ℚ) (m : ℕ) (P : E.toAffine.Point) :
    Affine.Point.xCoord (ratToQuadPointHom E m P) =
      algebraMap ℚ (Real.ratSqrtSubfield m) (Affine.Point.xCoord P) := by
  rw [ratToQuadPointHom_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Affine.Point.xCoord_map, Affine.Point.xCoord_equivBaseChangeSelf]
  rfl

/-- `y`-coordinate of `ratToQuadPointHom E m P`. -/
@[simp]
theorem yCoord_ratToQuadPointHom (E : WeierstrassCurve ℚ) (m : ℕ) (P : E.toAffine.Point) :
    Affine.Point.yCoord (ratToQuadPointHom E m P) =
      algebraMap ℚ (Real.ratSqrtSubfield m) (Affine.Point.yCoord P) := by
  rw [ratToQuadPointHom_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Affine.Point.yCoord_map, Affine.Point.yCoord_equivBaseChangeSelf]
  rfl

/-- The base-change homomorphism `ratToQuadPointHom E m : E(ℚ) →+ E(ℚ(√m))` is injective. -/
theorem ratToQuadPointHom_injective (E : WeierstrassCurve ℚ) (m : ℕ) :
    Function.Injective (ratToQuadPointHom E m) :=
  (Affine.Point.map_injective (Algebra.ofId ℚ (Real.ratSqrtSubfield m))).comp
    (Affine.Point.equivBaseChangeSelf E.toAffine).injective

/-- Every image point of `ratToQuadPointHom E m` is fixed by `galoisPointEquiv E σ`. -/
@[simp]
theorem galoisPointEquiv_ratToQuadPointHom (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) (Q : E.toAffine.Point) :
    galoisPointEquiv E σ (ratToQuadPointHom E m Q) = ratToQuadPointHom E m Q := by
  rw [galoisPointEquiv_def, ratToQuadPointHom_def, AddMonoidHom.comp_apply,
    Affine.Point.map_baseChange]

/-- When `¬ IsSquare m` and `σ` is a nontrivial `ℚ`-automorphism of `Real.ratSqrtSubfield m`, the
range of `ratToQuadPointHom E m` equals the `σ`-fixed locus `{P | galoisPointEquiv E σ P = P}`. -/
theorem range_ratToQuadPointHom (E : WeierstrassCurve ℚ) {m : ℕ} (hd : ¬ IsSquare m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m} (hσ : σ ≠ AlgEquiv.refl) :
    Set.range (ratToQuadPointHom E m) = {P | galoisPointEquiv E σ P = P} := by
  ext P
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, rfl⟩
    exact galoisPointEquiv_ratToQuadPointHom E σ Q
  · intro hP
    have : Algebra.IsQuadraticExtension ℚ (Real.ratSqrtSubfield m) :=
      isQuadraticExtension_ratSqrtSubfield hd
    obtain ⟨Q', hQ'⟩ := Affine.Point.exists_baseChange_eq_of_map_eq
      (L := Real.ratSqrtSubfield m) (W := E) hσ hP
    refine ⟨(Affine.Point.equivBaseChangeSelf E.toAffine).symm Q', ?_⟩
    rw [ratToQuadPointHom_def, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply]
    exact hQ'

/-- Restriction of `ratToQuadPointHom E m` to torsion subgroups `T(E, ℚ) →+ T(E, ℚ(√m))`. -/
noncomputable def ratToQuadTorsionHom (E : WeierstrassCurve ℚ) (m : ℕ) :
    AddCommGroup.torsion E.toAffine.Point →+
      AddCommGroup.torsion (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point where
  toFun P :=
    ⟨ratToQuadPointHom E m P.1, AddCommGroup.le_comap_torsion (ratToQuadPointHom E m) P.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P.1 Q.1)

/-- Definitional unfolding of `ratToQuadTorsionHom` on underlying points. -/
@[simp, grind =]
theorem coe_ratToQuadTorsionHom (E : WeierstrassCurve ℚ) (m : ℕ)
    (P : AddCommGroup.torsion E.toAffine.Point) :
    (ratToQuadTorsionHom E m P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) =
      ratToQuadPointHom E m P.1 := by
  rfl

/-- The torsion base-change homomorphism `ratToQuadTorsionHom E m : T(E, ℚ) →+ T(E, ℚ(√m))` is
injective. -/
theorem ratToQuadTorsionHom_injective (E : WeierstrassCurve ℚ) (m : ℕ) :
    Function.Injective (ratToQuadTorsionHom E m) := fun _ _ h ↦
  Subtype.ext (ratToQuadPointHom_injective E m (congrArg Subtype.val h))

/-- Additive commutative group structure on the Galois anti-fixed subtype
`{P : E(ℚ(√m)) // galoisPointEquiv E σ P = -P}`. -/
noncomputable scoped instance instAddCommGroupAntiFixedPoint (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) :
    AddCommGroup
      {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
        galoisPointEquiv E σ P = -P} where
  zero := ⟨0, by simp⟩
  add P Q := ⟨P.1 + Q.1, by rw [map_add, P.2, Q.2, neg_add]⟩
  neg P := ⟨-P.1, by rw [map_neg, P.2]⟩
  sub P Q := ⟨P.1 - Q.1, by rw [map_sub, P.2, Q.2]; abel⟩
  nsmul n P := ⟨n • P.1, by rw [map_nsmul, P.2, smul_neg]⟩
  zsmul z P := ⟨z • P.1, by rw [map_zsmul, P.2, smul_neg]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)

/-- Coercion to `E(ℚ(√m))` of `0` in the anti-fixed subgroup. -/
@[simp]
theorem coe_antiFixedPoint_zero (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) :
    ((0 : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
      (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) = 0 := by
  rfl

/-- Coercion to `E(ℚ(√m))` of `+` in the anti-fixed subgroup. -/
@[simp]
theorem coe_antiFixedPoint_add (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (P Q : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
    ((P + Q : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
      (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) = P.1 + Q.1 := by
  rfl

/-- Coercion to `E(ℚ(√m))` of negation in the anti-fixed subgroup. -/
@[simp]
theorem coe_antiFixedPoint_neg (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
    ((-P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
      (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) = -P.1 := by
  rfl

/-- Coercion to `E(ℚ(√m))` of subtraction in the anti-fixed subgroup. -/
@[simp]
theorem coe_antiFixedPoint_sub (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (P Q : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
    ((P - Q : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
      (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) = P.1 - Q.1 := by
  rfl

/-- Coercion to `E(ℚ(√m))` of `ℕ`-scalar multiplication in the anti-fixed subgroup. -/
@[simp]
theorem coe_antiFixedPoint_nsmul (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) (n : ℕ)
    (P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
    ((n • P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
      (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) = n • P.1 := by
  rfl

/-- Coercion to `E(ℚ(√m))` of `ℤ`-scalar multiplication in the anti-fixed subgroup. -/
@[simp]
theorem coe_antiFixedPoint_zsmul (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) (z : ℤ)
    (P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
    ((z • P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
      (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) = z • P.1 := by
  rfl

private noncomputable def shortTwistVarChange {m : ℕ} (hm : 1 < m) :
    VariableChange (Real.ratSqrtSubfield m) :=
  ⟨(Units.mk0 (ratSqrtGen m) (ratSqrtGen_ne_zero (by omega)))⁻¹, 0, 0, 0⟩

private lemma shortTwistVarChange_u_inv {m : ℕ} (hm : 1 < m) :
    (((shortTwistVarChange hm).u⁻¹ : (Real.ratSqrtSubfield m)ˣ) : Real.ratSqrtSubfield m) =
      ratSqrtGen m := by
  simp [shortTwistVarChange]

private lemma shortTwistVarChange_smul_baseChange (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) :
    shortTwistVarChange hm • E.baseChange (Real.ratSqrtSubfield m) =
      (shortQuadTwist E (m : ℚ)).baseChange (Real.ratSqrtSubfield m) := by
  have hu := shortTwistVarChange_u_inv hm
  have hr : (shortTwistVarChange hm).r = 0 := rfl
  have hs : (shortTwistVarChange hm).s = 0 := rfl
  have ht : (shortTwistVarChange hm).t = 0 := rfl
  have hsq : ratSqrtGen m ^ 2 = algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ) := by
    rw [ratSqrtGen_sq, map_natCast]
  have h4 : ratSqrtGen m ^ 4 = (algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ)) ^ 2 := by
    calc ratSqrtGen m ^ 4 = (ratSqrtGen m ^ 2) ^ 2 := by ring
      _ = (algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ)) ^ 2 := by rw [hsq]
  have h6 : ratSqrtGen m ^ 6 = (algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ)) ^ 3 := by
    calc ratSqrtGen m ^ 6 = (ratSqrtGen m ^ 2) ^ 3 := by ring
      _ = (algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ)) ^ 3 := by rw [hsq]
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
  · simp [variableChange_a₁, hs, a₁_of_isCharNeTwoNF]
  · rw [variableChange_a₂, hu, hr, hs, a₁_of_isCharNeTwoNF, hsq]
    simp only [WeierstrassCurve.baseChange, map_a₂, a₂_shortQuadTwist, map_mul]
    ring
  · simp [variableChange_a₃, hr, ht, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  · rw [variableChange_a₄, hu, hr, hs, ht, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, h4]
    simp only [WeierstrassCurve.baseChange, map_a₄, a₄_shortQuadTwist, map_mul, map_pow]
    ring
  · rw [variableChange_a₆, hu, hr, ht, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF, h6]
    simp only [WeierstrassCurve.baseChange, map_a₆, a₆_shortQuadTwist, map_mul, map_pow]
    ring

private noncomputable def baseChangeShortTwistAddEquiv (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) :
    (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point ≃+
      ((shortQuadTwist E (m : ℚ)).baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
  (Affine.Point.addEquivVariableChange
    (E.baseChange (Real.ratSqrtSubfield m)) (shortTwistVarChange hm)).symm.trans
    (AddEquiv.cast (M := fun V : WeierstrassCurve (Real.ratSqrtSubfield m) ↦ V.toAffine.Point)
      (shortTwistVarChange_smul_baseChange E hm))

private lemma xCoord_baseChangeShortTwistAddEquiv (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    Affine.Point.xCoord (baseChangeShortTwistAddEquiv E hm P) =
      algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ) * Affine.Point.xCoord P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero, Affine.Point.xCoord_zero, mul_zero]
  · rw [baseChangeShortTwistAddEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply,
      Affine.Point.xCoord_cast (shortTwistVarChange_smul_baseChange E hm),
      Affine.Point.coe_addEquivVariableChange_symm, Affine.Point.equivVariableChange_symm_some,
      Affine.Point.xCoord_some, Affine.Point.xCoord_some]
    have hu : (((shortTwistVarChange hm)⁻¹.u : (Real.ratSqrtSubfield m)ˣ) :
        Real.ratSqrtSubfield m) = ratSqrtGen m := by
      simp [VariableChange.inv_def, shortTwistVarChange]
    have hr : (shortTwistVarChange hm)⁻¹.r = 0 := by
      simp [VariableChange.inv_def, shortTwistVarChange]
    rw [hu, hr, add_zero, ratSqrtGen_sq, map_natCast]

private lemma yCoord_baseChangeShortTwistAddEquiv (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    Affine.Point.yCoord (baseChangeShortTwistAddEquiv E hm P) =
      algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ) * ratSqrtGen m * Affine.Point.yCoord P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero, Affine.Point.yCoord_zero, mul_zero]
  · rw [baseChangeShortTwistAddEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply,
      Affine.Point.yCoord_cast (shortTwistVarChange_smul_baseChange E hm),
      Affine.Point.coe_addEquivVariableChange_symm, Affine.Point.equivVariableChange_symm_some,
      Affine.Point.yCoord_some, Affine.Point.yCoord_some]
    have hu : (((shortTwistVarChange hm)⁻¹.u : (Real.ratSqrtSubfield m)ˣ) :
        Real.ratSqrtSubfield m) = ratSqrtGen m := by
      simp [VariableChange.inv_def, shortTwistVarChange]
    have hs : (shortTwistVarChange hm)⁻¹.s = 0 := by
      simp [VariableChange.inv_def, shortTwistVarChange]
    have ht : (shortTwistVarChange hm)⁻¹.t = 0 := by
      simp [VariableChange.inv_def, shortTwistVarChange]
    rw [hu, hs, ht]
    calc ratSqrtGen m ^ 3 * y + ratSqrtGen m ^ 2 * 0 * x + 0
      _ = ratSqrtGen m ^ 2 * ratSqrtGen m * y := by ring
      _ = algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ) * ratSqrtGen m * y := by
        rw [ratSqrtGen_sq, map_natCast]

private lemma galoisPointEquiv_baseChangeShortTwistAddEquiv (E : WeierstrassCurve ℚ)
    [E.IsCharNeTwoNF] {m : ℕ} (hm : 1 < m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m} (hσ : σ ≠ AlgEquiv.refl)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    galoisPointEquiv (shortQuadTwist E (m : ℚ)) σ (baseChangeShortTwistAddEquiv E hm P) =
      -baseChangeShortTwistAddEquiv E hm (galoisPointEquiv E σ P) := by
  have hd : ¬ IsSquare m := by
    rintro ⟨k, rfl⟩
    apply hσ
    ext x
    obtain ⟨a, b, hx⟩ := Real.isRatSqrt_iff.mp (Real.mem_ratSqrtSubfield.mp x.2)
    have hq : x = algebraMap ℚ (Real.ratSqrtSubfield (k * k)) (a + b * (k : ℚ)) := by
      apply Subtype.ext
      change (x : ℝ) = ((a + b * (k : ℚ) : ℚ) : ℝ)
      rw [hx]
      push_cast
      rw [Real.sqrt_mul_self (Nat.cast_nonneg k)]
    rw [hq, σ.commutes]
    rfl
  have hσg : σ (ratSqrtGen m) = -ratSqrtGen m := by
    rcases algEquiv_ratSqrtSubfield_eq_refl_or_conj hd σ with rfl | rfl
    · exact absurd rfl hσ
    · exact ratSqrtConjAlgEquiv_ratSqrtGen hd
  by_cases hP : P = 0
  · subst hP
    simp
  · rw [← map_neg]
    have h1 : galoisPointEquiv (shortQuadTwist E (m : ℚ)) σ
        (baseChangeShortTwistAddEquiv E hm P) ≠ 0 := by
      intro h0
      apply hP
      exact (baseChangeShortTwistAddEquiv E hm).injective <|
        (galoisPointEquiv (shortQuadTwist E (m : ℚ)) σ).injective <| by simpa using h0
    have h2 : baseChangeShortTwistAddEquiv E hm (-galoisPointEquiv E σ P) ≠ 0 := by
      intro h0
      apply hP
      exact (galoisPointEquiv E σ).injective <| neg_eq_zero.mp <|
        (baseChangeShortTwistAddEquiv E hm).injective <| by simpa using h0
    have hσP : galoisPointEquiv E σ P ≠ 0 := by
      intro h0
      exact hP ((galoisPointEquiv E σ).injective (by simpa using h0))
    refine Affine.Point.eq_of_coords h1 h2 ?_ ?_
    · rw [xCoord_galoisPointEquiv, xCoord_baseChangeShortTwistAddEquiv,
        xCoord_baseChangeShortTwistAddEquiv, Affine.Point.xCoord_neg, xCoord_galoisPointEquiv,
        map_mul, σ.commutes]
    · rw [yCoord_galoisPointEquiv, yCoord_baseChangeShortTwistAddEquiv,
        yCoord_baseChangeShortTwistAddEquiv, Affine.Point.yCoord_neg hσP]
      have hnegY : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.negY
          (Affine.Point.xCoord (galoisPointEquiv E σ P))
          (Affine.Point.yCoord (galoisPointEquiv E σ P)) =
          -Affine.Point.yCoord (galoisPointEquiv E σ P) := by
        simp [Affine.negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
      rw [hnegY, yCoord_galoisPointEquiv]
      simp only [map_mul, σ.commutes, hσg]
      ring

private lemma baseChangeShortTwistAddEquiv_mem_range_of_antiFixed (E : WeierstrassCurve ℚ)
    [E.IsCharNeTwoNF] {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m} (hσ : σ ≠ AlgEquiv.refl)
    (P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
    baseChangeShortTwistAddEquiv E hm P.1 ∈
      (ratToQuadPointHom (shortQuadTwist E (m : ℚ)) m).range := by
  have hd : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm hsq
  change baseChangeShortTwistAddEquiv E hm P.1 ∈
    Set.range (ratToQuadPointHom (shortQuadTwist E (m : ℚ)) m)
  rw [range_ratToQuadPointHom (shortQuadTwist E (m : ℚ)) hd hσ, Set.mem_ofPred_eq,
    galoisPointEquiv_baseChangeShortTwistAddEquiv E hm hσ, P.2, map_neg, neg_neg]

private lemma baseChangeShortTwistAddEquiv_symm_antiFixed_of_mem_range (E : WeierstrassCurve ℚ)
    [E.IsCharNeTwoNF] {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m} (hσ : σ ≠ AlgEquiv.refl)
    (Q : (ratToQuadPointHom (shortQuadTwist E (m : ℚ)) m).range) :
    galoisPointEquiv E σ ((baseChangeShortTwistAddEquiv E hm).symm Q.1) =
      -(baseChangeShortTwistAddEquiv E hm).symm Q.1 := by
  have hd : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm hsq
  have hQ : galoisPointEquiv (shortQuadTwist E (m : ℚ)) σ Q.1 = Q.1 := by
    have hmem : Q.1 ∈ Set.range (ratToQuadPointHom (shortQuadTwist E (m : ℚ)) m) := Q.2
    rw [range_ratToQuadPointHom (shortQuadTwist E (m : ℚ)) hd hσ] at hmem
    exact hmem
  apply (baseChangeShortTwistAddEquiv E hm).injective
  have hcomm := galoisPointEquiv_baseChangeShortTwistAddEquiv E hm hσ
    ((baseChangeShortTwistAddEquiv E hm).symm Q.1)
  rw [(baseChangeShortTwistAddEquiv E hm).apply_symm_apply, hQ] at hcomm
  rw [map_neg, (baseChangeShortTwistAddEquiv E hm).apply_symm_apply]
  exact neg_eq_iff_eq_neg.mp hcomm.symm

/-- Explicit additive group isomorphism between the `σ`-anti-fixed subgroup
`{P ∈ E(ℚ(√m)) // σ(P) = -P}` and the rational points `(shortQuadTwist E m).toAffine.Point` of
the `m`-twist `E^m`, induced by the change of variables `(x, y) ↦ (m x, m √m y)` over
`Real.ratSqrtSubfield m`. -/
noncomputable def antiFixedPointAddEquiv (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m} (hσ : σ ≠ AlgEquiv.refl) :
    {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P} ≃+ (shortQuadTwist E (m : ℚ)).toAffine.Point :=
  let eMid :
      {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
        galoisPointEquiv E σ P = -P} ≃+
      (ratToQuadPointHom (shortQuadTwist E (m : ℚ)) m).range :=
    { toFun P := ⟨baseChangeShortTwistAddEquiv E hm P.1,
        baseChangeShortTwistAddEquiv_mem_range_of_antiFixed E hm hsq hσ P⟩
      invFun Q := ⟨(baseChangeShortTwistAddEquiv E hm).symm Q.1,
        baseChangeShortTwistAddEquiv_symm_antiFixed_of_mem_range E hm hsq hσ Q⟩
      left_inv P := Subtype.ext ((baseChangeShortTwistAddEquiv E hm).symm_apply_apply P.1)
      right_inv Q := Subtype.ext ((baseChangeShortTwistAddEquiv E hm).apply_symm_apply Q.1)
      map_add' P Q := Subtype.ext <| by
        change baseChangeShortTwistAddEquiv E hm (P.1 + Q.1) =
          baseChangeShortTwistAddEquiv E hm P.1 + baseChangeShortTwistAddEquiv E hm Q.1
        exact map_add (baseChangeShortTwistAddEquiv E hm) P.1 Q.1 }
  eMid.trans
    (addEquivRangeOfInjective (ratToQuadPointHom (shortQuadTwist E (m : ℚ)) m)
      (ratToQuadPointHom_injective _ _)).symm

private lemma ratToQuadPointHom_antiFixedPointAddEquiv (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m} (hσ : σ ≠ AlgEquiv.refl)
    (P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
    ratToQuadPointHom (shortQuadTwist E (m : ℚ)) m (antiFixedPointAddEquiv E hm hsq hσ P) =
      baseChangeShortTwistAddEquiv E hm P.1 := by
  let eRange := addEquivRangeOfInjective (ratToQuadPointHom (shortQuadTwist E (m : ℚ)) m)
    (ratToQuadPointHom_injective _ _)
  change (eRange (eRange.symm ⟨baseChangeShortTwistAddEquiv E hm P.1, _⟩)).1 = _
  rw [eRange.apply_symm_apply]

/-- `ratToQuadPointHom (shortQuadTwist E m) m` carries `antiFixedPointAddEquiv E hm hsq hσ P` to
the variable-change image `(x, y) ↦ (m x, m √m y)` of `P` in `E^m(ℚ(√m))` on `x`-coordinates. -/
theorem ratToQuadPointHom_antiFixedPointAddEquiv_xCoord (E : WeierstrassCurve ℚ)
    [E.IsCharNeTwoNF] {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m} (hσ : σ ≠ AlgEquiv.refl)
    (P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
    algebraMap ℚ (Real.ratSqrtSubfield m)
        (Affine.Point.xCoord (antiFixedPointAddEquiv E hm hsq hσ P)) =
      algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ) * Affine.Point.xCoord P.1 := by
  rw [← xCoord_ratToQuadPointHom, ratToQuadPointHom_antiFixedPointAddEquiv,
    xCoord_baseChangeShortTwistAddEquiv]

/-- `y`-coordinate formula for `antiFixedPointAddEquiv E hm hsq hσ P` after casting to
`Real.ratSqrtSubfield m`. -/
theorem ratToQuadPointHom_antiFixedPointAddEquiv_yCoord (E : WeierstrassCurve ℚ)
    [E.IsCharNeTwoNF] {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m} (hσ : σ ≠ AlgEquiv.refl)
    (P : {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
      galoisPointEquiv E σ P = -P}) :
    algebraMap ℚ (Real.ratSqrtSubfield m)
        (Affine.Point.yCoord (antiFixedPointAddEquiv E hm hsq hσ P)) =
      algebraMap ℚ (Real.ratSqrtSubfield m) (m : ℚ) *
        ⟨√(m : ℝ), Real.mem_ratSqrtSubfield.mpr (Real.isRatSqrt_sqrt m)⟩ *
        Affine.Point.yCoord P.1 := by
  rw [← yCoord_ratToQuadPointHom, ratToQuadPointHom_antiFixedPointAddEquiv,
    yCoord_baseChangeShortTwistAddEquiv, ratSqrtGen_def]

end GaloisAndAntiFixed

/-! ### Section 3: Mordell–Weil rank additivity over `ℚ(√m)` -/

section RankAdditivity

private lemma finrank_prod_int {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ M] [Module.Finite ℤ N] :
    Module.finrank ℤ (M × N) = Module.finrank ℤ M + Module.finrank ℤ N := by
  let π : M × N →ₗ[ℤ] M := LinearMap.fst ℤ M N
  have hrn : Module.finrank ℤ ((M × N) ⧸ LinearMap.ker π) +
      Module.finrank ℤ (LinearMap.ker π) = Module.finrank ℤ (M × N) :=
    (LinearMap.ker π).finrank_quotient_add_finrank
  have hq : Module.finrank ℤ ((M × N) ⧸ LinearMap.ker π) = Module.finrank ℤ M :=
    (π.quotKerEquivOfSurjective Prod.fst_surjective).finrank_eq
  have hk : Module.finrank ℤ (LinearMap.ker π) = Module.finrank ℤ N := by
    rw [LinearMap.ker_fst]
    exact LinearMap.finrank_range_of_inj (LinearMap.inr_injective (R := ℤ) (M := M) (M₂ := N))
  omega

private lemma finrank_le_of_comp_eq_zsmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (φ : M →+ N) (ψ : N →+ M) {n : ℤ} (hn : n ≠ 0)
    (hcomp : ψ.comp φ = n • AddMonoidHom.id M) :
    Module.finrank ℤ M ≤ Module.finrank ℤ N := by
  have hker : LinearMap.ker φ.toIntLinearMap ≤ Submodule.torsion ℤ M := by
    intro x hx
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩
    change n • x = 0
    have h1 : ψ (φ x) = n • x := by
      simpa using DFunLike.congr_fun hcomp x
    have h2 : φ x = 0 := hx
    rw [← h1, h2, map_zero]
  rw [← finrank_quotient_eq_of_le_torsion hker,
    φ.toIntLinearMap.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_le (LinearMap.range φ.toIntLinearMap)

private lemma add_galoisPointEquiv_mem_range (E : WeierstrassCurve ℚ) {m : ℕ} (hd : ¬ IsSquare m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m} (hσ : σ ≠ AlgEquiv.refl)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    P + galoisPointEquiv E σ P ∈ (ratToQuadPointHom E m).range := by
  change P + galoisPointEquiv E σ P ∈ Set.range (ratToQuadPointHom E m)
  rw [range_ratToQuadPointHom E hd hσ, Set.mem_ofPred_eq, map_add, galoisPointEquiv_apply_apply,
    add_comm]

private lemma sub_galoisPointEquiv_antiFixed (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m)
    (P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    galoisPointEquiv E σ (P - galoisPointEquiv E σ P) = -(P - galoisPointEquiv E σ P) := by
  rw [map_sub, galoisPointEquiv_apply_apply]
  abel

/-- **Serf's Mordell–Weil rank additivity**: for any elliptic curve `E` over `ℚ` in
characteristic-`≠ 2` normal form and any squarefree integer `m > 1`, the `ℤ`-rank of
`E(ℚ(√m))` equals the sum of the `ℤ`-ranks of `E(ℚ)` and `(shortQuadTwist E m)(ℚ)`. -/
theorem rank_baseChange_ratSqrtSubfield_eq_add (E : WeierstrassCurve ℚ)
    [E.IsCharNeTwoNF] [E.IsElliptic] {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) :
    Module.finrank ℤ (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point =
      Module.finrank ℤ E.toAffine.Point +
        Module.finrank ℤ (shortQuadTwist E (m : ℚ)).toAffine.Point := by
  have hd : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm hsq
  have : NumberField (Real.ratSqrtSubfield m) := numberField_ratSqrtSubfield hd
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEllTwist : (shortQuadTwist E (m : ℚ)).IsElliptic := isElliptic_shortQuadTwist E hmQ
  have hFinE : Module.Finite ℤ E.toAffine.Point := inferInstance
  have hFinEm : Module.Finite ℤ (shortQuadTwist E (m : ℚ)).toAffine.Point :=
    @Affine.moduleFinite_point_of_numberField ℚ _ _ _ (shortQuadTwist E (m : ℚ)).toAffine hEllTwist
  have hFinEK : Module.Finite ℤ (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
    inferInstance
  let σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m := ratSqrtConjAlgEquiv hd
  have hσ : σ ≠ AlgEquiv.refl := ratSqrtConjAlgEquiv_ne_refl hd
  let eFix : E.toAffine.Point ≃+ (ratToQuadPointHom E m).range :=
    addEquivRangeOfInjective (ratToQuadPointHom E m) (ratToQuadPointHom_injective E m)
  let eAnti := antiFixedPointAddEquiv E hm hsq hσ
  let valAntiHom :
      {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
        galoisPointEquiv E σ P = -P} →+
      (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
    { toFun P := P.1
      map_zero' := coe_antiFixedPoint_zero E σ
      map_add' P Q := coe_antiFixedPoint_add E σ P Q }
  let Φ : E.toAffine.Point × (shortQuadTwist E (m : ℚ)).toAffine.Point →+
      (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point :=
    (ratToQuadPointHom E m).comp (AddMonoidHom.fst _ _) +
      (valAntiHom.comp eAnti.symm.toAddMonoidHom).comp (AddMonoidHom.snd _ _)
  let ψ₁ : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point →+ E.toAffine.Point :=
    eFix.symm.toAddMonoidHom.comp
      { toFun P := ⟨P + galoisPointEquiv E σ P, add_galoisPointEquiv_mem_range E hd hσ P⟩
        map_zero' := Subtype.ext <| by
          change (0 : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) +
            galoisPointEquiv E σ 0 = 0
          simp
        map_add' P Q := Subtype.ext <| by
          change (P + Q) + galoisPointEquiv E σ (P + Q) =
            (P + galoisPointEquiv E σ P) + (Q + galoisPointEquiv E σ Q)
          rw [map_add]
          abel }
  let ψ₂ : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point →+
      (shortQuadTwist E (m : ℚ)).toAffine.Point :=
    eAnti.toAddMonoidHom.comp
      { toFun P := ⟨P - galoisPointEquiv E σ P, sub_galoisPointEquiv_antiFixed E σ P⟩
        map_zero' := Subtype.ext <| by
          change (0 : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) -
            galoisPointEquiv E σ 0 = 0
          simp
        map_add' P Q := Subtype.ext <| by
          change (P + Q) - galoisPointEquiv E σ (P + Q) =
            (P - galoisPointEquiv E σ P) + (Q - galoisPointEquiv E σ Q)
          rw [map_add]
          abel }
  let Ψ : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point →+
      E.toAffine.Point × (shortQuadTwist E (m : ℚ)).toAffine.Point :=
    ψ₁.prod ψ₂
  have hΦΨ : Φ.comp Ψ = (2 : ℤ) • AddMonoidHom.id _ := by
    ext P
    have h1 : ratToQuadPointHom E m (ψ₁ P) = P + galoisPointEquiv E σ P := by
      change (eFix (eFix.symm ⟨P + galoisPointEquiv E σ P, _⟩)).1 = _
      rw [eFix.apply_symm_apply]
    have h2 : (eAnti.symm (ψ₂ P)).1 = P - galoisPointEquiv E σ P := by
      change (eAnti.symm (eAnti ⟨P - galoisPointEquiv E σ P, _⟩)).1 = _
      rw [eAnti.symm_apply_apply]
    change ratToQuadPointHom E m (ψ₁ P) + (eAnti.symm (ψ₂ P)).1 = (2 : ℤ) • P
    rw [h1, h2, two_zsmul]
    abel
  have hΨΦ : Ψ.comp Φ = (2 : ℤ) • AddMonoidHom.id _ := by
    ext ⟨Q₁, Q₂⟩
    · change ψ₁ (ratToQuadPointHom E m Q₁ + (eAnti.symm Q₂).1) = (2 : ℤ) • Q₁
      apply ratToQuadPointHom_injective E m
      have h1 : ratToQuadPointHom E m
          (ψ₁ (ratToQuadPointHom E m Q₁ + (eAnti.symm Q₂).1)) =
          (ratToQuadPointHom E m Q₁ + (eAnti.symm Q₂).1) +
            galoisPointEquiv E σ (ratToQuadPointHom E m Q₁ + (eAnti.symm Q₂).1) := by
        change (eFix (eFix.symm ⟨_, _⟩)).1 = _
        rw [eFix.apply_symm_apply]
      rw [h1, map_add, galoisPointEquiv_ratToQuadPointHom, (eAnti.symm Q₂).2, map_zsmul, two_zsmul]
      abel
    · change ψ₂ (ratToQuadPointHom E m Q₁ + (eAnti.symm Q₂).1) = (2 : ℤ) • Q₂
      apply eAnti.symm.injective
      apply Subtype.ext
      have h2 : (eAnti.symm (ψ₂ (ratToQuadPointHom E m Q₁ + (eAnti.symm Q₂).1))).1 =
          (ratToQuadPointHom E m Q₁ + (eAnti.symm Q₂).1) -
            galoisPointEquiv E σ (ratToQuadPointHom E m Q₁ + (eAnti.symm Q₂).1) := by
        change (eAnti.symm (eAnti ⟨_, _⟩)).1 = _
        rw [eAnti.symm_apply_apply]
      rw [h2, map_add, galoisPointEquiv_ratToQuadPointHom, (eAnti.symm Q₂).2, map_zsmul,
        coe_antiFixedPoint_zsmul, two_zsmul]
      abel
  have hle₁ := finrank_le_of_comp_eq_zsmul Ψ Φ (by decide : (2 : ℤ) ≠ 0) hΦΨ
  have hle₂ := finrank_le_of_comp_eq_zsmul Φ Ψ (by decide : (2 : ℤ) ≠ 0) hΨΦ
  rw [← finrank_prod_int]
  exact le_antisymm hle₁ hle₂

end RankAdditivity

/-! ### Section 4: Kwon's torsion quotient embedding and `4`-torsion consequence -/

section KwonTorsion

/-- A generator `σ` of `Gal(ℚ(√m) / ℚ)` for squarefree `m > 1` is nontrivial. -/
theorem ne_refl_of_zpowers_eq_top_ratSqrtSubfield {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) :
    σ ≠ AlgEquiv.refl := by
  have hd : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm hsq
  rw [eq_ratSqrtConjAlgEquiv_of_zpowers_eq_top hd hσ]
  exact ratSqrtConjAlgEquiv_ne_refl hd

private noncomputable def kwonAntiFixedSubHom (E : WeierstrassCurve ℚ) {m : ℕ}
    (σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m) :
    (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point →+
      {R : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point //
        galoisPointEquiv E σ R = -R} where
  toFun P := ⟨P - galoisPointEquiv E σ P, sub_galoisPointEquiv_antiFixed E σ P⟩
  map_zero' := Subtype.ext <| by
    change (0 : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) -
      galoisPointEquiv E σ 0 = 0
    rw [map_zero, sub_zero]
  map_add' P Q := Subtype.ext <| by
    change (P + Q) - galoisPointEquiv E σ (P + Q) =
      (P - galoisPointEquiv E σ P) + (Q - galoisPointEquiv E σ Q)
    rw [map_add]
    abel

private noncomputable def kwonPointHom (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) :
    (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point →+
      (shortQuadTwist E (m : ℚ)).toAffine.Point :=
  (antiFixedPointAddEquiv E hm hsq
    (ne_refl_of_zpowers_eq_top_ratSqrtSubfield hm hsq hσ)).toAddMonoidHom.comp
    (kwonAntiFixedSubHom E σ)

/-- For any torsion point `P` in `T(E, ℚ(√m))`, the anti-fixed difference `P - σ(P)` transported
along `antiFixedPointAddEquiv` is a torsion point of `(shortQuadTwist E m)(ℚ)`. -/
theorem isOfFinAddOrder_antiFixedPointAddEquiv_sub (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤)
    (P : AddCommGroup.torsion (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    IsOfFinAddOrder
      (antiFixedPointAddEquiv E hm hsq
        (ne_refl_of_zpowers_eq_top_ratSqrtSubfield hm hsq hσ)
        ⟨P.1 - galoisPointEquiv E σ P.1, by
          rw [map_sub, galoisPointEquiv_apply_apply]; abel⟩) :=
  AddCommGroup.le_comap_torsion (kwonPointHom E hm hsq hσ) P.2

private noncomputable def kwonTorsionLiftHom (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) :
    AddCommGroup.torsion (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point →+
      AddCommGroup.torsion (shortQuadTwist E (m : ℚ)).toAffine.Point where
  toFun P := ⟨kwonPointHom E hm hsq hσ P.1,
    AddCommGroup.le_comap_torsion (kwonPointHom E hm hsq hσ) P.2⟩
  map_zero' := Subtype.ext (map_zero (kwonPointHom E hm hsq hσ))
  map_add' P Q := Subtype.ext (map_add (kwonPointHom E hm hsq hσ) P.1 Q.1)

private lemma range_ratToQuadTorsionHom_le_ker_kwonTorsionLiftHom (E : WeierstrassCurve ℚ)
    [E.IsCharNeTwoNF] {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) :
    (ratToQuadTorsionHom E m).range ≤ (kwonTorsionLiftHom E hm hsq hσ).ker := by
  rintro P ⟨Q, rfl⟩
  rw [AddMonoidHom.mem_ker]
  apply Subtype.ext
  change kwonPointHom E hm hsq hσ (ratToQuadPointHom E m Q.1) = 0
  rw [kwonPointHom, AddMonoidHom.comp_apply]
  suffices h0 : kwonAntiFixedSubHom E σ (ratToQuadPointHom E m Q.1) = 0 by
    rw [h0, map_zero]
  apply Subtype.ext
  change ratToQuadPointHom E m Q.1 - galoisPointEquiv E σ (ratToQuadPointHom E m Q.1) = 0
  rw [galoisPointEquiv_ratToQuadPointHom, sub_self]

/-- **Kwon's torsion quotient homomorphism**: for a Weierstrass curve `E` over `ℚ` in
characteristic-`≠ 2` normal form, squarefree `m > 1`, and generator `σ` of
`Gal(ℚ(√m) / ℚ)`, the group homomorphism `T(E, ℚ(√m)) / T(E, ℚ) →+ T(E^m, ℚ)` sending the
coset of `P` to `P - σ(P)` transported along `antiFixedPointAddEquiv`. -/
noncomputable def kwonTorsionQuotHom (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) :
    (AddCommGroup.torsion (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point ⧸
      (ratToQuadTorsionHom E m).range) →+
      AddCommGroup.torsion (shortQuadTwist E (m : ℚ)).toAffine.Point :=
  QuotientAddGroup.lift (ratToQuadTorsionHom E m).range (kwonTorsionLiftHom E hm hsq hσ)
    (range_ratToQuadTorsionHom_le_ker_kwonTorsionLiftHom E hm hsq hσ)

/-- Evaluation of `kwonTorsionQuotHom` on the coset `QuotientAddGroup.mk P`, expressed as an
element of `AddCommGroup.torsion (shortQuadTwist E m).toAffine.Point`. -/
@[simp, grind =]
theorem kwonTorsionQuotHom_mk (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤)
    (P : AddCommGroup.torsion (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    kwonTorsionQuotHom E hm hsq hσ (QuotientAddGroup.mk P) =
      ⟨antiFixedPointAddEquiv E hm hsq
        (ne_refl_of_zpowers_eq_top_ratSqrtSubfield hm hsq hσ)
        ⟨P.1 - galoisPointEquiv E σ P.1, by
          rw [map_sub, galoisPointEquiv_apply_apply]; abel⟩,
        isOfFinAddOrder_antiFixedPointAddEquiv_sub E hm hsq hσ P⟩ := by
  rfl

/-- Underlying point in `(shortQuadTwist E m).toAffine.Point` of
`kwonTorsionQuotHom E hm hsq hσ (QuotientAddGroup.mk P)`. -/
theorem coe_kwonTorsionQuotHom_mk (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤)
    (P : AddCommGroup.torsion (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point) :
    (kwonTorsionQuotHom E hm hsq hσ (QuotientAddGroup.mk P) :
      (shortQuadTwist E (m : ℚ)).toAffine.Point) =
      antiFixedPointAddEquiv E hm hsq
        (ne_refl_of_zpowers_eq_top_ratSqrtSubfield hm hsq hσ)
        ⟨P.1 - galoisPointEquiv E σ P.1, by
          rw [map_sub, galoisPointEquiv_apply_apply]; abel⟩ := by
  rfl

/-- **Kwon's torsion quotient embedding**: the group homomorphism
`kwonTorsionQuotHom : T(E, ℚ(√m)) / T(E, ℚ) →+ T(E^m, ℚ)` sending `P̃` to `P - σ(P)` is
injective. -/
theorem kwonTorsionQuotHom_injective (E : WeierstrassCurve ℚ) [E.IsCharNeTwoNF]
    {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    {σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m}
    (hσ : Subgroup.zpowers σ = ⊤) :
    Function.Injective (kwonTorsionQuotHom E hm hsq hσ) := by
  have hd : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm hsq
  have hσ' : σ ≠ AlgEquiv.refl := ne_refl_of_zpowers_eq_top_ratSqrtSubfield hm hsq hσ
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro q hq
  induction q using QuotientAddGroup.induction_on with
  | H P =>
    rw [AddMonoidHom.mem_ker] at hq
    have hval : (kwonTorsionQuotHom E hm hsq hσ (QuotientAddGroup.mk P) :
        (shortQuadTwist E (m : ℚ)).toAffine.Point) = 0 :=
      congrArg Subtype.val hq
    rw [coe_kwonTorsionQuotHom_mk] at hval
    have hsub_zero := (antiFixedPointAddEquiv E hm hsq hσ').injective
      (hval.trans (map_zero _).symm)
    have hsub_val : P.1 - galoisPointEquiv E σ P.1 = 0 := congrArg Subtype.val hsub_zero
    have hfix : galoisPointEquiv E σ P.1 = P.1 := (sub_eq_zero.mp hsub_val).symm
    have hmem : P.1 ∈ Set.range (ratToQuadPointHom E m) := by
      rw [range_ratToQuadPointHom E hd hσ']
      exact hfix
    obtain ⟨Q, hQ⟩ := hmem
    have hQtor : IsOfFinAddOrder Q := by
      obtain ⟨k, hk_pos, hkP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp P.2
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk_pos, ?_⟩
      apply ratToQuadPointHom_injective E m
      rw [map_nsmul, hQ, hkP, map_zero]
    exact (QuotientAddGroup.eq_zero_iff P).mpr ⟨⟨Q, hQtor⟩, Subtype.ext hQ⟩

/-- If every torsion point of `E(ℚ)` and of `(shortQuadTwist E m)(ℚ)` is annihilated by `2`, then
every torsion point of `E(ℚ(√m))` is annihilated by `4`. -/
theorem four_nsmul_eq_zero_of_torsion_ratSqrtSubfield (E : WeierstrassCurve ℚ)
    [E.IsCharNeTwoNF] {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    (hE : ∀ Q : E.toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0)
    (hEm : ∀ Q : (shortQuadTwist E (m : ℚ)).toAffine.Point, IsOfFinAddOrder Q → 2 • Q = 0)
    {P : (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point}
    (hP : IsOfFinAddOrder P) :
    4 • P = 0 := by
  have hd : ¬ IsSquare m := not_isSquare_of_one_lt_of_squarefree hm hsq
  let σ : Real.ratSqrtSubfield m ≃ₐ[ℚ] Real.ratSqrtSubfield m := ratSqrtConjAlgEquiv hd
  have hσ : Subgroup.zpowers σ = ⊤ := zpowers_ratSqrtConjAlgEquiv_eq_top hd
  let Pt : AddCommGroup.torsion (E.baseChange (Real.ratSqrtSubfield m)).toAffine.Point := ⟨P, hP⟩
  let Im := kwonTorsionQuotHom E hm hsq hσ (QuotientAddGroup.mk Pt)
  have hIm2 : 2 • Im = 0 := Subtype.ext (hEm Im.1 Im.2)
  have hquot2 : kwonTorsionQuotHom E hm hsq hσ (QuotientAddGroup.mk (2 • Pt)) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, map_nsmul]
    exact hIm2
  have hmk0 : QuotientAddGroup.mk (s := (ratToQuadTorsionHom E m).range) (2 • Pt) = 0 :=
    kwonTorsionQuotHom_injective E hm hsq hσ (hquot2.trans (map_zero _).symm)
  obtain ⟨Qt, hQt⟩ := (QuotientAddGroup.eq_zero_iff (2 • Pt)).mp hmk0
  have h2P : ratToQuadPointHom E m Qt.1 = 2 • P := congrArg Subtype.val hQt
  have h2Q : 2 • Qt.1 = 0 := hE Qt.1 Qt.2
  calc 4 • P = (2 * 2) • P := by norm_num
    _ = 2 • (2 • P) := mul_nsmul' P 2 2
    _ = 2 • ratToQuadPointHom E m Qt.1 := by rw [← h2P]
    _ = ratToQuadPointHom E m (2 • Qt.1) := (map_nsmul _ _ _).symm
    _ = 0 := by rw [h2Q, map_zero]

end KwonTorsion

end Papers.arxiv_1412_3258

end
