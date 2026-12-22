/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, Kevin Walker, "The centre
   of the extended Haagerup subfactor has 22 simple objects", arXiv:1404.3955 (v1),
   https://arxiv.org/abs/1404.3955. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Int.Basic

/-!
# Ostrik $d$-numbers and divisibility of algebraic integers

Section 1 of Morrison and Walker (arXiv:1404.3955v1) constrains the dimension of a simple object
of the centre of a fusion 2-category in two ways: it divides the global dimension "as an algebraic
integer" (Fact 1), and it is a "$d$-number in the sense of Ostrik" (Fact 2). This module defines
both notions for elements of a field `K`.

The paper recalls the second notion as follows: "an algebraic integer with minimal polynomial
`p(x) = ∑ i ≤ n, aᵢ xⁱ` is a $d$-number if `a₀ⁱ` divides `a_{n-i}ⁿ` for each `i`".

## Main definitions

* `IsOstrikDNumber x`: `x` is an Ostrik $d$-number.
* `AlgIntDvd x y`: `x` divides `y` as an algebraic integer.

## Main results

* `algIntDvd_iff_div`: for `x ≠ 0`, `x` divides `y` as an algebraic integer if and only if `x`
  and `y / x` are algebraic integers.
* `isOstrikDNumber_intCast`: every rational integer is an Ostrik $d$-number.
* `isOstrikDNumber_iff_of_quadratic`, `isOstrikDNumber_iff_of_cubic`: the $d$-number condition
  for algebraic integers of degree 2 and 3, in terms of the coefficients of the minimal
  polynomial. The cubic case is the one needed for the extended Haagerup subfactor in Section 3.
* `minpoly_int_eq_of_irreducible_monic`, `irreducible_int_of_monic_of_irreducible_rat`: tools to
  identify the minimal polynomial over `ℤ`.
-/

public section

namespace Papers.arxiv_1404_3955

open Polynomial

section Definitions

variable {K : Type*} [Field K]

/-- An element `x` of a field `K` is an **Ostrik $d$-number** if it is an algebraic integer and,
writing its minimal polynomial over `ℤ` as `∑ i ≤ n, aᵢ Tⁱ` with `aₙ = 1`, the integer `a₀ⁱ`
divides `a_{n-i}ⁿ` for each `i ≤ n` (Section 1, after Fact 2). -/
def IsOstrikDNumber (x : K) : Prop :=
  IsIntegral ℤ x ∧
  ∀ i : ℕ, i ≤ (minpoly ℤ x).natDegree →
    ((minpoly ℤ x).coeff 0) ^ i ∣
      ((minpoly ℤ x).coeff ((minpoly ℤ x).natDegree - i)) ^ (minpoly ℤ x).natDegree

/-- `x` **divides `y` as an algebraic integer** if `x` is an algebraic integer and `y = x * q`
for some algebraic integer `q` (the notion of divisibility in Fact 1). -/
def AlgIntDvd (x y : K) : Prop :=
  IsIntegral ℤ x ∧ ∃ q : K, IsIntegral ℤ q ∧ x * q = y

lemma algIntDvd_iff (x y : K) :
    AlgIntDvd x y ↔ IsIntegral ℤ x ∧ ∃ q : K, IsIntegral ℤ q ∧ x * q = y := Iff.rfl

end Definitions

section BasicProperties

variable {K : Type*} [Field K]

/-- If `x` divides `y` as an algebraic integer, then `x` is an algebraic integer. -/
lemma AlgIntDvd.isIntegral_left {x y : K} (h : AlgIntDvd x y) : IsIntegral ℤ x :=
  h.left

/-- If `x` divides `y` as an algebraic integer, then `y` is an algebraic integer. -/
lemma AlgIntDvd.isIntegral_right {x y : K} (h : AlgIntDvd x y) : IsIntegral ℤ y := by
  rcases h with ⟨hx, q, hq, rfl⟩
  exact hx.mul hq

/-- A divisor of a nonzero element is nonzero. -/
lemma AlgIntDvd.ne_zero_of_right_ne_zero {x y : K} (h : AlgIntDvd x y) (hy : y ≠ 0) :
    x ≠ 0 := by
  rcases h with ⟨_, q, _, hxq⟩
  rintro rfl
  rw [zero_mul] at hxq
  exact hy hxq.symm

/-- For `x ≠ 0`, `x` divides `y` as an algebraic integer if and only if both `x` and the quotient
`y / x` are algebraic integers. This is the form checked in the computations of Section 3. -/
lemma algIntDvd_iff_div {x y : K} (hx : x ≠ 0) :
    AlgIntDvd x y ↔ IsIntegral ℤ x ∧ IsIntegral ℤ (y / x) := by
  constructor
  · rintro ⟨hix, q, hiq, rfl⟩
    rw [mul_div_cancel_left₀ q hx]
    exact ⟨hix, hiq⟩
  · rintro ⟨hix, hid⟩
    exact ⟨hix, y / x, hid, mul_div_cancel₀ y hx⟩

/-- An algebraic integer divides itself. -/
lemma algIntDvd_refl {x : K} (hx : IsIntegral ℤ x) : AlgIntDvd x x :=
  ⟨hx, 1, isIntegral_one, mul_one x⟩

/-- `1` divides every algebraic integer. -/
lemma algIntDvd_one_left {y : K} (hy : IsIntegral ℤ y) : AlgIntDvd (1 : K) y :=
  ⟨isIntegral_one, y, hy, one_mul y⟩

/-- Divisibility as algebraic integers is invariant under homomorphisms of fields. -/
lemma algIntDvd_map_iff {L : Type*} [Field L] (f : K →+* L) {x y : K} (hx : x ≠ 0) :
    AlgIntDvd (f x) (f y) ↔ AlgIntDvd x y := by
  have hfx : f x ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors f f.injective (mem_nonZeroDivisors_of_ne_zero hx)
  rw [algIntDvd_iff_div hfx, algIntDvd_iff_div hx, ← map_div₀]
  have hint : ∀ z : K, IsIntegral ℤ (f z) ↔ IsIntegral ℤ z := fun z =>
    isIntegral_algHom_iff (f.toIntAlgHom) f.injective
  rw [hint x, hint (y / x)]

/-- Every rational integer `a` is an Ostrik $d$-number: its minimal polynomial is `T - a`, and
the condition reads `1 ∣ 1` and `a ∣ a`. -/
lemma isOstrikDNumber_intCast [CharZero K] (a : ℤ) : IsOstrikDNumber (a : K) := by
  refine ⟨isIntegral_intCast a, ?_⟩
  have hmin : minpoly ℤ (a : K) = X - C a :=
    minpoly.eq_X_sub_C_of_algebraMap_inj a Int.cast_injective
  rw [hmin, natDegree_X_sub_C]
  intro i hi
  interval_cases i <;> simp

/-- A monic irreducible integer polynomial with root `x` is the minimal polynomial of `x` over
`ℤ`. -/
lemma minpoly_int_eq_of_irreducible_monic [CharZero K] {x : K} {p : ℤ[X]}
    (hmon : p.Monic) (hirr : Irreducible p) (hroot : aeval x p = 0) :
    minpoly ℤ x = p := by
  have hx : IsIntegral ℤ x := ⟨p, hmon, hroot⟩
  -- The minimal polynomial divides `p` and is not a unit, so it is associated to `p`.
  have hdvd : minpoly ℤ x ∣ p := minpoly.isIntegrallyClosed_dvd hx hroot
  rcases hirr.dvd_iff.mp hdvd with hunit | hassoc
  · exact absurd hunit (minpoly.irreducible hx).not_isUnit
  · exact eq_of_monic_of_associated (minpoly.monic hx) hmon hassoc.symm

/-- An algebraic integer `x` with minimal polynomial `T² + a₁ T + a₀` is an Ostrik $d$-number if
and only if `a₀ ∣ a₁²`. The conditions for `i = 0` and `i = 2` hold trivially. -/
lemma isOstrikDNumber_iff_of_quadratic {x : K} {a₀ a₁ : ℤ}
    (hmin : minpoly ℤ x = X ^ 2 + C a₁ * X + C a₀) (hx : IsIntegral ℤ x) :
    IsOstrikDNumber x ↔ a₀ ∣ a₁ ^ 2 := by
  unfold IsOstrikDNumber
  have hdeg : (X ^ 2 + C a₁ * X + C a₀ : ℤ[X]).natDegree = 2 := by
    compute_degree!
  have hc0 : (X ^ 2 + C a₁ * X + C a₀ : ℤ[X]).coeff 0 = a₀ := by
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  have hc1 : (X ^ 2 + C a₁ * X + C a₀ : ℤ[X]).coeff 1 = a₁ := by
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  rw [hmin, hdeg]
  constructor
  · intro h
    -- The condition for `i = 1`.
    have h1 := h.right 1 (by omega)
    rwa [show 2 - 1 = 1 from rfl, hc0, hc1, pow_one] at h1
  · intro hdvd
    refine ⟨hx, fun i hi => ?_⟩
    interval_cases i
    · simp
    · rw [show 2 - 1 = 1 from rfl, hc0, hc1, pow_one]; exact hdvd
    · simp

/-- An algebraic integer `x` with minimal polynomial `T³ + a₂ T² + a₁ T + a₀` is an Ostrik
$d$-number if and only if `a₀ ∣ a₂³` and `a₀² ∣ a₁³`. The conditions for `i = 0` and `i = 3` hold
trivially. -/
lemma isOstrikDNumber_iff_of_cubic {x : K} {a₀ a₁ a₂ : ℤ}
    (hmin : minpoly ℤ x = X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) (hx : IsIntegral ℤ x) :
    IsOstrikDNumber x ↔ a₀ ∣ a₂ ^ 3 ∧ a₀ ^ 2 ∣ a₁ ^ 3 := by
  unfold IsOstrikDNumber
  have hdeg : (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℤ[X]).natDegree = 3 := by
    compute_degree!
  have hc0 : (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℤ[X]).coeff 0 = a₀ := by
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  have hc1 : (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℤ[X]).coeff 1 = a₁ := by
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  have hc2 : (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℤ[X]).coeff 2 = a₂ := by
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]; norm_num
  rw [hmin, hdeg]
  constructor
  · intro h
    -- The conditions for `i = 1` and `i = 2`.
    have h1 := h.right 1 (by omega)
    have h2 := h.right 2 (by omega)
    rw [show 3 - 1 = 2 from rfl, hc0, hc2, pow_one] at h1
    rw [show 3 - 2 = 1 from rfl, hc0, hc1] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hx, fun i hi => ?_⟩
    interval_cases i
    · simp
    · rw [show 3 - 1 = 2 from rfl, hc0, hc2, pow_one]; exact h1
    · rw [show 3 - 2 = 1 from rfl, hc0, hc1]; exact h2
    · simp

/-- A monic integer polynomial that is irreducible over `ℚ` is irreducible over `ℤ` (Gauss's
lemma). -/
lemma irreducible_int_of_monic_of_irreducible_rat {p : ℤ[X]} (hmon : p.Monic)
    (hirr : Irreducible (p.map (Int.castRingHom ℚ))) : Irreducible p :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mpr hirr

/-- The minimal polynomial over `ℤ` is invariant under homomorphisms of fields. -/
lemma minpoly_int_map {L : Type*} [Field L]
    (f : K →+* L) (x : K) : minpoly ℤ (f x) = minpoly ℤ x :=
  minpoly.algHom_eq f.toIntAlgHom f.injective x

/-- Being an Ostrik $d$-number is invariant under homomorphisms of fields. -/
lemma isOstrikDNumber_map_iff {L : Type*} [Field L]
    (f : K →+* L) (x : K) : IsOstrikDNumber (f x) ↔ IsOstrikDNumber x := by
  unfold IsOstrikDNumber
  have hint : IsIntegral ℤ (f x) ↔ IsIntegral ℤ x :=
    isIntegral_algHom_iff f.toIntAlgHom f.injective
  rw [minpoly_int_map f x, hint]

end BasicProperties

end Papers.arxiv_1404_3955
