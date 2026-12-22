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

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_1404_3955.OstrikDNumber

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The cubic field $\mathbb{Q}(\eta_1) \subset \mathbb{Q}(\zeta_{13})$ and exact arithmetic in it

Section 3 of Morrison and Walker (arXiv:1404.3955v1) computes with the dimensions of the objects
of the extended Haagerup fusion categories and with their global dimension. All of these numbers
lie in the cyclic cubic field $K = \mathbb{Q}(\eta_1) \subset \mathbb{Q}(\zeta_{13})$, where
$\zeta_{13} = \exp(2\pi i/13)$ and

* $\eta_0 = \zeta_{13} + \zeta_{13}^{5} + \zeta_{13}^{8} + \zeta_{13}^{12}$,
* $\eta_1 = \zeta_{13}^{2} + \zeta_{13}^{3} + \zeta_{13}^{10} + \zeta_{13}^{11}$,
* $\eta_2 = \zeta_{13}^{4} + \zeta_{13}^{6} + \zeta_{13}^{7} + \zeta_{13}^{9}$

are the three Gaussian periods of length four. They are permuted cyclically by the Galois group
of $K$ and satisfy $\eta_0 + \eta_1 + \eta_2 = -1$.

## Contents

* **Gaussian periods.** The multiplication table
  $\eta_1^2 = 2 - 2\eta_1 - \eta_2$, $\eta_1\eta_2 = -1 + \eta_2$,
  $\eta_2^2 = 3 + \eta_1 - \eta_2$ (`η1_mul_η1`, `η1_mul_η2`, `η2_mul_η2`), the minimal polynomial
  $T^3 + T^2 - 4T + 1$ of $\eta_1$ (`minpoly_int_η1`), and the linear independence of
  $1, \eta_1, \eta_2$ over $\mathbb{Q}$ (`cubic_rat_linindep`).
* **Exact arithmetic.** The type `CubicInt` of formal combinations $a + b\eta_1 + c\eta_2$ with
  $a, b, c \in \mathbb{Z}$ is a commutative ring whose multiplication is given by the table above,
  and `CubicInt.toComplexHom` embeds it in $\mathbb{C}$ with image $\mathbb{Z}[\eta_1, \eta_2]$.
  The operations are ordinary computable functions on triples of integers, so identities between
  explicit elements can be checked by evaluation (`decide`).
* **Galois action.** The generator $\sigma : \eta_0 \mapsto \eta_1 \mapsto \eta_2 \mapsto \eta_0$
  of the Galois group acts on `CubicInt` (`CubicInt.sigmaHom`), and the trace `CubicInt.tr`, the
  second elementary symmetric function `CubicInt.e2` and the norm `CubicInt.norm` of the three
  conjugates $x, \sigma x, \sigma^2 x$ are integers.
* **Characteristic polynomial.** Every $x$ is a root of
  $T^3 - \operatorname{tr}(x) T^2 + e_2(x) T - \operatorname{N}(x)$ (`CubicInt.aeval_charPoly`),
  and this is the minimal polynomial of $x$ unless $x$ is a rational integer
  (`CubicInt.minpoly_int_eq_charPoly`), because $K$ has prime degree 3 over $\mathbb{Q}$.

The module `CubicIntegers13` proves that $\mathbb{Z}[\eta_1, \eta_2]$ is the full ring of integers
of $K$, and `OstrikCriterion13` uses this to decide the algebraic conditions that Section 3 imposes
on the columns of a decomposition.
-/

public section

namespace Papers.arxiv_1404_3955

open Polynomial

/-! ### Gaussian periods -/

section GaussianPeriods

/-- The primitive 13th root of unity `ζ₁₃ = exp(2πi / 13)`. -/
noncomputable def ζ13 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 13)

/-- `ζ₁₃` is a primitive 13th root of unity. -/
lemma ζ13_isPrimitiveRoot : IsPrimitiveRoot ζ13 13 := by
  simpa [ζ13] using Complex.isPrimitiveRoot_exp 13 (by norm_num)

/-- `ζ₁₃ ^ 13 = 1`. -/
lemma ζ13_pow_13 : ζ13 ^ 13 = 1 := ζ13_isPrimitiveRoot.pow_eq_one

/-- The thirteen 13th roots of unity sum to zero. -/
lemma ζ13_sum_zero :
    1 + ζ13 + ζ13 ^ 2 + ζ13 ^ 3 + ζ13 ^ 4 + ζ13 ^ 5 + ζ13 ^ 6 +
      ζ13 ^ 7 + ζ13 ^ 8 + ζ13 ^ 9 + ζ13 ^ 10 + ζ13 ^ 11 + ζ13 ^ 12 = 0 := by
  have hmul : (ζ13 - 1) *
      (1 + ζ13 + ζ13 ^ 2 + ζ13 ^ 3 + ζ13 ^ 4 + ζ13 ^ 5 + ζ13 ^ 6 +
        ζ13 ^ 7 + ζ13 ^ 8 + ζ13 ^ 9 + ζ13 ^ 10 + ζ13 ^ 11 + ζ13 ^ 12) = 0 := by
    linear_combination ζ13_pow_13
  have hne : ζ13 - 1 ≠ 0 := sub_ne_zero.mpr (ζ13_isPrimitiveRoot.ne_one (by norm_num))
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- The Gaussian period `η₀ = ζ₁₃ + ζ₁₃⁵ + ζ₁₃⁸ + ζ₁₃¹²`. -/
noncomputable def η0 : ℂ := ζ13 + ζ13 ^ 5 + ζ13 ^ 8 + ζ13 ^ 12

/-- The Gaussian period `η₁ = ζ₁₃² + ζ₁₃³ + ζ₁₃¹⁰ + ζ₁₃¹¹`. -/
noncomputable def η1 : ℂ := ζ13 ^ 2 + ζ13 ^ 3 + ζ13 ^ 10 + ζ13 ^ 11

/-- The Gaussian period `η₂ = ζ₁₃⁴ + ζ₁₃⁶ + ζ₁₃⁷ + ζ₁₃⁹`. -/
noncomputable def η2 : ℂ := ζ13 ^ 4 + ζ13 ^ 6 + ζ13 ^ 7 + ζ13 ^ 9

/-- The three Gaussian periods sum to `-1`, so `η₀ = -1 - η₁ - η₂` lies in the span of
`1, η₁, η₂`. -/
lemma η0_add_η1_add_η2 : η0 + η1 + η2 = -1 := by
  unfold η0 η1 η2
  linear_combination ζ13_sum_zero

/-! The multiplication table of the periods. Each product is expanded in powers of `ζ₁₃` and
reduced with `ζ₁₃ ^ 13 = 1` and `1 + ζ₁₃ + ⋯ + ζ₁₃ ^ 12 = 0`; the coefficients of these two
relations are recorded in the `linear_combination` certificates. -/

/-- `η₁² = 2 - 2 η₁ - η₂`. -/
lemma η1_mul_η1 : η1 * η1 = 2 - 2 * η1 - η2 := by
  unfold η1 η2
  have h13 : ζ13 ^ 13 - 1 = 0 := sub_eq_zero.mpr ζ13_pow_13
  linear_combination
    (4 + 2 * ζ13 + ζ13 ^ 7 + 2 * ζ13 ^ 8 + ζ13 ^ 9) * h13 + 2 * ζ13_sum_zero

/-- `η₁ η₂ = -1 + η₂`. -/
lemma η1_mul_η2 : η1 * η2 = -1 + η2 := by
  unfold η1 η2
  have h13 : ζ13 ^ 13 - 1 = 0 := sub_eq_zero.mpr ζ13_pow_13
  linear_combination
    (ζ13 + ζ13 ^ 2 + ζ13 ^ 3 + 2 * ζ13 ^ 4 + ζ13 ^ 5 + ζ13 ^ 6 + ζ13 ^ 7) * h13 + ζ13_sum_zero

/-- `η₂² = 3 + η₁ - η₂`. -/
lemma η2_mul_η2 : η2 * η2 = 3 + η1 - η2 := by
  unfold η1 η2
  have h13 : ζ13 ^ 13 - 1 = 0 := sub_eq_zero.mpr ζ13_pow_13
  linear_combination
    (4 + ζ13 + 2 * ζ13 ^ 2 + 2 * ζ13 ^ 3 + ζ13 ^ 5) * h13 + ζ13_sum_zero

/-- `η₁` is a root of `T³ + T² - 4T + 1`. -/
lemma η1_cubic : η1 ^ 3 + η1 ^ 2 - 4 * η1 + 1 = 0 := by
  linear_combination (η1 - 1) * η1_mul_η1 - η1_mul_η2

/-- `η₂ = 2 - 2 η₁ - η₁²`, so `ℚ(η₁)` contains `η₂`. -/
lemma η2_eq_poly_η1 : η2 = 2 - 2 * η1 - η1 ^ 2 := by
  linear_combination η1_mul_η1

end GaussianPeriods

/-! ### The minimal polynomial of `η₁` -/

section MinimalPolynomial

/-- The cubic `T³ + T² - 4T + 1 ∈ ℤ[T]`, the minimal polynomial of `η₁` (and of `η₀`, `η₂`). -/
noncomputable def cubicPoly13 : ℤ[X] := X ^ 3 + X ^ 2 - C 4 * X + 1

/-- `T³ + T² - 4T + 1` is monic. -/
lemma cubicPoly13_monic : cubicPoly13.Monic := by
  unfold cubicPoly13
  monicity!

/-- `T³ + T² - 4T + 1` has degree 3. -/
lemma cubicPoly13_natDegree : cubicPoly13.natDegree = 3 := by
  unfold cubicPoly13
  compute_degree!

/-- `η₁` is a root of `cubicPoly13`. -/
lemma cubicPoly13_aeval_η1 : aeval η1 cubicPoly13 = 0 := by
  unfold cubicPoly13
  simp only [map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C]
  norm_num
  exact η1_cubic

/-- `η₁` is an algebraic integer. -/
lemma η1_isIntegral : IsIntegral ℤ η1 :=
  ⟨cubicPoly13, cubicPoly13_monic, cubicPoly13_aeval_η1⟩

/-- `T³ + T² - 4T + 1` has no integer root: a root `r` satisfies `r (r² + r - 4) = -1`, so
`r = ±1`, and neither is a root. -/
lemma cubicPoly13_roots : cubicPoly13.roots = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  have hroot : r ^ 3 + r ^ 2 - 4 * r + 1 = 0 := by
    simpa [cubicPoly13] using ((mem_roots cubicPoly13_monic.ne_zero).mp hr).eq_zero
  have hunit : IsUnit r := isUnit_of_dvd_one ⟨-(r ^ 2 + r - 4), by linear_combination hroot⟩
  rcases Int.isUnit_iff.mp hunit with rfl | rfl <;> norm_num at hroot

/-- `T³ + T² - 4T + 1` is irreducible over `ℤ`: a monic cubic without roots is irreducible. -/
lemma cubicPoly13_irreducible : Irreducible cubicPoly13 :=
  (cubicPoly13_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [cubicPoly13_natDegree]; norm_num) cubicPoly13_natDegree.le).mpr cubicPoly13_roots

/-- The minimal polynomial of `η₁` over `ℤ` is `T³ + T² - 4T + 1`. -/
lemma minpoly_int_η1 : minpoly ℤ η1 = cubicPoly13 :=
  minpoly_int_eq_of_irreducible_monic cubicPoly13_monic cubicPoly13_irreducible
    cubicPoly13_aeval_η1

/-- The minimal polynomial of `η₁` over `ℚ` is `T³ + T² - 4T + 1`. -/
lemma minpoly_rat_η1 : minpoly ℚ η1 = cubicPoly13.map (algebraMap ℤ ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ η1_isIntegral, minpoly_int_η1]

/-- `η₁` has degree 3 over `ℚ`. -/
lemma natDegree_minpoly_rat_η1 : (minpoly ℚ η1).natDegree = 3 := by
  rw [minpoly_rat_η1, cubicPoly13_monic.natDegree_map, cubicPoly13_natDegree]

/-- `1, η₁, η₁²` are linearly independent over `ℚ`: a rational polynomial of degree at most 2
vanishing at `η₁` is divisible by the minimal polynomial of `η₁`, which has degree 3. -/
lemma cubic_rat_linindep_pow {r₀ r₁ r₂ : ℚ}
    (h : (r₀ : ℂ) + (r₁ : ℂ) * η1 + (r₂ : ℂ) * η1 ^ 2 = 0) :
    r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 0 := by
  let q : ℚ[X] := C r₀ + C r₁ * X + C r₂ * X ^ 2
  have hroot : aeval η1 q = 0 := by
    simpa [q, map_add, map_mul, map_pow, aeval_C, aeval_X] using h
  have hq0 : q = 0 := by
    by_contra hne
    have hle : (minpoly ℚ η1).natDegree ≤ q.natDegree :=
      natDegree_le_of_dvd (minpoly.dvd ℚ η1 hroot) hne
    have hqdeg : q.natDegree ≤ 2 := by
      unfold q
      compute_degree!
    have h3 := natDegree_minpoly_rat_η1
    omega
  have hc0 : q.coeff 0 = 0 := by rw [hq0]; simp
  have hc1 : q.coeff 1 = 0 := by rw [hq0]; simp
  have hc2 : q.coeff 2 = 0 := by rw [hq0]; simp
  simp only [q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at hc0 hc1 hc2
  norm_num at hc0 hc1 hc2
  exact ⟨hc0, hc1, hc2⟩

/-- `1, η₁, η₂` are linearly independent over `ℚ`, hence form a `ℚ`-basis of the cubic field
`ℚ(η₁)`. -/
lemma cubic_rat_linindep {u v w : ℚ}
    (h : (u : ℂ) + (v : ℂ) * η1 + (w : ℂ) * η2 = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  -- Rewrite in the basis `1, η₁, η₁²` using `η₂ = 2 - 2 η₁ - η₁²`.
  have h' : ((u + 2 * w : ℚ) : ℂ) + ((v - 2 * w : ℚ) : ℂ) * η1 + ((-w : ℚ) : ℂ) * η1 ^ 2 = 0 := by
    push_cast
    linear_combination h - (w : ℂ) * η2_eq_poly_η1
  obtain ⟨h0, h1, h2⟩ := cubic_rat_linindep_pow h'
  obtain rfl : w = 0 := neg_eq_zero.mp h2
  simp only [mul_zero, add_zero, sub_zero] at h0 h1
  exact ⟨h0, h1, rfl⟩

end MinimalPolynomial

/-! ### The ring `ℤ[η₁, η₂]` in coordinates -/

/-- An element `a + b η₁ + c η₂` of `ℤ[η₁, η₂]`, recorded by its integer coordinates in the
basis `1, η₁, η₂`. -/
@[ext]
structure CubicInt where
  /-- The coefficient of `1`. -/
  a : ℤ
  /-- The coefficient of `η₁`. -/
  b : ℤ
  /-- The coefficient of `η₂`. -/
  c : ℤ
  deriving Repr

/-- Equality in `CubicInt` is decided coordinate by coordinate. Unlike a derived instance, this one
is exposed to other modules, so `decide` can evaluate it there. -/
instance : DecidableEq CubicInt := fun x y =>
  decidable_of_iff (x.a = y.a ∧ x.b = y.b ∧ x.c = y.c) CubicInt.ext_iff.symm

namespace CubicInt

/-! #### Operations

The functions `add`, `smul`, `mul`, `sigma`, `tr`, `e2` and `norm` are exposed, and the ring
structure below is built directly on them, because they are evaluated by the kernel in the
`decide` and `rfl` certificates of the later modules. -/

/-- Coordinatewise addition. This is `x + y`; see `CubicInt.add_eq`. -/
@[expose]
def add (x y : CubicInt) : CubicInt :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩

/-- Multiplication by an integer. This is `k • x`; see `CubicInt.smul_eq`. -/
@[expose]
def smul (k : ℤ) (x : CubicInt) : CubicInt :=
  ⟨k * x.a, k * x.b, k * x.c⟩

/-- Multiplication, read off from the table `η₁² = 2 - 2 η₁ - η₂`, `η₁ η₂ = -1 + η₂`,
`η₂² = 3 + η₁ - η₂`. This is `x * y`; see `CubicInt.mul_eq`. -/
@[expose]
def mul (x y : CubicInt) : CubicInt :=
  ⟨x.a * y.a + 2 * (x.b * y.b) - (x.b * y.c + x.c * y.b) + 3 * (x.c * y.c),
   x.a * y.b + x.b * y.a - 2 * (x.b * y.b) + x.c * y.c,
   x.a * y.c + x.c * y.a - x.b * y.b + (x.b * y.c + x.c * y.b) - x.c * y.c⟩

/-- The generator `σ : η₀ ↦ η₁ ↦ η₂ ↦ η₀` of the Galois group of `ℚ(η₁)` over `ℚ`. Since
`η₀ = -1 - η₁ - η₂`, it sends `a + b η₁ + c η₂` to `(a - c) - c η₁ + (b - c) η₂`. -/
@[expose]
def sigma (x : CubicInt) : CubicInt :=
  ⟨x.a - x.c, -x.c, x.b - x.c⟩

/-- The trace `x + σ(x) + σ²(x) ∈ ℤ`; see `CubicInt.intCast_tr`. -/
@[expose]
def tr (x : CubicInt) : ℤ :=
  3 * x.a - x.b - x.c

/-- The second elementary symmetric function `x σ(x) + σ(x) σ²(x) + σ²(x) x ∈ ℤ` of the
conjugates of `x`; see `CubicInt.intCast_e2`. -/
@[expose]
def e2 (x : CubicInt) : ℤ :=
  let x2 := x.sigma
  let x3 := x2.sigma
  (x.mul x2).a + (x2.mul x3).a + (x3.mul x).a

/-- The norm `x σ(x) σ²(x) ∈ ℤ`; see `CubicInt.intCast_norm`. -/
@[expose]
def norm (x : CubicInt) : ℤ :=
  ((x.mul x.sigma).mul x.sigma.sigma).a

instance : Zero CubicInt := ⟨⟨0, 0, 0⟩⟩
instance : One CubicInt := ⟨⟨1, 0, 0⟩⟩
instance : Add CubicInt := ⟨add⟩
instance : Neg CubicInt := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub CubicInt := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul CubicInt := ⟨mul⟩
instance : NatCast CubicInt := ⟨fun n => ⟨n, 0, 0⟩⟩
instance : IntCast CubicInt := ⟨fun n => ⟨n, 0, 0⟩⟩
instance : SMul ℕ CubicInt := ⟨fun n x => smul n x⟩
instance : SMul ℤ CubicInt := ⟨smul⟩

/-- `0` is the triple `(0, 0, 0)`. -/
lemma zero_def : (0 : CubicInt) = ⟨0, 0, 0⟩ := rfl

/-- `1` is the triple `(1, 0, 0)`. -/
lemma one_def : (1 : CubicInt) = ⟨1, 0, 0⟩ := rfl

/-- Addition is coordinatewise. -/
lemma add_def (x y : CubicInt) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩ := rfl

/-- Negation is coordinatewise. -/
lemma neg_def (x : CubicInt) : -x = ⟨-x.a, -x.b, -x.c⟩ := rfl

/-- Subtraction is coordinatewise. -/
lemma sub_def (x y : CubicInt) : x - y = ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩ := rfl

/-- The coordinates of a product. -/
lemma mul_def (x y : CubicInt) : x * y =
    ⟨x.a * y.a + 2 * (x.b * y.b) - (x.b * y.c + x.c * y.b) + 3 * (x.c * y.c),
     x.a * y.b + x.b * y.a - 2 * (x.b * y.b) + x.c * y.c,
     x.a * y.c + x.c * y.a - x.b * y.b + (x.b * y.c + x.c * y.b) - x.c * y.c⟩ := rfl

/-- A natural number `n` is the triple `(n, 0, 0)`. -/
lemma natCast_def (n : ℕ) : (n : CubicInt) = ⟨n, 0, 0⟩ := rfl

/-- An integer `n` is the triple `(n, 0, 0)`. -/
lemma intCast_def (n : ℤ) : (n : CubicInt) = ⟨n, 0, 0⟩ := rfl

/-- Multiplication by a natural number is coordinatewise. -/
lemma nsmul_def (n : ℕ) (x : CubicInt) : n • x = ⟨n * x.a, n * x.b, n * x.c⟩ := rfl

/-- Multiplication by an integer is coordinatewise. -/
lemma zsmul_def (k : ℤ) (x : CubicInt) : k • x = ⟨k * x.a, k * x.b, k * x.c⟩ := rfl

/-- The function `CubicInt.add` is addition in the ring `CubicInt`. -/
lemma add_eq (x y : CubicInt) : x.add y = x + y := rfl

/-- The function `CubicInt.mul` is multiplication in the ring `CubicInt`. -/
lemma mul_eq (x y : CubicInt) : x.mul y = x * y := rfl

/-- The function `CubicInt.smul` is the action of `ℤ` on the ring `CubicInt`. -/
lemma smul_eq (k : ℤ) (x : CubicInt) : x.smul k = k • x := rfl

/-- `cubic_ring` proves an identity in `CubicInt` by unfolding the operations to coordinates and
checking each of the three coordinates with `ring`. -/
local macro "cubic_ring" : tactic =>
  `(tactic| (ext <;>
    simp only [zero_def, one_def, add_def, neg_def, sub_def, mul_def, natCast_def, intCast_def,
      nsmul_def, zsmul_def, CubicInt.add, CubicInt.smul, CubicInt.mul, CubicInt.sigma,
      CubicInt.tr, CubicInt.e2, CubicInt.norm, Int.negSucc_eq, Nat.cast_succ, Nat.cast_add,
      Nat.cast_one, Nat.cast_zero] <;>
    ring))

/-- `CubicInt` is a commutative ring: each axiom is a polynomial identity in the coordinates.
Instances are exposed, so `decide` can evaluate ring expressions in other modules. -/
instance : CommRing CubicInt where
  add := (· + ·)
  zero := 0
  neg := (-·)
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  natCast n := n
  intCast n := n
  nsmul := (· • ·)
  zsmul := (· • ·)
  add_assoc _ _ _ := by cubic_ring
  zero_add _ := by cubic_ring
  add_zero _ := by cubic_ring
  add_comm _ _ := by cubic_ring
  neg_add_cancel _ := by cubic_ring
  sub_eq_add_neg _ _ := by cubic_ring
  nsmul_zero _ := by cubic_ring
  nsmul_succ _ _ := by cubic_ring
  zsmul_zero' _ := by cubic_ring
  zsmul_succ' _ _ := by cubic_ring
  zsmul_neg' _ _ := by cubic_ring
  mul_assoc _ _ _ := by cubic_ring
  one_mul _ := by cubic_ring
  mul_one _ := by cubic_ring
  mul_comm _ _ := by cubic_ring
  left_distrib _ _ _ := by cubic_ring
  right_distrib _ _ _ := by cubic_ring
  zero_mul _ := by cubic_ring
  mul_zero _ := by cubic_ring
  natCast_zero := by cubic_ring
  natCast_succ _ := by cubic_ring
  intCast_ofNat _ := by cubic_ring
  intCast_negSucc _ := by cubic_ring

/-- Multiplying by an integer scales the coordinates. -/
lemma intCast_mul_eq (n : ℤ) (x : CubicInt) :
    (n : CubicInt) * x = ⟨n * x.a, n * x.b, n * x.c⟩ := by
  cubic_ring

/-- An integer `n` divides `x` in `CubicInt` if and only if it divides the three coordinates
of `x`. -/
theorem intCast_dvd_iff {n : ℤ} {x : CubicInt} :
    (n : CubicInt) ∣ x ↔ n ∣ x.a ∧ n ∣ x.b ∧ n ∣ x.c := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [intCast_mul_eq]
    exact ⟨dvd_mul_right n y.a, dvd_mul_right n y.b, dvd_mul_right n y.c⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    refine ⟨⟨a, b, c⟩, ?_⟩
    rw [intCast_mul_eq]
    ext <;> assumption

/-! #### The embedding into `ℂ` -/

/-- The complex number `a + b η₁ + c η₂` represented by `x = (a, b, c)`. -/
noncomputable def toComplex (x : CubicInt) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * η1 + (x.c : ℂ) * η2

/-- Unfolding lemma for `CubicInt.toComplex`. -/
lemma toComplex_def (x : CubicInt) :
    x.toComplex = (x.a : ℂ) + (x.b : ℂ) * η1 + (x.c : ℂ) * η2 := by
  unfold toComplex
  rfl

/-! The next five lemmas are stated for the underlying functions `add`, `mul`, `smul` and for
the literal triples of `0` and `1`, which is the form produced by the kernel certificates of the
later modules. The versions for the ring operations follow. -/

/-- `toComplex` is additive (stated for the function `CubicInt.add`). -/
lemma toComplex_add (x y : CubicInt) : (x.add y).toComplex = x.toComplex + y.toComplex := by
  simp only [add, toComplex, Int.cast_add]
  ring

/-- `toComplex` sends the triple `(0, 0, 0)` to `0`. -/
lemma toComplex_zero : (⟨0, 0, 0⟩ : CubicInt).toComplex = 0 := by
  simp [toComplex]

/-- `toComplex` sends the triple `(1, 0, 0)` to `1`. -/
lemma toComplex_one : (⟨1, 0, 0⟩ : CubicInt).toComplex = 1 := by
  simp [toComplex]

/-- `toComplex` commutes with multiplication by an integer (stated for the function
`CubicInt.smul`). -/
lemma toComplex_smul (k : ℤ) (x : CubicInt) : (x.smul k).toComplex = (k : ℂ) * x.toComplex := by
  simp only [smul, toComplex, Int.cast_mul]
  ring

/-- `toComplex` is multiplicative (stated for the function `CubicInt.mul`): this is the statement
that `CubicInt.mul` implements the multiplication table of the Gaussian periods. -/
lemma toComplex_mul (x y : CubicInt) : (x.mul y).toComplex = x.toComplex * y.toComplex := by
  simp only [mul, toComplex, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    -(x.b : ℂ) * (y.b : ℂ) * η1_mul_η1 -
    ((x.b : ℂ) * (y.c : ℂ) + (x.c : ℂ) * (y.b : ℂ)) * η1_mul_η2 -
    (x.c : ℂ) * (y.c : ℂ) * η2_mul_η2

/-- The embedding `a + b η₁ + c η₂ ↦ a + b η₁ + c η₂` of `CubicInt` into `ℂ`, as a ring
homomorphism. Its image is the subring `ℤ[η₁, η₂]`. -/
noncomputable def toComplexHom : CubicInt →+* ℂ where
  toFun := toComplex
  map_one' := toComplex_one
  map_mul' := toComplex_mul
  map_zero' := toComplex_zero
  map_add' := toComplex_add

/-- The ring homomorphism `toComplexHom` is the function `toComplex`. -/
@[simp]
lemma toComplexHom_apply (x : CubicInt) : toComplexHom x = x.toComplex := by
  unfold toComplexHom
  rfl

/-- `toComplex` sends `0` to `0`. -/
@[simp]
lemma toComplex_zero' : (0 : CubicInt).toComplex = 0 := toComplex_zero

/-- `toComplex` sends `1` to `1`. -/
@[simp]
lemma toComplex_one' : (1 : CubicInt).toComplex = 1 := toComplex_one

/-- `toComplex` is additive. -/
@[simp]
lemma toComplex_add' (x y : CubicInt) : (x + y).toComplex = x.toComplex + y.toComplex :=
  toComplex_add x y

/-- `toComplex` is multiplicative. -/
@[simp]
lemma toComplex_mul' (x y : CubicInt) : (x * y).toComplex = x.toComplex * y.toComplex :=
  toComplex_mul x y

/-- `toComplex` commutes with negation. -/
@[simp]
lemma toComplex_neg (x : CubicInt) : (-x).toComplex = -x.toComplex :=
  map_neg toComplexHom x

/-- `toComplex` commutes with subtraction. -/
@[simp]
lemma toComplex_sub (x y : CubicInt) : (x - y).toComplex = x.toComplex - y.toComplex :=
  map_sub toComplexHom x y

/-- `toComplex` commutes with powers. -/
@[simp]
lemma toComplex_pow (x : CubicInt) (n : ℕ) : (x ^ n).toComplex = x.toComplex ^ n :=
  map_pow toComplexHom x n

/-- `toComplex` sends a natural number to itself. -/
@[simp]
lemma toComplex_natCast (n : ℕ) : (n : CubicInt).toComplex = n :=
  map_natCast toComplexHom n

/-- `toComplex` sends an integer to itself. -/
@[simp]
lemma toComplex_intCast (n : ℤ) : (n : CubicInt).toComplex = n :=
  map_intCast toComplexHom n

/-- `toComplex` sends a numeral to itself. -/
@[simp]
lemma toComplex_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : CubicInt).toComplex = OfNat.ofNat n :=
  map_ofNat toComplexHom n

/-- `toComplex` commutes with multiplication by an integer. -/
lemma toComplex_zsmul (k : ℤ) (x : CubicInt) : (k • x).toComplex = k * x.toComplex :=
  toComplex_smul k x

/-- `toComplex` commutes with finite sums. -/
lemma toComplex_sum {ι : Type*} (s : Finset ι) (f : ι → CubicInt) :
    (∑ i ∈ s, f i).toComplex = ∑ i ∈ s, (f i).toComplex :=
  map_sum toComplexHom f s

/-- `toComplex` commutes with finite products. -/
lemma toComplex_prod {ι : Type*} (s : Finset ι) (f : ι → CubicInt) :
    (∏ i ∈ s, f i).toComplex = ∏ i ∈ s, (f i).toComplex :=
  map_prod toComplexHom f s

/-- `toComplex` commutes with the evaluation of integer polynomials. -/
lemma aeval_toComplex (x : CubicInt) (p : ℤ[X]) :
    aeval x.toComplex p = (aeval x p).toComplex :=
  aeval_algHom_apply toComplexHom.toIntAlgHom x p

/-- The embedding of `CubicInt` into `ℂ` is injective, because `1, η₁, η₂` are linearly
independent over `ℚ`. -/
lemma toComplex_injective : Function.Injective CubicInt.toComplex := by
  intro x y h
  have h0 : ((x.a - y.a : ℚ) : ℂ) + ((x.b - y.b : ℚ) : ℂ) * η1 +
      ((x.c - y.c : ℚ) : ℂ) * η2 = 0 := by
    simp only [toComplex_def] at h
    push_cast
    linear_combination h
  obtain ⟨ha, hb, hc⟩ := cubic_rat_linindep h0
  ext
  · exact_mod_cast sub_eq_zero.mp ha
  · exact_mod_cast sub_eq_zero.mp hb
  · exact_mod_cast sub_eq_zero.mp hc

/-- Only `0` is sent to `0` by `toComplex`. -/
@[simp]
lemma toComplex_eq_zero_iff {x : CubicInt} : x.toComplex = 0 ↔ x = 0 :=
  ⟨fun h => toComplex_injective (h.trans toComplex_zero'.symm), fun h => by
    rw [h, toComplex_zero']⟩

/-- `CubicInt` is an integral domain, being a subring of `ℂ`. -/
instance : IsDomain CubicInt :=
  Function.Injective.isDomain toComplexHom toComplex_injective

/-! #### The Galois action -/

/-- The Galois automorphism `σ` as a ring endomorphism of `CubicInt`. -/
def sigmaHom : CubicInt →+* CubicInt where
  toFun := sigma
  map_one' := by cubic_ring
  map_mul' _ _ := by cubic_ring
  map_zero' := by cubic_ring
  map_add' _ _ := by cubic_ring

/-- The ring homomorphism `sigmaHom` is the function `sigma`. -/
@[simp]
lemma sigmaHom_apply (x : CubicInt) : sigmaHom x = x.sigma := by
  unfold sigmaHom
  rfl

/-- `σ` has order 3. -/
lemma sigma_sigma_sigma (x : CubicInt) : x.sigma.sigma.sigma = x := by
  cubic_ring

/-- `σ` is injective. -/
lemma sigma_injective : Function.Injective sigma := fun x y h => by
  rw [← x.sigma_sigma_sigma, ← y.sigma_sigma_sigma, h]

/-- A conjugate of a nonzero element is nonzero. -/
lemma sigma_ne_zero {x : CubicInt} (hx : x ≠ 0) : x.sigma ≠ 0 := fun h =>
  hx (sigma_injective (h.trans (map_zero sigmaHom).symm))

/-- The trace `x.tr` is the sum of the three conjugates of `x`. -/
lemma intCast_tr (x : CubicInt) : (x.tr : CubicInt) = x + x.sigma + x.sigma.sigma := by
  cubic_ring

/-- `x.e2` is the second elementary symmetric function of the three conjugates of `x`. -/
lemma intCast_e2 (x : CubicInt) :
    (x.e2 : CubicInt) = x * x.sigma + x.sigma * x.sigma.sigma + x.sigma.sigma * x := by
  cubic_ring

/-- The norm `x.norm` is the product of the three conjugates of `x`. -/
lemma intCast_norm (x : CubicInt) : (x.norm : CubicInt) = x * x.sigma * x.sigma.sigma := by
  cubic_ring

/-- The norm is multiplicative. -/
lemma norm_mul (x y : CubicInt) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, sigma, mul, mul_def]
  ring

/-- The norm of a nonzero element is nonzero. -/
lemma norm_ne_zero {x : CubicInt} (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro h
  have hprod := x.intCast_norm
  rw [h, Int.cast_zero] at hprod
  exact mul_ne_zero (mul_ne_zero hx (sigma_ne_zero hx)) (sigma_ne_zero (sigma_ne_zero hx))
    hprod.symm

/-- Divisibility by `x ≠ 0` can be tested after multiplying by the cofactor `σ(x) σ²(x)` of `x`
in its norm: `x ∣ y` if and only if the integer `N(x)` divides `y σ(x) σ²(x)`. Together with
`CubicInt.intCast_dvd_iff` this reduces divisibility in `CubicInt` to divisibility of
integers. -/
theorem dvd_iff_norm_dvd {x : CubicInt} (hx : x ≠ 0) (y : CubicInt) :
    x ∣ y ↔ (x.norm : CubicInt) ∣ y * (x.sigma * x.sigma.sigma) := by
  rw [intCast_norm, mul_assoc]
  exact (mul_dvd_mul_iff_right
    (mul_ne_zero (sigma_ne_zero hx) (sigma_ne_zero (sigma_ne_zero hx)))).symm

/-! #### The characteristic polynomial -/

/-- The characteristic polynomial `T³ - tr(x) T² + e₂(x) T - N(x) ∈ ℤ[T]` of `x`, whose roots
are the three conjugates of `x`. -/
noncomputable def charPoly (x : CubicInt) : ℤ[X] :=
  X ^ 3 + C (-x.tr) * X ^ 2 + C x.e2 * X + C (-x.norm)

/-- Unfolding lemma for `CubicInt.charPoly`. -/
lemma charPoly_def (x : CubicInt) :
    x.charPoly = X ^ 3 + C (-x.tr) * X ^ 2 + C x.e2 * X + C (-x.norm) := by
  unfold charPoly
  rfl

/-- The characteristic polynomial is monic. -/
lemma charPoly_monic (x : CubicInt) : x.charPoly.Monic := by
  unfold charPoly
  monicity!

/-- The characteristic polynomial has degree 3. -/
lemma charPoly_natDegree (x : CubicInt) : x.charPoly.natDegree = 3 := by
  unfold charPoly
  compute_degree!

/-- **Cayley-Hamilton** in `CubicInt`: `x` is a root of its characteristic polynomial
`(T - x)(T - σ(x))(T - σ²(x))`. -/
theorem aeval_charPoly (x : CubicInt) : aeval x x.charPoly = 0 := by
  simp only [charPoly, map_add, map_mul, map_pow, aeval_X, aeval_C]
  simp only [eq_intCast, Int.cast_neg]
  linear_combination -(x ^ 2) * x.intCast_tr + x * x.intCast_e2 - x.intCast_norm

/-- The complex number `x.toComplex` is a root of the characteristic polynomial of `x`. -/
lemma toComplex_aeval_charPoly (x : CubicInt) : aeval x.toComplex x.charPoly = 0 := by
  rw [aeval_toComplex, aeval_charPoly, toComplex_zero']

/-- Every element of `ℤ[η₁, η₂]` is an algebraic integer. -/
lemma toComplex_isIntegral (x : CubicInt) : IsIntegral ℤ x.toComplex :=
  ⟨x.charPoly, x.charPoly_monic, x.toComplex_aeval_charPoly⟩

end CubicInt

/-! ### The field `ℚ(η₁)` and minimal polynomials -/

section CubicField

/-- The cubic field `K = ℚ(η₁) ⊂ ℂ`. -/
noncomputable abbrev K13 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {η1}

/-- `η₁ ∈ K`. -/
lemma η1_mem_K13 : η1 ∈ K13 := IntermediateField.subset_adjoin ℚ {η1} (Set.mem_singleton η1)

/-- `η₂ ∈ K`, because `η₂ = 2 - 2 η₁ - η₁²`. -/
lemma η2_mem_K13 : η2 ∈ K13 := by
  rw [η2_eq_poly_η1]
  have h2 : (2 : ℂ) ∈ K13 := K13.algebraMap_mem (2 : ℚ)
  exact K13.sub_mem (K13.sub_mem h2 (K13.mul_mem h2 η1_mem_K13)) (K13.pow_mem η1_mem_K13 2)

/-- `[K : ℚ] = 3`. -/
lemma finrank_K13 : Module.finrank ℚ K13 = 3 := by
  rw [IntermediateField.adjoin.finrank η1_isIntegral.tower_top, natDegree_minpoly_rat_η1]

/-- `ℤ[η₁, η₂] ⊂ K`. -/
lemma CubicInt.toComplex_mem_K13 (x : CubicInt) : x.toComplex ∈ K13 :=
  K13.add_mem
    (K13.add_mem (intCast_mem K13 x.a) (K13.mul_mem (intCast_mem K13 x.b) η1_mem_K13))
    (K13.mul_mem (intCast_mem K13 x.c) η2_mem_K13)

/-- An element of `ℤ[η₁, η₂]` that is not a rational integer has degree 3 over `ℚ`: its degree
divides `[K : ℚ] = 3`, and degree 1 would make it rational, contradicting the linear
independence of `1, η₁, η₂`. -/
lemma CubicInt.natDegree_minpoly_rat (x : CubicInt) (hbc : x.b ≠ 0 ∨ x.c ≠ 0) :
    (minpoly ℚ x.toComplex).natDegree = 3 := by
  have hint : IsIntegral ℚ x.toComplex := x.toComplex_isIntegral.tower_top
  have hdvd : (minpoly ℚ x.toComplex).natDegree ∣ 3 := by
    have h := minpoly.degree_dvd (x := (⟨x.toComplex, x.toComplex_mem_K13⟩ : K13))
      (IntermediateField.isIntegral_iff.mpr hint)
    rwa [IntermediateField.minpoly_eq, finrank_K13] at h
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exfalso
    obtain ⟨q, hq⟩ := RingHom.mem_range.mp (minpoly.natDegree_eq_one_iff.mp h1)
    rw [eq_ratCast, toComplex_def] at hq
    have h0 : ((x.a - q : ℚ) : ℂ) + ((x.b : ℚ) : ℂ) * η1 + ((x.c : ℚ) : ℂ) * η2 = 0 := by
      push_cast
      linear_combination -hq
    obtain ⟨-, hb, hc⟩ := cubic_rat_linindep h0
    rcases hbc with h | h
    · exact h (by exact_mod_cast hb)
    · exact h (by exact_mod_cast hc)
  · exact h3

/-- The minimal polynomial over `ℤ` of an element `x` of `ℤ[η₁, η₂]` that is not a rational
integer is its characteristic polynomial `T³ - tr(x) T² + e₂(x) T - N(x)`. -/
theorem CubicInt.minpoly_int_eq_charPoly (x : CubicInt) (hbc : x.b ≠ 0 ∨ x.c ≠ 0) :
    minpoly ℤ x.toComplex = x.charPoly := by
  have hint := x.toComplex_isIntegral
  -- The minimal polynomial divides the characteristic polynomial, and both are monic cubics.
  have h3 : (minpoly ℤ x.toComplex).natDegree = 3 := by
    have h := x.natDegree_minpoly_rat hbc
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,
      (minpoly.monic hint).natDegree_map] at h
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) x.charPoly_monic
    (minpoly.isIntegrallyClosed_dvd hint x.toComplex_aeval_charPoly)
    (by rw [x.charPoly_natDegree]; exact h3.ge)).symm

end CubicField

end Papers.arxiv_1404_3955
