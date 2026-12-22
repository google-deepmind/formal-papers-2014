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

public import Papers.arxiv_1404_3955.CubicIntegers13

/-!
# A decidable test for the algebraic conditions of Section 3

In Section 3 of Morrison and Walker (arXiv:1404.3955v1) the global dimension of the extended
Haagerup fusion categories is the element
$$\mathcal{D} = 170 + 50\eta_1 - 125\eta_2$$
of the cubic field $\mathbb{Q}(\eta_1) \subset \mathbb{Q}(\zeta_{13})$, and a column of a
decomposition contributes an object of the centre of dimension $\mathcal{D} / x$, where
$x \in \mathbb{Z}[\eta_1, \eta_2]$ is determined by the column. Facts 2 and 3 of the paper
(Ostrik's $d$-number condition and integrality of the dimension) require that

* $x$ is an Ostrik $d$-number, and
* $x$ divides $\mathcal{D}$ as an algebraic integer.

This module defines a Boolean test `ehIsValidCubic x` on the integer coordinates of $x$ and proves
in `ehIsValidCubic_iff` that it holds exactly when these two conditions do. The kernel evaluates
the test on every candidate column in the search certificates of the later modules.

The test rests on the description of the cubic field in `CubicField13` and `CubicIntegers13`:

* the minimal polynomial of a non-rational $x$ is
  $T^3 - \operatorname{tr}(x) T^2 + e_2(x) T - \operatorname{N}(x)$, so the $d$-number condition
  reads $\operatorname{N}(x) \mid \operatorname{tr}(x)^3$ and
  $\operatorname{N}(x)^2 \mid e_2(x)^3$ (`isOstrikDNumber_iff_of_cubic`);
* since $\mathbb{Z}[\eta_1, \eta_2]$ is the ring of integers, $x$ divides $\mathcal{D}$ as an
  algebraic integer if and only if the integer $\operatorname{N}(x)$ divides each coordinate of
  $\mathcal{D}\,\sigma(x)\,\sigma^2(x)$ (`CubicInt.algIntDvd_toComplex_iff`,
  `CubicInt.dvd_iff_norm_dvd`).
-/

public section

namespace Papers.arxiv_1404_3955

open CubicInt

/-- The global dimension `𝒟 = 170 + 50 η₁ - 125 η₂` of the extended Haagerup fusion
categories. -/
@[expose]
def ehDimD : CubicInt := ⟨170, 50, -125⟩

/-- The global dimension is nonzero. -/
lemma ehDimD_ne_zero : ehDimD.toComplex ≠ 0 := fun h => by
  simpa [ehDimD, zero_def] using congrArg CubicInt.a (toComplex_eq_zero_iff.mp h)

/-- The Boolean test for "`x` is an Ostrik $d$-number dividing the global dimension `𝒟` as an
algebraic integer", in terms of the integer coordinates of `x`; see `ehIsValidCubic_iff`.

* If `x = a` is a rational integer, the test is `a ∣ 𝒟`, that is, `a` is nonzero and divides
  `170`, `50` and `-125` (every rational integer is a $d$-number).
* Otherwise the minimal polynomial of `x` is `T³ - tr(x) T² + e₂(x) T - N(x)`, the $d$-number
  condition is `N(x) ∣ tr(x)³` and `N(x)² ∣ e₂(x)³`, and `x ∣ 𝒟` holds when `N(x)` divides the
  three coordinates of `𝒟 σ(x) σ²(x)`. -/
@[expose]
def ehIsValidCubic (x : CubicInt) : Bool :=
  if x.b == 0 && x.c == 0 then
    x.a != 0 && (170 % x.a == 0) && (50 % x.a == 0) && ((-125) % x.a == 0)
  else
    let a0 := -x.norm
    let a1 := x.e2
    let a2 := -x.tr
    let nrm := x.norm
    if nrm == 0 then false
    else
      ((a2 ^ 3) % a0 == 0) &&
      ((a1 ^ 3) % (a0 ^ 2) == 0) &&
      let num := ehDimD.mul (x.sigma.mul x.sigma.sigma)
      (num.a % nrm == 0) && (num.b % nrm == 0) && (num.c % nrm == 0)

/-- On a rational integer `a` the test `ehIsValidCubic` checks that `a` divides the three
coordinates of `𝒟`. -/
private lemma ehIsValidCubic_intCast (a : ℤ) :
    ehIsValidCubic (a : CubicInt) = true ↔ a ∣ 170 ∧ a ∣ 50 ∧ a ∣ -125 := by
  have hbool : ehIsValidCubic ⟨a, 0, 0⟩ =
      (a != 0 && (170 % a == 0) && (50 % a == 0) && ((-125) % a == 0)) := by
    simp [ehIsValidCubic]
  rw [intCast_def, hbool]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, ← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩
    exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨⟨?_, h₁⟩, h₂⟩, h₃⟩
    rintro rfl
    exact absurd h₁ (by norm_num)

/-- On an element `x` that is not a rational integer the test `ehIsValidCubic` checks the two
divisibilities of the $d$-number condition and that `N(x)` divides the coordinates of
`𝒟 σ(x) σ²(x)`. -/
private lemma ehIsValidCubic_of_irrational {x : CubicInt} (hbc : x.b ≠ 0 ∨ x.c ≠ 0)
    (hN : x.norm ≠ 0) :
    ehIsValidCubic x =
      (((-x.tr) ^ 3 % (-x.norm) == 0) && (x.e2 ^ 3 % ((-x.norm) ^ 2) == 0) &&
        (((ehDimD * (x.sigma * x.sigma.sigma)).a % x.norm == 0) &&
          ((ehDimD * (x.sigma * x.sigma.sigma)).b % x.norm == 0) &&
          ((ehDimD * (x.sigma * x.sigma.sigma)).c % x.norm == 0))) := by
  have hcond : (x.b == 0 && x.c == 0) = false := by
    rcases hbc with h | h <;> simp [h]
  unfold ehIsValidCubic
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hN, mul_eq]

/-- **The test `ehIsValidCubic` is correct.** For `x ∈ ℤ[η₁, η₂]`, `ehIsValidCubic x = true` if
and only if `x` is an Ostrik $d$-number and divides the global dimension `𝒟` as an algebraic
integer. These are the conditions that Facts 2 and 3 of Section 1 impose on the dimension `𝒟 / x`
of a simple object of the centre. -/
theorem ehIsValidCubic_iff (x : CubicInt) :
    ehIsValidCubic x = true ↔
      IsOstrikDNumber x.toComplex ∧ AlgIntDvd x.toComplex ehDimD.toComplex := by
  rw [algIntDvd_toComplex_iff]
  by_cases hbc : x.b = 0 ∧ x.c = 0
  · -- `x = a` is a rational integer: it is a `d`-number, and `a ∣ 𝒟` is tested on coordinates.
    obtain ⟨a, b, c⟩ := x
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := hbc
    rw [← intCast_def, toComplex_intCast, ehIsValidCubic_intCast,
      and_iff_right (isOstrikDNumber_intCast a)]
    exact (intCast_dvd_iff (n := a) (x := ehDimD)).symm
  · -- Otherwise the minimal polynomial of `x` is its characteristic polynomial.
    have hbc' : x.b ≠ 0 ∨ x.c ≠ 0 := by tauto
    have hx : x ≠ 0 := by
      rintro rfl
      simp [zero_def] at hbc'
    have hOstrik : IsOstrikDNumber x.toComplex ↔
        -x.norm ∣ (-x.tr) ^ 3 ∧ (-x.norm) ^ 2 ∣ x.e2 ^ 3 :=
      isOstrikDNumber_iff_of_cubic ((x.minpoly_int_eq_charPoly hbc').trans x.charPoly_def)
        x.toComplex_isIntegral
    rw [ehIsValidCubic_of_irrational hbc' (norm_ne_zero hx), hOstrik, dvd_iff_norm_dvd hx,
      intCast_dvd_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, ← Int.dvd_iff_emod_eq_zero]
    exact ⟨fun ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ => ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩,
      fun ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ => ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩⟩

end Papers.arxiv_1404_3955
