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

public import Papers.arxiv_1404_3955.CubicField13

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# The ring of integers of $\mathbb{Q}(\eta_1)$ is $\mathbb{Z}[\eta_1, \eta_2]$

Section 3 of Morrison and Walker (arXiv:1404.3955v1) asks whether one element of the cubic field
$K = \mathbb{Q}(\eta_1) \subset \mathbb{Q}(\zeta_{13})$ divides another *as an algebraic integer*.
To decide such questions by integer arithmetic we need to know the ring of integers of $K$. This
module proves that it is $\mathbb{Z}[\eta_1, \eta_2]$, the image of `CubicInt`:

* `CubicInt.intCast_dvd_of_isIntegral_div`: if $x \in \mathbb{Z}[\eta_1, \eta_2]$, $n$ is a nonzero
  integer and $x / n$ is an algebraic integer, then $n$ divides $x$ in
  $\mathbb{Z}[\eta_1, \eta_2]$;
* `cubicRat_isIntegral_iff`: $u + v\eta_1 + w\eta_2$ with $u, v, w \in \mathbb{Q}$ is an algebraic
  integer if and only if $u, v, w \in \mathbb{Z}$;
* `CubicInt.algIntDvd_toComplex_iff`: for $x, y \in \mathbb{Z}[\eta_1, \eta_2]$, $x$ divides $y$
  as an algebraic integer if and only if $x$ divides $y$ in the ring `CubicInt`.

## Outline of the proof

Let $x \in \mathbb{Z}[\eta_1, \eta_2]$ and suppose that $z = x / n$ is an algebraic integer.

1. *Conjugates.* The conjugates $\sigma(x)/n$ and $\sigma^2(x)/n$ are again algebraic integers
   (`CubicInt.isIntegral_sigma_div`). Hence the trace and the norm of $z$ are rational numbers
   that are algebraic integers, that is, $n \mid \operatorname{tr}(x)$ and
   $n^3 \mid \operatorname{N}(x)$.
2. *Discriminant.* Applying the trace statement to $x$, $x\eta_1$ and $x\eta_2$ shows that $n$
   divides the image of the coordinate vector of $x$ under the Gram matrix of the trace form in
   the basis $1, \eta_1, \eta_2$,
   $$\begin{pmatrix} 3 & -1 & -1 \\ -1 & 9 & -4 \\ -1 & -4 & 9 \end{pmatrix},$$
   which has determinant $13^2$ and whose adjugate is divisible by $13$. Therefore $n$ divides
   $13x$, and $z = y / 13$ for some $y \in \mathbb{Z}[\eta_1, \eta_2]$
   (`CubicInt.dvd_thirteen_mul_of_isIntegral_div`).
3. *Eisenstein at 13.* The element $\pi = \eta_1 - 4$ is a root of the Eisenstein polynomial
   $T^3 + 13T^2 + 52T + 65$ and $\mathbb{Z}[\eta_1, \eta_2] = \mathbb{Z}[\pi]$. Write
   $y = r_0 + r_1\pi + r_2\pi^2$. The norm of $s + \pi t$ is congruent to $s^3$ modulo $13$ and
   $\operatorname{N}(\pi) = -65$, so the divisibility $13^3 \mid \operatorname{N}(\pi^k t)$ for an
   algebraic integer $\pi^k t / 13$ with $k \le 2$ forces $13$ to divide the constant term of $t$.
   Applying this three times gives $13 \mid r_0$, then $13 \mid r_1$, then $13 \mid r_2$
   (`CubicInt.dvd_thirteen_of_isIntegral_div`), so $z = y/13 \in \mathbb{Z}[\eta_1, \eta_2]$.
-/

public section

namespace Papers.arxiv_1404_3955

open Polynomial

namespace CubicInt

/-! ### Traces and norms of algebraic integers -/

/-- A rational number `a / n` that is an algebraic integer is an integer: `n ∣ a`. -/
private lemma int_dvd_of_isIntegral_div {a n : ℤ} (hn : n ≠ 0)
    (h : IsIntegral ℤ ((a : ℂ) / n)) : n ∣ a := by
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h' : IsIntegral ℤ (((a / n : ℚ) : ℚ) : ℂ) := by
    push_cast
    exact h
  have hq : IsIntegral ℤ ((a : ℚ) / n) :=
    (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.castHom ℂ).injective).mp h'
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  rw [eq_intCast] at hm
  refine ⟨m, ?_⟩
  have hm' : (a : ℚ) = n * m := by
    rw [hm]
    field_simp
  exact_mod_cast hm'

/-- **Conjugates of algebraic integers are algebraic integers.** If `x / n` is an algebraic
integer, so is `σ(x) / n`.

If `p ∈ ℤ[T]` is monic of degree `d` with `p(x / n) = 0`, then the integer polynomial
`q(T) = n ^ d * p(T / n)` vanishes at `x`. This is an identity in the ring `CubicInt`, so
applying the ring endomorphism `σ` gives `q(σ(x)) = 0`, that is, `p(σ(x) / n) = 0`. -/
theorem isIntegral_sigma_div {x : CubicInt} {n : ℤ} (hn : n ≠ 0)
    (h : IsIntegral ℤ (x.toComplex / n)) : IsIntegral ℤ (x.sigma.toComplex / n) := by
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  obtain ⟨p, hp, hpx⟩ := h
  have key : ∀ y : CubicInt,
      eval₂ (algebraMap ℤ ℂ) (y.toComplex / n) p = 0 ↔ aeval y (scaleRoots p n) = 0 := by
    intro y
    have hscale := scaleRoots_eval₂_mul (p := p) (algebraMap ℤ ℂ) (y.toComplex / n) n
    have hny : algebraMap ℤ ℂ n * (y.toComplex / n) = y.toComplex := by
      rw [eq_intCast]
      field_simp
    rw [hny] at hscale
    rw [← toComplex_eq_zero_iff, ← aeval_toComplex, aeval_def, hscale, mul_eq_zero,
      or_iff_right]
    exact pow_ne_zero _ (by rwa [eq_intCast])
  refine ⟨p, hp, (key x.sigma).mpr ?_⟩
  have hσ := aeval_algHom_apply sigmaHom.toIntAlgHom x (scaleRoots p n)
  rwa [(key x).mp hpx, map_zero, RingHom.toIntAlgHom_apply, sigmaHom_apply] at hσ

/-- If `x / n` is an algebraic integer then `n` divides the trace of `x`, because the trace of
`x / n` is a rational number and a sum of three algebraic integers. -/
theorem dvd_tr_of_isIntegral_div {x : CubicInt} {n : ℤ} (hn : n ≠ 0)
    (h : IsIntegral ℤ (x.toComplex / n)) : n ∣ x.tr := by
  have h₁ := isIntegral_sigma_div hn h
  have h₂ := isIntegral_sigma_div hn h₁
  refine int_dvd_of_isIntegral_div hn ?_
  have htr : (x.tr : ℂ) / n =
      x.toComplex / n + x.sigma.toComplex / n + x.sigma.sigma.toComplex / n := by
    rw [← toComplex_intCast x.tr, intCast_tr, toComplex_add', toComplex_add']
    ring
  rw [htr]
  exact (h.add h₁).add h₂

/-- If `x / n` is an algebraic integer then `n³` divides the norm of `x`, because the norm of
`x / n` is a rational number and a product of three algebraic integers. -/
theorem pow_three_dvd_norm_of_isIntegral_div {x : CubicInt} {n : ℤ} (hn : n ≠ 0)
    (h : IsIntegral ℤ (x.toComplex / n)) : n ^ 3 ∣ x.norm := by
  have h₁ := isIntegral_sigma_div hn h
  have h₂ := isIntegral_sigma_div hn h₁
  refine int_dvd_of_isIntegral_div (pow_ne_zero 3 hn) ?_
  have hnorm : (x.norm : ℂ) / (n ^ 3 : ℤ) =
      x.toComplex / n * (x.sigma.toComplex / n) * (x.sigma.sigma.toComplex / n) := by
    rw [← toComplex_intCast x.norm, intCast_norm, toComplex_mul', toComplex_mul', Int.cast_pow]
    ring
  rw [hnorm]
  exact (h.mul h₁).mul h₂

/-! ### The discriminant step -/

/-- If `x / n` is an algebraic integer then `n` divides `13 x`.

The traces of `x`, `x η₁` and `x η₂` are `3a - b - c`, `-a + 9b - 4c` and `-a - 4b + 9c` for
`x = a + b η₁ + c η₂`; all three are divisible by `n`. The Gram matrix of the trace form has
determinant `13²` and adjugate `13 * !![5, 1, 1; 1, 2, 1; 1, 1, 2]`, so the combinations below
recover `13 a`, `13 b` and `13 c`. -/
theorem dvd_thirteen_mul_of_isIntegral_div {x : CubicInt} {n : ℤ} (hn : n ≠ 0)
    (h : IsIntegral ℤ (x.toComplex / n)) : n ∣ 13 * x.a ∧ n ∣ 13 * x.b ∧ n ∣ 13 * x.c := by
  have htr : ∀ y : CubicInt, n ∣ (x * y).tr := fun y =>
    dvd_tr_of_isIntegral_div hn (by
      rw [toComplex_mul', mul_div_right_comm]
      exact h.mul y.toComplex_isIntegral)
  obtain ⟨t₀, h₀⟩ := htr 1
  obtain ⟨t₁, h₁⟩ := htr ⟨0, 1, 0⟩
  obtain ⟨t₂, h₂⟩ := htr ⟨0, 0, 1⟩
  simp only [tr, mul_def, one_def] at h₀ h₁ h₂
  exact ⟨⟨5 * t₀ + t₁ + t₂, by linear_combination 5 * h₀ + h₁ + h₂⟩,
    ⟨t₀ + 2 * t₁ + t₂, by linear_combination h₀ + 2 * h₁ + h₂⟩,
    ⟨t₀ + t₁ + 2 * t₂, by linear_combination h₀ + h₁ + 2 * h₂⟩⟩

/-! ### The Eisenstein step at 13 -/

/-- The element `π = η₁ - 4`, a root of the Eisenstein polynomial `T³ + 13 T² + 52 T + 65`. -/
private def π13 : CubicInt := ⟨-4, 1, 0⟩

/-- The constant term `r₀` of `x = r₀ + r₁ π + r₂ π²`, that is, the remainder of `x` on division
by `π`. -/
private def eisRem (x : CubicInt) : ℤ := x.a + 4 * x.b - 22 * x.c

/-- The quotient `r₁ + r₂ π` of `x = r₀ + r₁ π + r₂ π²` on division by `π`. -/
private def eisQuot (x : CubicInt) : CubicInt := ⟨x.b - 6 * x.c, -x.c, 0⟩

/-- Division with remainder by `π`. -/
private lemma eq_eisRem_add (x : CubicInt) : x = (eisRem x : CubicInt) + π13 * eisQuot x := by
  ext <;> simp only [eisRem, eisQuot, π13, add_def, mul_def, intCast_def] <;> ring

/-- Modulo 13 the norm of `x` is the cube of its remainder modulo `π`. This reflects the fact
that 13 is totally ramified in `ℚ(η₁)`, with `π` generating the prime above 13 up to a factor
prime to 13. -/
private lemma norm_eq_eisRem_pow_add (x : CubicInt) :
    x.norm = eisRem x ^ 3 + 13 *
      (-x.a ^ 2 * x.b + 5 * x.a ^ 2 * x.c - 4 * x.a * x.b ^ 2 + 41 * x.a * x.b * x.c
        - 112 * x.a * x.c ^ 2 - 5 * x.b ^ 3 + 81 * x.b ^ 2 * x.c - 446 * x.b * x.c ^ 2
        + 819 * x.c ^ 3) := by
  simp only [norm, sigma, mul, eisRem]
  ring

/-- **One step of the Eisenstein descent.** If `π ^ k * y / 13` is an algebraic integer, with
`k ≤ 2`, then 13 divides the remainder `r` of `y` modulo `π`, and `π ^ (k + 1) * y' / 13` is an
algebraic integer, where `y = r + π y'`.

Indeed `13³` divides `N(π ^ k y) = (-65) ^ k N(y)`, so `13 ∣ N(y)` as `k ≤ 2`, and
`N(y) ≡ r³` modulo 13. Then `π ^ (k + 1) y' / 13 = π ^ k y / 13 - (r / 13) π ^ k`. -/
private lemma eisenstein_step {k : ℕ} (hk : k ≤ 2) {y : CubicInt}
    (h : IsIntegral ℤ ((π13 ^ k * y).toComplex / 13)) :
    (13 : ℤ) ∣ eisRem y ∧ IsIntegral ℤ ((π13 ^ (k + 1) * eisQuot y).toComplex / 13) := by
  have hnorm : (13 : ℤ) ^ 3 ∣ (π13 ^ k).norm * y.norm := by
    rw [← norm_mul]
    exact pow_three_dvd_norm_of_isIntegral_div (by norm_num) (by exact_mod_cast h)
  have h13 : (13 : ℤ) ∣ y.norm := by
    have hπ : (π13 ^ k).norm = 1 ∨ (π13 ^ k).norm = -65 ∨ (π13 ^ k).norm = 4225 := by
      interval_cases k <;> decide
    rcases hπ with hπ | hπ | hπ <;> rw [hπ] at hnorm <;> norm_num at hnorm <;> omega
  have hrem : (13 : ℤ) ∣ eisRem y := by
    rw [norm_eq_eisRem_pow_add] at h13
    exact (Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_of_dvd_pow
      ((dvd_add_left (dvd_mul_right 13 _)).mp h13)
  refine ⟨hrem, ?_⟩
  obtain ⟨m, hm⟩ := hrem
  have hy : (π13 ^ k * y).toComplex =
      13 * ((m : CubicInt) * π13 ^ k).toComplex + (π13 ^ (k + 1) * eisQuot y).toComplex := by
    conv_lhs => rw [eq_eisRem_add y, hm]
    simp only [toComplex_mul', toComplex_add', toComplex_pow, toComplex_intCast]
    push_cast
    ring
  have hquot : (π13 ^ (k + 1) * eisQuot y).toComplex / 13 =
      (π13 ^ k * y).toComplex / 13 - ((m : CubicInt) * π13 ^ k).toComplex := by
    rw [hy]
    ring
  rw [hquot]
  exact h.sub (toComplex_isIntegral _)

/-- If `x / 13` is an algebraic integer then 13 divides `x`: three steps of the Eisenstein
descent show that 13 divides the coordinates `r₀`, `r₁`, `r₂` of `x = r₀ + r₁ π + r₂ π²`,
hence also its coordinates in the basis `1, η₁, η₂`. -/
theorem dvd_thirteen_of_isIntegral_div {x : CubicInt}
    (h : IsIntegral ℤ (x.toComplex / 13)) : (13 : ℤ) ∣ x.a ∧ (13 : ℤ) ∣ x.b ∧ (13 : ℤ) ∣ x.c := by
  obtain ⟨h₀, hx₁⟩ := eisenstein_step (k := 0) (by norm_num) (by rwa [pow_zero, one_mul])
  obtain ⟨h₁, hx₂⟩ := eisenstein_step (k := 1) (by norm_num) hx₁
  obtain ⟨h₂, -⟩ := eisenstein_step (k := 2) (by norm_num) hx₂
  simp only [eisRem, eisQuot] at h₀ h₁ h₂
  omega

/-! ### The ring of integers -/

/-- **The ring of integers of `ℚ(η₁)` is `ℤ[η₁, η₂]`.** If `x ∈ ℤ[η₁, η₂]`, `n` is a nonzero
integer and `x / n` is an algebraic integer, then `n` divides `x` in `ℤ[η₁, η₂]`, so that
`x / n ∈ ℤ[η₁, η₂]`. (Every element of `ℚ(η₁)` has the form `x / n`.) -/
theorem intCast_dvd_of_isIntegral_div {x : CubicInt} {n : ℤ} (hn : n ≠ 0)
    (h : IsIntegral ℤ (x.toComplex / n)) : (n : CubicInt) ∣ x := by
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  -- The discriminant step: `13 x = n y` for some `y`, so `x / n = y / 13`.
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := dvd_thirteen_mul_of_isIntegral_div hn h
  have h13 : IsIntegral ℤ ((⟨a, b, c⟩ : CubicInt).toComplex / 13) := by
    have haC : (13 : ℂ) * x.a = n * a := by exact_mod_cast ha
    have hbC : (13 : ℂ) * x.b = n * b := by exact_mod_cast hb
    have hcC : (13 : ℂ) * x.c = n * c := by exact_mod_cast hc
    have hxy : (⟨a, b, c⟩ : CubicInt).toComplex / 13 = x.toComplex / n := by
      rw [div_eq_div_iff (by norm_num) hnC]
      simp only [toComplex_def]
      linear_combination -haC - η1 * hbC - η2 * hcC
    rwa [hxy]
  -- The Eisenstein step: `y = 13 y'`, so `x = n y'`.
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := dvd_thirteen_of_isIntegral_div h13
  exact intCast_dvd_iff.mpr ⟨⟨a', by linarith⟩, ⟨b', by linarith⟩, ⟨c', by linarith⟩⟩

/-- For a nonzero integer `n`, the quotient `x / n` is an algebraic integer if and only if `n`
divides `x` in `ℤ[η₁, η₂]`. -/
theorem isIntegral_toComplex_div_iff {x : CubicInt} {n : ℤ} (hn : n ≠ 0) :
    IsIntegral ℤ (x.toComplex / n) ↔ (n : CubicInt) ∣ x := by
  refine ⟨intCast_dvd_of_isIntegral_div hn, ?_⟩
  rintro ⟨y, rfl⟩
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hy : ((n : CubicInt) * y).toComplex / n = y.toComplex := by
    rw [toComplex_mul', toComplex_intCast]
    field_simp
  rw [hy]
  exact y.toComplex_isIntegral

/-- **Divisibility of algebraic integers in `ℤ[η₁, η₂]`.** For `x, y ∈ ℤ[η₁, η₂]`, the number `x`
divides `y` as an algebraic integer if and only if `x` divides `y` in the ring `CubicInt`.

The quotient `q = y / x` equals `y σ(x) σ²(x) / N(x)`; if it is an algebraic integer then the
integer `N(x)` divides `y σ(x) σ²(x)` in `CubicInt`, and cancelling `σ(x) σ²(x)` gives
`x ∣ y`. -/
theorem algIntDvd_toComplex_iff (x y : CubicInt) :
    AlgIntDvd x.toComplex y.toComplex ↔ x ∣ y := by
  constructor
  · intro hdvd
    obtain ⟨-, q, hq, hxq⟩ := (algIntDvd_iff _ _).mp hdvd
    rcases eq_or_ne x 0 with rfl | hx
    · rw [toComplex_zero', zero_mul] at hxq
      rw [toComplex_eq_zero_iff.mp hxq.symm]
    · have hN : (x.norm : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (norm_ne_zero hx)
      have hq' : (y * (x.sigma * x.sigma.sigma)).toComplex / x.norm = q := by
        rw [div_eq_iff hN, ← toComplex_intCast x.norm, intCast_norm, toComplex_mul',
          toComplex_mul', toComplex_mul', toComplex_mul', ← hxq]
        ring
      rw [← hq'] at hq
      exact (dvd_iff_norm_dvd hx y).mpr (intCast_dvd_of_isIntegral_div (norm_ne_zero hx) hq)
  · rintro ⟨q, rfl⟩
    exact (algIntDvd_iff _ _).mpr ⟨x.toComplex_isIntegral, q.toComplex, q.toComplex_isIntegral,
      (toComplex_mul' x q).symm⟩

end CubicInt

/-- Any three rational numbers have a common denominator. -/
private lemma exists_common_denominator (u v w : ℚ) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ a b c : ℤ, u = a / n ∧ v = b / n ∧ w = c / n := by
  have hu : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hv : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
  have hw : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.den_nz
  have hu' : (u.num : ℚ) = u * u.den := (div_eq_iff hu).mp (Rat.num_div_den u)
  have hv' : (v.num : ℚ) = v * v.den := (div_eq_iff hv).mp (Rat.num_div_den v)
  have hw' : (w.num : ℚ) = w * w.den := (div_eq_iff hw).mp (Rat.num_div_den w)
  have hn : ((u.den * v.den * w.den : ℤ) : ℚ) ≠ 0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero hu hv) hw
  refine ⟨u.den * v.den * w.den, fun h0 => hn (by rw [h0, Int.cast_zero]),
    u.num * v.den * w.den, v.num * u.den * w.den, w.num * u.den * v.den,
    eq_div_of_mul_eq hn ?_, eq_div_of_mul_eq hn ?_, eq_div_of_mul_eq hn ?_⟩
  · push_cast
    rw [hu']
    ring
  · push_cast
    rw [hv']
    ring
  · push_cast
    rw [hw']
    ring

/-- **The ring of integers $\mathcal{O}_K = \mathbb{Z}[\eta_1, \eta_2]$ of
$K = \mathbb{Q}(\eta_1)$, in coordinates**: an element `u + v η₁ + w η₂` of `K`, with
`u, v, w : ℚ`, is an algebraic integer if and only if `u, v, w ∈ ℤ`. -/
theorem cubicRat_isIntegral_iff (u v w : ℚ) :
    IsIntegral ℤ ((u : ℂ) + (v : ℂ) * η1 + (w : ℂ) * η2) ↔
      ∃ x : CubicInt, (x.a : ℚ) = u ∧ (x.b : ℚ) = v ∧ (x.c : ℚ) = w := by
  constructor
  · intro h
    -- Write `u + v η₁ + w η₂ = x / n` with `x ∈ ℤ[η₁, η₂]` and `n` a common denominator.
    obtain ⟨n, hn, a, b, c, rfl, rfl, rfl⟩ := exists_common_denominator u v w
    have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hz : (⟨a, b, c⟩ : CubicInt).toComplex / n =
        (((a : ℚ) / n : ℚ) : ℂ) + (((b : ℚ) / n : ℚ) : ℂ) * η1 + (((c : ℚ) / n : ℚ) : ℂ) * η2 := by
      simp only [CubicInt.toComplex_def]
      push_cast
      ring
    rw [← hz] at h
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ :=
      CubicInt.intCast_dvd_iff.mp (CubicInt.intCast_dvd_of_isIntegral_div hn h)
    exact ⟨⟨a', b', c'⟩, eq_div_of_mul_eq hnQ (by push_cast; ring),
      eq_div_of_mul_eq hnQ (by push_cast; ring), eq_div_of_mul_eq hnQ (by push_cast; ring)⟩
  · rintro ⟨x, rfl, rfl, rfl⟩
    simpa [CubicInt.toComplex_def] using x.toComplex_isIntegral

end Papers.arxiv_1404_3955
