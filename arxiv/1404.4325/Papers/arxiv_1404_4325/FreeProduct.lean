module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei B. Rutkevich, "On the spectrum of
   the discrete $1d$ Schr\"odinger operator with an arbitrary even potential", arXiv:1404.4325
   (v1), https://arxiv.org/abs/1404.4325. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_1404_4325.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Free-Chain Spectrum and Trigonometric Product Identities

Complete proofs, under standard Lean axioms, of the trigonometric product identities used to
evaluate the free-potential eigenvalue difference product and of the free discrete chain
eigensystem and characteristic polynomial factorizations:

- Gradshteyn–Ryzhik sine product formula and full/half-range odd-denominator cosine products.
- Exact complex and real finite trigonometric product identity over the $2M + 1$ odd-index
  shifted angles, its specialization at $\alpha = 0$, its signed half-range factorization, and
  the free double product $\prod_{m=1}^M \prod_{n=1}^M (\mu_m - \nu_n) = 2^M (-1)^{M(M+1)/2}$.
- Free standing waves $\psi_l(j) = \sin(k_l j)$ on the full chain and half-chain, their parity
  properties, strict monotonicity of the free eigenvalues $\omega(k_l)$, eigenvector equations
  for the free full-chain and even/odd half-chain matrices, and exact characteristic polynomial
  factorizations over $\mathbb{R}$ and $\mathbb{C}$.

## Main declarations

- `sin_mul_eq_pow_mul_prod_sin_add`, `prod_range_cos_pi_mul_div_two_mul_add_one`,
  `prod_cos_pi_mul_div_two_mul_add_one`: sine and cosine finite-product identities.
- `prod_four_sin_sq_sub_eq_four_cos_sq_complex`, `prod_four_sin_sq_sub_eq_four_cos_sq`,
  `prod_four_sin_sq_sub_at_zero`, `prod_half_four_sin_sq_sub`,
  `free_eigenvalue_double_product_eq_prod_cos`, `free_eigenvalue_double_product`,
  `free_dispersion_double_product`: shifted sine-squared product identity and free double product.
- `freeStandingWave`, `freeHalfStandingWave`,
  `chainSchrodingerMatrix_zero_mulVec_freeStandingWave`, `freeStandingWave_ne_zero`,
  `isEvenState_freeStandingWave`, `isOddState_freeStandingWave`,
  `strictMono_realDispersion_unperturbedMomentum`,
  `evenHalfMatrix_two_mulVec_freeHalfStandingWave`,
  `oddHalfMatrix_two_mulVec_freeHalfStandingWave`, `charpoly_chainSchrodingerMatrix_zero_real`,
  `charpoly_evenHalfMatrix_two_real`, `charpoly_oddHalfMatrix_two_real`,
  `charpoly_evenHalfMatrix_two_complex`, `charpoly_oddHalfMatrix_two_complex`: free chain
  eigenvectors and characteristic polynomials.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1404.4325v1`):
- Eqs. (2.1)–(2.4): `freeStandingWave`,
  `chainSchrodingerMatrix_zero_mulVec_freeStandingWave`, `freeStandingWave_ne_zero`,
  `isEvenState_freeStandingWave`, `isOddState_freeStandingWave`,
  `strictMono_realDispersion_unperturbedMomentum`, `charpoly_evenHalfMatrix_two_complex`,
  `charpoly_oddHalfMatrix_two_complex`.
- Lemma A.1 / Eqs. (A.1)–(A.9) and Eq. (2.15):
  `prod_four_sin_sq_sub_eq_four_cos_sq_complex`,
  `prod_four_sin_sq_sub_eq_four_cos_sq`, `prod_four_sin_sq_sub_at_zero`,
  `prod_half_four_sin_sq_sub`, `free_eigenvalue_double_product_eq_prod_cos`,
  `sin_mul_eq_pow_mul_prod_sin_add`, `prod_range_cos_pi_mul_div_two_mul_add_one`,
  `prod_cos_pi_mul_div_two_mul_add_one`, `free_eigenvalue_double_product`,
  `free_dispersion_double_product`.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Polynomial

namespace Papers.arxiv_1404_4325

/-! ### 0. Polynomial Root-Product Factorization Helpers -/

private lemma monic_eq_prod_X_sub_C_of_roots {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
    {p : R[X]} {s : Finset ι} {f : ι → R}
    (hp : p.Monic) (hdeg : p.natDegree = s.card)
    (hinj : Set.InjOn f s) (hroot : ∀ i ∈ s, p.IsRoot (f i)) :
    p = ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i)) := by
  classical
  let q : R[X] := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
  have hq : q.Monic := Polynomial.monic_prod_X_sub_C f s
  have hq_img : q = ((s.image f).val.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    change ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i)) =
      ∏ a ∈ s.image f, (Polynomial.X - Polynomial.C a)
    exact (Finset.prod_image (f := fun a ↦ Polynomial.X - Polynomial.C a)
      (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm
  have hdvd : q ∣ p := by
    rw [hq_img, Multiset.prod_X_sub_C_dvd_iff_le_roots hp.ne_zero,
      Multiset.le_iff_subset (s.image f).nodup]
    intro a ha
    rw [Finset.mem_val, Finset.mem_image] at ha
    rcases ha with ⟨i, hi, rfl⟩
    exact (Polynomial.mem_roots hp.ne_zero).mpr (hroot i hi)
  have hq_deg : q.natDegree = s.card := by
    have h1 : q.natDegree = ∑ i ∈ s, (Polynomial.X - Polynomial.C (f i)).natDegree :=
      Polynomial.natDegree_prod_of_monic s (fun i ↦ Polynomial.X - Polynomial.C (f i))
        (fun i _ ↦ Polynomial.monic_X_sub_C (f i))
    simpa [Polynomial.natDegree_X_sub_C] using h1
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hq hp hdvd (by rw [hdeg, hq_deg])

private lemma complex_pow_sub_one_eq_prod_neg_exp {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    z ^ n - 1 =
      ∏ k ∈ Finset.range n,
        (z - Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)))) := by
  let f : ℕ → ℂ := fun k ↦
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)))
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_monic : (Polynomial.X ^ n - 1 : ℂ[X]).Monic := by
    simpa only [map_one] using Polynomial.monic_X_pow_sub_C (1 : ℂ) (by omega)
  have hp_deg : (Polynomial.X ^ n - 1 : ℂ[X]).natDegree = (Finset.range n).card := by
    rw [Finset.card_range]
    simpa only [map_one] using Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : ℂ))
  have hinj : Set.InjOn f (Finset.range n) := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    rw [Complex.exp_eq_exp_iff_exists_int] at hfeq
    rcases hfeq with ⟨m, hm⟩
    have h := congrArg (· * (n : ℂ)) hm
    field_simp [hn_ne, Real.pi_ne_zero, Complex.I_ne_zero] at h
    have hint : -(k₁ : ℤ) = -(k₂ : ℤ) + (n : ℤ) * m := by exact_mod_cast h
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n : ℤ) * m ≤ -(n : ℤ) := by nlinarith
        omega
      · have : (n : ℤ) ≤ (n : ℤ) * m := by nlinarith
        omega
    subst hm0
    omega
  have hroot : ∀ k ∈ Finset.range n, (Polynomial.X ^ n - 1 : ℂ[X]).IsRoot (f k) := by
    intro k _
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero]
    change (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)))) ^ n = 1
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)) =
        ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hn_ne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  have hev := congrArg (Polynomial.eval z)
    (monic_eq_prod_X_sub_C_of_roots hp_monic hp_deg hinj hroot)
  simpa [Polynomial.eval_prod] using hev

private lemma complex_pow_add_one_eq_prod_odd_exp (M : ℕ) (z : ℂ) :
    z ^ (2 * M + 1) + 1 =
      ∏ m ∈ Finset.Icc 1 (2 * M + 1),
        (z - Complex.exp
          ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I / (2 * (M : ℂ) + 1))) := by
  let L : ℕ := 2 * M + 1
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℂ := fun m ↦
    Complex.exp ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I / (L : ℂ))
  have hXeq : (Polynomial.X ^ L + 1 : ℂ[X]) = Polynomial.X ^ L - Polynomial.C (-1 : ℂ) := by
    simp [sub_neg_eq_add]
  have hp_monic : (Polynomial.X ^ L + 1 : ℂ[X]).Monic := by
    rw [hXeq]; exact Polynomial.monic_X_pow_sub_C (-1 : ℂ) (by omega)
  have hp_deg : (Polynomial.X ^ L + 1 : ℂ[X]).natDegree = (Finset.Icc 1 L).card := by
    rw [Nat.card_Icc, Nat.add_sub_cancel, hXeq]
    exact Polynomial.natDegree_X_pow_sub_C (n := L) (a := (-1 : ℂ))
  have hinj : Set.InjOn f (Finset.Icc 1 L) := by
    intro m₁ hm₁ m₂ hm₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    rw [Complex.exp_eq_exp_iff_exists_int] at hfeq
    rcases hfeq with ⟨k, hk⟩
    have h := congrArg (· * (L : ℂ)) hk
    field_simp [hL_ne, Real.pi_ne_zero, Complex.I_ne_zero] at h
    have hint : 2 * (m₁ : ℤ) - 1 = 2 * (m₂ : ℤ) - 1 + 2 * (L : ℤ) * k := by exact_mod_cast h
    have hdiff : (m₁ : ℤ) - (m₂ : ℤ) = (L : ℤ) * k := by linarith
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (L : ℤ) * k ≤ -(L : ℤ) := by nlinarith
        omega
      · have : (L : ℤ) ≤ (L : ℤ) * k := by nlinarith
        omega
    subst hk0
    omega
  have hroot : ∀ m ∈ Finset.Icc 1 L, (Polynomial.X ^ L + 1 : ℂ[X]).IsRoot (f m) := by
    intro m _
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    change (Complex.exp ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I / (L : ℂ))) ^ L + 1 = 0
    rw [← Complex.exp_nat_mul]
    have harg : (L : ℂ) * ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I / (L : ℂ)) =
        ((m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I)) := by
      push_cast; field_simp [hL_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hev := congrArg (Polynomial.eval z)
    (monic_eq_prod_X_sub_C_of_roots hp_monic hp_deg hinj hroot)
  simpa [L, f, Polynomial.eval_prod] using hev

/-! ### 1. Gradshteyn–Ryzhik Sine and Cosine Product Identities -/

/-- Complex Gradshteyn–Ryzhik sine product identity
$\sin(nx) = 2^{n-1} \prod_{k=0}^{n-1} \sin(x + \pi k / n)$ for $n \ge 1$. -/
theorem sin_mul_eq_pow_mul_prod_sin_add_complex {n : ℕ} (hn : 1 ≤ n) (x : ℂ) :
    Complex.sin ((n : ℂ) * x) =
      (2 : ℂ) ^ (n - 1) *
        ∏ k ∈ Finset.range n, Complex.sin (x + (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hfactor : ∀ k : ℕ,
      2 * Complex.I * Complex.sin (x + (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) =
        Complex.exp (-(x * Complex.I)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)) *
          (Complex.exp (2 * x * Complex.I) -
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)))) := by
    intro k
    rw [Complex.sin]
    have h1 : Complex.exp (-(x * Complex.I)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)) *
        Complex.exp (2 * x * Complex.I) =
        Complex.exp ((x + (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-(x * Complex.I)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)) *
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))) =
        Complex.exp (-(x + (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [mul_sub, h1, h2]
    have hsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (Complex.exp (-(x + (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) * Complex.I) -
      Complex.exp ((x + (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)) * Complex.I)) * hsq
  have hexp_prod :
      ∏ k ∈ Finset.range n, Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)) =
        Complex.I ^ (n - 1) := by
    rw [← Complex.exp_sum]
    have hsum_nat : (∑ k ∈ Finset.range n, k : ℕ) * 2 = n * (n - 1) :=
      Finset.sum_range_id_mul_two n
    have hsum_c : (∑ k ∈ Finset.range n, (k : ℂ)) = (n : ℂ) * ((n - 1 : ℕ) : ℂ) / 2 := by
      have h := congrArg (Nat.cast (R := ℂ)) hsum_nat
      push_cast at h
      linear_combination h / 2
    have harg : ∑ k ∈ Finset.range n, (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ) =
        ((n - 1 : ℕ) : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
      rw [← Finset.sum_div, ← Finset.mul_sum, hsum_c]; field_simp [hn_ne]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  have hprod :
      ∏ k ∈ Finset.range n,
          (2 * Complex.I * Complex.sin (x + (Real.pi : ℂ) * (k : ℂ) / (n : ℂ))) =
        2 * Complex.I ^ n * Complex.sin ((n : ℂ) * x) := by
    calc ∏ k ∈ Finset.range n,
            (2 * Complex.I * Complex.sin (x + (Real.pi : ℂ) * (k : ℂ) / (n : ℂ)))
        = (∏ _k ∈ Finset.range n, Complex.exp (-(x * Complex.I))) *
            (∏ k ∈ Finset.range n,
              Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))) *
            (∏ k ∈ Finset.range n,
              (Complex.exp (2 * x * Complex.I) -
                Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))))) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun k _ ↦ hfactor k)
      _ = Complex.exp (-(n : ℂ) * (x * Complex.I)) * Complex.I ^ (n - 1) *
            (Complex.exp ((n : ℂ) * (2 * x * Complex.I)) - 1) := by
          rw [Finset.prod_const, Finset.card_range, hexp_prod,
            ← complex_pow_sub_one_eq_prod_neg_exp hn, ← Complex.exp_nat_mul,
            ← Complex.exp_nat_mul]
          congr 2
          congr 1; ring
      _ = Complex.I ^ (n - 1) *
            (Complex.exp (((n : ℂ) * x) * Complex.I) -
              Complex.exp (-((n : ℂ) * x) * Complex.I)) := by
          have h1 : Complex.exp (-(n : ℂ) * (x * Complex.I)) *
              Complex.exp ((n : ℂ) * (2 * x * Complex.I)) =
              Complex.exp (((n : ℂ) * x) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; ring
          have h2 : Complex.exp (-(n : ℂ) * (x * Complex.I)) =
              Complex.exp (-((n : ℂ) * x) * Complex.I) := by congr 1; ring
          calc Complex.exp (-(n : ℂ) * (x * Complex.I)) * Complex.I ^ (n - 1) *
                (Complex.exp ((n : ℂ) * (2 * x * Complex.I)) - 1)
              = Complex.I ^ (n - 1) *
                  (Complex.exp (-(n : ℂ) * (x * Complex.I)) *
                    Complex.exp ((n : ℂ) * (2 * x * Complex.I)) -
                    Complex.exp (-(n : ℂ) * (x * Complex.I))) := by ring
            _ = Complex.I ^ (n - 1) *
                  (Complex.exp (((n : ℂ) * x) * Complex.I) -
                    Complex.exp (-((n : ℂ) * x) * Complex.I)) := by rw [h1, h2]
      _ = 2 * Complex.I ^ n * Complex.sin ((n : ℂ) * x) := by
          rw [Complex.sin]
          have hIpow : Complex.I ^ n = Complex.I ^ (n - 1) * Complex.I := by
            conv_lhs => rw [← Nat.sub_add_cancel hn]
            rw [pow_succ]
          rw [hIpow]
          have hsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination Complex.I ^ (n - 1) *
            (Complex.exp (((n : ℂ) * x) * Complex.I) -
              Complex.exp (-((n : ℂ) * x) * Complex.I)) * hsq
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow] at hprod
  have h2pow : (2 : ℂ) ^ n = 2 * (2 : ℂ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ, mul_comm]
  rw [h2pow] at hprod
  have hne : (2 : ℂ) * Complex.I ^ n ≠ 0 := by simp [Complex.I_ne_zero]
  apply mul_left_cancel₀ hne
  linear_combination -hprod

/-- Real Gradshteyn–Ryzhik sine product identity
$\sin(nx) = 2^{n-1} \prod_{k=0}^{n-1} \sin(x + \pi k / n)$ for $n \ge 1$. -/
theorem sin_mul_eq_pow_mul_prod_sin_add {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Real.sin ((n : ℝ) * x) =
      (2 : ℝ) ^ (n - 1) *
        ∏ k ∈ Finset.range n, Real.sin (x + Real.pi * (k : ℝ) / (n : ℝ)) := by
  apply Complex.ofReal_injective
  have hc := sin_mul_eq_pow_mul_prod_sin_add_complex hn (x : ℂ)
  push_cast
  simpa only [Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_prod] using hc

/-- Full-range odd-denominator cosine product
$\prod_{k=0}^{2M} \cos(\pi k / (2M + 1)) = (-1)^M / 2^{2M}$. -/
theorem prod_range_cos_pi_mul_div_two_mul_add_one (M : ℕ) :
    ∏ k ∈ Finset.range (2 * M + 1), Real.cos (Real.pi * (k : ℝ) / (2 * (M : ℝ) + 1)) =
      (-1 : ℝ) ^ M / (2 : ℝ) ^ (2 * M) := by
  have hsin := sin_mul_eq_pow_mul_prod_sin_add (n := 2 * M + 1) (by omega) (Real.pi / 2)
  have hlhs : Real.sin (((2 * M + 1 : ℕ) : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ M := by
    have harg : ((2 * M + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + (M : ℤ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, zpow_natCast]
  have hprod :
      ∏ k ∈ Finset.range (2 * M + 1),
          Real.sin (Real.pi / 2 + Real.pi * (k : ℝ) / ((2 * M + 1 : ℕ) : ℝ)) =
        ∏ k ∈ Finset.range (2 * M + 1),
          Real.cos (Real.pi * (k : ℝ) / (2 * (M : ℝ) + 1)) := by
    refine Finset.prod_congr rfl (fun k _ ↦ ?_)
    rw [add_comm, Real.sin_add_pi_div_two]; push_cast; rfl
  rw [hlhs, hprod, Nat.add_sub_cancel] at hsin
  have hpow_ne : (2 : ℝ) ^ (2 * M) ≠ 0 := by positivity
  rw [eq_div_iff hpow_ne]
  linarith

/-- Half-range odd-denominator cosine product
$\prod_{k=1}^{M} \cos(\pi k / (2M + 1)) = 1 / 2^M$. -/
theorem prod_cos_pi_mul_div_two_mul_add_one (M : ℕ) :
    ∏ k ∈ Finset.Icc 1 M, Real.cos (Real.pi * (k : ℝ) / (2 * (M : ℝ) + 1)) = 1 / (2 : ℝ) ^ M := by
  let P : ℝ := ∏ k ∈ Finset.Icc 1 M, Real.cos (Real.pi * (k : ℝ) / (2 * (M : ℝ) + 1))
  have hfull := prod_range_cos_pi_mul_div_two_mul_add_one M
  have hsplit_set :
      Finset.range (2 * M + 1) =
        insert 0 (Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have h0_notin : (0 : ℕ) ∉ Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hupper :
      ∏ k ∈ Finset.Icc (M + 1) (2 * M), Real.cos (Real.pi * (k : ℝ) / (2 * (M : ℝ) + 1)) =
        (-1 : ℝ) ^ M * P := by
    have hbij :
        ∏ k ∈ Finset.Icc (M + 1) (2 * M), Real.cos (Real.pi * (k : ℝ) / (2 * (M : ℝ) + 1)) =
          ∏ j ∈ Finset.Icc 1 M, (-Real.cos (Real.pi * (j : ℝ) / (2 * (M : ℝ) + 1))) := by
      refine Finset.prod_nbij' (fun k ↦ 2 * M + 1 - k) (fun j ↦ 2 * M + 1 - j)
        (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
      · simp only [Finset.mem_Icc] at hk ⊢; omega
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hk; omega
      · simp only [Finset.mem_Icc] at hj; omega
      · simp only [Finset.mem_Icc] at hk
        have hden : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
        have hcast : ((2 * M + 1 - k : ℕ) : ℝ) = 2 * (M : ℝ) + 1 - (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have harg : Real.pi * (k : ℝ) / (2 * (M : ℝ) + 1) =
            Real.pi - Real.pi * ((2 * M + 1 - k : ℕ) : ℝ) / (2 * (M : ℝ) + 1) := by
          rw [hcast]; field_simp [hden]; ring
        rw [harg, Real.cos_pi_sub]
    rw [hbij, Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel]
  have hfull_eq :
      ∏ k ∈ Finset.range (2 * M + 1), Real.cos (Real.pi * (k : ℝ) / (2 * (M : ℝ) + 1)) =
        (-1 : ℝ) ^ M * P ^ 2 := by
    rw [hsplit_set, Finset.prod_insert h0_notin, Finset.prod_union hdisj, hupper]
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, one_mul]; ring
  rw [hfull_eq] at hfull
  have hPsq : P ^ 2 = (1 / (2 : ℝ) ^ M) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero M (by norm_num : (-1 : ℝ) ≠ 0))
    rw [hfull, one_div, inv_pow, ← pow_mul, mul_comm M 2, div_eq_mul_inv]
  have hPpos : 0 < P := by
    refine Finset.prod_pos (fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    apply Real.cos_pos_of_mem_Ioo
    have hden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_lt : 2 * (k : ℝ) < 2 * (M : ℝ) + 1 := by exact_mod_cast (by omega : 2 * k < 2 * M + 1)
    constructor
    · have : 0 < Real.pi * (k : ℝ) / (2 * (M : ℝ) + 1) := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
  have hrhs_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ M := by positivity
  nlinarith

/-! ### 2. Shifted Sine-Squared Product Identity and Free Double Product -/

private lemma four_sin_sq_complex_eq (z : ℂ) :
    4 * Complex.sin z ^ 2 = 2 - Complex.exp (2 * z * Complex.I) -
      Complex.exp (-(2 * z * Complex.I)) := by
  rw [Complex.sin, neg_mul]
  have h1 : Complex.exp (z * Complex.I) ^ 2 = Complex.exp (2 * z * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Complex.exp (-(z * Complex.I)) ^ 2 = Complex.exp (-(2 * z * Complex.I)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Complex.exp (z * Complex.I) * Complex.exp (-(z * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc 4 * ((Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)) * Complex.I / 2) ^ 2
      = -((Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I))) ^ 2) := by
        rw [div_pow, mul_pow, Complex.I_sq]; ring
    _ = -(Complex.exp (z * Complex.I) ^ 2 -
          2 * (Complex.exp (z * Complex.I) * Complex.exp (-(z * Complex.I))) +
          Complex.exp (-(z * Complex.I)) ^ 2) := by ring
    _ = 2 - Complex.exp (2 * z * Complex.I) - Complex.exp (-(2 * z * Complex.I)) := by
        rw [h1, h2, h3]; ring

private lemma four_cos_sq_complex_eq (z : ℂ) :
    4 * Complex.cos z ^ 2 = Complex.exp (2 * z * Complex.I) + 2 +
      Complex.exp (-(2 * z * Complex.I)) := by
  rw [Complex.cos, neg_mul]
  have h1 : Complex.exp (z * Complex.I) ^ 2 = Complex.exp (2 * z * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Complex.exp (-(z * Complex.I)) ^ 2 = Complex.exp (-(2 * z * Complex.I)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Complex.exp (z * Complex.I) * Complex.exp (-(z * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc 4 * ((Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I))) / 2) ^ 2
      = Complex.exp (z * Complex.I) ^ 2 +
          2 * (Complex.exp (z * Complex.I) * Complex.exp (-(z * Complex.I))) +
          Complex.exp (-(z * Complex.I)) ^ 2 := by ring
    _ = Complex.exp (2 * z * Complex.I) + 2 + Complex.exp (-(2 * z * Complex.I)) := by
        rw [h1, h2, h3]; ring

/-- Complex shifted sine-squared product identity:
$\prod_{m=1}^{2M+1} \left(4\sin^2\left(\frac{(2m-1)\pi}{2(2M+1)} - \alpha\right) -
4\sin^2\left(\frac{2n\pi}{2(2M+1)}\right)\right) = 4\cos^2(\alpha(2M+1))$. -/
theorem prod_four_sin_sq_sub_eq_four_cos_sq_complex (M : ℕ) (n : ℤ) (α : ℂ) :
    ∏ m ∈ Finset.Icc 1 (2 * M + 1),
      (4 * Complex.sin ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1)) - α) ^ 2 -
        4 * Complex.sin (2 * (n : ℂ) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1))) ^ 2) =
      4 * Complex.cos (α * (2 * (M : ℂ) + 1)) ^ 2 := by
  let L : ℕ := 2 * M + 1
  have hL_cast : (L : ℂ) = 2 * (M : ℂ) + 1 := by push_cast [L]; ring
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ξ : ℕ → ℂ := fun m ↦
    Complex.exp ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I / (L : ℂ))
  let w : ℂ := Complex.exp (2 * α * Complex.I)
  let u : ℂ := Complex.exp (2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I / (L : ℂ))
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hξ_ne : ∀ m, ξ m ≠ 0 := fun m ↦ Complex.exp_ne_zero _
  have hfactor : ∀ m : ℕ,
      4 * Complex.sin ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1)) - α) ^ 2 -
          4 * Complex.sin (2 * (n : ℂ) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1))) ^ 2 =
        (-1 : ℂ) * w⁻¹ * (ξ m)⁻¹ * (w * u - ξ m) * (w * u⁻¹ - ξ m) := by
    intro m
    rw [four_sin_sq_complex_eq, four_sin_sq_complex_eq]
    have hθ : Complex.exp
        (2 * ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1)) - α) * Complex.I) =
        ξ m * w⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; rw [← hL_cast]; field_simp [hL_ne]; ring
    have hθ_neg : Complex.exp
        (-(2 * ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1)) - α) * Complex.I)) =
        (ξ m)⁻¹ * w := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; rw [← hL_cast]; field_simp [hL_ne]; ring
    have hβ : Complex.exp
        (2 * (2 * (n : ℂ) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1))) * Complex.I) = u := by
      congr 1; rw [← hL_cast]; field_simp [hL_ne]
    have hβ_neg : Complex.exp
        (-(2 * (2 * (n : ℂ) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1))) * Complex.I)) = u⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; rw [← hL_cast]; field_simp [hL_ne]
    rw [hθ, hθ_neg, hβ, hβ_neg]
    have hm_ne := hξ_ne m
    field_simp [hw_ne, hu_ne, hm_ne]
    ring
  have hprod_eval : ∀ z : ℂ, ∏ m ∈ Finset.Icc 1 L, (z - ξ m) = z ^ L + 1 := fun z ↦ by
    simpa [L, ξ, hL_cast] using (complex_pow_add_one_eq_prod_odd_exp M z).symm
  have hodd : (-1 : ℂ) ^ L = -1 := by dsimp only [L]; rw [pow_add, pow_mul]; norm_num
  have hprod_ξ : ∏ m ∈ Finset.Icc 1 L, ξ m = -1 := by
    have h0 := hprod_eval 0
    rw [zero_pow (by omega : L ≠ 0), zero_add] at h0
    have hneg : ∏ m ∈ Finset.Icc 1 L, (0 - ξ m) = (-1 : ℂ) ^ L * ∏ m ∈ Finset.Icc 1 L, ξ m := by
      simp only [zero_sub, Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hneg, hodd] at h0
    linear_combination -h0
  have huL : u ^ L = 1 := by
    dsimp only [u]
    rw [← Complex.exp_nat_mul]
    have harg : (L : ℂ) * (2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I / (L : ℂ)) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hL_ne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I n
  have hu_invL : (u⁻¹) ^ L = 1 := by rw [inv_pow, huL, inv_one]
  calc ∏ m ∈ Finset.Icc 1 (2 * M + 1),
          (4 * Complex.sin ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1)) - α) ^ 2 -
            4 * Complex.sin (2 * (n : ℂ) * (Real.pi : ℂ) / (2 * (2 * (M : ℂ) + 1))) ^ 2)
      = ∏ m ∈ Finset.Icc 1 L, ((-1 : ℂ) * w⁻¹ * (ξ m)⁻¹ * (w * u - ξ m) * (w * u⁻¹ - ξ m)) :=
        Finset.prod_congr rfl (fun m _ ↦ hfactor m)
    _ = (-1 : ℂ) ^ L * (w⁻¹) ^ L * (∏ m ∈ Finset.Icc 1 L, ξ m)⁻¹ *
          ((w * u) ^ L + 1) * ((w * u⁻¹) ^ L + 1) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib,
          Nat.card_Icc, Nat.add_sub_cancel, hprod_eval]
    _ = (w⁻¹) ^ L * (w ^ L + 1) ^ 2 := by
        rw [hodd, hprod_ξ, mul_pow, mul_pow, huL, hu_invL]; norm_num; ring
    _ = 4 * Complex.cos (α * (2 * (M : ℂ) + 1)) ^ 2 := by
        rw [← hL_cast, four_cos_sq_complex_eq]
        have hwL : w ^ L = Complex.exp (2 * (α * (L : ℂ)) * Complex.I) := by
          dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
        have hwL_inv : (w⁻¹) ^ L = Complex.exp (-(2 * (α * (L : ℂ)) * Complex.I)) := by
          rw [inv_pow, hwL, ← Complex.exp_neg]
        have hmul_inv : Complex.exp (-(2 * (α * (L : ℂ)) * Complex.I)) *
            Complex.exp (2 * (α * (L : ℂ)) * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
        rw [hwL, hwL_inv]
        linear_combination (Complex.exp (2 * (α * (L : ℂ)) * Complex.I) + 2) * hmul_inv

/-- Real shifted sine-squared product identity:
$\prod_{m=1}^{2M+1} \left(4\sin^2\left(\frac{(2m-1)\pi}{2(2M+1)} - \alpha\right) -
4\sin^2\left(\frac{2n\pi}{2(2M+1)}\right)\right) = 4\cos^2(\alpha(2M+1))$. -/
theorem prod_four_sin_sq_sub_eq_four_cos_sq (M : ℕ) (n : ℤ) (α : ℝ) :
    ∏ m ∈ Finset.Icc 1 (2 * M + 1),
      (4 * Real.sin ((2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1)) - α) ^ 2 -
        4 * Real.sin (2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2) =
      4 * Real.cos (α * (2 * (M : ℝ) + 1)) ^ 2 := by
  apply Complex.ofReal_injective
  have hc := prod_four_sin_sq_sub_eq_four_cos_sq_complex M n (α : ℂ)
  push_cast
  simpa only [Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_prod] using hc

/-- Specialization of the shifted sine-squared product identity at $\alpha = 0$, giving $4$. -/
theorem prod_four_sin_sq_sub_at_zero (M : ℕ) (n : ℤ) :
    ∏ m ∈ Finset.Icc 1 (2 * M + 1),
      (4 * Real.sin ((2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2 -
        4 * Real.sin (2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2) = 4 := by
  have h := prod_four_sin_sq_sub_eq_four_cos_sq M n 0
  simpa only [sub_zero, zero_mul, Real.cos_zero, one_pow, mul_one] using h

private lemma four_sin_sq_lt_of_nonneg_of_lt_of_le_pi_div_two {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi / 2) :
    4 * Real.sin a ^ 2 < 4 * Real.sin b ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_mem : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hb_mem : b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hb⟩
  have hsin_lt : Real.sin a < Real.sin b := Real.strictMonoOn_sin ha_mem hb_mem hab
  have hsin_nonneg : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
  nlinarith

/-- Half-range signed product identity:
$\prod_{m=1}^{M} \left(4\sin^2\frac{(2m-1)\pi}{2(2M+1)} - 4\sin^2\frac{2n\pi}{2(2M+1)}\right)
= (-1)^n / \cos(\pi n / (2M + 1))$ for $0 \le n \le M$. -/
theorem prod_half_four_sin_sq_sub (M : ℕ) {n : ℕ} (hn : n ≤ M) :
    ∏ m ∈ Finset.Icc 1 M,
      (4 * Real.sin ((2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2 -
        4 * Real.sin (2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2) =
      (-1 : ℝ) ^ n / Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun m ↦
    4 * Real.sin ((2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2 -
      4 * Real.sin (2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2
  let P : ℝ := ∏ m ∈ Finset.Icc 1 M, f m
  have hden : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  have hden_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hzero : ∏ m ∈ Finset.Icc 1 (2 * M + 1), f m = 4 := by
    simpa [f] using prod_four_sin_sq_sub_at_zero M (n : ℤ)
  have hsplit_set : Finset.Icc 1 (2 * M + 1) =
      insert (M + 1) (Finset.Icc 1 M ∪ Finset.Icc (M + 2) (2 * M + 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 2) (2 * M + 1)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
  have hmid_notin : M + 1 ∉ Finset.Icc 1 M ∪ Finset.Icc (M + 2) (2 * M + 1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hmid : f (M + 1) = 4 * Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1)) ^ 2 := by
    dsimp only [f]
    have h1 : (2 * ((M + 1 : ℕ) : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1)) = Real.pi / 2 := by
      push_cast; field_simp [hden]; ring
    have h2 : 2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1)) =
        Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1) := by field_simp [hden]
    rw [h1, h2, Real.sin_pi_div_two]
    linarith [Real.cos_sq_add_sin_sq (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1))]
  have hupper : ∏ m ∈ Finset.Icc (M + 2) (2 * M + 1), f m = P := by
    refine Finset.prod_nbij' (fun m ↦ 2 * M + 2 - m) (fun j ↦ 2 * M + 2 - j)
      (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_)
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_Icc] at hm; omega
    · simp only [Finset.mem_Icc] at hj; omega
    · simp only [Finset.mem_Icc] at hm
      dsimp only [f]
      have hcast : ((2 * M + 2 - m : ℕ) : ℝ) = 2 * (M : ℝ) + 2 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have harg : (2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1)) =
          Real.pi - (2 * ((2 * M + 2 - m : ℕ) : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1)) := by
        rw [hcast]; field_simp [hden]; ring
      rw [harg, Real.sin_pi_sub]
  rw [hsplit_set, Finset.prod_insert hmid_notin, Finset.prod_union hdisj, hmid, hupper] at hzero
  have hsign_sq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hsq : ((-1 : ℝ) ^ n * P * Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1))) ^ 2 = 1 := by
    calc ((-1 : ℝ) ^ n * P * Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1))) ^ 2
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            (P ^ 2 * Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1)) ^ 2) := by ring
      _ = 1 := by rw [hsign_sq]; linarith
  have hcos_pos : 0 < Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hn_lt : 2 * (n : ℝ) < 2 * (M : ℝ) + 1 := by exact_mod_cast (by omega : 2 * n < 2 * M + 1)
    constructor
    · have : 0 ≤ Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1) := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
  have hsign_P : 0 < (-1 : ℝ) ^ n * P := by
    have hsplit_M : Finset.Icc 1 M = Finset.Icc 1 n ∪ Finset.Icc (n + 1) M := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_M : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) M) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
    have hneg_part : 0 < ∏ m ∈ Finset.Icc 1 n, (-f m) := by
      refine Finset.prod_pos (fun m hm ↦ ?_)
      simp only [Finset.mem_Icc] at hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm.2
      have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn
      have hlt := four_sin_sq_lt_of_nonneg_of_lt_of_le_pi_div_two
        (a := (2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1)))
        (b := 2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1)))
        (by
          have : 0 ≤ 2 * (m : ℝ) - 1 := by linarith
          positivity)
        (by apply div_lt_div_of_pos_right _ (by positivity); nlinarith [Real.pi_pos])
        (by rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * (M : ℝ) + 1)) (by norm_num)]
            nlinarith [Real.pi_pos])
      dsimp only [f]; linarith
    have hpos_part : 0 < ∏ m ∈ Finset.Icc (n + 1) M, f m := by
      refine Finset.prod_pos (fun m hm ↦ ?_)
      simp only [Finset.mem_Icc] at hm
      have hnm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm.2
      have hlt := four_sin_sq_lt_of_nonneg_of_lt_of_le_pi_div_two
        (a := 2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1)))
        (b := (2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1)))
        (by positivity)
        (by apply div_lt_div_of_pos_right _ (by positivity); nlinarith [Real.pi_pos])
        (by rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * (M : ℝ) + 1)) (by norm_num)]
            nlinarith [Real.pi_pos])
      dsimp only [f]; linarith
    have hP_rewrite : (-1 : ℝ) ^ n * P =
        (∏ m ∈ Finset.Icc 1 n, (-f m)) * (∏ m ∈ Finset.Icc (n + 1) M, f m) := by
      dsimp only [P]
      rw [hsplit_M, Finset.prod_union hdisj_M, Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel]
      ring
    rw [hP_rewrite]
    exact mul_pos hneg_part hpos_part
  have hprod_one : (-1 : ℝ) ^ n * P * Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1)) = 1 := by
    have hpos := mul_pos hsign_P hcos_pos
    nlinarith
  rw [eq_div_iff hcos_pos.ne']
  calc P * Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (P * Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1))) := by
        rw [hsign_sq, one_mul]
    _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * P * Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1))) := by
        ring
    _ = (-1 : ℝ) ^ n := by rw [hprod_one, mul_one]

/-- Intermediate cosine-quotient form of the free eigenvalue double product. -/
theorem free_eigenvalue_double_product_eq_prod_cos (M : ℕ) :
    ∏ n ∈ Finset.Icc 1 M, ∏ m ∈ Finset.Icc 1 M,
      (4 * Real.sin ((2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2 -
        4 * Real.sin (2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2) =
      ∏ n ∈ Finset.Icc 1 M,
        ((-1 : ℝ) ^ n / Real.cos (Real.pi * (n : ℝ) / (2 * (M : ℝ) + 1))) :=
  Finset.prod_congr rfl (fun _ hn ↦ prod_half_four_sin_sq_sub M (Finset.mem_Icc.mp hn).2)

private lemma sum_Icc_one_id (M : ℕ) : ∑ n ∈ Finset.Icc 1 M, n = M * (M + 1) / 2 := by
  have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 M := by simp only [Finset.mem_Icc]; omega
  have h := Finset.sum_range_id (M + 1)
  rw [hset, Finset.sum_insert h0, zero_add, Nat.add_sub_cancel, mul_comm] at h
  exact h

/-- Evaluation of the free eigenvalue difference double product in trigonometric form:
$\prod_{m=1}^M \prod_{n=1}^M \left(4\sin^2\frac{(2m-1)\pi}{2(2M+1)} -
4\sin^2\frac{2n\pi}{2(2M+1)}\right) = 2^M (-1)^{M(M+1)/2}$. -/
theorem free_eigenvalue_double_product (M : ℕ) :
    ∏ m ∈ Finset.Icc 1 M, ∏ n ∈ Finset.Icc 1 M,
      (4 * Real.sin ((2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2 -
        4 * Real.sin (2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1))) ^ 2) =
      (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2) := by
  rw [Finset.prod_comm, free_eigenvalue_double_product_eq_prod_cos, Finset.prod_div_distrib,
    prod_cos_pi_mul_div_two_mul_add_one, Finset.prod_pow_eq_pow_sum, sum_Icc_one_id]
  have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
  field_simp [h2]

/-- Evaluation of the free eigenvalue difference double product expressed directly in terms of
`realDispersion` and `unperturbedMomentum`. -/
theorem free_dispersion_double_product (M : ℕ) :
    ∏ m ∈ Finset.Icc 1 M, ∏ n ∈ Finset.Icc 1 M,
      (realDispersion (unperturbedMomentum (2 * M) (2 * m - 1)) -
        realDispersion (unperturbedMomentum (2 * M) (2 * n))) =
      (2 : ℝ) ^ M * (-1 : ℝ) ^ (M * (M + 1) / 2) := by
  rw [← free_eigenvalue_double_product M]
  refine Finset.prod_congr rfl (fun m hm ↦ Finset.prod_congr rfl (fun n _ ↦ ?_))
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hden : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  rw [realDispersion_eq_four_sin_sq_half, realDispersion_eq_four_sin_sq_half,
    unperturbedMomentum_def, unperturbedMomentum_def]
  have hcast_m : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have harg1 : Real.pi * ((2 * m - 1 : ℕ) : ℝ) / (((2 * M : ℕ) : ℝ) + 1) / 2 =
      (2 * (m : ℝ) - 1) * Real.pi / (2 * (2 * (M : ℝ) + 1)) := by
    rw [hcast_m]; push_cast; field_simp [hden]
  have harg2 : Real.pi * ((2 * n : ℕ) : ℝ) / (((2 * M : ℕ) : ℝ) + 1) / 2 =
      2 * (n : ℝ) * Real.pi / (2 * (2 * (M : ℝ) + 1)) := by
    push_cast; field_simp [hden]
  rw [harg1, harg2]

/-! ### 3. Free Chain Standing Waves, Eigenvalues, and Characteristic Polynomials -/

/-- Free discrete standing wave $\psi_l(j) = \sin(k_l (j + 1))$ on `Fin N` with unperturbed
momentum $k_l = \pi l / (N + 1)$. -/
def freeStandingWave (N l : ℕ) : Fin N → ℝ :=
  fun j ↦ Real.sin (unperturbedMomentum N l * ((j : ℕ) + 1))

/-- Definitional formula for `freeStandingWave`. -/
theorem freeStandingWave_def (N l : ℕ) :
    freeStandingWave N l =
      fun j : Fin N ↦ Real.sin (unperturbedMomentum N l * ((j : ℕ) + 1)) := by rfl

/-- Pointwise evaluation of `freeStandingWave`. -/
@[simp, grind =] theorem freeStandingWave_apply (N l : ℕ) (j : Fin N) :
    freeStandingWave N l j = Real.sin (unperturbedMomentum N l * ((j : ℕ) + 1)) := by rfl

/-- Half-chain restriction of the free standing wave $\psi_l(j) = \sin(k_l (j + 1))$ to `Fin M`
for a chain of length $2M$. -/
def freeHalfStandingWave (M l : ℕ) : Fin M → ℝ :=
  fun j ↦ Real.sin (unperturbedMomentum (2 * M) l * ((j : ℕ) + 1))

/-- Definitional formula for `freeHalfStandingWave`. -/
theorem freeHalfStandingWave_def (M l : ℕ) :
    freeHalfStandingWave M l =
      fun j : Fin M ↦ Real.sin (unperturbedMomentum (2 * M) l * ((j : ℕ) + 1)) := by rfl

/-- Pointwise evaluation of `freeHalfStandingWave`. -/
@[simp, grind =] theorem freeHalfStandingWave_apply (M l : ℕ) (j : Fin M) :
    freeHalfStandingWave M l j = Real.sin (unperturbedMomentum (2 * M) l * ((j : ℕ) + 1)) := by
  rfl

private lemma discrete_laplacian_sin (k a : ℝ) :
    2 * Real.sin (k * a) - Real.sin (k * (a - 1)) - Real.sin (k * (a + 1)) =
      realDispersion k * Real.sin (k * a) := by
  rw [realDispersion_def, mul_sub, mul_add, mul_one, Real.sin_sub, Real.sin_add]
  ring

private lemma tridiag_row_sum {N : ℕ} {R : Type*} [CommRing R] (d : Fin N → R) (ψ : Fin N → R)
    (i : Fin N) :
    ∑ j : Fin N,
        (if i = j then d i
          else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (-1 : R)
          else 0) * ψ j =
      d i * ψ i
        - (if h : 0 < i.1 then ψ ⟨i.1 - 1, by omega⟩ else 0)
        - (if h : i.1 + 1 < N then ψ ⟨i.1 + 1, h⟩ else 0) := by
  have h1 :
      ∑ j : Fin N,
          (if i = j then d i
            else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (-1 : R)
            else 0) * ψ j =
        ∑ j : Fin N,
          ((if i = j then d i * ψ j else 0) +
            (if (j : ℕ) + 1 = i then -ψ j else 0) +
            (if (i : ℕ) + 1 = j then -ψ j else 0)) := by
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hlt : (j : ℕ) + 1 = i
      · have hgt : ¬ (i : ℕ) + 1 = j := by omega
        simp [hij, hlt, hgt]
      · by_cases hgt : (i : ℕ) + 1 = j <;> simp [hij, hlt, hgt]
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs0 : (∑ j : Fin N, if i = j then d i * ψ j else 0) = d i * ψ i := by simp
  have hs1 : (∑ j : Fin N, if (j : ℕ) + 1 = i then -ψ j else 0) =
      -(if h : 0 < i.1 then ψ ⟨i.1 - 1, by omega⟩ else 0) := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have : i.1 - 1 + 1 = i.1 := by omega
        simp [this]
      · intro j _ hne
        have hne' : j.1 ≠ i.1 - 1 := fun hval ↦ hne (Fin.ext hval)
        have : ¬ (j : ℕ) + 1 = i.1 := by omega
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp
      · intro j _
        have : ¬ (j : ℕ) + 1 = i.1 := by omega
        simp [this]
  have hs2 : (∑ j : Fin N, if (i : ℕ) + 1 = j then -ψ j else 0) =
      -(if h : i.1 + 1 < N then ψ ⟨i.1 + 1, h⟩ else 0) := by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
      · simp
      · intro j _ hne
        have : ¬ (i : ℕ) + 1 = j.1 := fun heq ↦ hne (Fin.ext heq.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp
      · intro j _
        have : ¬ (i : ℕ) + 1 = j.1 := by omega
        simp [this]
  rw [hs0, hs1, hs2]
  ring

private lemma prev_sin_eq {N : ℕ} (k : ℝ) (i : Fin N) :
    (if h : 0 < i.1 then Real.sin (k * (((⟨i.1 - 1, by omega⟩ : Fin N) : ℕ) + 1)) else 0) =
      Real.sin (k * (((i : ℕ) + 1 : ℝ) - 1)) := by
  split_ifs with h
  · congr 2
    have : ((i.1 - 1 : ℕ) : ℝ) + 1 = (i : ℕ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  · have hi0 : i.1 = 0 := by omega
    simp [hi0]

/-- Free-chain eigenvector equation $H_N(0)\psi_l = \omega(k_l)\psi_l$ for all
$N, l \in \mathbb{N}$. -/
theorem chainSchrodingerMatrix_zero_mulVec_freeStandingWave (N l : ℕ) :
    chainSchrodingerMatrix (0 : Fin N → ℝ) *ᵥ freeStandingWave N l =
      realDispersion (unperturbedMomentum N l) • freeStandingWave N l := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, freeStandingWave_apply]
  have hrow :
      ∑ j : Fin N, chainSchrodingerMatrix (0 : Fin N → ℝ) i j * freeStandingWave N l j =
        (2 : ℝ) * freeStandingWave N l i
          - (if h : 0 < i.1 then freeStandingWave N l ⟨i.1 - 1, by omega⟩ else 0)
          - (if h : i.1 + 1 < N then freeStandingWave N l ⟨i.1 + 1, h⟩ else 0) := by
    simpa [chainSchrodingerMatrix_apply] using
      tridiag_row_sum (fun _ : Fin N ↦ (2 : ℝ)) (freeStandingWave N l) i
  rw [hrow, freeStandingWave_apply]
  have hprev :
      (if h : 0 < i.1 then freeStandingWave N l ⟨i.1 - 1, by omega⟩ else 0) =
        Real.sin (unperturbedMomentum N l * (((i : ℕ) + 1 : ℝ) - 1)) := by
    simpa only [freeStandingWave_apply] using prev_sin_eq (unperturbedMomentum N l) i
  have hnext :
      (if h : i.1 + 1 < N then freeStandingWave N l ⟨i.1 + 1, h⟩ else 0) =
        Real.sin (unperturbedMomentum N l * (((i : ℕ) + 1 : ℝ) + 1)) := by
    split_ifs with h
    · rw [freeStandingWave_apply]; congr 2; push_cast; ring
    · have hiN : i.1 + 1 = N := by omega
      have harg : unperturbedMomentum N l * (((i : ℕ) + 1 : ℝ) + 1) = (l : ℝ) * Real.pi := by
        rw [unperturbedMomentum_def]
        have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
        have hcast : ((i : ℕ) + 1 : ℝ) + 1 = (N : ℝ) + 1 := by exact_mod_cast congrArg (· + 1) hiN
        rw [hcast]; field_simp [hpos]
      rw [harg, Real.sin_nat_mul_pi]
  rw [hprev, hnext]
  exact discrete_laplacian_sin (unperturbedMomentum N l) ((i : ℕ) + 1)

private lemma sin_unperturbedMomentum_pos {N l : ℕ} (hl1 : 1 ≤ l) (hlN : l ≤ N) :
    0 < Real.sin (unperturbedMomentum N l) := by
  rw [unperturbedMomentum_def]
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    positivity
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    have hl_lt : (l : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : l < N + 1)
    nlinarith [Real.pi_pos]

/-- Non-vanishing of the free standing wave $\psi_l$ for $1 \le l \le N$. -/
theorem freeStandingWave_ne_zero {N l : ℕ} (hl1 : 1 ≤ l) (hlN : l ≤ N) :
    freeStandingWave N l ≠ 0 := by
  intro hzero
  have h0 : freeStandingWave N l ⟨0, by omega⟩ = 0 := congrFun hzero ⟨0, by omega⟩
  rw [freeStandingWave_apply, Nat.cast_zero, zero_add, mul_one] at h0
  linarith [sin_unperturbedMomentum_pos hl1 hlN]

/-- Non-vanishing of the half-chain free standing wave for $M \ge 1$ and $1 \le l \le 2M$. -/
theorem freeHalfStandingWave_ne_zero {M l : ℕ} (hM : 1 ≤ M) (hl1 : 1 ≤ l) (hlM : l ≤ 2 * M) :
    freeHalfStandingWave M l ≠ 0 := by
  intro hzero
  have h0 : freeHalfStandingWave M l ⟨0, by omega⟩ = 0 := congrFun hzero ⟨0, by omega⟩
  rw [freeHalfStandingWave_apply, Nat.cast_zero, zero_add, mul_one] at h0
  linarith [sin_unperturbedMomentum_pos hl1 hlM]

private lemma sin_reflect_unperturbedMomentum (M l : ℕ) (i : Fin (2 * M)) :
    Real.sin (unperturbedMomentum (2 * M) l * (((reflectFin (2 * M) i : ℕ) : ℝ) + 1)) =
      -((-1 : ℝ) ^ l * Real.sin (unperturbedMomentum (2 * M) l * ((i : ℕ) + 1))) := by
  have harg : unperturbedMomentum (2 * M) l * (((reflectFin (2 * M) i : ℕ) : ℝ) + 1) =
      (l : ℝ) * Real.pi - unperturbedMomentum (2 * M) l * ((i : ℕ) + 1) := by
    rw [unperturbedMomentum_def, reflectFin_val]
    have hi : i.1 < 2 * M := i.2
    have hcast : ((2 * M - 1 - i.1 : ℕ) : ℝ) + 1 = ((2 * M : ℕ) : ℝ) + 1 - ((i : ℕ) + 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hden : ((2 * M : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [hcast]; field_simp [hden]
  rw [harg, Real.sin_nat_mul_pi_sub]

/-- Odd-indexed free standing waves $\psi_{2m-1}$ on a chain of length $2M$ have even parity. -/
theorem isEvenState_freeStandingWave (M m : ℕ) :
    IsEvenState (freeStandingWave (2 * M) (2 * m - 1)) := by
  rw [isEvenState_iff]
  intro i
  rw [freeStandingWave_apply, freeStandingWave_apply, sin_reflect_unperturbedMomentum]
  cases m with
  | zero => simp [unperturbedMomentum_zero]
  | succ m =>
    have hodd : (-1 : ℝ) ^ (2 * (m + 1) - 1) = -1 := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_add, pow_mul]; norm_num
    rw [hodd]; ring

/-- Even-indexed free standing waves $\psi_{2m}$ on a chain of length $2M$ have odd parity. -/
theorem isOddState_freeStandingWave (M m : ℕ) :
    IsOddState (freeStandingWave (2 * M) (2 * m)) := by
  rw [isOddState_iff]
  intro i
  rw [freeStandingWave_apply, freeStandingWave_apply, sin_reflect_unperturbedMomentum]
  have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  rw [heven]; ring

/-- The even extension of the half-chain wave $\psi_{2m-1}$ recovers the full-chain wave. -/
theorem evenExtend_freeHalfStandingWave (M m : ℕ) :
    evenExtend (freeHalfStandingWave M (2 * m - 1)) = freeStandingWave (2 * M) (2 * m - 1) := by
  ext i
  by_cases hi : i.1 < M
  · rw [evenExtend_apply_of_lt _ hi, freeHalfStandingWave_apply, freeStandingWave_apply]
  · rw [evenExtend_apply_of_ge _ (not_lt.mp hi), freeHalfStandingWave_apply]
    have hev := (isEvenState_iff _).mp (isEvenState_freeStandingWave M m) i
    rw [← hev, freeStandingWave_apply, reflectFin_val]

/-- The odd extension of the half-chain wave $\psi_{2m}$ recovers the full-chain wave. -/
theorem oddExtend_freeHalfStandingWave (M m : ℕ) :
    oddExtend (freeHalfStandingWave M (2 * m)) = freeStandingWave (2 * M) (2 * m) := by
  ext i
  by_cases hi : i.1 < M
  · rw [oddExtend_apply_of_lt _ hi, freeHalfStandingWave_apply, freeStandingWave_apply]
  · rw [oddExtend_apply_of_ge _ (not_lt.mp hi), freeHalfStandingWave_apply]
    have hodd := (isOddState_iff _).mp (isOddState_freeStandingWave M m) i
    have : freeStandingWave (2 * M) (2 * m) i =
        -freeStandingWave (2 * M) (2 * m) (reflectFin (2 * M) i) := by linarith
    rw [this, freeStandingWave_apply, reflectFin_val]

/-- Strict monotonicity of the free eigenvalues $l \mapsto \omega(k_l)$ on $0 \le l \le N + 1$. -/
theorem realDispersion_unperturbedMomentum_strictMono_of_le (N : ℕ) {l₁ l₂ : ℕ}
    (h12 : l₁ < l₂) (h2 : l₂ ≤ N + 1) :
    realDispersion (unperturbedMomentum N l₁) < realDispersion (unperturbedMomentum N l₂) := by
  rw [realDispersion_def, realDispersion_def]
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmem : ∀ l, l ≤ N + 1 → unperturbedMomentum N l ∈ Set.Icc 0 Real.pi := fun l hl ↦ by
    rw [unperturbedMomentum_def]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hden]
    have : (l : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hl
    nlinarith [Real.pi_pos]
  have hlt : unperturbedMomentum N l₁ < unperturbedMomentum N l₂ := by
    rw [unperturbedMomentum_def, unperturbedMomentum_def]
    apply div_lt_div_of_pos_right _ hden
    have : (l₁ : ℝ) < (l₂ : ℝ) := by exact_mod_cast h12
    nlinarith [Real.pi_pos]
  linarith [Real.strictAntiOn_cos (hmem l₁ (by omega)) (hmem l₂ h2) hlt]

/-- Strict monotonicity of the free-chain eigenvalues $l \mapsto \omega(k_{l+1})$ on `Fin N`. -/
theorem strictMono_realDispersion_unperturbedMomentum (N : ℕ) :
    StrictMono fun l : Fin N ↦ realDispersion (unperturbedMomentum N (l.1 + 1)) :=
  fun _ _ hlt ↦ realDispersion_unperturbedMomentum_strictMono_of_le N (by omega) (by omega)

/-- Eigenvector equation for the free even-sector half-chain matrix $H^{(ev)}(2)$ on
`freeHalfStandingWave M (2 * m - 1)`. -/
theorem evenHalfMatrix_two_mulVec_freeHalfStandingWave (M m : ℕ) :
    evenHalfMatrix (fun _ : Fin M ↦ (2 : ℝ)) *ᵥ freeHalfStandingWave M (2 * m - 1) =
      realDispersion (unperturbedMomentum (2 * M) (2 * m - 1)) •
        freeHalfStandingWave M (2 * m - 1) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, freeHalfStandingWave_apply]
  have hrow :
      ∑ j : Fin M,
          evenHalfMatrix (fun _ : Fin M ↦ (2 : ℝ)) i j * freeHalfStandingWave M (2 * m - 1) j =
        (if (i : ℕ) + 1 = M then (1 : ℝ) else 2) * freeHalfStandingWave M (2 * m - 1) i
          - (if h : 0 < i.1 then freeHalfStandingWave M (2 * m - 1) ⟨i.1 - 1, by omega⟩ else 0)
          - (if h : i.1 + 1 < M then freeHalfStandingWave M (2 * m - 1) ⟨i.1 + 1, h⟩ else 0) := by
    rw [← tridiag_row_sum (fun i : Fin M ↦ if (i : ℕ) + 1 = M then (1 : ℝ) else 2)]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [evenHalfMatrix_apply]; split_ifs <;> ring
  rw [hrow, freeHalfStandingWave_apply]
  have hprev :
      (if h : 0 < i.1 then freeHalfStandingWave M (2 * m - 1) ⟨i.1 - 1, by omega⟩ else 0) =
        Real.sin (unperturbedMomentum (2 * M) (2 * m - 1) * (((i : ℕ) + 1 : ℝ) - 1)) := by
    simpa only [freeHalfStandingWave_apply] using
      prev_sin_eq (unperturbedMomentum (2 * M) (2 * m - 1)) i
  rw [hprev]
  by_cases hiM : i.1 + 1 = M
  · simp only [hiM, lt_irrefl, ↓reduceDIte, ↓reduceIte, sub_zero]
    have hmid :
        Real.sin (unperturbedMomentum (2 * M) (2 * m - 1) * (((i : ℕ) + 1 : ℝ) + 1)) =
          Real.sin (unperturbedMomentum (2 * M) (2 * m - 1) * ((i : ℕ) + 1)) := by
      have hev := (isEvenState_iff _).mp (isEvenState_freeStandingWave M m) ⟨M, by omega⟩
      rw [freeStandingWave_apply, freeStandingWave_apply, reflectFin_val] at hev
      have h1 : ((M : ℕ) : ℝ) + 1 = ((i : ℕ) + 1 : ℝ) + 1 := by
        exact_mod_cast congrArg (· + 1) hiM.symm
      have h2 : ((2 * M - 1 - M : ℕ) : ℝ) + 1 = (i : ℕ) + 1 := by
        exact_mod_cast congrArg (· + 1) (by omega : 2 * M - 1 - M = i.1)
      rw [h1, h2] at hev; exact hev.symm
    linarith [discrete_laplacian_sin (unperturbedMomentum (2 * M) (2 * m - 1)) ((i : ℕ) + 1)]
  · have hlt : i.1 + 1 < M := by omega
    simp only [hiM, ↓reduceIte, hlt, freeHalfStandingWave_apply]
    rw [show (((i.1 + 1 : ℕ) : ℝ) + 1) = (((i : ℕ) + 1 : ℝ) + 1) by push_cast; ring]
    exact discrete_laplacian_sin (unperturbedMomentum (2 * M) (2 * m - 1)) ((i : ℕ) + 1)

/-- Eigenvector equation for the free odd-sector half-chain matrix $H^{(od)}(2)$ on
`freeHalfStandingWave M (2 * m)`. -/
theorem oddHalfMatrix_two_mulVec_freeHalfStandingWave (M m : ℕ) :
    oddHalfMatrix (fun _ : Fin M ↦ (2 : ℝ)) *ᵥ freeHalfStandingWave M (2 * m) =
      realDispersion (unperturbedMomentum (2 * M) (2 * m)) •
        freeHalfStandingWave M (2 * m) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, freeHalfStandingWave_apply]
  have hrow :
      ∑ j : Fin M,
          oddHalfMatrix (fun _ : Fin M ↦ (2 : ℝ)) i j * freeHalfStandingWave M (2 * m) j =
        (if (i : ℕ) + 1 = M then (3 : ℝ) else 2) * freeHalfStandingWave M (2 * m) i
          - (if h : 0 < i.1 then freeHalfStandingWave M (2 * m) ⟨i.1 - 1, by omega⟩ else 0)
          - (if h : i.1 + 1 < M then freeHalfStandingWave M (2 * m) ⟨i.1 + 1, h⟩ else 0) := by
    rw [← tridiag_row_sum (fun i : Fin M ↦ if (i : ℕ) + 1 = M then (3 : ℝ) else 2)]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [oddHalfMatrix_apply]; split_ifs <;> ring
  rw [hrow, freeHalfStandingWave_apply]
  have hprev :
      (if h : 0 < i.1 then freeHalfStandingWave M (2 * m) ⟨i.1 - 1, by omega⟩ else 0) =
        Real.sin (unperturbedMomentum (2 * M) (2 * m) * (((i : ℕ) + 1 : ℝ) - 1)) := by
    simpa only [freeHalfStandingWave_apply] using
      prev_sin_eq (unperturbedMomentum (2 * M) (2 * m)) i
  rw [hprev]
  by_cases hiM : i.1 + 1 = M
  · simp only [hiM, lt_irrefl, ↓reduceDIte, ↓reduceIte, sub_zero]
    have hmid :
        Real.sin (unperturbedMomentum (2 * M) (2 * m) * (((i : ℕ) + 1 : ℝ) + 1)) =
          -Real.sin (unperturbedMomentum (2 * M) (2 * m) * ((i : ℕ) + 1)) := by
      have hodd := (isOddState_iff _).mp (isOddState_freeStandingWave M m) ⟨M, by omega⟩
      rw [freeStandingWave_apply, freeStandingWave_apply, reflectFin_val] at hodd
      have h1 : ((M : ℕ) : ℝ) + 1 = ((i : ℕ) + 1 : ℝ) + 1 := by
        exact_mod_cast congrArg (· + 1) hiM.symm
      have h2 : ((2 * M - 1 - M : ℕ) : ℝ) + 1 = (i : ℕ) + 1 := by
        exact_mod_cast congrArg (· + 1) (by omega : 2 * M - 1 - M = i.1)
      rw [h1, h2] at hodd; linarith
    linarith [discrete_laplacian_sin (unperturbedMomentum (2 * M) (2 * m)) ((i : ℕ) + 1)]
  · have hlt : i.1 + 1 < M := by omega
    simp only [hiM, ↓reduceIte, hlt, freeHalfStandingWave_apply]
    rw [show (((i.1 + 1 : ℕ) : ℝ) + 1) = (((i : ℕ) + 1 : ℝ) + 1) by push_cast; ring]
    exact discrete_laplacian_sin (unperturbedMomentum (2 * M) (2 * m)) ((i : ℕ) + 1)

private lemma isRoot_charpoly_of_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    {μ : ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) : A.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  apply (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.scalar (Fin n) μ - A)).mp
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.scalar_apply, heig]
  ext i
  simp

/-- Characteristic polynomial factorization of the free full-chain Schrödinger matrix $H_N(0)$
over $\mathbb{R}$. -/
theorem charpoly_chainSchrodingerMatrix_zero_real (N : ℕ) :
    (chainSchrodingerMatrix (0 : Fin N → ℝ)).charpoly =
      ∏ l ∈ Finset.Icc 1 N,
        (Polynomial.X - Polynomial.C (realDispersion (unperturbedMomentum N l))) := by
  refine monic_eq_prod_X_sub_C_of_roots (Matrix.charpoly_monic _) ?_ ?_ ?_
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel]
  · intro l₁ hl₁ l₂ hl₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hl₁ hl₂
    rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt
        (realDispersion_unperturbedMomentum_strictMono_of_le N hlt (by omega)))
    · rfl
    · exact absurd heq.symm (ne_of_lt
        (realDispersion_unperturbedMomentum_strictMono_of_le N hgt (by omega)))
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    exact isRoot_charpoly_of_mulVec (freeStandingWave_ne_zero hl.1 hl.2)
      (chainSchrodingerMatrix_zero_mulVec_freeStandingWave N l)

/-- Characteristic polynomial factorization of the free even-sector half-chain matrix
$H^{(ev)}(2)$ over $\mathbb{R}$. -/
theorem charpoly_evenHalfMatrix_two_real (M : ℕ) :
    (evenHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly =
      ∏ m ∈ Finset.Icc 1 M,
        (Polynomial.X -
          Polynomial.C (realDispersion (unperturbedMomentum (2 * M) (2 * m - 1)))) := by
  refine monic_eq_prod_X_sub_C_of_roots (Matrix.charpoly_monic _) ?_ ?_ ?_
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel]
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt
        (realDispersion_unperturbedMomentum_strictMono_of_le (2 * M) (by omega) (by omega)))
    · rfl
    · exact absurd heq.symm (ne_of_lt
        (realDispersion_unperturbedMomentum_strictMono_of_le (2 * M) (by omega) (by omega)))
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact isRoot_charpoly_of_mulVec
      (freeHalfStandingWave_ne_zero (by omega) (by omega) (by omega))
      (evenHalfMatrix_two_mulVec_freeHalfStandingWave M m)

/-- Characteristic polynomial factorization of the free odd-sector half-chain matrix $H^{(od)}(2)$
over $\mathbb{R}$. -/
theorem charpoly_oddHalfMatrix_two_real (M : ℕ) :
    (oddHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).charpoly =
      ∏ m ∈ Finset.Icc 1 M,
        (Polynomial.X -
          Polynomial.C (realDispersion (unperturbedMomentum (2 * M) (2 * m)))) := by
  refine monic_eq_prod_X_sub_C_of_roots (Matrix.charpoly_monic _) ?_ ?_ ?_
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel]
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt
        (realDispersion_unperturbedMomentum_strictMono_of_le (2 * M) (by omega) (by omega)))
    · rfl
    · exact absurd heq.symm (ne_of_lt
        (realDispersion_unperturbedMomentum_strictMono_of_le (2 * M) (by omega) (by omega)))
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact isRoot_charpoly_of_mulVec
      (freeHalfStandingWave_ne_zero (by omega) (by omega) (by omega))
      (oddHalfMatrix_two_mulVec_freeHalfStandingWave M m)

/-- Characteristic polynomial factorization of the free even-sector half-chain matrix
$H^{(ev)}(2)$ over $\mathbb{C}$. -/
theorem charpoly_evenHalfMatrix_two_complex (M : ℕ) :
    (evenHalfMatrix (fun _ : Fin M ↦ (2 : ℂ))).charpoly =
      ∏ m ∈ Finset.Icc 1 M,
        (Polynomial.X -
          Polynomial.C (realDispersion (unperturbedMomentum (2 * M) (2 * m - 1)) : ℂ)) := by
  have hmap : evenHalfMatrix (fun _ : Fin M ↦ (2 : ℂ)) =
      (evenHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).map Complex.ofRealHom := by
    rw [evenHalfMatrix_map]; simp
  rw [hmap, Matrix.charpoly_map, charpoly_evenHalfMatrix_two_real, Polynomial.map_prod]
  refine Finset.prod_congr rfl (fun m _ ↦ ?_)
  simp

/-- Characteristic polynomial factorization of the free odd-sector half-chain matrix $H^{(od)}(2)$
over $\mathbb{C}$. -/
theorem charpoly_oddHalfMatrix_two_complex (M : ℕ) :
    (oddHalfMatrix (fun _ : Fin M ↦ (2 : ℂ))).charpoly =
      ∏ m ∈ Finset.Icc 1 M,
        (Polynomial.X -
          Polynomial.C (realDispersion (unperturbedMomentum (2 * M) (2 * m)) : ℂ)) := by
  have hmap : oddHalfMatrix (fun _ : Fin M ↦ (2 : ℂ)) =
      (oddHalfMatrix (fun _ : Fin M ↦ (2 : ℝ))).map Complex.ofRealHom := by
    rw [oddHalfMatrix_map]; simp
  rw [hmap, Matrix.charpoly_map, charpoly_oddHalfMatrix_two_real, Polynomial.map_prod]
  refine Finset.prod_congr rfl (fun m _ ↦ ?_)
  simp

end Papers.arxiv_1404_4325
