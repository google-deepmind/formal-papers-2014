module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, Takao Komatsu,
   Jong-Jin Seo, "Barnes-type Daehee polynomials", arXiv:1401.3079,
   https://arxiv.org/abs/1401.3079. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_3079.BarnesDaeheeDefs

/-!
# Connection Identities with Higher-Order Frobenius-Euler and Bernoulli Polynomials

This module establishes the Sheffer connection identities expressing Barnes-type Daehee
polynomials of the first and second kind in terms of higher-order Frobenius-Euler polynomials
$H_m^{(s)}(x \mid \lambda)$ and higher-order Bernoulli polynomials $\mathfrak{B}_m^{(s)}(x)$,
following Sections 3.9 and 3.10 of Kim, Kim, Komatsu, and Seo, *Barnes-type Daehee polynomials*
(`arXiv:1401.3079`), together with a concrete multi-parameter non-vacuity witness.

## Main declarations

- `daeheeFirstPoly_eq_sum_frobeniusEulerPoly`, `daeheeFirst_eq_sum_frobeniusEuler`: expansion of
  $D_n(x \mid a_1, \dots, a_r)$ in the higher-order Frobenius-Euler basis
  $H_m^{(s)}(x \mid \lambda)$.
- `daeheeSecondPoly_eq_sum_frobeniusEulerPoly`, `daeheeSecond_eq_sum_frobeniusEuler`: expansion of
  $\widehat{D}_n(x \mid a_1, \dots, a_r)$ in the higher-order Frobenius-Euler basis
  $H_m^{(s)}(x \mid \lambda)$.
- `daeheeFirstPoly_eq_sum_higherBernoulliPoly`, `daeheeFirst_eq_sum_higherBernoulli`: expansion of
  $D_n(x \mid a_1, \dots, a_r)$ in the higher-order Bernoulli basis $\mathfrak{B}_m^{(s)}(x)$.
- `daeheeSecondPoly_eq_sum_higherBernoulliPoly`, `daeheeSecond_eq_sum_higherBernoulli`: expansion
  of $\widehat{D}_n(x \mid a_1, \dots, a_r)$ in the higher-order Bernoulli basis
  $\mathfrak{B}_m^{(s)}(x)$.
- `exists_barnes_daehee_witness`: concrete multi-parameter non-vacuity witness at $r = 2$,
  $a = (2, 3)$, $\lambda = -1$, $s = 2$ with explicit degree-$0$ and degree-$1$ evaluations.

## Source correspondence

Source file: `main.tex` (`arXiv:1401.3079`):
- Section 3.9, Theorem 9, Eqs. (43)–(44) (lines 884–927):
  `daeheeFirstPoly_eq_sum_frobeniusEulerPoly`, `daeheeFirst_eq_sum_frobeniusEuler`,
  `daeheeSecondPoly_eq_sum_frobeniusEulerPoly`, `daeheeSecond_eq_sum_frobeniusEuler`.
- Section 3.10, Theorem 10, Eqs. (46)–(47) (lines 945–984):
  `daeheeFirstPoly_eq_sum_higherBernoulliPoly`, `daeheeFirst_eq_sum_higherBernoulli`,
  `daeheeSecondPoly_eq_sum_higherBernoulliPoly`, `daeheeSecond_eq_sum_higherBernoulli`.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_1401_3079

/-! ### 1. Umbral and substitution helpers for connection constants -/

private lemma subst_prod_of_hasSubst {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧) {b : ℂ⟦X⟧}
    (hb : PowerSeries.HasSubst b) :
    (∏ i ∈ s, f i).subst b = ∏ i ∈ s, (f i).subst b := by
  rw [← PowerSeries.coe_substAlgHom hb (R := ℂ), map_prod]

private lemma inv_prod_of_constantCoeff_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  have hc : PowerSeries.constantCoeff (∏ i ∈ s, f i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr hf
  refine (PowerSeries.inv_eq_iff_mul_eq_one hc).mpr ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i hi ↦ PowerSeries.inv_mul_cancel _ (hf i hi)

private lemma inv_subst_prod_expDivX_log {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) :
    ((∏ j : Fin r, expDivX (a j)).subst (PowerSeries.log ℂ))⁻¹ = daeheeFirstKernel a := by
  rw [subst_prod_of_hasSubst Finset.univ (fun j ↦ expDivX (a j)) PowerSeries.HasSubst.log]
  have hsub_ne : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      PowerSeries.constantCoeff ((expDivX (a j)).subst (PowerSeries.log ℂ)) ≠ 0 := by
    intro j _
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero PowerSeries.constantCoeff_log]
    simpa using ha j
  rw [inv_prod_of_constantCoeff_ne_zero Finset.univ _ hsub_ne, daeheeFirstKernel_def]
  exact Finset.prod_congr rfl fun j _ ↦ inv_subst_expDivX_log (ha j)

private lemma inv_subst_prod_expDivX_mul_inv_exp_log {r : ℕ} {a : Fin r → ℂ}
    (ha : ∀ j, a j ≠ 0) :
    ((∏ j : Fin r,
        (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹)).subst
      (PowerSeries.log ℂ))⁻¹ = daeheeSecondKernel a := by
  rw [subst_prod_of_hasSubst Finset.univ _ PowerSeries.HasSubst.log]
  have hsub_ne : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      PowerSeries.constantCoeff
        ((expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹).subst
          (PowerSeries.log ℂ)) ≠ 0 := by
    intro j _
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero PowerSeries.constantCoeff_log]
    simpa [constantCoeff_rescale_exp] using ha j
  rw [inv_prod_of_constantCoeff_ne_zero Finset.univ _ hsub_ne, daeheeSecondKernel_def]
  exact Finset.prod_congr rfl fun j _ ↦ inv_subst_expDivX_mul_exp_log (ha j)

private lemma umbralPair_mul_log_pow_X_pow_of_lt (K : ℂ⟦X⟧) {m n : ℕ} (hnm : n < m) :
    umbralPair (K * (PowerSeries.log ℂ) ^ m) (Polynomial.X ^ n) = 0 := by
  rw [umbralPair_X_pow]
  have hlog0 : PowerSeries.constantCoeff (PowerSeries.log ℂ) = 0 := by simp
  have hord : (n : ℕ∞) < ((PowerSeries.log ℂ) ^ m).order :=
    lt_of_lt_of_le (mod_cast hnm) (PowerSeries.le_order_pow_of_constantCoeff_eq_zero m hlog0)
  rw [PowerSeries.coeff_mul_of_lt_order hord, mul_zero]

private lemma umbralOp_X_pow_X_pow (j n : ℕ) :
    umbralOp (PowerSeries.X ^ j) (Polynomial.X ^ n) =
      (n.descFactorial j : ℂ) • (Polynomial.X : ℂ[X]) ^ (n - j) := by
  rw [umbralOp_X_pow_monomial]
  by_cases hjn : j ≤ n
  · rw [Finset.sum_eq_single j]
    · rw [PowerSeries.coeff_X_pow_self, one_smul]
    · intro k _ hkj
      rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, zero_smul,
        smul_zero]
    · intro hj
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) hj
  · have hlt : n < j := Nat.lt_of_not_le hjn
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_smul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := by have := Finset.mem_range.mp hk; omega
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hkj, zero_smul, smul_zero]

private lemma subst_frobeniusEuler_g_log (lam : ℂ) (s : ℕ) :
    (((PowerSeries.exp ℂ - PowerSeries.C lam) * PowerSeries.C (1 - lam)⁻¹) ^ s).subst
        (PowerSeries.log ℂ) =
      PowerSeries.C ((1 - lam)⁻¹ ^ s) * (PowerSeries.X + PowerSeries.C (1 - lam)) ^ s := by
  rw [PowerSeries.subst_pow PowerSeries.HasSubst.log,
    PowerSeries.subst_mul PowerSeries.HasSubst.log,
    PowerSeries.subst_sub PowerSeries.HasSubst.log, PowerSeries.subst_exp_log ℂ,
    PowerSeries.subst_C, PowerSeries.subst_C, mul_pow, ← map_pow, mul_comm]
  change MvPowerSeries.C ((1 - lam)⁻¹ ^ s) * (1 + PowerSeries.X - MvPowerSeries.C lam) ^ s =
    MvPowerSeries.C ((1 - lam)⁻¹ ^ s) * (PowerSeries.X + MvPowerSeries.C (1 - lam)) ^ s
  congr 2
  rw [map_sub, map_one]
  ring

private lemma frobeniusEuler_connection_coeff (K : ℂ⟦X⟧) {lam : ℂ} (hlam : lam ≠ 1) (s : ℕ)
    {m n : ℕ} (hmn : m ≤ n) :
    umbralPair
        ((((PowerSeries.exp ℂ - PowerSeries.C lam) * PowerSeries.C (1 - lam)⁻¹) ^ s).subst
            (PowerSeries.log ℂ) * K * (PowerSeries.log ℂ) ^ m)
        (Polynomial.X ^ n) / (m.factorial : ℂ) =
      ∑ j ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - j + 1),
        (s.choose j : ℂ) * ((n - j).choose l : ℂ) * (n.descFactorial j : ℂ) *
          (1 - lam)⁻¹ ^ j * (Nat.signedStirlingFirst (n - j - l) m : ℂ) *
          umbralPair K (Polynomial.X ^ l) := by
  have h1lam : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [subst_frobeniusEuler_g_log,
    show PowerSeries.C ((1 - lam)⁻¹ ^ s) * (PowerSeries.X + PowerSeries.C (1 - lam)) ^ s * K *
        (PowerSeries.log ℂ) ^ m =
      PowerSeries.C ((1 - lam)⁻¹ ^ s) *
        ((K * (PowerSeries.log ℂ) ^ m) * (PowerSeries.X + PowerSeries.C (1 - lam)) ^ s) by ring,
    umbralPair_C_mul_left, umbralPair_mul]
  have hpow :
      (PowerSeries.X + PowerSeries.C (1 - lam)) ^ s =
        ∑ j ∈ Finset.range (s + 1),
          ((s.choose j : ℂ) * (1 - lam) ^ (s - j)) • (PowerSeries.X : ℂ⟦X⟧) ^ j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_pow, PowerSeries.smul_eq_C_mul, map_mul, map_natCast]
    ring
  rw [hpow, map_sum, LinearMap.sum_apply, umbralPair_sum_right]
  have hterm :
      ∑ j ∈ Finset.range (s + 1),
        umbralPair (K * (PowerSeries.log ℂ) ^ m)
          (umbralOp (((s.choose j : ℂ) * (1 - lam) ^ (s - j)) • PowerSeries.X ^ j)
            (Polynomial.X ^ n)) =
        ∑ j ∈ Finset.range (min s (n - m) + 1),
          (s.choose j : ℂ) * (1 - lam) ^ (s - j) * (n.descFactorial j : ℂ) *
            umbralPair (K * (PowerSeries.log ℂ) ^ m) (Polynomial.X ^ (n - j)) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left s (n - m))))]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, umbralPair_smul_right, umbralOp_X_pow_X_pow,
        umbralPair_smul_right]
      ring
    · intro j hj hjm
      simp only [Finset.mem_range] at hj hjm
      rw [map_smul, LinearMap.smul_apply, umbralPair_smul_right, umbralOp_X_pow_X_pow,
        umbralPair_smul_right]
      by_cases hjn : j ≤ n
      · rw [umbralPair_mul_log_pow_X_pow_of_lt K (by omega), mul_zero, mul_zero]
      · rw [Nat.descFactorial_of_lt (Nat.lt_of_not_le hjn), Nat.cast_zero, zero_mul, mul_zero]
  rw [hterm, Finset.mul_sum, Finset.sum_div]
  have hmid :
      ∑ j ∈ Finset.range (min s (n - m) + 1),
        (1 - lam)⁻¹ ^ s *
            ((s.choose j : ℂ) * (1 - lam) ^ (s - j) * (n.descFactorial j : ℂ) *
              umbralPair (K * (PowerSeries.log ℂ) ^ m) (Polynomial.X ^ (n - j))) /
          (m.factorial : ℂ) =
        ∑ j ∈ Finset.range (min s (n - m) + 1), ∑ l ∈ Finset.range (n - m - j + 1),
          (s.choose j : ℂ) * ((n - j).choose l : ℂ) * (n.descFactorial j : ℂ) *
            (1 - lam)⁻¹ ^ j * (Nat.signedStirlingFirst (n - j - l) m : ℂ) *
            umbralPair K (Polynomial.X ^ l) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < min s (n - m) + 1 := Finset.mem_range.mp hj
    have hjs : j ≤ s := by omega
    have hjnm : j ≤ n - m := by omega
    have hinv : (1 - lam)⁻¹ ^ s * (1 - lam) ^ (s - j) = (1 - lam)⁻¹ ^ j := by
      calc
        (1 - lam)⁻¹ ^ s * (1 - lam) ^ (s - j)
            = (1 - lam)⁻¹ ^ (j + (s - j)) * (1 - lam) ^ (s - j) := by rw [Nat.add_sub_of_le hjs]
        _ = (1 - lam)⁻¹ ^ j * ((1 - lam)⁻¹ * (1 - lam)) ^ (s - j) := by
              rw [pow_add, mul_assoc, mul_pow]
        _ = (1 - lam)⁻¹ ^ j := by rw [inv_mul_cancel₀ h1lam, one_pow, mul_one]
    rw [umbralPair_mul_log_pow_X_pow K (by omega : m ≤ n - j),
      show n - j - m = n - m - j by omega, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc
      (1 - lam)⁻¹ ^ s *
          ((s.choose j : ℂ) * (1 - lam) ^ (s - j) * (n.descFactorial j : ℂ) *
            ((m.factorial : ℂ) *
              (((n - j).choose l : ℂ) * (Nat.signedStirlingFirst (n - j - l) m : ℂ) *
                umbralPair K (Polynomial.X ^ l)))) /
        (m.factorial : ℂ)
          = ((m.factorial : ℂ) / (m.factorial : ℂ)) *
              (((1 - lam)⁻¹ ^ s * (1 - lam) ^ (s - j)) * (s.choose j : ℂ) *
                ((n - j).choose l : ℂ) * (n.descFactorial j : ℂ) *
                (Nat.signedStirlingFirst (n - j - l) m : ℂ) *
                umbralPair K (Polynomial.X ^ l)) := by ring
      _ = (s.choose j : ℂ) * ((n - j).choose l : ℂ) * (n.descFactorial j : ℂ) *
            (1 - lam)⁻¹ ^ j * (Nat.signedStirlingFirst (n - j - l) m : ℂ) *
            umbralPair K (Polynomial.X ^ l) := by
            rw [div_self hm0, one_mul, hinv]
            ring
  rw [hmid]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right s (n - m)))) ?_
  intro j hj hjm
  simp only [Finset.mem_range] at hj hjm
  have hsj : s < j := by omega
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [Nat.choose_eq_zero_of_lt hsj, Nat.cast_zero]
  ring

private lemma subst_expDivX_one_pow_log (s : ℕ) :
    (expDivX 1 ^ s).subst (PowerSeries.log ℂ) = logDivX⁻¹ ^ s := by
  have h1 : (expDivX 1).subst (PowerSeries.log ℂ) = logDivX⁻¹ := by
    have hmul := subst_expDivX_log_mul_logDivX 1
    rw [binomDivX_one] at hmul
    calc
      (expDivX 1).subst (PowerSeries.log ℂ)
          = (expDivX 1).subst (PowerSeries.log ℂ) * (logDivX * logDivX⁻¹) := by
            rw [logDivX_mul_inv, mul_one]
      _ = ((expDivX 1).subst (PowerSeries.log ℂ) * logDivX) * logDivX⁻¹ := by ring
      _ = logDivX⁻¹ := by rw [hmul, one_mul]
  rw [PowerSeries.subst_pow PowerSeries.HasSubst.log, h1]

private lemma higherBernoulli_connection_coeff (K : ℂ⟦X⟧) (s : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    umbralPair
        ((expDivX 1 ^ s).subst (PowerSeries.log ℂ) * K * (PowerSeries.log ℂ) ^ m)
        (Polynomial.X ^ n) / (m.factorial : ℂ) =
      ∑ i ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - i + 1),
        (n.choose i : ℂ) * ((n - i).choose l : ℂ) * cauchyOrder s i *
          (Nat.signedStirlingFirst (n - i - l) m : ℂ) * umbralPair K (Polynomial.X ^ l) := by
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [subst_expDivX_one_pow_log,
    show logDivX⁻¹ ^ s * K * (PowerSeries.log ℂ) ^ m =
      (K * (PowerSeries.log ℂ) ^ m) * logDivX⁻¹ ^ s by ring,
    umbralPair_mul, umbralOp_cauchyOrder_X_pow, umbralPair_sum_right]
  have htrunc :
      ∑ i ∈ Finset.range (n + 1),
        umbralPair (K * (PowerSeries.log ℂ) ^ m)
          (((n.choose i : ℂ) * cauchyOrder s i) • (Polynomial.X : ℂ[X]) ^ (n - i)) =
        ∑ i ∈ Finset.range (n - m + 1),
          ((n.choose i : ℂ) * cauchyOrder s i) *
            umbralPair (K * (PowerSeries.log ℂ) ^ m) (Polynomial.X ^ (n - i)) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n - m + 1 ≤ n + 1))]
    · exact Finset.sum_congr rfl fun i _ ↦ umbralPair_smul_right _ _ _
    · intro i hi him
      simp only [Finset.mem_range] at hi him
      rw [umbralPair_smul_right, umbralPair_mul_log_pow_X_pow_of_lt K (by omega), mul_zero]
  rw [htrunc, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hinm : i ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [umbralPair_mul_log_pow_X_pow K (by omega : m ≤ n - i),
    show n - i - m = n - m - i by omega, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc
    (n.choose i : ℂ) * cauchyOrder s i *
        ((m.factorial : ℂ) *
          (((n - i).choose l : ℂ) * (Nat.signedStirlingFirst (n - i - l) m : ℂ) *
            umbralPair K (Polynomial.X ^ l))) /
      (m.factorial : ℂ)
        = ((m.factorial : ℂ) / (m.factorial : ℂ)) *
            ((n.choose i : ℂ) * ((n - i).choose l : ℂ) * cauchyOrder s i *
              (Nat.signedStirlingFirst (n - i - l) m : ℂ) *
              umbralPair K (Polynomial.X ^ l)) := by ring
    _ = (n.choose i : ℂ) * ((n - i).choose l : ℂ) * cauchyOrder s i *
          (Nat.signedStirlingFirst (n - i - l) m : ℂ) * umbralPair K (Polynomial.X ^ l) := by
          rw [div_self hm0, one_mul]

/-! ### 2. Relations with higher-order Frobenius-Euler polynomials -/

/-- Polynomial connection identity expressing the Barnes-type Daehee polynomial of the first kind
$D_n(X \mid a_1, \dots, a_r)$ as a linear combination of higher-order Frobenius-Euler polynomials
$H_m^{(s)}(X \mid \lambda)$ for $a_1, \dots, a_r \neq 0$ and $\lambda \neq 1$. -/
theorem daeheeFirstPoly_eq_sum_frobeniusEulerPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    {lam : ℂ} (hlam : lam ≠ 1) (s n : ℕ) :
    daeheeFirstPoly n a =
      ∑ m ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - j + 1),
          (s.choose j : ℂ) * ((n - j).choose l : ℂ) * (n.descFactorial j : ℂ) *
            (1 - lam)⁻¹ ^ j * (Nat.signedStirlingFirst (n - j - l) m : ℂ) *
            daeheeFirstNum l a) •
          frobeniusEulerPoly s m lam := by
  have hconn := (isShefferFor_daeheeFirst ha).eq_sum_connection
    (isShefferFor_frobeniusEuler hlam s) n
  rw [hconn]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  congr 1
  rw [compInv_exp_sub_one, PowerSeries.subst_X PowerSeries.HasSubst.log,
    inv_subst_prod_expDivX_log ha, frobeniusEuler_connection_coeff _ hlam s hmn]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [umbralPair_daeheeFirstKernel_X_pow]

/-- Pointwise connection identity expressing the Barnes-type Daehee polynomial of the first kind
$D_n(x \mid a_1, \dots, a_r)$ in terms of higher-order Frobenius-Euler polynomials
$H_m^{(s)}(x \mid \lambda)$ for $a_1, \dots, a_r \neq 0$ and $\lambda \neq 1$. -/
theorem daeheeFirst_eq_sum_frobeniusEuler {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    {lam : ℂ} (hlam : lam ≠ 1) (s n : ℕ) (x : ℂ) :
    daeheeFirst n x a =
      ∑ m ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - j + 1),
          (s.choose j : ℂ) * ((n - j).choose l : ℂ) * (n.descFactorial j : ℂ) *
            (1 - lam)⁻¹ ^ j * (Nat.signedStirlingFirst (n - j - l) m : ℂ) *
            daeheeFirstNum l a) *
          frobeniusEuler s m x lam := by
  have h := congrArg (Polynomial.eval x) (daeheeFirstPoly_eq_sum_frobeniusEulerPoly ha hlam s n)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul] using h

/-- Polynomial connection identity expressing the Barnes-type Daehee polynomial of the second kind
$\widehat{D}_n(X \mid a_1, \dots, a_r)$ as a linear combination of higher-order Frobenius-Euler
polynomials $H_m^{(s)}(X \mid \lambda)$ for $a_1, \dots, a_r \neq 0$ and $\lambda \neq 1$. -/
theorem daeheeSecondPoly_eq_sum_frobeniusEulerPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    {lam : ℂ} (hlam : lam ≠ 1) (s n : ℕ) :
    daeheeSecondPoly n a =
      ∑ m ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - j + 1),
          (s.choose j : ℂ) * ((n - j).choose l : ℂ) * (n.descFactorial j : ℂ) *
            (1 - lam)⁻¹ ^ j * (Nat.signedStirlingFirst (n - j - l) m : ℂ) *
            daeheeSecondNum l a) •
          frobeniusEulerPoly s m lam := by
  have hconn := (isShefferFor_daeheeSecond ha).eq_sum_connection
    (isShefferFor_frobeniusEuler hlam s) n
  rw [hconn]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  congr 1
  rw [compInv_exp_sub_one, PowerSeries.subst_X PowerSeries.HasSubst.log,
    inv_subst_prod_expDivX_mul_inv_exp_log ha, frobeniusEuler_connection_coeff _ hlam s hmn]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [umbralPair_daeheeSecondKernel_X_pow]

/-- Pointwise connection identity expressing the Barnes-type Daehee polynomial of the second kind
$\widehat{D}_n(x \mid a_1, \dots, a_r)$ in terms of higher-order Frobenius-Euler polynomials
$H_m^{(s)}(x \mid \lambda)$ for $a_1, \dots, a_r \neq 0$ and $\lambda \neq 1$. -/
theorem daeheeSecond_eq_sum_frobeniusEuler {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    {lam : ℂ} (hlam : lam ≠ 1) (s n : ℕ) (x : ℂ) :
    daeheeSecond n x a =
      ∑ m ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - j + 1),
          (s.choose j : ℂ) * ((n - j).choose l : ℂ) * (n.descFactorial j : ℂ) *
            (1 - lam)⁻¹ ^ j * (Nat.signedStirlingFirst (n - j - l) m : ℂ) *
            daeheeSecondNum l a) *
          frobeniusEuler s m x lam := by
  have h := congrArg (Polynomial.eval x) (daeheeSecondPoly_eq_sum_frobeniusEulerPoly ha hlam s n)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul] using h

/-! ### 3. Relations with higher-order Bernoulli polynomials -/

/-- Polynomial connection identity expressing the Barnes-type Daehee polynomial of the first kind
$D_n(X \mid a_1, \dots, a_r)$ as a linear combination of higher-order Bernoulli polynomials
$\mathfrak{B}_m^{(s)}(X)$ via higher-order Cauchy numbers $\mathfrak{C}_i^{(s)}$ for
$a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirstPoly_eq_sum_higherBernoulliPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (s n : ℕ) :
    daeheeFirstPoly n a =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - i + 1),
          (n.choose i : ℂ) * ((n - i).choose l : ℂ) * cauchyOrder s i *
            (Nat.signedStirlingFirst (n - i - l) m : ℂ) * daeheeFirstNum l a) •
          higherBernoulliPoly s m := by
  have hconn := (isShefferFor_daeheeFirst ha).eq_sum_connection
    (isShefferFor_higherBernoulli s) n
  rw [hconn]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  congr 1
  rw [compInv_exp_sub_one, PowerSeries.subst_X PowerSeries.HasSubst.log,
    inv_subst_prod_expDivX_log ha, higherBernoulli_connection_coeff _ s hmn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [umbralPair_daeheeFirstKernel_X_pow]

/-- Pointwise connection identity expressing the Barnes-type Daehee polynomial of the first kind
$D_n(x \mid a_1, \dots, a_r)$ in terms of higher-order Bernoulli polynomials
$\mathfrak{B}_m^{(s)}(x)$ via higher-order Cauchy numbers $\mathfrak{C}_i^{(s)}$ for
$a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirst_eq_sum_higherBernoulli {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (s n : ℕ) (x : ℂ) :
    daeheeFirst n x a =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - i + 1),
          (n.choose i : ℂ) * ((n - i).choose l : ℂ) * cauchyOrder s i *
            (Nat.signedStirlingFirst (n - i - l) m : ℂ) * daeheeFirstNum l a) *
          higherBernoulli s m x := by
  have h := congrArg (Polynomial.eval x) (daeheeFirstPoly_eq_sum_higherBernoulliPoly ha s n)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul] using h

/-- Polynomial connection identity expressing the Barnes-type Daehee polynomial of the second kind
$\widehat{D}_n(X \mid a_1, \dots, a_r)$ as a linear combination of higher-order Bernoulli
polynomials $\mathfrak{B}_m^{(s)}(X)$ via higher-order Cauchy numbers $\mathfrak{C}_i^{(s)}$ for
$a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecondPoly_eq_sum_higherBernoulliPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (s n : ℕ) :
    daeheeSecondPoly n a =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - i + 1),
          (n.choose i : ℂ) * ((n - i).choose l : ℂ) * cauchyOrder s i *
            (Nat.signedStirlingFirst (n - i - l) m : ℂ) * daeheeSecondNum l a) •
          higherBernoulliPoly s m := by
  have hconn := (isShefferFor_daeheeSecond ha).eq_sum_connection
    (isShefferFor_higherBernoulli s) n
  rw [hconn]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  congr 1
  rw [compInv_exp_sub_one, PowerSeries.subst_X PowerSeries.HasSubst.log,
    inv_subst_prod_expDivX_mul_inv_exp_log ha, higherBernoulli_connection_coeff _ s hmn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [umbralPair_daeheeSecondKernel_X_pow]

/-- Pointwise connection identity expressing the Barnes-type Daehee polynomial of the second kind
$\widehat{D}_n(x \mid a_1, \dots, a_r)$ in terms of higher-order Bernoulli polynomials
$\mathfrak{B}_m^{(s)}(x)$ via higher-order Cauchy numbers $\mathfrak{C}_i^{(s)}$ for
$a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecond_eq_sum_higherBernoulli {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (s n : ℕ) (x : ℂ) :
    daeheeSecond n x a =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n - m + 1), ∑ l ∈ Finset.range (n - m - i + 1),
          (n.choose i : ℂ) * ((n - i).choose l : ℂ) * cauchyOrder s i *
            (Nat.signedStirlingFirst (n - i - l) m : ℂ) * daeheeSecondNum l a) *
          higherBernoulli s m x := by
  have h := congrArg (Polynomial.eval x) (daeheeSecondPoly_eq_sum_higherBernoulliPoly ha s n)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul] using h

/-! ### 4. Intended-domain non-vacuity witness -/

private lemma coeff_one_mul_inv_binomDivX {b : ℂ} (hb : b ≠ 0) :
    PowerSeries.coeff 1 (logDivX * (binomDivX b)⁻¹) = -1 / 2 := by
  have hbin1 : PowerSeries.coeff 1 (binomDivX b) = b * (b - 1) / 2 := by
    rw [coeff_binomDivX, PowerSeries.coeff_binomialSeries_eq_descPochhammer]
    simp only [descPochhammer_succ_right, descPochhammer_zero, one_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_zero, sub_zero,
      show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat, eq_ratCast]
    push_cast
    ring
  have hinv1 : PowerSeries.coeff 1 (binomDivX b)⁻¹ = -(b - 1) / (2 * b) := by
    have hmul := congrArg (PowerSeries.coeff 1) (binomDivX_mul_inv hb)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero] at hmul
    simp only [Nat.sub_zero, tsub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_binomDivX, PowerSeries.constantCoeff_inv, hbin1] at hmul
    apply mul_left_cancel₀ hb
    have hmul' : b * PowerSeries.coeff 1 (binomDivX b)⁻¹ = -(b * (b - 1) / 2 * b⁻¹) :=
      eq_neg_of_add_eq_zero_left hmul
    rw [hmul']
    field_simp [hb]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, tsub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_logDivX, PowerSeries.constantCoeff_inv, constantCoeff_binomDivX, coeff_logDivX,
    hinv1]
  norm_num
  field_simp [hb]
  ring

/-- Concrete multi-parameter non-vacuity witness at $r = 2$, $a = (2, 3)$, $\lambda = -1$, and
$s = 2$: all parameters satisfy the non-degeneracy hypotheses ($a_j \neq 0$, $a_0 \neq a_1$,
$a_j \neq 1$, $\lambda \neq 1$), the degree-$0$ evaluations satisfy
$D_0(0 \mid 2, 3) = \widehat{D}_0(0 \mid 2, 3) = \frac{1}{6} \neq 0$, and the degree-$1$
Barnes-type Daehee numbers of the first and second kind are distinct:
$D_1(2, 3) = -\frac{5}{12} \neq \frac{5}{12} = \widehat{D}_1(2, 3)$. -/
theorem exists_barnes_daehee_witness :
    ∃ (a : Fin 2 → ℂ) (lam : ℂ) (s : ℕ),
      a 0 = 2 ∧ a 1 = 3 ∧ (∀ j, a j ≠ 0) ∧ a 0 ≠ a 1 ∧ (∀ j, a j ≠ 1) ∧
        lam = -1 ∧ lam ≠ 1 ∧ s = 2 ∧
        daeheeFirst 0 0 a = 1 / 6 ∧
        daeheeSecond 0 0 a = 1 / 6 ∧
        daeheeFirstNum 1 a = -5 / 12 ∧
        daeheeSecondNum 1 a = 5 / 12 ∧
        daeheeFirstNum 1 a ≠ daeheeSecondNum 1 a := by
  let a : Fin 2 → ℂ := ![2, 3]
  have ha0 : a 0 = 2 := rfl
  have ha1 : a 1 = 3 := rfl
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h3ne : (3 : ℂ) ≠ 0 := by norm_num
  have hne0 : ∀ j : Fin 2, a j ≠ 0 := by
    intro j
    fin_cases j <;> simp [a]
  have hne1 : ∀ j : Fin 2, a j ≠ 1 := by
    intro j
    fin_cases j <;> norm_num [a]
  have hfirst0 : daeheeFirst 0 0 a = 1 / 6 := by
    rw [daeheeFirst_zero, Fin.prod_univ_two, ha0, ha1]
    norm_num
  have hsecond0 : daeheeSecond 0 0 a = 1 / 6 := by
    rw [daeheeSecond_zero, Fin.prod_univ_two, ha0, ha1]
    norm_num
  have hk0 : PowerSeries.coeff 0 (daeheeFirstKernel a) = 1 / 6 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_daeheeFirstKernel,
      Fin.prod_univ_two, ha0, ha1]
    norm_num
  have hk1 : PowerSeries.coeff 1 (daeheeFirstKernel a) = -5 / 12 := by
    rw [daeheeFirstKernel_def, Fin.prod_univ_two, ha0, ha1, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, tsub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_logDivX, PowerSeries.constantCoeff_inv, constantCoeff_binomDivX,
      coeff_one_mul_inv_binomDivX h2ne, coeff_one_mul_inv_binomDivX h3ne]
    norm_num
  have hfirst1 : daeheeFirstNum 1 a = -5 / 12 := by
    rw [← umbralPair_daeheeFirstKernel_X_pow, umbralPair_X_pow, Nat.factorial_one, Nat.cast_one,
      one_mul, hk1]
  have hsecond1 : daeheeSecondNum 1 a = 5 / 12 := by
    rw [← umbralPair_daeheeSecondKernel_X_pow, umbralPair_X_pow, Nat.factorial_one, Nat.cast_one,
      one_mul, daeheeSecondKernel_eq_mul_binomialSeries, Fin.sum_univ_two, ha0, ha1,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hbin0 : PowerSeries.coeff 0 (PowerSeries.binomialSeries ℂ ((2 : ℂ) + 3)) = 1 := by
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hbin1 : PowerSeries.coeff 1 (PowerSeries.binomialSeries ℂ ((2 : ℂ) + 3)) = 5 := by
      rw [PowerSeries.coeff_binomialSeries_eq_descPochhammer]
      simp [descPochhammer_succ_right]
      norm_num
    simp only [Nat.sub_zero, tsub_self, hk0, hk1, hbin0, hbin1]
    norm_num
  refine ⟨a, -1, 2, ha0, ha1, hne0, ?_, hne1, rfl, ?_, rfl, hfirst0, hsecond0, hfirst1,
    hsecond1, ?_⟩
  · rw [ha0, ha1]; norm_num
  · norm_num
  · rw [hfirst1, hsecond1]; norm_num

end Papers.arxiv_1401_3079
