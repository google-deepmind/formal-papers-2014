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
# Explicit Expressions, Sheffer, Difference, Differentiation, and Falling-Factorial Identities

This module formalizes the explicit representations and core umbral identities for the
Barnes-type Daehee polynomials of the first and second kind, $D_n(x \mid a_1, \dots, a_r)$ and
$\widehat{D}_n(x \mid a_1, \dots, a_r)$, following Section 3 of Kim, Kim, Komatsu, and Seo,
*Barnes-type Daehee polynomials* (`arXiv:1401.3079`).

Specifically, it establishes:
1. Explicit expressions in terms of Barnes' multiple Bernoulli polynomials, monomials with signed
   Stirling numbers of the first kind, and falling factorials (Theorem 1).
2. The Sheffer binomial addition identities (Theorem 2).
3. The forward-difference identities (Theorem 3).
4. The differentiation identities expressing $\frac{\mathrm{d}}{\mathrm{d}x} D_n(x \mid a)$ and
   $\frac{\mathrm{d}}{\mathrm{d}x} \widehat{D}_n(x \mid a)$ as linear combinations of lower-degree
   Barnes-type Daehee polynomials (Theorem 5).
5. The polynomial falling-factorial expansions via the Sheffer connection-constant formula
   (Theorem 8).

## Main declarations

- `daeheeFirstPoly_eq_sum_barnesBernoulliPoly`, `daeheeFirst_eq_sum_barnesBernoulli`,
  `daeheeSecondPoly_eq_sum_barnesBernoulliPoly`, `daeheeSecond_eq_sum_barnesBernoulli`:
  expansions in terms of Barnes' multiple Bernoulli polynomials and signed Stirling numbers of
  the first kind.
- `daeheeFirstPoly_eq_sum_stirling_pow`, `daeheeFirst_eq_sum_stirling_pow`,
  `daeheeSecondPoly_eq_sum_stirling_pow`, `daeheeSecond_eq_sum_stirling_pow`:
  monomial expansions with coefficients built from signed Stirling numbers and Barnes-type Daehee
  numbers.
- `daeheeFirst_eq_sum_descPochhammer`, `daeheeSecond_eq_sum_descPochhammer`:
  pointwise falling-factorial expansions via direct umbral pairing (valid without requiring
  $a_j \ne 0$).
- `daeheeFirst_add`, `daeheeSecond_add`: Sheffer binomial addition identities.
- `daeheeFirst_add_one_sub`, `daeheeSecond_add_one_sub`: forward-difference relations.
- `derivative_daeheeFirstPoly`, `eval_derivative_daeheeFirstPoly`, `derivative_daeheeSecondPoly`,
  `eval_derivative_daeheeSecondPoly`: formal differentiation formulas.
- `daeheeFirstPoly_eq_sum_descPochhammer`, `daeheeSecondPoly_eq_sum_descPochhammer`:
  polynomial falling-factorial expansions via the Sheffer connection-constant formula.

## Source correspondence

Source file: `main.tex` (`arXiv:1401.3079`):
- Section 3.1, Theorem 1, Eqs. (16)–(21) (lines 245–350):
  - Eq. (16): `daeheeFirstPoly_eq_sum_barnesBernoulliPoly`, `daeheeFirst_eq_sum_barnesBernoulli`.
  - Eq. (17): `daeheeFirstPoly_eq_sum_stirling_pow`, `daeheeFirst_eq_sum_stirling_pow`.
  - Eq. (18): `daeheeFirst_eq_sum_descPochhammer`.
  - Eq. (19): `daeheeSecondPoly_eq_sum_barnesBernoulliPoly`,
    `daeheeSecond_eq_sum_barnesBernoulli`.
  - Eq. (20): `daeheeSecondPoly_eq_sum_stirling_pow`, `daeheeSecond_eq_sum_stirling_pow`.
  - Eq. (21): `daeheeSecond_eq_sum_descPochhammer`.
- Section 3.2, Theorem 2, Eqs. (25)–(26) (lines 356–380):
  - Eq. (25): `daeheeFirst_add`.
  - Eq. (26): `daeheeSecond_add`.
- Section 3.3, Theorem 3, Eqs. (27)–(28) (lines 387–407):
  - Eq. (27): `daeheeFirst_add_one_sub`.
  - Eq. (28): `daeheeSecond_add_one_sub`.
- Section 3.5, Theorem 5, Eqs. (33)–(34) (lines 509–542):
  - Eq. (33): `derivative_daeheeFirstPoly`, `eval_derivative_daeheeFirstPoly`.
  - Eq. (34): `derivative_daeheeSecondPoly`, `eval_derivative_daeheeSecondPoly`.
- Section 3.8, Theorem 8, Eqs. (41)–(42) (lines 842–871):
  - Eq. (41): `daeheeFirstPoly_eq_sum_descPochhammer`.
  - Eq. (42): `daeheeSecondPoly_eq_sum_descPochhammer`.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_1401_3079

/-! ### Private algebraic and umbral helpers -/

private lemma rescale_exp_sum {r : ℕ} (a : Fin r → ℂ) :
    PowerSeries.rescale (∑ j : Fin r, a j) (PowerSeries.exp ℂ) =
      ∏ j : Fin r, PowerSeries.rescale (a j) (PowerSeries.exp ℂ) := by
  induction r with
  | zero => simp [PowerSeries.rescale_zero]
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, ← PowerSeries.exp_mul_exp_eq_exp_add, ih]

private lemma inv_prod_expDivX_mul_inv_exp {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) :
    (∏ j : Fin r, (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹))⁻¹ =
      PowerSeries.rescale (∑ j : Fin r, a j) (PowerSeries.exp ℂ) *
        (∏ j : Fin r, expDivX (a j))⁻¹ := by
  have hc0 :
      PowerSeries.constantCoeff
        (∏ j : Fin r,
          (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹)) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simp [constantCoeff_rescale_exp, ha j]
  have hprod_c0 : PowerSeries.constantCoeff (∏ j : Fin r, expDivX (a j)) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using ha j
  refine (PowerSeries.inv_eq_iff_mul_eq_one hc0).mpr ?_
  rw [rescale_exp_sum, Finset.prod_mul_distrib]
  have hexp_cancel :
      (∏ j : Fin r, PowerSeries.rescale (a j) (PowerSeries.exp ℂ)) *
          (∏ j : Fin r, (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦
      PowerSeries.mul_inv_cancel _ (by simp [constantCoeff_rescale_exp])
  calc
    (∏ j : Fin r, PowerSeries.rescale (a j) (PowerSeries.exp ℂ)) *
        (∏ j : Fin r, expDivX (a j))⁻¹ *
        ((∏ j : Fin r, expDivX (a j)) *
          ∏ j : Fin r, (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹)
        = ((∏ j : Fin r, PowerSeries.rescale (a j) (PowerSeries.exp ℂ)) *
            (∏ j : Fin r, (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹)) *
          ((∏ j : Fin r, expDivX (a j))⁻¹ * ∏ j : Fin r, expDivX (a j)) := by ring
    _ = 1 := by rw [hexp_cancel, PowerSeries.inv_mul_cancel _ hprod_c0, one_mul]

private lemma inv_subst_prod_expDivX_log {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) :
    ((∏ j : Fin r, expDivX (a j)).subst (PowerSeries.log ℂ))⁻¹ = daeheeFirstKernel a := by
  have hsubst :
      (∏ j : Fin r, expDivX (a j)).subst (PowerSeries.log ℂ) =
        ∏ j : Fin r, (expDivX (a j)).subst (PowerSeries.log ℂ) := by
    rw [← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log (R := ℂ), map_prod]
  have hsub_ne : ∀ j : Fin r,
      PowerSeries.constantCoeff ((expDivX (a j)).subst (PowerSeries.log ℂ)) ≠ 0 := by
    intro j
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero PowerSeries.constantCoeff_log]
    simpa using ha j
  have hprod_ne :
      PowerSeries.constantCoeff ((∏ j : Fin r, expDivX (a j)).subst (PowerSeries.log ℂ)) ≠ 0 := by
    rw [hsubst, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hsub_ne j
  refine (PowerSeries.inv_eq_iff_mul_eq_one hprod_ne).mpr ?_
  rw [hsubst, daeheeFirstKernel_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [← inv_subst_expDivX_log (ha j), PowerSeries.inv_mul_cancel _ (hsub_ne j)]

private lemma inv_subst_prod_expDivX_mul_inv_exp_log {r : ℕ} {a : Fin r → ℂ}
    (ha : ∀ j, a j ≠ 0) :
    ((∏ j : Fin r, (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹)).subst
        (PowerSeries.log ℂ))⁻¹ =
      daeheeSecondKernel a := by
  have hsubst :
      (∏ j : Fin r, (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹)).subst
          (PowerSeries.log ℂ) =
        ∏ j : Fin r,
          (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹).subst
            (PowerSeries.log ℂ) := by
    rw [← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log (R := ℂ), map_prod]
  have hsub_ne : ∀ j : Fin r,
      PowerSeries.constantCoeff
        ((expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹).subst
          (PowerSeries.log ℂ)) ≠ 0 := by
    intro j
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero PowerSeries.constantCoeff_log]
    simpa [constantCoeff_rescale_exp] using ha j
  have hprod_ne :
      PowerSeries.constantCoeff
        ((∏ j : Fin r, (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹)).subst
          (PowerSeries.log ℂ)) ≠ 0 := by
    rw [hsubst, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hsub_ne j
  refine (PowerSeries.inv_eq_iff_mul_eq_one hprod_ne).mpr ?_
  rw [hsubst, daeheeSecondKernel_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [← inv_subst_expDivX_mul_exp_log (ha j), PowerSeries.inv_mul_cancel _ (hsub_ne j)]

private lemma umbralPair_mul_log_pow_div_factorial (K : ℂ⟦X⟧) (j n : ℕ) :
    umbralPair (K * (PowerSeries.log ℂ) ^ j) (Polynomial.X ^ n) / (j.factorial : ℂ) =
      ∑ l ∈ Finset.Icc j n,
        (n.choose l : ℂ) * (Nat.signedStirlingFirst l j : ℂ) *
          umbralPair K (Polynomial.X ^ (n - l)) := by
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [umbralPair_mul, umbralOp_log_pow_X_pow, umbralPair_sum_right]
  have hsub :
      ∑ l ∈ Finset.range (n + 1),
        umbralPair K
          (((j.factorial : ℂ) * (n.choose l : ℂ) * (Nat.signedStirlingFirst l j : ℂ)) •
            (Polynomial.X : ℂ[X]) ^ (n - l)) =
      ∑ l ∈ Finset.Icc j n,
        umbralPair K
          (((j.factorial : ℂ) * (n.choose l : ℂ) * (Nat.signedStirlingFirst l j : ℂ)) •
            (Polynomial.X : ℂ[X]) ^ (n - l)) := by
    refine (Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.mem_Icc.mp hl).2)) ?_).symm
    intro l hl hnot
    simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hl hnot
    have hlj : l < j := hnot.resolve_right (by omega)
    rw [Nat.signedStirlingFirst_eq_zero_of_lt hlj, Int.cast_zero, mul_zero, zero_smul,
      umbralPair_zero_right]
  rw [hsub, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [umbralPair_smul_right]
  field_simp [hj0]

private lemma umbralPair_mul_binomialSeries_X_pow (K : ℂ⟦X⟧) (n : ℕ) (x : ℂ) :
    umbralPair (K * PowerSeries.binomialSeries ℂ x) (Polynomial.X ^ n) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℂ) * umbralPair K (Polynomial.X ^ (n - m)) *
          (descPochhammer ℂ m).eval x := by
  rw [umbralPair_mul, umbralOp_X_pow_monomial, umbralPair_sum_right]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hdesc : (n.descFactorial m : ℂ) = (m.factorial : ℂ) * (n.choose m : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
  rw [umbralPair_smul_right, umbralPair_smul_right,
    PowerSeries.coeff_binomialSeries_eq_descPochhammer, hdesc, eq_ratCast]
  push_cast
  field_simp [hm0]

private lemma eval_umbralOp_exp_sub_one (p : ℂ[X]) (x : ℂ) :
    (umbralOp (PowerSeries.exp ℂ - 1) p).eval x = p.eval (x + 1) - p.eval x := by
  have hexp : PowerSeries.exp ℂ = PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ) := by
    rw [PowerSeries.rescale_one, RingHom.id_apply]
  rw [map_sub, LinearMap.sub_apply, umbralOp_one, Polynomial.eval_sub, hexp,
    eval_umbralOp_rescale_exp]

private lemma umbralPair_log_X_pow {k : ℕ} (hk : 1 ≤ k) :
    umbralPair (PowerSeries.log ℂ) (Polynomial.X ^ k) =
      (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [umbralPair_X_pow, ← X_mul_logDivX, PowerSeries.coeff_succ_X_mul, coeff_logDivX,
    Nat.succ_sub_one, Nat.factorial_succ]
  push_cast
  field_simp [hm1]

private lemma derivative_eq_sum_of_isShefferFor_exp_sub_one {s : ℕ → ℂ[X]} {g : ℂ⟦X⟧}
    (hs : IsShefferFor s g (PowerSeries.exp ℂ - 1)) (n : ℕ) :
    Polynomial.derivative (s n) =
      (n.factorial : ℂ) •
        ∑ l ∈ Finset.range n,
          ((-1 : ℂ) ^ (n - l - 1) / ((l.factorial : ℂ) * ((n - l : ℕ) : ℂ))) • s l := by
  rw [hs.derivative_eq_sum n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l < n := Finset.mem_range.mp hl
  have hl0 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hnl0 : ((n - l : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch : (n.choose l : ℂ) * (l.factorial : ℂ) * ((n - l).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (le_of_lt hln)
  have hfac : ((n - l).factorial : ℂ) = ((n - l : ℕ) : ℂ) * ((n - l - 1).factorial : ℂ) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - l ≠ 0)
    rw [hd, Nat.succ_sub_one, Nat.factorial_succ]
    push_cast
    rfl
  rw [compInv_exp_sub_one, umbralPair_log_X_pow (by omega : 1 ≤ n - l), smul_smul]
  congr 1
  field_simp [hl0, hnl0]
  rw [← hch, hfac]
  ring

private lemma umbralOp_X_pow_X_pow {m n : ℕ} (hmn : m ≤ n) :
    umbralOp (PowerSeries.X ^ m) (Polynomial.X ^ n) =
      (n.descFactorial m : ℂ) • (Polynomial.X : ℂ[X]) ^ (n - m) := by
  rw [umbralOp_X_pow_monomial, Finset.sum_eq_single m]
  · rw [PowerSeries.coeff_X_pow_self, one_smul]
  · intro k _ hkm
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hkm), zero_smul,
      smul_zero]
  · intro hm
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm

/-! ### 1. Explicit expressions -/

/-- Explicit polynomial expansion of the Barnes-type Daehee polynomial of the first kind in terms
of Barnes' multiple Bernoulli polynomials:
$D_n(X \mid a_1, \dots, a_r) = \sum_{m=0}^n S_1(n, m) B_m(X \mid a_1, \dots, a_r)$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirstPoly_eq_sum_barnesBernoulliPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) :
    daeheeFirstPoly n a =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n m : ℂ) • barnesBernoulliPoly m a := by
  rw [(isShefferFor_daeheeFirst ha).eq_umbralOp_inv_of_associated isShefferFor_descPochhammer n,
    descPochhammer_eq_sum_C_signedStirlingFirst ℂ n, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul,
    ← (isShefferFor_barnesBernoulli ha).eq_umbralOp_inv_of_associated isShefferFor_X_pow m]

/-- Explicit pointwise expansion of the Barnes-type Daehee polynomial of the first kind in terms
of Barnes' multiple Bernoulli polynomials:
$D_n(x \mid a_1, \dots, a_r) = \sum_{m=0}^n S_1(n, m) B_m(x \mid a_1, \dots, a_r)$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirst_eq_sum_barnesBernoulli {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) (x : ℂ) :
    daeheeFirst n x a =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n m : ℂ) * barnesBernoulli m x a := by
  rw [daeheeFirst_def, daeheeFirstPoly_eq_sum_barnesBernoulliPoly ha, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, eval_barnesBernoulliPoly]

/-- Explicit polynomial expansion of the Barnes-type Daehee polynomial of the second kind in terms
of shifted Barnes' multiple Bernoulli polynomials:
$\widehat{D}_n(X \mid a_1, \dots, a_r) =
\sum_{m=0}^n S_1(n, m) B_m(X + a_1 + \cdots + a_r \mid a_1, \dots, a_r)$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecondPoly_eq_sum_barnesBernoulliPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) :
    daeheeSecondPoly n a =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n m : ℂ) •
          (barnesBernoulliPoly m a).comp (Polynomial.X + Polynomial.C (∑ j : Fin r, a j)) := by
  rw [(isShefferFor_daeheeSecond ha).eq_umbralOp_inv_of_associated isShefferFor_descPochhammer n,
    inv_prod_expDivX_mul_inv_exp ha, descPochhammer_eq_sum_C_signedStirlingFirst ℂ n, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, umbralOp_mul,
    ← (isShefferFor_barnesBernoulli ha).eq_umbralOp_inv_of_associated isShefferFor_X_pow m,
    umbralOp_rescale_exp]

/-- Explicit pointwise expansion of the Barnes-type Daehee polynomial of the second kind in terms
of shifted Barnes' multiple Bernoulli polynomials:
$\widehat{D}_n(x \mid a_1, \dots, a_r) =
\sum_{m=0}^n S_1(n, m) B_m(x + a_1 + \cdots + a_r \mid a_1, \dots, a_r)$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecond_eq_sum_barnesBernoulli {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) (x : ℂ) :
    daeheeSecond n x a =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n m : ℂ) * barnesBernoulli m (x + ∑ j : Fin r, a j) a := by
  rw [daeheeSecond_def, daeheeSecondPoly_eq_sum_barnesBernoulliPoly ha, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, eval_barnesBernoulliPoly]

/-- Explicit monomial expansion of the Barnes-type Daehee polynomial of the first kind via signed
Stirling numbers of the first kind:
$D_n(X \mid a_1, \dots, a_r) =
\sum_{j=0}^n \left(\sum_{l=j}^n \binom{n}{l} S_1(l, j) D_{n-l}(a_1, \dots, a_r)\right) X^j$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirstPoly_eq_sum_stirling_pow {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) :
    daeheeFirstPoly n a =
      ∑ j ∈ Finset.range (n + 1),
        (∑ l ∈ Finset.Icc j n,
          (n.choose l : ℂ) * (Nat.signedStirlingFirst l j : ℂ) * daeheeFirstNum (n - l) a) •
          (Polynomial.X : ℂ[X]) ^ j := by
  rw [(isShefferFor_daeheeFirst ha).eq_sum_conjugate n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compInv_exp_sub_one, inv_subst_prod_expDivX_log ha, umbralPair_mul_log_pow_div_factorial]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [umbralPair_daeheeFirstKernel_X_pow]

/-- Explicit pointwise monomial expansion of the Barnes-type Daehee polynomial of the first kind
via signed Stirling numbers of the first kind:
$D_n(x \mid a_1, \dots, a_r) =
\sum_{j=0}^n \left(\sum_{l=j}^n \binom{n}{l} S_1(l, j) D_{n-l}(a_1, \dots, a_r)\right) x^j$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirst_eq_sum_stirling_pow {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) (x : ℂ) :
    daeheeFirst n x a =
      ∑ j ∈ Finset.range (n + 1),
        (∑ l ∈ Finset.Icc j n,
          (n.choose l : ℂ) * (Nat.signedStirlingFirst l j : ℂ) * daeheeFirstNum (n - l) a) *
          x ^ j := by
  rw [daeheeFirst_def, daeheeFirstPoly_eq_sum_stirling_pow ha, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X]

/-- Explicit monomial expansion of the Barnes-type Daehee polynomial of the second kind via signed
Stirling numbers of the first kind:
$\widehat{D}_n(X \mid a_1, \dots, a_r) =
\sum_{j=0}^n \left(\sum_{l=j}^n \binom{n}{l} S_1(l, j)
\widehat{D}_{n-l}(a_1, \dots, a_r)\right) X^j$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecondPoly_eq_sum_stirling_pow {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) :
    daeheeSecondPoly n a =
      ∑ j ∈ Finset.range (n + 1),
        (∑ l ∈ Finset.Icc j n,
          (n.choose l : ℂ) * (Nat.signedStirlingFirst l j : ℂ) * daeheeSecondNum (n - l) a) •
          (Polynomial.X : ℂ[X]) ^ j := by
  rw [(isShefferFor_daeheeSecond ha).eq_sum_conjugate n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compInv_exp_sub_one, inv_subst_prod_expDivX_mul_inv_exp_log ha,
    umbralPair_mul_log_pow_div_factorial]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [umbralPair_daeheeSecondKernel_X_pow]

/-- Explicit pointwise monomial expansion of the Barnes-type Daehee polynomial of the second kind
via signed Stirling numbers of the first kind:
$\widehat{D}_n(x \mid a_1, \dots, a_r) =
\sum_{j=0}^n \left(\sum_{l=j}^n \binom{n}{l} S_1(l, j)
\widehat{D}_{n-l}(a_1, \dots, a_r)\right) x^j$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecond_eq_sum_stirling_pow {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) (x : ℂ) :
    daeheeSecond n x a =
      ∑ j ∈ Finset.range (n + 1),
        (∑ l ∈ Finset.Icc j n,
          (n.choose l : ℂ) * (Nat.signedStirlingFirst l j : ℂ) * daeheeSecondNum (n - l) a) *
          x ^ j := by
  rw [daeheeSecond_def, daeheeSecondPoly_eq_sum_stirling_pow ha, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X]

/-- Explicit pointwise expansion of the Barnes-type Daehee polynomial of the first kind in terms
of falling factorials:
$D_n(x \mid a_1, \dots, a_r) = \sum_{m=0}^n \binom{n}{m} D_{n-m}(a_1, \dots, a_r) (x)_m$. -/
theorem daeheeFirst_eq_sum_descPochhammer {r : ℕ} (a : Fin r → ℂ) (n : ℕ) (x : ℂ) :
    daeheeFirst n x a =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℂ) * daeheeFirstNum (n - m) a * (descPochhammer ℂ m).eval x := by
  rw [← umbralPair_daeheeFirstKernel_mul_binomialSeries_X_pow,
    umbralPair_mul_binomialSeries_X_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [umbralPair_daeheeFirstKernel_X_pow]

/-- Explicit pointwise expansion of the Barnes-type Daehee polynomial of the second kind in terms
of falling factorials:
$\widehat{D}_n(x \mid a_1, \dots, a_r) =
\sum_{m=0}^n \binom{n}{m} \widehat{D}_{n-m}(a_1, \dots, a_r) (x)_m$. -/
theorem daeheeSecond_eq_sum_descPochhammer {r : ℕ} (a : Fin r → ℂ) (n : ℕ) (x : ℂ) :
    daeheeSecond n x a =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℂ) * daeheeSecondNum (n - m) a * (descPochhammer ℂ m).eval x := by
  rw [← umbralPair_daeheeSecondKernel_mul_binomialSeries_X_pow,
    umbralPair_mul_binomialSeries_X_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [umbralPair_daeheeSecondKernel_X_pow]

/-! ### 2. Sheffer binomial addition identities -/

/-- Sheffer binomial addition identity for Barnes-type Daehee polynomials of the first kind:
$D_n(x + y \mid a_1, \dots, a_r) =
\sum_{j=0}^n \binom{n}{j} D_j(x \mid a_1, \dots, a_r) (y)_{n-j}$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirst_add {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ) (x y : ℂ) :
    daeheeFirst n (x + y) a =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * daeheeFirst j x a * (descPochhammer ℂ (n - j)).eval y := by
  have hS := isShefferFor_daeheeFirst ha
  have hp :
      (fun k ↦ umbralOp (∏ j : Fin r, expDivX (a j)) (daeheeFirstPoly k a)) =
        descPochhammer ℂ :=
    hS.isShefferFor_associated.eq_of_isShefferFor isShefferFor_descPochhammer
  simpa [eval_daeheeFirstPoly, congrFun hp] using hS.eval_add n x y

/-- Sheffer binomial addition identity for Barnes-type Daehee polynomials of the second kind:
$\widehat{D}_n(x + y \mid a_1, \dots, a_r) =
\sum_{j=0}^n \binom{n}{j} \widehat{D}_j(x \mid a_1, \dots, a_r) (y)_{n-j}$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecond_add {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ) (x y : ℂ) :
    daeheeSecond n (x + y) a =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * daeheeSecond j x a * (descPochhammer ℂ (n - j)).eval y := by
  have hS := isShefferFor_daeheeSecond ha
  have hp :
      (fun k ↦
          umbralOp
            (∏ j : Fin r, (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹))
            (daeheeSecondPoly k a)) =
        descPochhammer ℂ :=
    hS.isShefferFor_associated.eq_of_isShefferFor isShefferFor_descPochhammer
  simpa [eval_daeheeSecondPoly, congrFun hp] using hS.eval_add n x y

/-! ### 3. Forward-difference relations -/

/-- Forward-difference relation for Barnes-type Daehee polynomials of the first kind:
$D_n(x + 1 \mid a_1, \dots, a_r) - D_n(x \mid a_1, \dots, a_r) =
n D_{n-1}(x \mid a_1, \dots, a_r)$ for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirst_add_one_sub {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ) (x : ℂ) :
    daeheeFirst n (x + 1) a - daeheeFirst n x a = (n : ℂ) * daeheeFirst (n - 1) x a := by
  have h := congrArg (Polynomial.eval x) ((isShefferFor_daeheeFirst ha).umbralOp_delta n)
  rw [eval_umbralOp_exp_sub_one, Polynomial.eval_smul, smul_eq_mul,
    eval_daeheeFirstPoly, eval_daeheeFirstPoly, eval_daeheeFirstPoly] at h
  exact h

/-- Forward-difference relation for Barnes-type Daehee polynomials of the second kind:
$\widehat{D}_n(x + 1 \mid a_1, \dots, a_r) - \widehat{D}_n(x \mid a_1, \dots, a_r) =
n \widehat{D}_{n-1}(x \mid a_1, \dots, a_r)$ for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecond_add_one_sub {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ) (x : ℂ) :
    daeheeSecond n (x + 1) a - daeheeSecond n x a = (n : ℂ) * daeheeSecond (n - 1) x a := by
  have h := congrArg (Polynomial.eval x) ((isShefferFor_daeheeSecond ha).umbralOp_delta n)
  rw [eval_umbralOp_exp_sub_one, Polynomial.eval_smul, smul_eq_mul,
    eval_daeheeSecondPoly, eval_daeheeSecondPoly, eval_daeheeSecondPoly] at h
  exact h

/-! ### 4. Differentiation identities -/

/-- Formal differentiation identity for Barnes-type Daehee polynomials of the first kind:
$\frac{\mathrm{d}}{\mathrm{d}X} D_n(X \mid a_1, \dots, a_r) =
n! \sum_{l=0}^{n-1} \frac{(-1)^{n-l-1}}{l!(n-l)} D_l(X \mid a_1, \dots, a_r)$
for $a_1, \dots, a_r \neq 0$. -/
theorem derivative_daeheeFirstPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    Polynomial.derivative (daeheeFirstPoly n a) =
      (n.factorial : ℂ) •
        ∑ l ∈ Finset.range n,
          ((-1 : ℂ) ^ (n - l - 1) / ((l.factorial : ℂ) * ((n - l : ℕ) : ℂ))) •
            daeheeFirstPoly l a :=
  derivative_eq_sum_of_isShefferFor_exp_sub_one (isShefferFor_daeheeFirst ha) n

/-- Pointwise differentiation identity for Barnes-type Daehee polynomials of the first kind:
$\left(\frac{\mathrm{d}}{\mathrm{d}X} D_n(X \mid a_1, \dots, a_r)\right)(x) =
n! \sum_{l=0}^{n-1} \frac{(-1)^{n-l-1}}{l!(n-l)} D_l(x \mid a_1, \dots, a_r)$
for $a_1, \dots, a_r \neq 0$. -/
theorem eval_derivative_daeheeFirstPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) (x : ℂ) :
    (Polynomial.derivative (daeheeFirstPoly n a)).eval x =
      (n.factorial : ℂ) *
        ∑ l ∈ Finset.range n,
          ((-1 : ℂ) ^ (n - l - 1) / ((l.factorial : ℂ) * ((n - l : ℕ) : ℂ))) *
            daeheeFirst l x a := by
  rw [derivative_daeheeFirstPoly ha, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, eval_daeheeFirstPoly]

/-- Formal differentiation identity for Barnes-type Daehee polynomials of the second kind:
$\frac{\mathrm{d}}{\mathrm{d}X} \widehat{D}_n(X \mid a_1, \dots, a_r) =
n! \sum_{l=0}^{n-1} \frac{(-1)^{n-l-1}}{l!(n-l)} \widehat{D}_l(X \mid a_1, \dots, a_r)$
for $a_1, \dots, a_r \neq 0$. -/
theorem derivative_daeheeSecondPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    Polynomial.derivative (daeheeSecondPoly n a) =
      (n.factorial : ℂ) •
        ∑ l ∈ Finset.range n,
          ((-1 : ℂ) ^ (n - l - 1) / ((l.factorial : ℂ) * ((n - l : ℕ) : ℂ))) •
            daeheeSecondPoly l a :=
  derivative_eq_sum_of_isShefferFor_exp_sub_one (isShefferFor_daeheeSecond ha) n

/-- Pointwise differentiation identity for Barnes-type Daehee polynomials of the second kind:
$\left(\frac{\mathrm{d}}{\mathrm{d}X} \widehat{D}_n(X \mid a_1, \dots, a_r)\right)(x) =
n! \sum_{l=0}^{n-1} \frac{(-1)^{n-l-1}}{l!(n-l)} \widehat{D}_l(x \mid a_1, \dots, a_r)$
for $a_1, \dots, a_r \neq 0$. -/
theorem eval_derivative_daeheeSecondPoly {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) (x : ℂ) :
    (Polynomial.derivative (daeheeSecondPoly n a)).eval x =
      (n.factorial : ℂ) *
        ∑ l ∈ Finset.range n,
          ((-1 : ℂ) ^ (n - l - 1) / ((l.factorial : ℂ) * ((n - l : ℕ) : ℂ))) *
            daeheeSecond l x a := by
  rw [derivative_daeheeSecondPoly ha, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, eval_daeheeSecondPoly]

/-! ### 5. Falling-factorial expansions via Sheffer connection constants -/

/-- Polynomial falling-factorial expansion of the Barnes-type Daehee polynomial of the first kind,
proved via the Sheffer connection-constant formula:
$D_n(X \mid a_1, \dots, a_r) = \sum_{m=0}^n \binom{n}{m} D_{n-m}(a_1, \dots, a_r) (X)_m$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirstPoly_eq_sum_descPochhammer {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) :
    daeheeFirstPoly n a =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : ℂ) * daeheeFirstNum (n - m) a) • descPochhammer ℂ m := by
  rw [(isShefferFor_daeheeFirst ha).eq_sum_connection isShefferFor_descPochhammer n]
  have h1 : (1 : ℂ⟦X⟧).subst (PowerSeries.log ℂ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log (R := ℂ), map_one]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hdesc : (n.descFactorial m : ℂ) = (m.factorial : ℂ) * (n.choose m : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
  rw [isDeltaSeries_exp_sub_one.subst_compInv_right, compInv_exp_sub_one, h1, one_mul,
    inv_subst_prod_expDivX_log ha, umbralPair_mul, umbralOp_X_pow_X_pow hmn,
    umbralPair_smul_right, umbralPair_daeheeFirstKernel_X_pow, hdesc]
  congr 1
  field_simp [hm0]

/-- Polynomial falling-factorial expansion of the Barnes-type Daehee polynomial of the second
kind, proved via the Sheffer connection-constant formula:
$\widehat{D}_n(X \mid a_1, \dots, a_r) =
\sum_{m=0}^n \binom{n}{m} \widehat{D}_{n-m}(a_1, \dots, a_r) (X)_m$
for $a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecondPoly_eq_sum_descPochhammer {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0)
    (n : ℕ) :
    daeheeSecondPoly n a =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : ℂ) * daeheeSecondNum (n - m) a) • descPochhammer ℂ m := by
  rw [(isShefferFor_daeheeSecond ha).eq_sum_connection isShefferFor_descPochhammer n]
  have h1 : (1 : ℂ⟦X⟧).subst (PowerSeries.log ℂ) = 1 := by
    rw [← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log (R := ℂ), map_one]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hdesc : (n.descFactorial m : ℂ) = (m.factorial : ℂ) * (n.choose m : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
  rw [isDeltaSeries_exp_sub_one.subst_compInv_right, compInv_exp_sub_one, h1, one_mul,
    inv_subst_prod_expDivX_mul_inv_exp_log ha, umbralPair_mul, umbralOp_X_pow_X_pow hmn,
    umbralPair_smul_right, umbralPair_daeheeSecondKernel_X_pow, hdesc]
  congr 1
  field_simp [hm0]

end Papers.arxiv_1401_3079
