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
# Recurrence, Cauchy, and Stirling Relations for Barnes-type Daehee Polynomials

This module formalizes the recurrence formulas, Cauchy-number relations, and signed Stirling
number of the first kind relations for the Barnes-type Daehee polynomials of the first and second
kind, following Sections 3.4, 3.6, and 3.7 of Kim, Kim, Komatsu, and Seo, *Barnes-type Daehee
polynomials* (`arXiv:1401.3079`), under standard Lean axioms.

## Main declarations

- `umbralOp_bernoulli_shift_X_pow`: shifted Bernoulli operator action
  $e^{-t} \left(\sum_{j=1}^r \frac{a_j t e^{a_j t}}{e^{a_j t} - 1} - r\right) x^{i+1}$.
- `daeheeFirst_succ_recurrence`, `daeheeSecond_succ_recurrence`: recurrence formulas for
  $D_{n+1}(x \mid a_1, \dots, a_r)$ and $\widehat{D}_{n+1}(x \mid a_1, \dots, a_r)$.
- `daeheeFirst_cauchy_relation`, `daeheeSecond_cauchy_relation`: Cauchy-number relations for
  $D_n(x \mid a_1, \dots, a_r)$ and $\widehat{D}_n(x \mid a_1, \dots, a_r)$ ($n \ge 1$).
- `daeheeFirst_stirling_relation`, `daeheeSecond_stirling_relation`: identities connecting
  signed Stirling numbers of the first kind, classical Cauchy numbers, and Barnes-type Daehee
  numbers and polynomials for $1 \le m \le n - 1$.

## Source correspondence

Source file: `main.tex` (`arXiv:1401.3079`):
- Section 3.4, Theorem 4, Eqs. (29)–(30) and Eq. (32) (lines 413–504):
  `umbralOp_bernoulli_shift_X_pow`, `daeheeFirst_succ_recurrence`, `daeheeSecond_succ_recurrence`.
- Section 3.6, Theorem 6, Eqs. (35)–(36) (lines 555–668):
  `daeheeFirst_cauchy_relation`, `daeheeSecond_cauchy_relation`.
- Section 3.7, Theorem 7, Eqs. (37)–(38) (lines 675–835):
  `daeheeFirst_stirling_relation`, `daeheeSecond_stirling_relation`.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_1401_3079

/-! ### 1. Umbral division-by-$t$, differential, and summation helpers -/

private lemma umbralOp_X_pow_eq_div_succ_umbralOp_X_mul (Q : ℂ⟦X⟧) (i : ℕ) :
    umbralOp Q (Polynomial.X ^ i) =
      (1 / ((i + 1 : ℕ) : ℂ)) • umbralOp (PowerSeries.X * Q) (Polynomial.X ^ (i + 1)) := by
  have hderiv : umbralOp PowerSeries.X ((Polynomial.X : ℂ[X]) ^ (i + 1)) =
      ((i + 1 : ℕ) : ℂ) • (Polynomial.X : ℂ[X]) ^ i := by
    rw [umbralOp_X, Polynomial.derivative_X_pow, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul]
  rw [mul_comm PowerSeries.X Q, umbralOp_mul, hderiv, map_smul, smul_smul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)), one_smul]

private lemma umbralPair_X_mul_X_pow_succ (Q : ℂ⟦X⟧) (i : ℕ) :
    umbralPair (PowerSeries.X * Q) (Polynomial.X ^ (i + 1)) =
      ((i + 1 : ℕ) : ℂ) * umbralPair Q (Polynomial.X ^ i) := by
  rw [umbralPair_X_pow, umbralPair_X_pow, PowerSeries.coeff_succ_X_mul, Nat.factorial_succ]
  push_cast
  ring

private lemma umbralPair_X_pow_eq_div_succ_umbralPair_X_mul (Q : ℂ⟦X⟧) (i : ℕ) :
    umbralPair Q (Polynomial.X ^ i) =
      (1 / ((i + 1 : ℕ) : ℂ)) * umbralPair (PowerSeries.X * Q) (Polynomial.X ^ (i + 1)) := by
  rw [umbralPair_X_mul_X_pow_succ, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)), one_mul]

private lemma inv_rescale_exp (c : ℂ) :
    (PowerSeries.rescale c (PowerSeries.exp ℂ))⁻¹ =
      PowerSeries.rescale (-c) (PowerSeries.exp ℂ) := by
  have hc : PowerSeries.constantCoeff (PowerSeries.rescale c (PowerSeries.exp ℂ)) ≠ 0 := by
    rw [constantCoeff_rescale_exp]
    exact one_ne_zero
  refine (PowerSeries.inv_eq_iff_mul_eq_one hc).mpr ?_
  rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, PowerSeries.rescale_zero]
  simp

private lemma derivative_exp_sub_one_inv :
    (d⁄dX (PowerSeries.exp ℂ - 1))⁻¹ = PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by
  have h1 : PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ) = PowerSeries.exp ℂ := by
    rw [PowerSeries.rescale_one, RingHom.id_apply]
  conv_lhs => rw [map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero, ← h1]
  exact inv_rescale_exp 1

private lemma prod_rescale_exp {r : ℕ} (a : Fin r → ℂ) :
    (∏ j : Fin r, PowerSeries.rescale (a j) (PowerSeries.exp ℂ)) =
      PowerSeries.rescale (∑ j : Fin r, a j) (PowerSeries.exp ℂ) := by
  induction r with
  | zero =>
    simp [PowerSeries.rescale_zero]
  | succ r ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, PowerSeries.exp_mul_exp_eq_exp_add]

private lemma binomialSeries_neg_one_mul_one_add_X :
    PowerSeries.binomialSeries ℂ (-1 : ℂ) * (1 + PowerSeries.X) = 1 := by
  have h1 : (1 + PowerSeries.X : ℂ⟦X⟧) = PowerSeries.binomialSeries ℂ (1 : ℂ) := by
    simpa using (PowerSeries.binomialSeries_nat (A := ℂ) (R := ℂ) 1).symm
  rw [h1, ← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero]

private lemma derivative_binomialSeries_eq (x : ℂ) :
    d⁄dX (PowerSeries.binomialSeries ℂ x) =
      PowerSeries.C x * PowerSeries.binomialSeries ℂ (x - 1) := by
  calc
    d⁄dX (PowerSeries.binomialSeries ℂ x)
        = PowerSeries.binomialSeries ℂ (-1 : ℂ) * (1 + PowerSeries.X) *
            d⁄dX (PowerSeries.binomialSeries ℂ x) := by
          rw [binomialSeries_neg_one_mul_one_add_X, one_mul]
    _ = PowerSeries.binomialSeries ℂ (-1 : ℂ) *
          ((1 + PowerSeries.X) * d⁄dX (PowerSeries.binomialSeries ℂ x)) := by ring
    _ = PowerSeries.C x *
          (PowerSeries.binomialSeries ℂ x * PowerSeries.binomialSeries ℂ (-1 : ℂ)) := by
          rw [PowerSeries.derivative_binomialSeries]
          ring
    _ = PowerSeries.C x * PowerSeries.binomialSeries ℂ (x - 1) := by
          rw [← PowerSeries.binomialSeries_add, sub_eq_add_neg]

private lemma derivative_log_eq_binomialSeries_neg_one :
    d⁄dX (PowerSeries.log ℂ) = PowerSeries.binomialSeries ℂ (-1 : ℂ) := by
  calc
    d⁄dX (PowerSeries.log ℂ)
        = d⁄dX (PowerSeries.log ℂ) *
            ((1 + PowerSeries.X) * PowerSeries.binomialSeries ℂ (-1 : ℂ)) := by
          rw [mul_comm (1 + PowerSeries.X), binomialSeries_neg_one_mul_one_add_X, mul_one]
    _ = (d⁄dX (PowerSeries.log ℂ) * (1 + PowerSeries.X)) *
          PowerSeries.binomialSeries ℂ (-1 : ℂ) := by ring
    _ = PowerSeries.binomialSeries ℂ (-1 : ℂ) := by
          rw [PowerSeries.derivative_log_mul_one_add_X, one_mul]

private lemma sum_range_sum_range_succ_eq_sum_range_sum_Icc {α : Type*} [AddCommMonoid α]
    (n : ℕ) (f : ℕ → ℕ → α) :
    ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (i + 1), f i m =
      ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc m n, f i m := by
  have hL :
      ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (i + 1), f i m =
        ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1), if m ≤ i then f i m else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have hR :
      ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc m n, f i m =
        ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), if m ≤ i then f i m else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hL, hR, Finset.sum_comm]

private lemma poly_eq_sum_stirling_of_generating {K : ℂ⟦X⟧} {p : ℕ → ℂ[X]}
    (hgen : ∀ y : ℂ,
      K * PowerSeries.binomialSeries ℂ y =
        PowerSeries.mk fun k ↦ (p k).eval y / (k.factorial : ℂ))
    (n : ℕ) :
    p n =
      ∑ i ∈ Finset.range (n + 1),
        (∑ l ∈ Finset.Icc i n,
          (n.choose l : ℂ) * (Nat.signedStirlingFirst l i : ℂ) *
            umbralPair K (Polynomial.X ^ (n - l))) •
          (Polynomial.X : ℂ[X]) ^ i := by
  refine Polynomial.funext fun y ↦ ?_
  have hy := congrArg (PowerSeries.coeff n) (hgen y)
  rw [PowerSeries.coeff_mk, ← PowerSeries.subst_exp_C_mul_log] at hy
  have hcy0 : PowerSeries.constantCoeff (PowerSeries.C y * PowerSeries.log ℂ) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_log, mul_zero]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpn : (p n).eval y = (n.factorial : ℂ) *
      PowerSeries.coeff n
        (K * (PowerSeries.exp ℂ).subst (PowerSeries.C y * PowerSeries.log ℂ)) := by
    rw [hy, mul_div_cancel₀ _ hn0]
  rw [hpn, coeff_mul_subst_eq_sum hcy0 n, Finset.mul_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hpow : (PowerSeries.C y * PowerSeries.log ℂ) ^ i = (y ^ i) • (PowerSeries.log ℂ) ^ i := by
    rw [mul_pow, ← map_pow, PowerSeries.smul_eq_C_mul]
  rw [hpow, mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_exp, eq_ratCast,
    Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
  push_cast
  have hpair :
      (n.factorial : ℂ) * ((1 / (i.factorial : ℂ)) * (y ^ i *
        PowerSeries.coeff n (K * (PowerSeries.log ℂ) ^ i))) =
      (umbralPair (K * (PowerSeries.log ℂ) ^ i) (Polynomial.X ^ n) / (i.factorial : ℂ)) *
        y ^ i := by
    rw [umbralPair_X_pow]
    ring
  rw [hpair, umbralPair_mul_log_pow_X_pow K hin, mul_div_cancel_left₀ _ hi0]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hki : k ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n k⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    have h2 : k₂ ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
    omega
  · intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨hil, hln⟩
    exact ⟨n - l, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hki : k ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkn : k ≤ n := by omega
    rw [Nat.choose_symm hkn, Nat.sub_sub_self hkn]

/-! ### 2. Recurrence formulas for Barnes-type Daehee polynomials -/

/-- Action of the shifted Bernoulli operator
$e^{-t} \left(\sum_{j=1}^r \frac{a_j t e^{a_j t}}{e^{a_j t} - 1} - r\right)$ on $x^{i+1}$ for
$a_1, \dots, a_r \neq 0$. -/
theorem umbralOp_bernoulli_shift_X_pow {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (i : ℕ) :
    umbralOp
        (PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) *
          ((∑ j : Fin r,
              PowerSeries.rescale (a j) (PowerSeries.exp ℂ) * PowerSeries.C (a j) *
                (expDivX (a j))⁻¹) - PowerSeries.C (r : ℂ)))
        (Polynomial.X ^ (i + 1)) =
      ∑ j : Fin r, ∑ m ∈ Finset.range (i + 1),
        (((i + 1).choose m : ℂ) * algebraMap ℚ ℂ (_root_.bernoulli (i + 1 - m)) *
          (-a j) ^ (i + 1 - m)) • (Polynomial.X - 1 : ℂ[X]) ^ m := by
  have hinner :
      umbralOp
          ((∑ j : Fin r,
              PowerSeries.rescale (a j) (PowerSeries.exp ℂ) * PowerSeries.C (a j) *
                (expDivX (a j))⁻¹) - PowerSeries.C (r : ℂ))
          (Polynomial.X ^ (i + 1)) =
        ∑ j : Fin r, ∑ m ∈ Finset.range (i + 1),
          (((i + 1).choose m : ℂ) * algebraMap ℚ ℂ (_root_.bernoulli (i + 1 - m)) *
            (-a j) ^ (i + 1 - m)) • (Polynomial.X : ℂ[X]) ^ m := by
    rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, umbralOp_C]
    have hr : ((r : ℂ) • (Polynomial.X : ℂ[X]) ^ (i + 1)) =
        ∑ _j : Fin r, (Polynomial.X : ℂ[X]) ^ (i + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Polynomial.smul_eq_C_mul, map_natCast]
    rw [hr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [umbralOp_X_pow_monomial, Finset.sum_range_succ']
    have h0 :
        ((i + 1).descFactorial 0 : ℂ) •
          PowerSeries.coeff 0
            (PowerSeries.rescale (a j) (PowerSeries.exp ℂ) * PowerSeries.C (a j) *
              (expDivX (a j))⁻¹) •
            (Polynomial.X : ℂ[X]) ^ (i + 1 - 0) =
          (Polynomial.X : ℂ[X]) ^ (i + 1) := by
      rw [coeff_exp_mul_C_mul_inv_expDivX (ha j) 0, _root_.bernoulli_zero]
      simp
    rw [h0, add_sub_cancel_right, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hidx : i + 1 - 1 - m + 1 = i + 1 - m := by omega
    have hexp : i + 1 - (i + 1 - m) = m := by omega
    rw [hidx, hexp, coeff_exp_mul_C_mul_inv_expDivX (ha j), smul_smul]
    congr 1
    have hfac0 : ((i + 1 - m).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1 - m))
    have hdesc : ((i + 1).descFactorial (i + 1 - m) : ℂ) =
        ((i + 1 - m).factorial : ℂ) * ((i + 1).choose m : ℂ) := by
      rw [← Nat.choose_symm (by omega : m ≤ i + 1)]
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (i + 1) (i + 1 - m)
    rw [hdesc]
    field_simp [hfac0]
  rw [umbralOp_mul, hinner, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, umbralOp_rescale_exp, Polynomial.X_pow_comp, map_neg, map_one, ← sub_eq_add_neg]

private lemma eval_umbralOp_logDeriv_expDivX_of_generating {r : ℕ} {a : Fin r → ℂ}
    (ha : ∀ j, a j ≠ 0) {K : ℂ⟦X⟧} {p : ℕ → ℂ[X]}
    (hgen : ∀ y : ℂ,
      K * PowerSeries.binomialSeries ℂ y =
        PowerSeries.mk fun k ↦ (p k).eval y / (k.factorial : ℂ))
    (n : ℕ) (x : ℂ) :
    (umbralOp
        (d⁄dX (∏ j : Fin r, expDivX (a j)) * (∏ j : Fin r, expDivX (a j))⁻¹ *
          PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))
        (p n)).eval x =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.Icc m n, ∑ l ∈ Finset.Icc i n, ∑ j : Fin r,
          (1 / ((i + 1 : ℕ) : ℂ)) * (n.choose l : ℂ) * ((i + 1).choose m : ℂ) *
            (Nat.signedStirlingFirst l i : ℂ) * algebraMap ℚ ℂ (_root_.bernoulli (i + 1 - m)) *
            (-a j) ^ (i + 1 - m) * umbralPair K (Polynomial.X ^ (n - l))) *
          (x - 1) ^ m := by
  let g : ℂ⟦X⟧ := ∏ j : Fin r, expDivX (a j)
  let Q : ℂ⟦X⟧ := d⁄dX g * g⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)
  have hXQ :
      PowerSeries.X * Q =
        PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) *
          ((∑ j : Fin r,
              PowerSeries.rescale (a j) (PowerSeries.exp ℂ) * PowerSeries.C (a j) *
                (expDivX (a j))⁻¹) - PowerSeries.C (r : ℂ)) := by
    calc
      PowerSeries.X * Q
          = PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) *
              (PowerSeries.X * d⁄dX g * g⁻¹) := by dsimp only [Q]; ring
      _ = _ := by rw [X_mul_derivative_prod_expDivX_mul_inv ha]
  change (umbralOp Q (p n)).eval x = _
  rw [poly_eq_sum_stirling_of_generating hgen n, map_sum, Polynomial.eval_finsetSum]
  have hstep :
      ∑ i ∈ Finset.range (n + 1),
        (umbralOp Q
          ((∑ l ∈ Finset.Icc i n,
              (n.choose l : ℂ) * (Nat.signedStirlingFirst l i : ℂ) *
                umbralPair K (Polynomial.X ^ (n - l))) •
            (Polynomial.X : ℂ[X]) ^ i)).eval x =
      ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (i + 1),
        (∑ l ∈ Finset.Icc i n, ∑ j : Fin r,
          (1 / ((i + 1 : ℕ) : ℂ)) * (n.choose l : ℂ) * ((i + 1).choose m : ℂ) *
            (Nat.signedStirlingFirst l i : ℂ) * algebraMap ℚ ℂ (_root_.bernoulli (i + 1 - m)) *
            (-a j) ^ (i + 1 - m) * umbralPair K (Polynomial.X ^ (n - l))) *
          (x - 1) ^ m := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, umbralOp_X_pow_eq_div_succ_umbralOp_X_mul Q i, hXQ,
      umbralOp_bernoulli_shift_X_pow ha i, Polynomial.eval_smul, Polynomial.eval_smul,
      smul_eq_mul, smul_eq_mul, Polynomial.eval_finsetSum]
    simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, smul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hstep, sum_range_sum_range_succ_eq_sum_range_sum_Icc (α := ℂ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]

/-- Recurrence formula for the Barnes-type Daehee polynomials of the first kind
$D_{n+1}(x \mid a_1, \dots, a_r)$ when $a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirst_succ_recurrence {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ)
    (x : ℂ) :
    daeheeFirst (n + 1) x a =
      x * daeheeFirst n (x - 1) a -
        ∑ m ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.Icc m n, ∑ l ∈ Finset.Icc i n, ∑ j : Fin r,
            (1 / ((i + 1 : ℕ) : ℂ)) * (n.choose l : ℂ) * ((i + 1).choose m : ℂ) *
              (Nat.signedStirlingFirst l i : ℂ) *
              algebraMap ℚ ℂ (_root_.bernoulli (i + 1 - m)) *
              (-a j) ^ (i + 1 - m) * daeheeFirstNum (n - l) a) *
            (x - 1) ^ m := by
  have hrec := congrArg (Polynomial.eval x) ((isShefferFor_daeheeFirst ha).succ_eq_recurrence n)
  rw [eval_daeheeFirstPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    derivative_exp_sub_one_inv, eval_umbralOp_rescale_exp, eval_daeheeFirstPoly,
    ← sub_eq_add_neg,
    eval_umbralOp_logDeriv_expDivX_of_generating ha
      (p := fun k ↦ daeheeFirstPoly k a) (fun y ↦ by simpa using daeheeFirst_generating a y) n x]
    at hrec
  simp_rw [umbralPair_daeheeFirstKernel_X_pow] at hrec
  exact hrec

/-- Recurrence formula for the Barnes-type Daehee polynomials of the second kind
$\widehat{D}_{n+1}(x \mid a_1, \dots, a_r)$ when $a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecond_succ_recurrence {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) (n : ℕ)
    (x : ℂ) :
    daeheeSecond (n + 1) x a =
      (x + ∑ j : Fin r, a j) * daeheeSecond n (x - 1) a -
        ∑ m ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.Icc m n, ∑ l ∈ Finset.Icc i n, ∑ j : Fin r,
            (1 / ((i + 1 : ℕ) : ℂ)) * (n.choose l : ℂ) * ((i + 1).choose m : ℂ) *
              (Nat.signedStirlingFirst l i : ℂ) *
              algebraMap ℚ ℂ (_root_.bernoulli (i + 1 - m)) *
              (-a j) ^ (i + 1 - m) * daeheeSecondNum (n - l) a) *
            (x - 1) ^ m := by
  let g₁ : ℂ⟦X⟧ := ∏ j : Fin r, expDivX (a j)
  let g₂ : ℂ⟦X⟧ :=
    ∏ j : Fin r, (expDivX (a j) * (PowerSeries.rescale (a j) (PowerSeries.exp ℂ))⁻¹)
  let S : ℂ := ∑ j : Fin r, a j
  let E : ℂ⟦X⟧ := PowerSeries.rescale (-S) (PowerSeries.exp ℂ)
  have hg₂_eq : g₂ = g₁ * E := by
    dsimp only [g₁, g₂, E, S]
    rw [Finset.prod_mul_distrib]
    congr 1
    simp_rw [inv_rescale_exp]
    rw [prod_rescale_exp, Finset.sum_neg_distrib]
  have hg₁_c0 : PowerSeries.constantCoeff g₁ ≠ 0 := by
    dsimp only [g₁]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using ha j
  have hE_c0 : PowerSeries.constantCoeff E ≠ 0 := by
    dsimp only [E]
    rw [constantCoeff_rescale_exp]
    exact one_ne_zero
  have hlogd : d⁄dX g₂ * g₂⁻¹ = d⁄dX g₁ * g₁⁻¹ - PowerSeries.C S := by
    rw [hg₂_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.mul_inv_rev,
      derivative_rescale_exp]
    have hg₁_inv : g₁ * g₁⁻¹ = 1 := PowerSeries.mul_inv_cancel g₁ hg₁_c0
    have hE_inv : E * E⁻¹ = 1 := PowerSeries.mul_inv_cancel E hE_c0
    calc
      (g₁ * (E * PowerSeries.C (-S)) + E * d⁄dX g₁) * (E⁻¹ * g₁⁻¹)
          = (E * E⁻¹) * (d⁄dX g₁ * g₁⁻¹) + (g₁ * g₁⁻¹) * (E * E⁻¹) * PowerSeries.C (-S) := by
            ring
      _ = d⁄dX g₁ * g₁⁻¹ - PowerSeries.C S := by
            rw [hg₁_inv, hE_inv, one_mul, one_mul, one_mul, map_neg, sub_eq_add_neg]
  have hrec := congrArg (Polynomial.eval x) ((isShefferFor_daeheeSecond ha).succ_eq_recurrence n)
  rw [eval_daeheeSecondPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    derivative_exp_sub_one_inv, eval_umbralOp_rescale_exp, eval_daeheeSecondPoly,
    ← sub_eq_add_neg] at hrec
  change daeheeSecond (n + 1) x a =
    x * daeheeSecond n (x - 1) a -
      (umbralOp (d⁄dX g₂ * g₂⁻¹ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))
        (daeheeSecondPoly n a)).eval x at hrec
  rw [hlogd, sub_mul, map_sub, LinearMap.sub_apply, Polynomial.eval_sub,
    umbralOp_mul (PowerSeries.C S), umbralOp_C, Polynomial.eval_smul, smul_eq_mul,
    eval_umbralOp_rescale_exp, eval_daeheeSecondPoly, ← sub_eq_add_neg,
    eval_umbralOp_logDeriv_expDivX_of_generating ha
      (p := fun k ↦ daeheeSecondPoly k a)
      (fun y ↦ by simpa using daeheeSecond_generating a y) n x]
    at hrec
  simp_rw [umbralPair_daeheeSecondKernel_X_pow] at hrec
  rw [hrec]
  ring

/-! ### 3. Cauchy-number relations for Barnes-type Daehee polynomials -/

private lemma umbralPair_mul_logDivX_inv_X_pow (M : ℂ⟦X⟧) (m : ℕ) :
    umbralPair (M * logDivX⁻¹) (Polynomial.X ^ m) =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℂ) * cauchyNumber l * umbralPair M (Polynomial.X ^ (m - l)) := by
  rw [umbralPair_mul, umbralOp_cauchyNumber_X_pow, umbralPair_sum_right]
  exact Finset.sum_congr rfl fun l _ ↦ umbralPair_smul_right _ _ _

private lemma umbralPair_derivative_daeheeFirstKernel_mul_binomialSeries {r : ℕ} {a : Fin r → ℂ}
    (ha : ∀ j, a j ≠ 0) (y : ℂ) (k : ℕ) :
    umbralPair (d⁄dX (daeheeFirstKernel a) * PowerSeries.binomialSeries ℂ y) (Polynomial.X ^ k) =
      (1 / ((k + 1 : ℕ) : ℂ)) *
        ((r : ℂ) *
            ∑ l ∈ Finset.range (k + 2),
              ((k + 1).choose l : ℂ) * cauchyNumber l * daeheeFirst (k + 1 - l) (y - 1) a -
          ∑ j : Fin r, ∑ l ∈ Finset.range (k + 2),
            ((k + 1).choose l : ℂ) * a j * cauchyNumber l *
              daeheeFirst (k + 1 - l) (y + a j - 1) (Fin.snoc a (a j))) := by
  rw [umbralPair_X_pow_eq_div_succ_umbralPair_X_mul, ← mul_assoc,
    X_mul_derivative_daeheeFirstKernel ha]
  congr 1
  have hexpand :
      PowerSeries.binomialSeries ℂ (-1 : ℂ) * daeheeFirstKernel a *
          (∑ j : Fin r,
            (logDivX⁻¹ - PowerSeries.C (a j) * PowerSeries.binomialSeries ℂ (a j) *
              (logDivX * (binomDivX (a j))⁻¹) * logDivX⁻¹)) *
          PowerSeries.binomialSeries ℂ y =
        ∑ j : Fin r,
          (daeheeFirstKernel a * PowerSeries.binomialSeries ℂ (y - 1) * logDivX⁻¹ -
            PowerSeries.C (a j) *
              (daeheeFirstKernel (Fin.snoc a (a j)) *
                PowerSeries.binomialSeries ℂ (y + a j - 1) * logDivX⁻¹)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hby :
        PowerSeries.binomialSeries ℂ (-1 : ℂ) * PowerSeries.binomialSeries ℂ y =
          PowerSeries.binomialSeries ℂ (y - 1) := by
      rw [← PowerSeries.binomialSeries_add, add_comm, ← sub_eq_add_neg]
    have hbya :
        PowerSeries.binomialSeries ℂ (-1 : ℂ) * PowerSeries.binomialSeries ℂ (a j) *
            PowerSeries.binomialSeries ℂ y =
          PowerSeries.binomialSeries ℂ (y + a j - 1) := by
      rw [← PowerSeries.binomialSeries_add, ← PowerSeries.binomialSeries_add]
      congr 1
      ring
    rw [daeheeFirstKernel_snoc, ← hby, ← hbya]
    ring
  rw [hexpand, umbralPair_sum_left]
  simp_rw [umbralPair_sub_left]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      umbralPair_mul_logDivX_inv_X_pow]
    simp_rw [umbralPair_daeheeFirstKernel_mul_binomialSeries_X_pow]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [umbralPair_C_mul_left, umbralPair_mul_logDivX_inv_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [umbralPair_daeheeFirstKernel_mul_binomialSeries_X_pow]
    ring

private lemma umbralPair_derivative_daeheeSecondKernel_mul_binomialSeries {r : ℕ} {a : Fin r → ℂ}
    (ha : ∀ j, a j ≠ 0) (y : ℂ) (k : ℕ) :
    umbralPair (d⁄dX (daeheeSecondKernel a) * PowerSeries.binomialSeries ℂ y)
        (Polynomial.X ^ k) =
      (∑ j : Fin r, a j) * daeheeSecond k (y - 1) a +
        (1 / ((k + 1 : ℕ) : ℂ)) *
          ((r : ℂ) *
              ∑ l ∈ Finset.range (k + 2),
                ((k + 1).choose l : ℂ) * cauchyNumber l * daeheeSecond (k + 1 - l) (y - 1) a -
            ∑ j : Fin r, ∑ l ∈ Finset.range (k + 2),
              ((k + 1).choose l : ℂ) * a j * cauchyNumber l *
                daeheeSecond (k + 1 - l) (y - 1) (Fin.snoc a (a j))) := by
  rw [umbralPair_X_pow_eq_div_succ_umbralPair_X_mul, ← mul_assoc,
    X_mul_derivative_daeheeSecondKernel ha, add_mul, umbralPair_add_left, mul_add]
  have hby :
      PowerSeries.binomialSeries ℂ (-1 : ℂ) * PowerSeries.binomialSeries ℂ y =
        PowerSeries.binomialSeries ℂ (y - 1) := by
    rw [← PowerSeries.binomialSeries_add, add_comm, ← sub_eq_add_neg]
  have hterm2 :
      (1 / ((k + 1 : ℕ) : ℂ)) *
          umbralPair
            (PowerSeries.C (∑ j : Fin r, a j) * PowerSeries.X *
              PowerSeries.binomialSeries ℂ (-1 : ℂ) * daeheeSecondKernel a *
              PowerSeries.binomialSeries ℂ y)
            (Polynomial.X ^ (k + 1)) =
        (∑ j : Fin r, a j) * daeheeSecond k (y - 1) a := by
    have hrearr :
        PowerSeries.C (∑ j : Fin r, a j) * PowerSeries.X *
            PowerSeries.binomialSeries ℂ (-1 : ℂ) * daeheeSecondKernel a *
            PowerSeries.binomialSeries ℂ y =
          PowerSeries.X *
            (PowerSeries.C (∑ j : Fin r, a j) *
              (daeheeSecondKernel a * PowerSeries.binomialSeries ℂ (y - 1))) := by
      rw [← hby]
      ring
    rw [hrearr, umbralPair_X_mul_X_pow_succ, ← mul_assoc,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_mul,
      umbralPair_C_mul_left, umbralPair_daeheeSecondKernel_mul_binomialSeries_X_pow]
  rw [hterm2, add_comm]
  congr 2
  have hexpand :
      PowerSeries.binomialSeries ℂ (-1 : ℂ) * daeheeSecondKernel a *
          (∑ j : Fin r,
            (logDivX⁻¹ - PowerSeries.C (a j) * PowerSeries.binomialSeries ℂ (a j) *
              (logDivX * (binomDivX (a j))⁻¹) * logDivX⁻¹)) *
          PowerSeries.binomialSeries ℂ y =
        ∑ j : Fin r,
          (daeheeSecondKernel a * PowerSeries.binomialSeries ℂ (y - 1) * logDivX⁻¹ -
            PowerSeries.C (a j) *
              (daeheeSecondKernel (Fin.snoc a (a j)) *
                PowerSeries.binomialSeries ℂ (y - 1) * logDivX⁻¹)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [daeheeSecondKernel_snoc, ← hby]
    ring
  rw [hexpand, umbralPair_sum_left]
  simp_rw [umbralPair_sub_left]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      umbralPair_mul_logDivX_inv_X_pow]
    simp_rw [umbralPair_daeheeSecondKernel_mul_binomialSeries_X_pow]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [umbralPair_C_mul_left, umbralPair_mul_logDivX_inv_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [umbralPair_daeheeSecondKernel_mul_binomialSeries_X_pow]
    ring

/-- Cauchy-number relation for the Barnes-type Daehee polynomials of the first kind
$D_n(x \mid a_1, \dots, a_r)$ for $n \ge 1$ and $a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirst_cauchy_relation {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (x : ℂ) :
    daeheeFirst n x a =
      x * daeheeFirst (n - 1) (x - 1) a +
        ((r : ℂ) / (n : ℂ)) *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℂ) * cauchyNumber l * daeheeFirst (n - l) (x - 1) a -
        (1 / (n : ℂ)) *
          ∑ j : Fin r, ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℂ) * a j * cauchyNumber l *
              daeheeFirst (n - l) (x + a j - 1) (Fin.snoc a (a j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel,
    ← umbralPair_daeheeFirstKernel_mul_binomialSeries_X_pow, pow_succ',
    umbralPair_mul_X_right, Derivation.leibniz, smul_eq_mul, smul_eq_mul, umbralPair_add_left,
    derivative_binomialSeries_eq, mul_left_comm (daeheeFirstKernel a), umbralPair_C_mul_left,
    umbralPair_daeheeFirstKernel_mul_binomialSeries_X_pow,
    mul_comm (PowerSeries.binomialSeries ℂ x),
    umbralPair_derivative_daeheeFirstKernel_mul_binomialSeries ha x k]
  ring

/-- Cauchy-number relation for the Barnes-type Daehee polynomials of the second kind
$\widehat{D}_n(x \mid a_1, \dots, a_r)$ for $n \ge 1$ and $a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecond_cauchy_relation {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (x : ℂ) :
    daeheeSecond n x a =
      (x + ∑ j : Fin r, a j) * daeheeSecond (n - 1) (x - 1) a +
        ((r : ℂ) / (n : ℂ)) *
          ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℂ) * cauchyNumber l * daeheeSecond (n - l) (x - 1) a -
        (1 / (n : ℂ)) *
          ∑ j : Fin r, ∑ l ∈ Finset.range (n + 1),
            (n.choose l : ℂ) * a j * cauchyNumber l *
              daeheeSecond (n - l) (x - 1) (Fin.snoc a (a j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel,
    ← umbralPair_daeheeSecondKernel_mul_binomialSeries_X_pow, pow_succ',
    umbralPair_mul_X_right, Derivation.leibniz, smul_eq_mul, smul_eq_mul, umbralPair_add_left,
    derivative_binomialSeries_eq, mul_left_comm (daeheeSecondKernel a), umbralPair_C_mul_left,
    umbralPair_daeheeSecondKernel_mul_binomialSeries_X_pow,
    mul_comm (PowerSeries.binomialSeries ℂ x),
    umbralPair_derivative_daeheeSecondKernel_mul_binomialSeries ha x k]
  ring

/-! ### 4. Relations involving signed Stirling numbers of the first kind -/

private lemma stirling_umbralPair_identity (K : ℂ⟦X⟧) {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    ∑ l ∈ Finset.range (n - m + 1),
        (n.choose l : ℂ) * (Nat.signedStirlingFirst (n - l) m : ℂ) *
          umbralPair K (Polynomial.X ^ l) =
      ∑ l ∈ Finset.range (n - m + 1),
        ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) (m - 1) : ℂ) *
          umbralPair (K * PowerSeries.binomialSeries ℂ (-1 : ℂ)) (Polynomial.X ^ l) +
      ∑ l ∈ Finset.range (n - m),
        ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
          umbralPair (d⁄dX K) (Polynomial.X ^ l) := by
  have hway1 := umbralPair_mul_log_pow_X_pow K (by omega : m ≤ n)
  have hn_eq : (Polynomial.X : ℂ[X]) ^ n = Polynomial.X * Polynomial.X ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hway2 :
      umbralPair (K * (PowerSeries.log ℂ) ^ m) (Polynomial.X ^ n) =
        umbralPair (K * d⁄dX ((PowerSeries.log ℂ) ^ m)) (Polynomial.X ^ (n - 1)) +
          umbralPair (d⁄dX K * (PowerSeries.log ℂ) ^ m) (Polynomial.X ^ (n - 1)) := by
    rw [hn_eq, umbralPair_mul_X_right, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      umbralPair_add_left, mul_comm ((PowerSeries.log ℂ) ^ m)]
  have hterm1 :
      umbralPair (K * d⁄dX ((PowerSeries.log ℂ) ^ m)) (Polynomial.X ^ (n - 1)) =
        (m.factorial : ℂ) *
          ∑ l ∈ Finset.range (n - m + 1),
            ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) (m - 1) : ℂ) *
              umbralPair (K * PowerSeries.binomialSeries ℂ (-1 : ℂ)) (Polynomial.X ^ l) := by
    have hdlog :
        K * d⁄dX ((PowerSeries.log ℂ) ^ m) =
          (m : ℂ) • ((K * PowerSeries.binomialSeries ℂ (-1 : ℂ)) *
            (PowerSeries.log ℂ) ^ (m - 1)) := by
      rw [PowerSeries.derivative_pow, derivative_log_eq_binomialSeries_neg_one,
        PowerSeries.smul_eq_C_mul, ← map_natCast (PowerSeries.C (R := ℂ))]
      ring
    have hmfac : (m : ℂ) * ((m - 1).factorial : ℂ) = (m.factorial : ℂ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : m ≠ 0)
    rw [hdlog, umbralPair_smul_left,
      umbralPair_mul_log_pow_X_pow _ (by omega : m - 1 ≤ n - 1), ← mul_assoc, hmfac,
      show n - 1 - (m - 1) + 1 = n - m + 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show n - 1 - l = n - l - 1 by omega]
  have hterm2 :
      umbralPair (d⁄dX K * (PowerSeries.log ℂ) ^ m) (Polynomial.X ^ (n - 1)) =
        (m.factorial : ℂ) *
          ∑ l ∈ Finset.range (n - m),
            ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
              umbralPair (d⁄dX K) (Polynomial.X ^ l) := by
    rw [umbralPair_mul_log_pow_X_pow (d⁄dX K) (by omega : m ≤ n - 1),
      show n - 1 - m + 1 = n - m by omega]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show n - 1 - l = n - l - 1 by omega]
  have heq :
      (m.factorial : ℂ) *
          ∑ l ∈ Finset.range (n - m + 1),
            (n.choose l : ℂ) * (Nat.signedStirlingFirst (n - l) m : ℂ) *
              umbralPair K (Polynomial.X ^ l) =
        (m.factorial : ℂ) *
          (∑ l ∈ Finset.range (n - m + 1),
              ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) (m - 1) : ℂ) *
                umbralPair (K * PowerSeries.binomialSeries ℂ (-1 : ℂ)) (Polynomial.X ^ l) +
            ∑ l ∈ Finset.range (n - m),
              ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
                umbralPair (d⁄dX K) (Polynomial.X ^ l)) := by
    rw [mul_add, ← hway1, hway2, hterm1, hterm2]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) heq

private lemma choose_pred_div_succ {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    ((n - 1).choose l : ℂ) * (1 / ((l + 1 : ℕ) : ℂ)) =
      (1 / (n : ℂ)) * (n.choose (l + 1) : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hnat : ((k + 1 : ℕ) : ℂ) * (k.choose l : ℂ) =
      ((k + 1).choose (l + 1) : ℂ) * ((l + 1 : ℕ) : ℂ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k l
  have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hl0 : ((l + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
  field_simp [hk0, hl0]
  linear_combination hnat

/-- Relation connecting signed Stirling numbers of the first kind, classical Cauchy numbers, and
Barnes-type Daehee numbers and polynomials of the first kind for $1 \le m \le n - 1$ and
$a_1, \dots, a_r \neq 0$. -/
theorem daeheeFirst_stirling_relation {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    ∑ l ∈ Finset.range (n - m + 1),
        (n.choose l : ℂ) * (Nat.signedStirlingFirst (n - l) m : ℂ) * daeheeFirstNum l a =
      ∑ l ∈ Finset.range (n - m + 1),
        ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) (m - 1) : ℂ) *
          daeheeFirst l (-1) a +
      (1 / (n : ℂ)) *
        ∑ l ∈ Finset.range (n - m),
          (n.choose (l + 1) : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
            ((r : ℂ) *
                ∑ i ∈ Finset.range (l + 2),
                  ((l + 1).choose i : ℂ) * cauchyNumber i * daeheeFirst (l + 1 - i) (-1) a -
              ∑ j : Fin r, ∑ i ∈ Finset.range (l + 2),
                ((l + 1).choose i : ℂ) * a j * cauchyNumber i *
                  daeheeFirst (l + 1 - i) (a j - 1) (Fin.snoc a (a j))) := by
  have hid := stirling_umbralPair_identity (daeheeFirstKernel a) hm hmn
  simp_rw [umbralPair_daeheeFirstKernel_X_pow,
    umbralPair_daeheeFirstKernel_mul_binomialSeries_X_pow] at hid
  rw [hid]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hd := umbralPair_derivative_daeheeFirstKernel_mul_binomialSeries ha 0 l
  rw [PowerSeries.binomialSeries_zero, mul_one, zero_sub] at hd
  simp_rw [zero_add] at hd
  rw [hd]
  have hch := choose_pred_div_succ (by omega : 1 ≤ n) l
  calc
    ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
        ((1 / ((l + 1 : ℕ) : ℂ)) *
          ((r : ℂ) *
              ∑ i ∈ Finset.range (l + 2),
                ((l + 1).choose i : ℂ) * cauchyNumber i * daeheeFirst (l + 1 - i) (-1) a -
            ∑ j : Fin r, ∑ i ∈ Finset.range (l + 2),
              ((l + 1).choose i : ℂ) * a j * cauchyNumber i *
                daeheeFirst (l + 1 - i) (a j - 1) (Fin.snoc a (a j))))
        = (((n - 1).choose l : ℂ) * (1 / ((l + 1 : ℕ) : ℂ))) *
            (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
            ((r : ℂ) *
                ∑ i ∈ Finset.range (l + 2),
                  ((l + 1).choose i : ℂ) * cauchyNumber i * daeheeFirst (l + 1 - i) (-1) a -
              ∑ j : Fin r, ∑ i ∈ Finset.range (l + 2),
                ((l + 1).choose i : ℂ) * a j * cauchyNumber i *
                  daeheeFirst (l + 1 - i) (a j - 1) (Fin.snoc a (a j))) := by ring
    _ = (1 / (n : ℂ)) *
          ((n.choose (l + 1) : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
            ((r : ℂ) *
                ∑ i ∈ Finset.range (l + 2),
                  ((l + 1).choose i : ℂ) * cauchyNumber i * daeheeFirst (l + 1 - i) (-1) a -
              ∑ j : Fin r, ∑ i ∈ Finset.range (l + 2),
                ((l + 1).choose i : ℂ) * a j * cauchyNumber i *
                  daeheeFirst (l + 1 - i) (a j - 1) (Fin.snoc a (a j)))) := by
          rw [hch]
          ring

/-- Relation connecting signed Stirling numbers of the first kind, classical Cauchy numbers, and
Barnes-type Daehee numbers and polynomials of the second kind for $1 \le m \le n - 1$ and
$a_1, \dots, a_r \neq 0$. -/
theorem daeheeSecond_stirling_relation {r : ℕ} {a : Fin r → ℂ} (ha : ∀ j, a j ≠ 0) {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m + 1 ≤ n) :
    ∑ l ∈ Finset.range (n - m + 1),
        (n.choose l : ℂ) * (Nat.signedStirlingFirst (n - l) m : ℂ) * daeheeSecondNum l a =
      ∑ l ∈ Finset.range (n - m + 1),
        ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) (m - 1) : ℂ) *
          daeheeSecond l (-1) a +
      (1 / (n : ℂ)) *
        ∑ l ∈ Finset.range (n - m),
          (n.choose (l + 1) : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
            ((r : ℂ) *
                ∑ i ∈ Finset.range (l + 2),
                  ((l + 1).choose i : ℂ) * cauchyNumber i * daeheeSecond (l + 1 - i) (-1) a -
              ∑ j : Fin r, ∑ i ∈ Finset.range (l + 2),
                ((l + 1).choose i : ℂ) * a j * cauchyNumber i *
                  daeheeSecond (l + 1 - i) (-1) (Fin.snoc a (a j))) +
      ∑ l ∈ Finset.range (n - m),
        ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
          ∑ j : Fin r, a j * daeheeSecond l (-1) a := by
  have hid := stirling_umbralPair_identity (daeheeSecondKernel a) hm hmn
  simp_rw [umbralPair_daeheeSecondKernel_X_pow,
    umbralPair_daeheeSecondKernel_mul_binomialSeries_X_pow] at hid
  rw [hid, add_assoc]
  congr 1
  have hsplit :
      ∑ l ∈ Finset.range (n - m),
          ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
            umbralPair (d⁄dX (daeheeSecondKernel a)) (Polynomial.X ^ l) =
        ∑ l ∈ Finset.range (n - m),
            ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
              ∑ j : Fin r, a j * daeheeSecond l (-1) a +
          (1 / (n : ℂ)) *
            ∑ l ∈ Finset.range (n - m),
              (n.choose (l + 1) : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
                ((r : ℂ) *
                    ∑ i ∈ Finset.range (l + 2),
                      ((l + 1).choose i : ℂ) * cauchyNumber i * daeheeSecond (l + 1 - i) (-1) a -
                  ∑ j : Fin r, ∑ i ∈ Finset.range (l + 2),
                    ((l + 1).choose i : ℂ) * a j * cauchyNumber i *
                      daeheeSecond (l + 1 - i) (-1) (Fin.snoc a (a j))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hd := umbralPair_derivative_daeheeSecondKernel_mul_binomialSeries ha 0 l
    rw [PowerSeries.binomialSeries_zero, mul_one, zero_sub] at hd
    rw [hd, Finset.sum_mul, mul_add]
    congr 1
    have hch := choose_pred_div_succ (by omega : 1 ≤ n) l
    calc
      ((n - 1).choose l : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
          ((1 / ((l + 1 : ℕ) : ℂ)) *
            ((r : ℂ) *
                ∑ i ∈ Finset.range (l + 2),
                  ((l + 1).choose i : ℂ) * cauchyNumber i * daeheeSecond (l + 1 - i) (-1) a -
              ∑ j : Fin r, ∑ i ∈ Finset.range (l + 2),
                ((l + 1).choose i : ℂ) * a j * cauchyNumber i *
                  daeheeSecond (l + 1 - i) (-1) (Fin.snoc a (a j))))
          = (((n - 1).choose l : ℂ) * (1 / ((l + 1 : ℕ) : ℂ))) *
              (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
              ((r : ℂ) *
                  ∑ i ∈ Finset.range (l + 2),
                    ((l + 1).choose i : ℂ) * cauchyNumber i * daeheeSecond (l + 1 - i) (-1) a -
                ∑ j : Fin r, ∑ i ∈ Finset.range (l + 2),
                  ((l + 1).choose i : ℂ) * a j * cauchyNumber i *
                    daeheeSecond (l + 1 - i) (-1) (Fin.snoc a (a j))) := by ring
      _ = (1 / (n : ℂ)) *
            ((n.choose (l + 1) : ℂ) * (Nat.signedStirlingFirst (n - l - 1) m : ℂ) *
              ((r : ℂ) *
                  ∑ i ∈ Finset.range (l + 2),
                    ((l + 1).choose i : ℂ) * cauchyNumber i * daeheeSecond (l + 1 - i) (-1) a -
                ∑ j : Fin r, ∑ i ∈ Finset.range (l + 2),
                  ((l + 1).choose i : ℂ) * a j * cauchyNumber i *
                    daeheeSecond (l + 1 - i) (-1) (Fin.snoc a (a j)))) := by
            rw [hch]
            ring
  rw [hsplit, add_comm]

end Papers.arxiv_1401_3079
