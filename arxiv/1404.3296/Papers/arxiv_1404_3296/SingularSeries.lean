module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin Li, "Large Even Number Represent The Sum Of Odd Primes", arXiv:1404.3296 (v1),
https://arxiv.org/abs/1404.3296. Original paper copyright (c) 2014 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1404_3296.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Convergence, Euler Products, Positive Bounds, and Truncation of the Singular Series

This module establishes the analytic and arithmetic properties of the singular series $D(N)$,
$G(N)$, and $D(N, Q)$ of Jin Li (`arXiv:1404.3296v1`) for representing large even integers as
$N = p_1 + p_2 + 2p_3$:

1. Elementary totient power lower bounds $q^{1 - \varepsilon/2} \ll_\varepsilon \varphi(q)$,
   summability of $\sum_{q \ge 1} \varphi(q)^{-2}$, and uniform absolute convergence of $D(N)$
   and $G(N)$ independent of $N$.
2. Coprime multiplicativity and prime-power evaluations of $\mu(q) C_q(-N) / \varphi(q)^3$, the
   parity relations $G(N) = 0$ and $D(N) = 2 \sum_{q\text{ odd}} \mu(q) C_q(-N) / \varphi(q)^3$
   for even $N$, and the convergent Euler product factorizations of $G(N)$ and $D(N)$ for nonzero
   $N$.
3. Uniform positive lower and upper bounds $1 < D(N) < 4$ for every nonzero even integer $N$
   (hence $c_1 < D(N) < c_2$ for all even $N \ge 2$).
4. Uniform truncation remainder $D(N, Q) = D(N) + O_\varepsilon(Q^{-(1 - \varepsilon)})$ for every
   $0 < \varepsilon < 1$, $N \in \mathbb{Z}$, and $Q > 0$.
5. Hölder's parity evaluation of $\mu(q)^2 C_q(2a) / \varphi(q)^3$ for $\gcd(a, q) = 1$ and the
   exact major-arc finite sum identity evaluating to $D(N, Q)$.

## Main declarations

- `exists_rpow_le_mul_totient`, `exists_inv_totient_sq_le_div_rpow`,
  `summable_inv_totient_sq`: totient power lower bound and summability of
  $1 / \varphi(q)^2$.
- `uniform_abs_singularSeriesTerm_le`,
  `summable_abs_singularSeriesTerm`, `summable_singularSeriesTerm`,
  `summable_abs_odd_singularSeriesTerm`,
  `summable_odd_singularSeriesTerm`,
  `summable_abs_even_singularSeriesTerm`,
  `summable_even_singularSeriesTerm`: uniform majorant and absolute convergence of
  $G(N)$ and $D(N)$.
- `singularSeriesTerm_mul_of_coprime`,
  `singularSeriesTerm_prime_pow_of_two_le`,
  `intRamanujanSum_prime`, `singularSeriesTerm_prime`,
  `singularSeriesTerm_two_of_even`,
  `singularSeriesTerm_two_mul_of_even`: multiplicativity, prime-power values, and
  even-$N$ parity relation.
- `evenSingularSeriesG_eq_zero_of_even`,
  `evenSingularSeriesD_eq_two_mul_tsum_odd`,
  `multipliable_one_add_singularSeriesTerm`,
  `multipliable_eulerFactor_not_dvd`,
  `multipliable_subtype_eulerFactor_not_dvd`,
  `evenSingularSeriesG_eq_tprod`,
  `evenSingularSeriesG_eq_eulerProduct`,
  `evenSingularSeriesD_eq_eulerProduct`: parity identities and Euler products of
  $G(N)$ and $D(N)$.
- `one_lt_evenSingularSeriesD`, `evenSingularSeriesD_lt_four`,
  `exists_bounds_evenSingularSeriesD`: uniform positive bounds $1 < D(N) < 4$.
- `exists_abs_evenSingularSeriesG_sub_trunc_le`,
  `exists_abs_evenSingularSeriesD_sub_trunc_le`: uniform truncation bounds for $G(N)$ and
  $|D(N) - D(N, Q)| \le C / Q^{1 - \varepsilon}$.
- `moebius_sq_mul_intRamanujanSum_two_mul_int`,
  `moebius_sq_mul_intRamanujanSum_two_mul`,
  `sum_moebius_sq_intRamanujanSum_two_mul_stdExp_eq_truncD`: Ramanujan parity
  evaluation at $2a$ and exact major-arc arithmetic sum identity for $D(N, Q)$.

## Source correspondence

- `arXiv:1404.3296v1`, Section 3.1 (Main theorem, uniform bounds on $D(N)$):
  `exists_bounds_evenSingularSeriesD`.
- `arXiv:1404.3296v1`, Section 3.2 (The singular series):
  `exists_rpow_le_mul_totient`, `summable_inv_totient_sq`,
  `uniform_abs_singularSeriesTerm_le`,
  `summable_abs_singularSeriesTerm`,
  `singularSeriesTerm_mul_of_coprime`, `singularSeriesTerm_prime`,
  `evenSingularSeriesG_eq_zero_of_even`,
  `evenSingularSeriesD_eq_two_mul_tsum_odd`,
  `evenSingularSeriesG_eq_eulerProduct`,
  `evenSingularSeriesD_eq_eulerProduct`,
  `one_lt_evenSingularSeriesD`, `evenSingularSeriesD_lt_four`,
  `exists_abs_evenSingularSeriesG_sub_trunc_le`,
  `exists_abs_evenSingularSeriesD_sub_trunc_le`.
- `arXiv:1404.3296v1`, Section 3.4 (The integral over the major arcs, Hölder evaluation of
  $C_q(2a)$): `moebius_sq_mul_intRamanujanSum_two_mul`,
  `sum_moebius_sq_intRamanujanSum_two_mul_stdExp_eq_truncD`.
-/

public section

namespace Papers.arxiv_1404_3296

open CircleMethod

/-! ### 1. Totient lower bound and uniform absolute convergence -/

private lemma rpow_one_sub_le_totient_prime_pow_of_small {δ : ℝ} (hδ0 : 0 < δ) {p m : ℕ}
    (hp : p.Prime) :
    (((p ^ (m + 1) : ℕ) : ℝ) ^ (1 - δ)) ≤ 2 * (((p ^ (m + 1)).totient : ℕ) : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpk_ge1 : (1 : ℝ) ≤ ((p ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hp.pos
  have hexp_le : (((p ^ (m + 1) : ℕ) : ℝ) ^ (1 - δ)) ≤ ((p ^ (m + 1) : ℕ) : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hpk_ge1 (by linarith : 1 - δ ≤ 1)
  rw [Nat.totient_prime_pow_succ hp m, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  calc ((p : ℝ) ^ (m + 1)) ^ (1 - δ)
      ≤ (p : ℝ) ^ m * (p : ℝ) := by simpa [Nat.cast_pow, pow_succ] using hexp_le
    _ ≤ (p : ℝ) ^ m * (2 * ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * ((p : ℝ) ^ m * ((p : ℝ) - 1)) := by ring

private lemma rpow_one_sub_le_totient_prime_pow_of_large {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {p m : ℕ} (hp : p.Prime) (hpM : (2 : ℝ) ^ (1 / δ) ≤ p) :
    (((p ^ (m + 1) : ℕ) : ℝ) ^ (1 - δ)) ≤ (((p ^ (m + 1)).totient : ℕ) : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < p := by linarith
  have htwo_le_rpow : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hpM hδ0.le
  have hp_rpow_le : (p : ℝ) ^ (1 - δ) ≤ (p : ℝ) - 1 := by
    have hmul : (p : ℝ) ^ (1 - δ) * 2 ≤ (p : ℝ) := by
      calc (p : ℝ) ^ (1 - δ) * 2
          ≤ (p : ℝ) ^ (1 - δ) * (p : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left htwo_le_rpow (by positivity)
        _ = (p : ℝ) ^ ((1 - δ) + δ) := (Real.rpow_add hp_pos (1 - δ) δ).symm
        _ = (p : ℝ) := by simp
    linarith
  have hpm_rpow_le : ((p : ℝ) ^ m) ^ (1 - δ) ≤ (p : ℝ) ^ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by linarith : (1 : ℝ) ≤ p)) (by linarith : 1 - δ ≤ 1)
  rw [Nat.totient_prime_pow_succ hp m, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
    Nat.cast_one, Nat.cast_pow, pow_succ, Real.mul_rpow (by positivity) hp_pos.le]
  exact mul_le_mul hpm_rpow_le hp_rpow_le (by positivity) (by positivity)

private lemma exists_rpow_one_sub_le_mul_totient_aux {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ (1 - δ) ≤ C * (q.totient : ℝ) := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · refine ⟨1, zero_lt_one, fun q hq ↦ ?_⟩
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have htot1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    calc (q : ℝ) ^ (1 - δ)
        ≤ (q : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = 1 := Real.rpow_zero _
      _ ≤ 1 * (q.totient : ℝ) := by linarith
  · let M : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 2
    let S : ℕ → Finset ℕ := fun q ↦ (Finset.range M).filter (fun r ↦ r.Prime ∧ r ∣ q)
    have hmain : ∀ q : ℕ, 1 ≤ q →
        (q : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (S q).card * (q.totient : ℝ) := by
      intro q
      induction q using Nat.recOnPosPrimePosCoprime with
      | zero => intro h; omega
      | one =>
        intro _
        simp [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)]
      | prime_pow p k hp hk =>
        intro _
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rcases lt_or_ge p M with hpM | hpM
        · have hmem : p ∈ S (p ^ (m + 1)) := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hpM, hp, dvd_pow_self p (Nat.succ_ne_zero m)⟩
          have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (S (p ^ (m + 1))).card := by
            simpa using pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.card_pos.mpr ⟨p, hmem⟩)
          exact (rpow_one_sub_le_totient_prime_pow_of_small hδ hp).trans
            (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
        · have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ p :=
            (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ p))
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (S (p ^ (m + 1))).card := one_le_pow₀ (by norm_num)
          calc (((p ^ (m + 1) : ℕ) : ℝ) ^ (1 - δ))
              ≤ 1 * (((p ^ (m + 1)).totient : ℕ) : ℝ) := by
                simpa using rpow_one_sub_le_totient_prime_pow_of_large hδ hδ1 hp hp_ge
            _ ≤ (2 : ℝ) ^ (S (p ^ (m + 1))).card * (((p ^ (m + 1)).totient : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      | coprime a b ha hb hcop iha ihb =>
        intro _
        have hdisj : Disjoint (S a) (S b) := Finset.disjoint_left.mpr fun r hra hrb ↦ by
          simp only [S, Finset.mem_filter] at hra hrb
          exact hra.2.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hra.2.2 hrb.2.2)
        have hsub : S a ∪ S b ⊆ S (a * b) := fun r hr ↦ by
          simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hr ⊢
          rcases hr with ⟨hrM, hrp, hra⟩ | ⟨hrM, hrp, hrb⟩
          · exact ⟨hrM, hrp, dvd_mul_of_dvd_left hra b⟩
          · exact ⟨hrM, hrp, dvd_mul_of_dvd_right hrb a⟩
        have hcard : (S a).card + (S b).card ≤ (S (a * b)).card :=
          (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b),
          Nat.totient_mul hcop, Nat.cast_mul]
        calc (a : ℝ) ^ (1 - δ) * (b : ℝ) ^ (1 - δ)
            ≤ ((2 : ℝ) ^ (S a).card * (a.totient : ℝ)) *
                ((2 : ℝ) ^ (S b).card * (b.totient : ℝ)) :=
              mul_le_mul (iha ha.le) (ihb hb.le) (by positivity) (by positivity)
          _ = (2 : ℝ) ^ ((S a).card + (S b).card) * ((a.totient : ℝ) * (b.totient : ℝ)) := by
              rw [pow_add]; ring
          _ ≤ (2 : ℝ) ^ (S (a * b)).card * ((a.totient : ℝ) * (b.totient : ℝ)) :=
              mul_le_mul_of_nonneg_right (pow_right_mono₀ (by norm_num) hcard) (by positivity)
    refine ⟨(2 : ℝ) ^ M, by positivity, fun q hq ↦ (hmain q hq).trans ?_⟩
    have hcard_le : (S q).card ≤ M := (Finset.card_filter_le _ _).trans_eq (Finset.card_range M)
    exact mul_le_mul_of_nonneg_right (pow_right_mono₀ (by norm_num) hcard_le) (Nat.cast_nonneg _)

/-- Elementary totient power lower bound: for every $\varepsilon > 0$, there exists $C > 0$ such
that $q^{1 - \varepsilon / 2} \le C \varphi(q)$ for all $q \ge 1$. -/
theorem exists_rpow_le_mul_totient {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → (q : ℝ) ^ (1 - ε / 2) ≤ C * (q.totient : ℝ) :=
  exists_rpow_one_sub_le_mul_totient_aux (half_pos hε)

/-- Squared reciprocal totient upper bound: for every $\varepsilon > 0$, there exists $C > 0$ such
that $1 / \varphi(q)^2 \le C / q^{2 - \varepsilon}$ for all $q \ge 1$. -/
theorem exists_inv_totient_sq_le_div_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → 1 / (q.totient : ℝ) ^ 2 ≤ C / (q : ℝ) ^ (2 - ε) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_rpow_le_mul_totient hε
  refine ⟨C₀ ^ 2, pow_pos hC₀ 2, fun q hq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hphi_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [div_le_div_iff₀ (pow_pos hphi_pos 2) (Real.rpow_pos_of_pos hq_pos _), one_mul]
  have hsq : ((q : ℝ) ^ (1 - ε / 2)) ^ 2 ≤ (C₀ * (q.totient : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hbound q hq) 2
  have hexp : ((q : ℝ) ^ (1 - ε / 2)) ^ 2 = (q : ℝ) ^ (2 - ε) := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ (1 - ε / 2)) 2, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  linarith [show (C₀ * (q.totient : ℝ)) ^ 2 = C₀ ^ 2 * (q.totient : ℝ) ^ 2 by ring]

/-- Summability of the reciprocal squared totient series $\sum_{q \ge 1} 1 / \varphi(q)^2$. -/
theorem summable_inv_totient_sq :
    Summable (fun q : ℕ ↦ if q = 0 then (0 : ℝ) else 1 / (q.totient : ℝ) ^ 2) := by
  obtain ⟨C, _, hbound⟩ := exists_inv_totient_sq_le_div_rpow (ε := 1 / 2) (by norm_num)
  have hp : Summable (fun q : ℕ ↦ C * (1 / (q : ℝ) ^ (3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun q ↦ ?_) hp
  rcases eq_or_ne q 0 with rfl | hq0
  · norm_num [Real.zero_rpow]
  · rw [ite_eq_right hq0, show (3 / 2 : ℝ) = 2 - 1 / 2 by norm_num, mul_one_div]
    exact hbound q (Nat.pos_of_ne_zero hq0)

/-- Uniform majorant bound $|\mu(q) C_q(-N) / \varphi(q)^3| \le 1 / \varphi(q)^2$ (and $0$ at
$q = 0$), independent of $N \in \mathbb{Z}$. -/
theorem uniform_abs_singularSeriesTerm_le (N : ℤ) (q : ℕ) :
    |singularSeriesTerm N q| ≤ if q = 0 then (0 : ℝ) else 1 / (q.totient : ℝ) ^ 2 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · rw [ite_eq_right hq0]
    exact abs_singularSeriesTerm_le (Nat.pos_of_ne_zero hq0)

/-- Absolute convergence of the full singular series $G(N)$ for every $N \in \mathbb{Z}$. -/
theorem summable_abs_singularSeriesTerm (N : ℤ) :
    Summable (fun q : ℕ ↦ |singularSeriesTerm N q|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (uniform_abs_singularSeriesTerm_le N)
    summable_inv_totient_sq

/-- Convergence of `singularSeriesTerm N` for every $N \in \mathbb{Z}$. -/
theorem summable_singularSeriesTerm (N : ℤ) : Summable (singularSeriesTerm N) :=
  (summable_abs_singularSeriesTerm N).of_abs

/-- Absolute convergence of the odd-modulus subseries of $D(N)$ for every $N \in \mathbb{Z}$. -/
theorem summable_abs_odd_singularSeriesTerm (N : ℤ) :
    Summable (fun q : ℕ ↦ |if Odd q then singularSeriesTerm N q else 0|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun q ↦ ?_) summable_inv_totient_sq
  by_cases h : Odd q
  · simpa [h] using uniform_abs_singularSeriesTerm_le N q
  · rw [ite_eq_right h, abs_zero]
    split_ifs <;> positivity

/-- Convergence of the odd-modulus subseries of $D(N)$ for every $N \in \mathbb{Z}$. -/
theorem summable_odd_singularSeriesTerm (N : ℤ) :
    Summable (fun q : ℕ ↦ if Odd q then singularSeriesTerm N q else 0) :=
  (summable_abs_odd_singularSeriesTerm N).of_abs

/-- Absolute convergence of the positive even-modulus subseries of $D(N)$ for every
$N \in \mathbb{Z}$. -/
theorem summable_abs_even_singularSeriesTerm (N : ℤ) :
    Summable (fun q : ℕ ↦ |if q ≠ 0 ∧ Even q then singularSeriesTerm N q else 0|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun q ↦ ?_) summable_inv_totient_sq
  by_cases h : q ≠ 0 ∧ Even q
  · simpa [h] using uniform_abs_singularSeriesTerm_le N q
  · rw [ite_eq_right h, abs_zero]
    split_ifs <;> positivity

/-- Convergence of the positive even-modulus subseries of $D(N)$ for every $N \in \mathbb{Z}$. -/
theorem summable_even_singularSeriesTerm (N : ℤ) :
    Summable (fun q : ℕ ↦ if q ≠ 0 ∧ Even q then singularSeriesTerm N q else 0) :=
  (summable_abs_even_singularSeriesTerm N).of_abs

/-! ### 2. Multiplicativity, prime-power evaluations, parity relations, and Euler products -/

/-- Coprime multiplicativity of `singularSeriesTerm N` in the modulus $q$. -/
theorem singularSeriesTerm_mul_of_coprime {N : ℤ} {m n : ℕ} (hcop : m.Coprime n) :
    singularSeriesTerm N (m * n) = singularSeriesTerm N m * singularSeriesTerm N n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  rw [singularSeriesTerm_of_pos (mul_pos hm_pos hn_pos), singularSeriesTerm_of_pos hm_pos,
    singularSeriesTerm_of_pos hn_pos,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ZMod.intRamanujanSum_mul_of_coprime hcop (-N), Nat.totient_mul hcop]
  push_cast
  ring

/-- Vanishing of `singularSeriesTerm N (p ^ k)` at prime powers $p^k$ with $k \ge 2$,
since $\mu(p^k) = 0$. -/
theorem singularSeriesTerm_prime_pow_of_two_le {N : ℤ} {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    singularSeriesTerm N (p ^ k) = 0 := by
  rw [singularSeriesTerm_of_pos (pow_pos hp.pos k),
    ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
  simp

/-- Prime-modulus evaluation of `ZMod.intRamanujanSum`: for prime $p$ and $m \in \mathbb{Z}$,
$C_p(m) = p - 1$ if $p \mid m$ and $-1$ otherwise. -/
theorem intRamanujanSum_prime {p : ℕ} (hp : p.Prime) (m : ℤ) :
    ZMod.intRamanujanSum p m = if (p : ℤ) ∣ m then (p : ℤ) - 1 else -1 := by
  have : Fact p.Prime := ⟨hp⟩
  apply Int.cast_injective (α := ℂ)
  rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum p m, ZMod.ramanujanSum_prime (m : ZMod p)]
  by_cases hdvd : (p : ℤ) ∣ m
  · rw [ite_eq_left ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd), ite_eq_left hdvd]
    push_cast [hp.one_le]; rfl
  · rw [ite_eq_right (mt (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hdvd), ite_eq_right hdvd]
    push_cast; rfl

/-- Prime-modulus evaluation of `singularSeriesTerm`: for prime $p$,
$\mu(p) C_p(-N) / \varphi(p)^3$ equals $-1 / (p - 1)^2$ if $p \mid N$ and $1 / (p - 1)^3$ if
$p \nmid N$. -/
theorem singularSeriesTerm_prime {N : ℤ} {p : ℕ} (hp : p.Prime) :
    singularSeriesTerm N p =
      if (p : ℤ) ∣ N then -1 / ((p : ℝ) - 1) ^ 2 else 1 / ((p : ℝ) - 1) ^ 3 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [singularSeriesTerm_of_pos hp.pos, ArithmeticFunction.moebius_apply_prime hp,
    intRamanujanSum_prime hp (-N), Nat.totient_prime hp]
  push_cast [hp.one_le]
  by_cases hdvd : (p : ℤ) ∣ N
  · rw [ite_eq_left (dvd_neg.mpr hdvd), ite_eq_left hdvd]
    field_simp [hp1_ne]
  · rw [ite_eq_right (mt dvd_neg.mp hdvd), ite_eq_right hdvd]
    ring

/-- At $q = 2$ for even $N$, `singularSeriesTerm N 2` equals $-1$. -/
theorem singularSeriesTerm_two_of_even {N : ℤ} (hN : Even N) :
    singularSeriesTerm N 2 = -1 := by
  have h2 : ((2 : ℕ) : ℤ) ∣ N := even_iff_two_dvd.mp hN
  rw [singularSeriesTerm_prime Nat.prime_two, ite_eq_left h2]
  norm_num

/-- Parity negation identity for even $N$: when $q$ is odd,
$\text{singularSeriesTerm}(N, 2q) = -\text{singularSeriesTerm}(N, q)$. -/
theorem singularSeriesTerm_two_mul_of_even {N : ℤ} {q : ℕ} (hN : Even N) (hq : Odd q) :
    singularSeriesTerm N (2 * q) = -singularSeriesTerm N q := by
  have hcop : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
  rw [singularSeriesTerm_mul_of_coprime hcop, singularSeriesTerm_two_of_even hN, neg_one_mul]

private lemma singularSeriesTerm_two_mul_eq_neg_ite_odd {N : ℤ} (hN : Even N) (m : ℕ) :
    singularSeriesTerm N (2 * m) = -(if Odd m then singularSeriesTerm N m else 0) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases Nat.even_or_odd m with hEven | hOdd
  · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp hEven
    have hnsq : ¬Squarefree (2 * (2 * r)) := fun hsq ↦ by
      have := Nat.isUnit_iff.mp (hsq 2 ⟨r, by ring⟩)
      omega
    rw [singularSeriesTerm_of_pos (by omega),
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq,
      ite_eq_right (Nat.not_odd_iff_even.mpr hEven)]
    simp
  · rw [ite_eq_left hOdd, singularSeriesTerm_two_mul_of_even hN hOdd]

private lemma tsum_even_singularSeriesTerm_eq_neg_odd {N : ℤ} (hN : Even N) :
    (∑' q : ℕ, if q ≠ 0 ∧ Even q then singularSeriesTerm N q else 0) =
      -(∑' q : ℕ, if Odd q then singularSeriesTerm N q else 0) := by
  let f : ℕ → ℝ := fun q ↦ if q ≠ 0 ∧ Even q then singularSeriesTerm N q else 0
  have hf_sum : Summable f := summable_even_singularSeriesTerm N
  rw [← tsum_even_add_odd (hf_sum.comp_injective (mul_right_injective₀ two_ne_zero))
    (hf_sum.comp_injective (fun a b h ↦ by omega))]
  have hodd_zero : ∀ k : ℕ, f (2 * k + 1) = 0 := fun k ↦
    ite_eq_right fun ⟨_, hev⟩ ↦ Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ hev
  have heven_congr : (∑' k : ℕ, f (2 * k)) =
      ∑' k : ℕ, -(if Odd k then singularSeriesTerm N k else 0) := by
    refine tsum_congr fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [f]
    · dsimp only [f]
      rw [ite_eq_left ⟨by omega, ⟨k, by ring⟩⟩, singularSeriesTerm_two_mul_eq_neg_ite_odd hN k]
  simp_rw [hodd_zero, tsum_zero, add_zero, heven_congr, tsum_neg]

/-- For every even integer $N$, the full singular series $G(N)$ vanishes. -/
theorem evenSingularSeriesG_eq_zero_of_even {N : ℤ} (hN : Even N) :
    evenSingularSeriesG N = 0 := by
  have hsplit : ∀ q : ℕ, singularSeriesTerm N q =
      (if Odd q then singularSeriesTerm N q else 0) +
        (if q ≠ 0 ∧ Even q then singularSeriesTerm N q else 0) := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    rcases Nat.even_or_odd q with hEven | hOdd
    · simp [hq0, hEven, Nat.not_odd_iff_even.mpr hEven]
    · simp [hq0, hOdd, Nat.not_even_iff_odd.mpr hOdd]
  rw [evenSingularSeriesG_def, show singularSeriesTerm N = _ from funext hsplit,
    (summable_odd_singularSeriesTerm N).tsum_add (summable_even_singularSeriesTerm N),
    tsum_even_singularSeriesTerm_eq_neg_odd hN, add_neg_cancel]

/-- For every even integer $N$, the alternating singular series $D(N)$ equals twice its odd-modulus
subseries: $D(N) = 2 \sum_{q\text{ odd}} \mu(q) C_q(-N) / \varphi(q)^3$. -/
theorem evenSingularSeriesD_eq_two_mul_tsum_odd {N : ℤ} (hN : Even N) :
    evenSingularSeriesD N = 2 * ∑' q : ℕ, if Odd q then singularSeriesTerm N q else 0 := by
  rw [evenSingularSeriesD_def, tsum_even_singularSeriesTerm_eq_neg_odd hN, sub_neg_eq_add, two_mul]

private lemma tsum_prime_pow_singularSeriesTerm (N : ℤ) (p : Nat.Primes) :
    (∑' e : ℕ, singularSeriesTerm N ((p : ℕ) ^ e)) = 1 + singularSeriesTerm N p := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · rw [Finset.sum_pair zero_ne_one, pow_zero, pow_one, singularSeriesTerm_one]
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    exact singularSeriesTerm_prime_pow_of_two_le p.prop (by omega)

/-- Convergence (`Multipliable`) of the full prime Euler product
$\prod_p (1 + \mu(p) C_p(-N) / \varphi(p)^3)$ over `Nat.Primes`. -/
theorem multipliable_one_add_singularSeriesTerm (N : ℤ) :
    Multipliable (fun p : Nat.Primes ↦ 1 + singularSeriesTerm N p) := by
  have hprod := EulerProduct.eulerProduct_hasProd (f := singularSeriesTerm N)
    (singularSeriesTerm_one N) (fun hcop ↦ singularSeriesTerm_mul_of_coprime hcop)
    (by simpa only [Real.norm_eq_abs] using summable_abs_singularSeriesTerm N)
    (singularSeriesTerm_zero N)
  exact (multipliable_congr (fun p ↦ tsum_prime_pow_singularSeriesTerm N p)).mp hprod.multipliable

/-- Unconditional Euler product representation $G(N) = \prod_p (1 + \mu(p) C_p(-N) / \varphi(p)^3)$
for every $N \in \mathbb{Z}$. -/
theorem evenSingularSeriesG_eq_tprod (N : ℤ) :
    evenSingularSeriesG N = ∏' p : Nat.Primes, (1 + singularSeriesTerm N p) := by
  rw [evenSingularSeriesG_def, ← EulerProduct.eulerProduct_tprod (f := singularSeriesTerm N)
    (singularSeriesTerm_one N) (fun hcop ↦ singularSeriesTerm_mul_of_coprime hcop)
    (by simpa only [Real.norm_eq_abs] using summable_abs_singularSeriesTerm N)
    (singularSeriesTerm_zero N)]
  exact tprod_congr (tsum_prime_pow_singularSeriesTerm N)

private lemma summable_inv_prime_sub_one_cube :
    Summable (fun p : Nat.Primes ↦ 1 / (((p : ℕ) : ℝ) - 1) ^ 3) := by
  have hinj : Summable (fun p : Nat.Primes ↦ 8 * (1 / ((p : ℕ) : ℝ) ^ 3)) :=
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).mul_left 8).comp_injective
      Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hinj
  · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    exact div_nonneg zero_le_one (pow_nonneg (by linarith) 3)
  · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    have hp_pos : (0 : ℝ) < (p : ℕ) := by linarith
    have hp1_pos : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
    have hcube : (((p : ℕ) : ℝ) / 2) ^ 3 ≤ (((p : ℕ) : ℝ) - 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [mul_one_div, div_le_div_iff₀ (pow_pos hp1_pos 3) (pow_pos hp_pos 3)]
    linarith [show (((p : ℕ) : ℝ) / 2) ^ 3 = ((p : ℕ) : ℝ) ^ 3 / 8 by ring]

/-- Convergence (`Multipliable`) of the unramified prime Euler product factor
`if (p : ℤ) ∣ N then 1 else 1 + 1 / (p - 1)^3` over `Nat.Primes`. -/
theorem multipliable_eulerFactor_not_dvd (N : ℤ) :
    Multipliable (fun p : Nat.Primes ↦
      if ((p : ℕ) : ℤ) ∣ N then (1 : ℝ) else 1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3) := by
  have hsum : Summable (fun p : Nat.Primes ↦
      ‖if ((p : ℕ) : ℤ) ∣ N then (0 : ℝ) else 1 / (((p : ℕ) : ℝ) - 1) ^ 3‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      summable_inv_prime_sub_one_cube
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    by_cases hdvd : ((p : ℕ) : ℤ) ∣ N
    · rw [ite_eq_left hdvd, norm_zero]
      exact div_nonneg zero_le_one (pow_nonneg (by linarith) 3)
    · rw [ite_eq_right hdvd,
        Real.norm_of_nonneg (div_nonneg zero_le_one (pow_nonneg (by linarith) 3))]
  refine (multipliable_one_add_of_summable hsum).congr fun p ↦ ?_
  by_cases hdvd : ((p : ℕ) : ℤ) ∣ N <;> simp [hdvd]

/-- Convergence (`Multipliable`) of $\prod_{p \nmid N} (1 + 1 / (p - 1)^3)$ indexed by the subtype
`{p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N}`. -/
theorem multipliable_subtype_eulerFactor_not_dvd (N : ℤ) :
    Multipliable (fun p : {p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N} ↦
      1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3) := by
  have hsum : Summable (fun p : {p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N} ↦
      ‖1 / (((p : ℕ) : ℝ) - 1) ^ 3‖) := by
    refine (summable_inv_prime_sub_one_cube.comp_injective Subtype.val_injective).congr fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.prop.two_le
    exact (Real.norm_of_nonneg (div_nonneg zero_le_one (pow_nonneg (by linarith) 3))).symm
  exact multipliable_one_add_of_summable hsum

private noncomputable def primesDvdEquivPrimeFactors {N : ℤ} (hN0 : N ≠ 0) :
    {p : Nat.Primes // ((p : ℕ) : ℤ) ∣ N} ≃ N.natAbs.primeFactors where
  toFun p := ⟨p.1.1, Nat.mem_primeFactors.mpr
    ⟨p.1.prop, Int.ofNat_dvd_left.mp p.2, Int.natAbs_ne_zero.mpr hN0⟩⟩
  invFun q := ⟨⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩,
    Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors q.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma tprod_primesDvd_eq_prod_primeFactors {N : ℤ} (hN0 : N ≠ 0) (g : ℕ → ℝ) :
    (∏' p : ({p : Nat.Primes | ((p : ℕ) : ℤ) ∣ N} : Set Nat.Primes), g (p.1 : ℕ)) =
      ∏ q ∈ N.natAbs.primeFactors, g q := by
  calc (∏' p : ({p : Nat.Primes | ((p : ℕ) : ℤ) ∣ N} : Set Nat.Primes), g (p.1 : ℕ))
      = ∏' p : {p : Nat.Primes // ((p : ℕ) : ℤ) ∣ N},
          g (primesDvdEquivPrimeFactors hN0 p).1 := rfl
    _ = ∏' q : N.natAbs.primeFactors, g q.1 :=
        (primesDvdEquivPrimeFactors hN0).tprod_eq (fun q : N.natAbs.primeFactors ↦ g q.1)
    _ = ∏ q ∈ N.natAbs.primeFactors, g q := Finset.tprod_subtype' N.natAbs.primeFactors g

/-- Euler product formula for the full singular series $G(N)$ for every nonzero integer $N \neq 0$:
$$G(N) = \prod_{p \mid N} \left(1 - \frac{1}{(p - 1)^2}\right)
  \prod_{p \nmid N} \left(1 + \frac{1}{(p - 1)^3}\right).$$ -/
theorem evenSingularSeriesG_eq_eulerProduct {N : ℤ} (hN0 : N ≠ 0) :
    evenSingularSeriesG N =
      (∏ p ∈ N.natAbs.primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
        (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N},
          (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3)) := by
  let F : Nat.Primes → ℝ := fun p ↦ 1 + singularSeriesTerm N p
  let s : Set Nat.Primes := {p : Nat.Primes | ((p : ℕ) : ℤ) ∣ N}
  have : Finite s := Finite.of_equiv _ (primesDvdEquivPrimeFactors hN0).symm
  have hs_mult : Multipliable (F ∘ (↑) : s → ℝ) := Multipliable.of_finite
  have hsc_congr : ∀ p : (sᶜ : Set Nat.Primes),
      F p.1 = 1 + 1 / (((p.1 : ℕ) : ℝ) - 1) ^ 3 := fun p ↦ by
    have hndvd : ¬((p.1 : ℕ) : ℤ) ∣ N := p.2
    dsimp only [F]; rw [singularSeriesTerm_prime p.1.prop, ite_eq_right hndvd]
  have hsc_mult : Multipliable (F ∘ (↑) : (sᶜ : Set Nat.Primes) → ℝ) :=
    (multipliable_subtype_eulerFactor_not_dvd N).congr fun p ↦ (hsc_congr p).symm
  rw [evenSingularSeriesG_eq_tprod N, ← Multipliable.tprod_mul_tprod_compl hs_mult hsc_mult]
  congr 1
  · rw [← tprod_primesDvd_eq_prod_primeFactors hN0 (fun q ↦ 1 - 1 / ((q : ℝ) - 1) ^ 2)]
    refine tprod_congr fun p ↦ ?_
    have hp_dvd : ((p.1 : ℕ) : ℤ) ∣ N := p.2
    dsimp only [F]; rw [singularSeriesTerm_prime p.1.prop, ite_eq_left hp_dvd]; ring
  · exact tprod_congr hsc_congr

/-- Euler product formula for the alternating singular series $D(N)$ for every nonzero even integer
$N$:
$$D(N) = 2 \prod_{p \mid N,\, p\text{ odd}} \left(1 - \frac{1}{(p - 1)^2}\right)
  \prod_{p \nmid N} \left(1 + \frac{1}{(p - 1)^3}\right).$$ -/
theorem evenSingularSeriesD_eq_eulerProduct {N : ℤ} (hN : Even N) (hN0 : N ≠ 0) :
    evenSingularSeriesD N =
      2 * (∏ p ∈ N.natAbs.primeFactors.filter Odd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
        (∏' p : {p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N},
          (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3)) := by
  let fOdd : ℕ → ℝ := fun q ↦ if Odd q then singularSeriesTerm N q else 0
  have hf1 : fOdd 1 = 1 := by simp [fOdd]
  have hf0 : fOdd 0 = 0 := by simp [fOdd]
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → fOdd (m * n) = fOdd m * fOdd n := fun {m n} hcop ↦ by
    dsimp only [fOdd]
    by_cases hm : Odd m <;> by_cases hn : Odd n
    · rw [ite_eq_left (hm.mul hn), ite_eq_left hm, ite_eq_left hn]
      exact singularSeriesTerm_mul_of_coprime hcop
    all_goals simp [hm, hn, Nat.odd_mul]
  have hfsum : Summable (fun q : ℕ ↦ ‖fOdd q‖) := by
    simpa only [fOdd, Real.norm_eq_abs] using summable_abs_odd_singularSeriesTerm N
  let FOdd : Nat.Primes → ℝ := fun p ↦ 1 + if Odd (p : ℕ) then singularSeriesTerm N p else 0
  have hlocal : ∀ p : Nat.Primes, (∑' e : ℕ, fOdd ((p : ℕ) ^ e)) = FOdd p := fun p ↦ by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair zero_ne_one, pow_zero, pow_one, hf1]
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      dsimp only [fOdd]; rw [singularSeriesTerm_prime_pow_of_two_le p.prop (by omega), ite_self]
  have htprod : (∑' q : ℕ, fOdd q) = ∏' p : Nat.Primes, FOdd p :=
    (EulerProduct.eulerProduct_tprod hf1 hfmul hfsum hf0).symm.trans (tprod_congr hlocal)
  let s : Set Nat.Primes := {p : Nat.Primes | ((p : ℕ) : ℤ) ∣ N}
  have : Finite s := Finite.of_equiv _ (primesDvdEquivPrimeFactors hN0).symm
  have hs_mult : Multipliable (FOdd ∘ (↑) : s → ℝ) := Multipliable.of_finite
  have h2_dvd : ((2 : ℕ) : ℤ) ∣ N := even_iff_two_dvd.mp hN
  have hsc_congr : ∀ p : (sᶜ : Set Nat.Primes),
      FOdd p.1 = 1 + 1 / (((p.1 : ℕ) : ℝ) - 1) ^ 3 := fun p ↦ by
    have hndvd : ¬((p.1 : ℕ) : ℤ) ∣ N := p.2
    have hp_odd : Odd (p.1 : ℕ) :=
      p.1.prop.eq_two_or_odd'.resolve_left (fun h2 ↦ hndvd (h2 ▸ h2_dvd))
    dsimp only [FOdd]
    rw [ite_eq_left hp_odd, singularSeriesTerm_prime p.1.prop, ite_eq_right hndvd]
  have hsc_mult : Multipliable (FOdd ∘ (↑) : (sᶜ : Set Nat.Primes) → ℝ) :=
    (multipliable_subtype_eulerFactor_not_dvd N).congr fun p ↦ (hsc_congr p).symm
  have hs_eval : (∏' p : s, FOdd p.1) =
      ∏ p ∈ N.natAbs.primeFactors.filter Odd, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [Finset.prod_filter, ← tprod_primesDvd_eq_prod_primeFactors hN0
      (fun q ↦ if Odd q then 1 - 1 / ((q : ℝ) - 1) ^ 2 else 1)]
    refine tprod_congr fun p ↦ ?_
    have hp_dvd : ((p.1 : ℕ) : ℤ) ∣ N := p.2
    dsimp only [FOdd]
    by_cases hodd : Odd (p.1 : ℕ)
    · rw [ite_eq_left hodd, ite_eq_left hodd, singularSeriesTerm_prime p.1.prop,
        ite_eq_left hp_dvd]; ring
    · rw [ite_eq_right hodd, ite_eq_right hodd, add_zero]
  rw [evenSingularSeriesD_eq_two_mul_tsum_odd hN, show (∑' q : ℕ, _) = ∑' q : ℕ, fOdd q from rfl,
    htprod, ← Multipliable.tprod_mul_tprod_compl hs_mult hsc_mult, hs_eval, tprod_congr hsc_congr,
    ← mul_assoc]
  rfl

/-! ### 3. Uniform positive bounds $1 < D(N) < 4$ -/

private lemma prod_Icc_one_sub_inv_sq_eq {M : ℕ} (hM : 2 ≤ M) :
    (∏ m ∈ Finset.Icc 2 M, (1 - 1 / (m : ℝ) ^ 2)) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  refine Nat.le_induction (by norm_num) (fun k hk ih ↦ ?_) M hM
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp), ih, Nat.cast_add, Nat.cast_one]
  field_simp [hk_pos.ne', hk1_pos.ne']; ring

private lemma half_lt_prod_odd_primeFactors (N : ℤ) :
    (1 / 2 : ℝ) < ∏ p ∈ N.natAbs.primeFactors.filter Odd, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  let S := N.natAbs.primeFactors.filter Odd
  let M : ℕ := max 2 (S.sup id)
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) (S : Set ℕ) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    dsimp only at heq
    have h1 : 1 ≤ p₁ := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₁).1).one_le
    have h2 : 1 ≤ p₂ := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₂).1).one_le
    omega
  have hsub : S.image (fun p : ℕ ↦ p - 1) ⊆ Finset.Icc 2 M := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨p, hpS, rfl⟩
    obtain ⟨hp_pf, k, hk⟩ := Finset.mem_filter.mp hpS
    have hp2 := (Nat.prime_of_mem_primeFactors hp_pf).two_le
    have hpM : p ≤ M := (Finset.le_sup (f := id) hpS).trans (le_max_right 2 _)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hrew : (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
      ∏ m ∈ S.image (fun p : ℕ ↦ p - 1), (1 - 1 / (m : ℝ) ^ 2) := by
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun p hpS ↦ ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1).one_le,
      Nat.cast_one]
  have hle : (∏ m ∈ Finset.Icc 2 M, (1 - 1 / (m : ℝ) ^ 2)) ≤
      ∏ m ∈ S.image (fun p : ℕ ↦ p - 1), (1 - 1 / (m : ℝ) ^ 2) := by
    refine Finset.prod_le_prod_of_subset_of_le_one₀ hsub (fun m hm ↦ ?_)
      (fun _ _ _ ↦ sub_le_self 1 (by positivity))
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by nlinarith : (4 : ℝ) ≤ (m : ℝ) ^ 2)]
  have hgt : (1 / 2 : ℝ) < ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
    have hM_pos : (0 : ℝ) < M := by positivity
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  calc (1 / 2 : ℝ)
      < ((M : ℝ) + 1) / (2 * (M : ℝ)) := hgt
    _ = ∏ m ∈ Finset.Icc 2 M, (1 - 1 / (m : ℝ) ^ 2) := (prod_Icc_one_sub_inv_sq_eq hM2).symm
    _ ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by rwa [hrew]

/-- Explicit lower bound $1 < D(N)$ for every nonzero even integer $N$. -/
theorem one_lt_evenSingularSeriesD {N : ℤ} (hN : Even N) (hN0 : N ≠ 0) :
    1 < evenSingularSeriesD N := by
  rw [evenSingularSeriesD_eq_eulerProduct hN hN0]
  have hdiv := half_lt_prod_odd_primeFactors N
  have hndiv : (1 : ℝ) ≤
      ∏' p : {p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N}, (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3) := by
    simpa using Multipliable.prod_le_tprod_of_nonneg (s := ∅) (by simp)
      (fun p _ ↦ by
        have hp2 : (2 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.prop.two_le
        exact le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (by linarith) 3)))
      (multipliable_subtype_eulerFactor_not_dvd N)
  nlinarith

private lemma exp_half_lt_seven_fourths : Real.exp (1 / 2 : ℝ) < 7 / 4 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (7 / 4 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Explicit upper bound $D(N) < 4$ for every nonzero even integer $N$. -/
theorem evenSingularSeriesD_lt_four {N : ℤ} (hN : Even N) (hN0 : N ≠ 0) :
    evenSingularSeriesD N < 4 := by
  rw [evenSingularSeriesD_eq_eulerProduct hN hN0]
  have hdiv_nonneg :
      (0 : ℝ) ≤ ∏ p ∈ N.natAbs.primeFactors.filter Odd, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
    le_of_lt ((by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_prod_odd_primeFactors N))
  have hdiv_le1 :
      (∏ p ∈ N.natAbs.primeFactors.filter Odd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun _ _ ↦ sub_le_self 1 (by positivity))
    have hp2 : (2 : ℝ) ≤ p :=
      by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    linarith [div_le_one_of_le₀ (by nlinarith : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2) (by positivity)]
  let g : {p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N} → ℝ :=
    fun p ↦ 1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3
  have hg_nonneg : (0 : ℝ) ≤ ∏' p, g p := tprod_nonneg fun p ↦ by
    have hp2 : (2 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.prop.two_le
    exact add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (by linarith) 3))
  have h2_dvd : ((2 : ℕ) : ℤ) ∣ N := even_iff_two_dvd.mp hN
  have hg_le : (∏' p, g p) ≤ 7 / 4 := by
    refine tprod_le_of_prod_le' (by norm_num) fun s ↦ ?_
    have hexp_le : (∏ p ∈ s, g p) ≤ Real.exp (∑ p ∈ s, 1 / (((p.1 : ℕ) : ℝ) - 1) ^ 3) :=
      Real.prod_one_add_le_exp_sum s fun p ↦ by
        have hp2 : (2 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.prop.two_le
        exact div_nonneg zero_le_one (pow_nonneg (by linarith) 3)
    let M : ℕ := max 2 (s.sup fun p ↦ (p.1 : ℕ))
    have hinj : Set.InjOn (fun p : {p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N} ↦ (p.1 : ℕ) - 1)
        (s : Set {p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N}) := fun p₁ _ p₂ _ heq ↦ by
      dsimp only at heq
      have h1 := p₁.1.prop.one_le; have h2 := p₂.1.prop.one_le
      exact Subtype.ext (Subtype.ext (by omega))
    have hsub : s.image (fun p ↦ (p.1 : ℕ) - 1) ⊆ Finset.Ioc 1 M := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨p, hps, rfl⟩
      obtain ⟨k, hk⟩ := p.1.prop.eq_two_or_odd'.resolve_left (fun h2 ↦ p.2 (h2 ▸ h2_dvd))
      have hp2 := p.1.prop.two_le
      have hpM : (p.1 : ℕ) ≤ M :=
        (Finset.le_sup (f := fun q : {p : Nat.Primes // ¬ ((p : ℕ) : ℤ) ∣ N} ↦ (q.1 : ℕ)) hps).trans
          (le_max_right 2 _)
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hsum_le : (∑ p ∈ s, 1 / (((p.1 : ℕ) : ℝ) - 1) ^ 3) ≤ 1 / 2 := by
      have himg : (∑ p ∈ s, 1 / (((p.1 : ℕ) : ℝ) - 1) ^ 3) =
          ∑ m ∈ s.image (fun p ↦ (p.1 : ℕ) - 1), 1 / (m : ℝ) ^ 3 := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_sub p.1.prop.one_le, Nat.cast_one]
      rw [himg]
      calc (∑ m ∈ s.image (fun p ↦ (p.1 : ℕ) - 1), 1 / (m : ℝ) ^ 3)
          ≤ ∑ m ∈ Finset.Ioc 1 M, 1 / (m : ℝ) ^ 3 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ ∑ m ∈ Finset.Ioc 1 M, (1 / 2 : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioc.mp hm).1
            rw [show (1 / 2 : ℝ) * ((m : ℝ) ^ 2)⁻¹ = 1 / (2 * (m : ℝ) ^ 2) by ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.Ioc 1 M, ((m : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 2 : ℝ) * (((1 : ℕ) : ℝ)⁻¹ - (M : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (sum_Ioc_inv_sq_le_sub one_ne_zero (by omega : 1 ≤ M)) (by norm_num)
        _ ≤ 1 / 2 := by
            push_cast
            have hM_inv : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
            linarith
    exact hexp_le.trans ((Real.exp_le_exp.mpr hsum_le).trans exp_half_lt_seven_fourths.le)
  change 2 * (∏ p ∈ N.natAbs.primeFactors.filter Odd, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (∏' p, g p) < 4
  nlinarith

/-- Uniform positive constants $c_1, c_2 > 0$ bounding the singular series $c_1 < D(N) < c_2$ for
all even natural numbers $N \ge 2$. -/
theorem exists_bounds_evenSingularSeriesD :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ N : ℕ, 2 ≤ N → Even N →
        c₁ < evenSingularSeriesD N ∧ evenSingularSeriesD N < c₂ := by
  refine ⟨1, 4, zero_lt_one, by norm_num, fun N hN2 hEven ↦ ?_⟩
  have hEvenZ : Even (N : ℤ) := by rcases hEven with ⟨k, rfl⟩; exact ⟨k, by push_cast; rfl⟩
  have hNe0 : (N : ℤ) ≠ 0 := by omega
  exact ⟨one_lt_evenSingularSeriesD hEvenZ hNe0, evenSingularSeriesD_lt_four hEvenZ hNe0⟩

/-! ### 4. Truncation asymptotic $D(N, Q) = D(N) + O(Q^{-(1 - \varepsilon)})$ -/

private lemma summable_inv_totient_sq_shift (M : ℕ) :
    Summable (fun k : ℕ ↦ 1 / (((k + M + 1).totient : ℕ) : ℝ) ^ 2) := by
  refine (summable_inv_totient_sq.comp_injective (add_left_injective (M + 1))).congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  rw [ite_eq_right (by omega : k + (M + 1) ≠ 0), show k + (M + 1) = k + M + 1 by omega]

private lemma abs_evenSingularSeriesD_sub_trunc_le_tsum_tail (N : ℤ) (Q : ℝ) :
    |evenSingularSeriesD N - evenSingularSeriesTruncD N Q| ≤
      ∑' k : ℕ, 1 / (((k + ⌊Q⌋₊ + 1).totient : ℕ) : ℝ) ^ 2 := by
  let g : ℕ → ℝ := fun q ↦
    if q = 0 then 0 else if Odd q then singularSeriesTerm N q else -singularSeriesTerm N q
  have hg_eq : ∀ q : ℕ,
      (if Odd q then singularSeriesTerm N q else 0) -
        (if q ≠ 0 ∧ Even q then singularSeriesTerm N q else 0) = g q := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [g]
    rcases Nat.even_or_odd q with hEven | hOdd
    · simp [g, hq0, hEven, Nat.not_odd_iff_even.mpr hEven]
    · simp [g, hq0, hOdd, Nat.not_even_iff_odd.mpr hOdd]
  have hg_abs : ∀ q : ℕ, |g q| = |singularSeriesTerm N q| := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [g]
    · dsimp only [g]; rw [ite_eq_right hq0]; split_ifs <;> simp
  have hg_sum : Summable g :=
    ((summable_odd_singularSeriesTerm N).sub (summable_even_singularSeriesTerm N)).congr hg_eq
  have hD : evenSingularSeriesD N = ∑' q : ℕ, g q := by
    rw [evenSingularSeriesD_def, ← (summable_odd_singularSeriesTerm N).tsum_sub
      (summable_even_singularSeriesTerm N)]
    exact tsum_congr hg_eq
  have hTrunc : evenSingularSeriesTruncD N Q = ∑ q ∈ Finset.range (⌊Q⌋₊ + 1), g q := by
    rw [evenSingularSeriesTruncD_eq_sum]
    have hrange : Finset.range (⌊Q⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊Q⌋₊) := by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), show g 0 = 0 by simp [g], zero_add]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    dsimp only [g]; rw [ite_eq_right (by have := (Finset.mem_Icc.mp hq).1; omega : q ≠ 0)]
  have hsub : evenSingularSeriesD N - evenSingularSeriesTruncD N Q =
      ∑' k : ℕ, g (k + (⌊Q⌋₊ + 1)) := by
    rw [hD, hTrunc, ← hg_sum.sum_add_tsum_nat_add (⌊Q⌋₊ + 1), add_sub_cancel_left]
  have htail_abs_sum : Summable (fun k : ℕ ↦ ‖g (k + (⌊Q⌋₊ + 1))‖) :=
    (( by simpa only [Real.norm_eq_abs, hg_abs] using summable_abs_singularSeriesTerm N :
      Summable (fun q : ℕ ↦ ‖g q‖)).comp_injective (add_left_injective (⌊Q⌋₊ + 1)))
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, g (k + (⌊Q⌋₊ + 1))‖
      ≤ ∑' k : ℕ, ‖g (k + (⌊Q⌋₊ + 1))‖ := norm_tsum_le_tsum_norm htail_abs_sum
    _ ≤ ∑' k : ℕ, 1 / (((k + ⌊Q⌋₊ + 1).totient : ℕ) : ℝ) ^ 2 := by
        refine htail_abs_sum.tsum_le_tsum (fun k ↦ ?_) (summable_inv_totient_sq_shift ⌊Q⌋₊)
        rw [Real.norm_eq_abs, hg_abs, show k + (⌊Q⌋₊ + 1) = k + ⌊Q⌋₊ + 1 by omega]
        exact abs_singularSeriesTerm_le (by omega)

private lemma abs_evenSingularSeriesG_sub_sum_le_tsum_tail (N : ℤ) (Q : ℝ) :
    |evenSingularSeriesG N - ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, singularSeriesTerm N q| ≤
      ∑' k : ℕ, 1 / (((k + ⌊Q⌋₊ + 1).totient : ℕ) : ℝ) ^ 2 := by
  have hsum : Summable (singularSeriesTerm N) := summable_singularSeriesTerm N
  have htrunc : (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, singularSeriesTerm N q) =
      ∑ q ∈ Finset.range (⌊Q⌋₊ + 1), singularSeriesTerm N q := by
    have hrange : Finset.range (⌊Q⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊Q⌋₊) := by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), singularSeriesTerm_zero, zero_add]
  have hsub : evenSingularSeriesG N - ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, singularSeriesTerm N q =
      ∑' k : ℕ, singularSeriesTerm N (k + (⌊Q⌋₊ + 1)) := by
    rw [evenSingularSeriesG_def, htrunc, ← hsum.sum_add_tsum_nat_add (⌊Q⌋₊ + 1),
      add_sub_cancel_left]
  have htail_abs_sum : Summable (fun k : ℕ ↦ ‖singularSeriesTerm N (k + (⌊Q⌋₊ + 1))‖) :=
    (by simpa only [Real.norm_eq_abs] using summable_abs_singularSeriesTerm N :
      Summable (fun q : ℕ ↦ ‖singularSeriesTerm N q‖)).comp_injective
        (add_left_injective (⌊Q⌋₊ + 1))
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, singularSeriesTerm N (k + (⌊Q⌋₊ + 1))‖
      ≤ ∑' k : ℕ, ‖singularSeriesTerm N (k + (⌊Q⌋₊ + 1))‖ :=
        norm_tsum_le_tsum_norm htail_abs_sum
    _ ≤ ∑' k : ℕ, 1 / (((k + ⌊Q⌋₊ + 1).totient : ℕ) : ℝ) ^ 2 := by
        refine htail_abs_sum.tsum_le_tsum (fun k ↦ ?_) (summable_inv_totient_sq_shift ⌊Q⌋₊)
        rw [Real.norm_eq_abs, show k + (⌊Q⌋₊ + 1) = k + ⌊Q⌋₊ + 1 by omega]
        exact abs_singularSeriesTerm_le (by omega)

private lemma exists_tsum_inv_totient_sq_tail_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : ℝ}, 0 < Q →
      (∑' k : ℕ, 1 / (((k + ⌊Q⌋₊ + 1).totient : ℕ) : ℝ) ^ 2) ≤ C / Q ^ (1 - ε) := by
  obtain ⟨C₁, hC₁, htot_bound⟩ := exists_inv_totient_sq_le_div_rpow hε0
  let T₀ : ℝ := ∑' k : ℕ, 1 / (((k + 1).totient : ℕ) : ℝ) ^ 2
  have hT₀_nonneg : 0 ≤ T₀ := tsum_nonneg fun _ ↦ by positivity
  let C₂ : ℝ := C₁ * (2 : ℝ) ^ (1 - ε) / (1 - ε)
  refine ⟨max (T₀ + 1) C₂, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun {Q} hQ ↦ ?_⟩
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hQ_rpow_pos : 0 < Q ^ (1 - ε) := Real.rpow_pos_of_pos hQ _
  rcases lt_or_ge Q 1 with hQ1 | hQ1
  · have hfl0 : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr hQ1
    have htail0 : (∑' k : ℕ, 1 / (((k + ⌊Q⌋₊ + 1).totient : ℕ) : ℝ) ^ 2) ≤ T₀ := by
      simp [hfl0, T₀]
    have h1_lt_inv : 1 ≤ 1 / Q ^ (1 - ε) :=
      (one_le_div hQ_rpow_pos).mpr (Real.rpow_lt_one hQ.le hQ1 h1ε_pos).le
    calc (∑' k : ℕ, 1 / (((k + ⌊Q⌋₊ + 1).totient : ℕ) : ℝ) ^ 2)
        ≤ (T₀ + 1) * (1 / Q ^ (1 - ε)) :=
          (by linarith : _ ≤ T₀ + 1).trans (le_mul_of_one_le_right (by linarith) h1_lt_inv)
      _ = (T₀ + 1) / Q ^ (1 - ε) := by ring
      _ ≤ max (T₀ + 1) C₂ / Q ^ (1 - ε) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hQ_rpow_pos.le
  · let M : ℕ := ⌊Q⌋₊
    have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hQ1)
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have ha_lt : -(2 - ε) < -1 := by linarith
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-(2 - ε))) (Set.Ici (M : ℝ)) :=
      fun x hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hM_pos hx) hxy (by linarith)
    have hint : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (-(2 - ε))) (Set.Ioi (M : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt ha_lt hM_pos
    have hnn : ∀ t ∈ Set.Ioi (M : ℝ), 0 ≤ t ^ (-(2 - ε)) :=
      fun _ ht ↦ Real.rpow_nonneg (hM_pos.trans ht).le _
    have htsum_rpow_sum : Summable (fun k : ℕ ↦ ((k + M + 1 : ℕ) : ℝ) ^ (-(2 - ε))) :=
      ((Real.summable_nat_rpow.mpr ha_lt).comp_injective (add_left_injective (M + 1))).congr
        fun k ↦ by dsimp only [Function.comp_def]; rw [show k + (M + 1) = k + M + 1 by omega]
    have hdom : (∑' k : ℕ, 1 / (((k + M + 1).totient : ℕ) : ℝ) ^ 2) ≤
        C₁ * ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-(2 - ε)) := by
      rw [← htsum_rpow_sum.tsum_mul_left]
      refine (summable_inv_totient_sq_shift M).tsum_le_tsum (fun k ↦ ?_)
        (htsum_rpow_sum.mul_left C₁)
      have hk_pos : (0 : ℝ) < (k + M + 1 : ℕ) := by positivity
      rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv]
      exact htot_bound (k + M + 1) (by omega)
    have hint_bound : (∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-(2 - ε))) ≤
        (M : ℝ) ^ (-(1 - ε)) / (1 - ε) := by
      calc (∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-(2 - ε)))
          ≤ ∫ x in Set.Ioi (M : ℝ), x ^ (-(2 - ε)) := hanti.tsum_comp_add_le_integral M hint hnn
        _ = -(M : ℝ) ^ (-(2 - ε) + 1) / (-(2 - ε) + 1) := integral_Ioi_rpow_of_lt ha_lt hM_pos
        _ = (M : ℝ) ^ (-(1 - ε)) / (1 - ε) := by
            rw [show -(2 - ε) + 1 = -(1 - ε) by ring, neg_div_neg_eq]
    have hQ_half_le_M : Q / 2 ≤ (M : ℝ) := by
      linarith [Nat.lt_floor_add_one Q, (show (1 : ℝ) ≤ M by exact_mod_cast hM1)]
    have hM_rpow_le : (M : ℝ) ^ (-(1 - ε)) ≤ (2 : ℝ) ^ (1 - ε) / Q ^ (1 - ε) := by
      calc (M : ℝ) ^ (-(1 - ε))
          ≤ (Q / 2) ^ (-(1 - ε)) :=
            Real.rpow_le_rpow_of_nonpos (half_pos hQ) hQ_half_le_M (by linarith)
        _ = (2 : ℝ) ^ (1 - ε) / Q ^ (1 - ε) := by
            rw [Real.rpow_neg (by positivity) (1 - ε), Real.div_rpow hQ.le zero_le_two, inv_div]
    calc (∑' k : ℕ, 1 / (((k + ⌊Q⌋₊ + 1).totient : ℕ) : ℝ) ^ 2)
        ≤ C₁ * ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-(2 - ε)) := hdom
      _ ≤ C₁ * ((M : ℝ) ^ (-(1 - ε)) / (1 - ε)) := mul_le_mul_of_nonneg_left hint_bound hC₁.le
      _ ≤ C₁ * (((2 : ℝ) ^ (1 - ε) / Q ^ (1 - ε)) / (1 - ε)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM_rpow_le h1ε_pos.le) hC₁.le
      _ = C₂ / Q ^ (1 - ε) := by dsimp [C₂]; ring
      _ ≤ max (T₀ + 1) C₂ / Q ^ (1 - ε) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hQ_rpow_pos.le

/-- Uniform truncation bound for the singular series $G(N)$: for every $0 < \varepsilon < 1$,
there exists $C > 0$ such that
$|G(N) - \sum_{1 \le q \le Q} \mu(q) C_q(-N)/\varphi(q)^3| \le C / Q^{1 - \varepsilon}$
for all $N \in \mathbb{Z}$ and all $Q > 0$. -/
theorem exists_abs_evenSingularSeriesG_sub_trunc_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℤ) {Q : ℝ}, 0 < Q →
      |evenSingularSeriesG N - ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, singularSeriesTerm N q| ≤
        C / Q ^ (1 - ε) := by
  obtain ⟨C, hC, htail⟩ := exists_tsum_inv_totient_sq_tail_le hε0 hε1
  exact ⟨C, hC, fun N {Q} hQ ↦
    (abs_evenSingularSeriesG_sub_sum_le_tsum_tail N Q).trans (htail hQ)⟩

/-- Uniform truncation bound for the singular series $D(N, Q)$: for every $0 < \varepsilon < 1$,
there exists $C > 0$ such that $|D(N) - D(N, Q)| \le C / Q^{1 - \varepsilon}$ for all
$N \in \mathbb{Z}$ and all $Q > 0$. -/
theorem exists_abs_evenSingularSeriesD_sub_trunc_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℤ) {Q : ℝ}, 0 < Q →
      |evenSingularSeriesD N - evenSingularSeriesTruncD N Q| ≤ C / Q ^ (1 - ε) := by
  obtain ⟨C, hC, htail⟩ := exists_tsum_inv_totient_sq_tail_le hε0 hε1
  exact ⟨C, hC, fun N {Q} hQ ↦
    (abs_evenSingularSeriesD_sub_trunc_le_tsum_tail N Q).trans (htail hQ)⟩

/-! ### 5. Ramanujan parity evaluation at $2a$ and major-arc sum identity for $D(N, Q)$ -/

/-- Integer Hölder parity identity for `ZMod.intRamanujanSum` at $2a$: for $q \ge 1$ and
$\gcd(a, q) = 1$, $\mu(q)^2 C_q(2a)$ equals $\mu(q)$ when $q$ is odd and $-\mu(q)$ when $q$ is
even. -/
theorem moebius_sq_mul_intRamanujanSum_two_mul_int {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    (ArithmeticFunction.moebius q) ^ 2 * ZMod.intRamanujanSum q (2 * (a : ℤ)) =
      if Odd q then ArithmeticFunction.moebius q else -ArithmeticFunction.moebius q := by
  by_cases hsq : Squarefree q
  · rw [ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq, one_mul]
    rcases Nat.even_or_odd q with hEven | hOdd
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr hEven)]
      obtain ⟨q', rfl⟩ := even_iff_two_dvd.mp hEven
      have hq'_pos : 0 < q' := by omega
      have h2_ndvd : ¬(2 ∣ q') := fun ⟨r, hr⟩ ↦ by
        subst hr
        have := Nat.isUnit_iff.mp (hsq 2 ⟨r, by ring⟩)
        omega
      have hcop2 : Nat.Coprime 2 q' := Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd
      have hgcd : Int.gcd (2 * (a : ℤ)) ((2 * q' : ℕ) : ℤ) = 2 := by
        rw [show (2 : ℤ) * (a : ℤ) = ((2 * a : ℕ) : ℤ) by push_cast; rfl,
          Int.gcd_natCast_natCast, Nat.gcd_mul_left, hcop.coprime_mul_left_right.gcd_eq_one,
          mul_one]
      have : NeZero (2 * q') := ⟨by omega⟩
      rw [ZMod.intRamanujanSum_eq_holder, hgcd, Nat.mul_div_right q' zero_lt_two,
        Nat.totient_mul hcop2, Nat.totient_two, one_mul,
        Nat.div_self (Nat.totient_pos.mpr hq'_pos),
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop2,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      ring
    · rw [ite_eq_left hOdd]
      have hcop2 : Nat.Coprime 2 q :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
      have hgcd : Int.gcd (2 * (a : ℤ)) q = 1 := by
        rw [show (2 : ℤ) * (a : ℤ) = ((2 * a : ℕ) : ℤ) by push_cast; rfl,
          Int.gcd_natCast_natCast]
        exact (hcop2.mul_left hcop).gcd_eq_one
      exact ZMod.intRamanujanSum_of_coprime hgcd
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    split_ifs <;> simp

/-- Real quotient parity identity for $q \ge 1$ and $\gcd(a, q) = 1$:
$$\frac{\mu(q)^2 C_q(2a)}{\varphi(q)^3} =
  \frac{\pm \mu(q)}{\varphi(q)^3}$$
with $+1$ for odd $q$ and $-1$ for even $q$. -/
theorem moebius_sq_mul_intRamanujanSum_two_mul {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    ((ArithmeticFunction.moebius q : ℝ) ^ 2 * (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℝ)) /
        ((q.totient : ℝ) ^ 3) =
      (if Odd q then (ArithmeticFunction.moebius q : ℝ)
        else -(ArithmeticFunction.moebius q : ℝ)) / ((q.totient : ℝ) ^ 3) := by
  have hint := congrArg (Int.cast (R := ℝ)) (moebius_sq_mul_intRamanujanSum_two_mul_int hq hcop)
  push_cast at hint
  rw [hint]

/-- Exact major-arc reduced-fraction sum identity: summing
$(\mu(q)^2 C_q(2a) / \varphi(q)^3)\,e(-Na/q)$ over $1 \le q \le Q$ and $0 \le a < q$ with
$\gcd(a, q) = 1$ yields the truncated singular series $D(N, Q)$. -/
theorem sum_moebius_sq_intRamanujanSum_two_mul_stdExp_eq_truncD (N : ℤ) (Q : ℝ) :
    (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
      ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        (((ArithmeticFunction.moebius q : ℂ) ^ 2 *
            (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ)) /
          ((q.totient : ℂ) ^ 3)) *
          stdExp (-(N : ℝ) * a / q)) =
      (evenSingularSeriesTruncD N Q : ℂ) := by
  rw [evenSingularSeriesTruncD_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  let c : ℂ :=
    (if Odd q then (ArithmeticFunction.moebius q : ℂ)
      else -(ArithmeticFunction.moebius q : ℂ)) / ((q.totient : ℂ) ^ 3)
  have dinner :
      (∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        (((ArithmeticFunction.moebius q : ℂ) ^ 2 *
            (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ)) /
          ((q.totient : ℂ) ^ 3)) *
          stdExp (-(N : ℝ) * a / q)) =
      c * ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), stdExp (((-N : ℤ) : ℝ) * a / q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hcop : a.Coprime q := (Finset.mem_filter.mp ha).2
    have hnum := congrArg (Int.cast (R := ℂ)) (moebius_sq_mul_intRamanujanSum_two_mul_int hq1 hcop)
    push_cast at hnum
    have hcoeff : (((ArithmeticFunction.moebius q : ℂ) ^ 2 *
        (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ)) / ((q.totient : ℂ) ^ 3)) = c := by
      dsimp only [c]; rw [hnum]
    rw [hcoeff, Int.cast_neg]
  rw [dinner, coprimeStdExpSum_range_eq_intRamanujanSum hq1 (-N)]
  dsimp only [c]
  rw [singularSeriesTerm_of_pos hq1]
  by_cases hOdd : Odd q
  · rw [ite_eq_left hOdd, ite_eq_left hOdd]; push_cast; ring
  · rw [ite_eq_right hOdd, ite_eq_right hOdd]; push_cast; ring

end Papers.arxiv_1404_3296
