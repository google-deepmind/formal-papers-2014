module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin Li, "Large Even Number Represent The Sum Of Odd Primes", arXiv:1404.3296 (v1),
https://arxiv.org/abs/1404.3296. Original paper copyright (c) 2014 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1404_3296.Defs

import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
import PaperLib.NumberTheory.Analytic.PrimeExpSum
import PaperLib.NumberTheory.Farey.Neighbors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Minor-Arc Exponential-Sum Estimates and Integral Bound for Even Ternary Primes

This module formalizes Section 3.5 of Jin Li (`arXiv:1404.3296v1`), establishing Vinogradov's
rational-approximation bound for the doubled odd-prime exponential sum $\tilde{F}(\alpha, A)$,
Dirichlet rational approximation via Farey neighbors on the shifted minor arcs $m$, the short-window
Chebyshev bound $\theta(N, A) \ll A$, the $L^2$ Parseval identity for $F(\alpha, A)$, and the
resulting minor-arc ternary integral estimate.

## Main declarations

- `norm_doubledPrimeExpSum_le_of_rat_approx`: parameter-free Vinogradov bound for
  `doubledPrimeExpSum A α` under a reduced rational approximation
  $|\alpha - a/q| \le q^{-2}$ with $1 \le q \le A$ and $A \ge 2$.
- `exists_vinogradov_doubledPrimeExpSum_bound`: specialization of Vinogradov's bound to
  the window scale $A = N e^{-\varepsilon\sqrt{\log N}}$ and $H = e^{\frac{1}{2}\sqrt{\log N}}$.
- `half_mem_shiftedMinorArcs_one`,
  `exists_rat_approx_of_mem_shiftedMinorArcs`: non-vacuity witness and Farey-neighbor
  Dirichlet rational approximation on `shiftedMinorArcs Q τ` producing reduced $a/q \in
  [-1/\tau, 1 - 1/\tau]$ with $Q < q \le \tau$ and strict bound $|\alpha - a/q| < 1/(q\tau)$.
- `exists_windowChebyshevTheta_le`: short-interval Chebyshev estimate
  $\theta(N, A) \le C A$ on $A = N e^{-\varepsilon\sqrt{\log N}}$ via the explicit Brun--Titchmarsh
  large-sieve bound.
- `integral_shiftedUnitInterval_norm_windowPrimeExpSum_sq`,
  `integral_shiftedUnitInterval_norm_windowPrimeExpSum_sq_le`: exact $L^2$ Parseval
  identity $\int_{-1/\tau}^{1 - 1/\tau} |F(\alpha, A)|^2\,d\alpha = \sum_{N/2 - A < p \le N/2 + A}
  (\log p)^2$ and logarithmic mean-square upper bound.
- `exists_minorArc_pointwise_doubledPrimeExpSum_bound`,
  `exists_minorArc_integral_bound`: uniform minor-arc saving on $\tilde{F}(\alpha, A)$
  and the minor-arc integral bound
  $\bigl|\int_m F(\alpha, A)^2 \tilde{F}(\alpha, A) e(-N\alpha)\,d\alpha\bigr| \le
  C A^2 / (\log N)^{\lambda/2 - 5}$.

## Source correspondence

- `arXiv:1404.3296v1`, Section 3.5 (Vinogradov bound for $\tilde{F}(\alpha, A)$):
  `norm_doubledPrimeExpSum_le_of_rat_approx`,
  `exists_vinogradov_doubledPrimeExpSum_bound`.
- `arXiv:1404.3296v1`, Section 3.5 (Dirichlet rational approximation on $m$):
  `half_mem_shiftedMinorArcs_one`,
  `exists_rat_approx_of_mem_shiftedMinorArcs`.
- `arXiv:1404.3296v1`, Section 3.5 (Minor-arc integral bound):
  `exists_windowChebyshevTheta_le`,
  `integral_shiftedUnitInterval_norm_windowPrimeExpSum_sq`,
  `integral_shiftedUnitInterval_norm_windowPrimeExpSum_sq_le`,
  `exists_minorArc_pointwise_doubledPrimeExpSum_bound`,
  `exists_minorArc_integral_bound`.
-/

public section

namespace Papers.arxiv_1404_3296

open CircleMethod

/-! ### 1. Vinogradov's bound for the doubled odd-prime exponential sum -/

private lemma doubledPrimeFinset_eq_empty_of_lt_three {A : ℝ} (hA : A < 3) :
    doubledPrimeFinset A = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_doubledPrimeFinset_iff] at hp
  have h2p : 2 < p := by exact_mod_cast hp.2.1
  have h3p : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  linarith [hp.2.2]

private lemma doubledPrimeExpSum_eq_zero_of_lt_three {A : ℝ} (hA : A < 3) (α : ℝ) :
    doubledPrimeExpSum A α = 0 := by
  rw [doubledPrimeExpSum_def, doubledPrimeFinset_eq_empty_of_lt_three hA, Finset.sum_empty]

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp two_pos).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hmul := mul_lt_mul_of_pos_right h1 (mul_pos two_pos hpos)
    have hcan : (Real.exp (1 / 2 : ℝ))⁻¹ * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
      field_simp [hpos.ne']
    linarith
  calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
    _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
    _ < 2 * 2 := mul_lt_mul'' h2 h2 hpos.le hpos.le
    _ = 4 := by norm_num

private lemma norm_doubledPrimeExpSum_sub_primeExpSum_le {A α : ℝ} {q : ℕ}
    (hA : 2 ≤ A) (hq1 : 1 ≤ q) (hqA : (q : ℝ) ≤ A) :
    ‖doubledPrimeExpSum A α - primeExpSum A (2 * α)‖ ≤
      (1 + Real.log A) ^ 4 * (A * (q : ℝ) ^ (-(1 / 2 : ℝ))) +
        2 * (1 + Real.log A) ^ 4 * A ^ (4 / 5 : ℝ) := by
  have hA1 : 1 ≤ A := by linarith
  have hA_pos : 0 < A := by linarith
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hL1 : 1 ≤ 1 + Real.log A := by linarith
  have hfilt_prime : (Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime = insert 2 (doubledPrimeFinset A) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, mem_doubledPrimeFinset_iff]
    constructor
    · rintro ⟨⟨_, hpA⟩, hp⟩
      rcases eq_or_ne p 2 with rfl | hne2
      · exact Or.inl rfl
      · have hp3 : 2 < p := lt_of_le_of_ne hp.two_le hne2.symm
        exact Or.inr ⟨hp, by exact_mod_cast hp3,
          (Nat.cast_le.mpr hpA).trans (Nat.floor_le hA_pos.le)⟩
    · rintro (rfl | ⟨hp, _, hpA⟩)
      · exact ⟨⟨by omega, Nat.le_floor hA⟩, Nat.prime_two⟩
      · exact ⟨⟨hp.one_le, Nat.le_floor hpA⟩, hp⟩
  have h2_notMem : (2 : ℕ) ∉ doubledPrimeFinset A := by rw [mem_doubledPrimeFinset_iff]; norm_num
  have hdiff_eq : primeExpSum A (2 * α) - doubledPrimeExpSum A α =
      (Real.log (2 : ℕ) : ℂ) * stdExp (((2 : ℕ) : ℝ) * (2 * α)) +
        ∑ n ∈ (Finset.Icc 1 ⌊A⌋₊).filter (fun n ↦ ¬ n.Prime),
          (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * (2 * α)) := by
    rw [primeExpSum_def, doubledPrimeExpSum_def,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊A⌋₊) Nat.Prime,
      hfilt_prime, Finset.sum_insert h2_notMem,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    have hsum_eq :
        (∑ p ∈ doubledPrimeFinset A,
            (ArithmeticFunction.vonMangoldt p : ℂ) * stdExp ((p : ℝ) * (2 * α))) =
          ∑ p ∈ doubledPrimeFinset A, (Real.log p : ℂ) * stdExp (α * (2 * (p : ℝ))) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_doubledPrimeFinset_iff.mp hp).1]
      congr 1; ring_nf
    rw [hsum_eq]; ring
  rw [norm_sub_rev, hdiff_eq]
  have hterm_two : ‖(Real.log (2 : ℕ) : ℂ) * stdExp (((2 : ℕ) : ℝ) * (2 * α))‖ ≤
      (1 + Real.log A) ^ 4 * (A * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hnorm2 : ‖(Real.log (2 : ℕ) : ℂ) * stdExp (((2 : ℕ) : ℝ) * (2 * α))‖ = Real.log 2 := by
      rw [Nat.cast_ofNat, norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.log_pos one_lt_two)]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have h1_le_Aq : 1 ≤ A * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (1 : ℝ)
          = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ A ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq_pos.le hqA (by norm_num))
              (by positivity)
        _ ≤ A * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [hnorm2]
    calc Real.log 2 ≤ 1 * 1 := by linarith [log_two_lt_one]
      _ ≤ (1 + Real.log A) ^ 4 * (A * (q : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul (one_le_pow₀ hL1) h1_le_Aq zero_le_one (by positivity)
  have hterm_pow :
      ‖∑ n ∈ (Finset.Icc 1 ⌊A⌋₊).filter (fun n ↦ ¬ n.Prime),
          (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * (2 * α))‖ ≤
        2 * (1 + Real.log A) ^ 4 * A ^ (4 / 5 : ℝ) := by
    have hIcc_eq : Finset.Icc 1 ⌊A⌋₊ = Finset.Ioc 0 ⌊A⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hsqrt_le : Real.sqrt A ≤ A ^ (4 / 5 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
    have hlog_le : Real.log A ≤ (1 + Real.log A) ^ 4 := by
      linarith [le_self_pow₀ hL1 (by norm_num : 4 ≠ 0)]
    calc ‖∑ n ∈ (Finset.Icc 1 ⌊A⌋₊).filter (fun n ↦ ¬ n.Prime),
            (ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * (2 * α))‖
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊A⌋₊).filter (fun n ↦ ¬ n.Prime),
            ‖(ArithmeticFunction.vonMangoldt n : ℂ) * stdExp ((n : ℝ) * (2 * α))‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ (Finset.Ioc 0 ⌊A⌋₊).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by
          rw [hIcc_eq]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ = Chebyshev.psi A - Chebyshev.theta A :=
          (Chebyshev.psi_sub_theta_eq_sum_not_prime A).symm
      _ ≤ 2 * Real.sqrt A * Real.log A := Chebyshev.psi_sub_theta_le hA1
      _ ≤ 2 * A ^ (4 / 5 : ℝ) * (1 + Real.log A) ^ 4 := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hsqrt_le hlog_le hlogA_nn (by positivity)) zero_le_two
      _ = 2 * (1 + Real.log A) ^ 4 * A ^ (4 / 5 : ℝ) := by ring
  exact (norm_add_le _ _).trans (add_le_add hterm_two hterm_pow)

private lemma exists_doubled_rat_approx {α : ℝ} {q : ℕ} {a : ℤ}
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∃ (q₁ : ℕ) (a₁ : ℤ),
      1 ≤ q₁ ∧ (q : ℝ) / 4 ≤ q₁ ∧ q₁ ≤ 2 * q ∧ IsCoprime a₁ (q₁ : ℤ) ∧
        |2 * α - (a₁ : ℝ) / q₁| ≤ 1 / (q₁ : ℝ) ^ 2 := by
  have h2q_pos : 0 < 2 * q := by omega
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le (2 * α) h2q_pos
  set q₁ : ℕ := r.den
  set a₁ : ℤ := r.num
  have hq₁_pos : 1 ≤ q₁ := r.pos
  have hq_R : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hq₁_R : (0 : ℝ) < q₁ := Nat.cast_pos.mpr hq₁_pos
  have hcop₁ : IsCoprime a₁ (q₁ : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q₁ ▸ r.reduced)
  have hr_cast : (r : ℝ) = (a₁ : ℝ) / q₁ := by exact_mod_cast (Rat.num_div_den r).symm
  rw [hr_cast] at hr_approx
  have hq₁_sq : |2 * α - (a₁ : ℝ) / q₁| ≤ 1 / (q₁ : ℝ) ^ 2 := by
    refine hr_approx.trans (one_div_le_one_div_of_le (sq_pos_of_pos hq₁_R) ?_)
    have hle : (q₁ : ℝ) ≤ (2 * q : ℕ) + 1 := by
      linarith [show (q₁ : ℝ) ≤ (2 * q : ℕ) from Nat.cast_le.mpr hr_den]
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle hq₁_R.le
  refine ⟨q₁, a₁, hq₁_pos, ?_, hr_den, hcop₁, hq₁_sq⟩
  by_cases heq : (a₁ : ℝ) / q₁ = (2 * (a : ℝ)) / q
  · have hmulR : (a₁ : ℝ) * q = 2 * (a : ℝ) * q₁ := by
      have h := heq; field_simp [hq₁_R.ne', hq_R.ne'] at h; linarith
    have hmulZ : a₁ * (q : ℤ) = 2 * a * (q₁ : ℤ) := by exact_mod_cast hmulR
    have hdvdZ : (q : ℤ) ∣ 2 * (q₁ : ℤ) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
    have hdvdN : q ∣ 2 * q₁ := Int.ofNat_dvd.mp (by simpa using hdvdZ)
    have hleR : (q : ℝ) ≤ 2 * (q₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdvdN
    linarith
  · set D : ℤ := 2 * a * (q₁ : ℤ) - a₁ * (q : ℤ)
    have hD_ne : D ≠ 0 := fun hD0 ↦ heq <| by
      have hZ : 2 * a * (q₁ : ℤ) = a₁ * (q : ℤ) := by dsimp [D] at hD0; linarith
      have hR : 2 * (a : ℝ) * q₁ = (a₁ : ℝ) * q := by exact_mod_cast hZ
      field_simp [hq₁_R.ne', hq_R.ne']; linarith
    have hspac : 1 / ((q : ℝ) * q₁) ≤ |(2 * (a : ℝ)) / q - (a₁ : ℝ) / q₁| := by
      have hfrac : (2 * (a : ℝ)) / q - (a₁ : ℝ) / q₁ = (D : ℝ) / ((q : ℝ) * q₁) := by
        dsimp [D]; field_simp [hq_R.ne', hq₁_R.ne']; push_cast; ring
      rw [hfrac, abs_div, abs_of_pos (mul_pos hq_R hq₁_R)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hD_ne) (by positivity)
    have h2α_a : |2 * α - (2 * (a : ℝ)) / q| ≤ 2 / (q : ℝ) ^ 2 := by
      calc |2 * α - (2 * (a : ℝ)) / q|
          = 2 * |α - (a : ℝ) / q| := by
            rw [show 2 * α - (2 * (a : ℝ)) / q = 2 * (α - (a : ℝ) / q) by ring,
              abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * (1 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hα zero_le_two
        _ = 2 / (q : ℝ) ^ 2 := by ring
    have h2α_a₁ : |2 * α - (a₁ : ℝ) / q₁| ≤ 1 / (2 * (q : ℝ) * q₁) :=
      hr_approx.trans (one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith))
    have htri : |(2 * (a : ℝ)) / q - (a₁ : ℝ) / q₁| ≤
        2 / (q : ℝ) ^ 2 + 1 / (2 * (q : ℝ) * q₁) := by
      calc |(2 * (a : ℝ)) / q - (a₁ : ℝ) / q₁|
          = |((2 * (a : ℝ)) / q - 2 * α) + (2 * α - (a₁ : ℝ) / q₁)| := by ring_nf
        _ ≤ |(2 * (a : ℝ)) / q - 2 * α| + |2 * α - (a₁ : ℝ) / q₁| := abs_add_le _ _
        _ = |2 * α - (2 * (a : ℝ)) / q| + |2 * α - (a₁ : ℝ) / q₁| := by rw [abs_sub_comm]
        _ ≤ 2 / (q : ℝ) ^ 2 + 1 / (2 * (q : ℝ) * q₁) := add_le_add h2α_a h2α_a₁
    have hhalf : 1 / (2 * (q : ℝ) * q₁) ≤ 2 / (q : ℝ) ^ 2 := by
      have hdiff : 1 / ((q : ℝ) * q₁) - 1 / (2 * (q : ℝ) * q₁) = 1 / (2 * (q : ℝ) * q₁) := by
        field_simp [hq_R.ne', hq₁_R.ne']; ring
      linarith
    have hmul := (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hq_R)).mp hhalf
    have hq_le : (q : ℝ) * (q : ℝ) ≤ (4 * (q₁ : ℝ)) * (q : ℝ) := by linarith
    linarith [le_of_mul_le_mul_right hq_le hq_R]

/-- **Vinogradov's Bound for the Doubled Odd-Prime Exponential Sum** (parameter-free form):
for $A \ge 2$, any $1 \le q \le A$ and coprime $a \in \mathbb{Z}$, and any $\alpha \in \mathbb{R}$
satisfying $|\alpha - a/q| \le q^{-2}$, the doubled odd-prime exponential sum satisfies
$\bigl|\tilde{F}(\alpha, A)\bigr| \le
300\,(1 + \log A)^4\,(A q^{-1/2} + A^{4/5} + A^{1/2} q^{1/2})$. -/
theorem norm_doubledPrimeExpSum_le_of_rat_approx {A α : ℝ} {q : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hq1 : 1 ≤ q) (hqA : (q : ℝ) ≤ A) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖doubledPrimeExpSum A α‖ ≤
      300 * (1 + Real.log A) ^ 4 *
        (A * (q : ℝ) ^ (-(1 / 2 : ℝ)) + A ^ (4 / 5 : ℝ) +
          A ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
  have hA_pos : 0 < A := by linarith
  have hL_nn : 0 ≤ (1 + Real.log A) ^ 4 := by positivity
  obtain ⟨q₁, a₁, hq₁_pos, hq_div4, hq₁_2q, hcop₁, hα₁⟩ :=
    exists_doubled_rat_approx hq1 hcop hα
  have hprime := norm_primeExpSum_le_of_rat_approx hA hq₁_pos hcop₁ hα₁
  have hdiff := norm_doubledPrimeExpSum_sub_primeExpSum_le (α := α) hA hq1 hqA
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hq₁_neg_half : (q₁ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hle : (q₁ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((q : ℝ) * (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    rw [Real.mul_rpow hq_pos.le (by positivity),
      show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two] at hle
    norm_num at hle; linarith
  have hq₁_half : (q₁ : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (q : ℝ) ^ (1 / 2 : ℝ) := by
    have hle4 : (q₁ : ℝ) ≤ 4 * (q : ℝ) := by
      linarith [show (q₁ : ℝ) ≤ 2 * (q : ℝ) by exact_mod_cast hq₁_2q]
    have hle : (q₁ : ℝ) ^ (1 / 2 : ℝ) ≤ ((4 : ℝ) * (q : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg q₁) hle4 (by norm_num)
    rw [Real.mul_rpow (by positivity) hq_pos.le,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two] at hle
    norm_num at hle; exact hle
  have hmain_q₁ : A * (q₁ : ℝ) ^ (-(1 / 2 : ℝ)) + A ^ (4 / 5 : ℝ) +
        A ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) ≤
      2 * (A * (q : ℝ) ^ (-(1 / 2 : ℝ)) + A ^ (4 / 5 : ℝ) +
        A ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
    have h1 : A * (q₁ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (A * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
      nlinarith [hq₁_neg_half]
    have h2 : A ^ (1 / 2 : ℝ) * (q₁ : ℝ) ^ (1 / 2 : ℝ) ≤
        2 * (A ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hq₁_half (by positivity : 0 ≤ A ^ (1 / 2 : ℝ))]
    linarith [show 0 ≤ A ^ (4 / 5 : ℝ) by positivity]
  have hprime' : ‖primeExpSum A (2 * α)‖ ≤ 150 * (1 + Real.log A) ^ 4 *
      (A * (q : ℝ) ^ (-(1 / 2 : ℝ)) + A ^ (4 / 5 : ℝ) +
        A ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
    refine hprime.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hmain_q₁ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 75) hL_nn)
    linarith
  have htri : ‖doubledPrimeExpSum A α‖ ≤
      ‖doubledPrimeExpSum A α - primeExpSum A (2 * α)‖ + ‖primeExpSum A (2 * α)‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (doubledPrimeExpSum A α - primeExpSum A (2 * α)) (primeExpSum A (2 * α))
  have hp1 : 0 ≤ (1 + Real.log A) ^ 4 * (A * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by positivity
  have hp2 : 0 ≤ (1 + Real.log A) ^ 4 * A ^ (4 / 5 : ℝ) := by positivity
  have hp3 : 0 ≤ (1 + Real.log A) ^ 4 * (A ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
    positivity
  linarith

/-- **Vinogradov's Bound for $\tilde{F}(\alpha, A)$** on the window parameters
$A = N e^{-\varepsilon\sqrt{\log N}}$ and $H = e^{\frac{1}{2}\sqrt{\log N}}$: for every
$\varepsilon > 0$, there exists $C > 0$ such that for all $N \ge 2$, $1 \le q \le A$ with
$\gcd(a, q) = 1$, and $|\alpha - a/q| \le q^{-2}$,
$\bigl|\tilde{F}(\alpha, A)\bigr| \le C A (\log N)^4 (\sqrt{q/A} + \sqrt{1/q} + 1/H)$. -/
theorem exists_vinogradov_doubledPrimeExpSum_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ {q : ℕ} {a : ℤ} {α : ℝ},
      1 ≤ q → (q : ℝ) ≤ windowWidthA N ε → IsCoprime a (q : ℤ) →
      |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      ‖doubledPrimeExpSum (windowWidthA N ε) α‖ ≤
        C * windowWidthA N ε * (Real.log N) ^ 4 *
          (Real.sqrt ((q : ℝ) / windowWidthA N ε) +
            Real.sqrt (1 / (q : ℝ)) + 1 / vinogradovParamH N) := by
  set K : ℝ := Real.exp ((5 / 4 : ℝ) * (ε / 5 + 1 / 2) ^ 2)
  have hK_ge1 : 1 ≤ K := Real.one_le_exp (by positivity)
  refine ⟨4800 * K, by positivity, fun {N} hN {q} {a} {α} hq1 hqA hcop hα ↦ ?_⟩
  set A : ℝ := windowWidthA N ε
  have hA_pos : 0 < A := windowWidthA_pos (by omega) ε
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hH_pos : 0 < vinogradovParamH N := vinogradovParamH_pos N
  rcases lt_or_ge A 3 with hA_lt3 | hA_ge3
  · rw [doubledPrimeExpSum_eq_zero_of_lt_three hA_lt3, norm_zero]; positivity
  · have hN4 : (4 : ℝ) ≤ N := by
      have h3N : 3 < N := by exact_mod_cast lt_of_le_of_lt hA_ge3 (windowWidthA_lt_natCast hN hε)
      exact_mod_cast (show 4 ≤ N by omega)
    have hlogN_gt1 : 1 < Real.log N := by
      simpa using Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_four.trans_le hN4)
    have hlogA_le : 1 + Real.log A ≤ 2 * Real.log N := by
      linarith [Real.log_le_log hA_pos (windowWidthA_le_natCast N hε.le)]
    have hlogA_pow : (1 + Real.log A) ^ 4 ≤ 16 * (Real.log N) ^ 4 :=
      (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (by linarith)))
        hlogA_le 4).trans_eq (by ring)
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hterm1 : A * (q : ℝ) ^ (-(1 / 2 : ℝ)) = A * Real.sqrt (1 / (q : ℝ)) := by
      congr 1
      rw [Real.sqrt_eq_rpow, one_div (q : ℝ), Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]
    have hterm3 : A ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) = A * Real.sqrt ((q : ℝ) / A) := by
      rw [← Real.sqrt_eq_rpow A, ← Real.sqrt_eq_rpow (q : ℝ), Real.sqrt_div hq_pos.le]
      have hsqrtA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      calc Real.sqrt A * Real.sqrt (q : ℝ)
          = (Real.sqrt A * Real.sqrt A) * (Real.sqrt (q : ℝ) / Real.sqrt A) := by
            field_simp [hsqrtA_ne]
        _ = A * (Real.sqrt (q : ℝ) / Real.sqrt A) := by rw [Real.mul_self_sqrt hA_pos.le]
    have hterm2 : A ^ (4 / 5 : ℝ) ≤ K * (A * (1 / vinogradovParamH N)) := by
      set t : ℝ := Real.sqrt (Real.log N)
      have ht_sq : t ^ 2 = Real.log N := Real.sq_sqrt hlogN_pos.le
      have hlogA_eq : Real.log A = t ^ 2 - ε * t := by
        dsimp [A]
        rw [windowWidthA_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
        linarith [ht_sq]
      have hA_split : A ^ (4 / 5 : ℝ) = A * A ^ (-(1 / 5 : ℝ)) := by
        nth_rw 2 [← Real.rpow_one A]; rw [← Real.rpow_add hA_pos]; norm_num
      have hexp_le : A ^ (-(1 / 5 : ℝ)) ≤ K * (1 / vinogradovParamH N) := by
        rw [Real.rpow_def_of_pos hA_pos, hlogA_eq, vinogradovParamH_def, one_div (Real.exp _),
          ← Real.exp_neg, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq_nn : 0 ≤ (t - (5 / 2 : ℝ) * (ε / 5 + 1 / 2)) ^ 2 := sq_nonneg _
        change (t ^ 2 - ε * t) * (-(1 / 5 : ℝ)) ≤
          (5 / 4 : ℝ) * (ε / 5 + 1 / 2) ^ 2 + -((1 / 2 : ℝ) * t)
        nlinarith
      rw [hA_split]; nlinarith [hexp_le]
    have hmain_le : A * (q : ℝ) ^ (-(1 / 2 : ℝ)) + A ^ (4 / 5 : ℝ) +
          A ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤
        K * A * (Real.sqrt ((q : ℝ) / A) + Real.sqrt (1 / (q : ℝ)) + 1 / vinogradovParamH N) := by
      rw [hterm1, hterm3]
      nlinarith [hK_ge1, hterm2, show 0 ≤ A * Real.sqrt ((q : ℝ) / A) by positivity,
        show 0 ≤ A * Real.sqrt (1 / (q : ℝ)) by positivity]
    refine (norm_doubledPrimeExpSum_le_of_rat_approx (by linarith) hq1 hqA hcop hα).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hlogA_pow (by norm_num)) hmain_le
      (by positivity) (by positivity)).trans_eq (by ring)

/-! ### 2. Dirichlet rational approximation on shifted minor arcs -/

/-- Non-vacuity witness: $1/2$ belongs to `shiftedMinorArcs 1 τ` whenever
$\tau > 2$. -/
theorem half_mem_shiftedMinorArcs_one {τ : ℝ} (hτ : 2 < τ) :
    (1 / 2 : ℝ) ∈ shiftedMinorArcs 1 τ := by
  have h1τ : 1 / τ < 1 / 2 := (one_div_lt_one_div (by linarith) two_pos).mpr hτ
  have h1τ_pos : 0 < 1 / τ := by positivity
  rw [mem_shiftedMinorArcs_iff, mem_shiftedUnitInterval_iff]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [mem_shiftedMajorArcUnion_iff]
  rintro ⟨q, hq, a, ha, _, hmem⟩
  rw [Finset.mem_Icc, Nat.floor_one] at hq
  obtain rfl : q = 1 := le_antisymm hq.2 hq.1
  rw [Finset.mem_range] at ha
  obtain rfl : a = 0 := by omega
  rw [mem_shiftedMajorArc_iff] at hmem
  simp only [Nat.cast_zero, Nat.cast_one, zero_div, sub_zero] at hmem
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  linarith [hmem.2]

/-- **Dirichlet Rational Approximation on Shifted Minor Arcs**: if $1 \le Q$, $2Q < \tau$, and
$\alpha \in [-1/\tau, 1 - 1/\tau] \setminus \mathcal{M}$ lies in
`shiftedMinorArcs Q τ`, there exist integers $q \ge 1$ and $a \in \mathbb{Z}$ such
that $a/q \in [-1/\tau, 1 - 1/\tau]$, $\gcd(a, q) = 1$, $Q < q \le \tau$, and
$|\alpha - a/q| < 1/(q\tau)$. -/
theorem exists_rat_approx_of_mem_shiftedMinorArcs {Q τ α : ℝ}
    (hQ : 1 ≤ Q) (hτ : 2 * Q < τ) (hα : α ∈ shiftedMinorArcs Q τ) :
    ∃ (q : ℕ) (a : ℤ),
      ((a : ℝ) / q) ∈ shiftedUnitInterval τ ∧
        IsCoprime a (q : ℤ) ∧
        Q < (q : ℝ) ∧
        (q : ℝ) ≤ τ ∧
        |α - (a : ℝ) / q| < 1 / ((q : ℝ) * τ) := by
  classical
  have hτ_gt2 : 2 < τ := by linarith
  have hτ_pos : 0 < τ := by linarith
  have h1τ_pos : 0 < 1 / τ := one_div_pos.mpr hτ_pos
  rw [mem_shiftedMinorArcs_iff] at hα
  obtain ⟨hα_unit, hα_not_maj⟩ := hα
  have hα_bounds := mem_shiftedUnitInterval_iff.mp hα_unit
  have hα_gt_inv : 1 / τ < α := by
    by_contra! hle
    apply hα_not_maj
    have h1_mem : 1 ∈ Finset.Icc 1 ⌊Q⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hQ⟩
    refine subset_shiftedMajorArcUnion h1_mem (Finset.mem_range.mpr zero_lt_one)
      (Nat.coprime_one_right 0) ?_
    rw [mem_shiftedMajorArc_iff]
    refine ⟨hα_unit, ?_⟩
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, sub_zero, abs_le]
    exact ⟨hα_bounds.1, hle⟩
  have hα_pos : 0 < α := h1τ_pos.trans hα_gt_inv
  have hα_lt1 : α < 1 := by linarith [hα_bounds.2]
  set M : ℕ := ⌊τ⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr (by linarith)
  have hM_le : (M : ℝ) ≤ τ := Nat.floor_le hτ_pos.le
  have hτ_lt_M1 : τ < (M : ℝ) + 1 := Nat.lt_floor_add_one τ
  set L : Finset ℚ := (Rat.fareyFinset M).filter (fun s : ℚ ↦ (s : ℝ) ≤ α)
  have h0_mem_L : (0 : ℚ) ∈ L :=
    Finset.mem_filter.mpr ⟨Rat.zero_mem_fareyFinset hM1, by simpa using hα_pos.le⟩
  set r : ℚ := L.max' ⟨0, h0_mem_L⟩
  obtain ⟨hr_farey, hr_le_α⟩ := Finset.mem_filter.mp (Finset.max'_mem L ⟨0, h0_mem_L⟩)
  have hr_lt1 : r < 1 :=
    Rat.cast_lt.mp (by simpa using hr_le_α.trans_lt hα_lt1 : (r : ℝ) < ((1 : ℚ) : ℝ))
  have hr_half : r ∈ Rat.fareyHalfOpenFinset M :=
    Rat.mem_fareyHalfOpenFinset.mpr
      ⟨⟨(Rat.mem_fareyFinset.mp hr_farey).1.1, hr_lt1⟩, (Rat.mem_fareyFinset.mp hr_farey).2⟩
  set r' : ℚ := Rat.fareySucc M r
  have hcons : Rat.IsConsecutiveFarey M r r' := Rat.isConsecutiveFarey_fareySucc hr_half
  have hα_lt_r' : α < (r' : ℝ) := by
    by_contra! hr'_le
    exact (not_le_of_gt hcons.lt)
      (Finset.le_max' L r' (Finset.mem_filter.mpr ⟨hcons.right_mem, hr'_le⟩))
  have hden_sum_gt : τ < (r.den : ℝ) + (r'.den : ℝ) := by
    have hcast : (M : ℝ) + 1 ≤ (r.den : ℝ) + (r'.den : ℝ) :=
      by exact_mod_cast (show M + 1 ≤ r.den + r'.den from hcons.lt_add_den)
    exact hτ_lt_M1.trans_le hcast
  have hgap_R : (r' : ℝ) - (r : ℝ) = 1 / ((r.den : ℝ) * (r'.den : ℝ)) := by
    simpa using congrArg (Rat.cast (K := ℝ)) hcons.sub_eq_inv_mul_den
  have hr_den_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  have hr'_den_pos : (0 : ℝ) < r'.den := Nat.cast_pos.mpr r'.pos
  have hcover : (r' : ℝ) - (r : ℝ) <
      1 / ((r.den : ℝ) * τ) + 1 / ((r'.den : ℝ) * τ) := by
    rw [hgap_R]
    have hrhs : 1 / ((r.den : ℝ) * τ) + 1 / ((r'.den : ℝ) * τ) =
        ((r.den : ℝ) + (r'.den : ℝ)) / ((r.den : ℝ) * (r'.den : ℝ) * τ) := by
      field_simp [hr_den_pos.ne', hr'_den_pos.ne', hτ_pos.ne']; ring
    have hlhs : 1 / ((r.den : ℝ) * (r'.den : ℝ)) =
        τ / ((r.den : ℝ) * (r'.den : ℝ) * τ) := by
      field_simp [hr_den_pos.ne', hr'_den_pos.ne', hτ_pos.ne']
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_right hden_sum_gt (by positivity)
  have hexists_s : ∃ s ∈ Rat.fareyFinset M, |α - (s : ℝ)| < 1 / ((s.den : ℝ) * τ) := by
    by_cases hleft : α - (r : ℝ) < 1 / ((r.den : ℝ) * τ)
    · exact ⟨r, hr_farey, by rwa [abs_of_nonneg (sub_nonneg.mpr hr_le_α)]⟩
    · refine ⟨r', hcons.right_mem, ?_⟩
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hα_lt_r')]; linarith
  obtain ⟨s, hs_farey, hs_approx⟩ := hexists_s
  obtain ⟨⟨hs0, hs1⟩, hs_den_M⟩ := Rat.mem_fareyFinset.mp hs_farey
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs0 with rfl | hpos
    · exfalso
      simp only [Rat.cast_zero, sub_zero, Rat.den_zero, Nat.cast_one, one_mul,
        abs_of_pos hα_pos] at hs_approx
      exact (not_lt_of_ge hα_gt_inv.le) hs_approx
    · exact hpos
  have hs_lt1 : s < 1 := by
    rcases eq_or_lt_of_le hs1 with rfl | hlt
    · exfalso
      simp only [Rat.cast_one, Rat.den_one, Nat.cast_one, one_mul] at hs_approx
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hα_lt1)] at hs_approx
      linarith [hα_bounds.2]
    · exact hlt
  set q : ℕ := s.den
  set a : ℤ := s.num
  have hq1 : 1 ≤ q := s.pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hs_cast : (s : ℝ) = (a : ℝ) / q := by exact_mod_cast (Rat.num_div_den s).symm
  rw [hs_cast] at hs_approx
  have hq_le_τ : (q : ℝ) ≤ τ := (Nat.cast_le.mpr hs_den_M).trans hM_le
  have hcop : IsCoprime a (q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q ▸ s.reduced)
  have ha_pos : 1 ≤ a := Rat.num_pos.mpr hs_pos
  have ha_lt_q : a < (q : ℤ) := by
    have hltQ : (a : ℚ) / q < 1 := by rwa [Rat.num_div_den]
    exact_mod_cast (div_lt_one (by exact_mod_cast hq1 : (0 : ℚ) < q)).mp hltQ
  have haq_mem : ((a : ℝ) / q) ∈ shiftedUnitInterval τ := by
    rw [mem_shiftedUnitInterval_iff]
    have hlo : -(1 / τ) ≤ (a : ℝ) / q := by linarith [show (0 : ℝ) ≤ (a : ℝ) / q by positivity]
    have hhi : (a : ℝ) / q ≤ 1 - 1 / τ := by
      have ha_le : (a : ℝ) ≤ (q : ℝ) - 1 := by exact_mod_cast (show a ≤ (q : ℤ) - 1 by omega)
      have h1 : (a : ℝ) / q ≤ 1 - 1 / (q : ℝ) := by
        rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q by field_simp [hq_pos.ne']]
        exact div_le_div_of_nonneg_right ha_le hq_pos.le
      linarith [one_div_le_one_div_of_le hq_pos hq_le_τ]
    exact ⟨hlo, hhi⟩
  have hQ_lt_q : Q < (q : ℝ) := by
    by_contra! hqQ
    apply hα_not_maj
    have hq_mem : q ∈ Finset.Icc 1 ⌊Q⌋₊ := Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hqQ⟩
    set a_nat : ℕ := a.toNat
    have ha_nat_Z : (a_nat : ℤ) = a := Int.toNat_of_nonneg (by omega)
    have ha_nat_R : (a_nat : ℝ) = (a : ℝ) := by exact_mod_cast ha_nat_Z
    have ha_range : a_nat ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    have hcop_nat : Nat.Coprime a_nat q := (show a.natAbs = a_nat by omega) ▸ s.reduced
    refine subset_shiftedMajorArcUnion hq_mem ha_range hcop_nat ?_
    rw [mem_shiftedMajorArc_iff, ha_nat_R]
    refine ⟨hα_unit, hs_approx.le.trans (one_div_le_one_div_of_le hτ_pos ?_)⟩
    have hq_ge1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
    nlinarith
  exact ⟨q, a, haq_mem, hcop, hQ_lt_q, hq_le_τ, hs_approx⟩

/-! ### 3. Short-interval Chebyshev bound, $L^2$ Parseval identity, and minor-arc integral -/

private lemma windowChebyshevTheta_le_chebyshevTheta (N : ℕ) (A : ℝ) :
    windowChebyshevTheta N A ≤ Chebyshev.theta ((N : ℝ) / 2 + A) := by
  rw [windowChebyshevTheta_def, Chebyshev.theta_eq_sum_Icc]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    rw [mem_windowPrimeFinset_iff] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, Nat.le_floor hp.2.2⟩, hp.1⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

/-- **Short-Interval Chebyshev Estimate**: for every $\varepsilon > 0$, there exists $C > 0$ such
that for all $N \ge 2$ and $A = N e^{-\varepsilon\sqrt{\log N}}$,
$\theta(N, A) = \sum_{N/2 - A < p \le N/2 + A} \log p \le C A$. -/
theorem exists_windowChebyshevTheta_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      windowChebyshevTheta N (windowWidthA N ε) ≤ C * windowWidthA N ε := by
  set C₁ : ℝ := 8 * (3 * Real.pi + 4)
  set C₂ : ℝ := Real.log 4 * (Real.exp (2 * ε ^ 2 + 2 * ε) + 2)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), ?_⟩
  intro N hN
  set A : ℝ := windowWidthA N ε
  have hA_pos : 0 < A := windowWidthA_pos (by omega) ε
  have hA_lt_N : A < N := windowWidthA_lt_natCast hN hε
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  set t : ℝ := Real.sqrt (Real.log N)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hlogN_pos
  have ht_sq : t ^ 2 = Real.log N := Real.sq_sqrt hlogN_pos.le
  by_cases hmain : 0 ≤ (N : ℝ) / 2 - A ∧ 2 ≤ A ∧ (1 / 2 : ℝ) * Real.log N ≤ Real.log A
  · obtain ⟨hx_nn, hA_ge2, hlogA_lo⟩ := hmain
    set x : ℝ := (N : ℝ) / 2 - A
    set y : ℝ := 2 * A
    have hxy : x + y = (N : ℝ) / 2 + A := by dsimp [x, y]; ring
    have hy2 : 2 * ((1 : ℕ) : ℝ) ≤ y := by rw [Nat.cast_one]; linarith
    have hbt := LargeSieve.brun_titchmarsh_bound (k := 1) (a := (0 : ZMod 1))
      (Subsingleton.elim (0 : ZMod 1) 1 ▸ isUnit_one) hx_nn hy2
    simp only [Nat.totient_one, Nat.cast_one, one_mul, div_one] at hbt
    have hsub_P : (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod 1) = 0) ⊆
        (Finset.Icc 1 ⌊x + y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod 1) = 0) :=
      Finset.filter_subset_filter _
        (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith : x ≤ x + y)))
    have hwin_sub : windowPrimeFinset N A ⊆
        (Finset.Icc 1 ⌊x + y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod 1) = 0) \
          (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod 1) = 0) := by
      intro p hp
      rw [mem_windowPrimeFinset_iff] at hp
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨⟨hp.1.one_le, Nat.le_floor (hxy.symm ▸ hp.2.2)⟩, hp.1, Subsingleton.elim _ _⟩, ?_⟩
      rintro ⟨⟨_, hpx⟩, _, _⟩
      linarith [(Nat.cast_le.mpr hpx).trans (Nat.floor_le hx_nn), hp.2.1]
    have hcard_le : ((windowPrimeFinset N A).card : ℝ) ≤
        (LargeSieve.primeCountMod 1 0 (x + y) : ℝ) - (LargeSieve.primeCountMod 1 0 x : ℝ) := by
      have hnat : (windowPrimeFinset N A).card ≤
          LargeSieve.primeCountMod 1 0 (x + y) - LargeSieve.primeCountMod 1 0 x := by
        rw [LargeSieve.primeCountMod_def, LargeSieve.primeCountMod_def,
          ← Finset.inter_eq_left.mpr hsub_P, ← Finset.card_sdiff]
        exact Finset.card_le_card hwin_sub
      rw [← Nat.cast_sub (LargeSieve.primeCountMod_mono 0 (by linarith : x ≤ x + y))]
      exact_mod_cast hnat
    have hlogp_le : ∀ p ∈ windowPrimeFinset N A, Real.log p ≤ 2 * Real.log N := by
      intro p hp
      rw [mem_windowPrimeFinset_iff] at hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.1.pos
      have hp_le_sq : (p : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith [hp.2.2, hA_lt_N]
      calc Real.log p
          ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hp_pos hp_le_sq
        _ = 2 * Real.log N := by rw [Real.log_pow, Nat.cast_ofNat]
    have hlog2A_ge : (1 / 2 : ℝ) * Real.log N ≤ Real.log y :=
      hlogA_lo.trans (Real.log_le_log hA_pos (by linarith : A ≤ y))
    have htheta_le_C₁ : windowChebyshevTheta N A ≤ C₁ * A := by
      rw [windowChebyshevTheta_def]
      calc ∑ p ∈ windowPrimeFinset N A, Real.log p
          ≤ ∑ _p ∈ windowPrimeFinset N A, (2 * Real.log N) := Finset.sum_le_sum hlogp_le
        _ = ((windowPrimeFinset N A).card : ℝ) * (2 * Real.log N) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((3 * Real.pi + 4) * y / Real.log y) * (2 * Real.log N) :=
            mul_le_mul_of_nonneg_right (hcard_le.trans hbt.le) (by positivity)
        _ ≤ ((3 * Real.pi + 4) * y / ((1 / 2 : ℝ) * Real.log N)) * (2 * Real.log N) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlog2A_ge
        _ = C₁ * A := by dsimp [C₁, y]; field_simp [hlogN_pos.ne']; ring
    exact htheta_le_C₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA_pos.le)
  · have hbound_x : (N : ℝ) / 2 + A ≤ (Real.exp (2 * ε ^ 2 + 2 * ε) + 2) * A := by
      by_cases hx_neg : (N : ℝ) / 2 - A < 0
      · nlinarith [Real.exp_pos (2 * ε ^ 2 + 2 * ε)]
      · push Not at hx_neg
        have hrest : A < 2 ∨ Real.log A < (1 / 2 : ℝ) * Real.log N := by
          by_contra! hh; exact hmain ⟨hx_neg, hh.1, hh.2⟩
        have hlogA_eq : Real.log A = t ^ 2 - ε * t := by
          dsimp [A]
          rw [windowWidthA_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
          linarith [ht_sq]
        have hεt_le : ε * t ≤ 2 * ε ^ 2 + 2 * ε := by
          by_cases hlog_case : Real.log A < (1 / 2 : ℝ) * Real.log N
          · have ht_lt : t < 2 * ε := by nlinarith [hlogA_eq, ht_sq]
            nlinarith
          · push Not at hlog_case
            rcases hrest with hA2 | hlt
            · have hlogA_lt1 : Real.log A < 1 :=
                (Real.log_lt_log hA_pos hA2).trans log_two_lt_one
              have ht2_lt2 : t ^ 2 < 2 := by linarith [hlogA_eq, ht_sq]
              have ht_lt2 : t < 2 := by nlinarith
              nlinarith
            · exact absurd hlt (not_lt.mpr hlog_case)
        have hN_eq : (N : ℝ) = Real.exp (ε * t) * A := by
          dsimp [A]
          rw [windowWidthA_def, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
          have hexp0 : ε * t + (-ε * t) = 0 := by ring
          change (N : ℝ) = (N : ℝ) * Real.exp (ε * t + (-ε * t))
          rw [hexp0, Real.exp_zero, mul_one]
        have hN_le : (N : ℝ) ≤ Real.exp (2 * ε ^ 2 + 2 * ε) * A := by
          rw [hN_eq]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hεt_le) hA_pos.le
        linarith
    have htheta_le_C₂ : windowChebyshevTheta N A ≤ C₂ * A := by
      calc windowChebyshevTheta N A
          ≤ Chebyshev.theta ((N : ℝ) / 2 + A) := windowChebyshevTheta_le_chebyshevTheta N A
        _ ≤ Real.log 4 * ((N : ℝ) / 2 + A) := Chebyshev.theta_le_log4_mul_x (by positivity)
        _ ≤ Real.log 4 * ((Real.exp (2 * ε ^ 2 + 2 * ε) + 2) * A) :=
            mul_le_mul_of_nonneg_left hbound_x hlog4_pos.le
        _ = C₂ * A := by dsimp [C₂]; ring
    exact htheta_le_C₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hA_pos.le)

private lemma intervalIntegral_zero_one_stdExp_int (k : ℤ) :
    ∫ α in (0 : ℝ)..1, stdExp ((k : ℝ) * α) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ c⁻¹ * stdExp ((k : ℝ) * s))
          (stdExp ((k : ℝ) * α)) α := fun α _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) α := by
        simpa using (hasDerivAt_id α).const_mul (k : ℝ)
      have h3 := ((hasDerivAt_stdExp ((k : ℝ) * α)).scomp α h1).const_mul c⁻¹
      have hval : c⁻¹ * ((k : ℝ) • (2 * Real.pi * Complex.I * stdExp ((k : ℝ) * α))) =
          stdExp ((k : ℝ) * α) := by
        rw [Complex.real_smul, Complex.ofReal_intCast,
          show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * stdExp ((k : ℝ) * α)) =
            c * stdExp ((k : ℝ) * α) by dsimp [c]; ring,
          inv_mul_cancel_left₀ hc_ne]
      rwa [hval] at h3
    have hcont : Continuous fun α : ℝ ↦ stdExp ((k : ℝ) * α) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1),
      mul_one, mul_zero, stdExp_intCast, stdExp_zero, sub_self]

/-- **$L^2$ Parseval Identity for `windowPrimeExpSum`**: for all $N \in \mathbb{N}$
and $A, \tau \in \mathbb{R}$,
$\int_{-1/\tau}^{1 - 1/\tau} |F(\alpha, A)|^2\,d\alpha =
\sum_{N/2 - A < p \le N/2 + A} (\log p)^2$. -/
theorem integral_shiftedUnitInterval_norm_windowPrimeExpSum_sq (N : ℕ) (A τ : ℝ) :
    ∫ α in shiftedUnitInterval τ, ‖windowPrimeExpSum N A α‖ ^ 2 =
      ∑ p ∈ windowPrimeFinset N A, (Real.log p) ^ 2 := by
  let g : ℝ → ℝ := fun α ↦ ‖windowPrimeExpSum N A α‖ ^ 2
  have hper : Function.Periodic g 1 := fun α ↦ by dsimp [g]; rw [windowPrimeExpSum_add_one]
  have hshift : ∫ α in shiftedUnitInterval τ, g α = ∫ α in (0 : ℝ)..1, g α := by
    rw [shiftedUnitInterval_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(1 / τ) ≤ 1 - 1 / τ),
      show (1 : ℝ) - 1 / τ = -(1 / τ) + 1 by ring]
    simpa using hper.intervalIntegral_add_eq (-(1 / τ)) 0
  change ∫ α in shiftedUnitInterval τ, g α = _
  rw [hshift]
  set P : Finset ℕ := windowPrimeFinset N A
  have hg_re : g = fun α : ℝ ↦ Complex.reCLM (∑ p ∈ P, ∑ q ∈ P,
      ((Real.log p * Real.log q : ℝ) : ℂ) * stdExp ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α)) := by
    funext α
    have hexp : ((‖windowPrimeExpSum N A α‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ P, ∑ q ∈ P,
          ((Real.log p * Real.log q : ℝ) : ℂ) * stdExp ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α) := by
      rw [windowPrimeExpSum_def, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
        star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [star_mul, star_stdExp, Complex.star_def, Complex.conj_ofReal,
        show ((Real.log p : ℂ) * stdExp (α * p)) * (stdExp (-(α * q)) * (Real.log q : ℂ)) =
          ((Real.log p * Real.log q : ℝ) : ℂ) * (stdExp (α * p) * stdExp (-(α * q))) by
          push_cast; ring,
        ← stdExp_add]
      congr 2; push_cast; ring
    have hre := congrArg Complex.re hexp; rwa [Complex.ofReal_re] at hre
  have hC_cont : Continuous fun α : ℝ ↦ ∑ p ∈ P, ∑ q ∈ P,
      ((Real.log p * Real.log q : ℝ) : ℂ) * stdExp ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α) := by
    fun_prop
  rw [hg_re, Complex.reCLM.intervalIntegral_comp_comm
    (hC_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)]
  have hsum_int : ∫ α in (0 : ℝ)..1,
      (∑ p ∈ P, ∑ q ∈ P,
        ((Real.log p * Real.log q : ℝ) : ℂ) * stdExp ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α)) =
      ∑ p ∈ P, (((Real.log p) ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · trans ∑ q ∈ P, ((Real.log p * Real.log q : ℝ) : ℂ) *
            (if (p : ℤ) - (q : ℤ) = 0 then (1 : ℂ) else 0)
        · exact Finset.sum_congr rfl fun q _ ↦ by
            rw [intervalIntegral.integral_const_mul, intervalIntegral_zero_one_stdExp_int]
        · rw [Finset.sum_eq_single p]
          · simp [sq]
          · intro q _ hqp
            simp [sub_ne_zero.mpr (Int.ofNat_inj.not.mpr (Ne.symm hqp))]
          · intro hnot; exact absurd hp hnot
      · exact fun q _ ↦ (by fun_prop : Continuous fun α : ℝ ↦
          ((Real.log p * Real.log q : ℝ) : ℂ) *
            stdExp ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α)).intervalIntegrable 0 1
    · exact fun p _ ↦ (by fun_prop : Continuous fun α : ℝ ↦ ∑ q ∈ P,
        ((Real.log p * Real.log q : ℝ) : ℂ) *
          stdExp ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α)).intervalIntegrable 0 1
  rw [hsum_int]
  change (∑ p ∈ P, (((Real.log p) ^ 2 : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Logarithmic mean-square upper bound
$\int_{-1/\tau}^{1 - 1/\tau} |F(\alpha, A)|^2\,d\alpha \le \log(N/2 + A)\,\theta(N, A)$. -/
theorem integral_shiftedUnitInterval_norm_windowPrimeExpSum_sq_le (N : ℕ) (A τ : ℝ) :
    ∫ α in shiftedUnitInterval τ, ‖windowPrimeExpSum N A α‖ ^ 2 ≤
      Real.log ((N : ℝ) / 2 + A) * windowChebyshevTheta N A := by
  rw [integral_shiftedUnitInterval_norm_windowPrimeExpSum_sq, windowChebyshevTheta_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [mem_windowPrimeFinset_iff] at hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.1.pos
  have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.1.one_le)
  rw [sq]; exact mul_le_mul_of_nonneg_right (Real.log_le_log hp_pos hp.2.2) hlog_nn

/-- **Uniform Minor-Arc Pointwise Saving on $\tilde{F}(\alpha, A)$**: for any $\varepsilon > 0$ and
$\lambda > 0$, there exist $C > 0$ and $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$ and all
$\alpha \in \mathrm{shiftedMinorArcs}\,((\log N)^\lambda, \tau)$,
$\bigl|\tilde{F}(\alpha, A)\bigr| \le C A / (\log N)^{\lambda/2 - 4}$. -/
theorem exists_minorArc_pointwise_doubledPrimeExpSum_bound {ε lam : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ α ∈ shiftedMinorArcs (majorCutoffQ N lam) (arcParamTau N ε lam),
        ‖doubledPrimeExpSum (windowWidthA N ε) α‖ ≤
          C * windowWidthA N ε / (Real.log N) ^ (lam / 2 - 4) := by
  obtain ⟨C₇, hC₇_pos, hC₇⟩ := exists_vinogradov_doubledPrimeExpSum_bound hε
  set T : ℝ := max (4 * lam + 2 * ε + 2) (16 * lam ^ 2 + 2)
  have hT_ge2 : 2 ≤ T := le_trans (by linarith : (2 : ℝ) ≤ 4 * lam + 2 * ε + 2) (le_max_left _ _)
  set N₀ : ℕ := max 3 (⌈Real.exp (T ^ 2)⌉₊ + 1)
  refine ⟨3 * C₇, by positivity, N₀, ?_⟩
  intro N hN α hα
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := by omega
  have hN_gt_exp : Real.exp (T ^ 2) < (N : ℝ) := by
    have hcast : (⌈Real.exp (T ^ 2)⌉₊ : ℝ) + 1 ≤ N :=
      by exact_mod_cast ((le_max_right _ _).trans hN)
    linarith [Nat.le_ceil (Real.exp (T ^ 2))]
  have hlogN_gt_T2 : T ^ 2 < Real.log N := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hN_gt_exp
  have hlogN_pos : 0 < Real.log N := lt_trans (by positivity) hlogN_gt_T2
  set t : ℝ := Real.sqrt (Real.log N)
  have ht_gt_T : T < t := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ T)]
    exact Real.sqrt_lt_sqrt (sq_nonneg T) hlogN_gt_T2
  have ht_pos : 0 < t := lt_trans (by linarith) ht_gt_T
  have ht_sq : t ^ 2 = Real.log N := Real.sq_sqrt hlogN_pos.le
  set A : ℝ := windowWidthA N ε
  set Q : ℝ := majorCutoffQ N lam
  set τ : ℝ := arcParamTau N ε lam
  have hA_pos : 0 < A := windowWidthA_pos (by omega) ε
  have hQ_gt1 : 1 < Q := one_lt_majorCutoffQ hN3 hlam
  have hQ_pos : 0 < Q := zero_lt_one.trans hQ_gt1
  have hτ_lt_A : τ < A := arcParamTau_lt_windowWidthA hN3 hε hlam
  have h2Q_lt_τ : 2 * Q < τ := by
    have hlogt_le : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    have hlog_2Q2 : Real.log (2 * Q ^ 2) ≤ 1 + 4 * lam * t := by
      rw [Real.log_mul two_ne_zero (sq_pos_of_pos hQ_pos).ne', Real.log_pow, Nat.cast_ofNat]
      have hlogQ : Real.log Q = 2 * lam * Real.log t := by
        dsimp [Q]
        rw [majorCutoffQ_def, Real.log_rpow hlogN_pos, ← ht_sq, Real.log_pow, Nat.cast_ofNat]; ring
      rw [hlogQ]; nlinarith [log_two_lt_one]
    have hT1 : 4 * lam + 2 * ε + 2 < t := (le_max_left _ _).trans_lt ht_gt_T
    have hexp_lt : 1 + 4 * lam * t < t ^ 2 - 2 * ε * t := by
      nlinarith [mul_lt_mul_of_pos_right hT1 ht_pos, hT_ge2.trans_lt ht_gt_T]
    have hprod_lt : 2 * Q ^ 2 < (N : ℝ) * Real.exp (-2 * ε * t) := by
      rw [show (N : ℝ) = Real.exp (t ^ 2) by rw [ht_sq, Real.exp_log (by positivity)],
        ← Real.exp_add]
      calc 2 * Q ^ 2 = Real.exp (Real.log (2 * Q ^ 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (1 + 4 * lam * t) := Real.exp_le_exp.mpr hlog_2Q2
        _ < Real.exp (t ^ 2 + -2 * ε * t) := Real.exp_lt_exp.mpr (by linarith)
    dsimp [τ]; rw [arcParamTau_eq_div, ← majorCutoffQ_def]
    change 2 * Q < (N : ℝ) * Real.exp (-2 * ε * t) / Q
    rwa [lt_div_iff₀ hQ_pos, show 2 * Q * Q = 2 * Q ^ 2 by ring]
  obtain ⟨q, a, _, hcop, hQq, hqτ, happrox⟩ :=
    exists_rat_approx_of_mem_shiftedMinorArcs hQ_gt1.le h2Q_lt_τ hα
  have hq1 : 1 ≤ q := (Nat.cast_lt.mp (by simpa using hQ_gt1.trans hQq : ((1 : ℕ) : ℝ) < q)).le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hqA : (q : ℝ) ≤ A := hqτ.trans hτ_lt_A.le
  have hα_q2 : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happrox.le.trans (one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) ?_)
    rw [sq]; exact mul_le_mul_of_nonneg_left hqτ hq_pos.le
  have hvino := hC₇ hN2 hq1 hqA hcop hα_q2
  have hsqrt_invQ : Real.sqrt (1 / Q) = (Real.log N) ^ (-(lam / 2)) := by
    dsimp [Q]
    rw [majorCutoffQ_def, Real.sqrt_eq_rpow, one_div,
      Real.inv_rpow (Real.rpow_nonneg hlogN_pos.le lam),
      ← Real.rpow_mul hlogN_pos.le, ← Real.rpow_neg hlogN_pos.le]
    congr 1; ring
  have hp1 : Real.sqrt ((q : ℝ) / A) ≤ (Real.log N) ^ (-(lam / 2)) := by
    have hτA : τ / A ≤ 1 / Q := by
      have hAN : A / (N : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (windowWidthA_le_natCast N hε.le)
      have hτA_eq : τ / A = (A / (N : ℝ)) * (1 / Q) := by
        dsimp [τ, A, Q]; rw [arcParamTau_def]; field_simp [hA_pos.ne', hQ_pos.ne']
      rw [hτA_eq]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hAN (by positivity)
    rw [← hsqrt_invQ]
    exact Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right hqτ hA_pos.le).trans hτA)
  have hp2 : Real.sqrt (1 / (q : ℝ)) ≤ (Real.log N) ^ (-(lam / 2)) := by
    rw [← hsqrt_invQ]; exact Real.sqrt_le_sqrt (one_div_le_one_div_of_le hQ_pos hQq.le)
  have hp3 : 1 / vinogradovParamH N ≤ (Real.log N) ^ (-(lam / 2)) := by
    set s : ℝ := Real.sqrt t
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht_pos
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hT2 : 16 * lam ^ 2 < t := by linarith [(le_max_right _ _).trans_lt ht_gt_T]
    have hs_gt : 4 * lam < s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * lam)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hlogs : Real.log t ≤ 2 * s := by
      rw [← hs_sq, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hlam_log : (lam / 2) * Real.log (Real.log N) ≤ (1 / 2 : ℝ) * t := by
      rw [← ht_sq, Real.log_pow, Nat.cast_ofNat]
      have h1 : lam * Real.log t ≤ 2 * lam * s := by nlinarith [hlogs]
      have h2 : 2 * lam * s ≤ (1 / 2 : ℝ) * s ^ 2 := by nlinarith [hs_gt]
      linarith [hs_sq]
    rw [vinogradovParamH_def, one_div (Real.exp _), ← Real.exp_neg, Real.rpow_def_of_pos hlogN_pos]
    refine Real.exp_le_exp.mpr ?_
    change -((1 / 2 : ℝ) * t) ≤ Real.log (Real.log N) * (-(lam / 2))
    linarith
  have hsum3 : Real.sqrt ((q : ℝ) / A) + Real.sqrt (1 / (q : ℝ)) + 1 / vinogradovParamH N ≤
      3 * (Real.log N) ^ (-(lam / 2)) := by linarith
  have hlog_comb : (Real.log N) ^ 4 * (Real.log N) ^ (-(lam / 2)) =
      ((Real.log N) ^ (lam / 2 - 4))⁻¹ := by
    rw [← Real.rpow_natCast (Real.log N) 4, ← Real.rpow_add hlogN_pos, ← Real.rpow_neg hlogN_pos.le]
    congr 1; norm_num; ring
  calc ‖doubledPrimeExpSum A α‖
      ≤ C₇ * A * (Real.log N) ^ 4 * (3 * (Real.log N) ^ (-(lam / 2))) :=
        hvino.trans (mul_le_mul_of_nonneg_left hsum3 (by positivity))
    _ = 3 * C₇ * A * ((Real.log N) ^ 4 * (Real.log N) ^ (-(lam / 2))) := by
        set u : ℝ := (Real.log N) ^ (-(lam / 2)); ring
    _ = 3 * C₇ * A / (Real.log N) ^ (lam / 2 - 4) := by rw [hlog_comb, ← div_eq_mul_inv]

/-- **Minor-Arc Integral Bound**: for any $\varepsilon > 0$ and $\lambda > 0$, there exist
$C > 0$ and $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$,
$\bigl|\int_m F(\alpha, A)^2 \tilde{F}(\alpha, A) e(-N\alpha)\,d\alpha\bigr| \le
C A^2 / (\log N)^{\lambda/2 - 5}$. -/
theorem exists_minorArc_integral_bound {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖∫ α in shiftedMinorArcs (majorCutoffQ N lam) (arcParamTau N ε lam),
          (windowPrimeExpSum N (windowWidthA N ε) α) ^ 2 *
            doubledPrimeExpSum (windowWidthA N ε) α *
            stdExp (-(N : ℝ) * α)‖ ≤
        C * (windowWidthA N ε) ^ 2 / (Real.log N) ^ (lam / 2 - 5) := by
  obtain ⟨C_F, hC_F_pos, N₁, hN₁⟩ := exists_minorArc_pointwise_doubledPrimeExpSum_bound hε hlam
  obtain ⟨C_θ, hC_θ_pos, hC_θ⟩ := exists_windowChebyshevTheta_le hε
  refine ⟨2 * C_F * C_θ, by positivity, max 3 N₁, ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := le_trans (by omega : 2 ≤ 3) ((le_max_left _ _).trans hN)
  have hN_N₁ : N₁ ≤ N := (le_max_right _ _).trans hN
  set A : ℝ := windowWidthA N ε
  set Q : ℝ := majorCutoffQ N lam
  set τ : ℝ := arcParamTau N ε lam
  set m : Set ℝ := shiftedMinorArcs Q τ
  have hA_pos : 0 < A := windowWidthA_pos (by omega) ε
  have hA_lt_N : A < N := windowWidthA_lt_natCast hN2 hε
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  set E₄ : ℝ := (Real.log N) ^ (lam / 2 - 4)
  set B : ℝ := C_F * A / E₄
  have hB_nn : 0 ≤ B := div_nonneg (by positivity) (Real.rpow_nonneg hlogN_pos.le _)
  have hcont_lhs : Continuous fun α : ℝ ↦
      ‖(windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)‖ := by
    fun_prop
  have hcont_sq : Continuous fun α : ℝ ↦ ‖windowPrimeExpSum N A α‖ ^ 2 := by fun_prop
  have hint_unit_sq : MeasureTheory.IntegrableOn
      (fun α : ℝ ↦ ‖windowPrimeExpSum N A α‖ ^ 2) (shiftedUnitInterval τ) := by
    rw [shiftedUnitInterval_def]; exact hcont_sq.integrableOn_Icc
  have hint_m_lhs : MeasureTheory.IntegrableOn
      (fun α : ℝ ↦
        ‖(windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)‖) m := by
    refine MeasureTheory.IntegrableOn.mono_set ?_ (shiftedMinorArcs_subset Q τ)
    rw [shiftedUnitInterval_def]; exact hcont_lhs.integrableOn_Icc
  have hint_m_rhs : MeasureTheory.IntegrableOn
      (fun α : ℝ ↦ B * ‖windowPrimeExpSum N A α‖ ^ 2) m :=
    (hint_unit_sq.mono_set (shiftedMinorArcs_subset Q τ)).const_mul B
  have hpt : ∀ α ∈ m,
      ‖(windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)‖ ≤
        B * ‖windowPrimeExpSum N A α‖ ^ 2 := fun α hα ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_stdExp, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hN₁ N hN_N₁ α hα) (sq_nonneg _)
  have hlog_win : Real.log ((N : ℝ) / 2 + A) ≤ 2 * Real.log N := by
    have hle_sq : (N : ℝ) / 2 + A ≤ (N : ℝ) ^ 2 := by
      have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      nlinarith [hA_lt_N]
    calc Real.log ((N : ℝ) / 2 + A)
        ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) hle_sq
      _ = 2 * Real.log N := by rw [Real.log_pow, Nat.cast_ofNat]
  have hparseval_le :
      ∫ α in shiftedUnitInterval τ, ‖windowPrimeExpSum N A α‖ ^ 2 ≤ 2 * C_θ * A * Real.log N :=
    (integral_shiftedUnitInterval_norm_windowPrimeExpSum_sq_le N A τ).trans <|
      (mul_le_mul hlog_win (hC_θ N hN2) (windowChebyshevTheta_nonneg N A)
        (by positivity)).trans_eq (by ring)
  have hlog_pow : E₄⁻¹ * Real.log N = ((Real.log N) ^ (lam / 2 - 5))⁻¹ := by
    dsimp [E₄]; rw [← Real.rpow_neg hlogN_pos.le, ← Real.rpow_neg hlogN_pos.le]
    nth_rw 2 [← Real.rpow_one (Real.log N)]; rw [← Real.rpow_add hlogN_pos]; congr 1; ring
  calc ‖∫ α in m,
          (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)‖
      ≤ ∫ α in m,
          ‖(windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ α in m, B * ‖windowPrimeExpSum N A α‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on hint_m_lhs hint_m_rhs
          (measurableSet_shiftedMinorArcs Q τ) hpt
    _ = B * ∫ α in m, ‖windowPrimeExpSum N A α‖ ^ 2 := MeasureTheory.integral_const_mul B _
    _ ≤ B * ∫ α in shiftedUnitInterval τ, ‖windowPrimeExpSum N A α‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set hint_unit_sq
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall (shiftedMinorArcs_subset Q τ))) hB_nn
    _ ≤ B * (2 * C_θ * A * Real.log N) := mul_le_mul_of_nonneg_left hparseval_le hB_nn
    _ = (2 * C_F * C_θ * A ^ 2) * (E₄⁻¹ * Real.log N) := by dsimp [B]; rw [div_eq_mul_inv]; ring
    _ = 2 * C_F * C_θ * A ^ 2 / (Real.log N) ^ (lam / 2 - 5) := by
        rw [hlog_pow, ← div_eq_mul_inv]

end Papers.arxiv_1404_3296
