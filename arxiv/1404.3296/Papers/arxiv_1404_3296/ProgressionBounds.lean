module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin Li, "Large Even Number Represent The Sum Of Odd Primes", arXiv:1404.3296 (v1),
https://arxiv.org/abs/1404.3296. Original paper copyright (c) 2014 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1404_3296.Defs

import PaperLib.NumberTheory.Analytic.SiegelWalfisz.Equidistribution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Siegel–Walfisz Progression Bounds and Oscillatory Comparisons for Even Ternary Primes

This module formalizes the foundational progression and Euler–Maclaurin estimates used in the
major-arc analysis of Jin Li (`arXiv:1404.3296v1`), establishing the Siegel–Walfisz progression
bounds for `progChebyshevTheta`, the prime-factor logarithm bound
$\sum_{p \mid q} \log p \le \log q$, step-function integration by parts against
`CircleMethod.stdExp`, and oscillatory integer sum-vs-integral comparisons for
`windowIntExpSum` and `doubledIntExpSum`.

## Main declarations

- `exists_progChebyshevTheta_siegelWalfisz`,
  `exists_progChebyshevTheta_siegelWalfisz_nat`,
  `progChebyshevTheta_le_self_mul_log`,
  `exists_progChebyshevTheta_of_le_majorCutoffQ`: Siegel–Walfisz prime-logarithm
  equidistribution bounds and trivial $t \log t$ upper bound for `progChebyshevTheta`
  across polylogarithmic moduli $1 \le q \le (\log t)^\lambda$ and scale-$N$ cutoffs
  $1 \le q \le (\log N)^\lambda$ when $N^\delta \le t$.
- `sum_primeFactors_log_le_log`: prime-divisor logarithm sum bound
  $\sum_{p \mid q} \log p \le \log q$ for $q \ge 1$.
- `norm_sum_mul_stdExp_sub_const_mul_integral_le`,
  `norm_intervalIntegral_stdExp_sub_windowIntExpSum_le`,
  `norm_intervalIntegral_stdExp_sub_doubledIntExpSum_le`: step-function
  integration-by-parts estimate against `CircleMethod.stdExp` and oscillatory Euler–Maclaurin
  comparisons between `CircleMethod.stdExp` integrals and `windowIntExpSum` /
  `doubledIntExpSum`.

## Source correspondence

- `arXiv:1404.3296v1`, Section 3.4 (Siegel–Walfisz progression prime-logarithm bound):
  `exists_progChebyshevTheta_siegelWalfisz`,
  `exists_progChebyshevTheta_siegelWalfisz_nat`,
  `progChebyshevTheta_le_self_mul_log`,
  `exists_progChebyshevTheta_of_le_majorCutoffQ`.
- `arXiv:1404.3296v1`, Section 3.4 (Major-arc approximations for $F(\alpha, A)$ and
  $\tilde{F}(\alpha, A)$, prime-factor bound and Euler–Maclaurin comparisons):
  `sum_primeFactors_log_le_log`,
  `norm_sum_mul_stdExp_sub_const_mul_integral_le`,
  `norm_intervalIntegral_stdExp_sub_windowIntExpSum_le`,
  `norm_intervalIntegral_stdExp_sub_doubledIntExpSum_le`.

## Formalization notes

- In Section 3.4 (Theorem 4, `main.tex:173-180`) of `arXiv:1404.3296v1`, the Siegel–Walfisz
  modulus condition is written as $1 \le q \le Q = (\log N)^\lambda$ alongside $t \ge 2$ without
  explicitly coupling $t$ to $N$. Here `exists_progChebyshevTheta_siegelWalfisz` (and
  `exists_progChebyshevTheta_siegelWalfisz_nat`) proves the classical bound for
  $1 \le q \le (\log t)^\lambda$, while `exists_progChebyshevTheta_of_le_majorCutoffQ` proves the
  scale-$N$ bound for $1 \le q \le (\log N)^\lambda$ under the coupling $N^\delta \le t$
  ($\delta > 0$), covering all applications in Lemma 5.
-/

public section

namespace Papers.arxiv_1404_3296

open CircleMethod

/-! ### 1. Siegel–Walfisz bounds for `progChebyshevTheta` -/

/-- Siegel–Walfisz equidistribution bound for `progChebyshevTheta`: for every
$\lambda > 0$, there exist $c_3 > 0$ and $C > 0$ such that for all $t \ge 2$, all moduli
$1 \le q \le (\log t)^\lambda$, and all integers $r$ coprime to $q$,
$|\theta(t; q, r) - t / \varphi(q)| \le C\,t\,\exp(-c_3\sqrt{\log t})$. -/
theorem exists_progChebyshevTheta_siegelWalfisz {lam : ℝ} (hlam : 0 < lam) :
    ∃ c₃ C : ℝ, 0 < c₃ ∧ 0 < C ∧
      ∀ {t : ℝ}, 2 ≤ t →
        ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ (Real.log t) ^ lam →
          ∀ {r : ℤ}, IsCoprime r (q : ℤ) →
            |progChebyshevTheta t q r - t / q.totient| ≤
              C * t * Real.exp (-c₃ * Real.sqrt (Real.log t)) := by
  obtain ⟨c₃, C, hc₃, hC, hsw⟩ :=
    Chebyshev.exists_abs_sum_prime_log_modEq_sub_le_exp_sqrt_log hlam
  refine ⟨c₃, C, hc₃, hC, fun {t} ht {q} hq1 hqt {r} hcop ↦ ?_⟩
  rw [progChebyshevTheta_def]
  exact hsw ht hq1 hqt hcop

/-- Natural-residue specialization of `exists_progChebyshevTheta_siegelWalfisz` for
`q.Coprime r` with $r \in \mathbb{N}$. -/
theorem exists_progChebyshevTheta_siegelWalfisz_nat {lam : ℝ} (hlam : 0 < lam) :
    ∃ c₃ C : ℝ, 0 < c₃ ∧ 0 < C ∧
      ∀ {t : ℝ}, 2 ≤ t →
        ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ (Real.log t) ^ lam →
          ∀ {r : ℕ}, q.Coprime r →
            |progChebyshevTheta t q (r : ℤ) - t / q.totient| ≤
              C * t * Real.exp (-c₃ * Real.sqrt (Real.log t)) := by
  obtain ⟨c₃, C, hc₃, hC, hsw⟩ := exists_progChebyshevTheta_siegelWalfisz hlam
  exact ⟨c₃, C, hc₃, hC, fun {t} ht {q} hq1 hqt {r} hcop ↦
    hsw ht hq1 hqt (Nat.isCoprime_iff_coprime.mpr hcop.symm)⟩

/-- Elementary upper bound $\theta(t; q, r) \le t \log t$ on `progChebyshevTheta` for
every $t \ge 2$, modulus $q \in \mathbb{N}$, and residue $r \in \mathbb{Z}$. -/
theorem progChebyshevTheta_le_self_mul_log {t : ℝ} (ht : 2 ≤ t) (q : ℕ) (r : ℤ) :
    progChebyshevTheta t q r ≤ t * Real.log t := by
  have ht_pos : 0 < t := by linarith
  set P := (Finset.Icc 2 ⌊t⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD q])
  have hcard : (P.card : ℝ) ≤ t :=
    (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
      (by rw [Nat.card_Icc]; omega))).trans (Nat.floor_le ht_pos.le)
  rw [progChebyshevTheta_def]
  calc ∑ p ∈ P, Real.log p
      ≤ ∑ _p ∈ P, Real.log t := Finset.sum_le_sum fun p hp ↦ by
        obtain ⟨hp_icc, hp_prime, _⟩ := Finset.mem_filter.mp hp
        exact Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos)
          ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp_icc).2).trans (Nat.floor_le ht_pos.le))
    _ = (P.card : ℝ) * Real.log t := by simp
    _ ≤ t * Real.log t := mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by linarith))

/-- Scale-$N$ Siegel–Walfisz bound for `progChebyshevTheta`: for every $\lambda > 0$
and $\delta > 0$, there exist $c_3 > 0$ and $C > 0$ such that whenever $N \ge 2$, $t \ge 2$,
$N^\delta \le t$, $1 \le q \le (\log N)^\lambda$, and $\gcd(r, q) = 1$,
$|\theta(t; q, r) - t / \varphi(q)| \le C\,t\,\exp(-c_3\sqrt{\log t})$. -/
theorem exists_progChebyshevTheta_of_le_majorCutoffQ {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ∃ c₃ C : ℝ, 0 < c₃ ∧ 0 < C ∧
      ∀ {N : ℕ}, 2 ≤ N →
        ∀ {t : ℝ}, 2 ≤ t → (N : ℝ) ^ δ ≤ t →
          ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ majorCutoffQ N lam →
            ∀ {r : ℤ}, IsCoprime r (q : ℤ) →
              |progChebyshevTheta t q r - t / q.totient| ≤
                C * t * Real.exp (-c₃ * Real.sqrt (Real.log t)) := by
  obtain ⟨c₃, C₁, hc₃, hC₁, hsw⟩ :=
    exists_progChebyshevTheta_siegelWalfisz (lam := 2 * lam) (by positivity)
  set S₀ : ℝ := max 2 (1 / δ)
  have hS₀_ge2 : 2 ≤ S₀ := le_max_left _ _
  set T₀ : ℝ := Real.exp (S₀ ^ 2)
  have hT₀_ge2 : 2 ≤ T₀ := by
    linarith [Real.add_one_le_exp (S₀ ^ 2), show (4 : ℝ) ≤ S₀ ^ 2 by nlinarith]
  set C₂ : ℝ := (Real.log T₀ + 1) * Real.exp (c₃ * Real.sqrt (Real.log T₀))
  refine ⟨c₃, max C₁ C₂, hc₃, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun {N} hN2 {t} ht2 hNδ {q} hq1 hqQ {r} hcop ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  rcases le_or_gt t T₀ with ht_small | ht_large
  · have htheta_le : progChebyshevTheta t q r ≤ t * Real.log T₀ :=
      (progChebyshevTheta_le_self_mul_log ht2 q r).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log ht_pos ht_small) ht_pos.le)
    have hdiv_le : t / q.totient ≤ t :=
      div_le_self ht_pos.le (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq1))
    have habs_le : |progChebyshevTheta t q r - t / q.totient| ≤ (Real.log T₀ + 1) * t := by
      rw [abs_le]
      exact ⟨by nlinarith [progChebyshevTheta_nonneg t q r],
        by nlinarith [(by positivity : 0 ≤ t / q.totient)]⟩
    have hsqrt_le : Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log T₀) :=
      Real.sqrt_le_sqrt (Real.log_le_log ht_pos ht_small)
    have hone_le :
        1 ≤ Real.exp (c₃ * Real.sqrt (Real.log T₀)) * Real.exp (-c₃ * Real.sqrt (Real.log t)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hC2_nn : 0 ≤ C₂ := mul_nonneg
      (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T₀)]) (Real.exp_pos _).le
    calc |progChebyshevTheta t q r - t / q.totient|
        ≤ ((Real.log T₀ + 1) * t) * (Real.exp (c₃ * Real.sqrt (Real.log T₀)) *
            Real.exp (-c₃ * Real.sqrt (Real.log t))) := by
          simpa using mul_le_mul habs_le hone_le zero_le_one
            (mul_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T₀)]) ht_pos.le)
      _ = C₂ * t * Real.exp (-c₃ * Real.sqrt (Real.log t)) := by dsimp only [C₂]; ring
      _ ≤ max C₁ C₂ * t * Real.exp (-c₃ * Real.sqrt (Real.log t)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ht_pos.le) (by positivity)
  · have hlog_gt : S₀ ^ 2 < Real.log t := by
      simpa [T₀] using Real.log_lt_log (Real.exp_pos _) ht_large
    have hs_gt : S₀ < Real.sqrt (Real.log t) := by
      simpa [Real.sqrt_sq (by linarith : 0 ≤ S₀)] using
        Real.sqrt_lt_sqrt (sq_nonneg S₀) hlog_gt
    have hinv_le : 1 / δ ≤ Real.log t := by
      have h1 : 1 / δ ≤ S₀ := le_max_right _ _
      have hsq : Real.sqrt (Real.log t) ^ 2 = Real.log t := Real.sq_sqrt (by nlinarith)
      nlinarith
    have hNR_pos : (0 : ℝ) < N := by positivity
    have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
    have hlog_rpow := Real.log_le_log (Real.rpow_pos_of_pos hNR_pos δ) hNδ
    rw [Real.log_rpow hNR_pos δ] at hlog_rpow
    have hlogN_le_sq : Real.log N ≤ (Real.log t) ^ (2 : ℝ) := by
      have hdiv : Real.log N ≤ (1 / δ) * Real.log t := by
        rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
      rw [Real.rpow_two, sq]
      exact hdiv.trans (mul_le_mul_of_nonneg_right hinv_le (by nlinarith))
    have hqt : (q : ℝ) ≤ (Real.log t) ^ (2 * lam) := by
      rw [majorCutoffQ_def] at hqQ
      calc (q : ℝ) ≤ (Real.log N) ^ lam := hqQ
        _ ≤ ((Real.log t) ^ (2 : ℝ)) ^ lam :=
            Real.rpow_le_rpow hlogN_pos.le hlogN_le_sq hlam.le
        _ = (Real.log t) ^ (2 * lam) := (Real.rpow_mul (by nlinarith) 2 lam).symm
    exact (hsw ht2 hq1 hqt hcop).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht_pos.le) (by positivity))

/-! ### 2. Prime-divisor logarithm bound and step-function integration by parts -/

/-- For every positive integer $q \ge 1$, the sum of logarithms of distinct prime factors of $q$ is
at most $\log q$. -/
theorem sum_primeFactors_log_le_log {q : ℕ} (hq : 1 ≤ q) :
    (∑ p ∈ q.primeFactors, Real.log p) ≤ Real.log q := by
  have hprod_pos : (0 : ℝ) < (∏ p ∈ q.primeFactors, p : ℕ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
  have hle : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ q :=
    Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
  have hlog_prod : (∑ p ∈ q.primeFactors, Real.log p) =
      Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    exact fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact hlog_prod ▸ Real.log_le_log hprod_pos hle

private lemma hasDerivAt_stdExp_const_mul (γ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ stdExp (γ * u))
      (2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t)) t := by
  have hd := (hasDerivAt_stdExp (γ * t)).scomp t ((hasDerivAt_id t).const_mul γ)
  refine hd.congr_deriv ?_
  rw [Complex.real_smul, mul_one]; ring

private lemma intervalIntegral_stdExp_ibp (a b γ : ℝ) :
    (∫ t in a..b, stdExp (γ * t)) =
      ((b : ℂ) * stdExp (γ * b) - (a : ℂ) * stdExp (γ * a)) -
        ∫ t in a..b, (t : ℂ) * (2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t)) := by
  have hmul : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (u : ℂ) * stdExp (γ * u))
      (stdExp (γ * t) + (t : ℂ) * (2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t))) t :=
    fun t ↦ by
      simpa only [Pi.mul_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        Complex.ofRealCLM.hasDerivAt.mul (hasDerivAt_stdExp_const_mul γ t)
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ stdExp (γ * t)) MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦ stdExp (γ * t)).intervalIntegrable a b
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) * (2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t)))
      MeasureTheory.volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (t : ℂ) * (2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t))).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hmul t) (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  linear_combination hftc

private lemma intervalIntegral_step_stdExp_deriv {a b : ℝ} {n : ℕ} (ha : a < (n : ℝ))
    (hb : (n : ℝ) ≤ b) (γ : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (if (n : ℝ) < t then (1 : ℂ) else 0) *
        (2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t)))
      MeasureTheory.volume a b ∧
    (∫ t in a..b, (if (n : ℝ) < t then (1 : ℂ) else 0) *
        (2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t))) =
      stdExp (γ * b) - stdExp (γ * (n : ℝ)) := by
  set g' : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t)
  set ψ : ℝ → ℂ := fun t ↦ (if (n : ℝ) < t then (1 : ℂ) else 0) * g' t
  have hg'_cont : Continuous g' := by dsimp only [g']; fun_prop
  have hleft_eq : Set.EqOn ψ (fun _ ↦ 0) (Set.uIoc a (n : ℝ)) := fun t ht ↦ by
    rw [Set.uIoc_of_le ha.le, Set.mem_Ioc] at ht
    dsimp only [ψ]; rw [ite_eq_right (not_lt.mpr ht.2), zero_mul]
  have hright_eq : Set.EqOn ψ g' (Set.uIoc (n : ℝ) b) := fun t ht ↦ by
    rw [Set.uIoc_of_le hb, Set.mem_Ioc] at ht
    dsimp only [ψ]; rw [ite_eq_left ht.1, one_mul]
  have hint_l : IntervalIntegrable ψ MeasureTheory.volume a (n : ℝ) :=
    IntervalIntegrable.zero.congr hleft_eq.symm
  have hint_r : IntervalIntegrable ψ MeasureTheory.volume (n : ℝ) b :=
    (hg'_cont.intervalIntegrable (n : ℝ) b).congr hright_eq.symm
  refine ⟨hint_l.trans hint_r, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r,
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ hleft_eq ht),
    intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ hright_eq ht)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_stdExp_const_mul γ t) (hg'_cont.intervalIntegrable (n : ℝ) b)

private lemma sum_ite_lt_eq_sub_floor {a b : ℝ} (ha0 : 0 ≤ a) (f : ℕ → ℝ)
    {t : ℝ} (ht_lo : a ≤ t) (ht_hi : t ≤ b) (ht_not_nat : ∀ k : ℕ, t ≠ (k : ℝ)) :
    (∑ n ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun n : ℕ ↦ a < (n : ℝ) ∧ (n : ℝ) ≤ b),
      if (n : ℝ) < t then f n else 0) =
    (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) - ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n := by
  have ht0 : 0 ≤ t := ha0.trans ht_lo
  rw [← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right (Nat.floor_mono ht_lo)),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨⟨hn1, _⟩, han, _⟩, hnt⟩
    exact ⟨⟨hn1, Nat.le_floor hnt.le⟩, fun ⟨_, hna⟩ ↦
      not_le.mpr han ((Nat.cast_le.mpr hna).trans (Nat.floor_le ha0))⟩
  · rintro ⟨⟨hn1, hnt_fl⟩, hnot_a⟩
    have hnt_le : (n : ℝ) ≤ t := (Nat.cast_le.mpr hnt_fl).trans (Nat.floor_le ht0)
    have han : a < (n : ℝ) := by
      by_contra hle; exact hnot_a ⟨hn1, Nat.le_floor (not_lt.mp hle)⟩
    exact ⟨⟨⟨hn1, hnt_fl.trans (Nat.floor_mono ht_hi)⟩, han, hnt_le.trans ht_hi⟩,
      lt_of_le_of_ne hnt_le (ht_not_nat n).symm⟩

private lemma ae_not_eq_natCast :
    ∀ᵐ t : ℝ ∂MeasureTheory.volume, ∀ k : ℕ, t ≠ (k : ℝ) := by
  have hcompl : ({t : ℝ | ∀ k : ℕ, t ≠ (k : ℝ)})ᶜ = ⋃ k : ℕ, ({(k : ℝ)} : Set ℝ) := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not, Set.mem_iUnion,
      Set.mem_singleton_iff]
  exact MeasureTheory.mem_ae_iff.mpr (hcompl ▸ MeasureTheory.measure_iUnion_null
    fun k ↦ MeasureTheory.measure_singleton (k : ℝ))

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
      fun t _ ↦ (Finset.sum_insert hi).symm

/-- Step-function integration-by-parts bound comparing
$\sum_{a < n \le b,\, n \ge 1} f(n)\,e(\gamma n)$ with $c \int_a^b e(\gamma t)\,dt$ in terms of a
uniform bound $M$ on $|S(t) - c t|$ across $t \in [a, b]$, where $S(t) = \sum_{1 \le n \le t} f(n)$
and $e(x) = \mathrm{CircleMethod.stdExp}\,x$. -/
theorem norm_sum_mul_stdExp_sub_const_mul_integral_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (f : ℕ → ℝ) (c γ M : ℝ)
    (hE : ∀ t : ℝ, a ≤ t → t ≤ b → |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) - c * t| ≤ M) :
    ‖(∑ n ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun n : ℕ ↦ a < (n : ℝ) ∧ (n : ℝ) ≤ b),
        (f n : ℂ) * stdExp (γ * (n : ℝ))) -
      (c : ℂ) * (∫ t in a..b, stdExp (γ * t))‖ ≤
      2 * M + 2 * Real.pi * |γ| * M * (b - a) := by
  set I : Finset ℕ := (Finset.Icc 1 ⌊b⌋₊).filter (fun n : ℕ ↦ a < (n : ℝ) ∧ (n : ℝ) ≤ b)
  set S : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n
  set g : ℝ → ℂ := fun t ↦ stdExp (γ * t)
  set g' : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t)
  have hS_diff : S b - S a = ∑ n ∈ I, f n := by
    dsimp only [S, I]
    rw [← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨fun ⟨⟨hn1, hnb⟩, hnot_a⟩ ↦ ⟨⟨hn1, hnb⟩, ?_,
      (Nat.cast_le.mpr hnb).trans (Nat.floor_le (ha0.trans hab))⟩,
      fun ⟨⟨hn1, hnb⟩, han, _⟩ ↦ ⟨⟨hn1, hnb⟩, fun ⟨_, hna⟩ ↦
        not_le.mpr han ((Nat.cast_le.mpr hna).trans (Nat.floor_le ha0))⟩⟩
    by_contra hle; exact hnot_a ⟨hn1, Nat.le_floor (not_lt.mp hle)⟩
  have hstep_each : ∀ n ∈ I,
      IntervalIntegrable
        (fun t : ℝ ↦ (f n : ℂ) * ((if (n : ℝ) < t then (1 : ℂ) else 0) * g' t))
        MeasureTheory.volume a b ∧
      (f n : ℂ) * g (n : ℝ) = (f n : ℂ) * g b -
        ∫ t in a..b, (f n : ℂ) * ((if (n : ℝ) < t then (1 : ℂ) else 0) * g' t) := fun n hn ↦ by
    obtain ⟨_, han, hnb⟩ := Finset.mem_filter.mp hn
    obtain ⟨hint, hval⟩ := intervalIntegral_step_stdExp_deriv han hnb γ
    refine ⟨hint.const_mul (f n : ℂ), ?_⟩
    rw [intervalIntegral.integral_const_mul]; dsimp only [g, g'] at hval ⊢; rw [hval]; ring
  have hsum_eq :
      ∑ n ∈ I, (f n : ℂ) * g (n : ℝ) =
        ((S b - S a : ℝ) : ℂ) * g b -
          ∫ t in a..b, (∑ n ∈ I, (f n : ℂ) * ((if (n : ℝ) < t then (1 : ℂ) else 0) * g' t)) := by
    rw [Finset.sum_congr rfl fun n hn ↦ (hstep_each n hn).2, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Complex.ofReal_sum, ← hS_diff,
      intervalIntegral.integral_finsetSum fun n hn ↦ (hstep_each n hn).1]
  have hSa_term : (S a : ℂ) * (g b - g a) = ∫ t in a..b, (S a : ℂ) * g' t := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_stdExp_const_mul γ t)
        ((by dsimp only [g']; fun_prop : Continuous g').intervalIntegrable a b)]
  have hc_term :
      (c : ℂ) * (∫ t in a..b, g t) =
        ((c * b : ℝ) : ℂ) * g b - ((c * a : ℝ) : ℂ) * g a -
          ∫ t in a..b, ((c * t : ℝ) : ℂ) * g' t := by
    dsimp only [g, g']; rw [intervalIntegral_stdExp_ibp a b γ]
    have hlin : (∫ t in a..b, ((c * t : ℝ) : ℂ) *
        (2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t))) =
        (c : ℂ) * ∫ t in a..b, (t : ℂ) *
          (2 * Real.pi * Complex.I * (γ : ℂ) * stdExp (γ * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring
    rw [hlin]; push_cast; ring
  have h1 : IntervalIntegrable
      (fun t : ℝ ↦ ∑ n ∈ I, (f n : ℂ) * ((if (n : ℝ) < t then (1 : ℂ) else 0) * g' t))
      MeasureTheory.volume a b := intervalIntegrable_finset_sum I fun n hn ↦ (hstep_each n hn).1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (S a : ℂ) * g' t) MeasureTheory.volume a b :=
    (by dsimp only [g']; fun_prop : Continuous fun t : ℝ ↦ (S a : ℂ) * g' t).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun t : ℝ ↦ ((c * t : ℝ) : ℂ) * g' t) MeasureTheory.volume a b :=
    (by dsimp only [g']; fun_prop : Continuous fun t : ℝ ↦
      ((c * t : ℝ) : ℂ) * g' t).intervalIntegrable a b
  set Ψ : ℝ → ℂ := fun t ↦
    (∑ n ∈ I, (f n : ℂ) * ((if (n : ℝ) < t then (1 : ℂ) else 0) * g' t)) +
      (S a : ℂ) * g' t - ((c * t : ℝ) : ℂ) * g' t
  have hid :
      (∑ n ∈ I, (f n : ℂ) * g (n : ℝ)) - (c : ℂ) * (∫ t in a..b, g t) =
        ((S b - c * b : ℝ) : ℂ) * g b - ((S a - c * a : ℝ) : ℂ) * g a -
          ∫ t in a..b, Ψ t := by
    have hs1 := intervalIntegral.integral_sub (h1.add h2) h3
    have hs2 := intervalIntegral.integral_add h1 h2
    dsimp only [Ψ]; rw [hs1, hs2, hsum_eq, hc_term, ← hSa_term]; push_cast; ring
  have hΨ_norm_ae : ∀ᵐ t : ℝ ∂MeasureTheory.volume,
      t ∈ Set.Ioc a b → ‖Ψ t‖ ≤ 2 * Real.pi * |γ| * M := by
    refine ae_not_eq_natCast.mono fun t ht_nat ht_mem ↦ ?_
    rw [Set.mem_Ioc] at ht_mem
    have hstep_sum :
        (∑ n ∈ I, (f n : ℂ) * ((if (n : ℝ) < t then (1 : ℂ) else 0) * g' t)) =
          ((S t - S a : ℝ) : ℂ) * g' t := by
      have hfactor : ∀ n ∈ I,
          (f n : ℂ) * ((if (n : ℝ) < t then (1 : ℂ) else 0) * g' t) =
            ((if (n : ℝ) < t then f n else 0 : ℝ) : ℂ) * g' t := fun n _ ↦ by
        by_cases h : (n : ℝ) < t <;> simp [h]
      rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul, ← Complex.ofReal_sum,
        sum_ite_lt_eq_sub_floor ha0 f ht_mem.1.le ht_mem.2 ht_nat]
    have hΨ_eq : Ψ t = ((S t - c * t : ℝ) : ℂ) * g' t := by
      dsimp only [Ψ]; rw [hstep_sum]; push_cast; ring
    have hg'_norm : ‖g' t‖ = 2 * Real.pi * |γ| := by
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      dsimp only [g']
      rw [h2pi, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos two_pos Real.pi_pos), Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, norm_stdExp, mul_one]
    rw [hΨ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hg'_norm, mul_comm]
    exact mul_le_mul_of_nonneg_left (hE t ht_mem.1.le ht_mem.2) (by positivity)
  have hEb : ‖((S b - c * b : ℝ) : ℂ) * g b‖ ≤ M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdExp, mul_one]; exact hE b hab le_rfl
  have hEa : ‖((S a - c * a : ℝ) : ℂ) * g a‖ ≤ M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdExp, mul_one]; exact hE a le_rfl hab
  have hint_norm : ‖∫ t in a..b, Ψ t‖ ≤ 2 * Real.pi * |γ| * M * (b - a) :=
    (intervalIntegral.norm_integral_le_of_norm_le hab hΨ_norm_ae intervalIntegrable_const).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
  rw [hid]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by linarith)

/-- Oscillatory Euler–Maclaurin bound comparing $\int_{N/2 - A}^{N/2 + A} e(\beta t)\,dt$ with
`windowIntExpSum N A β` for every $N \in \mathbb{N}$, $A \ge 0$, and
$\beta \in \mathbb{R}$. -/
theorem norm_intervalIntegral_stdExp_sub_windowIntExpSum_le (N : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (β : ℝ) :
    ‖(∫ t in ((N : ℝ) / 2 - A)..((N : ℝ) / 2 + A), stdExp (β * t)) - windowIntExpSum N A β‖ ≤
      2 + 4 * Real.pi * |β| * A := by
  set a₀ : ℝ := (N : ℝ) / 2 - A
  set b₀ : ℝ := (N : ℝ) / 2 + A
  set K : ℤ := 1 - ⌊a₀⌋
  set a : ℝ := a₀ + K
  set b : ℝ := b₀ + K
  have ha1 : 1 ≤ a := by dsimp only [a, K]; push_cast; linarith [Int.floor_le a₀]
  have hab : a ≤ b := by dsimp only [a, b, a₀, b₀]; linarith
  have hba : b - a = 2 * A := by dsimp only [a, b, a₀, b₀]; ring
  have hshift_int :
      (∫ t in a₀..b₀, stdExp (β * t)) =
        stdExp (-β * (K : ℝ)) * ∫ u in a..b, stdExp (β * u) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ stdExp (β * (u - (K : ℝ)))) (K : ℝ) (a := a₀) (b := b₀)
    simp only [add_sub_cancel_right] at hcomp
    rw [hcomp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [← stdExp_add]; congr 1; ring
  have hnK_nonneg : ∀ {n : ℤ}, n ∈ windowIntFinset N A → 0 ≤ n + K := fun {n} hn ↦ by
    rw [mem_windowIntFinset_iff] at hn
    exact (Int.cast_lt.mp (by push_cast; dsimp only [a, a₀] at ha1; linarith [hn.1] :
      ((0 : ℤ) : ℝ) < ((n + K : ℤ) : ℝ))).le
  have hshift_sum :
      windowIntExpSum N A β =
        stdExp (-β * (K : ℝ)) *
          ∑ m ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun m : ℕ ↦ a < (m : ℝ) ∧ (m : ℝ) ≤ b),
            (1 : ℂ) * stdExp (β * (m : ℝ)) := by
    rw [windowIntExpSum_def, Finset.mul_sum]
    refine Finset.sum_nbij (fun n : ℤ ↦ (n + K).toNat) ?_ ?_ ?_ ?_
    · intro n hn
      have hnn := hnK_nonneg hn
      rw [mem_windowIntFinset_iff] at hn
      have hcast : (((n + K).toNat : ℕ) : ℝ) = (n : ℝ) + K := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      have hm_gt_a : a < (((n + K).toNat : ℕ) : ℝ) := by
        rw [hcast]; dsimp only [a, a₀]; linarith [hn.1]
      have hm_le_b : (((n + K).toNat : ℕ) : ℝ) ≤ b := by
        rw [hcast]; dsimp only [b, b₀]; linarith [hn.2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_floor hm_le_b⟩,
        hm_gt_a, hm_le_b⟩
      have : 1 < (n + K).toNat := by exact_mod_cast ha1.trans_lt hm_gt_a
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq; rw [Finset.mem_coe] at hn₁ hn₂
      have h12 : n₁ + K = n₂ + K := by
        rw [← Int.toNat_of_nonneg (hnK_nonneg hn₁), ← Int.toNat_of_nonneg (hnK_nonneg hn₂), heq]
      linarith
    · intro m hm
      rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨(m : ℤ) - K, Finset.mem_coe.mpr (mem_windowIntFinset_iff.mpr ⟨?_, ?_⟩), by omega⟩
      · push_cast; dsimp only [a, a₀] at hm; linarith [hm.2.1]
      · push_cast; dsimp only [b, b₀] at hm; linarith [hm.2.2]
    · intro n hn
      have hcast : (((n + K).toNat : ℕ) : ℝ) = (n : ℝ) + K := by
        exact_mod_cast Int.toNat_of_nonneg (hnK_nonneg hn)
      rw [one_mul, hcast, ← stdExp_add]; congr 1; ring
  have hE : ∀ t : ℝ, a ≤ t → t ≤ b → |(∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ)) - 1 * t| ≤ 1 := by
    intro t ht_lo _
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, one_mul, abs_le]
    exact ⟨by linarith [Nat.lt_floor_add_one t], by linarith [Nat.floor_le (by linarith : 0 ≤ t)]⟩
  have hmain := norm_sum_mul_stdExp_sub_const_mul_integral_le (by linarith : 0 ≤ a) hab
    (fun _ ↦ (1 : ℝ)) 1 β 1 hE
  rw [Complex.ofReal_one, one_mul, norm_sub_rev] at hmain
  rw [hshift_int, hshift_sum, ← mul_sub, norm_mul, norm_stdExp, one_mul]
  simpa only [Complex.ofReal_one, hba, show 2 * (1 : ℝ) + 2 * Real.pi * |β| * 1 * (2 * A) =
    2 + 4 * Real.pi * |β| * A by ring] using hmain

/-- Oscillatory Euler–Maclaurin bound comparing $\int_2^A e(2\beta t)\,dt$ with
`doubledIntExpSum A β` for every $A \ge 2$ and $\beta \in \mathbb{R}$. -/
theorem norm_intervalIntegral_stdExp_sub_doubledIntExpSum_le {A : ℝ} (hA : 2 ≤ A) (β : ℝ) :
    ‖(∫ t in (2 : ℝ)..A, stdExp (β * (2 * t))) - doubledIntExpSum A β‖ ≤
      2 + 4 * Real.pi * |β| * (A - 2) := by
  have hsum_eq :
      doubledIntExpSum A β =
        ∑ n ∈ (Finset.Icc 1 ⌊A⌋₊).filter (fun n : ℕ ↦ (2 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ A),
          (1 : ℂ) * stdExp ((2 * β) * (n : ℝ)) := by
    rw [doubledIntExpSum_def]
    refine Finset.sum_congr ?_ fun n _ ↦ by
      rw [one_mul, show β * (2 * (n : ℝ)) = (2 * β) * (n : ℝ) by ring]
    ext n; rw [mem_doubledIntFinset_iff, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨by linarith [show 2 < n by exact_mod_cast hlo], Nat.le_floor hhi⟩,
      hlo, hhi⟩, fun ⟨_, hlo, hhi⟩ ↦ ⟨hlo, hhi⟩⟩
  have hint_eq :
      (∫ t in (2 : ℝ)..A, stdExp (β * (2 * t))) = ∫ t in (2 : ℝ)..A, stdExp ((2 * β) * t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [show β * (2 * t) = (2 * β) * t by ring]
  have hE : ∀ t : ℝ, (2 : ℝ) ≤ t → t ≤ A →
      |(∑ _n ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ)) - 1 * t| ≤ 1 := by
    intro t ht_lo _
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, one_mul, abs_le]
    exact ⟨by linarith [Nat.lt_floor_add_one t], by linarith [Nat.floor_le (by linarith : 0 ≤ t)]⟩
  have hmain := norm_sum_mul_stdExp_sub_const_mul_integral_le (zero_le_two : (0 : ℝ) ≤ 2) hA
    (fun _ ↦ (1 : ℝ)) 1 (2 * β) 1 hE
  rw [Complex.ofReal_one, one_mul, norm_sub_rev] at hmain
  rw [hint_eq, hsum_eq]
  simpa only [Complex.ofReal_one, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
    show 2 * (1 : ℝ) + 2 * Real.pi * (2 * |β|) * 1 * (A - 2) =
      2 + 4 * Real.pi * |β| * (A - 2) by ring] using hmain

end Papers.arxiv_1404_3296
