module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JinHua Fei, "Hardy-Littlewood Conjecture and
   Exceptional real Zero", arXiv:1407.7289 (v1), https://arxiv.org/abs/1407.7289. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.AsymptoticBasis.HardyLittlewood
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Hardy–Littlewood Goldbach Lower Bounds and Exponential Orthogonality

Formalizes the Hardy–Littlewood Goldbach conjecture setup, the twin-prime singular-series
constant `d = ∏_{p ≥ 3} (1 - (p - 1)⁻²)`, the Euler-product formula
`m / φ(m) = ∏_{p ∣ m} p / (p - 1)`, Lemma 1 (Goldbach lower bounds along multiples `2nq` for odd
`q` and `nm` for even `m`), and Lemma 2 (additive exponential sum orthogonality modulo `m`) from
`arXiv:1407.7289v1` (`main.tex`).

## Main declarations

- `Papers.«arxiv-1407.7289».eAdd`: the normalized complex exponential `e(x) = exp(2π i x)`.
- `Papers.«arxiv-1407.7289».goldbachPrimePairCount_eq_double_sum_real`: double-sum indicator
  formula for `Nat.goldbachPrimePairCount`.
- `Papers.«arxiv-1407.7289».totient_ratio_eq_prod_primeFactors`: Euler-product formula
  `m / φ(m) = ∏_{p ∣ m} p / (p - 1)`.
- `Papers.«arxiv-1407.7289».lemma1_odd_goldbach_lower_bound` and
  `Papers.«arxiv-1407.7289».lemma1_even_goldbach_lower_bound`: conditional Goldbach lower bounds
  along multiples `2nq` and `nm`.
- `Papers.«arxiv-1407.7289».lemma2_exp_sum_orthogonality` and
  `Papers.«arxiv-1407.7289».lemma2_nat_exp_sum_orthogonality`: additive exponential orthogonality
  `∑_{k=1}^m e(kn/m) = m` if `m ∣ n` and `0` otherwise.

## Source correspondence

- `main.tex` (`arXiv:1407.7289v1`):
  - Lines 56–61 (`Hardy-Littlewood Conjecture`): `Nat.HardyLittlewoodGoldbachConjecture`,
    `Real.twinPrimeConstant`, `Nat.goldbachPrimePairCount`,
    `Papers.«arxiv-1407.7289».goldbachPrimePairCount_eq_double_sum_real`.
  - Lines 77–103 (`Lemma 1`, including line 101 `2nq / φ(2nq) = ∏_{p ∣ 2nq} p/(p-1) ≥ 2q / φ(q)`):
    `Papers.«arxiv-1407.7289».totient_ratio_eq_prod_primeFactors`,
    `Papers.«arxiv-1407.7289».lemma1_odd_goldbach_lower_bound`,
    `Papers.«arxiv-1407.7289».lemma1_even_goldbach_lower_bound`.
  - Lines 105–115 (`Lemma 2`): `Papers.«arxiv-1407.7289».lemma2_exp_sum_orthogonality`,
    `Papers.«arxiv-1407.7289».lemma2_nat_exp_sum_orthogonality`.
-/

public section

namespace Papers.arxiv_1407_7289

open Complex Finset Real

/-! ### Normalized complex exponential and Goldbach counting functions -/

/-- The normalized complex additive character `e(x) = exp(2π i x)`. -/
noncomputable def eAdd (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Definitional unfolding of `eAdd`. -/
theorem eAdd_def (x : ℝ) : eAdd x = Complex.exp (2 * Real.pi * Complex.I * x) := by
  rfl

@[simp]
theorem eAdd_add (x y : ℝ) : eAdd (x + y) = eAdd x * eAdd y := by
  rw [eAdd_def, eAdd_def, eAdd_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp]
theorem eAdd_intCast (n : ℤ) : eAdd (n : ℝ) = 1 := by
  rw [eAdd_def]
  push_cast
  have h : (2 * Real.pi * Complex.I * (n : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

@[simp]
theorem eAdd_natCast (n : ℕ) : eAdd (n : ℝ) = 1 := by
  simpa using eAdd_intCast (n : ℤ)

@[simp]
theorem star_eAdd (x : ℝ) : star (eAdd x) = eAdd (-x) := by
  rw [eAdd_def, eAdd_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

@[simp]
theorem norm_eAdd (x : ℝ) : ‖eAdd x‖ = 1 := by
  rw [eAdd_def, show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem eAdd_intCast_div_eq_stdAddChar (m : ℕ) [NeZero m] (a : ℤ) :
    eAdd ((a : ℝ) / m) = ZMod.stdAddChar (a : ZMod m) := by
  rw [eAdd_def, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

@[simp]
theorem eAdd_natCast_div_eq_stdAddChar (m : ℕ) [NeZero m] (a : ℕ) :
    eAdd ((a : ℝ) / m) = ZMod.stdAddChar (a : ZMod m) := by
  simpa using eAdd_intCast_div_eq_stdAddChar m (a : ℤ)

/-- Double-sum indicator formula `∑_{3 ≤ p₁ ≤ N} ∑_{3 ≤ p₂ ≤ N} 1_{p₁ + p₂ = N}` over `ℝ`. -/
theorem goldbachPrimePairCount_eq_double_sum_real (N : ℕ) :
    (Nat.goldbachPrimePairCount N : ℝ) =
      ∑ p₁ ∈ Finset.Icc 3 N, ∑ p₂ ∈ Finset.Icc 3 N,
        if p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = N then (1 : ℝ) else 0 := by
  rw [Nat.goldbachPrimePairCount_def, Finset.card_filter, Finset.sum_product]
  push_cast
  rfl

/-! ### Conditional Goldbach lower bounds along multiples -/

/-- Euler-product formula `m / φ(m) = ∏_{p ∣ m} p / (p - 1)` for every positive integer `m ≥ 1`. -/
theorem totient_ratio_eq_prod_primeFactors {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / m.totient = ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hsub_pos : ∀ p ∈ m.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hprod_pos : (0 : ℝ) < ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) :=
    Finset.prod_pos hsub_pos
  rw [Finset.prod_div_distrib, div_eq_div_iff htot_pos.ne' hprod_pos.ne']
  have hnat := Nat.totient_mul_prod_primeFactors m
  have hcast : ((m.totient * ∏ p ∈ m.primeFactors, p : ℕ) : ℝ) =
      ((m * ∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hcast_sub : (∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) :=
    Finset.prod_congr rfl fun p hp ↦ by
      simpa using Nat.cast_sub (R := ℝ) (Nat.prime_of_mem_primeFactors hp).one_lt.le
  push_cast at hcast
  rw [hcast_sub] at hcast
  linarith

private lemma totient_ratio_le_of_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hdvd : a ∣ b) :
    (a : ℝ) / a.totient ≤ (b : ℝ) / b.totient := by
  rw [totient_ratio_eq_prod_primeFactors ha, totient_ratio_eq_prod_primeFactors hb,
    ← Finset.prod_sdiff (Nat.primeFactors_mono hdvd hb.ne')]
  have hnn : 0 ≤ ∏ p ∈ a.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by positivity) (by linarith)
  have hone : 1 ≤ ∏ p ∈ b.primeFactors \ a.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    calc (1 : ℝ) = ∏ _p ∈ b.primeFactors \ a.primeFactors, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ b.primeFactors \ a.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
          gcongr with p hp
          have hp2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
          rw [one_le_div (by linarith)]
          linarith
  exact le_mul_of_one_le_left hnn hone

/-- Conditional Goldbach lower bound along even multiples `2nq` of odd integers `q`: assuming
`Nat.HardyLittlewoodGoldbachConjecture`, there exists a threshold `q₀ ≥ 3` such that for every odd
integer `q ≥ q₀` and every integer `n ≥ 1`,
`Nat.goldbachPrimePairCount (2 * n * q) ≥
  (q / φ(q)) * (2 * n * q * Real.twinPrimeConstant / (log (2 * n * q))²)`. -/
theorem lemma1_odd_goldbach_lower_bound
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧ ∀ q : ℕ, Odd q → q₀ ≤ q → ∀ n : ℕ, 1 ≤ n →
      ((q : ℝ) / q.totient) *
        (2 * (n : ℝ) * q * Real.twinPrimeConstant / Real.log (2 * n * q) ^ 2) ≤
        (Nat.goldbachPrimePairCount (2 * n * q) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := hHL.eventually_half_le
  refine ⟨max N₀ 3, le_max_right _ _, fun q hq_odd hq_ge n hn ↦ ?_⟩
  have hq_pos : 0 < q := hq_odd.pos
  have h2q_pos : 0 < 2 * q := by omega
  have h2nq_pos : 0 < 2 * n * q := by positivity
  have hN_even : Even (2 * n * q) := ⟨n * q, by ring⟩
  have hN_ge : N₀ ≤ 2 * n * q :=
    ((le_max_left N₀ 3).trans hq_ge).trans (Nat.le_mul_of_pos_left q (by omega))
  have hhalf := hN₀ (2 * n * q) hN_even hN_ge
  have hlog_eq : Real.log ((2 * n * q : ℕ) : ℝ) = Real.log (2 * (n : ℝ) * (q : ℝ)) := by
    push_cast; ring_nf
  rw [Nat.goldbachAsymptoticModel_def, hlog_eq] at hhalf
  have htot : 2 * ((q : ℝ) / q.totient) ≤ ((2 * n * q : ℕ) : ℝ) / (2 * n * q).totient := by
    rw [← Nat.div_totient_two_mul_of_odd hq_odd]
    exact totient_ratio_le_of_dvd h2q_pos h2nq_pos ⟨n, by ring⟩
  have heuler := Nat.twinPrimeConstant_le_goldbachCoprimeEulerProd hN_even
  have htail_nn : 0 ≤ ((2 * n * q : ℕ) : ℝ) / Real.log (2 * n * q) ^ 2 := by positivity
  have hprod :
      (1 / 2 : ℝ) * ((2 * ((q : ℝ) / q.totient)) * Real.twinPrimeConstant *
          (((2 * n * q : ℕ) : ℝ) / Real.log (2 * n * q) ^ 2)) ≤
        (1 / 2 : ℝ) * ((((2 * n * q : ℕ) : ℝ) / (2 * n * q).totient) *
          Nat.goldbachCoprimeEulerProd (2 * n * q) *
          (((2 * n * q : ℕ) : ℝ) / Real.log (2 * n * q) ^ 2)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul htot heuler Real.twinPrimeConstant_pos.le (by positivity)) htail_nn)
      (by norm_num)
  have hcast : ((2 * n * q : ℕ) : ℝ) = 2 * (n : ℝ) * (q : ℝ) := by push_cast; ring
  have hid :
      (1 / 2 : ℝ) * ((2 * ((q : ℝ) / q.totient)) * Real.twinPrimeConstant *
          (((2 * n * q : ℕ) : ℝ) / Real.log (2 * n * q) ^ 2)) =
        ((q : ℝ) / q.totient) *
          (2 * (n : ℝ) * q * Real.twinPrimeConstant / Real.log (2 * n * q) ^ 2) := by
    nth_rw 1 [hcast]
    ring
  rw [hid] at hprod
  exact hprod.trans hhalf

/-- Conditional Goldbach lower bound along multiples `nm` of even integers `m`: assuming
`Nat.HardyLittlewoodGoldbachConjecture`, there exists `m₀ ≥ 4` such that for every even integer
`m ≥ m₀` and every integer `n ≥ 1`,
`Nat.goldbachPrimePairCount (n * m) ≥
  (1 / 2) * (m / φ(m)) * (n * m * Real.twinPrimeConstant / (log (n * m))²)`. -/
theorem lemma1_even_goldbach_lower_bound
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m : ℕ, Even m → m₀ ≤ m → ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) * ((m : ℝ) / m.totient) *
        ((n : ℝ) * m * Real.twinPrimeConstant / Real.log (n * m) ^ 2) ≤
        (Nat.goldbachPrimePairCount (n * m) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := hHL.eventually_half_le
  refine ⟨max N₀ 4, le_max_right _ _, fun m hm_even hm_ge n hn ↦ ?_⟩
  have hm_pos : 0 < m := by omega
  have hnm_pos : 0 < n * m := Nat.mul_pos (by omega) hm_pos
  obtain ⟨k, rfl⟩ := hm_even
  have hnm_even : Even (n * (k + k)) := ⟨n * k, by ring⟩
  have hnm_ge : N₀ ≤ n * (k + k) :=
    ((le_max_left N₀ 4).trans hm_ge).trans (Nat.le_mul_of_pos_left (k + k) (by omega))
  have hhalf := hN₀ (n * (k + k)) hnm_even hnm_ge
  have hlog_eq : Real.log ((n * (k + k) : ℕ) : ℝ) = Real.log ((n : ℝ) * ((k + k : ℕ) : ℝ)) := by
    push_cast; rfl
  rw [Nat.goldbachAsymptoticModel_def, hlog_eq] at hhalf
  have htot : ((k + k : ℕ) : ℝ) / (k + k).totient ≤
      ((n * (k + k) : ℕ) : ℝ) / (n * (k + k)).totient :=
    totient_ratio_le_of_dvd hm_pos hnm_pos ⟨n, by ring⟩
  have heuler := Nat.twinPrimeConstant_le_goldbachCoprimeEulerProd hnm_even
  have htail_nn : 0 ≤ ((n * (k + k) : ℕ) : ℝ) / Real.log ((n : ℝ) * ((k + k : ℕ) : ℝ)) ^ 2 := by
    positivity
  have hprod :
      (1 / 2 : ℝ) * ((((k + k : ℕ) : ℝ) / (k + k).totient) * Real.twinPrimeConstant *
          (((n * (k + k) : ℕ) : ℝ) / Real.log ((n : ℝ) * ((k + k : ℕ) : ℝ)) ^ 2)) ≤
        (1 / 2 : ℝ) * ((((n * (k + k) : ℕ) : ℝ) / (n * (k + k)).totient) *
          Nat.goldbachCoprimeEulerProd (n * (k + k)) *
          (((n * (k + k) : ℕ) : ℝ) / Real.log ((n : ℝ) * ((k + k : ℕ) : ℝ)) ^ 2)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul htot heuler Real.twinPrimeConstant_pos.le (by positivity)) htail_nn)
      (by norm_num)
  have hcast : ((n * (k + k) : ℕ) : ℝ) = (n : ℝ) * ((k + k : ℕ) : ℝ) := by push_cast; ring
  have hid :
      (1 / 2 : ℝ) * ((((k + k : ℕ) : ℝ) / (k + k).totient) * Real.twinPrimeConstant *
          (((n * (k + k) : ℕ) : ℝ) / Real.log ((n : ℝ) * ((k + k : ℕ) : ℝ)) ^ 2)) =
        (1 / 2 : ℝ) * (((k + k : ℕ) : ℝ) / (k + k).totient) *
          ((n : ℝ) * (k + k : ℕ) * Real.twinPrimeConstant /
            Real.log ((n : ℝ) * ((k + k : ℕ) : ℝ)) ^ 2) := by
    nth_rw 1 [hcast]
    ring
  rw [hid] at hprod
  exact hprod.trans hhalf

/-! ### Orthogonality of additive exponentials -/

/-- Reindexing a sum over `Finset.Icc 1 m` to a sum over `ZMod m` for any function `f : ZMod m → ℂ`
when `m ≥ 1` (`[NeZero m]`). -/
theorem sum_Icc_one_eq_sum_ZMod (m : ℕ) [NeZero m] (f : ZMod m → ℂ) :
    ∑ k ∈ Finset.Icc 1 m, f (k : ZMod m) = ∑ x : ZMod m, f x := by
  have hm_pos : 0 < m := NeZero.pos m
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod m)) (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun x _ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Icc] at hk₁ hk₂
    rcases lt_or_eq_of_le hk₁.2 with h1 | rfl <;> rcases lt_or_eq_of_le hk₂.2 with h2 | rfl
    · have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    · have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.natCast_self, ZMod.val_zero] at hv
      omega
    · have hv := congrArg ZMod.val heq
      rw [ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt h2] at hv
      omega
    · rfl
  · refine ⟨if x.val = 0 then m else x.val, Finset.mem_Icc.mpr ?_, ?_⟩
    · have hx := x.val_lt
      by_cases h0 : x.val = 0 <;> simp [h0] <;> omega
    · by_cases h0 : x.val = 0
      · simp [(ZMod.val_eq_zero x).mp h0]
      · simp [h0]

/-- Orthogonality of additive exponentials modulo `m`: for every integer `m ≥ 1` and every `n : ℤ`,
`∑_{k=1}^m e(kn / m) = m` if `(m : ℤ) ∣ n`, and `0` otherwise. -/
theorem lemma2_exp_sum_orthogonality (m : ℕ) (hm : 0 < m) (n : ℤ) :
    ∑ k ∈ Finset.Icc 1 m, eAdd (((k : ℤ) * n : ℤ) / (m : ℝ)) =
      if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  have hrewrite : (∑ k ∈ Finset.Icc 1 m, eAdd (((k : ℤ) * n : ℤ) / (m : ℝ))) =
      ∑ x : ZMod m, ZMod.stdAddChar (x * (n : ZMod m)) := by
    rw [← sum_Icc_one_eq_sum_ZMod m (fun x ↦ ZMod.stdAddChar (x * (n : ZMod m)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eAdd_intCast_div_eq_stdAddChar]
    push_cast
    rfl
  rw [hrewrite, AddChar.sum_mulShift (n : ZMod m) (ZMod.isPrimitive_stdAddChar m)]
  by_cases hd : (m : ℤ) ∣ n
  · have hz : (n : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n m).mpr hd
    simp [hd, hz]
  · have hz : (n : ZMod m) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n m).mp hd
    simp [hd, hz]

/-- Natural-number additive exponential orthogonality: for every integer `m ≥ 1` and `n : ℕ`,
`∑_{k=1}^m e(kn / m) = m` if `m ∣ n`, and `0` otherwise. -/
theorem lemma2_nat_exp_sum_orthogonality (m : ℕ) (hm : 0 < m) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, eAdd (((k * n : ℕ) : ℝ) / (m : ℝ)) =
      ((if m ∣ n then (m : ℝ) else 0 : ℝ) : ℂ) := by
  have h := lemma2_exp_sum_orthogonality m hm (n : ℤ)
  have hcast : ∀ k : ℕ, (((k : ℤ) * (n : ℤ) : ℤ) : ℝ) = ((k * n : ℕ) : ℝ) := by
    intro k
    push_cast
    rfl
  simp_rw [hcast] at h
  rw [h]
  by_cases hd : m ∣ n
  · have hdz : (m : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hd
    simp [hd, hdz]
  · have hdz : ¬ (m : ℤ) ∣ (n : ℤ) := fun h' ↦ hd (Int.ofNat_dvd.mp h')
    simp [hd, hdz]

end Papers.arxiv_1407_7289
