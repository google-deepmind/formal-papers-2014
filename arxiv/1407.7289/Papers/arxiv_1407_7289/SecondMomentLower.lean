module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JinHua Fei, "Hardy-Littlewood Conjecture and
   Exceptional real Zero", arXiv:1407.7289 (v2), https://arxiv.org/abs/1407.7289. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1407_7289.GoldbachAdditive
public import Papers.arxiv_1407_7289.PrimeCountingAsymptotics

/-!
# Exponential Sum Second Moments: Exact Orthogonality Identity and First-Part Lower Bounds

Formalizes *The first part* of the proof of the main theorem in `arXiv:1407.7289v2`
(`main.tex`, lines 184–200): using Lemma 2 (orthogonality of additive
exponentials) and Lemma 1 (the Hardy–Littlewood Goldbach lower bound along multiples), the second
moment `∑_{k=1}^m (∑_{3 ≤ p ≤ x} e(pk / m))²` equals `m` times the count of odd prime pairs
`(p₁, p₂)` in `[3, x]²` with `m ∣ p₁ + p₂`, and is bounded below for `x ≥ m⁴` by
`m d x² / (4 φ(m) log² x) - d m² x / (2 φ(m) log² x)` (for odd `m = q`) and
`m d x² / (4 φ(m) log² x) - d m² x / (4 φ(m) log² x)` (for even `m`).

## Main declarations

- `Papers.«arxiv-1407.7289».primeExpSumSecondMoment`: second moment `∑_{k=1}^m E(x, m, k)²`.
- `Papers.«arxiv-1407.7289».primeExpSumSecondMoment_eq_natCast`: exact nonnegativity identity
  expressing the second moment as `m` times the count of prime pairs `(p₁, p₂)` with `m ∣ p₁ + p₂`.
- `Papers.«arxiv-1407.7289».first_part_lower_bound_odd` and
  `Papers.«arxiv-1407.7289».first_part_lower_bound_even`: First Part conditional lower bounds.

## Source correspondence

- `main.tex` (`arXiv:1407.7289v2`):
  - Lines 184–200 (`PROOF OF THEOREM`, *The first part*):
    `Papers.«arxiv-1407.7289».primeExpSumSecondMoment`,
    `Papers.«arxiv-1407.7289».primeExpSumSecondMoment_eq_natCast`,
    `Papers.«arxiv-1407.7289».first_part_lower_bound_odd`,
    `Papers.«arxiv-1407.7289».first_part_lower_bound_even`.
-/

public section

namespace Papers.arxiv_1407_7289

open Complex Finset Real

/-! ### Second moment of odd-prime exponential sums and conditional lower bounds -/

/-- The second moment `M₂(x, m) = ∑_{k=1}^m (∑_{3 ≤ p ≤ x} e(pk / m))²`. -/
noncomputable def primeExpSumSecondMoment (x : ℝ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 m, primeExpSum x m k ^ 2

/-- Definitional unfolding of `primeExpSumSecondMoment`. -/
theorem primeExpSumSecondMoment_def (x : ℝ) (m : ℕ) :
    primeExpSumSecondMoment x m = ∑ k ∈ Finset.Icc 1 m, primeExpSum x m k ^ 2 := by
  rfl

/-- Exact integer identity for the second moment: for `m ≥ 1`,
`M₂(x, m) = m * #{(p₁, p₂) : 3 ≤ p₁, p₂ ≤ x primes, m ∣ p₁ + p₂}`. -/
theorem primeExpSumSecondMoment_eq_natCast (x : ℝ) {m : ℕ} (hm : 0 < m) :
    primeExpSumSecondMoment x m =
      ((m * ((((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
          (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
          fun p ↦ m ∣ p.1 + p.2).card) : ℕ) : ℂ) := by
  let P := (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime
  have hsq : ∀ k ∈ Finset.Icc 1 m, primeExpSum x m k ^ 2 =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, eAdd (((k * (p₁ + p₂) : ℕ) : ℝ) / m) := by
    intro k _
    rw [primeExpSum_def, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [← eAdd_add, ← add_div]
    congr 1
    push_cast
    ring
  rw [primeExpSumSecondMoment_def, Finset.sum_congr rfl hsq, Finset.sum_comm]
  have hswap : (∑ p₁ ∈ P, ∑ k ∈ Finset.Icc 1 m, ∑ p₂ ∈ P,
      eAdd (((k * (p₁ + p₂) : ℕ) : ℝ) / m)) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ k ∈ Finset.Icc 1 m, eAdd (((k * (p₁ + p₂) : ℕ) : ℝ) / m) :=
    Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_comm
  rw [hswap]
  have horth : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
      (∑ k ∈ Finset.Icc 1 m, eAdd (((k * (p₁ + p₂) : ℕ) : ℝ) / m)) =
        ((if m ∣ p₁ + p₂ then (m : ℝ) else 0 : ℝ) : ℂ) :=
    fun p₁ _ p₂ _ ↦ lemma2_nat_exp_sum_orthogonality m hm (p₁ + p₂)
  rw [Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ horth p₁ hp₁ p₂ hp₂]
  have hreal : (∑ p₁ ∈ P, ∑ p₂ ∈ P, ((if m ∣ p₁ + p₂ then (m : ℝ) else 0 : ℝ) : ℂ)) =
      (((m : ℝ) * (((P ×ˢ P).filter fun p ↦ m ∣ p.1 + p.2).card : ℝ) : ℝ) : ℂ) := by
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    by_cases hd : m ∣ p₁ + p₂ <;> simp [hd]
  rw [hreal]
  push_cast
  rfl

private lemma sum_goldbachPrimePairCount_le_card_dvd {m M : ℕ} (hm : 0 < m) {x : ℝ}
    (hMx : (M : ℝ) * m ≤ x) :
    ∑ n ∈ Finset.Icc 1 M, Nat.goldbachPrimePairCount (n * m) ≤
      (((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
        (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
        fun p ↦ m ∣ p.1 + p.2).card := by
  let P := (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime
  let F : ℕ → Finset (ℕ × ℕ) := fun n ↦
    (Finset.Icc 3 (n * m) ×ˢ Finset.Icc 3 (n * m)).filter
      fun p ↦ p.1.Prime ∧ p.2.Prime ∧ p.1 + p.2 = n * m
  have hfloor : M * m ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hMx)
  have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint F := by
    intro n₁ _ n₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have heq₁ : p.1 + p.2 = n₁ * m := (Finset.mem_filter.mp hp₁).2.2.2
    have heq₂ : p.1 + p.2 = n₂ * m := (Finset.mem_filter.mp hp₂).2.2.2
    have hmul : n₁ * m = n₂ * m := heq₁.symm.trans heq₂
    exact hne (Nat.eq_of_mul_eq_mul_right hm hmul)
  have hsub : (Finset.Icc 1 M).biUnion F ⊆ (P ×ˢ P).filter (fun p ↦ m ∣ p.1 + p.2) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hpF⟩
    rcases Finset.mem_filter.mp hpF with ⟨hpI, hp1_pr, hp2_pr, hsum⟩
    rcases Finset.mem_product.mp hpI with ⟨hp1I, hp2I⟩
    rw [Finset.mem_Icc] at hn hp1I hp2I
    have hnm_le : n * m ≤ ⌊x⌋₊ := (Nat.mul_le_mul_right m hn.2).trans hfloor
    have hp1_le : p.1 ≤ ⌊x⌋₊ := by omega
    have hp2_le : p.2 ≤ ⌊x⌋₊ := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1I.1, hp1_le⟩, hp1_pr⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2I.1, hp2_le⟩, hp2_pr⟩⟩,
      ⟨n, by rw [hsum, mul_comm]⟩⟩
  have hcard_eq : ∀ n ∈ Finset.Icc 1 M, (F n).card = Nat.goldbachPrimePairCount (n * m) :=
    fun n _ ↦ (Nat.goldbachPrimePairCount_def (n * m)).symm
  rw [← Finset.sum_congr rfl hcard_eq, ← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

private lemma two_mul_sum_Icc_nat (M : ℕ) :
    2 * (∑ n ∈ Finset.Icc 1 M, (n : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

/-- Conditional lower bound on the odd-modulus second moment: assuming
`Nat.HardyLittlewoodGoldbachConjecture`, there exists `q₀ ≥ 3` such that for every odd `q ≥ q₀` and
every `x ≥ q⁴`,
`M₂(x, q).re ≥ (q * d * x²) / (4 * φ(q) * log² x) - (d * q² * x) / (2 * φ(q) * log² x)`. -/
theorem first_part_lower_bound_odd
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧ ∀ q : ℕ, Odd q → q₀ ≤ q → ∀ x : ℝ, (q : ℝ) ^ 4 ≤ x →
      ((q : ℝ) * Real.twinPrimeConstant * x ^ 2) / (4 * (q.totient : ℝ) * Real.log x ^ 2) -
        (Real.twinPrimeConstant * (q : ℝ) ^ 2 * x) / (2 * (q.totient : ℝ) * Real.log x ^ 2) ≤
        (primeExpSumSecondMoment x q).re := by
  obtain ⟨q₀, hq₀_3, hlem1⟩ := lemma1_odd_goldbach_lower_bound hHL
  refine ⟨q₀, hq₀_3, fun q hq_odd hq_ge x hx4 ↦ ?_⟩
  have hq3 : 3 ≤ q := hq₀_3.trans hq_ge
  have hq_pos : 0 < q := by omega
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hq_pos_r : (0 : ℝ) < q := by linarith
  have hq2_ge : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hq3_ge : (27 : ℝ) ≤ (q : ℝ) ^ 3 := by
    calc (27 : ℝ) = 9 * 3 := by norm_num
      _ ≤ (q : ℝ) ^ 2 * q := mul_le_mul hq2_ge hq_real (by positivity) (by positivity)
      _ = (q : ℝ) ^ 3 := by ring
  have hq4_ge : (81 : ℝ) ≤ (q : ℝ) ^ 4 := by
    calc (81 : ℝ) = 27 * 3 := by norm_num
      _ ≤ (q : ℝ) ^ 3 * q := mul_le_mul hq3_ge hq_real (by positivity) (by positivity)
      _ = (q : ℝ) ^ 4 := by ring
  have hx81 : (81 : ℝ) ≤ x := hq4_ge.trans hx4
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  let M : ℕ := ⌊x / (2 * q)⌋₊
  have hM_mul : (M : ℝ) * (2 * q) ≤ x :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
      (div_mul_cancel₀ x (by positivity))
  have hre_eq : (primeExpSumSecondMoment x q).re =
      (q : ℝ) * ((((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
        (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
        fun p ↦ q ∣ p.1 + p.2).card : ℝ) := by
    rw [primeExpSumSecondMoment_eq_natCast x hq_pos]
    push_cast
    simp
  have hcard_le : (∑ n ∈ Finset.Icc 1 M, (Nat.goldbachPrimePairCount (2 * n * q) : ℝ)) ≤
      ((((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
        (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
        fun p ↦ q ∣ p.1 + p.2).card : ℝ) := by
    have hmul_comm : ∀ n : ℕ, 2 * n * q = n * (2 * q) := fun n ↦ by ring
    have h2q_pos : 0 < 2 * q := by omega
    have hM_mul' : (M : ℝ) * ((2 * q : ℕ) : ℝ) ≤ x := by simpa using hM_mul
    have hsum_nat := sum_goldbachPrimePairCount_le_card_dvd h2q_pos hM_mul'
    have hcard_dvd : (((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
        (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
        fun p ↦ 2 * q ∣ p.1 + p.2).card ≤
        (((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
          (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
          fun p ↦ q ∣ p.1 + p.2).card :=
      Finset.card_le_card fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hdvd⟩
        exact Finset.mem_filter.mpr ⟨hpP, dvd_trans ⟨2, by ring⟩ hdvd⟩
    have htot_nat : ∑ n ∈ Finset.Icc 1 M, Nat.goldbachPrimePairCount (2 * n * q) ≤
        (((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
          (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
          fun p ↦ q ∣ p.1 + p.2).card := by
      simp_rw [hmul_comm]
      exact hsum_nat.trans hcard_dvd
    exact_mod_cast htot_nat
  have hterm_ge : ∀ n ∈ Finset.Icc 1 M,
      ((q : ℝ) / q.totient) * (2 * q * Real.twinPrimeConstant / Real.log x ^ 2) * (n : ℝ) ≤
        (Nat.goldbachPrimePairCount (2 * n * q) : ℝ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1
    have h2nq_le : (2 * n * q : ℝ) ≤ x := by
      have hnM : (n : ℝ) ≤ M := by exact_mod_cast hn.2
      calc (2 * n * q : ℝ) = (n : ℝ) * (2 * q) := by ring
        _ ≤ (M : ℝ) * (2 * q) := mul_le_mul_of_nonneg_right hnM (by positivity)
        _ ≤ x := hM_mul
    have h2nq_ge6 : (6 : ℝ) ≤ 2 * n * q := by
      have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    have hlog_pos : 0 < Real.log (2 * n * q) := Real.log_pos (by linarith)
    have hlog_le : Real.log (2 * n * q) ≤ Real.log x :=
      Real.log_le_log (by linarith) h2nq_le
    have hlog_sq : Real.log (2 * n * q) ^ 2 ≤ Real.log x ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 2
    have hinv_le : Real.twinPrimeConstant / Real.log x ^ 2 ≤
        Real.twinPrimeConstant / Real.log (2 * n * q) ^ 2 :=
      div_le_div_of_nonneg_left Real.twinPrimeConstant_pos.le (pow_pos hlog_pos 2) hlog_sq
    have hlem := hlem1 q hq_odd hq_ge n hn1
    have hrearr : ((q : ℝ) / q.totient) *
        (2 * q * Real.twinPrimeConstant / Real.log x ^ 2) * (n : ℝ) =
        ((q : ℝ) / q.totient) *
          (2 * (n : ℝ) * q * (Real.twinPrimeConstant / Real.log x ^ 2)) := by
      ring
    have hrearr2 : ((q : ℝ) / q.totient) *
        (2 * (n : ℝ) * q * Real.twinPrimeConstant / Real.log (2 * n * q) ^ 2) =
        ((q : ℝ) / q.totient) *
          (2 * (n : ℝ) * q * (Real.twinPrimeConstant / Real.log (2 * n * q) ^ 2)) := by
      ring
    rw [hrearr]
    rw [hrearr2] at hlem
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by positivity)).trans hlem
  have hsum_ge : ((q : ℝ) / q.totient) * (q * Real.twinPrimeConstant / Real.log x ^ 2) *
      ((M : ℝ) * ((M : ℝ) + 1)) ≤
      ∑ n ∈ Finset.Icc 1 M, (Nat.goldbachPrimePairCount (2 * n * q) : ℝ) := by
    have h1 := Finset.sum_le_sum hterm_ge
    rw [← Finset.mul_sum] at h1
    have h2 : ((q : ℝ) / q.totient) * (2 * q * Real.twinPrimeConstant / Real.log x ^ 2) *
        (∑ n ∈ Finset.Icc 1 M, (n : ℝ)) =
        ((q : ℝ) / q.totient) * (q * Real.twinPrimeConstant / Real.log x ^ 2) *
          (2 * ∑ n ∈ Finset.Icc 1 M, (n : ℝ)) := by
      ring
    rw [h2, two_mul_sum_Icc_nat M] at h1
    exact h1
  have hM_prod : x ^ 2 / (4 * (q : ℝ) ^ 2) - x / (2 * q) ≤ (M : ℝ) * ((M : ℝ) + 1) := by
    have hxq_ge : (4 : ℝ) ≤ x / (2 * q) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hlt1 : x / (2 * q) - 1 < (M : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (x / (2 * q)))
    have hlt2 : x / (2 * q) < (M : ℝ) + 1 := Nat.lt_floor_add_one (x / (2 * q))
    have hmul : (x / (2 * q) - 1) * (x / (2 * q)) ≤ (M : ℝ) * ((M : ℝ) + 1) :=
      mul_le_mul hlt1.le hlt2.le (by linarith) (by linarith)
    have hid : (x / (2 * q) - 1) * (x / (2 * q)) = x ^ 2 / (4 * (q : ℝ) ^ 2) - x / (2 * q) := by
      field_simp
      ring
    linarith
  have hcoef_nn :
      0 ≤ (q : ℝ) * (((q : ℝ) / q.totient) * (q * Real.twinPrimeConstant / Real.log x ^ 2)) :=
    mul_nonneg hq_pos_r.le
      (mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hq_pos_r.le Real.twinPrimeConstant_pos.le) (by positivity)))
  have hfinal :
      (q : ℝ) * (((q : ℝ) / q.totient) * (q * Real.twinPrimeConstant / Real.log x ^ 2)) *
        (x ^ 2 / (4 * (q : ℝ) ^ 2) - x / (2 * q)) ≤ (primeExpSumSecondMoment x q).re := by
    rw [hre_eq]
    calc (q : ℝ) * (((q : ℝ) / q.totient) * (q * Real.twinPrimeConstant / Real.log x ^ 2)) *
          (x ^ 2 / (4 * (q : ℝ) ^ 2) - x / (2 * q))
        ≤ (q : ℝ) * (((q : ℝ) / q.totient) * (q * Real.twinPrimeConstant / Real.log x ^ 2)) *
            ((M : ℝ) * ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left hM_prod hcoef_nn
      _ = (q : ℝ) * (((q : ℝ) / q.totient) * (q * Real.twinPrimeConstant / Real.log x ^ 2) *
            ((M : ℝ) * ((M : ℝ) + 1))) := by ring
      _ ≤ (q : ℝ) * ∑ n ∈ Finset.Icc 1 M, (Nat.goldbachPrimePairCount (2 * n * q) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_ge hq_pos_r.le
      _ ≤ (q : ℝ) * ((((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
            (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
            fun p ↦ q ∣ p.1 + p.2).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_le hq_pos_r.le
  have halg :
      (q : ℝ) * (((q : ℝ) / q.totient) * (q * Real.twinPrimeConstant / Real.log x ^ 2)) *
        (x ^ 2 / (4 * (q : ℝ) ^ 2) - x / (2 * q)) =
        ((q : ℝ) * Real.twinPrimeConstant * x ^ 2) / (4 * (q.totient : ℝ) * Real.log x ^ 2) -
          (Real.twinPrimeConstant * (q : ℝ) ^ 2 * x) /
            (2 * (q.totient : ℝ) * Real.log x ^ 2) := by
    field_simp
  linarith

/-- Conditional lower bound on the even-modulus second moment: assuming
`Nat.HardyLittlewoodGoldbachConjecture`, there exists `m₀ ≥ 4` such that for every even `m ≥ m₀`
and every `x ≥ m⁴`,
`M₂(x, m).re ≥ (m * d * x²) / (4 * φ(m) * log² x) - (d * m² * x) / (4 * φ(m) * log² x)`. -/
theorem first_part_lower_bound_even
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ m₀ : ℕ, 4 ≤ m₀ ∧ ∀ m : ℕ, Even m → m₀ ≤ m → ∀ x : ℝ, (m : ℝ) ^ 4 ≤ x →
      ((m : ℝ) * Real.twinPrimeConstant * x ^ 2) / (4 * (m.totient : ℝ) * Real.log x ^ 2) -
        (Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) / (4 * (m.totient : ℝ) * Real.log x ^ 2) ≤
        (primeExpSumSecondMoment x m).re := by
  obtain ⟨m₀, hm₀_4, hlem1⟩ := lemma1_even_goldbach_lower_bound hHL
  refine ⟨m₀, hm₀_4, fun m hm_even hm_ge x hx4 ↦ ?_⟩
  have hm4 : 4 ≤ m := hm₀_4.trans hm_ge
  have hm_pos : 0 < m := by omega
  have hm_real : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hm_pos_r : (0 : ℝ) < m := by linarith
  have hm2_ge : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hm3_ge : (64 : ℝ) ≤ (m : ℝ) ^ 3 := by
    calc (64 : ℝ) = 16 * 4 := by norm_num
      _ ≤ (m : ℝ) ^ 2 * m := mul_le_mul hm2_ge hm_real (by positivity) (by positivity)
      _ = (m : ℝ) ^ 3 := by ring
  have hm4_ge : (256 : ℝ) ≤ (m : ℝ) ^ 4 := by
    calc (256 : ℝ) = 64 * 4 := by norm_num
      _ ≤ (m : ℝ) ^ 3 * m := mul_le_mul hm3_ge hm_real (by positivity) (by positivity)
      _ = (m : ℝ) ^ 4 := by ring
  have hx256 : (256 : ℝ) ≤ x := hm4_ge.trans hx4
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
  let M : ℕ := ⌊x / m⌋₊
  have hM_mul : (M : ℝ) * m ≤ x :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
      (div_mul_cancel₀ x hm_pos_r.ne')
  have hre_eq : (primeExpSumSecondMoment x m).re =
      (m : ℝ) * ((((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
        (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
        fun p ↦ m ∣ p.1 + p.2).card : ℝ) := by
    rw [primeExpSumSecondMoment_eq_natCast x hm_pos]
    push_cast
    simp
  have hcard_le : (∑ n ∈ Finset.Icc 1 M, (Nat.goldbachPrimePairCount (n * m) : ℝ)) ≤
      ((((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
        (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
        fun p ↦ m ∣ p.1 + p.2).card : ℝ) := by
    exact_mod_cast sum_goldbachPrimePairCount_le_card_dvd hm_pos hM_mul
  have hterm_ge : ∀ n ∈ Finset.Icc 1 M,
      (1 / 2 : ℝ) * ((m : ℝ) / m.totient) * ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2) *
          (n : ℝ) ≤
        (Nat.goldbachPrimePairCount (n * m) : ℝ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1
    have hnm_le : (n * m : ℝ) ≤ x := by
      have hnM : (n : ℝ) ≤ M := by exact_mod_cast hn.2
      calc (n * m : ℝ) ≤ (M : ℝ) * m := mul_le_mul_of_nonneg_right hnM hm_pos_r.le
        _ ≤ x := hM_mul
    have hnm_ge4 : (4 : ℝ) ≤ n * m := by
      have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    have hlog_pos : 0 < Real.log (n * m) := Real.log_pos (by linarith)
    have hlog_le : Real.log (n * m) ≤ Real.log x := Real.log_le_log (by linarith) hnm_le
    have hlog_sq : Real.log (n * m) ^ 2 ≤ Real.log x ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 2
    have hinv_le : Real.twinPrimeConstant / Real.log x ^ 2 ≤
        Real.twinPrimeConstant / Real.log (n * m) ^ 2 :=
      div_le_div_of_nonneg_left Real.twinPrimeConstant_pos.le (pow_pos hlog_pos 2) hlog_sq
    have hlem := hlem1 m hm_even hm_ge n hn1
    have hrearr : (1 / 2 : ℝ) * ((m : ℝ) / m.totient) *
        ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2) * (n : ℝ) =
        (1 / 2 : ℝ) * ((m : ℝ) / m.totient) *
          ((n : ℝ) * m * (Real.twinPrimeConstant / Real.log x ^ 2)) := by
      ring
    have hrearr2 : (1 / 2 : ℝ) * ((m : ℝ) / m.totient) *
        ((n : ℝ) * m * Real.twinPrimeConstant / Real.log (n * m) ^ 2) =
        (1 / 2 : ℝ) * ((m : ℝ) / m.totient) *
          ((n : ℝ) * m * (Real.twinPrimeConstant / Real.log (n * m) ^ 2)) := by
      ring
    rw [hrearr]
    rw [hrearr2] at hlem
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by positivity)).trans hlem
  have hsum_ge : (1 / 4 : ℝ) * ((m : ℝ) / m.totient) *
      ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2) * ((M : ℝ) * ((M : ℝ) + 1)) ≤
      ∑ n ∈ Finset.Icc 1 M, (Nat.goldbachPrimePairCount (n * m) : ℝ) := by
    have h1 := Finset.sum_le_sum hterm_ge
    rw [← Finset.mul_sum] at h1
    have h2 : (1 / 2 : ℝ) * ((m : ℝ) / m.totient) *
        ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2) * (∑ n ∈ Finset.Icc 1 M, (n : ℝ)) =
        (1 / 4 : ℝ) * ((m : ℝ) / m.totient) *
          ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2) *
          (2 * ∑ n ∈ Finset.Icc 1 M, (n : ℝ)) := by
      ring
    rw [h2, two_mul_sum_Icc_nat M] at h1
    exact h1
  have hM_prod : x ^ 2 / (m : ℝ) ^ 2 - x / m ≤ (M : ℝ) * ((M : ℝ) + 1) := by
    have hxm_ge : (4 : ℝ) ≤ x / m := by
      rw [le_div_iff₀ hm_pos_r]
      nlinarith
    have hlt1 : x / m - 1 < (M : ℝ) := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (x / m))
    have hlt2 : x / m < (M : ℝ) + 1 := Nat.lt_floor_add_one (x / m)
    have hmul : (x / m - 1) * (x / m) ≤ (M : ℝ) * ((M : ℝ) + 1) :=
      mul_le_mul hlt1.le hlt2.le (by linarith) (by linarith)
    have hid : (x / m - 1) * (x / m) = x ^ 2 / (m : ℝ) ^ 2 - x / m := by
      field_simp
    linarith
  have hcoef_nn : 0 ≤ (m : ℝ) * ((1 / 4 : ℝ) * ((m : ℝ) / m.totient) *
      ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2)) :=
    mul_nonneg hm_pos_r.le
      (mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg hm_pos_r.le Real.twinPrimeConstant_pos.le) (by positivity)))
  have hfinal : (m : ℝ) * ((1 / 4 : ℝ) * ((m : ℝ) / m.totient) *
      ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2)) *
      (x ^ 2 / (m : ℝ) ^ 2 - x / m) ≤ (primeExpSumSecondMoment x m).re := by
    rw [hre_eq]
    calc (m : ℝ) * ((1 / 4 : ℝ) * ((m : ℝ) / m.totient) *
          ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2)) * (x ^ 2 / (m : ℝ) ^ 2 - x / m)
        ≤ (m : ℝ) * ((1 / 4 : ℝ) * ((m : ℝ) / m.totient) *
            ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2)) * ((M : ℝ) * ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hM_prod hcoef_nn
      _ = (m : ℝ) * ((1 / 4 : ℝ) * ((m : ℝ) / m.totient) *
            ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2) *
              ((M : ℝ) * ((M : ℝ) + 1))) := by ring
      _ ≤ (m : ℝ) * ∑ n ∈ Finset.Icc 1 M, (Nat.goldbachPrimePairCount (n * m) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_ge hm_pos_r.le
      _ ≤ (m : ℝ) * ((((Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime ×ˢ
            (Finset.Icc 3 ⌊x⌋₊).filter Nat.Prime).filter
            fun p ↦ m ∣ p.1 + p.2).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard_le hm_pos_r.le
  have halg : (m : ℝ) * ((1 / 4 : ℝ) * ((m : ℝ) / m.totient) *
      ((m : ℝ) * Real.twinPrimeConstant / Real.log x ^ 2)) * (x ^ 2 / (m : ℝ) ^ 2 - x / m) =
      ((m : ℝ) * Real.twinPrimeConstant * x ^ 2) / (4 * (m.totient : ℝ) * Real.log x ^ 2) -
        (Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) / (4 * (m.totient : ℝ) * Real.log x ^ 2) := by
    field_simp
  linarith

end Papers.arxiv_1407_7289
