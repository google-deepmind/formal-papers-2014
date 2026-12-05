module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v1, https://arxiv.org/abs/1407.3343v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.FockQDifference
public import Papers.arxiv_1407_3343.StaircaseIdentities
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic

/-!
# Word Generalized $q$-Bell Polynomials, Classical Dobinsky Formula, and Addition Identities

This module formalizes the word generalized $q$-Bell polynomials
$B^{\mathbf{r}, \mathbf{s}}_{s,h,q}[x]$ and numbers $B^{\mathbf{r}, \mathbf{s}}_{s,h,q}$, the
classical Dobinsky formula in formal power series and over $\mathbb{R}$, and the generalized
$q$-Bell polynomial addition, recurrence, and repaired $q$-Spivey identities
(Corollary 19) from Section 4 of Corcino, Celeste, and Gonzales (`arXiv:1407.3343v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1407_3343.wordGenQBellPoly`, `Papers.arxiv_1407_3343.wordGenQBell`: word
  generalized $q$-Bell polynomials $B^{\mathbf{r}, \mathbf{s}}_{s,h,q}[x]$ and numbers
  $B^{\mathbf{r}, \mathbf{s}}_{s,h,q}$, boundary reduction, `Finset.Icc` support form,
  specialization to `genQBellPoly` / `genQBell`, and ring-homomorphism functoriality.
- `Papers.arxiv_1407_3343.dobinsky_bellPoly_powerSeries`,
  `Papers.arxiv_1407_3343.dobinsky_bellPoly_powerSeries_field`,
  `Papers.arxiv_1407_3343.summable_norm_pow_mul_pow_div_factorial`,
  `Papers.arxiv_1407_3343.summable_pow_mul_pow_div_factorial`,
  `Papers.arxiv_1407_3343.dobinsky_bellPoly_real`,
  `Papers.arxiv_1407_3343.dobinsky_bell_real`: classical Dobinsky formula in
  `PowerSeries R` and over $\mathbb{R}$.
- `Papers.arxiv_1407_3343.genQBellPoly_add`, `Papers.arxiv_1407_3343.genQBellPoly_add_signed`,
  `Papers.arxiv_1407_3343.genQBellPoly_bsum`,
  `Papers.arxiv_1407_3343.genQBellPoly_bsum_zero_counterexample`,
  `Papers.arxiv_1407_3343.genQBellPoly_zero_one_spivey`,
  `Papers.arxiv_1407_3343.genQBell_zero_one_spivey`,
  `Papers.arxiv_1407_3343.qSpivey_literal_Bq0_counterexample`,
  `Papers.arxiv_1407_3343.qSpivey_literal_Bqsh_counterexample`:
  polynomial addition and staircase recurrences, $n = 0$ counterexample, repaired $q$-Spivey
  identities at $(s, h) = (0, 1)$, and refutations of the literal printed $S_{s,h,q}[m, j]$ form.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v1`), Section 4:
  - Word generalized $q$-Bell polynomials and numbers (lines 402--408).
  - Classical Dobinsky formula (lines 410--412).
  - Corollary 19 (lines 524--535).

## Formalization Notes

- In Corollary 19 (`main.tex:524-535`), the first recurrence prints $B_q[n+m; x]$
  and $B_q[r; x]$ in place of $B_{s,h,q}[n+m; x]$ and $B_{s,h,q}[r; x]$, the specialized
  recurrence requires $1 \le n$ (failing at $n = 0$: `genQBellPoly_bsum_zero_counterexample`),
  and the $q$-Spivey identity on line 533 writes $S_{s,h,q}[m, j]$ instead of
  $S_{0,1,q}[m, j] = S_q[m, j]$ (which fails under both $B_q = B_{0,1,q}$ at
  $(s, h, q, n, m) = (2, 1, 1, 0, 3)$ where $5 \neq 7$ and $B_q = B_{s,h,q}$ at
  $(s, h, q, n, m) = (2, 2, 1, 1, 1)$ where $3 \neq 2$, repaired at $s = 0, h = 1$ in
  `genQBell_zero_one_spivey` and `genQBellPoly_zero_one_spivey`).
-/

public section

namespace Papers.arxiv_1407_3343

section WordGenQBell

private lemma rookNumber_nil_zero_commRing {R : Type*} [CommRing R] (s : ℕ) (h q : R) :
    rookNumber (boardOfWord []) s h q 0 = 1 := by
  have hev := word_eval_eq_sum_rookNumber (isQBosonPair_qBosonAlgebra R s h q) []
  simp only [WordStep.eval_nil, List.count_nil, Nat.zero_add, Finset.range_one,
    Finset.sum_singleton, zero_mul, Nat.sub_self, pow_zero, mul_one] at hev
  have hnf : (∑ k ∈ Finset.range (0 + 1),
      (fun _ ↦ rookNumber (boardOfWord []) s h q 0 - 1) k •
        (qBosonV R s h q ^ (0 : ℕ) * qBosonU R s h q ^ k)) = 0 := by
    rw [Finset.sum_range_one, pow_zero, pow_zero, one_mul, sub_smul, one_smul, ← hev, sub_self]
  exact sub_eq_zero.mp
    ((normalForm_eq_zero_iff (R := R) (s := s) (h := h) (q := q) (N := 0) (f := fun _ ↦ 0)).mp
      hnf 0 le_rfl)

private lemma map_rookNumber_boardOfWord {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (w : List WordStep) (s : ℕ) (h q : R) (m : ℕ) :
    f (rookNumber (boardOfWord w) s h q m) = rookNumber (boardOfWord w) s (f h) (f q) m := by
  induction w generalizing m with
  | nil =>
    cases m with
    | zero => simp [rookNumber_nil_zero_commRing]
    | succ m' =>
      rw [rookNumber_eq_zero_of_numCols_lt _ _ _ _ (by rw [boardOfWord_numCols]; simp),
        rookNumber_eq_zero_of_numCols_lt _ _ _ _ (by rw [boardOfWord_numCols]; simp), map_zero]
  | cons x w ih =>
    cases x with
    | V => simpa [boardOfWord_V_cons] using ih m
    | U =>
      rw [boardOfWord_U_cons]
      cases m with
      | zero => simp [rookNumber_cons_zero, ih 0]
      | succ m' => simp [rookNumber_cons_succ, QAnalogue.map_qInt, ih (m' + 1), ih m']

/-- Every commutative ring homomorphism preserves `wordGenQStirling`. -/
theorem map_wordGenQStirling {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) (k : ℕ) :
    f (wordGenQStirling r_vec s_vec n s h q k) =
      wordGenQStirling r_vec s_vec n s (f h) (f q) k := by
  rcases le_or_gt k (∑ i ∈ Finset.range n, s_vec i) with hk | hk
  · rw [wordGenQStirling_eq_rookNumber _ _ n s h q hk,
      wordGenQStirling_eq_rookNumber _ _ n s (f h) (f q) hk, map_rookNumber_boardOfWord]
  · rw [wordGenQStirling_eq_zero_of_gt _ _ n s h q hk,
      wordGenQStirling_eq_zero_of_gt _ _ n s (f h) (f q) hk, map_zero]

/-- Word generalized $q$-Bell polynomial
$B^{\mathbf{r}, \mathbf{s}}_{s,h,q}[x] = \sum_{k = 0}^{|\mathbf{s}|}
S^{\mathbf{r}, \mathbf{s}}_{s,h,q}[k] x^k$ over a commutative ring `R`. -/
noncomputable def wordGenQBellPoly {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q x : R) : R :=
  ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
    wordGenQStirling r_vec s_vec n s h q k * x ^ k

/-- Unapplied unfolding of `wordGenQBellPoly`. -/
lemma wordGenQBellPoly_def {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) :
    wordGenQBellPoly r_vec s_vec n s h q = fun x ↦
      ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        wordGenQStirling r_vec s_vec n s h q k * x ^ k := by
  rfl

/-- Pointwise evaluation of `wordGenQBellPoly`. -/
lemma wordGenQBellPoly_apply {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q x : R) :
    wordGenQBellPoly r_vec s_vec n s h q x =
      ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        wordGenQStirling r_vec s_vec n s h q k * x ^ k := by
  rfl

/-- Base evaluation of `wordGenQBellPoly` at `n = 0`. -/
@[simp, grind =]
theorem wordGenQBellPoly_zero {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (s : ℕ) (h q x : R) :
    wordGenQBellPoly r_vec s_vec 0 s h q x = 1 := by
  rw [wordGenQBellPoly_apply, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    wordGenQStirling_eq_rookNumber _ _ 0 s h q (by simp)]
  simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, wordH_zero]
  exact rookNumber_nil_zero_commRing s h q

/-- Restricted-support evaluation of `wordGenQBellPoly` over `Finset.Icc (s_vec 0) |s|` when
`1 ≤ n`. -/
theorem wordGenQBellPoly_eq_sum_Icc {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (h q x : R) :
    wordGenQBellPoly r_vec s_vec n s h q x =
      ∑ k ∈ Finset.Icc (s_vec 0) (∑ i ∈ Finset.range n, s_vec i),
        wordGenQStirling r_vec s_vec n s h q k * x ^ k := by
  rw [wordGenQBellPoly_apply]
  symm
  refine Finset.sum_subset
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
    fun k hk hnot ↦ ?_
  have hkle : k ≤ ∑ i ∈ Finset.range n, s_vec i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hklt : k < s_vec 0 := by
    by_contra! hge
    exact hnot (Finset.mem_Icc.mpr ⟨hge, hkle⟩)
  rw [wordGenQStirling_eq_zero_of_lt_first r_vec s_vec hn s h q hklt, zero_mul]

/-- Specialization of `wordGenQBellPoly` at constant unit exponent vectors to `genQBellPoly`. -/
@[simp, grind =]
theorem wordGenQBellPoly_ones_eq {R : Type*} [CommRing R]
    (n s : ℕ) (h q x : R) :
    wordGenQBellPoly (fun _ ↦ 1) (fun _ ↦ 1) n s h q x = genQBellPoly s h q n x := by
  rw [wordGenQBellPoly_apply, genQBellPoly_def]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wordGenQStirling_ones_eq_genQStirlingSecond]

/-- Every commutative ring homomorphism preserves `wordGenQBellPoly`. -/
theorem map_wordGenQBellPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q x : R) :
    f (wordGenQBellPoly r_vec s_vec n s h q x) =
      wordGenQBellPoly r_vec s_vec n s (f h) (f q) (f x) := by
  simp only [wordGenQBellPoly_apply, map_sum, map_mul, map_pow, map_wordGenQStirling]

/-- Word generalized $q$-Bell number $B^{\mathbf{r}, \mathbf{s}}_{s,h,q} =
B^{\mathbf{r}, \mathbf{s}}_{s,h,q}[1]$ over a commutative ring `R`. -/
noncomputable def wordGenQBell {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) : R :=
  wordGenQBellPoly r_vec s_vec n s h q 1

/-- Unfolding of `wordGenQBell` as `wordGenQBellPoly` evaluated at `1`. -/
lemma wordGenQBell_def {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) :
    wordGenQBell r_vec s_vec n s h q = wordGenQBellPoly r_vec s_vec n s h q 1 := by
  rfl

/-- Base evaluation of `wordGenQBell` at `n = 0`. -/
@[simp, grind =]
theorem wordGenQBell_zero {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (s : ℕ) (h q : R) :
    wordGenQBell r_vec s_vec 0 s h q = 1 := by
  rw [wordGenQBell_def, wordGenQBellPoly_zero]

/-- Sum representation of `wordGenQBell` over `0 ≤ k ≤ |s|`. -/
theorem wordGenQBell_eq_sum {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) :
    wordGenQBell r_vec s_vec n s h q =
      ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        wordGenQStirling r_vec s_vec n s h q k := by
  simp [wordGenQBell_def, wordGenQBellPoly_apply]

/-- Restricted-support evaluation of `wordGenQBell` over `Finset.Icc (s_vec 0) |s|` when
`1 ≤ n`. -/
theorem wordGenQBell_eq_sum_Icc {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (h q : R) :
    wordGenQBell r_vec s_vec n s h q =
      ∑ k ∈ Finset.Icc (s_vec 0) (∑ i ∈ Finset.range n, s_vec i),
        wordGenQStirling r_vec s_vec n s h q k := by
  simpa [wordGenQBell_def] using wordGenQBellPoly_eq_sum_Icc r_vec s_vec hn s h q 1

/-- Specialization of `wordGenQBell` at constant unit exponent vectors to `genQBell`. -/
@[simp, grind =]
theorem wordGenQBell_ones_eq {R : Type*} [CommRing R]
    (n s : ℕ) (h q : R) :
    wordGenQBell (fun _ ↦ 1) (fun _ ↦ 1) n s h q = genQBell s h q n := by
  rw [wordGenQBell_def, wordGenQBellPoly_ones_eq, genQBell_def]

/-- Every commutative ring homomorphism preserves `wordGenQBell`. -/
theorem map_wordGenQBell {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) :
    f (wordGenQBell r_vec s_vec n s h q) = wordGenQBell r_vec s_vec n s (f h) (f q) := by
  simpa [wordGenQBell_def] using map_wordGenQBellPoly f r_vec s_vec n s h q 1

end WordGenQBell

section ClassicalDobinsky

/-- Formal power-series version of the classical Dobinsky formula over any commutative
$\mathbb{Q}$-algebra `R`. -/
theorem dobinsky_bellPoly_powerSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    (PowerSeries.mk fun j ↦ (-1 : R) ^ j * algebraMap ℚ R ((Nat.factorial j : ℚ)⁻¹) * x ^ j) *
        (PowerSeries.mk fun j ↦ (j : R) ^ n * algebraMap ℚ R ((Nat.factorial j : ℚ)⁻¹) * x ^ j) =
      PowerSeries.mk fun k ↦ (Nat.stirlingSecond n k : R) * x ^ k := by
  ext k
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
  simp only [PowerSeries.coeff_mk]
  have hrat : (∑ j ∈ Finset.range (k + 1),
      ((-1 : ℚ) ^ (k - j) * (Nat.factorial (k - j) : ℚ)⁻¹) *
        ((j : ℚ) ^ n * (Nat.factorial j : ℚ)⁻¹)) =
      (Nat.stirlingSecond n k : ℚ) := by
    have hq := qFactorial_mul_genQStirlingSecond_zero (1 : ℚ) (1 : ℚ) n k
    simp only [QAnalogue.qFactorial_one_left, genQStirlingSecond_zero_one_one, one_pow, one_mul,
      mul_one, QAnalogue.qBinom_one_left, QAnalogue.qInt_one_left] at hq
    have hkf : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [mul_comm] at hq
    replace hq := (eq_div_iff hkf).mpr hq
    have hsum : (∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j : ℚ) ^ n) / (Nat.factorial k : ℚ) =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k - j) * (Nat.factorial (k - j) : ℚ)⁻¹) *
            ((j : ℚ) ^ n * (Nat.factorial j : ℚ)⁻¹) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfac := Nat.choose_mul_factorial_mul_factorial hj_le
      have hfac_q : (k.choose j : ℚ) * (Nat.factorial j : ℚ) * (Nat.factorial (k - j) : ℚ) =
          (Nat.factorial k : ℚ) := by
        exact_mod_cast hfac
      have hjf : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hkjf : (Nat.factorial (k - j) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
      field_simp [hkf, hjf, hkjf]
      rw [← hfac_q]
      ring
    rw [← hsum]
    exact hq.symm
  have hmap := congrArg (fun r : ℚ ↦ algebraMap ℚ R r * x ^ k) hrat
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, Finset.sum_mul] at hmap
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hmap
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - 1 - j = k - j := by omega
  have hsub2 : k - (k - j) = j := Nat.sub_sub_self hj_le
  rw [hsub, hsub2]
  have hx : x ^ (k - j) * x ^ j = x ^ k := by rw [← pow_add, Nat.sub_add_cancel hj_le]
  calc ((-1 : R) ^ (k - j) * algebraMap ℚ R (Nat.factorial (k - j) : ℚ)⁻¹ * x ^ (k - j)) *
          ((j : R) ^ n * algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹ * x ^ j)
      = ((-1 : R) ^ (k - j) * algebraMap ℚ R (Nat.factorial (k - j) : ℚ)⁻¹) *
          ((j : R) ^ n * algebraMap ℚ R (Nat.factorial j : ℚ)⁻¹) * (x ^ (k - j) * x ^ j) := by
          ring
    _ = _ := by rw [hx]

/-- Field-level specialization of `dobinsky_bellPoly_powerSeries` using `(j ! : K)⁻¹` directly
over any `[Field K] [CharZero K]`. -/
theorem dobinsky_bellPoly_powerSeries_field {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    (PowerSeries.mk fun j ↦ (-1 : K) ^ j * (Nat.factorial j : K)⁻¹ * x ^ j) *
        (PowerSeries.mk fun j ↦ (j : K) ^ n * (Nat.factorial j : K)⁻¹ * x ^ j) =
      PowerSeries.mk fun k ↦ (Nat.stirlingSecond n k : K) * x ^ k := by
  have h := dobinsky_bellPoly_powerSeries (R := K) n x
  simpa only [map_inv₀, map_natCast] using h

/-- Norm summability of `j ^ n * (x ^ j / j !)` over `ℝ` for every `n : ℕ` and `x : ℝ`. -/
theorem summable_norm_pow_mul_pow_div_factorial (n : ℕ) (x : ℝ) :
    Summable fun j : ℕ ↦ ‖(j : ℝ) ^ n * (x ^ j / (Nat.factorial j : ℝ))‖ := by
  let f : ℕ → ℝ := fun j ↦ (j : ℝ) ^ n * (|x| ^ j / (Nat.factorial j : ℝ))
  have hf_eq : (fun j : ℕ ↦ ‖(j : ℝ) ^ n * (x ^ j / (Nat.factorial j : ℝ))‖) = f := by
    ext j
    simp [f, Real.norm_eq_abs]
  rw [hf_eq]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 ^ n * |x| * 2)
  let M : ℕ := max 1 N
  have hM_bound : 2 ^ n * |x| * 2 ≤ (M : ℝ) := by
    have : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right 1 N)
    linarith
  have hf_step : ∀ k : ℕ, f (M + (k + 1)) ≤ (1 / 2 : ℝ) * f (M + k) := by
    intro k
    have hm1 : 1 ≤ M + k := le_trans (le_max_left 1 N) (Nat.le_add_right M k)
    have hpow_le : ((M + k + 1 : ℕ) : ℝ) ^ n ≤ (2 : ℝ) ^ n * ((M + k : ℕ) : ℝ) ^ n := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have h1 : (1 : ℝ) ≤ (M : ℝ) + (k : ℝ) := by exact_mod_cast hm1
      push_cast
      linarith
    have hratio : ((M + k + 1 : ℕ) : ℝ) ^ n * |x| / ((M + k + 1 : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * ((M + k : ℕ) : ℝ) ^ n := by
      have hden_pos : (0 : ℝ) < ((M + k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hden_pos]
      have hM_le : (M : ℝ) ≤ ((M + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M ≤ M + k + 1)
      have h1 : ((M + k + 1 : ℕ) : ℝ) ^ n * |x| ≤
          ((M + k : ℕ) : ℝ) ^ n * (2 ^ n * |x|) := by
        calc ((M + k + 1 : ℕ) : ℝ) ^ n * |x|
            ≤ (2 ^ n * ((M + k : ℕ) : ℝ) ^ n) * |x| :=
              mul_le_mul_of_nonneg_right hpow_le (abs_nonneg x)
          _ = ((M + k : ℕ) : ℝ) ^ n * (2 ^ n * |x|) := by ring
      have h2 : ((M + k : ℕ) : ℝ) ^ n * (2 ^ n * |x|) ≤
          (1 / 2 : ℝ) * ((M + k : ℕ) : ℝ) ^ n * ((M + k + 1 : ℕ) : ℝ) := by
        have h2a : 2 ^ n * |x| ≤ (1 / 2 : ℝ) * ((M + k + 1 : ℕ) : ℝ) := by linarith
        calc ((M + k : ℕ) : ℝ) ^ n * (2 ^ n * |x|)
            ≤ ((M + k : ℕ) : ℝ) ^ n * ((1 / 2 : ℝ) * ((M + k + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left h2a (by positivity)
          _ = _ := by ring
      exact h1.trans h2
    have hfac_succ : (Nat.factorial (M + (k + 1)) : ℝ) =
        ((M + k + 1 : ℕ) : ℝ) * (Nat.factorial (M + k) : ℝ) := by
      rw [show M + (k + 1) = (M + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    simp only [f]
    rw [hfac_succ, show M + (k + 1) = M + k + 1 by omega, pow_succ]
    calc ((M + k + 1 : ℕ) : ℝ) ^ n * ((|x| ^ (M + k) * |x|) /
            (((M + k + 1 : ℕ) : ℝ) * (Nat.factorial (M + k) : ℝ)))
        = (((M + k + 1 : ℕ) : ℝ) ^ n * |x| / ((M + k + 1 : ℕ) : ℝ)) *
            (|x| ^ (M + k) / (Nat.factorial (M + k) : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * ((M + k : ℕ) : ℝ) ^ n) *
            (|x| ^ (M + k) / (Nat.factorial (M + k) : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (1 / 2 : ℝ) *
            (((M + k : ℕ) : ℝ) ^ n * (|x| ^ (M + k) / (Nat.factorial (M + k) : ℝ))) := by ring
  have hf_bound : ∀ k : ℕ, f (M + k) ≤ f M * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      calc f (M + (k + 1)) ≤ (1 / 2 : ℝ) * f (M + k) := hf_step k
        _ ≤ (1 / 2 : ℝ) * (f M * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = f M * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by ring
  have hsum_tail : Summable (fun k : ℕ ↦ f (k + M)) := by
    have hsum' : Summable (fun k : ℕ ↦ f (M + k)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by dsimp only [f]; positivity) hf_bound ?_
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (f M)
    simpa only [add_comm M] using hsum'
  exact (summable_nat_add_iff M).mp hsum_tail

/-- Summability of `j ^ n * (x ^ j / j !)` over `ℝ` for every `n : ℕ` and `x : ℝ`. -/
theorem summable_pow_mul_pow_div_factorial (n : ℕ) (x : ℝ) :
    Summable fun j : ℕ ↦ (j : ℝ) ^ n * (x ^ j / (Nat.factorial j : ℝ)) :=
  (summable_norm_pow_mul_pow_div_factorial n x).of_norm

/-- Classical Dobinsky formula over `ℝ`:
`B_n(x) = e^{-x} ∑_{j=0}^∞ j^n x^j / j!`. -/
theorem dobinsky_bellPoly_real (n : ℕ) (x : ℝ) :
    genQBellPoly 0 (1 : ℝ) (1 : ℝ) n x =
      (Real.exp x)⁻¹ * ∑' j : ℕ, (j : ℝ) ^ n * (x ^ j / (Nat.factorial j : ℝ)) := by
  let a : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (Nat.factorial j : ℝ)⁻¹ * x ^ j
  let b : ℕ → ℝ := fun j ↦ (j : ℝ) ^ n * (x ^ j / (Nat.factorial j : ℝ))
  have ha_eq : a = fun j ↦ (-x) ^ j / (Nat.factorial j : ℝ) := by
    ext j
    simp only [a, neg_eq_neg_one_mul x, mul_pow]
    ring
  have ha_norm : Summable fun j : ℕ ↦ ‖a j‖ := by
    have hnorm : (fun j : ℕ ↦ ‖a j‖) = fun j ↦ |x| ^ j / (Nat.factorial j : ℝ) := by
      ext j
      simp [a, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
    rw [hnorm]
    exact Real.summable_pow_div_factorial |x|
  have hb_norm : Summable fun j : ℕ ↦ ‖b j‖ := summable_norm_pow_mul_pow_div_factorial n x
  have hprod : (∑' j : ℕ, a j) * (∑' j : ℕ, b j) =
      ∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, a p.1 * b p.2 :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
  have hps := dobinsky_bellPoly_powerSeries (R := ℝ) n x
  have hcoeff : ∀ k : ℕ, (∑ p ∈ Finset.antidiagonal k, a p.1 * b p.2) =
      (Nat.stirlingSecond n k : ℝ) * x ^ k := by
    intro k
    have hc := congrArg (PowerSeries.coeff k) hps
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk] at hc
    simp only [PowerSeries.coeff_mk, map_inv₀, map_natCast] at hc
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hc
    simp only [a, b]
    ring
  simp_rw [hcoeff] at hprod
  have htsum : (∑' k : ℕ, (Nat.stirlingSecond n k : ℝ) * x ^ k) =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * x ^ k := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hnk : n < k := by
      by_contra! hle
      exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [← genQStirlingSecond_zero_one_one (R := ℝ) n k,
      genQStirlingSecond_of_lt 0 (1 : ℝ) (1 : ℝ) hnk, zero_mul]
  have hexp : (∑' j : ℕ, a j) = (Real.exp x)⁻¹ := by
    rw [ha_eq, ← Real.exp_neg, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [genQBellPoly_zero_one_one_eq_sum_stirlingSecond, ← htsum, ← hprod, hexp]

/-- Classical Dobinsky formula for Bell numbers over `ℝ` (`B_n = B_n(1)`):
`B_n = e^{-1} ∑_{j=0}^∞ j^n / j!`. -/
theorem dobinsky_bell_real (n : ℕ) :
    genQBell 0 (1 : ℝ) (1 : ℝ) n =
      (Real.exp 1)⁻¹ * ∑' j : ℕ, (j : ℝ) ^ n / (Nat.factorial j : ℝ) := by
  rw [genQBell_def, dobinsky_bellPoly_real n 1]
  simp only [one_pow, div_eq_mul_inv, one_mul]

end ClassicalDobinsky

section ThirdIdentity

private lemma signed_poly_term_eq {R : Type*} [CommRing R] (s n m r j : ℕ) (hjm : j ≤ m)
    (q : Rˣ) (A B C : R) :
    ((q : R) ^ (r * (j + s * (m - j)))) * A * B * C *
        ∏ i ∈ Finset.range (n - r), QAnalogue.qInt (q : R) (j + s * (m - j) + s * i) =
      ((q ^ ((r : ℤ) * ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ))) : Rˣ) : R) *
        A * B * C *
        ∏ i ∈ Finset.range (n - r), QAnalogue.signedQInt q
          ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ) + (s : ℤ) * (i : ℤ)) := by
  have hs : (j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ) = ((j + s * (m - j) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hjm]
    ring
  rw [hs, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [← Nat.cast_mul, ← Nat.cast_add, QAnalogue.signedQInt_natCast]

/-- Addition identity for generalized $q$-Bell polynomials over any commutative ring `R` and
all `s n m : ℕ` (Corollary 19, first identity). -/
theorem genQBellPoly_add {R : Type*} [CommRing R] (s : ℕ) (h q : R) (n m : ℕ) (x : R) :
    genQBellPoly s h q (n + m) x =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        h ^ (n - r) * q ^ (r * (j + s * (m - j))) * QAnalogue.qBinom (q ^ s) n r *
          genQStirlingSecond s h q m j * genQBellPoly s h q r x * x ^ j *
          ∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (j + s * (m - j) + s * i) := by
  rw [genQBellPoly_def]
  simp_rw [genQStirlingSecond_add_left, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsum_k : (∑ k ∈ Finset.range (n + m + 1),
      (if j ≤ k then genQStirlingSecond s h q r (k - j) else 0) * x ^ k) =
      genQBellPoly s h q r x * x ^ j := by
    have hshift : (∑ k ∈ Finset.range (n + m + 1),
          (if j ≤ k then genQStirlingSecond s h q r (k - j) else 0) * x ^ k) =
        ∑ t ∈ Finset.range (n + m + 1 - j),
          (genQStirlingSecond s h q r t * x ^ t) * x ^ j := by
      have hlen : n + m + 1 = j + (n + m + 1 - j) := by omega
      conv_lhs => rw [hlen, Finset.sum_range_add]
      rw [Finset.sum_eq_zero (fun k hk ↦ by
          simp [not_le_of_gt (Finset.mem_range.mp hk)]), zero_add]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]
      ring
    rw [hshift, ← Finset.sum_mul, genQBellPoly_def]
    congr 1
    symm
    exact Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ n + m + 1 - j)) fun t ht hnot ↦
      by
        have ht1 := Finset.mem_range.mp ht
        have ht2 := Finset.mem_range.mpr.mt hnot
        rw [genQStirlingSecond_of_lt s h q (by omega : r < t), zero_mul]
  have hfactor : ∀ k ∈ Finset.range (n + m + 1),
      h ^ (n - r) * q ^ (r * (j + s * (m - j))) * QAnalogue.qBinom (q ^ s) n r *
        genQStirlingSecond s h q m j *
        (if j ≤ k then genQStirlingSecond s h q r (k - j) else 0) *
        (∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (j + s * (m - j) + s * i)) * x ^ k =
      (h ^ (n - r) * q ^ (r * (j + s * (m - j))) * QAnalogue.qBinom (q ^ s) n r *
        genQStirlingSecond s h q m j *
        ∏ i ∈ Finset.range (n - r), QAnalogue.qInt q (j + s * (m - j) + s * i)) *
        ((if j ≤ k then genQStirlingSecond s h q r (k - j) else 0) * x ^ k) := by
    intro k _
    ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, hsum_k]
  ring

/-- Unit-base signed-$q$-integer form of `genQBellPoly_add` with literal `j(1 - s) + sm + si`
arguments. -/
theorem genQBellPoly_add_signed {R : Type*} [CommRing R] (s : ℕ) (h : R) (q : Rˣ)
    (n m : ℕ) (x : R) :
    genQBellPoly s h (q : R) (n + m) x =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        h ^ (n - r) *
          ((q ^ ((r : ℤ) * ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ))) : Rˣ) : R) *
          QAnalogue.qBinom ((q : R) ^ s) n r * genQStirlingSecond s h (q : R) m j *
          genQBellPoly s h (q : R) r x * x ^ j *
          ∏ i ∈ Finset.range (n - r), QAnalogue.signedQInt q
            ((j : ℤ) * (1 - (s : ℤ)) + (s : ℤ) * (m : ℤ) + (s : ℤ) * (i : ℤ)) := by
  rw [genQBellPoly_add]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  simpa only [mul_assoc] using congrArg (h ^ (n - r) * ·)
    (signed_poly_term_eq s n m r j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) q
      (QAnalogue.qBinom ((q : R) ^ s) n r * genQStirlingSecond s h (q : R) m j)
      (genQBellPoly s h (q : R) r x) (x ^ j))

/-- Staircase recurrence for generalized $q$-Bell polynomials (`1 ≤ n`, Corollary 19,
second identity). -/
theorem genQBellPoly_bsum {R : Type*} [CommRing R] (s : ℕ) (h q : R) {n : ℕ} (hn : 1 ≤ n)
    (x : R) :
    genQBellPoly s h q n x = ∑ r ∈ Finset.range n,
      h ^ (n - r - 1) * q ^ r * QAnalogue.qBinom (q ^ s) (n - 1) r *
        genQBellPoly s h q r x * x *
        ∏ i ∈ Finset.range (n - r - 1), QAnalogue.qInt q (1 + s * i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [genQBellPoly_add s h q m 1 x]
  have h11 : genQStirlingSecond s h q 1 1 = 1 := by simp
  have hj1 : ∀ r ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range (1 + 1),
        h ^ (m - r) * q ^ (r * (j + s * (1 - j))) * QAnalogue.qBinom (q ^ s) m r *
          genQStirlingSecond s h q 1 j * genQBellPoly s h q r x * x ^ j *
          ∏ i ∈ Finset.range (m - r), QAnalogue.qInt q (j + s * (1 - j) + s * i)) =
      h ^ (m + 1 - r - 1) * q ^ r * QAnalogue.qBinom (q ^ s) (m + 1 - 1) r *
        genQBellPoly s h q r x * x *
        ∏ i ∈ Finset.range (m + 1 - r - 1), QAnalogue.qInt q (1 + s * i) := by
    intro r _
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [genQStirlingSecond_succ_zero, mul_zero, zero_mul, zero_add, Nat.sub_self,
      add_zero, pow_one, h11, mul_one, Nat.add_sub_cancel, show m + 1 - r - 1 = m - r by omega]
  exact Finset.sum_congr rfl hj1

/-- Sharpness of the `1 ≤ n` hypothesis in `genQBellPoly_bsum`: at `n = 0`,
`genQBellPoly s 1 1 0 x = 1`, whereas the sum over `Finset.range 0` is `0`. -/
theorem genQBellPoly_bsum_zero_counterexample (s : ℕ) (x : ℤ) :
    genQBellPoly s (1 : ℤ) (1 : ℤ) 0 x ≠ ∑ r ∈ Finset.range 0,
      (1 : ℤ) ^ (0 - r - 1) * (1 : ℤ) ^ r * QAnalogue.qBinom ((1 : ℤ) ^ s) (0 - 1) r *
        genQBellPoly s (1 : ℤ) (1 : ℤ) r x * x *
        ∏ i ∈ Finset.range (0 - r - 1), QAnalogue.qInt (1 : ℤ) (1 + s * i) := by
  simp

/-- Repaired $q$-Spivey polynomial identity at `(s, h) = (0, 1)` over any commutative ring `R`
(convention `0 ^ 0 = 1` holds unconditionally in Lean). -/
theorem genQBellPoly_zero_one_spivey {R : Type*} [CommRing R] (q : R) (n m : ℕ) (x : R) :
    genQBellPoly 0 (1 : R) q (n + m) x =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        q ^ (r * j) * (n.choose r : R) * QAnalogue.qStirlingSecond q m j *
          genQBellPoly 0 (1 : R) q r x * x ^ j * QAnalogue.qInt q j ^ (n - r) := by
  rw [genQBellPoly_add]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [one_pow, one_mul, zero_mul, add_zero, pow_zero, QAnalogue.qBinom_one_left,
    genQStirlingSecond_zero_left_one_eq_qStirlingSecond, Finset.prod_const, Finset.card_range]

/-- Repaired $q$-Spivey Bell-number identity (Corollary 19, third identity) at
`(s, h) = (0, 1)` over any commutative ring `R` (with `0 ^ 0 = 1` holding automatically). -/
theorem genQBell_zero_one_spivey {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    genQBell 0 (1 : R) q (n + m) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        q ^ (r * j) * (n.choose r : R) * QAnalogue.qStirlingSecond q m j *
          genQBell 0 (1 : R) q r * QAnalogue.qInt q j ^ (n - r) := by
  simpa only [genQBell_def, one_pow, mul_one] using genQBellPoly_zero_one_spivey q n m 1

/-- Counterexample refuting the literal printed $q$-Spivey formula (`main.tex:533`) when
`B_q` is interpreted as `B_{0, 1, q}` while retaining the printed factor `S_{s,h,q}[m, j]`:
at `(s, h, q, n, m) = (2, 1, 1, 0, 3)`, `B_{0,1,1}[3] = 5` whereas the right-hand side evaluates
to `7`. -/
theorem qSpivey_literal_Bq0_counterexample :
    genQBell 0 (1 : ℤ) (1 : ℤ) (0 + 3) ≠
      ∑ r ∈ Finset.range (0 + 1), ∑ j ∈ Finset.range (3 + 1),
        (1 : ℤ) ^ (r * j) * (Nat.choose 0 r : ℤ) * genQStirlingSecond 2 (1 : ℤ) (1 : ℤ) 3 j *
          genQBell 0 (1 : ℤ) (1 : ℤ) r * QAnalogue.qInt (1 : ℤ) j ^ (0 - r) := by
  have hlhs : genQBell 0 (1 : ℤ) (1 : ℤ) (0 + 3) = 5 := by
    rw [Nat.zero_add, genQBell_eq_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      genQStirlingSecond_succ_zero, genQStirlingSecond_succ_succ, genQStirlingSecond_zero_zero,
      QAnalogue.qInt_one_left]
    norm_num
  have hrhs : (∑ r ∈ Finset.range (0 + 1), ∑ j ∈ Finset.range (3 + 1),
        (1 : ℤ) ^ (r * j) * (Nat.choose 0 r : ℤ) * genQStirlingSecond 2 (1 : ℤ) (1 : ℤ) 3 j *
          genQBell 0 (1 : ℤ) (1 : ℤ) r * QAnalogue.qInt (1 : ℤ) j ^ (0 - r)) = 7 := by
    rw [Finset.sum_range_one]
    simp only [zero_mul, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, genQBell_zero,
      mul_one, Nat.sub_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      genQStirlingSecond_succ_zero, genQStirlingSecond_succ_succ, genQStirlingSecond_zero_zero,
      QAnalogue.qInt_one_left]
    norm_num
  rw [hlhs, hrhs]
  decide

/-- Counterexample refuting the literal printed $q$-Spivey formula (`main.tex:533`) when
`B_q` is interpreted as `B_{s, h, q}` alongside `S_{s,h,q}[m, j]`:
at `(s, h, q, n, m) = (2, 2, 1, 1, 1)`, `B_{2,2,1}[2] = 3` whereas the right-hand side evaluates
to `2`. -/
theorem qSpivey_literal_Bqsh_counterexample :
    genQBell 2 (2 : ℤ) (1 : ℤ) (1 + 1) ≠
      ∑ r ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (1 + 1),
        (1 : ℤ) ^ (r * j) * (Nat.choose 1 r : ℤ) * genQStirlingSecond 2 (2 : ℤ) (1 : ℤ) 1 j *
          genQBell 2 (2 : ℤ) (1 : ℤ) r * QAnalogue.qInt (1 : ℤ) j ^ (1 - r) := by
  have hlhs : genQBell 2 (2 : ℤ) (1 : ℤ) (1 + 1) = 3 := by
    rw [genQBell_eq_sum]
    simp [Finset.sum_range_succ, genQStirlingSecond_succ_succ,
      genQStirlingSecond_succ_zero, QAnalogue.qInt_one_left]
  have hrhs : (∑ r ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (1 + 1),
        (1 : ℤ) ^ (r * j) * (Nat.choose 1 r : ℤ) * genQStirlingSecond 2 (2 : ℤ) (1 : ℤ) 1 j *
          genQBell 2 (2 : ℤ) (1 : ℤ) r * QAnalogue.qInt (1 : ℤ) j ^ (1 - r)) = 2 := by
    simp [Finset.sum_range_succ, genQBell_eq_sum, genQStirlingSecond_succ_succ,
      genQStirlingSecond_succ_zero, QAnalogue.qInt_one_left]
  rw [hlhs, hrhs]
  decide

end ThirdIdentity

end Papers.arxiv_1407_3343

end
