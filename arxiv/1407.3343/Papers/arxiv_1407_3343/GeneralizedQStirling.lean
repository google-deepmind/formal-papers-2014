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

public import Papers.arxiv_1407_3343.WeightedStirlingMatrix
public import Papers.arxiv_1407_3343.RookBoard

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# Generalized $q$-Stirling Numbers and Normal Ordering of $(VU)^n$

This module formalizes the generalized $q$-Stirling numbers of the second and first kind
$S_{s,h,q}[n, k]$ and $c_{s,h,q}[n, k]$, normal ordering of $(VU)^n$, the staircase rook-number
correspondence, the bridge to the weight-function array $A^{\mathbf{v}, \mathbf{w}}_{n, k}$,
Lagrange interpolation formulas for $A^{\mathbf{v}, \mathbf{w}}_{n, k}$ and $S_{s,h,q}[n, k]$,
Médicis--Leroux $\hat{c}_q[n, k]$ and $\hat{S}_q[n, k]$ expansions (Corollary 3, Eq. (12)), dual
orthogonality relations (Corollary 4), vertical/diagonal recurrences (Corollary 6, Eqs. (16)--(18)),
and the Gaussian $q$-binomial expansion (Corollary 8) from Section 2 of Corcino, Celeste, and
Gonzales (`arXiv:1407.3343v1`).

## Main declarations

- `Papers.arxiv_1407_3343.genQStirlingSecond`: generalized $q$-Stirling numbers of the second
  kind $S_{s,h,q}[n, k]$, with Eq. (1) (`genQStirlingSecond_recrel`).
- `Papers.arxiv_1407_3343.qBoson_V_mul_U_pow`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_eq_rookNumber`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_eq_staircase_rookNumber`: normal ordering of
  $(VU)^n$ and identification with row-creation rook numbers on $J_n$.
- `Papers.arxiv_1407_3343.stirlingWeightV0`, `Papers.arxiv_1407_3343.stirlingWeightW0`,
  `Papers.arxiv_1407_3343.stirlingWeightV`, `Papers.arxiv_1407_3343.stirlingWeightW`,
  `Papers.arxiv_1407_3343.genStirlingA_stirlingWeight`,
  `Papers.arxiv_1407_3343.genStirlingA_stirlingWeight0`: bridge between $S_{s,h,q}[n, k]$,
  $b_{n,k}$ (Eq. (2)), and $A^{\mathbf{v}, \mathbf{w}}_{n, k}$.
- `Papers.arxiv_1407_3343.tildeQStirlingFirst`: Médicis--Leroux $q$-Stirling numbers of the
  first kind $\hat{c}_q[n, k]$ and specialization to $A^{\mathbf{v}, \mathbf{w}}_{n, k}$.
- `Papers.arxiv_1407_3343.genQStirlingSecond_eq_sum_tildeQStirling`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_one_left_eq_sum_stirling`: Corollary 3 (Eq. (12))
  and its $q = 1$ classical Stirling specialization.
- `Papers.arxiv_1407_3343.genQStirlingFirst`,
  `Papers.arxiv_1407_3343.sum_genQStirlingSecond_mul_first`,
  `Papers.arxiv_1407_3343.sum_genQStirlingFirst_mul_second`: dual numbers $c_{s,h,q}[n, k]$ and
  both triangular orthogonality relations (Corollary 4).
- `Papers.arxiv_1407_3343.genQStirlingSecond_recx`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_recy`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_recz`: Corollary 6 recurrences (Eqs. (16)--(18)).
- `Papers.arxiv_1407_3343.qBinom_inv_eq`,
  `Papers.arxiv_1407_3343.sub_one_pow_mul_genQStirlingSecond_eq_sum_qBinom`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_eq_sum_qBinom`: Gaussian $q$-binomial inversion and
  Corollary 8 expansion.
- `Papers.arxiv_1407_3343.genStirlingA_eq_sum_lagrange`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_eq_sum_lagrange`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_lagrange_nonempty_witness`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_lagrange_root_of_unity_counterexample`: Lagrange
  interpolation formulas, non-vacuity witness, and root-of-unity distinctness counterexample.

## Source correspondence

- `main.tex`: Section 2 (lines 76--270, including Lagrange formulas
  at lines 98--103) and Section 3 (lines 328--330).

## Formalization Notes

- In Corollary 6 (`main.tex:227-232`), Eq. (16) requires `1 ≤ k` (failing at $n = k = 0$) and
  Eq. (18) requires `k < n` (failing at $k = n$ where $S_{s,h,q}[n, n] = q^{\binom{n}{2}} \ne 0$).
- In the unnumbered display of Corollary 8 (`main.tex:262-265`), the summation subscript omits the
  middle index $t_2$ in $k \le t_1 \le t_2 \le t_3 \le n$ (present in line 268 of the proof).
  Formalized with the complete triple sum $k \le t_1 \le t_2 \le t_3 \le n$.
- In the Lagrange formula for $S_{s,h,q}[n, k]$ (`main.tex:101-103`), the denominator writes
  $[(s - 1)i]_{}$ without the $1/q$ subscript, and the stated condition $s \neq 1$ is insufficient
  when $q^{s - 1}$ is a root of unity of order $\le k$ (e.g., $q = -1$, $s = 2$, $k = 2$).
  Formalized with explicit pairwise distinctness of $\{[(s - 1)i]_{1/q}\}_{i = 0}^k$ and the
  $q = -1$ counterexample.
-/

public section

namespace Papers.arxiv_1407_3343

section GenQStirlingSecond

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Generalized $q$-Stirling numbers of the second kind $S_{s,h,q}[n, k]$ over a semiring `R`,
defined with nonnegative exponents by $S_{s,h,q}[0, 0] = 1$, $S_{s,h,q}[0, k + 1] = 0$,
$S_{s,h,q}[n + 1, 0] = 0$, and
$S_{s,h,q}[n + 1, k + 1] = q^{k + s(n - k)} S_{s,h,q}[n, k] +
h [k + 1 + s(n - (k + 1))]_q S_{s,h,q}[n, k + 1]$. -/
def genQStirlingSecond (s : ℕ) (h q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      q ^ (k + s * (n - k)) * genQStirlingSecond s h q n k +
        h * QAnalogue.qInt q ((k + 1) + s * (n - (k + 1))) *
          genQStirlingSecond s h q n (k + 1)

/-- Structural unfolding of `genQStirlingSecond`. -/
lemma genQStirlingSecond_def (s : ℕ) (h q : R) (n k : ℕ) :
    genQStirlingSecond s h q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
          q ^ (k + s * (n - k)) * genQStirlingSecond s h q n k +
            h * QAnalogue.qInt q ((k + 1) + s * (n - (k + 1))) *
              genQStirlingSecond s h q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base case $S_{s,h,q}[0, 0] = 1$. -/
@[grind =] lemma genQStirlingSecond_zero_zero (s : ℕ) (h q : R) :
    genQStirlingSecond s h q 0 0 = 1 := by rfl

/-- Top-row vanishing $S_{s,h,q}[0, k + 1] = 0$. -/
@[grind =] lemma genQStirlingSecond_zero_succ (s : ℕ) (h q : R) (k : ℕ) :
    genQStirlingSecond s h q 0 (k + 1) = 0 := by rfl

/-- Left-column vanishing $S_{s,h,q}[n + 1, 0] = 0$. -/
@[simp, grind =] lemma genQStirlingSecond_succ_zero (s : ℕ) (h q : R) (n : ℕ) :
    genQStirlingSecond s h q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence for `genQStirlingSecond`. -/
@[simp, grind =] lemma genQStirlingSecond_succ_succ (s : ℕ) (h q : R) (n k : ℕ) :
    genQStirlingSecond s h q (n + 1) (k + 1) =
      q ^ (k + s * (n - k)) * genQStirlingSecond s h q n k +
        h * QAnalogue.qInt q ((k + 1) + s * (n - (k + 1))) *
          genQStirlingSecond s h q n (k + 1) := by rfl

/-- Vanishing of $S_{s,h,q}[n, k]$ above the diagonal ($n < k$). -/
@[simp, grind =] lemma genQStirlingSecond_of_lt (s : ℕ) (h q : R) {n k : ℕ} (hkn : n < k) :
    genQStirlingSecond s h q n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkn.ne'; rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd hkn (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ hkn
      rw [genQStirlingSecond_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, mul_zero,
        add_zero]

/-- Diagonal evaluation $S_{s,h,q}[n, n] = q^{\binom{n}{2}}$. -/
@[simp, grind =] lemma genQStirlingSecond_self (s : ℕ) (h q : R) (n : ℕ) :
    genQStirlingSecond s h q n n = q ^ (n.choose 2) := by
  induction n with
  | zero => simp [genQStirlingSecond_zero_zero]
  | succ n ih =>
    rw [genQStirlingSecond_succ_succ, Nat.sub_self, mul_zero, add_zero, ih,
      genQStirlingSecond_of_lt s h q (Nat.lt_succ_self n), mul_zero, add_zero, ← pow_add,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Every semiring homomorphism preserves `genQStirlingSecond`. -/
lemma map_genQStirlingSecond (f : R →+* S) (s : ℕ) (h q : R) (n k : ℕ) :
    f (genQStirlingSecond s h q n k) = genQStirlingSecond s (f h) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [ih, QAnalogue.map_qInt]

/-- Specialization $S_{0,1,q}[n, k] = S_q[n, k]$ to Carlitz shifted $q$-Stirling numbers. -/
@[simp, grind =] lemma genQStirlingSecond_zero_left_one_eq_qStirlingSecond (q : R) (n k : ℕ) :
    genQStirlingSecond 0 1 q n k = QAnalogue.qStirlingSecond q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [genQStirlingSecond_succ_succ, QAnalogue.qStirlingSecond_succ_succ, ih k, ih (k + 1)]
      simp

end GenQStirlingSecond

section GenQStirlingSecondRing

private lemma coe_zpow_ofNat {R : Type*} [Ring R] (q : Rˣ) (m : ℕ) :
    ((q ^ (m : ℤ) : Rˣ) : R) = (q : R) ^ m := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

/-- Signed-exponent triangular recurrence: for `q : Rˣ` over a ring `R`, `1 ≤ n`, and `1 ≤ k`,
$S_{s,h,q}[n, k] = q^{s(n - 1) - (s - 1)(k - 1)} S_{s,h,q}[n - 1, k - 1] +
h [s(n - 1) - (s - 1)k]_q S_{s,h,q}[n - 1, k]$. -/
theorem genQStirlingSecond_recrel {R : Type*} [Ring R] (s : ℕ) (h : R) (q : Rˣ)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    genQStirlingSecond s h (q : R) n k =
      ((q ^ ((s : ℤ) * (n - 1) - (s - 1 : ℤ) * (k - 1)) : Rˣ) : R) *
          genQStirlingSecond s h (q : R) (n - 1) (k - 1) +
        h * QAnalogue.signedQInt q ((s : ℤ) * (n - 1) - (s - 1 : ℤ) * k) *
          genQStirlingSecond s h (q : R) (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, genQStirlingSecond_succ_succ]
  congr 1
  · rcases le_or_gt r m with hrm | hmr
    · have hexp : (s : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) - ((s : ℤ) - 1) * (((r + 1 : ℕ) : ℤ) - 1) =
          ((r + s * (m - r) : ℕ) : ℤ) := by
        have hsub : ((m - r : ℕ) : ℤ) = (m : ℤ) - r := Int.ofNat_sub hrm
        push_cast [hsub]
        ring
      rw [hexp, coe_zpow_ofNat]
    · rw [genQStirlingSecond_of_lt s h (q : R) hmr, mul_zero, mul_zero]
  · rcases le_or_gt (r + 1) m with hrm | hmr
    · have hexp : (s : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) - ((s : ℤ) - 1) * ((r + 1 : ℕ) : ℤ) =
          (((r + 1) + s * (m - (r + 1)) : ℕ) : ℤ) := by
        have hsub : ((m - (r + 1) : ℕ) : ℤ) = (m : ℤ) - ((r + 1 : ℕ) : ℤ) := Int.ofNat_sub hrm
        push_cast [hsub]
        ring
      rw [hexp, QAnalogue.signedQInt_natCast]
    · rw [genQStirlingSecond_of_lt s h (q : R) hmr, mul_zero, mul_zero]

end GenQStirlingSecondRing

section NormalOrderingAndRookBridge

/-- Normal ordering of `(V * U) ^ n`: for any $q$-boson pair `(U, V)` satisfying
`U * V = q • (V * U) + h • V ^ s`,
$(V U)^n = \sum_{k = 0}^n S_{s,h,q}[n, k] V^{k + s(n - k)} U^k$. -/
theorem qBoson_V_mul_U_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h q : R} {U V : A} (hUV : IsQBosonPair s h q U V) (n : ℕ) :
    (V * U) ^ n = ∑ k ∈ Finset.range (n + 1),
      genQStirlingSecond s h q n k • (V ^ (k + s * (n - k)) * U ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_assoc V U, Finset.mul_sum, Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        V * (U * (genQStirlingSecond s h q n k • (V ^ (k + s * (n - k)) * U ^ k))) =
          (q ^ (k + s * (n - k)) * genQStirlingSecond s h q n k) •
            (V ^ ((k + 1) + s * (n + 1 - (k + 1))) * U ^ (k + 1)) +
          (h * QAnalogue.qInt q (k + s * (n - k)) * genQStirlingSecond s h q n k) •
            (V ^ (k + s * (n + 1 - k)) * U ^ k) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_smul_comm, mul_smul_comm, ← mul_assoc U, U_mul_V_pow hUV (k + s * (n - k)),
        add_mul, smul_mul_assoc, smul_mul_assoc, mul_add, mul_smul_comm, mul_smul_comm,
        smul_add, smul_smul, smul_smul, mul_assoc (V ^ _), ← pow_succ', ← mul_assoc V (V ^ _),
        ← pow_succ', ← mul_assoc V (V ^ _), ← pow_succ',
        mul_comm (genQStirlingSecond s h q n k), mul_comm (genQStirlingSecond s h q n k)]
      congr 1
      · rw [Nat.succ_sub_succ_eq_sub]; ac_rfl
      · by_cases hm : k + s * (n - k) = 0
        · simp [hm]
        · have hexp2 : k + s * (n - k) + s - 1 + 1 = k + s * (n + 1 - k) := by
            have hsub : n + 1 - k = (n - k) + 1 := by omega
            rw [hsub, Nat.mul_succ]; omega
          rw [hexp2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have h1 : (∑ k ∈ Finset.range (n + 1),
          (q ^ (k + s * (n - k)) * genQStirlingSecond s h q n k) •
            (V ^ ((k + 1) + s * (n + 1 - (k + 1))) * U ^ (k + 1))) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then (0 : R) else
            q ^ ((k - 1) + s * (n - (k - 1))) * genQStirlingSecond s h q n (k - 1)) •
            (V ^ (k + s * (n + 1 - k)) * U ^ k) := by
      symm; rw [Finset.sum_range_succ']; simp
    have h2 : (∑ k ∈ Finset.range (n + 1),
          (h * QAnalogue.qInt q (k + s * (n - k)) * genQStirlingSecond s h q n k) •
            (V ^ (k + s * (n + 1 - k)) * U ^ k)) =
        ∑ k ∈ Finset.range (n + 2),
          (h * QAnalogue.qInt q (k + s * (n - k)) * genQStirlingSecond s h q n k) •
            (V ^ (k + s * (n + 1 - k)) * U ^ k) := by
      symm; rw [Finset.sum_range_succ, genQStirlingSecond_of_lt s h q (Nat.lt_succ_self n),
        mul_zero, zero_smul, add_zero]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul]
    cases k with
    | zero => rcases n with _ | n <;> simp
    | succ k => simp

/-- Identification of `genQStirlingSecond s h q n k` with the row-creation rook number on
`boardOfWord (wordVU n)` for `k ≤ n`:
$S_{s,h,q}[n, k] = R_{s,h,q}[B((VU)^n), n - k]$. -/
theorem genQStirlingSecond_eq_rookNumber {R : Type*} [CommRing R] (s : ℕ) (h q : R)
    {n k : ℕ} (hk : k ≤ n) :
    genQStirlingSecond s h q n k = rookNumber (boardOfWord (wordVU n)) s h q (n - k) := by
  have hword := word_eval_eq_sum_rookNumber (isQBosonPair_qBosonAlgebra R s h q) (wordVU n)
  rw [WordStep.eval_wordVU, qBoson_V_mul_U_pow (isQBosonPair_qBosonAlgebra R s h q)] at hword
  simp only [wordVU_count_U, wordVU_count_V] at hword
  have hrev : (∑ r ∈ Finset.range (n + 1),
      rookNumber (boardOfWord (wordVU n)) s h q r •
        (qBosonV R s h q ^ (n + r * s - r) * qBosonU R s h q ^ (n - r))) =
      ∑ j ∈ Finset.range (n + 1),
        rookNumber (boardOfWord (wordVU n)) s h q (n - j) •
          (qBosonV R s h q ^ (j + s * (n - j)) * qBosonU R s h q ^ j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hjn,
      show n + (n - j) * s - (n - j) = j + s * (n - j) by rw [mul_comm]; omega]
  rw [hrev] at hword
  have hdiff : (∑ j ∈ Finset.range (n + 1),
      (genQStirlingSecond s h q n j - rookNumber (boardOfWord (wordVU n)) s h q (n - j)) •
        (qBosonV R s h q ^ (j + s * (n - j)) * qBosonU R s h q ^ j)) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hword, sub_self]
  exact sub_eq_zero.mp ((normalForm_eq_zero_iff (R := R)).mp hdiff k hk)

/-- Staircase-board specialization: for `k ≤ n`,
$S_{s,h,q}[n, k] = R_{s,h,q}[J_n, n - k]$. -/
theorem genQStirlingSecond_eq_staircase_rookNumber {R : Type*} [CommRing R]
    (s : ℕ) (h q : R) {n k : ℕ} (hk : k ≤ n) :
    genQStirlingSecond s h q n k = rookNumber (staircaseBoard n) s h q (n - k) := by
  rw [genQStirlingSecond_eq_rookNumber s h q hk, boardOfWord_VU_pow]

end NormalOrderingAndRookBridge

section WeightBridge

variable {R : Type*} [CommRing R]

/-- Unscaled first weight function $v^{(0)}_i = [si]_{1/q}$. -/
def stirlingWeightV0 (q : Rˣ) (s i : ℕ) : R :=
  QAnalogue.qInt ((q⁻¹ : Rˣ) : R) (s * i)

/-- Explicit unfolding of `stirlingWeightV0`. -/
lemma stirlingWeightV0_def (q : Rˣ) (s : ℕ) :
    stirlingWeightV0 q s = fun i ↦ QAnalogue.qInt ((q⁻¹ : Rˣ) : R) (s * i) := by rfl

/-- Evaluation of `stirlingWeightV0` at `i`. -/
@[simp, grind =] lemma stirlingWeightV0_apply (q : Rˣ) (s i : ℕ) :
    stirlingWeightV0 q s i = QAnalogue.qInt ((q⁻¹ : Rˣ) : R) (s * i) := by rfl

/-- Unscaled second weight function $w^{(0)}_i = -[(s - 1)i]_{1/q}$. -/
def stirlingWeightW0 (q : Rˣ) (s i : ℕ) : R :=
  -QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * i)

/-- Explicit unfolding of `stirlingWeightW0`. -/
lemma stirlingWeightW0_def (q : Rˣ) (s : ℕ) :
    stirlingWeightW0 q s = fun (i : ℕ) ↦ -QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * i) := by
  rfl

/-- Evaluation of `stirlingWeightW0` at `i`. -/
@[simp, grind =] lemma stirlingWeightW0_apply (q : Rˣ) (s i : ℕ) :
    stirlingWeightW0 q s i = -QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * i) := by rfl

/-- Scaled first weight function $v_i = (h / q) [si]_{1/q}$. -/
def stirlingWeightV (q : Rˣ) (s : ℕ) (h : R) (i : ℕ) : R :=
  (h * ((q⁻¹ : Rˣ) : R)) * QAnalogue.qInt ((q⁻¹ : Rˣ) : R) (s * i)

/-- Explicit unfolding of `stirlingWeightV`. -/
lemma stirlingWeightV_def (q : Rˣ) (s : ℕ) (h : R) :
    stirlingWeightV q s h = fun i ↦ (h * ((q⁻¹ : Rˣ) : R)) * stirlingWeightV0 q s i := by rfl

/-- Evaluation of `stirlingWeightV` at `i`. -/
@[simp, grind =] lemma stirlingWeightV_apply (q : Rˣ) (s : ℕ) (h : R) (i : ℕ) :
    stirlingWeightV q s h i = (h * ((q⁻¹ : Rˣ) : R)) * QAnalogue.qInt ((q⁻¹ : Rˣ) : R) (s * i) :=
  by rfl

/-- Scaled second weight function $w_i = -(h / q) [(s - 1)i]_{1/q}$. -/
def stirlingWeightW (q : Rˣ) (s : ℕ) (h : R) (i : ℕ) : R :=
  (h * ((q⁻¹ : Rˣ) : R)) * (-QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * i))

/-- Explicit unfolding of `stirlingWeightW`. -/
lemma stirlingWeightW_def (q : Rˣ) (s : ℕ) (h : R) :
    stirlingWeightW q s h = fun i ↦ (h * ((q⁻¹ : Rˣ) : R)) * stirlingWeightW0 q s i := by rfl

/-- Evaluation of `stirlingWeightW` at `i`. -/
@[simp, grind =] lemma stirlingWeightW_apply (q : Rˣ) (s : ℕ) (h : R) (i : ℕ) :
    stirlingWeightW q s h i =
      (h * ((q⁻¹ : Rˣ) : R)) * (-QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * i)) := by rfl

private lemma zpow_mul_zpow_val (q : Rˣ) (a b : ℤ) :
    ((q ^ a : Rˣ) : R) * ((q ^ b : Rˣ) : R) = ((q ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

private lemma zpow_cancel_eq (q : Rˣ) (a : ℤ) {x y : R}
    (h : ((q ^ a : Rˣ) : R) * x = y) : x = ((q ^ (-a) : Rˣ) : R) * y := by
  rw [← h, ← mul_assoc, zpow_mul_zpow_val, neg_add_cancel, zpow_zero, Units.val_one, one_mul]

private lemma signedQInt_eq_zpow_mul_inv (q : Rˣ) (b : ℤ) :
    QAnalogue.signedQInt q b = ((q ^ (b - 1) : Rˣ) : R) * QAnalogue.signedQInt (q⁻¹ : Rˣ) b := by
  induction b using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : QAnalogue.signedQInt q ((k : ℤ) + 1) =
        1 + (q : R) * QAnalogue.signedQInt q (k : ℤ) := by
      have ha := QAnalogue.signedQInt_add q 1 k
      rwa [add_comm (1 : ℤ), QAnalogue.signedQInt_one, zpow_one] at ha
    have h2 : QAnalogue.signedQInt (q⁻¹ : Rˣ) ((k : ℤ) + 1) =
        QAnalogue.signedQInt (q⁻¹ : Rˣ) (k : ℤ) + (((q⁻¹ : Rˣ) ^ (k : ℤ) : Rˣ) : R) :=
      QAnalogue.signedQInt_succ q⁻¹ k
    rw [h1, ih, h2, add_sub_cancel_right, mul_add, add_comm (((q ^ (k : ℤ) : Rˣ) : R) * _)]
    congr 1
    · rw [← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]
    · rw [← mul_assoc, ← Units.val_mul, ← zpow_one_add, add_sub_cancel]
  | pred k ih =>
    have hadd := QAnalogue.signedQInt_add q 1 (-(k : ℤ) - 1)
    have hexp : (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) := by omega
    rw [hexp, QAnalogue.signedQInt_one, zpow_one, ih] at hadd
    have h2 : QAnalogue.signedQInt (q⁻¹ : Rˣ) (-(k : ℤ) - 1) =
        QAnalogue.signedQInt (q⁻¹ : Rˣ) (-(k : ℤ)) -
          (((q⁻¹ : Rˣ) ^ (-(k : ℤ) - 1) : Rˣ) : R) :=
      QAnalogue.signedQInt_sub_one q⁻¹ (-(k : ℤ))
    have hq : (q : R) * QAnalogue.signedQInt q (-(k : ℤ) - 1) =
        (q : R) * (((q ^ (-(k : ℤ) - 1 - 1) : Rˣ) : R) *
          QAnalogue.signedQInt (q⁻¹ : Rˣ) (-(k : ℤ) - 1)) := by
      have h3 : (1 : ℤ) + (-(k : ℤ) - 1 - 1) = -(k : ℤ) - 1 := by omega
      rw [eq_sub_of_add_eq' hadd.symm, h2, mul_sub, mul_sub, ← mul_assoc (q : R),
        ← Units.val_mul, ← zpow_one_add, h3, ← mul_assoc (q : R), ← Units.val_mul,
        ← zpow_one_add, h3, ← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]
    have hq' := congrArg (fun x ↦ ((q⁻¹ : Rˣ) : R) * x) hq
    simpa [← mul_assoc, ← Units.val_mul] using hq'

/-- Difference identity:
$[b - c]_q = q^{b - 1} ([b]_{1/q} - [c]_{1/q})$ for all `b, c : ℤ` and `q : Rˣ`. -/
theorem signedQInt_sub_eq_zpow_mul (q : Rˣ) (b c : ℤ) :
    QAnalogue.signedQInt q (b - c) =
      ((q ^ (b - 1) : Rˣ) : R) *
        (QAnalogue.signedQInt (q⁻¹ : Rˣ) b - QAnalogue.signedQInt (q⁻¹ : Rˣ) c) := by
  rw [sub_eq_add_neg, QAnalogue.signedQInt_add, QAnalogue.signedQInt_neg,
    signedQInt_eq_zpow_mul_inv q b, signedQInt_eq_zpow_mul_inv q c, mul_sub]
  have hterm : ((q ^ b : Rˣ) : R) *
      -(((q ^ (-c) : Rˣ) : R) * (((q ^ (c - 1) : Rˣ) : R) * QAnalogue.signedQInt (q⁻¹ : Rˣ) c)) =
      -(((q ^ (b - 1) : Rˣ) : R) * QAnalogue.signedQInt (q⁻¹ : Rˣ) c) := by
    have hq : ((q ^ b : Rˣ) : R) * (((q ^ (-c) : Rˣ) : R) * ((q ^ (c - 1) : Rˣ) : R)) =
        ((q ^ (b - 1) : Rˣ) : R) := by
      rw [zpow_mul_zpow_val, zpow_mul_zpow_val, show b + (-c + (c - 1)) = b - 1 by ring]
    rw [← hq]; ring
  rw [hterm, ← sub_eq_add_neg]

private lemma zpow_sub_signedQInt_eq (q : Rˣ) (b c : ℤ) :
    ((q⁻¹ : Rˣ) : R) * (QAnalogue.signedQInt (q⁻¹ : Rˣ) b - QAnalogue.signedQInt (q⁻¹ : Rˣ) c) =
      ((q ^ (-b) : Rˣ) : R) * QAnalogue.signedQInt q (b - c) := by
  have h := zpow_cancel_eq q (b - 1) (signedQInt_sub_eq_zpow_mul q b c).symm
  rw [h, ← mul_assoc, ← zpow_neg_one, zpow_mul_zpow_val]
  congr 3
  ring

private lemma choose_two_succ_int (n : ℕ) :
    (((n + 1).choose 2 : ℕ) : ℤ) = (n.choose 2 : ℤ) + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  push_cast
  ring

/-- Bridge between `genStirlingA` with scaled weights and `genQStirlingSecond` (no unit
assumption on `h`):
$A^{\mathbf{v}, \mathbf{w}}_{n, k} = q^{(s - 1)\binom{k}{2} - s\binom{n}{2}} S_{s,h,q}[n, k]$. -/
theorem genStirlingA_stirlingWeight (q : Rˣ) (s : ℕ) (h : R) (n k : ℕ) :
    genStirlingA (stirlingWeightV q s h) (stirlingWeightW q s h) n k =
      ((q ^ ((s - 1 : ℤ) * (k.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
        genQStirlingSecond s h (q : R) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [genStirlingA_succ_zero, genQStirlingSecond_succ_zero, mul_zero, ih 0]
      rcases n with _ | n <;> simp
    | succ k =>
      rw [genStirlingA_succ_succ, ih k, ih (k + 1),
        genQStirlingSecond_recrel s h q (Nat.succ_pos n) (Nat.succ_pos k)]
      simp only [stirlingWeightV_apply, stirlingWeightW_apply]
      have hsub : QAnalogue.qInt ((q⁻¹ : Rˣ) : R) (s * n) +
          -QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * ↑(k + 1)) =
          QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s : ℤ) * n) -
            QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * (k + 1)) := by
        rw [← QAnalogue.signedQInt_natCast (q⁻¹ : Rˣ) (s * n), Nat.cast_mul s n, sub_eq_add_neg]
        push_cast; ring
      rw [← mul_add, hsub, mul_assoc h ((q⁻¹ : Rˣ) : R),
        zpow_sub_signedQInt_eq q ((s : ℤ) * n) ((s - 1 : ℤ) * (k + 1))]
      have hexp1 : (s - 1 : ℤ) * (k.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ) =
          ((s - 1 : ℤ) * ((k + 1).choose 2 : ℤ) - (s : ℤ) * ((n + 1).choose 2 : ℤ)) +
            ((s : ℤ) * ((n.succ : ℤ) - 1) - (s - 1 : ℤ) * ((k.succ : ℤ) - 1)) := by
        rw [choose_two_succ_int k, choose_two_succ_int n]; push_cast; ring
      have hexp2 : -((s : ℤ) * n) +
          ((s - 1 : ℤ) * ((k + 1).choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ)) =
          (s - 1 : ℤ) * ((k + 1).choose 2 : ℤ) - (s : ℤ) * ((n + 1).choose 2 : ℤ) := by
        rw [choose_two_succ_int n]; ring
      rw [mul_add (((q ^ ((s - 1 : ℤ) * ((k + 1).choose 2 : ℤ) -
        (s : ℤ) * ((n + 1).choose 2 : ℤ)) : Rˣ) : R))]
      refine congr_arg₂ (· + · : R → R → R) ?_ ?_
      · rw [hexp1, ← zpow_mul_zpow_val, mul_assoc]; rfl
      · have harg : (s : ℤ) * ((n.succ : ℤ) - 1) - (s - 1 : ℤ) * (k.succ : ℤ) =
            (s : ℤ) * n - (s - 1 : ℤ) * (k + 1) := by push_cast; ring
        rw [harg, ← hexp2, ← zpow_mul_zpow_val]; simp only [Nat.succ_sub_one]; ring

private lemma genQStirlingSecond_eq_zpow_mul_genStirlingA (q : Rˣ) (s : ℕ) (h : R) (n k : ℕ) :
    genQStirlingSecond s h (q : R) n k =
      ((q ^ ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) : Rˣ) : R) *
        genStirlingA (stirlingWeightV q s h) (stirlingWeightW q s h) n k := by
  have h1 := zpow_cancel_eq q _ (genStirlingA_stirlingWeight q s h n k).symm
  rw [h1]
  congr 3
  ring

private lemma genStirlingA_stirlingWeight_eq_smul (q : Rˣ) (s : ℕ) (h : R) (n k : ℕ) :
    genStirlingA (stirlingWeightV q s h) (stirlingWeightW q s h) n k =
      (h * ((q⁻¹ : Rˣ) : R)) ^ (n - k) *
        genStirlingA (stirlingWeightV0 q s) (stirlingWeightW0 q s) n k := by
  have hsm := genStirlingA_smul (h * ((q⁻¹ : Rˣ) : R))
    (stirlingWeightV0 q s) (stirlingWeightW0 q s) n k
  have hv : (fun i ↦ (h * ((q⁻¹ : Rˣ) : R)) * stirlingWeightV0 q s i) = stirlingWeightV q s h :=
    funext fun i ↦ by simp [stirlingWeightV_apply, stirlingWeightV0_apply]
  have hw : (fun i ↦ (h * ((q⁻¹ : Rˣ) : R)) * stirlingWeightW0 q s i) = stirlingWeightW q s h :=
    funext fun i ↦ by simp [stirlingWeightW_apply, stirlingWeightW0_apply]
  rwa [hv, hw] at hsm

/-- Normalized recurrence for
$b_{n, k} = q^{(s - 1)\binom{k}{2} - s\binom{n}{2}} S_{s,h,q}[n, k]$. -/
theorem genQStirlingSecond_bnkrec (q : Rˣ) (s : ℕ) (h : R) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let b : ℕ → ℕ → R := fun n k ↦
      ((q ^ ((s - 1 : ℤ) * (k.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
        genQStirlingSecond s h (q : R) n k
    b n k = b (n - 1) (k - 1) +
      h * ((q⁻¹ : Rˣ) : R) * (QAnalogue.qInt ((q⁻¹ : Rˣ) : R) (s * (n - 1)) -
        QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * k)) * b (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  dsimp only
  simp only [Nat.add_sub_cancel, ← genStirlingA_stirlingWeight q s h]
  rw [genStirlingA_succ_succ, stirlingWeightV_apply, stirlingWeightW_apply]
  congr 1
  ring

/-- Bridge between `genStirlingA` with unscaled weights `stirlingWeightV0`, `stirlingWeightW0` and
`genQStirlingSecond` for a unit `h : Rˣ`. -/
theorem genStirlingA_stirlingWeight0 (q h : Rˣ) (s n k : ℕ) :
    genStirlingA (stirlingWeightV0 q s) (stirlingWeightW0 q s) n k =
      (((h * q⁻¹) ^ ((k : ℤ) - (n : ℤ)) *
        q ^ ((s - 1 : ℤ) * (k.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
        genQStirlingSecond s (h : R) (q : R) n k := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [genStirlingA_of_lt _ _ hnk, genQStirlingSecond_of_lt _ _ _ hnk, mul_zero]
  · have hscale := (genStirlingA_stirlingWeight_eq_smul q s (h : R) n k).symm
    rw [genStirlingA_stirlingWeight q s (h : R) n k] at hscale
    have hmul := congrArg (fun x ↦ (((h * q⁻¹) ^ ((k : ℤ) - (n : ℤ)) : Rˣ) : R) * x) hscale
    have hexp : ((k : ℤ) - (n : ℤ)) + ((n - k : ℕ) : ℤ) = 0 := by rw [Int.ofNat_sub hkn]; ring
    have hcancel : (((h * q⁻¹) ^ ((k : ℤ) - (n : ℤ)) : Rˣ) : R) *
        (((h : R) * ((q⁻¹ : Rˣ) : R)) ^ (n - k)) = 1 := by
      rw [← Units.val_mul, ← coe_zpow_ofNat, ← Units.val_mul, ← zpow_add, hexp, zpow_zero,
        Units.val_one]
    rw [← mul_assoc (((h * q⁻¹) ^ ((k : ℤ) - (n : ℤ)) : Rˣ) : R), hcancel, one_mul] at hmul
    simpa [← mul_assoc, ← Units.val_mul] using hmul

end WeightBridge

section TildeQStirlingFirst

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Médicis--Leroux unshifted $q$-Stirling numbers of the first kind $\hat{c}_q[n, k]$,
satisfying $\hat{c}_q[0, 0] = 1$, $\hat{c}_q[0, k + 1] = 0$,
$\hat{c}_q[n + 1, 0] = 0$, and
$\hat{c}_q[n + 1, k + 1] = \hat{c}_q[n, k] + [n]_q \hat{c}_q[n, k + 1]$. -/
def tildeQStirlingFirst (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      tildeQStirlingFirst q n k + QAnalogue.qInt q n * tildeQStirlingFirst q n (k + 1)

/-- Structural unfolding of `tildeQStirlingFirst`. -/
lemma tildeQStirlingFirst_def (q : R) (n k : ℕ) :
    tildeQStirlingFirst q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
          tildeQStirlingFirst q n k + QAnalogue.qInt q n * tildeQStirlingFirst q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base case $\hat{c}_q[0, 0] = 1$. -/
@[grind =] lemma tildeQStirlingFirst_zero_zero (q : R) :
    tildeQStirlingFirst q 0 0 = 1 := by rfl

/-- Top-row vanishing $\hat{c}_q[0, k + 1] = 0$. -/
@[grind =] lemma tildeQStirlingFirst_zero_succ (q : R) (k : ℕ) :
    tildeQStirlingFirst q 0 (k + 1) = 0 := by rfl

/-- Left-column vanishing $\hat{c}_q[n + 1, 0] = 0$. -/
@[simp, grind =] lemma tildeQStirlingFirst_succ_zero (q : R) (n : ℕ) :
    tildeQStirlingFirst q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence
$\hat{c}_q[n + 1, k + 1] = \hat{c}_q[n, k] + [n]_q \hat{c}_q[n, k + 1]$. -/
@[simp, grind =] lemma tildeQStirlingFirst_succ_succ (q : R) (n k : ℕ) :
    tildeQStirlingFirst q (n + 1) (k + 1) =
      tildeQStirlingFirst q n k + QAnalogue.qInt q n * tildeQStirlingFirst q n (k + 1) := by rfl

/-- Vanishing of $\hat{c}_q[n, k]$ above the diagonal ($n < k$). -/
@[simp, grind =] lemma tildeQStirlingFirst_of_lt (q : R) {n k : ℕ} (h : n < k) :
    tildeQStirlingFirst q n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'; rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [tildeQStirlingFirst_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, add_zero]

/-- Diagonal evaluation $\hat{c}_q[n, n] = 1$. -/
@[simp, grind =] lemma tildeQStirlingFirst_self (q : R) (n : ℕ) :
    tildeQStirlingFirst q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tildeQStirlingFirst_succ_succ, ih, tildeQStirlingFirst_of_lt q (Nat.lt_succ_self n),
      mul_zero, add_zero]

/-- Every semiring homomorphism preserves `tildeQStirlingFirst`. -/
lemma map_tildeQStirlingFirst (f : R →+* S) (q : R) (n k : ℕ) :
    f (tildeQStirlingFirst q n k) = tildeQStirlingFirst (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [ih, QAnalogue.map_qInt]

/-- Specialization $\hat{c}_1[n, k] = \genfrac{[}{]}{0pt}{}{n}{k}$ at $q = 1$. -/
@[simp, grind =] lemma tildeQStirlingFirst_one_left_eq_stirlingFirst (n k : ℕ) :
    tildeQStirlingFirst (1 : R) n k = (Nat.stirlingFirst n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k <;> simp [ih, Nat.stirlingFirst_succ_succ, add_comm]

/-- Identification $\hat{c}_q[n, k] = A^{[i]_q, \mathbf{0}}_{n, k}$. -/
theorem tildeQStirlingFirst_eq_genStirlingA (q : R) (n k : ℕ) :
    tildeQStirlingFirst q n k = genStirlingA (QAnalogue.qInt q) 0 n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [tildeQStirlingFirst_succ_zero, genStirlingA_succ_zero, Pi.zero_apply, add_zero, ← ih]
      rcases n with _ | n <;> simp
    | succ k => simp [ih k, ih (k + 1)]

/-- Identification $\hat{S}_q[n, k] = A^{\mathbf{0}, [i]_q}_{n, k}$. -/
theorem tildeQStirlingSecond_eq_genStirlingA (q : R) (n k : ℕ) :
    QAnalogue.tildeQStirlingSecond q n k = genStirlingA 0 (QAnalogue.qInt q) n k :=
  (genStirlingA_zero_left_qInt q n k).symm

end TildeQStirlingFirst

section ExpansionExp1

/-- Médicis--Leroux $q$-Stirling expansion valid for all `s n k : ℕ`, `q : Rˣ`, `h : R`:
$$S_{s,h,q}[n, k] = h^{n - k} q^{s\binom{n}{2} - (s - 1)\binom{k}{2} - n + k}
\sum_{j = k}^n [s]_{1/q}^{n - j} (-[s - 1]_{1/q})^{j - k}
\hat{c}_{1/q^s}[n, j] \hat{S}_{1/q^{s - 1}}[j, k].$$ -/
theorem genQStirlingSecond_eq_sum_tildeQStirling {R : Type*} [CommRing R]
    (s : ℕ) (h : R) (q : Rˣ) (n k : ℕ) :
    genQStirlingSecond s h (q : R) n k =
      h ^ (n - k) *
        ((q ^ ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ) -
          n + k) : Rˣ) : R) *
        ∑ j ∈ Finset.Icc k n,
          QAnalogue.qInt ((q⁻¹ : Rˣ) : R) s ^ (n - j) *
            (-QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s : ℤ) - 1)) ^ (j - k) *
            tildeQStirlingFirst (((q⁻¹ : Rˣ) ^ (s : ℤ) : Rˣ) : R) n j *
            QAnalogue.tildeQStirlingSecond (((q⁻¹ : Rˣ) ^ ((s : ℤ) - 1) : Rˣ) : R) j k := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [genQStirlingSecond_of_lt s h (q : R) hnk,
      Finset.Icc_eq_empty (not_le_of_gt hnk), Finset.sum_empty, mul_zero]
  · have hv0 : stirlingWeightV0 q s = fun i ↦
        QAnalogue.qInt ((q⁻¹ : Rˣ) : R) s *
          QAnalogue.qInt (((q⁻¹ : Rˣ) ^ (s : ℤ) : Rˣ) : R) i :=
      funext fun i ↦ by rw [stirlingWeightV0_apply, QAnalogue.qInt_mul, coe_zpow_ofNat]
    have hw0 : stirlingWeightW0 q s = fun i ↦
        (-QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s : ℤ) - 1)) *
          QAnalogue.qInt (((q⁻¹ : Rˣ) ^ ((s : ℤ) - 1) : Rˣ) : R) i :=
      funext fun i ↦ by
        rw [stirlingWeightW0_apply, QAnalogue.signedQInt_mul,
          QAnalogue.signedQInt_natCast (((q⁻¹ : Rˣ) ^ ((s : ℤ) - 1))) i, neg_mul]
    rw [genQStirlingSecond_eq_zpow_mul_genStirlingA, genStirlingA_stirlingWeight_eq_smul,
      genStirlingA_eq_sum_mul, hv0, hw0]
    have hpow :
        ((q ^ ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) : Rˣ) : R) *
          (h * ((q⁻¹ : Rˣ) : R)) ^ (n - k) =
        h ^ (n - k) *
          ((q ^ ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ) -
            n + k) : Rˣ) : R) := by
      have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Int.ofNat_sub hkn
      rw [mul_pow, ← coe_zpow_ofNat q⁻¹ (n - k), inv_zpow, ← zpow_neg, ← mul_assoc,
        mul_comm _ (h ^ (n - k)), mul_assoc (h ^ (n - k)), zpow_mul_zpow_val, hsub]
      congr 3; ring
    rw [← mul_assoc, hpow]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [genStirlingA_smul_left, genStirlingA_smul_right, ← tildeQStirlingFirst_eq_genStirlingA,
      ← tildeQStirlingSecond_eq_genStirlingA]
    ring

/-- Classical specialization of `genQStirlingSecond_eq_sum_tildeQStirling` at $q = 1$:
$S_{s,h,1}[n, k] = h^{n - k} \sum_{j = k}^n s^{n - j} (1 - s)^{j - k} c(n, j) S(j, k)$. -/
theorem genQStirlingSecond_one_left_eq_sum_stirling {R : Type*} [CommRing R]
    (s : ℕ) (h : R) (n k : ℕ) :
    genQStirlingSecond s h (1 : R) n k =
      h ^ (n - k) * ∑ j ∈ Finset.Icc k n,
        (s : R) ^ (n - j) * (1 - (s : R)) ^ (j - k) *
          (Nat.stirlingFirst n j : R) * (Nat.stirlingSecond j k : R) := by
  have h1 := genQStirlingSecond_eq_sum_tildeQStirling s h (1 : Rˣ) n k
  simp only [Units.val_one, inv_one, one_zpow, QAnalogue.qInt_one_left,
    QAnalogue.signedQInt_one_left, Int.cast_sub, Int.cast_natCast, Int.cast_one, neg_sub,
    mul_one, tildeQStirlingFirst_one_left_eq_stirlingFirst,
    QAnalogue.tildeQStirlingSecond_one_left] at h1
  exact h1

end ExpansionExp1

section GenQStirlingFirstAndOrthogonality

variable {R : Type*} [CommRing R]

/-- Dual generalized $q$-Stirling numbers $c_{s,h,q}[n, k]$ over a
commutative ring `R` with unit `q : Rˣ`, satisfying $c_{s,h,q}[0, 0] = 1$,
$c_{s,h,q}[0, k + 1] = 0$, $c_{s,h,q}[n + 1, 0] = 0$, and
$c_{s,h,q}[n + 1, k + 1] = q^{(s - 1)n - s k} c_{s,h,q}[n, k] +
h [(s - 1)n - s(k + 1)]_q c_{s,h,q}[n, k + 1]$. -/
def genQStirlingFirst (s : ℕ) (h : R) (q : Rˣ) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      ((q ^ ((s - 1 : ℤ) * n - (s : ℤ) * k) : Rˣ) : R) * genQStirlingFirst s h q n k +
        h * QAnalogue.signedQInt q ((s - 1 : ℤ) * n - (s : ℤ) * (k + 1)) *
          genQStirlingFirst s h q n (k + 1)

/-- Structural unfolding of `genQStirlingFirst`. -/
lemma genQStirlingFirst_def (s : ℕ) (h : R) (q : Rˣ) (n k : ℕ) :
    genQStirlingFirst s h q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
          ((q ^ ((s - 1 : ℤ) * n - (s : ℤ) * k) : Rˣ) : R) * genQStirlingFirst s h q n k +
            h * QAnalogue.signedQInt q ((s - 1 : ℤ) * n - (s : ℤ) * (k + 1)) *
              genQStirlingFirst s h q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base case $c_{s,h,q}[0, 0] = 1$. -/
@[grind =] lemma genQStirlingFirst_zero_zero (s : ℕ) (h : R) (q : Rˣ) :
    genQStirlingFirst s h q 0 0 = 1 := by rfl

/-- Top-row vanishing $c_{s,h,q}[0, k + 1] = 0$. -/
@[grind =] lemma genQStirlingFirst_zero_succ (s : ℕ) (h : R) (q : Rˣ) (k : ℕ) :
    genQStirlingFirst s h q 0 (k + 1) = 0 := by rfl

/-- Left-column vanishing $c_{s,h,q}[n + 1, 0] = 0$. -/
@[simp, grind =] lemma genQStirlingFirst_succ_zero (s : ℕ) (h : R) (q : Rˣ) (n : ℕ) :
    genQStirlingFirst s h q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence for `genQStirlingFirst`. -/
@[simp, grind =] lemma genQStirlingFirst_succ_succ (s : ℕ) (h : R) (q : Rˣ) (n k : ℕ) :
    genQStirlingFirst s h q (n + 1) (k + 1) =
      ((q ^ ((s - 1 : ℤ) * n - (s : ℤ) * k) : Rˣ) : R) * genQStirlingFirst s h q n k +
        h * QAnalogue.signedQInt q ((s - 1 : ℤ) * n - (s : ℤ) * (k + 1)) *
          genQStirlingFirst s h q n (k + 1) := by rfl

/-- Vanishing of $c_{s,h,q}[n, k]$ above the diagonal ($n < k$). -/
@[simp, grind =] lemma genQStirlingFirst_of_lt (s : ℕ) (h : R) (q : Rˣ) {n k : ℕ}
    (hkn : n < k) : genQStirlingFirst s h q n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkn.ne'; rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd hkn (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ hkn
      rw [genQStirlingFirst_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, mul_zero,
        add_zero]

/-- Diagonal evaluation $c_{s,h,q}[n, n] = q^{-\binom{n}{2}}$. -/
@[simp, grind =] lemma genQStirlingFirst_self (s : ℕ) (h : R) (q : Rˣ) (n : ℕ) :
    genQStirlingFirst s h q n n = ((q ^ (-(n.choose 2 : ℤ)) : Rˣ) : R) := by
  induction n with
  | zero => simp [genQStirlingFirst_zero_zero]
  | succ n ih =>
    rw [genQStirlingFirst_succ_succ, ih, genQStirlingFirst_of_lt s h q (Nat.lt_succ_self n),
      mul_zero, add_zero, zpow_mul_zpow_val, choose_two_succ_int]
    congr 2
    ring

/-- Bridge between `genStirlingA` with negated dual weights and `genQStirlingFirst`:
$A^{-\mathbf{w}, -\mathbf{v}}_{n, k} =
q^{s\binom{k}{2} - (s - 1)\binom{n}{2}} c_{s,h,q}[n, k]$. -/
theorem genStirlingA_neg_stirlingWeight (q : Rˣ) (s : ℕ) (h : R) (n k : ℕ) :
    genStirlingA (-stirlingWeightW q s h) (-stirlingWeightV q s h) n k =
      ((q ^ ((s : ℤ) * (k.choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
        genQStirlingFirst s h q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [genStirlingA_succ_zero, genQStirlingFirst_succ_zero, mul_zero, ih 0]
      rcases n with _ | n <;> simp
    | succ k =>
      rw [genStirlingA_succ_succ, ih k, ih (k + 1), genQStirlingFirst_succ_succ]
      simp only [Pi.neg_apply, stirlingWeightW_apply, stirlingWeightV_apply]
      have hsub : -(h * ((q⁻¹ : Rˣ) : R) * -QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * n)) +
          -(h * ((q⁻¹ : Rˣ) : R) * QAnalogue.qInt ((q⁻¹ : Rˣ) : R) (s * (k + 1))) =
          h * ((q⁻¹ : Rˣ) : R) * (QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * n) -
            QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s : ℤ) * (k + 1))) := by
        rw [← QAnalogue.signedQInt_natCast (q⁻¹ : Rˣ) (s * (k + 1)), Nat.cast_mul]
        push_cast; ring
      rw [hsub, mul_assoc h ((q⁻¹ : Rˣ) : R),
        zpow_sub_signedQInt_eq q ((s - 1 : ℤ) * n) ((s : ℤ) * (k + 1))]
      have hexp1 : (s : ℤ) * (k.choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ) =
          ((s : ℤ) * ((k + 1).choose 2 : ℤ) - (s - 1 : ℤ) * ((n + 1).choose 2 : ℤ)) +
            ((s - 1 : ℤ) * n - (s : ℤ) * k) := by
        rw [choose_two_succ_int k, choose_two_succ_int n]; ring
      have hexp2 : -((s - 1 : ℤ) * n) +
          ((s : ℤ) * ((k + 1).choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ)) =
          (s : ℤ) * ((k + 1).choose 2 : ℤ) - (s - 1 : ℤ) * ((n + 1).choose 2 : ℤ) := by
        rw [choose_two_succ_int n]; ring
      rw [mul_add (((q ^ ((s : ℤ) * ((k + 1).choose 2 : ℤ) -
        (s - 1 : ℤ) * ((n + 1).choose 2 : ℤ)) : Rˣ) : R))]
      refine congr_arg₂ (· + · : R → R → R) ?_ ?_
      · have hq1 :
            ((q ^ ((s : ℤ) * (k.choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) =
              ((q ^ ((s : ℤ) * ((k + 1).choose 2 : ℤ) -
                (s - 1 : ℤ) * ((n + 1).choose 2 : ℤ)) : Rˣ) : R) *
              ((q ^ ((s - 1 : ℤ) * n - (s : ℤ) * k) : Rˣ) : R) := by
          rw [zpow_mul_zpow_val, ← hexp1]
        rw [hq1, mul_assoc]
      · have hq2 :
            ((q ^ (-((s - 1 : ℤ) * n)) : Rˣ) : R) *
              ((q ^ ((s : ℤ) * ((k + 1).choose 2 : ℤ) -
                (s - 1 : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) =
              ((q ^ ((s : ℤ) * ((k + 1).choose 2 : ℤ) -
                (s - 1 : ℤ) * ((n + 1).choose 2 : ℤ)) : Rˣ) : R) := by
          rw [zpow_mul_zpow_val, hexp2]
        rw [← hq2]; ring

/-- First orthogonality relation: for `m ≤ n`,
$\sum_{k = m}^n S_{s,h,q}[n, k] c_{s,h,q}[k, m] = \delta_{m, n}$. -/
theorem sum_genQStirlingSecond_mul_first (s : ℕ) (h : R) (q : Rˣ) {n m : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, genQStirlingSecond s h (q : R) n k * genQStirlingFirst s h q k m =
      if n = m then 1 else 0 := by
  have horth := sum_genStirlingA_mul_neg (stirlingWeightV q s h) (stirlingWeightW q s h) hmn
  simp_rw [genStirlingA_stirlingWeight, genStirlingA_neg_stirlingWeight] at horth
  have hterm : ∀ k ∈ Finset.Icc m n,
      ((q ^ ((s - 1 : ℤ) * (k.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
        genQStirlingSecond s h (q : R) n k *
        (((q ^ ((s : ℤ) * (m.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) : Rˣ) : R) *
          genQStirlingFirst s h q k m) =
        ((q ^ ((s : ℤ) * (m.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
          (genQStirlingSecond s h (q : R) n k * genQStirlingFirst s h q k m) := by
    intro k _
    have hexp : ((s - 1 : ℤ) * (k.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ)) +
        ((s : ℤ) * (m.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) =
        (s : ℤ) * (m.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ) := by ring
    have hq : ((q ^ ((s - 1 : ℤ) * (k.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
        ((q ^ ((s : ℤ) * (m.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) : Rˣ) : R) =
        ((q ^ ((s : ℤ) * (m.choose 2 : ℤ) - (s : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) := by
      rw [zpow_mul_zpow_val, hexp]
    rw [← hq]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at horth
  have hres := zpow_cancel_eq q _ horth
  rw [hres]
  split_ifs with heq
  · subst heq; simp
  · simp

/-- Second orthogonality relation: for `m ≤ n`,
$\sum_{k = m}^n c_{s,h,q}[n, k] S_{s,h,q}[k, m] = \delta_{m, n}$. -/
theorem sum_genQStirlingFirst_mul_second (s : ℕ) (h : R) (q : Rˣ) {n m : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, genQStirlingFirst s h q n k * genQStirlingSecond s h (q : R) k m =
      if n = m then 1 else 0 := by
  have horth := sum_genStirlingA_mul_neg (-stirlingWeightW q s h) (-stirlingWeightV q s h) hmn
  rw [neg_neg, neg_neg] at horth
  simp_rw [genStirlingA_neg_stirlingWeight, genStirlingA_stirlingWeight] at horth
  have hterm : ∀ k ∈ Finset.Icc m n,
      ((q ^ ((s : ℤ) * (k.choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
        genQStirlingFirst s h q n k *
        (((q ^ ((s - 1 : ℤ) * (m.choose 2 : ℤ) - (s : ℤ) * (k.choose 2 : ℤ)) : Rˣ) : R) *
          genQStirlingSecond s h (q : R) k m) =
        ((q ^ ((s - 1 : ℤ) * (m.choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
          (genQStirlingFirst s h q n k * genQStirlingSecond s h (q : R) k m) := by
    intro k _
    have hexp : ((s : ℤ) * (k.choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ)) +
        ((s - 1 : ℤ) * (m.choose 2 : ℤ) - (s : ℤ) * (k.choose 2 : ℤ)) =
        (s - 1 : ℤ) * (m.choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ) := by ring
    have hq : ((q ^ ((s : ℤ) * (k.choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) *
        ((q ^ ((s - 1 : ℤ) * (m.choose 2 : ℤ) - (s : ℤ) * (k.choose 2 : ℤ)) : Rˣ) : R) =
        ((q ^ ((s - 1 : ℤ) * (m.choose 2 : ℤ) - (s - 1 : ℤ) * (n.choose 2 : ℤ)) : Rˣ) : R) := by
      rw [zpow_mul_zpow_val, hexp]
    rw [← hq]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at horth
  have hres := zpow_cancel_eq q _ horth
  rw [hres]
  split_ifs with heq
  · subst heq; simp
  · simp

end GenQStirlingFirstAndOrthogonality

section RecurrencesXYZ

variable {R : Type*} [CommRing R]

private lemma weight_sum_eq_zpow_mul_signedQInt (q : Rˣ) (s : ℕ) (h : R) (a b : ℕ) :
    stirlingWeightV q s h a + stirlingWeightW q s h b =
      h * ((q ^ (-((s : ℤ) * a)) : Rˣ) : R) *
        QAnalogue.signedQInt q ((s : ℤ) * a - (s - 1 : ℤ) * b) := by
  simp only [stirlingWeightV_apply, stirlingWeightW_apply]
  have hsub : QAnalogue.qInt ((q⁻¹ : Rˣ) : R) (s * a) +
      -QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * b) =
      QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s : ℤ) * a) -
        QAnalogue.signedQInt (q⁻¹ : Rˣ) ((s - 1 : ℤ) * b) := by
    rw [← QAnalogue.signedQInt_natCast (q⁻¹ : Rˣ) (s * a), Nat.cast_mul s a, sub_eq_add_neg]
    ring
  rw [← mul_add, hsub, mul_assoc h, zpow_sub_signedQInt_eq, ← mul_assoc]

private lemma prod_zpow_units {ι : Type*} (S : Finset ι) (q : Rˣ) (f : ι → ℤ) :
    ∏ i ∈ S, ((q ^ f i : Rˣ) : R) = ((q ^ (∑ i ∈ S, f i) : Rˣ) : R) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_mul_zpow_val]

private lemma sum_Ico_nat_cast {j n : ℕ} (hjn : j ≤ n) :
    (∑ i ∈ Finset.Ico j n, (i : ℤ)) = (n.choose 2 : ℤ) - (j.choose 2 : ℤ) := by
  induction n with
  | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjn; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · simp
    · have hle : j ≤ n := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hle, ih hle, choose_two_succ_int n]; ring

private lemma choose_two_sub_choose_two_int {k j : ℕ} (hjk : j ≤ k) :
    (k.choose 2 : ℤ) - ((k - j).choose 2 : ℤ) =
      (j : ℤ) * k - ((j + 1).choose 2 : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left]
  clear hjk
  induction j with
  | zero => simp
  | succ j ih =>
    have hm : ((m + (j + 1)).choose 2 : ℤ) = ((m + j).choose 2 : ℤ) + (m + j : ℤ) := by
      rw [← Nat.add_assoc, choose_two_succ_int (m + j)]; push_cast; ring
    rw [Nat.add_comm (j + 1) m, hm, choose_two_succ_int (j + 1), Nat.add_comm m j]
    push_cast at ih ⊢; linarith

/-- Column-sum recurrence for `1 ≤ k` and all `n : ℕ`:
$$S_{s,h,q}[n, k] = \sum_{j = k}^n h^{n - j} q^{s(j - 1) - (s - 1)(k - 1)}
S_{s,h,q}[j - 1, k - 1] \prod_{i = j}^{n - 1} [si - (s - 1)k]_q.$$ -/
theorem genQStirlingSecond_recx (s : ℕ) (h : R) (q : Rˣ) {n k : ℕ} (hk : 1 ≤ k) :
    genQStirlingSecond s h (q : R) n k =
      ∑ j ∈ Finset.Icc k n,
        h ^ (n - j) * ((q ^ ((s : ℤ) * (j - 1) - (s - 1 : ℤ) * (k - 1)) : Rˣ) : R) *
          genQStirlingSecond s h (q : R) (j - 1) (k - 1) *
          ∏ i ∈ Finset.Ico j n, QAnalogue.signedQInt q ((s : ℤ) * i - (s - 1 : ℤ) * k) := by
  rcases lt_or_ge n k with hnk | hkn
  · simp [genQStirlingSecond_of_lt s h (q : R) hnk, Finset.Icc_eq_empty_of_lt hnk]
  · rw [genQStirlingSecond_eq_zpow_mul_genStirlingA,
      genStirlingA_eq_sum_succ_left (stirlingWeightV q s h) (stirlingWeightW q s h) hk,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hj1 : 1 ≤ j := Nat.le_trans hk hkj
    rw [genStirlingA_stirlingWeight]
    have hprod :
        ∏ i ∈ Finset.Ico j n, (stirlingWeightV q s h i + stirlingWeightW q s h k) =
          h ^ (n - j) * ((q ^ (-((s : ℤ) * ((n.choose 2 : ℤ) - (j.choose 2 : ℤ)))) : Rˣ) : R) *
            ∏ i ∈ Finset.Ico j n, QAnalogue.signedQInt q ((s : ℤ) * i - (s - 1 : ℤ) * k) := by
      simp_rw [weight_sum_eq_zpow_mul_signedQInt, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Ico, prod_zpow_units]
      congr 4
      have hsum : ∑ i ∈ Finset.Ico j n, -((s : ℤ) * i) =
          -((s : ℤ) * ((n.choose 2 : ℤ) - (j.choose 2 : ℤ))) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, sum_Ico_nat_cast hjn]
      exact hsum
    rw [hprod]
    have hexp :
        ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) +
          ((s - 1 : ℤ) * ((k - 1).choose 2 : ℤ) - (s : ℤ) * ((j - 1).choose 2 : ℤ)) +
          (-((s : ℤ) * ((n.choose 2 : ℤ) - (j.choose 2 : ℤ)))) =
          (s : ℤ) * (j - 1) - (s - 1 : ℤ) * (k - 1) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      simp only [Nat.add_sub_cancel, choose_two_succ_int]
      push_cast; ring
    rw [← hexp, ← zpow_mul_zpow_val, ← zpow_mul_zpow_val]
    ring

/-- Alternating upper-row recurrence for all `n, k : ℕ`:
$$S_{s,h,q}[n, k] = \sum_{j = k}^n (-h)^{j - k}
q^{s n (k - j - 1) + (s - 1)\binom{j + 1}{2} - (s - 1)\binom{k}{2}}
S_{s,h,q}[n + 1, j + 1] \prod_{i = k + 1}^j [sn - (s - 1)i]_q.$$ -/
theorem genQStirlingSecond_recy (s : ℕ) (h : R) (q : Rˣ) {n k : ℕ} :
    genQStirlingSecond s h (q : R) n k =
      ∑ j ∈ Finset.Icc k n,
        (-h) ^ (j - k) *
          ((q ^ ((s : ℤ) * n * ((k : ℤ) - j - 1) + (s - 1 : ℤ) * ((j + 1).choose 2 : ℤ) -
            (s - 1 : ℤ) * (k.choose 2 : ℤ)) : Rˣ) : R) *
          genQStirlingSecond s h (q : R) (n + 1) (j + 1) *
          ∏ i ∈ Finset.Icc (k + 1) j, QAnalogue.signedQInt q ((s : ℤ) * n - (s - 1 : ℤ) * i) := by
  rcases lt_or_ge n k with hnk | hkn
  · simp [genQStirlingSecond_of_lt s h (q : R) hnk, Finset.Icc_eq_empty_of_lt hnk]
  · rw [genQStirlingSecond_eq_zpow_mul_genStirlingA,
      genStirlingA_eq_sum_alternating (stirlingWeightV q s h) (stirlingWeightW q s h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
    rw [genStirlingA_stirlingWeight]
    have hcard : (Finset.Icc (k + 1) j).card = j - k := by rw [Nat.card_Icc]; omega
    have hprod :
        ∏ i ∈ Finset.Icc (k + 1) j, (stirlingWeightV q s h n + stirlingWeightW q s h i) =
          h ^ (j - k) * ((q ^ (-((s : ℤ) * n * ((j - k : ℕ) : ℤ))) : Rˣ) : R) *
            ∏ i ∈ Finset.Icc (k + 1) j, QAnalogue.signedQInt q ((s : ℤ) * n - (s - 1 : ℤ) * i) := by
      simp_rw [weight_sum_eq_zpow_mul_signedQInt, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      congr 2
      rw [← coe_zpow_ofNat, ← zpow_mul]
      congr 3
      ring
    rw [hprod]
    have hexp :
        ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) +
          ((s - 1 : ℤ) * ((j + 1).choose 2 : ℤ) - (s : ℤ) * ((n + 1).choose 2 : ℤ)) +
          (-((s : ℤ) * n * ((j - k : ℕ) : ℤ))) =
          (s : ℤ) * n * ((k : ℤ) - j - 1) + (s - 1 : ℤ) * ((j + 1).choose 2 : ℤ) -
            (s - 1 : ℤ) * (k.choose 2 : ℤ) := by
      rw [choose_two_succ_int n, Int.ofNat_sub hkj]; ring
    have hsign : (-1 : R) ^ (j - k) * h ^ (j - k) = (-h) ^ (j - k) := by
      rw [← mul_pow, neg_one_mul]
    rw [← hexp, ← hsign, ← zpow_mul_zpow_val, ← zpow_mul_zpow_val]
    ring

/-- Diagonal-step recurrence for `k < n`:
$$S_{s,h,q}[n, k] = \sum_{j = 0}^k h q^{j(sn - (s - 1)k) - \binom{j + 1}{2}}
[s(n - j - 1) - (s - 1)(k - j)]_q S_{s,h,q}[n - j - 1, k - j].$$ -/
theorem genQStirlingSecond_recz (s : ℕ) (h : R) (q : Rˣ) {n k : ℕ} (hkn : k < n) :
    genQStirlingSecond s h (q : R) n k =
      ∑ j ∈ Finset.range (k + 1),
        h * ((q ^ ((j : ℤ) * ((s : ℤ) * n - (s - 1 : ℤ) * k) -
          ((j + 1).choose 2 : ℤ)) : Rˣ) : R) *
          QAnalogue.signedQInt q ((s : ℤ) * (n - j - 1 : ℕ) - (s - 1 : ℤ) * (k - j : ℕ)) *
          genQStirlingSecond s h (q : R) (n - j - 1) (k - j) := by
  rw [genQStirlingSecond_eq_zpow_mul_genStirlingA,
    genStirlingA_eq_sum_diag_step (stirlingWeightV q s h) (stirlingWeightW q s h) hkn,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj1n : j + 1 ≤ n := Nat.le_trans (Nat.succ_le_succ hjk) hkn
  rw [weight_sum_eq_zpow_mul_signedQInt, genStirlingA_stirlingWeight]
  have hch_n : (n.choose 2 : ℤ) - ((n - j - 1).choose 2 : ℤ) - (n - j - 1 : ℕ) =
      (j : ℤ) * n - ((j + 1).choose 2 : ℤ) := by
    have hn1 : ((n - j).choose 2 : ℤ) = ((n - j - 1).choose 2 : ℤ) + (n - j - 1 : ℕ) := by
      have hpos : n - j = (n - j - 1) + 1 := by omega
      conv_lhs => rw [hpos, choose_two_succ_int]
    rw [← choose_two_sub_choose_two_int (Nat.le_trans hjk (Nat.le_of_lt hkn)), hn1]; ring
  have hch_k := choose_two_sub_choose_two_int hjk
  have hexp :
      ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) +
        (-((s : ℤ) * (n - j - 1 : ℕ))) +
        ((s - 1 : ℤ) * ((k - j).choose 2 : ℤ) - (s : ℤ) * ((n - j - 1).choose 2 : ℤ)) =
        (j : ℤ) * ((s : ℤ) * n - (s - 1 : ℤ) * k) - ((j + 1).choose 2 : ℤ) := by
    linear_combination (s : ℤ) * hch_n - (s - 1 : ℤ) * hch_k
  rw [← hexp, ← zpow_mul_zpow_val, ← zpow_mul_zpow_val]
  ring

end RecurrencesXYZ

section ExpansionExp2

/-- Inversion formula for Gaussian $q$-binomial coefficients: for `p : Rˣ` and `k ≤ n`,
$\binom{n}{k}_{1/p} = \binom{n}{k}_p p^{\binom{k}{2} + \binom{n - k}{2} - \binom{n}{2}}$. -/
theorem qBinom_inv_eq {R : Type*} [CommRing R] (p : Rˣ) {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom ((p⁻¹ : Rˣ) : R) n k =
      QAnalogue.qBinom (p : R) n k *
        ((p ^ ((k.choose 2 : ℤ) + ((n - k).choose 2 : ℤ) - (n.choose 2 : ℤ)) : Rˣ) : R) := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl : k = n := Nat.succ.inj heq; simp
      · have hkn : k ≤ n := by omega
        have hk1n : k + 1 ≤ n := by omega
        rw [QAnalogue.qBinom_succ_succ, ih hk1n, ih hkn, QAnalogue.qBinom_succ_succ']
        have hnk : ((n - k).choose 2 : ℤ) = ((n - (k + 1)).choose 2 : ℤ) + (n - (k + 1) : ℕ) := by
          have hpos : n - k = (n - (k + 1)) + 1 := by omega
          conv_lhs => rw [hpos, choose_two_succ_int]
        have he1 : -((k + 1 : ℕ) : ℤ) + (((k + 1).choose 2 : ℤ) +
            ((n - (k + 1)).choose 2 : ℤ) - (n.choose 2 : ℤ)) =
            ((k + 1).choose 2 : ℤ) + ((n - k).choose 2 : ℤ) - ((n + 1).choose 2 : ℤ) := by
          rw [choose_two_succ_int n, hnk, Int.ofNat_sub hk1n]; push_cast; ring
        have he2 : ((k.choose 2 : ℤ) + ((n - k).choose 2 : ℤ) - (n.choose 2 : ℤ)) =
            ((n - k : ℕ) : ℤ) + (((k + 1).choose 2 : ℤ) + ((n - k).choose 2 : ℤ) -
              ((n + 1).choose 2 : ℤ)) := by
          rw [choose_two_succ_int k, choose_two_succ_int n, Int.ofNat_sub hkn]; ring
        have hp1 : ((p⁻¹ : Rˣ) : R) ^ (k + 1) = ((p ^ (-((k + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
          rw [← coe_zpow_ofNat, inv_zpow, zpow_neg]
        have hp2 : (p : R) ^ (n - k) = ((p ^ ((n - k : ℕ) : ℤ) : Rˣ) : R) :=
          (coe_zpow_ofNat p (n - k)).symm
        rw [hp1, mul_left_comm _ (QAnalogue.qBinom (p : R) n (k + 1)),
          zpow_mul_zpow_val, he1, he2, add_mul]
        simp only [Nat.succ_sub_succ_eq_sub]
        congr 1
        rw [hp2, mul_comm ((p ^ ((n - k : ℕ) : ℤ) : Rˣ) : R) (QAnalogue.qBinom (p : R) n k),
          mul_assoc, zpow_mul_zpow_val]

/-- Denominator-cleared Gaussian $q$-binomial expansion over any commutative ring `R`, for
`q : Rˣ` and all `n, k : ℕ`:
$$(1 - q)^{n - k} S_{s,h,q}[n, k] = h^{n - k} \sum_{k \le t_1 \le t_2 \le t_3 \le n}
(-1)^{t_3 - t_2 + t_1 - k} q^{(s - 1)\binom{t_1 - k}{2} - (s - 1)\binom{t_1}{2} + s\binom{t_3}{2}}
\binom{t_3}{t_2} \binom{t_2}{t_1} \binom{n}{t_3}_{q^s} \binom{t_1}{k}_{q^{s - 1}}.$$ -/
theorem sub_one_pow_mul_genQStirlingSecond_eq_sum_qBinom {R : Type*} [CommRing R]
    (s : ℕ) (h : R) (q : Rˣ) {n k : ℕ} :
    (1 - (q : R)) ^ (n - k) * genQStirlingSecond s h (q : R) n k =
      h ^ (n - k) * ∑ t₃ ∈ Finset.Icc k n, ∑ t₂ ∈ Finset.Icc k t₃, ∑ t₁ ∈ Finset.Icc k t₂,
        (-1 : R) ^ (t₃ - t₂ + t₁ - k) *
          ((q ^ ((s - 1 : ℤ) * ((t₁ - k).choose 2 : ℤ) - (s - 1 : ℤ) * (t₁.choose 2 : ℤ) +
            (s : ℤ) * (t₃.choose 2 : ℤ)) : Rˣ) : R) *
          (t₃.choose t₂ : R) * (t₂.choose t₁ : R) *
          QAnalogue.qBinom ((q ^ (s : ℤ) : Rˣ) : R) n t₃ *
          QAnalogue.qBinom ((q ^ ((s : ℤ) - 1) : Rˣ) : R) t₁ k := by
  rcases lt_or_ge n k with hnk | hk
  · simp [genQStirlingSecond_of_lt s h (q : R) hnk, Finset.Icc_eq_empty_of_lt hnk]
  · let Q : Rˣ := q⁻¹
    let v' : ℕ → R := fun i ↦ ((Q ^ (s : ℤ) : Rˣ) : R) ^ i - 1
    let w' : ℕ → R := fun i ↦ -(((Q ^ ((s : ℤ) - 1) : Rˣ) : R) ^ i - 1)
    let v : ℕ → R := fun i ↦ ((Q ^ (s : ℤ) : Rˣ) : R) ^ i
    let w : ℕ → R := fun i ↦ -(((Q ^ ((s : ℤ) - 1) : Rˣ) : R) ^ i)
    have hsub := genStirlingA_sub_const (1 : R) (-1 : R) v w v' w'
      (fun i ↦ by dsimp [v, v']; ring) (fun i ↦ by dsimp [w, w']; ring) (n := n) (k := k)
    have hv' : v' = fun i ↦ ((Q : R) - 1) * stirlingWeightV0 q s i := by
      funext i
      dsimp [v', stirlingWeightV0]
      have hpow : ((Q ^ (s : ℤ) : Rˣ) : R) ^ i = (Q : R) ^ (s * i) := by
        rw [← coe_zpow_ofNat, ← zpow_mul, ← Nat.cast_mul s i, coe_zpow_ofNat]
      rw [hpow, ← QAnalogue.qInt_mul_sub_one (Q : R) (s * i), mul_comm ((Q : R) - 1)]
    have hw' : w' = fun i ↦ ((Q : R) - 1) * stirlingWeightW0 q s i := by
      funext i
      dsimp [w', stirlingWeightW0]
      have hm := QAnalogue.signedQInt_mul_sub_one Q ((s - 1 : ℤ) * i)
      rw [zpow_mul, coe_zpow_ofNat] at hm
      rw [← hm]; ring
    have hQsub : (Q : R) - 1 = ((q⁻¹ : Rˣ) : R) * (1 - (q : R)) := by
      dsimp [Q]; rw [mul_sub, mul_one, Units.inv_mul]
    have hLHS :
        (1 - (q : R)) ^ (n - k) * genQStirlingSecond s h (q : R) n k =
          h ^ (n - k) *
            ((q ^ ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) : Rˣ) : R) *
            genStirlingA v' w' n k := by
      rw [hv', hw', genStirlingA_smul, genQStirlingSecond_eq_zpow_mul_genStirlingA,
        genStirlingA_stirlingWeight_eq_smul, hQsub, mul_pow, mul_pow]
      ring
    rw [hLHS, hsub, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t₃ ht₃ ↦ ?_
    have ht₃n : t₃ ≤ n := (Finset.mem_Icc.mp ht₃).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
    have hkt₁ : k ≤ t₁ := (Finset.mem_Icc.mp ht₁).1
    have hgv : genStirlingA v 0 n t₃ =
        (((Q ^ (s : ℤ) : Rˣ) : R) ^ ((n - t₃).choose 2)) *
          QAnalogue.qBinom ((Q ^ (s : ℤ) : Rˣ) : R) n t₃ :=
      genStirlingA_zero_right_pow _
    have hgw : genStirlingA 0 w t₁ k =
        (-1 : R) ^ (t₁ - k) * QAnalogue.qBinom ((Q ^ ((s : ℤ) - 1) : Rˣ) : R) t₁ k := by
      have hw_eq : w = fun i ↦ (-1 : R) * (((Q ^ ((s : ℤ) - 1) : Rˣ) : R) ^ i) :=
        funext fun i ↦ by dsimp [w]; ring
      rw [hw_eq, genStirlingA_smul_right, genStirlingA_zero_left_pow]
    have hbin1 : QAnalogue.qBinom ((Q ^ (s : ℤ) : Rˣ) : R) n t₃ =
        QAnalogue.qBinom ((q ^ (s : ℤ) : Rˣ) : R) n t₃ *
          ((q ^ ((s : ℤ) * ((t₃.choose 2 : ℤ) + ((n - t₃).choose 2 : ℤ) -
            (n.choose 2 : ℤ))) : Rˣ) : R) := by
      have hq := qBinom_inv_eq (q ^ (s : ℤ)) ht₃n
      rw [show ((q ^ (s : ℤ))⁻¹ : Rˣ) = Q ^ (s : ℤ) from by dsimp [Q]; rw [inv_zpow]] at hq
      rw [hq, ← zpow_mul]
    have hbin2 : QAnalogue.qBinom ((Q ^ ((s : ℤ) - 1) : Rˣ) : R) t₁ k =
        QAnalogue.qBinom ((q ^ ((s : ℤ) - 1) : Rˣ) : R) t₁ k *
          ((q ^ (((s : ℤ) - 1) * ((k.choose 2 : ℤ) + ((t₁ - k).choose 2 : ℤ) -
            (t₁.choose 2 : ℤ))) : Rˣ) : R) := by
      have hq := qBinom_inv_eq (q ^ ((s : ℤ) - 1)) hkt₁
      rw [show ((q ^ ((s : ℤ) - 1))⁻¹ : Rˣ) = Q ^ ((s : ℤ) - 1) from by
        dsimp [Q]; rw [inv_zpow]] at hq
      rw [hq, ← zpow_mul]
    have hqpow : ((Q ^ (s : ℤ) : Rˣ) : R) ^ ((n - t₃).choose 2) =
        ((q ^ (-((s : ℤ) * ((n - t₃).choose 2 : ℤ))) : Rˣ) : R) := by
      dsimp [Q]; rw [← coe_zpow_ofNat, inv_zpow, ← zpow_neg, ← zpow_mul]
      congr 2; ring
    rw [hgv, hgw, hbin1, hbin2, hqpow]
    have hexp_q :
        ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ)) +
          (-((s : ℤ) * ((n - t₃).choose 2 : ℤ))) +
          (s : ℤ) * ((t₃.choose 2 : ℤ) + ((n - t₃).choose 2 : ℤ) - (n.choose 2 : ℤ)) +
          ((s : ℤ) - 1) * ((k.choose 2 : ℤ) + ((t₁ - k).choose 2 : ℤ) - (t₁.choose 2 : ℤ)) =
          (s - 1 : ℤ) * ((t₁ - k).choose 2 : ℤ) - (s - 1 : ℤ) * (t₁.choose 2 : ℤ) +
            (s : ℤ) * (t₃.choose 2 : ℤ) := by ring
    have hpow_neg1 : (-1 : R) ^ (t₃ - t₂) * (-(-1 : R)) ^ (t₂ - t₁) * (-1 : R) ^ (t₁ - k) =
        (-1 : R) ^ (t₃ - t₂ + t₁ - k) := by
      rw [neg_neg, one_pow, mul_one, ← pow_add,
        show t₃ - t₂ + t₁ - k = (t₃ - t₂) + (t₁ - k) by omega]
    rw [← hexp_q, ← hpow_neg1, ← zpow_mul_zpow_val, ← zpow_mul_zpow_val, ← zpow_mul_zpow_val]
    ring

/-- Field form of the Gaussian $q$-binomial expansion: over a field `K` with `q ≠ 0`, `q ≠ 1`,
and all `n, k : ℕ`:
$$S_{s,h,q}[n, k] = h^{n - k} (1 - q)^{k - n}
\sum_{k \le t_1 \le t_2 \le t_3 \le n} (-1)^{t_3 - t_2 + t_1 - k}
q^{(s - 1)\binom{t_1 - k}{2} - (s - 1)\binom{t_1}{2} + s\binom{t_3}{2}}
\binom{t_3}{t_2} \binom{t_2}{t_1} \binom{n}{t_3}_{q^s} \binom{t_1}{k}_{q^{s - 1}}.$$ -/
theorem genQStirlingSecond_eq_sum_qBinom {K : Type*} [Field K]
    (s : ℕ) (h q : K) (hq0 : q ≠ 0) (hq1 : q ≠ 1) {n k : ℕ} :
    genQStirlingSecond s h q n k =
      h ^ (n - k) * (1 - q) ^ ((k : ℤ) - n) *
        ∑ t₃ ∈ Finset.Icc k n, ∑ t₂ ∈ Finset.Icc k t₃, ∑ t₁ ∈ Finset.Icc k t₂,
          (-1 : K) ^ (t₃ - t₂ + t₁ - k) *
            q ^ ((s - 1 : ℤ) * ((t₁ - k).choose 2 : ℤ) - (s - 1 : ℤ) * (t₁.choose 2 : ℤ) +
              (s : ℤ) * (t₃.choose 2 : ℤ)) *
            (t₃.choose t₂ : K) * (t₂.choose t₁ : K) *
            QAnalogue.qBinom (q ^ (s : ℤ)) n t₃ *
            QAnalogue.qBinom (q ^ ((s : ℤ) - 1)) t₁ k := by
  rcases lt_or_ge n k with hnk | hk
  · simp [genQStirlingSecond_of_lt s h q hnk, Finset.Icc_eq_empty_of_lt hnk]
  · let qᵤ : Kˣ := Units.mk0 q hq0
    have hsub := congrArg (fun x ↦ (1 - q) ^ ((k : ℤ) - n) * x)
      (sub_one_pow_mul_genQStirlingSecond_eq_sum_qBinom s h qᵤ (n := n) (k := k))
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    have hexp : ((k : ℤ) - n) + ((n - k : ℕ) : ℤ) = 0 := by rw [Int.ofNat_sub hk]; ring
    have hcancel : (1 - q) ^ ((k : ℤ) - n) * (1 - q) ^ (n - k) = 1 := by
      rw [← zpow_natCast (1 - q) (n - k), ← zpow_add₀ h1q, hexp, zpow_zero]
    dsimp only [qᵤ] at hsub
    simp only [Units.val_mk0, Units.val_zpow_eq_zpow_val] at hsub
    rw [← mul_assoc, hcancel, one_mul] at hsub
    simpa [mul_left_comm, mul_assoc] using hsub

end ExpansionExp2

section LagrangeInterpolation

/-- Explicit Lagrange interpolation formula for $A^{\mathbf{v}, \mathbf{w}}_{n, k}$ over any
field `K` when `w 0, ..., w k` are pairwise distinct:
$$A^{\mathbf{v}, \mathbf{w}}_{n, k} = \sum_{j = 0}^k
\frac{\prod_{i = 0}^{n - 1} (w_j + v_i)}{\prod_{i = 0, i \neq j}^k (w_j - w_i)}.$$ -/
theorem genStirlingA_eq_sum_lagrange {K : Type*} [Field K] (v w : ℕ → K) (n k : ℕ)
    (hw : Pairwise fun i j : Fin (k + 1) ↦ w i ≠ w j) :
    genStirlingA v w n k =
      ∑ j ∈ Finset.range (k + 1),
        (∏ i ∈ Finset.range n, (w j + v i)) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, (w j - w i) := by
  have hinj : Set.InjOn w (Finset.range (k + 1)) := fun i hi j hj hij ↦ by
    by_contra hne
    exact hw (by simp [Fin.ext_iff, hne] :
      (⟨i, Finset.mem_range.mp hi⟩ : Fin (k + 1)) ≠ ⟨j, Finset.mem_range.mp hj⟩) hij
  let P : ℕ → Polynomial K := fun r ↦ Lagrange.nodal (Finset.range r) w
  have hinner : ∀ r : ℕ,
      (∑ j ∈ Finset.range (k + 1),
        (P r).eval (w j) / ∏ i ∈ (Finset.range (k + 1)).erase j, (w j - w i)) =
      if r = k then 1 else 0 := by
    intro r
    rcases le_or_gt r k with hrk | hkr
    · have hdeg : (P r).degree < (Finset.range (k + 1)).card := by
        rw [Lagrange.degree_nodal, Finset.card_range, Finset.card_range]
        exact Nat.cast_lt.mpr (Nat.lt_succ_of_le hrk)
      have hcoeff := (Lagrange.coeff_eq_sum hinj hdeg).symm
      rw [Finset.card_range, Nat.add_sub_cancel] at hcoeff
      rw [hcoeff]
      split_ifs with heq
      · have hmon : (P r).Monic := Lagrange.nodal_monic
        have hnat : (P r).natDegree = k := by
          rw [Lagrange.natDegree_nodal, Finset.card_range, heq]
        rw [← hnat]
        exact hmon.leadingCoeff
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Lagrange.natDegree_nodal, Finset.card_range]; exact lt_of_le_of_ne hrk heq)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkr.ne']
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Lagrange.eval_nodal_at_node (Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hj; omega)), zero_div]
  have hswap :
      (∑ j ∈ Finset.range (k + 1),
        (∏ i ∈ Finset.range n, (w j + v i)) /
          ∏ i ∈ (Finset.range (k + 1)).erase j, (w j - w i)) =
      ∑ r ∈ Finset.range (n + 1), genStirlingA v w n r *
        ∑ j ∈ Finset.range (k + 1),
          (P r).eval (w j) / ∏ i ∈ (Finset.range (k + 1)).erase j, (w j - w i) := by
    simp_rw [prod_add_eq_sum_genStirlingA_mul_prod_sub v w _ n,
      show ∀ r j, (∏ i ∈ Finset.range r, (w j - w i)) = (P r).eval (w j) from
        fun _ _ ↦ Lagrange.eval_nodal.symm,
      Finset.sum_div, Finset.mul_sum, mul_div_assoc']
    exact Finset.sum_comm
  rw [hswap]
  simp_rw [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hkn
  · rfl
  · exact genStirlingA_of_lt v w (Nat.not_lt.mp hkn)

/-- Explicit Lagrange interpolation formula for $S_{s,h,q}[n, k]$ over a field `K` with `q : Kˣ`
when the nodes $\{[(s - 1)i]_{1/q}\}_{i = 0}^k$ are pairwise distinct:
$$S_{s,h,q}[n, k] = h^{n - k} q^{s\binom{n}{2} - (s - 1)\binom{k}{2} - (n - k)}
\sum_{j = 0}^k \frac{\prod_{i = 0}^{n - 1} ([si]_{1/q} - [(s - 1)j]_{1/q})}
{\prod_{i = 0, i \neq j}^k ([(s - 1)i]_{1/q} - [(s - 1)j]_{1/q})}.$$ -/
theorem genQStirlingSecond_eq_sum_lagrange {K : Type*} [Field K] (s : ℕ) (h : K) (q : Kˣ)
    (n k : ℕ)
    (hw : Pairwise fun i j : Fin (k + 1) ↦
      QAnalogue.signedQInt (q⁻¹ : Kˣ) ((s - 1 : ℤ) * i) ≠
        QAnalogue.signedQInt (q⁻¹ : Kˣ) ((s - 1 : ℤ) * j)) :
    genQStirlingSecond s h (q : K) n k =
      h ^ (n - k) *
        ((q ^ ((s : ℤ) * (n.choose 2 : ℤ) - (s - 1 : ℤ) * (k.choose 2 : ℤ) -
          n + k) : Kˣ) : K) *
        ∑ j ∈ Finset.range (k + 1),
          (∏ i ∈ Finset.range n,
            (QAnalogue.qInt ((q⁻¹ : Kˣ) : K) (s * i) -
              QAnalogue.signedQInt (q⁻¹ : Kˣ) ((s - 1 : ℤ) * j))) /
          ∏ i ∈ (Finset.range (k + 1)).erase j,
            (QAnalogue.signedQInt (q⁻¹ : Kˣ) ((s - 1 : ℤ) * i) -
              QAnalogue.signedQInt (q⁻¹ : Kˣ) ((s - 1 : ℤ) * j)) := by
  have hlag := genStirlingA_eq_sum_lagrange (stirlingWeightV0 q s) (stirlingWeightW0 q s) n k
    (fun _ _ hij heq ↦ hw hij (neg_inj.mp heq))
  simp only [stirlingWeightW0_apply, stirlingWeightV0_apply, neg_add_eq_sub, neg_sub_neg] at hlag
  rw [← hlag]
  rcases lt_or_ge n k with hnk | hkn
  · rw [genQStirlingSecond_of_lt s h (q : K) hnk, genStirlingA_of_lt _ _ hnk, mul_zero]
  · rw [genQStirlingSecond_eq_zpow_mul_genStirlingA, genStirlingA_stirlingWeight_eq_smul,
      ← mul_assoc]
    congr 1
    have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := Int.ofNat_sub hkn
    rw [mul_pow, ← coe_zpow_ofNat q⁻¹ (n - k), inv_zpow, ← zpow_neg, ← mul_assoc,
      mul_comm _ (h ^ (n - k)), mul_assoc (h ^ (n - k)), zpow_mul_zpow_val, hsub]
    congr 3; ring

/-- Joint-hypothesis non-vacuity witness for `genQStirlingSecond_eq_sum_lagrange` and
`genStirlingA_eq_sum_lagrange`: at `s = 2`, `h = 1`, `q = 2`, `n = 3`, `k = 2` over `ℚ`, the nodes
`[(2 - 1)i]_{1/q}` are pairwise distinct and both sides equal `14`. -/
theorem genQStirlingSecond_lagrange_nonempty_witness :
    let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    (Pairwise fun i j : Fin (2 + 1) ↦
      QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * i) ≠
        QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * j)) ∧
      genQStirlingSecond 2 (1 : ℚ) (q : ℚ) 3 2 = 14 ∧
      ((1 : ℚ) ^ (3 - 2) *
        ((q ^ ((2 : ℤ) * (Nat.choose 3 2 : ℤ) - (2 - 1 : ℤ) * (Nat.choose 2 2 : ℤ) -
          3 + 2) : ℚˣ) : ℚ) *
        ∑ j ∈ Finset.range (2 + 1),
          (∏ i ∈ Finset.range 3,
            (QAnalogue.qInt ((q⁻¹ : ℚˣ) : ℚ) (2 * i) -
              QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * j))) /
          ∏ i ∈ (Finset.range (2 + 1)).erase j,
            (QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * i) -
              QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * j))) = 14 := by
  intro q
  have hs2 : QAnalogue.signedQInt (q⁻¹ : ℚˣ) 2 = 3 / 2 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, QAnalogue.signedQInt_natCast, QAnalogue.qInt_succ]
    norm_num [q]
  have hw : Pairwise fun i j : Fin (2 + 1) ↦
      QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * i) ≠
        QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hij |
      (norm_num [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        QAnalogue.signedQInt_zero, QAnalogue.signedQInt_one, hs2])
  have hl : genQStirlingSecond 2 (1 : ℚ) (q : ℚ) 3 2 = 14 := by
    simp [genQStirlingSecond_succ_succ, genQStirlingSecond_succ_zero, genQStirlingSecond_self,
      QAnalogue.qInt_succ, q]; norm_num
  exact ⟨hw, hl, (genQStirlingSecond_eq_sum_lagrange 2 (1 : ℚ) q 3 2 hw).symm.trans hl⟩

/-- Counterexample over `ℚ` at `s = 2`, `h = 1`, `q = -1`, `n = 3`, `k = 2` showing that `s ≠ 1`
alone does not ensure distinct interpolation nodes or nonvanishing denominators when `q ^ (s - 1)`
is a root of unity of order `≤ k` (and at `n = 3`, `k = 3`, even the totalized sum disagrees). -/
theorem genQStirlingSecond_lagrange_root_of_unity_counterexample :
    let q : ℚˣ := -1
    (2 : ℕ) ≠ 1 ∧
      (¬ Pairwise fun i j : Fin (2 + 1) ↦
        QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * i) ≠
          QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * j)) ∧
      (∏ i ∈ (Finset.range (2 + 1)).erase 0,
        (QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * i) -
          QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * 0))) = 0 ∧
      genQStirlingSecond 2 (1 : ℚ) (q : ℚ) 3 3 ≠
        (1 : ℚ) ^ (3 - 3) *
          ((q ^ ((2 : ℤ) * (Nat.choose 3 2 : ℤ) - (2 - 1 : ℤ) * (Nat.choose 3 2 : ℤ) -
            3 + 3) : ℚˣ) : ℚ) *
          ∑ j ∈ Finset.range (3 + 1),
            (∏ i ∈ Finset.range 3,
              (QAnalogue.qInt ((q⁻¹ : ℚˣ) : ℚ) (2 * i) -
                QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * j))) /
            ∏ i ∈ (Finset.range (3 + 1)).erase j,
              (QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * i) -
                QAnalogue.signedQInt (q⁻¹ : ℚˣ) ((2 - 1 : ℤ) * j)) := by
  have hs2 : QAnalogue.signedQInt (-1 : ℚˣ) 2 = 0 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, QAnalogue.signedQInt_natCast]
    norm_num [QAnalogue.qInt_succ]
  have hs3 : QAnalogue.signedQInt (-1 : ℚˣ) 3 = 1 := by
    rw [show (3 : ℤ) = (3 : ℕ) from rfl, QAnalogue.signedQInt_natCast]
    norm_num [QAnalogue.qInt_succ]
  refine ⟨by decide, fun hp ↦ ?_, ?_, ?_⟩
  · have h02 := hp (by decide : (0 : Fin 3) ≠ 2); simp [hs2] at h02
  · exact Finset.prod_eq_zero (by decide : 2 ∈ (Finset.range 3).erase 0) (by simp [hs2])
  · have hden : ∀ j ∈ Finset.range 4,
        (∏ i ∈ (Finset.range 4).erase j,
          (QAnalogue.signedQInt ((-1 : ℚˣ)⁻¹) ((2 - 1 : ℤ) * i) -
            QAnalogue.signedQInt ((-1 : ℚˣ)⁻¹) ((2 - 1 : ℤ) * j))) = 0 := by
      intro j hj
      have hj4 := Finset.mem_range.mp hj
      interval_cases j
      · exact Finset.prod_eq_zero (by decide : 2 ∈ _) (by simp [hs2])
      · exact Finset.prod_eq_zero (by decide : 3 ∈ _) (by simp [hs3])
      · exact Finset.prod_eq_zero (by decide : 0 ∈ _) (by simp [hs2])
      · exact Finset.prod_eq_zero (by decide : 1 ∈ _) (by simp [hs3])
    rw [Finset.sum_eq_zero fun j hj ↦ by rw [hden j hj, div_zero], mul_zero,
      genQStirlingSecond_self]; norm_num

end LagrangeInterpolation

end Papers.arxiv_1407_3343

end
