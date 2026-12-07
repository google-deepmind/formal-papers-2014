module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v7, https://arxiv.org/abs/1407.3343v7. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.WeightedStirling
public import PaperLib.Combinatorics.Enumerative.QStirling
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Matrix Identities, Recurrences, and Carlitz Identities for Weighted Stirling Arrays

This module formalizes the matrix factorization, triangular orthogonality, dual rising/falling
product inverse relations, row-shift convolution (Theorem 2), recurrences (Theorem 5), Carlitz
$q$-binomial inversion pair (Eq. (19)), and generalized Carlitz shift identities (Theorem 7) for
the two-weight generalized Stirling array $A^{\mathbf{v}, \mathbf{w}}_{n, k}$ from Section 2 of
Roberto B. Corcino, Richell O. Celeste, and Ken Joffaniel M. Gonzales, *Generalized $q$-Stirling
numbers and normal ordering* (`arXiv:1407.3343v7`).

## Main declarations

- `Papers.arxiv_1407_3343.genStirlingMatrix`,
  `Papers.arxiv_1407_3343.genStirlingA_eq_sum_mul`,
  `Papers.arxiv_1407_3343.genStirlingMatrix_eq_mul`,
  `Papers.arxiv_1407_3343.prod_add_eq_sum_genStirlingA_mul_prod_sub`,
  `Papers.arxiv_1407_3343.prod_sub_eq_sum_genStirlingA_mul_prod_add`,
  `Papers.arxiv_1407_3343.sum_genStirlingA_mul_neg`,
  `Papers.arxiv_1407_3343.genStirlingMatrix_mul_neg`,
  `Papers.arxiv_1407_3343.neg_genStirlingMatrix_mul`,
  `Papers.arxiv_1407_3343.genStirlingA_neg_left_eq_neg_one_pow_mul`,
  `Papers.arxiv_1407_3343.genStirlingMatrix_zero_left_mul_neg`,
  `Papers.arxiv_1407_3343.genStirlingA_add`:
  truncated $N \times N$ Stirling matrices, entrywise and matrix factorization (Eq. (7)), dual
  rising/falling product expansions (Eqs. (9)--(10)), triangular and matrix orthogonality
  (Eq. (8)), and row-shift convolution (Eq. (11)).
- `Papers.arxiv_1407_3343.genStirlingA_eq_sum_succ_left`,
  `Papers.arxiv_1407_3343.genStirlingA_eq_sum_alternating`,
  `Papers.arxiv_1407_3343.genStirlingA_eq_sum_diag_step`:
  column-sum (Eq. (13)), alternating upper-row (Eq. (14)), and diagonal-step (Eq. (15))
  recurrences.
- `Papers.arxiv_1407_3343.genStirlingA_const_left_eq_choose`,
  `Papers.arxiv_1407_3343.genStirlingA_const_right_eq_choose`,
  `Papers.arxiv_1407_3343.genStirlingA_add_const`,
  `Papers.arxiv_1407_3343.genStirlingA_sub_const`,
  `Papers.arxiv_1407_3343.genStirlingA_zero_left_qInt`,
  `Papers.arxiv_1407_3343.genStirlingA_zero_left_pow`,
  `Papers.arxiv_1407_3343.genStirlingA_zero_right_pow`,
  `Papers.arxiv_1407_3343.carlitz_qBinom_eq_sum_tildeQStirlingSecond`,
  `Papers.arxiv_1407_3343.sub_one_pow_mul_tildeQStirlingSecond_eq_sum`:
  constant-weight binomial specializations, generalized Carlitz shift identities
  (Eqs. (20)--(21)), specializations to Carlitz $q$-Stirling numbers and Gaussian $q$-binomial
  coefficients, and Carlitz's inversion pair (Eq. (19)).

## Source correspondence

Formalizes Theorem 2 (Eqs. (7)--(11)), Theorem 5 (Eqs. (13)--(15)), Carlitz's inversion pair
(Eq. (19)), and Theorem 7 (Eqs. (20)--(21)) in Section 2 of
`main.tex` (`arXiv:1407.3343v7`).

## Formalization Notes

- In Theorem 5 (`main.tex:214-219`), Eq. (13) requires `1 ≤ k` (at $k = 0$ the index $k - 1 = -1$
  is out of range and the right-hand side fails to equal $A^{\mathbf{v}, \mathbf{w}}_{n, 0}$), and
  Eq. (15) requires `k < n` (at $k = n$ the right-hand side fails to equal
  $A^{\mathbf{v}, \mathbf{w}}_{n, n} = 1$).
-/

public section

namespace Papers.arxiv_1407_3343

section MatrixAndAlgebraicIdentities

/-- The $N \times N$ truncated generalized Stirling matrix
$\left[A^{\mathbf{v}, \mathbf{w}}_{i, j}\right]_{0 \le i, j < N}$ over a semiring `K`. -/
@[expose] def genStirlingMatrix {K : Type*} [Semiring K] (v w : ℕ → K) (N : ℕ) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦ genStirlingA v w i.val j.val

/-- Definition unfolding of `genStirlingMatrix` in a semiring `K`. -/
lemma genStirlingMatrix_def {K : Type*} [Semiring K] (v w : ℕ → K) (N : ℕ) :
    genStirlingMatrix v w N = Matrix.of fun i j ↦ genStirlingA v w i.val j.val := rfl

/-- Entrywise evaluation of `genStirlingMatrix` in a semiring `K`. -/
@[simp, grind =] lemma genStirlingMatrix_apply {K : Type*} [Semiring K]
    (v w : ℕ → K) (N : ℕ) (i j : Fin N) :
    genStirlingMatrix v w N i j = genStirlingA v w i.val j.val := rfl

private lemma sum_fin_eq_sum_Icc {K : Type*} [AddCommMonoid K]
    (f : ℕ → K) (N : ℕ) (i j : Fin N)
    (hlo : ∀ k, k < j.val → f k = 0) (hhi : ∀ k, i.val < k → f k = 0) :
    ∑ k : Fin N, f k.val = ∑ k ∈ Finset.Icc j.val i.val, f k := by
  rw [Fin.sum_univ_eq_sum_range f N]
  refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
    (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 i.isLt)) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hkj | hik
  · exact hlo k hkj
  · exact hhi k hik

private lemma sum_Icc_succ_shift {K : Type*} [AddCommMonoid K] (f : ℕ → K) (k n : ℕ) :
    ∑ j ∈ Finset.Icc (k + 1) (n + 1), f (j - 1) = ∑ j ∈ Finset.Icc k n, f j := by
  refine Finset.sum_nbij (fun j ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have := (Finset.mem_Icc.mp hj₁).1
    have := (Finset.mem_Icc.mp hj₂).1
    dsimp only at heq
    omega
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
  · intro _ _
    rfl

/-- Matrix factorization identity
$A^{\mathbf{v}, \mathbf{w}}_{n, k} = \sum_{j = k}^n A^{\mathbf{v}, \mathbf{0}}_{n, j}
A^{\mathbf{0}, \mathbf{w}}_{j, k}$ over a commutative semiring `K`. -/
theorem genStirlingA_eq_sum_mul {K : Type*} [CommSemiring K] (v w : ℕ → K) (n k : ℕ) :
    genStirlingA v w n k =
      ∑ j ∈ Finset.Icc k n, genStirlingA v 0 n j * genStirlingA 0 w j k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [genStirlingA_succ_zero, ih 0]
      have hsplit : ∑ j ∈ Finset.Icc 0 (n + 1), genStirlingA v 0 (n + 1) j * genStirlingA 0 w j 0 =
          genStirlingA v 0 (n + 1) 0 * genStirlingA 0 w 0 0 +
          ∑ j ∈ Finset.Icc 1 (n + 1), genStirlingA v 0 (n + 1) j * genStirlingA 0 w j 0 := by
        rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le (n + 1)),
          Finset.sum_insert (by simp)]
        simp only [Nat.zero_add]
      have hterm : ∀ j ∈ Finset.Icc 1 (n + 1),
          genStirlingA v 0 (n + 1) j * genStirlingA 0 w j 0 =
            w 0 * (genStirlingA v 0 n (j - 1) * genStirlingA 0 w (j - 1) 0) +
            v n * (genStirlingA v 0 n j * genStirlingA 0 w j 0) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        rw [Nat.add_sub_cancel, genStirlingA_succ_succ, genStirlingA_succ_zero]
        simp only [Pi.zero_apply, add_zero, zero_add]
        ring
      rw [hsplit, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum,
        sum_Icc_succ_shift (fun m ↦ genStirlingA v 0 n m * genStirlingA 0 w m 0) 0 n]
      have hshift0 : ∑ j ∈ Finset.Icc 0 (n + 1), genStirlingA v 0 n j * genStirlingA 0 w j 0 =
          ∑ j ∈ Finset.Icc 0 n, genStirlingA v 0 n j * genStirlingA 0 w j 0 := by
        rw [Finset.sum_Icc_succ_top (Nat.zero_le (n + 1)),
          genStirlingA_of_lt v 0 (Nat.lt_succ_self n), zero_mul, add_zero]
      have h0split : ∑ j ∈ Finset.Icc 0 (n + 1), genStirlingA v 0 n j * genStirlingA 0 w j 0 =
          genStirlingA v 0 n 0 * genStirlingA 0 w 0 0 +
          ∑ j ∈ Finset.Icc 1 (n + 1), genStirlingA v 0 n j * genStirlingA 0 w j 0 := by
        rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le (n + 1)),
          Finset.sum_insert (by simp)]
        simp only [Nat.zero_add]
      have h0eq : genStirlingA v 0 (n + 1) 0 * genStirlingA 0 w 0 0 =
          v n * (genStirlingA v 0 n 0 * genStirlingA 0 w 0 0) := by
        simp [genStirlingA_succ_zero]
      rw [h0eq, add_left_comm (v n * _), ← mul_add (v n), ← h0split, hshift0]
      ring
    | succ k =>
      rcases lt_or_ge n k with hlt | hle
      · have h1 : n + 1 < k + 1 := Nat.succ_lt_succ hlt
        rw [genStirlingA_of_lt v w h1, Finset.Icc_eq_empty (by omega : ¬ k + 1 ≤ n + 1),
          Finset.sum_empty]
      · have hterm : ∀ j ∈ Finset.Icc (k + 1) (n + 1),
            genStirlingA v 0 (n + 1) j * genStirlingA 0 w j (k + 1) =
              genStirlingA v 0 n (j - 1) * genStirlingA 0 w (j - 1) k +
              w (k + 1) * (genStirlingA v 0 n (j - 1) * genStirlingA 0 w (j - 1) (k + 1)) +
              v n * (genStirlingA v 0 n j * genStirlingA 0 w j (k + 1)) := by
          intro j hj
          have hj1 : 1 ≤ j := Nat.le_trans (Nat.succ_pos k) (Finset.mem_Icc.mp hj).1
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
          rw [Nat.add_sub_cancel, genStirlingA_succ_succ, genStirlingA_succ_succ]
          simp only [Pi.zero_apply, add_zero, zero_add]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum,
          sum_Icc_succ_shift (fun m ↦ genStirlingA v 0 n m * genStirlingA 0 w m k) k n,
          sum_Icc_succ_shift (fun m ↦ genStirlingA v 0 n m * genStirlingA 0 w m (k + 1)) k n]
        have hkdrop : ∑ m ∈ Finset.Icc k n, genStirlingA v 0 n m * genStirlingA 0 w m (k + 1) =
            ∑ m ∈ Finset.Icc (k + 1) n, genStirlingA v 0 n m * genStirlingA 0 w m (k + 1) := by
          rw [← Finset.insert_Icc_add_one_left_eq_Icc hle, Finset.sum_insert (by simp),
            genStirlingA_of_lt 0 w (Nat.lt_succ_self k), mul_zero, zero_add]
        have hndrop : ∑ j ∈ Finset.Icc (k + 1) (n + 1),
              genStirlingA v 0 n j * genStirlingA 0 w j (k + 1) =
            ∑ j ∈ Finset.Icc (k + 1) n, genStirlingA v 0 n j * genStirlingA 0 w j (k + 1) := by
          rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hle),
            genStirlingA_of_lt v 0 (Nat.lt_succ_self n), zero_mul, add_zero]
        rw [hkdrop, hndrop, ← ih k, ← ih (k + 1), genStirlingA_succ_succ]
        ring

/-- Truncated matrix factorization identity
$\left[A^{\mathbf{v}, \mathbf{w}}_{i, j}\right]_{0 \le i, j < N} =
\left[A^{\mathbf{v}, \mathbf{0}}_{i, j}\right]_{0 \le i, j < N}
\left[A^{\mathbf{0}, \mathbf{w}}_{i, j}\right]_{0 \le i, j < N}$
over a commutative semiring `K`. -/
theorem genStirlingMatrix_eq_mul {K : Type*} [CommSemiring K]
    (v w : ℕ → K) (N : ℕ) :
    genStirlingMatrix v w N = genStirlingMatrix v 0 N * genStirlingMatrix 0 w N := by
  ext i j
  rw [genStirlingMatrix_apply, Matrix.mul_apply, genStirlingA_eq_sum_mul]
  simp only [genStirlingMatrix_apply]
  exact (sum_fin_eq_sum_Icc
    (fun k ↦ genStirlingA v 0 i.val k * genStirlingA 0 w k j.val) N i j
    (fun k hkj ↦ by rw [genStirlingA_of_lt 0 w hkj, mul_zero])
    (fun k hik ↦ by rw [genStirlingA_of_lt v 0 hik, zero_mul])).symm

/-- Rising-to-falling product expansion
$\prod_{i = 0}^{n - 1} (x + v_i) = \sum_{k = 0}^n A^{\mathbf{v}, \mathbf{w}}_{n, k}
\prod_{i = 0}^{k - 1} (x - w_i)$ over a commutative ring `K`. -/
theorem prod_add_eq_sum_genStirlingA_mul_prod_sub {K : Type*} [CommRing K]
    (v w : ℕ → K) (x : K) (n : ℕ) :
    ∏ i ∈ Finset.range n, (x + v i) =
      ∑ k ∈ Finset.range (n + 1),
        genStirlingA v w n k * ∏ i ∈ Finset.range k, (x - w i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P : ℕ → K := fun k ↦ ∏ i ∈ Finset.range k, (x - w i)
    have hstep : ∏ i ∈ Finset.range (n + 1), (x + v i) =
        (∑ k ∈ Finset.range (n + 1), genStirlingA v w n k * P (k + 1)) +
        ∑ k ∈ Finset.range (n + 1), (v n + w k) * genStirlingA v w n k * P k := by
      rw [Finset.prod_range_succ, ih, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hP : P (k + 1) = P k * (x - w k) := Finset.prod_range_succ (fun i ↦ x - w i) k
      rw [hP]
      ring
    have hshift : ∑ k ∈ Finset.range (n + 1), genStirlingA v w n k * P (k + 1) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then 0 else genStirlingA v w n (k - 1)) * P k := by
      rw [Finset.sum_range_succ'
        (fun k ↦ (if k = 0 then 0 else genStirlingA v w n (k - 1)) * P k) (n + 1)]
      simp
    have htail : ∑ k ∈ Finset.range (n + 1), (v n + w k) * genStirlingA v w n k * P k =
        ∑ k ∈ Finset.range (n + 2), (v n + w k) * genStirlingA v w n k * P k := by
      rw [Finset.sum_range_succ (fun k ↦ (v n + w k) * genStirlingA v w n k * P k) (n + 1),
        genStirlingA_of_lt v w (Nat.lt_succ_self n)]
      simp
    rw [hstep, hshift, htail, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp [P]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        genStirlingA_succ_succ]
      ring

/-- Falling-to-rising product expansion
$\prod_{i = 0}^{n - 1} (x - w_i) = \sum_{k = 0}^n A^{-\mathbf{w}, -\mathbf{v}}_{n, k}
\prod_{i = 0}^{k - 1} (x + v_i)$ over a commutative ring `K`. -/
theorem prod_sub_eq_sum_genStirlingA_mul_prod_add {K : Type*} [CommRing K]
    (v w : ℕ → K) (x : K) (n : ℕ) :
    ∏ i ∈ Finset.range n, (x - w i) =
      ∑ k ∈ Finset.range (n + 1),
        genStirlingA (-w) (-v) n k * ∏ i ∈ Finset.range k, (x + v i) := by
  simpa [sub_eq_add_neg] using prod_add_eq_sum_genStirlingA_mul_prod_sub (-w) (-v) x n

private lemma eq_zero_of_sum_C_mul_monic_eq_zero {K : Type*} [CommRing K]
    (P : ℕ → Polynomial K) (hmon : ∀ m, (P m).Monic) (hdeg : ∀ m, (P m).natDegree = m)
    (c : ℕ → K) (N : ℕ)
    (hsum : ∑ m ∈ Finset.range N, Polynomial.C (c m) * P m = 0) :
    ∀ m < N, c m = 0 := by
  induction N with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
  | succ N ih =>
    have hsplit : (∑ m ∈ Finset.range N, Polynomial.C (c m) * P m) +
        Polynomial.C (c N) * P N = 0 := by
      rwa [← Finset.sum_range_succ (fun m ↦ Polynomial.C (c m) * P m) N]
    have hcN : c N = 0 := by
      have hcoeff := congrArg (Polynomial.lcoeff K N) hsplit
      simp only [map_add, map_sum, map_zero, Polynomial.lcoeff_apply] at hcoeff
      have hlt_zero : ∑ m ∈ Finset.range N, (Polynomial.C (c m) * P m).coeff N = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hmN : m < N := Finset.mem_range.mp hm
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by rw [hdeg m]; exact hmN)
      have hlead_eq : (P N).coeff N = 1 := by
        have h1 : (P N).coeff (P N).natDegree = 1 := (hmon N).leadingCoeff
        rwa [hdeg N] at h1
      have hlead : (Polynomial.C (c N) * P N).coeff N = c N := by
        rw [Polynomial.coeff_C_mul, hlead_eq, mul_one]
      rwa [hlt_zero, zero_add, hlead] at hcoeff
    have hrest : ∑ m ∈ Finset.range N, Polynomial.C (c m) * P m = 0 := by
      simpa [hcN] using hsplit
    intro m hm
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hmN | rfl
    · exact ih hrest m hmN
    · exact hcN

/-- Triangular orthogonality relation
$\sum_{k = m}^n A^{\mathbf{v}, \mathbf{w}}_{n, k} A^{-\mathbf{w}, -\mathbf{v}}_{k, m} =
\delta_{n, m}$ for $m \le n$ over a commutative ring `K`. -/
theorem sum_genStirlingA_mul_neg {K : Type*} [CommRing K]
    (v w : ℕ → K) {n m : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, genStirlingA v w n k * genStirlingA (-w) (-v) k m =
      if n = m then 1 else 0 := by
  nontriviality K
  let P : ℕ → Polynomial K := fun r ↦
    ∏ i ∈ Finset.range r, (Polynomial.X + Polynomial.C (v i))
  let Q : ℕ → Polynomial K := fun r ↦
    ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (w i))
  have hPmon : ∀ r, (P r).Monic := fun r ↦
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C (v i)
  have hPdeg : ∀ r, (P r).natDegree = r := by
    intro r
    induction r with
    | zero => simp [P]
    | succ r ih =>
      have hmon_r : (P r).Monic := hPmon r
      have hmon_x : (Polynomial.X + Polynomial.C (v r)).Monic := Polynomial.monic_X_add_C (v r)
      change (∏ i ∈ Finset.range (r + 1), (Polynomial.X + Polynomial.C (v i))).natDegree = r + 1
      rw [Finset.prod_range_succ]
      change (P r * (Polynomial.X + Polynomial.C (v r))).natDegree = r + 1
      rw [hmon_r.natDegree_mul hmon_x, ih, Polynomial.natDegree_X_add_C]
  have hneg : ∀ f : ℕ → K, (Polynomial.C ∘ (-f)) = fun i ↦ -Polynomial.C (f i) :=
    fun f ↦ funext fun i ↦ map_neg Polynomial.C (f i)
  have h1 : P n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (genStirlingA v w n k) * Q k := by
    simpa [P, Q, map_genStirlingA, Function.comp_def] using
      prod_add_eq_sum_genStirlingA_mul_prod_sub
        (Polynomial.C ∘ v) (Polynomial.C ∘ w) Polynomial.X n
  have h2 : ∀ k, Q k = ∑ r ∈ Finset.range (k + 1),
      Polynomial.C (genStirlingA (-w) (-v) k r) * P r := by
    intro k
    have hsub := prod_sub_eq_sum_genStirlingA_mul_prod_add
      (Polynomial.C ∘ v) (Polynomial.C ∘ w) Polynomial.X k
    have hneg_eq : ∀ f : ℕ → K, (-(Polynomial.C ∘ f)) = fun i ↦ -Polynomial.C (f i) :=
      fun _ ↦ rfl
    rw [hneg_eq w, hneg_eq v, ← hneg w, ← hneg v] at hsub
    simpa [P, Q, map_genStirlingA, Function.comp_def] using hsub
  have hPn : P n = ∑ r ∈ Finset.range (n + 1),
      Polynomial.C (∑ k ∈ Finset.Icc r n,
        genStirlingA v w n k * genStirlingA (-w) (-v) k r) * P r := by
    rw [h1]
    simp_rw [h2, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm' (t := fun k ↦ Finset.range (k + 1))
      (t' := Finset.range (n + 1)) (s' := fun r ↦ Finset.Icc r n)]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum]
    · intro k r; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  have hPn' : P n = ∑ r ∈ Finset.range (n + 1),
      Polynomial.C (if n = r then (1 : K) else 0) * P r := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro r _ hrn; simp [Ne.symm hrn]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  let c : ℕ → K := fun r ↦
    (∑ k ∈ Finset.Icc r n, genStirlingA v w n k * genStirlingA (-w) (-v) k r) -
      if n = r then 1 else 0
  have hzero : ∑ r ∈ Finset.range (n + 1), Polynomial.C (c r) * P r = 0 := by
    simp only [c, map_sub, sub_mul, Finset.sum_sub_distrib, ← hPn, ← hPn', sub_self]
  have hcm := eq_zero_of_sum_C_mul_monic_eq_zero P hPmon hPdeg c (n + 1) hzero m
    (Nat.lt_succ_of_le h)
  exact sub_eq_zero.mp hcm

/-- Matrix orthogonality (right inverse) identity
$\left[A^{\mathbf{v}, \mathbf{w}}_{i, j}\right]_{0 \le i, j < N}
\left[A^{-\mathbf{w}, -\mathbf{v}}_{i, j}\right]_{0 \le i, j < N} = I_N$
over a commutative ring `K`. -/
theorem genStirlingMatrix_mul_neg {K : Type*} [CommRing K]
    (v w : ℕ → K) (N : ℕ) :
    genStirlingMatrix v w N * genStirlingMatrix (-w) (-v) N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [genStirlingMatrix_apply]
  rw [sum_fin_eq_sum_Icc
    (fun k ↦ genStirlingA v w i.val k * genStirlingA (-w) (-v) k j.val) N i j
    (fun k hkj ↦ by rw [genStirlingA_of_lt (-w) (-v) hkj, mul_zero])
    (fun k hik ↦ by rw [genStirlingA_of_lt v w hik, zero_mul])]
  rcases lt_or_ge i.val j.val with hij | hji
  · have hne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hij
    simp [Finset.Icc_eq_empty (not_le_of_gt hij), hne]
  · rw [sum_genStirlingA_mul_neg v w hji]
    simp [Fin.ext_iff]

/-- Matrix orthogonality (left inverse) identity
$\left[A^{-\mathbf{w}, -\mathbf{v}}_{i, j}\right]_{0 \le i, j < N}
\left[A^{\mathbf{v}, \mathbf{w}}_{i, j}\right]_{0 \le i, j < N} = I_N$
over a commutative ring `K`. -/
theorem neg_genStirlingMatrix_mul {K : Type*} [CommRing K]
    (v w : ℕ → K) (N : ℕ) :
    genStirlingMatrix (-w) (-v) N * genStirlingMatrix v w N = 1 := by
  simpa using genStirlingMatrix_mul_neg (-w) (-v) N

/-- Alternating-sign identity
$A^{-\mathbf{v}, \mathbf{0}}_{n, k} = (-1)^{n - k} A^{\mathbf{v}, \mathbf{0}}_{n, k}$
over a commutative ring `K`. -/
theorem genStirlingA_neg_left_eq_neg_one_pow_mul {K : Type*} [CommRing K]
    (v : ℕ → K) (n k : ℕ) :
    genStirlingA (-v) 0 n k = (-1 : K) ^ (n - k) * genStirlingA v 0 n k := by
  have hv : (-v) = fun i ↦ (-1 : K) * v i := funext fun i ↦ neg_eq_neg_one_mul (v i)
  rw [hv, genStirlingA_smul_left]

/-- Special-weight matrix inverse identity
$\left[A^{\mathbf{0}, \mathbf{v}}_{i, j}\right]_{0 \le i, j < N}
\left[A^{-\mathbf{v}, \mathbf{0}}_{i, j}\right]_{0 \le i, j < N} = I_N$
over a commutative ring `K`. -/
theorem genStirlingMatrix_zero_left_mul_neg {K : Type*} [CommRing K]
    (v : ℕ → K) (N : ℕ) :
    genStirlingMatrix 0 v N * genStirlingMatrix (-v) 0 N = 1 := by
  simpa using genStirlingMatrix_mul_neg (0 : ℕ → K) v N

/-- Row-shift convolution identity
$A^{\mathbf{v}, \mathbf{w}}_{l + m, n} = \sum_{k = 0}^n A^{\mathbf{v}, \mathbf{w}}_{l, k}
A^{\mathbf{v}_{+l}, \mathbf{w}_{+k}}_{m, n - k}$ over a commutative semiring `K`. -/
theorem genStirlingA_add {K : Type*} [CommSemiring K] (v w : ℕ → K) (l m n : ℕ) :
    genStirlingA v w (l + m) n =
      ∑ k ∈ Finset.range (n + 1),
        genStirlingA v w l k * genStirlingA (shiftWeight v l) (shiftWeight w k) m (n - k) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.add_zero, Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      have hnk : 0 < n - k := by have := Finset.mem_range.mp hk; omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hnk.ne'
      rw [hr, genStirlingA_zero_succ, mul_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  | succ m ih =>
    cases n with
    | zero =>
      rw [← Nat.add_assoc, genStirlingA_succ_zero, ih 0]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, zero_add]
      rw [genStirlingA_succ_zero]
      simp only [shiftWeight_apply, zero_add, add_comm m l]
      ring
    | succ n =>
      rw [← Nat.add_assoc, genStirlingA_succ_succ, ih n, ih (n + 1)]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          genStirlingA v w l k *
              genStirlingA (shiftWeight v l) (shiftWeight w k) (m + 1) (n + 1 - k) =
            genStirlingA v w l k *
              genStirlingA (shiftWeight v l) (shiftWeight w k) m (n - k) +
            (v (l + m) + w (n + 1)) * (genStirlingA v w l k *
              genStirlingA (shiftWeight v l) (shiftWeight w k) m (n + 1 - k)) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, genStirlingA_succ_succ]
        simp only [shiftWeight_apply]
        have hidx1 : m + l = l + m := add_comm m l
        have hidx2 : (n - k) + 1 + k = n + 1 := by omega
        rw [hidx1, hidx2]
        ring
      have hlast :
          genStirlingA v w l (n + 1) *
              genStirlingA (shiftWeight v l) (shiftWeight w (n + 1)) (m + 1) 0 =
            (v (l + m) + w (n + 1)) * (genStirlingA v w l (n + 1) *
              genStirlingA (shiftWeight v l) (shiftWeight w (n + 1)) m 0) := by
        rw [genStirlingA_succ_zero]
        simp only [shiftWeight_apply, zero_add, add_comm m l]
        ring
      have hrhs :
          (∑ k ∈ Finset.range (n + 2), genStirlingA v w l k *
              genStirlingA (shiftWeight v l) (shiftWeight w k) m (n + 1 - k)) =
            (∑ k ∈ Finset.range (n + 1), genStirlingA v w l k *
              genStirlingA (shiftWeight v l) (shiftWeight w k) m (n + 1 - k)) +
            genStirlingA v w l (n + 1) *
              genStirlingA (shiftWeight v l) (shiftWeight w (n + 1)) m 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self]
      symm
      rw [Finset.sum_range_succ _ (n + 1), Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Nat.sub_self, hlast, hrhs, ← Finset.mul_sum]
      ring

end MatrixAndAlgebraicIdentities

section Recurrences

/-- Column-sum recurrence
$A^{\mathbf{v}, \mathbf{w}}_{n, k} = \sum_{j = k}^n A^{\mathbf{v}, \mathbf{w}}_{j - 1, k - 1}
\prod_{i = j}^{n - 1} (v_i + w_k)$ for $1 \le k$ and all $n \in \mathbb{N}$ in a commutative
semiring `K`. -/
theorem genStirlingA_eq_sum_succ_left {K : Type*} [CommSemiring K]
    (v w : ℕ → K) {n k : ℕ} (hk : 1 ≤ k) :
    genStirlingA v w n k =
      ∑ j ∈ Finset.Icc k n,
        genStirlingA v w (j - 1) (k - 1) * ∏ i ∈ Finset.Ico j n, (v i + w k) := by
  rcases lt_or_ge n k with hlt | hkn
  · simp [genStirlingA_of_lt v w hlt, Finset.Icc_eq_empty (not_le_of_gt hlt)]
  · induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp
      · have hkn' : k ≤ n := Nat.lt_succ_iff.mp hlt
        have hrec := ih hkn'
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [genStirlingA_succ_succ, hrec, Finset.sum_Icc_succ_top hkn]
        simp only [Nat.add_sub_cancel, Finset.Ico_self, Finset.prod_empty, mul_one]
        have hterm : ∀ j ∈ Finset.Icc (r + 1) n,
            genStirlingA v w (j - 1) r * ∏ i ∈ Finset.Ico j (n + 1), (v i + w (r + 1)) =
              (v n + w (r + 1)) *
                (genStirlingA v w (j - 1) r * ∏ i ∈ Finset.Ico j n, (v i + w (r + 1))) := by
          intro j hj
          have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
          rw [Finset.prod_Ico_succ_top hjn]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, add_comm]

/-- Alternating upper-row recurrence
$A^{\mathbf{v}, \mathbf{w}}_{n, k} = \sum_{j = k}^n (-1)^{j - k}
A^{\mathbf{v}, \mathbf{w}}_{n + 1, j + 1} \prod_{i = k + 1}^j (v_n + w_i)$ for all
$n, k \in \mathbb{N}$ in a commutative ring `K`. -/
theorem genStirlingA_eq_sum_alternating {K : Type*} [CommRing K]
    (v w : ℕ → K) {n k : ℕ} :
    genStirlingA v w n k =
      ∑ j ∈ Finset.Icc k n,
        (-1 : K) ^ (j - k) * genStirlingA v w (n + 1) (j + 1) *
          ∏ i ∈ Finset.Icc (k + 1) j, (v n + w i) := by
  rcases lt_or_ge n k with hlt | h
  · simp [genStirlingA_of_lt v w hlt, Finset.Icc_eq_empty (not_le_of_gt hlt)]
  · let f : ℕ → K := fun r ↦
      (-1 : K) ^ r * genStirlingA v w n (k + r) * ∏ i ∈ Finset.Icc (k + 1) (k + r), (v n + w i)
    have hf0 : f 0 = genStirlingA v w n k := by simp [f]
    have hfend : f (n - k + 1) = 0 := by
      have hlt : n < k + (n - k + 1) := by omega
      simp [f, genStirlingA_of_lt v w hlt]
    have htele : ∑ r ∈ Finset.range (n - k + 1), (f r - f (r + 1)) = genStirlingA v w n k := by
      rw [Finset.sum_range_sub' f (n - k + 1), hf0, hfend, sub_zero]
    rw [← htele]
    refine Finset.sum_nbij (fun r ↦ k + r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ _ r₂ _ heq; dsimp only at heq; omega
    · intro j hj; have := Finset.mem_Icc.mp hj
      exact ⟨j - k, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro r _
      have hprod : ∏ i ∈ Finset.Icc (k + 1) (k + r + 1), (v n + w i) =
          (∏ i ∈ Finset.Icc (k + 1) (k + r), (v n + w i)) * (v n + w (k + r + 1)) :=
        Finset.prod_Icc_succ_top (by omega : k + 1 ≤ k + r + 1) (fun i ↦ v n + w i)
      dsimp only [f]
      rw [← Nat.add_assoc k r 1, genStirlingA_succ_succ, hprod, pow_succ, Nat.add_sub_cancel_left]
      ring

/-- Diagonal-step recurrence
$A^{\mathbf{v}, \mathbf{w}}_{n, k} = \sum_{j = 0}^k (v_{n - j - 1} + w_{k - j})
A^{\mathbf{v}, \mathbf{w}}_{n - j - 1, k - j}$ for $k < n$ in a commutative semiring `K`. -/
theorem genStirlingA_eq_sum_diag_step {K : Type*} [CommSemiring K]
    (v w : ℕ → K) {n k : ℕ} (h : k < n) :
    genStirlingA v w n k =
      ∑ j ∈ Finset.range (k + 1),
        (v (n - j - 1) + w (k - j)) * genStirlingA v w (n - j - 1) (k - j) := by
  induction k generalizing n with
  | zero => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hkm : k < m := Nat.lt_of_succ_lt_succ h
    rw [genStirlingA_succ_succ, ih hkm, Finset.sum_range_succ' _ (k + 1)]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]

end Recurrences

section CarlitzAndSpecializations

private lemma genStirlingA_one_left_eq_choose {K : Type*} [CommSemiring K] (n k : ℕ) :
    genStirlingA (fun _ ↦ (1 : K)) 0 n k = (n.choose k : K) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [ih 0]
    | succ k =>
      simp only [genStirlingA_succ_succ, Pi.zero_apply, add_zero, one_mul, ih k, ih (k + 1),
        ← Nat.cast_add, ← Nat.choose_succ_succ]

private lemma genStirlingA_one_right_eq_choose {K : Type*} [CommSemiring K] (n k : ℕ) :
    genStirlingA 0 (fun _ ↦ (1 : K)) n k = (n.choose k : K) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [ih 0]
    | succ k =>
      simp only [genStirlingA_succ_succ, Pi.zero_apply, zero_add, one_mul, ih k, ih (k + 1),
        ← Nat.cast_add, ← Nat.choose_succ_succ]

/-- Constant-left weight specialization
$A^{\mathbf{c}, \mathbf{0}}_{n, k} = c^{n - k} \binom{n}{k}$ over a commutative semiring `K`. -/
theorem genStirlingA_const_left_eq_choose {K : Type*} [CommSemiring K] (c : K) (n k : ℕ) :
    genStirlingA (fun _ ↦ c) 0 n k = c ^ (n - k) * (n.choose k : K) := by
  have h : (fun _ : ℕ ↦ c) = fun _ : ℕ ↦ c * (1 : K) := funext fun _ ↦ (mul_one c).symm
  rw [h, genStirlingA_smul_left, genStirlingA_one_left_eq_choose]

/-- Constant-right weight specialization
$A^{\mathbf{0}, \mathbf{d}}_{n, k} = d^{n - k} \binom{n}{k}$ over a commutative semiring `K`. -/
theorem genStirlingA_const_right_eq_choose {K : Type*} [CommSemiring K] (d : K) (n k : ℕ) :
    genStirlingA 0 (fun _ ↦ d) n k = d ^ (n - k) * (n.choose k : K) := by
  have h : (fun _ : ℕ ↦ d) = fun _ : ℕ ↦ d * (1 : K) := funext fun _ ↦ (mul_one d).symm
  rw [h, genStirlingA_smul_right, genStirlingA_one_right_eq_choose]

private lemma genStirlingA_add_const_left {K : Type*} [Semiring K]
    (c : K) (v' : ℕ → K) (n k : ℕ) :
    genStirlingA (fun i ↦ c + v' i) 0 n k = genStirlingA v' (fun _ ↦ c) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [genStirlingA_succ_zero, ih 0, add_comm]
    | succ k => simp [genStirlingA_succ_succ, ih k, ih (k + 1), add_comm]

private lemma genStirlingA_add_const_right {K : Type*} [Semiring K]
    (d : K) (w' : ℕ → K) (n k : ℕ) :
    genStirlingA 0 (fun i ↦ d + w' i) n k = genStirlingA (fun _ ↦ d) w' n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [genStirlingA_succ_zero, ih 0]
    | succ k => simp [genStirlingA_succ_succ, ih k, ih (k + 1)]

/-- Generalized Carlitz shift identity: if $v_i = c + v'_i$ and $w_i = d + w'_i$ for all $i$,
then for all $n, k \in \mathbb{N}$ over a commutative semiring `K`,
$$A^{\mathbf{v}, \mathbf{w}}_{n, k} = \sum_{k \le t_1 \le t_2 \le t_3 \le n}
\binom{t_3}{t_2} \binom{t_2}{t_1} c^{t_3 - t_2} d^{t_2 - t_1}
A^{\mathbf{v}', \mathbf{0}}_{n, t_3} A^{\mathbf{0}, \mathbf{w}'}_{t_1, k}.$$ -/
theorem genStirlingA_add_const {K : Type*} [CommSemiring K]
    (c d : K) (v w v' w' : ℕ → K)
    (hv : ∀ i, v i = c + v' i) (hw : ∀ i, w i = d + w' i) {n k : ℕ} :
    genStirlingA v w n k =
      ∑ t₃ ∈ Finset.Icc k n, ∑ t₂ ∈ Finset.Icc k t₃, ∑ t₁ ∈ Finset.Icc k t₂,
        (t₃.choose t₂ : K) * (t₂.choose t₁ : K) * c ^ (t₃ - t₂) * d ^ (t₂ - t₁) *
          genStirlingA v' 0 n t₃ * genStirlingA 0 w' t₁ k := by
  rcases Nat.lt_or_ge n k with hlt | _
  · simp [genStirlingA_of_lt v w hlt, Finset.Icc_eq_empty (not_le_of_gt hlt)]
  · have hv_eq : v = fun i ↦ c + v' i := funext hv
    have hw_eq : w = fun i ↦ d + w' i := funext hw
    rw [hv_eq, hw_eq, genStirlingA_eq_sum_mul]
    have hleft : ∀ t₂, genStirlingA (fun i ↦ c + v' i) 0 n t₂ =
        ∑ t₃ ∈ Finset.Icc t₂ n,
          genStirlingA v' 0 n t₃ * (c ^ (t₃ - t₂) * (t₃.choose t₂ : K)) := by
      intro t₂
      rw [genStirlingA_add_const_left, genStirlingA_eq_sum_mul]
      simp_rw [genStirlingA_const_right_eq_choose]
    have hright : ∀ t₂, genStirlingA 0 (fun i ↦ d + w' i) t₂ k =
        ∑ t₁ ∈ Finset.Icc k t₂,
          (d ^ (t₂ - t₁) * (t₂.choose t₁ : K)) * genStirlingA 0 w' t₁ k := by
      intro t₂
      rw [genStirlingA_add_const_right, genStirlingA_eq_sum_mul]
      simp_rw [genStirlingA_const_left_eq_choose]
    simp_rw [hleft, hright, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm' (t := fun t₂ ↦ Finset.Icc t₂ n)
      (t' := Finset.Icc k n) (s' := fun t₃ ↦ Finset.Icc k t₃)]
    · refine Finset.sum_congr rfl fun t₃ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦
        Finset.sum_congr rfl fun t₁ _ ↦ ?_
      ring
    · intro t₂ t₃; simp only [Finset.mem_Icc]; omega

/-- Inverse generalized Carlitz shift identity: if $v_i = c + v'_i$ and $w_i = d + w'_i$ for all
$i$, then for all $n, k \in \mathbb{N}$ over a commutative ring `K`,
$$A^{\mathbf{v}', \mathbf{w}'}_{n, k} = \sum_{k \le t_1 \le t_2 \le t_3 \le n}
\binom{t_3}{t_2} \binom{t_2}{t_1} (-c)^{t_3 - t_2} (-d)^{t_2 - t_1}
A^{\mathbf{v}, \mathbf{0}}_{n, t_3} A^{\mathbf{0}, \mathbf{w}}_{t_1, k}.$$ -/
theorem genStirlingA_sub_const {K : Type*} [CommRing K]
    (c d : K) (v w v' w' : ℕ → K)
    (hv : ∀ i, v i = c + v' i) (hw : ∀ i, w i = d + w' i) {n k : ℕ} :
    genStirlingA v' w' n k =
      ∑ t₃ ∈ Finset.Icc k n, ∑ t₂ ∈ Finset.Icc k t₃, ∑ t₁ ∈ Finset.Icc k t₂,
        (t₃.choose t₂ : K) * (t₂.choose t₁ : K) * (-c) ^ (t₃ - t₂) * (-d) ^ (t₂ - t₁) *
          genStirlingA v 0 n t₃ * genStirlingA 0 w t₁ k :=
  genStirlingA_add_const (-c) (-d) v' w' v w
    (fun i ↦ by rw [hv i]; ring) (fun i ↦ by rw [hw i]; ring)

/-- Specialization $A^{\mathbf{0}, [i]_q}_{n, k} = \tilde{S}_q(n, k)$ to the unshifted Carlitz
$q$-Stirling numbers of the second kind in a semiring `K`. -/
theorem genStirlingA_zero_left_qInt {K : Type*} [Semiring K] (q : K) (n k : ℕ) :
    genStirlingA 0 (QAnalogue.qInt q) n k = QAnalogue.tildeQStirlingSecond q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [ih 0]
    | succ k =>
      rw [genStirlingA_succ_succ, QAnalogue.tildeQStirlingSecond_succ_succ, ih k, ih (k + 1)]
      simp

/-- Specialization $A^{\mathbf{0}, q^i}_{n, k} = \binom{n}{k}_q$ to the Gaussian $q$-binomial
coefficients in a semiring `K`. -/
theorem genStirlingA_zero_left_pow {K : Type*} [Semiring K] (q : K) (n k : ℕ) :
    genStirlingA 0 (fun i ↦ q ^ i) n k = QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [ih 0]
    | succ k =>
      rw [genStirlingA_succ_succ, QAnalogue.qBinom_succ_succ, ih k, ih (k + 1)]
      simp [add_comm]

/-- Specialization $A^{q^i, \mathbf{0}}_{n, k} = q^{\binom{n - k}{2}} \binom{n}{k}_q$ for all
$n, k \in \mathbb{N}$ in a commutative semiring `K`. -/
theorem genStirlingA_zero_right_pow {K : Type*} [CommSemiring K]
    (q : K) {n k : ℕ} :
    genStirlingA (fun i ↦ q ^ i) 0 n k = q ^ ((n - k).choose 2) * QAnalogue.qBinom q n k := by
  rcases lt_or_ge n k with hlt | h
  · simp [genStirlingA_of_lt _ _ hlt, QAnalogue.qBinom_eq_zero_of_lt q hlt]
  · induction n generalizing k with
    | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h; simp
    | succ n ih =>
      cases k with
      | zero =>
        rw [genStirlingA_succ_zero, ih (Nat.zero_le n)]
        simp only [Pi.zero_apply, add_zero, Nat.sub_zero, QAnalogue.qBinom_zero_right, mul_one]
        rw [← pow_add]
        congr 1
        rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
      | succ k =>
        rcases eq_or_lt_of_le h with heq | hlt
        · obtain rfl : k = n := Nat.succ.inj heq; simp
        · have hkn : k ≤ n := by omega
          have hk1n : k + 1 ≤ n := by omega
          rw [genStirlingA_succ_succ, ih hkn, ih hk1n, QAnalogue.qBinom_succ_succ]
          simp only [Pi.zero_apply, add_zero, Nat.succ_sub_succ_eq_sub]
          have hexp : n + (n - (k + 1)).choose 2 = (n - k).choose 2 + (k + 1) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hk1n
            have h1 : n - (k + 1) = d := by omega
            have h2 : n - k = d + 1 := by omega
            have hch : (d + 1).choose 2 = d + d.choose 2 := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right]
            rw [h1, h2, hch]
            omega
          rw [← mul_assoc (q ^ n), ← pow_add, hexp, pow_add,
            mul_assoc (q ^ ((n - k).choose 2))]
          ring

/-- Carlitz's $q$-binomial expansion
$\binom{n}{k}_q = \sum_{j = k}^n \binom{n}{j} (q - 1)^{j - k} \tilde{S}_q(j, k)$ derived via the
matrix factorization of $A^{\mathbf{1}, q^i - 1}_{n, k}$ over a commutative ring `K`. -/
theorem carlitz_qBinom_eq_sum_tildeQStirlingSecond {K : Type*} [CommRing K] (q : K) (n k : ℕ) :
    QAnalogue.qBinom q n k =
      ∑ j ∈ Finset.Icc k n,
        (n.choose j : K) * (q - 1) ^ (j - k) * QAnalogue.tildeQStirlingSecond q j k := by
  have h1 : genStirlingA (fun _ ↦ (1 : K)) (fun i ↦ q ^ i - 1) n k = QAnalogue.qBinom q n k := by
    have hadd : genStirlingA 0 (fun i ↦ (1 : K) + (q ^ i - 1)) n k =
        genStirlingA (fun _ ↦ (1 : K)) (fun i ↦ q ^ i - 1) n k :=
      genStirlingA_add_const_right 1 (fun i ↦ q ^ i - 1) n k
    have hzero : genStirlingA 0 (fun i ↦ (1 : K) + (q ^ i - 1)) n k =
        genStirlingA 0 (fun i ↦ q ^ i) n k := by
      congr 1; ext i; ring
    rw [← genStirlingA_zero_left_pow q n k, ← hzero, hadd]
  rw [← h1, genStirlingA_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : (fun i : ℕ ↦ q ^ i - 1) = fun i : ℕ ↦ (q - 1) * QAnalogue.qInt q i :=
    funext fun i ↦ by rw [← QAnalogue.qInt_mul_sub_one q i, mul_comm]
  rw [genStirlingA_const_left_eq_choose, one_pow, one_mul, hw, genStirlingA_smul_right,
    genStirlingA_zero_left_qInt, mul_assoc]

/-- Inverse Carlitz identity
$(q - 1)^{n - k} \tilde{S}_q(n, k) = \sum_{j = k}^n (-1)^{n - j} \binom{n}{j} \binom{j}{k}_q$
over a commutative ring `K`. -/
theorem sub_one_pow_mul_tildeQStirlingSecond_eq_sum {K : Type*} [CommRing K] (q : K) (n k : ℕ) :
    (q - 1) ^ (n - k) * QAnalogue.tildeQStirlingSecond q n k =
      ∑ j ∈ Finset.Icc k n,
        (-1 : K) ^ (n - j) * (n.choose j : K) * QAnalogue.qBinom q j k := by
  rcases lt_or_ge n k with hlt | hle
  · rw [QAnalogue.tildeQStirlingSecond_of_lt q hlt, mul_zero,
      Finset.Icc_eq_empty (not_le_of_gt hlt), Finset.sum_empty]
  · simp_rw [carlitz_qBinom_eq_sum_tildeQStirlingSecond q _ k, Finset.mul_sum]
    rw [Finset.sum_comm' (t := fun j ↦ Finset.Icc k j)
      (t' := Finset.Icc k n) (s' := fun m ↦ Finset.Icc m n)]
    · have hinner : ∀ m ∈ Finset.Icc k n,
          (∑ j ∈ Finset.Icc m n,
              (-1 : K) ^ (n - j) * (n.choose j : K) *
                ((j.choose m : K) * (q - 1) ^ (m - k) * QAnalogue.tildeQStirlingSecond q m k)) =
            if n = m then (q - 1) ^ (n - k) * QAnalogue.tildeQStirlingSecond q n k else 0 := by
        intro m hm
        have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
        have horth := sum_genStirlingA_mul_neg (fun _ ↦ (1 : K)) 0 hmn
        have hneg1 : (- fun _ : ℕ ↦ (1 : K)) = fun _ ↦ (-1 : K) := rfl
        simp only [neg_zero, genStirlingA_const_left_eq_choose, one_pow, one_mul] at horth
        rw [hneg1] at horth
        simp only [genStirlingA_const_right_eq_choose] at horth
        have hpow : ∀ j ∈ Finset.Icc m n,
            (-1 : K) ^ (n - j) = (-1 : K) ^ (n - m) * (-1 : K) ^ (j - m) := by
          intro j hj
          have hmj : m ≤ j := (Finset.mem_Icc.mp hj).1
          have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
          have hexp : n - m = (n - j) + (j - m) := by omega
          rw [hexp, pow_add, mul_assoc, ← mul_pow]
          simp
        have hsum_eq :
            (∑ j ∈ Finset.Icc m n,
                (-1 : K) ^ (n - j) * (n.choose j : K) *
                  ((j.choose m : K) * (q - 1) ^ (m - k) * QAnalogue.tildeQStirlingSecond q m k)) =
              (-1 : K) ^ (n - m) * (q - 1) ^ (m - k) * QAnalogue.tildeQStirlingSecond q m k *
                ∑ j ∈ Finset.Icc m n,
                  (n.choose j : K) * ((-1 : K) ^ (j - m) * (j.choose m : K)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hpow j hj]
          ring
        rw [hsum_eq, horth]
        by_cases heq : n = m <;> simp [heq]
      have hn : n ∈ Finset.Icc k n := Finset.mem_Icc.mpr ⟨hle, le_rfl⟩
      rw [Finset.sum_congr rfl hinner,
        Finset.sum_ite_eq (Finset.Icc k n) n
          (fun _ ↦ (q - 1) ^ (n - k) * QAnalogue.tildeQStirlingSecond q n k)]
      simp [hn]
    · intro j m; simp only [Finset.mem_Icc]; omega

end CarlitzAndSpecializations

end Papers.arxiv_1407_3343

end
