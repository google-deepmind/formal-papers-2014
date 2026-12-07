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

public import Papers.arxiv_1407_3343.GeneralizedQStirling
public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.Tactic

/-!
# Word Normal Ordering and Weak-Composition Generalized $q$-Stirling Formulas

This module formalizes the word normal-ordering coefficients $S^{\mathbf{r}, \mathbf{s}}_{s,h,q}[k]$
for block words $H_{\mathbf{r}, \mathbf{s}} = V^{r_n} U^{s_n} \cdots V^{r_1} U^{s_1}$, the power
commutation identity for $U^{s'} V^{r'}$, explicit weak-composition product formulas for
$H_{\mathbf{r}, \mathbf{s}}$ and $S^{\mathbf{r}, \mathbf{s}}_{s,h,q}[k]$, and the resulting
binary-composition $q$-binomial product formula for $S_{s,h,q}[n, k]$ from Section 3 of Corcino,
Celeste, and Gonzales (`arXiv:1407.3343v7`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1407_3343.wordGenQStirling`,
  `Papers.arxiv_1407_3343.wordH_eval_eq_sum_range`,
  `Papers.arxiv_1407_3343.wordH_eval_eq_sum_Icc`:
  word normal-ordering coefficients $S^{\mathbf{r}, \mathbf{s}}_{s,h,q}[k]$, rook-number
  identification, boundary vanishing, specialization to $S_{s,h,q}[n, k]$, homogeneity in $h$, and
  normal-ordering expansions of $H_{\mathbf{r}, \mathbf{s}}$.
- `Papers.arxiv_1407_3343.wordGamma`,
  `Papers.arxiv_1407_3343.U_pow_mul_V_pow`,
  `Papers.arxiv_1407_3343.U_pow_mul_V_pow_of_pos`:
  normal-ordering transition factors $\Gamma_{q,s}[j, r', s']$ and normal ordering of
  $U^{s'} V^{r'}$.
- `Papers.arxiv_1407_3343.wordH_eval_eq_sum_wordGamma`,
  `Papers.arxiv_1407_3343.wordH_longsum_printed_counterexample`,
  `Papers.arxiv_1407_3343.wordGenQStirling_eq_sum_wordGamma`,
  `Papers.arxiv_1407_3343.wordGenQStirling_zero_one_one_eq_falling`:
  repaired multi-sum expansion of $H_{\mathbf{r}, \mathbf{s}}$, counterexample to the literal
  printed placement of $h^{j_1 + \cdots + j_{n-1}}$, weak-composition formula for
  $S^{\mathbf{r}, \mathbf{s}}_{s,h,q}[k]$, and the classical $(s, h, q) = (0, 1, 1)$ falling
  factorial specialization.
- `Papers.arxiv_1407_3343.genQStirlingSecond_eq_sum_qBinom_prod`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_exp3_unrestricted_counterexample`:
  binary-composition $q$-binomial product formula for $S_{s,h,q}[n, k]$ and counterexample for
  unrestricted compositions.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v7`), Section 3 (lines 273--369):
  - Normal ordering Eq. (22) and Eq. (25) (lines 276--280, 327--332).
  - Classical Weyl-algebra specialization Eq. (23) (lines 283--287).
  - Lemma 9 on $U^{s'} V^{r'}$ (lines 335--346).
  - Theorem 10: Eqs. (26)--(27) (lines 348--363).
  - Corollary 11: Eq. (28) (lines 365--369).

## Formalization Notes

1. In Theorem 10, Eq. (26) (`main.tex:348-352`, `arXiv:1407.3343v7`) places the scalar power
   $h^{j_1 + \cdots + j_{n-1}}$ inside $\prod_{i=1}^{n-1}$, raising it to the $(n - 1)$-th power
   when $n \ge 3$ (whereas Eq. (27) on line 360 correctly factors $h^{|\mathbf{s}| - k}$ outside
   the product). Formalized with $h^{\sum j_i}$ outside the product in
   `wordH_eval_eq_sum_wordGamma`, and refuted as printed at $n = 3$ in
   `wordH_longsum_printed_counterexample`.
2. In Corollary 11, Eq. (28) (`main.tex:365-369`, `arXiv:1407.3343v7`) drops the factor
   $\begin{bmatrix} 1 \\ j_i \end{bmatrix}_{q^{s-1}}$ when specializing Eq. (27) to
   $\mathbf{r} = \mathbf{s} = (1, \ldots, 1)$ without recording the resulting binary support
   constraint $j_i \le 1$; for $j_i \ge 2$, the replacement factor
   $\begin{bmatrix} i + (j_1 + \cdots + j_{i-1})(s - 1) \\ j_i \end{bmatrix}_q$ need not vanish.
   Repaired with $j_i \le 1$ (with `1 ≤ n` and `k ≤ n` as Lean tuple-indexing bounds) in
   `genQStirlingSecond_eq_sum_qBinom_prod` and refuted without $j_i \le 1$ in
   `genQStirlingSecond_exp3_unrestricted_counterexample`.
-/

public section

namespace Papers.arxiv_1407_3343

open scoped Polynomial

section WordGenQStirling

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

/-- Homogeneity in `h` of row-creation rook numbers on any word board `boardOfWord w`. -/
theorem rookNumber_boardOfWord_eq_pow_mul_one {R : Type*} [CommRing R]
    (w : List WordStep) (s : ℕ) (h q : R) (m : ℕ) :
    rookNumber (boardOfWord w) s h q m = h ^ m * rookNumber (boardOfWord w) s 1 q m := by
  induction w generalizing m with
  | nil =>
    cases m with
    | zero => simp [rookNumber_nil_zero_commRing]
    | succ m' =>
      rw [rookNumber_eq_zero_of_numCols_lt _ _ _ _ (by rw [boardOfWord_numCols]; simp),
        rookNumber_eq_zero_of_numCols_lt _ _ _ _ (by rw [boardOfWord_numCols]; simp), mul_zero]
  | cons x w ih =>
    cases x with
    | V => simpa [boardOfWord_V_cons] using ih m
    | U =>
      rw [boardOfWord_U_cons]
      cases m with
      | zero => rw [rookNumber_cons_zero, rookNumber_cons_zero, ih 0]; ring
      | succ m' => rw [rookNumber_cons_succ, rookNumber_cons_succ, ih (m' + 1), ih m']; ring

/-- Word normal-ordering coefficient $S^{\mathbf{r}, \mathbf{s}}_{s,h,q}[k]$ for the block word
`wordH r_vec s_vec n`, defined as the row-creation rook number
`R_{s,h,q}[B(H_{r,s}), |s| - k]` when `k ≤ |s|` and `0` otherwise. -/
noncomputable def wordGenQStirling {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) (k : ℕ) : R :=
  if k ≤ ∑ i ∈ Finset.range n, s_vec i then
    rookNumber (boardOfWord (wordH r_vec s_vec n)) s h q
      ((∑ i ∈ Finset.range n, s_vec i) - k)
  else 0

/-- Unapplied unfolding of `wordGenQStirling`. -/
lemma wordGenQStirling_def {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) :
    wordGenQStirling r_vec s_vec n s h q = fun k ↦
      if k ≤ ∑ i ∈ Finset.range n, s_vec i then
        rookNumber (boardOfWord (wordH r_vec s_vec n)) s h q
          ((∑ i ∈ Finset.range n, s_vec i) - k)
      else 0 := by rfl

/-- Rook-number representation of `wordGenQStirling` when `k ≤ ∑ i ∈ Finset.range n, s_vec i`. -/
@[grind =]
theorem wordGenQStirling_eq_rookNumber {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) {k : ℕ}
    (hk : k ≤ ∑ i ∈ Finset.range n, s_vec i) :
    wordGenQStirling r_vec s_vec n s h q k =
      rookNumber (boardOfWord (wordH r_vec s_vec n)) s h q
        ((∑ i ∈ Finset.range n, s_vec i) - k) := by
  rw [wordGenQStirling, ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]

/-- Vanishing of `wordGenQStirling` when `k` exceeds the total `U`-count of
`wordH r_vec s_vec n`. -/
@[simp, grind =]
theorem wordGenQStirling_eq_zero_of_gt {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) {k : ℕ}
    (hk : (∑ i ∈ Finset.range n, s_vec i) < k) :
    wordGenQStirling r_vec s_vec n s h q k = 0 := by
  rw [wordGenQStirling, ite_eq_right_iff.mpr fun hle ↦ absurd hk (not_lt_of_ge hle)]

/-- Vanishing of `wordGenQStirling` below the rightmost `U`-block size `s_vec 0` when `1 ≤ n`. -/
theorem wordGenQStirling_eq_zero_of_lt_first {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (h q : R) {k : ℕ}
    (hk : k < s_vec 0) :
    wordGenQStirling r_vec s_vec n s h q k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs0 : s_vec 0 ≤ ∑ i ∈ Finset.range (m + 1), s_vec i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos m))
  rw [wordGenQStirling_eq_rookNumber r_vec s_vec (m + 1) s h q (le_trans hk.le hs0)]
  exact rookNumber_wordH_eq_zero_of_lt r_vec s_vec m s h q _ (by omega)

private lemma wordH_ones_eq_wordVU (n : ℕ) :
    wordH (fun _ ↦ 1) (fun _ ↦ 1) n = wordVU n := by
  induction n with | zero => rfl | succ n ih => simp [wordH_succ, wordVU_succ, ih]

/-- Specialization of `wordGenQStirling` at constant unit exponent vectors to
`genQStirlingSecond`. -/
@[simp, grind =]
theorem wordGenQStirling_ones_eq_genQStirlingSecond {R : Type*} [CommRing R]
    (n s : ℕ) (h q : R) (k : ℕ) :
    wordGenQStirling (fun _ ↦ 1) (fun _ ↦ 1) n s h q k = genQStirlingSecond s h q n k := by
  rcases le_or_gt k n with hkn | hnk
  · have hsum : (∑ _i ∈ Finset.range n, (1 : ℕ)) = n := by simp
    rw [wordGenQStirling_eq_rookNumber _ _ n s h q (by simpa [hsum] using hkn), hsum,
      wordH_ones_eq_wordVU, genQStirlingSecond_eq_rookNumber s h q hkn]
  · rw [wordGenQStirling_eq_zero_of_gt _ _ n s h q (by simpa using hnk),
      genQStirlingSecond_of_lt s h q hnk]

/-- Homogeneity of `wordGenQStirling` in `h`. -/
theorem wordGenQStirling_eq_pow_mul_one {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h q : R) (k : ℕ) :
    wordGenQStirling r_vec s_vec n s h q k =
      h ^ ((∑ i ∈ Finset.range n, s_vec i) - k) *
        wordGenQStirling r_vec s_vec n s 1 q k := by
  rcases le_or_gt k (∑ i ∈ Finset.range n, s_vec i) with hk | hk
  · rw [wordGenQStirling_eq_rookNumber _ _ n s h q hk,
      wordGenQStirling_eq_rookNumber _ _ n s 1 q hk, rookNumber_boardOfWord_eq_pow_mul_one]
  · rw [wordGenQStirling_eq_zero_of_gt _ _ n s h q hk,
      wordGenQStirling_eq_zero_of_gt _ _ n s 1 q hk, mul_zero]

/-- Normal-ordering expansion of `wordH r_vec s_vec n` over `0 ≤ k ≤ |s|` for any $q$-boson pair. -/
theorem wordH_eval_eq_sum_range {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h q : R} {U V : A} (hUV : IsQBosonPair s h q U V)
    (r_vec s_vec : ℕ → ℕ) (n : ℕ) :
    WordStep.eval U V (wordH r_vec s_vec n) =
      ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        wordGenQStirling r_vec s_vec n s h q k •
          (V ^ ((∑ i ∈ Finset.range n, r_vec i) +
            ((∑ i ∈ Finset.range n, s_vec i) - k) * s -
            ((∑ i ∈ Finset.range n, s_vec i) - k)) * U ^ k) := by
  set S := ∑ i ∈ Finset.range n, s_vec i
  rw [word_eval_eq_sum_rookNumber hUV (wordH r_vec s_vec n), wordH_count_U, wordH_count_V,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, wordGenQStirling_eq_rookNumber r_vec s_vec n s h q hk_le,
    show S - (S - k) = k by omega]

/-- Normal-ordering expansion of `wordH r_vec s_vec n` over `Finset.Icc (s_vec 0) |s|` for
`1 ≤ n`. -/
theorem wordH_eval_eq_sum_Icc {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h q : R} {U V : A} (hUV : IsQBosonPair s h q U V)
    (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    WordStep.eval U V (wordH r_vec s_vec n) =
      ∑ k ∈ Finset.Icc (s_vec 0) (∑ i ∈ Finset.range n, s_vec i),
        wordGenQStirling r_vec s_vec n s h q k •
          (V ^ ((∑ i ∈ Finset.range n, r_vec i) +
            ((∑ i ∈ Finset.range n, s_vec i) - k) * s -
            ((∑ i ∈ Finset.range n, s_vec i) - k)) * U ^ k) := by
  rw [wordH_eval_eq_sum_range hUV r_vec s_vec n]; symm
  refine Finset.sum_subset
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
    fun k hk hnot ↦ ?_
  have hk_le : k ≤ ∑ i ∈ Finset.range n, s_vec i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_lt : k < s_vec 0 := by by_contra! hge; exact hnot (Finset.mem_Icc.mpr ⟨hge, hk_le⟩)
  rw [wordGenQStirling_eq_zero_of_lt_first r_vec s_vec hn s h q hk_lt, zero_smul]

end WordGenQStirling

section PowerCommutation

/-- Block normal-ordering transition factor
$\Gamma_{q,s}[j, r', s'] = q^{r'(s' - j)} \begin{bmatrix} s' \\ j \end{bmatrix}_{q^{s - 1}}
\prod_{i = 0}^{j - 1} [r' + i(s - 1)]_q$. -/
def wordGamma {R : Type*} [CommRing R] (q : Rˣ) (s j : ℕ) (r' : ℤ) (s' : ℕ) : R :=
  ((q ^ (r' * ((s' : ℤ) - j)) : Rˣ) : R) *
    QAnalogue.qBinom ((q ^ ((s : ℤ) - 1) : Rˣ) : R) s' j *
    ∏ i ∈ Finset.range j, QAnalogue.signedQInt q (r' + (i : ℤ) * ((s : ℤ) - 1))

/-- Unapplied unfolding of `wordGamma`. -/
lemma wordGamma_def {R : Type*} [CommRing R] (q : Rˣ) (s j : ℕ) (r' : ℤ) :
    wordGamma q s j r' = fun (s' : ℕ) ↦
      ((q ^ (r' * ((s' : ℤ) - j)) : Rˣ) : R) *
        QAnalogue.qBinom ((q ^ ((s : ℤ) - 1) : Rˣ) : R) s' j *
        ∏ i ∈ Finset.range j, QAnalogue.signedQInt q (r' + (i : ℤ) * ((s : ℤ) - 1)) := by rfl

/-- Pointwise evaluation of `wordGamma`. -/
@[simp, grind =]
lemma wordGamma_apply {R : Type*} [CommRing R] (q : Rˣ) (s j : ℕ) (r' : ℤ) (s' : ℕ) :
    wordGamma q s j r' s' =
      ((q ^ (r' * ((s' : ℤ) - j)) : Rˣ) : R) *
        QAnalogue.qBinom ((q ^ ((s : ℤ) - 1) : Rˣ) : R) s' j *
        ∏ i ∈ Finset.range j, QAnalogue.signedQInt q (r' + (i : ℤ) * ((s : ℤ) - 1)) := by rfl

private lemma prod_signedQInt_zero_of_lt {R : Type*} [CommRing R] (q : Rˣ)
    {r' j : ℕ} (hlt : r' < j) :
    (∏ i ∈ Finset.range j, QAnalogue.signedQInt q ((r' : ℤ) + (i : ℤ) * ((0 : ℤ) - 1))) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by
    rw [show (r' : ℤ) + (r' : ℤ) * ((0 : ℤ) - 1) = 0 by ring, QAnalogue.signedQInt_zero])

private lemma units_zpow_mul {R : Type*} [CommRing R] (q : Rˣ) (a b : ℤ) :
    ((q ^ a : Rˣ) : R) * ((q ^ b : Rˣ) : R) = ((q ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

private lemma units_zpow_natCast {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    ((q ^ (m : ℤ) : Rˣ) : R) = (q : R) ^ m := by rw [zpow_natCast, Units.val_pow_eq_pow_val]

private lemma units_zpow_pow {R : Type*} [CommRing R] (q : Rˣ) (a : ℤ) (m : ℕ) :
    (((q ^ a : Rˣ) : R)) ^ m = ((q ^ (a * m) : Rˣ) : R) := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

private noncomputable def laurentTUnit (R : Type*) [CommRing R] : (LaurentPolynomial R)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩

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

/-- Normal-ordering expansion of $U^{s'} V^{r'}$ for any $q$-boson pair `(U, V)` with unit
parameter `q : Rˣ` and arbitrary `s : ℕ` (including `s = 0`). -/
theorem U_pow_mul_V_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h : R} {q : Rˣ} {U V : A} (hUV : IsQBosonPair s h (q : R) U V) (s' r' : ℕ) :
    U ^ s' * V ^ r' =
      ∑ j ∈ Finset.range (s' + 1),
        (h ^ j * ((q ^ ((r' : ℤ) * ((s' : ℤ) - j)) : Rˣ) : R) *
          QAnalogue.qBinom ((q ^ ((s : ℤ) - 1) : Rˣ) : R) s' j *
          ∏ i ∈ Finset.range j, QAnalogue.signedQInt q ((r' : ℤ) + (i : ℤ) * ((s : ℤ) - 1))) •
          (V ^ (r' + j * s - j) * U ^ (s' - j)) := by
  set Q : R := ((q ^ ((s : ℤ) - 1) : Rˣ) : R)
  let P : ℕ → R := fun j ↦
    ∏ i ∈ Finset.range j, QAnalogue.signedQInt q ((r' : ℤ) + (i : ℤ) * ((s : ℤ) - 1))
  change U ^ s' * V ^ r' = ∑ j ∈ Finset.range (s' + 1),
    (h ^ j * ((q ^ ((r' : ℤ) * ((s' : ℤ) - j)) : Rˣ) : R) *
      QAnalogue.qBinom Q s' j * P j) • (V ^ (r' + j * s - j) * U ^ (s' - j))
  induction s' with
  | zero => simp [P]
  | succ s' ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hstep : ∀ j ∈ Finset.range (s' + 1),
        U * ((h ^ j * ((q ^ ((r' : ℤ) * ((s' : ℤ) - j)) : Rˣ) : R) *
            QAnalogue.qBinom Q s' j * P j) • (V ^ (r' + j * s - j) * U ^ (s' - j))) =
          (h ^ j * ((q ^ ((r' : ℤ) * (((s' + 1 : ℕ) : ℤ) - j)) : Rˣ) : R) *
            (Q ^ j * QAnalogue.qBinom Q s' j) * P j) •
              (V ^ (r' + j * s - j) * U ^ (s' + 1 - j)) +
          (h ^ (j + 1) * ((q ^ ((r' : ℤ) * (((s' + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ))) : Rˣ) : R) *
            QAnalogue.qBinom Q s' j * P (j + 1)) •
              (V ^ (r' + (j + 1) * s - (j + 1)) * U ^ (s' + 1 - (j + 1))) := by
      intro j hj
      have hj_le : j ≤ s' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hP_succ : P (j + 1) =
          P j * QAnalogue.signedQInt q ((r' : ℤ) + (j : ℤ) * ((s : ℤ) - 1)) :=
        Finset.prod_range_succ _ j
      by_cases hle : j ≤ r' + j * s
      · have hexp : ((r' + j * s - j : ℕ) : ℤ) = (r' : ℤ) + (j : ℤ) * ((s : ℤ) - 1) := by
          rw [Int.ofNat_sub hle]; push_cast; ring
        rw [mul_smul_comm, ← mul_assoc U, U_mul_V_pow hUV (r' + j * s - j), add_mul,
          smul_mul_assoc, smul_mul_assoc, smul_add, smul_smul, smul_smul, mul_assoc (V ^ _),
          ← pow_succ', show s' - j + 1 = s' + 1 - j by omega,
          show s' + 1 - (j + 1) = s' - j by omega]
        congr 1
        · congr 1
          rw [← units_zpow_natCast q (r' + j * s - j), hexp, units_zpow_pow q ((s : ℤ) - 1) j]
          have hmul : ((q ^ ((r' : ℤ) * ((s' : ℤ) - j)) : Rˣ) : R) *
              ((q ^ ((r' : ℤ) + (j : ℤ) * ((s : ℤ) - 1)) : Rˣ) : R) =
              ((q ^ ((r' : ℤ) * (((s' + 1 : ℕ) : ℤ) - j)) : Rˣ) : R) *
                ((q ^ (((s : ℤ) - 1) * j) : Rˣ) : R) := by
            rw [units_zpow_mul, units_zpow_mul]; congr 2; push_cast; ring
          calc _ = h ^ j * (((q ^ ((r' : ℤ) * ((s' : ℤ) - j)) : Rˣ) : R) *
                  ((q ^ ((r' : ℤ) + (j : ℤ) * ((s : ℤ) - 1)) : Rˣ) : R)) *
                  QAnalogue.qBinom Q s' j * P j := by ring
            _ = _ := by rw [hmul]; ring
        · by_cases hM : r' + j * s - j = 0
          · have hzero : QAnalogue.signedQInt q ((r' : ℤ) + (j : ℤ) * ((s : ℤ) - 1)) = 0 := by
              rw [← hexp, hM, Nat.cast_zero, QAnalogue.signedQInt_zero]
            simp [hM, hP_succ, hzero]
          · rw [show r' + j * s - j + s - 1 = r' + (j + 1) * s - (j + 1) by
                rw [Nat.succ_mul]; omega,
              show ((s' + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = (s' : ℤ) - j by push_cast; ring,
              hP_succ, ← QAnalogue.signedQInt_natCast q (r' + j * s - j), hexp]
            congr 1; ring
      · have hs0 : s = 0 := by
          rcases Nat.eq_zero_or_pos s with rfl | hspos
          · rfl
          · exfalso; exact hle (le_trans (Nat.le_mul_of_pos_right j hspos) (Nat.le_add_left _ _))
        subst hs0
        have hPj : P j = 0 := prod_signedQInt_zero_of_lt q (by omega)
        rw [hPj, hP_succ, hPj]; simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsum1 : ∀ f : ℕ → A, f (s' + 1) = 0 →
        ∑ j ∈ Finset.range (s' + 1), f j = ∑ j ∈ Finset.range (s' + 2), f j := fun f hf ↦ by
      rw [Finset.sum_range_succ f (s' + 1), hf, add_zero]
    rw [hsum1 _ (by rw [QAnalogue.qBinom_eq_zero_of_lt Q (Nat.lt_succ_self s')]; simp),
      show (∑ j ∈ Finset.range (s' + 1),
            (h ^ (j + 1) *
              ((q ^ ((r' : ℤ) * (((s' + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ))) : Rˣ) : R) *
              QAnalogue.qBinom Q s' j * P (j + 1)) •
              (V ^ (r' + (j + 1) * s - (j + 1)) * U ^ (s' + 1 - (j + 1)))) =
          ∑ j ∈ Finset.range (s' + 2),
            (if j = 0 then (0 : R) else
              h ^ j * ((q ^ ((r' : ℤ) * (((s' + 1 : ℕ) : ℤ) - j)) : Rˣ) : R) *
                QAnalogue.qBinom Q s' (j - 1) * P j) •
                (V ^ (r' + j * s - j) * U ^ (s' + 1 - j)) by
        symm; rw [Finset.sum_range_succ']; simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul]; congr 1
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        QAnalogue.qBinom_succ_succ Q s' j']
      ring

/-- Nonnegative-exponent normal-ordering expansion of $U^{s'} V^{r'}$ when `1 ≤ s`, valid over
any commutative ring `R` and arbitrary `q : R` (without unit assumption). -/
theorem U_pow_mul_V_pow_of_pos {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} (hs : 1 ≤ s) {h q : R} {U V : A} (hUV : IsQBosonPair s h q U V) (s' r' : ℕ) :
    U ^ s' * V ^ r' =
      ∑ j ∈ Finset.range (s' + 1),
        (h ^ j * q ^ (r' * (s' - j)) * QAnalogue.qBinom (q ^ (s - 1)) s' j *
          ∏ i ∈ Finset.range j, QAnalogue.qInt q (r' + i * (s - 1))) •
          (V ^ (r' + j * (s - 1)) * U ^ (s' - j)) := by
  set w : List WordStep := List.replicate s' .U ++ List.replicate r' .V
  have hU : w.count .U = s' := by simp [w, List.count_replicate]
  have hV : w.count .V = r' := by simp [w, List.count_replicate]
  have heval : WordStep.eval U V w = U ^ s' * V ^ r' := by
    simp [w, WordStep.eval_append, WordStep.eval_replicate_U, WordStep.eval_replicate_V]
  rw [← heval, word_eval_eq_sum_rookNumber hUV w, hU, hV]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ s' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp_V : r' + j * s - j = r' + j * (s - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]; have := Nat.le_mul_of_pos_right j hs; omega
  rw [hexp_V]; congr 1
  suffices hpoly :
      rookNumber (boardOfWord w) s (Polynomial.C h) (Polynomial.X : R[X]) j =
        (Polynomial.C h : R[X]) ^ j * (Polynomial.X : R[X]) ^ (r' * (s' - j)) *
          QAnalogue.qBinom ((Polynomial.X : R[X]) ^ (s - 1)) s' j *
          ∏ i ∈ Finset.range j, QAnalogue.qInt (Polynomial.X : R[X]) (r' + i * (s - 1)) by
    have hev := congrArg (Polynomial.evalRingHom q) hpoly
    simp only [map_rookNumber_boardOfWord, map_mul, map_pow, map_prod, QAnalogue.map_qBinom,
      QAnalogue.map_qInt] at hev
    simpa using hev
  apply Polynomial.toLaurent_injective
  let qt := laurentTUnit R
  let hL := Polynomial.toLaurent (Polynomial.C h)
  have h1 : (∑ k ∈ Finset.range (w.count .U + 1),
      rookNumber (boardOfWord w) s hL (qt : _) k •
        (qBosonV _ s hL (qt : _) ^ (w.count .V + k * s - k) *
          qBosonU _ s hL (qt : _) ^ (w.count .U - k))) =
      ∑ j ∈ Finset.range (s' + 1),
        (hL ^ j * ((qt ^ ((r' : ℤ) * ((s' : ℤ) - j)) : _) : LaurentPolynomial R) *
          QAnalogue.qBinom ((qt ^ ((s : ℤ) - 1) : _) : LaurentPolynomial R) s' j *
          ∏ i ∈ Finset.range j,
            QAnalogue.signedQInt qt ((r' : ℤ) + (i : ℤ) * ((s : ℤ) - 1))) •
          (qBosonV _ s hL (qt : _) ^ (r' + j * s - j) *
            qBosonU _ s hL (qt : _) ^ (s' - j)) := by
    rw [← word_eval_eq_sum_rookNumber (isQBosonPair_qBosonAlgebra _ s hL (qt : _)) w,
      show WordStep.eval (qBosonU _ s hL (qt : _)) (qBosonV _ s hL (qt : _)) w =
          qBosonU _ s hL (qt : _) ^ s' * qBosonV _ s hL (qt : _) ^ r' by
        simp [w, WordStep.eval_append, WordStep.eval_replicate_U, WordStep.eval_replicate_V]]
    exact U_pow_mul_V_pow (isQBosonPair_qBosonAlgebra _ s hL (qt : _)) s' r'
  have hsub : ∑ m ∈ Finset.range (s' + 1),
      (rookNumber (boardOfWord w) s hL (qt : _) m -
        (hL ^ m * ((qt ^ ((r' : ℤ) * ((s' : ℤ) - m)) : _) : LaurentPolynomial R) *
          QAnalogue.qBinom ((qt ^ ((s : ℤ) - 1) : _) : LaurentPolynomial R) s' m *
          ∏ i ∈ Finset.range m,
            QAnalogue.signedQInt qt ((r' : ℤ) + (i : ℤ) * ((s : ℤ) - 1)))) •
        (qBosonV _ s hL (qt : _) ^ (r' + m * s - m) *
          qBosonU _ s hL (qt : _) ^ (s' - m)) = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [hU, hV] using h1
  rw [← Finset.sum_range_reflect] at hsub
  have hdiff : ∑ k ∈ Finset.range (s' + 1),
      (rookNumber (boardOfWord w) s hL (qt : _) (s' - k) -
        (hL ^ (s' - k) *
          ((qt ^ ((r' : ℤ) * ((s' : ℤ) - (s' - k : ℕ))) : _) : LaurentPolynomial R) *
          QAnalogue.qBinom ((qt ^ ((s : ℤ) - 1) : _) : LaurentPolynomial R) s' (s' - k) *
          ∏ i ∈ Finset.range (s' - k),
            QAnalogue.signedQInt qt ((r' : ℤ) + (i : ℤ) * ((s : ℤ) - 1)))) •
        (qBosonV _ s hL (qt : _) ^ (r' + (s' - k) * s - (s' - k)) *
          qBosonU _ s hL (qt : _) ^ k) = 0 := by
    rw [← hsub]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ s' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, show s' - (s' - k) = k by omega]
  have hcoef := sub_eq_zero.mp ((normalForm_eq_zero_iff (N := s')).mp hdiff (s' - j) (by omega))
  rw [show s' - (s' - j) = j by omega] at hcoef
  simp only [map_rookNumber_boardOfWord, map_mul, map_pow, map_prod, QAnalogue.map_qBinom,
    QAnalogue.map_qInt, Polynomial.toLaurent_X]
  rw [show (LaurentPolynomial.T 1 : LaurentPolynomial R) = (qt : LaurentPolynomial R) by rfl, hcoef]
  rw [show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) by omega,
    show (r' : ℤ) * ((s' : ℤ) - (j : ℤ)) = ((r' * (s' - j) : ℕ) : ℤ) by
      rw [Nat.cast_mul, Int.ofNat_sub hj_le],
    units_zpow_natCast, units_zpow_natCast]
  rfl

end PowerCommutation

section ExplicitWordComposition

private lemma sum_filter_lt_castSucc {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (m + 1) → M) (i : Fin m) :
    ∑ u ∈ Finset.univ.filter (· < i.castSucc), f u =
      ∑ u ∈ Finset.univ.filter (· < i), f u.castSucc := by
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  simp [not_lt_of_ge (Fin.le_last _), Fin.castSucc_lt_castSucc_iff]

private lemma sum_filter_lt_last {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (m + 1) → M) :
    ∑ u ∈ Finset.univ.filter (· < Fin.last m), f u =
      ∑ u : Fin m, f u.castSucc := by
  simp only [Finset.sum_filter]; rw [Fin.sum_univ_castSucc]; simp [Fin.castSucc_lt_last]

private lemma prod_wordGamma_eq_zero_of_lt {R : Type*} [CommRing R] (q : Rˣ)
    (r_vec s_vec : ℕ → ℕ) :
    ∀ (m s : ℕ) (j : Fin m → ℕ),
      (∑ t ∈ Finset.range m, r_vec t) + (∑ i : Fin m, j i) * s < ∑ i : Fin m, j i →
      (∏ i : Fin m,
        wordGamma q s (j i)
          ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) +
            (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1))
          (s_vec (i.val + 1))) = 0
  | 0, _, _, hlt => absurd hlt (by simp)
  | m + 1, s, j, hlt => by
    rw [Fin.prod_univ_castSucc]
    let j' : Fin m → ℕ := fun i ↦ j i.castSucc
    have hsum_j : (∑ i : Fin (m + 1), j i) = (∑ i : Fin m, j' i) + j (Fin.last m) :=
      Fin.sum_univ_castSucc j
    have hcast : (∏ i : Fin m,
        wordGamma q s (j i.castSucc)
          ((∑ t ∈ Finset.range (i.castSucc.val + 1), (r_vec t : ℤ)) +
            (∑ u ∈ Finset.univ.filter (· < i.castSucc), (j u : ℤ)) * ((s : ℤ) - 1))
          (s_vec (i.castSucc.val + 1))) =
        ∏ i : Fin m,
          wordGamma q s (j' i)
            ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) +
              (∑ u ∈ Finset.univ.filter (· < i), (j' u : ℤ)) * ((s : ℤ) - 1))
            (s_vec (i.val + 1)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [sum_filter_lt_castSucc (fun u ↦ (j u : ℤ)) i]; rfl
    rw [hcast]
    by_cases hprev : (∑ t ∈ Finset.range m, r_vec t) + (∑ i : Fin m, j' i) * s < ∑ i : Fin m, j' i
    · rw [prod_wordGamma_eq_zero_of_lt q r_vec s_vec m s j' hprev, zero_mul]
    · have hs0 : s = 0 := by
        rcases Nat.eq_zero_or_pos s with rfl | hspos
        · rfl
        · exfalso; exact not_le_of_gt hlt
            (le_trans (Nat.le_mul_of_pos_right _ hspos) (Nat.le_add_left _ _))
      subst hs0
      simp only [mul_zero, add_zero] at hlt hprev
      have hJ_le : ∑ i : Fin m, j' i ≤ ∑ t ∈ Finset.range (m + 1), r_vec t := by
        rw [Finset.sum_range_succ]; omega
      have hlast_gt :
          (∑ t ∈ Finset.range (m + 1), r_vec t) - (∑ i : Fin m, j' i) < j (Fin.last m) := by
        rw [hsum_j] at hlt; omega
      have hlast_zero : wordGamma q 0 (j (Fin.last m))
          ((∑ t ∈ Finset.range ((Fin.last m).val + 1), (r_vec t : ℤ)) +
            (∑ u ∈ Finset.univ.filter (· < Fin.last m), (j u : ℤ)) * (((0 : ℕ) : ℤ) - 1))
          (s_vec ((Fin.last m).val + 1)) = 0 := by
        rw [wordGamma_apply, Fin.val_last, sum_filter_lt_last (fun u ↦ (j u : ℤ))]
        set M : ℕ := (∑ t ∈ Finset.range (m + 1), r_vec t) - ∑ i : Fin m, j' i
        have hM_int : ((∑ t ∈ Finset.range (m + 1), (r_vec t : ℤ)) +
            (∑ u : Fin m, (j' u : ℤ)) * (((0 : ℕ) : ℤ) - 1)) = (M : ℤ) := by
          have hsub := Int.ofNat_sub hJ_le; push_cast [M] at hsub ⊢; linarith
        rw [hM_int, Nat.cast_zero, prod_signedQInt_zero_of_lt q hlast_gt, mul_zero]
      rw [hlast_zero, mul_zero]

private lemma sum_piFinset_le_sum_range (s_vec : ℕ → ℕ) (m : ℕ)
    {j : Fin m → ℕ} (hj : j ∈ Fintype.piFinset fun i : Fin m ↦ Finset.Iic (s_vec (i.val + 1))) :
    ∑ i : Fin m, j i ≤ (∑ t ∈ Finset.range (m + 1), s_vec t) - s_vec 0 := by
  have hsum_s : (∑ t ∈ Finset.range (m + 1), s_vec t) =
      s_vec 0 + ∑ i : Fin m, s_vec (i.val + 1) := by
    rw [Finset.sum_range_succ', add_comm, Fin.sum_univ_eq_sum_range (fun k ↦ s_vec (k + 1)) m]
  have hle : ∑ i : Fin m, j i ≤ ∑ i : Fin m, s_vec (i.val + 1) :=
    Finset.sum_le_sum fun i _ ↦ Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hj i)
  omega

/-- Multi-sum normal-ordering expansion of the block word `wordH r_vec s_vec n` (`1 ≤ n`) with the
scalar power `h ^ (∑ i, j i)` factored outside the product of `wordGamma` transitions. -/
theorem wordH_eval_eq_sum_wordGamma {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {s : ℕ} {h : R} {q : Rˣ} {U V : A} (hUV : IsQBosonPair s h (q : R) U V)
    (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    WordStep.eval U V (wordH r_vec s_vec n) =
      ∑ j ∈ Fintype.piFinset (fun i : Fin (n - 1) ↦ Finset.Iic (s_vec (i.val + 1))),
        (h ^ (∑ i : Fin (n - 1), j i) *
          ∏ i : Fin (n - 1),
            wordGamma q s (j i)
              ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) +
                (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1))
              (s_vec (i.val + 1))) •
          (V ^ ((∑ t ∈ Finset.range n, r_vec t) +
              (∑ i : Fin (n - 1), j i) * s - (∑ i : Fin (n - 1), j i)) *
            U ^ ((∑ t ∈ Finset.range n, s_vec t) - ∑ i : Fin (n - 1), j i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  rw [Nat.add_sub_cancel]
  induction m with
  | zero =>
    have hpi : (Fintype.piFinset fun i : Fin 0 ↦ Finset.Iic (s_vec (i.val + 1))) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    rw [hpi]; simp [wordH_succ, wordH_zero]
  | succ m ih =>
    have hword : wordH r_vec s_vec (m + 2) =
        List.replicate (r_vec (m + 1)) .V ++ List.replicate (s_vec (m + 1)) .U ++
          wordH r_vec s_vec (m + 1) := rfl
    rw [hword, WordStep.eval_append, WordStep.eval_append, WordStep.eval_replicate_V,
      WordStep.eval_replicate_U, ih, Finset.mul_sum]
    set S_prev := ∑ t ∈ Finset.range (m + 1), s_vec t
    set R_prev := ∑ t ∈ Finset.range (m + 1), r_vec t
    let term (j : Fin (m + 1) → ℕ) : A :=
      (h ^ (∑ i : Fin (m + 1), j i) *
        ∏ i : Fin (m + 1),
          wordGamma q s (j i)
            ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) +
              (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1))
            (s_vec (i.val + 1))) •
        (V ^ ((∑ t ∈ Finset.range (m + 2), r_vec t) +
            (∑ i : Fin (m + 1), j i) * s - (∑ i : Fin (m + 1), j i)) *
          U ^ ((∑ t ∈ Finset.range (m + 2), s_vec t) - ∑ i : Fin (m + 1), j i))
    have hinner : ∀ j' ∈ Fintype.piFinset (fun i : Fin m ↦ Finset.Iic (s_vec (i.val + 1))),
        V ^ r_vec (m + 1) * U ^ s_vec (m + 1) *
          ((h ^ (∑ i : Fin m, j' i) *
            ∏ i : Fin m,
              wordGamma q s (j' i)
                ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) +
                  (∑ u ∈ Finset.univ.filter (· < i), (j' u : ℤ)) * ((s : ℤ) - 1))
                (s_vec (i.val + 1))) •
            (V ^ (R_prev + (∑ i : Fin m, j' i) * s - ∑ i : Fin m, j' i) *
              U ^ (S_prev - ∑ i : Fin m, j' i))) =
          ∑ jl ∈ Finset.Iic (s_vec (m + 1)), term (Fin.snoc (α := fun _ ↦ ℕ) j' jl) := by
      intro j' hj'
      set J' := ∑ i : Fin m, j' i
      set P' : R := ∏ i : Fin m,
        wordGamma q s (j' i)
          ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) +
            (∑ u ∈ Finset.univ.filter (· < i), (j' u : ℤ)) * ((s : ℤ) - 1))
          (s_vec (i.val + 1))
      have hJ'_le_S : J' ≤ S_prev :=
        le_trans (sum_piFinset_le_sum_range s_vec m hj') (Nat.sub_le _ _)
      have hsnoc_prod : ∀ jl : ℕ,
          (∏ i : Fin (m + 1),
            wordGamma q s (Fin.snoc (α := fun _ ↦ ℕ) j' jl i)
              ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) +
                (∑ u ∈ Finset.univ.filter (· < i),
                  ((Fin.snoc (α := fun _ ↦ ℕ) j' jl u : ℕ) : ℤ)) * ((s : ℤ) - 1))
              (s_vec (i.val + 1))) =
            P' * wordGamma q s jl ((R_prev : ℤ) + (J' : ℤ) * ((s : ℤ) - 1)) (s_vec (m + 1)) := by
        intro jl; rw [Fin.prod_univ_castSucc]; congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Fin.snoc_castSucc,
            sum_filter_lt_castSucc (fun u ↦ ((Fin.snoc (α := fun _ ↦ ℕ) j' jl u : ℕ) : ℤ)) i]
          simp only [Fin.val_castSucc, Fin.snoc_castSucc]
        · rw [Fin.snoc_last, Fin.val_last,
            sum_filter_lt_last (fun u ↦ ((Fin.snoc (α := fun _ ↦ ℕ) j' jl u : ℕ) : ℤ))]
          simp only [Fin.snoc_castSucc, R_prev, J', Nat.cast_sum]
      have hsnoc_sum :
          ∀ jl : ℕ, (∑ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ ℕ) j' jl i) = J' + jl :=
        fun jl ↦ by rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, J']
      by_cases hlt : R_prev + J' * s < J'
      · have hP0 : P' = 0 := prod_wordGamma_eq_zero_of_lt q r_vec s_vec m s j'
          (by
            have hr : ∑ t ∈ Finset.range m, r_vec t ≤ R_prev := by
              simp only [R_prev, Finset.sum_range_succ]; omega
            dsimp only [J'] at hlt
            omega)
        rw [hP0, mul_zero, zero_smul, mul_zero]; symm
        exact Finset.sum_eq_zero fun jl _ ↦ by
          dsimp only [term]; rw [hsnoc_prod jl, hP0, zero_mul, mul_zero, zero_smul]
      · have hJ'_le_R : J' ≤ R_prev + J' * s := not_lt.mp hlt
        set M' := R_prev + J' * s - J'
        have hM'_int : (M' : ℤ) = (R_prev : ℤ) + (J' : ℤ) * ((s : ℤ) - 1) := by
          rw [Int.ofNat_sub hJ'_le_R]; push_cast; ring
        rw [mul_smul_comm, mul_assoc (V ^ r_vec (m + 1)), ← mul_assoc (U ^ s_vec (m + 1)),
          U_pow_mul_V_pow hUV (s_vec (m + 1)) M',
          show Finset.range (s_vec (m + 1) + 1) = Finset.Iic (s_vec (m + 1)) by
            ext x; simp [Finset.mem_range, Finset.mem_Iic],
          Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun jl hjl ↦ ?_
        have hjl_le : jl ≤ s_vec (m + 1) := Finset.mem_Iic.mp hjl
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]; dsimp only [term]
        rw [hsnoc_sum jl, hsnoc_prod jl, mul_assoc (V ^ (M' + jl * s - jl)), ← pow_add U,
          ← mul_assoc (V ^ r_vec (m + 1)), ← pow_add V,
          show (s_vec (m + 1) - jl) + (S_prev - J') =
              (∑ t ∈ Finset.range (m + 2), s_vec t) - (J' + jl) by
            rw [Finset.sum_range_succ s_vec (m + 1)]; omega]
        have hcoef : (h ^ J' * P') *
            (h ^ jl * ((q ^ ((M' : ℤ) * (((s_vec (m + 1) : ℕ) : ℤ) - jl)) : Rˣ) : R) *
              QAnalogue.qBinom ((q ^ ((s : ℤ) - 1) : Rˣ) : R) (s_vec (m + 1)) jl *
              ∏ i ∈ Finset.range jl,
                QAnalogue.signedQInt q ((M' : ℤ) + (i : ℤ) * ((s : ℤ) - 1))) =
            h ^ (J' + jl) *
              (P' * wordGamma q s jl ((R_prev : ℤ) + (J' : ℤ) * ((s : ℤ) - 1))
                (s_vec (m + 1))) := by rw [wordGamma_apply, ← hM'_int, pow_add]; ring
        rw [hcoef]
        by_cases hjl_M : jl ≤ M' + jl * s
        · rw [show r_vec (m + 1) + (M' + jl * s - jl) =
              (∑ t ∈ Finset.range (m + 2), r_vec t) + (J' + jl) * s - (J' + jl) by
            rw [Finset.sum_range_succ r_vec (m + 1), add_mul]; dsimp only [M']; omega]
        · have hs0 : s = 0 := by
            rcases Nat.eq_zero_or_pos s with rfl | hspos
            · rfl
            · exfalso; exact hjl_M
                (le_trans (Nat.le_mul_of_pos_right jl hspos) (Nat.le_add_left _ _))
          subst hs0
          have hw0 : wordGamma q 0 jl ((R_prev : ℤ) + (J' : ℤ) * (((0 : ℕ) : ℤ) - 1))
              (s_vec (m + 1)) = 0 := by
            rw [← hM'_int, wordGamma_apply, Nat.cast_zero,
              prod_signedQInt_zero_of_lt q (by omega), mul_zero]
          rw [hw0, mul_zero, mul_zero, zero_smul, zero_smul]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun p ↦ Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2)
      (fun j ↦ (fun i ↦ j i.castSucc, j (Fin.last m))) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      refine Fintype.mem_piFinset.mpr fun i ↦ ?_
      induction i using Fin.lastCases with
      | last => simpa [Fin.snoc_last] using hp2
      | cast i₀ => simpa [Fin.snoc_castSucc] using Fintype.mem_piFinset.mp hp1 i₀
    · intro j hj
      exact Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hj i.castSucc,
          by simpa using Fintype.mem_piFinset.mp hj (Fin.last m)⟩
    · intro p _; ext i <;> simp
    · intro j _; ext i; induction i using Fin.lastCases <;> simp

/-- Counterexample showing that placing `h ^ (∑ u, j u)` inside `∏ i : Fin (n - 1)` fails at
`n = 3`, `s = 2`, `h = 2`, `q = 2` for constant unit exponent vectors in
`QBosonAlgebra ℚ 2 2 2`. -/
theorem wordH_longsum_printed_counterexample :
    let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let U := qBosonU ℚ 2 (2 : ℚ) (q : ℚ)
    let V := qBosonV ℚ 2 (2 : ℚ) (q : ℚ)
    WordStep.eval U V (wordH (fun _ ↦ 1) (fun _ ↦ 1) 3) ≠
      ∑ j ∈ Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Iic 1),
        (∏ i : Fin 2,
          (2 : ℚ) ^ (∑ u : Fin 2, j u) *
            wordGamma q 2 (j i)
              ((∑ _t ∈ Finset.range (i.val + 1), (1 : ℤ)) +
                (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((2 : ℤ) - 1)) 1) •
          (V ^ (3 + (∑ i : Fin 2, j i) * 2 - ∑ i : Fin 2, j i) *
            U ^ (3 - ∑ i : Fin 2, j i)) := by
  intro q U V heq
  have hLHS : WordStep.eval U V (wordH (fun _ ↦ 1) (fun _ ↦ 1) 3) =
      ∑ k ∈ Finset.range (3 + 1),
        genQStirlingSecond 2 (2 : ℚ) (q : ℚ) 3 k • (V ^ (k + 2 * (3 - k)) * U ^ k) := by
    rw [wordH_ones_eq_wordVU, WordStep.eval_wordVU]
    exact qBoson_V_mul_U_pow (isQBosonPair_qBosonAlgebra ℚ 2 (2 : ℚ) (q : ℚ)) 3
  set S : Finset (Fin 2 → ℕ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Iic 1
  have hS : S = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext j
    simp only [S, Fintype.mem_piFinset, Finset.mem_Iic, Fin.forall_fin_two, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hj0, hj1⟩
      interval_cases h0 : j 0 <;> interval_cases h1 : j 1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  rw [hLHS, hS,
    Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
    Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
    Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
    Finset.sum_singleton] at heq
  have hf0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext x; simp
  have hf1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext x; fin_cases x <;> simp
  have hw_eval : ∀ (jv : ℕ) (r' : ℤ),
      wordGamma q 2 jv r' 1 =
        (((q ^ (r' * (1 - (jv : ℤ))) : ℚˣ) : ℚ) *
          QAnalogue.qBinom (2 : ℚ) 1 jv *
          ∏ m ∈ Finset.range jv, QAnalogue.signedQInt q (r' + m)) :=
    fun jv r' ↦ by simp [wordGamma_apply, q]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, hf0, hf1, Finset.sum_empty, Finset.sum_singleton, hw_eval] at heq
  have hs1 : QAnalogue.signedQInt q 1 = (1 : ℚ) := by simp
  have hs2 : QAnalogue.signedQInt q 2 = (3 : ℚ) := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, QAnalogue.signedQInt_natCast, QAnalogue.qInt_succ,
      QAnalogue.qInt_one_right]; norm_num [q]
  have hs3 : QAnalogue.signedQInt q 3 = (7 : ℚ) := by
    rw [show (3 : ℤ) = (3 : ℕ) by rfl, QAnalogue.signedQInt_natCast, QAnalogue.qInt_succ,
      QAnalogue.qInt_succ, QAnalogue.qInt_one_right]; norm_num [q]
  norm_num [Finset.prod_range_zero, Finset.prod_range_one, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_self, hs1, hs2, hs3, q] at heq
  let cR : ℕ → ℚ := fun k ↦ if k = 1 then 112 else if k = 2 then 56 else if k = 3 then 8 else 0
  have hRHS : (8 : ℚ) • (V ^ 3 * U ^ 3) +
      ((24 : ℚ) • (V ^ 4 * U ^ 2) + ((32 : ℚ) • (V ^ 4 * U ^ 2) + (112 : ℚ) • (V ^ 5 * U))) =
      ∑ k ∈ Finset.range (3 + 1), cR k • (V ^ (k + 2 * (3 - k)) * U ^ k) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cR]; norm_num
    rw [show (56 : ℚ) = 24 + 32 by norm_num, add_smul]; abel
  have hdiff : ∑ k ∈ Finset.range (3 + 1),
      (genQStirlingSecond 2 (2 : ℚ) (q : ℚ) 3 k - cR k) •
        (V ^ (k + 2 * (3 - k)) * U ^ k) = 0 := by
    simp_rw [sub_smul]; rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr (heq.trans hRHS)
  have hc1 := (normalForm_eq_zero_iff (R := ℚ) (s := 2) (h := 2) (q := (q : ℚ)) (N := 3)
    (c := fun k ↦ genQStirlingSecond 2 (2 : ℚ) (q : ℚ) 3 k - cR k)
    (f := fun k ↦ k + 2 * (3 - k))).mp hdiff 1 (by omega)
  have hS31 : genQStirlingSecond 2 (2 : ℚ) (q : ℚ) 3 1 = 28 := by
    simp [genQStirlingSecond_succ_succ, genQStirlingSecond_succ_zero, genQStirlingSecond_self,
      QAnalogue.qInt_succ, q]; norm_num
  rw [hS31] at hc1; norm_num [cR] at hc1

/-- Explicit weak-composition product formula for `wordGenQStirling` when `1 ≤ n` and
`k ≤ ∑ i ∈ Finset.range n, s_vec i`. -/
theorem wordGenQStirling_eq_sum_wordGamma {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (h : R) (q : Rˣ) {k : ℕ}
    (hk : k ≤ ∑ i ∈ Finset.range n, s_vec i) :
    wordGenQStirling r_vec s_vec n s h (q : R) k =
      h ^ ((∑ i ∈ Finset.range n, s_vec i) - k) *
        ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1)))
            ((∑ i ∈ Finset.range n, s_vec i) - k),
          ∏ i : Fin (n - 1),
            wordGamma q s (j i)
              ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) +
                (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1))
              (s_vec (i.val + 1)) := by
  set S := ∑ i ∈ Finset.range n, s_vec i
  set Rsum := ∑ i ∈ Finset.range n, r_vec i
  have hUV := isQBosonPair_qBosonAlgebra R s h (q : R)
  have h2 := (wordH_eval_eq_sum_range hUV r_vec s_vec n).symm.trans
    (wordH_eval_eq_sum_wordGamma hUV r_vec s_vec hn)
  set Pset := Fintype.piFinset fun i : Fin (n - 1) ↦ Finset.Iic (s_vec (i.val + 1))
  let G (j : Fin (n - 1) → ℕ) : R := ∏ i : Fin (n - 1),
    wordGamma q s (j i)
      ((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) +
        (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1)) (s_vec (i.val + 1))
  have hJ_le : ∀ j ∈ Pset, ∑ i : Fin (n - 1), j i ≤ S := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact le_trans (sum_piFinset_le_sum_range s_vec m hj) (Nat.sub_le _ _)
  have hfiber : (∑ j ∈ Pset,
        (h ^ (∑ i : Fin (n - 1), j i) * G j) •
          (qBosonV R s h (q : R) ^
              (Rsum + (∑ i : Fin (n - 1), j i) * s - ∑ i : Fin (n - 1), j i) *
            qBosonU R s h (q : R) ^ (S - ∑ i : Fin (n - 1), j i))) =
      ∑ m ∈ Finset.range (S + 1),
        (h ^ (S - m) * ∑ j ∈ Pset.filter (fun j ↦ S - ∑ i : Fin (n - 1), j i = m), G j) •
          (qBosonV R s h (q : R) ^ (Rsum + (S - m) * s - (S - m)) *
            qBosonU R s h (q : R) ^ m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ S - ∑ i : Fin (n - 1), j i)
      (fun j _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le S _)))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_filter.mp hj with ⟨hjP, rfl⟩
    rw [show S - (S - ∑ i : Fin (n - 1), j i) = ∑ i : Fin (n - 1), j i by
      have := hJ_le j hjP; omega]
  rw [hfiber] at h2
  have hdiff : ∑ m ∈ Finset.range (S + 1),
      (wordGenQStirling r_vec s_vec n s h (q : R) m -
        h ^ (S - m) * ∑ j ∈ Pset.filter (fun j ↦ S - ∑ i : Fin (n - 1), j i = m), G j) •
        (qBosonV R s h (q : R) ^ (Rsum + (S - m) * s - (S - m)) *
          qBosonU R s h (q : R) ^ m) = 0 := by
    simp_rw [sub_smul]; rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h2
  rw [sub_eq_zero.mp ((normalForm_eq_zero_iff (R := R) (s := s) (h := h) (q := (q : R))
    (N := S)).mp hdiff k hk)]
  congr 1
  have hsub_eq : Pset.filter (fun j ↦ S - ∑ i : Fin (n - 1), j i = k) =
      (Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1))) (S - k)).filter (· ∈ Pset) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ]
    constructor
    · rintro ⟨hjP, hSk⟩
      have hle : ∑ i : Fin (n - 1), j i ≤ S := hJ_le j hjP
      exact ⟨⟨show ∑ i : Fin (n - 1), j i = S - k by omega, fun _ _ ↦ trivial⟩, hjP⟩
    · rintro ⟨⟨hsum, _⟩, hjP⟩
      have hsum' : ∑ i : Fin (n - 1), j i = S - k := hsum; exact ⟨hjP, by omega⟩
  rw [hsub_eq]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjA hnot ↦ ?_
  have hnotP : j ∉ Pset := fun hP ↦ hnot (Finset.mem_filter.mpr ⟨hjA, hP⟩)
  simp only [Pset, Fintype.mem_piFinset, Finset.mem_Iic, not_forall, not_le] at hnotP
  obtain ⟨i₀, hi₀⟩ := hnotP
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
    rw [wordGamma_apply, QAnalogue.qBinom_eq_zero_of_lt _ hi₀, mul_zero, zero_mul])

/-- Classical Weyl-algebra specialization (`s = 0`, `h = 1`, `q = 1`) expressing
`wordGenQStirling r_vec s_vec n 0 1 1 k` in terms of binomial coefficients and falling factorial
products. -/
theorem wordGenQStirling_zero_one_one_eq_falling {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    (hk : k ≤ ∑ i ∈ Finset.range n, s_vec i) :
    wordGenQStirling r_vec s_vec n 0 (1 : R) (1 : R) k =
      ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1)))
          ((∑ i ∈ Finset.range n, s_vec i) - k),
        ∏ i : Fin (n - 1),
          (Nat.choose (s_vec (i.val + 1)) (j i) : R) *
            ∏ m ∈ Finset.range (j i),
              (((∑ t ∈ Finset.range (i.val + 1), (r_vec t : ℤ)) -
                (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) - m : ℤ) : R) := by
  have hmain := wordGenQStirling_eq_sum_wordGamma r_vec s_vec hn 0 (1 : R) (1 : Rˣ) hk
  simp only [Units.val_one, one_pow, one_mul] at hmain
  rw [hmain]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [wordGamma_apply]
  simp only [one_zpow, Units.val_one, one_mul, QAnalogue.qBinom_one_left, Nat.cast_zero, zero_sub,
    mul_neg, mul_one, ← sub_eq_add_neg, QAnalogue.signedQInt_one_left]

end ExplicitWordComposition

section BinaryCompositionCorollary

private lemma sum_filter_lt_le_val {m : ℕ} {j : Fin m → ℕ} (hj : ∀ u, j u ≤ 1) (i : Fin m) :
    ∑ u ∈ Finset.univ.filter (· < i), j u ≤ i.val := by
  let S := Finset.univ.filter (· < i)
  let f : S → Fin i.val := fun u ↦ ⟨u.1.val, (Finset.mem_filter.mp u.2).2⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val h))
  calc ∑ u ∈ S, j u ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum fun u _ ↦ hj u
    _ = Fintype.card S := by simp
    _ ≤ Fintype.card (Fin i.val) := Fintype.card_le_of_injective f hf
    _ = i.val := Fintype.card_fin i.val

/-- Signed-exponent binary-composition product formula for `genQStirlingSecond` over a commutative
ring with `q : Rˣ`, `1 ≤ n`, and `k ≤ n`. -/
theorem genQStirlingSecond_eq_sum_qBinom_prod_units {R : Type*} [CommRing R]
    (s : ℕ) (h : R) (q : Rˣ) {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    genQStirlingSecond s h (q : R) n k =
      h ^ (n - k) *
        ∑ j ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1))) (n - k)).filter
            (fun j ↦ ∀ i, j i ≤ 1),
          ∏ i : Fin (n - 1),
            ((q ^ ((((i.val + 1 : ℕ) : ℤ) +
                (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1)) *
              (1 - (j i : ℤ))) : Rˣ) : R) *
              QAnalogue.qBinom (q : R)
                ((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * s -
                  ∑ u ∈ Finset.univ.filter (· < i), j u)
                (j i) := by
  have hsum1 : (∑ _i ∈ Finset.range n, (1 : ℕ)) = n := by simp
  rw [← wordGenQStirling_ones_eq_genQStirlingSecond,
    wordGenQStirling_eq_sum_wordGamma (fun _ ↦ 1) (fun _ ↦ 1) hn s h q (by simpa [hsum1] using hk)]
  simp only [hsum1, Nat.cast_one]; congr 1
  have hrestrict :
      (∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1))) (n - k),
        ∏ i : Fin (n - 1),
          wordGamma q s (j i)
            ((∑ _t ∈ Finset.range (i.val + 1), (1 : ℤ)) +
              (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1)) 1) =
      ∑ j ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1))) (n - k)).filter
          (fun j ↦ ∀ i, j i ≤ 1),
        ∏ i : Fin (n - 1),
          wordGamma q s (j i)
            ((∑ _t ∈ Finset.range (i.val + 1), (1 : ℤ)) +
              (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1)) 1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjA hnot ↦ ?_
    have hnot1 : ¬ ∀ i, j i ≤ 1 := fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨hjA, h1⟩)
    push Not at hnot1; obtain ⟨i₀, hi₀⟩ := hnot1
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by
      rw [wordGamma_apply, QAnalogue.qBinom_eq_zero_of_lt _ hi₀, mul_zero, zero_mul])
  rw [hrestrict]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hj1 : ∀ u, j u ≤ 1 := (Finset.mem_filter.mp hj).2
  rw [show (∑ _t ∈ Finset.range (i.val + 1), (1 : ℤ)) = ((i.val + 1 : ℕ) : ℤ) by simp,
    wordGamma_apply]
  set Ju := ∑ u ∈ Finset.univ.filter (· < i), j u
  have hJu_le : Ju ≤ (i.val + 1) + Ju * s :=
    le_trans (le_trans (sum_filter_lt_le_val hj1 i) (Nat.le_succ _)) (Nat.le_add_right _ _)
  have hMi_int : (((i.val + 1 : ℕ) : ℤ) +
      (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1)) =
      (((i.val + 1) + Ju * s - Ju : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hJu_le]; push_cast [Ju]; ring
  have hji := hj1 i
  interval_cases (j i)
  · simp
  · rw [hMi_int]
    simp [QAnalogue.qBinom_self, QAnalogue.qBinom_one_right, QAnalogue.signedQInt_natCast]

/-- Binary-composition $q$-binomial product formula for `genQStirlingSecond` over any commutative
ring `R` (for arbitrary `h, q : R`, `s : ℕ`, `1 ≤ n`, and `k ≤ n`). -/
theorem genQStirlingSecond_eq_sum_qBinom_prod {R : Type*} [CommRing R]
    (s : ℕ) (h q : R) {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    genQStirlingSecond s h q n k =
      h ^ (n - k) *
        ∑ j ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1))) (n - k)).filter
            (fun j ↦ ∀ i, j i ≤ 1),
          ∏ i : Fin (n - 1),
            q ^ (((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * s -
                  ∑ u ∈ Finset.univ.filter (· < i), j u) * (1 - j i)) *
              QAnalogue.qBinom q
                ((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * s -
                  ∑ u ∈ Finset.univ.filter (· < i), j u)
                (j i) := by
  let ev : R[X] →+* R := Polynomial.evalRingHom q
  suffices hpoly :
      genQStirlingSecond s (Polynomial.C h) (Polynomial.X : R[X]) n k =
        (Polynomial.C h : R[X]) ^ (n - k) *
          ∑ j ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin (n - 1))) (n - k)).filter
              (fun j ↦ ∀ i, j i ≤ 1),
            ∏ i : Fin (n - 1),
              (Polynomial.X : R[X]) ^
                  (((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * s -
                    ∑ u ∈ Finset.univ.filter (· < i), j u) * (1 - j i)) *
                QAnalogue.qBinom (Polynomial.X : R[X])
                  ((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * s -
                    ∑ u ∈ Finset.univ.filter (· < i), j u)
                  (j i) by
    have hev := congrArg ev hpoly
    simp only [map_genQStirlingSecond, map_mul, map_pow, map_sum, map_prod, QAnalogue.map_qBinom]
      at hev
    simpa [ev] using hev
  apply Polynomial.toLaurent_injective
  let qt := laurentTUnit R
  have hunit := genQStirlingSecond_eq_sum_qBinom_prod_units s
    (Polynomial.toLaurent (Polynomial.C h)) qt hn hk
  simp only [map_genQStirlingSecond, map_mul, map_pow, map_sum, map_prod, QAnalogue.map_qBinom,
    Polynomial.toLaurent_X]
  rw [show (LaurentPolynomial.T 1 : LaurentPolynomial R) = (qt : LaurentPolynomial R) by rfl, hunit]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hj1 : ∀ u, j u ≤ 1 := (Finset.mem_filter.mp hj).2
  set Ju := ∑ u ∈ Finset.univ.filter (· < i), j u
  have hJu_le : Ju ≤ (i.val + 1) + Ju * s :=
    le_trans (le_trans (sum_filter_lt_le_val hj1 i) (Nat.le_succ _)) (Nat.le_add_right _ _)
  congr 1
  rw [show (((i.val + 1 : ℕ) : ℤ) +
        (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((s : ℤ) - 1)) =
      (((i.val + 1) + Ju * s - Ju : ℕ) : ℤ) by rw [Int.ofNat_sub hJu_le]; push_cast [Ju]; ring,
    show (1 - (j i : ℤ)) = ((1 - j i : ℕ) : ℤ) by have := hj1 i; omega,
    ← Nat.cast_mul, units_zpow_natCast]

/-- Counterexample showing that omitting the binary bound `∀ i, j i ≤ 1` in the weak-composition
sum for `genQStirlingSecond` fails at `(n, k, s, h, q) = (3, 1, 2, 1, 1)`: the true value is `3`,
whereas the unrestricted sum over `Finset.piAntidiag Finset.univ 2` evaluates to `4`. -/
theorem genQStirlingSecond_exp3_unrestricted_counterexample :
    genQStirlingSecond 2 (1 : ℤ) (1 : ℤ) 3 1 = 3 ∧
      ((1 : ℤ) ^ (3 - 1 : ℕ) *
        ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) (3 - 1 : ℕ),
          ∏ i : Fin 2,
            (((1 : ℤˣ) ^ ((((i.val + 1 : ℕ) : ℤ) +
                (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((2 : ℤ) - 1)) *
              (1 - (j i : ℤ))) : ℤˣ) : ℤ) *
              QAnalogue.qBinom (1 : ℤ)
                ((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * 2 -
                  ∑ u ∈ Finset.univ.filter (· < i), j u)
                (j i)) = 4 ∧
      genQStirlingSecond 2 (1 : ℤ) (1 : ℤ) 3 1 ≠
        (1 : ℤ) ^ (3 - 1 : ℕ) *
          ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) (3 - 1 : ℕ),
            ∏ i : Fin 2,
              (((1 : ℤˣ) ^ ((((i.val + 1 : ℕ) : ℤ) +
                  (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((2 : ℤ) - 1)) *
                (1 - (j i : ℤ))) : ℤˣ) : ℤ) *
                QAnalogue.qBinom (1 : ℤ)
                  ((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * 2 -
                    ∑ u ∈ Finset.univ.filter (· < i), j u)
                  (j i) := by
  have hS : genQStirlingSecond 2 (1 : ℤ) (1 : ℤ) 3 1 = 3 := by
    simp [genQStirlingSecond_succ_succ, genQStirlingSecond_succ_zero, genQStirlingSecond_self]
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 = {![2, 0], ![1, 1], ![0, 2]} := by
    ext j; simp only [Finset.mem_piAntidiag, Finset.mem_univ, Fin.sum_univ_two,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hsum; have h0 : j 0 ≤ 2 := by omega
      interval_cases hj0 : j 0
      · right; right; ext i; fin_cases i <;> dsimp <;> omega
      · right; left; ext i; fin_cases i <;> dsimp <;> omega
      · left; ext i; fin_cases i <;> dsimp <;> omega
    · rintro (rfl | rfl | rfl) <;> simp
  have hsum : ((1 : ℤ) ^ (3 - 1 : ℕ) *
      ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) (3 - 1 : ℕ),
        ∏ i : Fin 2,
          (((1 : ℤˣ) ^ ((((i.val + 1 : ℕ) : ℤ) +
              (∑ u ∈ Finset.univ.filter (· < i), (j u : ℤ)) * ((2 : ℤ) - 1)) *
            (1 - (j i : ℤ))) : ℤˣ) : ℤ) *
            QAnalogue.qBinom (1 : ℤ)
              ((i.val + 1) + (∑ u ∈ Finset.univ.filter (· < i), j u) * 2 -
                ∑ u ∈ Finset.univ.filter (· < i), j u)
              (j i)) = 4 := by
    change (1 : ℤ) ^ 2 * ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2, _ = 4
    rw [hpi, Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]),
      Finset.sum_insert (by simp [funext_iff, Fin.forall_fin_two]), Finset.sum_singleton]
    simp [Fin.prod_univ_two, Finset.sum_filter, Fin.sum_univ_two, QAnalogue.qBinom_one_left]
  exact ⟨hS, hsum, by rw [hS, hsum]; norm_num⟩

end BinaryCompositionCorollary

end Papers.arxiv_1407_3343

end
