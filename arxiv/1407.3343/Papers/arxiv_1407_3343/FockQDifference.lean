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

public import Papers.arxiv_1407_3343.WordNormalOrdering
public import Papers.arxiv_1407_3343.PreWeightRook

import Mathlib.Tactic

/-!
# Fock Representation, $Q$-Difference Operators, and Explicit Generalized $q$-Stirling Formulas

This module formalizes the Laurent-polynomial Fock representation of the $q$-boson algebra,
$Q$-difference operators $\Delta_Q^k$ and inversion of signed $Q$-falling factorial expansions,
explicit alternating-sum formulas for the word normal-ordering coefficients
$S^{\mathbf{r}, \mathbf{s}}_{s,h,q}[k]$, and the resulting explicit formulas for
$S_{s,h,q}[n, k]$ ($s \neq 1 \land s \neq 0$) and $S_{0,h,q}[n, k]$ from Section 3 of Corcino,
Celeste, and Gonzales (`arXiv:1407.3343v7`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1407_3343.qFactorialOneSub`, `Papers.arxiv_1407_3343.wordOmega`,
  `Papers.arxiv_1407_3343.qFallingRealOneSub`, `Papers.arxiv_1407_3343.wordOmegaReal`,
  `Papers.arxiv_1407_3343.wordOmegaReal_eq_wordOmega`:
  generalized $q$-factorial $[k]_{q, 1 - s}!$, ring-level and real-parameter word weights
  $\Omega^{\mathbf{r}, \mathbf{s}}_{s, q}[x]$, and their agreement for $0 < q$ and $s \neq 1$.
- `Papers.arxiv_1407_3343.qDiffOp`, `Papers.arxiv_1407_3343.qDiffOp_eq_sum_qBinom`,
  `Papers.arxiv_1407_3343.qFactorial_mul_coeff_of_falling_sum`:
  $k$-th $Q$-difference operator $\Delta_Q^k$, Gaussian $q$-binomial expansion, and reusable
  inversion of signed $Q$-falling factorial expansions.
- `Papers.arxiv_1407_3343.fockV`, `Papers.arxiv_1407_3343.fockU`,
  `Papers.arxiv_1407_3343.wordOmega_eq_sum_wordGenQStirling`,
  `Papers.arxiv_1407_3343.qFactorialOneSub_mul_wordGenQStirling_eq_sum`,
  `Papers.arxiv_1407_3343.wordGenQStirling_eq_sum_wordOmega`,
  `Papers.arxiv_1407_3343.signedQInt_real_ne_zero`,
  `Papers.arxiv_1407_3343.qFactorialOneSub_real_ne_zero`,
  `Papers.arxiv_1407_3343.wordGenQStirling_eq_sum_wordOmegaReal`:
  Fock representation on Laurent polynomials, polynomial identity in $[x]_{q^{1-s}}$, and explicit
  alternating-sum formulas for $S^{\mathbf{r}, \mathbf{s}}_{s,h,q}[k]$.
- `Papers.arxiv_1407_3343.qIntReal_mul_base`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_secexp_real`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_secexp_disjunction_counterexample`,
  `Papers.arxiv_1407_3343.qFactorial_mul_genQStirlingSecond_zero`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_zero_eq_sum`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_zero_real_eq_sum`:
  multiplicative base-change for $[x]_q$, repaired explicit formula for $S_{s,h,q}[n, k]$ when
  $s \neq 1 \land s \neq 0$, counterexample to the literal disjunction $s \neq 1 \lor s \neq 0$,
  and the $s = 0$ explicit formula.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v7`), Section 3 (lines 371--399):
  - Theorem 12 and Eqs. (29)--(30) (lines 371--388).
  - Corollary 13 (lines 390--398).

## Formalization Notes

- In Corollary 13 (`main.tex:390-394`, `arXiv:1407.3343v7`), the hypothesis is printed
  as `"For s \neq 1 or s \neq 0"` (a tautology satisfied by every $s$) rather than the conjunction
  $s \neq 1 \land s \neq 0$; at $s = 1$ the denominator factor $[1 - s]_q^k$ vanishes for
  $k \ge 1$, and at $s = 0$ both $j / s$ and $[s]_q^n$ degenerate (treated separately in lines
  395--398). Repaired with $s \neq 1$ and $s \neq 0$ in `genQStirlingSecond_secexp_real` and
  refuted at $s = 1$ in `genQStirlingSecond_secexp_disjunction_counterexample`.
-/

public section

namespace Papers.arxiv_1407_3343

open scoped Polynomial

section FockQDifference

private lemma units_zpow_natCast {R : Type*} [CommRing R] (q : Rˣ) (m : ℕ) :
    ((q ^ (m : ℤ) : Rˣ) : R) = (q : R) ^ m := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

private lemma units_zpow_pow {R : Type*} [CommRing R] (q : Rˣ) (a : ℤ) (m : ℕ) :
    (((q ^ a : Rˣ) : R)) ^ m = ((q ^ (a * m) : Rˣ) : R) := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

/-- Generalized $q$-factorial $[k]_{q, 1 - s}! = \prod_{m = 0}^{k - 1} [(m + 1)(1 - s)]_q$. -/
def qFactorialOneSub {R : Type*} [CommRing R] (q : Rˣ) (s k : ℕ) : R :=
  ∏ m ∈ Finset.range k, QAnalogue.signedQInt q (((m + 1 : ℕ) : ℤ) * (1 - (s : ℤ)))

/-- Unapplied unfolding of `qFactorialOneSub`. -/
lemma qFactorialOneSub_def {R : Type*} [CommRing R] (q : Rˣ) (s : ℕ) :
    qFactorialOneSub q s = fun k ↦
      ∏ m ∈ Finset.range k, QAnalogue.signedQInt q (((m + 1 : ℕ) : ℤ) * (1 - (s : ℤ))) := by rfl

/-- Base case `qFactorialOneSub q s 0 = 1`. -/
@[simp, grind =] lemma qFactorialOneSub_zero {R : Type*} [CommRing R] (q : Rˣ) (s : ℕ) :
    qFactorialOneSub q s 0 = 1 := by rw [qFactorialOneSub_def]; simp

/-- Inductive step `qFactorialOneSub q s (k + 1)`. -/
@[simp, grind =] lemma qFactorialOneSub_succ {R : Type*} [CommRing R] (q : Rˣ) (s k : ℕ) :
    qFactorialOneSub q s (k + 1) =
      qFactorialOneSub q s k * QAnalogue.signedQInt q (((k + 1 : ℕ) : ℤ) * (1 - (s : ℤ))) := by
  simp only [qFactorialOneSub, Finset.prod_range_succ]

/-- Factorization `[k]_{q, 1 - s}! = [1 - s]_q ^ k * [k]_{q^{1 - s}}!`. -/
theorem qFactorialOneSub_eq_pow_mul_qFactorial {R : Type*} [CommRing R]
    (q : Rˣ) (s k : ℕ) :
    qFactorialOneSub q s k =
      QAnalogue.signedQInt q (1 - (s : ℤ)) ^ k *
        QAnalogue.qFactorial ((q ^ (1 - (s : ℤ)) : Rˣ) : R) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qFactorialOneSub_succ, ih, QAnalogue.qFactorial_succ, pow_succ,
      mul_comm (((k + 1 : ℕ) : ℤ)) (1 - (s : ℤ)), QAnalogue.signedQInt_mul,
      QAnalogue.signedQInt_natCast]
    ring

/-- Polynomial weight $\Omega^{\mathbf{r}, \mathbf{s}}_{s, q}[x]$ over a commutative ring with
`q : Rˣ`, clearing the factor `1 / (1 - s)` inside `signedQInt`. -/
def wordOmega {R : Type*} [CommRing R] (r_vec s_vec : ℕ → ℕ) (n : ℕ)
    (q : Rˣ) (s : ℕ) (x : ℤ) : R :=
  ∏ t ∈ Finset.range n,
    ∏ m ∈ Finset.range (s_vec t),
      QAnalogue.signedQInt q
        ((x - (∑ i ∈ Finset.range t, (s_vec i : ℤ)) - m) * (1 - (s : ℤ)) +
          ∑ i ∈ Finset.range t, (r_vec i : ℤ))

/-- Unapplied unfolding of `wordOmega`. -/
lemma wordOmega_def {R : Type*} [CommRing R] (r_vec s_vec : ℕ → ℕ) (n : ℕ)
    (q : Rˣ) (s : ℕ) :
    wordOmega r_vec s_vec n q s = fun x ↦
      ∏ t ∈ Finset.range n,
        ∏ m ∈ Finset.range (s_vec t),
          QAnalogue.signedQInt q
            ((x - (∑ i ∈ Finset.range t, (s_vec i : ℤ)) - m) * (1 - (s : ℤ)) +
              ∑ i ∈ Finset.range t, (r_vec i : ℤ)) := by rfl

/-- Pointwise evaluation of `wordOmega`. -/
@[simp, grind =] lemma wordOmega_apply {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n : ℕ) (q : Rˣ) (s : ℕ) (x : ℤ) :
    wordOmega r_vec s_vec n q s x =
      ∏ t ∈ Finset.range n,
        ∏ m ∈ Finset.range (s_vec t),
          QAnalogue.signedQInt q
            ((x - (∑ i ∈ Finset.range t, (s_vec i : ℤ)) - m) * (1 - (s : ℤ)) +
              ∑ i ∈ Finset.range t, (r_vec i : ℤ)) := by rfl

/-- Real-parameter falling $q$-factorial $[r]^{(\underline{j})}_{q, 1 - s}$. -/
noncomputable def qFallingRealOneSub (q s r : ℝ) (j : ℕ) : ℝ :=
  ∏ m ∈ Finset.range j, qIntReal q ((r - (m : ℝ)) * (1 - s))

/-- Unapplied unfolding of `qFallingRealOneSub`. -/
lemma qFallingRealOneSub_def (q s r : ℝ) :
    qFallingRealOneSub q s r = fun j ↦
      ∏ m ∈ Finset.range j, qIntReal q ((r - (m : ℝ)) * (1 - s)) := by rfl

/-- Pointwise evaluation of `qFallingRealOneSub`. -/
@[simp, grind =] lemma qFallingRealOneSub_apply (q s r : ℝ) (j : ℕ) :
    qFallingRealOneSub q s r j =
      ∏ m ∈ Finset.range j, qIntReal q ((r - (m : ℝ)) * (1 - s)) := by rfl

/-- Real-parameter word weight $\Omega^{\mathbf{r}, \mathbf{s}}_{s, q}[x]$ with explicit
`1 / (1 - s)` shift inside `qFallingRealOneSub`. -/
noncomputable def wordOmegaReal (r_vec s_vec : ℕ → ℕ) (n : ℕ) (q s x : ℝ) : ℝ :=
  ∏ t ∈ Finset.range n,
    qFallingRealOneSub q s
      (x - (∑ i ∈ Finset.range t, (s_vec i : ℝ)) +
        (∑ i ∈ Finset.range t, (r_vec i : ℝ)) / (1 - s))
      (s_vec t)

/-- Unapplied unfolding of `wordOmegaReal`. -/
lemma wordOmegaReal_def (r_vec s_vec : ℕ → ℕ) (n : ℕ) (q s : ℝ) :
    wordOmegaReal r_vec s_vec n q s = fun x ↦
      ∏ t ∈ Finset.range n,
        qFallingRealOneSub q s
          (x - (∑ i ∈ Finset.range t, (s_vec i : ℝ)) +
            (∑ i ∈ Finset.range t, (r_vec i : ℝ)) / (1 - s))
          (s_vec t) := by rfl

/-- Pointwise evaluation of `wordOmegaReal`. -/
@[simp, grind =] lemma wordOmegaReal_apply (r_vec s_vec : ℕ → ℕ) (n : ℕ) (q s x : ℝ) :
    wordOmegaReal r_vec s_vec n q s x =
      ∏ t ∈ Finset.range n,
        qFallingRealOneSub q s
          (x - (∑ i ∈ Finset.range t, (s_vec i : ℝ)) +
            (∑ i ∈ Finset.range t, (r_vec i : ℝ)) / (1 - s))
          (s_vec t) := by rfl

/-- Agreement between `wordOmegaReal` and `wordOmega` when `0 < q` and `s ≠ 1`. -/
theorem wordOmegaReal_eq_wordOmega (r_vec s_vec : ℕ → ℕ) (n s : ℕ)
    {q : ℝ} (hq : 0 < q) (hs1 : s ≠ 1) (x : ℤ) :
    wordOmegaReal r_vec s_vec n q (s : ℝ) (x : ℝ) =
      wordOmega r_vec s_vec n (Units.mk0 q hq.ne') s x := by
  have h1s : (1 : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1.symm)
  rw [wordOmegaReal_apply, wordOmega_apply]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [qFallingRealOneSub_apply]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [← qIntReal_zpow hq]
  congr 1
  push_cast
  field_simp [h1s]
  ring

/-- The $k$-th $Q$-difference operator $\Delta_Q^k = (E - 1)(E - Q) \cdots (E - Q^{k - 1})$
acting on sequences `P : ℕ → R`. -/
def qDiffOp {R : Type*} [CommRing R] (Q : R) : ℕ → (ℕ → R) → ℕ → R
  | 0, P, x => P x
  | k + 1, P, x => qDiffOp Q k (fun y ↦ P (y + 1) - Q ^ k * P y) x

/-- Base case `qDiffOp Q 0 P x = P x`. -/
@[simp, grind =] lemma qDiffOp_zero {R : Type*} [CommRing R] (Q : R) (P : ℕ → R) (x : ℕ) :
    qDiffOp Q 0 P x = P x := by rfl

/-- Inductive step `qDiffOp Q (k + 1) P x`. -/
@[simp, grind =] lemma qDiffOp_succ {R : Type*} [CommRing R] (Q : R) (k : ℕ) (P : ℕ → R)
    (x : ℕ) :
    qDiffOp Q (k + 1) P x = qDiffOp Q k (fun y ↦ P (y + 1) - Q ^ k * P y) x := by rfl

private lemma qDiffOp_add {R : Type*} [CommRing R] (Q : R) (k : ℕ) (P₁ P₂ : ℕ → R) (x : ℕ) :
    qDiffOp Q k (fun y ↦ P₁ y + P₂ y) x = qDiffOp Q k P₁ x + qDiffOp Q k P₂ x := by
  induction k generalizing P₁ P₂ x with
  | zero => rfl
  | succ k ih =>
    simp only [qDiffOp_succ]
    have hfun : (fun y ↦ P₁ (y + 1) + P₂ (y + 1) - Q ^ k * (P₁ y + P₂ y)) =
        fun y ↦ (P₁ (y + 1) - Q ^ k * P₁ y) + (P₂ (y + 1) - Q ^ k * P₂ y) := by
      funext y; ring
    rw [hfun, ih]

private lemma qDiffOp_smul {R : Type*} [CommRing R] (Q c : R) (k : ℕ) (P : ℕ → R) (x : ℕ) :
    qDiffOp Q k (fun y ↦ c * P y) x = c * qDiffOp Q k P x := by
  induction k generalizing P x with
  | zero => rfl
  | succ k ih =>
    simp only [qDiffOp_succ]
    have hfun : (fun y ↦ c * P (y + 1) - Q ^ k * (c * P y)) =
        fun y ↦ c * (P (y + 1) - Q ^ k * P y) := by
      funext y; ring
    rw [hfun, ih]

private lemma qDiffOp_sum {R ι : Type*} [CommRing R] (Q : R) (k : ℕ) (s : Finset ι)
    (f : ι → ℕ → R) (x : ℕ) :
    qDiffOp Q k (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, qDiffOp Q k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ m (z : ℕ), qDiffOp Q m (fun _ ↦ (0 : R)) z = 0 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro z; simp [qDiffOp_succ, ih]
    simpa using h0 k x
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [qDiffOp_add, ih]

private lemma qDiffOp_succ_right {R : Type*} [CommRing R] (Q : R) (k : ℕ) (P : ℕ → R) (x : ℕ) :
    qDiffOp Q (k + 1) P x = qDiffOp Q k P (x + 1) - Q ^ k * qDiffOp Q k P x := by
  induction k generalizing P x with
  | zero => simp
  | succ k ih =>
    rw [qDiffOp_succ, ih (fun y ↦ P (y + 1) - Q ^ (k + 1) * P y) x]
    have h1 : qDiffOp Q k (fun y ↦ P (y + 1) - Q ^ (k + 1) * P y) (x + 1) =
        qDiffOp Q k (fun y ↦ P (y + 1)) (x + 1) - Q ^ (k + 1) * qDiffOp Q k P (x + 1) := by
      have hf : (fun y ↦ P (y + 1) - Q ^ (k + 1) * P y) =
          fun y ↦ P (y + 1) + (-(Q ^ (k + 1))) * P y := by funext y; ring
      rw [hf, qDiffOp_add, qDiffOp_smul]; ring
    have h2 : qDiffOp Q k (fun y ↦ P (y + 1) - Q ^ (k + 1) * P y) x =
        qDiffOp Q k (fun y ↦ P (y + 1)) x - Q ^ (k + 1) * qDiffOp Q k P x := by
      have hf : (fun y ↦ P (y + 1) - Q ^ (k + 1) * P y) =
          fun y ↦ P (y + 1) + (-(Q ^ (k + 1))) * P y := by funext y; ring
      rw [hf, qDiffOp_add, qDiffOp_smul]; ring
    have hshift : ∀ (m : ℕ) (f : ℕ → R) (z : ℕ),
        qDiffOp Q m (fun y ↦ f (y + 1)) z = qDiffOp Q m f (z + 1) := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro f z
        simp only [qDiffOp_succ]
        exact ihm (fun y ↦ f (y + 1) - Q ^ m * f y) z
    rw [h1, h2, hshift, hshift, ih P (x + 1), ih P x]
    ring

/-- Explicit Gaussian $q$-binomial expansion of the $k$-th $Q$-difference operator:
$\Delta_Q^k P(x) = \sum_{j = 0}^k (-1)^j Q^{\binom{j}{2}} \begin{bmatrix} k \\ j \end{bmatrix}_Q
P(x + k - j)$. -/
theorem qDiffOp_eq_sum_qBinom {R : Type*} [CommRing R] (Q : R) (k : ℕ) (P : ℕ → R) (x : ℕ) :
    qDiffOp Q k P x =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ j * Q ^ (j.choose 2) * QAnalogue.qBinom Q k j * P (x + k - j) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [qDiffOp_succ_right, ih (x + 1), ih x, Finset.mul_sum]
    have hA : (∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ j * Q ^ (j.choose 2) * QAnalogue.qBinom Q k j * P (x + 1 + k - j)) =
        ∑ j ∈ Finset.range (k + 2),
          (-1 : R) ^ j * Q ^ (j.choose 2) * QAnalogue.qBinom Q k j * P (x + (k + 1) - j) := by
      rw [Finset.sum_range_succ _ (k + 1), QAnalogue.qBinom_eq_zero_of_lt Q (Nat.lt_succ_self k)]
      simp only [mul_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; congr 1; omega
    have hB : (∑ j ∈ Finset.range (k + 1),
          Q ^ k * ((-1 : R) ^ j * Q ^ (j.choose 2) * QAnalogue.qBinom Q k j * P (x + k - j))) =
        ∑ j ∈ Finset.range (k + 2),
          if j = 0 then (0 : R) else
            Q ^ k * ((-1 : R) ^ (j - 1) * Q ^ ((j - 1).choose 2) *
              QAnalogue.qBinom Q k (j - 1) * P (x + (k + 1) - j)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show x + (k + 1) - (j + 1) = x + k - j by omega]
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hchoose : (j' + 1).choose 2 = j'.choose 2 + j' := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hpow : Q ^ k * Q ^ (j'.choose 2) = Q ^ ((j' + 1).choose 2) * Q ^ (k - j') := by
        rw [hchoose, ← pow_add, ← pow_add]
        congr 1; omega
      rw [QAnalogue.qBinom_succ_succ' Q k j']
      calc (-1 : R) ^ (j' + 1) * Q ^ ((j' + 1).choose 2) * QAnalogue.qBinom Q k (j' + 1) *
              P (x + (k + 1) - (j' + 1)) -
            Q ^ k * ((-1 : R) ^ j' * Q ^ (j'.choose 2) * QAnalogue.qBinom Q k j' *
              P (x + (k + 1) - (j' + 1)))
          = (-1 : R) ^ (j' + 1) * Q ^ ((j' + 1).choose 2) * QAnalogue.qBinom Q k (j' + 1) *
              P (x + (k + 1) - (j' + 1)) +
            (-1 : R) ^ (j' + 1) * (Q ^ k * Q ^ (j'.choose 2)) * QAnalogue.qBinom Q k j' *
              P (x + (k + 1) - (j' + 1)) := by rw [pow_succ]; ring
        _ = (-1 : R) ^ (j' + 1) * Q ^ ((j' + 1).choose 2) *
              (QAnalogue.qBinom Q k (j' + 1) + Q ^ (k - j') * QAnalogue.qBinom Q k j') *
              P (x + (k + 1) - (j' + 1)) := by rw [hpow]; ring

private lemma qDiffOp_falling_prod_gt {R : Type*} [CommRing R] (Q : Rˣ) :
    ∀ (m : ℕ) (x : ℕ),
      qDiffOp (Q : R) (m + 1)
        (fun y : ℕ ↦ ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((y : ℤ) - i)) x = 0
  | 0, x => by simp
  | m + 1, x => by
    rw [qDiffOp_succ]
    have hstep : (fun y : ℕ ↦
        (∏ i ∈ Finset.range (m + 1), QAnalogue.signedQInt Q (((y + 1 : ℕ) : ℤ) - i)) -
          (Q : R) ^ (m + 1) *
            ∏ i ∈ Finset.range (m + 1), QAnalogue.signedQInt Q ((y : ℤ) - i)) =
        fun y : ℕ ↦ QAnalogue.qInt (Q : R) (m + 1) *
          ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((y : ℤ) - i) := by
      funext y
      rw [Finset.prod_range_succ', Finset.prod_range_succ]
      have hshift : (∏ i ∈ Finset.range m,
            QAnalogue.signedQInt Q (((y + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ))) =
          ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((y : ℤ) - i) :=
        Finset.prod_congr rfl fun i _ ↦ by congr 1; push_cast; ring
      rw [hshift]
      have hadd := QAnalogue.signedQInt_add Q ((m + 1 : ℕ) : ℤ) ((y : ℤ) - m)
      have hsum : ((m + 1 : ℕ) : ℤ) + ((y : ℤ) - m) = ((y + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hsum, QAnalogue.signedQInt_natCast, QAnalogue.signedQInt_natCast,
        units_zpow_natCast] at hadd
      simp only [Nat.cast_zero, sub_zero, QAnalogue.signedQInt_natCast]
      rw [hadd]
      ring
    rw [hstep, qDiffOp_smul, qDiffOp_falling_prod_gt Q m x, mul_zero]

private lemma qDiffOp_falling_prod_zero {R : Type*} [CommRing R] (Q : Rˣ) (k m : ℕ) :
    qDiffOp (Q : R) k
      (fun y : ℕ ↦ ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((y : ℤ) - i)) 0 =
      if k = m then QAnalogue.qFactorial (Q : R) k else 0 := by
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, qDiffOp_eq_sum_qBinom]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hprod : (∏ i ∈ Finset.range m,
        QAnalogue.signedQInt Q (((0 + k - j : ℕ) : ℤ) - i)) = 0 :=
      Finset.prod_eq_zero (i := k - j) (Finset.mem_range.mpr (by omega)) (by simp)
    rw [hprod, mul_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, qDiffOp_eq_sum_qBinom,
      Finset.sum_eq_single 0 (fun j hj hj0 ↦ ?_)
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0)]
    · rw [show (0 : ℕ).choose 2 = 0 from rfl]
      simp only [pow_zero, QAnalogue.qBinom_zero_right, mul_one, zero_add,
        Nat.sub_zero, one_mul, QAnalogue.qFactorial_def]
      rw [← Finset.prod_range_reflect (fun i ↦ QAnalogue.qInt (Q : R) (i + 1)) k]
      exact Finset.prod_congr rfl fun i hi ↦ by
        have hi_lt : i < k := Finset.mem_range.mp hi
        rw [show (k : ℤ) - (i : ℤ) = (((k - 1 - i) + 1 : ℕ) : ℤ) by omega,
          QAnalogue.signedQInt_natCast]
    · have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hprod : (∏ i ∈ Finset.range k,
          QAnalogue.signedQInt Q (((0 + k - j : ℕ) : ℤ) - i)) = 0 :=
        Finset.prod_eq_zero (i := k - j) (Finset.mem_range.mpr (by omega)) (by simp)
      rw [hprod, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
    clear hgt
    suffices hforall : ∀ x : ℕ, qDiffOp (Q : R) (m + 1 + d)
        (fun y : ℕ ↦ ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((y : ℤ) - i)) x = 0 from
      hforall 0
    induction d with
    | zero => exact qDiffOp_falling_prod_gt Q m
    | succ d ih =>
      intro x
      rw [← Nat.add_assoc, qDiffOp_succ_right, ih (x + 1), ih x, mul_zero, sub_zero]

/-- Inversion of a finite expansion in signed $Q$-falling factorials via the $k$-th $Q$-difference
operator at `0`, recovering `[k]_Q! * c k` as an alternating Gaussian $q$-binomial sum of sequence
values `P j` when `k ≤ S`. -/
theorem qFactorial_mul_coeff_of_falling_sum {R : Type*} [CommRing R] (Q : Rˣ)
    (S : ℕ) (P : ℕ → R) (c : ℕ → R)
    (hP : ∀ x : ℕ, P x = ∑ m ∈ Finset.range (S + 1),
      c m * ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((x : ℤ) - i))
    {k : ℕ} (hk : k ≤ S) :
    QAnalogue.qFactorial (Q : R) k * c k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - j) * (Q : R) ^ ((k - j).choose 2) *
          QAnalogue.qBinom (Q : R) k j * P j := by
  have hfun : P = fun x : ℕ ↦ ∑ m ∈ Finset.range (S + 1),
      c m * ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((x : ℤ) - i) := funext hP
  have hdiff := congrArg (fun F : ℕ → R ↦ qDiffOp (Q : R) k F 0) hfun
  rw [qDiffOp_eq_sum_qBinom, qDiffOp_sum] at hdiff
  have hRHS : (∑ m ∈ Finset.range (S + 1),
        qDiffOp (Q : R) k
          (fun y : ℕ ↦ c m * ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((y : ℤ) - i)) 0) =
      QAnalogue.qFactorial (Q : R) k * c k := by
    simp_rw [qDiffOp_smul, qDiffOp_falling_prod_zero]
    rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Ne.symm hmk])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot)]
    simp [mul_comm]
  rw [hRHS] at hdiff
  rw [← hdiff]
  refine Finset.sum_nbij (fun j ↦ k - j) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  · intro j₁ hj₁ j₂ hj₂ heq
    have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂
    dsimp only at heq; omega
  · intro j hj
    have := Finset.mem_range.mp hj
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [zero_add, show k - (k - j) = j by omega, QAnalogue.qBinom_sub_self (Q : R) hj_le]

/-- Fock-space `V`-operator on `LaurentPolynomial R` sending `T j ↦ T (j + 1)`. -/
noncomputable def fockV (R : Type*) [CommRing R] :
    Module.End R (LaurentPolynomial R) where
  toFun p := LaurentPolynomial.T 1 * p
  map_add' p₁ p₂ := mul_add _ _ _
  map_smul' r p := by simp

/-- Fock-space `U`-operator on `LaurentPolynomial R` sending
`T j ↦ (h * [j]_q) • T (j + s - 1)`. -/
noncomputable def fockU {R : Type*} [CommRing R] (s : ℕ) (h : R) (q : Rˣ) :
    Module.End R (LaurentPolynomial R) where
  toFun p := p.coeff.sum fun j a ↦
    (a * (h * QAnalogue.signedQInt q j)) • LaurentPolynomial.T (j + (s : ℤ) - 1)
  map_add' p₁ p₂ := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index] <;> simp [add_mul, add_smul]
  map_smul' r p := by
    dsimp only [RingHom.id_apply]
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index]
    · simp only [Finsupp.sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_assoc]
    · intro j; simp

private lemma fockV_T {R : Type*} [CommRing R] (j : ℤ) :
    fockV R (LaurentPolynomial.T j) = LaurentPolynomial.T (j + 1) := by
  change LaurentPolynomial.T 1 * LaurentPolynomial.T j = LaurentPolynomial.T (j + 1)
  rw [← LaurentPolynomial.T_add, add_comm]

private lemma fockV_pow_T {R : Type*} [CommRing R] (r : ℕ) (j : ℤ) :
    (fockV R ^ r) (LaurentPolynomial.T j) = LaurentPolynomial.T (j + r) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, fockV_T]
    congr 1; push_cast; ring

private lemma fockU_T {R : Type*} [CommRing R] (s : ℕ) (h : R) (q : Rˣ) (j : ℤ) :
    fockU s h q (LaurentPolynomial.T j) =
      (h * QAnalogue.signedQInt q j) • LaurentPolynomial.T (j + (s : ℤ) - 1) := by
  change (Finsupp.single j (1 : R)).sum
    (fun m a ↦ (a * (h * QAnalogue.signedQInt q m)) • LaurentPolynomial.T (m + (s : ℤ) - 1)) = _
  rw [Finsupp.sum_single_index (by simp)]
  simp

private lemma fockU_pow_T {R : Type*} [CommRing R] (s : ℕ) (h : R) (q : Rˣ) (k : ℕ) (j : ℤ) :
    (fockU s h q ^ k) (LaurentPolynomial.T j) =
      (h ^ k * ∏ m ∈ Finset.range k, QAnalogue.signedQInt q (j - m * (1 - (s : ℤ)))) •
        LaurentPolynomial.T (j - (k : ℤ) * (1 - (s : ℤ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, fockU_T, smul_smul,
      Finset.prod_range_succ, pow_succ]
    congr 1
    · ring
    · congr 1; push_cast; ring

private lemma isQBosonPair_fock {R : Type*} [CommRing R] (s : ℕ) (h : R) (q : Rˣ) :
    IsQBosonPair s h (q : R) (fockU s h q) (fockV R) := by
  rw [isQBosonPair_iff]
  apply LinearMap.ext
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
  | C_mul_T j a =>
    rw [← LaurentPolynomial.smul_eq_C_mul]
    simp only [map_smul, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply]
    congr 1
    rw [fockV_T, fockU_T, fockU_T, map_smul, fockV_T, fockV_pow_T, smul_smul,
      show j + (s : ℤ) - 1 + 1 = j + (s : ℤ) by ring,
      show j + 1 + (s : ℤ) - 1 = j + (s : ℤ) by ring,
      ← add_smul]
    congr 1
    have hadd := QAnalogue.signedQInt_add q 1 j
    rw [add_comm (1 : ℤ) j, QAnalogue.signedQInt_one, zpow_one] at hadd
    rw [hadd]
    ring

private lemma fock_wordH_T {R : Type*} [CommRing R] (r_vec s_vec : ℕ → ℕ)
    (n s : ℕ) (h : R) (q : Rˣ) (x : ℤ) :
    (WordStep.eval (fockU s h q) (fockV R) (wordH r_vec s_vec n))
        (LaurentPolynomial.T (x * (1 - (s : ℤ)))) =
      (h ^ (∑ i ∈ Finset.range n, s_vec i) * wordOmega r_vec s_vec n q s x) •
        LaurentPolynomial.T
          ((x - ∑ i ∈ Finset.range n, (s_vec i : ℤ)) * (1 - (s : ℤ)) +
            ∑ i ∈ Finset.range n, (r_vec i : ℤ)) := by
  induction n with
  | zero => simp [wordOmega_apply]
  | succ n ih =>
    rw [wordH_succ, WordStep.eval_append, WordStep.eval_append, WordStep.eval_replicate_V,
      WordStep.eval_replicate_U, mul_apply_eq_comp, mul_apply_eq_comp, ih, map_smul,
      map_smul, fockU_pow_T, map_smul, fockV_pow_T, smul_smul, Finset.sum_range_succ, pow_add,
      wordOmega_apply, wordOmega_apply, Finset.prod_range_succ]
    congr 1
    · have hprod : (∏ m ∈ Finset.range (s_vec n),
          QAnalogue.signedQInt q
            (((x - ∑ i ∈ Finset.range n, (s_vec i : ℤ)) * (1 - (s : ℤ)) +
              ∑ i ∈ Finset.range n, (r_vec i : ℤ)) - (m : ℤ) * (1 - (s : ℤ)))) =
          ∏ m ∈ Finset.range (s_vec n),
            QAnalogue.signedQInt q
              ((x - ∑ i ∈ Finset.range n, (s_vec i : ℤ) - m) * (1 - (s : ℤ)) +
                ∑ i ∈ Finset.range n, (r_vec i : ℤ)) :=
        Finset.prod_congr rfl fun m _ ↦ by congr 1; ring
      rw [hprod]; ring
    · congr 1
      simp only [Finset.sum_range_succ]
      ring

/-- Polynomial identity relating `wordOmega` to `wordGenQStirling` via the Laurent Fock
representation (evaluated at `T = 1`), valid over any commutative ring `R` and `q : Rˣ`. -/
theorem wordOmega_eq_sum_wordGenQStirling {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h : R) (q : Rˣ) (x : ℤ) :
    h ^ (∑ i ∈ Finset.range n, s_vec i) * wordOmega r_vec s_vec n q s x =
      ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        h ^ k * wordGenQStirling r_vec s_vec n s h (q : R) k *
          ∏ m ∈ Finset.range k, QAnalogue.signedQInt q ((x - m) * (1 - (s : ℤ))) := by
  have hev := wordH_eval_eq_sum_range (isQBosonPair_fock s h q) r_vec s_vec n
  have happ := congrArg (fun f : Module.End R (LaurentPolynomial R) ↦
    (f (LaurentPolynomial.T (x * (1 - (s : ℤ))))).smeval (1 : Rˣ)) hev
  rw [fock_wordH_T, LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.smeval_C_mul_T_n,
    one_zpow, Units.val_one, smul_eq_mul, mul_one] at happ
  rw [happ]
  have hsmeval_sum : ∀ (t : Finset ℕ) (f : ℕ → LaurentPolynomial R),
      (∑ i ∈ t, f i).smeval (1 : Rˣ) = ∑ i ∈ t, (f i).smeval (1 : Rˣ) := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, LaurentPolynomial.smeval_add, ih, Finset.sum_insert ha]
  rw [LinearMap.sum_apply, hsmeval_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, fockU_pow_T, map_smul, fockV_pow_T,
    smul_smul]
  rw [LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.smeval_C_mul_T_n, one_zpow,
    Units.val_one, smul_eq_mul, mul_one]
  have hprod : (∏ m ∈ Finset.range k,
        QAnalogue.signedQInt q (x * (1 - (s : ℤ)) - (m : ℤ) * (1 - (s : ℤ)))) =
      ∏ m ∈ Finset.range k, QAnalogue.signedQInt q ((x - m) * (1 - (s : ℤ))) :=
    Finset.prod_congr rfl fun m _ ↦ by congr 1; ring
  rw [hprod]; ring

/-- Denominator-cleared explicit alternating-sum formula for `wordGenQStirling` over any
commutative ring `R`, unit `q : Rˣ`, `s : ℕ`, and `h : R`. -/
theorem qFactorialOneSub_mul_wordGenQStirling_eq_sum {R : Type*} [CommRing R]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h : R) (q : Rˣ) (k : ℕ) :
    qFactorialOneSub q s k * wordGenQStirling r_vec s_vec n s h (q : R) k =
      h ^ ((∑ i ∈ Finset.range n, s_vec i) - k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ (k - j) *
            ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Rˣ) : R) *
            QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Rˣ) : R) k j *
            wordOmega r_vec s_vec n q s (j : ℤ) := by
  set Q : Rˣ := q ^ (1 - (s : ℤ))
  set S := ∑ i ∈ Finset.range n, s_vec i
  have hP : ∀ x : ℕ, wordOmega r_vec s_vec n q s (x : ℤ) =
      ∑ m ∈ Finset.range ((max S k) + 1),
        (wordGenQStirling r_vec s_vec n s 1 (q : R) m *
          QAnalogue.signedQInt q (1 - (s : ℤ)) ^ m) *
        ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((x : ℤ) - i) := by
    intro x
    have hwo := wordOmega_eq_sum_wordGenQStirling r_vec s_vec n s (1 : R) q (x : ℤ)
    simp only [one_pow, one_mul] at hwo
    rw [hwo]
    have hsub : (∑ m ∈ Finset.range (S + 1),
          wordGenQStirling r_vec s_vec n s 1 (q : R) m *
            ∏ i ∈ Finset.range m, QAnalogue.signedQInt q (((x : ℤ) - i) * (1 - (s : ℤ)))) =
        ∑ m ∈ Finset.range (max S k + 1),
          wordGenQStirling r_vec s_vec n s 1 (q : R) m *
            ∏ i ∈ Finset.range m, QAnalogue.signedQInt q (((x : ℤ) - i) * (1 - (s : ℤ))) := by
      refine Finset.sum_subset
        (fun m hm ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
            (le_max_left S k))))
        fun m _ hnot ↦ ?_
      have hgt : S < m := by
        by_contra! hle
        exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [wordGenQStirling_eq_zero_of_gt _ _ n s 1 (q : R) hgt, zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfac : (∏ i ∈ Finset.range m, QAnalogue.signedQInt q (((x : ℤ) - i) * (1 - (s : ℤ)))) =
        QAnalogue.signedQInt q (1 - (s : ℤ)) ^ m *
          ∏ i ∈ Finset.range m, QAnalogue.signedQInt Q ((x : ℤ) - i) := by
      calc (∏ i ∈ Finset.range m, QAnalogue.signedQInt q (((x : ℤ) - i) * (1 - (s : ℤ))))
          = ∏ i ∈ Finset.range m,
              (QAnalogue.signedQInt q (1 - (s : ℤ)) * QAnalogue.signedQInt Q ((x : ℤ) - i)) :=
            Finset.prod_congr rfl fun i _ ↦ by
              rw [mul_comm ((x : ℤ) - i), QAnalogue.signedQInt_mul]
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hfac]; ring
  have hinv := qFactorial_mul_coeff_of_falling_sum Q (max S k)
    (fun x ↦ wordOmega r_vec s_vec n q s (x : ℤ))
    (fun m ↦ wordGenQStirling r_vec s_vec n s 1 (q : R) m *
      QAnalogue.signedQInt q (1 - (s : ℤ)) ^ m)
    hP (le_max_right S k)
  have h1 : qFactorialOneSub q s k * wordGenQStirling r_vec s_vec n s 1 (q : R) k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - j) *
          ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Rˣ) : R) *
          QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Rˣ) : R) k j *
          wordOmega r_vec s_vec n q s (j : ℤ) := by
    calc qFactorialOneSub q s k * wordGenQStirling r_vec s_vec n s 1 (q : R) k
        = QAnalogue.qFactorial (Q : R) k *
            (wordGenQStirling r_vec s_vec n s 1 (q : R) k *
              QAnalogue.signedQInt q (1 - (s : ℤ)) ^ k) := by
          rw [qFactorialOneSub_eq_pow_mul_qFactorial]; ring
      _ = _ := by
          rw [hinv]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpow : (Q : R) ^ ((k - j).choose 2) =
              ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Rˣ) : R) := by
            dsimp only [Q]
            rw [units_zpow_pow, mul_comm]
          rw [hpow]
  rcases le_or_gt k S with hk | hk
  · rw [wordGenQStirling_eq_pow_mul_one, mul_left_comm, h1]
  · have hzero : wordGenQStirling r_vec s_vec n s 1 (q : R) k = 0 :=
      wordGenQStirling_eq_zero_of_gt _ _ n s 1 (q : R) hk
    rw [wordGenQStirling_eq_zero_of_gt _ _ n s h (q : R) hk, mul_zero, ← h1, hzero, mul_zero,
      mul_zero]

/-- Explicit alternating-sum formula for `wordGenQStirling` over a field `K` whenever
`qFactorialOneSub q s k ≠ 0`. -/
theorem wordGenQStirling_eq_sum_wordOmega {K : Type*} [Field K]
    (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h : K) (q : Kˣ) (k : ℕ)
    (hfac : qFactorialOneSub q s k ≠ 0) :
    wordGenQStirling r_vec s_vec n s h (q : K) k =
      (h ^ ((∑ i ∈ Finset.range n, s_vec i) - k) / qFactorialOneSub q s k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ (k - j) *
            ((q ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : Kˣ) : K) *
            QAnalogue.qBinom ((q ^ (1 - (s : ℤ)) : Kˣ) : K) k j *
            wordOmega r_vec s_vec n q s (j : ℤ) := by
  have hmain := qFactorialOneSub_mul_wordGenQStirling_eq_sum r_vec s_vec n s h q k
  rw [div_mul_eq_mul_div, eq_div_iff hfac, mul_comm]
  exact hmain

/-- Nonvanishing of the signed $q$-integer `[m]_q` over `ℝ` when `0 < q` and `m ≠ 0`. -/
theorem signedQInt_real_ne_zero {q : ℝ} (hq : 0 < q) {m : ℤ} (hm : m ≠ 0) :
    QAnalogue.signedQInt (Units.mk0 q hq.ne') m ≠ 0 := by
  rw [← qIntReal_zpow hq m, qIntReal_def]
  split_ifs with hq1
  · exact Int.cast_ne_zero.mpr hm
  · refine div_ne_zero ?_ (sub_ne_zero.mpr hq1)
    rw [Real.rpow_intCast]
    intro h0
    have hpow1 : q ^ m = 1 := sub_eq_zero.mp h0
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · rcases lt_or_gt_of_ne hm with hneg | hpos
      · have hgt1 : 1 < q ^ m := by
          obtain ⟨d, hd⟩ := Int.exists_eq_neg_ofNat hneg.le
          have hdpos : 0 < d := by omega
          rw [hd, zpow_neg, zpow_natCast]
          exact one_lt_inv_iff₀.mpr ⟨pow_pos hq d, pow_lt_one₀ hq.le hlt hdpos.ne'⟩
        linarith
      · have hlt1 : q ^ m < 1 := by
          lift m to ℕ using hpos.le
          have hmpos : 0 < m := by omega
          rw [zpow_natCast]
          exact pow_lt_one₀ hq.le hlt hmpos.ne'
        linarith
    · rcases lt_or_gt_of_ne hm with hneg | hpos
      · have hlt1 : q ^ m < 1 := by
          obtain ⟨d, hd⟩ := Int.exists_eq_neg_ofNat hneg.le
          have hdpos : 0 < d := by omega
          rw [hd, zpow_neg, zpow_natCast]
          exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hgt hdpos.ne')
        linarith
      · have hgt1 : 1 < q ^ m := by
          lift m to ℕ using hpos.le
          have hmpos : 0 < m := by omega
          rw [zpow_natCast]
          exact one_lt_pow₀ hgt hmpos.ne'
        linarith

/-- Nonvanishing of `qFactorialOneSub (Units.mk0 q hq.ne') s k` over `ℝ` whenever `0 < q` and
`s ≠ 1`. -/
theorem qFactorialOneSub_real_ne_zero {q : ℝ} (hq : 0 < q) {s : ℕ} (hs1 : s ≠ 1) (k : ℕ) :
    qFactorialOneSub (Units.mk0 q hq.ne') s k ≠ 0 := by
  rw [qFactorialOneSub_def]
  refine Finset.prod_ne_zero_iff.mpr fun m _ ↦ signedQInt_real_ne_zero hq ?_
  exact mul_ne_zero (by omega) (by omega)

/-- Unconditional real-number explicit formula for `wordGenQStirling` when `0 < q` and `s ≠ 1`,
expressed directly in terms of `wordOmegaReal` and `qFactorialOneSub`. -/
theorem wordGenQStirling_eq_sum_wordOmegaReal (r_vec s_vec : ℕ → ℕ) (n : ℕ)
    {s : ℕ} (hs1 : s ≠ 1) (h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    wordGenQStirling r_vec s_vec n s h q k =
      (h ^ ((∑ i ∈ Finset.range n, s_vec i) - k) /
          qFactorialOneSub (Units.mk0 q hq.ne') s k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) *
            q ^ (((k - j).choose 2 : ℝ) * (1 - (s : ℝ))) *
            QAnalogue.qBinom (q ^ (1 - (s : ℝ))) k j *
            wordOmegaReal r_vec s_vec n q (s : ℝ) (j : ℝ) := by
  have hmain := wordGenQStirling_eq_sum_wordOmega r_vec s_vec n s h (Units.mk0 q hq.ne') k
    (qFactorialOneSub_real_ne_zero hq hs1 k)
  simp only [Units.val_mk0] at hmain
  rw [hmain]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq1s : (((Units.mk0 q hq.ne' ^ (1 - (s : ℤ)) : ℝˣ) : ℝ)) = q ^ (1 - (s : ℝ)) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Real.rpow_intCast]; push_cast; rfl
  have hqpow : (((Units.mk0 q hq.ne' ^ (((k - j).choose 2 : ℤ) * (1 - (s : ℤ))) : ℝˣ) : ℝ)) =
      q ^ (((k - j).choose 2 : ℝ) * (1 - (s : ℝ))) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Real.rpow_intCast]; push_cast; rfl
  rw [hq1s, hqpow, ← wordOmegaReal_eq_wordOmega r_vec s_vec n s hq hs1 (j : ℤ)]
  simp

end FockQDifference

section ExplicitStirlingCorollary

/-- Multiplicative base-change identity `[a * b]_q = [a]_q * [b]_{q ^ a}` for real-parameter
$q$-integers when `0 < q`. -/
theorem qIntReal_mul_base {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    qIntReal q (a * b) = qIntReal q a * qIntReal (q ^ a) b := by
  rw [qIntReal_def, qIntReal_def, qIntReal_def]
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq1, ite_eq_right_iff.mpr fun h ↦ absurd h hq1]
    by_cases ha : a = 0
    · subst ha; simp
    · have hqa1 : q ^ a ≠ 1 := by
        intro h1
        have hlog := congrArg Real.log h1
        rw [Real.log_rpow hq, Real.log_one] at hlog
        rcases mul_eq_zero.mp hlog with ha0 | hlogq
        · exact ha ha0
        · exact hq1
            (Real.log_eq_zero.mp hlogq |>.resolve_left hq.ne' |>.resolve_right (by linarith))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqa1, ← Real.rpow_mul hq.le a b]
      have hne1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
      have hne2 : q ^ a - 1 ≠ 0 := sub_ne_zero.mpr hqa1
      field_simp [hne1, hne2]

/-- Explicit alternating-sum formula for `genQStirlingSecond` over `ℝ` when `0 < q`, `s ≠ 1`,
and `s ≠ 0`. -/
theorem genQStirlingSecond_secexp_real {s : ℕ} (hs1 : s ≠ 1) (hs0 : s ≠ 0)
    (h : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genQStirlingSecond s h q n k =
      (h ^ (n - k) * qIntReal q (s : ℝ) ^ n /
          (QAnalogue.qFactorial (q ^ (1 - (s : ℝ))) k * qIntReal q (1 - (s : ℝ)) ^ k)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) *
            q ^ (((k - j).choose 2 : ℝ) * (1 - (s : ℝ))) *
            QAnalogue.qBinom (q ^ (1 - (s : ℝ))) k j *
            ∏ t ∈ Finset.range n,
              qIntReal (q ^ (s : ℝ)) (((j : ℝ) / (s : ℝ)) + (t + 1 : ℝ) - (j : ℝ) - 1) := by
  have hmain := wordGenQStirling_eq_sum_wordOmegaReal (fun _ ↦ 1) (fun _ ↦ 1) n hs1 h hq k
  simp only [wordGenQStirling_ones_eq_genQStirlingSecond, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one] at hmain
  rw [hmain]
  have hfac : qFactorialOneSub (Units.mk0 q hq.ne') s k =
      QAnalogue.qFactorial (q ^ (1 - (s : ℝ))) k * qIntReal q (1 - (s : ℝ)) ^ k := by
    rw [qFactorialOneSub_eq_pow_mul_qFactorial, mul_comm,
      show (((Units.mk0 q hq.ne' ^ (1 - (s : ℤ)) : ℝˣ) : ℝ)) = q ^ (1 - (s : ℝ)) by
        rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Real.rpow_intCast]; push_cast; rfl,
      ← qIntReal_zpow hq (1 - (s : ℤ))]
    push_cast; rfl
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
  have h1s_ne : (1 : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1.symm)
  have homega : ∀ j : ℕ, wordOmegaReal (fun _ ↦ 1) (fun _ ↦ 1) n q (s : ℝ) (j : ℝ) =
      qIntReal q (s : ℝ) ^ n *
        ∏ t ∈ Finset.range n,
          qIntReal (q ^ (s : ℝ)) (((j : ℝ) / (s : ℝ)) + (t + 1 : ℝ) - (j : ℝ) - 1) := by
    intro j
    rw [wordOmegaReal_apply]
    simp only [Nat.cast_one]
    calc (∏ t ∈ Finset.range n,
          qFallingRealOneSub q (s : ℝ)
            ((j : ℝ) - (∑ _i ∈ Finset.range t, (1 : ℝ)) +
              (∑ _i ∈ Finset.range t, (1 : ℝ)) / (1 - (s : ℝ))) 1)
        = ∏ t ∈ Finset.range n,
            (qIntReal q (s : ℝ) *
              qIntReal (q ^ (s : ℝ)) (((j : ℝ) / (s : ℝ)) + (t + 1 : ℝ) - (j : ℝ) - 1)) := by
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [qFallingRealOneSub_apply, Finset.prod_range_one, ← qIntReal_mul_base hq]
          congr 1
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_zero,
            sub_zero]
          field_simp [hs_ne, h1s_ne]
          ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hsum_eq : (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * q ^ (((k - j).choose 2 : ℝ) * (1 - (s : ℝ))) *
          QAnalogue.qBinom (q ^ (1 - (s : ℝ))) k j *
          wordOmegaReal (fun _ ↦ 1) (fun _ ↦ 1) n q (s : ℝ) (j : ℝ)) =
      qIntReal q (s : ℝ) ^ n *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * q ^ (((k - j).choose 2 : ℝ) * (1 - (s : ℝ))) *
            QAnalogue.qBinom (q ^ (1 - (s : ℝ))) k j *
            ∏ t ∈ Finset.range n,
              qIntReal (q ^ (s : ℝ)) (((j : ℝ) / (s : ℝ)) + (t + 1 : ℝ) - (j : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [homega j]
    ring
  rw [hsum_eq, hfac]
  ring

/-- Counterexample showing that weakening the hypothesis `s ≠ 1 ∧ s ≠ 0` to the disjunction
`s ≠ 1 ∨ s ≠ 0` fails at `(s, h, q, n, k) = (1, 1, 2, 2, 1)` over `ℝ`: `(1 : ℕ) ≠ 1 ∨ 1 ≠ 0`
holds, yet `qIntReal 2 (1 - 1) ^ 1 = 0`, so the formula's right-hand side evaluates to `0` while
`genQStirlingSecond 1 1 2 2 1 = 1 ≠ 0`. -/
theorem genQStirlingSecond_secexp_disjunction_counterexample :
    ((1 : ℕ) ≠ 1 ∨ (1 : ℕ) ≠ 0) ∧
      qIntReal (2 : ℝ) (1 - (1 : ℝ)) ^ 1 = 0 ∧
      genQStirlingSecond 1 (1 : ℝ) (2 : ℝ) 2 1 = 1 ∧
      genQStirlingSecond 1 (1 : ℝ) (2 : ℝ) 2 1 ≠
        ((1 : ℝ) ^ (2 - 1) * qIntReal (2 : ℝ) (1 : ℝ) ^ 2 /
            (QAnalogue.qFactorial ((2 : ℝ) ^ (1 - (1 : ℝ))) 1 *
              qIntReal (2 : ℝ) (1 - (1 : ℝ)) ^ 1)) *
          ∑ j ∈ Finset.range (1 + 1),
            (-1 : ℝ) ^ (1 - j) *
              (2 : ℝ) ^ (((1 - j).choose 2 : ℝ) * (1 - (1 : ℝ))) *
              QAnalogue.qBinom ((2 : ℝ) ^ (1 - (1 : ℝ))) 1 j *
              ∏ t ∈ Finset.range 2,
                qIntReal ((2 : ℝ) ^ (1 : ℝ))
                  (((j : ℝ) / (1 : ℝ)) + (t + 1 : ℝ) - (j : ℝ) - 1) := by
  have hdisj : (1 : ℕ) ≠ 1 ∨ (1 : ℕ) ≠ 0 := Or.inr one_ne_zero
  have hden : qIntReal (2 : ℝ) (1 - (1 : ℝ)) ^ 1 = 0 := by simp
  have hS : genQStirlingSecond 1 (1 : ℝ) (2 : ℝ) 2 1 = 1 := by
    simp [genQStirlingSecond_succ_succ, genQStirlingSecond_succ_zero, genQStirlingSecond_self]
  refine ⟨hdisj, hden, hS, ?_⟩
  rw [hS, hden, mul_zero, div_zero, zero_mul]
  exact one_ne_zero

/-- Denominator-cleared explicit formula for `genQStirlingSecond 0 h q n k` over any commutative
ring `R` (without requiring `q` to be a unit or `[k]_q! ≠ 0`). -/
theorem qFactorial_mul_genQStirlingSecond_zero {R : Type*} [CommRing R]
    (h q : R) (n k : ℕ) :
    QAnalogue.qFactorial q k * genQStirlingSecond 0 h q n k =
      h ^ (n - k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : R) ^ (k - j) * q ^ ((k - j).choose 2) *
            QAnalogue.qBinom q k j * QAnalogue.qInt q j ^ n := by
  let ev : R[X] →+* R := Polynomial.evalRingHom q
  suffices hpoly :
      QAnalogue.qFactorial (Polynomial.X : R[X]) k *
          genQStirlingSecond 0 (Polynomial.C h) (Polynomial.X : R[X]) n k =
        (Polynomial.C h : R[X]) ^ (n - k) *
          ∑ j ∈ Finset.range (k + 1),
            (-1 : R[X]) ^ (k - j) * (Polynomial.X : R[X]) ^ ((k - j).choose 2) *
              QAnalogue.qBinom (Polynomial.X : R[X]) k j *
              QAnalogue.qInt (Polynomial.X : R[X]) j ^ n by
    have hev := congrArg ev hpoly
    simp only [map_mul, map_pow, map_sum, map_neg, map_one, QAnalogue.map_qFactorial,
      map_genQStirlingSecond, QAnalogue.map_qBinom, QAnalogue.map_qInt] at hev
    simpa [ev] using hev
  apply Polynomial.toLaurent_injective
  let qt : (LaurentPolynomial R)ˣ :=
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add]; simp,
      by rw [← LaurentPolynomial.T_add]; simp⟩
  have hmain := qFactorialOneSub_mul_wordGenQStirling_eq_sum (fun _ ↦ 1) (fun _ ↦ 1) n 0
    (Polynomial.toLaurent (Polynomial.C h)) qt k
  simp only [wordGenQStirling_ones_eq_genQStirlingSecond, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one, Nat.cast_zero, sub_zero, zpow_one, mul_one,
    qFactorialOneSub_eq_pow_mul_qFactorial, QAnalogue.signedQInt_one, one_pow, one_mul] at hmain
  have homega0 : ∀ j : ℕ, wordOmega (fun _ ↦ 1) (fun _ ↦ 1) n qt 0 (j : ℤ) =
      QAnalogue.qInt (qt : LaurentPolynomial R) j ^ n := by
    intro j
    rw [wordOmega_apply]
    calc (∏ t ∈ Finset.range n,
          ∏ m ∈ Finset.range 1,
            QAnalogue.signedQInt qt
              (((j : ℤ) - ∑ _i ∈ Finset.range t, (1 : ℤ) - m) * (1 - (0 : ℤ)) +
                ∑ _i ∈ Finset.range t, (1 : ℤ)))
        = ∏ _t ∈ Finset.range n, QAnalogue.qInt (qt : LaurentPolynomial R) j := by
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [Finset.prod_range_one]
          simp only [Nat.cast_zero, sub_zero, mul_one, sub_add_cancel,
            QAnalogue.signedQInt_natCast]
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  simp_rw [homega0, units_zpow_natCast] at hmain
  simp only [map_mul, map_pow, map_sum, map_neg, map_one, QAnalogue.map_qFactorial,
    map_genQStirlingSecond, QAnalogue.map_qBinom, QAnalogue.map_qInt, Polynomial.toLaurent_X]
  exact hmain

/-- Explicit alternating-sum formula for `genQStirlingSecond 0 h q n k` over a field `K` whenever
`QAnalogue.qFactorial q k ≠ 0`. -/
theorem genQStirlingSecond_zero_eq_sum {K : Type*} [Field K]
    (h q : K) (n k : ℕ) (hfac : QAnalogue.qFactorial q k ≠ 0) :
    genQStirlingSecond 0 h q n k =
      (h ^ (n - k) / QAnalogue.qFactorial q k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : K) ^ (k - j) * q ^ ((k - j).choose 2) *
            QAnalogue.qBinom q k j * QAnalogue.qInt q j ^ n := by
  have hmain := qFactorial_mul_genQStirlingSecond_zero h q n k
  rw [div_mul_eq_mul_div, eq_div_iff hfac, mul_comm]
  exact hmain

/-- Unconditional real-number explicit formula for `genQStirlingSecond 0 h q n k` when `0 < q`. -/
theorem genQStirlingSecond_zero_real_eq_sum (h : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genQStirlingSecond 0 h q n k =
      (h ^ (n - k) / QAnalogue.qFactorial q k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * q ^ ((k - j).choose 2) *
            QAnalogue.qBinom q k j * QAnalogue.qInt q j ^ n := by
  refine genQStirlingSecond_zero_eq_sum h q n k ?_
  have hne := qFactorialOneSub_real_ne_zero hq (by decide : (0 : ℕ) ≠ 1) k
  rw [qFactorialOneSub_eq_pow_mul_qFactorial] at hne
  simpa using hne

end ExplicitStirlingCorollary

end Papers.arxiv_1407_3343

end
