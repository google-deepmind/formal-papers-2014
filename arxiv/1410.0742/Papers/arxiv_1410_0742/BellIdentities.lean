module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Joffaniel M. Gonzales, Roberto B.
   Corcino, Richell O. Celeste, "Rook theoretic proofs of some identities related to Spivey's
   Bell number formula", arXiv:1410.0742, https://arxiv.org/abs/1410.0742. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_0742.Convolution
public import Papers.arxiv_1410_0742.TypeII
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Bell Identities, Classical Specializations, and Multi-Group Partitions

Formalizes all remaining Section 1–3 results of `arXiv:1410.0742v1` (`main.tex`):

- Normal-ordering rescaled recurrence for $h^{n-k} S_{s,q}[n,k]$ (`main.tex:158`).
- Remark 3 (`main.tex:224-226`) showing individual $r$-summands of Eqs. (2) and (3) differ.
- Generalized Bell polynomial and Bell number convolution identities Eqs. (5), (6), (8), and (9)
  (Theorems 5 and 6, `main.tex:234, 238, 256, 260`).
- Specializations to Katriel's $q$-Spivey identity (`main.tex:285`), Spivey's classical Bell number
  formula Eq. (1) (`main.tex:122`), Mező's duals (Remark 4: Eq. (12) `main.tex:291` repaired,
  `295`, `299`), the new $1/q$-identity for $S_q[n+m, k]$ (`main.tex:305`), and Mező's
  $(\alpha,\beta,\rho)=(0,1,\rho)$ case of `rwBellPoly_add_one` (`main.tex:393`).
- Multi-group rook partition Proposition 8 (`main.tex:312-323`), including the repaired second
  identity (`main.tex:316`).

## Main declarations

- `normalOrder_rescaled_rec`
- `lemmaAlpha_term_ne_witness`
- `genBellPoly_add_oh`, `genBell_add_oh`, `genBellPoly_add_ne`, `genBellPoly_add_ne_Icc`,
  `genBell_add_ne`, `genBell_add_ne_Icc`
- `genBell_zero_eq_sum_qStirlingSecond`, `katriel_qBell_add`, `spivey_bell_real`, `spivey_bell`
- `mezo_dual_factorial_repaired`, `mezo_dual_factorial_ne`, `mezo_dual_factorial_reindexed`
- `qStirlingSecond_add_inv`, `qStirlingSecond_add_inv_Icc`
- `genStirling_sum_eq_prod`, `genStirling_sum_eq_prod_rule`,
  `genStirling_pivot_sum_eq_prod`, `genStirling_pivot_sum_eq_prod_rule`
- `rwBellPoly_add_mezo_zero_one`

## Source correspondence

- `arXiv:1410.0742v1`, `main.tex` lines `122`, `158`, `224-226`, `234-264`, `281-323`, and `393`,
  under standard Lean axioms.
-/

namespace Papers.arxiv_1410_0742

open Finset Real

public section

/-! ### Normal-ordering rescaled recurrence (`main.tex:158`) -/

/-- Rescaling $S_{s,q}[n,k]$ by $h^{n-k}$ satisfies the normal-ordering recurrence of Mansour,
Schork, and Shattuck (`main.tex:158`) for all $1 \le n$ and $1 \le k$. -/
theorem normalOrder_rescaled_rec (h s : ℝ) {q : ℝ} (hq : 0 < q) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    h ^ (n - k) * genStirling s q n k =
      q ^ (s * ((n : ℝ) - 1) - (s - 1) * ((k : ℝ) - 1)) *
          (h ^ ((n - 1) - (k - 1)) * genStirling s q (n - 1) (k - 1)) +
        h * Real.qBracket q (s * ((n : ℝ) - 1) - (s - 1) * (k : ℝ)) *
          (h ^ ((n - 1) - k) * genStirling s q (n - 1) k) := by
  rw [genStirling_rec s hq hn hk]
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · have hsub1 : (n - 1) - (k - 1) = n - k := by omega
    have hsub2 : n - k = (n - 1 - k) + 1 := by omega
    rw [hsub1, mul_add, ← mul_assoc, mul_left_comm (h ^ (n - k)), hsub2, pow_succ']
    ring
  · rw [Nat.sub_self, Nat.sub_self, pow_zero, genStirling_of_lt s q (by omega : k - 1 < k)]
    ring
  · rw [genStirling_of_lt s q (by omega : n - 1 < k - 1),
      genStirling_of_lt s q (by omega : n - 1 < k)]
    ring

/-! ### Remark 3 (`main.tex:224-226`): individual terms of Eqs. (2) and (3) differ -/

/-- Individual $r$-terms of Lemma 4, Eq. (2) (`lemmaAlpha_oh`) and Eq. (3) (`lemmaAlpha_oh1`) are
not equal in general (Remark 3, `main.tex:224-226`): at `(n, k, r, α, s, q) = (2, 1, 1, 1, 0, 2)`
they evaluate to `4 ≠ 2`. -/
theorem lemmaAlpha_term_ne_witness :
    let n : ℕ := 2
    let k : ℕ := 1
    let r : ℕ := 1
    let α : ℝ := 1
    let s : ℝ := 0
    let q : ℝ := 2
    (q ^ (α * (r : ℝ)) * QAnalogue.qBinom (q ^ s) n r * genStirling s q r k *
        ∏ i ∈ Finset.range (n - r), Real.qBracket q (α + s * (i : ℝ))) ≠
      (q ^ (α * (k : ℝ)) * genStirling s q n r * QAnalogue.qBinom (q ^ (s - 1)) r k *
        ∏ i ∈ Finset.range (r - k), Real.qBracket q (α + (i : ℝ) * (s - 1))) ∧
    ∃ (n' k' r' : ℕ) (α' s' q' : ℝ), 0 < q' ∧ q' ≠ 1 ∧ k' ≤ n' ∧ r' ≤ n' ∧
      (q' ^ (α' * (r' : ℝ)) * QAnalogue.qBinom (q' ^ s') n' r' * genStirling s' q' r' k' *
        ∏ i ∈ Finset.range (n' - r'), Real.qBracket q' (α' + s' * (i : ℝ))) ≠
      (q' ^ (α' * (k' : ℝ)) * genStirling s' q' n' r' * QAnalogue.qBinom (q' ^ (s' - 1)) r' k' *
        ∏ i ∈ Finset.range (r' - k'), Real.qBracket q' (α' + (i : ℝ) * (s' - 1))) := by
  dsimp only
  have h1 :
      (2 : ℝ) ^ ((1 : ℝ) * (1 : ℕ)) * QAnalogue.qBinom ((2 : ℝ) ^ (0 : ℝ)) 2 1 *
          genStirling 0 2 1 1 *
          ∏ i ∈ Finset.range (2 - 1), Real.qBracket 2 (1 + 0 * (i : ℝ)) = 4 := by
    rw [Real.rpow_zero, QAnalogue.qBinom_one_left,
      genStirling_zero_eq_qStirlingSecond (by norm_num), QAnalogue.qStirlingSecond_self]
    norm_num [Nat.choose]
  have h2 :
      (2 : ℝ) ^ ((1 : ℝ) * (1 : ℕ)) * genStirling 0 2 2 1 *
          QAnalogue.qBinom ((2 : ℝ) ^ ((0 : ℝ) - 1)) 1 1 *
          ∏ i ∈ Finset.range (1 - 1), Real.qBracket 2 (1 + (i : ℝ) * (0 - 1)) = 2 := by
    rw [genStirling_zero_eq_qStirlingSecond (by norm_num),
      QAnalogue.qStirlingSecond_one_right _ (by omega), QAnalogue.qBinom_self]
    norm_num
  have hne : (4 : ℝ) ≠ 2 := by norm_num
  have hdiff := h1 ▸ h2 ▸ hne
  exact ⟨hdiff, 2, 1, 1, 1, 0, 2, by norm_num, by norm_num, by omega, by omega, hdiff⟩

/-! ### Generalized Bell polynomial and Bell number convolutions (Eqs. (5), (6), (8), (9)) -/

/-- Spivey-type generalized Bell polynomial convolution Eq. (5) (Theorem 5, `main.tex:234`). -/
theorem genBellPoly_add_oh (s : ℝ) {q : ℝ} (hq : 0 < q) (n m : ℕ) (x : ℝ) :
    genBellPoly s q (n + m) x =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        genStirling s q m j * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
          QAnalogue.qBinom (q ^ s) n r * genBellPoly s q r x * x ^ j *
          ∏ i ∈ Finset.range (n - r),
            Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ)) := by
  rw [genBellPoly_def]
  simp_rw [genStirling_add_oh s hq n m, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  let c₁ : ℝ := genStirling s q m j * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
    QAnalogue.qBinom (q ^ s) n r
  let c₂ : ℝ := ∏ i ∈ Finset.range (n - r),
    Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ))
  have hsumk : (∑ k ∈ Finset.range (n + m + 1),
      (if j ≤ k then c₁ * genStirling s q r (k - j) * c₂ else 0) * x ^ k) =
      c₁ * (∑ t ∈ Finset.range (r + 1), genStirling s q r t * x ^ t) * x ^ j * c₂ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + m + 1))
      (fun k ↦ j ≤ k ∧ k - j ≤ r)]
    have hrest : (∑ k ∈ (Finset.range (n + m + 1)).filter (fun k ↦ ¬ (j ≤ k ∧ k - j ≤ r)),
        (if j ≤ k then c₁ * genStirling s q r (k - j) * c₂ else 0) * x ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnot := (Finset.mem_filter.mp hk).2
      by_cases hjk : j ≤ k
      · have hlt : r < k - j := by omega
        rw [ite_eq_left hjk, genStirling_of_lt s q hlt]
        ring
      · rw [ite_eq_right hjk, zero_mul]
    rw [hrest, add_zero, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun t _ ↦ j + t) ?_ ?_ ?_ ?_
    · intro t ht
      have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega⟩
    · intro t₁ _ t₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t _
      rw [ite_eq_left (Nat.le_add_right j t), Nat.add_sub_cancel_left, pow_add]
      ring
  simpa [c₁, c₂, genBellPoly_def] using hsumk

/-- Spivey-type generalized Bell number convolution Eq. (6) (Theorem 5, `main.tex:238`). -/
theorem genBell_add_oh (s : ℝ) {q : ℝ} (hq : 0 < q) (n m : ℕ) :
    genBell s q (n + m) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        genStirling s q m j * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
          QAnalogue.qBinom (q ^ s) n r * genBell s q r *
          ∏ i ∈ Finset.range (n - r),
            Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ)) := by
  have h := genBellPoly_add_oh s hq n m 1
  simp_rw [genBellPoly_def, one_pow, mul_one, ← genBell_def] at h
  exact h

/-- Second generalized Bell polynomial convolution Eq. (8) (Theorem 6, `main.tex:256`). -/
theorem genBellPoly_add_ne (s : ℝ) {q : ℝ} (hq : 0 < q) (n m : ℕ) (x : ℝ) :
    genBellPoly s q (n + m) x =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + m + 1),
        if j ≤ k then
          genStirling s q m j *
            q ^ (((j : ℝ) * (1 - s) + s * (m : ℝ)) * ((k : ℝ) - (j : ℝ))) *
            QAnalogue.qBinom (q ^ (s - 1)) r (k - j) * genStirling s q n r * x ^ k *
            ∏ i ∈ Finset.range (r - (k - j)),
              Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + (i : ℝ) * (s - 1))
        else 0 := by
  rw [genBellPoly_def]
  simp_rw [genStirling_add_ne s hq n m, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Exact interval form of `genBellPoly_add_ne` over $k \in [j, j + r]$. -/
theorem genBellPoly_add_ne_Icc (s : ℝ) {q : ℝ} (hq : 0 < q) (n m : ℕ) (x : ℝ) :
    genBellPoly s q (n + m) x =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc j (j + r),
        genStirling s q m j *
          q ^ (((j : ℝ) * (1 - s) + s * (m : ℝ)) * ((k : ℝ) - (j : ℝ))) *
          QAnalogue.qBinom (q ^ (s - 1)) r (k - j) * genStirling s q n r * x ^ k *
          ∏ i ∈ Finset.range (r - (k - j)),
            Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + (i : ℝ) * (s - 1)) := by
  rw [genBellPoly_add_ne s hq n m x]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + m + 1))
    (fun k ↦ j ≤ k ∧ k - j ≤ r)]
  have hzero :
      (∑ k ∈ (Finset.range (n + m + 1)).filter (fun k ↦ ¬ (j ≤ k ∧ k - j ≤ r)),
        if j ≤ k then
          genStirling s q m j *
            q ^ (((j : ℝ) * (1 - s) + s * (m : ℝ)) * ((k : ℝ) - (j : ℝ))) *
            QAnalogue.qBinom (q ^ (s - 1)) r (k - j) * genStirling s q n r * x ^ k *
            ∏ i ∈ Finset.range (r - (k - j)),
              Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + (i : ℝ) * (s - 1))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot := (Finset.mem_filter.mp hk).2
    by_cases hjk : j ≤ k
    · have hlt : r < k - j := by omega
      rw [ite_eq_left hjk, QAnalogue.qBinom_eq_zero_of_lt _ hlt]
      ring
    · exact ite_eq_right hjk
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun k _ ↦ k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_Icc.mpr ⟨hk.2.1, by omega⟩
  · intro _ _ _ _ h
    exact h
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk.1, by omega⟩, rfl⟩
  · intro k hk
    rw [ite_eq_left (Finset.mem_filter.mp hk).2.1]

/-- Second generalized Bell number convolution Eq. (9) (Theorem 6, `main.tex:260`). -/
theorem genBell_add_ne (s : ℝ) {q : ℝ} (hq : 0 < q) (n m : ℕ) :
    genBell s q (n + m) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + m + 1),
        if j ≤ k then
          genStirling s q m j *
            q ^ (((j : ℝ) * (1 - s) + s * (m : ℝ)) * ((k : ℝ) - (j : ℝ))) *
            QAnalogue.qBinom (q ^ (s - 1)) r (k - j) * genStirling s q n r *
            ∏ i ∈ Finset.range (r - (k - j)),
              Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + (i : ℝ) * (s - 1))
        else 0 := by
  rw [genBell_def]
  have h := genBellPoly_add_ne s hq n m 1
  rw [genBellPoly_def] at h
  simpa using h

/-- Exact interval form of `genBell_add_ne` over $k \in [j, j + r]$. -/
theorem genBell_add_ne_Icc (s : ℝ) {q : ℝ} (hq : 0 < q) (n m : ℕ) :
    genBell s q (n + m) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc j (j + r),
        genStirling s q m j *
          q ^ (((j : ℝ) * (1 - s) + s * (m : ℝ)) * ((k : ℝ) - (j : ℝ))) *
          QAnalogue.qBinom (q ^ (s - 1)) r (k - j) * genStirling s q n r *
          ∏ i ∈ Finset.range (r - (k - j)),
            Real.qBracket q ((j : ℝ) * (1 - s) + s * (m : ℝ) + (i : ℝ) * (s - 1)) := by
  rw [genBell_def]
  have h := genBellPoly_add_ne_Icc s hq n m 1
  rw [genBellPoly_def] at h
  simpa using h

/-! ### Remark 4: Katriel's $q$-Spivey, Spivey's Bell formula, Mező's duals, and $1/q$ identity -/

/-- The $s = 0$ generalized Bell number $B_{0,q}[n]$ equals the $q$-Bell number
$\sum_{k=0}^n S_q(n,k)$ (`main.tex:287`). -/
theorem genBell_zero_eq_sum_qStirlingSecond {q : ℝ} (hq : 0 < q) (n : ℕ) :
    genBell 0 q n = ∑ k ∈ Finset.range (n + 1), QAnalogue.qStirlingSecond q n k := by
  rw [genBell_def]
  exact Finset.sum_congr rfl fun k _ ↦ genStirling_zero_eq_qStirlingSecond hq n k

/-- Katriel's $q$-analogue of Spivey's Bell number formula (`main.tex:285`), obtained by setting
$s = 0$ in `genBell_add_oh`. -/
theorem katriel_qBell_add {q : ℝ} (hq : 0 < q) (n m : ℕ) :
    genBell 0 q (n + m) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        QAnalogue.qStirlingSecond q m j * q ^ (r * j) * (n.choose r : ℝ) * genBell 0 q r *
          QAnalogue.qInt q j ^ (n - r) := by
  have h := genBell_add_oh 0 hq n m
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [genStirling_zero_eq_qStirlingSecond hq m j, Real.rpow_zero, QAnalogue.qBinom_one_left]
  have hpow : q ^ ((r : ℝ) * ((j : ℝ) * (1 - 0) + 0 * (m : ℝ))) = q ^ (r * j) := by
    rw [show (r : ℝ) * ((j : ℝ) * (1 - 0) + 0 * (m : ℝ)) = ((r * j : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_natCast]
  have hprod :
      (∏ i ∈ Finset.range (n - r),
        Real.qBracket q ((j : ℝ) * (1 - 0) + 0 * (m : ℝ) + 0 * (i : ℝ))) =
        QAnalogue.qInt q j ^ (n - r) := by
    simp_rw [sub_zero, mul_one, zero_mul, add_zero, real_qBracket_natCast hq, Finset.prod_const,
      Finset.card_range]
  rw [hpow, hprod]

/-- Spivey's classical Bell number formula over $\mathbb{R}$, deduced from `katriel_qBell_add` at
$q = 1$. -/
theorem spivey_bell_real (n m : ℕ) :
    (Nat.bell (n + m) : ℝ) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (j : ℝ) ^ (n - k) * (n.choose k : ℝ) * (m.stirlingSecond j : ℝ) * (k.bell : ℝ) := by
  have h := katriel_qBell_add zero_lt_one n m
  rw [genBell_zero_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [QAnalogue.qStirlingSecond_one_left, QAnalogue.qInt_one_left, genBell_zero_one, one_pow]
  ring

/-- Spivey's Bell number formula, Eq. (1) (`main.tex:122`):
$B(n+m) = \sum_{k=0}^n \sum_{j=0}^m j^{n-k} \binom{n}{k} S(m,j) B(k)$. -/
theorem spivey_bell (n m : ℕ) :
    Nat.bell (n + m) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        j ^ (n - k) * n.choose k * m.stirlingSecond j * k.bell := by
  exact_mod_cast spivey_bell_real n m

/-- Repaired Mező dual of Spivey's identity (Remark 4, Eq. (12), `main.tex:291`, replacing
$\binom{m}{j}$ by $\binom{n}{r}$), obtained from `genBell_add_oh` at $s = 1, q = 1$. -/
theorem mezo_dual_factorial_repaired (n m : ℕ) :
    (n + m).factorial =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        m.stirlingFirst j * m.ascFactorial (n - r) * n.choose r * r.factorial := by
  suffices hR : ((n + m).factorial : ℝ) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (m.stirlingFirst j : ℝ) * (m.ascFactorial (n - r) : ℝ) * (n.choose r : ℝ) *
          (r.factorial : ℝ) by
    exact_mod_cast hR
  have h := genBell_add_oh 1 zero_lt_one n m
  rw [genBell_one_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [genStirling_one_one, Real.one_rpow, Real.one_rpow, QAnalogue.qBinom_one_left,
    genBell_one_one]
  have hprod :
      (∏ i ∈ Finset.range (n - r),
        Real.qBracket 1 ((j : ℝ) * (1 - 1) + 1 * (m : ℝ) + 1 * (i : ℝ))) =
        (m.ascFactorial (n - r) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.qBracket_one_left]
    push_cast
    ring
  rw [hprod]
  ring

/-- Mező's second factorial convolution (Remark 4, `main.tex:295`), obtained from `genBell_add_ne`
at $s = 1, q = 1$. -/
theorem mezo_dual_factorial_ne (n m : ℕ) :
    (n + m).factorial =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc j (j + r),
        m.stirlingFirst j * r.choose (k - j) * n.stirlingFirst r * m ^ (r - (k - j)) := by
  suffices hR : ((n + m).factorial : ℝ) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc j (j + r),
        (m.stirlingFirst j : ℝ) * (r.choose (k - j) : ℝ) * (n.stirlingFirst r : ℝ) *
          (m : ℝ) ^ (r - (k - j)) by
    exact_mod_cast hR
  have h := genBell_add_ne_Icc 1 zero_lt_one n m
  rw [genBell_one_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [genStirling_one_one, genStirling_one_one, Real.one_rpow, Real.one_rpow,
    QAnalogue.qBinom_one_left]
  have hprod :
      (∏ i ∈ Finset.range (r - (k - j)),
        Real.qBracket 1 ((j : ℝ) * (1 - 1) + 1 * (m : ℝ) + (i : ℝ) * (1 - 1))) =
        (m : ℝ) ^ (r - (k - j)) := by
    simp only [sub_self, mul_zero, one_mul, zero_add, add_zero, Real.qBracket_one_left,
      Finset.prod_const, Finset.card_range]
  rw [hprod]
  ring

/-- Reindexed form of `mezo_dual_factorial_ne` (`main.tex:299`):
$(n + m)! = \sum_{r=0}^n \sum_{j=0}^m \sum_{k=0}^r c(m,j) \binom{r}{k} c(n,r) m^k$. -/
theorem mezo_dual_factorial_reindexed (n m : ℕ) :
    (n + m).factorial =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (r + 1),
        m.stirlingFirst j * r.choose k * n.stirlingFirst r * m ^ k := by
  rw [mezo_dual_factorial_ne]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_bij (fun k _ ↦ r - (k - j)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro t ht
    rw [Finset.mem_range] at ht
    exact ⟨j + (r - t), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Nat.choose_symm (by omega : k - j ≤ r)]

/-- New $1/q$ identity for $q$-Stirling numbers of the second kind (`main.tex:305`), obtained by
setting $s = 0$ in `genStirling_add_ne`. -/
theorem qStirlingSecond_add_inv {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    QAnalogue.qStirlingSecond q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          QAnalogue.qStirlingSecond q m j * q ^ (j * (k - j)) *
            QAnalogue.qBinom q⁻¹ r (k - j) * QAnalogue.qStirlingSecond q n r *
            ∏ i ∈ Finset.range (r - (k - j)), Real.qBracket q ((j : ℝ) - (i : ℝ))
        else 0 := by
  have h := genStirling_add_ne 0 hq n m k
  rw [genStirling_zero_eq_qStirlingSecond hq] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hjk
  · rw [genStirling_zero_eq_qStirlingSecond hq m j, genStirling_zero_eq_qStirlingSecond hq n r]
    have hexp1 : q ^ (((j : ℝ) * (1 - 0) + 0 * (m : ℝ)) * ((k : ℝ) - (j : ℝ))) =
        q ^ (j * (k - j)) := by
      have hksub : ((j : ℝ) * (1 - 0) + 0 * (m : ℝ)) * ((k : ℝ) - (j : ℝ)) =
          ((j * (k - j) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hjk]
        ring
      rw [hksub, Real.rpow_natCast]
    have hexp2 : q ^ ((0 : ℝ) - 1) = q⁻¹ := by
      rw [zero_sub, Real.rpow_neg_one]
    have hprod :
        (∏ i ∈ Finset.range (r - (k - j)),
          Real.qBracket q ((j : ℝ) * (1 - 0) + 0 * (m : ℝ) + (i : ℝ) * (0 - 1))) =
          ∏ i ∈ Finset.range (r - (k - j)), Real.qBracket q ((j : ℝ) - (i : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      ring
    rw [hexp1, hexp2, hprod]
  · rfl

/-- Equivalent `Finset.Icc` product form of `qStirlingSecond_add_inv` displaying
$[j]_q [j-1]_q \cdots [k-r+1]_q$ directly over $\mathbb{Z}$ (`main.tex:305`). -/
theorem qStirlingSecond_add_inv_Icc {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    QAnalogue.qStirlingSecond q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        if j ≤ k then
          QAnalogue.qStirlingSecond q m j * q ^ (j * (k - j)) *
            QAnalogue.qBinom q⁻¹ r (k - j) * QAnalogue.qStirlingSecond q n r *
            ∏ t ∈ Finset.Icc ((k : ℤ) - (r : ℤ) + 1) (j : ℤ), Real.qBracket q (t : ℝ)
        else 0 := by
  rw [qStirlingSecond_add_inv hq n m k]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hjk
  · by_cases hkj : k - j ≤ r
    · congr 1
      refine Finset.prod_bij (fun i _ ↦ (j : ℤ) - (i : ℤ)) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Icc]
        omega
      · intro i₁ _ i₂ _ heq
        omega
      · intro t ht
        rw [Finset.mem_Icc] at ht
        refine ⟨(j - t).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        omega
      · intro i _
        push_cast
        rfl
    · have hlt : r < k - j := Nat.lt_of_not_ge hkj
      rw [QAnalogue.qBinom_eq_zero_of_lt _ hlt]
      ring
  · rfl

/-! ### Multi-group rook partition Proposition 8 (`main.tex:312-323`) -/

private def snocNat {n : ℕ} (f : Fin n → ℕ) (x : ℕ) : Fin (n + 1) → ℕ :=
  Fin.lastCases x f

@[simp]
private theorem snocNat_castSucc {n : ℕ} (f : Fin n → ℕ) (x : ℕ) (i : Fin n) :
    snocNat f x i.castSucc = f i :=
  Fin.lastCases_castSucc i

@[simp]
private theorem snocNat_last {n : ℕ} (f : Fin n → ℕ) (x : ℕ) :
    snocNat f x (Fin.last n) = x :=
  Fin.lastCases_last

private theorem sum_filter_lt_castSucc {n : ℕ} (i : Fin n) (f : Fin (n + 1) → ℝ) :
    (∑ t ∈ Finset.univ.filter (· < i.castSucc), f t) =
      ∑ t ∈ Finset.univ.filter (· < i), f t.castSucc := by
  have hmap :
      (Finset.univ.filter (· < i.castSucc) : Finset (Fin (n + 1))) =
        (Finset.univ.filter (· < i)).map Fin.castSuccEmb := by
    ext x
    refine Fin.lastCases ?_ (fun t ↦ ?_) x
    · simp [not_lt_of_ge (Fin.le_last _)]
    · simp [Fin.castSucc_lt_castSucc_iff]
  rw [hmap, Finset.sum_map]
  rfl

private theorem sum_filter_lt_last (n : ℕ) (f : Fin (n + 1) → ℝ) :
    (∑ t ∈ Finset.univ.filter (· < Fin.last n), f t) = ∑ t : Fin n, f t.castSucc := by
  have hmap :
      (Finset.univ.filter (· < Fin.last n) : Finset (Fin (n + 1))) =
        Finset.univ.map Fin.castSuccEmb := by
    ext x
    refine Fin.lastCases ?_ (fun t ↦ ?_) x
    · simp [Fin.castSucc_ne_last]
    · simp [Fin.castSucc_lt_last]
  rw [hmap, Finset.sum_map]
  rfl

private theorem rookWeightSum_jPrimeBoard_zero (n k : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q)
    (hkn : k ≤ n) :
    rookWeightSum (jPrimeBoard n 0) (defaultRule (jPrimeBoard_height_mono n 0)) s q (n - k) =
      genStirling s q n k := by
  have h := genStirlingCD_zero_eq_genStirlingCDPrime_zero 1 s hq n k
  rw [genStirlingCD_one_zero_eq, genStirlingCDPrime_of_le 1 0 s q hkn] at h
  rw [h]
  exact rookWeightSum_eq_of_colSum _ _ _ _ s hq (n - k) fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

private theorem rookWeightSum_jPrimeBoard_congr (k : ℕ) {α₁ α₂ : ℝ} (hα : α₁ = α₂) (s q : ℝ)
    (m : ℕ) :
    rookWeightSum (jPrimeBoard k α₁) (defaultRule (jPrimeBoard_height_mono k α₁)) s q m =
      rookWeightSum (jPrimeBoard k α₂) (defaultRule (jPrimeBoard_height_mono k α₂)) s q m := by
  subst hα
  rfl

private theorem rookWeightSum_jPrimeBoard_congr' {n₁ n₂ : ℕ} (hn : n₁ = n₂) {α₁ α₂ : ℝ}
    (hα : α₁ = α₂) (s q : ℝ) {r₁ r₂ : ℕ} (hr : r₁ = r₂) :
    rookWeightSum (jPrimeBoard n₁ α₁) (defaultRule (jPrimeBoard_height_mono n₁ α₁)) s q r₁ =
      rookWeightSum (jPrimeBoard n₂ α₂) (defaultRule (jPrimeBoard_height_mono n₂ α₂)) s q r₂ := by
  subst hn
  subst hα
  subst hr
  rfl

/-- Multi-group partition Proposition 8, Part 1 (`main.tex:314, 318`): splits $S_{s,q}[\sum m_i, k]$
across $n$ adjacent groups of columns of widths $m_0, \dots, m_{n-1}$. -/
theorem genStirling_sum_eq_prod (n : ℕ) (m : Fin n → ℕ) (k : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirling s q (∑ i : Fin n, m i) k =
      ∑ j ∈ (Fintype.piFinset fun i : Fin n ↦ Finset.Iic (m i)).filter
          (fun j ↦ ∑ i : Fin n, j i = k),
        ∏ i : Fin n,
          rookWeightSum
            (jPrimeBoard (m i)
              (∑ t ∈ Finset.univ.filter (· < i), ((j t : ℝ) * (1 - s) + s * (m t : ℝ))))
            (defaultRule (jPrimeBoard_height_mono _ _)) s q (m i - j i) := by
  induction n generalizing k with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
      have hpi : (Fintype.piFinset fun i : Fin 0 ↦ Finset.Iic (m i)) = {Fin.elim0} := by
        ext j
        simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun h i ↦ Fin.elim0 i⟩
      rw [hpi]
      cases k with
      | zero =>
          simp [genStirling_zero_zero]
      | succ k' =>
          simp
  | succ n ih =>
      let m' : Fin n → ℕ := fun i ↦ m i.castSucc
      let M : ℕ := ∑ i : Fin n, m' i
      have hsum_m : (∑ i : Fin (n + 1), m i) = m (Fin.last n) + M := by
        rw [Fin.sum_univ_castSucc, add_comm]
      have hsplit := rookWeightSum_jCD_split (m (Fin.last n)) M k 1 0 s hq (Or.inr rfl)
      simp_rw [genStirlingCD_one_zero_eq] at hsplit
      rw [hsum_m, hsplit]
      let I_J : Finset ℕ := (Finset.range (M + 1)).filter (fun J ↦ J ≤ k ∧ k - J ≤ m (Fin.last n))
      let F' : ℕ → Finset (Fin n → ℕ) := fun J ↦
        (Fintype.piFinset fun i : Fin n ↦ Finset.Iic (m' i)).filter (fun j' ↦ ∑ i, j' i = J)
      let F : Finset (Fin (n + 1) → ℕ) :=
        (Fintype.piFinset fun i : Fin (n + 1) ↦ Finset.Iic (m i)).filter (fun j ↦ ∑ i, j i = k)
      have hterm :
          (∑ J ∈ Finset.range (M + 1),
            if J ≤ k ∧ k - J ≤ m (Fin.last n) then
              genStirling s q M J *
                rookWeightSum
                  (jGeneralPrimeBoard (m (Fin.last n))
                    (0 + (M : ℝ) * 1 + ((M : ℝ) - (J : ℝ)) * (s - 1)) 1)
                  (defaultRule (jGeneralPrimeBoard_height_mono _ _ 1)) s q
                  (m (Fin.last n) - (k - J))
            else 0) =
            ∑ p ∈ I_J.sigma F',
              (∏ i : Fin n,
                rookWeightSum
                  (jPrimeBoard (m' i)
                    (∑ t ∈ Finset.univ.filter (· < i),
                      ((p.2 t : ℝ) * (1 - s) + s * (m' t : ℝ))))
                  (defaultRule (jPrimeBoard_height_mono _ _)) s q (m' i - p.2 i)) *
                rookWeightSum
                  (jPrimeBoard (m (Fin.last n))
                    ((M : ℝ) + ((M : ℝ) - (p.1 : ℝ)) * (s - 1)))
                  (defaultRule (jPrimeBoard_height_mono _ _)) s q (m (Fin.last n) - (k - p.1)) := by
        rw [← Finset.sum_filter]
        trans ∑ J ∈ I_J,
            (∑ j' ∈ F' J,
              (∏ i : Fin n,
                rookWeightSum
                  (jPrimeBoard (m' i)
                    (∑ t ∈ Finset.univ.filter (· < i),
                      ((j' t : ℝ) * (1 - s) + s * (m' t : ℝ))))
                  (defaultRule (jPrimeBoard_height_mono _ _)) s q (m' i - j' i)) *
                rookWeightSum
                  (jPrimeBoard (m (Fin.last n))
                    ((M : ℝ) + ((M : ℝ) - (J : ℝ)) * (s - 1)))
                  (defaultRule (jPrimeBoard_height_mono _ _)) s q (m (Fin.last n) - (k - J)))
        · refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [ih m' J, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          congr 1
          rw [rookWeightSum_eq_sum_powersetCard _ _ s hq,
            rookWeightSum_eq_sum_powersetCard _ _ s hq,
            show 0 + (M : ℝ) * 1 + ((M : ℝ) - (J : ℝ)) * (s - 1) =
              (M : ℝ) + ((M : ℝ) - (J : ℝ)) * (s - 1) by ring]
          rfl
        · exact Finset.sum_sigma' I_J F' _
      rw [hterm]
      refine Finset.sum_bij (fun p _ ↦ snocNat p.2 (k - p.1)) ?_ ?_ ?_ ?_
      · intro ⟨J, j'⟩ hp
        dsimp only [I_J, F', F] at hp ⊢
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Fintype.mem_piFinset,
          Finset.mem_Iic] at hp ⊢
        rcases hp with ⟨⟨_, hJk, hkJm⟩, hle, hsum⟩
        refine ⟨Fin.lastCases (by simpa using hkJm) (fun i ↦ by simpa [m'] using hle i), ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp [hsum, Nat.add_sub_cancel' hJk]
      · rintro ⟨J₁, j₁'⟩ hp₁ ⟨J₂, j₂'⟩ hp₂ heq
        dsimp only [F'] at hp₁ hp₂
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
        have hj : j₁' = j₂' := by
          ext t
          simpa using congrFun heq t.castSucc
        have hJ : J₁ = J₂ := by
          rw [← hp₁.2.2, ← hp₂.2.2, hj]
        subst hJ
        rw [hj]
      · intro j hj
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hj
        let j' : Fin n → ℕ := fun t ↦ j t.castSucc
        let J : ℕ := ∑ t : Fin n, j' t
        have hj'le : ∀ t : Fin n, j' t ≤ m' t := fun t ↦ hj.1 t.castSucc
        have hJM : J ≤ M := Finset.sum_le_sum fun t _ ↦ hj'le t
        have hsum_split : J + j (Fin.last n) = k := by
          simpa [J, j', Fin.sum_univ_castSucc] using hj.2
        have hJk : J ≤ k := by omega
        have hkJm : k - J ≤ m (Fin.last n) := by
          rw [show k - J = j (Fin.last n) by omega]
          exact hj.1 (Fin.last n)
        refine ⟨⟨J, j'⟩, ?_, ?_⟩
        · dsimp only [I_J, F']
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
            Fintype.mem_piFinset, Finset.mem_Iic]
          exact ⟨⟨Nat.lt_succ_of_le hJM, hJk, hkJm⟩, hj'le, rfl⟩
        · ext i
          refine Fin.lastCases ?_ (fun t ↦ by simp [j']) i
          simp [show k - J = j (Fin.last n) by omega]
      · intro ⟨J, j'⟩ hp
        dsimp only [F'] at hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        have hsumJ : ∑ t : Fin n, (j' t : ℝ) = (J : ℝ) := by exact_mod_cast hp.2.2
        have hsumM : ∑ t : Fin n, (m' t : ℝ) = (M : ℝ) := by exact_mod_cast rfl
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [snocNat_castSucc]
          refine rookWeightSum_jPrimeBoard_congr (m' i) ?_ s q (m' i - j' i)
          symm
          trans ∑ t ∈ Finset.univ.filter (· < i),
              ((snocNat j' (k - J) t.castSucc : ℝ) * (1 - s) + s * (m t.castSucc : ℝ))
          · exact sum_filter_lt_castSucc i fun t ↦
              ((snocNat j' (k - J) t : ℝ) * (1 - s) + s * (m t : ℝ))
          · simp [m']
        · simp only [snocNat_last]
          refine rookWeightSum_jPrimeBoard_congr (m (Fin.last n)) ?_ s q (m (Fin.last n) - (k - J))
          rw [sum_filter_lt_last]
          simp only [snocNat_castSucc, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, hsumJ]
          change (M : ℝ) + ((M : ℝ) - (J : ℝ)) * (s - 1) =
            (J : ℝ) * (1 - s) + s * (∑ t : Fin n, (m' t : ℝ))
          rw [hsumM]
          ring

/-- Arbitrary-rule variant of `genStirling_sum_eq_prod` (`main.tex:314, 318`). -/
theorem genStirling_sum_eq_prod_rule (n : ℕ) (m : Fin n → ℕ) (k : ℕ) (s : ℝ) {q : ℝ} (hq : 0 < q)
    (R : (j : Fin n → ℕ) → ∀ i : Fin n,
      RookRule (jPrimeBoard (m i)
        (∑ t ∈ Finset.univ.filter (· < i),
          ((j t : ℝ) * (1 - s) + s * (m t : ℝ)))).height) :
    genStirling s q (∑ i : Fin n, m i) k =
      ∑ j ∈ (Fintype.piFinset fun i : Fin n ↦ Finset.Iic (m i)).filter
          (fun j ↦ ∑ i : Fin n, j i = k),
        ∏ i : Fin n,
          rookWeightSum
            (jPrimeBoard (m i)
              (∑ t ∈ Finset.univ.filter (· < i), ((j t : ℝ) * (1 - s) + s * (m t : ℝ))))
            (R j i) s q (m i - j i) := by
  rw [genStirling_sum_eq_prod n m k s hq]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  exact rookWeightSum_rule_eq _ _ (R j i) s hq _

private theorem genStirling_pivot_sum_eq_prod_succ (p n : ℕ) (m : Fin (p + 1) → ℕ)
    (s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirling s q (n + (p + 1) - 1) ((∑ i : Fin (p + 1), m i) + (p + 1) - 1) =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin (p + 1) ↦ Finset.Iic n).filter
          (fun k ↦ (∑ i : Fin (p + 1), k i = n) ∧ ∀ i : Fin (p + 1), m i ≤ k i),
        ∏ i : Fin (p + 1),
          (if i.1 = 0 then 1
           else q ^ (((i.1 - 1 : ℕ) : ℝ) + ∑ t ∈ Finset.univ.filter (· < i),
             ((k t : ℝ) + ((k t : ℝ) - (m t : ℝ)) * (s - 1)))) *
            rookWeightSum
              (jPrimeBoard (k i)
                (∑ t ∈ Finset.univ.filter (· < i),
                  ((k t : ℝ) + 1 + ((k t : ℝ) - (m t : ℝ)) * (s - 1))))
              (defaultRule (jPrimeBoard_height_mono _ _)) s q (k i - m i) := by
  induction p generalizing n with
  | zero =>
      simp only [Nat.add_sub_cancel, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add,
        Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul, Fin.val_last, ↓reduceIte]
      have hfilt_empty : ∀ t : Fin (0 + 1), Finset.univ.filter (· < t) = ∅ := fun t ↦ by
        ext x
        have hx := x.isLt
        have ht := t.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.lt_def]
        omega
      by_cases hmn : m (Fin.last 0) ≤ n
      · have hsing :
            ((Fintype.piFinset fun _ : Fin (0 + 1) ↦ Finset.Iic n).filter
              (fun k ↦ k (Fin.last 0) = n ∧
                ∀ i : Fin (0 + 1), m i ≤ k i)) = {fun _ ↦ n} := by
          ext k
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hk0, _⟩
            ext i
            have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; omega)
            rw [hi, hk0]
          · rintro rfl
            exact ⟨fun _ ↦ le_rfl, rfl, fun i ↦ by
              have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; omega)
              simpa [hi] using hmn⟩
        rw [hsing, Finset.sum_singleton, hfilt_empty (Fin.last 0), Finset.sum_empty]
        exact (rookWeightSum_jPrimeBoard_zero n (m (Fin.last 0)) s hq hmn).symm
      · have hempty :
            ((Fintype.piFinset fun _ : Fin (0 + 1) ↦ Finset.Iic n).filter
              (fun k ↦ k (Fin.last 0) = n ∧
                ∀ i : Fin (0 + 1), m i ≤ k i)) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
            Finset.notMem_empty, iff_false]
          rintro ⟨_, hk0, hm⟩
          exact hmn (hk0 ▸ hm (Fin.last 0))
        rw [hempty, Finset.sum_empty, genStirling_of_lt s q (Nat.lt_of_not_ge hmn)]
  | succ p ih =>
      let m' : Fin (p + 1) → ℕ := fun i ↦ m i.castSucc
      let M' : ℕ := ∑ i : Fin (p + 1), m' i
      let ml : ℕ := m (Fin.last (p + 1))
      have hL1 : n + (p + 1 + 1) - 1 = (n + p) + 1 := by omega
      have hL2 : (∑ i : Fin (p + 2), m i) + (p + 1 + 1) - 1 = (M' + p) + ml + 1 := by
        rw [Fin.sum_univ_castSucc]
        change (M' + ml) + (p + 2) - 1 = (M' + p) + ml + 1
        omega
      rw [hL1, hL2, rookWeightSum_jBoard_succ_pivot (n + p) (M' + p) ml s hq]
      let I_N : Finset ℕ := (Finset.Icc M' n).filter (fun N' ↦ ml ≤ n - N')
      let F' : ℕ → Finset (Fin (p + 1) → ℕ) := fun N' ↦
        (Fintype.piFinset fun _ : Fin (p + 1) ↦ Finset.Iic N').filter
          (fun k' ↦ (∑ i : Fin (p + 1), k' i = N') ∧ ∀ i : Fin (p + 1), m' i ≤ k' i)
      let F : Finset (Fin (p + 2) → ℕ) :=
        (Fintype.piFinset fun _ : Fin (p + 2) ↦ Finset.Iic n).filter
          (fun k ↦ (∑ i : Fin (p + 2), k i = n) ∧ ∀ i : Fin (p + 2), m i ≤ k i)
      have hreindex :
          (∑ K ∈ Finset.Icc (M' + p) (n + p),
            if ml ≤ n + p - K then
              genStirling s q K (M' + p) *
                q ^ ((K : ℝ) + ((K : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)) *
                rookWeightSum
                  (jPrimeBoard (n + p - K)
                    ((K : ℝ) + 1 + ((K : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)))
                  (defaultRule (jPrimeBoard_height_mono _ _)) s q (n + p - K - ml)
            else 0) =
            ∑ N' ∈ I_N,
              genStirling s q (N' + (p + 1) - 1) (M' + (p + 1) - 1) *
                q ^ (((N' + p : ℕ) : ℝ) +
                  (((N' + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)) *
                rookWeightSum
                  (jPrimeBoard (n - N')
                    (((N' + p : ℕ) : ℝ) + 1 +
                      (((N' + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)))
                  (defaultRule (jPrimeBoard_height_mono _ _)) s q (n - N' - ml) := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun N' _ ↦ N' + p) ?_ ?_ ?_ ?_
        · intro N' hN'
          simp only [Finset.mem_filter, Finset.mem_Icc, I_N] at hN' ⊢
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · intro N₁ _ N₂ _ h
          omega
        · intro K hK
          simp only [Finset.mem_filter, Finset.mem_Icc, I_N] at hK ⊢
          exact ⟨K - p, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · intro N' _
          rw [show N' + (p + 1) - 1 = N' + p by omega,
            show M' + (p + 1) - 1 = M' + p by omega,
            show n + p - (N' + p) = n - N' by omega]
      have hterm :
          (∑ N' ∈ I_N,
            genStirling s q (N' + (p + 1) - 1) (M' + (p + 1) - 1) *
              q ^ (((N' + p : ℕ) : ℝ) +
                (((N' + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)) *
              rookWeightSum
                (jPrimeBoard (n - N')
                  (((N' + p : ℕ) : ℝ) + 1 +
                    (((N' + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)))
                (defaultRule (jPrimeBoard_height_mono _ _)) s q (n - N' - ml)) =
            ∑ q' ∈ I_N.sigma F',
              (∏ i : Fin (p + 1),
                (if i.1 = 0 then 1
                 else q ^ (((i.1 - 1 : ℕ) : ℝ) + ∑ t ∈ Finset.univ.filter (· < i),
                   ((q'.2 t : ℝ) + ((q'.2 t : ℝ) - (m' t : ℝ)) * (s - 1)))) *
                  rookWeightSum
                    (jPrimeBoard (q'.2 i)
                      (∑ t ∈ Finset.univ.filter (· < i),
                        ((q'.2 t : ℝ) + 1 + ((q'.2 t : ℝ) - (m' t : ℝ)) * (s - 1))))
                    (defaultRule (jPrimeBoard_height_mono _ _)) s q (q'.2 i - m' i)) *
                (q ^ (((q'.1 + p : ℕ) : ℝ) +
                  (((q'.1 + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)) *
                  rookWeightSum
                    (jPrimeBoard (n - q'.1)
                      (((q'.1 + p : ℕ) : ℝ) + 1 +
                        (((q'.1 + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)))
                    (defaultRule (jPrimeBoard_height_mono _ _)) s q (n - q'.1 - ml)) := by
        trans ∑ N' ∈ I_N, (∑ k' ∈ F' N',
            (∏ i : Fin (p + 1),
              (if i.1 = 0 then 1
               else q ^ (((i.1 - 1 : ℕ) : ℝ) + ∑ t ∈ Finset.univ.filter (· < i),
                 ((k' t : ℝ) + ((k' t : ℝ) - (m' t : ℝ)) * (s - 1)))) *
                rookWeightSum
                  (jPrimeBoard (k' i)
                    (∑ t ∈ Finset.univ.filter (· < i),
                      ((k' t : ℝ) + 1 + ((k' t : ℝ) - (m' t : ℝ)) * (s - 1))))
                  (defaultRule (jPrimeBoard_height_mono _ _)) s q (k' i - m' i)) *
              (q ^ (((N' + p : ℕ) : ℝ) +
                (((N' + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)) *
                rookWeightSum
                  (jPrimeBoard (n - N')
                    (((N' + p : ℕ) : ℝ) + 1 +
                      (((N' + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1)))
                  (defaultRule (jPrimeBoard_height_mono _ _)) s q (n - N' - ml)))
        · refine Finset.sum_congr rfl fun N' _ ↦ ?_
          have hih := ih N' m'
          change genStirling s q (N' + (p + 1) - 1) (M' + (p + 1) - 1) =
            ∑ k' ∈ F' N', _ at hih
          rw [hih, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          ring
        · exact Finset.sum_sigma' I_N F' _
      rw [hreindex, hterm]
      refine Finset.sum_bij (fun q' _ ↦ snocNat q'.2 (n - q'.1)) ?_ ?_ ?_ ?_
      · intro ⟨N', k'⟩ hq'
        dsimp only [I_N, F', F] at hq' ⊢
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Fintype.mem_piFinset,
          Finset.mem_Iic] at hq' ⊢
        rcases hq' with ⟨⟨⟨_, hNn⟩, hml⟩, hk'le, hk'sum, hk'ge⟩
        refine ⟨Fin.lastCases (by simp)
          (fun i ↦ by simpa using le_trans (hk'le i) hNn), ?_,
          Fin.lastCases (by simpa [ml] using hml) (fun i ↦ by simpa [m'] using hk'ge i)⟩
        rw [Fin.sum_univ_castSucc]
        simp [hk'sum, Nat.add_sub_cancel' hNn]
      · rintro ⟨N₁, k₁'⟩ hq₁ ⟨N₂, k₂'⟩ hq₂ heq
        dsimp only [F'] at hq₁ hq₂
        simp only [Finset.mem_sigma, Finset.mem_filter] at hq₁ hq₂
        have hk : k₁' = k₂' := by
          ext t
          simpa using congrFun heq t.castSucc
        have hN : N₁ = N₂ := by
          rw [← hq₁.2.2.1, ← hq₂.2.2.1, hk]
        subst hN
        rw [hk]
      · intro k hk
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hk
        rcases hk with ⟨_, hksum, hkge⟩
        let k' : Fin (p + 1) → ℕ := fun t ↦ k t.castSucc
        let N' : ℕ := ∑ t : Fin (p + 1), k' t
        have hk'ge : ∀ t : Fin (p + 1), m' t ≤ k' t := fun t ↦ hkge t.castSucc
        have hMN' : M' ≤ N' := Finset.sum_le_sum fun t _ ↦ hk'ge t
        have hsum_split : N' + k (Fin.last (p + 1)) = n := by
          simpa [N', k', Fin.sum_univ_castSucc] using hksum
        have hNn : N' ≤ n := by omega
        have hml : ml ≤ n - N' := by
          rw [show n - N' = k (Fin.last (p + 1)) by omega]
          exact hkge (Fin.last (p + 1))
        have hk'le : ∀ t : Fin (p + 1), k' t ≤ N' := fun t ↦
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
        refine ⟨⟨N', k'⟩, ?_, ?_⟩
        · dsimp only [I_N, F']
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Fintype.mem_piFinset,
            Finset.mem_Iic]
          exact ⟨⟨⟨hMN', hNn⟩, hml⟩, hk'le, rfl, hk'ge⟩
        · ext i
          refine Fin.lastCases ?_ (fun t ↦ by simp [k']) i
          simp [show n - N' = k (Fin.last (p + 1)) by omega]
      · intro ⟨N', k'⟩ hq'
        dsimp only [F'] at hq'
        simp only [Finset.mem_sigma, Finset.mem_filter] at hq'
        have hsumN : ∑ t : Fin (p + 1), (k' t : ℝ) = (N' : ℝ) := by exact_mod_cast hq'.2.2.1
        have hsumM : ∑ t : Fin (p + 1), (m' t : ℝ) = (M' : ℝ) := by exact_mod_cast rfl
        conv_rhs => rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_castSucc]
          congr 1
          · split_ifs
            · rfl
            · congr 1
              congr 1
              symm
              trans ∑ t ∈ Finset.univ.filter (· < i),
                  ((snocNat k' (n - N') t.castSucc : ℝ) +
                    ((snocNat k' (n - N') t.castSucc : ℝ) - (m t.castSucc : ℝ)) * (s - 1))
              · exact sum_filter_lt_castSucc i fun t ↦
                  ((snocNat k' (n - N') t : ℝ) +
                    ((snocNat k' (n - N') t : ℝ) - (m t : ℝ)) * (s - 1))
              · simp [m']
          · refine rookWeightSum_jPrimeBoard_congr' (by simp) ?_ s q (by simp [m'])
            symm
            trans ∑ t ∈ Finset.univ.filter (· < i),
                ((snocNat k' (n - N') t.castSucc : ℝ) + 1 +
                  ((snocNat k' (n - N') t.castSucc : ℝ) - (m t.castSucc : ℝ)) * (s - 1))
            · exact sum_filter_lt_castSucc i fun t ↦
                ((snocNat k' (n - N') t : ℝ) + 1 +
                  ((snocNat k' (n - N') t : ℝ) - (m t : ℝ)) * (s - 1))
            · simp [m']
        · simp only [Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          congr 1
          · rw [sum_filter_lt_last]
            simp only [snocNat_castSucc]
            congr 1
            have hexp :
                ((N' + p : ℕ) : ℝ) + (((N' + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1) =
                  (p : ℝ) + ∑ t : Fin (p + 1),
                    ((k' t : ℝ) + ((k' t : ℝ) - (m' t : ℝ)) * (s - 1)) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumN]
              change ((N' + p : ℕ) : ℝ) +
                  (((N' + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1) =
                (p : ℝ) + ((N' : ℝ) + ((N' : ℝ) - (∑ t : Fin (p + 1), (m' t : ℝ))) * (s - 1))
              rw [hsumM]
              push_cast
              ring
            exact hexp
          · refine rookWeightSum_jPrimeBoard_congr' (by simp) ?_ s q (by simp [ml])
            rw [sum_filter_lt_last]
            simp only [snocNat_castSucc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, hsumN]
            change ((N' + p : ℕ) : ℝ) + 1 +
                (((N' + p : ℕ) : ℝ) - ((M' + p : ℕ) : ℝ)) * (s - 1) =
              (N' : ℝ) + ((p + 1 : ℕ) : ℝ) +
                ((N' : ℝ) - (∑ t : Fin (p + 1), (m' t : ℝ))) * (s - 1)
            rw [hsumM]
            push_cast
            ring

/-- Repaired multi-group partition Proposition 8, Part 2 (`main.tex:316, 318`): splits
$S_{s,q}[n + j - 1, \sum_{i} m_i + j - 1]$ across $j \ge 1$ groups of sizes
$k_0 + \dots + k_{j-1} = n$ ($m_i \le k_i$), incorporating the repaired per-separator height
contribution $i - 1$ inside the product. -/
theorem genStirling_pivot_sum_eq_prod {j : ℕ} (hj : 1 ≤ j) (n : ℕ) (m : Fin j → ℕ)
    (s : ℝ) {q : ℝ} (hq : 0 < q) :
    genStirling s q (n + j - 1) ((∑ i : Fin j, m i) + j - 1) =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin j ↦ Finset.Iic n).filter
          (fun k ↦ (∑ i : Fin j, k i = n) ∧ ∀ i : Fin j, m i ≤ k i),
        ∏ i : Fin j,
          (if i.1 = 0 then 1
           else q ^ (((i.1 - 1 : ℕ) : ℝ) + ∑ t ∈ Finset.univ.filter (· < i),
             ((k t : ℝ) + ((k t : ℝ) - (m t : ℝ)) * (s - 1)))) *
            rookWeightSum
              (jPrimeBoard (k i)
                (∑ t ∈ Finset.univ.filter (· < i),
                  ((k t : ℝ) + 1 + ((k t : ℝ) - (m t : ℝ)) * (s - 1))))
              (defaultRule (jPrimeBoard_height_mono _ _)) s q (k i - m i) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact genStirling_pivot_sum_eq_prod_succ p n m s hq

/-- Arbitrary-rule variant of `genStirling_pivot_sum_eq_prod` (`main.tex:316, 318`). -/
theorem genStirling_pivot_sum_eq_prod_rule {j : ℕ} (hj : 1 ≤ j) (n : ℕ) (m : Fin j → ℕ)
    (s : ℝ) {q : ℝ} (hq : 0 < q)
    (R : (k : Fin j → ℕ) → ∀ i : Fin j,
      RookRule (jPrimeBoard (k i)
        (∑ t ∈ Finset.univ.filter (· < i),
          ((k t : ℝ) + 1 + ((k t : ℝ) - (m t : ℝ)) * (s - 1)))).height) :
    genStirling s q (n + j - 1) ((∑ i : Fin j, m i) + j - 1) =
      ∑ k ∈ (Fintype.piFinset fun _ : Fin j ↦ Finset.Iic n).filter
          (fun k ↦ (∑ i : Fin j, k i = n) ∧ ∀ i : Fin j, m i ≤ k i),
        ∏ i : Fin j,
          (if i.1 = 0 then 1
           else q ^ (((i.1 - 1 : ℕ) : ℝ) + ∑ t ∈ Finset.univ.filter (· < i),
             ((k t : ℝ) + ((k t : ℝ) - (m t : ℝ)) * (s - 1)))) *
            rookWeightSum
              (jPrimeBoard (k i)
                (∑ t ∈ Finset.univ.filter (· < i),
                  ((k t : ℝ) + 1 + ((k t : ℝ) - (m t : ℝ)) * (s - 1))))
              (R k i) s q (k i - m i) := by
  rw [genStirling_pivot_sum_eq_prod hj n m s hq]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  exact rookWeightSum_rule_eq _ _ (R k i) s hq _

/-! ### Mező's `(\alpha, \beta, \rho) = (0, 1, \rho)` specialization (`main.tex:393`) -/

/-- Mező's special case $(\alpha, \beta, \rho) = (0, 1, \rho)$ of `rwBellPoly_add_one`
(Corollary 11, Eq. (13), `main.tex:393`). -/
theorem rwBellPoly_add_mezo_zero_one (ρ : ℝ) (n m : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + m + 1), hsuShiueS1 0 1 ρ (n + m) k * x ^ k) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        hsuShiueS1 0 1 ρ m j * (n.choose r : ℝ) *
          (∑ k ∈ Finset.range (r + 1), (r.stirlingSecond k : ℝ) * x ^ k) * x ^ j *
          ((j : ℝ) + ρ) ^ (n - r) := by
  have h := rwBellPoly_add_one 0 1 ρ n m x
  rw [h]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum :
      (∑ k ∈ Finset.range (r + 1), hsuShiueS1 0 1 0 r k * x ^ k) =
        ∑ k ∈ Finset.range (r + 1), (r.stirlingSecond k : ℝ) * x ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hsuShiueS1_zero_one_zero]
  have hprod :
      (∏ i ∈ Finset.range (n - r), ((1 : ℝ) * (j : ℝ) + ρ - 0 * ((m : ℝ) + (i : ℝ)))) =
        ((j : ℝ) + ρ) ^ (n - r) := by
    simp only [one_mul, zero_mul, sub_zero, Finset.prod_const, Finset.card_range]
  rw [hsum, hprod]

end

end Papers.arxiv_1410_0742
