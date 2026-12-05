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

public import Papers.arxiv_1407_3343.GeneralizedDobinsky

import Mathlib.Tactic

/-!
# Real-Parameter Lagrange, Explicit Stirling, and Generalized Dobinsky Extensions

This module extends the remaining Section 2--4 explicit formulas and generalized Bell definitions
to real parameters $s \in \mathbb{R}$ ($0 < q$), following Sections 2--5 of Corcino, Celeste, and
Gonzales (`arXiv:1407.3343v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1407_3343.pairwise_qIntReal_mul_of_ne`,
  `Papers.arxiv_1407_3343.realGenQStirlingSecond_eq_sum_lagrange`,
  `Papers.arxiv_1407_3343.genQStirlingSecond_eq_sum_lagrange_real`: distinctness of real
  $q$-integer nodes when `0 < q` and `s ≠ 1`, and the Lagrange interpolation formulas for
  `realGenQStirlingSecond` and `genQStirlingSecond`.
- `Papers.arxiv_1407_3343.realWordGenQStirling_eq_sum_wordOmegaReal`,
  `Papers.arxiv_1407_3343.realGenQStirlingSecond_secexp_real`,
  `Papers.arxiv_1407_3343.realGenQStirlingSecond_zero_real_eq_sum`: real-parameter explicit
  alternating-sum formulas (Theorem 12 and Corollary 13).
- `Papers.arxiv_1407_3343.realGenQBellPoly`, `Papers.arxiv_1407_3343.realGenQBell`,
  `Papers.arxiv_1407_3343.realWordGenQBellPoly`, `Papers.arxiv_1407_3343.realWordGenQBell`:
  real-parameter generalized $q$-Bell polynomials and numbers, specializations, and agreement with
  the natural-parameter definitions when `s : ℕ` and `0 < q`.
- `Papers.arxiv_1407_3343.realWordGenQBellPoly_eq_tsum_mul_real`,
  `Papers.arxiv_1407_3343.realGenQBellPoly_eq_tsum_mul_real`,
  `Papers.arxiv_1407_3343.realGenQBell_eq_tsum_mul_real`: real-parameter analytic generalized
  Dobinsky identities (Corollary 14, Eq. (31)) for `s ∈ ℝ \ {1}`, `0 < q`, and `h ≠ 0`.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v1`), Section 5 (lines 544--550),
  extending Section 2 (lines 98--103), Section 3 (Theorem 12 and Corollary 13, lines 373--398),
  and Section 4 (Corollary 14, lines 402--435).

## Formalization Notes

- As in Corollary 13 (`main.tex:390-394`), the explicit formula
  `realGenQStirlingSecond_secexp_real` requires both `s ≠ 1` and `s ≠ 0` (the `s = 0` case is
  treated separately in `realGenQStirlingSecond_zero_real_eq_sum`), and as in Corollary 14
  (`main.tex:416-435`), the analytic Dobinsky formulas require `h ≠ 0`, `0 < q`, and
  `DobFirstConverges` / `DobSecondConverges`.
-/

public section

namespace Papers.arxiv_1407_3343

section RealLagrangeAndExplicitFormulas

/-- Distinctness of real $q$-integer nodes `[a * i]_p` for `i : Fin m` whenever `0 < p` and
`a ≠ 0`. -/
theorem pairwise_qIntReal_mul_of_ne {p : ℝ} (hp : 0 < p) {a : ℝ} (ha : a ≠ 0) (m : ℕ) :
    Pairwise fun i j : Fin m ↦ qIntReal p (a * (i : ℝ)) ≠ qIntReal p (a * (j : ℝ)) := by
  intro i j hij heq
  have hxy : a * (i : ℝ) ≠ a * (j : ℝ) := fun h ↦
    hij (Fin.ext (Nat.cast_injective (mul_left_cancel₀ ha h)))
  rw [qIntReal_def, qIntReal_def] at heq
  by_cases hp1 : p = 1
  · subst hp1
    simp only [↓reduceIte] at heq
    exact hxy heq
  · simp only [hp1, ↓reduceIte] at heq
    have hpow : p ^ (a * (i : ℝ)) = p ^ (a * (j : ℝ)) := by
      have hp_sub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
      have hdiv := congrArg (· * (p - 1)) heq
      simp only [div_mul_cancel₀ _ hp_sub] at hdiv
      linarith
    have hlog := congrArg Real.log hpow
    rw [Real.log_rpow hp, Real.log_rpow hp] at hlog
    have hlog_ne : Real.log p ≠ 0 := by
      intro h0
      rcases Real.log_eq_zero.mp h0 with hp0 | hp1' | hpm1
      · exact hp.ne' hp0
      · exact hp1 hp1'
      · linarith
    exact hxy (mul_right_cancel₀ hlog_ne hlog)

/-- Real-parameter Lagrange interpolation formula for `realGenQStirlingSecond s h q n k` when
`s ≠ 1` and `0 < q`:
$$S_{s,h,q}[n, k] = h^{n - k} q^{s\binom{n}{2} - (s - 1)\binom{k}{2} - n + k}
\sum_{j = 0}^k \frac{\prod_{i = 0}^{n - 1} ([s i]_{1/q} - [(s - 1) j]_{1/q})}
{\prod_{i = 0, i \neq j}^k ([(s - 1) i]_{1/q} - [(s - 1) j]_{1/q})}.$$ -/
theorem realGenQStirlingSecond_eq_sum_lagrange {s : ℝ} (hs1 : s ≠ 1) (h : ℝ)
    {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    realGenQStirlingSecond s h q n k =
      h ^ (n - k) *
        q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ) - (n : ℝ) + (k : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          (∏ i ∈ Finset.range n,
            (qIntReal q⁻¹ (s * (i : ℝ)) - qIntReal q⁻¹ ((s - 1) * (j : ℝ)))) /
            ∏ i ∈ (Finset.range (k + 1)).erase j,
              (qIntReal q⁻¹ ((s - 1) * (i : ℝ)) - qIntReal q⁻¹ ((s - 1) * (j : ℝ))) := by
  have hqi : 0 < q⁻¹ := inv_pos.mpr hq
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hpair := pairwise_qIntReal_mul_of_ne hqi hs1' (k + 1)
  have hlag := genStirlingA_eq_sum_lagrange
    (realStirlingWeightV0 q s) (realStirlingWeightW0 q s) n k
    (fun _ _ hij heq ↦ by
      simp only [realStirlingWeightW0_apply] at heq
      exact hpair hij (neg_inj.mp heq))
  simp only [realStirlingWeightW0_apply, realStirlingWeightV0_apply, neg_add_eq_sub,
    neg_sub_neg] at hlag
  rw [← hlag]
  rcases lt_or_ge n k with hnk | hkn
  · rw [realGenQStirlingSecond_of_lt s h q hnk, genStirlingA_of_lt _ _ hnk, mul_zero]
  · have hbridge := genStirlingA_realStirlingWeight hq s h n k
    have hsmul : genStirlingA (realStirlingWeightV q s h) (realStirlingWeightW q s h) n k =
        (h * q⁻¹) ^ (n - k) *
          genStirlingA (realStirlingWeightV0 q s) (realStirlingWeightW0 q s) n k := by
      rw [realStirlingWeightV_def, realStirlingWeightW_def]
      exact genStirlingA_smul (h * q⁻¹) (realStirlingWeightV0 q s) (realStirlingWeightW0 q s) n k
    have hq_cancel : q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) *
        q ^ ((s - 1) * (k.choose 2 : ℝ) - s * (n.choose 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hq]
      simp
    have hreal := congrArg
      (fun r : ℝ ↦ q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) * r)
      (hbridge.symm.trans hsmul)
    rw [← mul_assoc, hq_cancel, one_mul] at hreal
    rw [hreal, mul_pow, ← Real.rpow_natCast q⁻¹, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le,
      Nat.cast_sub hkn]
    have hexp : q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ)) *
        q ^ (-((n : ℝ) - (k : ℝ))) =
        q ^ (s * (n.choose 2 : ℝ) - (s - 1) * (k.choose 2 : ℝ) - (n : ℝ) + (k : ℝ)) := by
      rw [← Real.rpow_add hq]
      congr 1
      ring
    linear_combination genStirlingA (realStirlingWeightV0 q s) (realStirlingWeightW0 q s) n k *
      (h ^ (n - k) * hexp)

/-- Natural-parameter Lagrange interpolation formula for `genQStirlingSecond s h q n k` over `ℝ`
when `s ≠ 1` and `0 < q`, discharging node distinctness automatically without a `Pairwise`
hypothesis. -/
theorem genQStirlingSecond_eq_sum_lagrange_real {s : ℕ} (hs1 : s ≠ 1) (h : ℝ)
    {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    genQStirlingSecond s h q n k =
      h ^ (n - k) *
        q ^ ((s : ℝ) * (n.choose 2 : ℝ) - ((s : ℝ) - 1) * (k.choose 2 : ℝ) -
          (n : ℝ) + (k : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          (∏ i ∈ Finset.range n,
            (qIntReal q⁻¹ ((s : ℝ) * (i : ℝ)) - qIntReal q⁻¹ (((s : ℝ) - 1) * (j : ℝ)))) /
            ∏ i ∈ (Finset.range (k + 1)).erase j,
              (qIntReal q⁻¹ (((s : ℝ) - 1) * (i : ℝ)) -
                qIntReal q⁻¹ (((s : ℝ) - 1) * (j : ℝ))) := by
  rw [← realGenQStirlingSecond_natCast_eq s h hq n k]
  exact realGenQStirlingSecond_eq_sum_lagrange (Nat.cast_ne_one.mpr hs1) h hq n k

/-- Unconditional real-parameter explicit alternating-sum formula for `realWordGenQStirling`
when `s ≠ 1` and `0 < q` (Theorem 12 extended to `s : ℝ`). -/
theorem realWordGenQStirling_eq_sum_wordOmegaReal (r_vec s_vec : ℕ → ℕ) (n : ℕ)
    {s : ℝ} (hs1 : s ≠ 1) (h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realWordGenQStirling r_vec s_vec n s h q k =
      (h ^ ((∑ i ∈ Finset.range n, s_vec i) - k) / realQFactorialOneSub q s k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) *
            q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
            QAnalogue.qBinom (q ^ (1 - s)) k j *
            wordOmegaReal r_vec s_vec n q s (j : ℝ) := by
  have hmain := realQFactorialOneSub_mul_realWordGenQStirling_eq_sum r_vec s_vec n hs1 h hq k
  have hfac := realQFactorialOneSub_ne_zero hq hs1 k
  rw [div_mul_eq_mul_div, eq_div_iff hfac, mul_comm]
  exact hmain

/-- Real-parameter explicit alternating-sum formula for `realGenQStirlingSecond` when `s ≠ 1`,
`s ≠ 0`, and `0 < q` (Corollary 13 extended to `s : ℝ`). -/
theorem realGenQStirlingSecond_secexp_real {s : ℝ} (hs1 : s ≠ 1) (hs0 : s ≠ 0)
    (h : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    realGenQStirlingSecond s h q n k =
      (h ^ (n - k) * qIntReal q s ^ n /
          (QAnalogue.qFactorial (q ^ (1 - s)) k * qIntReal q (1 - s) ^ k)) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) *
            q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
            QAnalogue.qBinom (q ^ (1 - s)) k j *
            ∏ t ∈ Finset.range n,
              qIntReal (q ^ s) (((j : ℝ) / s) + (t + 1 : ℝ) - (j : ℝ) - 1) := by
  have hmain := realWordGenQStirling_eq_sum_wordOmegaReal (fun _ ↦ 1) (fun _ ↦ 1) n hs1 h hq k
  simp only [realWordGenQStirling_ones_eq, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one] at hmain
  rw [hmain, realQFactorialOneSub_eq_rpow_mul_qFactorial hq s k]
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have homega : ∀ j : ℕ, wordOmegaReal (fun _ ↦ 1) (fun _ ↦ 1) n q s (j : ℝ) =
      qIntReal q s ^ n *
        ∏ t ∈ Finset.range n,
          qIntReal (q ^ s) (((j : ℝ) / s) + (t + 1 : ℝ) - (j : ℝ) - 1) := by
    intro j
    rw [wordOmegaReal_apply]
    simp only [Nat.cast_one]
    calc (∏ t ∈ Finset.range n,
          qFallingRealOneSub q s
            ((j : ℝ) - (∑ _i ∈ Finset.range t, (1 : ℝ)) +
              (∑ _i ∈ Finset.range t, (1 : ℝ)) / (1 - s)) 1)
        = ∏ t ∈ Finset.range n,
            (qIntReal q s *
              qIntReal (q ^ s) (((j : ℝ) / s) + (t + 1 : ℝ) - (j : ℝ) - 1)) := by
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [qFallingRealOneSub_apply, Finset.prod_range_one, ← qIntReal_mul_base hq]
          congr 1
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_zero,
            sub_zero]
          field_simp [hs0, h1s_ne]
          ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hsum_eq : (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
          QAnalogue.qBinom (q ^ (1 - s)) k j *
          wordOmegaReal (fun _ ↦ 1) (fun _ ↦ 1) n q s (j : ℝ)) =
      qIntReal q s ^ n *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * q ^ (((k - j).choose 2 : ℝ) * (1 - s)) *
            QAnalogue.qBinom (q ^ (1 - s)) k j *
            ∏ t ∈ Finset.range n,
              qIntReal (q ^ s) (((j : ℝ) / s) + (t + 1 : ℝ) - (j : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [homega j]
    ring
  rw [hsum_eq]
  ring

/-- Explicit alternating-sum formula for `realGenQStirlingSecond 0 h q n k` when `0 < q`
(Corollary 13 at `s = 0`). -/
theorem realGenQStirlingSecond_zero_real_eq_sum (h : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    realGenQStirlingSecond 0 h q n k =
      (h ^ (n - k) / QAnalogue.qFactorial q k) *
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * q ^ ((k - j).choose 2) *
            QAnalogue.qBinom q k j * QAnalogue.qInt q j ^ n := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, realGenQStirlingSecond_natCast_eq 0 h hq n k,
    genQStirlingSecond_zero_real_eq_sum h hq n k]

end RealLagrangeAndExplicitFormulas

section RealGenQBellAndDobinsky

/-- Real-parameter generalized $q$-Bell polynomial
$B_{s, h, q}[n; x] = \sum_{k = 0}^n S_{s, h, q}[n, k] x^k$. -/
noncomputable def realGenQBellPoly (s h q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), realGenQStirlingSecond s h q n k * x ^ k

/-- Unapplied unfolding of `realGenQBellPoly`. -/
lemma realGenQBellPoly_def (s h q : ℝ) (n : ℕ) :
    realGenQBellPoly s h q n = fun x ↦
      ∑ k ∈ Finset.range (n + 1), realGenQStirlingSecond s h q n k * x ^ k := by
  rfl

/-- Pointwise evaluation of `realGenQBellPoly`. -/
lemma realGenQBellPoly_apply (s h q : ℝ) (n : ℕ) (x : ℝ) :
    realGenQBellPoly s h q n x =
      ∑ k ∈ Finset.range (n + 1), realGenQStirlingSecond s h q n k * x ^ k := by
  rfl

/-- Base evaluation `realGenQBellPoly s h q 0 x = 1`. -/
@[simp, grind =]
theorem realGenQBellPoly_zero (s h q x : ℝ) : realGenQBellPoly s h q 0 x = 1 := by
  simp [realGenQBellPoly_apply]

/-- Positive-row sum representation of `realGenQBellPoly` over `Finset.Icc 1 (n + 1)`. -/
theorem realGenQBellPoly_succ_eq_sum_Icc (s h q : ℝ) (n : ℕ) (x : ℝ) :
    realGenQBellPoly s h q (n + 1) x =
      ∑ k ∈ Finset.Icc 1 (n + 1), realGenQStirlingSecond s h q (n + 1) k * x ^ k := by
  rw [realGenQBellPoly_apply, Finset.sum_range_succ']
  simp only [realGenQStirlingSecond_succ_zero, zero_mul, add_zero]
  refine Finset.sum_nbij (· + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i,
      Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩)
    (fun _ _ _ _ h12 ↦ Nat.succ.inj h12)
    (fun k hk ↦ by
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

/-- Agreement between `realGenQBellPoly` at `s : ℕ` and `genQBellPoly` when `0 < q`. -/
theorem realGenQBellPoly_natCast_eq (s : ℕ) (h : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) (x : ℝ) :
    realGenQBellPoly (s : ℝ) h q n x = genQBellPoly s h q n x := by
  rw [realGenQBellPoly_apply, genQBellPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realGenQStirlingSecond_natCast_eq s h hq n k]

/-- Real-parameter generalized $q$-Bell number
$B_{s, h, q}[n] = B_{s, h, q}[n; 1]$. -/
noncomputable def realGenQBell (s h q : ℝ) (n : ℕ) : ℝ :=
  realGenQBellPoly s h q n 1

/-- Explicit unfolding of `realGenQBell`. -/
lemma realGenQBell_def (s h q : ℝ) (n : ℕ) :
    realGenQBell s h q n = realGenQBellPoly s h q n 1 := by
  rfl

/-- Base evaluation `realGenQBell s h q 0 = 1`. -/
@[simp, grind =]
theorem realGenQBell_zero (s h q : ℝ) : realGenQBell s h q 0 = 1 := by
  rw [realGenQBell_def, realGenQBellPoly_zero]

/-- Sum representation `realGenQBell s h q n = ∑ k ≤ n, realGenQStirlingSecond s h q n k`. -/
theorem realGenQBell_eq_sum (s h q : ℝ) (n : ℕ) :
    realGenQBell s h q n = ∑ k ∈ Finset.range (n + 1), realGenQStirlingSecond s h q n k := by
  simp [realGenQBell_def, realGenQBellPoly_apply]

/-- Positive-row sum representation of `realGenQBell` over `Finset.Icc 1 (n + 1)`. -/
theorem realGenQBell_succ_eq_sum_Icc (s h q : ℝ) (n : ℕ) :
    realGenQBell s h q (n + 1) =
      ∑ k ∈ Finset.Icc 1 (n + 1), realGenQStirlingSecond s h q (n + 1) k := by
  simpa [realGenQBell_def] using realGenQBellPoly_succ_eq_sum_Icc s h q n 1

/-- Agreement between `realGenQBell` at `s : ℕ` and `genQBell` when `0 < q`. -/
theorem realGenQBell_natCast_eq (s : ℕ) (h : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    realGenQBell (s : ℝ) h q n = genQBell s h q n := by
  rw [realGenQBell_def, realGenQBellPoly_natCast_eq s h hq n 1, genQBell_def]

/-- Real-parameter word generalized $q$-Bell polynomial
$B^{\mathbf{r}, \mathbf{s}}_{s, h, q}[x] = \sum_{k = 0}^{|\mathbf{s}|}
S^{\mathbf{r}, \mathbf{s}}_{s, h, q}[k] x^k$. -/
noncomputable def realWordGenQBellPoly (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
    realWordGenQStirling r_vec s_vec n s h q k * x ^ k

/-- Unapplied unfolding of `realWordGenQBellPoly`. -/
lemma realWordGenQBellPoly_def (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q : ℝ) :
    realWordGenQBellPoly r_vec s_vec n s h q = fun x ↦
      ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        realWordGenQStirling r_vec s_vec n s h q k * x ^ k := by
  rfl

/-- Pointwise evaluation of `realWordGenQBellPoly`. -/
lemma realWordGenQBellPoly_apply (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q x : ℝ) :
    realWordGenQBellPoly r_vec s_vec n s h q x =
      ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        realWordGenQStirling r_vec s_vec n s h q k * x ^ k := by
  rfl

/-- Base evaluation `realWordGenQBellPoly` at `n = 0`. -/
@[simp, grind =]
theorem realWordGenQBellPoly_zero (r_vec s_vec : ℕ → ℕ) (s h q x : ℝ) :
    realWordGenQBellPoly r_vec s_vec 0 s h q x = 1 := by
  rw [realWordGenQBellPoly_apply, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    realWordGenQStirling_eq_realRookNumber _ _ 0 s h q (by simp)]
  simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_zero, wordH_zero]
  let u : Unique (ColPlacement (boardOfWord [])) :=
    { default := fun c ↦ Fin.elim0 c, uniq := fun _ ↦ funext fun c ↦ Fin.elim0 c }
  rw [realRookNumber_def, realRookNumberWith_def, Finset.filter_true_of_mem (fun _ _ ↦ by
    simp [ColPlacement.numRooks_def, boardOfWord_numCols]),
    Fintype.sum_eq_single u.default fun rc hne ↦ absurd (u.uniq rc) hne]
  simp [preWeightTotalWith_def, boardOfWord_numCols]

/-- Restricted-support evaluation of `realWordGenQBellPoly` over `Finset.Icc (s_vec 0) |s|` when
`1 ≤ n`. -/
theorem realWordGenQBellPoly_eq_sum_Icc (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (s h q x : ℝ) :
    realWordGenQBellPoly r_vec s_vec n s h q x =
      ∑ k ∈ Finset.Icc (s_vec 0) (∑ i ∈ Finset.range n, s_vec i),
        realWordGenQStirling r_vec s_vec n s h q k * x ^ k := by
  rw [realWordGenQBellPoly_apply]
  symm
  refine Finset.sum_subset
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
    fun k hk hnot ↦ ?_
  have hkle : k ≤ ∑ i ∈ Finset.range n, s_vec i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hklt : k < s_vec 0 := by
    by_contra! hge
    exact hnot (Finset.mem_Icc.mpr ⟨hge, hkle⟩)
  rw [realWordGenQStirling_eq_zero_of_lt_first r_vec s_vec hn s h q hklt, zero_mul]

/-- Specialization of `realWordGenQBellPoly` at constant unit exponent vectors to
`realGenQBellPoly`. -/
@[simp, grind =]
theorem realWordGenQBellPoly_ones_eq (n : ℕ) (s h q x : ℝ) :
    realWordGenQBellPoly (fun _ ↦ 1) (fun _ ↦ 1) n s h q x = realGenQBellPoly s h q n x := by
  rw [realWordGenQBellPoly_apply, realGenQBellPoly_apply]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realWordGenQStirling_ones_eq]

/-- Agreement between `realWordGenQBellPoly` at `s : ℕ` and `wordGenQBellPoly` when `0 < q`. -/
theorem realWordGenQBellPoly_natCast_eq (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h : ℝ)
    {q : ℝ} (hq : 0 < q) (x : ℝ) :
    realWordGenQBellPoly r_vec s_vec n (s : ℝ) h q x =
      wordGenQBellPoly r_vec s_vec n s h q x := by
  rw [realWordGenQBellPoly_apply, wordGenQBellPoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realWordGenQStirling_natCast_eq r_vec s_vec n s h hq k]

/-- Real-parameter word generalized $q$-Bell number
$B^{\mathbf{r}, \mathbf{s}}_{s, h, q} = B^{\mathbf{r}, \mathbf{s}}_{s, h, q}[1]$. -/
noncomputable def realWordGenQBell (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q : ℝ) : ℝ :=
  realWordGenQBellPoly r_vec s_vec n s h q 1

/-- Explicit unfolding of `realWordGenQBell`. -/
lemma realWordGenQBell_def (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q : ℝ) :
    realWordGenQBell r_vec s_vec n s h q = realWordGenQBellPoly r_vec s_vec n s h q 1 := by
  rfl

/-- Base evaluation of `realWordGenQBell` at `n = 0`. -/
@[simp, grind =]
theorem realWordGenQBell_zero (r_vec s_vec : ℕ → ℕ) (s h q : ℝ) :
    realWordGenQBell r_vec s_vec 0 s h q = 1 := by
  rw [realWordGenQBell_def, realWordGenQBellPoly_zero]

/-- Sum representation of `realWordGenQBell`. -/
theorem realWordGenQBell_eq_sum (r_vec s_vec : ℕ → ℕ) (n : ℕ) (s h q : ℝ) :
    realWordGenQBell r_vec s_vec n s h q =
      ∑ k ∈ Finset.range ((∑ i ∈ Finset.range n, s_vec i) + 1),
        realWordGenQStirling r_vec s_vec n s h q k := by
  simp [realWordGenQBell_def, realWordGenQBellPoly_apply]

/-- Restricted-support evaluation of `realWordGenQBell` over `Finset.Icc (s_vec 0) |s|` when
`1 ≤ n`. -/
theorem realWordGenQBell_eq_sum_Icc (r_vec s_vec : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (s h q : ℝ) :
    realWordGenQBell r_vec s_vec n s h q =
      ∑ k ∈ Finset.Icc (s_vec 0) (∑ i ∈ Finset.range n, s_vec i),
        realWordGenQStirling r_vec s_vec n s h q k := by
  simpa [realWordGenQBell_def] using realWordGenQBellPoly_eq_sum_Icc r_vec s_vec hn s h q 1

/-- Specialization of `realWordGenQBell` at constant unit exponent vectors to `realGenQBell`. -/
@[simp, grind =]
theorem realWordGenQBell_ones_eq (n : ℕ) (s h q : ℝ) :
    realWordGenQBell (fun _ ↦ 1) (fun _ ↦ 1) n s h q = realGenQBell s h q n := by
  rw [realWordGenQBell_def, realWordGenQBellPoly_ones_eq, realGenQBell_def]

/-- Agreement between `realWordGenQBell` at `s : ℕ` and `wordGenQBell` when `0 < q`. -/
theorem realWordGenQBell_natCast_eq (r_vec s_vec : ℕ → ℕ) (n s : ℕ) (h : ℝ)
    {q : ℝ} (hq : 0 < q) :
    realWordGenQBell r_vec s_vec n (s : ℝ) h q = wordGenQBell r_vec s_vec n s h q := by
  rw [realWordGenQBell_def, realWordGenQBellPoly_natCast_eq r_vec s_vec n s h hq 1,
    wordGenQBell_def]

/-- Analytic generalized Dobinsky-type formula over `ℝ` (Corollary 14, Eq. (31)) for
`realWordGenQBellPoly` and arbitrary real parameter `s ≠ 1`, `0 < q`, `h ≠ 0`, under
`DobFirstConverges` and `DobSecondConverges`. -/
theorem realWordGenQBellPoly_eq_tsum_mul_real (r_vec s_vec : ℕ → ℕ) (n : ℕ) {s h q : ℝ}
    (hq : 0 < q) (hs1 : s ≠ 1) (hh : h ≠ 0) (x : ℝ)
    (hconv1 : DobFirstConverges s h q x) (hconv2 : DobSecondConverges s h q x) :
    realWordGenQBellPoly r_vec s_vec n s h q x =
      (∑' j : ℕ, dobFirstTermReal (∑ i ∈ Finset.range n, s_vec i) s h q x j) *
        (∑' j : ℕ, dobSecondTermReal r_vec s_vec n s h q x j) := by
  rw [realWordGenQBellPoly_apply]
  exact (tsum_dobFirstTermReal_mul_dobSecondTermReal r_vec s_vec n hq hs1 hh x hconv1 hconv2).symm

/-- Analytic generalized Dobinsky-type formula over `ℝ` (Corollary 14, Eq. (31)) for
`realWordGenQBell` (`x = 1`, `s ≠ 1`, `0 < q`, `h ≠ 0`). -/
theorem realWordGenQBell_eq_tsum_mul_real (r_vec s_vec : ℕ → ℕ) (n : ℕ) {s h q : ℝ}
    (hq : 0 < q) (hs1 : s ≠ 1) (hh : h ≠ 0)
    (hconv1 : DobFirstConverges s h q 1) (hconv2 : DobSecondConverges s h q 1) :
    realWordGenQBell r_vec s_vec n s h q =
      (∑' j : ℕ, dobFirstTermReal (∑ i ∈ Finset.range n, s_vec i) s h q 1 j) *
        (∑' j : ℕ, dobSecondTermReal r_vec s_vec n s h q 1 j) := by
  rw [realWordGenQBell_def]
  exact realWordGenQBellPoly_eq_tsum_mul_real r_vec s_vec n hq hs1 hh 1 hconv1 hconv2

/-- Analytic generalized Dobinsky-type formula over `ℝ` (Corollary 14) for
`realGenQBellPoly` and arbitrary real parameter `s ≠ 1`, `0 < q`, `h ≠ 0`. -/
theorem realGenQBellPoly_eq_tsum_mul_real {s h q : ℝ} (hq : 0 < q) (hs1 : s ≠ 1) (hh : h ≠ 0)
    (n : ℕ) (x : ℝ) (hconv1 : DobFirstConverges s h q x) (hconv2 : DobSecondConverges s h q x) :
    realGenQBellPoly s h q n x =
      (∑' j : ℕ, dobFirstTermReal n s h q x j) *
        (∑' j : ℕ, dobSecondTermReal (fun _ ↦ 1) (fun _ ↦ 1) n s h q x j) := by
  have hsum : (∑ _i ∈ Finset.range n, (1 : ℕ)) = n := by simp
  have h := realWordGenQBellPoly_eq_tsum_mul_real (fun _ ↦ 1) (fun _ ↦ 1) n hq hs1 hh x
    hconv1 hconv2
  simpa only [realWordGenQBellPoly_ones_eq, hsum] using h

/-- Analytic generalized Dobinsky-type formula over `ℝ` for `realGenQBell` (`x = 1`, `s ≠ 1`,
`0 < q`, `h ≠ 0`). -/
theorem realGenQBell_eq_tsum_mul_real {s h q : ℝ} (hq : 0 < q) (hs1 : s ≠ 1) (hh : h ≠ 0)
    (n : ℕ) (hconv1 : DobFirstConverges s h q 1) (hconv2 : DobSecondConverges s h q 1) :
    realGenQBell s h q n =
      (∑' j : ℕ, dobFirstTermReal n s h q 1 j) *
        (∑' j : ℕ, dobSecondTermReal (fun _ ↦ 1) (fun _ ↦ 1) n s h q 1 j) :=
  realGenQBellPoly_eq_tsum_mul_real hq hs1 hh n 1 hconv1 hconv2

end RealGenQBellAndDobinsky

end Papers.arxiv_1407_3343

end
