
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed M. Alaa, Omar A. Nasr, "Globally
   Optimal Cooperation in Dense Cognitive Radio Networks", arXiv:1402.6243,
   https://arxiv.org/abs/1402.6243. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1402_6243.IncompleteBetaFusion
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Counterexamples for Section 3

This module formalizes compiling Lean counterexamples on the exact probability and special-function
carriers of `SystemModel` and `IncompleteBetaFusion` for two mathematical discrepancies in
Section 3 of Ahmed M. Alaa and Omar A. Nasr, *Globally Optimal Cooperation in Dense Cognitive
Radio Networks* (`arXiv:1402.6243v1`):

1. **Equations (17)–(18) (`template.tex:251-328`)**:
   - `Papers.«arxiv-1402.6243».ascPochhammer_sub_nat_neg_of_odd`: for `1 ≤ n < N` and odd
     `1 ≤ k ≤ N - n`, the rising factorial `(n - N)_k` (`F₁(n, k)` in Equation (18)) is strictly
     negative, so `ln(F₁(n, k))` in the log-concavity argument (`template.tex:277`) is evaluated
     at a negative real number.
   - `Papers.«arxiv-1402.6243».not_logConcave_reducedDetectionObj_counterexample`: for `M = 20`
     samples, `N = 8` secondary users, Rayleigh average SNR `γ̄ = 1`, and false-alarm target
     `α = 10⁻⁵`, the reduced 1D objective `Q_d(n)` satisfies `Q_d(2) < Q_d(1)` and
     `Q_d(2) < Q_d(3)` (a strict local minimum at `n = 2`), so `Q_d(2)^2 < Q_d(1) Q_d(3)` and
     `-ln Q_d(n)` violates midpoint convexity at `(n₁, n₂, n₃) = (1, 2, 3)`.

2. **Algorithm 1 (`template.tex:330-362`)**:
   - `Papers.«arxiv-1402.6243».algorithm1_initial_half_not_int`: for odd `N`, the initial voting
     threshold `N / 2` is not an integer.
   - `Papers.«arxiv-1402.6243».algorithm1_step_not_int_of_large_iter`: for `1 ≤ N` and `N < 2^i`,
     the step size `N / 2^i` is not an integer.
-/

public section

noncomputable section

open Real Set Finset

namespace Papers.arxiv_1402_6243

/-! ### Counterexample 1a: Sign of the Rising Factorial `(n - N)_k` in Equation (18) -/

/-- For `1 ≤ n < N` and odd `1 ≤ k ≤ N - n`, the rising factorial `(n - N)_k` (`F₁(n, k)` in
Equation (18), `template.tex:271`) is strictly negative. Consequently, `ln(F₁(n, k))` in
`template.tex:277` is evaluated at a negative real number and `F₁(n, k)` is neither positive nor
log-concave in `n`. -/
theorem ascPochhammer_sub_nat_neg_of_odd {N n k : ℕ} (_hn : 1 ≤ n) (hnN : n < N)
    (_hk : 1 ≤ k) (hkN : k ≤ N - n) (hodd : Odd k) :
    (ascPochhammer ℝ k).eval ((n : ℝ) - (N : ℝ)) < 0 := by
  rcases hodd with ⟨m, rfl⟩
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, ascPochhammer_one, Polynomial.eval_X]
    have hlt : (n : ℝ) < (N : ℝ) := Nat.cast_lt.2 hnN
    linarith
  | succ m ih =>
    have hkN' : 2 * m + 1 ≤ N - n := by omega
    have hih : (ascPochhammer ℝ (2 * m + 1)).eval ((n : ℝ) - (N : ℝ)) < 0 := ih (by omega) hkN'
    have hstep1 : (ascPochhammer ℝ (2 * m + 2)).eval ((n : ℝ) - (N : ℝ)) =
        (ascPochhammer ℝ (2 * m + 1)).eval ((n : ℝ) - (N : ℝ)) *
          ((n : ℝ) - (N : ℝ) + ((2 * m + 1 : ℕ) : ℝ)) :=
      ascPochhammer_succ_eval (2 * m + 1) ((n : ℝ) - (N : ℝ))
    have hstep2 : (ascPochhammer ℝ (2 * (m + 1) + 1)).eval ((n : ℝ) - (N : ℝ)) =
        (ascPochhammer ℝ (2 * m + 2)).eval ((n : ℝ) - (N : ℝ)) *
          ((n : ℝ) - (N : ℝ) + ((2 * m + 2 : ℕ) : ℝ)) := by
      have heq : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      rw [heq]
      exact ascPochhammer_succ_eval (2 * m + 2) ((n : ℝ) - (N : ℝ))
    have hlt1 : (n : ℝ) - (N : ℝ) + ((2 * m + 1 : ℕ) : ℝ) < 0 := by
      have hnat : n + (2 * m + 1) < N := by omega
      have hcast : (n : ℝ) + ((2 * m + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hnat
      linarith
    have hlt2 : (n : ℝ) - (N : ℝ) + ((2 * m + 2 : ℕ) : ℝ) < 0 := by
      have hnat : n + (2 * m + 2) < N := by omega
      have hcast : (n : ℝ) + ((2 * m + 2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hstep2, hstep1]
    have hpos : 0 < (ascPochhammer ℝ (2 * m + 2)).eval ((n : ℝ) - (N : ℝ)) := by
      rw [hstep1]
      exact mul_pos_of_neg_of_neg hih hlt1
    rw [← hstep1]
    exact mul_neg_of_pos_of_neg hpos hlt2

/-! ### Counterexample 1b: Non-Log-Concavity of `Q_d(n)` (`template.tex:251-288`) -/

private def expPoly10 (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 10, y ^ k / (k.factorial : ℝ)

private def expLower64 (x : ℝ) : ℝ :=
  (expPoly10 (x / 64)) ^ 64

private def expUpper64 (x : ℝ) : ℝ :=
  (expPoly10 (x / 64) + (x / 64) ^ 10 * 11 / ((Nat.factorial 10 : ℝ) * 10)) ^ 64

private lemma expPoly10_pos {y : ℝ} (hy : 0 ≤ y) : 0 < expPoly10 y := by
  unfold expPoly10
  rw [Finset.sum_range_succ']
  have htail : 0 ≤ ∑ k ∈ Finset.range 9, y ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

private lemma expLower64_pos {x : ℝ} (hx : 0 ≤ x) : 0 < expLower64 x :=
  pow_pos (expPoly10_pos (div_nonneg hx (by norm_num))) 64

private lemma expLower64_le_exp {x : ℝ} (hx0 : 0 ≤ x) :
    expLower64 x ≤ Real.exp x := by
  have hy0 : 0 ≤ x / 64 := div_nonneg hx0 (by norm_num)
  have h1 : expPoly10 (x / 64) ≤ Real.exp (x / 64) :=
    Real.sum_le_exp_of_nonneg hy0 10
  have hpow : (expPoly10 (x / 64)) ^ 64 ≤ (Real.exp (x / 64)) ^ 64 :=
    pow_le_pow_left₀ (expPoly10_pos hy0).le h1 64
  have hexp : (Real.exp (x / 64)) ^ 64 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hexp] at hpow

private lemma exp_le_expUpper64 {x : ℝ} (hx0 : 0 ≤ x) (hx64 : x ≤ 64) :
    Real.exp x ≤ expUpper64 x := by
  have hy0 : 0 ≤ x / 64 := div_nonneg hx0 (by norm_num)
  have hy1 : x / 64 ≤ 1 := by linarith
  have h1 : Real.exp (x / 64) ≤
      expPoly10 (x / 64) + (x / 64) ^ 10 * (10 + 1) / ((Nat.factorial 10 : ℝ) * 10) :=
    Real.exp_bound' hy0 hy1 (by decide)
  have h1' : Real.exp (x / 64) ≤
      expPoly10 (x / 64) + (x / 64) ^ 10 * 11 / ((Nat.factorial 10 : ℝ) * 10) := by
    linarith
  have hpow : (Real.exp (x / 64)) ^ 64 ≤
      (expPoly10 (x / 64) + (x / 64) ^ 10 * 11 / ((Nat.factorial 10 : ℝ) * 10)) ^ 64 :=
    pow_le_pow_left₀ (Real.exp_nonneg _) h1' 64
  have hexp : (Real.exp (x / 64)) ^ 64 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hexp] at hpow

private lemma exp_neg_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx64 : x ≤ 64) :
    (expUpper64 x)⁻¹ ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ (expLower64 x)⁻¹ := by
  rw [Real.exp_neg]
  exact ⟨inv_anti₀ (Real.exp_pos x) (exp_le_expUpper64 hx0 hx64),
    inv_anti₀ (expLower64_pos hx0) (expLower64_le_exp hx0)⟩

private def gammaPoly (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, t ^ j / (j.factorial : ℝ)

private lemma gammaPoly_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gammaPoly m t :=
  Finset.sum_nonneg fun j _ ↦ by positivity

private lemma regularizedUpperGamma_nat_bounds {m : ℕ} (hm : m ≠ 0) {t : ℝ}
    (ht0 : 0 < t) (ht64 : t ≤ 64) :
    (expUpper64 t)⁻¹ * gammaPoly m t ≤ Real.regularizedUpperGamma (m : ℝ) t ∧
      Real.regularizedUpperGamma (m : ℝ) t ≤ (expLower64 t)⁻¹ * gammaPoly m t := by
  rw [Real.regularizedUpperGamma_natCast hm ht0.le]
  obtain ⟨hlo, hhi⟩ := exp_neg_bounds ht0.le ht64
  have hp : 0 ≤ gammaPoly m t := gammaPoly_nonneg m ht0.le
  exact ⟨mul_le_mul_of_nonneg_right hlo hp, mul_le_mul_of_nonneg_right hhi hp⟩

private lemma localFalseAlarmProb_20_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam128 : lam ≤ 128) :
    (expUpper64 (lam / 2))⁻¹ * gammaPoly 10 (lam / 2) ≤ localFalseAlarmProb 20 lam ∧
      localFalseAlarmProb 20 lam ≤ (expLower64 (lam / 2))⁻¹ * gammaPoly 10 (lam / 2) := by
  have h20 : ((20 : ℕ) : ℝ) / 2 = ((10 : ℕ) : ℝ) := by norm_num
  rw [localFalseAlarmProb_def, h20]
  exact regularizedUpperGamma_nat_bounds (by decide) (half_pos hlam0) (by linarith)

private lemma avgLocalDetectionProb_20_1_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    avgLocalDetectionProb 20 lam 1 =
      Real.regularizedUpperGamma 9 (lam / 2) +
        512 * Real.exp (-(lam / 4)) * (1 - Real.regularizedUpperGamma 9 (lam / 4)) := by
  have h20 : (20 : ℕ) = 2 * (9 + 1) := rfl
  rw [h20, avgLocalDetectionProb_two_mul_succ (m := 9) (by decide) hlam zero_lt_one]
  have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
  have hc : (1 + 1 / (1 : ℝ)) ^ 9 = 512 := by norm_num
  have ha1 : -(lam / (2 * (1 + (1 : ℝ)))) = -(lam / 4) := by ring
  have ha2 : lam * 1 / (2 * (1 + (1 : ℝ))) = lam / 4 := by ring
  rw [h9, hc, ha1, ha2, Real.regularizedUpperGamma_eq_one_sub (by norm_num : (0 : ℝ) < 9) (lam / 4)]
  ring

private lemma avgLocalDetectionProb_20_1_bounds {lam : ℝ} (hlam0 : 0 < lam) (hlam128 : lam ≤ 128) :
    (expUpper64 (lam / 2))⁻¹ * gammaPoly 9 (lam / 2) +
        512 * (expUpper64 (lam / 4))⁻¹ *
          (1 - (expLower64 (lam / 4))⁻¹ * gammaPoly 9 (lam / 4)) ≤
      avgLocalDetectionProb 20 lam 1 ∧
    avgLocalDetectionProb 20 lam 1 ≤
      (expLower64 (lam / 2))⁻¹ * gammaPoly 9 (lam / 2) +
        512 * (expLower64 (lam / 4))⁻¹ *
          (1 - (expUpper64 (lam / 4))⁻¹ * gammaPoly 9 (lam / 4)) := by
  rw [avgLocalDetectionProb_20_1_eq hlam0.le]
  have h9 : (9 : ℝ) = ((9 : ℕ) : ℝ) := by norm_num
  rw [h9]
  obtain ⟨hq2_lo, hq2_hi⟩ :=
    regularizedUpperGamma_nat_bounds (m := 9) (by decide) (half_pos hlam0) (by linarith)
  obtain ⟨hq4_lo, hq4_hi⟩ :=
    regularizedUpperGamma_nat_bounds (m := 9) (t := lam / 4) (by decide)
      (by positivity) (by linarith)
  obtain ⟨he4_lo, he4_hi⟩ :=
    exp_neg_bounds (by positivity : 0 ≤ lam / 4) (by linarith)
  have hq4_le1 : Real.regularizedUpperGamma ((9 : ℕ) : ℝ) (lam / 4) ≤ 1 :=
    Real.regularizedUpperGamma_le_one _ _
  have he4_lo_nonneg : 0 ≤ (expUpper64 (lam / 4))⁻¹ := by
    have hpos : 0 < expUpper64 (lam / 4) := by
      have h1 : 0 < Real.exp (lam / 4) := Real.exp_pos _
      linarith [exp_le_expUpper64 (by positivity : 0 ≤ lam / 4) (by linarith)]
    exact inv_nonneg.2 hpos.le
  have h1_sub_real_nonneg : 0 ≤ 1 - Real.regularizedUpperGamma ((9 : ℕ) : ℝ) (lam / 4) := by
    linarith
  refine ⟨?_, ?_⟩
  · have hm1 : 512 * (expUpper64 (lam / 4))⁻¹ *
        (1 - (expLower64 (lam / 4))⁻¹ * gammaPoly 9 (lam / 4)) ≤
        512 * Real.exp (-(lam / 4)) *
          (1 - Real.regularizedUpperGamma ((9 : ℕ) : ℝ) (lam / 4)) := by
      calc 512 * (expUpper64 (lam / 4))⁻¹ *
            (1 - (expLower64 (lam / 4))⁻¹ * gammaPoly 9 (lam / 4))
          ≤ 512 * (expUpper64 (lam / 4))⁻¹ *
              (1 - Real.regularizedUpperGamma ((9 : ℕ) : ℝ) (lam / 4)) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) he4_lo_nonneg)
        _ ≤ 512 * Real.exp (-(lam / 4)) *
              (1 - Real.regularizedUpperGamma ((9 : ℕ) : ℝ) (lam / 4)) :=
            mul_le_mul_of_nonneg_right (by linarith) h1_sub_real_nonneg
    linarith
  · have hm2 : 512 * Real.exp (-(lam / 4)) *
        (1 - Real.regularizedUpperGamma ((9 : ℕ) : ℝ) (lam / 4)) ≤
        512 * (expLower64 (lam / 4))⁻¹ *
          (1 - (expUpper64 (lam / 4))⁻¹ * gammaPoly 9 (lam / 4)) := by
      calc 512 * Real.exp (-(lam / 4)) *
            (1 - Real.regularizedUpperGamma ((9 : ℕ) : ℝ) (lam / 4))
          ≤ 512 * (expLower64 (lam / 4))⁻¹ *
              (1 - Real.regularizedUpperGamma ((9 : ℕ) : ℝ) (lam / 4)) :=
            mul_le_mul_of_nonneg_right (by linarith) h1_sub_real_nonneg
        _ ≤ 512 * (expLower64 (lam / 4))⁻¹ *
              (1 - (expUpper64 (lam / 4))⁻¹ * gammaPoly 9 (lam / 4)) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg (by norm_num) (le_trans (Real.exp_nonneg _) he4_hi))
    linarith

private def binomTail8 (n : ℕ) (p : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc n 8, (Nat.choose 8 l : ℝ) * p ^ l * (1 - p) ^ (8 - l)

private lemma regularizedIncompleteBeta_8_eq_binomTail8 (n : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    TauCeti.regularizedIncompleteBeta (n : ℝ) ((8 : ℝ) - (n : ℝ) + 1) p =
      binomTail8 n p := by
  let u : unitInterval := ⟨p, hp0, hp1⟩
  simpa [binomTail8, u] using
    (TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
      (m := n) (n := 8) u).symm

private lemma globalFalseAlarmProb_8_20_ge_of_le {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    {lam p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≤ localFalseAlarmProb 20 lam) :
    binomTail8 n p ≤ globalFalseAlarmProb 8 20 n lam := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hb : (0 : ℝ) < (8 : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
    linarith
  rw [globalFalseAlarmProb_eq_regularizedIncompleteBeta,
    ← regularizedIncompleteBeta_8_eq_binomTail8 n hp0 hp1]
  exact (TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb).monotoneOn
    ⟨hp0, hp1⟩ ⟨localFalseAlarmProb_nonneg 20 lam, localFalseAlarmProb_le_one 20 lam⟩ hp

private lemma globalFalseAlarmProb_8_20_le_of_ge {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    {lam p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : localFalseAlarmProb 20 lam ≤ p) :
    globalFalseAlarmProb 8 20 n lam ≤ binomTail8 n p := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hb : (0 : ℝ) < (8 : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
    linarith
  rw [globalFalseAlarmProb_eq_regularizedIncompleteBeta,
    ← regularizedIncompleteBeta_8_eq_binomTail8 n hp0 hp1]
  exact (TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb).monotoneOn
    ⟨localFalseAlarmProb_nonneg 20 lam, localFalseAlarmProb_le_one 20 lam⟩ ⟨hp0, hp1⟩ hp

private lemma globalDetectionProb_8_20_ge_of_le {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    {lam p : ℝ} (hlam : 0 < lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≤ avgLocalDetectionProb 20 lam 1) :
    binomTail8 n p ≤ globalDetectionProb 8 20 n lam 1 := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hb : (0 : ℝ) < (8 : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
    linarith
  rw [globalDetectionProb_eq_regularizedIncompleteBeta 8 (by decide) n hlam zero_lt_one,
    ← regularizedIncompleteBeta_8_eq_binomTail8 n hp0 hp1]
  exact (TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb).monotoneOn
    ⟨hp0, hp1⟩
    ⟨avgLocalDetectionProb_nonneg 20 lam zero_lt_one,
      (avgLocalDetectionProb_lt_one (by decide) hlam zero_lt_one).le⟩
    hp

private lemma globalDetectionProb_8_20_le_of_ge {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    {lam p : ℝ} (hlam : 0 < lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : avgLocalDetectionProb 20 lam 1 ≤ p) :
    globalDetectionProb 8 20 n lam 1 ≤ binomTail8 n p := by
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hb : (0 : ℝ) < (8 : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
    linarith
  rw [globalDetectionProb_eq_regularizedIncompleteBeta 8 (by decide) n hlam zero_lt_one,
    ← regularizedIncompleteBeta_8_eq_binomTail8 n hp0 hp1]
  exact (TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb).monotoneOn
    ⟨avgLocalDetectionProb_nonneg 20 lam zero_lt_one,
      (avgLocalDetectionProb_lt_one (by decide) hlam zero_lt_one).le⟩
    ⟨hp0, hp1⟩
    hp

private lemma strictAntiOn_globalFalseAlarmProb_8_20 {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) :
    StrictAntiOn (globalFalseAlarmProb 8 20 n) (Ici 0) := by
  intro x hx y hy hxy
  have ha : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hb : (0 : ℝ) < (8 : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
    linarith
  rw [globalFalseAlarmProb_eq_regularizedIncompleteBeta,
    globalFalseAlarmProb_eq_regularizedIncompleteBeta]
  exact (TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb)
    ⟨localFalseAlarmProb_nonneg 20 y, localFalseAlarmProb_le_one 20 y⟩
    ⟨localFalseAlarmProb_nonneg 20 x, localFalseAlarmProb_le_one 20 x⟩
    (strictAntiOn_localFalseAlarmProb (by decide) hx hy hxy)

private lemma bracket_phiAuxInv_8_20 {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b)
    (hlo : (1 / 100000 : ℝ) < globalFalseAlarmProb 8 20 n a)
    (hhi : globalFalseAlarmProb 8 20 n b < (1 / 100000 : ℝ)) :
    a < phiAuxInv 20 (1 / 100000) (n : ℝ) 8 ∧
      phiAuxInv 20 (1 / 100000) (n : ℝ) 8 < b := by
  have hred := (neymanPearson_reduction_to_1d (N := 8) (M := 20) (by decide)
    (avgGamma := 1) (alpha := 1 / 100000) zero_lt_one (by norm_num) (by norm_num)).2
    n hn1 hn8
  rcases hred with ⟨hlam_pos, hqf, _, _, _⟩
  have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  rw [h8] at hlam_pos hqf
  have hanti := strictAntiOn_globalFalseAlarmProb_8_20 hn1 hn8
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, hqf] at hlo
      exact lt_irrefl _ hlo
    · have hge := hanti hlam_pos.le ha0.le hlt
      rw [hqf] at hge
      linarith
  · by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, hqf] at hhi
      exact lt_irrefl _ hhi
    · have hge := hanti hb0.le hlam_pos.le hlt
      rw [hqf] at hge
      linarith

private lemma pf_20_6480_ge :
    (1255 / 10 ^ 9 : ℝ) ≤ localFalseAlarmProb 20 (6480 / 100) := by
  have h := (localFalseAlarmProb_20_bounds (lam := 6480 / 100) (by norm_num) (by norm_num)).1
  have hnum : (1255 / 10 ^ 9 : ℝ) ≤
      (expUpper64 ((6480 / 100) / 2))⁻¹ * gammaPoly 10 ((6480 / 100) / 2) := by
    unfold expUpper64 expPoly10 gammaPoly
    norm_num [Finset.sum_range_succ]
  linarith

private lemma pf_20_6483_le :
    localFalseAlarmProb 20 (6483 / 100) ≤ (1243 / 10 ^ 9 : ℝ) := by
  have h := (localFalseAlarmProb_20_bounds (lam := 6483 / 100) (by norm_num) (by norm_num)).2
  have hnum : (expLower64 ((6483 / 100) / 2))⁻¹ * gammaPoly 10 ((6483 / 100) / 2) ≤
      (1243 / 10 ^ 9 : ℝ) := by
    unfold expLower64 expPoly10 gammaPoly
    norm_num [Finset.sum_range_succ]
  linarith

private lemma pf_20_4692_ge :
    (601 / 10 ^ 6 : ℝ) ≤ localFalseAlarmProb 20 (4692 / 100) := by
  have h := (localFalseAlarmProb_20_bounds (lam := 4692 / 100) (by norm_num) (by norm_num)).1
  have hnum : (601 / 10 ^ 6 : ℝ) ≤
      (expUpper64 ((4692 / 100) / 2))⁻¹ * gammaPoly 10 ((4692 / 100) / 2) := by
    unfold expUpper64 expPoly10 gammaPoly
    norm_num [Finset.sum_range_succ]
  linarith

private lemma pf_20_4696_le :
    localFalseAlarmProb 20 (4696 / 100) ≤ (595 / 10 ^ 6 : ℝ) := by
  have h := (localFalseAlarmProb_20_bounds (lam := 4696 / 100) (by norm_num) (by norm_num)).2
  have hnum : (expLower64 ((4696 / 100) / 2))⁻¹ * gammaPoly 10 ((4696 / 100) / 2) ≤
      (595 / 10 ^ 6 : ℝ) := by
    unfold expLower64 expPoly10 gammaPoly
    norm_num [Finset.sum_range_succ]
  linarith

private lemma pf_20_3954_ge :
    (570 / 10 ^ 5 : ℝ) ≤ localFalseAlarmProb 20 (3954 / 100) := by
  have h := (localFalseAlarmProb_20_bounds (lam := 3954 / 100) (by norm_num) (by norm_num)).1
  have hnum : (570 / 10 ^ 5 : ℝ) ≤
      (expUpper64 ((3954 / 100) / 2))⁻¹ * gammaPoly 10 ((3954 / 100) / 2) := by
    unfold expUpper64 expPoly10 gammaPoly
    norm_num [Finset.sum_range_succ]
  linarith

private lemma pf_20_3959_le :
    localFalseAlarmProb 20 (3959 / 100) ≤ (563 / 10 ^ 5 : ℝ) := by
  have h := (localFalseAlarmProb_20_bounds (lam := 3959 / 100) (by norm_num) (by norm_num)).2
  have hnum : (expLower64 ((3959 / 100) / 2))⁻¹ * gammaPoly 10 ((3959 / 100) / 2) ≤
      (563 / 10 ^ 5 : ℝ) := by
    unfold expLower64 expPoly10 gammaPoly
    norm_num [Finset.sum_range_succ]
  linarith

private lemma pd_20_1_6483_ge :
    (462 / 10 ^ 7 : ℝ) ≤ avgLocalDetectionProb 20 (6483 / 100) 1 := by
  have h := (avgLocalDetectionProb_20_1_bounds (lam := 6483 / 100) (by norm_num) (by norm_num)).1
  have hnum : (462 / 10 ^ 7 : ℝ) ≤
      (expUpper64 ((6483 / 100) / 2))⁻¹ * gammaPoly 9 ((6483 / 100) / 2) +
        512 * (expUpper64 ((6483 / 100) / 4))⁻¹ *
          (1 - (expLower64 ((6483 / 100) / 4))⁻¹ * gammaPoly 9 ((6483 / 100) / 4)) := by
    unfold expUpper64 expLower64 expPoly10 gammaPoly
    norm_num [Finset.sum_range_succ]
  linarith

private lemma pd_20_1_4692_le :
    avgLocalDetectionProb 20 (4692 / 100) 1 ≤ (363 / 10 ^ 5 : ℝ) := by
  have h := (avgLocalDetectionProb_20_1_bounds (lam := 4692 / 100) (by norm_num) (by norm_num)).2
  have hnum :
      (expLower64 ((4692 / 100) / 2))⁻¹ * gammaPoly 9 ((4692 / 100) / 2) +
        512 * (expLower64 ((4692 / 100) / 4))⁻¹ *
          (1 - (expUpper64 ((4692 / 100) / 4))⁻¹ * gammaPoly 9 ((4692 / 100) / 4)) ≤
      (363 / 10 ^ 5 : ℝ) := by
    unfold expUpper64 expLower64 expPoly10 gammaPoly
    norm_num [Finset.sum_range_succ]
  linarith

private lemma pd_20_1_3959_ge :
    (1925 / 10 ^ 5 : ℝ) ≤ avgLocalDetectionProb 20 (3959 / 100) 1 := by
  have h := (avgLocalDetectionProb_20_1_bounds (lam := 3959 / 100) (by norm_num) (by norm_num)).1
  have hnum : (1925 / 10 ^ 5 : ℝ) ≤
      (expUpper64 ((3959 / 100) / 2))⁻¹ * gammaPoly 9 ((3959 / 100) / 2) +
        512 * (expUpper64 ((3959 / 100) / 4))⁻¹ *
          (1 - (expLower64 ((3959 / 100) / 4))⁻¹ * gammaPoly 9 ((3959 / 100) / 4)) := by
    unfold expUpper64 expLower64 expPoly10 gammaPoly
    norm_num [Finset.sum_range_succ]
  linarith

private lemma lam1_bracket :
    (6480 / 100 : ℝ) < phiAuxInv 20 (1 / 100000) ((1 : ℕ) : ℝ) 8 ∧
      phiAuxInv 20 (1 / 100000) ((1 : ℕ) : ℝ) 8 < (6483 / 100 : ℝ) := by
  refine bracket_phiAuxInv_8_20 (by decide) (by decide) (by norm_num) (by norm_num) ?_ ?_
  · have h1 : binomTail8 1 (1255 / 10 ^ 9) ≤ globalFalseAlarmProb 8 20 1 (6480 / 100) :=
      globalFalseAlarmProb_8_20_ge_of_le (by decide) (by decide)
        (by norm_num) (by norm_num) pf_20_6480_ge
    have h2 : (1 / 100000 : ℝ) < binomTail8 1 (1255 / 10 ^ 9) := by
      unfold binomTail8
      norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    linarith
  · have h1 : globalFalseAlarmProb 8 20 1 (6483 / 100) ≤ binomTail8 1 (1243 / 10 ^ 9) :=
      globalFalseAlarmProb_8_20_le_of_ge (by decide) (by decide)
        (by norm_num) (by norm_num) pf_20_6483_le
    have h2 : binomTail8 1 (1243 / 10 ^ 9) < (1 / 100000 : ℝ) := by
      unfold binomTail8
      norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    linarith

private lemma lam2_bracket :
    (4692 / 100 : ℝ) < phiAuxInv 20 (1 / 100000) ((2 : ℕ) : ℝ) 8 ∧
      phiAuxInv 20 (1 / 100000) ((2 : ℕ) : ℝ) 8 < (4696 / 100 : ℝ) := by
  refine bracket_phiAuxInv_8_20 (by decide) (by decide) (by norm_num) (by norm_num) ?_ ?_
  · have h1 : binomTail8 2 (601 / 10 ^ 6) ≤ globalFalseAlarmProb 8 20 2 (4692 / 100) :=
      globalFalseAlarmProb_8_20_ge_of_le (by decide) (by decide)
        (by norm_num) (by norm_num) pf_20_4692_ge
    have h2 : (1 / 100000 : ℝ) < binomTail8 2 (601 / 10 ^ 6) := by
      unfold binomTail8
      norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    linarith
  · have h1 : globalFalseAlarmProb 8 20 2 (4696 / 100) ≤ binomTail8 2 (595 / 10 ^ 6) :=
      globalFalseAlarmProb_8_20_le_of_ge (by decide) (by decide)
        (by norm_num) (by norm_num) pf_20_4696_le
    have h2 : binomTail8 2 (595 / 10 ^ 6) < (1 / 100000 : ℝ) := by
      unfold binomTail8
      norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    linarith

private lemma lam3_bracket :
    (3954 / 100 : ℝ) < phiAuxInv 20 (1 / 100000) ((3 : ℕ) : ℝ) 8 ∧
      phiAuxInv 20 (1 / 100000) ((3 : ℕ) : ℝ) 8 < (3959 / 100 : ℝ) := by
  refine bracket_phiAuxInv_8_20 (by decide) (by decide) (by norm_num) (by norm_num) ?_ ?_
  · have h1 : binomTail8 3 (570 / 10 ^ 5) ≤ globalFalseAlarmProb 8 20 3 (3954 / 100) :=
      globalFalseAlarmProb_8_20_ge_of_le (by decide) (by decide)
        (by norm_num) (by norm_num) pf_20_3954_ge
    have h2 : (1 / 100000 : ℝ) < binomTail8 3 (570 / 10 ^ 5) := by
      unfold binomTail8
      norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    linarith
  · have h1 : globalFalseAlarmProb 8 20 3 (3959 / 100) ≤ binomTail8 3 (563 / 10 ^ 5) :=
      globalFalseAlarmProb_8_20_le_of_ge (by decide) (by decide)
        (by norm_num) (by norm_num) pf_20_3959_le
    have h2 : binomTail8 3 (563 / 10 ^ 5) < (1 / 100000 : ℝ) := by
      unfold binomTail8
      norm_num [Finset.sum_Icc_succ_top, Nat.choose]
    linarith

private lemma reducedDetectionObj_1_gt :
    (368 / 10 ^ 6 : ℝ) < reducedDetectionObj 8 20 1 (1 / 100000) 1 := by
  have hlam_lt : phiAuxInv 20 (1 / 100000) ((1 : ℕ) : ℝ) 8 < (6483 / 100 : ℝ) :=
    lam1_bracket.2
  have hlam_pos : 0 < phiAuxInv 20 (1 / 100000) ((1 : ℕ) : ℝ) 8 :=
    lt_trans (by norm_num) lam1_bracket.1
  have hpd_ge : (462 / 10 ^ 7 : ℝ) ≤
      avgLocalDetectionProb 20 (phiAuxInv 20 (1 / 100000) ((1 : ℕ) : ℝ) 8) 1 := by
    have hanti := (strictAntiOn_avgLocalDetectionProb (M := 20) (by decide) zero_lt_one).antitoneOn
      hlam_pos.le (by norm_num) hlam_lt.le
    exact pd_20_1_6483_ge.trans hanti
  have hqd_ge : binomTail8 1 (462 / 10 ^ 7) ≤ reducedDetectionObj 8 20 1 (1 / 100000) 1 := by
    rw [reducedDetectionObj_def]
    exact globalDetectionProb_8_20_ge_of_le (by decide) (by decide) hlam_pos
      (by norm_num) (by norm_num) hpd_ge
  have hnum : (368 / 10 ^ 6 : ℝ) < binomTail8 1 (462 / 10 ^ 7) := by
    unfold binomTail8
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
  linarith

private lemma reducedDetectionObj_2_lt :
    reducedDetectionObj 8 20 1 (1 / 100000) 2 < (365 / 10 ^ 6 : ℝ) := by
  have hlam_gt : (4692 / 100 : ℝ) < phiAuxInv 20 (1 / 100000) ((2 : ℕ) : ℝ) 8 :=
    lam2_bracket.1
  have hlam_pos : 0 < phiAuxInv 20 (1 / 100000) ((2 : ℕ) : ℝ) 8 :=
    lt_trans (by norm_num) hlam_gt
  have hpd_le :
      avgLocalDetectionProb 20 (phiAuxInv 20 (1 / 100000) ((2 : ℕ) : ℝ) 8) 1 ≤
        (363 / 10 ^ 5 : ℝ) := by
    have hanti := (strictAntiOn_avgLocalDetectionProb (M := 20) (by decide) zero_lt_one).antitoneOn
      (by norm_num) hlam_pos.le hlam_gt.le
    exact hanti.trans pd_20_1_4692_le
  have hqd_le : reducedDetectionObj 8 20 1 (1 / 100000) 2 ≤ binomTail8 2 (363 / 10 ^ 5) := by
    rw [reducedDetectionObj_def]
    exact globalDetectionProb_8_20_le_of_ge (by decide) (by decide) hlam_pos
      (by norm_num) (by norm_num) hpd_le
  have hnum : binomTail8 2 (363 / 10 ^ 5) < (365 / 10 ^ 6 : ℝ) := by
    unfold binomTail8
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
  linarith

private lemma reducedDetectionObj_3_gt :
    (370 / 10 ^ 6 : ℝ) < reducedDetectionObj 8 20 1 (1 / 100000) 3 := by
  have hlam_lt : phiAuxInv 20 (1 / 100000) ((3 : ℕ) : ℝ) 8 < (3959 / 100 : ℝ) :=
    lam3_bracket.2
  have hlam_pos : 0 < phiAuxInv 20 (1 / 100000) ((3 : ℕ) : ℝ) 8 :=
    lt_trans (by norm_num) lam3_bracket.1
  have hpd_ge : (1925 / 10 ^ 5 : ℝ) ≤
      avgLocalDetectionProb 20 (phiAuxInv 20 (1 / 100000) ((3 : ℕ) : ℝ) 8) 1 := by
    have hanti := (strictAntiOn_avgLocalDetectionProb (M := 20) (by decide) zero_lt_one).antitoneOn
      hlam_pos.le (by norm_num) hlam_lt.le
    exact pd_20_1_3959_ge.trans hanti
  have hqd_ge : binomTail8 3 (1925 / 10 ^ 5) ≤ reducedDetectionObj 8 20 1 (1 / 100000) 3 := by
    rw [reducedDetectionObj_def]
    exact globalDetectionProb_8_20_ge_of_le (by decide) (by decide) hlam_pos
      (by norm_num) (by norm_num) hpd_ge
  have hnum : (370 / 10 ^ 6 : ℝ) < binomTail8 3 (1925 / 10 ^ 5) := by
    unfold binomTail8
    norm_num [Finset.sum_Icc_succ_top, Nat.choose]
  linarith

/-- Counterexample to the log-concavity of `Q_d(n)` and convexity of `-ln Q_d(n)` claimed in
Section 3 (`template.tex:251-288`): for `N = 8` secondary users, `M = 20` samples, Rayleigh
average SNR `γ̄ = 1`, and false-alarm target `α = 10⁻⁵`, `Q_d(n)` has a strict local minimum at
`n = 2` (`Q_d(2) < Q_d(1)` and `Q_d(2) < Q_d(3)`), violating `Q_d(2)^2 ≥ Q_d(1) Q_d(3)` and
midpoint convexity of `reducedNegLogObj 8 20 1 (1 / 100000)`. -/
theorem not_logConcave_reducedDetectionObj_counterexample :
    reducedDetectionObj 8 20 1 (1 / 100000) 2 < reducedDetectionObj 8 20 1 (1 / 100000) 1 ∧
      reducedDetectionObj 8 20 1 (1 / 100000) 2 < reducedDetectionObj 8 20 1 (1 / 100000) 3 ∧
      (reducedDetectionObj 8 20 1 (1 / 100000) 2) ^ 2 <
        reducedDetectionObj 8 20 1 (1 / 100000) 1 *
          reducedDetectionObj 8 20 1 (1 / 100000) 3 ∧
      reducedNegLogObj 8 20 1 (1 / 100000) 1 + reducedNegLogObj 8 20 1 (1 / 100000) 3 <
        2 * reducedNegLogObj 8 20 1 (1 / 100000) 2 := by
  have h1 := reducedDetectionObj_1_gt
  have h2 := reducedDetectionObj_2_lt
  have h3 := reducedDetectionObj_3_gt
  have h2_pos : 0 < reducedDetectionObj 8 20 1 (1 / 100000) 2 :=
    reducedDetectionObj_pos (N := 8) (M := 20) (n := 2) (by decide) (by decide) (by decide)
      zero_lt_one (by norm_num) (by norm_num)
  have h1_pos : 0 < reducedDetectionObj 8 20 1 (1 / 100000) 1 := by linarith
  have h3_pos : 0 < reducedDetectionObj 8 20 1 (1 / 100000) 3 := by linarith
  have hlt1 : reducedDetectionObj 8 20 1 (1 / 100000) 2 <
      reducedDetectionObj 8 20 1 (1 / 100000) 1 := by linarith
  have hlt3 : reducedDetectionObj 8 20 1 (1 / 100000) 2 <
      reducedDetectionObj 8 20 1 (1 / 100000) 3 := by linarith
  have hsq : (reducedDetectionObj 8 20 1 (1 / 100000) 2) ^ 2 <
      reducedDetectionObj 8 20 1 (1 / 100000) 1 *
        reducedDetectionObj 8 20 1 (1 / 100000) 3 := by
    nlinarith
  have hlog_sq : Real.log ((reducedDetectionObj 8 20 1 (1 / 100000) 2) ^ 2) <
      Real.log (reducedDetectionObj 8 20 1 (1 / 100000) 1 *
        reducedDetectionObj 8 20 1 (1 / 100000) 3) :=
    Real.log_lt_log (pow_pos h2_pos 2) hsq
  rw [Real.log_pow, Real.log_mul h1_pos.ne' h3_pos.ne', Nat.cast_ofNat] at hlog_sq
  refine ⟨hlt1, hlt3, hsq, ?_⟩
  simp only [reducedNegLogObj_def]
  linarith

/-! ### Counterexample 2: Non-Integer Step Sizes in Algorithm 1 (`template.tex:330-362`) -/

/-- In Algorithm 1 (`template.tex:346`), the voting threshold is initialized to `n₀ = ⌊N / 2⌋`
written without floor brackets (`n₀ = N / 2`). Whenever `N` is odd, `N / 2` is not an integer. -/
theorem algorithm1_initial_half_not_int {N : ℕ} (hodd : Odd N) :
    ¬ ∃ k : ℤ, (k : ℝ) = (N : ℝ) / 2 := by
  rintro ⟨k, hk⟩
  have h2 : ((2 * k : ℤ) : ℝ) = ((N : ℤ) : ℝ) := by
    push_cast
    linarith
  have hZ : 2 * k = (N : ℤ) := Int.cast_injective h2
  rcases hodd with ⟨m, rfl⟩
  omega

/-- In Algorithm 1 (`template.tex:337-360`), iteration `i` updates the integer voting threshold by
step `N / 2^i` written without floor/rounding brackets. For any `1 ≤ N` and `i` with `N < 2^i`,
`N / 2^i` lies strictly between `0` and `1` and is therefore not an integer. -/
theorem algorithm1_step_not_int_of_large_iter {N i : ℕ} (hN : 1 ≤ N) (hlt : N < 2 ^ i) :
    ¬ ∃ k : ℤ, (k : ℝ) = (N : ℝ) / (2 : ℝ) ^ i := by
  rintro ⟨k, hk⟩
  have hpow_ne : ((2 : ℝ) ^ i) ≠ 0 := pow_ne_zero i two_ne_zero
  have hmul : (k : ℝ) * (2 : ℝ) ^ i = (N : ℝ) := (eq_div_iff hpow_ne).1 hk
  have hZ_cast : ((k * (2 : ℤ) ^ i : ℤ) : ℝ) = ((N : ℤ) : ℝ) := by
    push_cast
    exact hmul
  have hZ : k * (2 : ℤ) ^ i = (N : ℤ) := Int.cast_injective hZ_cast
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  have hN_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.2 hN
  have hk_pos : 0 < k := by nlinarith
  have hN_lt : (N : ℤ) < (2 : ℤ) ^ i := by exact_mod_cast hlt
  nlinarith

end Papers.arxiv_1402_6243
