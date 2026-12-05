module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin Li, "Large Even Number Represent The Sum Of Odd Primes", arXiv:1404.3296 (v1),
https://arxiv.org/abs/1404.3296. Original paper copyright (c) 2014 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1404_3296.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_1404_3296.ArchimedeanIntegral
import Papers.arxiv_1404_3296.MajorArcApprox
import Papers.arxiv_1404_3296.SingularSeries

/-!
# Asymptotic Evaluation of the Major-Arc Ternary Integral

This module formalizes Theorem 6 of Section 3.4 of Jin Li (`arXiv:1404.3296v1`), evaluating the
ternary circle-method integral of `windowPrimeExpSum` and `doubledPrimeExpSum` over the shifted
major-arc union `shiftedMajorArcUnion` as
$$\int_{\mathcal{M}} F(\alpha, A)^2\,\tilde{F}(\alpha, A)\,e(-N\alpha)\,d\alpha
  = D(N) A^2 + O\!\left(\frac{A^2}{(\log N)^{(1-\varepsilon)\lambda}}\right)$$
for sufficiently large even integers $N$, and refuting the factor-of-$2$ coefficient $2 D(N) A^2$
reported in Section 3.4.

## Main declarations

- `exists_majorArc_integral_asymptotic`: major-arc ternary integral asymptotic for any $\lambda > 0$
  and every sufficiently small $\varepsilon \in (0, \varepsilon_0)$.
- `exists_eps_majorArc_integral_asymptotic`: existential $\varepsilon \in (0, 1)$ formulation
  matching the statement quantifier of Theorem 6.
- `not_exists_majorArc_integral_two_mul`: refutation of the factor-of-$2$ leading term $2 D(N) A^2$
  on the major arcs for all sufficiently large even integers $N$.

## Source correspondence

- `arXiv:1404.3296v1`, Section 3.4 (Theorem 6, major-arc integral evaluation):
  `exists_majorArc_integral_asymptotic`, `exists_eps_majorArc_integral_asymptotic`,
  `not_exists_majorArc_integral_two_mul`.

## Formalization notes

- Section 3.4 of `arXiv:1404.3296v1` states
  $\int_{\mathcal{M}} F(\alpha, A)^2 \tilde{F}(\alpha, A) e(-N\alpha)\,d\alpha
  = 2 D(N) A^2 + O(A^2 / (\log N)^{(1-\varepsilon)\lambda})$ by substituting the factor-of-$2$
  estimate $J(N, A) = 2 A^2 + O(A)$ from Theorem 3 into the truncated major-arc integral while
  `evenSingularSeriesD` ($D(N)$) already includes the $2$-adic parity factor of $2$. The repaired
  asymptotic has leading term `evenSingularSeriesD N * (windowWidthA N ε) ^ 2`
  (`exists_majorArc_integral_asymptotic`), and the coefficient `2 * evenSingularSeriesD N` is
  refuted on even integers (`not_exists_majorArc_integral_two_mul`).
-/

public section

namespace Papers.arxiv_1404_3296

open CircleMethod

/-! ### 1. Scale inequalities and pointwise major-arc integrand comparison -/

private lemma exists_rpow_log_mul_exp_neg_sqrt_log_le {a B δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ X₁ : ℝ, 4 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      (Real.log x) ^ B * Real.exp (-a * Real.sqrt (Real.log x)) ≤ δ := by
  set Bpos : ℝ := max B 0
  set k : ℕ := ⌈2 * Bpos⌉₊ + 2
  have hkB : 2 * B + 1 ≤ (k : ℝ) := by
    have hB : B ≤ Bpos := le_max_left _ _
    dsimp only [k]; push_cast; linarith [Nat.le_ceil (2 * Bpos)]
  set M : ℝ := (k.factorial : ℝ) / a ^ k
  have hM_pos : 0 < M := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos ha k)
  set S₀ : ℝ := max 2 (M / δ + 1)
  have hS₀_ge2 : 2 ≤ S₀ := le_max_left _ _
  refine ⟨Real.exp (S₀ ^ 2),
    by linarith [Real.add_one_le_exp (S₀ ^ 2), show (4 : ℝ) ≤ S₀ ^ 2 by nlinarith], fun x hx ↦ ?_⟩
  set u : ℝ := Real.log x
  have hu_ge : S₀ ^ 2 ≤ u := (Real.log_exp (S₀ ^ 2)).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) hx)
  have hu_pos : 0 < u := by nlinarith
  set s : ℝ := Real.sqrt u
  have hs_ge : S₀ ≤ s := (Real.sqrt_sq (by linarith : 0 ≤ S₀)).symm.trans_le
    (Real.sqrt_le_sqrt hu_ge)
  have hs_pos : 0 < s := by linarith
  have hexp_le : Real.exp (-a * s) ≤ M * s ^ (-(k : ℝ)) := by
    have hpow := Real.pow_div_factorial_le_exp (a * s) (by positivity) k
    rw [mul_pow, ← Real.rpow_natCast s,
      div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
    rw [show -a * s = -(a * s) by ring, Real.exp_neg, Real.rpow_neg hs_pos.le,
      ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity),
      one_mul, show M = (k.factorial : ℝ) / a ^ k from rfl, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos ha k)]
    linarith
  have hu_eq : u ^ B = s ^ (2 * B) := by
    rw [show u = s ^ (2 : ℝ) by rw [Real.rpow_two]; exact (Real.sq_sqrt hu_pos.le).symm,
      ← Real.rpow_mul hs_pos.le]
  have hs_pow_le : s ^ (2 * B) * s ^ (-(k : ℝ)) ≤ s ^ (-1 : ℝ) :=
    (Real.rpow_add hs_pos _ _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hM_s : M * s ^ (-1 : ℝ) ≤ δ := by
    have h1 : M / δ ≤ s := by linarith [le_max_right 2 (M / δ + 1)]
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hs_pos]
    linarith [(div_le_iff₀ hδ).mp h1]
  calc u ^ B * Real.exp (-a * s)
      ≤ u ^ B * (M * s ^ (-(k : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = M * (s ^ (2 * B) * s ^ (-(k : ℝ))) := by rw [hu_eq]; ring
    _ ≤ M * s ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hs_pow_le hM_pos.le
    _ ≤ δ := hM_s

private lemma exists_two_mul_majorCutoffQ_sq_lt_arcParamTau {ε lam : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      2 * (majorCutoffQ N lam) ^ 2 < arcParamTau N ε lam := by
  set S₀ : ℝ := 6 * lam + 2 * ε + 2
  have hS₀_gt2 : 2 < S₀ := by dsimp [S₀]; linarith
  refine ⟨max 3 (⌊Real.exp (S₀ ^ 2)⌋₊ + 1), le_max_left _ _, fun N hN ↦ ?_⟩
  have hexp_lt_N : Real.exp (S₀ ^ 2) < (N : ℝ) := by
    have hfl : Real.exp (S₀ ^ 2) < (⌊Real.exp (S₀ ^ 2)⌋₊ + 1 : ℕ) := by
      simpa using Nat.lt_floor_add_one (Real.exp (S₀ ^ 2))
    have hle : (⌊Real.exp (S₀ ^ 2)⌋₊ + 1 : ℕ) ≤ N := (le_max_right _ _).trans hN
    exact hfl.trans_le (by exact_mod_cast hle)
  have hNR_pos : (0 : ℝ) < N := (Real.exp_pos _).trans hexp_lt_N
  have hlogN_gt : S₀ ^ 2 < Real.log N := by simpa using Real.log_lt_log (Real.exp_pos _) hexp_lt_N
  have hlogN_pos : 0 < Real.log N := lt_trans (sq_pos_of_pos (by linarith)) hlogN_gt
  set s : ℝ := Real.sqrt (Real.log N)
  have hs_gt : S₀ < s := by
    simpa [s, Real.sqrt_sq (by linarith : 0 ≤ S₀)] using Real.sqrt_lt_sqrt (sq_nonneg S₀) hlogN_gt
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = Real.log N := Real.sq_sqrt hlogN_pos.le
  set Q : ℝ := majorCutoffQ N lam
  have hN2 : 2 ≤ N := le_trans (by omega : 2 ≤ 3) ((le_max_left _ _).trans hN)
  have hQ_pos : 0 < Q := majorCutoffQ_pos hN2 lam
  have hlog2_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp two_pos).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hlogQ_eq : Real.log Q = 2 * lam * Real.log s := by
    dsimp [Q]; rw [majorCutoffQ_def, Real.log_rpow hlogN_pos, ← hs_sq, Real.log_pow, Nat.cast_ofNat]
    ring
  have hlogs_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  have hlog_lhs : Real.log (2 * Q ^ 3) ≤ 1 + 6 * lam * s := by
    rw [Real.log_mul two_ne_zero (pow_pos hQ_pos 3).ne', Real.log_pow, Nat.cast_ofNat, hlogQ_eq]
    nlinarith
  have harg_lt : 1 + 6 * lam * s < s ^ 2 - 2 * ε * s := by
    have h1 : 6 * lam + 2 * ε + 2 < s := hs_gt
    have h2 : 2 < s := hS₀_gt2.trans hs_gt
    nlinarith
  have h2Q3_lt : 2 * Q ^ 3 < (N : ℝ) * Real.exp (-2 * ε * s) := by
    have hN_exp : (N : ℝ) = Real.exp (s ^ 2) := by rw [hs_sq, Real.exp_log hNR_pos]
    calc 2 * Q ^ 3 = Real.exp (Real.log (2 * Q ^ 3)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (1 + 6 * lam * s) := Real.exp_le_exp.mpr hlog_lhs
      _ < Real.exp (s ^ 2 + -2 * ε * s) := Real.exp_lt_exp.mpr (by linarith)
      _ = (N : ℝ) * Real.exp (-2 * ε * s) := by rw [Real.exp_add, ← hN_exp]
  rw [arcParamTau_eq_div, ← majorCutoffQ_def]
  change 2 * Q ^ 2 < (N : ℝ) * Real.exp (-2 * ε * s) / Q
  rwa [lt_div_iff₀ hQ_pos, show 2 * Q ^ 2 * Q = 2 * Q ^ 3 by ring]

private lemma norm_majorArc_integrand_sub_model_le {N q a : ℕ} {A C₄ c₄ α : ℝ}
    (hN : 3 ≤ N) (hA1 : 1 ≤ A) (hq1 : 1 ≤ q) (hc4 : 0 < c₄) (hC4 : 0 < C₄)
    (hF : ‖windowPrimeExpSum N A α -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
          windowIntExpSum N A (α - (a : ℝ) / q)‖ ≤
      C₄ * A * Real.exp (-c₄ * Real.sqrt (Real.log N)))
    (hFt : ‖doubledPrimeExpSum A α -
        ((ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ) / (q.totient : ℂ)) *
          doubledIntExpSum A (α - (a : ℝ) / q)‖ ≤
      C₄ * A * Real.exp (-c₄ * Real.sqrt (Real.log N))) :
    ‖(windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α) -
        (((ArithmeticFunction.moebius q : ℂ) ^ 2 *
            (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ)) / ((q.totient : ℂ) ^ 3)) *
          ((windowIntExpSum N A (α - (a : ℝ) / q)) ^ 2 *
            doubledIntExpSum A (α - (a : ℝ) / q) * stdExp (-(N : ℝ) * α))‖ ≤
      ((6 + C₄) * (1 + C₄) + 9) * C₄ * A ^ 3 * Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hexp_le1 : Real.exp (-c₄ * Real.sqrt (Real.log N)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc4.le) (Real.sqrt_nonneg _)
  have hA_nn : 0 ≤ A := by linarith
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  set U₀ : ℂ := ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
    windowIntExpSum N A (α - (a : ℝ) / q)
  set V₀ : ℂ := ((ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ) / (q.totient : ℂ)) *
    doubledIntExpSum A (α - (a : ℝ) / q)
  have hU₀_le : ‖U₀‖ ≤ 3 * A := by
    have hmu : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
      rw [norm_div, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]
      have h1 : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h2 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
      exact div_le_one_of_le₀ (h1.trans h2) htot_pos.le
    have hu : ‖windowIntExpSum N A (α - (a : ℝ) / q)‖ ≤ 2 * A + 1 :=
      norm_windowIntExpSum_le_two_mul_add_one N hA_nn (α - (a : ℝ) / q)
    rw [show U₀ = _ from rfl, norm_mul]
    calc ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ *
          ‖windowIntExpSum N A (α - (a : ℝ) / q)‖
        ≤ 1 * (2 * A + 1) := mul_le_mul hmu hu (norm_nonneg _) zero_le_one
      _ ≤ 3 * A := by linarith
  have hV₀_le : ‖V₀‖ ≤ A := by
    have hram : ‖(ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
      rw [norm_div, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]
      exact div_le_one_of_le₀ (abs_intRamanujanSum_le_totient hq1 (2 * (a : ℤ))) htot_pos.le
    have hv : ‖doubledIntExpSum A (α - (a : ℝ) / q)‖ ≤ A :=
      (norm_doubledIntExpSum_le_max A (α - (a : ℝ) / q)).trans_eq (max_eq_left hA_nn)
    rw [show V₀ = _ from rfl, norm_mul]
    calc ‖(ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ) / (q.totient : ℂ)‖ *
          ‖doubledIntExpSum A (α - (a : ℝ) / q)‖
        ≤ 1 * A := mul_le_mul hram hv (norm_nonneg _) zero_le_one
      _ = A := one_mul A
  set F : ℂ := windowPrimeExpSum N A α
  set Ft : ℂ := doubledPrimeExpSum A α
  set E : ℝ := C₄ * A * Real.exp (-c₄ * Real.sqrt (Real.log N))
  have hE_le : E ≤ C₄ * A := by
    dsimp [E]
    exact mul_le_of_le_one_right (by positivity) hexp_le1
  have hF_le : ‖F‖ ≤ (3 + C₄) * A := by
    have htri : ‖F‖ ≤ ‖U₀‖ + ‖F - U₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le U₀ (F - U₀)
    linarith [hF]
  have hF_add_le : ‖F + U₀‖ ≤ (6 + C₄) * A :=
    (norm_add_le F U₀).trans (by linarith)
  have hFt_le : ‖Ft‖ ≤ (1 + C₄) * A := by
    have htri : ‖Ft‖ ≤ ‖V₀‖ + ‖Ft - V₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le V₀ (Ft - V₀)
    linarith [hFt]
  have hid :
      F ^ 2 * Ft * stdExp (-(N : ℝ) * α) -
        (((ArithmeticFunction.moebius q : ℂ) ^ 2 *
            (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ)) / ((q.totient : ℂ) ^ 3)) *
          ((windowIntExpSum N A (α - (a : ℝ) / q)) ^ 2 *
            doubledIntExpSum A (α - (a : ℝ) / q) * stdExp (-(N : ℝ) * α)) =
      ((F - U₀) * (F + U₀) * Ft + U₀ ^ 2 * (Ft - V₀)) * stdExp (-(N : ℝ) * α) := by
    dsimp [U₀, V₀]
    ring
  rw [hid, norm_mul, norm_stdExp, mul_one]
  have ht1 : ‖(F - U₀) * (F + U₀) * Ft‖ ≤ (6 + C₄) * (1 + C₄) * E * A ^ 2 := by
    rw [norm_mul, norm_mul]
    calc ‖F - U₀‖ * ‖F + U₀‖ * ‖Ft‖
        ≤ E * ((6 + C₄) * A) * ((1 + C₄) * A) := by
          refine mul_le_mul (mul_le_mul hF hF_add_le (norm_nonneg _) (by positivity))
            hFt_le (norm_nonneg _) (by positivity)
      _ = (6 + C₄) * (1 + C₄) * E * A ^ 2 := by ring
  have ht2 : ‖U₀ ^ 2 * (Ft - V₀)‖ ≤ 9 * E * A ^ 2 := by
    rw [norm_mul, norm_pow]
    have hU0_sq : ‖U₀‖ ^ 2 ≤ (3 * A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU₀_le 2
    calc ‖U₀‖ ^ 2 * ‖Ft - V₀‖
        ≤ (3 * A) ^ 2 * E := mul_le_mul hU0_sq hFt (norm_nonneg _) (by positivity)
      _ = 9 * E * A ^ 2 := by ring
  calc ‖(F - U₀) * (F + U₀) * Ft + U₀ ^ 2 * (Ft - V₀)‖
      ≤ ‖(F - U₀) * (F + U₀) * Ft‖ + ‖U₀ ^ 2 * (Ft - V₀)‖ := norm_add_le _ _
    _ ≤ (6 + C₄) * (1 + C₄) * E * A ^ 2 + 9 * E * A ^ 2 := add_le_add ht1 ht2
    _ = ((6 + C₄) * (1 + C₄) + 9) * C₄ * A ^ 3 * Real.exp (-c₄ * Real.sqrt (Real.log N)) := by
        dsimp [E]; ring

private lemma integral_model_arc_eq {N q a : ℕ} (A τ : ℝ) :
    (∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ),
        (((ArithmeticFunction.moebius q : ℂ) ^ 2 *
            (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ)) / ((q.totient : ℂ) ^ 3)) *
          ((windowIntExpSum N A (α - (a : ℝ) / q)) ^ 2 *
            doubledIntExpSum A (α - (a : ℝ) / q) * stdExp (-(N : ℝ) * α))) =
      (((ArithmeticFunction.moebius q : ℂ) ^ 2 *
          (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ)) / ((q.totient : ℂ) ^ 3)) *
        stdExp (-(N : ℝ) * a / q) *
        ∫ β in (-(1 / τ))..(1 / τ),
          (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β) := by
  let c_qa : ℂ := ((ArithmeticFunction.moebius q : ℂ) ^ 2 *
      (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ)) / ((q.totient : ℂ) ^ 3)
  let K : ℝ → ℂ := fun β ↦
    (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β)
  have hfun : (fun α : ℝ ↦ c_qa * ((windowIntExpSum N A (α - (a : ℝ) / q)) ^ 2 *
      doubledIntExpSum A (α - (a : ℝ) / q) * stdExp (-(N : ℝ) * α))) =
      fun α : ℝ ↦ (c_qa * stdExp (-(N : ℝ) * a / q)) * K (α - (a : ℝ) / q) := by
    funext α
    dsimp [K]
    have hexp : stdExp (-(N : ℝ) * α) =
        stdExp (-(N : ℝ) * a / q) * stdExp (-(N : ℝ) * (α - (a : ℝ) / q)) := by
      rw [← stdExp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right K ((a : ℝ) / q),
    show (a : ℝ) / q - 1 / τ - (a : ℝ) / q = -(1 / τ) by ring,
    show (a : ℝ) / q + 1 / τ - (a : ℝ) / q = 1 / τ by ring]

private lemma sum_Icc_filter_card_le_sq {Q : ℝ} (hQ : 0 ≤ Q) :
    ((∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((Finset.range q).filter (Nat.Coprime · q)).card : ℕ) : ℝ) ≤
      Q ^ 2 := by
  have hsum_le :
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((Finset.range q).filter (Nat.Coprime · q)).card) ≤
        ⌊Q⌋₊ * ⌊Q⌋₊ := by
    calc (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((Finset.range q).filter (Nat.Coprime · q)).card)
        ≤ ∑ _q ∈ Finset.Icc 1 ⌊Q⌋₊, ⌊Q⌋₊ := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq_le : q ≤ ⌊Q⌋₊ := (Finset.mem_Icc.mp hq).2
          exact ((Finset.card_filter_le _ _).trans_eq (Finset.card_range q)).trans hq_le
      _ = (Finset.Icc 1 ⌊Q⌋₊).card * ⌊Q⌋₊ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ⌊Q⌋₊ * ⌊Q⌋₊ := Nat.mul_le_mul_right ⌊Q⌋₊ (by rw [Nat.card_Icc]; omega)
  have hcast : ((⌊Q⌋₊ * ⌊Q⌋₊ : ℕ) : ℝ) ≤ Q ^ 2 := by
    rw [Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hQ) 2
  exact (Nat.cast_le.mpr hsum_le).trans hcast

/-! ### 2. Major-arc integral asymptotic (Theorem 6) and factor-of-$2$ refutation -/

/-- **Asymptotic evaluation of the major-arc ternary integral** (Theorem 6, repaired leading term):
for every $\lambda > 0$, there exists $\varepsilon_0 \in (0, 1)$ such that for every
$0 < \varepsilon < \varepsilon_0$, there exist $C > 0$ and $N_0 \in \mathbb{N}$ such that for all
even integers $N \ge N_0$,
$$\left\lVert \int_{\mathcal{M}} F(\alpha, A)^2\,\tilde{F}(\alpha, A)\,e(-N\alpha)\,d\alpha
    - D(N) A^2 \right\rVert \le \frac{C A^2}{(\log N)^{(1-\varepsilon)\lambda}},$$
where $A = N e^{-\varepsilon\sqrt{\log N}}$, $Q = (\log N)^\lambda$, and
$\tau = A^2 N^{-1} Q^{-1}$. -/
theorem exists_majorArc_integral_asymptotic {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
          ‖(∫ α in shiftedMajorArcUnion (majorCutoffQ N lam) (arcParamTau N ε lam),
              (windowPrimeExpSum N (windowWidthA N ε) α) ^ 2 *
                doubledPrimeExpSum (windowWidthA N ε) α *
                stdExp (-(N : ℝ) * α)) -
            ((evenSingularSeriesD N * (windowWidthA N ε) ^ 2 : ℝ) : ℂ)‖ ≤
            C * (windowWidthA N ε) ^ 2 / (Real.log N) ^ ((1 - ε) * lam) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, happrox⟩ := exists_majorArc_expSum_approx hlam
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, fun {ε} hε0 hε_lt ↦ ?_⟩
  have hε_lt1 : ε < 1 := hε_lt.trans hε₀_lt1
  obtain ⟨c₄, C₄, hε_lt_c₄, hC₄_pos, N_app, happ⟩ := happrox hε0 hε_lt
  obtain ⟨N_disj, hN_disj3, hdisj⟩ := exists_two_mul_majorCutoffQ_sq_lt_arcParamTau hε0 hlam
  obtain ⟨C_K, hC_K_pos, N_ker, hker⟩ := exists_norm_majorArcKernelIntegral_sub_sq_le hε0 hlam
  obtain ⟨C_D, hC_D_pos, htrunc⟩ :=
    exists_abs_evenSingularSeriesD_sub_trunc_le hε0 hε_lt1
  set K_err : ℝ := 2 * ((6 + C₄) * (1 + C₄) + 9) * C₄
  have hK_err_pos : 0 < K_err := by positivity
  set α_exp : ℝ := c₄ - ε
  have hα_pos : 0 < α_exp := by dsimp [α_exp]; linarith
  obtain ⟨X_err, _, hX_err⟩ := exists_rpow_log_mul_exp_neg_sqrt_log_le
    (a := α_exp) (B := 3 * lam + (1 - ε) * lam) (δ := 1 / K_err) hα_pos (by positivity)
  obtain ⟨X_ker, _, hX_ker⟩ := exists_rpow_log_mul_exp_neg_sqrt_log_le
    (a := 2 * ε) (B := (1 - ε) * lam) (δ := 1) (by positivity) zero_lt_one
  set X₀ : ℝ := max X_err X_ker
  set N₀ : ℕ := max (max N_app N_disj) (max N_ker (⌊X₀⌋₊ + 1))
  set C_out : ℝ := 1 + C_D * (1 + C_K) + 4 * C_K
  refine ⟨C_out, by positivity, N₀, fun N hN hN_even ↦ ?_⟩
  have hN_app : N_app ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_disj : N_disj ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_ker : N_ker ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_X : ⌊X₀⌋₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hX₀_lt_N : X₀ < (N : ℝ) :=
    (by simpa using Nat.lt_floor_add_one X₀ : X₀ < (⌊X₀⌋₊ + 1 : ℕ)).trans_le
      (by exact_mod_cast hN_X)
  have hX_err_le : X_err ≤ (N : ℝ) := (le_max_left _ _).trans hX₀_lt_N.le
  have hX_ker_le : X_ker ≤ (N : ℝ) := (le_max_right _ _).trans hX₀_lt_N.le
  have hN3 : 3 ≤ N := hN_disj3.trans hN_disj
  have hN2 : 2 ≤ N := by omega
  have hNR_pos : (0 : ℝ) < N := by positivity
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have hlogN_gt1 : 1 < Real.log N := by
    have hexp3 : Real.exp 1 < (N : ℝ) := by
      have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp3
  set A : ℝ := windowWidthA N ε
  set Q : ℝ := majorCutoffQ N lam
  set τ : ℝ := arcParamTau N ε lam
  set s : ℝ := Real.sqrt (Real.log N)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlogN_pos
  have hA_pos : 0 < A := windowWidthA_pos (by omega) ε
  have hQ_gt1 : 1 < Q := one_lt_majorCutoffQ hN3 hlam
  have hQ_pos : 0 < Q := zero_lt_one.trans hQ_gt1
  have hτ_pos : 0 < τ := arcParamTau_pos hN2 ε lam
  have hA_ge1 : 1 ≤ A := by
    have hs_gt1 : 1 < s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hlogN_gt1
    have hεs_le : ε * s ≤ Real.log N := by
      have hsq : s ^ 2 = Real.log N := Real.sq_sqrt hlogN_pos.le
      nlinarith [hε_lt1]
    have hexp_le_N : Real.exp (ε * s) ≤ N :=
      (Real.exp_le_exp.mpr hεs_le).trans_eq (Real.exp_log hNR_pos)
    have hA_eq : A = (N : ℝ) * (Real.exp (ε * s))⁻¹ := by
      rw [show A = windowWidthA N ε from rfl, windowWidthA_def,
        show -ε * Real.sqrt (Real.log N) = -(ε * s) by dsimp [s]; ring, Real.exp_neg]
    rw [hA_eq, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact hexp_le_N
  set p_exp : ℝ := (1 - ε) * lam
  have hp_pos : 0 < p_exp := mul_pos (sub_pos.mpr hε_lt1) hlam
  have hLp_pos : 0 < (Real.log N) ^ p_exp := Real.rpow_pos_of_pos hlogN_pos _
  have hLp_ge1 : 1 ≤ (Real.log N) ^ p_exp := Real.one_le_rpow hlogN_gt1.le hp_pos.le
  set F : ℝ → ℂ := fun α ↦
    (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)
  have hF_cont : Continuous F := by dsimp [F]; fun_prop
  have h2Q2_lt_τ : 2 * Q ^ 2 < τ := hdisj N hN_disj
  have hint_sum := integral_shiftedMajorArcUnion_eq_sum h2Q2_lt_τ hF_cont
  let c_qa : ℕ → ℕ → ℂ := fun q a ↦
    ((ArithmeticFunction.moebius q : ℂ) ^ 2 *
      (ZMod.intRamanujanSum q (2 * (a : ℤ)) : ℂ)) / ((q.totient : ℂ) ^ 3)
  let M_qa : ℕ → ℕ → ℝ → ℂ := fun q a α ↦
    c_qa q a * ((windowIntExpSum N A (α - (a : ℝ) / q)) ^ 2 *
      doubledIntExpSum A (α - (a : ℝ) / q) * stdExp (-(N : ℝ) * α))
  set I_ker : ℂ := ∫ β in (-(1 / τ))..(1 / τ),
    (windowIntExpSum N A β) ^ 2 * doubledIntExpSum A β * stdExp (-(N : ℝ) * β)
  have hmodel_sum :
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
        ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
          ∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α) =
        (evenSingularSeriesTruncD (N : ℤ) Q : ℂ) * I_ker := by
    have hterm : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∀ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        (∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α) =
          c_qa q a * stdExp (-((N : ℤ) : ℝ) * a / q) * I_ker := fun q _ a _ ↦ by
      simpa only [Int.cast_natCast] using integral_model_arc_eq (N := N) A τ (q := q) (a := a)
    calc (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
              ∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α)
        = ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
              (c_qa q a * stdExp (-((N : ℤ) : ℝ) * a / q)) * I_ker :=
          Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun a ha ↦ hterm q hq a ha
      _ = (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
              c_qa q a * stdExp (-((N : ℤ) : ℝ) * a / q)) * I_ker := by
          simp_rw [← Finset.sum_mul]
      _ = (evenSingularSeriesTruncD (N : ℤ) Q : ℂ) * I_ker := by
          rw [sum_moebius_sq_intRamanujanSum_two_mul_stdExp_eq_truncD (N : ℤ) Q]
  have harc_diff : ∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, ∀ a ∈ (Finset.range q).filter (Nat.Coprime · q),
      ‖(∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), F α) -
          (∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α)‖ ≤
        K_err * (1 / τ) * A ^ 3 * Real.exp (-c₄ * s) := fun q hq a ha ↦ by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : (q : ℝ) ≤ Q :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hQ_pos.le)
    have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hcop : a.Coprime q := (Finset.mem_filter.mp ha).2
    have h2q_le_τ : 2 * (q : ℝ) ≤ τ := by
      have h1 : (q : ℝ) ≤ Q ^ 2 := by nlinarith
      linarith
    have harc_eq : shiftedMajorArc q a τ = Set.Icc ((a : ℝ) / q - 1 / τ) ((a : ℝ) / q + 1 / τ) :=
      shiftedMajorArc_eq_Icc hq1 ha_lt h2q_le_τ
    have hM_cont : Continuous (M_qa q a) := by dsimp [M_qa]; fun_prop
    rw [← intervalIntegral.integral_sub (hF_cont.intervalIntegrable _ _)
      (hM_cont.intervalIntegrable _ _)]
    have hpt : ∀ α ∈ Set.uIoc ((a : ℝ) / q - 1 / τ) ((a : ℝ) / q + 1 / τ),
        ‖F α - M_qa q a α‖ ≤
          ((6 + C₄) * (1 + C₄) + 9) * C₄ * A ^ 3 * Real.exp (-c₄ * s) := by
      intro α hα_mem
      have h1τ_pos : 0 < 1 / τ := one_div_pos.mpr hτ_pos
      rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hα_mem
      have hα_arc : α ∈ shiftedMajorArc q a τ := harc_eq ▸ ⟨hα_mem.1.le, hα_mem.2⟩
      obtain ⟨hF_app, hFt_app⟩ := happ N hN_app hq1 hqQ hcop hα_arc
      exact norm_majorArc_integrand_sub_model_le hN3 hA_ge1 hq1 (hε0.trans hε_lt_c₄) hC₄_pos
        hF_app hFt_app
    have hlen : |((a : ℝ) / q + 1 / τ) - ((a : ℝ) / q - 1 / τ)| = 2 * (1 / τ) := by
      rw [show ((a : ℝ) / q + 1 / τ) - ((a : ℝ) / q - 1 / τ) = 2 * (1 / τ) by ring,
        abs_of_pos (mul_pos two_pos (one_div_pos.mpr hτ_pos))]
    calc ‖∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), (F α - M_qa q a α)‖
        ≤ (((6 + C₄) * (1 + C₄) + 9) * C₄ * A ^ 3 * Real.exp (-c₄ * s)) *
            |((a : ℝ) / q + 1 / τ) - ((a : ℝ) / q - 1 / τ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = K_err * (1 / τ) * A ^ 3 * Real.exp (-c₄ * s) := by rw [hlen]; dsimp [K_err]; ring
  have herr_maj :
      ‖(∫ α in shiftedMajorArcUnion Q τ, F α) - (evenSingularSeriesTruncD (N : ℤ) Q : ℂ) * I_ker‖ ≤
        A ^ 2 / (Real.log N) ^ p_exp := by
    rw [hint_sum, ← hmodel_sum, ← Finset.sum_sub_distrib]
    have hsub2 :
        ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          ((∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
              ∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), F α) -
            (∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
              ∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α)) =
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
              ((∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), F α) -
                (∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α)) :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib ..).symm
    rw [hsub2]
    have hnorm_sum :
        ‖∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
          ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
            ((∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), F α) -
              (∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α))‖ ≤
          Q ^ 2 * (K_err * (1 / τ) * A ^ 3 * Real.exp (-c₄ * s)) := by
      calc ‖∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
                ((∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), F α) -
                  (∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α))‖
          ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              ‖∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
                ((∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), F α) -
                  (∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
                ‖(∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), F α) -
                  (∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α)‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              ∑ _a ∈ (Finset.range q).filter (Nat.Coprime · q),
                (K_err * (1 / τ) * A ^ 3 * Real.exp (-c₄ * s)) :=
            Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun a ha ↦ harc_diff q hq a ha
        _ = ((∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, ((Finset.range q).filter (Nat.Coprime · q)).card : ℕ) : ℝ) *
              (K_err * (1 / τ) * A ^ 3 * Real.exp (-c₄ * s)) := by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]
        _ ≤ Q ^ 2 * (K_err * (1 / τ) * A ^ 3 * Real.exp (-c₄ * s)) :=
            mul_le_mul_of_nonneg_right (sum_Icc_filter_card_le_sq hQ_pos.le) (by positivity)
    have hinv_τ : 1 / τ = (N : ℝ) * Q / A ^ 2 := by
      dsimp [τ, A, Q]; rw [arcParamTau_def]; field_simp [hA_pos.ne', hNR_pos.ne', hQ_pos.ne']
    have hN_eq_A : (N : ℝ) = A * Real.exp (ε * s) := by
      rw [show A = windowWidthA N ε from rfl, windowWidthA_def, mul_assoc, ← Real.exp_add]
      change (N : ℝ) = (N : ℝ) * Real.exp (-ε * s + ε * s)
      simp
    have hsimp :
        Q ^ 2 * (K_err * (1 / τ) * A ^ 3 * Real.exp (-c₄ * s)) =
          K_err * Q ^ 3 * Real.exp (-α_exp * s) * A ^ 2 := by
      rw [hinv_τ, hN_eq_A]
      have hexp_mul : Real.exp (ε * s) * Real.exp (-c₄ * s) = Real.exp (-α_exp * s) := by
        rw [← Real.exp_add]; congr 1; dsimp [α_exp]; ring
      calc Q ^ 2 * (K_err * (A * Real.exp (ε * s) * Q / A ^ 2) * A ^ 3 * Real.exp (-c₄ * s))
          = K_err * Q ^ 3 * (Real.exp (ε * s) * Real.exp (-c₄ * s)) * A ^ 2 := by
            field_simp [hA_pos.ne']
        _ = K_err * Q ^ 3 * Real.exp (-α_exp * s) * A ^ 2 := by rw [hexp_mul]
    have hQ3_eq : Q ^ 3 * (Real.log N) ^ p_exp = (Real.log N) ^ (3 * lam + p_exp) := by
      have hQ3 : Q ^ 3 = (Real.log N) ^ (3 * lam) := by
        dsimp [Q]; rw [majorCutoffQ_def, ← Real.rpow_natCast ((Real.log N) ^ lam) 3,
          ← Real.rpow_mul hlogN_pos.le]
        congr 1; push_cast; ring
      rw [hQ3, ← Real.rpow_add hlogN_pos]
    have hX_bd := hX_err N hX_err_le
    have hprod_le : K_err * Q ^ 3 * Real.exp (-α_exp * s) ≤ 1 / (Real.log N) ^ p_exp := by
      rw [le_div_iff₀ hLp_pos]
      calc K_err * Q ^ 3 * Real.exp (-α_exp * s) * (Real.log N) ^ p_exp
          = K_err * ((Real.log N) ^ (3 * lam + p_exp) * Real.exp (-α_exp * s)) := by
            rw [← hQ3_eq]; ring
        _ ≤ K_err * (1 / K_err) := mul_le_mul_of_nonneg_left hX_bd hK_err_pos.le
        _ = 1 := mul_one_div_cancel hK_err_pos.ne'
    calc ‖∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
            ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
              ((∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), F α) -
                (∫ α in ((a : ℝ) / q - 1 / τ)..((a : ℝ) / q + 1 / τ), M_qa q a α))‖
        ≤ K_err * Q ^ 3 * Real.exp (-α_exp * s) * A ^ 2 := hnorm_sum.trans_eq hsimp
      _ ≤ (1 / (Real.log N) ^ p_exp) * A ^ 2 :=
          mul_le_mul_of_nonneg_right hprod_le (sq_nonneg A)
      _ = A ^ 2 / (Real.log N) ^ p_exp := by ring
  have hker_bd : ‖I_ker - ((A ^ 2 : ℝ) : ℂ)‖ ≤ C_K * A ^ 2 * Real.exp (-2 * ε * s) :=
    hker N hN_ker hN_even
  have hexp_2ε_le : Real.exp (-2 * ε * s) ≤ 1 / (Real.log N) ^ p_exp := by
    rw [le_div_iff₀ hLp_pos, mul_comm]
    simpa [p_exp] using hX_ker N hX_ker_le
  have hexp_2ε_le1 : Real.exp (-2 * ε * s) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le
  have hIker_norm : ‖I_ker‖ ≤ (1 + C_K) * A ^ 2 := by
    have htri : ‖I_ker‖ ≤ ‖((A ^ 2 : ℝ) : ℂ)‖ + ‖I_ker - ((A ^ 2 : ℝ) : ℂ)‖ := by
      calc ‖I_ker‖
          = ‖((A ^ 2 : ℝ) : ℂ) + (I_ker - ((A ^ 2 : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ ‖((A ^ 2 : ℝ) : ℂ)‖ + ‖I_ker - ((A ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    have hnormA2 : ‖((A ^ 2 : ℝ) : ℂ)‖ = A ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg A)]
    have hker1 : ‖I_ker - ((A ^ 2 : ℝ) : ℂ)‖ ≤ C_K * A ^ 2 :=
      hker_bd.trans (by
        calc C_K * A ^ 2 * Real.exp (-2 * ε * s) ≤ C_K * A ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hexp_2ε_le1 (by positivity)
          _ = C_K * A ^ 2 := mul_one _)
    linarith
  have hD_trunc : |evenSingularSeriesD (N : ℤ) - evenSingularSeriesTruncD (N : ℤ) Q| ≤
      C_D / (Real.log N) ^ p_exp := by
    have hQp : Q ^ (1 - ε) = (Real.log N) ^ p_exp := by
      dsimp [Q, p_exp]
      rw [majorCutoffQ_def, ← Real.rpow_mul hlogN_pos.le, mul_comm lam (1 - ε)]
    simpa only [hQp] using htrunc (N : ℤ) hQ_pos
  have hEvenZ : Even (N : ℤ) := by rcases hN_even with ⟨k, rfl⟩; exact ⟨k, by push_cast; rfl⟩
  have hNe0Z : (N : ℤ) ≠ 0 := by omega
  have hD_pos : 0 < evenSingularSeriesD (N : ℤ) :=
    zero_lt_one.trans (one_lt_evenSingularSeriesD hEvenZ hNe0Z)
  have hD_lt4 : evenSingularSeriesD (N : ℤ) < 4 := evenSingularSeriesD_lt_four hEvenZ hNe0Z
  have hD_norm : ‖(evenSingularSeriesD (N : ℤ) : ℂ)‖ ≤ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD_pos]
    exact hD_lt4.le
  have hterm_D :
      ‖((evenSingularSeriesTruncD (N : ℤ) Q : ℂ) - (evenSingularSeriesD (N : ℤ) : ℂ)) * I_ker‖ ≤
        C_D * (1 + C_K) * A ^ 2 / (Real.log N) ^ p_exp := by
    rw [← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    calc |evenSingularSeriesD (N : ℤ) - evenSingularSeriesTruncD (N : ℤ) Q| * ‖I_ker‖
        ≤ (C_D / (Real.log N) ^ p_exp) * ((1 + C_K) * A ^ 2) :=
          mul_le_mul hD_trunc hIker_norm (norm_nonneg _) (by positivity)
      _ = C_D * (1 + C_K) * A ^ 2 / (Real.log N) ^ p_exp := by ring
  have hterm_K :
      ‖(evenSingularSeriesD (N : ℤ) : ℂ) * (I_ker - ((A ^ 2 : ℝ) : ℂ))‖ ≤
        4 * C_K * A ^ 2 / (Real.log N) ^ p_exp := by
    rw [norm_mul]
    calc ‖(evenSingularSeriesD (N : ℤ) : ℂ)‖ * ‖I_ker - ((A ^ 2 : ℝ) : ℂ)‖
        ≤ 4 * (C_K * A ^ 2 * Real.exp (-2 * ε * s)) :=
          mul_le_mul hD_norm hker_bd (norm_nonneg _) zero_le_four
      _ ≤ 4 * (C_K * A ^ 2 * (1 / (Real.log N) ^ p_exp)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_2ε_le (by positivity))
            zero_le_four
      _ = 4 * C_K * A ^ 2 / (Real.log N) ^ p_exp := by ring
  have hsplit :
      (∫ α in shiftedMajorArcUnion Q τ, F α) -
          ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ) =
        ((∫ α in shiftedMajorArcUnion Q τ, F α) -
            (evenSingularSeriesTruncD (N : ℤ) Q : ℂ) * I_ker) +
          ((evenSingularSeriesTruncD (N : ℤ) Q : ℂ) -
            (evenSingularSeriesD (N : ℤ) : ℂ)) * I_ker +
          (evenSingularSeriesD (N : ℤ) : ℂ) * (I_ker - ((A ^ 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hsplit]
  have htri :
      ‖((∫ α in shiftedMajorArcUnion Q τ, F α) -
            (evenSingularSeriesTruncD (N : ℤ) Q : ℂ) * I_ker) +
          ((evenSingularSeriesTruncD (N : ℤ) Q : ℂ) -
            (evenSingularSeriesD (N : ℤ) : ℂ)) * I_ker +
          (evenSingularSeriesD (N : ℤ) : ℂ) * (I_ker - ((A ^ 2 : ℝ) : ℂ))‖ ≤
        ‖(∫ α in shiftedMajorArcUnion Q τ, F α) -
            (evenSingularSeriesTruncD (N : ℤ) Q : ℂ) * I_ker‖ +
          ‖((evenSingularSeriesTruncD (N : ℤ) Q : ℂ) -
            (evenSingularSeriesD (N : ℤ) : ℂ)) * I_ker‖ +
          ‖(evenSingularSeriesD (N : ℤ) : ℂ) * (I_ker - ((A ^ 2 : ℝ) : ℂ))‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc ‖((∫ α in shiftedMajorArcUnion Q τ, F α) -
            (evenSingularSeriesTruncD (N : ℤ) Q : ℂ) * I_ker) +
          ((evenSingularSeriesTruncD (N : ℤ) Q : ℂ) -
            (evenSingularSeriesD (N : ℤ) : ℂ)) * I_ker +
          (evenSingularSeriesD (N : ℤ) : ℂ) * (I_ker - ((A ^ 2 : ℝ) : ℂ))‖
      ≤ A ^ 2 / (Real.log N) ^ p_exp + C_D * (1 + C_K) * A ^ 2 / (Real.log N) ^ p_exp +
          4 * C_K * A ^ 2 / (Real.log N) ^ p_exp :=
        htri.trans (add_le_add (add_le_add herr_maj hterm_D) hterm_K)
    _ = C_out * A ^ 2 / (Real.log N) ^ p_exp := by dsimp [C_out]; ring

/-- Existential $\varepsilon \in (0, 1)$ formulation of Theorem 6: for every $\lambda > 0$, there
exist $0 < \varepsilon < 1$, $C > 0$, and $N_0 \in \mathbb{N}$ such that
$$\left\lVert \int_{\mathcal{M}} F(\alpha, A)^2\,\tilde{F}(\alpha, A)\,e(-N\alpha)\,d\alpha
    - D(N) A^2 \right\rVert \le \frac{C A^2}{(\log N)^{(1-\varepsilon)\lambda}}$$
for all even integers $N \ge N_0$. -/
theorem exists_eps_majorArc_integral_asymptotic {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖(∫ α in shiftedMajorArcUnion (majorCutoffQ N lam) (arcParamTau N ε lam),
          (windowPrimeExpSum N (windowWidthA N ε) α) ^ 2 *
            doubledPrimeExpSum (windowWidthA N ε) α *
            stdExp (-(N : ℝ) * α)) -
        ((evenSingularSeriesD N * (windowWidthA N ε) ^ 2 : ℝ) : ℂ)‖ ≤
        C * (windowWidthA N ε) ^ 2 / (Real.log N) ^ ((1 - ε) * lam) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, hmain⟩ := exists_majorArc_integral_asymptotic hlam
  obtain ⟨C, hC, N₀, hbd⟩ := hmain (half_pos hε₀_pos) (half_lt_self hε₀_pos)
  exact ⟨ε₀ / 2, half_pos hε₀_pos, (half_lt_self hε₀_pos).trans hε₀_lt1, C, hC, N₀, hbd⟩

/-- **Refutation of the factor-of-$2$ major-arc leading term**: for every $\lambda > 0$, within
the standing small-$\varepsilon$ regime $0 < \varepsilon < \varepsilon_0 < 1$ of
`exists_majorArc_integral_asymptotic`, the asymptotic with leading term
`2 * evenSingularSeriesD N * (windowWidthA N ε) ^ 2` fails on even integers for every
$C > 0$ and $N_0 \in \mathbb{N}$. -/
theorem not_exists_majorArc_integral_two_mul {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ¬ ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
          ‖(∫ α in shiftedMajorArcUnion (majorCutoffQ N lam) (arcParamTau N ε lam),
              (windowPrimeExpSum N (windowWidthA N ε) α) ^ 2 *
                doubledPrimeExpSum (windowWidthA N ε) α *
                stdExp (-(N : ℝ) * α)) -
            ((2 * evenSingularSeriesD N * (windowWidthA N ε) ^ 2 : ℝ) : ℂ)‖ ≤
            C * (windowWidthA N ε) ^ 2 / (Real.log N) ^ ((1 - ε) * lam) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, hmain⟩ := exists_majorArc_integral_asymptotic hlam
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, fun {ε} hε0 hε_lt ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, N₁, hbd₁⟩ := hmain hε0 hε_lt
  rintro ⟨C, N₀, hC_pos, hbd⟩
  set p : ℝ := (1 - ε) * lam
  have hp_pos : 0 < p := mul_pos (sub_pos.mpr (hε_lt.trans hε₀_lt1)) hlam
  set M_log : ℝ := (C₁ + C + 1) ^ p⁻¹ + 2
  have hM_ge2 : 2 ≤ M_log := by
    dsimp [M_log]
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ C₁ + C + 1) p⁻¹]
  set K : ℕ := max N₀ (max N₁ (⌊Real.exp M_log⌋₊ + 2))
  set N : ℕ := K + K
  have hN_even : Even N := ⟨K, rfl⟩
  have hN_N₀ : N₀ ≤ N := by dsimp [N, K]; omega
  have hN_N₁ : N₁ ≤ N := by dsimp [N, K]; omega
  have hexp_lt_N : Real.exp M_log < (N : ℝ) := by
    have hfl : Real.exp M_log < (⌊Real.exp M_log⌋₊ + 1 : ℕ) := by
      simpa using Nat.lt_floor_add_one (Real.exp M_log)
    have hle : (⌊Real.exp M_log⌋₊ + 1 : ℕ) ≤ N := by dsimp [N, K]; omega
    exact hfl.trans_le (by exact_mod_cast hle)
  have hlogN_gt : M_log < Real.log N := by
    simpa using Real.log_lt_log (Real.exp_pos _) hexp_lt_N
  have hC_lt_Lp : C₁ + C < (Real.log N) ^ p := by
    have hbase : (C₁ + C + 1) ^ p⁻¹ ≤ M_log := by dsimp [M_log]; linarith
    have hpow : C₁ + C + 1 ≤ M_log ^ p := by
      calc C₁ + C + 1
          = ((C₁ + C + 1) ^ p⁻¹) ^ p := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
        _ ≤ M_log ^ p := Real.rpow_le_rpow (by positivity) hbase hp_pos.le
    have hpow2 : M_log ^ p ≤ (Real.log N) ^ p :=
      Real.rpow_le_rpow (by linarith) hlogN_gt.le hp_pos.le
    linarith
  have hLp_pos : 0 < (Real.log N) ^ p := Real.rpow_pos_of_pos (by linarith) _
  have hN_ne0 : (N : ℤ) ≠ 0 := by
    have h3 : (3 : ℝ) < N := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ M_log) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have hexp2 : (4 : ℝ) < Real.exp M_log := by nlinarith [hM_ge2]
      linarith
    have : 0 < N := by exact_mod_cast (by linarith : (0 : ℝ) < N)
    omega
  have hEvenZ : Even (N : ℤ) := ⟨K, rfl⟩
  have hD_gt1 : 1 < evenSingularSeriesD (N : ℤ) := one_lt_evenSingularSeriesD hEvenZ hN_ne0
  set A : ℝ := windowWidthA N ε
  have hA_pos : 0 < A := by
    have h0 : 0 < N := by omega
    exact windowWidthA_pos h0 ε
  set I_M : ℂ := ∫ α in shiftedMajorArcUnion (majorCutoffQ N lam) (arcParamTau N ε lam),
    (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)
  have h1 := hbd₁ N hN_N₁ hN_even
  have h2 := hbd N hN_N₀ hN_even
  have hnorm_DA2 : ‖((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)‖ =
      evenSingularSeriesD (N : ℤ) * A ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (zero_lt_one.trans hD_gt1)
      (sq_pos_of_pos hA_pos))]
  have hdiff_eq : ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ) =
      (I_M - ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)) -
        (I_M - ((2 * evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)) := by
    push_cast; ring
  have hDA2_le : evenSingularSeriesD (N : ℤ) * A ^ 2 ≤ (C₁ + C) * A ^ 2 / (Real.log N) ^ p := by
    calc evenSingularSeriesD (N : ℤ) * A ^ 2
        = ‖((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)‖ := hnorm_DA2.symm
      _ = ‖(I_M - ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)) -
            (I_M - ((2 * evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ))‖ := by rw [← hdiff_eq]
      _ ≤ ‖I_M - ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)‖ +
            ‖I_M - ((2 * evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ C₁ * A ^ 2 / (Real.log N) ^ p + C * A ^ 2 / (Real.log N) ^ p := add_le_add h1 h2
      _ = (C₁ + C) * A ^ 2 / (Real.log N) ^ p := by ring
  have hdiv_lt1 : (C₁ + C) / (Real.log N) ^ p < 1 := (div_lt_one hLp_pos).mpr hC_lt_Lp
  have hlt_A2 : (C₁ + C) * A ^ 2 / (Real.log N) ^ p < A ^ 2 := by
    have : (C₁ + C) * A ^ 2 / (Real.log N) ^ p = ((C₁ + C) / (Real.log N) ^ p) * A ^ 2 := by ring
    rw [this]
    nlinarith [sq_pos_of_pos hA_pos]
  nlinarith [sq_pos_of_pos hA_pos]

end Papers.arxiv_1404_3296
