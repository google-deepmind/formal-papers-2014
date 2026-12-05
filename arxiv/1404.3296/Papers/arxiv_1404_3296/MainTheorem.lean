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
import Papers.arxiv_1404_3296.MajorArcIntegral
import Papers.arxiv_1404_3296.MinorArcs
import Papers.arxiv_1404_3296.SingularSeries

/-!
# Main Asymptotic Formula and Odd-Prime Representation for Large Even Integers

This module formalizes Theorem 1 (Sections 3.1 and 3.5) and the main qualitative and asymptotic
representation theorem of the Abstract of Jin Li (`arXiv:1404.3296v1`):

1. Combining the major-arc asymptotic (`exists_majorArc_integral_asymptotic`) and minor-arc bound
   (`exists_minorArc_integral_bound`) for $\lambda > 10$ yields the weighted representation
   asymptotic
   $$R(N, A) = D(N) A^2 + O\!\left(\frac{A^2}{(\log N)^c}\right)$$
   with $c = \min\{(1-\varepsilon)\lambda, \lambda/2 - 5\} > 0$, where $D(N)$ is the singular
   series `evenSingularSeriesD N` satisfying $1 < D(N) < 4$ for every nonzero even integer $N$
   (`exists_evenTernaryRepWeight_asymptotic_of_gt_ten`, `exists_evenTernaryRepWeight_asymptotic`).
2. Refuting the unrepaired factor-of-$2$ coefficient $2 D(N) A^2$ on `evenSingularSeriesD`
   (`not_exists_evenTernaryRepWeight_two_mul`), while confirming that the rescaled arithmetic
   function $\tilde{D}(N) = \frac{1}{2} D(N) \in (1/2, 2)$ satisfies the literal existential
   formulation $R(N, A) = 2 \tilde{D}(N) A^2 + O(A^2 / (\log N)^c)$ of Theorem 1
   (`exists_arithFunc_evenTernaryRepWeight_asymptotic`).
3. Deducing positivity $R(N, A) > 0$ and existence of odd primes $p_1, p_2, p_3$ satisfying
   $N = p_1 + p_2 + 2p_3$ with $N/2 - A < p_1, p_2 \le N/2 + A$ and $2 < p_3 \le A$ for all
   sufficiently large even integers $N$, hence $p_1 \sim N/2$, $p_2 \sim N/2$, and $p_3 = o(N)$
   along even integers (`exists_window_odd_primes_add_two_mul_eq_of_even`,
   `exists_odd_primes_add_two_mul_eq_of_even`, `exists_even_sum_odd_primes_asymptotic`).

## Main declarations

- `exists_evenTernaryRepWeight_asymptotic_of_gt_ten`: Theorem 1 asymptotic with explicit exponent
  $c = \min((1 - \varepsilon)\lambda, \lambda/2 - 5)$ for any $\lambda > 10$.
- `exists_evenTernaryRepWeight_asymptotic`: repaired Theorem 1 for `evenSingularSeriesD` with
  uniform bounds $c_1 < D(N) < c_2$ and $R(N, A) = D(N) A^2 + O(A^2 / (\log N)^c)$.
- `exists_arithFunc_evenTernaryRepWeight_asymptotic`: literal existential arithmetic-function
  formulation of Theorem 1 via $\tilde{D}(N) = \frac{1}{2} D(N)$.
- `not_exists_evenTernaryRepWeight_two_mul`: refutation of the factor-of-$2$ leading term
  $2 D(N) A^2$ for `evenSingularSeriesD`.
- `exists_window_odd_primes_add_two_mul_eq_of_even`,
  `exists_odd_primes_add_two_mul_eq_of_even`,
  `exists_even_sum_odd_primes_asymptotic`: odd-prime representation $N = p_1 + p_2 + 2p_3$ and
  asymptotics $p_1 \sim N/2$, $p_2 \sim N/2$, $p_3 = o(N)$ for all sufficiently large even
  integers $N$.

## Source correspondence

- `arXiv:1404.3296v1`, Abstract: `exists_odd_primes_add_two_mul_eq_of_even`,
  `exists_even_sum_odd_primes_asymptotic`.
- `arXiv:1404.3296v1`, Section 3.1 (Theorem 1): `exists_evenTernaryRepWeight_asymptotic`,
  `exists_arithFunc_evenTernaryRepWeight_asymptotic`, `not_exists_evenTernaryRepWeight_two_mul`.
- `arXiv:1404.3296v1`, Section 3.5 (Proof of Theorem 1):
  `exists_evenTernaryRepWeight_asymptotic_of_gt_ten`,
  `exists_window_odd_primes_add_two_mul_eq_of_even`.

## Formalization notes

- Section 3.1 (Theorem 1) and Section 3.5 (Proof of Theorem 1) of `arXiv:1404.3296v1` state
  $R(N, A) = 2 D(N) A^2 + O(A^2 / (\log N)^c)$ by inheriting the factor-of-$2$ slip in Theorem 3
  and Theorem 6 while defining $D(N)$ in Section 3.2 with the $2$-adic factor of $2$ already
  included. The true asymptotic for `evenSingularSeriesD` has leading term $D(N) A^2$
  (`exists_evenTernaryRepWeight_asymptotic`), and $2 D(N) A^2$ is refuted on even integers
  (`not_exists_evenTernaryRepWeight_two_mul`). The existential formulation of Theorem 1 holds
  literally with $\tilde{D}(N) = \frac{1}{2} D(N)$
  (`exists_arithFunc_evenTernaryRepWeight_asymptotic`), and the odd-prime representation
  theorems of the Abstract hold unchanged.
-/

public section

namespace Papers.arxiv_1404_3296

open CircleMethod

/-! ### 1. Asymptotic helpers and Theorem 1 (Sections 3.1 and 3.5) -/

private lemma one_lt_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 < Real.log N := by
  have hexp3 : Real.exp 1 < (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp3

private lemma exists_rpow_log_gt {p B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → B < (Real.log N) ^ p := by
  set M : ℝ := max 2 (B ^ p⁻¹)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := by linarith
  refine ⟨max 3 (⌊Real.exp M⌋₊ + 1), le_max_left _ _, fun N hN ↦ ?_⟩
  have hN_fl : ⌊Real.exp M⌋₊ + 1 ≤ N := (le_max_right _ _).trans hN
  have hexp_lt_N : Real.exp M < (N : ℝ) := by
    have hfl : Real.exp M < (⌊Real.exp M⌋₊ + 1 : ℕ) := by
      simpa using Nat.lt_floor_add_one (Real.exp M)
    exact hfl.trans_le (by exact_mod_cast hN_fl)
  have hM_lt_log : M < Real.log N := by
    simpa using Real.log_lt_log (Real.exp_pos _) hexp_lt_N
  have hB_le_Mp : B ≤ M ^ p := by
    calc B = (B ^ p⁻¹) ^ p := by
          rw [← Real.rpow_mul hB.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
      _ ≤ M ^ p := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hp.le
  exact hB_le_Mp.trans_lt (Real.rpow_lt_rpow hM_nn hM_lt_log hp)

private lemma exists_exp_neg_sqrt_log_lt {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Real.exp (-a * Real.sqrt (Real.log N)) < δ := by
  set S₀ : ℝ := max 2 (1 / (a * δ))
  have hS₀_nn : 0 ≤ S₀ := by positivity
  refine ⟨max 3 (⌊Real.exp (S₀ ^ 2)⌋₊ + 1), le_max_left _ _, fun N hN ↦ ?_⟩
  have hN_fl : ⌊Real.exp (S₀ ^ 2)⌋₊ + 1 ≤ N := (le_max_right _ _).trans hN
  have hexp_lt_N : Real.exp (S₀ ^ 2) < (N : ℝ) := by
    have hfl : Real.exp (S₀ ^ 2) < (⌊Real.exp (S₀ ^ 2)⌋₊ + 1 : ℕ) := by
      simpa using Nat.lt_floor_add_one (Real.exp (S₀ ^ 2))
    exact hfl.trans_le (by exact_mod_cast hN_fl)
  have hlog_gt : S₀ ^ 2 < Real.log N := by
    simpa using Real.log_lt_log (Real.exp_pos _) hexp_lt_N
  have hs_gt : S₀ < Real.sqrt (Real.log N) := by
    simpa [Real.sqrt_sq hS₀_nn] using Real.sqrt_lt_sqrt (sq_nonneg S₀) hlog_gt
  have h1_lt : 1 / δ < a * Real.sqrt (Real.log N) := by
    have h1 : 1 / (a * δ) ≤ S₀ := le_max_right _ _
    have h2 : 1 / (a * δ) < Real.sqrt (Real.log N) := h1.trans_lt hs_gt
    rw [div_lt_iff₀ (mul_pos ha hδ)] at h2
    rw [div_lt_iff₀ hδ]
    nlinarith
  have hexp_gt : 1 / δ < Real.exp (a * Real.sqrt (Real.log N)) := by
    linarith [Real.add_one_le_exp (a * Real.sqrt (Real.log N)),
      show (0 : ℝ) < a * Real.sqrt (Real.log N) by linarith [one_div_pos.mpr hδ]]
  rw [show -a * Real.sqrt (Real.log N) = -(a * Real.sqrt (Real.log N)) by ring,
    Real.exp_neg, ← one_div]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hexp_gt)

/-- **Theorem 1 (Section 3.5 explicit-exponent form, repaired leading term)**: for every
$\lambda > 10$, there exists $\varepsilon_0 \in (0, 1)$ such that for every
$0 < \varepsilon < \varepsilon_0$, with $c = \min\{(1 - \varepsilon)\lambda, \lambda/2 - 5\} > 0$,
there exist $C > 0$ and $N_0 \in \mathbb{N}$ such that for all even integers $N \ge N_0$,
$$\left\lvert R(N, A) - D(N) A^2 \right\rvert \le \frac{C A^2}{(\log N)^c},$$
where $A = N e^{-\varepsilon \sqrt{\log N}}$ and $D(N)$ is `evenSingularSeriesD N`. -/
theorem exists_evenTernaryRepWeight_asymptotic_of_gt_ten {lam : ℝ} (hlam : 10 < lam) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
          |evenTernaryRepWeight N (windowWidthA N ε) -
              evenSingularSeriesD N * (windowWidthA N ε) ^ 2| ≤
            C * (windowWidthA N ε) ^ 2 /
              (Real.log N) ^ (min ((1 - ε) * lam) (lam / 2 - 5)) := by
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, hmaj⟩ := exists_majorArc_integral_asymptotic hlam_pos
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, fun {ε} hε0 hε_lt ↦ ?_⟩
  obtain ⟨C_M, hC_M_pos, N_M, hM_bd⟩ := hmaj hε0 hε_lt
  obtain ⟨C_m, hC_m_pos, N_m, hm_bd⟩ := exists_minorArc_integral_bound hε0 hlam_pos
  refine ⟨C_M + C_m, by positivity, max 3 (max N_M N_m), fun N hN hN_even ↦ ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN_M : N_M ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_m : N_m ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hlogN_gt1 : 1 < Real.log N := one_lt_log_of_three_le hN3
  have hlogN_pos : 0 < Real.log N := zero_lt_one.trans hlogN_gt1
  set A : ℝ := windowWidthA N ε
  set Q : ℝ := majorCutoffQ N lam
  set τ : ℝ := arcParamTau N ε lam
  set c : ℝ := min ((1 - ε) * lam) (lam / 2 - 5)
  have hc_pos : 0 < c := lt_min (mul_pos (sub_pos.mpr (hε_lt.trans hε₀_lt1)) hlam_pos) (by linarith)
  have hLc_pos : 0 < (Real.log N) ^ c := Real.rpow_pos_of_pos hlogN_pos c
  have hL1_pos : 0 < (Real.log N) ^ ((1 - ε) * lam) := Real.rpow_pos_of_pos hlogN_pos _
  have hL2_pos : 0 < (Real.log N) ^ (lam / 2 - 5) := Real.rpow_pos_of_pos hlogN_pos _
  have hLc_le1 : (Real.log N) ^ c ≤ (Real.log N) ^ ((1 - ε) * lam) :=
    Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (min_le_left _ _)
  have hLc_le2 : (Real.log N) ^ c ≤ (Real.log N) ^ (lam / 2 - 5) :=
    Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (min_le_right _ _)
  have hM := hM_bd N hN_M hN_even
  have hm := hm_bd N hN_m
  have hdecomp := evenTernaryRepWeight_eq_major_add_minor_integral N A Q τ
  set I_M : ℂ := ∫ α in shiftedMajorArcUnion Q τ,
    (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)
  set I_m : ℂ := ∫ α in shiftedMinorArcs Q τ,
    (windowPrimeExpSum N A α) ^ 2 * doubledPrimeExpSum A α * stdExp (-(N : ℝ) * α)
  have hR_eq : ((evenTernaryRepWeight N A - evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ) =
      (I_M - ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)) + I_m := by
    push_cast [hdecomp]
    ring
  have hnorm_eq : |evenTernaryRepWeight N A - evenSingularSeriesD (N : ℤ) * A ^ 2| =
      ‖(I_M - ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)) + I_m‖ := by
    rw [← hR_eq, Complex.norm_real, Real.norm_eq_abs]
  have hM' : ‖I_M - ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)‖ ≤
      C_M * A ^ 2 / (Real.log N) ^ c :=
    hM.trans (div_le_div_of_nonneg_left (by positivity) hLc_pos hLc_le1)
  have hm' : ‖I_m‖ ≤ C_m * A ^ 2 / (Real.log N) ^ c :=
    hm.trans (div_le_div_of_nonneg_left (by positivity) hLc_pos hLc_le2)
  rw [hnorm_eq]
  calc ‖(I_M - ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)) + I_m‖
      ≤ ‖I_M - ((evenSingularSeriesD (N : ℤ) * A ^ 2 : ℝ) : ℂ)‖ + ‖I_m‖ := norm_add_le _ _
    _ ≤ C_M * A ^ 2 / (Real.log N) ^ c + C_m * A ^ 2 / (Real.log N) ^ c := add_le_add hM' hm'
    _ = (C_M + C_m) * A ^ 2 / (Real.log N) ^ c := by ring

/-- **Theorem 1 (repaired explicit singular series `evenSingularSeriesD`)**: there exist positive
constants $c_1, c_2 > 0$ and $\varepsilon_0 \in (0, 1)$ such that $c_1 < D(N) < c_2$ for all even
integers $N \ge 2$, and for every $0 < \varepsilon < \varepsilon_0$ there exist $c, C > 0$ and
$N_0 \in \mathbb{N}$ such that
$$\left\lvert R(N, A) - D(N) A^2 \right\rvert \le \frac{C A^2}{(\log N)^c}$$
for all even integers $N \ge N_0$. -/
theorem exists_evenTernaryRepWeight_asymptotic :
    ∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      (∀ N : ℕ, 2 ≤ N → Even N →
        c₁ < evenSingularSeriesD N ∧ evenSingularSeriesD N < c₂) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
          |evenTernaryRepWeight N (windowWidthA N ε) -
              evenSingularSeriesD N * (windowWidthA N ε) ^ 2| ≤
            C * (windowWidthA N ε) ^ 2 / (Real.log N) ^ c := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hD_bd⟩ := exists_bounds_evenSingularSeriesD
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, hasym⟩ :=
    exists_evenTernaryRepWeight_asymptotic_of_gt_ten (lam := 12) (by norm_num)
  refine ⟨c₁, c₂, ε₀, hc₁, hc₂, hε₀_pos, hε₀_lt1, hD_bd, fun {ε} hε0 hε_lt ↦ ?_⟩
  obtain ⟨C, hC_pos, N₀, hbd⟩ := hasym hε0 hε_lt
  set c : ℝ := min ((1 - ε) * 12) ((12 : ℝ) / 2 - 5)
  have hc_pos : 0 < c := lt_min (mul_pos (sub_pos.mpr (hε_lt.trans hε₀_lt1)) (by norm_num))
    (by norm_num)
  exact ⟨c, C, hc_pos, hC_pos, N₀, hbd⟩

/-- **Theorem 1 (existential arithmetic-function formulation)**: taking
$\tilde{D}(N) = \frac{1}{2} D(N)$ yields an arithmetic function satisfying
$c_1 < \tilde{D}(N) < c_2$ for all even $N \ge 2$ and
$$R(N, A) = 2 \tilde{D}(N) A^2 + O\!\left(\frac{A^2}{(\log N)^c}\right)$$
for all sufficiently large even integers $N$. -/
theorem exists_arithFunc_evenTernaryRepWeight_asymptotic :
    ∃ (D_fn : ℕ → ℝ) (c₁ c₂ ε₀ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      (∀ N : ℕ, 2 ≤ N → Even N → c₁ < D_fn N ∧ D_fn N < c₂) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
          |evenTernaryRepWeight N (windowWidthA N ε) -
              2 * D_fn N * (windowWidthA N ε) ^ 2| ≤
            C * (windowWidthA N ε) ^ 2 / (Real.log N) ^ c := by
  obtain ⟨c₁, c₂, ε₀, hc₁, hc₂, hε₀_pos, hε₀_lt1, hD_bd, hasym⟩ :=
    exists_evenTernaryRepWeight_asymptotic
  refine ⟨fun N ↦ evenSingularSeriesD N / 2, c₁ / 2, c₂ / 2, ε₀,
    half_pos hc₁, half_pos hc₂, hε₀_pos, hε₀_lt1,
    fun N hN hEven ↦ ⟨by linarith [(hD_bd N hN hEven).1], by linarith [(hD_bd N hN hEven).2]⟩,
    fun {ε} hε0 hε_lt ↦ ?_⟩
  obtain ⟨c, C, hc, hC, N₀, hbd⟩ := hasym hε0 hε_lt
  refine ⟨c, C, hc, hC, N₀, fun N hN hEven ↦ ?_⟩
  simpa only [show 2 * (evenSingularSeriesD N / 2) = evenSingularSeriesD N by ring] using
    hbd N hN hEven

/-- **Refutation of the factor-of-$2$ leading term in Theorem 1**: for the singular series
`evenSingularSeriesD` of Section 3.2, within the standing small-$\varepsilon$ regime
$0 < \varepsilon < \varepsilon_0 < 1$, the asymptotic
$R(N, A) = 2 D(N) A^2 + O(A^2 / (\log N)^c)$ fails on even integers for every $c > 0$,
$C > 0$, and $N_0 \in \mathbb{N}$. -/
theorem not_exists_evenTernaryRepWeight_two_mul :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ¬ ∃ (c C : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
          |evenTernaryRepWeight N (windowWidthA N ε) -
              2 * evenSingularSeriesD N * (windowWidthA N ε) ^ 2| ≤
            C * (windowWidthA N ε) ^ 2 / (Real.log N) ^ c := by
  obtain ⟨_, _, ε₀, _, _, hε₀_pos, hε₀_lt1, _, hasym⟩ :=
    exists_evenTernaryRepWeight_asymptotic
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, fun {ε} hε0 hε_lt ↦ ?_⟩
  obtain ⟨c', C', hc', hC', N₁, hbd'⟩ := hasym hε0 hε_lt
  rintro ⟨c, C, N₀, hc, hC, hbd⟩
  set p : ℝ := min c c'
  have hp_pos : 0 < p := lt_min hc hc'
  obtain ⟨N₂, hN₂_ge3, hN₂_log⟩ := exists_rpow_log_gt hp_pos (by positivity : 0 < C' + C)
  set K : ℕ := max N₀ (max N₁ N₂)
  set N : ℕ := K + K
  have hN_even : Even N := ⟨K, rfl⟩
  have hN_N₀ : N₀ ≤ N := by dsimp [N, K]; omega
  have hN_N₁ : N₁ ≤ N := by dsimp [N, K]; omega
  have hN_N₂ : N₂ ≤ N := by dsimp [N, K]; omega
  have hN3 : 3 ≤ N := hN₂_ge3.trans hN_N₂
  have hlogN_gt1 : 1 < Real.log N := one_lt_log_of_three_le hN3
  have hlogN_pos : 0 < Real.log N := zero_lt_one.trans hlogN_gt1
  have hLp_gt : C' + C < (Real.log N) ^ p := hN₂_log N hN_N₂
  have hLp_pos : 0 < (Real.log N) ^ p := Real.rpow_pos_of_pos hlogN_pos p
  have hLp_le_c : (Real.log N) ^ p ≤ (Real.log N) ^ c :=
    Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (min_le_left _ _)
  have hLp_le_c' : (Real.log N) ^ p ≤ (Real.log N) ^ c' :=
    Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (min_le_right _ _)
  have hEvenZ : Even (N : ℤ) := ⟨K, rfl⟩
  have hNe0 : (N : ℤ) ≠ 0 := by omega
  have hD_gt1 : 1 < evenSingularSeriesD (N : ℤ) := one_lt_evenSingularSeriesD hEvenZ hNe0
  set A : ℝ := windowWidthA N ε
  have hA_pos : 0 < A := windowWidthA_pos (by omega) ε
  have h1 : |evenTernaryRepWeight N A - evenSingularSeriesD (N : ℤ) * A ^ 2| ≤
      C' * A ^ 2 / (Real.log N) ^ p :=
    (hbd' N hN_N₁ hN_even).trans (div_le_div_of_nonneg_left (by positivity) hLp_pos hLp_le_c')
  have h2 : |evenTernaryRepWeight N A - 2 * evenSingularSeriesD (N : ℤ) * A ^ 2| ≤
      C * A ^ 2 / (Real.log N) ^ p :=
    (hbd N hN_N₀ hN_even).trans (div_le_div_of_nonneg_left (by positivity) hLp_pos hLp_le_c)
  have hDA2_eq : evenSingularSeriesD (N : ℤ) * A ^ 2 =
      (evenTernaryRepWeight N A - evenSingularSeriesD (N : ℤ) * A ^ 2) -
        (evenTernaryRepWeight N A - 2 * evenSingularSeriesD (N : ℤ) * A ^ 2) := by
    ring
  have hDA2_le : evenSingularSeriesD (N : ℤ) * A ^ 2 ≤ (C' + C) * A ^ 2 / (Real.log N) ^ p := by
    calc evenSingularSeriesD (N : ℤ) * A ^ 2
        ≤ |evenSingularSeriesD (N : ℤ) * A ^ 2| := le_abs_self _
      _ = |(evenTernaryRepWeight N A - evenSingularSeriesD (N : ℤ) * A ^ 2) -
            (evenTernaryRepWeight N A - 2 * evenSingularSeriesD (N : ℤ) * A ^ 2)| :=
          congrArg abs hDA2_eq
      _ ≤ |evenTernaryRepWeight N A - evenSingularSeriesD (N : ℤ) * A ^ 2| +
            |evenTernaryRepWeight N A - 2 * evenSingularSeriesD (N : ℤ) * A ^ 2| :=
          abs_sub _ _
      _ ≤ C' * A ^ 2 / (Real.log N) ^ p + C * A ^ 2 / (Real.log N) ^ p := add_le_add h1 h2
      _ = (C' + C) * A ^ 2 / (Real.log N) ^ p := by ring
  have hdiv_lt1 : (C' + C) / (Real.log N) ^ p < 1 := (div_lt_one hLp_pos).mpr hLp_gt
  have hlt_A2 : (C' + C) * A ^ 2 / (Real.log N) ^ p < A ^ 2 := by
    rw [show (C' + C) * A ^ 2 / (Real.log N) ^ p = ((C' + C) / (Real.log N) ^ p) * A ^ 2 by ring]
    nlinarith [sq_pos_of_pos hA_pos]
  nlinarith [sq_pos_of_pos hA_pos]

/-! ### 2. Odd-prime representation and asymptotics (Abstract) -/

/-- **Windowed odd-prime representation**: there exists $\varepsilon_0 \in (0, 1)$ such that for
every $0 < \varepsilon < \varepsilon_0$, there exists $N_0 \in \mathbb{N}$ such that every even
integer $N \ge N_0$ can be written as $N = p_1 + p_2 + 2 p_3$ in odd primes $p_1, p_2, p_3$
satisfying $N/2 - A < p_1, p_2 \le N/2 + A$ and $2 < p_3 \le A$ with
$A = N e^{-\varepsilon\sqrt{\log N}}$. -/
theorem exists_window_odd_primes_add_two_mul_eq_of_even :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
          ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
            Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧
            p₁ + p₂ + 2 * p₃ = N ∧
            (N : ℝ) / 2 - windowWidthA N ε < p₁ ∧ (p₁ : ℝ) ≤ (N : ℝ) / 2 + windowWidthA N ε ∧
            (N : ℝ) / 2 - windowWidthA N ε < p₂ ∧ (p₂ : ℝ) ≤ (N : ℝ) / 2 + windowWidthA N ε ∧
            (2 : ℝ) < p₃ ∧ (p₃ : ℝ) ≤ windowWidthA N ε := by
  obtain ⟨c₁, c₂, ε₀, hc₁, _, hε₀_pos, hε₀_lt1, hD_bd, hasym⟩ :=
    exists_evenTernaryRepWeight_asymptotic
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, fun {ε} hε0 hε_lt ↦ ?_⟩
  obtain ⟨c, C, hc, hC, N₁, hbd⟩ := hasym hε0 hε_lt
  obtain ⟨N₂, _, hN₂_log⟩ := exists_rpow_log_gt hc (show 0 < 2 * C / c₁ by positivity)
  obtain ⟨N₃, _, hN₃_exp⟩ := exists_exp_neg_sqrt_log_lt hε0 (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max 8 (max N₁ (max N₂ N₃)), fun N hN hN_even ↦ ?_⟩
  have hN8 : 8 ≤ N := (le_max_left _ _).trans hN
  have hN_N₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_N₂ : N₂ ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hN
  have hN_N₃ : N₃ ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans hN
  have hD_lo : c₁ < evenSingularSeriesD (N : ℤ) := (hD_bd N (by omega) hN_even).1
  have hlog_gt : 2 * C / c₁ < (Real.log N) ^ c := hN₂_log N hN_N₂
  have hLc_pos : 0 < (Real.log N) ^ c := lt_trans (by positivity) hlog_gt
  have hC_div_lt : C / (Real.log N) ^ c < c₁ / 2 := by
    rw [div_lt_div_iff₀ hLc_pos zero_lt_two]
    have := (div_lt_iff₀ hc₁).mp hlog_gt
    linarith
  set A : ℝ := windowWidthA N ε
  have hA_pos : 0 < A := windowWidthA_pos (by omega) ε
  have hR_bd := (abs_le.mp (hbd N hN_N₁ hN_even)).1
  have hR_pos : 0 < evenTernaryRepWeight N A := by
    have hD_sub_gt : c₁ / 2 < evenSingularSeriesD (N : ℤ) - C / (Real.log N) ^ c := by linarith
    have hcoeff_pos : 0 < (evenSingularSeriesD (N : ℤ) - C / (Real.log N) ^ c) * A ^ 2 :=
      mul_pos (lt_trans (half_pos hc₁) hD_sub_gt) (sq_pos_of_pos hA_pos)
    have hrhs_eq : evenSingularSeriesD (N : ℤ) * A ^ 2 - C * A ^ 2 / (Real.log N) ^ c =
        (evenSingularSeriesD (N : ℤ) - C / (Real.log N) ^ c) * A ^ 2 := by ring
    linarith
  obtain ⟨⟨p₁, p₂, p₃⟩, ht⟩ := exists_mem_evenTernaryPrimeTriples_of_pos hR_pos
  rw [mem_evenTernaryPrimeTriples_iff] at ht
  dsimp only at ht
  rcases ht with ⟨hp₁, hp₂, hp₃, hsum, h1lo, h1hi, h2lo, h2hi, h3lo, h3hi⟩
  have hA_lt_quarter : A < (N : ℝ) / 4 := by
    have hexp_lt : Real.exp (-ε * Real.sqrt (Real.log N)) < 1 / 4 := hN₃_exp N hN_N₃
    have hNR_pos : (0 : ℝ) < N := by positivity
    simpa [A, windowWidthA_def, mul_comm, div_eq_mul_inv] using
      mul_lt_mul_of_pos_left hexp_lt hNR_pos
  have hp₁_gt2 : 2 < p₁ := by
    have hgt2R : (2 : ℝ) < (p₁ : ℝ) := by
      have hN8R : (8 : ℝ) ≤ N := by exact_mod_cast hN8
      linarith
    exact_mod_cast hgt2R
  have hp₂_gt2 : 2 < p₂ := by
    have hgt2R : (2 : ℝ) < (p₂ : ℝ) := by
      have hN8R : (8 : ℝ) ≤ N := by exact_mod_cast hN8
      linarith
    exact_mod_cast hgt2R
  have hp₃_gt2 : 2 < p₃ := by exact_mod_cast h3lo
  have hp₁_odd : Odd p₁ := hp₁.eq_two_or_odd'.resolve_left hp₁_gt2.ne'
  have hp₂_odd : Odd p₂ := hp₂.eq_two_or_odd'.resolve_left hp₂_gt2.ne'
  have hp₃_odd : Odd p₃ := hp₃.eq_two_or_odd'.resolve_left hp₃_gt2.ne'
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁_odd, hp₂_odd, hp₃_odd, hsum,
    h1lo, h1hi, h2lo, h2hi, h3lo, h3hi⟩

/-- **Main odd-prime representation theorem**: every sufficiently large even integer $N$ is of the
form $N = p_1 + p_2 + 2 p_3$ where $p_1, p_2, p_3$ are odd primes. -/
theorem exists_odd_primes_add_two_mul_eq_of_even :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧
        p₁ + p₂ + 2 * p₃ = N := by
  obtain ⟨ε₀, hε₀_pos, _, hwin⟩ := exists_window_odd_primes_add_two_mul_eq_of_even
  obtain ⟨N₀, hN₀⟩ := hwin (half_pos hε₀_pos) (half_lt_self hε₀_pos)
  refine ⟨N₀, fun N hN hEven ↦ ?_⟩
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hodd₁, hodd₂, hodd₃, hsum, _⟩ := hN₀ N hN hEven
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hodd₁, hodd₂, hodd₃, hsum⟩

private lemma tendsto_of_even_abs_sub_le_exp {f : ℕ → ℝ} {L C ε : ℝ} {N₀ : ℕ}
    (hC : 0 ≤ C) (hε : 0 < ε)
    (hbd : ∀ N : ℕ, N₀ ≤ N → Even N → |f N - L| ≤ C * Real.exp (-ε * Real.sqrt (Real.log N))) :
    Filter.Tendsto f (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}) (nhds L) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N₁, _, hN₁⟩ := exists_exp_neg_sqrt_log_lt hε
    (show (0 : ℝ) < δ / (C + 1) by positivity)
  refine Filter.mem_of_superset
    (Filter.inter_mem_inf (Filter.mem_atTop (max N₀ N₁)) (Filter.mem_principal_self _))
    fun N hmem ↦ ?_
  have h1 := hbd N ((le_max_left _ _).trans hmem.1) hmem.2
  have h2 := hN₁ N ((le_max_right _ _).trans hmem.1)
  have hmul : (C + 1) * Real.exp (-ε * Real.sqrt (Real.log N)) < δ :=
    (mul_lt_mul_of_pos_left h2 (by linarith)).trans_eq (mul_div_cancel₀ δ (by linarith))
  have hexp_pos : 0 < Real.exp (-ε * Real.sqrt (Real.log N)) := Real.exp_pos _
  change dist (f N) L < δ
  rw [Real.dist_eq]
  exact h1.trans_lt (lt_of_le_of_lt (by nlinarith) hmul)

/-- **Main asymptotic representation theorem (Abstract)**: there exist sequences of odd primes
$p_1(N), p_2(N), p_3(N)$ defined on all sufficiently large even integers $N$ such that
$$N = p_1(N) + p_2(N) + 2 p_3(N), \qquad p_1(N) \sim \frac{N}{2}, \qquad
  p_2(N) \sim \frac{N}{2}, \qquad p_3(N) = o(N)$$
along the filter of even integers tending to $\infty$ (which is nontrivial, i.e., `NeBot`). -/
theorem exists_even_sum_odd_primes_asymptotic :
    (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}).NeBot ∧
      ∃ (p₁ p₂ p₃ : ℕ → ℕ) (N₀ : ℕ),
        (∀ N : ℕ, N₀ ≤ N → Even N →
          (p₁ N).Prime ∧ (p₂ N).Prime ∧ (p₃ N).Prime ∧
            Odd (p₁ N) ∧ Odd (p₂ N) ∧ Odd (p₃ N) ∧
            p₁ N + p₂ N + 2 * p₃ N = N) ∧
        Filter.Tendsto (fun N : ℕ ↦ (p₁ N : ℝ) / ((N : ℝ) / 2))
          (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}) (nhds 1) ∧
        Filter.Tendsto (fun N : ℕ ↦ (p₂ N : ℝ) / ((N : ℝ) / 2))
          (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}) (nhds 1) ∧
        Filter.Tendsto (fun N : ℕ ↦ (p₃ N : ℝ) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}) (nhds 0) := by
  classical
  have hneBot : (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    obtain ⟨n, hn⟩ := Filter.mem_atTop_sets.mp hs
    exact ⟨2 * n, hn (2 * n) (by omega), ⟨n, by ring⟩⟩
  obtain ⟨ε₀, hε₀_pos, _, hwin⟩ := exists_window_odd_primes_add_two_mul_eq_of_even
  set ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  obtain ⟨N₀, hN₀⟩ := hwin hε_pos (half_lt_self hε₀_pos)
  set N₁ : ℕ := max 2 N₀
  let chooseTriple : ∀ N : ℕ, ℕ × ℕ × ℕ := fun N ↦
    if h : N₁ ≤ N ∧ Even N then
      let hex := hN₀ N ((le_max_right 2 N₀).trans h.1) h.2
      (hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose)
    else (0, 0, 0)
  let p₁ : ℕ → ℕ := fun N ↦ (chooseTriple N).1
  let p₂ : ℕ → ℕ := fun N ↦ (chooseTriple N).2.1
  let p₃ : ℕ → ℕ := fun N ↦ (chooseTriple N).2.2
  have hspec : ∀ N : ℕ, N₁ ≤ N → Even N →
      (p₁ N).Prime ∧ (p₂ N).Prime ∧ (p₃ N).Prime ∧
        Odd (p₁ N) ∧ Odd (p₂ N) ∧ Odd (p₃ N) ∧
        p₁ N + p₂ N + 2 * p₃ N = N ∧
        (N : ℝ) / 2 - windowWidthA N ε < p₁ N ∧ (p₁ N : ℝ) ≤ (N : ℝ) / 2 + windowWidthA N ε ∧
        (N : ℝ) / 2 - windowWidthA N ε < p₂ N ∧ (p₂ N : ℝ) ≤ (N : ℝ) / 2 + windowWidthA N ε ∧
        (2 : ℝ) < p₃ N ∧ (p₃ N : ℝ) ≤ windowWidthA N ε := by
    intro N hN hEven
    have hcond : N₁ ≤ N ∧ Even N := ⟨hN, hEven⟩
    have hct : chooseTriple N =
        let hex := hN₀ N ((le_max_right 2 N₀).trans hN) hEven
        (hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose) :=
      dite_eq_left hcond
    dsimp only [p₁, p₂, p₃]
    rw [hct]
    exact (hN₀ N ((le_max_right 2 N₀).trans hN) hEven).choose_spec.choose_spec.choose_spec
  refine ⟨hneBot, p₁, p₂, p₃, N₁,
    fun N hN hEven ↦ by
      obtain ⟨hp₁, hp₂, hp₃, ho₁, ho₂, ho₃, hsum, _⟩ := hspec N hN hEven
      exact ⟨hp₁, hp₂, hp₃, ho₁, ho₂, ho₃, hsum⟩,
    ?_, ?_, ?_⟩
  · refine tendsto_of_even_abs_sub_le_exp (C := 2) (N₀ := N₁) (by norm_num) hε_pos
      fun N hN hEven ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, hlo, hhi, _⟩ := hspec N hN hEven
    have hNR_pos : (0 : ℝ) < N := by
      exact_mod_cast (by have := (le_max_left 2 N₀).trans hN; omega : 0 < N)
    have hhalf_pos : (0 : ℝ) < (N : ℝ) / 2 := half_pos hNR_pos
    have hdiff : |(p₁ N : ℝ) - (N : ℝ) / 2| ≤ windowWidthA N ε :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiv_eq : (p₁ N : ℝ) / ((N : ℝ) / 2) - 1 = ((p₁ N : ℝ) - (N : ℝ) / 2) / ((N : ℝ) / 2) := by
      field_simp [hhalf_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hhalf_pos]
    calc |(p₁ N : ℝ) - (N : ℝ) / 2| / ((N : ℝ) / 2)
        ≤ windowWidthA N ε / ((N : ℝ) / 2) := div_le_div_of_nonneg_right hdiff hhalf_pos.le
      _ = 2 * Real.exp (-ε * Real.sqrt (Real.log N)) := by
          rw [windowWidthA_def]; field_simp [hNR_pos.ne']
  · refine tendsto_of_even_abs_sub_le_exp (C := 2) (N₀ := N₁) (by norm_num) hε_pos
      fun N hN hEven ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, hlo, hhi, _⟩ := hspec N hN hEven
    have hNR_pos : (0 : ℝ) < N := by
      exact_mod_cast (by have := (le_max_left 2 N₀).trans hN; omega : 0 < N)
    have hhalf_pos : (0 : ℝ) < (N : ℝ) / 2 := half_pos hNR_pos
    have hdiff : |(p₂ N : ℝ) - (N : ℝ) / 2| ≤ windowWidthA N ε :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiv_eq : (p₂ N : ℝ) / ((N : ℝ) / 2) - 1 = ((p₂ N : ℝ) - (N : ℝ) / 2) / ((N : ℝ) / 2) := by
      field_simp [hhalf_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hhalf_pos]
    calc |(p₂ N : ℝ) - (N : ℝ) / 2| / ((N : ℝ) / 2)
        ≤ windowWidthA N ε / ((N : ℝ) / 2) := div_le_div_of_nonneg_right hdiff hhalf_pos.le
      _ = 2 * Real.exp (-ε * Real.sqrt (Real.log N)) := by
          rw [windowWidthA_def]; field_simp [hNR_pos.ne']
  · refine tendsto_of_even_abs_sub_le_exp (C := 1) (N₀ := N₁) (by norm_num) hε_pos
      fun N hN hEven ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h3hi⟩ := hspec N hN hEven
    have hNR_pos : (0 : ℝ) < N := by
      exact_mod_cast (by have := (le_max_left 2 N₀).trans hN; omega : 0 < N)
    rw [sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNR_pos.le)]
    calc (p₃ N : ℝ) / (N : ℝ) ≤ windowWidthA N ε / (N : ℝ) :=
          div_le_div_of_nonneg_right h3hi hNR_pos.le
      _ = 1 * Real.exp (-ε * Real.sqrt (Real.log N)) := by
          rw [windowWidthA_def]; field_simp [hNR_pos.ne']

end Papers.arxiv_1404_3296
