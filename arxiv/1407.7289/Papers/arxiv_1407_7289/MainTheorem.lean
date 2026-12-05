module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JinHua Fei, "Hardy-Littlewood Conjecture and
   Exceptional real Zero", arXiv:1407.7289 (v1), https://arxiv.org/abs/1407.7289. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_1407_7289.CharacterSums
public import Papers.arxiv_1407_7289.GoldbachAdditive
public import Papers.arxiv_1407_7289.SecondMomentLower
public import Papers.arxiv_1407_7289.SecondMomentUpper

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Conditional Upper Bound on Exceptional Real Zeros under the Hardy–Littlewood Conjecture

Synthesizes the First Part lower bound (`SecondMomentLower`) and Second Part Landau–Page upper
bound (`SecondMomentUpper`) to prove the main theorem and closing extended-moduli remark of
`arXiv:1407.7289v1` (`main.tex`), together with concrete
intended-domain non-vacuity witnesses on composite and extended moduli.

## Main declarations

- `Papers.«arxiv-1407.7289».synthesis_normalized_rpow_ineq`: normalized comparison inequality
  `x^{2β - 2} ≤ 1 - d / 4 + 20500 / log x + d m / (2x) + C m³ log² x exp(-c₁ √(log x))`
  combining the First Part and Second Part moment bounds.
- `Papers.«arxiv-1407.7289».synthesis_rpow_bound_at_scale`: specialization at
  `log x = ((4 / c₃) log m)²` yielding `x^{2β - 2} ≤ 1 - d / 4 + c₄ / log² m`.
- `Papers.«arxiv-1407.7289».large_moduli_exceptionalZero_bound`: conditional bound
  `β ≤ 1 - c / log² m` for all sufficiently large moduli `m` and odd primitive quadratic characters.
- `Papers.«arxiv-1407.7289».small_moduli_real_zero_bound`: unconditional positive gap
  `β ≤ 1 - c / log² m` across all bounded moduli `3 ≤ m ≤ M₀` and nonprincipal characters.
- `Papers.«arxiv-1407.7289».unified_odd_primitive_real_zero_bound`: unified conditional bound
  `β ≤ 1 - c / log² m` for all `m ≥ 3` and all odd primitive quadratic characters modulo `m`.
- `Papers.«arxiv-1407.7289».theorem_exceptionalZero_bound` and
  `Papers.«arxiv-1407.7289».theorem_exceptionalZero_bound_odd_general`: the main theorem for odd
  squarefree moduli `q ≡ 3 (mod 4)`.
- `Papers.«arxiv-1407.7289».remark_extended_moduli_4q`,
  `Papers.«arxiv-1407.7289».remark_extended_moduli_8q`, and
  `Papers.«arxiv-1407.7289».remark_extended_moduli_8q_odd_char`: the closing remark extending the
  bound to moduli `4q` (`q ≡ 1 (mod 4)`) and `8q` (`q ≡ 3 (mod 4)`).
- `Papers.«arxiv-1407.7289».nonvacuity_composite_odd_modulus_15`,
  `Papers.«arxiv-1407.7289».nonvacuity_extended_4q_modulus_20`, and
  `Papers.«arxiv-1407.7289».nonvacuity_extended_8q_modulus_24`: concrete non-degenerate witnesses
  jointly inhabiting all hypotheses on composite modulus `15`, `4q = 20`, and `8q = 24`.

## Source correspondence

- `main.tex` (`arXiv:1407.7289v1`):
  - Lines 67–69 (`Theorem`): `Papers.«arxiv-1407.7289».theorem_exceptionalZero_bound`,
    `Papers.«arxiv-1407.7289».theorem_exceptionalZero_bound_odd_general`.
  - Lines 238–251 (`PROOF OF THEOREM`, synthesis of first and second parts):
    `Papers.«arxiv-1407.7289».synthesis_normalized_rpow_ineq`.
  - Lines 254–257 (scale choice `log x = ((4 / c₃) log q)²`):
    `Papers.«arxiv-1407.7289».synthesis_rpow_bound_at_scale`.
  - Lines 258–272 (large-modulus threshold `log q ≥ √(8 c₄ / d)` and final bound):
    `Papers.«arxiv-1407.7289».large_moduli_exceptionalZero_bound`,
    `Papers.«arxiv-1407.7289».small_moduli_real_zero_bound`,
    `Papers.«arxiv-1407.7289».unified_odd_primitive_real_zero_bound`.
  - Line 275 (closing remark on moduli `4q` for `q ≡ 1 (mod 4)` and `8q` for `q ≡ 3 (mod 4)`):
    `Papers.«arxiv-1407.7289».remark_extended_moduli_4q`,
    `Papers.«arxiv-1407.7289».remark_extended_moduli_8q`,
    `Papers.«arxiv-1407.7289».remark_extended_moduli_8q_odd_char`.
-/

public section

namespace Papers.arxiv_1407_7289

open Complex Finset Real

/-! ### Elementary analytic inequalities for the scale synthesis -/

private lemma log_three_gt_one : 1 < Real.log 3 := by
  have h : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h

private lemma log_gt_one_of_three_le {m : ℕ} (hm : 3 ≤ m) : 1 < Real.log m :=
  log_three_gt_one.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hm))

private lemma log_sq_mul_exp_neg_sqrt_le {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    Real.log x ^ 2 * Real.exp (-c * Real.sqrt (Real.log x)) ≤ (4 / c) ^ 4 := by
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let u : ℝ := Real.sqrt (Real.log x)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt hlog_nn
  have hu4 : Real.log x ^ 2 = u ^ 4 := by rw [← hu_sq]; ring
  have h1 : c * u / 4 ≤ Real.exp (c * u / 4) := by
    linarith [Real.add_one_le_exp (c * u / 4)]
  have hpow : (c * u / 4) ^ 4 ≤ Real.exp (c * u) := by
    calc (c * u / 4) ^ 4
        ≤ Real.exp (c * u / 4) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = Real.exp ((4 : ℕ) * (c * u / 4)) := (Real.exp_nat_mul _ 4).symm
      _ = Real.exp (c * u) := by congr 1; push_cast; ring
  have hu4_le : u ^ 4 ≤ (4 / c) ^ 4 * Real.exp (c * u) := by
    have hid : u ^ 4 = (4 / c) ^ 4 * (c * u / 4) ^ 4 := by field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [hu4]
  calc u ^ 4 * Real.exp (-c * u)
      ≤ ((4 / c) ^ 4 * Real.exp (c * u)) * Real.exp (-c * u) :=
        mul_le_mul_of_nonneg_right hu4_le (Real.exp_pos _).le
    _ = (4 / c) ^ 4 * (Real.exp (c * u) * Real.exp (-(c * u))) := by
        rw [show -c * u = -(c * u) by ring]
        ring
    _ = (4 / c) ^ 4 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma inv_le_four_div_log_sq {y : ℝ} (hy : 3 ≤ y) :
    y⁻¹ ≤ 4 / Real.log y ^ 2 := by
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y :=
    zero_lt_one.trans (log_three_gt_one.trans_le (Real.log_le_log (by norm_num) hy))
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have h2 : Real.log y ≤ 2 * Real.sqrt y := by
    rw [Real.log_sqrt hy_pos.le] at h1
    linarith
  have h3 : Real.log y ^ 2 ≤ 4 * y :=
    (pow_le_pow_left₀ hlogy_pos.le h2 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hy_pos.le]; norm_num)
  rw [inv_eq_one_div, div_le_div_iff₀ hy_pos (pow_pos hlogy_pos 2)]
  linarith

/-! ### Synthesis of lower and upper second-moment bounds -/

/-- Normalized inequality combining the conditional Goldbach lower bound and the Landau–Page upper
bound on `primeExpSumSecondMoment`: for every modulus `m ≥ M_hl`, every odd primitive quadratic
character `χ` modulo `m` with real zero `β ∈ [1 - c₀ / (log m + 2), 1)`, and every `x ≥ m⁴` with
`m ≤ exp(c₁ √(log x))`,
`x^{2β - 2} ≤ 1 - d / 4 + 20500 / log x + d m / (2 x) + C m³ log² x exp(-c₁ √(log x))`. -/
theorem synthesis_normalized_rpow_ineq
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ (M_hl : ℕ) (c₀ c₁ C : ℝ),
      4 ≤ M_hl ∧ 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ c₁ ≤ 1 / 4 ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (m : ℕ) [NeZero m], M_hl ≤ m →
        ∀ (χ : DirichletCharacter ℂ m), χ.IsPrimitive → χ.IsQuadratic → ¬ χ.Even →
          ∀ β : ℝ, 1 - c₀ / (Real.log m + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            ∀ x : ℝ, (m : ℝ) ^ 4 ≤ x → (m : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
              x ^ (2 * β - 2) ≤
                1 - Real.twinPrimeConstant / 4 + 20500 / Real.log x +
                  (Real.twinPrimeConstant * m) / (2 * x) +
                  C * (m : ℝ) ^ 3 * Real.log x ^ 2 *
                    Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  obtain ⟨q₀, _, hfirst_odd⟩ := first_part_lower_bound_odd hHL
  obtain ⟨m₀, hm₀_4, hfirst_even⟩ := first_part_lower_bound_even hHL
  obtain ⟨c₀, c₁, C_sq, hc₀_pos, hc₀_40, hc₁_pos, hc₁_4, hC_sq_pos, hLP, hsecond⟩ :=
    second_part_asymptotic_upper_bound
  let M_hl : ℕ := max q₀ m₀
  have hM_4 : 4 ≤ M_hl := hm₀_4.trans (le_max_right _ _)
  refine ⟨M_hl, c₀, c₁, C_sq, hM_4, hc₀_pos, hc₀_40, hc₁_pos, hc₁_4, hC_sq_pos,
    fun q _ χ hχ β hβ_lo hβ_lt hLβ ↦
      let ⟨hq, _, hu1, hu2⟩ := hLP q χ hχ β hβ_lo hβ_lt hLβ
      ⟨hq, hu1, hu2⟩,
    fun m _ hm_ge χ hprim hquad hodd β hβ_lo hβ_lt hLβ x hx4 hm_exp ↦ ?_⟩
  have hm3 : 3 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm_r : (4 : ℝ) ≤ m := by exact_mod_cast (hM_4.trans hm_ge)
  have hm4_ge : (256 : ℝ) ≤ (m : ℝ) ^ 4 := by
    have hm2 : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hm3' : (64 : ℝ) ≤ (m : ℝ) ^ 3 := by
      calc (64 : ℝ) = 16 * 4 := by norm_num
        _ ≤ (m : ℝ) ^ 2 * m := mul_le_mul hm2 hm_r (by positivity) (by positivity)
        _ = (m : ℝ) ^ 3 := by ring
    calc (256 : ℝ) = 64 * 4 := by norm_num
      _ ≤ (m : ℝ) ^ 3 * m := mul_le_mul hm3' hm_r (by positivity) (by positivity)
      _ = (m : ℝ) ^ 4 := by ring
  have hx4' : 4 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
  have hβ_pos : 0 < β := by
    have : c₀ / (Real.log m + 2) ≤ 1 / 80 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ m)]
    linarith
  have hlo : ((m : ℝ) * Real.twinPrimeConstant * x ^ 2) /
      (4 * (m.totient : ℝ) * Real.log x ^ 2) -
      (Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) /
        (2 * (m.totient : ℝ) * Real.log x ^ 2) ≤
      (primeExpSumSecondMoment x m).re := by
    rcases Nat.even_or_odd m with hm_ev | hm_od
    · have hev := hfirst_even m hm_ev ((le_max_right _ _).trans hm_ge) x hx4
      have hsub_le :
          (Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) /
            (4 * (m.totient : ℝ) * Real.log x ^ 2) ≤
            (Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) /
              (2 * (m.totient : ℝ) * Real.log x ^ 2) := by
        have hnn :
            0 ≤ (Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) /
              ((m.totient : ℝ) * Real.log x ^ 2) :=
          div_nonneg (mul_nonneg (mul_nonneg Real.twinPrimeConstant_pos.le (sq_nonneg _))
            hx_pos.le) (by positivity)
        have h1 :
            (Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) /
              (4 * (m.totient : ℝ) * Real.log x ^ 2) =
              (1 / 4) * ((Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) /
                ((m.totient : ℝ) * Real.log x ^ 2)) := by ring
        have h2 :
            (Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) /
              (2 * (m.totient : ℝ) * Real.log x ^ 2) =
              (1 / 2) * ((Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) /
                ((m.totient : ℝ) * Real.log x ^ 2)) := by ring
        linarith
      linarith
    · exact hfirst_odd m hm_od ((le_max_left _ _).trans hm_ge) x hx4
  have hhi := hsecond m hm3 χ hprim hquad hodd β hβ_lo hβ_lt hLβ x hx4' hm_exp
  have hcomb := hlo.trans hhi
  let invW : ℝ := ((m.totient : ℝ) * Real.log x ^ 2) / ((m : ℝ) * x ^ 2)
  have hinvW_pos : 0 < invW := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hinvW_pos.le
  have hrpow_div : x ^ (2 * β) / x ^ 2 = x ^ (2 * β - 2) := by
    rw [Real.rpow_sub hx_pos, Real.rpow_two]
  have h1 : invW * (((m : ℝ) * Real.twinPrimeConstant * x ^ 2) /
      (4 * (m.totient : ℝ) * Real.log x ^ 2) -
      (Real.twinPrimeConstant * (m : ℝ) ^ 2 * x) /
        (2 * (m.totient : ℝ) * Real.log x ^ 2)) =
      Real.twinPrimeConstant / 4 - (Real.twinPrimeConstant * m) / (2 * x) := by
    dsimp only [invW]
    field_simp
  have h2 : invW * (((m : ℝ) * x ^ 2) / ((m.totient : ℝ) * Real.log x ^ 2) -
      ((m : ℝ) * x ^ (2 * β)) / ((m.totient : ℝ) * β ^ 2 * Real.log x ^ 2) +
      20500 * ((m : ℝ) * x ^ 2) / ((m.totient : ℝ) * Real.log x ^ 3) +
      C_sq * (m : ℝ) ^ 3 * x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x))) =
      1 - x ^ (2 * β - 2) / β ^ 2 + 20500 / Real.log x +
        ((m.totient : ℝ) / m) *
          (C_sq * (m : ℝ) ^ 3 * Real.log x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
    dsimp only [invW]
    rw [← hrpow_div]
    field_simp
  rw [h1, h2] at hmul
  have htot_div_le : (m.totient : ℝ) / m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.totient_le m
  have hexp_term_le : ((m.totient : ℝ) / m) *
      (C_sq * (m : ℝ) ^ 3 * Real.log x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x))) ≤
      C_sq * (m : ℝ) ^ 3 * Real.log x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
    mul_le_of_le_one_left (by positivity) htot_div_le
  have hβ_sq_le : β ^ 2 ≤ 1 := pow_le_one₀ hβ_pos.le hβ_lt.le
  have hrpow_le_div : x ^ (2 * β - 2) ≤ x ^ (2 * β - 2) / β ^ 2 :=
    le_div_self (Real.rpow_nonneg hx_pos.le _) (pow_pos hβ_pos 2) hβ_sq_le
  linarith

/-- Scale-specialized synthesis inequality: choosing `x = exp(((4 / c₃) * log m)²)` with
`c₃ = c₁ / 2` yields an explicit constant `c₄ > 0` such that
`x^{2β - 2} ≤ 1 - d / 4 + c₄ / log² m` for all `m ≥ M_hl`. -/
theorem synthesis_rpow_bound_at_scale
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ (M_hl : ℕ) (c₀ c₃ c₄ : ℝ),
      4 ≤ M_hl ∧ 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₃ ∧ c₃ ≤ 1 / 8 ∧ 0 < c₄ ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (m : ℕ) [NeZero m], M_hl ≤ m →
        ∀ (χ : DirichletCharacter ℂ m), χ.IsPrimitive → χ.IsQuadratic → ¬ χ.Even →
          ∀ β : ℝ, 1 - c₀ / (Real.log m + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            let x : ℝ := Real.exp ((4 / c₃ * Real.log m) ^ 2)
            x ^ (2 * β - 2) ≤ 1 - Real.twinPrimeConstant / 4 + c₄ / Real.log m ^ 2) := by
  obtain ⟨M_hl, c₀, c₁, C_sq, hM_4, hc₀_pos, hc₀_40, hc₁_pos, hc₁_4, hC_sq_pos, hLP, hnorm⟩ :=
    synthesis_normalized_rpow_ineq hHL
  let c₃ : ℝ := c₁ / 2
  have hc₃_pos : 0 < c₃ := by dsimp only [c₃]; linarith
  have hc₃_8 : c₃ ≤ 1 / 8 := by dsimp only [c₃]; linarith
  let c₄ : ℝ := 20500 * (c₃ / 4) ^ 2 + 4 + 4 * C_sq * (4 / c₃) ^ 4
  have hc₄_pos : 0 < c₄ := by positivity
  refine ⟨M_hl, c₀, c₃, c₄, hM_4, hc₀_pos, hc₀_40, hc₃_pos, hc₃_8, hc₄_pos, hLP,
    fun m _ hm_ge χ hprim hquad hodd β hβ_lo hβ_lt hLβ ↦ ?_⟩
  intro x
  have hx_pos : 0 < x := Real.exp_pos _
  have hm3 : 3 ≤ m := by omega
  have hm_r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlogm_gt1 : 1 < Real.log m := log_gt_one_of_three_le hm3
  have hlogm_pos : 0 < Real.log m := zero_lt_one.trans hlogm_gt1
  have hlogx : Real.log x = (4 / c₃ * Real.log m) ^ 2 := Real.log_exp _
  have hsqrtx : Real.sqrt (Real.log x) = 4 / c₃ * Real.log m := by
    rw [hlogx, Real.sqrt_sq (by positivity)]
  have h4c₃_ge : (32 : ℝ) ≤ 4 / c₃ := by
    rw [le_div_iff₀ hc₃_pos]
    linarith
  have hlogx_ge_4logm : 4 * Real.log m ≤ (4 / c₃ * Real.log m) ^ 2 := by
    have h1 : 4 ≤ (4 / c₃) ^ 2 * Real.log m := by nlinarith
    nlinarith
  have hm4_eq_exp : (m : ℝ) ^ 4 = Real.exp (4 * Real.log m) := by
    rw [show (4 : ℝ) * Real.log m = (4 : ℕ) * Real.log m by norm_num, Real.exp_nat_mul,
      Real.exp_log hm_pos]
  have hx_ge_m4 : (m : ℝ) ^ 4 ≤ x := by
    rw [hm4_eq_exp]
    exact Real.exp_le_exp.mpr hlogx_ge_4logm
  have hm_le_exp : (m : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) := by
    have hc1_eq : c₁ * Real.sqrt (Real.log x) = 8 * Real.log m := by
      rw [hsqrtx]
      dsimp only [c₃]
      field_simp
      ring
    nth_rw 1 [← Real.exp_log hm_pos]
    rw [hc1_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hineq := hnorm m hm_ge χ hprim hquad hodd β hβ_lo hβ_lt hLβ x hx_ge_m4 hm_le_exp
  have ht1 : 20500 / Real.log x = (20500 * (c₃ / 4) ^ 2) / Real.log m ^ 2 := by
    rw [hlogx]
    field_simp
  have hm_inv_le : (m : ℝ)⁻¹ ≤ 4 / Real.log m ^ 2 := inv_le_four_div_log_sq hm_r
  have ht2 : (Real.twinPrimeConstant * m) / (2 * x) ≤ 4 / Real.log m ^ 2 := by
    have hd_le1 : Real.twinPrimeConstant ≤ 1 := Real.twinPrimeConstant_le_one
    have hx_ge_m2 : (m : ℝ) ^ 2 ≤ x := by
      have hm2_le_m4 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        nlinarith
      exact hm2_le_m4.trans hx_ge_m4
    have h1 : (Real.twinPrimeConstant * m) / (2 * x) ≤ (m : ℝ) / x := by
      rw [div_le_div_iff₀ (by positivity) hx_pos]
      nlinarith [mul_pos hm_pos hx_pos]
    have h2 : (m : ℝ) / x ≤ (m : ℝ)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hx_pos hm_pos]
      nlinarith
    exact (h1.trans h2).trans hm_inv_le
  have ht3 : C_sq * (m : ℝ) ^ 3 * Real.log x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
      (4 * C_sq * (4 / c₃) ^ 4) / Real.log m ^ 2 := by
    have hx1 : 1 ≤ x := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ m)
      linarith
    have hexp_split : Real.exp (-c₁ * Real.sqrt (Real.log x)) =
        Real.exp (-c₃ * Real.sqrt (Real.log x)) * Real.exp (-(4 * Real.log m)) := by
      have hid : -c₁ * Real.sqrt (Real.log x) =
          -c₃ * Real.sqrt (Real.log x) + -(4 * Real.log m) := by
        rw [hsqrtx]
        dsimp only [c₃]
        field_simp
        ring
      rw [hid, Real.exp_add]
    have hlog_exp : Real.log x ^ 2 * Real.exp (-c₃ * Real.sqrt (Real.log x)) ≤ (4 / c₃) ^ 4 :=
      log_sq_mul_exp_neg_sqrt_le hc₃_pos hx1
    have hexp_m4 : (m : ℝ) ^ 3 * Real.exp (-(4 * Real.log m)) = (m : ℝ)⁻¹ := by
      rw [Real.exp_neg, ← hm4_eq_exp]
      field_simp
    calc C_sq * (m : ℝ) ^ 3 * Real.log x ^ 2 * Real.exp (-c₁ * Real.sqrt (Real.log x))
        = C_sq * (Real.log x ^ 2 * Real.exp (-c₃ * Real.sqrt (Real.log x))) *
            ((m : ℝ) ^ 3 * Real.exp (-(4 * Real.log m))) := by
          rw [hexp_split]; ring
      _ = C_sq * (Real.log x ^ 2 * Real.exp (-c₃ * Real.sqrt (Real.log x))) * (m : ℝ)⁻¹ := by
          rw [hexp_m4]
      _ ≤ C_sq * (4 / c₃) ^ 4 * (4 / Real.log m ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_exp hC_sq_pos.le) hm_inv_le
            (by positivity) (by positivity)
      _ = (4 * C_sq * (4 / c₃) ^ 4) / Real.log m ^ 2 := by ring
  have hc4_sum : c₄ / Real.log m ^ 2 =
      (20500 * (c₃ / 4) ^ 2) / Real.log m ^ 2 + 4 / Real.log m ^ 2 +
        (4 * C_sq * (4 / c₃) ^ 4) / Real.log m ^ 2 := by
    dsimp only [c₄]
    ring
  linarith

/-- Conditional exceptional-zero upper bound for all sufficiently large moduli `m ≥ M_cut`:
assuming `Nat.HardyLittlewoodGoldbachConjecture`, there exist `M_cut ≥ 4`, `c₀ ∈ (0, 1/40]`, and
`c_large > 0` such that for every `m ≥ M_cut` and every odd primitive quadratic character `χ`
modulo `m` with real zero `β ∈ [1 - c₀ / (log m + 2), 1)`, `β ≤ 1 - c_large / log² m`. -/
theorem large_moduli_exceptionalZero_bound
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ (M_cut : ℕ) (c₀ c_large : ℝ),
      4 ≤ M_cut ∧ 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c_large ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (m : ℕ) [NeZero m], M_cut ≤ m →
        ∀ (χ : DirichletCharacter ℂ m), χ.IsPrimitive → χ.IsQuadratic → ¬ χ.Even →
          ∀ β : ℝ, 1 - c₀ / (Real.log m + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            β ≤ 1 - c_large / Real.log m ^ 2) := by
  obtain ⟨M_hl, c₀, c₃, c₄, hM_4, hc₀_pos, hc₀_40, hc₃_pos, _, hc₄_pos, hLP, hscale⟩ :=
    synthesis_rpow_bound_at_scale hHL
  have hd_pos : 0 < Real.twinPrimeConstant := Real.twinPrimeConstant_pos
  have hd_le1 : Real.twinPrimeConstant ≤ 1 := Real.twinPrimeConstant_le_one
  let M_cut : ℕ := max M_hl ⌈Real.exp (Real.sqrt (8 * c₄ / Real.twinPrimeConstant))⌉₊
  have hM_cut_4 : 4 ≤ M_cut := hM_4.trans (le_max_left _ _)
  have h8d_gt1 : 1 < 8 / (8 - Real.twinPrimeConstant) := by
    rw [one_lt_div (by linarith)]
    linarith
  let c_large : ℝ := (c₃ ^ 2 / 32) * Real.log (8 / (8 - Real.twinPrimeConstant))
  have hc_large_pos : 0 < c_large := mul_pos (by positivity) (Real.log_pos h8d_gt1)
  refine ⟨M_cut, c₀, c_large, hM_cut_4, hc₀_pos, hc₀_40, hc_large_pos, hLP,
    fun m _ hm_cut χ hprim hquad hodd β hβ_lo hβ_lt hLβ ↦ ?_⟩
  have hm_hl : M_hl ≤ m := (le_max_left _ _).trans hm_cut
  have hm_ceil : ⌈Real.exp (Real.sqrt (8 * c₄ / Real.twinPrimeConstant))⌉₊ ≤ m :=
    (le_max_right _ _).trans hm_cut
  have hexp_le_m : Real.exp (Real.sqrt (8 * c₄ / Real.twinPrimeConstant)) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)
  have hsqrt_le_logm : Real.sqrt (8 * c₄ / Real.twinPrimeConstant) ≤ Real.log m := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le_m
  have hlogm_pos : 0 < Real.log m := zero_lt_one.trans (log_gt_one_of_three_le (by omega))
  have hlogm_sq_ge : 8 * c₄ / Real.twinPrimeConstant ≤ Real.log m ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_logm 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hc₄_div_le : c₄ / Real.log m ^ 2 ≤ Real.twinPrimeConstant / 8 := by
    rw [div_le_div_iff₀ (pow_pos hlogm_pos 2) (by norm_num)]
    have h1 := (div_le_iff₀ hd_pos).mp hlogm_sq_ge
    linarith
  let x : ℝ := Real.exp ((4 / c₃ * Real.log m) ^ 2)
  have hx_pos : 0 < x := Real.exp_pos _
  have hrpow_le : x ^ (2 * β - 2) ≤ 1 - Real.twinPrimeConstant / 8 := by
    have h1 := hscale m hm_hl χ hprim hquad hodd β hβ_lo hβ_lt hLβ
    dsimp only at h1
    linarith
  have hlog_ineq : Real.log (x ^ (2 * β - 2)) ≤ Real.log (1 - Real.twinPrimeConstant / 8) :=
    Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hrpow_le
  rw [Real.log_rpow hx_pos] at hlog_ineq
  have hlog_eq_neg : Real.log (1 - Real.twinPrimeConstant / 8) =
      -Real.log (8 / (8 - Real.twinPrimeConstant)) := by
    have hinv : 1 - Real.twinPrimeConstant / 8 = (8 / (8 - Real.twinPrimeConstant))⁻¹ := by
      field_simp
    rw [hinv, Real.log_inv]
  have hlogx : Real.log x = (16 / c₃ ^ 2) * Real.log m ^ 2 := by
    dsimp only [x]
    rw [Real.log_exp]
    ring
  rw [hlog_eq_neg, hlogx] at hlog_ineq
  have hdiv : 2 * β - 2 ≤ -Real.log (8 / (8 - Real.twinPrimeConstant)) /
      ((16 / c₃ ^ 2) * Real.log m ^ 2) :=
    (le_div_iff₀ (by positivity)).mpr hlog_ineq
  have hsimp : -Real.log (8 / (8 - Real.twinPrimeConstant)) / ((16 / c₃ ^ 2) * Real.log m ^ 2) =
      -2 * (c_large / Real.log m ^ 2) := by
    dsimp only [c_large]
    field_simp
    ring
  rw [hsimp] at hdiv
  linarith

/-! ### Bounded moduli, non-exceptional real zeros, and unified odd-character theorem -/

/-- Unconditional positive zero-free gap below `s = 1` across any finite range of moduli
`3 ≤ m ≤ M_cut`: there exists `c_small > 0` such that for every `3 ≤ m ≤ M_cut`, every nonprincipal
Dirichlet character `χ ≠ 1` modulo `m`, and every real zero `β ∈ ℝ` of `χ.LFunction`,
`β ≤ 1 - c_small / log² m`. -/
theorem small_moduli_real_zero_bound (M_cut : ℕ) :
    ∃ c_small : ℝ, 0 < c_small ∧
      ∀ (m : ℕ) [NeZero m], 3 ≤ m → m ≤ M_cut →
        ∀ (χ : DirichletCharacter ℂ m), χ ≠ 1 →
          ∀ β : ℝ, χ.LFunction (β : ℂ) = 0 →
            β ≤ 1 - c_small / Real.log m ^ 2 := by
  classical
  obtain ⟨c₀, _, _, hc₀_pos, _, _, _, _, hLP, _⟩ := second_part_asymptotic_upper_bound
  let gapAt : ℕ → ℝ := fun m ↦
    if hm : 3 ≤ m then
      if hex : ∃ (χ : DirichletCharacter ℂ m) (β : ℝ),
          χ ≠ 1 ∧ 1 - c₀ / (Real.log m + 2) ≤ β ∧ β < 1 ∧
            @DirichletCharacter.LFunction m ⟨by omega⟩ χ (β : ℂ) = 0
      then (1 - hex.choose_spec.choose) * Real.log m ^ 2
      else 1
    else 1
  let S : Finset ℕ := Finset.Icc 3 (max M_cut 3)
  have hS_ne : S.Nonempty := ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  have hgap_pos : ∀ m ∈ S, 0 < gapAt m := fun m _ ↦ by
    dsimp only [gapAt]
    split_ifs with hm hex
    · have hlog_pos : 0 < Real.log m := zero_lt_one.trans (log_gt_one_of_three_le hm)
      have hspec := hex.choose_spec.choose_spec
      have hsub_pos : 0 < 1 - hex.choose_spec.choose := sub_pos.mpr hspec.2.2.1
      positivity
    · exact zero_lt_one
    · exact zero_lt_one
  let c₁ : ℝ := S.inf' hS_ne gapAt
  have hc₁_pos : 0 < c₁ := (Finset.lt_inf'_iff _).mpr hgap_pos
  let c_small : ℝ := min c₁ (c₀ / 3)
  refine ⟨c_small, lt_min hc₁_pos (by positivity), fun m _ hm3 hm_le χ hχ β hLβ ↦ ?_⟩
  have hlogm_gt1 : 1 < Real.log m := log_gt_one_of_three_le hm3
  have hlogm_pos : 0 < Real.log m := zero_lt_one.trans hlogm_gt1
  have hβ_lt1 : β < 1 := by
    by_contra hge1
    push Not at hge1
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simpa using hge1) hLβ
  by_cases hβ_lo : 1 - c₀ / (Real.log m + 2) ≤ β
  · have hm_mem : m ∈ S := Finset.mem_Icc.mpr ⟨hm3, hm_le.trans (le_max_left _ _)⟩
    have hex : ∃ (χ' : DirichletCharacter ℂ m) (β' : ℝ),
        χ' ≠ 1 ∧ 1 - c₀ / (Real.log m + 2) ≤ β' ∧ β' < 1 ∧
          @DirichletCharacter.LFunction m ⟨by omega⟩ χ' (β' : ℂ) = 0 :=
      ⟨χ, β, hχ, hβ_lo, hβ_lt1, by convert hLβ⟩
    have hgap_eq : gapAt m = (1 - β) * Real.log m ^ 2 := by
      dsimp only [gapAt]
      split_ifs
      let χ₀ := hex.choose
      let β₀ := hex.choose_spec.choose
      obtain ⟨hχ₀, hβ₀_lo, hβ₀_lt, hLβ₀⟩ := hex.choose_spec.choose_spec
      have hLβ₀' : χ₀.LFunction (β₀ : ℂ) = 0 := by convert hLβ₀
      obtain ⟨_, _, huniq_β, huniq_χ⟩ := hLP m χ₀ hχ₀ β₀ hβ₀_lo hβ₀_lt hLβ₀'
      have hχ_eq : χ = χ₀ := huniq_χ χ hχ β hβ_lo hβ_lt1 hLβ
      subst hχ_eq
      have hβ_eq : β = β₀ := huniq_β β hβ_lo hβ_lt1 hLβ
      rw [hβ_eq]
    have hc_le : c_small ≤ (1 - β) * Real.log m ^ 2 :=
      (min_le_left _ _).trans ((Finset.inf'_le gapAt hm_mem).trans_eq hgap_eq)
    have hdiv : c_small / Real.log m ^ 2 ≤ 1 - β :=
      (div_le_iff₀ (pow_pos hlogm_pos 2)).mpr hc_le
    linarith
  · push Not at hβ_lo
    have hden_le : Real.log m + 2 ≤ 3 * Real.log m ^ 2 := by nlinarith
    have hfrac : (c₀ / 3) / Real.log m ^ 2 ≤ c₀ / (Real.log m + 2) := by
      rw [div_div, mul_comm 3, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hc_le : c_small / Real.log m ^ 2 ≤ (c₀ / 3) / Real.log m ^ 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith

/-- Unified conditional real-zero bound for all odd primitive quadratic Dirichlet characters:
assuming `Nat.HardyLittlewoodGoldbachConjecture`, there exists a positive constant `c > 0` such
that for every modulus `m ≥ 3`, every odd (`¬ χ.Even`) primitive quadratic character `χ` modulo `m`,
and every real zero `β ∈ ℝ` of `χ.LFunction`, `β ≤ 1 - c / log² m`. -/
theorem unified_odd_primitive_real_zero_bound
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ) [NeZero m], 3 ≤ m →
        ∀ (χ : DirichletCharacter ℂ m), χ.IsPrimitive → χ.IsQuadratic → ¬ χ.Even →
          ∀ β : ℝ, χ.LFunction (β : ℂ) = 0 →
            β ≤ 1 - c / Real.log m ^ 2 := by
  obtain ⟨M_cut, c₀, c_large, _, hc₀_pos, _, hc_large_pos, _, hlarge⟩ :=
    large_moduli_exceptionalZero_bound hHL
  obtain ⟨c_small, hc_small_pos, hsmall⟩ := small_moduli_real_zero_bound M_cut
  let c : ℝ := min c_small (min c_large (c₀ / 3))
  have hc_pos : 0 < c := lt_min hc_small_pos (lt_min hc_large_pos (by positivity))
  refine ⟨c, hc_pos, fun m _ hm3 χ hprim hquad hodd β hLβ ↦ ?_⟩
  have hlogm_gt1 : 1 < Real.log m := log_gt_one_of_three_le hm3
  have hlogm_pos : 0 < Real.log m := zero_lt_one.trans hlogm_gt1
  have hχ_ne : χ ≠ 1 := by
    intro h1
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
    omega
  by_cases hm_le : m ≤ M_cut
  · have h1 := hsmall m hm3 hm_le χ hχ_ne β hLβ
    have hc_le : c / Real.log m ^ 2 ≤ c_small / Real.log m ^ 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith
  · push Not at hm_le
    have hβ_lt1 : β < 1 := by
      by_contra hge1
      push Not at hge1
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ_ne) (by simpa using hge1) hLβ
    by_cases hβ_lo : 1 - c₀ / (Real.log m + 2) ≤ β
    · have h1 := hlarge m hm_le.le χ hprim hquad hodd β hβ_lo hβ_lt1 hLβ
      have hc_le : c / Real.log m ^ 2 ≤ c_large / Real.log m ^ 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
      linarith
    · push Not at hβ_lo
      have hden_le : Real.log m + 2 ≤ 3 * Real.log m ^ 2 := by nlinarith
      have hfrac : (c₀ / 3) / Real.log m ^ 2 ≤ c₀ / (Real.log m + 2) := by
        rw [div_div, mul_comm 3, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hc_le : c / Real.log m ^ 2 ≤ (c₀ / 3) / Real.log m ^ 2 :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      linarith

/-! ### Conditional upper bounds for odd and extended moduli -/

/-- Conditional upper bound on real zeros of Dirichlet `L`-functions for odd squarefree moduli
`q ≡ 3 (mod 4)`: assuming `Nat.HardyLittlewoodGoldbachConjecture`, there exists a positive constant
`c > 0` such that for every odd squarefree integer `q` with `q % 4 = 3`, every primitive quadratic
Dirichlet character `χ` modulo `q`, and every real zero `β ∈ ℝ` of `χ.LFunction`,
`β ≤ 1 - c / (log q)²`. -/
theorem theorem_exceptionalZero_bound
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q], Odd q → Squarefree q → q % 4 = 3 →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.IsQuadratic →
          ∀ β : ℝ, χ.LFunction (β : ℂ) = 0 →
            β ≤ 1 - c / Real.log q ^ 2 := by
  obtain ⟨c, hc_pos, hunif⟩ := unified_odd_primitive_real_zero_bound hHL
  refine ⟨c, hc_pos, fun q _ hq_odd _ hq3 χ hprim hquad β hLβ ↦ ?_⟩
  have hq_ge3 : 3 ≤ q := by omega
  have hodd : ¬ χ.Even := by
    intro heven
    have hgs_even : gaussSumStd χ = (Real.sqrt q : ℂ) := by
      classical
      have hgs := DirichletCharacter.gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive
        hprim hquad
      have hq_pos : (0 : ℝ) < q := by positivity
      have hcpow : (q : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt q : ℂ) := by
        rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow hq_pos.le, Real.sqrt_eq_rpow]
      rwa [← gaussSumStd_def, ite_eq_left heven, pow_zero, one_mul, hcpow] at hgs
    have hgs_odd := (lemma5_quadratic_gaussSum_sign hq_odd hprim hquad).2 hq3
    have him := congrArg Complex.im (hgs_even.symm.trans hgs_odd)
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul] at him
    have hpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
    linarith
  exact hunif q hq_ge3 χ hprim hquad hodd β hLβ

/-- Conditional upper bound on real zeros of Dirichlet `L`-functions for all odd moduli
`q ≡ 3 (mod 4)` (without assuming `Squarefree q` explicitly, since odd primitive quadratic
moduli are automatically squarefree): assuming `Nat.HardyLittlewoodGoldbachConjecture`, there
exists `c > 0` such that for every odd `q` with `q % 4 = 3`, every primitive quadratic character
`χ` modulo `q`, and every real zero `β ∈ ℝ` of `χ.LFunction`, `β ≤ 1 - c / (log q)²`. -/
theorem theorem_exceptionalZero_bound_odd_general
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q], Odd q → q % 4 = 3 →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.IsQuadratic →
          ∀ β : ℝ, χ.LFunction (β : ℂ) = 0 →
            β ≤ 1 - c / Real.log q ^ 2 := by
  obtain ⟨c, hc_pos, hthm⟩ := theorem_exceptionalZero_bound hHL
  exact ⟨c, hc_pos, fun q _ hq_odd hq3 χ hprim hquad β hLβ ↦
    hthm q hq_odd (squarefree_of_odd_isPrimitive_isQuadratic hq_odd hprim hquad) hq3 χ hprim hquad
      β hLβ⟩

/-- Extended-moduli conditional real-zero bound for moduli `4q` with `q` odd squarefree and
`q % 4 = 1`: assuming `Nat.HardyLittlewoodGoldbachConjecture`, there exists `c > 0` such that for
every odd squarefree `q` with `q % 4 = 1`, every primitive quadratic character `χ` modulo `4q`,
and every real zero `β ∈ ℝ` of `χ.LFunction`, `β ≤ 1 - c / (log (4q))²`. -/
theorem remark_extended_moduli_4q
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q], Odd q → Squarefree q → q % 4 = 1 →
        ∀ χ : DirichletCharacter ℂ (4 * q), χ.IsPrimitive → χ.IsQuadratic →
          ∀ β : ℝ, χ.LFunction (β : ℂ) = 0 →
            β ≤ 1 - c / Real.log (4 * q : ℕ) ^ 2 := by
  obtain ⟨c, hc_pos, hunif⟩ := unified_odd_primitive_real_zero_bound hHL
  refine ⟨c, hc_pos, fun q _ hq_odd _ hq1 χ hprim hquad β hLβ ↦ ?_⟩
  have hq_pos : 0 < q := hq_odd.pos
  have hodd : ¬ χ.Even := (gaussSum_extended_four_mul hq1 hprim hquad).1
  exact hunif (4 * q) (by omega) χ hprim hquad hodd β hLβ

/-- Extended-moduli conditional real-zero bound for moduli `8q` with `q` odd squarefree and
`q % 4 = 3`, formed from the primitive quadratic character `χ₈` modulo `8` satisfying
`τ(χ₈) = 2 √2` and any primitive quadratic character `χ_q` modulo `q`: assuming
`Nat.HardyLittlewoodGoldbachConjecture`, there exists `c > 0` such that their product `χ` modulo
`8q` is primitive and quadratic and every real zero `β ∈ ℝ` of `χ.LFunction` satisfies
`β ≤ 1 - c / (log (8q))²`. -/
theorem remark_extended_moduli_8q
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q], Odd q → Squarefree q → q % 4 = 3 →
        ∀ χ₈ : DirichletCharacter ℂ 8,
          χ₈.IsPrimitive → χ₈.IsQuadratic → gaussSumStd χ₈ = 2 * (Real.sqrt 2 : ℂ) →
        ∀ χ_q : DirichletCharacter ℂ q, χ_q.IsPrimitive → χ_q.IsQuadratic →
          let χ : DirichletCharacter ℂ (8 * q) :=
            χ₈.changeLevel (Nat.dvd_mul_right 8 q) * χ_q.changeLevel (Nat.dvd_mul_left q 8)
          χ.IsPrimitive ∧ χ.IsQuadratic ∧
            ∀ β : ℝ, χ.LFunction (β : ℂ) = 0 →
              β ≤ 1 - c / Real.log (8 * q : ℕ) ^ 2 := by
  obtain ⟨c, hc_pos, hunif⟩ := unified_odd_primitive_real_zero_bound hHL
  refine ⟨c, hc_pos, fun q _ hq_odd _ hq3 χ₈ hprim8 hquad8 hgs8 χ_q hprim_q hquad_q ↦ ?_⟩
  have hq_pos : 0 < q := hq_odd.pos
  obtain ⟨hχ_prim, hχ_quad, hχ_odd, _, _⟩ :=
    gaussSum_extended_eight_mul_product hq_odd hq3 hprim8 hquad8 hgs8 hprim_q hquad_q
  exact ⟨hχ_prim, hχ_quad, fun β hLβ ↦
    hunif (8 * q) (by omega) _ hχ_prim hχ_quad hχ_odd β hLβ⟩

/-- Extended-moduli conditional real-zero bound for any odd (`¬ χ.Even`) primitive quadratic
character modulo `8q` (`q` odd squarefree): assuming `Nat.HardyLittlewoodGoldbachConjecture`,
there exists `c > 0` such that `β ≤ 1 - c / (log (8q))²` for every real zero `β` of
`χ.LFunction`. -/
theorem remark_extended_moduli_8q_odd_char
    (hHL : Nat.HardyLittlewoodGoldbachConjecture) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q], Odd q → Squarefree q →
        ∀ χ : DirichletCharacter ℂ (8 * q), χ.IsPrimitive → χ.IsQuadratic → ¬ χ.Even →
          ∀ β : ℝ, χ.LFunction (β : ℂ) = 0 →
            β ≤ 1 - c / Real.log (8 * q : ℕ) ^ 2 := by
  obtain ⟨c, hc_pos, hunif⟩ := unified_odd_primitive_real_zero_bound hHL
  refine ⟨c, hc_pos, fun q _ hq_odd _ χ hprim hquad hodd β hLβ ↦ ?_⟩
  have hq_pos : 0 < q := hq_odd.pos
  exact hunif (8 * q) (by omega) χ hprim hquad hodd β hLβ

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain non-vacuity witness on the composite odd squarefree modulus `q = 15`:
`15` is composite (`¬ Nat.Prime 15`), odd, squarefree, and satisfies `15 % 4 = 3`, and admits a
primitive quadratic character `χ₁₅` with `τ(χ₁₅) = i √15` and a real zero `β = -1` of
`χ₁₅.LFunction`, jointly inhabiting all hypotheses of `theorem_exceptionalZero_bound`. -/
theorem nonvacuity_composite_odd_modulus_15 :
    ¬ (15 : ℕ).Prime ∧ Odd (15 : ℕ) ∧ Squarefree (15 : ℕ) ∧ 15 % 4 = 3 ∧
      ∃ (χ : DirichletCharacter ℂ 15) (β : ℝ),
        χ.IsPrimitive ∧ χ.IsQuadratic ∧
        gaussSumStd χ = Complex.I * (Real.sqrt (15 : ℕ) : ℂ) ∧
        χ.LFunction (β : ℂ) = 0 := by
  have hsq15 : Squarefree (15 : ℕ) := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 5)).mpr
      ⟨(by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hD : (-15 : ℤ).IsFundamentalDiscr :=
    Int.isFundamentalDiscr_iff_squarefree.mpr <|
      Or.inl ⟨by norm_num, Int.squarefree_natAbs.mp (by simpa using hsq15)⟩
  let χ₁₅ : DirichletCharacter ℂ 15 := TauCeti.kroneckerChar ℂ (-15) hD.modEq_four hD.ne_zero
  have hprim : χ₁₅.IsPrimitive := DirichletCharacter.isPrimitive_kroneckerChar_of_neZero_two hD
  have hquad : χ₁₅.IsQuadratic := TauCeti.kroneckerChar_isQuadratic _ _
  have hodd_char : χ₁₅.Odd := by
    rw [DirichletCharacter.Odd, TauCeti.kroneckerChar_neg_one]
    norm_num
  have hnot_even : ¬ χ₁₅.Even := fun hev ↦ by
    rw [DirichletCharacter.Even] at hev
    rw [DirichletCharacter.Odd] at hodd_char
    exact (by norm_num : (1 : ℂ) ≠ -1) (hev.symm.trans hodd_char)
  have hgs : gaussSumStd χ₁₅ = Complex.I * (Real.sqrt (15 : ℕ) : ℂ) :=
    (gaussSum_of_isPrimitive_isQuadratic_odd hprim hquad hnot_even).1
  have hL : χ₁₅.LFunction ((-1 : ℝ) : ℂ) = 0 := by
    simpa using hodd_char.LFunction_neg_two_mul_nat_sub_one 0
  exact ⟨by decide, ⟨7, by norm_num⟩, hsq15, by norm_num,
    χ₁₅, -1, hprim, hquad, hgs, hL⟩

/-- Concrete intended-domain non-vacuity witness for `remark_extended_moduli_4q` at `q = 5`
(`4q = 20`): `5` is odd, squarefree, and satisfies `5 % 4 = 1`, and modulo `20` there exists a
primitive quadratic character `χ₂₀` with `χ₂₀.LFunction (-1) = 0`. -/
theorem nonvacuity_extended_4q_modulus_20 :
    Odd (5 : ℕ) ∧ Squarefree (5 : ℕ) ∧ 5 % 4 = 1 ∧
      ∃ (χ : DirichletCharacter ℂ (4 * 5)) (β : ℝ),
        χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ.LFunction (β : ℂ) = 0 := by
  have hsq5 : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hD : (-20 : ℤ).IsFundamentalDiscr :=
    Int.isFundamentalDiscr_iff_squarefree.mpr <|
      Or.inr ⟨by norm_num, Int.squarefree_natAbs.mp (by simpa using hsq5), Or.inr (by norm_num)⟩
  let χ₂₀ : DirichletCharacter ℂ (4 * 5) := TauCeti.kroneckerChar ℂ (-20) hD.modEq_four hD.ne_zero
  have hprim : χ₂₀.IsPrimitive := DirichletCharacter.isPrimitive_kroneckerChar_of_neZero_two hD
  have hquad : χ₂₀.IsQuadratic := TauCeti.kroneckerChar_isQuadratic _ _
  have hodd_char : χ₂₀.Odd := by
    rw [DirichletCharacter.Odd, TauCeti.kroneckerChar_neg_one]
    norm_num
  have hL : χ₂₀.LFunction ((-1 : ℝ) : ℂ) = 0 := by
    simpa using hodd_char.LFunction_neg_two_mul_nat_sub_one 0
  exact ⟨⟨2, by norm_num⟩, hsq5, by norm_num, χ₂₀, -1, hprim, hquad, hL⟩

/-- Concrete intended-domain non-vacuity witness for `remark_extended_moduli_8q` at `q = 3`
(`8q = 24`): exhibits `χ₈` modulo `8` with `τ(χ₈) = 2 √2`, `χ₃` modulo `3`, and `β = -1` jointly
satisfying every hypothesis of `remark_extended_moduli_8q`. -/
theorem nonvacuity_extended_8q_modulus_24 :
    Odd (3 : ℕ) ∧ Squarefree (3 : ℕ) ∧ 3 % 4 = 3 ∧
      ∃ (χ₈ : DirichletCharacter ℂ 8) (χ₃ : DirichletCharacter ℂ 3) (β : ℝ),
        χ₈.IsPrimitive ∧ χ₈.IsQuadratic ∧ gaussSumStd χ₈ = 2 * (Real.sqrt 2 : ℂ) ∧
        χ₃.IsPrimitive ∧ χ₃.IsQuadratic ∧
        (χ₈.changeLevel (Nat.dvd_mul_right 8 3) *
          χ₃.changeLevel (Nat.dvd_mul_left 3 8)).LFunction (β : ℂ) = 0 := by
  have hsq3 : Squarefree (3 : ℕ) := (by decide : Nat.Prime 3).squarefree
  obtain ⟨χ₈, hprim8, hquad8, _, hgs8⟩ := gaussSum_mod_eight_even
  obtain ⟨χ₃, hprim3, hquad3, _, _, _⟩ := DirichletCharacter.witness_primitive_quadratic_neg_three
  have hq_odd : Odd 3 := ⟨1, by norm_num⟩
  obtain ⟨_, _, hχ_not_even, _, _⟩ :=
    gaussSum_extended_eight_mul_product hq_odd (by norm_num) hprim8 hquad8 hgs8 hprim3 hquad3
  let χ₂₄ : DirichletCharacter ℂ (8 * 3) :=
    χ₈.changeLevel (Nat.dvd_mul_right 8 3) * χ₃.changeLevel (Nat.dvd_mul_left 3 8)
  have hodd_char : χ₂₄.Odd := (χ₂₄.even_or_odd).resolve_left hχ_not_even
  have hL : χ₂₄.LFunction ((-1 : ℝ) : ℂ) = 0 := by
    simpa using hodd_char.LFunction_neg_two_mul_nat_sub_one 0
  exact ⟨hq_odd, hsq3, by norm_num, χ₈, χ₃, -1, hprim8, hquad8, hgs8, hprim3, hquad3, hL⟩

end Papers.arxiv_1407_7289
