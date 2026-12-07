module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v2),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_4994.EigenfunctionBounds
public import Papers.arxiv_1407_4994.PerturbationEquations
public import Papers.arxiv_1407_4994.ZeroPotentialSingleSums

import Papers.arxiv_1407_4994.EigenfunctionTailSums
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Single-Series Comparisons and First-Stage Eigenvalue Estimates (`arXiv:1407.4994v2`)

This module proves the first half of Section 3 of `arXiv:1407.4994v2`: denominator-comparison bounds
Eq. (3.2), Eq. (3.3), Eq. (3.9), Eq. (3.12), and Eq. (3.13) for the single
perturbation series `seriesCoeffA` and `seriesCoeffB`, and **Lemma 3** (Eq. (3.1))
establishing the `O(ρ(m))` eigenvalue localization for periodic Hill eigenvalues
`λ_{2m+1}, λ_{2m+2}` together with its Section 4 Remark 1 antiperiodic counterpart for
`μ_{2m}, μ_{2m+1}`, under standard Lean axioms.

## Main declarations

- `fourierCoeffQ_eq_zero_of_forall_integral_eq_zero`: vanishing of all Fourier coefficients `c_k`
  when every partial integral `∫₀ˣ q` on `[0, a]` is zero.
- `log_sq_div_sq_le`, `log_cube_div_cube_le`: elementary fourth-root bounds on `(ln N)^k / N^k`.
- `norm_inv_eigDiff_sub_zero_le`: single-denominator comparison Eq. (3.2).
- `norm_seriesCoeffA_le`, `norm_seriesCoeffB_le`: single-series estimates Eq. (3.9),
  Eq. (3.12), and Eq. (3.13).
- `tsum_prod_inv_mul_sub_le`: product reciprocal sum bound `64 (ln |N|)² / |N|²`.
- `abs_eig_sub_le_rhoOsc`: unified high-frequency `O(ρ(|N|))` eigenvalue bound for normalized
  twisted Hill eigenpairs.
- `hillPeriodicEigOn_sub_le_rhoOsc`, `hillAntiperiodicEigOn_sub_le_rhoOsc`: **Lemma 3**
  (Eq. (3.1)) for periodic eigenvalues and its Section 4 Remark 1 antiperiodic counterpart.

## Source correspondence

- `main.tex` (`arXiv:1407.4994v2`): Section 3, Lemma 3 (
  Eq. (3.1), Eq. (3.2), Eq. (3.3), Eq. (3.9), Eq. (3.12), Eq. (3.13), Eq. (3.14),
  Eq. (3.15)), and Section 4 Remark 1.

-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_1407_4994

/-! ### 1. Vanishing Partial Integrals, Log Bounds, and Single-Series Comparisons -/

section SingleSeriesBounds

/-- If all partial integrals `∫₀ˣ q(t) dt` vanish on `[0, a]`, then every Fourier coefficient
`fourierCoeffQ a q k` vanishes (`main.tex:369–371`). -/
theorem fourierCoeffQ_eq_zero_of_forall_integral_eq_zero {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a)
    (hzero : ∀ x ∈ Icc 0 a, ∫ t in (0 : ℝ)..x, q t = 0) (k : ℤ) :
    fourierCoeffQ a q k = 0 := by
  have hq0 : ∫ t in (0 : ℝ)..a, q t = 0 := hzero a (right_mem_Icc.mpr ha.le)
  by_cases hk : k = 0
  · subst hk
    exact fourierCoeffQ_zero_of_integral_zero q hq0
  · have hQ : ∀ x ∈ Icc 0 a, auxQ a q x = 0 := fun x hx ↦ by
      rw [auxQ_def, hzero x hx, mul_zero]
    have hQ0 : auxQZero a q = 0 := by
      rw [auxQZero_def]
      have hint : ∫ x in (0 : ℝ)..a, auxQ a q x = ∫ _ in (0 : ℝ)..a, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx ↦ hQ x (by rwa [uIcc_of_le ha.le] at hx)
      rw [hint, intervalIntegral.integral_zero, mul_zero]
    have hfc := fourierCoeffOn_auxQ_sub_of_ne ha hq hq0 hk
    have hfc0 : fourierCoeffOn ha (fun x ↦ ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) k = 0 := by
      rw [fourierCoeffOn_eq_integral]
      have hint : (∫ x in (0 : ℝ)..a, fourier (-k) (x : AddCircle (a - 0)) •
            ((auxQ a q x - auxQZero a q : ℝ) : ℂ)) = ∫ _ in (0 : ℝ)..a, (0 : ℂ) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [hQ x (by rwa [uIcc_of_le ha.le] at hx), hQ0, sub_self, Complex.ofReal_zero,
            smul_zero]
      rw [hint, intervalIntegral.integral_zero, smul_zero]
    rw [hfc0] at hfc
    have hden : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    exact (div_eq_zero_iff.mp hfc.symm).resolve_right hden

private lemma log_le_four_fourth_root {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ Real.log x ∧ Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  refine ⟨Real.log_nonneg hx, ?_⟩
  set r : ℝ := Real.sqrt (Real.sqrt x)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hr4 : r ^ 4 = x := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlog_r : Real.log r ≤ r := by
    have h := Real.add_one_le_exp (Real.log r)
    rw [Real.exp_log hr_pos] at h
    linarith
  calc Real.log x = Real.log (r ^ 4) := by rw [← hr4]
    _ = 4 * Real.log r := by rw [Real.log_pow]; ring
    _ ≤ 4 * r := by linarith

/-- Elementary bound `(ln N)² / N² ≤ 16 / N` for `N ≥ 1`. -/
theorem log_sq_div_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (Real.log N) ^ 2 / (N : ℝ) ^ 2 ≤ 16 / (N : ℝ) := by
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hx_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hx1
  obtain ⟨hlog_nn, hlog_bd⟩ := log_le_four_fourth_root hx1
  set r : ℝ := Real.sqrt (Real.sqrt N)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx1)
  have hr2 : r ^ 2 ≤ (N : ℝ) := by
    have hr4 : r ^ 4 = (N : ℝ) := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (Real.sqrt N) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg N)]
        _ = (N : ℝ) := Real.sq_sqrt hx_pos.le
    rw [← hr4]
    nlinarith [sq_nonneg r]
  have hsq : (Real.log N) ^ 2 ≤ 16 * (N : ℝ) := by
    calc (Real.log N) ^ 2 ≤ (4 * r) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_bd 2
      _ = 16 * r ^ 2 := by ring
      _ ≤ 16 * (N : ℝ) := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hx_pos) hx_pos]
  calc (Real.log N) ^ 2 * (N : ℝ) ≤ (16 * (N : ℝ)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hsq hx_pos.le
    _ = 16 * (N : ℝ) ^ 2 := by ring

/-- Elementary bound `(ln N)³ / N³ ≤ 64 / N²` for `N ≥ 1`. -/
theorem log_cube_div_cube_le {N : ℕ} (hN : 1 ≤ N) :
    (Real.log N) ^ 3 / (N : ℝ) ^ 3 ≤ 64 / (N : ℝ) ^ 2 := by
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hx_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hx1
  obtain ⟨hlog_nn, hlog_bd⟩ := log_le_four_fourth_root hx1
  set r : ℝ := Real.sqrt (Real.sqrt N)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hx1)
  have hr3 : r ^ 3 ≤ (N : ℝ) := by
    have hr4 : r ^ 4 = (N : ℝ) := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (Real.sqrt N) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg N)]
        _ = (N : ℝ) := Real.sq_sqrt hx_pos.le
    rw [← hr4]
    have hr3_nn : 0 ≤ r ^ 3 := pow_nonneg (zero_le_one.trans hr1) 3
    nlinarith
  have hcube : (Real.log N) ^ 3 ≤ 64 * (N : ℝ) := by
    calc (Real.log N) ^ 3 ≤ (4 * r) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_bd 3
      _ = 64 * r ^ 3 := by ring
      _ ≤ 64 * (N : ℝ) := by linarith
  rw [div_le_div_iff₀ (pow_pos hx_pos 3) (sq_pos_of_pos hx_pos)]
  calc (Real.log N) ^ 3 * (N : ℝ) ^ 2 ≤ (64 * (N : ℝ)) * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcube (sq_nonneg _)
    _ = 64 * (N : ℝ) ^ 3 := by ring

private lemma eigDiff_sub_eigDiff_self {a : ℝ} (ha : a ≠ 0) (lam : ℝ) (N m₁ : ℤ) :
    eigDiff a lam (N - 2 * m₁) - eigDiff a lam N =
      ((4 * Real.pi ^ 2 / a ^ 2 : ℝ) : ℂ) * ((m₁ : ℂ) * ((N : ℂ) - m₁)) := by
  rw [eigDiff_def, eigDiff_def]
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  push_cast
  field_simp [ha_c]
  ring

/-- Single-denominator comparison Eq. (3.2) (`main.tex:299–303`). -/
theorem norm_inv_eigDiff_sub_zero_le {a : ℝ} (ha : 0 < a) {N : ℤ} (hN : N ≠ 0)
    {lam c : ℝ} (hc : 0 ≤ c) (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1))
    {m₁ : ℤ} (hm0 : m₁ ≠ 0) (hmN : m₁ ≠ N) :
    ‖(eigDiff a lam (N - 2 * m₁))⁻¹ -
        ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ((m₁ : ℂ) * ((N : ℂ) - m₁))⁻¹‖ ≤
      (a ^ 4 / (4 * Real.pi ^ 4)) * |lam - ((N : ℝ) * Real.pi / a) ^ 2| *
        (|(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹) ^ 2 := by
  have hD_ne := eigDiff_sub_ne_zero ha hN hc hlam hc_bd hm0 hmN
  have hm_c : (m₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hNm_c : (N : ℂ) - m₁ ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hmN.symm)
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hprod_c : (m₁ : ℂ) * ((N : ℂ) - m₁) ≠ 0 := mul_ne_zero hm_c hNm_c
  have hid : (eigDiff a lam (N - 2 * m₁))⁻¹ -
      ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ((m₁ : ℂ) * ((N : ℂ) - m₁))⁻¹ =
      (-eigDiff a lam N / eigDiff a lam (N - 2 * m₁)) *
        (((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ((m₁ : ℂ) * ((N : ℂ) - m₁))⁻¹) := by
    have hdiff := eigDiff_sub_eigDiff_self ha.ne' lam N m₁
    push_cast
    field_simp [hD_ne, hprod_c, hpi_c, ha_c]
    have hsub : ((4 : ℂ) * (Real.pi : ℂ) ^ 2 * (m₁ : ℂ) * ((N : ℂ) - m₁) -
        eigDiff a lam (N - 2 * m₁) * (a : ℂ) ^ 2) = -eigDiff a lam N * (a : ℂ) ^ 2 := by
      have hmul := congrArg (· * (a : ℂ) ^ 2) hdiff
      push_cast at hmul
      field_simp [ha_c] at hmul
      linear_combination -hmul
    linear_combination hsub
  rw [hid, norm_mul]
  have h1 := norm_div_eigDiff_sub_le ha hN hc hlam hc_bd hm0 hmN (-eigDiff a lam N)
  have h1_rhs : ‖-eigDiff a lam N‖ = |lam - ((N : ℝ) * Real.pi / a) ^ 2| := by
    rw [norm_neg, eigDiff_def, Complex.norm_real, Real.norm_eq_abs]
  rw [h1_rhs] at h1
  have h2 : ‖((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ((m₁ : ℂ) * ((N : ℂ) - m₁))⁻¹‖ =
      (a ^ 2 / (4 * Real.pi ^ 2)) * |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_inv,
      show (m₁ : ℂ) * ((N : ℂ) - m₁) = (((m₁ : ℝ) * ((N : ℝ) - m₁) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  rw [h2]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  field_simp [Real.pi_pos.ne']

private lemma norm_seriesCoeff_sub_zero_le {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) {N : ℤ}
    (hN : N ≠ 0) {lam c : ℝ} (hc : 0 ≤ c)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1))
    (idx : ℤ → ℤ)
    (hsum1 : Summable fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) / eigDiff a lam (N - 2 * m₁) else 0)
    (hsum0 : Summable fun m₁ : ℤ ↦ if m₁ ≠ 0 ∧ m₁ ≠ N then
      fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) / ((m₁ : ℂ) * ((N : ℂ) - m₁)) else 0) :
    ‖(∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
        fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) / eigDiff a lam (N - 2 * m₁) else 0) -
      ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
        fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) / ((m₁ : ℂ) * ((N : ℂ) - m₁)) else 0‖ ≤
      ((a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|) ^ 2 * a ^ 4 / (4 * Real.pi ^ 2)) *
        |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) ^ 2 := by
  set Mq : ℝ := a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  set c0 : ℂ := ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ)
  rw [← hsum0.tsum_mul_left c0, ← hsum1.tsum_sub (hsum0.mul_left c0)]
  set K : ℝ := Mq ^ 2 * (a ^ 4 / (4 * Real.pi ^ 4)) * |lam - ((N : ℝ) * Real.pi / a) ^ 2|
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hsq_sum := (summable_inv_mul_sub_sq hN).mul_left K
  have hterm : ∀ m₁ : ℤ,
      ‖(if m₁ ≠ 0 ∧ m₁ ≠ N then
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) / eigDiff a lam (N - 2 * m₁) else 0) -
        c0 * (if m₁ ≠ 0 ∧ m₁ ≠ N then
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) /
            ((m₁ : ℂ) * ((N : ℂ) - m₁)) else 0)‖ ≤
      K * (if m₁ ≠ 0 ∧ m₁ ≠ N then |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ else 0) ^ 2 := fun m₁ ↦ by
    split_ifs with hm
    · have hrew : fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) / eigDiff a lam (N - 2 * m₁) -
          c0 * (fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) /
            ((m₁ : ℂ) * ((N : ℂ) - m₁))) =
          (fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁)) *
            ((eigDiff a lam (N - 2 * m₁))⁻¹ - c0 * ((m₁ : ℂ) * ((N : ℂ) - m₁))⁻¹) := by
        dsimp [c0]; ring
      rw [hrew, norm_mul]
      have hnum : ‖fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁)‖ ≤ Mq ^ 2 := by
        rw [norm_mul, sq]
        exact mul_le_mul (norm_fourierCoeffQ_le ha q m₁) (norm_fourierCoeffQ_le ha q (idx m₁))
          (norm_nonneg _) hMq_nn
      have hden := norm_inv_eigDiff_sub_zero_le ha hN hc hlam hc_bd hm.1 hm.2
      exact (mul_le_mul hnum hden (norm_nonneg _) (sq_nonneg Mq)).trans_eq (by dsimp [K]; ring)
    · simp
  have hdiff_sum : Summable fun m₁ : ℤ ↦
      ‖(if m₁ ≠ 0 ∧ m₁ ≠ N then
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) / eigDiff a lam (N - 2 * m₁) else 0) -
        c0 * (if m₁ ≠ 0 ∧ m₁ ≠ N then
          fourierCoeffQ a q m₁ * fourierCoeffQ a q (idx m₁) /
            ((m₁ : ℂ) * ((N : ℂ) - m₁)) else 0)‖ :=
    hsq_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hle := (norm_tsum_le_tsum_norm hdiff_sum).trans (hdiff_sum.tsum_le_tsum hterm hsq_sum)
  rw [(summable_inv_mul_sub_sq hN).tsum_mul_left] at hle
  have hsq_eq : (∑' m₁ : ℤ, (if m₁ ≠ 0 ∧ m₁ ≠ N then
      |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ else 0) ^ 2) =
      ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ ^ 2 else 0 :=
    tsum_congr fun m₁ ↦ by split_ifs <;> simp
  rw [hsq_eq] at hle
  refine hle.trans ?_
  calc K * (∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then |(m₁ : ℝ) * ((N : ℝ) - m₁)|⁻¹ ^ 2 else 0)
      ≤ K * (Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_mul_sub_sq_le hN) hK_nn
    _ = (Mq ^ 2 * a ^ 4 / (4 * Real.pi ^ 2)) * |lam - ((N : ℝ) * Real.pi / a) ^ 2| /
          (N.natAbs : ℝ) ^ 2 := by
        dsimp [K]; field_simp [Real.pi_pos.ne']

/-- Single-series estimate Eq. (3.9) (`main.tex:345`):
`‖seriesCoeffA a q lam N‖ ≤ C * (ρ(|N|) / |N| + |λ - (Nπ/a)²| / |N|)` for `N ≠ 0`. -/
theorem norm_seriesCoeffA_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ {N : ℤ} {lam c : ℝ}, N ≠ 0 → 0 ≤ c →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c →
      2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) →
      ‖seriesCoeffA a q lam N‖ ≤
        C * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
          C * |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) := by
  obtain ⟨C₀, hC₀, hzero⟩ := norm_sum_seriesCoeffA_zero_le ha hq hq0
  set Mq : ℝ := a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|
  set C₁ : ℝ := (a ^ 2 / (4 * Real.pi ^ 2)) * C₀ + (Mq ^ 2 * a ^ 4 / (4 * Real.pi ^ 2)) + 1
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁, fun {N lam c} hN hc hlam hc_bd ↦ ?_⟩
  rw [seriesCoeffA_def]
  have hdiff := norm_seriesCoeff_sub_zero_le ha q hN hc hlam hc_bd (-·)
    (summable_seriesCoeffA (q := q) ha hN hc hlam hc_bd) (summable_seriesCoeffA_zero (q := q) ha N)
  set S₁ : ℂ := ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
    fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / eigDiff a lam (N - 2 * m₁) else 0
  set S₀ : ℂ := ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
    fourierCoeffQ a q m₁ * fourierCoeffQ a q (-m₁) / ((m₁ : ℂ) * ((N : ℂ) - m₁)) else 0
  have hS₀ : ‖((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀‖ ≤
      ((a ^ 2 / (4 * Real.pi ^ 2)) * C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hzero N hN) (by positivity)).trans_eq (by ring)
  have hN1 : (1 : ℝ) ≤ N.natAbs := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hN)
  have hN_pos : (0 : ℝ) < N.natAbs := lt_of_lt_of_le zero_lt_one hN1
  have hsq_le : |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) ^ 2 ≤
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) :=
    div_le_div_of_nonneg_left (abs_nonneg _) hN_pos (by nlinarith)
  have hdiff' : ‖S₁ - ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀‖ ≤
      (Mq ^ 2 * a ^ 4 / (4 * Real.pi ^ 2)) *
        (|lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ)) := by
    refine hdiff.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
  have htri : ‖S₁‖ ≤ ‖S₁ - ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀‖ +
      ‖((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀‖ := by
    have h := norm_add_le (S₁ - ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀)
      (((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀)
    rwa [sub_add_cancel] at h
  have hr_nn : 0 ≤ rhoOsc a q N.natAbs / (N.natAbs : ℝ) :=
    div_nonneg (rhoOsc_nonneg a q N.natAbs) hN_pos.le
  have hl_nn : 0 ≤ |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) :=
    div_nonneg (abs_nonneg _) hN_pos.le
  have hMq_sq_nn : 0 ≤ Mq ^ 2 * a ^ 4 / (4 * Real.pi ^ 2) := by positivity
  have ha_C₀_nn : 0 ≤ a ^ 2 / (4 * Real.pi ^ 2) * C₀ := by positivity
  calc ‖S₁‖ ≤ (Mq ^ 2 * a ^ 4 / (4 * Real.pi ^ 2)) *
          (|lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ)) +
        ((a ^ 2 / (4 * Real.pi ^ 2)) * C₀) * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) := by
        linarith [htri, hdiff', hS₀,
          show ((a ^ 2 / (4 * Real.pi ^ 2)) * C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) =
            ((a ^ 2 / (4 * Real.pi ^ 2)) * C₀) * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) by ring]
    _ ≤ C₁ * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) +
          C₁ * (|lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ)) := by
        dsimp [C₁]; nlinarith
    _ = C₁ * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
          C₁ * |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) := by ring

/-- Single-series estimate Eq. (3.12) and Eq. (3.13) (`main.tex:363, 367`):
`‖seriesCoeffB a q lam N‖ ≤ C * (ρ(|N|) / |N| + |λ - (Nπ/a)²| / |N|)` for `N ≠ 0`. -/
theorem norm_seriesCoeffB_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ {N : ℤ} {lam c : ℝ}, N ≠ 0 → 0 ≤ c →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c →
      2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) →
      ‖seriesCoeffB a q lam N‖ ≤
        C * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
          C * |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) := by
  obtain ⟨C₀, hC₀, hzero⟩ := norm_sum_seriesCoeffB_zero_le ha hq hq0
  set Mq : ℝ := a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|
  set C₁ : ℝ := (a ^ 2 / (4 * Real.pi ^ 2)) * C₀ + (Mq ^ 2 * a ^ 4 / (4 * Real.pi ^ 2)) + 1
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁, fun {N lam c} hN hc hlam hc_bd ↦ ?_⟩
  rw [seriesCoeffB_def]
  have hdiff := norm_seriesCoeff_sub_zero_le ha q hN hc hlam hc_bd (N - ·)
    (summable_seriesCoeffB (q := q) ha hN hc hlam hc_bd) (summable_seriesCoeffB_zero (q := q) ha N)
  set S₁ : ℂ := ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
    fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / eigDiff a lam (N - 2 * m₁) else 0
  set S₀ : ℂ := ∑' m₁ : ℤ, if m₁ ≠ 0 ∧ m₁ ≠ N then
    fourierCoeffQ a q m₁ * fourierCoeffQ a q (N - m₁) / ((m₁ : ℂ) * ((N : ℂ) - m₁)) else 0
  have hS₀ : ‖((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀‖ ≤
      ((a ^ 2 / (4 * Real.pi ^ 2)) * C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hzero N hN) (by positivity)).trans_eq (by ring)
  have hN1 : (1 : ℝ) ≤ N.natAbs := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hN)
  have hN_pos : (0 : ℝ) < N.natAbs := lt_of_lt_of_le zero_lt_one hN1
  have hsq_le : |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) ^ 2 ≤
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) :=
    div_le_div_of_nonneg_left (abs_nonneg _) hN_pos (by nlinarith)
  have hdiff' : ‖S₁ - ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀‖ ≤
      (Mq ^ 2 * a ^ 4 / (4 * Real.pi ^ 2)) *
        (|lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ)) := by
    refine hdiff.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
  have htri : ‖S₁‖ ≤ ‖S₁ - ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀‖ +
      ‖((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀‖ := by
    have h := norm_add_le (S₁ - ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀)
      (((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * S₀)
    rwa [sub_add_cancel] at h
  have hr_nn : 0 ≤ rhoOsc a q N.natAbs / (N.natAbs : ℝ) :=
    div_nonneg (rhoOsc_nonneg a q N.natAbs) hN_pos.le
  have hl_nn : 0 ≤ |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) :=
    div_nonneg (abs_nonneg _) hN_pos.le
  have hMq_sq_nn : 0 ≤ Mq ^ 2 * a ^ 4 / (4 * Real.pi ^ 2) := by positivity
  have ha_C₀_nn : 0 ≤ a ^ 2 / (4 * Real.pi ^ 2) * C₀ := by positivity
  calc ‖S₁‖ ≤ (Mq ^ 2 * a ^ 4 / (4 * Real.pi ^ 2)) *
          (|lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ)) +
        ((a ^ 2 / (4 * Real.pi ^ 2)) * C₀) * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) := by
        linarith [htri, hdiff', hS₀,
          show ((a ^ 2 / (4 * Real.pi ^ 2)) * C₀) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) =
            ((a ^ 2 / (4 * Real.pi ^ 2)) * C₀) * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) by ring]
    _ ≤ C₁ * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) +
          C₁ * (|lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ)) := by
        dsimp [C₁]; nlinarith
    _ = C₁ * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
          C₁ * |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) := by ring

end SingleSeriesBounds

/-! ### 2. First-Stage `O(ρ(m))` Eigenvalue Estimates (Lemma 3) -/

section Lemma2

private def shiftPairEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1, p.1 + p.2)
  invFun q := (q.1, q.2 - q.1)
  left_inv p := Prod.ext rfl (by dsimp; omega)
  right_inv q := Prod.ext rfl (by dsimp; omega)

/-- Product reciprocal sum bound `64 (ln |N|)² / |N|²`. -/
theorem tsum_prod_inv_mul_sub_le {N : ℤ} (hN : 3 ≤ N.natAbs) :
    Summable (fun p : ℤ × ℤ ↦
      (if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) ∧
    (∑' p : ℤ × ℤ,
      (if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) ≤
      64 * (Real.log N.natAbs) ^ 2 / (N.natAbs : ℝ) ^ 2 := by
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  set g : ℤ → ℝ := fun k ↦ if k ≠ 0 ∧ k ≠ N then |(k : ℝ) * ((N : ℝ) - k)|⁻¹ else 0
  have hg_sum : Summable g := summable_inv_mul_sub hN0
  have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ by dsimp [g]; split_ifs <;> positivity
  have hprod_sum : Summable (fun q : ℤ × ℤ ↦ g q.1 * g q.2) :=
    hg_sum.mul_of_nonneg hg_sum hg_nn hg_nn
  have hcomp : (fun p : ℤ × ℤ ↦
      (if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) =
      (fun q : ℤ × ℤ ↦ g q.1 * g q.2) ∘ shiftPairEquiv := by
    ext p; dsimp [g, shiftPairEquiv]
  refine ⟨hcomp ▸ shiftPairEquiv.summable_iff.mpr hprod_sum, ?_⟩
  have hts_eq : (∑' p : ℤ × ℤ,
      (if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) =
      (∑' k : ℤ, g k) * (∑' k : ℤ, g k) := by
    have h1 : (∑' p : ℤ × ℤ,
        (if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
          (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
            |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) =
        ∑' p : ℤ × ℤ, g (shiftPairEquiv p).1 * g (shiftPairEquiv p).2 :=
      tsum_congr fun p ↦ rfl
    rw [h1, Equiv.tsum_eq shiftPairEquiv (fun q : ℤ × ℤ ↦ g q.1 * g q.2), hprod_sum.tsum_prod]
    simp_rw [hg_sum.tsum_mul_left]
    exact hg_sum.tsum_mul_right _
  rw [hts_eq]
  have hbd := sum_inv_mul_sub_le hN
  have hts_nn : 0 ≤ ∑' k : ℤ, g k := tsum_nonneg hg_nn
  calc (∑' k : ℤ, g k) * (∑' k : ℤ, g k)
      ≤ (8 * Real.log N.natAbs / N.natAbs) * (8 * Real.log N.natAbs / N.natAbs) :=
        mul_le_mul hbd hbd hts_nn (by positivity)
    _ = 64 * (Real.log N.natAbs) ^ 2 / (N.natAbs : ℝ) ^ 2 := by ring

private lemma norm_seriesRemR_le_rhoOsc_stage1 {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) :
    ∃ N₀ : ℕ, ∃ C > 0, 3 ≤ N₀ ∧ ∀ {N : ℤ} {lam : ℝ} {y y' : ℝ → ℂ},
      N₀ ≤ N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y' →
      innerOn a y y = 1 →
      ‖seriesRemR a q y lam N‖ ≤ C * rhoOsc a q N.natAbs := by
  obtain ⟨N₁, hN₁, hy_bd⟩ := norm_eigenpair_le ha hq
  set Mq : ℝ := a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  set K₀ : ℝ := 5 * Mq ^ 3 * (a ^ 2 / Real.pi ^ 2) ^ 2
  by_cases hq_nz : ∃ x₀ ∈ Icc 0 a, ∫ t in (0 : ℝ)..x₀, q t ≠ 0
  · obtain ⟨C_ρ, hC_ρ, hρ_lb⟩ := rhoOsc_lower_bound ha hq hq_nz
    refine ⟨N₁, (1024 * K₀ + 1) / C_ρ, by dsimp [K₀]; positivity, hN₁,
      fun {N lam y y'} hN hlam hy hnorm ↦ ?_⟩
    have hN3 : 3 ≤ N.natAbs := le_trans hN₁ hN
    have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hN1_nn : 0 ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 := by
      have : (3 : ℝ) ≤ N.natAbs := by exact_mod_cast hN3
      have hsub : (0 : ℝ) ≤ (N.natAbs : ℝ) - 1 := by linarith
      positivity
    obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
    have hB5 := hy_bd hN hlam hy hnorm
    obtain ⟨hprod_sum, hprod_le⟩ := tsum_prod_inv_mul_sub_le hN3
    have hmaj := hprod_sum.mul_left K₀
    have hterm : ∀ p : ℤ × ℤ,
        ‖if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
            fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
                innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
              (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2)))
          else 0‖ ≤
        K₀ * ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
          (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
            |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) := fun p ↦ by
      by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N
      · have h1 := norm_div_eigDiff_sub_le ha hN0 hN1_nn hlam (by linarith) hp.1 hp.2.2.2.1
          (fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2)
        have h2 := norm_div_eigDiff_sub_le ha hN0 hN1_nn hlam (by linarith) hp.2.2.1 hp.2.2.2.2
          (innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))))
        have hnum1 : ‖fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2‖ ≤ Mq ^ 2 := by
          rw [norm_mul, sq]
          exact mul_le_mul (norm_fourierCoeffQ_le ha q p.1) (norm_fourierCoeffQ_le ha q p.2)
            (norm_nonneg _) hMq_nn
        have hnum2 : ‖innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2)))‖ ≤
            5 * Mq :=
          norm_innerOn_potential_mul_le ha hq hsol.continuousOn hB5 (N - 2 * (p.1 + p.2))
        have h1' : ‖fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 /
              eigDiff a lam (N - 2 * p.1)‖ ≤
            Mq ^ 2 * (a ^ 2 / Real.pi ^ 2) * |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ :=
          h1.trans (by gcongr)
        have h2' : ‖innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
              eigDiff a lam (N - 2 * (p.1 + p.2))‖ ≤
            (5 * Mq) * (a ^ 2 / Real.pi ^ 2) *
              |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ :=
          h2.trans (by gcongr)
        simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, ne_eq, not_false_eq_true,
          and_self, ↓reduceIte]
        rw [show fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
              innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
              (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2))) =
            (fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 / eigDiff a lam (N - 2 * p.1)) *
              (innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
                eigDiff a lam (N - 2 * (p.1 + p.2))) by ring, norm_mul]
        exact (mul_le_mul h1' h2' (norm_nonneg _) (by positivity)).trans_eq (by dsimp [K₀]; ring)
      · simp only [hp, ↓reduceIte, norm_zero]
        have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
        exact mul_nonneg hK₀_nn
          (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
    have hnorm_sum := hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    rw [seriesRemR_def]
    have hts := (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm hmaj)
    rw [hprod_sum.tsum_mul_left] at hts
    have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
    have hlog_bd := log_sq_div_sq_le (by omega : 1 ≤ N.natAbs)
    have hρ := hρ_lb N.natAbs (by omega)
    have hN_pos : (0 : ℝ) < N.natAbs := Nat.cast_pos.mpr (by omega)
    have hinv_le : 1 / (N.natAbs : ℝ) ≤ rhoOsc a q N.natAbs / C_ρ := by
      rw [div_le_div_iff₀ hN_pos hC_ρ]
      have hmul := (div_le_iff₀ hN_pos).mp hρ
      linarith
    calc ‖∑' p : ℤ × ℤ, _‖
        ≤ K₀ * (64 * (Real.log N.natAbs) ^ 2 / (N.natAbs : ℝ) ^ 2) :=
          hts.trans (mul_le_mul_of_nonneg_left hprod_le hK₀_nn)
      _ = 64 * K₀ * ((Real.log N.natAbs) ^ 2 / (N.natAbs : ℝ) ^ 2) := by ring
      _ ≤ 64 * K₀ * (16 / (N.natAbs : ℝ)) := by gcongr
      _ = 1024 * K₀ * (1 / (N.natAbs : ℝ)) := by ring
      _ ≤ (1024 * K₀ + 1) * (rhoOsc a q N.natAbs / C_ρ) := by
          have : 0 ≤ 1 / (N.natAbs : ℝ) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 1024 * K₀ + 1)]
      _ = ((1024 * K₀ + 1) / C_ρ) * rhoOsc a q N.natAbs := by ring
  · refine ⟨N₁, 1, zero_lt_one, hN₁, fun {N lam y y'} _ _ _ _ ↦ ?_⟩
    push Not at hq_nz
    have hfc0 := fourierCoeffQ_eq_zero_of_forall_integral_eq_zero ha hq hq_nz
    rw [seriesRemR_def]
    have hzero_fn : (fun p : ℤ × ℤ ↦
        if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
              innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
            (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2)))
        else 0) = fun _ ↦ 0 := funext fun p ↦ by
      split_ifs
      · simp [hfc0 p.1]
      · rfl
    rw [hzero_fn, tsum_zero, norm_zero, one_mul]
    exact rhoOsc_nonneg a q N.natAbs

private lemma abs_eig_sub_le_rhoOsc_of_pos_mode {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {CA CB CR : ℝ} (hCA : 0 < CA) (hCB : 0 < CB)
    (hA_bd : ∀ {N : ℤ} {lam c : ℝ}, N ≠ 0 → 0 ≤ c →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c →
      2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) →
      ‖seriesCoeffA a q lam N‖ ≤
        CA * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
          CA * |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ))
    (hB_bd : ∀ {N : ℤ} {lam c : ℝ}, N ≠ 0 → 0 ≤ c →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c →
      2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) →
      ‖seriesCoeffB a q lam N‖ ≤
        CB * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
          CB * |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ))
    {N : ℤ} {lam : ℝ} {y y' : ℝ → ℂ} (hN3 : 3 ≤ N.natAbs)
    (hAB_small : (CA + CB) / (N.natAbs : ℝ) ≤ 1 / 8)
    (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4)
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y')
    (hnorm : innerOn a y y = 1)
    (hR : ‖seriesRemR a q y lam N‖ ≤ CR * rhoOsc a q N.natAbs)
    (hu : (1 / 2 : ℝ) ≤ ‖eigenCoeff a y N 0‖) :
    |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ 4 * (a⁻¹ + CA + CB + CR + 1) * rhoOsc a q N.natAbs := by
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hN1_ge1 : (1 : ℝ) ≤ N.natAbs := Nat.one_le_cast.mpr (by omega)
  have hc_nn : 0 ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 := by
    have : (3 : ℝ) ≤ N.natAbs := by exact_mod_cast hN3
    have hsub : (0 : ℝ) ≤ (N.natAbs : ℝ) - 1 := by linarith
    positivity
  obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  have hu_le1 := norm_eigenCoeff_le_one ha hsol.continuousOn hnorm N 0
  have hv_le1 := norm_eigenCoeff_le_one ha hsol.continuousOn hnorm N N
  set Λ : ℝ := |lam - ((N : ℝ) * Real.pi / a) ^ 2|
  have hΛ_norm : ‖eigDiff a lam N‖ = Λ := by
    rw [eigDiff_def, Complex.norm_real, Real.norm_eq_abs]
  have hr_div_le : rhoOsc a q N.natAbs / (N.natAbs : ℝ) ≤ rhoOsc a q N.natAbs :=
    div_le_self (rhoOsc_nonneg a q N.natAbs) hN1_ge1
  have hA := hA_bd hN0 hc_nn hlam (by linarith)
  have hA' : ‖seriesCoeffA a q lam N‖ ≤ CA * rhoOsc a q N.natAbs + CA * (Λ / (N.natAbs : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hr_div_le hCA.le
    linarith [hA, h1,
      show CA * rhoOsc a q N.natAbs / (N.natAbs : ℝ) =
        CA * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) by ring,
      show CA * Λ / (N.natAbs : ℝ) = CA * (Λ / (N.natAbs : ℝ)) by ring]
  have hB := hB_bd hN0 hc_nn hlam (by linarith)
  have hB' : ‖seriesCoeffB a q lam N‖ ≤ CB * rhoOsc a q N.natAbs + CB * (Λ / (N.natAbs : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hr_div_le hCB.le
    linarith [hB, h1,
      show CB * rhoOsc a q N.natAbs / (N.natAbs : ℝ) =
        CB * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) by ring,
      show CB * Λ / (N.natAbs : ℝ) = CB * (Λ / (N.natAbs : ℝ)) by ring]
  have hpeq := perturbation_eq_unified ha hq hq0 hN0 hc_nn hlam (by linarith) hy
  have hcN := norm_fourierCoeffQ_int_le_rhoOsc ha hq N
  have hlhs : Λ * ‖eigenCoeff a y N 0‖ ≤
      ‖seriesCoeffA a q lam N‖ * ‖eigenCoeff a y N 0‖ +
        (‖fourierCoeffQ a q N‖ + ‖seriesCoeffB a q lam N‖) * ‖eigenCoeff a y N N‖ +
        ‖seriesRemR a q y lam N‖ := by
    have hid : eigDiff a lam N * eigenCoeff a y N 0 =
        seriesCoeffA a q lam N * eigenCoeff a y N 0 +
          (fourierCoeffQ a q N + seriesCoeffB a q lam N) * eigenCoeff a y N N +
          seriesRemR a q y lam N := by linear_combination hpeq
    have hn := congrArg norm hid
    rw [norm_mul, hΛ_norm] at hn
    have ht1 := norm_add_le (seriesCoeffA a q lam N * eigenCoeff a y N 0 +
      (fourierCoeffQ a q N + seriesCoeffB a q lam N) * eigenCoeff a y N N)
      (seriesRemR a q y lam N)
    have ht2 := norm_add_le (seriesCoeffA a q lam N * eigenCoeff a y N 0)
      ((fourierCoeffQ a q N + seriesCoeffB a q lam N) * eigenCoeff a y N N)
    rw [norm_mul, norm_mul] at ht2
    have ht3 := mul_le_mul_of_nonneg_right
      (norm_add_le (fourierCoeffQ a q N) (seriesCoeffB a q lam N))
      (norm_nonneg (eigenCoeff a y N N))
    linarith
  have hΛ_nn : 0 ≤ Λ := abs_nonneg _
  have h1 : (1 / 2 : ℝ) * Λ ≤ Λ * ‖eigenCoeff a y N 0‖ := by nlinarith
  have h2 : ‖seriesCoeffA a q lam N‖ * ‖eigenCoeff a y N 0‖ ≤
      CA * rhoOsc a q N.natAbs + CA * (Λ / (N.natAbs : ℝ)) :=
    (mul_le_mul_of_nonneg_left hu_le1 (norm_nonneg _)).trans (by linarith)
  have h3 : (‖fourierCoeffQ a q N‖ + ‖seriesCoeffB a q lam N‖) * ‖eigenCoeff a y N N‖ ≤
      a⁻¹ * rhoOsc a q N.natAbs + CB * rhoOsc a q N.natAbs + CB * (Λ / (N.natAbs : ℝ)) :=
    (mul_le_mul_of_nonneg_left hv_le1 (by positivity)).trans (by linarith)
  have halg : CA * (Λ / (N.natAbs : ℝ)) + CB * (Λ / (N.natAbs : ℝ)) =
      ((CA + CB) / (N.natAbs : ℝ)) * Λ := by ring
  have hstep : (1 / 2 : ℝ) * Λ ≤ ((CA + CB) / (N.natAbs : ℝ)) * Λ +
      (a⁻¹ + CA + CB + CR) * rhoOsc a q N.natAbs := by linarith
  have hquarter : (1 / 4 : ℝ) * Λ ≤ (a⁻¹ + CA + CB + CR) * rhoOsc a q N.natAbs := by
    nlinarith [mul_le_mul_of_nonneg_right hAB_small hΛ_nn]
  nlinarith [rhoOsc_nonneg a q N.natAbs]

/-- Unified first-stage `O(ρ(|N|))` eigenvalue bound (**Lemma 3**, `main.tex:288–295`) for
normalized twisted Hill eigenpairs. -/
theorem abs_eig_sub_le_rhoOsc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ N₀ : ℕ, ∃ C > 0, 3 ≤ N₀ ∧ ∀ {N : ℤ} {lam : ℝ} {y y' : ℝ → ℂ},
      N₀ ≤ N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y' →
      innerOn a y y = 1 →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ C * rhoOsc a q N.natAbs := by
  obtain ⟨N₁, hN₁, hy_bd⟩ := norm_eigenpair_le ha hq
  obtain ⟨CA, hCA, hA_bd⟩ := norm_seriesCoeffA_le ha hq hq0
  obtain ⟨CB, hCB, hB_bd⟩ := norm_seriesCoeffB_le ha hq hq0
  obtain ⟨NR, CR, hCR, _, hR_bd⟩ := norm_seriesRemR_le_rhoOsc_stage1 ha hq
  set Q₁ : ℝ := ∫ x in (0 : ℝ)..a, |q x|
  have hQ₁_nn : 0 ≤ Q₁ := intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _
  set C_sq : ℝ := (a ^ 2 / Real.pi ^ 2 * (5 * (a⁻¹ * Q₁))) ^ 2 * Real.pi ^ 2
  set N_uv : ℕ := Nat.ceil (Real.sqrt (2 * C_sq)) + 1
  set N_lin : ℕ := Nat.ceil (8 * (CA + CB)) + 1
  set N₀ : ℕ := max (max N₁ NR) (max N_uv N_lin)
  have hN₀_ge3 : 3 ≤ N₀ := le_trans hN₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨N₀, 4 * (a⁻¹ + CA + CB + CR + 1), by positivity, hN₀_ge3,
    fun {N lam y y'} hN hlam hy hnorm ↦ ?_⟩
  have hN_N₁ : N₁ ≤ N.natAbs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_NR : NR ≤ N.natAbs := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_uv : N_uv ≤ N.natAbs := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_lin : N_lin ≤ N.natAbs := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N.natAbs := le_trans hN₁ hN_N₁
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hN_pos : (0 : ℝ) < N.natAbs := Nat.cast_pos.mpr (by omega)
  have hc_nn : 0 ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 := by
    have : (3 : ℝ) ≤ N.natAbs := by exact_mod_cast hN3
    have hsub : (0 : ℝ) ≤ (N.natAbs : ℝ) - 1 := by linarith
    positivity
  have hB5 := hy_bd hN_N₁ hlam hy hnorm
  have huv_norm := norm_sq_eigenCoeff_add_sq_sub_one_le ha hq hN0 hc_nn hlam (by linarith) hy
    hnorm hB5
  have huv_half : (1 / 2 : ℝ) ≤ ‖eigenCoeff a y N 0‖ ^ 2 + ‖eigenCoeff a y N N‖ ^ 2 := by
    have hgt : Real.sqrt (2 * C_sq) < (N.natAbs : ℝ) :=
      (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) hN_uv))
    have hsq_lt : 2 * C_sq < (N.natAbs : ℝ) ^ 2 := by
      have h0 : 0 ≤ 2 * C_sq := by dsimp [C_sq]; positivity
      calc 2 * C_sq = (Real.sqrt (2 * C_sq)) ^ 2 := (Real.sq_sqrt h0).symm
        _ < (N.natAbs : ℝ) ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    have hdiv_le : C_sq / (N.natAbs : ℝ) ^ 2 ≤ 1 / 2 :=
      (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr (by linarith)
    linarith [(abs_le.mp huv_norm).1]
  have huv_or : (1 / 2 : ℝ) ≤ ‖eigenCoeff a y N 0‖ ∨ (1 / 2 : ℝ) ≤ ‖eigenCoeff a y N N‖ := by
    by_contra hnot
    push Not at hnot
    have h1 : ‖eigenCoeff a y N 0‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (eigenCoeff a y N 0)]
    have h2 : ‖eigenCoeff a y N N‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (eigenCoeff a y N N)]
    linarith
  have hAB_small : (CA + CB) / (N.natAbs : ℝ) ≤ 1 / 8 := by
    have hgt : 8 * (CA + CB) < (N.natAbs : ℝ) :=
      (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) hN_lin))
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  rcases huv_or with hu | hv
  · exact abs_eig_sub_le_rhoOsc_of_pos_mode ha hq hq0 hCA hCB hA_bd hB_bd hN3 hAB_small hlam hy
      hnorm (hR_bd hN_NR hlam hy hnorm) hu
  · have hlam_neg : |lam - (((-N : ℤ) : ℝ) * Real.pi / a) ^ 2| ≤
        (Real.pi / a) ^ 2 * (((-N).natAbs : ℝ) - 1) / 4 := by
      have hsq : (((-N : ℤ) : ℝ) * Real.pi / a) ^ 2 = ((N : ℝ) * Real.pi / a) ^ 2 := by
        push_cast; ring
      rw [hsq, Int.natAbs_neg]
      exact hlam
    have hy_neg : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (-N)) y y' := by
      rwa [show (-1 : ℂ) ^ (-N) = (-1 : ℂ) ^ N by
        simpa [show N - 2 * N = -N by ring] using neg_one_zpow_sub_two_mul N N]
    have hR_neg := hR_bd (by rw [Int.natAbs_neg]; exact hN_NR) hlam_neg hy_neg hnorm
    have hres := abs_eig_sub_le_rhoOsc_of_pos_mode ha hq hq0 hCA hCB hA_bd hB_bd
      (by rw [Int.natAbs_neg]; exact hN3) (by rw [Int.natAbs_neg]; exact hAB_small)
      hlam_neg hy_neg hnorm hR_neg (by rwa [eigenCoeff_neg_zero])
    have hsq : (((-N : ℤ) : ℝ) * Real.pi / a) ^ 2 = ((N : ℝ) * Real.pi / a) ^ 2 := by
      push_cast; ring
    rwa [hsq, Int.natAbs_neg] at hres

/-- **Lemma 3 (Eq. (3.1), `main.tex:288–295`)**: the periodic Hill eigenvalues
`λ_{2m+1}, λ_{2m+2}` satisfy `λ_{2m+1}, λ_{2m+2} = (2m+2)² π² / a² + O(ρ(m))` as `m → ∞`. -/
theorem hillPeriodicEigOn_sub_le_rhoOsc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      |hillPeriodicEigOn a q (2 * m + 1) - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2| ≤
          C * rhoOsc a q (2 * m + 2) ∧
        |hillPeriodicEigOn a q (2 * m + 2) - (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2| ≤
          C * rhoOsc a q (2 * m + 2) := by
  obtain ⟨N₀, C, hC, _, hbd⟩ := abs_eig_sub_le_rhoOsc ha hq hq0
  have hodd := (Metric.tendsto_nhds.mp (tendsto_hillPeriodicEigOn_odd_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  have heven := (Metric.tendsto_nhds.mp (tendsto_hillPeriodicEigOn_even_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hodd, heven, eventually_ge_atTop N₀] with m hm_odd hm_even hmN
  rw [Real.dist_eq, sub_zero] at hm_odd hm_even
  have hna : (2 * m + 2 : ℤ).natAbs = 2 * m + 2 := rfl
  have hN_ge : N₀ ≤ (2 * m + 2 : ℤ).natAbs := by rw [hna]; omega
  have hrad : (Real.pi / a) ^ 2 / 4 ≤
      (Real.pi / a) ^ 2 * (((2 * m + 2 : ℤ).natAbs : ℝ) - 1) / 4 := by
    rw [hna]
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    calc (Real.pi / a) ^ 2 / 4 = (Real.pi / a) ^ 2 * 1 / 4 := by ring
      _ ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℕ) : ℝ) - 1) / 4 := by gcongr
  have hpow : (-1 : ℂ) ^ (2 * m + 2 : ℤ) = 1 := by
    rw [show (2 * m + 2 : ℤ) = ((2 * (m + 1) : ℕ) : ℤ) by omega, zpow_natCast, pow_mul]
    norm_num
  obtain ⟨y₁, y₁', hy₁, hn₁⟩ := exists_normalized_periodic_eigenpairOn ha hq (2 * m + 1)
  obtain ⟨y₂, y₂', hy₂, hn₂⟩ := exists_normalized_periodic_eigenpairOn ha hq (2 * m + 2)
  rw [← hpow] at hy₁ hy₂
  have hcast : (((2 * m + 2 : ℤ) : ℝ) * Real.pi / a) ^ 2 =
      (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by push_cast; rfl
  refine ⟨?_, ?_⟩
  · have h := hbd hN_ge (by rw [hcast]; exact hm_odd.le.trans hrad) hy₁ hn₁
    rwa [hcast, hna] at h
  · have h := hbd hN_ge (by rw [hcast]; exact hm_even.le.trans hrad) hy₂ hn₂
    rwa [hcast, hna] at h

/-- **Section 4 Remark 1 counterpart of Lemma 3 (`main.tex:553–558`)**: the antiperiodic Hill
eigenvalues `μ_{2m}, μ_{2m+1}` satisfy `μ_{2m}, μ_{2m+1} = (2m+1)² π² / a² + O(ρ(2m+1))`. -/
theorem hillAntiperiodicEigOn_sub_le_rhoOsc {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      |hillAntiperiodicEigOn a q (2 * m) - (((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2| ≤
          C * rhoOsc a q (2 * m + 1) ∧
        |hillAntiperiodicEigOn a q (2 * m + 1) - (((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2| ≤
          C * rhoOsc a q (2 * m + 1) := by
  obtain ⟨N₀, C, hC, _, hbd⟩ := abs_eig_sub_le_rhoOsc ha hq hq0
  have heven := (Metric.tendsto_nhds.mp (tendsto_hillAntiperiodicEigOn_even_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  have hodd := (Metric.tendsto_nhds.mp (tendsto_hillAntiperiodicEigOn_odd_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [heven, hodd, eventually_ge_atTop (N₀ + 1)] with m hm_even hm_odd hmN
  rw [Real.dist_eq, sub_zero] at hm_even hm_odd
  have hna : (2 * m + 1 : ℤ).natAbs = 2 * m + 1 := rfl
  have hN_ge : N₀ ≤ (2 * m + 1 : ℤ).natAbs := by rw [hna]; omega
  have hrad : (Real.pi / a) ^ 2 / 4 ≤
      (Real.pi / a) ^ 2 * (((2 * m + 1 : ℤ).natAbs : ℝ) - 1) / 4 := by
    rw [hna]
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
    have h1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    calc (Real.pi / a) ^ 2 / 4 = (Real.pi / a) ^ 2 * 1 / 4 := by ring
      _ ≤ (Real.pi / a) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) - 1) / 4 := by gcongr
  have hpow : (-1 : ℂ) ^ (2 * m + 1 : ℤ) = -1 := by
    rw [show (2 * m + 1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_add, pow_mul]
    norm_num
  obtain ⟨y₁, y₁', hy₁, hn₁⟩ := exists_normalized_antiperiodic_eigenpairOn ha hq (2 * m)
  obtain ⟨y₂, y₂', hy₂, hn₂⟩ := exists_normalized_antiperiodic_eigenpairOn ha hq (2 * m + 1)
  rw [← hpow] at hy₁ hy₂
  have hcast : (((2 * m + 1 : ℤ) : ℝ) * Real.pi / a) ^ 2 =
      (((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by push_cast; rfl
  refine ⟨?_, ?_⟩
  · have h := hbd hN_ge (by rw [hcast]; exact hm_even.le.trans hrad) hy₁ hn₁
    rwa [hcast, hna] at h
  · have h := hbd hN_ge (by rw [hcast]; exact hm_odd.le.trans hrad) hy₂ hn₂
    rwa [hcast, hna] at h

end Lemma2

end Papers.arxiv_1407_4994
