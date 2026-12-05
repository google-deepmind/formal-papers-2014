module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, "On the asymptotically
   simplicity of periodic eigenvalues and Titchmarsh's formula", arXiv:1407.4994 (v1),
   https://arxiv.org/abs/1407.4994. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1407_4994.EigenvalueEstimates
public import Papers.arxiv_1407_4994.ZeroPotentialDoubleSums

import Papers.arxiv_1407_4994.EigenfunctionTailSums

/-!
# Refined `O(ρ(m) m⁻¹)` Perturbation Remainder Estimates (`arXiv:1407.4994v1`)

This module proves **Lemma 4** (Eq. (3.16), `main.tex:397–487`) of
`arXiv:1407.4994v1`: for high-frequency normalized twisted Hill eigenpairs satisfying Lemma 3's
`O(ρ(|N|))` eigenvalue localization, the second-iterate remainder `seriesRemR` decays as
`O(ρ(|N|) / |N|)`, yielding `R(m) = O(ρ(m) m⁻¹)` and repaired `R'(m) = O(ρ(m) m⁻¹)` for both
periodic (`N = ±(2m+2)`) and antiperiodic (`N = ±(2m+1)`, Section 4 Remark 1) eigenvalues, under
standard Lean axioms.

## Main declarations

- `norm_seriesRemR_le`: unified signed-frequency `O(ρ(|N|) / |N|)` remainder bound.
- `norm_seriesRemR_periodic_le`: **Lemma 4** (Eq. (3.16)) for periodic Hill
  eigenvalues `λ_{2m+1}, λ_{2m+2}` at `+ (2m+2)` (`R(m)`) and `-(2m+2)` (repaired `R'(m)`).
- `norm_seriesRemR_antiperiodic_le`: Section 4 Remark 1 counterpart of Lemma 4 for antiperiodic
  Hill eigenvalues `μ_{2m}, μ_{2m+1}`.

## Source correspondence

- `main.tex` (`arXiv:1407.4994v1`): Section 3, Lemma 4
  (Eqs. (3.16)–(3.19)), and Section 4 Remark 1.

## Formalization notes

- `R'(m)` is formalized as the repaired `-N` remainder `seriesRemR a q y lam (-(2 * m + 2))`
  matching `perturbation_eq_neg_repaired`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_1407_4994

/-! ### Refined `O(ρ(m) m⁻¹)` Remainder Estimate (Lemma 4) -/

section Lemma4

private def shiftPairEquivR : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1, p.1 + p.2)
  invFun q := (q.1, q.2 - q.1)
  left_inv p := Prod.ext rfl (by dsimp; omega)
  right_inv q := Prod.ext rfl (by dsimp; omega)

private lemma innerOn_q_mul_halfModeOn_pos {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) (N s : ℤ) :
    innerOn a (fun x ↦ (q x : ℂ) * halfModeOn a N x) (halfModeOn a (N - 2 * s)) =
      fourierCoeffQ a q (-s) := by
  rw [innerOn_def, fourierCoeffQ_def, innerOn_def]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_assoc, ← halfModeOn_neg, ← halfModeOn_add,
    show N + -(N - 2 * s) = 2 * (-(-s)) by ring,
    halfModeOn_two_mul_eq_fourier ha.ne', fourier_neg, Complex.star_def]

private lemma innerOn_q_mul_halfModeOn_neg {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) (N s : ℤ) :
    innerOn a (fun x ↦ (q x : ℂ) * halfModeOn a (-N) x) (halfModeOn a (N - 2 * s)) =
      fourierCoeffQ a q (N - s) := by
  rw [innerOn_def, fourierCoeffQ_def, innerOn_def]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [mul_assoc, ← halfModeOn_neg, ← halfModeOn_add,
    show -N + -(N - 2 * s) = 2 * (-(N - s)) by ring,
    halfModeOn_two_mul_eq_fourier ha.ne', fourier_neg, Complex.star_def]

private lemma tsum_prod_inv_sq_mul_inv_le {N : ℤ} (hN : 3 ≤ N.natAbs) :
    Summable (fun p : ℤ × ℤ ↦
      ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) ^ 2 *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) +
      ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0) ^ 2)) ∧
    (∑' p : ℤ × ℤ,
      (((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) ^ 2 *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) +
      ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0) ^ 2))) ≤
      16 * Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2 := by
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  set g1 : ℤ → ℝ := fun k ↦ if k ≠ 0 ∧ k ≠ N then |(k : ℝ) * ((N : ℝ) - k)|⁻¹ else 0
  set g2 : ℤ → ℝ := fun k ↦ (if k ≠ 0 ∧ k ≠ N then |(k : ℝ) * ((N : ℝ) - k)|⁻¹ else 0) ^ 2
  have hg1_sum : Summable g1 := summable_inv_mul_sub hN0
  have hg2_sum : Summable g2 := summable_inv_mul_sub_sq hN0
  have hg1_nn : ∀ k, 0 ≤ g1 k := fun k ↦ by dsimp [g1]; split_ifs <;> positivity
  have hg2_nn : ∀ k, 0 ≤ g2 k := fun k ↦ by dsimp [g2]; positivity
  have hpA : Summable (fun q : ℤ × ℤ ↦ g2 q.1 * g1 q.2) :=
    hg2_sum.mul_of_nonneg hg1_sum hg2_nn hg1_nn
  have hpB : Summable (fun q : ℤ × ℤ ↦ g1 q.1 * g2 q.2) :=
    hg1_sum.mul_of_nonneg hg2_sum hg1_nn hg2_nn
  have hcomp : (fun p : ℤ × ℤ ↦
      ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) ^ 2 *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) +
      ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0) ^ 2)) =
      (fun q : ℤ × ℤ ↦ g2 q.1 * g1 q.2 + g1 q.1 * g2 q.2) ∘ shiftPairEquivR := by
    ext p; dsimp [g1, g2, shiftPairEquivR]
  refine ⟨hcomp ▸ shiftPairEquivR.summable_iff.mpr (hpA.add hpB), ?_⟩
  have hts_eq : (∑' p : ℤ × ℤ,
      (((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) ^ 2 *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) +
      ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
        (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0) ^ 2))) =
      (∑' k : ℤ, g2 k) * (∑' k : ℤ, g1 k) + (∑' k : ℤ, g1 k) * (∑' k : ℤ, g2 k) := by
    have h1 : (∑' p : ℤ × ℤ,
        (((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) ^ 2 *
          (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
            |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) +
        ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
          (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
            |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0) ^ 2))) =
        ∑' p : ℤ × ℤ,
          (g2 (shiftPairEquivR p).1 * g1 (shiftPairEquivR p).2 +
            g1 (shiftPairEquivR p).1 * g2 (shiftPairEquivR p).2) :=
      tsum_congr fun p ↦ rfl
    rw [h1, Equiv.tsum_eq shiftPairEquivR
      (fun q : ℤ × ℤ ↦ g2 q.1 * g1 q.2 + g1 q.1 * g2 q.2), hpA.tsum_add hpB,
      hpA.tsum_prod, hpB.tsum_prod]
    simp_rw [hg1_sum.tsum_mul_left, hg2_sum.tsum_mul_left]
    rw [hg2_sum.tsum_mul_right, hg1_sum.tsum_mul_right]
  rw [hts_eq]
  have hts2_eq : (∑' k : ℤ, g2 k) =
      ∑' k : ℤ, if k ≠ 0 ∧ k ≠ N then |(k : ℝ) * ((N : ℝ) - k)|⁻¹ ^ 2 else 0 :=
    tsum_congr fun k ↦ by dsimp [g2]; split_ifs <;> simp
  have hbd2 : (∑' k : ℤ, g2 k) ≤ Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2 := by
    rw [hts2_eq]; exact sum_inv_mul_sub_sq_le hN0
  have hN_pos : (0 : ℝ) < N.natAbs := Nat.cast_pos.mpr (by omega)
  have hlog_div : Real.log N.natAbs / (N.natAbs : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    have h := Real.add_one_le_exp (Real.log N.natAbs)
    rw [Real.exp_log hN_pos] at h
    linarith
  have hbd1 : (∑' k : ℤ, g1 k) ≤ 8 := by
    calc ∑' k : ℤ, g1 k ≤ 8 * Real.log N.natAbs / (N.natAbs : ℝ) := sum_inv_mul_sub_le hN
      _ = 8 * (Real.log N.natAbs / (N.natAbs : ℝ)) := by ring
      _ ≤ 8 * 1 := by gcongr
      _ = 8 := mul_one 8
  have h1_nn : 0 ≤ ∑' k : ℤ, g1 k := tsum_nonneg hg1_nn
  have h2_nn : 0 ≤ ∑' k : ℤ, g2 k := tsum_nonneg hg2_nn
  have hm1 := mul_le_mul hbd2 hbd1 h1_nn (by positivity)
  have hm2 := mul_le_mul hbd1 hbd2 h2_nn (by positivity)
  have halg : Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2 * 8 + 8 * (Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2) =
      16 * Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2 := by ring
  linarith

private lemma norm_seriesRemR_sub_zero_denom_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) {N : ℤ} (hN : 3 ≤ N.natAbs)
    {lam c : ℝ} (hc : 0 ≤ c) (hlam : |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ c)
    (hc_bd : 2 * c ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1)) {y y' : ℝ → ℂ}
    (hy : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y')
    (hB5 : ∀ x ∈ Icc 0 a, ‖y x‖ ≤ 5) :
    Summable (fun p : ℤ × ℤ ↦
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
            innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
          ((p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2))
      else 0) ∧
    ‖seriesRemR a q y lam N -
      ((a ^ 4 / (16 * Real.pi ^ 4) : ℝ) : ℂ) * ∑' p : ℤ × ℤ,
        if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
              innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
            ((p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2))
        else 0‖ ≤
      (20 * (a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|) ^ 3 * a ^ 6 / Real.pi ^ 4) *
        |lam - ((N : ℝ) * Real.pi / a) ^ 2| / (N.natAbs : ℝ) ^ 2 := by
  have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
  set Mq : ℝ := a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  obtain ⟨hprod11, _⟩ := tsum_prod_inv_mul_sub_le hN
  have hsum0 : Summable (fun p : ℤ × ℤ ↦
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
            innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
          ((p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2))
      else 0) := by
    refine (hprod11.mul_left (5 * Mq ^ 3)).of_norm_bounded fun p ↦ ?_
    by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N
    · simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, ne_eq, not_false_eq_true,
        and_self, ↓reduceIte]
      have hnum : ‖fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
            innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2)))‖ ≤
          5 * Mq ^ 3 := by
        rw [norm_mul, norm_mul]
        have h12 : ‖fourierCoeffQ a q p.1‖ * ‖fourierCoeffQ a q p.2‖ ≤ Mq ^ 2 := by
          rw [sq]
          exact mul_le_mul (norm_fourierCoeffQ_le ha q p.1) (norm_fourierCoeffQ_le ha q p.2)
            (norm_nonneg _) hMq_nn
        have h3 := norm_innerOn_potential_mul_le ha hq hsol.continuousOn hB5
          (N - 2 * (p.1 + p.2))
        exact (mul_le_mul h12 h3 (norm_nonneg _) (sq_nonneg Mq)).trans_eq (by ring)
      have hden_eq : ‖(p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2)‖ =
          |(p.1 : ℝ) * ((N : ℝ) - p.1)| *
            |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))| := by
        rw [show (p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2) =
            (((p.1 : ℝ) * ((N : ℝ) - p.1) : ℝ) : ℂ) *
              ((((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ)) : ℝ) : ℂ) by
              push_cast; ring,
          norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [norm_div, hden_eq, div_eq_mul_inv, mul_inv]
      exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
    · simp only [hp, ↓reduceIte, norm_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
  refine ⟨hsum0, ?_⟩
  set c0 : ℂ := ((a ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ)
  have hc0_sq : ((a ^ 4 / (16 * Real.pi ^ 4) : ℝ) : ℂ) = c0 * c0 := by
    dsimp [c0]; push_cast; ring
  rw [seriesRemR_def, hc0_sq, ← hsum0.tsum_mul_left (c0 * c0),
    ← (summable_seriesRemR ha hq hN0 hc hlam hc_bd hy).tsum_sub (hsum0.mul_left (c0 * c0))]
  obtain ⟨hprod21_sum, hprod21_le⟩ := tsum_prod_inv_sq_mul_inv_le hN
  set Λ : ℝ := |lam - ((N : ℝ) * Real.pi / a) ^ 2|
  set K : ℝ := (5 * Mq ^ 3) * (a ^ 6 / (4 * Real.pi ^ 6)) * Λ
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hmaj := hprod21_sum.mul_left K
  have hterm : ∀ p : ℤ × ℤ,
      ‖(if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
              innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
            (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2)))
        else 0) -
        (c0 * c0) * (if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
              innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
            ((p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2))
        else 0)‖ ≤
      K * (((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) ^ 2 *
          (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
            |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) +
        ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
          (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
            |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0) ^ 2)) :=
      fun p ↦ by
    by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N
    · simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, ne_eq, not_false_eq_true,
        and_self, ↓reduceIte]
      set Z : ℂ := fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
        innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2)))
      have hZ : ‖Z‖ ≤ 5 * Mq ^ 3 := by
        dsimp [Z]; rw [norm_mul, norm_mul]
        have h12 : ‖fourierCoeffQ a q p.1‖ * ‖fourierCoeffQ a q p.2‖ ≤ Mq ^ 2 := by
          rw [sq]
          exact mul_le_mul (norm_fourierCoeffQ_le ha q p.1) (norm_fourierCoeffQ_le ha q p.2)
            (norm_nonneg _) hMq_nn
        have h3 := norm_innerOn_potential_mul_le ha hq hsol.continuousOn hB5
          (N - 2 * (p.1 + p.2))
        exact (mul_le_mul h12 h3 (norm_nonneg _) (sq_nonneg Mq)).trans_eq (by ring)
      set u1 : ℂ := (eigDiff a lam (N - 2 * p.1))⁻¹
      set v1 : ℂ := c0 * ((p.1 : ℂ) * ((N : ℂ) - p.1))⁻¹
      set u2 : ℂ := (eigDiff a lam (N - 2 * (p.1 + p.2)))⁻¹
      set v2' : ℂ := c0 * (((p.1 + p.2 : ℤ) : ℂ) * ((N : ℂ) - ((p.1 + p.2 : ℤ) : ℂ)))⁻¹
      have hv2_eq : v2' = c0 * (((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2))⁻¹ := by
        dsimp [v2']; congr 2; push_cast; ring
      have hsplit : Z / (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2))) -
          (c0 * c0) * (Z / ((p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) *
            ((N : ℂ) - p.1 - p.2))) =
          Z * ((u1 - v1) * u2 + v1 * (u2 - v2')) := by
        have hden0 : ((p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2)) =
            ((p.1 : ℂ) * ((N : ℂ) - p.1)) * (((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2)) := by
          ring
        rw [hden0, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, hv2_eq]
        dsimp [u1, v1, u2]
        ring
      rw [hsplit, norm_mul]
      have hd1 := norm_inv_eigDiff_sub_zero_le ha hN0 hc hlam hc_bd hp.1 hp.2.2.2.1
      have hd2 := norm_inv_eigDiff_sub_zero_le ha hN0 hc hlam hc_bd hp.2.2.1 hp.2.2.2.2
      have hu2_le : ‖u2‖ ≤ (a ^ 2 / Real.pi ^ 2) *
          |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ := by
        simpa [u2, one_mul] using
          norm_div_eigDiff_sub_le ha hN0 hc hlam hc_bd hp.2.2.1 hp.2.2.2.2 1
      have hv1_le : ‖v1‖ ≤ (a ^ 2 / Real.pi ^ 2) * |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ := by
        dsimp [v1, c0]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_inv,
          show (p.1 : ℂ) * ((N : ℂ) - p.1) = (((p.1 : ℝ) * ((N : ℝ) - p.1) : ℝ) : ℂ) by
            push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
        have h4 : a ^ 2 / (4 * Real.pi ^ 2) ≤ a ^ 2 / Real.pi ^ 2 := by
          have : 0 ≤ a ^ 2 / Real.pi ^ 2 := by positivity
          linarith [show a ^ 2 / (4 * Real.pi ^ 2) = (1 / 4 : ℝ) * (a ^ 2 / Real.pi ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      have hcomb : ‖(u1 - v1) * u2 + v1 * (u2 - v2')‖ ≤
          (a ^ 6 / (4 * Real.pi ^ 6)) * Λ *
            ((|(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹) ^ 2 *
              |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ +
             |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ *
              (|((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹) ^ 2) := by
        have ht := norm_add_le ((u1 - v1) * u2) (v1 * (u2 - v2'))
        rw [norm_mul, norm_mul] at ht
        have hp1 := mul_le_mul hd1 hu2_le (norm_nonneg _) (by positivity)
        have hp2 := mul_le_mul hv1_le hd2 (norm_nonneg _) (by positivity)
        refine ht.trans ?_
        calc ‖u1 - v1‖ * ‖u2‖ + ‖v1‖ * ‖u2 - v2'‖
            ≤ ((a ^ 4 / (4 * Real.pi ^ 4)) * Λ * (|(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹) ^ 2) *
                ((a ^ 2 / Real.pi ^ 2) *
                  |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹) +
              ((a ^ 2 / Real.pi ^ 2) * |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹) *
                ((a ^ 4 / (4 * Real.pi ^ 4)) * Λ *
                  (|((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹) ^ 2) :=
              add_le_add hp1 hp2
          _ = _ := by field_simp [Real.pi_pos.ne']
      exact (mul_le_mul hZ hcomb (norm_nonneg _) (by positivity)).trans_eq (by dsimp [K]; ring)
    · simp only [hp, ↓reduceIte, mul_zero, sub_zero, norm_zero]
      exact mul_nonneg hK_nn (add_nonneg
        (mul_nonneg (by positivity) (by split_ifs <;> positivity))
        (mul_nonneg (by split_ifs <;> positivity) (by positivity)))
  have hdiff_sum := hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hts := (norm_tsum_le_tsum_norm hdiff_sum).trans (hdiff_sum.tsum_le_tsum hterm hmaj)
  rw [hprod21_sum.tsum_mul_left] at hts
  refine hts.trans ?_
  calc K * (∑' p : ℤ × ℤ, _)
      ≤ K * (16 * Real.pi ^ 2 / (N.natAbs : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod21_le hK_nn
    _ = (20 * Mq ^ 3 * a ^ 6 / Real.pi ^ 4) * Λ / (N.natAbs : ℝ) ^ 2 := by
        dsimp [K]; field_simp [Real.pi_pos.ne']; ring

/-- Unified **Lemma 4 (Eq. (3.16), `main.tex:397–402`)**: for high-frequency normalized twisted
Hill eigenpairs satisfying `|λ - (Nπ/a)²| ≤ C₀ ρ(|N|)`, the second-iterate remainder satisfies
`‖seriesRemR a q y lam N‖ ≤ C * ρ(|N|) / |N|`. -/
theorem norm_seriesRemR_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ N₀ : ℕ, ∃ C > 0, 3 ≤ N₀ ∧ ∀ {N : ℤ} {lam : ℝ} {y y' : ℝ → ℂ},
      N₀ ≤ N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ C₀ * rhoOsc a q N.natAbs →
      |lam - ((N : ℝ) * Real.pi / a) ^ 2| ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 →
      IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ N) y y' →
      innerOn a y y = 1 →
      ‖seriesRemR a q y lam N‖ ≤ C * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
  obtain ⟨N₁, hN₁, hy_bd⟩ := norm_eigenpair_le ha hq
  obtain ⟨CS, hCS, hS_bd⟩ := norm_sumRemSZero_le ha hq hq0
  obtain ⟨CI, hCI, hI_bd⟩ := norm_sumRemIZero_le ha hq hq0
  set Mq : ℝ := a⁻¹ * ∫ x in (0 : ℝ)..a, |q x|
  have hMq_nn : 0 ≤ Mq := mul_nonneg (inv_nonneg.mpr ha.le)
    (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)
  set C_diff : ℝ := (20 * Mq ^ 3 * a ^ 6 / Real.pi ^ 4) * C₀
  set C_SI : ℝ := (a ^ 4 / (16 * Real.pi ^ 4)) * (CS + CI)
  set C_rem : ℝ := (a ^ 4 / (16 * Real.pi ^ 4)) *
    (512 * Mq ^ 3 * (a ^ 2 / Real.pi ^ 2 * (5 * Mq)))
  by_cases hq_nz : ∃ x₀ ∈ Icc 0 a, ∫ t in (0 : ℝ)..x₀, q t ≠ 0
  · obtain ⟨C_ρ, hC_ρ, hρ_lb⟩ := rhoOsc_lower_bound ha hq hq_nz
    set C_tot : ℝ := C_diff + C_SI + 64 * C_rem / C_ρ + 1
    have hC_tot : 0 < C_tot := by
      have : 0 ≤ C_diff := by dsimp [C_diff]; positivity
      have : 0 ≤ C_SI := by dsimp [C_SI]; positivity
      have : 0 ≤ C_rem := by dsimp [C_rem]; positivity
      dsimp [C_tot]; positivity
    refine ⟨N₁, C_tot, hC_tot, hN₁, fun {N lam y y'} hN hlam_ρ hlam_rad hy hnorm ↦ ?_⟩
    have hN3 : 3 ≤ N.natAbs := le_trans hN₁ hN
    have hN0 : N ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hN1_ge1 : (1 : ℝ) ≤ N.natAbs := Nat.one_le_cast.mpr (by omega)
    have hN_pos : (0 : ℝ) < N.natAbs := lt_of_lt_of_le zero_lt_one hN1_ge1
    have hc_nn : 0 ≤ (Real.pi / a) ^ 2 * ((N.natAbs : ℝ) - 1) / 4 := by
      have : (3 : ℝ) ≤ N.natAbs := by exact_mod_cast hN3
      have hsub : (0 : ℝ) ≤ (N.natAbs : ℝ) - 1 := by linarith
      positivity
    obtain ⟨_, hsol, _, _⟩ := isTwistedHillEigenpairOn_iff.mp hy
    have hB5 := hy_bd hN hlam_rad hy hnorm
    obtain ⟨hsum0, hdiff⟩ := norm_seriesRemR_sub_zero_denom_le ha hq hN3 hc_nn hlam_rad
      (by linarith) hy hB5
    set R₀ : ℂ := ∑' p : ℤ × ℤ,
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
            innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
          ((p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2))
      else 0
    set u : ℂ := eigenCoeff a y N 0
    set v : ℂ := eigenCoeff a y N N
    set h : ℝ → ℂ := eigenRemainder a y N
    have hh_cont : ContinuousOn h (Icc 0 a) := by
      dsimp only [h]
      rw [eigenRemainder_def]
      exact (hsol.continuousOn.sub (continuousOn_const.mul
        (continuous_halfModeOn a N).continuousOn)).sub
        (continuousOn_const.mul (continuous_halfModeOn a (-N)).continuousOn)
    have hinner_decomp : ∀ s : ℤ,
        innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * s)) =
          u * fourierCoeffQ a q (-s) + v * fourierCoeffQ a q (N - s) +
            innerOn a (fun x ↦ (q x : ℂ) * h x) (halfModeOn a (N - 2 * s)) := fun s ↦ by
      have hy_eq : (fun x : ℝ ↦ (q x : ℂ) * y x) =
          fun x ↦ ((u * ((q x : ℂ) * halfModeOn a N x) +
            v * ((q x : ℂ) * halfModeOn a (-N) x)) + (q x : ℂ) * h x) := by
        ext x; dsimp [u, v, h]; rw [eigenRemainder_apply]; ring
      have hint_term : ∀ g : ℝ → ℂ, ContinuousOn g (Icc 0 a) →
          IntervalIntegrable (fun x ↦ (q x : ℂ) * g x * star (halfModeOn a (N - 2 * s) x))
            volume 0 a := fun g hg ↦ by
        have hc : ContinuousOn (fun x ↦ g x * star (halfModeOn a (N - 2 * s) x)) (uIcc 0 a) := by
          rw [uIcc_of_le ha.le]
          exact hg.mul (continuous_star.comp (continuous_halfModeOn a (N - 2 * s))).continuousOn
        exact ((intervalIntegrable_ofReal_pot hq).mul_continuousOn hc).congr fun _ _ ↦ by ring
      have hi1 : IntervalIntegrable (fun x ↦ u * ((q x : ℂ) * halfModeOn a N x) *
          star (halfModeOn a (N - 2 * s) x)) volume 0 a :=
        ((hint_term _ (continuous_halfModeOn a N).continuousOn).const_mul u).congr
          fun _ _ ↦ by ring
      have hi2 : IntervalIntegrable (fun x ↦ v * ((q x : ℂ) * halfModeOn a (-N) x) *
          star (halfModeOn a (N - 2 * s) x)) volume 0 a :=
        ((hint_term _ (continuous_halfModeOn a (-N)).continuousOn).const_mul v).congr
          fun _ _ ↦ by ring
      have hi12 : IntervalIntegrable (fun x ↦ (u * ((q x : ℂ) * halfModeOn a N x) +
          v * ((q x : ℂ) * halfModeOn a (-N) x)) * star (halfModeOn a (N - 2 * s) x))
          volume 0 a := (hi1.add hi2).congr fun _ _ ↦ (add_mul _ _ _).symm
      have hi3 := hint_term h hh_cont
      rw [hy_eq, innerOn_add_left hi12 hi3, innerOn_add_left hi1 hi2,
        innerOn_const_mul_left, innerOn_const_mul_left,
        innerOn_q_mul_halfModeOn_pos ha q N s, innerOn_q_mul_halfModeOn_neg ha q N s]
    set remTerm : ℤ × ℤ → ℂ := fun p ↦
      if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
        fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
            innerOn a (fun x ↦ (q x : ℂ) * h x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
          ((p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2))
      else 0
    have hS_sum := (summable_sumRemSZero ha (q := q) N).mul_left u
    have hI_sum := (summable_sumRemIZero ha (q := q) N).mul_left v
    have hrem_eq : remTerm = fun p ↦
        (if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
              innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
            ((p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2))
        else 0) -
        (u * (if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (-p.1 - p.2) /
            ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2)) else 0) +
         v * (if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 * fourierCoeffQ a q (N - p.1 - p.2) /
            ((p.1 : ℂ) * (N - p.1) * (p.1 + p.2) * (N - p.1 - p.2)) else 0)) := by
      ext p; dsimp only [remTerm]
      split_ifs with hp
      · rw [hinner_decomp (p.1 + p.2), show -(p.1 + p.2) = -p.1 - p.2 by ring,
          show N - (p.1 + p.2) = N - p.1 - p.2 by ring]
        ring
      · ring
    have hR₀_split : R₀ = u * sumRemSZero a q N + v * sumRemIZero a q N + ∑' p, remTerm p := by
      have hts := hsum0.tsum_sub (hS_sum.add hI_sum)
      rw [← hrem_eq, hS_sum.tsum_add hI_sum,
        (summable_sumRemSZero ha (q := q) N).tsum_mul_left,
        (summable_sumRemIZero ha (q := q) N).tsum_mul_left,
        ← sumRemSZero_def, ← sumRemIZero_def] at hts
      dsimp only [R₀] at hts ⊢
      linear_combination -hts
    have hh_sup := eigenRemainder_sup_le ha hq hN3 hc_nn hlam_rad (by linarith) hy hB5
    set Bh : ℝ := (a ^ 2 / Real.pi ^ 2 * (5 * Mq)) * (8 * Real.log N.natAbs / N.natAbs)
    obtain ⟨hprod11, hprod11_le⟩ := tsum_prod_inv_mul_sub_le hN3
    have hrem_maj := hprod11.mul_left (Mq ^ 2 * (Bh * Mq))
    have hrem_term : ∀ p : ℤ × ℤ, ‖remTerm p‖ ≤ (Mq ^ 2 * (Bh * Mq)) *
        ((if p.1 ≠ 0 ∧ p.1 ≠ N then |(p.1 : ℝ) * ((N : ℝ) - p.1)|⁻¹ else 0) *
          (if p.1 + p.2 ≠ 0 ∧ p.1 + p.2 ≠ N then
            |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))|⁻¹ else 0)) := fun p ↦ by
      dsimp only [remTerm]
      by_cases hp : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N
      · simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, ne_eq, not_false_eq_true,
          and_self, ↓reduceIte]
        have hnum : ‖fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
              innerOn a (fun x ↦ (q x : ℂ) * h x) (halfModeOn a (N - 2 * (p.1 + p.2)))‖ ≤
            Mq ^ 2 * (Bh * Mq) := by
          rw [norm_mul, norm_mul]
          have h12 : ‖fourierCoeffQ a q p.1‖ * ‖fourierCoeffQ a q p.2‖ ≤ Mq ^ 2 := by
            rw [sq]
            exact mul_le_mul (norm_fourierCoeffQ_le ha q p.1) (norm_fourierCoeffQ_le ha q p.2)
              (norm_nonneg _) hMq_nn
          have h3 := norm_innerOn_potential_mul_le ha hq hh_cont hh_sup (N - 2 * (p.1 + p.2))
          exact mul_le_mul h12 h3 (norm_nonneg _) (sq_nonneg Mq)
        have hden_eq :
            ‖(p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2)‖ =
            |(p.1 : ℝ) * ((N : ℝ) - p.1)| *
              |((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ))| := by
          rw [show (p.1 : ℂ) * ((N : ℂ) - p.1) * ((p.1 : ℂ) + p.2) * ((N : ℂ) - p.1 - p.2) =
              (((p.1 : ℝ) * ((N : ℝ) - p.1) : ℝ) : ℂ) *
                ((((p.1 + p.2 : ℤ) : ℝ) * ((N : ℝ) - ((p.1 + p.2 : ℤ) : ℝ)) : ℝ) : ℂ) by
                push_cast; ring,
            norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        rw [norm_div, hden_eq, div_eq_mul_inv, mul_inv]
        exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
      · simp only [hp, ↓reduceIte, norm_zero]
        have hBh_nn : 0 ≤ Bh := by
          dsimp [Bh]
          have hlog_nn : 0 ≤ Real.log N.natAbs := Real.log_nonneg hN1_ge1
          positivity
        exact mul_nonneg (by positivity)
          (mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
    have hrem_norm_sum := hrem_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hrem_term
    have hBh_nn : 0 ≤ Bh := by
      dsimp [Bh]
      have hlog_nn : 0 ≤ Real.log N.natAbs := Real.log_nonneg hN1_ge1
      positivity
    have hrem_le : ‖∑' p, remTerm p‖ ≤
        (512 * Mq ^ 3 * (a ^ 2 / Real.pi ^ 2 * (5 * Mq))) *
          ((Real.log N.natAbs) ^ 3 / (N.natAbs : ℝ) ^ 3) := by
      have hts := (norm_tsum_le_tsum_norm hrem_norm_sum).trans
        (hrem_norm_sum.tsum_le_tsum hrem_term hrem_maj)
      rw [hprod11.tsum_mul_left] at hts
      refine hts.trans ?_
      calc (Mq ^ 2 * (Bh * Mq)) * _
          ≤ (Mq ^ 2 * (Bh * Mq)) * (64 * (Real.log N.natAbs) ^ 2 / (N.natAbs : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod11_le (by positivity)
        _ = (512 * Mq ^ 3 * (a ^ 2 / Real.pi ^ 2 * (5 * Mq))) *
              ((Real.log N.natAbs) ^ 3 / (N.natAbs : ℝ) ^ 3) := by dsimp [Bh]; ring
    have hρ := hρ_lb N.natAbs (by omega)
    have hcube_bd : ((Real.log N.natAbs) ^ 3 / (N.natAbs : ℝ) ^ 3) ≤
        (64 / C_ρ) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
      have hc := log_cube_div_cube_le (by omega : 1 ≤ N.natAbs)
      have hinv : 1 / (N.natAbs : ℝ) ≤ rhoOsc a q N.natAbs / C_ρ := by
        rw [div_le_div_iff₀ hN_pos hC_ρ]
        have hm := (div_le_iff₀ hN_pos).mp hρ
        linarith
      calc (Real.log N.natAbs) ^ 3 / (N.natAbs : ℝ) ^ 3
          ≤ 64 / (N.natAbs : ℝ) ^ 2 := hc
        _ = (64 * (1 / (N.natAbs : ℝ))) / (N.natAbs : ℝ) := by ring
        _ ≤ (64 * (rhoOsc a q N.natAbs / C_ρ)) / (N.natAbs : ℝ) := by gcongr
        _ = (64 / C_ρ) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by ring
    have hu_le1 := norm_eigenCoeff_le_one ha hsol.continuousOn hnorm N 0
    have hv_le1 := norm_eigenCoeff_le_one ha hsol.continuousOn hnorm N N
    have hS_le : ‖u * sumRemSZero a q N‖ ≤ CS * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
      rw [norm_mul]
      calc ‖u‖ * ‖sumRemSZero a q N‖
          ≤ 1 * (CS * rhoOsc a q N.natAbs / (N.natAbs : ℝ) ^ 2) :=
            mul_le_mul hu_le1 (hS_bd N hN0) (norm_nonneg _) zero_le_one
        _ = CS * rhoOsc a q N.natAbs / (N.natAbs : ℝ) ^ 2 := one_mul _
        _ ≤ CS * rhoOsc a q N.natAbs / (N.natAbs : ℝ) :=
            div_le_div_of_nonneg_left
              (mul_nonneg hCS.le (rhoOsc_nonneg a q N.natAbs)) hN_pos (by nlinarith)
    have hI_le : ‖v * sumRemIZero a q N‖ ≤ CI * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
      rw [norm_mul]
      calc ‖v‖ * ‖sumRemIZero a q N‖
          ≤ 1 * (CI * rhoOsc a q N.natAbs / (N.natAbs : ℝ) ^ 2) :=
            mul_le_mul hv_le1 (hI_bd N hN0) (norm_nonneg _) zero_le_one
        _ = CI * rhoOsc a q N.natAbs / (N.natAbs : ℝ) ^ 2 := one_mul _
        _ ≤ CI * rhoOsc a q N.natAbs / (N.natAbs : ℝ) :=
            div_le_div_of_nonneg_left
              (mul_nonneg hCI.le (rhoOsc_nonneg a q N.natAbs)) hN_pos (by nlinarith)
    set c4 : ℂ := ((a ^ 4 / (16 * Real.pi ^ 4) : ℝ) : ℂ)
    have hR₀_norm : ‖c4 * R₀‖ ≤
        (C_SI + 64 * C_rem / C_ρ) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
      rw [norm_mul, show ‖c4‖ = a ^ 4 / (16 * Real.pi ^ 4) by
        dsimp [c4]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)], hR₀_split]
      have ht1 := norm_add_le (u * sumRemSZero a q N + v * sumRemIZero a q N) (∑' p, remTerm p)
      have ht2 := norm_add_le (u * sumRemSZero a q N) (v * sumRemIZero a q N)
      have hrem_le' : (a ^ 4 / (16 * Real.pi ^ 4)) * ‖∑' p, remTerm p‖ ≤
          (64 * C_rem / C_ρ) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_left (hrem_le.trans
          (mul_le_mul_of_nonneg_left hcube_bd (by positivity)))
          (by positivity : 0 ≤ a ^ 4 / (16 * Real.pi ^ 4))
        exact hm1.trans_eq (by dsimp [C_rem]; ring)
      have hSI_le' : (a ^ 4 / (16 * Real.pi ^ 4)) *
          (‖u * sumRemSZero a q N‖ + ‖v * sumRemIZero a q N‖) ≤
          C_SI * rhoOsc a q N.natAbs / (N.natAbs : ℝ) :=
        (mul_le_mul_of_nonneg_left (add_le_add hS_le hI_le) (by positivity)).trans_eq
          (by dsimp [C_SI]; ring)
      have htri_mul := mul_le_mul_of_nonneg_left (ht1.trans (add_le_add ht2 le_rfl))
        (by positivity : 0 ≤ a ^ 4 / (16 * Real.pi ^ 4))
      linarith [show (C_SI + 64 * C_rem / C_ρ) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) =
        C_SI * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
          (64 * C_rem / C_ρ) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) by ring]
    have hdiff' : ‖seriesRemR a q y lam N - c4 * R₀‖ ≤
        C_diff * rhoOsc a q N.natAbs / (N.natAbs : ℝ) := by
      refine hdiff.trans ?_
      calc (20 * Mq ^ 3 * a ^ 6 / Real.pi ^ 4) * |lam - ((N : ℝ) * Real.pi / a) ^ 2| /
            (N.natAbs : ℝ) ^ 2
          ≤ (20 * Mq ^ 3 * a ^ 6 / Real.pi ^ 4) * (C₀ * rhoOsc a q N.natAbs) /
              (N.natAbs : ℝ) ^ 2 := by gcongr
        _ = C_diff * rhoOsc a q N.natAbs / (N.natAbs : ℝ) ^ 2 := by dsimp [C_diff]; ring
        _ ≤ C_diff * rhoOsc a q N.natAbs / (N.natAbs : ℝ) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (by dsimp [C_diff]; positivity) (rhoOsc_nonneg a q N.natAbs))
              hN_pos (by nlinarith)
    have htri : ‖seriesRemR a q y lam N‖ ≤ ‖seriesRemR a q y lam N - c4 * R₀‖ + ‖c4 * R₀‖ := by
      have ht := norm_add_le (seriesRemR a q y lam N - c4 * R₀) (c4 * R₀)
      rwa [sub_add_cancel] at ht
    have hr_div_nn : 0 ≤ rhoOsc a q N.natAbs / (N.natAbs : ℝ) :=
      div_nonneg (rhoOsc_nonneg a q N.natAbs) hN_pos.le
    have hsum_step : ‖seriesRemR a q y lam N‖ ≤
        (C_diff + C_SI + 64 * C_rem / C_ρ) * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) := by
      linarith [htri, hdiff', hR₀_norm,
        show C_diff * rhoOsc a q N.natAbs / (N.natAbs : ℝ) +
            (C_SI + 64 * C_rem / C_ρ) * rhoOsc a q N.natAbs / (N.natAbs : ℝ) =
          (C_diff + C_SI + 64 * C_rem / C_ρ) *
            (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) by ring]
    have htot_step : (C_diff + C_SI + 64 * C_rem / C_ρ) *
        (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) ≤
        C_tot * (rhoOsc a q N.natAbs / (N.natAbs : ℝ)) :=
      mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) hr_div_nn
    exact (hsum_step.trans htot_step).trans_eq (by ring)
  · refine ⟨N₁, 1, zero_lt_one, hN₁, fun {N lam y y'} _ _ _ _ _ ↦ ?_⟩
    push Not at hq_nz
    have hfc0 := fourierCoeffQ_eq_zero_of_forall_integral_eq_zero ha hq hq_nz
    rw [seriesRemR_def]
    have hz : (fun p : ℤ × ℤ ↦
        if p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0 ∧ p.1 ≠ N ∧ p.1 + p.2 ≠ N then
          fourierCoeffQ a q p.1 * fourierCoeffQ a q p.2 *
              innerOn a (fun x ↦ (q x : ℂ) * y x) (halfModeOn a (N - 2 * (p.1 + p.2))) /
            (eigDiff a lam (N - 2 * p.1) * eigDiff a lam (N - 2 * (p.1 + p.2)))
        else 0) = fun _ ↦ 0 := funext fun p ↦ by
      split_ifs
      · simp [hfc0 p.1]
      · rfl
    rw [hz, tsum_zero, norm_zero, one_mul]
    exact div_nonneg (rhoOsc_nonneg a q N.natAbs) (Nat.cast_nonneg _)

/-- **Lemma 4 (Eq. (3.16), Eq. (3.16), `main.tex:397–402`)**: for all sufficiently large `m`
and any normalized periodic eigenpair `(y, y')` at `λ ∈ {λ_{2m+1}, λ_{2m+2}}`, both `R(m)`
(`seriesRemR` at `2m+2`) and repaired `R'(m)` (`seriesRemR` at `-(2m+2)`) satisfy `O(ρ(m) m⁻¹)`. -/
theorem norm_seriesRemR_periodic_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop, ∀ {lam : ℝ} {y y' : ℝ → ℂ},
      (lam = hillPeriodicEigOn a q (2 * m + 1) ∨ lam = hillPeriodicEigOn a q (2 * m + 2)) →
      IsTwistedHillEigenpairOn a q (lam : ℂ) 1 y y' →
      innerOn a y y = 1 →
      ‖seriesRemR a q y lam (2 * m + 2 : ℤ)‖ ≤ C * rhoOsc a q (2 * m + 2) / (m : ℝ) ∧
        ‖seriesRemR a q y lam (-(2 * m + 2 : ℤ))‖ ≤ C * rhoOsc a q (2 * m + 2) / (m : ℝ) := by
  obtain ⟨C₀, hC₀, hL1⟩ := hillPeriodicEigOn_sub_le_rhoOsc ha hq hq0
  obtain ⟨N₀, C, hC, _, hR⟩ := norm_seriesRemR_le ha hq hq0 hC₀
  have hodd := (Metric.tendsto_nhds.mp (tendsto_hillPeriodicEigOn_odd_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  have heven := (Metric.tendsto_nhds.mp (tendsto_hillPeriodicEigOn_even_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hL1, hodd, heven, eventually_ge_atTop (max N₀ 1)]
    with m hm_L1 hm_odd hm_even hmN
  intro lam y y' hlam_or hy hnorm
  rw [Real.dist_eq, sub_zero] at hm_odd hm_even
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (le_trans (le_max_right N₀ 1) hmN)
  have hna : (2 * m + 2 : ℤ).natAbs = 2 * m + 2 := rfl
  have hN_ge : N₀ ≤ (2 * m + 2 : ℤ).natAbs := by
    rw [hna]; have := le_trans (le_max_left N₀ 1) hmN; omega
  have hcast : (((2 * m + 2 : ℤ) : ℝ) * Real.pi / a) ^ 2 =
      (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by push_cast; rfl
  have hcast_neg : (((-(2 * m + 2 : ℤ)) : ℝ) * Real.pi / a) ^ 2 =
      (((2 * m + 2 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by push_cast; ring
  have hlam_ρ : |lam - (((2 * m + 2 : ℤ) : ℝ) * Real.pi / a) ^ 2| ≤
      C₀ * rhoOsc a q (2 * m + 2) := by
    rw [hcast]
    rcases hlam_or with rfl | rfl
    · exact hm_L1.1
    · exact hm_L1.2
  have hlam_rad : |lam - (((2 * m + 2 : ℤ) : ℝ) * Real.pi / a) ^ 2| ≤
      (Real.pi / a) ^ 2 * (((2 * m + 2 : ℤ).natAbs : ℝ) - 1) / 4 := by
    rw [hcast, hna]
    have hrad : (Real.pi / a) ^ 2 / 4 ≤
        (Real.pi / a) ^ 2 * (((2 * m + 2 : ℕ) : ℝ) - 1) / 4 := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      calc (Real.pi / a) ^ 2 / 4 = (Real.pi / a) ^ 2 * 1 / 4 := by ring
        _ ≤ (Real.pi / a) ^ 2 * (((2 * m + 2 : ℕ) : ℝ) - 1) / 4 := by gcongr
    rcases hlam_or with rfl | rfl
    · exact hm_odd.le.trans hrad
    · exact hm_even.le.trans hrad
  have hpow_pos : (-1 : ℂ) ^ (2 * m + 2 : ℤ) = 1 := by
    rw [show (2 * m + 2 : ℤ) = ((2 * (m + 1) : ℕ) : ℤ) by omega, zpow_natCast, pow_mul]
    norm_num
  have hy_pos : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (2 * m + 2 : ℤ)) y y' := by
    rwa [hpow_pos]
  have hy_neg : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (-(2 * m + 2 : ℤ))) y y' := by
    rwa [zpow_neg, hpow_pos, inv_one]
  have h1 := hR hN_ge (by rwa [hna]) hlam_rad hy_pos hnorm
  have h2 := hR (N := -(2 * m + 2 : ℤ)) (by rw [Int.natAbs_neg]; exact hN_ge)
    (by rw [Int.cast_neg, hcast_neg, Int.natAbs_neg, hna, ← hcast]; exact hlam_ρ)
    (by rw [Int.cast_neg, hcast_neg, Int.natAbs_neg, ← hcast]; exact hlam_rad)
    hy_neg hnorm
  rw [hna] at h1
  rw [Int.natAbs_neg, hna] at h2
  have hdiv_le : C * rhoOsc a q (2 * m + 2) / ((2 * m + 2 : ℕ) : ℝ) ≤
      C * rhoOsc a q (2 * m + 2) / (m : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg hC.le (rhoOsc_nonneg a q _)) hm_pos
      (by push_cast; linarith)
  exact ⟨h1.trans hdiv_le, h2.trans hdiv_le⟩

/-- **Section 4 Remark 1 counterpart of Lemma 4**: for all sufficiently large `m` and any
normalized antiperiodic eigenpair `(y, y')` at `μ ∈ {μ_{2m}, μ_{2m+1}}`, `seriesRemR` at
`±(2m+1)` satisfies `O(ρ(2m+1) m⁻¹)`. -/
theorem norm_seriesRemR_antiperiodic_le {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 a) (hq0 : ∫ t in (0 : ℝ)..a, q t = 0) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop, ∀ {lam : ℝ} {y y' : ℝ → ℂ},
      (lam = hillAntiperiodicEigOn a q (2 * m) ∨ lam = hillAntiperiodicEigOn a q (2 * m + 1)) →
      IsTwistedHillEigenpairOn a q (lam : ℂ) (-1) y y' →
      innerOn a y y = 1 →
      ‖seriesRemR a q y lam (2 * m + 1 : ℤ)‖ ≤ C * rhoOsc a q (2 * m + 1) / (m : ℝ) ∧
        ‖seriesRemR a q y lam (-(2 * m + 1 : ℤ))‖ ≤ C * rhoOsc a q (2 * m + 1) / (m : ℝ) := by
  obtain ⟨C₀, hC₀, hL1⟩ := hillAntiperiodicEigOn_sub_le_rhoOsc ha hq hq0
  obtain ⟨N₀, C, hC, _, hR⟩ := norm_seriesRemR_le ha hq hq0 hC₀
  have heven := (Metric.tendsto_nhds.mp (tendsto_hillAntiperiodicEigOn_even_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  have hodd := (Metric.tendsto_nhds.mp (tendsto_hillAntiperiodicEigOn_odd_sub_atTop ha hq hq0))
    ((Real.pi / a) ^ 2 / 4) (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hL1, heven, hodd, eventually_ge_atTop (N₀ + 1)]
    with m hm_L1 hm_even hm_odd hmN
  intro lam y y' hlam_or hy hnorm
  rw [Real.dist_eq, sub_zero] at hm_even hm_odd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hna : (2 * m + 1 : ℤ).natAbs = 2 * m + 1 := rfl
  have hN_ge : N₀ ≤ (2 * m + 1 : ℤ).natAbs := by rw [hna]; omega
  have hcast : (((2 * m + 1 : ℤ) : ℝ) * Real.pi / a) ^ 2 =
      (((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by push_cast; rfl
  have hcast_neg : (((-(2 * m + 1 : ℤ)) : ℝ) * Real.pi / a) ^ 2 =
      (((2 * m + 1 : ℕ) : ℝ) * Real.pi / a) ^ 2 := by push_cast; ring
  have hlam_ρ : |lam - (((2 * m + 1 : ℤ) : ℝ) * Real.pi / a) ^ 2| ≤
      C₀ * rhoOsc a q (2 * m + 1) := by
    rw [hcast]
    rcases hlam_or with rfl | rfl
    · exact hm_L1.1
    · exact hm_L1.2
  have hlam_rad : |lam - (((2 * m + 1 : ℤ) : ℝ) * Real.pi / a) ^ 2| ≤
      (Real.pi / a) ^ 2 * (((2 * m + 1 : ℤ).natAbs : ℝ) - 1) / 4 := by
    rw [hcast, hna]
    have hrad : (Real.pi / a) ^ 2 / 4 ≤
        (Real.pi / a) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) - 1) / 4 := by
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
      have h1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      calc (Real.pi / a) ^ 2 / 4 = (Real.pi / a) ^ 2 * 1 / 4 := by ring
        _ ≤ (Real.pi / a) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) - 1) / 4 := by gcongr
    rcases hlam_or with rfl | rfl
    · exact hm_even.le.trans hrad
    · exact hm_odd.le.trans hrad
  have hpow_pos : (-1 : ℂ) ^ (2 * m + 1 : ℤ) = -1 := by
    rw [show (2 * m + 1 : ℤ) = ((2 * m + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_add, pow_mul]
    norm_num
  have hy_pos : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (2 * m + 1 : ℤ)) y y' := by
    rwa [hpow_pos]
  have hy_neg : IsTwistedHillEigenpairOn a q (lam : ℂ) ((-1 : ℂ) ^ (-(2 * m + 1 : ℤ))) y y' := by
    rwa [zpow_neg, hpow_pos, inv_neg, inv_one]
  have h1 := hR hN_ge (by rwa [hna]) hlam_rad hy_pos hnorm
  have h2 := hR (N := -(2 * m + 1 : ℤ)) (by rw [Int.natAbs_neg]; exact hN_ge)
    (by rw [Int.cast_neg, hcast_neg, Int.natAbs_neg, hna, ← hcast]; exact hlam_ρ)
    (by rw [Int.cast_neg, hcast_neg, Int.natAbs_neg, ← hcast]; exact hlam_rad)
    hy_neg hnorm
  rw [hna] at h1
  rw [Int.natAbs_neg, hna] at h2
  have hdiv_le : C * rhoOsc a q (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) ≤
      C * rhoOsc a q (2 * m + 1) / (m : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg hC.le (rhoOsc_nonneg a q _)) hm_pos
      (by push_cast; linarith)
  exact ⟨h1.trans hdiv_le, h2.trans hdiv_le⟩

end Lemma4

end Papers.arxiv_1407_4994
