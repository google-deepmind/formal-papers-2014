module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halit Orhan,
   "(\alpha,\beta,\lambda,\delta,m,\Omega)_p-Neighborhood for some families of analytic
   and multivalent functions", arXiv:1404.0886 (v2), https://arxiv.org/abs/1404.0886.
   Original paper copyright (c) 2014 Halit Orhan, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Papers.arxiv_1404_0886.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coefficient-Series Criteria and Converse Bounds for Multivalent Sălăgean Neighborhoods

Formalizes Section 2 (lines 221–564) of Halit Orhan, *$(\alpha,\beta,\lambda,\delta,m,\Omega)_p$-
Neighborhood for some families of analytic and multivalent functions* (`arXiv:1404.0886v2`), at
natural generality (`0 ≤ lam`, arbitrary `α, β : ℝ`, omitting unused range restrictions).

## Main declarations

All declarations live in `namespace Papers.«arxiv-1404.0886»`:

- `mem_derivNeighborhood_of_tsum_le`, `mem_derivNeighborhood_zero_of_tsum_le`,
  `norm_exp_sub_exp_eq_abs_norm_sub`,
  `mem_derivNeighborhood_of_tsum_abs_norm_sub_le`.
- `hasSum_inv_mul_succ_shift`, `extremalDerivCoeff`, `extremalDerivFunc`,
  `isMultivalentNormalized_extremalDerivFunc`, `taylorCoeffZero_extremalDerivFunc`,
  `hasSum_salageanDerivWeight_extremalDerivFunc`,
  `tsum_salageanDerivWeight_extremalDerivFunc`,
  `extremalDerivFunc_mem_derivNeighborhood`, `extremalDerivFunc_pow_ne`.
- `mem_funcNeighborhood_of_tsum_le`, `mem_funcNeighborhood_of_tsum_abs_norm_sub_le`,
  `mem_funcNeighborhood_zero_of_tsum_le`,
  `erratum_line215_funcNeighborhood_threshold_counterexample`.
- `summable_and_tsum_salageanDerivWeight_le_of_mem_derivNeighborhood`,
  `exists_mem_derivNeighborhood_arg_mul_witness`,
  `summable_and_tsum_le_of_mem_derivNeighborhood_zero`,
  `summable_and_tsum_salageanFuncWeight_le_of_mem_funcNeighborhood`,
  `erratum_thm2_8_printed_bound_counterexample`,
  `summable_and_tsum_le_of_mem_analyticPhaseNeighborhood`.

## Source correspondence

In `main.tex` (`arXiv:1404.0886v2`, Section 2, lines 221–564):

- Theorem 2.1 (Eq. 2.1): `mem_derivNeighborhood_of_tsum_le`; Remark 2.2 (Eq. 2.2):
  `mem_derivNeighborhood_zero_of_tsum_le`.
- Example 2.1 (Eqs. 2.3–2.4): `hasSum_inv_mul_succ_shift`, `extremalDerivCoeff`,
  `extremalDerivFunc`, `isMultivalentNormalized_extremalDerivFunc`,
  `taylorCoeffZero_extremalDerivFunc`,
  `hasSum_salageanDerivWeight_extremalDerivFunc`,
  `tsum_salageanDerivWeight_extremalDerivFunc`,
  `extremalDerivFunc_mem_derivNeighborhood`, `extremalDerivFunc_pow_ne`.
- Corollary 2.3 (Eq. 2.5): `norm_exp_sub_exp_eq_abs_norm_sub`,
  `mem_derivNeighborhood_of_tsum_abs_norm_sub_le`.
- Theorem 2.4 & Corollary 2.5: `mem_funcNeighborhood_of_tsum_le`,
  `mem_funcNeighborhood_of_tsum_abs_norm_sub_le`.
- Theorem 2.6: `summable_and_tsum_salageanDerivWeight_le_of_mem_derivNeighborhood`,
  `exists_mem_derivNeighborhood_arg_mul_witness`.
- Remark 2.7: `mem_funcNeighborhood_zero_of_tsum_le`,
  `summable_and_tsum_le_of_mem_derivNeighborhood_zero`.
- Theorem 2.8: `summable_and_tsum_salageanFuncWeight_le_of_mem_funcNeighborhood`,
  `erratum_thm2_8_printed_bound_counterexample`.
- Remark 2.9 & Theorem 2.10: `summable_and_tsum_le_of_mem_analyticPhaseNeighborhood`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_1404_0886

/-! ### Private algebraic and series helpers -/

private def natAddEquivGe (n : ℕ) : ℕ ≃ {k : ℕ // n ≤ k} :=
  ⟨fun r ↦ ⟨r + n, Nat.le_add_left n r⟩, fun k ↦ (k : ℕ) - n,
    fun r ↦ Nat.add_sub_cancel r n, fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)⟩
private lemma taylorCoeffZero_pow_of_ne (p : ℕ) {j : ℕ} (hne : j ≠ p) :
    taylorCoeffZero (fun z : ℂ ↦ z ^ p) j = 0 :=
  (isMultivalentNormalized_pow p (j + 1)).taylorCoeffZero_eq_zero (by omega) hne
private lemma factorial_div_sub_one_eq {p : ℕ} (hp : 1 ≤ p) :
    (p.factorial : ℝ) / ((p - 1).factorial : ℝ) = (p : ℝ) := by
  have hp_eq : p = (p - 1) + 1 := by omega
  have hne : (((p - 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  conv_lhs => rw [hp_eq, Nat.factorial_succ]
  rw [← hp_eq, Nat.cast_mul, mul_div_cancel_right₀ _ hne]
private lemma salageanFuncWeight_zero_zero_zero (p k : ℕ) : salageanFuncWeight p 0 0 0 k = 1 := by
  have hfac : (((k + p).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [salageanFuncWeight_apply]; simp [hfac]
private lemma salageanDerivWeight_zero_zero_zero (p k : ℕ) :
    salageanDerivWeight p 0 0 0 k = ((k + p : ℕ) : ℝ) := by
  rw [salageanDerivWeight_eq_mul_salageanFuncWeight, salageanFuncWeight_zero_zero_zero]; simp
private lemma one_le_salageanDerivWeight {p m Ω : ℕ} {lam : ℝ} (hmp : m < p) (hlam : 0 ≤ lam)
    (k : ℕ) : 1 ≤ salageanDerivWeight p m Ω lam k := by
  rw [salageanDerivWeight_apply]
  have hpm_pos : (0 : ℝ) < ((p - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (((k + p - m).factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [one_le_div (by positivity), ← mul_one (((p - m : ℕ) : ℝ) ^ Ω * ((k + p - m).factorial : ℝ))]
  have hpow_succ : ((p - m : ℕ) : ℝ) ^ Ω ≤ ((k + p - m : ℕ) : ℝ) ^ (Ω + 1) := by
    rw [pow_succ, ← mul_one (((p - m : ℕ) : ℝ) ^ Ω)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) Ω)
      (by exact_mod_cast (show 1 ≤ k + p - m by omega)) zero_le_one (by positivity)
  have hlin_ge : (1 : ℝ) ≤ 1 + lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹ := by
    linarith [show 0 ≤ lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹ by positivity]
  exact mul_le_mul (mul_le_mul hpow_succ (by exact_mod_cast Nat.factorial_le (by omega))
    hfac_pos.le (by positivity)) hlin_ge zero_le_one (by positivity)
private lemma isMultivalentNormalized_of_summable_salageanDerivWeight {p n m : ℕ} (Ω : ℕ)
    {lam θ : ℝ} {g : ℂ → ℂ} {a : ℕ → ℂ} (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam)
    (hg : IsMultivalentNormalized p n g)
    (hsum : Summable (fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p m Ω lam (k : ℕ) *
      ‖a ((k : ℕ) + p) - exp ((θ : ℂ) * I) * taylorCoeffZero g ((k : ℕ) + p)‖)) :
    let F : ℂ → ℂ := fun z ↦ z ^ p + ∑' k : {k : ℕ // n ≤ k}, a ((k : ℕ) + p) * z ^ ((k : ℕ) + p)
    IsMultivalentNormalized p n F ∧ ∀ k ≥ n, taylorCoeffZero F (k + p) = a (k + p) := by
  refine isMultivalentNormalized_of_hasSum hn fun z hz ↦ ?_
  let term₁ : {k : ℕ // n ≤ k} → ℂ := fun k ↦
    (a ((k : ℕ) + p) - exp ((θ : ℂ) * I) * taylorCoeffZero g ((k : ℕ) + p)) * z ^ ((k : ℕ) + p)
  have hsum₁ : Summable (fun k : {k : ℕ // n ≤ k} ↦ ‖term₁ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simp only [term₁, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)).trans
        (le_mul_of_one_le_left (norm_nonneg _) (one_le_salageanDerivWeight (Ω := Ω) hmp hlam _)))
      hsum
  rw [add_sub_cancel_left]
  exact ((hsum₁.of_norm.add ((hg.hasSum hn hz).mul_left (exp ((θ : ℂ) * I))).summable).congr
    fun k ↦ by simp only [term₁]; ring).hasSum
private lemma exp_mul_I_eq_of_angle_eq {x y : ℝ} (h : (x : Real.Angle) = (y : Real.Angle)) :
    exp ((x : ℂ) * I) = exp ((y : ℂ) * I) := Complex.ext
  (by rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, ← Real.Angle.cos_coe, ← Real.Angle.cos_coe, h])
  (by rw [exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, ← Real.Angle.sin_coe, ← Real.Angle.sin_coe, h])
private lemma exp_mul_phaseShift_sub (q α β : ℝ) (w : ℂ) :
    exp ((α : ℂ) * I) * ((q : ℂ) * exp (-(α : ℂ) * I) + exp (((β - α : ℝ) : ℂ) * I) * w) -
      exp ((β : ℂ) * I) * w = (q : ℂ) := by
  have hexp1 : exp ((α : ℂ) * I) * exp (-(α : ℂ) * I) = 1 := by
    rw [← exp_add, show (α : ℂ) * I + -(α : ℂ) * I = 0 by ring, exp_zero]
  have hexp2 : exp ((α : ℂ) * I) * exp (((β - α : ℝ) : ℂ) * I) = exp ((β : ℂ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [mul_add, ← mul_assoc, mul_comm (exp ((α : ℂ) * I)) (q : ℂ), mul_assoc, hexp1, mul_one,
    ← mul_assoc, hexp2]; ring

private lemma norm_phaseDiff_lt_of_tsum_le {n : ℕ} (hn : 1 ≤ n) {w : ℕ → ℝ}
    (hw : ∀ k : ℕ, 0 < w k) {C₀ α β δ : ℝ} (hC₀ : 0 ≤ C₀) (a b : ℕ → ℂ) (Q₁ Q₂ : ℂ → ℂ)
    (hseries : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      HasSum (fun k : {k : ℕ // n ≤ k} ↦
          (w (k : ℕ) : ℂ) * (exp (α * I) * a (k : ℕ) - exp (β * I) * b (k : ℕ)) * z ^ (k : ℕ))
        (exp (α * I) * Q₁ z - exp (β * I) * Q₂ z - (C₀ : ℂ) * (exp (α * I) - exp (β * I))))
    (hδ : C₀ * Real.sqrt (2 * (1 - Real.cos (α - β))) < δ)
    (hsum : Summable (fun k : {k : ℕ // n ≤ k} ↦
      w (k : ℕ) * ‖exp (α * I) * a (k : ℕ) - exp (β * I) * b (k : ℕ)‖))
    (hle : (∑' k : {k : ℕ // n ≤ k},
        w (k : ℕ) * ‖exp (α * I) * a (k : ℕ) - exp (β * I) * b (k : ℕ)‖) ≤
      δ - C₀ * Real.sqrt (2 * (1 - Real.cos (α - β))))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖exp (α * I) * Q₁ z - exp (β * I) * Q₂ z‖ < δ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let d : {k : ℕ // n ≤ k} → ℂ := fun k ↦ exp (α * I) * a (k : ℕ) - exp (β * I) * b (k : ℕ)
  let term : {k : ℕ // n ≤ k} → ℂ := fun k ↦ (w (k : ℕ) : ℂ) * d k * z ^ (k : ℕ)
  have hD : exp (α * I) * Q₁ z - exp (β * I) * Q₂ z =
      (C₀ : ℂ) * (exp (α * I) - exp (β * I)) + ∑' k : {k : ℕ // n ≤ k}, term k := by
    rw [(hseries hz).tsum_eq]; ring
  have hC₀_norm : ‖(C₀ : ℂ) * (exp (α * I) - exp (β * I))‖ =
      C₀ * Real.sqrt (2 * (1 - Real.cos (α - β))) := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hC₀, norm_exp_mul_I_sub_exp_mul_I]
  have hterm_norm : ∀ k : {k : ℕ // n ≤ k}, ‖term k‖ = w (k : ℕ) * ‖d k‖ * ‖z‖ ^ (k : ℕ) :=
    fun k ↦ by simp only [term, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (hw (k : ℕ)).le]
  have hterm_le : ∀ k : {k : ℕ // n ≤ k}, ‖term k‖ ≤ w (k : ℕ) * ‖d k‖ := fun k ↦ by
    rw [hterm_norm]; exact mul_le_of_le_one_right (mul_nonneg (hw _).le (norm_nonneg _))
      (pow_le_one₀ (norm_nonneg z) hz_lt.le)
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum
  by_cases hz0 : z = 0
  · subst hz0; rw [hD, show (∑' k : {k : ℕ // n ≤ k}, term k) = 0 from by
      simp [term, (show ∀ k : {k : ℕ // n ≤ k}, (k : ℕ) ≠ 0 by intro k; omega)],
      add_zero, hC₀_norm]; exact hδ
  · by_cases hall : ∀ k : {k : ℕ // n ≤ k}, d k = 0
    · rw [hD, show (∑' k : {k : ℕ // n ≤ k}, term k) = 0 from by simp [term, hall],
        add_zero, hC₀_norm]; exact hδ
    · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
      have htsum_lt := hsum_norm.tsum_lt_tsum hterm_le (by
        rw [hterm_norm]
        exact mul_lt_of_lt_one_right (mul_pos (hw _) (norm_pos_iff.mpr hk₀))
          (pow_lt_one₀ (norm_nonneg z) hz_lt (by omega : (k₀ : ℕ) ≠ 0))) hsum
      calc ‖exp (α * I) * Q₁ z - exp (β * I) * Q₂ z‖
          ≤ ‖(C₀ : ℂ) * (exp (α * I) - exp (β * I))‖ + ‖∑' k : {k : ℕ // n ≤ k}, term k‖ :=
            by rw [hD]; exact norm_add_le _ _
        _ ≤ C₀ * Real.sqrt (2 * (1 - Real.cos (α - β))) + ∑' k : {k : ℕ // n ≤ k}, ‖term k‖ :=
            by rw [hC₀_norm]; gcongr; exact norm_tsum_le_tsum_norm hsum_norm
        _ < δ := by linarith

private lemma summable_and_tsum_le_of_forall_norm_phaseDiff_lt {n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ k : ℕ, 0 ≤ w k) {C₀ α β δ ϕ : ℝ} (a b : ℕ → ℂ) (Q₁ Q₂ : ℂ → ℂ)
    (hseries : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      HasSum (fun k : {k : ℕ // n ≤ k} ↦
          (w (k : ℕ) : ℂ) * (exp (α * I) * a (k : ℕ) - exp (β * I) * b (k : ℕ)) * z ^ (k : ℕ))
        (exp (α * I) * Q₁ z - exp (β * I) * Q₂ z - (C₀ : ℂ) * (exp (α * I) - exp (β * I))))
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖exp (α * I) * Q₁ z - exp (β * I) * Q₂ z‖ < δ)
    (harg : ∀ k : {k : ℕ // n ≤ k},
      (Complex.arg (exp (α * I) * a (k : ℕ) - exp (β * I) * b (k : ℕ)) : Real.Angle) =
        ((((k : ℕ) : ℝ) * ϕ : ℝ) : Real.Angle)) :
    Summable (fun k : {k : ℕ // n ≤ k} ↦
        w (k : ℕ) * ‖exp (α * I) * a (k : ℕ) - exp (β * I) * b (k : ℕ)‖) ∧
      (∑' k : {k : ℕ // n ≤ k},
        w (k : ℕ) * ‖exp (α * I) * a (k : ℕ) - exp (β * I) * b (k : ℕ)‖) ≤
        δ - C₀ * (Real.cos α - Real.cos β) := by
  let d : {k : ℕ // n ≤ k} → ℂ := fun k ↦ exp (α * I) * a (k : ℕ) - exp (β * I) * b (k : ℕ)
  let u : {k : ℕ // n ≤ k} → ℝ := fun k ↦ w (k : ℕ) * ‖d k‖
  have hu_nonneg : ∀ k : {k : ℕ // n ≤ k}, 0 ≤ u k := fun k ↦ mul_nonneg (hw _) (norm_nonneg _)
  have hfin_r : ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ s : Finset {k : ℕ // n ≤ k},
      ∑ k ∈ s, u k * r ^ (k : ℕ) ≤ δ - C₀ * (Real.cos α - Real.cos β) := fun r hr0 hr1 s ↦ by
    let z : ℂ := (r : ℂ) * exp (((-ϕ : ℝ) : ℂ) * I)
    have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      simp only [z, norm_mul, norm_real, Real.norm_of_nonneg hr0, norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hterm_eq : ∀ k : {k : ℕ // n ≤ k},
        ((w (k : ℕ) : ℂ) * d k * z ^ (k : ℕ)).re = u k * r ^ (k : ℕ) := fun k ↦ by
      have hd_eq : d k = (‖d k‖ : ℂ) * exp (((((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I) := by
        rw [← exp_mul_I_eq_of_angle_eq (harg k), norm_mul_exp_arg_mul_I]
      have hz_pow : z ^ (k : ℕ) =
          ((r ^ (k : ℕ) : ℝ) : ℂ) * exp (((-((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I) := by
        simp only [z, mul_pow, ofReal_pow, ← exp_nat_mul]; congr 1; push_cast; ring_nf
      have hexp_cancel : exp (((((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I) *
          exp (((-((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I) = 1 := by
        rw [← exp_add, show ((((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I +
          (((-((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I) = 0 by push_cast; ring, exp_zero]
      rw [hd_eq, hz_pow, show (w (k : ℕ) : ℂ) * ((‖d k‖ : ℂ) *
          exp (((((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I)) * (((r ^ (k : ℕ) : ℝ) : ℂ) *
          exp (((-((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I)) = ((u k * r ^ (k : ℕ) : ℝ) : ℂ) *
          (exp (((((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I) *
            exp (((-((k : ℕ) : ℝ) * ϕ : ℝ) : ℂ) * I)) by simp only [u]; push_cast; ring,
        hexp_cancel, mul_one, ofReal_re]
    have hpart := sum_le_hasSum s (fun k _ ↦ mul_nonneg (hu_nonneg k) (pow_nonneg hr0 _))
      ((hasSum_re (hseries hz_mem)).congr_fun fun k ↦ (hterm_eq k).symm)
    have hc₀_re : ((C₀ : ℂ) * (exp (α * I) - exp (β * I))).re = C₀ * (Real.cos α - Real.cos β) := by
      simp [sub_re, exp_ofReal_mul_I_re]
    have hDz_re := (re_le_norm _).trans_lt (hbound z hz_mem)
    rw [sub_re, hc₀_re] at hpart; linarith
  have hfin : ∀ s : Finset {k : ℕ // n ≤ k},
      ∑ k ∈ s, u k ≤ δ - C₀ * (Real.cos α - Real.cos β) := fun s ↦ by
    have hne : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact right_mem_Icc.mpr zero_le_one
    have htend : Tendsto (fun r : ℝ ↦ ∑ k ∈ s, u k * r ^ (k : ℕ))
        (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 (∑ k ∈ s, u k)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]; refine Tendsto.add ?_ ih
        simpa using tendsto_const_nhds.mul
          (((continuous_pow (k : ℕ)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun r hr ↦ hfin_r r hr.1.le hr.2 s)
  exact ⟨summable_of_sum_le hu_nonneg hfin, Real.tsum_le_of_sum_le hu_nonneg hfin⟩

/-! ### Sufficiency criteria for `derivNeighborhood` and telescoping boundary example -/

/-- Weighted Taylor-coefficient series criterion for `derivNeighborhood`: if `1 ≤ n`,
`m < p`, `0 ≤ lam`, `f, g ∈ IsMultivalentNormalized p n`,
`(p! / (p - m - 1)!) * √(2 * (1 - cos (α - β))) < δ`, and the `salageanDerivWeight`-weighted
phase-difference series is summable with sum at most
`δ - (p! / (p - m - 1)!) * √(2 * (1 - cos (α - β)))`, then
`f ∈ derivNeighborhood p n m Ω lam α β δ g`. -/
theorem mem_derivNeighborhood_of_tsum_le {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hf : IsMultivalentNormalized p n f)
    (hg : IsMultivalentNormalized p n g)
    (hδ : (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ)
    (hsum : Summable (fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p m Ω lam (k : ℕ) *
      ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
        exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖))
    (hle : (∑' k : {k : ℕ // n ≤ k}, salageanDerivWeight p m Ω lam (k : ℕ) *
        ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
          exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ≤
      δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
        Real.sqrt (2 * (1 - Real.cos (α - β)))) :
    f ∈ derivNeighborhood p n m Ω lam α β δ g := mem_derivNeighborhood_iff.mpr
  ⟨hf, fun _ hz ↦ norm_phaseDiff_lt_of_tsum_le hn (salageanDerivWeight_pos hmp hlam)
    (by positivity) (fun k ↦ taylorCoeffZero f (k + p)) (fun k ↦ taylorCoeffZero g (k + p))
    (iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)))
    (iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)))
    (fun hw ↦ by
      simpa [ofReal_div, ofReal_natCast] using
        hasSum_phaseDiff_iteratedDslope_deriv_salageanComboOp hn hmp Ω lam α β hf hg hw)
    hδ hsum hle hz⟩

/-- Specialization of `mem_derivNeighborhood_of_tsum_le` to `m = Ω = 0`, `lam = 0`, and
first phase `0` under `1 ≤ n`, `1 ≤ p`, and `p * √(2 * (1 - cos α)) < δ`. -/
theorem mem_derivNeighborhood_zero_of_tsum_le {p n : ℕ} {α δ : ℝ} {g f : ℂ → ℂ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hf : IsMultivalentNormalized p n f)
    (hg : IsMultivalentNormalized p n g) (hδ : (p : ℝ) * Real.sqrt (2 * (1 - Real.cos α)) < δ)
    (hsum : Summable (fun k : {k : ℕ // n ≤ k} ↦ (((k : ℕ) + p : ℕ) : ℝ) *
      ‖taylorCoeffZero f ((k : ℕ) + p) - exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖))
    (hle : (∑' k : {k : ℕ // n ≤ k}, (((k : ℕ) + p : ℕ) : ℝ) *
        ‖taylorCoeffZero f ((k : ℕ) + p) - exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ≤
      δ - (p : ℝ) * Real.sqrt (2 * (1 - Real.cos α))) :
    f ∈ derivNeighborhood p n 0 0 0 0 α δ g := by
  have hfac_p : (p.factorial : ℝ) / ((p - 0 - 1).factorial : ℝ) = (p : ℝ) := by
    simpa using factorial_div_sub_one_eq hp
  have hcos : Real.cos ((0 : ℝ) - α) = Real.cos α := by rw [zero_sub, Real.cos_neg]
  have hterm : (fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p 0 0 0 (k : ℕ) *
      ‖exp ((0 : ℝ) * I) * taylorCoeffZero f ((k : ℕ) + p) -
        exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖) =
      fun k : {k : ℕ // n ≤ k} ↦ (((k : ℕ) + p : ℕ) : ℝ) *
        ‖taylorCoeffZero f ((k : ℕ) + p) - exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖ := by
    ext k; rw [salageanDerivWeight_zero_zero_zero, ofReal_zero, zero_mul, exp_zero, one_mul]
  exact mem_derivNeighborhood_of_tsum_le hn (by omega) le_rfl hf hg
    (by rwa [hfac_p, hcos]) (by rwa [hterm]) (by rwa [hterm, hfac_p, hcos])

/-- Shifted telescoping series identity: for `1 ≤ n` and `1 ≤ p`,
`∑_{k ≥ n} 1 / ((k + p - 1) * (k + p))` converges to `1 / (n + p - 1)`. -/
theorem hasSum_inv_mul_succ_shift {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦
      (1 : ℝ) / ((((k : ℕ) + p - 1 : ℕ) : ℝ) * (((k : ℕ) + p : ℕ) : ℝ)))
      (1 / ((n + p - 1 : ℕ) : ℝ)) := by
  let q : ℕ := n + p - 1; have hq : 1 ≤ q := by omega
  refine (natAddEquivGe n).hasSum_iff.mp ?_
  have hcongr : ((fun k : {k : ℕ // n ≤ k} ↦
      (1 : ℝ) / ((((k : ℕ) + p - 1 : ℕ) : ℝ) * (((k : ℕ) + p : ℕ) : ℝ))) ∘ natAddEquivGe n) =
      fun r : ℕ ↦ (1 : ℝ) / (((r + q : ℕ) : ℝ) * ((r + q + 1 : ℕ) : ℝ)) := by
    ext r; simp only [Function.comp_apply, natAddEquivGe, Equiv.coe_fn_mk]
    rw [show r + n + p - 1 = r + q by omega, show r + n + p = r + q + 1 by omega]
  rw [hcongr, hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have htel : ∀ N : ℕ, (∑ r ∈ Finset.range N,
      (1 : ℝ) / (((r + q : ℕ) : ℝ) * ((r + q + 1 : ℕ) : ℝ))) =
      1 / (q : ℝ) - 1 / ((N + q : ℕ) : ℝ) := fun N ↦ by
    have hs := Finset.sum_range_sub' (fun r : ℕ ↦ (1 : ℝ) / ((r + q : ℕ) : ℝ)) N
    simp only [zero_add] at hs
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hs
    have hne1 : ((r + q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((r + q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show r + 1 + q = r + q + 1 by omega]; field_simp [hne1, hne2]; push_cast; ring
  simp_rw [htel]
  have hatTop : Tendsto (fun N : ℕ ↦ ((N + q : ℕ) : ℝ)) atTop atTop := by
    simp only [Nat.cast_add]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.sub
    ((tendsto_inv_atTop_zero.comp hatTop).congr fun _ ↦ (one_div _).symm)

/-- Explicit `j`-th Taylor coefficient ($j = k + p$) of the sharp telescoping boundary function
associated with `g` for `derivNeighborhood p n m Ω lam α β δ g`. -/
@[expose]
noncomputable def extremalDerivCoeff (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) (j : ℕ) : ℂ :=
  (((((p - m : ℕ) : ℝ) ^ Ω * (δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β)))) * ((j - m).factorial : ℝ) * ((n + p - 1 : ℕ) : ℝ)) /
    ((1 + lam * ((j - p : ℕ) : ℝ) * ((p - m : ℕ) : ℝ)⁻¹) * (((j - m : ℕ) : ℝ) ^ (Ω + 1)) *
      ((j - 1).factorial : ℝ) * ((j : ℝ) ^ 2) * ((j - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
    exp (-(α : ℂ) * I) + exp (((β - α : ℝ) : ℂ) * I) * taylorCoeffZero g j
theorem extremalDerivCoeff_def (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) :
    extremalDerivCoeff p n m Ω lam α β δ g = fun j ↦
      (((((p - m : ℕ) : ℝ) ^ Ω * (δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
          Real.sqrt (2 * (1 - Real.cos (α - β)))) * ((j - m).factorial : ℝ) *
          ((n + p - 1 : ℕ) : ℝ)) /
        ((1 + lam * ((j - p : ℕ) : ℝ) * ((p - m : ℕ) : ℝ)⁻¹) * (((j - m : ℕ) : ℝ) ^ (Ω + 1)) *
          ((j - 1).factorial : ℝ) * ((j : ℝ) ^ 2) * ((j - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        exp (-(α : ℂ) * I) + exp (((β - α : ℝ) : ℂ) * I) * taylorCoeffZero g j := rfl
@[scoped simp, scoped grind =]
theorem extremalDerivCoeff_apply (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) (j : ℕ) :
    extremalDerivCoeff p n m Ω lam α β δ g j =
      (((((p - m : ℕ) : ℝ) ^ Ω * (δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
          Real.sqrt (2 * (1 - Real.cos (α - β)))) * ((j - m).factorial : ℝ) *
          ((n + p - 1 : ℕ) : ℝ)) /
        ((1 + lam * ((j - p : ℕ) : ℝ) * ((p - m : ℕ) : ℝ)⁻¹) * (((j - m : ℕ) : ℝ) ^ (Ω + 1)) *
          ((j - 1).factorial : ℝ) * ((j : ℝ) ^ 2) * ((j - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        exp (-(α : ℂ) * I) + exp (((β - α : ℝ) : ℂ) * I) * taylorCoeffZero g j := rfl

/-- Sharp telescoping power-series function
`z ^ p + ∑' k : {k : ℕ // n ≤ k}, extremalDerivCoeff p n m Ω lam α β δ g (k + p) * z ^ (k + p)`
attaining equality in the weighted coefficient-sum criterion for `derivNeighborhood`. -/
@[expose]
noncomputable def extremalDerivFunc (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ p + ∑' k : {k : ℕ // n ≤ k},
    extremalDerivCoeff p n m Ω lam α β δ g ((k : ℕ) + p) * z ^ ((k : ℕ) + p)
theorem extremalDerivFunc_def (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) :
    extremalDerivFunc p n m Ω lam α β δ g = fun z ↦ z ^ p + ∑' k : {k : ℕ // n ≤ k},
      extremalDerivCoeff p n m Ω lam α β δ g ((k : ℕ) + p) * z ^ ((k : ℕ) + p) := rfl
@[scoped simp, scoped grind =]
theorem extremalDerivFunc_apply (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    extremalDerivFunc p n m Ω lam α β δ g z = z ^ p + ∑' k : {k : ℕ // n ≤ k},
      extremalDerivCoeff p n m Ω lam α β δ g ((k : ℕ) + p) * z ^ ((k : ℕ) + p) := rfl

private lemma salageanDerivWeight_mul_extremalDerivCoeff_sub {p n m : ℕ} (Ω : ℕ) {lam α β δ : ℝ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (g : ℂ → ℂ) {k : ℕ} (hk : n ≤ k) :
    exp (α * I) * extremalDerivCoeff p n m Ω lam α β δ g (k + p) -
        exp (β * I) * taylorCoeffZero g (k + p) =
      ((((n + p - 1 : ℕ) : ℝ) *
        (δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
          Real.sqrt (2 * (1 - Real.cos (α - β)))) /
        (salageanDerivWeight p m Ω lam k *
          ((((k + p - 1 : ℕ) : ℝ) * ((k + p : ℕ) : ℝ)))) : ℝ) : ℂ) := by
  rw [extremalDerivCoeff_apply, exp_mul_phaseShift_sub]; congr 1
  rw [Nat.add_sub_cancel, salageanDerivWeight_apply]
  have hfac_kp : ((k + p).factorial : ℝ) =
      ((k + p : ℕ) : ℝ) * (((k + p - 1).factorial : ℕ) : ℝ) := by
    conv_lhs => rw [show k + p = (k + p - 1) + 1 by omega, Nat.factorial_succ]
    rw [show (k + p - 1) + 1 = k + p by omega, Nat.cast_mul]
  have hlin_pos : 0 < 1 + lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹ := by
    linarith [show 0 ≤ lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹ by positivity]
  have hpm_ne : ((p - m : ℕ) : ℝ) ^ Ω ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hkpm_ne : ((k + p - m : ℕ) : ℝ) ^ (Ω + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  rw [hfac_kp]
  field_simp [hpm_ne, hkpm_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + p - m)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + p - 1)),
    Nat.cast_ne_zero.mpr (by omega : k + p ≠ 0), Nat.cast_ne_zero.mpr (by omega : k + p - 1 ≠ 0),
    hlin_pos.ne']

private lemma extremalDerivFunc_spec {p n m Ω : ℕ} {lam α β δ : ℝ} {g : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hg : IsMultivalentNormalized p n g) :
    IsMultivalentNormalized p n (extremalDerivFunc p n m Ω lam α β δ g) ∧
      ∀ k ≥ n, taylorCoeffZero (extremalDerivFunc p n m Ω lam α β δ g) (k + p) =
        extremalDerivCoeff p n m Ω lam α β δ g (k + p) := by
  let C : ℝ := |((n + p - 1 : ℕ) : ℝ) * (δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
    Real.sqrt (2 * (1 - Real.cos (α - β))))|
  have hsum : Summable (fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p m Ω lam (k : ℕ) *
      ‖extremalDerivCoeff p n m Ω lam α β δ g ((k : ℕ) + p) -
        exp (((β - α : ℝ) : ℂ) * I) * taylorCoeffZero g ((k : ℕ) + p)‖) := by
    refine ((hasSum_inv_mul_succ_shift (p := p) hn (by omega)).summable.mul_left C).congr fun k ↦ ?_
    have hexp2 : exp ((α : ℂ) * I) * exp (((β - α : ℝ) : ℂ) * I) = exp ((β : ℂ) * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have hmul_exp : ‖extremalDerivCoeff p n m Ω lam α β δ g ((k : ℕ) + p) -
        exp (((β - α : ℝ) : ℂ) * I) * taylorCoeffZero g ((k : ℕ) + p)‖ =
        ‖exp (α * I) * extremalDerivCoeff p n m Ω lam α β δ g ((k : ℕ) + p) -
          exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖ := by
      rw [show exp (α * I) * extremalDerivCoeff p n m Ω lam α β δ g ((k : ℕ) + p) -
          exp (β * I) * taylorCoeffZero g ((k : ℕ) + p) = exp ((α : ℂ) * I) *
          (extremalDerivCoeff p n m Ω lam α β δ g ((k : ℕ) + p) -
            exp (((β - α : ℝ) : ℂ) * I) * taylorCoeffZero g ((k : ℕ) + p)) by rw [← hexp2]; ring,
        norm_mul, norm_exp_ofReal_mul_I, one_mul]
    have hw_pos := salageanDerivWeight_pos (Ω := Ω) hmp hlam (k : ℕ)
    have hden_pos : (0 : ℝ) < (((k : ℕ) + p - 1 : ℕ) : ℝ) * (((k : ℕ) + p : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    rw [hmul_exp, salageanDerivWeight_mul_extremalDerivCoeff_sub Ω hn hmp hlam g k.2, norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hw_pos hden_pos)]
    dsimp only [C]; field_simp [hw_pos.ne', hden_pos.ne']
  simpa [extremalDerivFunc_def] using
    isMultivalentNormalized_of_summable_salageanDerivWeight Ω hn hmp hlam hg hsum

/-- When `1 ≤ n`, `m < p`, `0 ≤ lam`, and `g ∈ IsMultivalentNormalized p n`,
`extremalDerivFunc p n m Ω lam α β δ g` belongs to `IsMultivalentNormalized p n`. -/
theorem isMultivalentNormalized_extremalDerivFunc {p n m Ω : ℕ} {lam α β δ : ℝ} {g : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hg : IsMultivalentNormalized p n g) :
    IsMultivalentNormalized p n (extremalDerivFunc p n m Ω lam α β δ g) :=
  (extremalDerivFunc_spec hn hmp hlam hg).1

/-- For `1 ≤ n`, `m < p`, `0 ≤ lam`, `g ∈ IsMultivalentNormalized p n`, and `n ≤ k`, the
`(k + p)`-th Taylor coefficient of `extremalDerivFunc` equals `extremalDerivCoeff`.
-/
theorem taylorCoeffZero_extremalDerivFunc {p n m Ω : ℕ} {lam α β δ : ℝ} {g : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hg : IsMultivalentNormalized p n g)
    {k : ℕ} (hk : n ≤ k) :
    taylorCoeffZero (extremalDerivFunc p n m Ω lam α β δ g) (k + p) =
      extremalDerivCoeff p n m Ω lam α β δ g (k + p) :=
  (extremalDerivFunc_spec hn hmp hlam hg).2 k hk

/-- Sharp telescoping weighted coefficient-series identity for `extremalDerivFunc` under
`1 ≤ n`, `m < p`, `0 ≤ lam`, `g ∈ IsMultivalentNormalized p n`, and
`(p! / (p - m - 1)!) * √(2 * (1 - cos (α - β))) < δ`. -/
theorem hasSum_salageanDerivWeight_extremalDerivFunc {p n m Ω : ℕ} {lam α β δ : ℝ} {g : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hg : IsMultivalentNormalized p n g)
    (hδ : (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p m Ω lam (k : ℕ) *
      ‖exp (α * I) * taylorCoeffZero (extremalDerivFunc p n m Ω lam α β δ g) ((k : ℕ) + p) -
        exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖)
      (δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
        Real.sqrt (2 * (1 - Real.cos (α - β)))) := by
  let gap : ℝ := δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
    Real.sqrt (2 * (1 - Real.cos (α - β)))
  have hgap_pos : 0 < gap := sub_pos.mpr hδ
  have hnp_pos : (0 : ℝ) < ((n + p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hscaled := (hasSum_inv_mul_succ_shift hn (by omega : 1 ≤ p)).mul_left
    (((n + p - 1 : ℕ) : ℝ) * gap)
  rw [show ((n + p - 1 : ℕ) : ℝ) * gap * (1 / ((n + p - 1 : ℕ) : ℝ)) = gap by
    field_simp [hnp_pos.ne']] at hscaled
  refine hscaled.congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_extremalDerivFunc hn hmp hlam hg k.2,
    salageanDerivWeight_mul_extremalDerivCoeff_sub Ω hn hmp hlam g k.2, norm_real, Real.norm_eq_abs]
  have hw_pos := salageanDerivWeight_pos (Ω := Ω) hmp hlam (k : ℕ)
  have hden_pos : (0 : ℝ) < (((k : ℕ) + p - 1 : ℕ) : ℝ) * (((k : ℕ) + p : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [abs_of_pos (by positivity)]; dsimp only [gap]; field_simp [hw_pos.ne', hden_pos.ne']

/-- Exact `tsum` evaluation for the `salageanDerivWeight` series of
`extremalDerivFunc`. -/
theorem tsum_salageanDerivWeight_extremalDerivFunc {p n m Ω : ℕ} {lam α β δ : ℝ} {g : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hg : IsMultivalentNormalized p n g)
    (hδ : (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ) :
    (∑' k : {k : ℕ // n ≤ k}, salageanDerivWeight p m Ω lam (k : ℕ) *
      ‖exp (α * I) * taylorCoeffZero (extremalDerivFunc p n m Ω lam α β δ g) ((k : ℕ) + p) -
        exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖) =
      δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
        Real.sqrt (2 * (1 - Real.cos (α - β))) :=
  (hasSum_salageanDerivWeight_extremalDerivFunc (Ω := Ω) hn hmp hlam hg hδ).tsum_eq

/-- Under `1 ≤ n`, `m < p`, `0 ≤ lam`, `g ∈ IsMultivalentNormalized p n`, and
`(p! / (p - m - 1)!) * √(2 * (1 - cos (α - β))) < δ`, `extremalDerivFunc` belongs to
`derivNeighborhood p n m Ω lam α β δ g`. -/
theorem extremalDerivFunc_mem_derivNeighborhood {p n m Ω : ℕ} {lam α β δ : ℝ} {g : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hg : IsMultivalentNormalized p n g)
    (hδ : (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ) :
    extremalDerivFunc p n m Ω lam α β δ g ∈ derivNeighborhood p n m Ω lam α β δ g := by
  have hsum := hasSum_salageanDerivWeight_extremalDerivFunc (Ω := Ω) hn hmp hlam hg hδ
  exact mem_derivNeighborhood_of_tsum_le hn hmp hlam
    (isMultivalentNormalized_extremalDerivFunc hn hmp hlam hg) hg hδ hsum.summable hsum.tsum_eq.le

/-- All-parameter non-degenerate witness for `derivNeighborhood` around `z ↦ z ^ p`. -/
theorem extremalDerivFunc_pow_ne {p n m Ω : ℕ} {lam α β δ : ℝ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam)
    (hδ : (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ) :
    extremalDerivFunc p n m Ω lam α β δ (fun z : ℂ ↦ z ^ p) ∈
        derivNeighborhood p n m Ω lam α β δ (fun z : ℂ ↦ z ^ p) ∧
      extremalDerivFunc p n m Ω lam α β δ (fun z : ℂ ↦ z ^ p) ≠ (fun z : ℂ ↦ z ^ p) := by
  have hg := isMultivalentNormalized_pow p n
  refine ⟨extremalDerivFunc_mem_derivNeighborhood hn hmp hlam hg hδ, fun heq ↦ ?_⟩
  have hdiff := salageanDerivWeight_mul_extremalDerivCoeff_sub Ω (α := α) (β := β) (δ := δ)
    hn hmp hlam (fun z : ℂ ↦ z ^ p) (le_refl n)
  rw [← taylorCoeffZero_extremalDerivFunc hn hmp hlam hg (le_refl n), heq,
    taylorCoeffZero_pow_of_ne p (by omega)] at hdiff
  simp only [mul_zero, sub_self] at hdiff
  have hw_pos := salageanDerivWeight_pos (Ω := Ω) hmp hlam n
  have hnp_pos : (0 : ℝ) < ((n + p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkp_pos : (0 : ℝ) < ((n + p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap_pos := sub_pos.mpr hδ
  exact (show 0 < ((n + p - 1 : ℕ) : ℝ) * (δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β)))) /
      (salageanDerivWeight p m Ω lam n * (((n + p - 1 : ℕ) : ℝ) * ((n + p : ℕ) : ℝ))) by
    positivity).ne' (ofReal_eq_zero.mp hdiff.symm)

/-! ### Phase-aligned norm identity and modulus-difference criteria -/

/-- Phase-alignment norm identity: if `(Complex.arg a : Real.Angle) - (Complex.arg b : Real.Angle) =
((β - α : ℝ) : Real.Angle)`, then `‖exp (α * I) * a - exp (β * I) * b‖ = |‖a‖ - ‖b‖|` for all
`a, b : ℂ` (including `0`). -/
theorem norm_exp_sub_exp_eq_abs_norm_sub {a b : ℂ} {α β : ℝ}
    (harg : (Complex.arg a : Real.Angle) - (Complex.arg b : Real.Angle) =
      ((β - α : ℝ) : Real.Angle)) :
    ‖exp (α * I) * a - exp (β * I) * b‖ = |‖a‖ - ‖b‖| := by
  have hangle : ((α + Complex.arg a : ℝ) : Real.Angle) =
      ((β + Complex.arg b : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_add, ← sub_eq_zero]; rw [Real.Angle.coe_sub] at harg
    rw [show ((α : Real.Angle) + (Complex.arg a : Real.Angle)) -
        ((β : Real.Angle) + (Complex.arg b : Real.Angle)) =
        ((Complex.arg a : Real.Angle) - (Complex.arg b : Real.Angle)) -
          ((β : Real.Angle) - (α : Real.Angle)) by abel, harg, sub_self]
  have ha : exp ((α : ℂ) * I) * a = (‖a‖ : ℂ) * exp (((α + Complex.arg a : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I a]
    rw [ofReal_add, add_mul, exp_add]; ring
  have hb : exp ((β : ℂ) * I) * b = (‖b‖ : ℂ) * exp (((α + Complex.arg a : ℝ) : ℂ) * I) := by
    rw [exp_mul_I_eq_of_angle_eq hangle]; conv_lhs => rw [← norm_mul_exp_arg_mul_I b]
    rw [ofReal_add, add_mul, exp_add]; ring
  rw [show exp ((α : ℂ) * I) * a - exp ((β : ℂ) * I) * b =
      ((‖a‖ - ‖b‖ : ℝ) : ℂ) * exp (((α + Complex.arg a : ℝ) : ℂ) * I) by
    rw [ha, hb, ofReal_sub]; ring,
    norm_mul, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one]

/-- Modulus-difference series criterion for `derivNeighborhood` under phase alignment
`arg a_{k+p} - arg b_{k+p} ≡ β - α (mod 2π)`. -/
theorem mem_derivNeighborhood_of_tsum_abs_norm_sub_le {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hf : IsMultivalentNormalized p n f)
    (hg : IsMultivalentNormalized p n g)
    (hδ : (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ)
    (harg : ∀ k : {k : ℕ // n ≤ k},
      (Complex.arg (taylorCoeffZero f ((k : ℕ) + p)) : Real.Angle) -
        (Complex.arg (taylorCoeffZero g ((k : ℕ) + p)) : Real.Angle) =
        ((β - α : ℝ) : Real.Angle))
    (hsum : Summable (fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p m Ω lam (k : ℕ) *
      |‖taylorCoeffZero f ((k : ℕ) + p)‖ - ‖taylorCoeffZero g ((k : ℕ) + p)‖|))
    (hle : (∑' k : {k : ℕ // n ≤ k}, salageanDerivWeight p m Ω lam (k : ℕ) *
        |‖taylorCoeffZero f ((k : ℕ) + p)‖ - ‖taylorCoeffZero g ((k : ℕ) + p)‖|) ≤
      δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
        Real.sqrt (2 * (1 - Real.cos (α - β)))) :
    f ∈ derivNeighborhood p n m Ω lam α β δ g := by
  have heq : (fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p m Ω lam (k : ℕ) *
      ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
        exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖) =
      fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p m Ω lam (k : ℕ) *
        |‖taylorCoeffZero f ((k : ℕ) + p)‖ - ‖taylorCoeffZero g ((k : ℕ) + p)‖| := by
    ext k; rw [norm_exp_sub_exp_eq_abs_norm_sub (harg k)]
  exact mem_derivNeighborhood_of_tsum_le hn hmp hlam hf hg hδ (by rwa [heq]) (by rwa [heq])

/-! ### Sufficiency criteria for `funcNeighborhood` and threshold counterexample -/

/-- Weighted Taylor-coefficient series criterion for `funcNeighborhood`: if `1 ≤ n`,
`m < p`, `0 ≤ lam`, `f, g ∈ IsMultivalentNormalized p n`,
`(p! / (p - m)!) * √(2 * (1 - cos (α - β))) < δ`, and the `salageanFuncWeight`-weighted
phase-difference series is summable with sum at most
`δ - (p! / (p - m)!) * √(2 * (1 - cos (α - β)))`, then
`f ∈ funcNeighborhood p n m Ω lam α β δ g`. -/
theorem mem_funcNeighborhood_of_tsum_le {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hf : IsMultivalentNormalized p n f)
    (hg : IsMultivalentNormalized p n g)
    (hδ : (p.factorial : ℝ) / ((p - m).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ)
    (hsum : Summable (fun k : {k : ℕ // n ≤ k} ↦ salageanFuncWeight p m Ω lam (k : ℕ) *
      ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
        exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖))
    (hle : (∑' k : {k : ℕ // n ≤ k}, salageanFuncWeight p m Ω lam (k : ℕ) *
        ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
          exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ≤
      δ - (p.factorial : ℝ) / ((p - m).factorial : ℝ) *
        Real.sqrt (2 * (1 - Real.cos (α - β)))) :
    f ∈ funcNeighborhood p n m Ω lam α β δ g := mem_funcNeighborhood_iff.mpr
  ⟨hf, fun _ hz ↦ norm_phaseDiff_lt_of_tsum_le hn (salageanFuncWeight_pos hmp hlam)
    (by positivity) (fun k ↦ taylorCoeffZero f (k + p)) (fun k ↦ taylorCoeffZero g (k + p))
    (iteratedDslope (p - m) (salageanComboOp p m Ω lam f))
    (iteratedDslope (p - m) (salageanComboOp p m Ω lam g))
    (fun hw ↦ by
      simpa [ofReal_div, ofReal_natCast] using
        hasSum_phaseDiff_iteratedDslope_salageanComboOp hn hmp Ω lam α β hf hg hw)
    hδ hsum hle hz⟩

/-- Modulus-difference series criterion for `funcNeighborhood` under phase alignment
`arg a_{k+p} - arg b_{k+p} ≡ β - α (mod 2π)`. -/
theorem mem_funcNeighborhood_of_tsum_abs_norm_sub_le {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ}
    (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam) (hf : IsMultivalentNormalized p n f)
    (hg : IsMultivalentNormalized p n g)
    (hδ : (p.factorial : ℝ) / ((p - m).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ)
    (harg : ∀ k : {k : ℕ // n ≤ k},
      (Complex.arg (taylorCoeffZero f ((k : ℕ) + p)) : Real.Angle) -
        (Complex.arg (taylorCoeffZero g ((k : ℕ) + p)) : Real.Angle) =
        ((β - α : ℝ) : Real.Angle))
    (hsum : Summable (fun k : {k : ℕ // n ≤ k} ↦ salageanFuncWeight p m Ω lam (k : ℕ) *
      |‖taylorCoeffZero f ((k : ℕ) + p)‖ - ‖taylorCoeffZero g ((k : ℕ) + p)‖|))
    (hle : (∑' k : {k : ℕ // n ≤ k}, salageanFuncWeight p m Ω lam (k : ℕ) *
        |‖taylorCoeffZero f ((k : ℕ) + p)‖ - ‖taylorCoeffZero g ((k : ℕ) + p)‖|) ≤
      δ - (p.factorial : ℝ) / ((p - m).factorial : ℝ) *
        Real.sqrt (2 * (1 - Real.cos (α - β)))) :
    f ∈ funcNeighborhood p n m Ω lam α β δ g := by
  have heq : (fun k : {k : ℕ // n ≤ k} ↦ salageanFuncWeight p m Ω lam (k : ℕ) *
      ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
        exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖) =
      fun k : {k : ℕ // n ≤ k} ↦ salageanFuncWeight p m Ω lam (k : ℕ) *
        |‖taylorCoeffZero f ((k : ℕ) + p)‖ - ‖taylorCoeffZero g ((k : ℕ) + p)‖| := by
    ext k; rw [norm_exp_sub_exp_eq_abs_norm_sub (harg k)]
  exact mem_funcNeighborhood_of_tsum_le hn hmp hlam hf hg hδ (by rwa [heq]) (by rwa [heq])

/-- Counterexample showing that `funcNeighborhood` does not require the stricter
`(p - m - 1)!` threshold of `derivNeighborhood`: for `p = 2, m = 0, n = 1, Ω = 0, lam = 0,
α = π / 2, β = 0, δ = (3 / 2) * √2` and `f = g = fun z ↦ z ^ 2`, membership in
`funcNeighborhood` and all hypotheses of `mem_funcNeighborhood_of_tsum_le` hold,
while `(2! / (2 - 0 - 1)!) * √(2 * (1 - cos (π / 2 - 0))) < (3 / 2) * √2` fails. -/
theorem erratum_line215_funcNeighborhood_threshold_counterexample :
    IsMultivalentNormalized 2 1 (fun z : ℂ ↦ z ^ 2) ∧
      IsMultivalentOn 2 (Metric.ball 0 1) (fun z : ℂ ↦ z ^ 2) ∧
      (-Real.pi ≤ Real.pi / 2 - 0 ∧ Real.pi / 2 - 0 ≤ Real.pi) ∧
      ((2 : ℕ).factorial : ℝ) / (((2 - 0 : ℕ).factorial : ℝ)) *
          Real.sqrt (2 * (1 - Real.cos (Real.pi / 2 - 0))) < 3 / 2 * Real.sqrt 2 ∧
      Summable (fun k : {k : ℕ // 1 ≤ k} ↦ salageanFuncWeight 2 0 0 0 (k : ℕ) *
        ‖exp ((Real.pi / 2 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2) -
          exp ((0 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2)‖) ∧
      (∑' k : {k : ℕ // 1 ≤ k}, salageanFuncWeight 2 0 0 0 (k : ℕ) *
          ‖exp ((Real.pi / 2 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2) -
            exp ((0 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2)‖) ≤
        3 / 2 * Real.sqrt 2 - ((2 : ℕ).factorial : ℝ) / (((2 - 0 : ℕ).factorial : ℝ)) *
          Real.sqrt (2 * (1 - Real.cos (Real.pi / 2 - 0))) ∧
      (fun z : ℂ ↦ z ^ 2) ∈
        funcNeighborhood 2 1 0 0 0 (Real.pi / 2) 0 (3 / 2 * Real.sqrt 2) (fun z : ℂ ↦ z ^ 2) ∧
      ¬ (((2 : ℕ).factorial : ℝ) / (((2 - 0 - 1 : ℕ).factorial : ℝ)) *
          Real.sqrt (2 * (1 - Real.cos (Real.pi / 2 - 0))) < 3 / 2 * Real.sqrt 2) := by
  have hnorm := isMultivalentNormalized_pow 2 1; have hpi := Real.pi_pos
  have hcos : Real.cos (Real.pi / 2 - 0) = 0 := by rw [sub_zero, Real.cos_pi_div_two]
  have htrue_thr : ((2 : ℕ).factorial : ℝ) / (((2 - 0 : ℕ).factorial : ℝ)) *
      Real.sqrt (2 * (1 - Real.cos (Real.pi / 2 - 0))) < 3 / 2 * Real.sqrt 2 := by
    rw [hcos]; norm_num
  have hu0 : ∀ k : {k : ℕ // 1 ≤ k}, salageanFuncWeight 2 0 0 0 (k : ℕ) *
      ‖exp ((Real.pi / 2 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2) -
        exp ((0 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2)‖ = 0 := fun k ↦ by
    simp [taylorCoeffZero_pow_of_ne 2 (by omega : (k : ℕ) + 2 ≠ 2)]
  have hsum : Summable (fun k : {k : ℕ // 1 ≤ k} ↦ salageanFuncWeight 2 0 0 0 (k : ℕ) *
      ‖exp ((Real.pi / 2 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2) -
        exp ((0 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2)‖) :=
    (summable_zero : Summable fun _ : {k : ℕ // 1 ≤ k} ↦ (0 : ℝ)).congr fun k ↦ (hu0 k).symm
  have hle : (∑' k : {k : ℕ // 1 ≤ k}, salageanFuncWeight 2 0 0 0 (k : ℕ) *
      ‖exp ((Real.pi / 2 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2) -
        exp ((0 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2)‖) ≤
      3 / 2 * Real.sqrt 2 - ((2 : ℕ).factorial : ℝ) / (((2 - 0 : ℕ).factorial : ℝ)) *
        Real.sqrt (2 * (1 - Real.cos (Real.pi / 2 - 0))) := by
    simp only [hu0, tsum_zero]; linarith
  exact ⟨hnorm, isMultivalentOn_pow (by decide), ⟨by linarith, by linarith⟩, htrue_thr, hsum, hle,
    mem_funcNeighborhood_of_tsum_le (le_refl 1) (by decide) le_rfl hnorm hnorm htrue_thr hsum hle,
    by rw [hcos]; norm_num⟩

/-! ### Converse coefficient-sum bounds under geometric phase progression -/

/-- Converse weighted Taylor-coefficient bound for `derivNeighborhood`: if `1 ≤ n`, `m < p`,
`0 ≤ lam`, `g ∈ IsMultivalentNormalized p n`,
`f ∈ derivNeighborhood p n m Ω lam α β δ g`, and
`arg (exp (α * I) * a_{k+p} - exp (β * I) * b_{k+p}) ≡ k * ϕ (mod 2π)` for all `k ≥ n`, then the
`salageanDerivWeight` series is summable with sum at most
`δ - (p! / (p - m - 1)!) * (cos α - cos β)`. -/
theorem summable_and_tsum_salageanDerivWeight_le_of_mem_derivNeighborhood {p n m Ω : ℕ}
    {lam α β δ ϕ : ℝ} {g f : ℂ → ℂ} (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam)
    (hg : IsMultivalentNormalized p n g) (hf_mem : f ∈ derivNeighborhood p n m Ω lam α β δ g)
    (harg : ∀ k : {k : ℕ // n ≤ k},
      (Complex.arg (exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
        exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)) : Real.Angle) =
        ((((k : ℕ) : ℝ) * ϕ : ℝ) : Real.Angle)) :
    Summable (fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p m Ω lam (k : ℕ) *
        ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
          exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ∧
      (∑' k : {k : ℕ // n ≤ k}, salageanDerivWeight p m Ω lam (k : ℕ) *
        ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
          exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ≤
        δ - (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) * (Real.cos α - Real.cos β) := by
  obtain ⟨hf, hbound⟩ := mem_derivNeighborhood_iff.mp hf_mem
  exact summable_and_tsum_le_of_forall_norm_phaseDiff_lt (w := salageanDerivWeight p m Ω lam)
    (fun k ↦ (salageanDerivWeight_pos (Ω := Ω) hmp hlam k).le)
    (fun k ↦ taylorCoeffZero f (k + p)) (fun k ↦ taylorCoeffZero g (k + p))
    (iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)))
    (iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)))
    (fun hz ↦ by
      simpa [ofReal_div, ofReal_natCast] using
        hasSum_phaseDiff_iteratedDslope_deriv_salageanComboOp hn hmp Ω lam α β hf hg hz)
    hbound harg

/-- Non-degenerate intended-domain witness for
`summable_and_tsum_salageanDerivWeight_le_of_mem_derivNeighborhood` with
`0 ≤ α < β ≤ π`, `ϕ = π / 3 ≠ 0`, and `f ≠ g`. -/
theorem exists_mem_derivNeighborhood_arg_mul_witness :
    ∃ f : ℂ → ℂ,
      let g : ℂ → ℂ := fun z ↦ z ^ 2
      IsMultivalentNormalized 2 1 g ∧ IsMultivalentOn 2 (Metric.ball 0 1) g ∧
        (0 ≤ Real.pi / 6 ∧ Real.pi / 6 < Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi) ∧
        Real.pi / 3 ≠ 0 ∧ f ≠ g ∧
        f ∈ derivNeighborhood 2 1 1 1 (1 / 2) (Real.pi / 6) (Real.pi / 2) 3 g ∧
        ∀ k : {k : ℕ // 1 ≤ k},
          (Complex.arg (exp ((Real.pi / 6 : ℝ) * I) * taylorCoeffZero f ((k : ℕ) + 2) -
            exp ((Real.pi / 2 : ℝ) * I) * taylorCoeffZero g ((k : ℕ) + 2)) : Real.Angle) =
            ((((k : ℕ) : ℝ) * (Real.pi / 3) : ℝ) : Real.Angle) := by
  let c : ℕ → ℝ := fun k ↦
    1 / (salageanDerivWeight 2 1 1 (1 / 2) k * (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))
  let a : ℕ → ℂ := fun j ↦ ((c (j - 2) : ℝ) : ℂ) *
    exp ((((((j - 2 : ℕ) : ℝ) * (Real.pi / 3) - Real.pi / 6 : ℝ)) : ℂ) * I)
  let f : ℂ → ℂ := fun z ↦ z ^ 2 + ∑' k : {k : ℕ // 1 ≤ k}, a ((k : ℕ) + 2) * z ^ ((k : ℕ) + 2)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦
    div_pos zero_lt_one (mul_pos (salageanDerivWeight_pos (by decide) (by norm_num) k)
      (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))))
  have htel : HasSum (fun k : {k : ℕ // 1 ≤ k} ↦
      (1 : ℝ) / ((((k : ℕ) + 1 : ℕ) : ℝ) * (((k : ℕ) + 2 : ℕ) : ℝ))) (1 / 2) := by
    simpa using hasSum_inv_mul_succ_shift (n := 1) (p := 2) (le_refl 1) (by decide)
  have hg_norm := isMultivalentNormalized_pow 2 1
  have hwc_eq : ∀ k : {k : ℕ // 1 ≤ k}, salageanDerivWeight 2 1 1 (1 / 2) (k : ℕ) * c (k : ℕ) =
      (1 : ℝ) / ((((k : ℕ) + 1 : ℕ) : ℝ) * (((k : ℕ) + 2 : ℕ) : ℝ)) := fun k ↦ by
    have hw_ne := (salageanDerivWeight_pos (p := 2) (m := 1) (Ω := 1) (lam := 1 / 2)
      (by decide) (by norm_num) (k : ℕ)).ne'
    have hden_ne : ((((k : ℕ) + 1 : ℕ) : ℝ) * (((k : ℕ) + 2 : ℕ) : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    simp only [c]; field_simp [hw_ne, hden_ne]
  have hf_sum : Summable (fun k : {k : ℕ // 1 ≤ k} ↦ salageanDerivWeight 2 1 1 (1 / 2) (k : ℕ) *
      ‖a ((k : ℕ) + 2) - exp (((0 : ℝ) : ℂ) * I) *
        taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2)‖) :=
    htel.summable.congr fun k ↦ by
      rw [taylorCoeffZero_pow_of_ne 2 (by omega), mul_zero, sub_zero]
      simp only [a, Nat.add_sub_cancel, norm_mul, norm_real, Real.norm_of_nonneg (hc_pos _).le,
        norm_exp_ofReal_mul_I, mul_one, hwc_eq k]
  obtain ⟨hf_norm, hf_tc⟩ := isMultivalentNormalized_of_summable_salageanDerivWeight 1
    (le_refl 1) (by decide) (by norm_num) hg_norm hf_sum
  have hdiff_k : ∀ k : {k : ℕ // 1 ≤ k},
      exp ((Real.pi / 6 : ℝ) * I) * taylorCoeffZero f ((k : ℕ) + 2) -
        exp ((Real.pi / 2 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2) =
        ((c (k : ℕ) : ℝ) : ℂ) * exp (((((k : ℕ) : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * I) := fun k ↦ by
    rw [hf_tc (k : ℕ) k.2, taylorCoeffZero_pow_of_ne 2 (by omega), mul_zero, sub_zero]
    simp only [a, Nat.add_sub_cancel]
    rw [mul_left_comm, ← exp_add, show (((Real.pi / 6 : ℝ) : ℂ) * I +
      ((((((k : ℕ) : ℝ) * (Real.pi / 3) - Real.pi / 6 : ℝ)) : ℂ) * I)) =
      ((((k : ℕ) : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * I by push_cast; ring]
  have hw_term : (fun k : {k : ℕ // 1 ≤ k} ↦ salageanDerivWeight 2 1 1 (1 / 2) (k : ℕ) *
      ‖exp ((Real.pi / 6 : ℝ) * I) * taylorCoeffZero f ((k : ℕ) + 2) -
        exp ((Real.pi / 2 : ℝ) * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 2) ((k : ℕ) + 2)‖) =
      fun k : {k : ℕ // 1 ≤ k} ↦
        (1 : ℝ) / ((((k : ℕ) + 1 : ℕ) : ℝ) * (((k : ℕ) + 2 : ℕ) : ℝ)) := by
    ext k; rw [hdiff_k k, norm_mul, norm_real, Real.norm_of_nonneg (hc_pos (k : ℕ)).le,
      norm_exp_ofReal_mul_I, mul_one, hwc_eq k]
  have hthr_val : ((2 : ℕ).factorial : ℝ) / (((2 - 1 - 1 : ℕ).factorial : ℝ)) *
      Real.sqrt (2 * (1 - Real.cos (Real.pi / 6 - Real.pi / 2))) = 2 := by
    rw [show Real.pi / 6 - Real.pi / 2 = -(Real.pi / 3) by ring, Real.cos_neg,
      Real.cos_pi_div_three]; norm_num
  have hpi := Real.pi_pos
  exact ⟨f, hg_norm, isMultivalentOn_pow (by decide), ⟨by linarith, by linarith, by linarith⟩,
    by positivity, fun heq ↦ by
      have htc3 := congrArg (fun h : ℂ → ℂ ↦ norm (taylorCoeffZero h (1 + 2))) heq
      rw [hf_tc 1 (le_refl 1), taylorCoeffZero_pow_of_ne 2 (by decide)] at htc3
      simp only [a, Nat.add_sub_cancel, norm_mul, norm_real, Real.norm_of_nonneg (hc_pos 1).le,
        norm_exp_ofReal_mul_I, mul_one, norm_zero] at htc3
      exact (hc_pos 1).ne' htc3,
    mem_derivNeighborhood_of_tsum_le (le_refl 1) (by decide) (by norm_num) hf_norm hg_norm
      (by rw [hthr_val]; norm_num) (by rw [hw_term]; exact htel.summable)
      (by rw [hw_term, htel.tsum_eq, hthr_val]; norm_num),
    fun k ↦ by
      rw [hdiff_k k, arg_real_mul _ (hc_pos (k : ℕ)), arg_exp_mul_I, Real.Angle.coe_toIocMod]⟩

/-! ### Specializations at `m = Ω = 0, lam = 0` -/

/-- Specialization of `mem_funcNeighborhood_of_tsum_le` to `m = Ω = 0`, `lam = 0`, and
first phase `0` under `1 ≤ n`, `1 ≤ p`, and `√(2 * (1 - cos α)) < δ`. -/
theorem mem_funcNeighborhood_zero_of_tsum_le {p n : ℕ} {α δ : ℝ} {g f : ℂ → ℂ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hf : IsMultivalentNormalized p n f)
    (hg : IsMultivalentNormalized p n g) (hδ : Real.sqrt (2 * (1 - Real.cos α)) < δ)
    (hsum : Summable (fun k : {k : ℕ // n ≤ k} ↦
      ‖taylorCoeffZero f ((k : ℕ) + p) - exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖))
    (hle : (∑' k : {k : ℕ // n ≤ k},
        ‖taylorCoeffZero f ((k : ℕ) + p) - exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ≤
      δ - Real.sqrt (2 * (1 - Real.cos α))) :
    f ∈ funcNeighborhood p n 0 0 0 0 α δ g := by
  have hfac_p : (p.factorial : ℝ) / ((p - 0).factorial : ℝ) = 1 :=
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
  have hcos : Real.cos ((0 : ℝ) - α) = Real.cos α := by rw [zero_sub, Real.cos_neg]
  have hterm : (fun k : {k : ℕ // n ≤ k} ↦ salageanFuncWeight p 0 0 0 (k : ℕ) *
      ‖exp ((0 : ℝ) * I) * taylorCoeffZero f ((k : ℕ) + p) -
        exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖) =
      fun k : {k : ℕ // n ≤ k} ↦
        ‖taylorCoeffZero f ((k : ℕ) + p) - exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖ := by
    ext k; rw [salageanFuncWeight_zero_zero_zero, one_mul, ofReal_zero, zero_mul, exp_zero, one_mul]
  exact mem_funcNeighborhood_of_tsum_le hn (by omega) le_rfl hf hg
    (by rwa [hfac_p, one_mul, hcos]) (by rwa [hterm]) (by rwa [hterm, hfac_p, one_mul, hcos])

/-- Specialization of `summable_and_tsum_salageanDerivWeight_le_of_mem_derivNeighborhood`
to `m = Ω = 0`, `lam = 0`, and first phase `0` under `1 ≤ n` and `1 ≤ p`. -/
theorem summable_and_tsum_le_of_mem_derivNeighborhood_zero {p n : ℕ} {α δ ϕ : ℝ} {g f : ℂ → ℂ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hg : IsMultivalentNormalized p n g)
    (hf_mem : f ∈ derivNeighborhood p n 0 0 0 0 α δ g)
    (harg : ∀ k : {k : ℕ // n ≤ k},
      (Complex.arg (taylorCoeffZero f ((k : ℕ) + p) -
        exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)) : Real.Angle) =
        ((((k : ℕ) : ℝ) * ϕ : ℝ) : Real.Angle)) :
    Summable (fun k : {k : ℕ // n ≤ k} ↦ (((k : ℕ) + p : ℕ) : ℝ) *
        ‖taylorCoeffZero f ((k : ℕ) + p) - exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ∧
      (∑' k : {k : ℕ // n ≤ k}, (((k : ℕ) + p : ℕ) : ℝ) *
        ‖taylorCoeffZero f ((k : ℕ) + p) - exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ≤
        δ - (p : ℝ) * (1 - Real.cos α) := by
  obtain ⟨hsum, hle⟩ := summable_and_tsum_salageanDerivWeight_le_of_mem_derivNeighborhood
    hn (by omega) le_rfl hg hf_mem fun k ↦ by simpa using harg k
  have hterm : (fun k : {k : ℕ // n ≤ k} ↦ salageanDerivWeight p 0 0 0 (k : ℕ) *
      ‖exp ((0 : ℝ) * I) * taylorCoeffZero f ((k : ℕ) + p) -
        exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖) =
      fun k : {k : ℕ // n ≤ k} ↦ (((k : ℕ) + p : ℕ) : ℝ) *
        ‖taylorCoeffZero f ((k : ℕ) + p) - exp (α * I) * taylorCoeffZero g ((k : ℕ) + p)‖ := by
    ext k; rw [salageanDerivWeight_zero_zero_zero, ofReal_zero, zero_mul, exp_zero, one_mul]
  rw [hterm] at hsum hle; rw [show (p.factorial : ℝ) / ((p - 0 - 1).factorial : ℝ) = (p : ℝ) by
    simpa using factorial_div_sub_one_eq hp, Real.cos_zero] at hle
  exact ⟨hsum, hle⟩

/-! ### Repaired converse bound on `funcNeighborhood`, counterexample, and `IsNormalizedAnalytic` -/

/-- Converse weighted Taylor-coefficient bound for `funcNeighborhood`: if `1 ≤ n`, `m < p`,
`0 ≤ lam`, `g ∈ IsMultivalentNormalized p n`,
`f ∈ funcNeighborhood p n m Ω lam α β δ g`, and
`arg (exp (α * I) * a_{k+p} - exp (β * I) * b_{k+p}) ≡ k * ϕ (mod 2π)` for all `k ≥ n`, then the
`salageanFuncWeight` series is summable with sum at most
`δ + (p! / (p - m)!) * (cos β - cos α)`. -/
theorem summable_and_tsum_salageanFuncWeight_le_of_mem_funcNeighborhood {p n m Ω : ℕ}
    {lam α β δ ϕ : ℝ} {g f : ℂ → ℂ} (hn : 1 ≤ n) (hmp : m < p) (hlam : 0 ≤ lam)
    (hg : IsMultivalentNormalized p n g) (hf_mem : f ∈ funcNeighborhood p n m Ω lam α β δ g)
    (harg : ∀ k : {k : ℕ // n ≤ k},
      (Complex.arg (exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
        exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)) : Real.Angle) =
        ((((k : ℕ) : ℝ) * ϕ : ℝ) : Real.Angle)) :
    Summable (fun k : {k : ℕ // n ≤ k} ↦ salageanFuncWeight p m Ω lam (k : ℕ) *
        ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
          exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ∧
      (∑' k : {k : ℕ // n ≤ k}, salageanFuncWeight p m Ω lam (k : ℕ) *
        ‖exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
          exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)‖) ≤
        δ + (p.factorial : ℝ) / ((p - m).factorial : ℝ) * (Real.cos β - Real.cos α) := by
  obtain ⟨hf, hbound⟩ := mem_funcNeighborhood_iff.mp hf_mem
  obtain ⟨hsum, hle⟩ := summable_and_tsum_le_of_forall_norm_phaseDiff_lt
    (w := salageanFuncWeight p m Ω lam) (C₀ := (p.factorial : ℝ) / ((p - m).factorial : ℝ))
    (fun k ↦ (salageanFuncWeight_pos (Ω := Ω) hmp hlam k).le)
    (fun k ↦ taylorCoeffZero f (k + p)) (fun k ↦ taylorCoeffZero g (k + p))
    (iteratedDslope (p - m) (salageanComboOp p m Ω lam f))
    (iteratedDslope (p - m) (salageanComboOp p m Ω lam g))
    (fun hz ↦ by
      simpa [ofReal_div, ofReal_natCast] using
        hasSum_phaseDiff_iteratedDslope_salageanComboOp hn hmp Ω lam α β hf hg hz)
    hbound harg
  exact ⟨hsum, hle.trans_eq (by ring)⟩

/-- Counterexample to replacing `(p - m)!` by `(p - m - 1)!` on the right-hand side of
`summable_and_tsum_salageanFuncWeight_le_of_mem_funcNeighborhood` using
`cubicRationalWitness` (`z ↦ z ^ 3 / (1 - z / 5)`) and `g = fun z ↦ z ^ 3`. -/
theorem erratum_thm2_8_printed_bound_counterexample :
    (IsMultivalentNormalized 3 1 cubicRationalWitness ∧
        IsMultivalentOn 3 (Metric.ball 0 1) cubicRationalWitness) ∧
      (IsMultivalentNormalized 3 1 (fun z : ℂ ↦ z ^ 3) ∧
        IsMultivalentOn 3 (Metric.ball 0 1) (fun z : ℂ ↦ z ^ 3)) ∧
      ((3 : ℕ).factorial : ℝ) / (((3 - 0 - 1 : ℕ).factorial : ℝ)) *
          Real.sqrt (2 * (1 - Real.cos (0 - Real.pi))) < (121 / 20 : ℝ) ∧
      cubicRationalWitness ∈ funcNeighborhood 3 1 0 0 0 0 Real.pi (121 / 20) (fun z : ℂ ↦ z ^ 3) ∧
      (0 ≤ (0 : ℝ) ∧ (0 : ℝ) < Real.pi ∧ Real.pi ≤ Real.pi) ∧
      (∀ k : {k : ℕ // 1 ≤ k},
        (Complex.arg (exp ((0 : ℝ) * I) * taylorCoeffZero cubicRationalWitness ((k : ℕ) + 3) -
          exp (Real.pi * I) *
            taylorCoeffZero (fun z : ℂ ↦ z ^ 3) ((k : ℕ) + 3)) : Real.Angle) =
          ((((k : ℕ) : ℝ) * 0 : ℝ) : Real.Angle)) ∧
      Summable (fun k : {k : ℕ // 1 ≤ k} ↦ salageanFuncWeight 3 0 0 0 (k : ℕ) *
        ‖exp ((0 : ℝ) * I) * taylorCoeffZero cubicRationalWitness ((k : ℕ) + 3) -
          exp (Real.pi * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 3) ((k : ℕ) + 3)‖) ∧
      ¬ ((∑' k : {k : ℕ // 1 ≤ k}, salageanFuncWeight 3 0 0 0 (k : ℕ) *
          ‖exp ((0 : ℝ) * I) * taylorCoeffZero cubicRationalWitness ((k : ℕ) + 3) -
            exp (Real.pi * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 3) ((k : ℕ) + 3)‖) ≤
        (121 / 20 : ℝ) + ((3 : ℕ).factorial : ℝ) / (((3 - 0 - 1 : ℕ).factorial : ℝ)) *
          (Real.cos Real.pi - Real.cos 0)) := by
  have hf_norm := isMultivalentNormalized_cubicRationalWitness
  have hg_norm := isMultivalentNormalized_pow 3 1
  have hsqrt : Real.sqrt (2 * (1 - Real.cos (0 - Real.pi))) = 2 := by
    rw [zero_sub, Real.cos_neg, Real.cos_pi, show (2 * (1 - -1) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdiff_k : ∀ k : {k : ℕ // 1 ≤ k},
      exp ((0 : ℝ) * I) * taylorCoeffZero cubicRationalWitness ((k : ℕ) + 3) -
        exp (Real.pi * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 3) ((k : ℕ) + 3) =
        ((((5 : ℝ)⁻¹ ^ (k : ℕ) : ℝ)) : ℂ) := fun k ↦ by
    rw [taylorCoeffZero_cubicRationalWitness k.2, taylorCoeffZero_pow_of_ne 3 (by omega)]; simp
  have hterm : (fun k : {k : ℕ // 1 ≤ k} ↦ salageanFuncWeight 3 0 0 0 (k : ℕ) *
      ‖exp ((0 : ℝ) * I) * taylorCoeffZero cubicRationalWitness ((k : ℕ) + 3) -
        exp (Real.pi * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 3) ((k : ℕ) + 3)‖) =
      fun k : {k : ℕ // 1 ≤ k} ↦ (5 : ℝ)⁻¹ ^ (k : ℕ) := by
    ext k; rw [salageanFuncWeight_zero_zero_zero, one_mul, hdiff_k k, norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hgeom : HasSum (fun k : {k : ℕ // 1 ≤ k} ↦ (5 : ℝ)⁻¹ ^ (k : ℕ)) (1 / 4 : ℝ) := by
    refine (natAddEquivGe 1).hasSum_iff.mp ?_
    have hbase := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (5 : ℝ)⁻¹)
      (by norm_num : (5 : ℝ)⁻¹ < 1)).mul_left (5 : ℝ)⁻¹
    rw [show (5 : ℝ)⁻¹ * (1 - (5 : ℝ)⁻¹)⁻¹ = (1 / 4 : ℝ) by norm_num] at hbase
    exact hbase.congr_fun fun r ↦ by
      simp only [Function.comp_apply, natAddEquivGe, Equiv.coe_fn_mk]; rw [pow_succ']
  have hsum := hterm ▸ hgeom.summable
  have htsum_eq : (∑' k : {k : ℕ // 1 ≤ k}, salageanFuncWeight 3 0 0 0 (k : ℕ) *
      ‖exp ((0 : ℝ) * I) * taylorCoeffZero cubicRationalWitness ((k : ℕ) + 3) -
        exp (Real.pi * I) * taylorCoeffZero (fun z : ℂ ↦ z ^ 3) ((k : ℕ) + 3)‖) = 1 / 4 :=
    hterm.symm ▸ hgeom.tsum_eq
  exact ⟨⟨hf_norm, isMultivalentOn_cubicRationalWitness⟩,
    ⟨hg_norm, isMultivalentOn_pow (by decide)⟩, by rw [hsqrt]; norm_num,
    mem_funcNeighborhood_of_tsum_le (le_refl 1) (by decide) le_rfl hf_norm hg_norm
      (by rw [hsqrt]; norm_num) hsum (by rw [htsum_eq, hsqrt]; norm_num),
    ⟨le_rfl, Real.pi_pos, le_rfl⟩,
    fun k ↦ by rw [hdiff_k k, arg_ofReal_of_nonneg (by positivity), mul_zero],
    hsum, by rw [htsum_eq, Real.cos_pi, Real.cos_zero]; norm_num⟩

/-- Converse weighted Taylor-coefficient bound for `analyticPhaseNeighborhood`: if
`g ∈ Complex.IsNormalizedAnalytic`, `f ∈ analyticPhaseNeighborhood α δ g`, and
`arg (a_n - exp (α * I) * b_n) ≡ (n - 1) * ϕ (mod 2π)` for all `n ≥ 2`, then
`∑_{n ≥ 2} n * ‖a_n - exp (α * I) * b_n‖` is summable and at most `δ + cos α - 1`. -/
theorem summable_and_tsum_le_of_mem_analyticPhaseNeighborhood {α δ ϕ : ℝ} {g f : ℂ → ℂ}
    (hg : IsNormalizedAnalytic g) (hf_mem : f ∈ analyticPhaseNeighborhood α δ g)
    (harg : ∀ n : {n : ℕ // 2 ≤ n},
      (Complex.arg (taylorCoeffZero f (n : ℕ) -
        exp (α * I) * taylorCoeffZero g (n : ℕ)) : Real.Angle) =
        (((((n : ℕ) - 1 : ℕ) : ℝ) * ϕ : ℝ) : Real.Angle)) :
    Summable (fun n : {n : ℕ // 2 ≤ n} ↦ ((n : ℕ) : ℝ) *
        ‖taylorCoeffZero f (n : ℕ) - exp (α * I) * taylorCoeffZero g (n : ℕ)‖) ∧
      (∑' n : {n : ℕ // 2 ≤ n}, ((n : ℕ) : ℝ) *
        ‖taylorCoeffZero f (n : ℕ) - exp (α * I) * taylorCoeffZero g (n : ℕ)‖) ≤
        δ + Real.cos α - 1 := by
  let e : {k : ℕ // 1 ≤ k} ≃ {n : ℕ // 2 ≤ n} :=
    ⟨fun k ↦ ⟨(k : ℕ) + 1, by omega⟩, fun n ↦ ⟨(n : ℕ) - 1, by omega⟩,
      fun k ↦ Subtype.ext (Nat.add_sub_cancel (k : ℕ) 1),
      fun n ↦ Subtype.ext (Nat.sub_add_cancel (by omega : 1 ≤ (n : ℕ)))⟩
  obtain ⟨hsum, hle⟩ := summable_and_tsum_le_of_mem_derivNeighborhood_zero
    (le_refl 1) (le_refl 1) (isMultivalentNormalized_one_one_iff.mpr hg)
    (analyticPhaseNeighborhood_eq_derivNeighborhood α δ g ▸ hf_mem)
    fun k ↦ by simpa [e] using harg (e k)
  let v : {n : ℕ // 2 ≤ n} → ℝ := fun n ↦
    ((n : ℕ) : ℝ) * ‖taylorCoeffZero f (n : ℕ) - exp (α * I) * taylorCoeffZero g (n : ℕ)‖
  refine ⟨e.summable_iff.mp (hsum.congr fun k ↦ by simp [e, Nat.cast_add]), ?_⟩
  rw [← e.tsum_eq v]
  exact (show (∑' k : {k : ℕ // 1 ≤ k}, v (e k)) ≤ δ - (1 : ℝ) * (1 - Real.cos α) by
    simpa [v, e, Nat.cast_add] using hle).trans_eq (by ring)

end Papers.arxiv_1404_0886
