module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaskar Tungatarov, S. A. Abdymanapov, D.
   K. Akhmed-Zaki, "The boundary value problem for second order ordinary linear differential
   equations with variable coefficients", arXiv:1407.0537 (v1), https://arxiv.org/abs/1407.0537.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1407_0537.IntegralEqs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Wronskian, General Solution Theorem, and Boundary Value Problem D (`arXiv:1407.0537v1`)

This module proves the Wronskian identity `W(x) = -I₂(x₁)` on `[0, x₁]`, linear independence of the
fundamental system `(I₁, I₂)` when `I₂(x₁) ≠ 0`, non-vanishing of `I₂(x₁)` under the smallness
condition `|a|₀ x₁² < 2`, the general solution theorem (Theorem 2.1), the unique solvability of
Problem D via `u(x) = β I₁(x) + α I₂(x) + F(x)` (Theorem 3.1), and the `C²[0, x₁]` regularity
statement when `a, f ∈ C[0, x₁]` (Remark 3.1). It also records concrete intended-domain examples
and counterexamples documenting the formalization notes.

## Main declarations

* `Papers.arxiv_1407_0537.wronskian`: the Wronskian `W(x) = I₁(x) I₂'(x) - I₁'(x) I₂(x)`.
* `Papers.arxiv_1407_0537.wronskian_eq`: `W(x) = -I₂(x₁)` for all `x ∈ [0, x₁]`.
* `Papers.arxiv_1407_0537.fundSol_linearIndependent`: linear independence of `I₁` and `I₂` on
  `[0, x₁]` when `I₂(x₁) ≠ 0`.
* `Papers.arxiv_1407_0537.fundSol2_end_ne_zero`: `I₂(x₁) ≠ 0` whenever `|a|₀ x₁² < 2`.
* `Papers.arxiv_1407_0537.general_solution_theorem`: Theorem 2.1 of `arXiv:1407.0537v1`.
* `Papers.arxiv_1407_0537.problemD_solution_theorem`: Theorem 3.1 of `arXiv:1407.0537v1`.
* `Papers.arxiv_1407_0537.continuous_coeff_contDiff2`: Remark 3.1 of `arXiv:1407.0537v1`.

## Source correspondence

Formalizes the Wronskian derivation, Theorem 2.1 (`main.tex:222–225`), Section 3 and Theorem 3.1
(`main.tex:227–244`, equation `(18)`), and Remark 3.1 (`main.tex:246–249`) of `arXiv:1407.0537v1`.

## Formalization notes

* `problemD_solution_theorem` uses `F(x) = -∑_{k=0}^∞ (B^k g)(x)` (with `g(x) = ∫_0^x ∫_y^{x₁}
  f(t) dt dy`) so that `F'' + a F = f`; `errata_sign_counterexample` verifies that `+∑_{k=0}^∞
  (B^k g)(x)` solves `u'' + a u = -f`.
* `errata_bound13_counterexample` and `errata_strict_ineq_counterexample` verify the counterexamples
  to the missing `x` factor in `(13)` and the strict inequalities in `(11)` and `(13)` when
  `a = 0`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal Interval

namespace Papers.arxiv_1407_0537

/-- The Wronskian `W(x) = I₁(x) I₂'(x) - I₁'(x) I₂(x)` of the fundamental solutions `(I₁, I₂)`. -/
@[expose] noncomputable def wronskian (a : ℝ → ℝ) (x₁ x : ℝ) : ℝ :=
  fundSol1 a x₁ x * fundSol2Deriv a x₁ x - fundSol1Deriv a x₁ x * fundSol2 a x₁ x

/-- Unfolding lemma for `wronskian`. -/
theorem wronskian_def (a : ℝ → ℝ) (x₁ x : ℝ) :
    wronskian a x₁ x =
      fundSol1 a x₁ x * fundSol2Deriv a x₁ x - fundSol1Deriv a x₁ x * fundSol2 a x₁ x :=
  rfl

private lemma integral_const_sub_id (c a b : ℝ) :
    (∫ y in a..b, (c - y)) = c * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ ↦ c * y - y ^ 2 / 2) (f' := fun y : ℝ ↦ c - y) (fun y _ ↦ ?_)
    ((continuous_const.sub continuous_id).intervalIntegrable a b)
  · rw [h]; ring
  · convert (((hasDerivAt_const y c).mul (hasDerivAt_id y)).sub
      (((hasDerivAt_id y).mul (hasDerivAt_id y)).div_const 2)) using 1
    · ext z; simp [sq]
    · simp only [id]; ring

private lemma integral_fundSol1Deriv_eq_sub {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) (hsmall : SmallnessCond a x₁) {y z : ℝ}
    (hy : y ∈ Icc 0 x₁) (hz : z ∈ Icc 0 x₁) (hyz : y ≤ z) :
    ∫ t in y..z, fundSol1Deriv a x₁ t = fundSol1 a x₁ z - fundSol1 a x₁ y := by
  rcases eq_or_lt_of_le hyz with rfl | hlt
  · simp
  have hint1 : IntervalIntegrable (fun t ↦ a t * fundSol1 a x₁ t) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol1 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hd_cont : ContinuousOn (fundSol1Deriv a x₁) (Icc 0 x₁) :=
    continuousOn_const.add (continuousOn_right_intervalIntegral hx₁ hint1)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyz ?_ ?_ ?_
  · exact fun t ht ↦ ((hasDerivWithinAt_fundSol1 hx₁ ha hsmall
      ⟨hy.1.trans ht.1, ht.2.trans hz.2⟩).continuousWithinAt).mono (Icc_subset_Icc hy.1 hz.2)
  · intro t ht
    refine (hasDerivWithinAt_fundSol1 hx₁ ha hsmall
      ⟨hy.1.trans ht.1.le, ht.2.le.trans hz.2⟩).hasDerivAt ?_
    exact Icc_mem_nhds (hy.1.trans_lt ht.1) (ht.2.trans_le hz.2)
  · exact (hd_cont.mono (Icc_subset_Icc hy.1 hz.2)).intervalIntegrable_of_Icc hyz

private lemma integral_fundSol2Deriv_eq_sub {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) (hsmall : SmallnessCond a x₁) {y z : ℝ}
    (hy : y ∈ Icc 0 x₁) (hz : z ∈ Icc 0 x₁) (hyz : y ≤ z) :
    ∫ t in y..z, fundSol2Deriv a x₁ t = fundSol2 a x₁ z - fundSol2 a x₁ y := by
  rcases eq_or_lt_of_le hyz with rfl | hlt
  · simp
  have hint2 : IntervalIntegrable (fun t ↦ a t * fundSol2 a x₁ t) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol2 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hd_cont : ContinuousOn (fundSol2Deriv a x₁) (Icc 0 x₁) :=
    continuousOn_right_intervalIntegral hx₁ hint2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyz ?_ ?_ ?_
  · exact fun t ht ↦ ((hasDerivWithinAt_fundSol2 hx₁ ha hsmall
      ⟨hy.1.trans ht.1, ht.2.trans hz.2⟩).continuousWithinAt).mono (Icc_subset_Icc hy.1 hz.2)
  · intro t ht
    refine (hasDerivWithinAt_fundSol2 hx₁ ha hsmall
      ⟨hy.1.trans ht.1.le, ht.2.le.trans hz.2⟩).hasDerivAt ?_
    exact Icc_mem_nhds (hy.1.trans_lt ht.1) (ht.2.trans_le hz.2)
  · exact (hd_cont.mono (Icc_subset_Icc hy.1 hz.2)).intervalIntegrable_of_Icc hyz

/-- Fubini integration-by-parts identity on `[x, x₁]`:
`∫_x^{x₁} I₂'(t) (I₁'(t) - 1) dt = ∫_x^{x₁} a(s) I₁(s) I₂(s) ds - I₂(x) I₁'(x) + I₂(x)`. -/
private lemma fubini_wronskian_aux1 {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    (∫ t in x..x₁, fundSol2Deriv a x₁ t * (fundSol1Deriv a x₁ t - 1)) =
      (∫ s in x..x₁, a s * fundSol1 a x₁ s * fundSol2 a x₁ s) -
        fundSol2 a x₁ x * fundSol1Deriv a x₁ x + fundSol2 a x₁ x := by
  have hint1 : IntervalIntegrable (fun s ↦ a s * fundSol1 a x₁ s) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol1 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hint2 : IntervalIntegrable (fun s ↦ a s * fundSol2 a x₁ s) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol2 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hd2_cont : ContinuousOn (fundSol2Deriv a x₁) (Icc 0 x₁) :=
    continuousOn_right_intervalIntegral hx₁ hint2
  let μ : Measure ℝ := volume.restrict (Ioc x x₁)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  let F : ℝ × ℝ → ℝ := fun p ↦ fundSol2Deriv a x₁ p.1 * (a p.2 * fundSol1 a x₁ p.2)
  have hint1_sub : IntegrableOn (fun s ↦ a s * fundSol1 a x₁ s) (Ioc x x₁) volume := by
    have h := hint1.mono_set (by
      rw [uIcc_of_le hx.2, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hx.1)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2] at h
  have hd2_int : IntegrableOn (fundSol2Deriv a x₁) (Ioc x x₁) volume := by
    have h : IntervalIntegrable (fundSol2Deriv a x₁) volume x x₁ :=
      (hd2_cont.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2] at h
  have hF_int : Integrable F (μ.prod μ) :=
    hd2_int.mul_prod hint1_sub
  have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := μ)
    (f := fun t s ↦ S.indicator F (t, s)) (hF_int.indicator hS_meas)
  have h_lhs : (∫ t in x..x₁, fundSol2Deriv a x₁ t * (fundSol1Deriv a x₁ t - 1)) =
      ∫ t, ∫ s, S.indicator F (t, s) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hx.2]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 : fundSol1Deriv a x₁ t - 1 = ∫ s in Ioc t x₁, a s * fundSol1 a x₁ s := by
      rw [fundSol1Deriv_def, add_sub_cancel_left, intervalIntegral.integral_of_le ht.2]
    rw [h1, ← MeasureTheory.integral_const_mul]
    have hne : ∀ᵐ s ∂μ, s ≠ t := ae_iff.mpr (by simp [μ])
    have hind : (fun s ↦ S.indicator F (t, s)) =ᵐ[μ]
        (Ioc t x₁).indicator (fun s ↦ fundSol2Deriv a x₁ t * (a s * fundSol1 a x₁ s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hs_ne
      by_cases hts : t ≤ s
      · simp [S, F, hts, lt_of_le_of_ne hts hs_ne.symm, hs.2]
      · have hs_not : s ∉ Ioc t x₁ := fun hs ↦ hts hs.1.le
        simp [S, F, hts, hs_not]
    rw [MeasureTheory.integral_congr_ae hind,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    have hinter : Ioc t x₁ ∩ Ioc x x₁ = Ioc t x₁ :=
      inter_eq_left.mpr (Ioc_subset_Ioc_left ht.1.le)
    rw [hinter]
  have h_rhs : (∫ s, ∫ t, S.indicator F (t, s) ∂μ ∂μ) =
      (∫ s in x..x₁, a s * fundSol1 a x₁ s * fundSol2 a x₁ s) -
        fundSol2 a x₁ x * fundSol1Deriv a x₁ x + fundSol2 a x₁ x := by
    have h_inner : ∀ s ∈ Ioc x x₁, (∫ t, S.indicator F (t, s) ∂μ) =
        a s * fundSol1 a x₁ s * (fundSol2 a x₁ s - fundSol2 a x₁ x) := by
      intro s hs
      have h_ae_ind : (fun t ↦ S.indicator F (t, s)) =ᵐ[μ]
          (Ioc x s).indicator (fun t ↦ fundSol2Deriv a x₁ t * (a s * fundSol1 a x₁ s)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases hts : t ≤ s
        · simp [S, F, hts, ht.1]
        · have ht_not : t ∉ Ioc x s := fun ht' ↦ hts ht'.2
          simp [S, F, hts, ht_not]
      rw [MeasureTheory.integral_congr_ae h_ae_ind,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc]
      have hinter : Ioc x s ∩ Ioc x x₁ = Ioc x s :=
        inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2)
      rw [hinter, MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hs.1.le,
        integral_fundSol2Deriv_eq_sub hx₁ ha hsmall hx ⟨hx.1.trans hs.1.le, hs.2⟩ hs.1.le,
        mul_comm]
    have h_outer : (∫ s, ∫ t, S.indicator F (t, s) ∂μ ∂μ) =
        ∫ s in x..x₁, a s * fundSol1 a x₁ s * (fundSol2 a x₁ s - fundSol2 a x₁ x) := by
      rw [intervalIntegral.integral_of_le hx.2]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact h_inner s hs
    have hsub_x : uIcc x x₁ ⊆ uIcc 0 x₁ := by
      rw [uIcc_of_le hx.2, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hx.1
    have hint_prod : IntervalIntegrable (fun s ↦ a s * fundSol1 a x₁ s * fundSol2 a x₁ s)
        volume x x₁ := by
      have hprod := (ha.mul_continuousOn
        ((continuousOn_fundSol1 hx₁ ha hsmall).mul (continuousOn_fundSol2 hx₁ ha hsmall)))
      have hbase := (hprod.intervalIntegrable hx₁).mono_set hsub_x
      exact ⟨hbase.1.congr_fun (fun s _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Ioc,
        hbase.2.congr_fun (fun s _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Ioc⟩
    have hint_const : IntervalIntegrable (fun s ↦ a s * fundSol1 a x₁ s * fundSol2 a x₁ x)
        volume x x₁ :=
      (hint1.mono_set hsub_x).mul_const _
    rw [h_outer]
    have hsplit : (fun s ↦ a s * fundSol1 a x₁ s * (fundSol2 a x₁ s - fundSol2 a x₁ x)) =
        (fun s ↦ a s * fundSol1 a x₁ s * fundSol2 a x₁ s -
          a s * fundSol1 a x₁ s * fundSol2 a x₁ x) := by ext s; ring
    rw [hsplit, intervalIntegral.integral_sub hint_prod hint_const,
      intervalIntegral.integral_mul_const, fundSol1Deriv_def]
    ring
  rw [h_lhs, hswap, h_rhs]

/-- Fubini integration-by-parts identity on `[x, x₁]`:
`∫_x^{x₁} I₁'(t) I₂'(t) dt = ∫_x^{x₁} a(s) I₁(s) I₂(s) ds - I₁(x) I₂'(x)`. -/
private lemma fubini_wronskian_aux2 {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (ha : InLInfOn x₁ a) (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    (∫ t in x..x₁, fundSol1Deriv a x₁ t * fundSol2Deriv a x₁ t) =
      (∫ s in x..x₁, a s * fundSol1 a x₁ s * fundSol2 a x₁ s) -
        fundSol1 a x₁ x * fundSol2Deriv a x₁ x := by
  have hint1 : IntervalIntegrable (fun s ↦ a s * fundSol1 a x₁ s) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol1 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hint2 : IntervalIntegrable (fun s ↦ a s * fundSol2 a x₁ s) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol2 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hd1_cont : ContinuousOn (fundSol1Deriv a x₁) (Icc 0 x₁) :=
    continuousOn_const.add (continuousOn_right_intervalIntegral hx₁ hint1)
  let μ : Measure ℝ := volume.restrict (Ioc x x₁)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  let F : ℝ × ℝ → ℝ := fun p ↦ fundSol1Deriv a x₁ p.1 * (a p.2 * fundSol2 a x₁ p.2)
  have hint2_sub : IntegrableOn (fun s ↦ a s * fundSol2 a x₁ s) (Ioc x x₁) volume := by
    have h := hint2.mono_set (by
      rw [uIcc_of_le hx.2, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hx.1)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2] at h
  have hd1_int : IntegrableOn (fundSol1Deriv a x₁) (Ioc x x₁) volume := by
    have h : IntervalIntegrable (fundSol1Deriv a x₁) volume x x₁ :=
      (hd1_cont.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2] at h
  have hF_int : Integrable F (μ.prod μ) := hd1_int.mul_prod hint2_sub
  have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := μ)
    (f := fun t s ↦ S.indicator F (t, s)) (hF_int.indicator hS_meas)
  have h_lhs : (∫ t in x..x₁, fundSol1Deriv a x₁ t * fundSol2Deriv a x₁ t) =
      ∫ t, ∫ s, S.indicator F (t, s) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hx.2]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [fundSol2Deriv_def, intervalIntegral.integral_of_le ht.2, ← MeasureTheory.integral_const_mul]
    have hne : ∀ᵐ s ∂μ, s ≠ t := ae_iff.mpr (by simp [μ])
    have hind : (fun s ↦ S.indicator F (t, s)) =ᵐ[μ]
        (Ioc t x₁).indicator (fun s ↦ fundSol1Deriv a x₁ t * (a s * fundSol2 a x₁ s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hs_ne
      by_cases hts : t ≤ s
      · simp [S, F, hts, lt_of_le_of_ne hts hs_ne.symm, hs.2]
      · have hs_not : s ∉ Ioc t x₁ := fun hs ↦ hts hs.1.le
        simp [S, F, hts, hs_not]
    rw [MeasureTheory.integral_congr_ae hind,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_left ht.1.le)]
  have h_rhs : (∫ s, ∫ t, S.indicator F (t, s) ∂μ ∂μ) =
      (∫ s in x..x₁, a s * fundSol1 a x₁ s * fundSol2 a x₁ s) -
        fundSol1 a x₁ x * fundSol2Deriv a x₁ x := by
    have h_inner : ∀ s ∈ Ioc x x₁, (∫ t, S.indicator F (t, s) ∂μ) =
        a s * fundSol2 a x₁ s * (fundSol1 a x₁ s - fundSol1 a x₁ x) := by
      intro s hs
      have h_ae_ind : (fun t ↦ S.indicator F (t, s)) =ᵐ[μ]
          (Ioc x s).indicator (fun t ↦ fundSol1Deriv a x₁ t * (a s * fundSol2 a x₁ s)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases hts : t ≤ s
        · simp [S, F, hts, ht.1]
        · have ht_not : t ∉ Ioc x s := fun ht' ↦ hts ht'.2
          simp [S, F, hts, ht_not]
      rw [MeasureTheory.integral_congr_ae h_ae_ind,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2),
        MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hs.1.le,
        integral_fundSol1Deriv_eq_sub hx₁ ha hsmall hx ⟨hx.1.trans hs.1.le, hs.2⟩ hs.1.le,
        mul_comm]
    have h_outer : (∫ s, ∫ t, S.indicator F (t, s) ∂μ ∂μ) =
        ∫ s in x..x₁, a s * fundSol2 a x₁ s * (fundSol1 a x₁ s - fundSol1 a x₁ x) := by
      rw [intervalIntegral.integral_of_le hx.2]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact h_inner s hs
    have hsub_x : uIcc x x₁ ⊆ uIcc 0 x₁ := by
      rw [uIcc_of_le hx.2, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hx.1
    have hint_prod : IntervalIntegrable (fun s ↦ a s * fundSol1 a x₁ s * fundSol2 a x₁ s)
        volume x x₁ := by
      have hprod := ha.mul_continuousOn
        ((continuousOn_fundSol1 hx₁ ha hsmall).mul (continuousOn_fundSol2 hx₁ ha hsmall))
      have hbase := (hprod.intervalIntegrable hx₁).mono_set hsub_x
      exact ⟨hbase.1.congr_fun (fun s _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Ioc,
        hbase.2.congr_fun (fun s _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Ioc⟩
    have hint_const : IntervalIntegrable (fun s ↦ a s * fundSol2 a x₁ s * fundSol1 a x₁ x)
        volume x x₁ :=
      (hint2.mono_set hsub_x).mul_const _
    rw [h_outer]
    have hsplit : (fun s ↦ a s * fundSol2 a x₁ s * (fundSol1 a x₁ s - fundSol1 a x₁ x)) =
        (fun s ↦ a s * fundSol1 a x₁ s * fundSol2 a x₁ s -
          a s * fundSol2 a x₁ s * fundSol1 a x₁ x) := by ext s; ring
    rw [hsplit, intervalIntegral.integral_sub hint_prod hint_const,
      intervalIntegral.integral_mul_const, fundSol2Deriv_def]
    ring
  rw [h_lhs, hswap, h_rhs]

/-- Wronskian identity: `W(x) = I₁(x) I₂'(x) - I₁'(x) I₂(x) = -I₂(x₁)` for all `x ∈ [0, x₁]`. -/
theorem wronskian_eq {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) {x : ℝ} (hx : x ∈ Icc 0 x₁) :
    wronskian a x₁ x = -fundSol2 a x₁ x₁ := by
  have hint2 : IntervalIntegrable (fun s ↦ a s * fundSol2 a x₁ s) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol2 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hd2_cont : ContinuousOn (fundSol2Deriv a x₁) (Icc 0 x₁) :=
    continuousOn_right_intervalIntegral hx₁ hint2
  have hint1 : IntervalIntegrable (fun s ↦ a s * fundSol1 a x₁ s) volume 0 x₁ :=
    (ha.mul_continuousOn (continuousOn_fundSol1 hx₁ ha hsmall)).intervalIntegrable hx₁
  have hd1_cont : ContinuousOn (fundSol1Deriv a x₁) (Icc 0 x₁) :=
    continuousOn_const.add (continuousOn_right_intervalIntegral hx₁ hint1)
  have hsub_x : Icc x x₁ ⊆ Icc 0 x₁ := Icc_subset_Icc_left hx.1
  have h_i2 : IntervalIntegrable (fundSol2Deriv a x₁) volume x x₁ :=
    (hd2_cont.mono hsub_x).intervalIntegrable_of_Icc hx.2
  have h_i1 : IntervalIntegrable (fundSol1Deriv a x₁) volume x x₁ :=
    (hd1_cont.mono hsub_x).intervalIntegrable_of_Icc hx.2
  have h_prod : IntervalIntegrable (fun t ↦ fundSol2Deriv a x₁ t * fundSol1Deriv a x₁ t)
      volume x x₁ :=
    ((hd2_cont.mono hsub_x).mul (hd1_cont.mono hsub_x)).intervalIntegrable_of_Icc hx.2
  have h1 := fubini_wronskian_aux1 hx₁ ha hsmall hx
  have h2 := fubini_wronskian_aux2 hx₁ ha hsmall hx
  have h3 : (∫ t in x..x₁, fundSol2Deriv a x₁ t * (fundSol1Deriv a x₁ t - 1)) =
      (∫ t in x..x₁, fundSol2Deriv a x₁ t * fundSol1Deriv a x₁ t) -
        (fundSol2 a x₁ x₁ - fundSol2 a x₁ x) := by
    have hsplit : (fun t ↦ fundSol2Deriv a x₁ t * (fundSol1Deriv a x₁ t - 1)) =
        (fun t ↦ fundSol2Deriv a x₁ t * fundSol1Deriv a x₁ t - fundSol2Deriv a x₁ t) := by
      ext t; ring
    rw [hsplit, intervalIntegral.integral_sub h_prod h_i2,
      integral_fundSol2Deriv_eq_sub hx₁ ha hsmall hx (right_mem_Icc.mpr hx₁) hx.2]
  have hcomm : (∫ t in x..x₁, fundSol2Deriv a x₁ t * fundSol1Deriv a x₁ t) =
      ∫ t in x..x₁, fundSol1Deriv a x₁ t * fundSol2Deriv a x₁ t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [wronskian_def]
  linarith

/-- Linear independence of `I₁` and `I₂` on `[0, x₁]` when `I₂(x₁) ≠ 0` (also holding for all
`0 < x₁`). -/
theorem fundSol_linearIndependent {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 < x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) (hI2 : fundSol2 a x₁ x₁ ≠ 0) :
    LinearIndependent ℝ
      ![fun x : Icc 0 x₁ ↦ fundSol1 a x₁ x, fun x : Icc 0 x₁ ↦ fundSol2 a x₁ x] := by
  have _ := hI2
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congr_fun hc ⟨0, left_mem_Icc.mpr (le_of_lt hx₁)⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h0
  obtain ⟨hI1_0, _, _, _, hI2_0, hI1'_end⟩ := boundary_values_17 a 0 x₁
  rw [hI1_0, hI2_0, mul_zero, zero_add, mul_one] at h0
  have hc1 : c 1 = 0 := h0
  have h_eq0 : EqOn (fun x ↦ c 0 * fundSol1 a x₁ x) (fun _ ↦ 0) (Icc 0 x₁) := by
    intro x hx
    have hpt := congr_fun hc ⟨x, hx⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      hc1, zero_mul, add_zero] at hpt
    exact hpt
  have hc0 : HasDerivWithinAt (fun _ : ℝ ↦ c 0) 0 (Icc 0 x₁) x₁ :=
    hasDerivWithinAt_const x₁ (Icc 0 x₁) (c 0)
  have hd : HasDerivWithinAt (fun x ↦ c 0 * fundSol1 a x₁ x) (c 0 * fundSol1Deriv a x₁ x₁)
      (Icc 0 x₁) x₁ := by
    convert hc0.mul (hasDerivWithinAt_fundSol1 (le_of_lt hx₁) ha hsmall
      (right_mem_Icc.mpr (le_of_lt hx₁))) using 1
    ring
  have hd0 : HasDerivWithinAt (fun x ↦ c 0 * fundSol1 a x₁ x) 0 (Icc 0 x₁) x₁ :=
    (hasDerivWithinAt_const x₁ (Icc 0 x₁) (0 : ℝ)).congr h_eq0
      (h_eq0 (right_mem_Icc.mpr (le_of_lt hx₁)))
  have huniq := (uniqueDiffOn_Icc hx₁ x₁ (right_mem_Icc.mpr (le_of_lt hx₁))).eq hd hd0
  have huniq_val : c 0 * fundSol1Deriv a x₁ x₁ = 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using
      congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) huniq
  rw [hI1'_end, mul_one] at huniq_val
  intro i
  fin_cases i
  · exact huniq_val
  · exact hc1

/-- Under `SmallnessCond a x₁`, `I₂(x₁) ≠ 0` always holds. -/
theorem fundSol2_end_ne_zero {a : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 ≤ x₁) (ha : InLInfOn x₁ a)
    (hsmall : SmallnessCond a x₁) : fundSol2 a x₁ x₁ ≠ 0 := by
  intro hzero
  have hcont := continuousOn_fundSol2 hx₁ ha hsmall
  have hfix : ∀ x ∈ Icc 0 x₁,
      fundSol2 a x₁ x = -(∫ y in x..x₁, ∫ t in y..x₁, a t * fundSol2 a x₁ t) := by
    intro x hx
    have hx_eq := fundSol2_integral_eq hx₁ ha hsmall hx
    have hx1_eq := fundSol2_integral_eq hx₁ ha hsmall (right_mem_Icc.mpr hx₁)
    rw [hzero] at hx1_eq
    have hint : IntervalIntegrable (fun t ↦ a t * fundSol2 a x₁ t) volume 0 x₁ :=
      (ha.mul_continuousOn hcont).intervalIntegrable hx₁
    have houter : IntervalIntegrable (fun y ↦ ∫ t in y..x₁, a t * fundSol2 a x₁ t) volume 0 x₁ :=
      (continuousOn_right_intervalIntegral hx₁ hint).intervalIntegrable_of_Icc hx₁
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (houter.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hx₁]; exact Icc_subset_Icc_right hx.2))
      (houter.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hx.1))
    rw [intOpB_def] at hx_eq hx1_eq
    linarith
  have hsup : supNormOn x₁ (fundSol2 a x₁) ≤
      supNormOn x₁ (fundSol2 a x₁) * contractionRatio a x₁ := by
    refine supNormOn_le hx₁ fun x hx ↦ ?_
    rw [hfix x hx, abs_neg]
    have hint : IntervalIntegrable (fun t ↦ a t * fundSol2 a x₁ t) volume 0 x₁ :=
      (ha.mul_continuousOn hcont).intervalIntegrable hx₁
    have houter_abs : IntervalIntegrable
        (fun y ↦ |∫ t in y..x₁, a t * fundSol2 a x₁ t|) volume x x₁ := by
      have hsub : uIcc x x₁ ⊆ uIcc 0 x₁ := by
        rw [uIcc_of_le hx.2, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hx.1
      exact ((continuousOn_right_intervalIntegral hx₁ hint).intervalIntegrable_of_Icc hx₁).mono_set
        hsub |>.norm
    have houter_lin : IntervalIntegrable
        (fun y ↦ essSupNormOn x₁ a * supNormOn x₁ (fundSol2 a x₁) * (x₁ - y)) volume x x₁ :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable x x₁)
    have hstep1 : |∫ y in x..x₁, ∫ t in y..x₁, a t * fundSol2 a x₁ t| ≤
        ∫ y in x..x₁, |∫ t in y..x₁, a t * fundSol2 a x₁ t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.2
    have hstep2 : (∫ y in x..x₁, |∫ t in y..x₁, a t * fundSol2 a x₁ t|) ≤
        ∫ y in x..x₁, essSupNormOn x₁ a * supNormOn x₁ (fundSol2 a x₁) * (x₁ - y) := by
      refine intervalIntegral.integral_mono_on hx.2 houter_abs houter_lin fun y hy ↦ ?_
      have hy' : y ∈ Icc 0 x₁ := ⟨hx.1.trans hy.1, hy.2⟩
      have hsub_y : uIcc y x₁ ⊆ uIcc 0 x₁ := by
        rw [uIcc_of_le hy.2, uIcc_of_le hx₁]; exact Icc_subset_Icc_left hy'.1
      have hinner_abs : |∫ t in y..x₁, a t * fundSol2 a x₁ t| ≤
          ∫ t in y..x₁, |a t * fundSol2 a x₁ t| :=
        intervalIntegral.abs_integral_le_integral_abs hy.2
      have hae_bound : ∀ᵐ t ∂volume.restrict (Ioc y x₁),
          |a t * fundSol2 a x₁ t| ≤ essSupNormOn x₁ a * supNormOn x₁ (fundSol2 a x₁) := by
        have hae0 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_left hy'.1)) (ae_abs_le_essSupNormOn ha)
        filter_upwards [hae0, ae_restrict_mem measurableSet_Ioc] with t hta htIoc
        rw [abs_mul]
        exact mul_le_mul hta (abs_le_supNormOn hcont ⟨hy'.1.trans htIoc.1.le, htIoc.2⟩)
          (abs_nonneg _) (essSupNormOn_nonneg x₁ a)
      have hinner_int : (∫ t in y..x₁, |a t * fundSol2 a x₁ t|) ≤
          ∫ _ in y..x₁, essSupNormOn x₁ a * supNormOn x₁ (fundSol2 a x₁) := by
        rw [intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_of_le hy.2]
        exact integral_mono_ae ((hint.mono_set hsub_y).norm.1)
          (integrableOn_const (by simp [Real.volume_Ioc])) hae_bound
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hinner_int
      linarith
    have heval : (∫ y in x..x₁, essSupNormOn x₁ a * supNormOn x₁ (fundSol2 a x₁) * (x₁ - y)) =
        essSupNormOn x₁ a * supNormOn x₁ (fundSol2 a x₁) * ((x₁ - x) ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_const_sub_id]
      ring
    have hsq : (x₁ - x) ^ 2 ≤ x₁ ^ 2 := by
      nlinarith [hx.1, hx.2]
    have hnonneg : 0 ≤ essSupNormOn x₁ a * supNormOn x₁ (fundSol2 a x₁) :=
      mul_nonneg (essSupNormOn_nonneg x₁ a) (supNormOn_nonneg x₁ (fundSol2 a x₁))
    rw [contractionRatio_def]
    nlinarith
  have hsup_zero : supNormOn x₁ (fundSol2 a x₁) = 0 := by
    nlinarith [supNormOn_nonneg x₁ (fundSol2 a x₁), contractionRatio_lt_one hsmall]
  have h0_le := abs_le_supNormOn hcont (left_mem_Icc.mpr hx₁)
  obtain ⟨_, _, _, _, hI2_0, _⟩ := boundary_values_17 a 0 x₁
  rw [hsup_zero, hI2_0, abs_one] at h0_le
  linarith

/-! ### Main Theorems (Theorem 2.1, Theorem 3.1, and Remark 3.1) -/

/-- **Theorem 2.1 (`arXiv:1407.0537v1`, `main.tex:222–225`)**:
If `I₂(x₁) ≠ 0`, then `u(x) = c₁ I₁(x) + c₂ I₂(x) + F(x)` given by `(12)` is the general solution
of equation `(1)` from class `(2)` (`W_∞²[0, x₁] ∩ C¹[0, x₁]`):
1. `(I₁, I₂)` is linearly independent on `[0, x₁]` (with Wronskian `-I₂(x₁) ≠ 0`),
2. for every `c₁, c₂ : ℝ`, `generalSol a f x₁ c₁ c₂` solves `(1)` in `W_∞²[0, x₁] ∩ C¹[0, x₁]`, and
3. every solution `u` of `(1)` in `W_∞²[0, x₁] ∩ C¹[0, x₁]` agrees on `[0, x₁]` with
   `generalSol a f x₁ c₁ c₂` for a unique pair `(c₁, c₂) : ℝ × ℝ`. -/
theorem general_solution_theorem {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 < x₁)
    (ha : InLInfOn x₁ a) (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁)
    (hI2 : fundSol2 a x₁ x₁ ≠ 0) :
    LinearIndependent ℝ
        ![fun x : Icc 0 x₁ ↦ fundSol1 a x₁ x, fun x : Icc 0 x₁ ↦ fundSol2 a x₁ x] ∧
      (∀ c₁ c₂ : ℝ, IsEq1Sol a f x₁ (generalSol a f x₁ c₁ c₂)) ∧
      (∀ u : ℝ → ℝ, IsEq1Sol a f x₁ u →
        ∃! p : ℝ × ℝ, EqOn u (generalSol a f x₁ p.1 p.2) (Icc 0 x₁)) := by
  refine ⟨fundSol_linearIndependent hx₁ ha hsmall hI2,
    fun c₁ c₂ ↦ generalSol_isEq1Sol (le_of_lt hx₁) ha hf hsmall c₁ c₂, ?_⟩
  intro u hu
  rcases (isEq1Sol_iff _ _ _ _).mp hu with ⟨u', hu'_cont, hderiv, _, hFTC, _⟩
  refine ⟨(u' x₁, u 0),
    fun x hx ↦ eq1Sol_eq_generalSol (le_of_lt hx₁) ha hf hsmall hu'_cont hderiv hFTC hx, ?_⟩
  rintro ⟨c₁, c₂⟩ heq
  obtain ⟨hI1_0, hF_0, hF'_end, hI2'_end, hI2_0, hI1'_end⟩ := boundary_values_17 a f x₁
  have h0 := heq (left_mem_Icc.mpr (le_of_lt hx₁))
  rw [generalSol_def, hI1_0, hI2_0, hF_0] at h0
  have hc2 : c₂ = u 0 := by linarith
  let genDeriv : ℝ → ℝ := fun t ↦
    c₁ * fundSol1Deriv a x₁ t + c₂ * fundSol2Deriv a x₁ t + partSolFDeriv a f x₁ t
  have hc1_d : HasDerivWithinAt (fun _ : ℝ ↦ c₁) 0 (Icc 0 x₁) x₁ :=
    hasDerivWithinAt_const x₁ (Icc 0 x₁) c₁
  have hc2_d : HasDerivWithinAt (fun _ : ℝ ↦ c₂) 0 (Icc 0 x₁) x₁ :=
    hasDerivWithinAt_const x₁ (Icc 0 x₁) c₂
  have hd1 : HasDerivWithinAt (fun t ↦ c₁ * fundSol1 a x₁ t)
      (c₁ * fundSol1Deriv a x₁ x₁) (Icc 0 x₁) x₁ := by
    convert hc1_d.mul (hasDerivWithinAt_fundSol1 (le_of_lt hx₁) ha hsmall
      (right_mem_Icc.mpr (le_of_lt hx₁))) using 1
    ring
  have hd2 : HasDerivWithinAt (fun t ↦ c₂ * fundSol2 a x₁ t)
      (c₂ * fundSol2Deriv a x₁ x₁) (Icc 0 x₁) x₁ := by
    convert hc2_d.mul (hasDerivWithinAt_fundSol2 (le_of_lt hx₁) ha hsmall
      (right_mem_Icc.mpr (le_of_lt hx₁))) using 1
    ring
  have hgen_d : HasDerivWithinAt (generalSol a f x₁ c₁ c₂) (genDeriv x₁) (Icc 0 x₁) x₁ :=
    (hd1.add hd2).add (hasDerivWithinAt_partSolF (le_of_lt hx₁) ha hf hsmall
      (right_mem_Icc.mpr (le_of_lt hx₁)))
  have hu_d : HasDerivWithinAt (generalSol a f x₁ c₁ c₂) (u' x₁) (Icc 0 x₁) x₁ :=
    (hderiv x₁ (right_mem_Icc.mpr (le_of_lt hx₁))).congr heq.symm
      (heq.symm (right_mem_Icc.mpr (le_of_lt hx₁)))
  have huniq := (uniqueDiffOn_Icc hx₁ x₁ (right_mem_Icc.mpr (le_of_lt hx₁))).eq hgen_d hu_d
  have huniq_val : genDeriv x₁ = u' x₁ := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using
      congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) huniq
  dsimp only [genDeriv] at huniq_val
  rw [hI1'_end, hI2'_end, hF'_end] at huniq_val
  have hc1 : c₁ = u' x₁ := by linarith
  exact Prod.ext hc1 hc2

/-- **Theorem 3.1 (`arXiv:1407.0537v1`, `main.tex:242–244`)**:
If `I₂(x₁) ≠ 0`, then Problem D (`u'' + a(x) u = f(x)`, `u(0) = α`, `u'(x₁) = β`) has a unique
solution on `[0, x₁]` from class `(2)`, given by formula `(18)`:
`u(x) = β I₁(x) + α I₂(x) + F(x)`. -/
theorem problemD_solution_theorem {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 < x₁)
    (ha : InLInfOn x₁ a) (hf : InLInfOn x₁ f) (hsmall : SmallnessCond a x₁)
    (hI2 : fundSol2 a x₁ x₁ ≠ 0) (α β : ℝ) :
    IsProblemDSol a f x₁ α β (generalSol a f x₁ β α) ∧
      (∀ u : ℝ → ℝ, IsProblemDSol a f x₁ α β u →
        EqOn u (generalSol a f x₁ β α) (Icc 0 x₁)) := by
  have _ := hI2
  constructor
  · have hgen := (isEq1Sol_iff _ _ _ _).mp
      (generalSol_isEq1Sol (le_of_lt hx₁) ha hf hsmall β α)
    rcases hgen with ⟨u', hu'_cont, hderiv, hLinf, hFTC, hae⟩
    obtain ⟨hI1_0, hF_0, hF'_end, hI2'_end, hI2_0, hI1'_end⟩ := boundary_values_17 a f x₁
    have hu0 : generalSol a f x₁ β α 0 = α := by
      rw [generalSol_def, hI1_0, hI2_0, hF_0]
      ring
    let genDeriv : ℝ → ℝ := fun t ↦
      β * fundSol1Deriv a x₁ t + α * fundSol2Deriv a x₁ t + partSolFDeriv a f x₁ t
    have hcβ_d : HasDerivWithinAt (fun _ : ℝ ↦ β) 0 (Icc 0 x₁) x₁ :=
      hasDerivWithinAt_const x₁ (Icc 0 x₁) β
    have hcα_d : HasDerivWithinAt (fun _ : ℝ ↦ α) 0 (Icc 0 x₁) x₁ :=
      hasDerivWithinAt_const x₁ (Icc 0 x₁) α
    have hd1 : HasDerivWithinAt (fun t ↦ β * fundSol1 a x₁ t)
        (β * fundSol1Deriv a x₁ x₁) (Icc 0 x₁) x₁ := by
      convert hcβ_d.mul (hasDerivWithinAt_fundSol1 (le_of_lt hx₁) ha hsmall
        (right_mem_Icc.mpr (le_of_lt hx₁))) using 1
      ring
    have hd2 : HasDerivWithinAt (fun t ↦ α * fundSol2 a x₁ t)
        (α * fundSol2Deriv a x₁ x₁) (Icc 0 x₁) x₁ := by
      convert hcα_d.mul (hasDerivWithinAt_fundSol2 (le_of_lt hx₁) ha hsmall
        (right_mem_Icc.mpr (le_of_lt hx₁))) using 1
      ring
    have hgen_d : HasDerivWithinAt (generalSol a f x₁ β α) (genDeriv x₁) (Icc 0 x₁) x₁ :=
      (hd1.add hd2).add (hasDerivWithinAt_partSolF (le_of_lt hx₁) ha hf hsmall
        (right_mem_Icc.mpr (le_of_lt hx₁)))
    have hu'x1 : u' x₁ = β := by
      have huniq := (uniqueDiffOn_Icc hx₁ x₁ (right_mem_Icc.mpr (le_of_lt hx₁))).eq
        (hderiv x₁ (right_mem_Icc.mpr (le_of_lt hx₁))) hgen_d
      have huniq_val : u' x₁ = genDeriv x₁ := by
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using
          congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) huniq
      dsimp only [genDeriv] at huniq_val
      rw [hI1'_end, hI2'_end, hF'_end] at huniq_val
      linarith
    rw [isProblemDSol_iff]
    exact ⟨u', hu'_cont, hderiv, hLinf, hFTC, hae, hu0, hu'x1⟩
  · intro u hu x hx
    rcases (isProblemDSol_iff _ _ _ _ _ _).mp hu with
      ⟨u', hu'_cont, hderiv, _, hFTC, _, hu0, hu'x1⟩
    rw [← hu'x1, ← hu0]
    exact eq1Sol_eq_generalSol (le_of_lt hx₁) ha hf hsmall hu'_cont hderiv hFTC hx

/-- **Remark 3.1 (`arXiv:1407.0537v1`, `main.tex:246–249`)**:
When `a(x), f(x) ∈ C[0, x₁]`, the fundamental solutions `I₁`, `I₂`, the particular solution `F`,
and the general / Problem D solutions `(12)` and `(18)` belong to `C²[0, x₁]` and satisfy
`u''(x) + a(x) u(x) = f(x)` pointwise on `(0, x₁)`. -/
theorem continuous_coeff_contDiff2 {a f : ℝ → ℝ} {x₁ : ℝ} (hx₁ : 0 < x₁)
    (ha : ContinuousOn a (Icc 0 x₁)) (hf : ContinuousOn f (Icc 0 x₁))
    (hsmall : SmallnessCond a x₁) (c₁ c₂ : ℝ) :
    ContDiffOn ℝ 2 (generalSol a f x₁ c₁ c₂) (Icc 0 x₁) ∧
      ∀ x ∈ Ioo 0 x₁,
        deriv (deriv (generalSol a f x₁ c₁ c₂)) x + a x * generalSol a f x₁ c₁ c₂ x = f x := by
  have haL := continuousOn_inLInfOn ha
  have hfL := continuousOn_inLInfOn hf
  have hx₁0 := le_of_lt hx₁
  let u := generalSol a f x₁ c₁ c₂
  let u' : ℝ → ℝ := fun t ↦
    c₁ * fundSol1Deriv a x₁ t + c₂ * fundSol2Deriv a x₁ t + partSolFDeriv a f x₁ t
  let u'' : ℝ → ℝ := fun t ↦ f t - a t * u t
  have hu_cont : ContinuousOn u (Icc 0 x₁) :=
    ((continuousOn_const.mul (continuousOn_fundSol1 hx₁0 haL hsmall)).add
      (continuousOn_const.mul (continuousOn_fundSol2 hx₁0 haL hsmall))).add
      (continuousOn_partSolF hx₁0 haL hfL hsmall)
  have hu''_cont : ContinuousOn u'' (Icc 0 x₁) := hf.sub (ha.mul hu_cont)
  have hu_d1 : ∀ x ∈ Icc 0 x₁, HasDerivWithinAt u (u' x) (Icc 0 x₁) x := by
    intro x hx
    have hc1 : HasDerivWithinAt (fun _ : ℝ ↦ c₁) 0 (Icc 0 x₁) x :=
      hasDerivWithinAt_const x (Icc 0 x₁) c₁
    have hc2 : HasDerivWithinAt (fun _ : ℝ ↦ c₂) 0 (Icc 0 x₁) x :=
      hasDerivWithinAt_const x (Icc 0 x₁) c₂
    have hd1 : HasDerivWithinAt (fun t ↦ c₁ * fundSol1 a x₁ t)
        (c₁ * fundSol1Deriv a x₁ x) (Icc 0 x₁) x := by
      convert hc1.mul (hasDerivWithinAt_fundSol1 hx₁0 haL hsmall hx) using 1
      ring
    have hd2 : HasDerivWithinAt (fun t ↦ c₂ * fundSol2 a x₁ t)
        (c₂ * fundSol2Deriv a x₁ x) (Icc 0 x₁) x := by
      convert hc2.mul (hasDerivWithinAt_fundSol2 hx₁0 haL hsmall hx) using 1
      ring
    exact (hd1.add hd2).add (hasDerivWithinAt_partSolF hx₁0 haL hfL hsmall hx)
  have hu'_d1 : ∀ x ∈ Icc 0 x₁, HasDerivWithinAt u' (u'' x) (Icc 0 x₁) x := by
    intro x hx
    have hcont1 : ContinuousOn (fun t ↦ a t * fundSol1 a x₁ t) (Icc 0 x₁) :=
      ha.mul (continuousOn_fundSol1 hx₁0 haL hsmall)
    have hcont2 : ContinuousOn (fun t ↦ a t * fundSol2 a x₁ t) (Icc 0 x₁) :=
      ha.mul (continuousOn_fundSol2 hx₁0 haL hsmall)
    have hcontF : ContinuousOn (fun t ↦ a t * partSolF a f x₁ t) (Icc 0 x₁) :=
      ha.mul (continuousOn_partSolF hx₁0 haL hfL hsmall)
    have hclamp : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 x₁) →
        HasDerivWithinAt (fun z ↦ ∫ t in z..x₁, g t) (-g x) (Icc 0 x₁) x := by
      intro g hg
      let ψ : ℝ → ℝ := fun t ↦ g (max 0 (min x₁ t))
      have hψ_cont : Continuous ψ := hg.comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        (fun t ↦ ⟨le_max_left 0 _, max_le hx₁0 (min_le_left x₁ t)⟩)
      have hd : HasDerivWithinAt (fun z ↦ -(∫ t in x₁..z, ψ t)) (-ψ x) (Icc 0 x₁) x :=
        ((hψ_cont.integral_hasStrictDerivAt x₁ x).hasDerivAt.hasDerivWithinAt (s := Icc 0 x₁)).neg
      have hψx : ψ x = g x := by simp [ψ, min_eq_right hx.2, max_eq_right hx.1]
      rw [hψx] at hd
      refine hd.congr (fun z hz ↦ ?_) ?_
      · rw [intervalIntegral.integral_symm x₁ z]
        congr 1
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_comm, uIcc_of_le hz.2] at ht
        have ht' : t ∈ Icc 0 x₁ := ⟨hz.1.trans ht.1, ht.2⟩
        simp [ψ, min_eq_right ht'.2, max_eq_right ht'.1]
      · rw [intervalIntegral.integral_symm x₁ x]
        congr 1
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_comm, uIcc_of_le hx.2] at ht
        have ht' : t ∈ Icc 0 x₁ := ⟨hx.1.trans ht.1, ht.2⟩
        simp [ψ, min_eq_right ht'.2, max_eq_right ht'.1]
    have hc1 : HasDerivWithinAt (fun _ : ℝ ↦ c₁) 0 (Icc 0 x₁) x :=
      hasDerivWithinAt_const x (Icc 0 x₁) c₁
    have hc2 : HasDerivWithinAt (fun _ : ℝ ↦ c₂) 0 (Icc 0 x₁) x :=
      hasDerivWithinAt_const x (Icc 0 x₁) c₂
    have hd1 : HasDerivWithinAt (fun t ↦ c₁ * fundSol1Deriv a x₁ t)
        (c₁ * -(a x * fundSol1 a x₁ x)) (Icc 0 x₁) x := by
      convert hc1.mul ((hclamp hcont1).const_add (1 : ℝ)) using 1
      · ext t; simp [Pi.mul_apply, fundSol1Deriv_def]
      · ring
    have hd2 : HasDerivWithinAt (fun t ↦ c₂ * fundSol2Deriv a x₁ t)
        (c₂ * -(a x * fundSol2 a x₁ x)) (Icc 0 x₁) x := by
      convert hc2.mul (hclamp hcont2) using 1
      · ext t; simp [Pi.mul_apply, fundSol2Deriv_def]
      · ring
    have hdF := (hclamp hf).neg.add (hclamp hcontF)
    have hsum := (hd1.add hd2).add hdF
    have heq : c₁ * -((a x) * fundSol1 a x₁ x) + c₂ * -((a x) * fundSol2 a x₁ x) +
        (-(-f x) + -((a x) * partSolF a f x₁ x)) = u'' x := by
      dsimp only [u'', u]
      rw [generalSol_def]
      ring
    rwa [heq] at hsum
  have hu'_c1 : ContDiffOn ℝ 1 u' (Icc 0 x₁) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hx₁)).mpr
      ⟨fun x hx ↦ (hu'_d1 x hx).differentiableWithinAt,
        hu''_cont.congr fun x hx ↦ (hu'_d1 x hx).derivWithin (uniqueDiffOn_Icc hx₁ x hx)⟩
  have hu_c2 : ContDiffOn ℝ 2 u (Icc 0 x₁) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hx₁)]
    exact ⟨fun x hx ↦ (hu_d1 x hx).differentiableWithinAt, by simp,
      hu'_c1.congr fun x hx ↦ (hu_d1 x hx).derivWithin (uniqueDiffOn_Icc hx₁ x hx)⟩
  refine ⟨hu_c2, fun x hx ↦ ?_⟩
  have h_eqOn_u' : EqOn (deriv u) u' (Ioo 0 x₁) := by
    intro y hy
    exact ((hu_d1 y ⟨hy.1.le, hy.2.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv
  have hd2_at : HasDerivAt (deriv u) (u'' x) x := by
    refine ((hu'_d1 x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq
      ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using h_eqOn_u' hy
  rw [hd2_at.deriv]
  dsimp only [u'', u]
  ring

/-! ### Intended-Domain Non-Vacuity & Formalization-Notes Counterexamples -/

/-- Non-vacuity benchmark on a non-degenerate variable/nonzero coefficient instance:
for `a(x) = 1`, `f(x) = 1`, `x₁ = 1`, `α = 1`, `β = 0`, we have `|a|₀ · x₁² = 1 < 2`,
`I₂(1) ≠ 0`, and `generalSol` solves Problem D. -/
theorem problemD_nonzero_coeff_example :
    ∃ a f : ℝ → ℝ, ∃ x₁ α β : ℝ,
      0 < x₁ ∧ InLInfOn x₁ a ∧ InLInfOn x₁ f ∧ SmallnessCond a x₁ ∧
      fundSol2 a x₁ x₁ ≠ 0 ∧
      IsProblemDSol a f x₁ α β (generalSol a f x₁ β α) := by
  have hsmall : SmallnessCond (fun _ ↦ 1) 1 := by
    rw [smallnessCond_def, essSupNormOn_def]
    have hle : eLpNormEssSup (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) ≤
        ENNReal.ofReal 1 :=
      eLpNormEssSup_le_of_ae_bound (C := (1 : ℝ)) (Eventually.of_forall fun _ ↦ by simp)
    rw [ENNReal.ofReal_one] at hle
    have hreal :
        (eLpNormEssSup (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc (0 : ℝ) 1))).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top hle
    nlinarith
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, 1, 1, 0, zero_lt_one,
    continuousOn_inLInfOn continuousOn_const,
    continuousOn_inLInfOn continuousOn_const, hsmall,
    fundSol2_end_ne_zero zero_le_one (continuousOn_inLInfOn continuousOn_const) hsmall,
    (problemD_solution_theorem zero_lt_one
      (continuousOn_inLInfOn continuousOn_const)
      (continuousOn_inLInfOn continuousOn_const) hsmall
      (fundSol2_end_ne_zero zero_le_one (continuousOn_inLInfOn continuousOn_const) hsmall)
      1 0).1⟩

/-- Formalization-note counterexample 1 (equations `(5)`–`(9)` and `(12)`,
`main.tex:111, 150, 178`): for `a = 0`, `f = 1`, `x₁ = 1`, the positive series
`+∑_{k=0}^∞ (B^k g)(x) = x - x² / 2` has second derivative `-1 ≠ 1 = f(x)`, whereas `partSolF`
has second derivative `1`. -/
theorem errata_sign_counterexample :
    let a : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 1
    let gPlus : ℝ → ℝ := fun x ↦ ∑' k : ℕ, iterIntOpB a 1 k (inhomTermG f 1) x
    (∀ x ∈ Icc (0 : ℝ) 1, gPlus x = x - x ^ 2 / 2) ∧
      deriv (deriv gPlus) (1 / 2) = -1 := by
  intro a f gPlus
  have hg : ∀ x : ℝ, inhomTermG f 1 x = x - x ^ 2 / 2 := by
    intro x
    rw [inhomTermG_def]
    simp_rw [f, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [integral_const_sub_id]
    ring
  have hB : ∀ k : ℕ, ∀ x : ℝ, iterIntOpB a 1 (k + 1) (inhomTermG f 1) x = 0 := by
    intro k x
    simp [iterIntOpB_succ, intOpB_def, a]
  have hgPlus_eq : ∀ x : ℝ, gPlus x = x - x ^ 2 / 2 := by
    intro x
    have hsum : Summable (fun k : ℕ ↦ iterIntOpB a 1 k (inhomTermG f 1) x) := by
      refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.notMem_singleton.mp hk)
      exact hB m x
    dsimp only [gPlus]
    rw [hsum.tsum_eq_zero_add, iterIntOpB_zero, hg x]
    have htail : ∑' k : ℕ, iterIntOpB a 1 (k + 1) (inhomTermG f 1) x = 0 := by
      simp [hB]
    linarith
  refine ⟨fun x _ ↦ hgPlus_eq x, ?_⟩
  have hfun : gPlus = fun x : ℝ ↦ x - x ^ 2 / 2 := funext hgPlus_eq
  rw [hfun]
  have hd1 : deriv (fun x : ℝ ↦ x - x ^ 2 / 2) = fun x : ℝ ↦ 1 - x := by
    ext x
    have h : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x := by
      convert (hasDerivAt_id x).sub (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2) using 1
      · ext t; simp [sq]
      · simp only [id]; ring
    exact h.deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1) (1 / 2) := by
    convert (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 / 2 : ℝ)) using 1
    · ext t; simp
    · simp
  exact hd2.deriv

/-- Formalization-note counterexample 2 (equation `(13)`, `main.tex:182`): for `a = 0` and
`x₁ = 2` (satisfying `|a|₀ · x₁² = 0 < 2`), `I₁(x) = x`, so at `x = 2` we have
`|I₁(2)| = 2 > 1 = 2 / (2 - |a|₀ · x₁²)`. -/
theorem errata_bound13_counterexample :
    let a : ℝ → ℝ := fun _ ↦ 0
    SmallnessCond a 2 ∧
      2 / (2 - essSupNormOn 2 a * (2 : ℝ) ^ 2) < |fundSol1 a 2 2| := by
  intro a
  have ha0 : essSupNormOn 2 a = 0 := by
    have h0 : eLpNormEssSup a (volume.restrict (Icc (0 : ℝ) 2)) = 0 :=
      eLpNormEssSup_eq_zero_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
    rw [essSupNormOn_def, h0]
    simp
  have hI1 : fundSol1 a 2 2 = 2 := by
    have hseq : ∀ k : ℕ, seqA a 2 (k + 1) 2 = 0 := by
      intro k
      cases k with
      | zero => simp [seqA_one, a]
      | succ k => simp [seqA_succ_succ, intOpB_def, a]
    simp [fundSol1_def, hseq]
  rw [smallnessCond_def, ha0, hI1]
  norm_num

/-- Formalization-note counterexample 3 (equations `(11)` and `(13)`, `main.tex:162–163, 183`):
for `a = 0` and `x₁ = 1`, `|a₁(0)| = 0` and
`|I₂(0)| = 1 = (2 + |a|₀ · x₁²) / (2 - |a|₀ · x₁²)`, refuting strict `<` on `[0, x₁]`. -/
theorem errata_strict_ineq_counterexample :
    let a : ℝ → ℝ := fun _ ↦ 0
    |seqA a 1 1 0| = (essSupNormOn 1 a ^ 1 * (1 : ℝ) ^ (2 * 1) / 2 ^ 1) * 0 ∧
      |fundSol2 a 1 0| =
        (2 + essSupNormOn 1 a * (1 : ℝ) ^ 2) / (2 - essSupNormOn 1 a * (1 : ℝ) ^ 2) := by
  intro a
  have ha0 : essSupNormOn 1 a = 0 := by
    have h0 : eLpNormEssSup a (volume.restrict (Icc (0 : ℝ) 1)) = 0 :=
      eLpNormEssSup_eq_zero_iff.mpr (Eventually.of_forall fun _ ↦ rfl)
    rw [essSupNormOn_def, h0]
    simp
  have ha1 : seqA a 1 1 0 = 0 := by simp [seqA_one, a]
  have hI2 : fundSol2 a 1 0 = 1 := (boundary_values_17 a 0 1).2.2.2.2.1
  rw [ha0, ha1, hI2]
  norm_num

end Papers.arxiv_1407_0537
