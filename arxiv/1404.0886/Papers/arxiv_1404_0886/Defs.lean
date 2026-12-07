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

public import PaperLib.Analysis.Prestarlike.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Multivalent Analytic Function Classes, Scaled Sălăgean Operators, and Neighborhoods

This module formalizes Section 1 (Introduction and Definitions) of Halit Orhan,
*$(\alpha,\beta,\lambda,\delta,m,\Omega)_p$-Neighborhood for some families of analytic and
multivalent functions* (`arXiv:1404.0886v2`), together with the holomorphic removable-singularity
quotient infrastructure and concrete multivalent benchmark functions on `Metric.ball (0 : ℂ) 1`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-1404.0886»`:

- `iteratedDslope`: iterated difference-quotient operator `(fun g ↦ dslope g 0)^[k]`,
  extending `z ↦ h z / z ^ k` holomorphically across `0` when the first `k` Taylor coefficients
  of `h` vanish, together with Taylor series, derivative recurrence
  `iteratedDslope_sub_one_deriv`, and maximum-modulus punctured-disk norm equivalence
  `forall_norm_iteratedDslope_lt_iff`.
- `IsMultivalentNormalized`, `IsMultivalentOn`: the normalized analytic power-series
  class $\mathcal{A}_p(n)$ on the open unit disk and geometric $p$-valence on a domain `U ⊆ ℂ`,
  with concrete witnesses `z ↦ z ^ p` and `cubicRationalWitness` (`z ^ 3 / (1 - z / 5)`).
- `taylorCoeffZero_iteratedDeriv`, `IsMultivalentNormalized.hasSum_iteratedDeriv`,
  `IsMultivalentNormalized.iteratedDeriv_eq`: Taylor series expansion of the $m$-th
  derivative $f^{(m)}$ on `Metric.ball (0 : ℂ) 1`.
- `salageanStep`, `salageanScaledOp`, `salageanComboOp`,
  `salageanFuncWeight`, `salageanDerivWeight`: the scaled Sălăgean differential
  operator $D^\Omega$ on $f^{(m)}$, the convex-combination differential operator $\mathcal{F}$,
  their explicit power-series weights, and convergent series expansions for $\mathcal{F}(f^{(m)})$
  and its removable-singularity quotients.
- `derivNeighborhood`, `funcNeighborhood`, `analyticPhaseNeighborhood`:
  the $(\alpha,\beta,\lambda,m,\delta,\Omega)_p\text{-}N(g)$,
  $(\alpha,\beta,\lambda,m,\delta,\Omega)_p\text{-}M(g)$, and $(\alpha,\delta)\text{-}N(g)$
  neighborhood sets, punctured-disk quotient characterizations, phase-difference norm identity
  `norm_exp_mul_I_sub_exp_mul_I`, and origin threshold bounds.

## Source correspondence

In `main.tex` (`arXiv:1404.0886v2`, Section 1):

- Lines 67–86, Eq. (1.1): `IsMultivalentNormalized`,
  `isMultivalentNormalized_one_one_iff`, `IsMultivalentNormalized.hasSum`,
  `IsMultivalentNormalized.eq_pow_add_tsum`, `isMultivalentNormalized_of_hasSum`,
  `IsMultivalentOn`, `isMultivalentNormalized_pow`, `isMultivalentOn_pow`,
  `cubicRationalWitness`, `isMultivalentNormalized_cubicRationalWitness`,
  `taylorCoeffZero_cubicRationalWitness`, `isMultivalentOn_cubicRationalWitness`,
  `not_isMultivalentNormalized_const_one`.
- Lines 88–115, Eq. (1.2): `taylorCoeffZero_iteratedDeriv`,
  `IsMultivalentNormalized.hasSum_iteratedDeriv`,
  `IsMultivalentNormalized.iteratedDeriv_eq`.
- Lines 137–163: `salageanStep`, `salageanScaledOp`,
  `differentiableOn_salageanScaledOp`,
  `IsMultivalentNormalized.hasSum_salageanScaledOp`,
  `IsMultivalentNormalized.salageanScaledOp_eq`.
- Lines 165–189, Eq. (1.3): `salageanComboOp`, `salageanFuncWeight`,
  `salageanFuncWeight_pos`, `salageanDerivWeight`,
  `salageanDerivWeight_eq_mul_salageanFuncWeight`, `salageanDerivWeight_pos`,
  `differentiableOn_salageanComboOp`, `differentiableOn_deriv_salageanComboOp`,
  `IsMultivalentNormalized.hasSum_salageanComboOp`,
  `IsMultivalentNormalized.salageanComboOp_eq`,
  `IsMultivalentNormalized.hasSum_iteratedDslope_salageanComboOp`,
  `IsMultivalentNormalized.hasSum_iteratedDslope_deriv_salageanComboOp`,
  `hasSum_phaseDiff_iteratedDslope_salageanComboOp`,
  `hasSum_phaseDiff_iteratedDslope_deriv_salageanComboOp`.
- Lines 191–216 & 558: `derivNeighborhood`, `funcNeighborhood`,
  `analyticPhaseNeighborhood`, `analyticPhaseNeighborhood_eq_derivNeighborhood`,
  `mem_derivNeighborhood_iff_div`, `mem_funcNeighborhood_iff_div`,
  `norm_exp_mul_I_sub_exp_mul_I`, `lt_delta_of_mem_derivNeighborhood`,
  `lt_delta_of_mem_funcNeighborhood`.
-/

public section

open Complex Filter Metric Polynomial Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_1404_0886

/-! ### Iterated removable-singularity quotient `iteratedDslope` -/

/-- The `k`-fold iterated difference quotient at the origin, `(fun g ↦ dslope g 0)^[k] h`,
providing the canonical analytic extension of `z ↦ h z / z ^ k` across `0` when the first `k`
Taylor coefficients of `h` at `0` vanish. -/
@[expose] noncomputable def iteratedDslope (k : ℕ) (h : ℂ → ℂ) : ℂ → ℂ :=
  (fun g ↦ dslope g 0)^[k] h

/-- Definitional unfolding of `iteratedDslope`. -/
theorem iteratedDslope_def (k : ℕ) (h : ℂ → ℂ) :
    iteratedDslope k h = (fun g ↦ dslope g 0)^[k] h := rfl

/-- Zero-fold `iteratedDslope` is the identity on functions. -/
@[scoped simp, scoped grind =]
theorem iteratedDslope_zero (h : ℂ → ℂ) : iteratedDslope 0 h = h := rfl

/-- Step recurrence `iteratedDslope (k + 1) h = dslope (iteratedDslope k h) 0`. -/
theorem iteratedDslope_succ (k : ℕ) (h : ℂ → ℂ) :
    iteratedDslope (k + 1) h = dslope (iteratedDslope k h) 0 :=
  Function.iterate_succ_apply' (fun g : ℂ → ℂ ↦ dslope g 0) k h

/-- If `h` is complex differentiable on `Metric.ball (0 : ℂ) 1`, then so is `iteratedDslope k h`
for every `k : ℕ`. -/
theorem differentiableOn_iteratedDslope (k : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    DifferentiableOn ℂ (iteratedDslope k h) (Metric.ball 0 1) := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [iteratedDslope_succ]
    exact (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr ih

private lemma iteratedDslope_bundle :
    ∀ (k : ℕ) {h : ℂ → ℂ}, DifferentiableOn ℂ h (Metric.ball 0 1) →
      (∀ j < k, taylorCoeffZero h j = 0) →
      (∀ z : ℂ, h z = z ^ k * iteratedDslope k h z) ∧
      (∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
        HasSum (fun r : ℕ ↦ taylorCoeffZero h (r + k) * z ^ r) (iteratedDslope k h z)) ∧
      (∀ r : ℕ, taylorCoeffZero (iteratedDslope k h) r = taylorCoeffZero h (r + k))
  | 0, h, hh, _ =>
    ⟨fun z ↦ by simp,
      fun hz ↦ by simpa using hasSum_taylorCoeffZero_mul_pow hh hz,
      fun r ↦ by simp⟩
  | k + 1, h, hh, hzero => by
    have hzero' : ∀ j < k, taylorCoeffZero h j = 0 :=
      fun j hj ↦ hzero j (Nat.lt_succ_of_lt hj)
    obtain ⟨heq_k, hsum_k, htc_k⟩ := iteratedDslope_bundle k hh hzero'
    have hk0 : iteratedDslope k h 0 = 0 := by
      rw [← taylorCoeffZero_zero (iteratedDslope k h), htc_k 0, zero_add]
      exact hzero k (Nat.lt_succ_self k)
    have hstep : ∀ z : ℂ, iteratedDslope k h z = z * iteratedDslope (k + 1) h z := fun z ↦ by
      have hs := sub_smul_dslope (iteratedDslope k h) 0 z
      rw [sub_zero, smul_eq_mul, hk0, sub_zero, ← iteratedDslope_succ] at hs
      exact hs.symm
    have heq_succ : ∀ z : ℂ, h z = z ^ (k + 1) * iteratedDslope (k + 1) h z := fun z ↦ by
      rw [heq_k z, hstep z, pow_succ, mul_assoc]
    have hsum_succ : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
        HasSum (fun r : ℕ ↦ taylorCoeffZero h (r + (k + 1)) * z ^ r)
          (iteratedDslope (k + 1) h z) := by
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0
        have hval : iteratedDslope (k + 1) h 0 = taylorCoeffZero h (k + 1) := by
          rw [iteratedDslope_succ, dslope_same, ← taylorCoeffZero_one (iteratedDslope k h),
            htc_k 1, add_comm]
        have h0sum : HasSum (fun r : ℕ ↦ taylorCoeffZero h (r + (k + 1)) * (0 : ℂ) ^ r)
            (taylorCoeffZero h (0 + (k + 1)) * (0 : ℂ) ^ 0) :=
          hasSum_single 0 fun r hr ↦ by simp [zero_pow hr]
        simpa [hval] using h0sum
      · have hs1 := (hasSum_nat_add_iff' 1).mpr (hsum_k hz)
        simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one,
          hzero k (Nat.lt_succ_self k), sub_zero] at hs1
        rw [hstep z] at hs1
        have hs2 := hs1.mul_left z⁻¹
        rw [inv_mul_cancel_left₀ hz0] at hs2
        refine hs2.congr_fun fun r ↦ ?_
        rw [pow_succ, show r + 1 + k = r + (k + 1) by omega]
        exact (calc z⁻¹ * (taylorCoeffZero h (r + (k + 1)) * (z ^ r * z))
            = taylorCoeffZero h (r + (k + 1)) * z ^ r * (z⁻¹ * z) := by ring
          _ = taylorCoeffZero h (r + (k + 1)) * z ^ r := by rw [inv_mul_cancel₀ hz0, mul_one]).symm
    exact ⟨heq_succ, hsum_succ,
      fun r ↦ taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hsum_succ hz) r⟩

/-- Factorization `h z = z ^ k * iteratedDslope k h z` when `h` is holomorphic on the open unit
disk and its first `k` Taylor coefficients at `0` vanish. -/
theorem eq_pow_mul_iteratedDslope {k : ℕ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hzero : ∀ j < k, taylorCoeffZero h j = 0)
    (z : ℂ) : h z = z ^ k * iteratedDslope k h z :=
  (iteratedDslope_bundle k hh hzero).1 z

/-- Away from the origin, `iteratedDslope k h z = h z / z ^ k` when `h` is holomorphic on the open
unit disk and its first `k` Taylor coefficients at `0` vanish. -/
theorem iteratedDslope_eq_div_pow {k : ℕ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hzero : ∀ j < k, taylorCoeffZero h j = 0)
    {z : ℂ} (hz : z ≠ 0) : iteratedDslope k h z = h z / z ^ k := by
  rw [eq_pow_mul_iteratedDslope hh hzero z, mul_div_cancel_left₀ _ (pow_ne_zero k hz)]

/-- Convergent Taylor series of `iteratedDslope k h` on `Metric.ball (0 : ℂ) 1` when the first `k`
Taylor coefficients of `h` at `0` vanish. -/
theorem hasSum_iteratedDslope_taylorCoeffZero {k : ℕ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hzero : ∀ j < k, taylorCoeffZero h j = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun r : ℕ ↦ taylorCoeffZero h (r + k) * z ^ r) (iteratedDslope k h z) :=
  (iteratedDslope_bundle k hh hzero).2.1 hz

/-- Taylor-coefficient shift `taylorCoeffZero (iteratedDslope k h) r = taylorCoeffZero h (r + k)`
for holomorphic `h` on `Metric.ball (0 : ℂ) 1` with vanishing first `k` Taylor coefficients. -/
theorem taylorCoeffZero_iteratedDslope {k : ℕ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hzero : ∀ j < k, taylorCoeffZero h j = 0)
    (r : ℕ) : taylorCoeffZero (iteratedDslope k h) r = taylorCoeffZero h (r + k) :=
  (iteratedDslope_bundle k hh hzero).2.2 r

/-- Value at the origin `iteratedDslope k h 0 = taylorCoeffZero h k` when `h` is holomorphic on
`Metric.ball (0 : ℂ) 1` and its first `k` Taylor coefficients at `0` vanish. -/
theorem iteratedDslope_apply_zero {k : ℕ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hzero : ∀ j < k, taylorCoeffZero h j = 0) :
    iteratedDslope k h 0 = taylorCoeffZero h k := by
  simpa using taylorCoeffZero_iteratedDslope hh hzero 0

/-- Equivalence between strict `δ`-boundedness of `iteratedDslope k h` on all of
`Metric.ball (0 : ℂ) 1` and strict `δ`-boundedness of the literal quotient `h z / z ^ k` on the
punctured open unit disk. -/
theorem forall_norm_iteratedDslope_lt_iff {k : ℕ} {h : ℂ → ℂ} {δ : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hzero : ∀ j < k, taylorCoeffZero h j = 0) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖iteratedDslope k h z‖ < δ) ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖h z / z ^ k‖ < δ) := by
  refine ⟨fun hlt z hz hzne ↦ ?_, fun hdiv z hz ↦ ?_⟩
  · rw [← iteratedDslope_eq_div_pow hh hzero hzne]
    exact hlt z hz
  · by_cases hzne : z = 0
    · subst hzne
      have hsub : closure (Metric.ball (0 : ℂ) (1 / 2)) ⊆ Metric.ball (0 : ℂ) 1 :=
        closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
      have hd : DiffContOnCl ℂ (iteratedDslope k h) (Metric.ball (0 : ℂ) (1 / 2)) :=
        ((differentiableOn_iteratedDslope k hh).mono hsub).diffContOnCl
      have hSne : (Metric.sphere (0 : ℂ) (1 / 2)).Nonempty := ⟨(2⁻¹ : ℂ), by simp⟩
      have hScont : ContinuousOn (fun w : ℂ ↦ ‖iteratedDslope k h w‖)
          (Metric.sphere (0 : ℂ) (1 / 2)) :=
        ((differentiableOn_iteratedDslope k hh).continuousOn.mono
          (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))).norm
      obtain ⟨w₀, hw₀S, hw₀max⟩ :=
        (isCompact_sphere (0 : ℂ) (1 / 2)).exists_isMaxOn hSne hScont
      have hfr : frontier (Metric.ball (0 : ℂ) (1 / 2)) = Metric.sphere (0 : ℂ) (1 / 2) :=
        frontier_ball (0 : ℂ) (by norm_num)
      have hle : ‖iteratedDslope k h 0‖ ≤ ‖iteratedDslope k h w₀‖ :=
        norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
          (fun w hw ↦ hw₀max (hfr ▸ hw)) (subset_closure (mem_ball_self (by norm_num)))
      have hw₀norm : ‖w₀‖ = 1 / 2 := by simpa using hw₀S
      have hw₀ball : w₀ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hw₀norm]; norm_num
      have hw₀ne : w₀ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hw₀norm; norm_num at hw₀norm
      calc ‖iteratedDslope k h 0‖
          ≤ ‖iteratedDslope k h w₀‖ := hle
        _ = ‖h w₀ / w₀ ^ k‖ := by rw [iteratedDslope_eq_div_pow hh hzero hw₀ne]
        _ < δ := hdiv w₀ hw₀ball hw₀ne
    · rw [iteratedDslope_eq_div_pow hh hzero hzne]
      exact hdiv z hz hzne

/-! ### Normalized multivalent analytic class $\mathcal{A}_p(n)$ and geometric $p$-valence -/

private def natAddEquivSubtypeGe (n : ℕ) : ℕ ≃ {k : ℕ // n ≤ k} where
  toFun r := ⟨r + n, Nat.le_add_left n r⟩
  invFun k := (k : ℕ) - n
  left_inv r := Nat.add_sub_cancel r n
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.2)

private lemma hasSum_subtype_tail_of_vanish {n : ℕ} (hn : 1 ≤ n) (q : ℕ) {u : ℕ → ℂ} {S : ℂ}
    (hfull : HasSum u S) (hvanish : ∀ j < q + n, j ≠ q → u j = 0) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦ u ((k : ℕ) + q)) (S - u q) := by
  have hs := (hasSum_nat_add_iff' (q + n)).mpr hfull
  have hfin : ∑ j ∈ Finset.range (q + n), u j = u q := by
    rw [Finset.sum_eq_single q]
    · intro j hj hne
      exact hvanish j (Finset.mem_range.mp hj) hne
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hfin] at hs
  refine (natAddEquivSubtypeGe n).hasSum_iff.mp ?_
  refine hs.congr_fun fun r ↦ ?_
  simp only [Function.comp_apply, natAddEquivSubtypeGe, Equiv.coe_fn_mk]
  rw [show r + n + q = r + (q + n) by omega]

private lemma taylorCoeffZero_congr_on_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (j : ℕ) :
    taylorCoeffZero f₁ j = taylorCoeffZero f₂ j := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def,
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq]

private lemma differentiableOn_ball_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun j : ℕ ↦ c j * z ^ j) (f z)) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := by
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact_mod_cast hρ
    have hlim : Tendsto (fun j : ℕ ↦ ‖c j * ((ρ : ℝ) : ℂ) ^ j‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun j ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨j, rfl⟩)
  have hfp : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [heball] at hy; rw [zero_add]
        exact (hsum y hy).congr_fun fun j ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  rw [← heball]
  exact hfp.analyticOnNhd.differentiableOn

/-- Normalized analytic power-series class $\mathcal{A}_p(n)$ on `Metric.ball (0 : ℂ) 1`:
functions `f` holomorphic on the open unit disk with `p`-th Taylor coefficient `1` and vanishing
`j`-th Taylor coefficients for all `j < p + n` with `j ≠ p`. -/
@[expose] def IsMultivalentNormalized (p n : ℕ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ taylorCoeffZero f p = 1 ∧
    ∀ j < p + n, j ≠ p → taylorCoeffZero f j = 0

/-- Definitional unfolding of `IsMultivalentNormalized`. -/
theorem isMultivalentNormalized_def {p n : ℕ} {f : ℂ → ℂ} :
    IsMultivalentNormalized p n f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ taylorCoeffZero f p = 1 ∧
        ∀ j < p + n, j ≠ p → taylorCoeffZero f j = 0 := Iff.rfl

/-- Simp characterization of `IsMultivalentNormalized`. -/
@[scoped simp, scoped grind =]
theorem isMultivalentNormalized_iff {p n : ℕ} {f : ℂ → ℂ} :
    IsMultivalentNormalized p n f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ taylorCoeffZero f p = 1 ∧
        ∀ j < p + n, j ≠ p → taylorCoeffZero f j = 0 := Iff.rfl

/-- Every function in `IsMultivalentNormalized p n` is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsMultivalentNormalized.differentiableOn {p n : ℕ} {f : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f) : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

/-- Every function in `IsMultivalentNormalized p n` has `p`-th Taylor coefficient `1`. -/
theorem IsMultivalentNormalized.taylorCoeffZero_self {p n : ℕ} {f : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f) : taylorCoeffZero f p = 1 := hf.2.1

/-- Every function in `IsMultivalentNormalized p n` has vanishing `j`-th Taylor
coefficient whenever `j < p + n` and `j ≠ p`. -/
theorem IsMultivalentNormalized.taylorCoeffZero_eq_zero {p n : ℕ} {f : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f) {j : ℕ} (hj : j < p + n) (hne : j ≠ p) :
    taylorCoeffZero f j = 0 := hf.2.2 j hj hne

/-- Membership in `IsMultivalentNormalized p n` is invariant under agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsMultivalentNormalized.congr {p n : ℕ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsMultivalentNormalized p n f₂ :=
  ⟨hf.differentiableOn.congr heq.symm,
    (taylorCoeffZero_congr_on_ball heq p).symm.trans hf.taylorCoeffZero_self,
    fun j hj hne ↦ (taylorCoeffZero_congr_on_ball heq j).symm.trans
      (hf.taylorCoeffZero_eq_zero hj hne)⟩

/-- For `p = 1` and `n = 1`, `IsMultivalentNormalized 1 1` coincides with the standard
normalized analytic class `Complex.IsNormalizedAnalytic`. -/
theorem isMultivalentNormalized_one_one_iff {f : ℂ → ℂ} :
    IsMultivalentNormalized 1 1 f ↔ IsNormalizedAnalytic f := by
  rw [isMultivalentNormalized_iff, isNormalizedAnalytic_iff]
  refine ⟨fun ⟨hd, h1, h0⟩ ↦ ⟨hd, ?_, ?_⟩, fun ⟨hd, h0, h1⟩ ↦ ⟨hd, ?_, ?_⟩⟩
  · simpa using h0 0 (by omega) (by omega)
  · simpa using h1
  · simpa using h1
  · intro j hj hne
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using h0

/-- Convergent tail series `HasSum` for `f z - z ^ p` on `Metric.ball (0 : ℂ) 1` when `1 ≤ n`
and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.hasSum {p n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦ taylorCoeffZero f ((k : ℕ) + p) * z ^ ((k : ℕ) + p))
      (f z - z ^ p) := by
  have h := hasSum_subtype_tail_of_vanish hn p
    (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz) fun j hj hne ↦ by
      rw [hf.taylorCoeffZero_eq_zero hj hne, zero_mul]
  simpa [hf.taylorCoeffZero_self] using h

/-- Power-series representation `f z = z ^ p + ∑' k : {k : ℕ // n ≤ k}, a_{k+p} z^{k+p}` on
`Metric.ball (0 : ℂ) 1` when `1 ≤ n` and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.eq_pow_add_tsum {p n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsMultivalentNormalized p n f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f z = z ^ p +
      ∑' k : {k : ℕ // n ≤ k}, taylorCoeffZero f ((k : ℕ) + p) * z ^ ((k : ℕ) + p) := by
  rw [(hf.hasSum hn hz).tsum_eq]
  ring

/-- Series constructor for `IsMultivalentNormalized`: if `1 ≤ n` and `f z - z ^ p` has
convergent series `∑_{k ≥ n} a (k + p) z ^ (k + p)` at every `z ∈ Metric.ball (0 : ℂ) 1`, then
`IsMultivalentNormalized p n f` holds and `taylorCoeffZero f (k + p) = a (k + p)` for all `k ≥ n`.
-/
theorem isMultivalentNormalized_of_hasSum {p n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : {k : ℕ // n ≤ k} ↦ a ((k : ℕ) + p) * z ^ ((k : ℕ) + p)) (f z - z ^ p)) :
    IsMultivalentNormalized p n f ∧ ∀ k ≥ n, taylorCoeffZero f (k + p) = a (k + p) := by
  let c : ℕ → ℂ := fun j ↦ if j = p then 1 else if p + n ≤ j then a j else 0
  have hc_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun j : ℕ ↦ c j * z ^ j) (f z) := by
    intro z hz
    have htail : HasSum (fun r : ℕ ↦ c (r + (p + n)) * z ^ (r + (p + n))) (f z - z ^ p) := by
      have hs := (natAddEquivSubtypeGe n).hasSum_iff.mpr (hsum z hz)
      refine hs.congr_fun fun r ↦ ?_
      have hidx : r + (p + n) = r + n + p := by omega
      have hne : r + n + p ≠ p := by omega
      have hle : p + n ≤ r + n + p := by omega
      simp only [Function.comp_apply, natAddEquivSubtypeGe, Equiv.coe_fn_mk, c, hidx, hne,
        ↓reduceIte, hle]
    have hfin : ∑ j ∈ Finset.range (p + n), c j * z ^ j = z ^ p := by
      rw [Finset.sum_eq_single p]
      · simp [c]
      · intro j hj hne
        have hnotle : ¬ (p + n ≤ j) := not_le.mpr (Finset.mem_range.mp hj)
        simp [c, hne, hnotle]
      · intro hp_mem
        exact absurd (Finset.mem_range.mpr (by omega)) hp_mem
    have hfull := (hasSum_nat_add_iff' (p + n)).mp (by rw [hfin]; exact htail)
    simpa using hfull
  have htc : ∀ j : ℕ, taylorCoeffZero f j = c j :=
    fun j ↦ taylorCoeffZero_eq_of_hasSum_on_ball hc_sum j
  refine ⟨⟨differentiableOn_ball_of_hasSum hc_sum, ?_, ?_⟩, fun k hk ↦ ?_⟩
  · simp [htc p, c]
  · intro j hj hne
    have hnotle : ¬ (p + n ≤ j) := not_le.mpr hj
    simp [htc j, c, hne, hnotle]
  · have hk0 : k ≠ 0 := by omega
    have hle : p + n ≤ k + p := by omega
    simp [htc (k + p), c, hk0, hle]

/-- Geometric `p`-valence of a holomorphic function `f` on `U ⊆ ℂ`: `f` is complex differentiable
on `U` and every fiber `f ⁻¹' {w} ∩ U` has finite subsets of cardinality at most `p`. -/
@[expose] def IsMultivalentOn (p : ℕ) (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧
    ∀ w : ℂ, ∀ S : Finset ℂ, (S : Set ℂ) ⊆ U → (∀ z ∈ S, f z = w) → S.card ≤ p

/-- Definitional unfolding of `IsMultivalentOn`. -/
theorem isMultivalentOn_def {p : ℕ} {U : Set ℂ} {f : ℂ → ℂ} :
    IsMultivalentOn p U f ↔
      DifferentiableOn ℂ f U ∧
        ∀ w : ℂ, ∀ S : Finset ℂ, (S : Set ℂ) ⊆ U → (∀ z ∈ S, f z = w) → S.card ≤ p := Iff.rfl

/-- Simp characterization of `IsMultivalentOn`. -/
@[scoped simp, scoped grind =]
theorem isMultivalentOn_iff {p : ℕ} {U : Set ℂ} {f : ℂ → ℂ} :
    IsMultivalentOn p U f ↔
      DifferentiableOn ℂ f U ∧
        ∀ w : ℂ, ∀ S : Finset ℂ, (S : Set ℂ) ⊆ U → (∀ z ∈ S, f z = w) → S.card ≤ p := Iff.rfl

private lemma finset_card_le_natDegree_of_eval_eq_zero {P : ℂ[X]} (hP : P ≠ 0) {S : Finset ℂ}
    (hroot : ∀ z ∈ S, P.eval z = 0) : S.card ≤ P.natDegree := by
  classical
  have hsub : S ⊆ P.roots.toFinset := fun z hz ↦ by
    rw [Multiset.mem_toFinset, mem_roots hP]
    exact hroot z hz
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le P.roots).trans P.card_roots')

/-- The monomial `z ↦ z ^ p` belongs to `IsMultivalentNormalized p n` for every `p, n : ℕ`.
-/
theorem isMultivalentNormalized_pow (p n : ℕ) :
    IsMultivalentNormalized p n (fun z : ℂ ↦ z ^ p) := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ (if j = p then (1 : ℂ) else 0) * z ^ j) (z ^ p) := fun z _ ↦ by
    simpa using (hasSum_single p fun j hj ↦ by simp [hj] :
      HasSum (fun j : ℕ ↦ (if j = p then (1 : ℂ) else 0) * z ^ j)
        ((if p = p then (1 : ℂ) else 0) * z ^ p))
  have htc : ∀ j : ℕ, taylorCoeffZero (fun z : ℂ ↦ z ^ p) j = if j = p then 1 else 0 :=
    fun j ↦ taylorCoeffZero_eq_of_hasSum_on_ball hsum j
  exact ⟨differentiableOn_id.pow p, by simp [htc p], fun j _ hne ↦ by simp [htc j, hne]⟩

/-- The monomial `z ↦ z ^ p` is geometrically `p`-valent on `Metric.ball (0 : ℂ) 1` for `1 ≤ p`. -/
theorem isMultivalentOn_pow {p : ℕ} (hp : 1 ≤ p) :
    IsMultivalentOn p (Metric.ball 0 1) (fun z : ℂ ↦ z ^ p) := by
  refine ⟨differentiableOn_id.pow p, fun w S _ hSw ↦ ?_⟩
  let P : ℂ[X] := X ^ p - C w
  have hPne : P ≠ 0 := X_pow_sub_C_ne_zero hp w
  have hdeg : P.natDegree ≤ p :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact (finset_card_le_natDegree_of_eval_eq_zero hPne fun z hz ↦ by
    simp [P, hSw z hz]).trans hdeg

/-- Concrete non-monomial `3`-valent normalized rational witness `z ↦ z ^ 3 / (1 - z / 5)`. -/
@[expose] noncomputable def cubicRationalWitness (z : ℂ) : ℂ := z ^ 3 / (1 - z / 5)

/-- Definitional unfolding of `cubicRationalWitness`. -/
theorem cubicRationalWitness_def :
    cubicRationalWitness = fun z : ℂ ↦ z ^ 3 / (1 - z / 5) := rfl

/-- Evaluation of `cubicRationalWitness`. -/
@[scoped simp, scoped grind =]
theorem cubicRationalWitness_apply (z : ℂ) :
    cubicRationalWitness z = z ^ 3 / (1 - z / 5) := rfl

private lemma hasSum_cubicRationalWitness {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : {k : ℕ // 1 ≤ k} ↦ ((5 : ℂ)⁻¹) ^ (k : ℕ) * z ^ ((k : ℕ) + 3))
      (cubicRationalWitness z - z ^ 3) := by
  have hznorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hdiv_lt : ‖z / 5‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hw : z / 5 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hdiv_lt
  have hden_ne : 1 - z / 5 ≠ 0 := by
    intro h0
    have hdiv1 : z / 5 = 1 := (sub_eq_zero.mp h0).symm
    rw [hdiv1, norm_one] at hdiv_lt
    exact lt_irrefl 1 hdiv_lt
  have hmul := (hasSum_ruscheweyhKernel 1 hw).mul_left (z ^ 3)
  have hrhs : z ^ 3 * ruscheweyhKernel 1 (z / 5) = cubicRationalWitness z - z ^ 3 := by
    rw [ruscheweyhKernel_apply, ofReal_one, cpow_neg_one, cubicRationalWitness_apply,
       ← div_eq_mul_inv, div_sub' hden_ne, mul_div_assoc',
      show z ^ 3 * (z / 5) = z ^ 3 - (1 - z / 5) * z ^ 3 by
        rw [div_eq_mul_inv]; generalize (5 : ℂ)⁻¹ = c; ring]
  rw [hrhs] at hmul
  refine (natAddEquivSubtypeGe 1).hasSum_iff.mp ?_
  refine hmul.congr_fun fun r ↦ ?_
  simp only [Function.comp_apply, natAddEquivSubtypeGe, Equiv.coe_fn_mk]
  rw [ascPochhammer_eval_one,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), ofReal_one, one_mul,
    pow_add z (r + 1) 3, div_eq_mul_inv, mul_pow, mul_comm (z ^ (r + 1)) (z ^ 3), ← mul_assoc,
    mul_comm (((5 : ℂ)⁻¹) ^ (r + 1)) (z ^ 3), mul_assoc,
    mul_comm (((5 : ℂ)⁻¹) ^ (r + 1)) (z ^ (r + 1))]

/-- `cubicRationalWitness` belongs to `IsMultivalentNormalized 3 1`. -/
theorem isMultivalentNormalized_cubicRationalWitness :
    IsMultivalentNormalized 3 1 cubicRationalWitness :=
  (isMultivalentNormalized_of_hasSum (le_refl 1) (a := fun m ↦ ((5 : ℂ)⁻¹) ^ (m - 3))
    fun _ hz ↦ (hasSum_cubicRationalWitness hz).congr_fun fun k ↦ by simp).1

/-- For `1 ≤ k`, the `(k + 3)`-th Taylor coefficient of `cubicRationalWitness` at `0` is
`5⁻ᵏ`. -/
theorem taylorCoeffZero_cubicRationalWitness {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeffZero cubicRationalWitness (k + 3) = ((5 : ℂ)⁻¹) ^ k := by
  have h := (isMultivalentNormalized_of_hasSum (le_refl 1) (a := fun m ↦ ((5 : ℂ)⁻¹) ^ (m - 3))
    fun _ hz ↦ (hasSum_cubicRationalWitness hz).congr_fun fun j ↦ by simp).2 k hk
  simpa using h

/-- `cubicRationalWitness` is geometrically `3`-valent on `Metric.ball (0 : ℂ) 1`. -/
theorem isMultivalentOn_cubicRationalWitness :
    IsMultivalentOn 3 (Metric.ball 0 1) cubicRationalWitness := by
  refine ⟨isMultivalentNormalized_cubicRationalWitness.differentiableOn, fun w S hSU hSw ↦ ?_⟩
  let P : ℂ[X] := X ^ 3 + C (w / 5) * X - C w
  have hcoeff3 : P.coeff 3 = 1 := by simp [P]
  have hPne : P ≠ 0 := fun h0 ↦ by simp [h0] at hcoeff3
  have hdeg : P.natDegree ≤ 3 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  refine (finset_card_le_natDegree_of_eval_eq_zero hPne fun z hz ↦ ?_).trans hdeg
  have hznorm : ‖z‖ < 1 := mem_ball_zero_iff.mp (hSU hz)
  have hdiv_lt : ‖z / 5‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hden_ne : 1 - z / 5 ≠ 0 := by
    intro h0
    have hdiv1 : z / 5 = 1 := (sub_eq_zero.mp h0).symm
    rw [hdiv1, norm_one] at hdiv_lt
    exact lt_irrefl 1 hdiv_lt
  have hval := hSw z hz
  rw [cubicRationalWitness_apply, div_eq_iff hden_ne] at hval
  simp only [P, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  rw [hval, div_eq_mul_inv, div_eq_mul_inv]
  generalize (5 : ℂ)⁻¹ = c
  ring

/-- Negative benchmark: for `1 ≤ p`, the constant function `1` does not belong to
`IsMultivalentNormalized p n`. -/
theorem not_isMultivalentNormalized_const_one {p n : ℕ} (hp : 1 ≤ p) :
    ¬ IsMultivalentNormalized p n (fun _ : ℂ ↦ (1 : ℂ)) := by
  intro hf
  have htc := hf.taylorCoeffZero_self
  have hp0 : p ≠ 0 := by omega
  simp [taylorCoeffZero_def, iteratedDeriv_const, hp0] at htc

/-! ### Iterated derivatives of normalized multivalent functions -/

private lemma differentiableOn_iteratedDeriv_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (m : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball 0 1) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv isOpen_ball

private lemma taylorCoeffZero_iteratedDeriv_uncond (f : ℂ → ℂ) (m r : ℕ) :
    taylorCoeffZero (iteratedDeriv m f) r =
      ((r + m).factorial : ℂ) / (r.factorial : ℂ) * taylorCoeffZero f (r + m) := by
  have hiter : iteratedDeriv r (iteratedDeriv m f) = iteratedDeriv (r + m) f := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
  rw [taylorCoeffZero_def, taylorCoeffZero_def, hiter]
  have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hrmf : ((r + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + m))
  field_simp [hrf, hrmf]

private lemma taylorCoeffZero_deriv_uncond (h : ℂ → ℂ) (j : ℕ) :
    taylorCoeffZero (deriv h) j = ((j + 1 : ℕ) : ℂ) * taylorCoeffZero h (j + 1) := by
  have h := taylorCoeffZero_iteratedDeriv_uncond h 1 j
  rw [iteratedDeriv_one, Nat.factorial_succ, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))] at h
  exact h

/-- Differential recurrence for `iteratedDslope` on `Metric.ball (0 : ℂ) 1`: when `1 ≤ k`,
`h` is holomorphic on `Metric.ball (0 : ℂ) 1`, and its first `k` Taylor coefficients vanish,
`iteratedDslope (k - 1) (deriv h) z = k * iteratedDslope k h z + z * deriv (iteratedDslope k h) z`.
-/
theorem iteratedDslope_sub_one_deriv {k : ℕ} (hk : 1 ≤ k) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hzero : ∀ j < k, taylorCoeffZero h j = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDslope (k - 1) (deriv h) z =
      (k : ℂ) * iteratedDslope k h z + z * deriv (iteratedDslope k h) z := by
  have hzero_d : ∀ j < k - 1, taylorCoeffZero (deriv h) j = 0 := fun j hj ↦ by
    rw [taylorCoeffZero_deriv_uncond, hzero (j + 1) (by omega), mul_zero]
  have hL := hasSum_iteratedDslope_taylorCoeffZero (hh.deriv isOpen_ball) hzero_d hz
  have hQ := hasSum_iteratedDslope_taylorCoeffZero hh hzero hz
  have hdQ := hasSum_taylorCoeffZero_mul_pow
    ((differentiableOn_iteratedDslope k hh).deriv isOpen_ball) hz
  let term : ℕ → ℂ := fun r ↦ (r : ℂ) * taylorCoeffZero h (r + k) * z ^ r
  have hshift : HasSum (fun s : ℕ ↦ term (s + 1)) (z * deriv (iteratedDslope k h) z) := by
    refine (hdQ.mul_left z).congr_fun fun s ↦ ?_
    simp only [term]
    rw [taylorCoeffZero_deriv_uncond, taylorCoeffZero_iteratedDslope hh hzero (s + 1), pow_succ]
    push_cast
    ring
  have hzdQ : HasSum term (z * deriv (iteratedDslope k h) z) := by
    simpa [term] using (hasSum_nat_add_iff (f := term) 1).mp hshift
  refine hL.unique (((hQ.mul_left (k : ℂ)).add hzdQ).congr_fun fun r ↦ ?_)
  simp only [term]
  rw [taylorCoeffZero_deriv_uncond, show r + (k - 1) + 1 = r + k by omega]
  push_cast
  ring

private lemma hasSum_iteratedDeriv_on_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (m : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun r : ℕ ↦ ((r + m).factorial : ℂ) / (r.factorial : ℂ) *
      taylorCoeffZero f (r + m) * z ^ r) (iteratedDeriv m f z) :=
  (hasSum_taylorCoeffZero_mul_pow (differentiableOn_iteratedDeriv_ball hf m) hz).congr_fun
    fun r ↦ by rw [taylorCoeffZero_iteratedDeriv_uncond]

/-- For `f` complex differentiable on `Metric.ball (0 : ℂ) 1`, the `r`-th Taylor coefficient of
`iteratedDeriv m f` at `0` equals `((r + m)! / r!) * taylorCoeffZero f (r + m)`. -/
theorem taylorCoeffZero_iteratedDeriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (m r : ℕ) :
    taylorCoeffZero (iteratedDeriv m f) r =
      ((r + m).factorial : ℂ) / (r.factorial : ℂ) * taylorCoeffZero f (r + m) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_iteratedDeriv_on_ball hf m hz) r

/-- Convergent tail series for `iteratedDeriv m f z - (p! / (p - m)!) * z ^ (p - m)` on
`Metric.ball (0 : ℂ) 1` when `1 ≤ n`, `m < p`, and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.hasSum_iteratedDeriv {p n m : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦
        (((k : ℕ) + p).factorial : ℂ) / (((k : ℕ) + p - m).factorial : ℂ) *
          taylorCoeffZero f ((k : ℕ) + p) * z ^ ((k : ℕ) + p - m))
      (iteratedDeriv m f z - (p.factorial : ℂ) / ((p - m).factorial : ℂ) * z ^ (p - m)) := by
  have h := hasSum_subtype_tail_of_vanish hn (p - m)
    (hasSum_iteratedDeriv_on_ball hf.differentiableOn m hz) fun r hr hne ↦ by
      rw [hf.taylorCoeffZero_eq_zero (by omega) (by omega), mul_zero, zero_mul]
  rw [Nat.sub_add_cancel (Nat.le_of_lt hmp), hf.taylorCoeffZero_self, mul_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show (k : ℕ) + (p - m) = (k : ℕ) + p - m by omega,
    show (k : ℕ) + p - m + m = (k : ℕ) + p by omega]

/-- Explicit `tsum` expansion of `iteratedDeriv m f z` on `Metric.ball (0 : ℂ) 1` when `1 ≤ n`,
`m < p`, and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.iteratedDeriv_eq {p n m : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv m f z = (p.factorial : ℂ) / ((p - m).factorial : ℂ) * z ^ (p - m) +
      ∑' k : {k : ℕ // n ≤ k},
        (((k : ℕ) + p).factorial : ℂ) / (((k : ℕ) + p - m).factorial : ℂ) *
          taylorCoeffZero f ((k : ℕ) + p) * z ^ ((k : ℕ) + p - m) := by
  rw [(hf.hasSum_iteratedDeriv hn hmp hz).tsum_eq]
  ring

/-! ### Scaled Sălăgean operator $D^\Omega$ and convex-combination operator $\mathcal{F}$ -/

/-- Single step of the `q`-scaled Sălăgean differential operator, `z ↦ (z / q) * deriv h z`. -/
@[expose] noncomputable def salageanStep (q : ℕ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  z / (q : ℂ) * deriv h z

/-- Definitional unfolding of `salageanStep`. -/
theorem salageanStep_def (q : ℕ) (h : ℂ → ℂ) :
    salageanStep q h = fun z ↦ z / (q : ℂ) * deriv h z := rfl

/-- Evaluation of `salageanStep`. -/
@[scoped simp, scoped grind =]
theorem salageanStep_apply (q : ℕ) (h : ℂ → ℂ) (z : ℂ) :
    salageanStep q h z = z / (q : ℂ) * deriv h z := rfl

/-- The `Ω`-fold `q`-scaled Sălăgean differential operator `(salageanStep q)^[Ω] h`. -/
@[expose] noncomputable def salageanScaledOp (q Ω : ℕ) (h : ℂ → ℂ) : ℂ → ℂ :=
  (salageanStep q)^[Ω] h

/-- Definitional unfolding of `salageanScaledOp`. -/
theorem salageanScaledOp_def (q Ω : ℕ) (h : ℂ → ℂ) :
    salageanScaledOp q Ω h = (salageanStep q)^[Ω] h := rfl

/-- Zero-order scaled Sălăgean operator `salageanScaledOp q 0 h = h`. -/
@[scoped simp, scoped grind =]
theorem salageanScaledOp_zero (q : ℕ) (h : ℂ → ℂ) : salageanScaledOp q 0 h = h := rfl

/-- Recurrence `salageanScaledOp q (Ω + 1) h = salageanStep q (salageanScaledOp q Ω h)`. -/
theorem salageanScaledOp_succ (q Ω : ℕ) (h : ℂ → ℂ) :
    salageanScaledOp q (Ω + 1) h = salageanStep q (salageanScaledOp q Ω h) :=
  Function.iterate_succ_apply' (salageanStep q) Ω h

/-- Combined differential operator $\mathcal{F}(f^{(m)})(z) = (1 - \lambda) D^\Omega f^{(m)}(z) +
\frac{\lambda z}{p - m} (D^\Omega f^{(m)}(z))'$, with scaling index $q = p - m$. -/
@[expose] noncomputable def salageanComboOp (p m Ω : ℕ) (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 - (lam : ℂ)) * salageanScaledOp (p - m) Ω (iteratedDeriv m f) z +
    (lam : ℂ) * z / ((p - m : ℕ) : ℂ) *
      deriv (salageanScaledOp (p - m) Ω (iteratedDeriv m f)) z

/-- Definitional unfolding of `salageanComboOp`. -/
theorem salageanComboOp_def (p m Ω : ℕ) (lam : ℝ) (f : ℂ → ℂ) :
    salageanComboOp p m Ω lam f = fun z ↦
      (1 - (lam : ℂ)) * salageanScaledOp (p - m) Ω (iteratedDeriv m f) z +
        (lam : ℂ) * z / ((p - m : ℕ) : ℂ) *
          deriv (salageanScaledOp (p - m) Ω (iteratedDeriv m f)) z := rfl

/-- Evaluation of `salageanComboOp`. -/
@[scoped simp, scoped grind =]
theorem salageanComboOp_apply (p m Ω : ℕ) (lam : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    salageanComboOp p m Ω lam f z =
      (1 - (lam : ℂ)) * salageanScaledOp (p - m) Ω (iteratedDeriv m f) z +
        (lam : ℂ) * z / ((p - m : ℕ) : ℂ) *
          deriv (salageanScaledOp (p - m) Ω (iteratedDeriv m f)) z := rfl

/-- Real series-coefficient weight
$\frac{(k+p-m)^\Omega (k+p)! (1 + \lambda k (p-m)^{-1})}{(p-m)^\Omega (k+p-m)!}$ of
`salageanComboOp`. -/
@[expose] noncomputable def salageanFuncWeight (p m Ω : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  (((k + p - m : ℕ) : ℝ) ^ Ω * ((k + p).factorial : ℝ) *
    (1 + lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹)) /
    ((((p - m : ℕ) : ℝ) ^ Ω) * ((k + p - m).factorial : ℝ))

/-- Definitional unfolding of `salageanFuncWeight`. -/
theorem salageanFuncWeight_def (p m Ω : ℕ) (lam : ℝ) :
    salageanFuncWeight p m Ω lam = fun k ↦
      (((k + p - m : ℕ) : ℝ) ^ Ω * ((k + p).factorial : ℝ) *
        (1 + lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹)) /
        ((((p - m : ℕ) : ℝ) ^ Ω) * ((k + p - m).factorial : ℝ)) := rfl

/-- Evaluation of `salageanFuncWeight`. -/
@[scoped simp, scoped grind =]
theorem salageanFuncWeight_apply (p m Ω : ℕ) (lam : ℝ) (k : ℕ) :
    salageanFuncWeight p m Ω lam k =
      (((k + p - m : ℕ) : ℝ) ^ Ω * ((k + p).factorial : ℝ) *
        (1 + lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹)) /
        ((((p - m : ℕ) : ℝ) ^ Ω) * ((k + p - m).factorial : ℝ)) := rfl

/-- Strict positivity of `salageanFuncWeight p m Ω lam k` for `m < p` and `0 ≤ lam`. -/
theorem salageanFuncWeight_pos {p m Ω : ℕ} {lam : ℝ} (hmp : m < p) (hlam : 0 ≤ lam) (k : ℕ) :
    0 < salageanFuncWeight p m Ω lam k := by
  rw [salageanFuncWeight_apply]
  have hpm : (0 : ℝ) < ((p - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpm : (0 : ℝ) < ((k + p - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac1 : (0 : ℝ) < ((k + p).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac2 : (0 : ℝ) < ((k + p - m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlin : 0 < 1 + lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹ := by positivity
  positivity

/-- Real series-coefficient weight
$\frac{(k+p-m)^{\Omega+1} (k+p)! (1 + \lambda k (p-m)^{-1})}{(p-m)^\Omega (k+p-m)!}$ of
`deriv (salageanComboOp p m Ω lam f)`. -/
@[expose] noncomputable def salageanDerivWeight (p m Ω : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  (((k + p - m : ℕ) : ℝ) ^ (Ω + 1) * ((k + p).factorial : ℝ) *
    (1 + lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹)) /
    ((((p - m : ℕ) : ℝ) ^ Ω) * ((k + p - m).factorial : ℝ))

/-- Definitional unfolding of `salageanDerivWeight`. -/
theorem salageanDerivWeight_def (p m Ω : ℕ) (lam : ℝ) :
    salageanDerivWeight p m Ω lam = fun k ↦
      (((k + p - m : ℕ) : ℝ) ^ (Ω + 1) * ((k + p).factorial : ℝ) *
        (1 + lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹)) /
        ((((p - m : ℕ) : ℝ) ^ Ω) * ((k + p - m).factorial : ℝ)) := rfl

/-- Evaluation of `salageanDerivWeight`. -/
@[scoped simp, scoped grind =]
theorem salageanDerivWeight_apply (p m Ω : ℕ) (lam : ℝ) (k : ℕ) :
    salageanDerivWeight p m Ω lam k =
      (((k + p - m : ℕ) : ℝ) ^ (Ω + 1) * ((k + p).factorial : ℝ) *
        (1 + lam * (k : ℝ) * ((p - m : ℕ) : ℝ)⁻¹)) /
        ((((p - m : ℕ) : ℝ) ^ Ω) * ((k + p - m).factorial : ℝ)) := rfl

/-- Algebraic relation
`salageanDerivWeight p m Ω lam k = (k + p - m) * salageanFuncWeight p m Ω lam k`. -/
theorem salageanDerivWeight_eq_mul_salageanFuncWeight (p m Ω : ℕ) (lam : ℝ) (k : ℕ) :
    salageanDerivWeight p m Ω lam k =
      ((k + p - m : ℕ) : ℝ) * salageanFuncWeight p m Ω lam k := by
  rw [salageanDerivWeight_apply, salageanFuncWeight_apply, pow_succ']
  ring

/-- Strict positivity of `salageanDerivWeight p m Ω lam k` for `m < p` and `0 ≤ lam`. -/
theorem salageanDerivWeight_pos {p m Ω : ℕ} {lam : ℝ} (hmp : m < p) (hlam : 0 ≤ lam) (k : ℕ) :
    0 < salageanDerivWeight p m Ω lam k := by
  rw [salageanDerivWeight_eq_mul_salageanFuncWeight]
  have hkpm : (0 : ℝ) < ((k + p - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos hkpm (salageanFuncWeight_pos hmp hlam k)

private lemma differentiableOn_salageanStep (q : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    DifferentiableOn ℂ (salageanStep q h) (Metric.ball 0 1) :=
  (differentiableOn_id.div_const (q : ℂ)).mul (hh.deriv isOpen_ball)

/-- `salageanScaledOp q Ω` preserves complex differentiability on `Metric.ball (0 : ℂ) 1`.
-/
theorem differentiableOn_salageanScaledOp (q Ω : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    DifferentiableOn ℂ (salageanScaledOp q Ω h) (Metric.ball 0 1) := by
  induction Ω with
  | zero => exact hh
  | succ Ω ih =>
    rw [salageanScaledOp_succ]
    exact differentiableOn_salageanStep q ih

/-- `salageanComboOp p m Ω lam` maps holomorphic functions on `Metric.ball (0 : ℂ) 1` to
holomorphic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_salageanComboOp (p m Ω : ℕ) (lam : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (salageanComboOp p m Ω lam f) (Metric.ball 0 1) := by
  have hS := differentiableOn_salageanScaledOp (p - m) Ω
    (differentiableOn_iteratedDeriv_ball hf m)
  refine ((differentiableOn_const (1 - (lam : ℂ))).mul hS).add ?_
  exact (((differentiableOn_const (lam : ℂ)).mul differentiableOn_id).div_const
    ((p - m : ℕ) : ℂ)).mul (hS.deriv isOpen_ball)

/-- `deriv (salageanComboOp p m Ω lam f)` is complex differentiable on `Metric.ball (0 : ℂ) 1`
whenever `f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_deriv_salageanComboOp (p m Ω : ℕ) (lam : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (deriv (salageanComboOp p m Ω lam f)) (Metric.ball 0 1) :=
  (differentiableOn_salageanComboOp p m Ω lam hf).deriv isOpen_ball

private lemma taylorCoeffZero_salageanStep (q : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (j : ℕ) :
    taylorCoeffZero (salageanStep q h) j = (j : ℂ) / (q : ℂ) * taylorCoeffZero h j := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun r : ℕ ↦ ((r : ℂ) / (q : ℂ) * taylorCoeffZero h r) * z ^ r)
        (salageanStep q h z) := by
    intro z hz
    let g : ℕ → ℂ := fun r ↦ ((r : ℂ) / (q : ℂ) * taylorCoeffZero h r) * z ^ r
    have hd := hasSum_taylorCoeffZero_mul_pow (hh.deriv isOpen_ball) hz
    have hmul : HasSum (fun r : ℕ ↦ g (r + 1)) (salageanStep q h z) := by
      rw [salageanStep_apply]
      refine (hd.mul_left (z / (q : ℂ))).congr_fun fun r ↦ ?_
      simp only [g]
      rw [taylorCoeffZero_deriv_uncond, pow_succ]
      push_cast
      ring
    simpa [g] using (hasSum_nat_add_iff (f := g) 1).mp hmul
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum j

private lemma taylorCoeffZero_salageanScaledOp (q Ω : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (j : ℕ) :
    taylorCoeffZero (salageanScaledOp q Ω h) j =
      ((j : ℂ) / (q : ℂ)) ^ Ω * taylorCoeffZero h j := by
  induction Ω with
  | zero => simp
  | succ Ω ih =>
    rw [salageanScaledOp_succ,
      taylorCoeffZero_salageanStep q (differentiableOn_salageanScaledOp q Ω hh) j, ih, pow_succ']
    ring

private lemma taylorCoeffZero_linearComb {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) (c₁ c₂ : ℂ) (j : ℕ) :
    taylorCoeffZero (fun z ↦ c₁ * f₁ z + c₂ * f₂ z) j =
      c₁ * taylorCoeffZero f₁ j + c₂ * taylorCoeffZero f₂ j := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun r ↦ c₁ * taylorCoeffZero f₁ r + c₂ * taylorCoeffZero f₂ r) (fun z hz ↦ ?_) j
  exact (((hasSum_taylorCoeffZero_mul_pow hf₁ hz).mul_left c₁).add
    ((hasSum_taylorCoeffZero_mul_pow hf₂ hz).mul_left c₂)).congr_fun fun r ↦ by ring

private lemma taylorCoeffZero_salageanComboOp_all (p m Ω : ℕ) (lam : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (j : ℕ) :
    taylorCoeffZero (salageanComboOp p m Ω lam f) j =
      (1 - (lam : ℂ) + (lam : ℂ) * ((j : ℂ) / ((p - m : ℕ) : ℂ))) *
        (((j : ℂ) / ((p - m : ℕ) : ℂ)) ^ Ω *
          (((j + m).factorial : ℂ) / (j.factorial : ℂ) * taylorCoeffZero f (j + m))) := by
  let H := salageanScaledOp (p - m) Ω (iteratedDeriv m f)
  have hH : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    differentiableOn_salageanScaledOp (p - m) Ω (differentiableOn_iteratedDeriv_ball hf m)
  have heq : salageanComboOp p m Ω lam f =
      fun z ↦ (1 - (lam : ℂ)) * H z + (lam : ℂ) * salageanStep (p - m) H z := by
    ext z
    simp only [salageanComboOp_apply, salageanStep_apply, H]
    ring
  rw [heq, taylorCoeffZero_linearComb hH (differentiableOn_salageanStep (p - m) hH),
    taylorCoeffZero_salageanStep (p - m) hH j,
    taylorCoeffZero_salageanScaledOp (p - m) Ω (differentiableOn_iteratedDeriv_ball hf m) j,
    taylorCoeffZero_iteratedDeriv_uncond]
  ring

private lemma taylorCoeffZero_salageanComboOp_shift {p m : ℕ} (hmp : m < p) (Ω : ℕ) (lam : ℝ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (salageanComboOp p m Ω lam f) (k + p - m) =
      (salageanFuncWeight p m Ω lam k : ℂ) * taylorCoeffZero f (k + p) := by
  have hkpm_add : k + p - m + m = k + p := by omega
  have hkpm_cast : ((k + p - m : ℕ) : ℂ) = (k : ℂ) + ((p - m : ℕ) : ℂ) := by
    exact_mod_cast (show k + p - m = k + (p - m) by omega)
  have hpm_ne : ((p - m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (((k + p - m).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [taylorCoeffZero_salageanComboOp_all p m Ω lam hf (k + p - m), hkpm_add,
    salageanFuncWeight_apply]
  push_cast
  rw [div_pow]
  field_simp [hpm_ne, hfac_ne]
  rw [hkpm_cast]
  ring

private lemma taylorCoeffZero_deriv_salageanComboOp_shift {p m : ℕ} (hmp : m < p) (Ω : ℕ)
    (lam : ℝ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (deriv (salageanComboOp p m Ω lam f)) (k + (p - m - 1)) =
      (salageanDerivWeight p m Ω lam k : ℂ) * taylorCoeffZero f (k + p) := by
  have hidx : k + (p - m - 1) + 1 = k + p - m := by omega
  rw [taylorCoeffZero_deriv_uncond, hidx, taylorCoeffZero_salageanComboOp_shift hmp Ω lam hf k,
    salageanDerivWeight_eq_mul_salageanFuncWeight]
  push_cast
  ring

private lemma salageanFuncWeight_zero {p m : ℕ} (hmp : m < p) (Ω : ℕ) (lam : ℝ) :
    salageanFuncWeight p m Ω lam 0 = (p.factorial : ℝ) / ((p - m).factorial : ℝ) := by
  have hpm_ne : ((p - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (((p - m).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [salageanFuncWeight_apply]
  simp only [zero_add, Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_one]
  field_simp [hpm_ne, hfac_ne]

private lemma salageanDerivWeight_zero {p m : ℕ} (hmp : m < p) (Ω : ℕ) (lam : ℝ) :
    salageanDerivWeight p m Ω lam 0 = (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) := by
  rw [salageanDerivWeight_eq_mul_salageanFuncWeight, salageanFuncWeight_zero hmp Ω lam]
  simp only [zero_add]
  have hsucc : p - m = (p - m - 1) + 1 := by omega
  have hpm_ne : ((p - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (((p - m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : ((p - m).factorial : ℝ) = ((p - m : ℕ) : ℝ) * ((p - m - 1).factorial : ℝ) := by
    conv_lhs => rw [hsucc, Nat.factorial_succ]
    rw [← hsucc]
    push_cast
    rfl
  rw [hfac]
  field_simp [hpm_ne, hfac_ne]

private lemma taylorCoeffZero_salageanComboOp_eq_zero_lt {p n : ℕ} (m Ω : ℕ) (lam : ℝ)
    {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) {j : ℕ} (hj : j < p - m) :
    taylorCoeffZero (salageanComboOp p m Ω lam f) j = 0 := by
  have hjm_lt : j + m < p + n := by omega
  have hjm_ne : j + m ≠ p := by omega
  rw [taylorCoeffZero_salageanComboOp_all p m Ω lam hf.differentiableOn j,
    hf.taylorCoeffZero_eq_zero hjm_lt hjm_ne]
  ring

private lemma taylorCoeffZero_deriv_salageanComboOp_eq_zero_lt {p n : ℕ} (m Ω : ℕ) (lam : ℝ)
    {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) {j : ℕ} (hj : j < p - m - 1) :
    taylorCoeffZero (deriv (salageanComboOp p m Ω lam f)) j = 0 := by
  rw [taylorCoeffZero_deriv_uncond,
    taylorCoeffZero_salageanComboOp_eq_zero_lt m Ω lam hf (by omega), mul_zero]

/-- Convergent tail series for `salageanScaledOp (p - m) Ω (iteratedDeriv m f) z -
(p! / (p - m)!) * z ^ (p - m)` on `Metric.ball (0 : ℂ) 1` when `1 ≤ n`, `m < p`, and
`IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.hasSum_salageanScaledOp {p n m : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    (Ω : ℕ) {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦
        ((((k : ℕ) + p - m : ℕ) : ℂ) ^ Ω * (((k : ℕ) + p).factorial : ℂ)) /
          ((((p - m : ℕ) : ℂ) ^ Ω) * (((k : ℕ) + p - m).factorial : ℂ)) *
          taylorCoeffZero f ((k : ℕ) + p) * z ^ ((k : ℕ) + p - m))
      (salageanScaledOp (p - m) Ω (iteratedDeriv m f) z -
        (p.factorial : ℂ) / ((p - m).factorial : ℂ) * z ^ (p - m)) := by
  have hdiff_m := differentiableOn_iteratedDeriv_ball hf.differentiableOn m
  have hpm_ne : ((p - m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := hasSum_subtype_tail_of_vanish hn (p - m)
    (hasSum_taylorCoeffZero_mul_pow (differentiableOn_salageanScaledOp (p - m) Ω hdiff_m) hz)
    fun j hj hne ↦ by
      rw [taylorCoeffZero_salageanScaledOp (p - m) Ω hdiff_m j,
        taylorCoeffZero_iteratedDeriv_uncond, hf.taylorCoeffZero_eq_zero (by omega) (by omega)]
      ring
  rw [taylorCoeffZero_salageanScaledOp (p - m) Ω hdiff_m (p - m), div_self hpm_ne, one_pow,
    one_mul, taylorCoeffZero_iteratedDeriv_uncond, Nat.sub_add_cancel (Nat.le_of_lt hmp),
    hf.taylorCoeffZero_self, mul_one] at h
  refine h.congr_fun fun k ↦ ?_
  have h1 : (k : ℕ) + (p - m) = (k : ℕ) + p - m := by omega
  have h2 : (k : ℕ) + p - m + m = (k : ℕ) + p := by omega
  have hfac_ne : (((((k : ℕ) + p - m).factorial : ℕ) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h1, taylorCoeffZero_salageanScaledOp (p - m) Ω hdiff_m ((k : ℕ) + p - m),
    taylorCoeffZero_iteratedDeriv_uncond, h2, div_pow]
  field_simp [hpm_ne, hfac_ne]

/-- Explicit `tsum` expansion of `salageanScaledOp (p - m) Ω (iteratedDeriv m f) z` on
`Metric.ball (0 : ℂ) 1` when `1 ≤ n`, `m < p`, and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.salageanScaledOp_eq {p n m : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    (Ω : ℕ) {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    salageanScaledOp (p - m) Ω (iteratedDeriv m f) z =
      (p.factorial : ℂ) / ((p - m).factorial : ℂ) * z ^ (p - m) +
        ∑' k : {k : ℕ // n ≤ k},
          ((((k : ℕ) + p - m : ℕ) : ℂ) ^ Ω * (((k : ℕ) + p).factorial : ℂ)) /
            ((((p - m : ℕ) : ℂ) ^ Ω) * (((k : ℕ) + p - m).factorial : ℂ)) *
            taylorCoeffZero f ((k : ℕ) + p) * z ^ ((k : ℕ) + p - m) := by
  rw [(hf.hasSum_salageanScaledOp hn hmp Ω hz).tsum_eq]
  ring

/-- Convergent tail series for `salageanComboOp p m Ω lam f z - (p! / (p - m)!) * z ^ (p - m)` on
`Metric.ball (0 : ℂ) 1` when `1 ≤ n`, `m < p`, and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.hasSum_salageanComboOp {p n m : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    (Ω : ℕ) (lam : ℝ) {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦
        (salageanFuncWeight p m Ω lam (k : ℕ) : ℂ) *
          taylorCoeffZero f ((k : ℕ) + p) * z ^ ((k : ℕ) + p - m))
      (salageanComboOp p m Ω lam f z -
        (p.factorial : ℂ) / ((p - m).factorial : ℂ) * z ^ (p - m)) := by
  have h := hasSum_subtype_tail_of_vanish hn (p - m)
    (hasSum_taylorCoeffZero_mul_pow
      (differentiableOn_salageanComboOp p m Ω lam hf.differentiableOn) hz)
    fun j hj hne ↦ by
      rw [taylorCoeffZero_salageanComboOp_all p m Ω lam hf.differentiableOn j,
        hf.taylorCoeffZero_eq_zero (by omega) (by omega)]
      ring
  have h0 := taylorCoeffZero_salageanComboOp_shift hmp Ω lam hf.differentiableOn 0
  simp only [zero_add, salageanFuncWeight_zero hmp Ω lam, ofReal_div, ofReal_natCast,
    hf.taylorCoeffZero_self, mul_one] at h0
  rw [h0] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show (k : ℕ) + (p - m) = (k : ℕ) + p - m by omega,
    taylorCoeffZero_salageanComboOp_shift hmp Ω lam hf.differentiableOn (k : ℕ)]

/-- Explicit `tsum` expansion of `salageanComboOp p m Ω lam f z` on `Metric.ball (0 : ℂ) 1` when
`1 ≤ n`, `m < p`, and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.salageanComboOp_eq {p n m : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    (Ω : ℕ) (lam : ℝ) {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    salageanComboOp p m Ω lam f z =
      (p.factorial : ℂ) / ((p - m).factorial : ℂ) * z ^ (p - m) +
        ∑' k : {k : ℕ // n ≤ k},
          (salageanFuncWeight p m Ω lam (k : ℕ) : ℂ) *
            taylorCoeffZero f ((k : ℕ) + p) * z ^ ((k : ℕ) + p - m) := by
  rw [(hf.hasSum_salageanComboOp hn hmp Ω lam hz).tsum_eq]
  ring

/-- Value at `0` of the analytic quotient `iteratedDslope (p - m) (salageanComboOp p m Ω lam f)`
when `m < p` and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.iteratedDslope_salageanComboOp_zero {p n m : ℕ} (hmp : m < p)
    (Ω : ℕ) (lam : ℝ) {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) :
    iteratedDslope (p - m) (salageanComboOp p m Ω lam f) 0 =
      (p.factorial : ℂ) / ((p - m).factorial : ℂ) := by
  rw [iteratedDslope_apply_zero (differentiableOn_salageanComboOp p m Ω lam hf.differentiableOn)
    (fun j hj ↦ taylorCoeffZero_salageanComboOp_eq_zero_lt m Ω lam hf hj)]
  have h0 := taylorCoeffZero_salageanComboOp_shift hmp Ω lam hf.differentiableOn 0
  rw [zero_add, salageanFuncWeight_zero hmp Ω lam, ofReal_div, ofReal_natCast,
    hf.taylorCoeffZero_self, mul_one] at h0
  exact h0

/-- Value at `0` of the analytic quotient
`iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f))` when `m < p` and
`IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.iteratedDslope_deriv_salageanComboOp_zero {p n m : ℕ}
    (hmp : m < p) (Ω : ℕ) (lam : ℝ) {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f) :
    iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) 0 =
      (p.factorial : ℂ) / ((p - m - 1).factorial : ℂ) := by
  rw [iteratedDslope_apply_zero
    (differentiableOn_deriv_salageanComboOp p m Ω lam hf.differentiableOn)
    (fun j hj ↦ taylorCoeffZero_deriv_salageanComboOp_eq_zero_lt m Ω lam hf hj)]
  have h0 := taylorCoeffZero_deriv_salageanComboOp_shift hmp Ω lam hf.differentiableOn 0
  simp only [zero_add, salageanDerivWeight_zero hmp Ω lam, ofReal_div, ofReal_natCast,
    hf.taylorCoeffZero_self, mul_one] at h0
  exact h0

/-- Convergent power-series expansion on `Metric.ball (0 : ℂ) 1` for the analytic quotient
`iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z - p! / (p - m)!` when `1 ≤ n`, `m < p`,
and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.hasSum_iteratedDslope_salageanComboOp {p n m : ℕ}
    (hn : 1 ≤ n) (hmp : m < p) (Ω : ℕ) (lam : ℝ) {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦
        (salageanFuncWeight p m Ω lam (k : ℕ) : ℂ) *
          taylorCoeffZero f ((k : ℕ) + p) * z ^ (k : ℕ))
      (iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
        (p.factorial : ℂ) / ((p - m).factorial : ℂ)) := by
  have h := hasSum_subtype_tail_of_vanish hn 0
    (hasSum_iteratedDslope_taylorCoeffZero
      (differentiableOn_salageanComboOp p m Ω lam hf.differentiableOn)
      (fun j hj ↦ taylorCoeffZero_salageanComboOp_eq_zero_lt m Ω lam hf hj) hz)
    fun r hr hr0 ↦ by
      rw [show r + (p - m) = r + p - m by omega,
        taylorCoeffZero_salageanComboOp_shift hmp Ω lam hf.differentiableOn r,
        hf.taylorCoeffZero_eq_zero (by omega) (by omega), mul_zero, zero_mul]
  have h0 := taylorCoeffZero_salageanComboOp_shift hmp Ω lam hf.differentiableOn 0
  simp only [zero_add, pow_zero, mul_one] at h h0
  rw [h0, salageanFuncWeight_zero hmp Ω lam, ofReal_div, ofReal_natCast,
    hf.taylorCoeffZero_self, mul_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [add_zero, show (k : ℕ) + (p - m) = (k : ℕ) + p - m by omega,
    taylorCoeffZero_salageanComboOp_shift hmp Ω lam hf.differentiableOn (k : ℕ)]

/-- Convergent power-series expansion on `Metric.ball (0 : ℂ) 1` for the analytic derivative
quotient `iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z - p! / (p - m - 1)!`
when `1 ≤ n`, `m < p`, and `IsMultivalentNormalized p n f`. -/
theorem IsMultivalentNormalized.hasSum_iteratedDslope_deriv_salageanComboOp {p n m : ℕ}
    (hn : 1 ≤ n) (hmp : m < p) (Ω : ℕ) (lam : ℝ) {f : ℂ → ℂ} (hf : IsMultivalentNormalized p n f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦
        (salageanDerivWeight p m Ω lam (k : ℕ) : ℂ) *
          taylorCoeffZero f ((k : ℕ) + p) * z ^ (k : ℕ))
      (iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
        (p.factorial : ℂ) / ((p - m - 1).factorial : ℂ)) := by
  have h := hasSum_subtype_tail_of_vanish hn 0
    (hasSum_iteratedDslope_taylorCoeffZero
      (differentiableOn_deriv_salageanComboOp p m Ω lam hf.differentiableOn)
      (fun j hj ↦ taylorCoeffZero_deriv_salageanComboOp_eq_zero_lt m Ω lam hf hj) hz)
    fun r hr hr0 ↦ by
      rw [taylorCoeffZero_deriv_salageanComboOp_shift hmp Ω lam hf.differentiableOn r,
        hf.taylorCoeffZero_eq_zero (by omega) (by omega), mul_zero, zero_mul]
  have h0 := taylorCoeffZero_deriv_salageanComboOp_shift hmp Ω lam hf.differentiableOn 0
  simp only [zero_add, pow_zero, mul_one] at h h0
  rw [h0, salageanDerivWeight_zero hmp Ω lam, ofReal_div, ofReal_natCast,
    hf.taylorCoeffZero_self, mul_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [add_zero, taylorCoeffZero_deriv_salageanComboOp_shift hmp Ω lam hf.differentiableOn (k : ℕ)]

/-- Phase-weighted difference series on `Metric.ball (0 : ℂ) 1` for
`exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z` when `1 ≤ n`, `m < p`, and
`f, g ∈ IsMultivalentNormalized p n`. -/
theorem hasSum_phaseDiff_iteratedDslope_salageanComboOp {p n m : ℕ} (hn : 1 ≤ n) (hmp : m < p)
    (Ω : ℕ) (lam α β : ℝ) {f g : ℂ → ℂ} (hf : IsMultivalentNormalized p n f)
    (hg : IsMultivalentNormalized p n g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦
        (salageanFuncWeight p m Ω lam (k : ℕ) : ℂ) *
          (exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
            exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)) * z ^ (k : ℕ))
      (exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
        exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z -
        (p.factorial : ℂ) / ((p - m).factorial : ℂ) * (exp (α * I) - exp (β * I))) := by
  have h1 := (hf.hasSum_iteratedDslope_salageanComboOp hn hmp Ω lam hz).mul_left (exp (α * I))
  have h2 := (hg.hasSum_iteratedDslope_salageanComboOp hn hmp Ω lam hz).mul_left (exp (β * I))
  convert h1.sub h2 using 1
  · ext k; ring
  · ring

/-- Phase-weighted difference series on `Metric.ball (0 : ℂ) 1` for
`exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z` when `1 ≤ n`,
`m < p`, and `f, g ∈ IsMultivalentNormalized p n`. -/
theorem hasSum_phaseDiff_iteratedDslope_deriv_salageanComboOp {p n m : ℕ} (hn : 1 ≤ n)
    (hmp : m < p) (Ω : ℕ) (lam α β : ℝ) {f g : ℂ → ℂ} (hf : IsMultivalentNormalized p n f)
    (hg : IsMultivalentNormalized p n g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : {k : ℕ // n ≤ k} ↦
        (salageanDerivWeight p m Ω lam (k : ℕ) : ℂ) *
          (exp (α * I) * taylorCoeffZero f ((k : ℕ) + p) -
            exp (β * I) * taylorCoeffZero g ((k : ℕ) + p)) * z ^ (k : ℕ))
      (exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
        exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z -
        (p.factorial : ℂ) / ((p - m - 1).factorial : ℂ) * (exp (α * I) - exp (β * I))) := by
  have h1 :=
    (hf.hasSum_iteratedDslope_deriv_salageanComboOp hn hmp Ω lam hz).mul_left (exp (α * I))
  have h2 :=
    (hg.hasSum_iteratedDslope_deriv_salageanComboOp hn hmp Ω lam hz).mul_left (exp (β * I))
  convert h1.sub h2 using 1
  · ext k; ring
  · ring

/-! ### Neighborhood sets $N(g)$, $M(g)$, and $(\alpha, \delta)\text{-}N(g)$ -/

/-- The $(\alpha,\beta,\lambda,m,\delta,\Omega)_p\text{-}N(g)$ derivative-quotient neighborhood of
`g` in `IsMultivalentNormalized p n`. -/
@[expose] def derivNeighborhood (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {f | IsMultivalentNormalized p n f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
    ‖exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
      exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z‖ < δ}

/-- Definitional unfolding of `derivNeighborhood`. -/
theorem derivNeighborhood_def (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) :
    derivNeighborhood p n m Ω lam α β δ g =
      {f | IsMultivalentNormalized p n f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
          exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z‖ < δ} :=
  rfl

/-- Membership characterization for `derivNeighborhood`. -/
@[scoped simp, scoped grind =]
theorem mem_derivNeighborhood_iff {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ} :
    f ∈ derivNeighborhood p n m Ω lam α β δ g ↔
      IsMultivalentNormalized p n f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
          exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z‖ < δ :=
  Iff.rfl

/-- The $(\alpha,\beta,\lambda,m,\delta,\Omega)_p\text{-}M(g)$ function-quotient neighborhood of
`g` in `IsMultivalentNormalized p n`. -/
@[expose] def funcNeighborhood (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {f | IsMultivalentNormalized p n f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
    ‖exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
      exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z‖ < δ}

/-- Definitional unfolding of `funcNeighborhood`. -/
theorem funcNeighborhood_def (p n m Ω : ℕ) (lam α β δ : ℝ) (g : ℂ → ℂ) :
    funcNeighborhood p n m Ω lam α β δ g =
      {f | IsMultivalentNormalized p n f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
          exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z‖ < δ} := rfl

/-- Membership characterization for `funcNeighborhood`. -/
@[scoped simp, scoped grind =]
theorem mem_funcNeighborhood_iff {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ} :
    f ∈ funcNeighborhood p n m Ω lam α β δ g ↔
      IsMultivalentNormalized p n f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
          exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z‖ < δ := Iff.rfl

/-- The $(\alpha, \delta)\text{-}N(g)$ phase-shifted derivative neighborhood in the normalized
analytic class `Complex.IsNormalizedAnalytic`. -/
@[expose] def analyticPhaseNeighborhood (α δ : ℝ) (g : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {f | IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
    ‖deriv f z - exp (α * I) * deriv g z‖ < δ}

/-- Definitional unfolding of `analyticPhaseNeighborhood`. -/
theorem analyticPhaseNeighborhood_def (α δ : ℝ) (g : ℂ → ℂ) :
    analyticPhaseNeighborhood α δ g =
      {f | IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv f z - exp (α * I) * deriv g z‖ < δ} := rfl

/-- Membership characterization for `analyticPhaseNeighborhood`. -/
@[scoped simp, scoped grind =]
theorem mem_analyticPhaseNeighborhood_iff {α δ : ℝ} {g f : ℂ → ℂ} :
    f ∈ analyticPhaseNeighborhood α δ g ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv f z - exp (α * I) * deriv g z‖ < δ := Iff.rfl

/-- Specialization identity `analyticPhaseNeighborhood α δ g = derivNeighborhood 1 1 0 0 0 0 α δ g`.
-/
theorem analyticPhaseNeighborhood_eq_derivNeighborhood (α δ : ℝ) (g : ℂ → ℂ) :
    analyticPhaseNeighborhood α δ g = derivNeighborhood 1 1 0 0 0 0 α δ g := by
  have hcombo : ∀ h : ℂ → ℂ, salageanComboOp 1 0 0 0 h = h := fun h ↦ by
    ext z
    simp [salageanComboOp_apply]
  ext f
  simp only [mem_analyticPhaseNeighborhood_iff, mem_derivNeighborhood_iff,
    isMultivalentNormalized_one_one_iff, Nat.sub_zero, Nat.sub_self, iteratedDslope_zero, hcombo,
    ofReal_zero, zero_mul, exp_zero, one_mul]

private lemma iteratedDslope_phaseSub_eq {k : ℕ} {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (hz₁ : ∀ j < k, taylorCoeffZero f₁ j = 0)
    (hz₂ : ∀ j < k, taylorCoeffZero f₂ j = 0)
    (c₁ c₂ : ℂ) :
    (DifferentiableOn ℂ (fun w ↦ c₁ * f₁ w - c₂ * f₂ w) (Metric.ball 0 1) ∧
      ∀ j < k, taylorCoeffZero (fun w ↦ c₁ * f₁ w - c₂ * f₂ w) j = 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDslope k (fun w ↦ c₁ * f₁ w - c₂ * f₂ w) z =
          c₁ * iteratedDslope k f₁ z - c₂ * iteratedDslope k f₂ z := by
  have hdiff : DifferentiableOn ℂ (fun w ↦ c₁ * f₁ w - c₂ * f₂ w) (Metric.ball 0 1) :=
    ((differentiableOn_const c₁).mul hf₁).sub ((differentiableOn_const c₂).mul hf₂)
  have htc : ∀ j : ℕ, taylorCoeffZero (fun w ↦ c₁ * f₁ w - c₂ * f₂ w) j =
      c₁ * taylorCoeffZero f₁ j - c₂ * taylorCoeffZero f₂ j := fun j ↦ by
    have heq : (fun w ↦ c₁ * f₁ w - c₂ * f₂ w) = (fun w ↦ c₁ * f₁ w + (-c₂) * f₂ w) := by
      ext w; ring
    rw [heq, taylorCoeffZero_linearComb hf₁ hf₂ c₁ (-c₂) j]
    ring
  have hzero : ∀ j < k, taylorCoeffZero (fun w ↦ c₁ * f₁ w - c₂ * f₂ w) j = 0 := fun j hj ↦ by
    rw [htc j, hz₁ j hj, hz₂ j hj]
    ring
  refine ⟨⟨hdiff, hzero⟩, fun z hz ↦ ?_⟩
  have hL := hasSum_iteratedDslope_taylorCoeffZero hdiff hzero hz
  have hR1 := (hasSum_iteratedDslope_taylorCoeffZero hf₁ hz₁ hz).mul_left c₁
  have hR2 := (hasSum_iteratedDslope_taylorCoeffZero hf₂ hz₂ hz).mul_left c₂
  exact hL.unique ((hR1.sub hR2).congr_fun fun r ↦ by rw [htc (r + k)]; ring)

/-- Punctured-disk quotient characterization of `derivNeighborhood` when
`IsMultivalentNormalized p n g`. -/
theorem mem_derivNeighborhood_iff_div {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ}
    (hg : IsMultivalentNormalized p n g) :
    f ∈ derivNeighborhood p n m Ω lam α β δ g ↔
      IsMultivalentNormalized p n f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        ‖exp (α * I) * deriv (salageanComboOp p m Ω lam f) z / z ^ (p - m - 1) -
          exp (β * I) * deriv (salageanComboOp p m Ω lam g) z / z ^ (p - m - 1)‖ < δ := by
  rw [mem_derivNeighborhood_iff]
  refine and_congr_right fun hf ↦ ?_
  obtain ⟨⟨hdiff, hzero⟩, heq⟩ := iteratedDslope_phaseSub_eq (k := p - m - 1)
    (differentiableOn_deriv_salageanComboOp p m Ω lam hf.differentiableOn)
    (differentiableOn_deriv_salageanComboOp p m Ω lam hg.differentiableOn)
    (fun j hj ↦ taylorCoeffZero_deriv_salageanComboOp_eq_zero_lt m Ω lam hf hj)
    (fun j hj ↦ taylorCoeffZero_deriv_salageanComboOp_eq_zero_lt m Ω lam hg hj)
    (exp (α * I)) (exp (β * I))
  have hconv : (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖exp (α * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam f)) z -
        exp (β * I) * iteratedDslope (p - m - 1) (deriv (salageanComboOp p m Ω lam g)) z‖ < δ) ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖iteratedDslope (p - m - 1)
          (fun w ↦ exp (α * I) * deriv (salageanComboOp p m Ω lam f) w -
            exp (β * I) * deriv (salageanComboOp p m Ω lam g) w) z‖ < δ) :=
    forall₂_congr fun z hz ↦ by rw [heq z hz]
  rw [hconv, forall_norm_iteratedDslope_lt_iff hdiff hzero]
  refine forall₂_congr fun z _ ↦ forall_congr' fun _ ↦ ?_
  rw [sub_div]

/-- Punctured-disk quotient characterization of `funcNeighborhood` when
`IsMultivalentNormalized p n g`. -/
theorem mem_funcNeighborhood_iff_div {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ}
    (hg : IsMultivalentNormalized p n g) :
    f ∈ funcNeighborhood p n m Ω lam α β δ g ↔
      IsMultivalentNormalized p n f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        ‖exp (α * I) * salageanComboOp p m Ω lam f z / z ^ (p - m) -
          exp (β * I) * salageanComboOp p m Ω lam g z / z ^ (p - m)‖ < δ := by
  rw [mem_funcNeighborhood_iff]
  refine and_congr_right fun hf ↦ ?_
  obtain ⟨⟨hdiff, hzero⟩, heq⟩ := iteratedDslope_phaseSub_eq (k := p - m)
    (differentiableOn_salageanComboOp p m Ω lam hf.differentiableOn)
    (differentiableOn_salageanComboOp p m Ω lam hg.differentiableOn)
    (fun j hj ↦ taylorCoeffZero_salageanComboOp_eq_zero_lt m Ω lam hf hj)
    (fun j hj ↦ taylorCoeffZero_salageanComboOp_eq_zero_lt m Ω lam hg hj)
    (exp (α * I)) (exp (β * I))
  have hconv : (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖exp (α * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam f) z -
        exp (β * I) * iteratedDslope (p - m) (salageanComboOp p m Ω lam g) z‖ < δ) ↔
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖iteratedDslope (p - m)
          (fun w ↦ exp (α * I) * salageanComboOp p m Ω lam f w -
            exp (β * I) * salageanComboOp p m Ω lam g w) z‖ < δ) :=
    forall₂_congr fun z hz ↦ by rw [heq z hz]
  rw [hconv, forall_norm_iteratedDslope_lt_iff hdiff hzero]
  refine forall₂_congr fun z _ ↦ forall_congr' fun _ ↦ ?_
  rw [sub_div]

/-- Chord-length identity `‖exp (α * I) - exp (β * I)‖ = √(2 * (1 - cos (α - β)))` for all
real angles `α, β : ℝ`. -/
theorem norm_exp_mul_I_sub_exp_mul_I (α β : ℝ) :
    ‖exp (α * I) - exp (β * I)‖ = Real.sqrt (2 * (1 - Real.cos (α - β))) := by
  rw [norm_def]
  congr 1
  rw [normSq_apply]
  simp only [sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sub]
  linear_combination Real.cos_sq_add_sin_sq α + Real.cos_sq_add_sin_sq β

/-- Evaluating the `derivNeighborhood` bound at `z = 0` yields the strict threshold
`(p! / (p - m - 1)!) * √(2 * (1 - cos (α - β))) < δ` whenever `m < p` and
`IsMultivalentNormalized p n g`. -/
theorem lt_delta_of_mem_derivNeighborhood {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ}
    (hmp : m < p) (hg : IsMultivalentNormalized p n g)
    (hf : f ∈ derivNeighborhood p n m Ω lam α β δ g) :
    (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ := by
  obtain ⟨hfnorm, hbound⟩ := mem_derivNeighborhood_iff.mp hf
  have h0 := hbound 0 (mem_ball_self one_pos)
  rw [hfnorm.iteratedDslope_deriv_salageanComboOp_zero hmp Ω lam,
    hg.iteratedDslope_deriv_salageanComboOp_zero hmp Ω lam] at h0
  have hfac : exp (α * I) * ((p.factorial : ℂ) / ((p - m - 1).factorial : ℂ)) -
      exp (β * I) * ((p.factorial : ℂ) / ((p - m - 1).factorial : ℂ)) =
      (((p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) : ℝ) : ℂ) *
        (exp (α * I) - exp (β * I)) := by
    push_cast
    ring
  have hnonneg : 0 ≤ (p.factorial : ℝ) / ((p - m - 1).factorial : ℝ) := by positivity
  rw [hfac, norm_mul, norm_real, Real.norm_of_nonneg hnonneg, norm_exp_mul_I_sub_exp_mul_I] at h0
  exact h0

/-- Evaluating the `funcNeighborhood` bound at `z = 0` yields the strict threshold
`(p! / (p - m)!) * √(2 * (1 - cos (α - β))) < δ` whenever `m < p` and
`IsMultivalentNormalized p n g`. -/
theorem lt_delta_of_mem_funcNeighborhood {p n m Ω : ℕ} {lam α β δ : ℝ} {g f : ℂ → ℂ}
    (hmp : m < p) (hg : IsMultivalentNormalized p n g)
    (hf : f ∈ funcNeighborhood p n m Ω lam α β δ g) :
    (p.factorial : ℝ) / ((p - m).factorial : ℝ) *
      Real.sqrt (2 * (1 - Real.cos (α - β))) < δ := by
  obtain ⟨hfnorm, hbound⟩ := mem_funcNeighborhood_iff.mp hf
  have h0 := hbound 0 (mem_ball_self one_pos)
  rw [hfnorm.iteratedDslope_salageanComboOp_zero hmp Ω lam,
    hg.iteratedDslope_salageanComboOp_zero hmp Ω lam] at h0
  have hfac : exp (α * I) * ((p.factorial : ℂ) / ((p - m).factorial : ℂ)) -
      exp (β * I) * ((p.factorial : ℂ) / ((p - m).factorial : ℂ)) =
      (((p.factorial : ℝ) / ((p - m).factorial : ℝ) : ℝ) : ℂ) *
        (exp (α * I) - exp (β * I)) := by
    push_cast
    ring
  have hnonneg : 0 ≤ (p.factorial : ℝ) / ((p - m).factorial : ℝ) := by positivity
  rw [hfac, norm_mul, norm_real, Real.norm_of_nonneg hnonneg, norm_exp_mul_I_sub_exp_mul_I] at h0
  exact h0

end Papers.arxiv_1404_0886
