module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyun Ma, Hongliang Gao, Tianlan Chen,
   "Spectrum structure for eigenvalue problems involving mean curvature operators in Euclidean
   and Minkowski spaces", arXiv:1411.6182 (v1), https://arxiv.org/abs/1411.6182. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1411_6182.NodalPeriodicity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Eigenvalue Bounds (Lemma 2.2 and Lemma 4.1) for `arXiv:1411.6182v1`

This module integrates the mean-curvature ODE `(1.4)` against $\sin(n \pi x)$ on $[0, 1/n]$ to
prove the sub-critical eigenvalue bound `0 < λ < n²π²` for `κ > 0` (**Lemma 2.2**) and the
super-critical eigenvalue bound `n²π² < λ` for `κ < 0` (**Lemma 4.1**), packaged together with
bump symmetry and congruence.

## Main declarations

* `lam_lt_sq_pi_of_pos`: `0 < κ → 0 < λ < n²π²` for any `S^ν_n`-solution.
* `sq_pi_lt_lam_of_neg`: `κ < 0 → n²π² < λ` for any `S^ν_n`-solution.
* `lemma_2_2`, `lemma_4_1`: complete Lemma 2.2 and Lemma 4.1 statements.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 2 (`main.tex:336-458`): Lemma 2.2.
* Section 4 (`main.tex:584-620`): Lemma 4.1.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Real

namespace Papers.arxiv_1411_6182

/-! ### Eigenvalue Bounds: Lemma 2.2 (`κ > 0`) and Lemma 4.1 (`κ < 0`) -/

private noncomputable def sineWeighted (n : ℕ) (u : ContDiffIcc 2 0 1 ℝ) (x : ℝ) : ℝ :=
  u.extend x * Real.sin ((n : ℝ) * π * x)

private noncomputable def sineWeightedCurv (κ : ℝ) (n : ℕ) (u : ContDiffIcc 2 0 1 ℝ)
    (x : ℝ) : ℝ :=
  sineWeighted n u x *
    (1 + κ * (u.derivMap 1 (Set.projIcc 0 1 zero_le_one x)) ^ 2) ^ (3 / 2 : ℝ)

private lemma sineWeighted_continuous (n : ℕ) (u : ContDiffIcc 2 0 1 ℝ) :
    Continuous (sineWeighted n u) :=
  u.continuous_extend.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

private lemma sineWeightedCurv_continuous (κ : ℝ) (n : ℕ) (u : ContDiffIcc 2 0 1 ℝ) :
    Continuous (sineWeightedCurv κ n u) :=
  (sineWeighted_continuous n u).mul <|
    (continuous_const.add (continuous_const.mul
      (((u.derivMap 1).continuous.comp continuous_projIcc).pow 2))).rpow_const
      fun _ ↦ Or.inr (by norm_num)

private lemma sineWeighted_nonneg {κ lam : ℝ} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ .pos n lam u) :
    ∀ x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)), 0 ≤ sineWeighted n u x := by
  have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_posR.le
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [sineWeighted]
  · rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · have hsin : Real.sin ((n : ℝ) * π * x) = 0 := by
        have : (n : ℝ) * π * x = π := by rw [hxb]; field_simp [hn_posR.ne']
        rw [this, Real.sin_pi]
      simp [sineWeighted, hsin]
    · have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hxb.le.trans hb_le1⟩
      have hu_pos : 0 < u ⟨x, hx_icc⟩ := by
        simpa using nodal_bump_first_hump_sign hκ hu ⟨hx0, hxb⟩
      have hsin_pos : 0 < Real.sin ((n : ℝ) * π * x) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
          calc (n : ℝ) * π * x < (n : ℝ) * π * (1 / (n : ℝ)) :=
                mul_lt_mul_of_pos_left hxb (by positivity)
            _ = π := by field_simp [hn_posR.ne'])
      dsimp [sineWeighted]
      rw [u.extend_of_mem hx_icc]
      exact (mul_pos hu_pos hsin_pos).le

private lemma nodal_first_hump_bounds {κ lam : ℝ} {ν : Sign} {n : ℕ}
    {u : ContDiffIcc 2 0 1 ℝ} (hu : IsNodalCurvatureSol κ ν n lam u) :
    0 < n ∧ (0 : ℝ) < n ∧ 0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 := by
  have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨hn, hn_posR, div_pos zero_lt_one hn_posR,
    div_le_one_of_le₀ (by exact_mod_cast hn) hn_posR.le⟩

private lemma sineWeighted_integral_pos {κ lam : ℝ} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ .pos n lam u) :
    0 < ∫ x in (0 : ℝ)..(1 / (n : ℝ)), sineWeighted n u x := by
  obtain ⟨hn, hn_posR, hb_pos, hb_le1⟩ := nodal_first_hump_bounds hu
  let b : ℝ := 1 / (n : ℝ)
  have hm_icc : b / 2 ∈ Set.Icc (0 : ℝ) b := ⟨by linarith, by linarith⟩
  have hm_ioo : b / 2 ∈ Set.Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
  have hm_icc01 : b / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hm_icc.1, hm_icc.2.trans hb_le1⟩
  have hu_pos : 0 < u ⟨b / 2, hm_icc01⟩ := by
    simpa using nodal_bump_first_hump_sign hκ hu hm_ioo
  have hsin_pos : 0 < Real.sin ((n : ℝ) * π * (b / 2)) := by
    have : (n : ℝ) * π * (b / 2) = π / 2 := by dsimp [b]; field_simp [hn_posR.ne']
    rw [this, Real.sin_pi_div_two]
    exact zero_lt_one
  refine intervalIntegral.integral_pos hb_pos (sineWeighted_continuous n u).continuousOn
    (fun x hx ↦ sineWeighted_nonneg hκ hu x ⟨hx.1.le, hx.2⟩) ⟨b / 2, hm_icc, ?_⟩
  dsimp [sineWeighted]
  rw [u.extend_of_mem hm_icc01]
  exact mul_pos hu_pos hsin_pos

private lemma first_hump_quarter_deriv_pos {κ lam : ℝ} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ .pos n lam u) :
    let b : ℝ := 1 / (n : ℝ)
    let x0 : ℝ := b / 4
    let hx0_icc01 : x0 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by have := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1; positivity,
       by have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
          have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hb1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) this.le
          dsimp [x0, b]; linarith⟩
    0 < sineWeighted n u x0 ∧ 0 < u.derivMap 1 ⟨x0, hx0_icc01⟩ := by
  obtain ⟨hn, hn_posR, hb_pos, hb_le1⟩ := nodal_first_hump_bounds hu
  let b : ℝ := 1 / (n : ℝ)
  let x0 : ℝ := b / 4
  have hx0_icc : x0 ∈ Set.Icc (0 : ℝ) b := ⟨by dsimp [x0]; linarith, by dsimp [x0]; linarith⟩
  have hx0_ioo : x0 ∈ Set.Ioo (0 : ℝ) b := ⟨by dsimp [x0]; linarith, by dsimp [x0]; linarith⟩
  have hx0_icc01 : x0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0_icc.1, hx0_icc.2.trans hb_le1⟩
  have hw1_x0 : 0 < sineWeighted n u x0 := by
    have hu_pos : 0 < u ⟨x0, hx0_icc01⟩ := by
      simpa using nodal_bump_first_hump_sign hκ hu hx0_ioo
    have hsin_pos : 0 < Real.sin ((n : ℝ) * π * x0) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        calc (n : ℝ) * π * x0 < (n : ℝ) * π * b :=
              mul_lt_mul_of_pos_left hx0_ioo.2 (by positivity)
          _ = π := by dsimp [b]; field_simp [hn_posR.ne'])
    dsimp [sineWeighted]
    rw [u.extend_of_mem hx0_icc01]
    exact mul_pos hu_pos hsin_pos
  let u0 : ContDiffIcc 2 0 b ℝ := ContDiffIcc.restrictCLM le_rfl hb_le1 u
  have hu0_sol : IsCurvatureSolOn κ lam u0 := by
    have hode := (isCurvatureSol_iff.mp hu.to_sol).to_ode.restrict le_rfl hb_le1 hb_pos
    refine IsCurvatureSolOn.of_Ioo hode.hab hode.spacelike
      (fun x hx ↦ hode.ode ⟨x, Set.Ioo_subset_Icc_self hx⟩) ?_ ?_
    · rw [ContDiffIcc.restrictCLM_apply]; exact hu.to_sol.bc_left
    · rw [ContDiffIcc.restrictCLM_apply]
      exact (nodal_bump_zeros_eq hκ hu ⟨b, ⟨hb_pos.le, hb_le1⟩⟩).mpr ⟨1, hn, by simp [b]⟩
  have hu0_pos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo 0 b),
      0 < u0 ⟨x, Set.Ioo_subset_Icc_self hx⟩ := fun x hx ↦ by
    rw [ContDiffIcc.restrictCLM_apply]
    simpa using nodal_bump_first_hump_sign hκ hu hx
  have hd_pos : 0 < u.derivMap 1 ⟨x0, hx0_icc01⟩ := by
    have h := positive_bump_deriv_pos_of_lt hu0_sol hκ hu0_pos
      (x := ⟨x0, hx0_icc⟩) (by dsimp [x0]; linarith)
    rwa [ContDiffIcc.restrictCLM_derivMap_apply_of_lt le_rfl hb_le1 hb_pos] at h
  exact ⟨hw1_x0, hd_pos⟩

private lemma nodal_ibp_sine_identity {κ lam : ℝ} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ .pos n lam u) :
    (n : ℝ) ^ 2 * π ^ 2 * (∫ x in (0 : ℝ)..(1 / (n : ℝ)), sineWeighted n u x) =
      lam * (∫ x in (0 : ℝ)..(1 / (n : ℝ)), sineWeightedCurv κ n u x) := by
  obtain ⟨hn, hn_posR, hb_pos, hb_le1⟩ := nodal_first_hump_bounds hu
  let b : ℝ := 1 / (n : ℝ)
  let H : ℝ → ℝ := fun x ↦
    u.derivMap 1 (Set.projIcc 0 1 zero_le_one x) * Real.sin ((n : ℝ) * π * x) -
      (n : ℝ) * π * u.extend x * Real.cos ((n : ℝ) * π * x)
  let g : ℝ → ℝ := fun x ↦
    u.derivMap 2 (Set.projIcc 0 1 zero_le_one x) * Real.sin ((n : ℝ) * π * x) +
      (n : ℝ) ^ 2 * π ^ 2 * u.extend x * Real.sin ((n : ℝ) * π * x)
  have hH_cont : ContinuousOn H (Set.Icc 0 b) := by
    refine Continuous.continuousOn ?_
    refine (((u.derivMap 1).continuous.comp continuous_projIcc).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub ?_
    exact ((continuous_const.mul u.continuous_extend).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hg_cont : Continuous g := by
    refine (((u.derivMap 2).continuous.comp continuous_projIcc).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add ?_
    exact (continuous_const.mul u.continuous_extend).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hH_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt H (g x) x := by
    intro x hx
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hb_le1⟩
    let px : Set.Icc (0 : ℝ) 1 := ⟨x, Set.Ioo_subset_Icc_self hx_ioo⟩
    have hproj : Set.projIcc 0 1 zero_le_one x = px :=
      Set.projIcc_of_mem zero_le_one px.2
    have hd0 := hasDerivAt_extend_Ioo zero_lt_one u hx_ioo
    have hd1 := hasDerivAt_derivMap1_Ioo zero_lt_one u hx_ioo
    have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * π * t) ((n : ℝ) * π) x := by
      simpa using (hasDerivAt_id' x).const_mul ((n : ℝ) * π)
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * π * t))
        (Real.cos ((n : ℝ) * π * x) * ((n : ℝ) * π)) x :=
      (Real.hasDerivAt_sin ((n : ℝ) * π * x)).comp x hlin
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((n : ℝ) * π * t))
        (-Real.sin ((n : ℝ) * π * x) * ((n : ℝ) * π)) x :=
      (Real.hasDerivAt_cos ((n : ℝ) * π * x)).comp x hlin
    have hterm1 := hd1.mul hsin
    have hterm2 := (hd0.const_mul ((n : ℝ) * π)).mul hcos
    refine (hterm1.sub hterm2).congr_deriv ?_
    dsimp [g]
    rw [hproj, u.extend_of_mem px.2]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb_pos.le hH_cont hH_deriv
    (hg_cont.intervalIntegrable (μ := volume) 0 b)
  have hH0 : H 0 = 0 := by
    dsimp [H]
    rw [u.extend_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1),
      show (⟨0, (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1)⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨0, by norm_num⟩ from rfl,
      hu.to_sol.bc_left]
    simp
  have hHb : H b = 0 := by
    have hb_icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb_pos.le, hb_le1⟩
    have hsinb : Real.sin ((n : ℝ) * π * b) = 0 := by
      have heq : (n : ℝ) * π * b = π := by dsimp [b]; field_simp [hn_posR.ne']
      rw [heq, Real.sin_pi]
    have hub : u ⟨b, hb_icc⟩ = 0 := (nodal_bump_zeros_eq hκ hu ⟨b, hb_icc⟩).mpr ⟨1, hn, by simp [b]⟩
    simp [H, hsinb, u.extend_of_mem hb_icc, hub]
  rw [hH0, hHb, sub_zero] at hftc
  have hg_eq : Set.EqOn g
      (fun x ↦ (n : ℝ) ^ 2 * π ^ 2 * sineWeighted n u x - lam * sineWeightedCurv κ n u x)
      (Set.uIcc 0 b) := by
    intro x hx
    rw [Set.uIcc_of_le hb_pos.le] at hx
    have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hb_le1⟩
    let px : Set.Icc (0 : ℝ) 1 := ⟨x, hx_icc⟩
    have hode := hu.to_sol.ode px
    have h2 : u.derivMap 2 px = -(lam * u px * (1 + κ * (u.derivMap 1 px) ^ 2) ^ (3 / 2 : ℝ)) := by
      linarith
    dsimp [g, sineWeightedCurv, sineWeighted]
    rw [Set.projIcc_of_mem zero_le_one hx_icc, u.extend_of_mem hx_icc]
    change u.derivMap 2 px * Real.sin ((n : ℝ) * π * x) +
        (n : ℝ) ^ 2 * π ^ 2 * u px * Real.sin ((n : ℝ) * π * x) = _
    rw [h2]
    ring
  have hint_eq := intervalIntegral.integral_congr (μ := volume) hg_eq
  rw [hftc] at hint_eq
  have hsub := intervalIntegral.integral_sub
    (((sineWeighted_continuous n u).const_mul ((n : ℝ) ^ 2 * π ^ 2)).intervalIntegrable
      (μ := volume) 0 b)
    (((sineWeightedCurv_continuous κ n u).const_mul lam).intervalIntegrable (μ := volume) 0 b)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsub
  dsimp only [b] at hint_eq hsub
  linarith

private lemma lam_lt_sq_pi_of_pos_aux {κ lam : ℝ} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : 0 < κ) (hu : IsNodalCurvatureSol κ .pos n lam u) :
    0 < lam ∧ lam < (n : ℝ) ^ 2 * π ^ 2 := by
  have hlam : 0 < lam := lam_pos_of_isNodalCurvatureSol hu
  refine ⟨hlam, ?_⟩
  obtain ⟨_, _, hb_pos, hb_le1⟩ := nodal_first_hump_bounds hu
  let b : ℝ := 1 / (n : ℝ)
  have hid := nodal_ibp_sine_identity hκ.ne' hu
  have hw1_cont := sineWeighted_continuous n u
  have hw2_cont := sineWeightedCurv_continuous κ n u
  have hw1_int_pos := sineWeighted_integral_pos hκ.ne' hu
  have hdiff_pos : 0 < ∫ x in (0 : ℝ)..b, (sineWeightedCurv κ n u x - sineWeighted n u x) := by
    have hdiff_nn : ∀ x ∈ Set.Ioc (0 : ℝ) b,
        0 ≤ sineWeightedCurv κ n u x - sineWeighted n u x := fun x hx ↦ by
      have hw1x := sineWeighted_nonneg hκ.ne' hu x ⟨hx.1.le, hx.2⟩
      have hrad_ge : 1 ≤ 1 + κ * (u.derivMap 1 (Set.projIcc 0 1 zero_le_one x)) ^ 2 := by
        linarith [mul_nonneg hκ.le (sq_nonneg (u.derivMap 1 (Set.projIcc 0 1 zero_le_one x)))]
      have hrpow_ge : 1 ≤ (1 + κ * (u.derivMap 1 (Set.projIcc 0 1 zero_le_one x)) ^ 2) ^
          (3 / 2 : ℝ) := Real.one_le_rpow hrad_ge (by norm_num)
      dsimp [sineWeightedCurv]
      nlinarith
    obtain ⟨hw1_x0, hd_pos⟩ := first_hump_quarter_deriv_pos hκ.ne' hu
    have hx0_icc : b / 4 ∈ Set.Icc (0 : ℝ) b := ⟨by linarith, by linarith⟩
    have hx0_icc01 : b / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0_icc.1, hx0_icc.2.trans hb_le1⟩
    have hrad_gt : 1 < 1 + κ * (u.derivMap 1 ⟨b / 4, hx0_icc01⟩) ^ 2 := by
      nlinarith [sq_pos_of_pos hd_pos, hκ]
    have hrpow_gt : 1 < (1 + κ * (u.derivMap 1 ⟨b / 4, hx0_icc01⟩) ^ 2) ^ (3 / 2 : ℝ) :=
      Real.one_lt_rpow hrad_gt (by norm_num)
    refine intervalIntegral.integral_pos hb_pos (hw2_cont.sub hw1_cont).continuousOn
      hdiff_nn ⟨b / 4, hx0_icc, ?_⟩
    dsimp [sineWeightedCurv]
    rw [Set.projIcc_of_mem zero_le_one hx0_icc01]
    nlinarith
  have hsub := intervalIntegral.integral_sub (hw2_cont.intervalIntegrable (μ := volume) 0 b)
    (hw1_cont.intervalIntegrable (μ := volume) 0 b)
  have hlt_int : (∫ x in (0 : ℝ)..b, sineWeighted n u x) <
      ∫ x in (0 : ℝ)..b, sineWeightedCurv κ n u x := by linarith
  have hmul : lam * (∫ x in (0 : ℝ)..b, sineWeighted n u x) <
      lam * (∫ x in (0 : ℝ)..b, sineWeightedCurv κ n u x) :=
    mul_lt_mul_of_pos_left hlt_int hlam
  change (n : ℝ) ^ 2 * π ^ 2 * (∫ x in (0 : ℝ)..b, sineWeighted n u x) =
    lam * (∫ x in (0 : ℝ)..b, sineWeightedCurv κ n u x) at hid
  rw [← hid] at hmul
  exact (mul_lt_mul_iff_left₀ hw1_int_pos).mp hmul

theorem lam_lt_sq_pi_of_pos {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : 0 < κ) (hu : IsNodalCurvatureSol κ ν n lam u) :
    0 < lam ∧ lam < (n : ℝ) ^ 2 * π ^ 2 := by
  cases ν with
  | pos => exact lam_lt_sq_pi_of_pos_aux hκ hu
  | neg => exact lam_lt_sq_pi_of_pos_aux hκ (isNodalCurvatureSol_neg_iff.mp hu)

private lemma sq_pi_lt_lam_of_neg_aux {κ lam : ℝ} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ < 0) (hlam : 0 < lam) (hu : IsNodalCurvatureSol κ .pos n lam u) :
    (n : ℝ) ^ 2 * π ^ 2 < lam := by
  obtain ⟨_, _, hb_pos, hb_le1⟩ := nodal_first_hump_bounds hu
  let b : ℝ := 1 / (n : ℝ)
  have hid := nodal_ibp_sine_identity hκ.ne hu
  have hw1_cont := sineWeighted_continuous n u
  have hw2_cont := sineWeightedCurv_continuous κ n u
  have hw1_int_pos := sineWeighted_integral_pos hκ.ne hu
  have hsp := spacelike_pos_of_isCurvatureSolOn (isCurvatureSol_iff.mp hu.to_sol)
  have hdiff_pos : 0 < ∫ x in (0 : ℝ)..b, (sineWeighted n u x - sineWeightedCurv κ n u x) := by
    have hdiff_nn : ∀ x ∈ Set.Ioc (0 : ℝ) b,
        0 ≤ sineWeighted n u x - sineWeightedCurv κ n u x := fun x hx ↦ by
      have hw1x := sineWeighted_nonneg hκ.ne hu x ⟨hx.1.le, hx.2⟩
      have hrad_nn : 0 ≤ 1 + κ * (u.derivMap 1 (Set.projIcc 0 1 zero_le_one x)) ^ 2 :=
        (hsp _).le
      have hrad_le : 1 + κ * (u.derivMap 1 (Set.projIcc 0 1 zero_le_one x)) ^ 2 ≤ 1 := by
        linarith [mul_nonpos_of_nonpos_of_nonneg hκ.le
          (sq_nonneg (u.derivMap 1 (Set.projIcc 0 1 zero_le_one x)))]
      have hrpow_le : (1 + κ * (u.derivMap 1 (Set.projIcc 0 1 zero_le_one x)) ^ 2) ^
          (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hrad_nn hrad_le (by norm_num)
      dsimp [sineWeightedCurv]
      nlinarith
    obtain ⟨hw1_x0, hd_pos⟩ := first_hump_quarter_deriv_pos hκ.ne hu
    have hx0_icc : b / 4 ∈ Set.Icc (0 : ℝ) b := ⟨by linarith, by linarith⟩
    have hx0_icc01 : b / 4 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0_icc.1, hx0_icc.2.trans hb_le1⟩
    have hrad_pos : 0 < 1 + κ * (u.derivMap 1 ⟨b / 4, hx0_icc01⟩) ^ 2 := hsp _
    have hrad_lt : 1 + κ * (u.derivMap 1 ⟨b / 4, hx0_icc01⟩) ^ 2 < 1 := by
      nlinarith [sq_pos_of_pos hd_pos, hκ]
    have hrpow_lt : (1 + κ * (u.derivMap 1 ⟨b / 4, hx0_icc01⟩) ^ 2) ^ (3 / 2 : ℝ) < 1 :=
      Real.rpow_lt_one hrad_pos.le hrad_lt (by norm_num)
    refine intervalIntegral.integral_pos hb_pos (hw1_cont.sub hw2_cont).continuousOn
      hdiff_nn ⟨b / 4, hx0_icc, ?_⟩
    dsimp [sineWeightedCurv]
    rw [Set.projIcc_of_mem zero_le_one hx0_icc01]
    nlinarith
  have hsub := intervalIntegral.integral_sub (hw1_cont.intervalIntegrable (μ := volume) 0 b)
    (hw2_cont.intervalIntegrable (μ := volume) 0 b)
  have hlt_int : (∫ x in (0 : ℝ)..b, sineWeightedCurv κ n u x) <
      ∫ x in (0 : ℝ)..b, sineWeighted n u x := by linarith
  have hmul : lam * (∫ x in (0 : ℝ)..b, sineWeightedCurv κ n u x) <
      lam * (∫ x in (0 : ℝ)..b, sineWeighted n u x) :=
    mul_lt_mul_of_pos_left hlt_int hlam
  change (n : ℝ) ^ 2 * π ^ 2 * (∫ x in (0 : ℝ)..b, sineWeighted n u x) =
    lam * (∫ x in (0 : ℝ)..b, sineWeightedCurv κ n u x) at hid
  rw [← hid] at hmul
  exact (mul_lt_mul_iff_left₀ hw1_int_pos).mp hmul

theorem sq_pi_lt_lam_of_neg {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ < 0) (hu : IsNodalCurvatureSol κ ν n lam u) :
    (n : ℝ) ^ 2 * π ^ 2 < lam := by
  have hlam : 0 < lam := lam_pos_of_isNodalCurvatureSol hu
  cases ν with
  | pos => exact sq_pi_lt_lam_of_neg_aux hκ hlam hu
  | neg => exact sq_pi_lt_lam_of_neg_aux hκ hlam (isNodalCurvatureSol_neg_iff.mp hu)

/-- **Lemma 2.2** (`main.tex:336-354`): For `κ > 0`, any `S^ν_n`-solution of `(1.4)` satisfies
`0 < λ < n²π²`, and every positive/negative bump is symmetric, strictly monotone in derivative,
and congruent to the first bump. -/
theorem lemma_2_2 {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : 0 < κ) (hlam_pos : 0 < lam) (hu : IsNodalCurvatureSol κ ν n lam u) :
    (0 < lam ∧ lam < (n : ℝ) ^ 2 * π ^ 2) ∧
      (∀ {a b : ℝ} (hab : a < b) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1),
        u ⟨a, ha⟩ = 0 → u ⟨b, hb⟩ = 0 →
        (∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
          0 < u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 (Set.Ioo_subset_Icc_self hx)⟩) →
        b - a = 1 / (n : ℝ) ∧
          (∀ (x : ℝ) (hx : x ∈ Set.Icc a b),
            u ⟨a + b - x, Set.Icc_subset_Icc ha.1 hb.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩ =
              u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 hx⟩) ∧
          StrictAntiOn (fun x : ℝ ↦ u.derivMap 1 (Set.projIcc 0 1 zero_le_one x))
            (Set.Icc a b) ∧
          u.derivMap 1 ⟨(a + b) / 2, Set.Icc_subset_Icc ha.1 hb.2
            ⟨by linarith [hab], by linarith [hab]⟩⟩ = 0) ∧
      (∀ {a b : ℝ} (hab : a < b) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1),
        u ⟨a, ha⟩ = 0 → u ⟨b, hb⟩ = 0 →
        (∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
          u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 (Set.Ioo_subset_Icc_self hx)⟩ < 0) →
        b - a = 1 / (n : ℝ) ∧
          (∀ (x : ℝ) (hx : x ∈ Set.Icc a b),
            u ⟨a + b - x, Set.Icc_subset_Icc ha.1 hb.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩ =
              u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 hx⟩) ∧
          StrictMonoOn (fun x : ℝ ↦ u.derivMap 1 (Set.projIcc 0 1 zero_le_one x))
            (Set.Icc a b) ∧
          u.derivMap 1 ⟨(a + b) / 2, Set.Icc_subset_Icc ha.1 hb.2
            ⟨by linarith [hab], by linarith [hab]⟩⟩ = 0) ∧
      (∀ (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)))
        (hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1),
        u ⟨(m : ℝ) / n + t, hmt⟩ =
          (-1 : ℝ) ^ m * u ⟨t, ⟨ht.1, ht.2.trans (div_le_one_of_le₀
            (by exact_mod_cast (mem_nodalClass_iff.mp hu.toC1Zero_mem).1) (by positivity))⟩⟩) := by
  refine ⟨⟨hlam_pos, (lam_lt_sq_pi_of_pos hκ hu).2⟩, ?_, ?_,
    fun m t ht hmt ↦ nodal_bump_shift_eq hκ.ne' hu ht hmt⟩
  · intro a b hab ha hb hza hzb hpos
    have hcong := nodal_any_bump_congruence hκ.ne' hu hab ha hb hza hzb
      (fun x hx ↦ (hpos x hx).ne')
    let ua := ContDiffIcc.restrictCLM ha.1 hb.2 u
    have hua_sol : IsCurvatureSolOn κ lam ua := by
      have hode := (isCurvatureSol_iff.mp hu.to_sol).to_ode.restrict ha.1 hb.2 hab
      refine IsCurvatureSolOn.of_Ioo hode.hab hode.spacelike
        (fun x hx ↦ hode.ode ⟨x, Set.Ioo_subset_Icc_self hx⟩) ?_ ?_
      · rw [ContDiffIcc.restrictCLM_apply]; exact hza
      · rw [ContDiffIcc.restrictCLM_apply]; exact hzb
    have hua_pos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
        0 < ua ⟨x, Set.Ioo_subset_Icc_self hx⟩ := fun x hx ↦ by
      rw [ContDiffIcc.restrictCLM_apply]
      exact hpos x hx
    have hanti := positive_bump_deriv_strictAnti hua_sol hua_pos
    have hmid := positive_bump_deriv_midpoint hua_sol hκ.ne' hua_pos
    rw [ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab] at hmid
    refine ⟨hcong.1, hcong.2.1, fun x hx y hy hxy ↦ ?_, hmid⟩
    have h1 := hanti hx hy hxy
    dsimp only at h1 ⊢
    rw [Set.projIcc_of_mem _ hy, Set.projIcc_of_mem _ hx,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab] at h1
    rw [Set.projIcc_of_mem zero_le_one (Set.Icc_subset_Icc ha.1 hb.2 hx),
      Set.projIcc_of_mem zero_le_one (Set.Icc_subset_Icc ha.1 hb.2 hy)]
    exact h1
  · intro a b hab ha hb hza hzb hneg
    have hcong := nodal_any_bump_congruence hκ.ne' hu hab ha hb hza hzb
      (fun x hx ↦ (hneg x hx).ne)
    let ua := ContDiffIcc.restrictCLM ha.1 hb.2 u
    have hua_sol : IsCurvatureSolOn κ lam ua := by
      have hode := (isCurvatureSol_iff.mp hu.to_sol).to_ode.restrict ha.1 hb.2 hab
      refine IsCurvatureSolOn.of_Ioo hode.hab hode.spacelike
        (fun x hx ↦ hode.ode ⟨x, Set.Ioo_subset_Icc_self hx⟩) ?_ ?_
      · rw [ContDiffIcc.restrictCLM_apply]; exact hza
      · rw [ContDiffIcc.restrictCLM_apply]; exact hzb
    have hua_neg : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
        ua ⟨x, Set.Ioo_subset_Icc_self hx⟩ < 0 := fun x hx ↦ by
      rw [ContDiffIcc.restrictCLM_apply]
      exact hneg x hx
    have hmono := negative_bump_deriv_strictMono hua_sol hua_neg
    have hmid := negative_bump_deriv_midpoint hua_sol hκ.ne' hua_neg
    rw [ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab] at hmid
    refine ⟨hcong.1, hcong.2.1, fun x hx y hy hxy ↦ ?_, hmid⟩
    have h1 := hmono hx hy hxy
    dsimp only at h1 ⊢
    rw [Set.projIcc_of_mem _ hx, Set.projIcc_of_mem _ hy,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab] at h1
    rw [Set.projIcc_of_mem zero_le_one (Set.Icc_subset_Icc ha.1 hb.2 hx),
      Set.projIcc_of_mem zero_le_one (Set.Icc_subset_Icc ha.1 hb.2 hy)]
    exact h1

/-- **Lemma 4.1** (`main.tex:584-620`): For `κ < 0`, any `S^ν_n`-solution of `(1.4)` satisfies
`n²π² < λ`, and every positive/negative bump satisfies the same symmetry, monotonicity, and
congruence properties (1)–(3) as in Lemma 2.2. -/
theorem lemma_4_1 {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ < 0) (hlam_pos : 0 < lam) (hu : IsNodalCurvatureSol κ ν n lam u) :
    ((n : ℝ) ^ 2 * π ^ 2 < lam) ∧
      (∀ {a b : ℝ} (hab : a < b) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1),
        u ⟨a, ha⟩ = 0 → u ⟨b, hb⟩ = 0 →
        (∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
          0 < u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 (Set.Ioo_subset_Icc_self hx)⟩) →
        b - a = 1 / (n : ℝ) ∧
          (∀ (x : ℝ) (hx : x ∈ Set.Icc a b),
            u ⟨a + b - x, Set.Icc_subset_Icc ha.1 hb.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩ =
              u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 hx⟩) ∧
          StrictAntiOn (fun x : ℝ ↦ u.derivMap 1 (Set.projIcc 0 1 zero_le_one x))
            (Set.Icc a b) ∧
          u.derivMap 1 ⟨(a + b) / 2, Set.Icc_subset_Icc ha.1 hb.2
            ⟨by linarith [hab], by linarith [hab]⟩⟩ = 0) ∧
      (∀ {a b : ℝ} (hab : a < b) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1),
        u ⟨a, ha⟩ = 0 → u ⟨b, hb⟩ = 0 →
        (∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
          u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 (Set.Ioo_subset_Icc_self hx)⟩ < 0) →
        b - a = 1 / (n : ℝ) ∧
          (∀ (x : ℝ) (hx : x ∈ Set.Icc a b),
            u ⟨a + b - x, Set.Icc_subset_Icc ha.1 hb.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩ =
              u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 hx⟩) ∧
          StrictMonoOn (fun x : ℝ ↦ u.derivMap 1 (Set.projIcc 0 1 zero_le_one x))
            (Set.Icc a b) ∧
          u.derivMap 1 ⟨(a + b) / 2, Set.Icc_subset_Icc ha.1 hb.2
            ⟨by linarith [hab], by linarith [hab]⟩⟩ = 0) ∧
      (∀ (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)))
        (hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1),
        u ⟨(m : ℝ) / n + t, hmt⟩ =
          (-1 : ℝ) ^ m * u ⟨t, ⟨ht.1, ht.2.trans (div_le_one_of_le₀
            (by exact_mod_cast (mem_nodalClass_iff.mp hu.toC1Zero_mem).1) (by positivity))⟩⟩) := by
  have hbound : (n : ℝ) ^ 2 * π ^ 2 < lam := by
    cases ν with
    | pos => exact sq_pi_lt_lam_of_neg_aux hκ hlam_pos hu
    | neg => exact sq_pi_lt_lam_of_neg_aux hκ hlam_pos (isNodalCurvatureSol_neg_iff.mp hu)
  refine ⟨hbound, ?_, ?_, fun m t ht hmt ↦ nodal_bump_shift_eq hκ.ne hu ht hmt⟩
  · intro a b hab ha hb hza hzb hpos
    have hcong := nodal_any_bump_congruence hκ.ne hu hab ha hb hza hzb
      (fun x hx ↦ (hpos x hx).ne')
    let ua := ContDiffIcc.restrictCLM ha.1 hb.2 u
    have hua_sol : IsCurvatureSolOn κ lam ua := by
      have hode := (isCurvatureSol_iff.mp hu.to_sol).to_ode.restrict ha.1 hb.2 hab
      refine IsCurvatureSolOn.of_Ioo hode.hab hode.spacelike
        (fun x hx ↦ hode.ode ⟨x, Set.Ioo_subset_Icc_self hx⟩) ?_ ?_
      · rw [ContDiffIcc.restrictCLM_apply]; exact hza
      · rw [ContDiffIcc.restrictCLM_apply]; exact hzb
    have hua_pos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
        0 < ua ⟨x, Set.Ioo_subset_Icc_self hx⟩ := fun x hx ↦ by
      rw [ContDiffIcc.restrictCLM_apply]
      exact hpos x hx
    have hanti := positive_bump_deriv_strictAnti hua_sol hua_pos
    have hmid := positive_bump_deriv_midpoint hua_sol hκ.ne hua_pos
    rw [ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab] at hmid
    refine ⟨hcong.1, hcong.2.1, fun x hx y hy hxy ↦ ?_, hmid⟩
    have h1 := hanti hx hy hxy
    dsimp only at h1 ⊢
    rw [Set.projIcc_of_mem _ hy, Set.projIcc_of_mem _ hx,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab] at h1
    rw [Set.projIcc_of_mem zero_le_one (Set.Icc_subset_Icc ha.1 hb.2 hx),
      Set.projIcc_of_mem zero_le_one (Set.Icc_subset_Icc ha.1 hb.2 hy)]
    exact h1
  · intro a b hab ha hb hza hzb hneg
    have hcong := nodal_any_bump_congruence hκ.ne hu hab ha hb hza hzb
      (fun x hx ↦ (hneg x hx).ne)
    let ua := ContDiffIcc.restrictCLM ha.1 hb.2 u
    have hua_sol : IsCurvatureSolOn κ lam ua := by
      have hode := (isCurvatureSol_iff.mp hu.to_sol).to_ode.restrict ha.1 hb.2 hab
      refine IsCurvatureSolOn.of_Ioo hode.hab hode.spacelike
        (fun x hx ↦ hode.ode ⟨x, Set.Ioo_subset_Icc_self hx⟩) ?_ ?_
      · rw [ContDiffIcc.restrictCLM_apply]; exact hza
      · rw [ContDiffIcc.restrictCLM_apply]; exact hzb
    have hua_neg : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
        ua ⟨x, Set.Ioo_subset_Icc_self hx⟩ < 0 := fun x hx ↦ by
      rw [ContDiffIcc.restrictCLM_apply]
      exact hneg x hx
    have hmono := negative_bump_deriv_strictMono hua_sol hua_neg
    have hmid := negative_bump_deriv_midpoint hua_sol hκ.ne hua_neg
    rw [ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab] at hmid
    refine ⟨hcong.1, hcong.2.1, fun x hx y hy hxy ↦ ?_, hmid⟩
    have h1 := hmono hx hy hxy
    dsimp only at h1 ⊢
    rw [Set.projIcc_of_mem _ hx, Set.projIcc_of_mem _ hy,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt ha.1 hb.2 hab] at h1
    rw [Set.projIcc_of_mem zero_le_one (Set.Icc_subset_Icc ha.1 hb.2 hx),
      Set.projIcc_of_mem zero_le_one (Set.Icc_subset_Icc ha.1 hb.2 hy)]
    exact h1

end Papers.arxiv_1411_6182

