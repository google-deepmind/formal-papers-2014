module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Pleshakov, "One Counterexample of
   Comonotone Approximation of $2\pi$-periodic Function on Trigonometric Polynomials",
   arXiv:1404.6338 (v1), https://arxiv.org/abs/1404.6338. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_6338.TroughConstruction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexample to Literal Definition 2 (`[M̄, π]` vs. `[M̄ b, π]`)

In Definition 2 (eq. (12)) of Pleshakov (`arXiv:1404.6338`), the right boundary condition for
the left `b`-trough `K_{l,b}` is printed as `x ∈ [-π, -2b] ∪ [M̄, π]`, omitting the factor `b`
in `[M̄ b, π]`. Because `M̄ = 2 + π^3 √((M M̃)/(m m̃)) ≥ 2 + π^3 > π`, the interval `[M̄, π]` is
empty, leaving `K_{l,b}` unconstrained on `[M̄ b, π]` except for `0 ≤ K_{l,b} ≤ 1`.

This module constructs an explicit normalized alternation grid `erratumGrid ∈ 𝕐_4`
(`s = 2, i₀ = 3`, with `y_4 = -π/2, y_3 = 0, y_2 = π/4, y_1 = π/2`), a valid parameter
`0 < b < π / (2 N M̄)`, and a smooth $2\pi$-periodic cutoff `K` satisfying every condition of
literal Definition 2 (`IsLeftTroughLiteral`), and proves
(`counterexample_literal_lemma4_and_lemma5`) that:
1. the Lemma 4 integral is **strictly positive** (`> 0`, contradicting Lemma 4's `< 0`), and
2. for every `γ ∈ (0, 1)`, the convex combination `γ K_{r,b} + (1 - γ) K` fails Lemma 5's
   requirement `K_b(x) = 1` on `M̄ b < |x| ≤ π` (taking value `γ < 1` at `x = 3π / 8`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric PaperLib Set
open scoped BigOperators ContDiff Real

namespace Papers.arxiv_1404_6338

private lemma two_pi_pos_err : 0 < 2 * Real.pi := by positivity

/-- Concrete normalized alternation grid `Y ∈ 𝕐_4` (`s = 2, i₀ = 3`) with
`y_4 = -π/2, y_3 = 0, y_2 = π/4, y_1 = π/2` (extended `2π`-periodically), used to exhibit the
counterexample to literal Definition 2 (`[M̄, π]` vs. `[M̄ b, π]`). -/
def erratumGrid (i : ℤ) : ℝ :=
  (let r := (i - 1) % 4 + 1
   if r = 1 then Real.pi / 2
   else if r = 2 then Real.pi / 4
   else if r = 3 then 0
   else -(Real.pi / 2)) - (((i - 1) / 4 : ℤ) : ℝ) * (2 * Real.pi)

/-- Definitional formula for `erratumGrid`. -/
theorem erratumGrid_def (i : ℤ) :
    erratumGrid i =
      (let r := (i - 1) % 4 + 1
       if r = 1 then Real.pi / 2
       else if r = 2 then Real.pi / 4
       else if r = 3 then 0
       else -(Real.pi / 2)) - (((i - 1) / 4 : ℤ) : ℝ) * (2 * Real.pi) :=
  rfl

/-- Verification that `erratumGrid` is a genuine normalized alternation grid
(`IsNormalizedGrid 2 3`). -/
theorem isNormalizedGrid_erratumGrid : IsNormalizedGrid 2 3 erratumGrid := by
  have hper : ∀ i : ℤ, erratumGrid i = erratumGrid (i + 4) + 2 * Real.pi := by
    intro i
    dsimp only [erratumGrid]
    have hm : (i + 4 - 1) % 4 = (i - 1) % 4 := by omega
    have hd : (i + 4 - 1) / 4 = (i - 1) / 4 + 1 := by omega
    rw [hm, hd]
    push_cast
    ring
  have h1 : erratumGrid 1 = Real.pi / 2 := by simp [erratumGrid]
  have h2 : erratumGrid 2 = Real.pi / 4 := by simp [erratumGrid]
  have h3 : erratumGrid 3 = 0 := by simp [erratumGrid]
  have h4 : erratumGrid 4 = -(Real.pi / 2) := by simp [erratumGrid]
  have h4' : erratumGrid (2 * ((2 : ℕ) : ℤ)) = -(Real.pi / 2) := h4
  refine ⟨by omega, by omega, by omega, ⟨1, by ring⟩, h3,
    by rw [h4']; linarith [Real.pi_pos], by rw [h1]; linarith [Real.pi_pos],
    by rw [h1, h4']; linarith [Real.pi_pos], fun i hi1 hi2 ↦ ?_, hper⟩
  have hic : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hic with rfl | rfl | rfl
  · rw [show (1 : ℤ) + 1 = 2 by rfl, h2, h1]; linarith [Real.pi_pos]
  · rw [show (2 : ℤ) + 1 = 3 by rfl, h3, h2]; linarith [Real.pi_pos]
  · rw [show (3 : ℤ) + 1 = 4 by rfl, h4, h3]; linarith [Real.pi_pos]

private lemma integral_jacksonKernel_shift_ge_on_subinterval {N : ℕ} (hN : 1 ≤ N)
    {a b : ℝ} (hab : 3 * Real.pi / (N : ℝ) ≤ b - a) (u : ℝ) :
    3 * Real.pi / (16 * (N : ℝ) ^ 2 * (2 * (N : ℝ) ^ 2 + 1)) ≤
      ∫ t in a..b, jacksonKernel N (t - u) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set L : ℝ := 2 * Real.pi / (N : ℝ)
  have hL_pos : 0 < L := by positivity
  set x0 : ℝ := a - u + Real.pi / (2 * (N : ℝ))
  set k : ℤ := ⌈(x0 - Real.pi / (2 * (N : ℝ))) / L⌉
  set s0 : ℝ := Real.pi / (2 * (N : ℝ)) + (k : ℝ) * L
  set s1 : ℝ := s0 + Real.pi / (2 * (N : ℝ))
  have hs0_ge : x0 ≤ s0 := by
    have hk := Int.le_ceil ((x0 - Real.pi / (2 * (N : ℝ))) / L)
    rw [div_le_iff₀ hL_pos] at hk
    dsimp only [s0]
    linarith
  have hs0_lt : s0 < x0 + L := by
    have hk := Int.ceil_lt_add_one ((x0 - Real.pi / (2 * (N : ℝ))) / L)
    have hk_mul : (k : ℝ) * L < x0 - Real.pi / (2 * (N : ℝ)) + L := by
      have hmul := mul_lt_mul_of_pos_right hk hL_pos
      rw [add_mul, div_mul_cancel₀ _ hL_pos.ne', one_mul] at hmul
      exact hmul
    dsimp only [s0]
    linarith
  have hs0_le_s1 : s0 ≤ s1 := le_add_of_nonneg_right (by positivity)
  have ha_le : a ≤ s0 + u := by dsimp only [x0] at hs0_ge; linarith
  have hb_ge : s1 + u ≤ b := by
    have hsum : Real.pi / (2 * (N : ℝ)) + L + Real.pi / (2 * (N : ℝ)) =
        3 * Real.pi / (N : ℝ) := by
      dsimp only [L]; ring
    dsimp only [s1, x0] at hs0_lt ⊢
    linarith
  have hsub : ∫ v in s0..s1, jacksonKernel N v ≤ ∫ t in a..b, jacksonKernel N (t - u) := by
    have hcomp : ∫ v in s0..s1, jacksonKernel N v =
        ∫ t in (s0 + u)..(s1 + u), jacksonKernel N (t - u) := by
      have h := intervalIntegral.integral_comp_add_right
        (fun v ↦ jacksonKernel N v) (-u) (a := s0 + u) (b := s1 + u)
      simpa only [sub_eq_add_neg, add_neg_cancel_right] using h.symm
    rw [hcomp]
    exact intervalIntegral.integral_mono_interval ha_le (by linarith) hb_ge
      (ae_of_all _ fun t ↦ jacksonKernel_nonneg N (t - u))
      ((continuous_jacksonKernel N).comp (continuous_id.sub continuous_const) |>.intervalIntegrable
        a b)
  have hpt : ∀ v ∈ Set.Icc s0 s1,
      3 / (8 * (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1)) ≤ jacksonKernel N v := by
    intro v hv
    set θ : ℝ := Real.pi / 4 + (N : ℝ) * (v - s0) / 2
    have hθ_lo : Real.pi / 4 ≤ θ := by
      have : 0 ≤ (N : ℝ) * (v - s0) / 2 := mul_nonneg (mul_nonneg hN_pos.le (sub_nonneg.mpr hv.1))
        (by norm_num)
      dsimp only [θ]; linarith
    have hθ_hi : θ ≤ Real.pi / 2 := by
      have h1 : v - s0 ≤ Real.pi / (2 * (N : ℝ)) := by dsimp only [s1] at hv; linarith [hv.2]
      have h2 : (N : ℝ) * (v - s0) / 2 ≤ Real.pi / 4 := by
        calc (N : ℝ) * (v - s0) / 2
            ≤ (N : ℝ) * (Real.pi / (2 * (N : ℝ))) / 2 := by gcongr
          _ = Real.pi / 4 := by field_simp [hN_pos.ne']; ring
      dsimp only [θ]; linarith
    have harg_k : (N : ℝ) * v / 2 = θ + ((k : ℤ) : ℝ) * Real.pi := by
      dsimp only [θ, s0, L]
      field_simp [hN_pos.ne']
      ring
    have hsin_N : Real.sin (Real.pi / 4) ≤ |Real.sin ((N : ℝ) * v / 2)| := by
      have hθ_pos : 0 < θ := by linarith [Real.pi_pos]
      have hθ_lt : θ < Real.pi := by linarith [Real.pi_pos]
      rw [harg_k, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_hi hθ_lo
    have hsin4_lo : (1 / 4 : ℝ) ≤ Real.sin ((N : ℝ) * v / 2) ^ 4 := by
      have hpi4_pos : 0 < Real.sin (Real.pi / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hsq : (1 / 2 : ℝ) ≤ Real.sin ((N : ℝ) * v / 2) ^ 2 := by
        calc (1 / 2 : ℝ) = Real.sin (Real.pi / 4) ^ 2 := by
              rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          _ ≤ |Real.sin ((N : ℝ) * v / 2)| ^ 2 :=
              pow_le_pow_left₀ hpi4_pos.le hsin_N 2
          _ = Real.sin ((N : ℝ) * v / 2) ^ 2 := sq_abs _
      nlinarith
    rcases eq_or_ne (Real.sin (v / 2)) 0 with hs0 | hsne
    · have hN_sin : Real.sin ((N : ℝ) * v / 2) = 0 := by
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs0
        rw [show (N : ℝ) * v / 2 = (((N : ℤ) * m : ℤ) : ℝ) * Real.pi by
          push_cast; linear_combination (N : ℝ) * hm.symm]
        exact Real.sin_int_mul_pi _
      linarith [show (0 : ℝ) < 1 / 4 by norm_num, show Real.sin ((N : ℝ) * v / 2) ^ 4 = 0 by
        rw [hN_sin]; norm_num]
    · rw [jacksonKernel_eq_div hN hsne]
      have hden_le : Real.sin (v / 2) ^ 4 ≤ 1 := by
        have h1 : Real.sin (v / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        have h0 : 0 ≤ Real.sin (v / 2) ^ 2 := sq_nonneg _
        nlinarith
      have hden_pos : 0 < Real.sin (v / 2) ^ 4 := by
        rw [show Real.sin (v / 2) ^ 4 = (Real.sin (v / 2) ^ 2) ^ 2 by ring]
        positivity
      have hquot : (1 / 4 : ℝ) ≤ (Real.sin ((N : ℝ) * v / 2) / Real.sin (v / 2)) ^ 4 := by
        rw [div_pow, le_div_iff₀ hden_pos]
        linarith
      have hc_pos : 0 < 3 / (2 * (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1)) := by positivity
      calc 3 / (8 * (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1))
          = 3 / (2 * (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1)) * (1 / 4) := by field_simp; ring
        _ ≤ 3 / (2 * (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1)) *
              (Real.sin ((N : ℝ) * v / 2) / Real.sin (v / 2)) ^ 4 :=
            mul_le_mul_of_nonneg_left hquot hc_pos.le
  have hint_c : ∫ _ in s0..s1, (3 / (8 * (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1))) ≤
      ∫ v in s0..s1, jacksonKernel N v :=
    intervalIntegral.integral_mono_on hs0_le_s1 (continuous_const.intervalIntegrable _ _)
      ((continuous_jacksonKernel N).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, show s1 - s0 = Real.pi / (2 * (N : ℝ)) by
    dsimp only [s1]; ring] at hint_c
  refine le_trans ?_ (hint_c.trans hsub)
  have heq : (Real.pi / (2 * (N : ℝ))) * (3 / (8 * (N : ℝ) * (2 * (N : ℝ) ^ 2 + 1))) =
      3 * Real.pi / (16 * (N : ℝ) ^ 2 * (2 * (N : ℝ) ^ 2 + 1)) := by field_simp; ring
  rw [heq]

private def erratumBump (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - 5 * Real.pi / 16) / (Real.pi / 32)) *
    Real.smoothTransition ((7 * Real.pi / 16 - x) / (Real.pi / 32))

private lemma erratumBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) erratumBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma erratumBump_bounds (x : ℝ) : 0 ≤ erratumBump x ∧ erratumBump x ≤ 1 := by
  have h10 := Real.smoothTransition.nonneg ((x - 5 * Real.pi / 16) / (Real.pi / 32))
  have h11 := Real.smoothTransition.le_one ((x - 5 * Real.pi / 16) / (Real.pi / 32))
  have h20 := Real.smoothTransition.nonneg ((7 * Real.pi / 16 - x) / (Real.pi / 32))
  refine ⟨mul_nonneg h10 h20, ?_⟩
  calc erratumBump x
      ≤ 1 * Real.smoothTransition ((7 * Real.pi / 16 - x) / (Real.pi / 32)) :=
        mul_le_mul_of_nonneg_right h11 h20
    _ ≤ 1 := (one_mul _).trans_le (Real.smoothTransition.le_one _)

private lemma erratumBump_eq_zero_of_not_mem {x : ℝ}
    (hx : x ∉ Set.Icc (5 * Real.pi / 16) (7 * Real.pi / 16)) : erratumBump x = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  dsimp only [erratumBump]
  rcases hx with hlt | hgt
  · have : (x - 5 * Real.pi / 16) / (Real.pi / 32) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]
  · have : (7 * Real.pi / 16 - x) / (Real.pi / 32) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]

private lemma erratumBump_eq_one {x : ℝ}
    (hx : x ∈ Set.Icc (11 * Real.pi / 32) (13 * Real.pi / 32)) : erratumBump x = 1 := by
  dsimp only [erratumBump]
  have h1 : 1 ≤ (x - 5 * Real.pi / 16) / (Real.pi / 32) := by
    rw [le_div_iff₀ (by positivity)]; linarith [hx.1]
  have h2 : 1 ≤ (7 * Real.pi / 16 - x) / (Real.pi / 32) := by
    rw [le_div_iff₀ (by positivity)]; linarith [hx.2]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma literalTrough_corr_integral_bound {y : ℤ → ℝ}
    (hy : IsNormalizedGrid 2 3 y) {b : ℝ} (hb_pos : 0 < b)
    (hb_lt : b < Real.pi / (2 * (gridJacksonDegree 2 3 y : ℝ) * gridMbar 2 3 y))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {K_corr : ℝ → ℝ} (hK_corr : IsLeftTrough 2 3 y b K_corr) :
    |∫ t in (-Real.pi)..Real.pi,
        (K_corr t - 1) * troughIntegrand 2 3 y b α t| ≤
      (gridMbar 2 3 y + 2) * b * Real.pi * gridPuncturedMax 2 3 y * gridKernelMax 2 3 y := by
  have hN1 : 1 ≤ gridJacksonDegree 2 3 y := one_le_gridJacksonDegree hy
  have hN_pos : (0 : ℝ) < gridJacksonDegree 2 3 y := by exact_mod_cast hN1
  have hMbar_gt : 2 < gridMbar 2 3 y := two_lt_gridMbar hy
  have hM_pos : 0 < gridPuncturedMax 2 3 y :=
    (gridPuncturedMin_pos hy).trans_le (gridPuncturedMin_le_max hy)
  have hMb_lt : gridMbar 2 3 y * b < Real.pi := by
    have h1 : (1 : ℝ) ≤ gridJacksonDegree 2 3 y := by exact_mod_cast hN1
    rw [lt_div_iff₀ (by positivity)] at hb_lt
    nlinarith [Real.pi_pos]
  have h2b_lt : 2 * b < Real.pi := by nlinarith
  have hF_cont : Continuous (troughIntegrand 2 3 y b α) :=
    continuous_troughIntegrand 2 3 y b α
  have hKc_cont : Continuous K_corr :=
    (hK_corr.2.1.of_le (WithTop.coe_le_coe.mpr (show (0 : ℕ∞) ≤ 4 by decide))).continuous
  set Gc : ℝ → ℝ := fun t ↦ (K_corr t - 1) * troughIntegrand 2 3 y b α t
  have hGc_cont : Continuous Gc := (hKc_cont.sub continuous_const).mul hF_cont
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hGc_cont.intervalIntegrable (-Real.pi) (-2 * b))
    (hGc_cont.intervalIntegrable (-2 * b) (gridMbar 2 3 y * b))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hGc_cont.intervalIntegrable (-Real.pi) (gridMbar 2 3 y * b))
    (hGc_cont.intervalIntegrable (gridMbar 2 3 y * b) Real.pi)
  have hL : ∫ t in (-Real.pi)..(-2 * b), Gc t = 0 := by
    have hcongr : ∫ t in (-Real.pi)..(-2 * b), Gc t =
        ∫ _ in (-Real.pi)..(-2 * b), (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp only [Gc]
        rw [hK_corr.2.2.2.2 t (Or.inl ht), sub_self, zero_mul]
    exact hcongr.trans intervalIntegral.integral_zero
  have hR : ∫ t in (gridMbar 2 3 y * b)..Real.pi, Gc t = 0 := by
    have hcongr : ∫ t in (gridMbar 2 3 y * b)..Real.pi, Gc t =
        ∫ _ in (gridMbar 2 3 y * b)..Real.pi, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp only [Gc]
        rw [hK_corr.2.2.2.2 t (Or.inr ht), sub_self, zero_mul]
    exact hcongr.trans intervalIntegral.integral_zero
  have hle : -2 * b ≤ gridMbar 2 3 y * b :=
    mul_le_mul_of_nonneg_right (by linarith [hMbar_gt]) hb_pos.le
  have hmid : |∫ t in (-2 * b)..(gridMbar 2 3 y * b), Gc t| ≤
      (gridMbar 2 3 y + 2) * b * Real.pi * gridPuncturedMax 2 3 y * gridKernelMax 2 3 y := by
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    have hpt : ∀ t ∈ Set.Icc (-2 * b) (gridMbar 2 3 y * b),
        |Gc t| ≤ Real.pi * gridPuncturedMax 2 3 y * gridKernelMax 2 3 y := by
      intro t _
      dsimp only [Gc]
      rw [abs_mul, troughIntegrand_eq_punctured hy b α t, abs_mul, abs_mul, abs_mul, abs_mul]
      have hK1 : |K_corr t - 1| ≤ 1 := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [(hK_corr.2.2.1 t).2], by linarith [(hK_corr.2.2.1 t).1]⟩
      have hP : |prodSinHalfPunctured 2 3 y t| ≤ gridPuncturedMax 2 3 y :=
        abs_prodSinHalfPunctured_le hy t
      have hW_bnd := kernel_convex_bounds (s := 2) (i₀ := 3) (y := y) hα0.le hα1.le t
      have hW : |α * jacksonKernel (gridJacksonDegree 2 3 y) (t - gridTargetDist 2 3 y) +
          (1 - α) * jacksonKernel (gridJacksonDegree 2 3 y) (t + gridTargetDist 2 3 y)| ≤
          Real.pi * gridKernelMax 2 3 y :=
        (abs_of_nonneg hW_bnd.1).trans_le hW_bnd.2
      have h12 : |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| ≤ 1 :=
        (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h123 : |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| ≤ 1 :=
        (mul_le_mul h12 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h1234 :
          |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
            |prodSinHalfPunctured 2 3 y t| ≤ gridPuncturedMax 2 3 y :=
        (mul_le_mul h123 hP (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h12345 :
          |Real.sin ((t - b) / 2)| * |Real.sin ((t + b) / 2)| * |Real.sin (t / 2)| *
            |prodSinHalfPunctured 2 3 y t| *
            |α * jacksonKernel (gridJacksonDegree 2 3 y) (t - gridTargetDist 2 3 y) +
             (1 - α) * jacksonKernel (gridJacksonDegree 2 3 y) (t + gridTargetDist 2 3 y)| ≤
            gridPuncturedMax 2 3 y * (Real.pi * gridKernelMax 2 3 y) :=
        mul_le_mul h1234 hW (abs_nonneg _) hM_pos.le
      exact (mul_le_mul hK1 h12345 (by positivity) zero_le_one).trans_eq (by ring)
    have hint_c : ∫ t in (-2 * b)..(gridMbar 2 3 y * b), |Gc t| ≤
        ∫ _ in (-2 * b)..(gridMbar 2 3 y * b),
          (Real.pi * gridPuncturedMax 2 3 y * gridKernelMax 2 3 y) :=
      intervalIntegral.integral_mono_on hle (hGc_cont.abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_c
    exact hint_c.trans_eq (by ring)
  have heq_gc : ∫ t in (-Real.pi)..Real.pi, Gc t =
      ∫ t in (-2 * b)..(gridMbar 2 3 y * b), Gc t := by
    rw [← hs2, ← hs1, hL, hR, zero_add, add_zero]
  change |∫ t in (-Real.pi)..Real.pi, Gc t| ≤ _
  rw [heq_gc]
  exact hmid

private lemma literalTrough_bump_integral_lower {y : ℤ → ℝ}
    (hy : IsNormalizedGrid 2 3 y)
    (hy1 : y 1 = Real.pi / 2) (hy2 : y 2 = Real.pi / 4)
    (hy3 : y 3 = 0) (hy4 : y 4 = -(Real.pi / 2))
    (hN_gt : (100 : ℝ) < gridJacksonDegree 2 3 y)
    {b : ℝ} (hb_pos : 0 < b) (h2b_lt : 2 * b < Real.pi / 16)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (Real.sin (Real.pi / 8) * Real.sin (5 * Real.pi / 32) *
      (Real.sin (Real.pi / 32) * Real.sin (Real.pi / 32) *
       Real.sin (5 * Real.pi / 32) * Real.sin (13 * Real.pi / 32))) *
    (3 * Real.pi / (16 * (gridJacksonDegree 2 3 y : ℝ) ^ 2 *
      (2 * (gridJacksonDegree 2 3 y : ℝ) ^ 2 + 1))) ≤
      ∫ t in (-Real.pi)..Real.pi, erratumBump t * (-troughIntegrand 2 3 y b α t) := by
  have hN1 : 1 ≤ gridJacksonDegree 2 3 y := one_le_gridJacksonDegree hy
  have hF_cont : Continuous (troughIntegrand 2 3 y b α) :=
    continuous_troughIntegrand 2 3 y b α
  have hnegF_nonneg : ∀ t ∈ Set.Icc (5 * Real.pi / 16) (7 * Real.pi / 16),
      0 ≤ -troughIntegrand 2 3 y b α t := by
    intro t ht
    rw [troughIntegrand_def]
    have hs_sub : 0 < Real.sin ((t - b) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    have hs_add : 0 < Real.sin ((t + b) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    have hPi_neg : prodSinHalf 2 y t < 0 := by
      have hset : Finset.Icc (1 : ℤ) (2 * ((2 : ℕ) : ℤ)) = {1, 2, 3, 4} := by decide
      rw [prodSinHalf_def, hset]
      simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, or_self,
        not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
        show (2 : ℤ) ≠ 3 by decide, show (2 : ℤ) ≠ 4 by decide,
        show (3 : ℤ) ≠ 4 by decide]
      rw [hy1, hy2, hy3, hy4]
      have hf1 : Real.sin ((t - Real.pi / 2) / 2) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
      have hf2 : 0 < Real.sin ((t - Real.pi / 4) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      have hf3 : 0 < Real.sin ((t - 0) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      have hf4 : 0 < Real.sin ((t - -(Real.pi / 2)) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
      have h234 : 0 < Real.sin ((t - Real.pi / 4) / 2) *
          (Real.sin ((t - 0) / 2) * Real.sin ((t - -(Real.pi / 2)) / 2)) :=
        mul_pos hf2 (mul_pos hf3 hf4)
      exact mul_neg_of_neg_of_pos hf1 h234
    have hW_nn := (kernel_convex_bounds (s := 2) (i₀ := 3) (y := y) hα0.le hα1.le t).1
    have h123 : Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * prodSinHalf 2 y t < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hs_sub hs_add) hPi_neg
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h123.le hW_nn)
  have hsub1 : ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
      erratumBump t * (-troughIntegrand 2 3 y b α t) ≤
      ∫ t in (-Real.pi)..Real.pi, erratumBump t * (-troughIntegrand 2 3 y b α t) := by
    refine intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
      ((erratumBump_contDiff.continuous.mul hF_cont.neg).intervalIntegrable _ _)
    refine ae_of_all _ fun t ↦ ?_
    dsimp only [Pi.zero_apply]
    by_cases ht : t ∈ Set.Icc (5 * Real.pi / 16) (7 * Real.pi / 16)
    · exact mul_nonneg (erratumBump_bounds t).1 (hnegF_nonneg t ht)
    · rw [erratumBump_eq_zero_of_not_mem ht, zero_mul]
  have hcongr1 : ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
      (-troughIntegrand 2 3 y b α t) =
      ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
        erratumBump t * (-troughIntegrand 2 3 y b α t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    rw [erratumBump_eq_one ht, one_mul]
  set c0 : ℝ :=
    Real.sin (Real.pi / 8) * Real.sin (5 * Real.pi / 32) *
      (Real.sin (Real.pi / 32) * Real.sin (Real.pi / 32) *
       Real.sin (5 * Real.pi / 32) * Real.sin (13 * Real.pi / 32))
  have hc0_pos : 0 < c0 := by
    have hp1 : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hp2 : 0 < Real.sin (5 * Real.pi / 32) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hp3 : 0 < Real.sin (Real.pi / 32) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hp4 : 0 < Real.sin (13 * Real.pi / 32) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    positivity
  have hpt_c0 : ∀ t ∈ Set.Icc (11 * Real.pi / 32) (13 * Real.pi / 32),
      c0 * (α * jacksonKernel (gridJacksonDegree 2 3 y) (t - gridTargetDist 2 3 y) +
        (1 - α) * jacksonKernel (gridJacksonDegree 2 3 y) (t + gridTargetDist 2 3 y)) ≤
        -troughIntegrand 2 3 y b α t := by
    intro t ht
    rw [troughIntegrand_def]
    have hs_sub : Real.sin (Real.pi / 8) ≤ Real.sin ((t - b) / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [ht.2]) (by linarith [ht.1])
    have hs_add : Real.sin (5 * Real.pi / 32) ≤ Real.sin ((t + b) / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [ht.2]) (by linarith [ht.1])
    have hPi_bound :
        Real.sin (Real.pi / 32) * Real.sin (Real.pi / 32) *
          Real.sin (5 * Real.pi / 32) * Real.sin (13 * Real.pi / 32) ≤
        -prodSinHalf 2 y t := by
      have hset : Finset.Icc (1 : ℤ) (2 * ((2 : ℕ) : ℤ)) = {1, 2, 3, 4} := by decide
      rw [prodSinHalf_def, hset]
      simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, or_self,
        not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
        show (2 : ℤ) ≠ 3 by decide, show (2 : ℤ) ≠ 4 by decide,
        show (3 : ℤ) ≠ 4 by decide]
      rw [hy1, hy2, hy3, hy4]
      have hf1 : Real.sin (Real.pi / 32) ≤ -Real.sin ((t - Real.pi / 2) / 2) := by
        rw [← Real.sin_neg, show -((t - Real.pi / 2) / 2) = (Real.pi / 2 - t) / 2 by ring]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [ht.1]) (by linarith [ht.2])
      have hf2 : Real.sin (Real.pi / 32) ≤ Real.sin ((t - Real.pi / 4) / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [ht.2]) (by linarith [ht.1])
      have hf3 : Real.sin (5 * Real.pi / 32) ≤ Real.sin ((t - 0) / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [ht.2]) (by linarith [ht.1])
      have hf4 : Real.sin (13 * Real.pi / 32) ≤ Real.sin ((t - -(Real.pi / 2)) / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [ht.2]) (by linarith [ht.1])
      have hp1 : 0 < Real.sin (Real.pi / 32) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hp2 : 0 < Real.sin (5 * Real.pi / 32) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hp3 : 0 < Real.sin (13 * Real.pi / 32) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hneg1 : 0 ≤ -Real.sin ((t - Real.pi / 2) / 2) := hp1.le.trans hf1
      have hpos2 : 0 ≤ Real.sin ((t - Real.pi / 4) / 2) := hp1.le.trans hf2
      have hpos3 : 0 ≤ Real.sin ((t - 0) / 2) := hp2.le.trans hf3
      have h12 := mul_le_mul hf1 hf2 hp1.le hneg1
      have h123 := mul_le_mul h12 hf3 hp2.le (mul_nonneg hneg1 hpos2)
      have h1234 := mul_le_mul h123 hf4 hp3.le (mul_nonneg (mul_nonneg hneg1 hpos2) hpos3)
      exact h1234.trans_eq (by ring)
    have hps1 : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hps2 : 0 < Real.sin (5 * Real.pi / 32) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hc0_pos' : 0 <
        Real.sin (Real.pi / 32) * Real.sin (Real.pi / 32) *
          Real.sin (5 * Real.pi / 32) * Real.sin (13 * Real.pi / 32) := by
      have hp1 : 0 < Real.sin (Real.pi / 32) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hp3 : 0 < Real.sin (13 * Real.pi / 32) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      positivity
    have ha12 := mul_le_mul hs_sub hs_add hps2.le (hps1.le.trans hs_sub)
    have ha123 : c0 ≤ Real.sin ((t - b) / 2) * Real.sin ((t + b) / 2) * (-prodSinHalf 2 y t) :=
      mul_le_mul ha12 hPi_bound hc0_pos'.le
        (mul_nonneg (hps1.le.trans hs_sub) (hps2.le.trans hs_add))
    have hW_nn := (kernel_convex_bounds (s := 2) (i₀ := 3) (y := y) hα0.le hα1.le t).1
    exact (mul_le_mul_of_nonneg_right ha123 hW_nn).trans_eq (by ring)
  have hint_ker :
      ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
        c0 * (α * jacksonKernel (gridJacksonDegree 2 3 y) (t - gridTargetDist 2 3 y) +
          (1 - α) * jacksonKernel (gridJacksonDegree 2 3 y) (t + gridTargetDist 2 3 y)) ≤
      ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32), (-troughIntegrand 2 3 y b α t) :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((continuous_const.mul
        ((continuous_const.mul
          ((continuous_jacksonKernel _).comp (continuous_id.sub continuous_const))).add
         (continuous_const.mul ((continuous_jacksonKernel _).comp
            (continuous_id.add continuous_const))))).intervalIntegrable _ _)
      (hF_cont.neg.intervalIntegrable _ _) hpt_c0
  have hlen : 3 * Real.pi / (gridJacksonDegree 2 3 y : ℝ) ≤
      13 * Real.pi / 32 - 11 * Real.pi / 32 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hk1 := integral_jacksonKernel_shift_ge_on_subinterval hN1 hlen (gridTargetDist 2 3 y)
  have hk2 := integral_jacksonKernel_shift_ge_on_subinterval hN1 hlen (-gridTargetDist 2 3 y)
  set cJ : ℝ := 3 * Real.pi / (16 * (gridJacksonDegree 2 3 y : ℝ) ^ 2 *
    (2 * (gridJacksonDegree 2 3 y : ℝ) ^ 2 + 1))
  have hk_comb : cJ ≤ ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
      (α * jacksonKernel (gridJacksonDegree 2 3 y) (t - gridTargetDist 2 3 y) +
       (1 - α) * jacksonKernel (gridJacksonDegree 2 3 y) (t + gridTargetDist 2 3 y)) := by
    have hi1 : IntervalIntegrable
        (fun t ↦ jacksonKernel (gridJacksonDegree 2 3 y) (t - gridTargetDist 2 3 y))
        volume (11 * Real.pi / 32) (13 * Real.pi / 32) :=
      ((continuous_jacksonKernel _).comp (continuous_id.sub continuous_const)).intervalIntegrable
        _ _
    have hi2 : IntervalIntegrable
        (fun t ↦ jacksonKernel (gridJacksonDegree 2 3 y) (t + gridTargetDist 2 3 y))
        volume (11 * Real.pi / 32) (13 * Real.pi / 32) :=
      ((continuous_jacksonKernel _).comp (continuous_id.add continuous_const)).intervalIntegrable
        _ _
    rw [intervalIntegral.integral_add (hi1.const_mul α) (hi2.const_mul (1 - α)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hk2' : cJ ≤ ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
        jacksonKernel (gridJacksonDegree 2 3 y) (t + gridTargetDist 2 3 y) := by
      have hk2_tmp := hk2
      simp only [sub_neg_eq_add] at hk2_tmp
      exact hk2_tmp
    calc cJ = α * cJ + (1 - α) * cJ := by ring
      _ ≤ α * (∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
            jacksonKernel (gridJacksonDegree 2 3 y) (t - gridTargetDist 2 3 y)) +
          (1 - α) * (∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
            jacksonKernel (gridJacksonDegree 2 3 y) (t + gridTargetDist 2 3 y)) :=
          add_le_add (mul_le_mul_of_nonneg_left hk1 hα0.le)
            (mul_le_mul_of_nonneg_left hk2' (sub_nonneg.mpr hα1.le))
  rw [intervalIntegral.integral_const_mul] at hint_ker
  calc c0 * cJ
      ≤ c0 * ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
          (α * jacksonKernel (gridJacksonDegree 2 3 y) (t - gridTargetDist 2 3 y) +
           (1 - α) * jacksonKernel (gridJacksonDegree 2 3 y) (t + gridTargetDist 2 3 y)) :=
        mul_le_mul_of_nonneg_left hk_comb hc0_pos.le
    _ ≤ ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
          (-troughIntegrand 2 3 y b α t) := hint_ker
    _ = ∫ t in (11 * Real.pi / 32)..(13 * Real.pi / 32),
          erratumBump t * (-troughIntegrand 2 3 y b α t) := hcongr1
    _ ≤ ∫ t in (-Real.pi)..Real.pi,
          erratumBump t * (-troughIntegrand 2 3 y b α t) := hsub1

private lemma counterexample_literal_on_grid {y : ℤ → ℝ}
    (hy : IsNormalizedGrid 2 3 y)
    (hy1 : y 1 = Real.pi / 2) (hy2 : y 2 = Real.pi / 4)
    (hy3 : y 3 = 0) (hy4 : y 4 = -(Real.pi / 2)) :
    ∃ (b : ℝ) (K : ℝ → ℝ),
      0 < b ∧
      b < Real.pi / (2 * (gridJacksonDegree 2 3 y : ℝ) * gridMbar 2 3 y) ∧
      IsLeftTroughLiteral 2 3 y b K ∧
      (0 < ∫ t in (-Real.pi)..Real.pi,
        K t * troughIntegrand 2 3 y b (gridAlpha 2 3 y b) t) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ x ∈ Set.Icc (-Real.pi) Real.pi,
        gridMbar 2 3 y * b < |x| ∧
        γ * rightTroughFun 2 3 y b x + (1 - γ) * K x ≠ 1) := by
  have hN1 : 1 ≤ gridJacksonDegree 2 3 y := one_le_gridJacksonDegree hy
  have hN_pos : (0 : ℝ) < gridJacksonDegree 2 3 y := by exact_mod_cast hN1
  have hMbar_gt : 2 < gridMbar 2 3 y := two_lt_gridMbar hy
  have hm_pos : 0 < gridPuncturedMin 2 3 y := gridPuncturedMin_pos hy
  have hmT_pos : 0 < gridKernelMin 2 3 y := gridKernelMin_pos hy
  have hM_pos : 0 < gridPuncturedMax 2 3 y := hm_pos.trans_le (gridPuncturedMin_le_max hy)
  have hMT_pos : 0 < gridKernelMax 2 3 y := hmT_pos.trans_le (gridKernelMin_le_max hy)
  have hd_eq : gridHalfNearestDist 3 y = Real.pi / 8 := by
    rw [gridHalfNearestDist_def]
    rw [show (3 - 1 : ℤ) = 2 by rfl, show (3 + 1 : ℤ) = 4 by rfl, hy2, hy4, neg_neg,
      min_eq_left (by linarith [Real.pi_pos])]
    ring
  have hN_gt : (100 : ℝ) < gridJacksonDegree 2 3 y := by
    have h40 := gridHalfNearestDist_gt_forty_div hy
    rw [hd_eq, div_lt_iff₀ hN_pos] at h40
    nlinarith [Real.pi_lt_d2]
  set c0 : ℝ :=
    Real.sin (Real.pi / 8) * Real.sin (5 * Real.pi / 32) *
      (Real.sin (Real.pi / 32) * Real.sin (Real.pi / 32) *
       Real.sin (5 * Real.pi / 32) * Real.sin (13 * Real.pi / 32))
  have hc0_pos : 0 < c0 := by
    have hp1 : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hp2 : 0 < Real.sin (5 * Real.pi / 32) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hp3 : 0 < Real.sin (Real.pi / 32) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hp4 : 0 < Real.sin (13 * Real.pi / 32) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    positivity
  set cJ : ℝ := 3 * Real.pi / (16 * (gridJacksonDegree 2 3 y : ℝ) ^ 2 *
    (2 * (gridJacksonDegree 2 3 y : ℝ) ^ 2 + 1))
  have hcJ_pos : 0 < cJ := by positivity
  set Cstar : ℝ := c0 * cJ
  have hCstar_pos : 0 < Cstar := mul_pos hc0_pos hcJ_pos
  set b_cap1 : ℝ := Real.pi / (2 * (gridJacksonDegree 2 3 y : ℝ) * gridMbar 2 3 y)
  set b_cap2 : ℝ := Cstar / (2 * (gridMbar 2 3 y + 2) * Real.pi *
    gridPuncturedMax 2 3 y * gridKernelMax 2 3 y)
  have hcap1_pos : 0 < b_cap1 := by positivity
  have hcap2_pos : 0 < b_cap2 := by positivity
  set b : ℝ := (1 / 2 : ℝ) * min b_cap1 b_cap2
  have hb_pos : 0 < b := mul_pos (by norm_num) (lt_min hcap1_pos hcap2_pos)
  have hb_lt1 : b < b_cap1 := by
    have hle := min_le_left b_cap1 b_cap2
    have hpos := lt_min hcap1_pos hcap2_pos
    dsimp only [b]
    linarith
  have hb_lt2 : b < b_cap2 := by
    have hle := min_le_right b_cap1 b_cap2
    have hpos := lt_min hcap1_pos hcap2_pos
    dsimp only [b]
    linarith
  have hMb_lt : gridMbar 2 3 y * b < Real.pi / 16 := by
    have h1 : (100 : ℝ) < gridJacksonDegree 2 3 y := hN_gt
    rw [lt_div_iff₀ (by positivity)] at hb_lt1
    nlinarith [Real.pi_pos]
  have h2b_lt : 2 * b < Real.pi / 16 := by nlinarith
  set K_corr : ℝ → ℝ := leftTroughFun 2 3 y b
  have hK_corr : IsLeftTrough 2 3 y b K_corr := isLeftTrough_leftTroughFun hy hb_pos hb_lt1
  set K_base : ℝ → ℝ := fun x ↦ K_corr x - erratumBump x
  set K : ℝ → ℝ := PeriodicExtension.periodicExtend (-Real.pi) (2 * Real.pi) K_base
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K := by
    refine periodicExtend_smooth_of_one_near_ends
      ((leftTroughFun_contDiff hy hb_pos hb_lt1).sub erratumBump_contDiff)
      (by positivity : 0 < Real.pi / 4) (by linarith [Real.pi_pos])
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hnot : x ∉ Set.Icc (5 * Real.pi / 16) (7 * Real.pi / 16) := by
        rw [Set.mem_Icc, not_and_or]; left; linarith [hx.2]
      have hKc : K_corr x = 1 := hK_corr.2.2.2.2 x (Or.inl ⟨hx.1, by linarith [hx.2]⟩)
      dsimp only [K_base]
      rw [hKc, erratumBump_eq_zero_of_not_mem hnot, sub_zero]
    · have hnot : x ∉ Set.Icc (5 * Real.pi / 16) (7 * Real.pi / 16) := by
        rw [Set.mem_Icc, not_and_or]; right; linarith [hx.1]
      have hKc : K_corr x = 1 := hK_corr.2.2.2.2 x (Or.inr ⟨by linarith [hx.1], hx.2⟩)
      dsimp only [K_base]
      rw [hKc, erratumBump_eq_zero_of_not_mem hnot, sub_zero]
  have hK_Icc : Set.EqOn K K_base (Set.Icc (-Real.pi) Real.pi) := by
    have hpi_eq : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have hbase := PeriodicExtension.eqOn_periodicExtend_Icc (a := -Real.pi) (P := 2 * Real.pi)
      (g := K_base) two_pi_pos_err ?_
    · rwa [hpi_eq] at hbase
    · rw [hpi_eq]
      dsimp only [K_base]
      have hper_pi := hK_corr.1 (-Real.pi)
      rw [hpi_eq] at hper_pi
      have hnotL : (-Real.pi) ∉ Set.Icc (5 * Real.pi / 16) (7 * Real.pi / 16) := by
        rw [Set.mem_Icc, not_and_or]; left; linarith [Real.pi_pos]
      have hnotR : Real.pi ∉ Set.Icc (5 * Real.pi / 16) (7 * Real.pi / 16) := by
        rw [Set.mem_Icc, not_and_or]; right; linarith [Real.pi_pos]
      rw [hper_pi, erratumBump_eq_zero_of_not_mem hnotL, erratumBump_eq_zero_of_not_mem hnotR]
  have hK_lit : IsLeftTroughLiteral 2 3 y b K := by
    refine ⟨PeriodicExtension.periodic_periodicExtend two_pi_pos_err.ne' K_base,
      hK_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (4 : ℕ∞) ≤ ⊤)),
      fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨z, hz_mem, hz_eq⟩ :=
        (PeriodicExtension.periodic_periodicExtend two_pi_pos_err.ne' K_base).exists_mem_Ico
          two_pi_pos_err x (-Real.pi)
      have hz_icc : z ∈ Set.Icc (-Real.pi) Real.pi := ⟨hz_mem.1, by linarith [hz_mem.2]⟩
      change 0 ≤ PeriodicExtension.periodicExtend (-Real.pi) (2 * Real.pi) K_base x ∧
        PeriodicExtension.periodicExtend (-Real.pi) (2 * Real.pi) K_base x ≤ 1
      rw [hz_eq]
      change 0 ≤ K z ∧ K z ≤ 1
      rw [hK_Icc hz_icc]
      dsimp only [K_base]
      by_cases hsupp : z ∈ Set.Icc (5 * Real.pi / 16) (7 * Real.pi / 16)
      · have hKc : K_corr z = 1 :=
          hK_corr.2.2.2.2 z (Or.inr ⟨by linarith [hsupp.1], by linarith [hsupp.2]⟩)
        rw [hKc]
        exact ⟨by linarith [(erratumBump_bounds z).2], by linarith [(erratumBump_bounds z).1]⟩
      · rw [erratumBump_eq_zero_of_not_mem hsupp, sub_zero]
        exact hK_corr.2.2.1 z
    · have hx_icc : x ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
      rw [hK_Icc hx_icc]
      dsimp only [K_base]
      rw [hK_corr.2.2.2.1 x hx,
        erratumBump_eq_zero_of_not_mem (by rw [Set.mem_Icc, not_and_or]; left; linarith [hx.2]),
        sub_zero]
    · rcases hx with hx | hx
      · have hx_icc : x ∈ Set.Icc (-Real.pi) Real.pi :=
          ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
        rw [hK_Icc hx_icc]
        dsimp only [K_base]
        rw [hK_corr.2.2.2.2 x (Or.inl hx),
          erratumBump_eq_zero_of_not_mem (by rw [Set.mem_Icc, not_and_or]; left; linarith [hx.2]),
          sub_zero]
      · exfalso
        have hMbar_pi := pi_lt_gridMbar hy
        linarith [hx.1, hx.2]
  refine ⟨b, K, hb_pos, hb_lt1, hK_lit, ?_, ?_⟩
  · set α : ℝ := gridAlpha 2 3 y b
    have hα0 : 0 < α := gridAlpha_pos hy hb_pos hb_lt1
    have hα1 : α < 1 := gridAlpha_lt_one hy hb_pos hb_lt1
    have hF_per : Function.Periodic (troughIntegrand 2 3 y b α) (2 * Real.pi) :=
      troughIntegrand_periodic 2 3 y b α
    have hF_cont : Continuous (troughIntegrand 2 3 y b α) :=
      continuous_troughIntegrand 2 3 y b α
    have hKc_cont : Continuous K_corr :=
      (hK_corr.2.1.of_le (WithTop.coe_le_coe.mpr (show (0 : ℕ∞) ≤ 4 by decide))).continuous
    have hint0 : ∫ t in (0 : ℝ)..(2 * Real.pi), troughIntegrand 2 3 y b α t = 0 :=
      integral_troughIntegrand_gridAlpha 2 3 y b
        (sub_ne_zero.mpr ((integral_troughIntegrand_zero_neg hy hb_pos hb_lt1).trans
          (integral_troughIntegrand_one_pos hy hb_pos hb_lt1)).ne')
    have hint_pi : ∫ t in (-Real.pi)..Real.pi, troughIntegrand 2 3 y b α t = 0 :=
      (intervalIntegral_neg_pi_pi_eq_zero_two_pi hF_per hF_cont).trans hint0
    have hsplit : ∫ t in (-Real.pi)..Real.pi, K t * troughIntegrand 2 3 y b α t =
        (∫ t in (-Real.pi)..Real.pi, (K_corr t - 1) * troughIntegrand 2 3 y b α t) +
          ∫ t in (-Real.pi)..Real.pi, erratumBump t * (-troughIntegrand 2 3 y b α t) := by
      have hcongr : ∫ t in (-Real.pi)..Real.pi, K t * troughIntegrand 2 3 y b α t =
          ∫ t in (-Real.pi)..Real.pi,
            (K_corr t - erratumBump t) * troughIntegrand 2 3 y b α t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
        rw [hK_Icc ht]
      have hint_kc : IntervalIntegrable
          (fun t ↦ (K_corr t - 1) * troughIntegrand 2 3 y b α t)
          volume (-Real.pi) Real.pi :=
        ((hKc_cont.sub continuous_const).mul hF_cont).intervalIntegrable _ _
      have hint_phi : IntervalIntegrable
          (fun t ↦ erratumBump t * (-troughIntegrand 2 3 y b α t))
          volume (-Real.pi) Real.pi :=
        (erratumBump_contDiff.continuous.mul hF_cont.neg).intervalIntegrable _ _
      have hint_F : IntervalIntegrable (troughIntegrand 2 3 y b α) volume (-Real.pi) Real.pi :=
        hF_cont.intervalIntegrable _ _
      have hsum3 :
          ∫ t in (-Real.pi)..Real.pi,
            (K_corr t - erratumBump t) * troughIntegrand 2 3 y b α t =
            ∫ t in (-Real.pi)..Real.pi,
              (((K_corr t - 1) * troughIntegrand 2 3 y b α t +
                erratumBump t * (-troughIntegrand 2 3 y b α t)) +
               troughIntegrand 2 3 y b α t) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hcongr, hsum3, intervalIntegral.integral_add (hint_kc.add hint_phi) hint_F,
        intervalIntegral.integral_add hint_kc hint_phi, hint_pi, add_zero]
    have hcorr_bnd := literalTrough_corr_integral_bound hy hb_pos hb_lt1 hα0 hα1 hK_corr
    have hphi_lower := literalTrough_bump_integral_lower hy hy1 hy2 hy3 hy4 hN_gt hb_pos h2b_lt
      hα0 hα1
    have hcorr_small : (gridMbar 2 3 y + 2) * b * Real.pi *
        gridPuncturedMax 2 3 y * gridKernelMax 2 3 y < Cstar / 2 := by
      have hden_pos : 0 < 2 * (gridMbar 2 3 y + 2) * Real.pi *
          gridPuncturedMax 2 3 y * gridKernelMax 2 3 y := by positivity
      have hb_eq : (gridMbar 2 3 y + 2) * b * Real.pi *
          gridPuncturedMax 2 3 y * gridKernelMax 2 3 y <
          (gridMbar 2 3 y + 2) * b_cap2 * Real.pi *
          gridPuncturedMax 2 3 y * gridKernelMax 2 3 y := by
        gcongr
      refine hb_eq.trans_eq ?_
      dsimp only [b_cap2]
      field_simp [hden_pos.ne']
    have hcorr_neg : -(Cstar / 2) <
        ∫ t in (-Real.pi)..Real.pi, (K_corr t - 1) * troughIntegrand 2 3 y b α t :=
      lt_of_lt_of_le (neg_lt_neg hcorr_small) (abs_le.mp hcorr_bnd).1
    rw [hsplit]
    have hsum_pos : 0 < -(Cstar / 2) + Cstar := by
      rw [show -(Cstar / 2) + Cstar = Cstar / 2 by ring]
      exact half_pos hCstar_pos
    exact hsum_pos.trans (add_lt_add_of_lt_of_le hcorr_neg hphi_lower)
  · intro γ hγ
    refine ⟨3 * Real.pi / 8, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_, ?_⟩
    · rw [abs_of_pos (by positivity)]
      linarith [Real.pi_pos]
    · have hKr : rightTroughFun 2 3 y b (3 * Real.pi / 8) = 1 :=
        (isRightTrough_rightTroughFun hy hb_pos hb_lt1).2.2.2.2 (3 * Real.pi / 8)
          (Or.inr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      have hKl : K (3 * Real.pi / 8) = 0 := by
        rw [hK_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
        dsimp only [K_base]
        have hKc : K_corr (3 * Real.pi / 8) = 1 :=
          hK_corr.2.2.2.2 (3 * Real.pi / 8)
            (Or.inr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        have hph : erratumBump (3 * Real.pi / 8) = 1 :=
          erratumBump_eq_one ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        rw [hKc, hph, sub_self]
      rw [hKr, hKl, mul_one, mul_zero, add_zero]
      exact hγ.2.ne

/-- **Compiling Counterexample to Literal Definition 2 (`[M̄, π]` vs. `[M̄ b, π]`)**:
on `erratumGrid` (`s = 2, i₀ = 3`), there exist `0 < b < π / (2 N M̄)` and a smooth
$2\pi$-periodic function `K` satisfying every condition of literal Definition 2
(`IsLeftTroughLiteral`), for which:
1. the Lemma 4 integral is **strictly positive** (`> 0`, contradicting Lemma 4's `< 0`), and
2. for every `γ ∈ (0, 1)`, the convex combination `γ K_{r,b} + (1 - γ) K` fails Lemma 5's boundary
   identity `K_b(x) = 1` on `M̄ b < |x| ≤ π` (taking value `γ < 1` at `x = 3π / 8`). -/
theorem counterexample_literal_lemma4_and_lemma5 :
    ∃ (b : ℝ) (K : ℝ → ℝ),
      0 < b ∧
      b < Real.pi / (2 * (gridJacksonDegree 2 3 erratumGrid : ℝ) * gridMbar 2 3 erratumGrid) ∧
      IsLeftTroughLiteral 2 3 erratumGrid b K ∧
      (0 < ∫ t in (-Real.pi)..Real.pi,
        K t * troughIntegrand 2 3 erratumGrid b (gridAlpha 2 3 erratumGrid b) t) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ x ∈ Set.Icc (-Real.pi) Real.pi,
        gridMbar 2 3 erratumGrid * b < |x| ∧
        γ * rightTroughFun 2 3 erratumGrid b x + (1 - γ) * K x ≠ 1) :=
  counterexample_literal_on_grid isNormalizedGrid_erratumGrid
    (by simp [erratumGrid]) (by simp [erratumGrid])
    (by simp [erratumGrid]) (by simp [erratumGrid])

end Papers.arxiv_1404_6338
