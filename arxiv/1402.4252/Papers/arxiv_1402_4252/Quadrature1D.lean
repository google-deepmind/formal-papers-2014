module

/- Source paper attribution (adapted work):
   Adapted from: José A. Carrillo, Alina Chertock, Yanghong Huang,
   "A Finite-Volume Method for Nonlinear Nonlocal Equations with a Gradient Flow Structure",
   arXiv:1402.4252v2, https://arxiv.org/abs/1402.4252, DOI 10.4208/cicp.160214.010814a.
   Copyright (c) 2014 José A. Carrillo, Alina Chertock, Yanghong Huang (retained under CC BY 3.0),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties (see
   Sections 5-6 of the license). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1402_4252.FiniteVolume1D

/-!
# Quadrature and Convolution Truncation Error Estimates in 1D

Formalization of the 1D quadrature and nonlocal convolution truncation error estimates
(Equation (2.8) and singular-kernel variants) of Carrillo, Chertock, and Huang
(`arXiv:1402.4252v2`, Subsection 2.1), extending `Papers.«arxiv-1402.4252».FiniteVolume1D`.

## Main declarations

- `eval_reconstructedPoly1D_cellCenter`: exact midpoint evaluation on cell reconstruction.
- `abs_integral_sub_midpoint_kernel_le`: $O(\Delta x^3)$ midpoint quadrature error bound.
- `abs_integral_sub_trapezoidal_kernel_le`: $O(\Delta x^3)$ trapezoidal quadrature error bound.
- `abs_integral_kernel_mul_sub_center_le`: $O(\Delta x^3)$ antisymmetric first-moment bound.
- `abs_sum_integral_reconstructedPoly1D_sub_discrete_le`: global $O(\Delta x^2)$ convolution
  truncation estimate (Equation (2.8)).
- `integral_kernel_mul_sub_center_self_eq_zero`: exact self-cell cancellation for even kernels.
- `abs_integral_kernel_mul_sub_center_self_rpow_le` and
  `abs_integral_kernel_mul_sub_center_ne_rpow_le`: $O(\Delta x^{2 - \alpha})$ singular bounds.

## Source correspondence

- `arxiv_preprint.tex` (Subsection 2.1, lines 215–285):
  Equation (2.8) and singular power-law kernel bounds (`0 < α < 1`).
-/

@[expose] public section

namespace Papers.arxiv_1402_4252

open NumericalAnalysis.FiniteVolume

section QuadratureAndTruncation

/-- Exact midpoint evaluation of `H'` on the piecewise linear cell reconstruction. -/
theorem eval_reconstructedPoly1D_cellCenter (H' : ℝ → ℝ) (ρ s : ℤ → ℝ) (dx : ℝ) (j : ℤ) :
    H' (reconstructedPoly1D ρ s dx j (cellCenter dx j)) = H' (ρ j) := by
  rw [reconstructedPoly1D_cellCenter]

private lemma intervalIntegrable_shift {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v)) :
    IntervalIntegrable (fun t ↦ f ((u + v) / 2 + t)) MeasureTheory.volume 0 ((v - u) / 2) ∧
      IntervalIntegrable (fun t ↦ f ((u + v) / 2 - t)) MeasureTheory.volume 0 ((v - u) / 2) := by
  have hh : 0 ≤ (v - u) / 2 := by linarith
  refine ⟨(hcont.comp (by fun_prop : Continuous (fun t ↦ (u + v) / 2 + t)).continuousOn
    fun t ht ↦ ?_).intervalIntegrable, (hcont.comp (by fun_prop : Continuous
    (fun t ↦ (u + v) / 2 - t)).continuousOn fun t ht ↦ ?_).intervalIntegrable⟩ <;>
  · rw [Set.uIcc_of_le hh] at ht; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩

private lemma integral_symm_fold {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v)) :
    ∫ x in u..v, f x =
      ∫ t in (0 : ℝ)..((v - u) / 2), (f ((u + v) / 2 + t) + f ((u + v) / 2 - t)) := by
  have ⟨hp, hn⟩ := intervalIntegrable_shift huv hcont
  have hf : IntervalIntegrable f MeasureTheory.volume u v := by
    rw [← Set.uIcc_of_le huv] at hcont; exact hcont.intervalIntegrable
  have hr : ∫ x in ((u + v) / 2)..v, f x =
      ∫ t in (0 : ℝ)..((v - u) / 2), f ((u + v) / 2 + t) := by
    have hc := intervalIntegral.integral_comp_add_left f ((u + v) / 2) (a := (0 : ℝ))
      (b := (v - u) / 2)
    rw [add_zero, show (u + v) / 2 + (v - u) / 2 = v by ring] at hc; exact hc.symm
  have hl : ∫ x in u..((u + v) / 2), f x =
      ∫ t in (0 : ℝ)..((v - u) / 2), f ((u + v) / 2 - t) := by
    have hc := intervalIntegral.integral_comp_sub_left f ((u + v) / 2) (a := (0 : ℝ))
      (b := (v - u) / 2)
    rw [sub_zero, show (u + v) / 2 - (v - u) / 2 = u by ring] at hc; exact hc.symm
  have hs1 : Set.uIcc u ((u + v) / 2) ⊆ Set.uIcc u v := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le huv]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hs2 : Set.uIcc ((u + v) / 2) v ⊆ Set.uIcc u v := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le huv]
    exact Set.Icc_subset_Icc_left (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.mono_set hs1) (hf.mono_set hs2),
    hl, hr, add_comm, intervalIntegral.integral_add hp hn]

private lemma abs_symm_second_diff_le {f f' f'' : ℝ → ℝ} {u v M₂ a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc u v)) (hf : ∀ x ∈ Set.Ioo u v, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo u v, HasDerivAt f' (f'' x) x) (hbound : ∀ x ∈ Set.Ioo u v, |f'' x| ≤ M₂)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (v - u) / 2) :
    |f ((u + v) / 2 + b) + f ((u + v) / 2 - b) -
        (f ((u + v) / 2 + a) + f ((u + v) / 2 - a))| ≤ M₂ * (b ^ 2 - a ^ 2) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let m := (u + v) / 2; have hm : m = (u + v) / 2 := rfl
    let g : ℝ → ℝ := fun s ↦ f (m + s) + f (m - s)
    obtain ⟨s, hs, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g
      (fun s ↦ f' (m + s) - f' (m - s)) hlt
      ((hcont.comp (by fun_prop : Continuous (fun s ↦ m + s)).continuousOn fun s hs ↦
        ⟨by linarith [hs.1, hm], by linarith [hs.2, hm]⟩).add
      (hcont.comp (by fun_prop : Continuous (fun s ↦ m - s)).continuousOn fun s hs ↦
        ⟨by linarith [hs.2, hm], by linarith [hs.1, hm]⟩))
      (fun s hs ↦ (((hf (m + s) ⟨by linarith [hs.1, hm], by linarith [hs.2, hm]⟩).comp s
        ((hasDerivAt_id' s).const_add m)).fun_add ((hf (m - s) ⟨by linarith [hs.2, hm],
        by linarith [hs.1, hm]⟩).comp s ((hasDerivAt_id' s).const_sub m))).congr_deriv (by ring))
      (fun r ↦ r ^ 2) (fun r ↦ 2 * r) (by fun_prop) (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
    have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
    have hsub : Set.Icc (m - s) (m + s) ⊆ Set.Ioo u v := fun _ hx ↦
      ⟨by linarith [hx.1, hs.2, hm], by linarith [hx.2, hs.2, hm]⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith)
      (fun x hx ↦ (hf' x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf' x (hsub (Set.Ioo_subset_Icc_self hx)))
    have hgt : g b - g a = f'' ξ * (b ^ 2 - a ^ 2) := by
      rw [show f' (m + s) - f' (m - s) = f'' ξ * (2 * s) by
        rw [show (m + s) - (m - s) = 2 * s by ring] at hslope
        rw [hslope, div_mul_cancel₀ _ (by linarith)]] at hratio
      exact mul_right_cancel₀ (by linarith : (2 * s : ℝ) ≠ 0) (by linarith)
    have hnn : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
    change |g b - g a| ≤ M₂ * (b ^ 2 - a ^ 2); rw [hgt, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (hbound ξ (hsub (Set.Ioo_subset_Icc_self hξ))) hnn

private lemma contDiffOn_shift_hasDeriv {W : ℝ → ℝ} {x₀ u v : ℝ}
    (hW : ContDiffOn ℝ 2 W (Set.Icc (x₀ - v) (x₀ - u))) :
    ContinuousOn (fun s ↦ W (x₀ - s)) (Set.Icc u v) ∧
      (∀ s ∈ Set.Ioo u v, HasDerivAt (fun s ↦ W (x₀ - s)) (-deriv W (x₀ - s)) s) ∧
      (∀ s ∈ Set.Ioo u v,
        HasDerivAt (fun s ↦ -deriv W (x₀ - s)) (iteratedDeriv 2 W (x₀ - s)) s) := by
  have hW_oo := hW.mono Set.Ioo_subset_Icc_self
  have hW'_oo : ContDiffOn ℝ 1 (deriv W) (Set.Ioo (x₀ - v) (x₀ - u)) :=
    hW_oo.deriv_of_isOpen isOpen_Ioo (by norm_num)
  refine ⟨hW.continuousOn.comp (by fun_prop : Continuous (fun s ↦ x₀ - s)).continuousOn
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hz : x₀ - s ∈ Set.Ioo (x₀ - v) (x₀ - u) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ((((hW_oo.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt
      (by norm_num)).hasDerivAt).comp s ((hasDerivAt_id' s).const_sub x₀)).congr_deriv (by ring)
  · have hz : x₀ - s ∈ Set.Ioo (x₀ - v) (x₀ - u) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((((hW'_oo.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt
      one_ne_zero).hasDerivAt).comp s ((hasDerivAt_id' s).const_sub x₀)).neg).congr_deriv
      (by ring)

/-- Midpoint quadrature error bound on cell `i` for a $C^2$ kernel `W`. -/
theorem abs_integral_sub_midpoint_kernel_le {W : ℝ → ℝ} {dx x_j M₂ : ℝ} {i : ℤ} (hdx : 0 < dx)
    (hW : ContDiffOn ℝ 2 W (Set.Icc (x_j - cellRightEdge dx i) (x_j - cellLeftEdge dx i)))
    (hM₂ : ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
      ‖iteratedDeriv 2 W (x_j - x)‖ ≤ M₂) :
    |(∫ s in cellLeftEdge dx i..cellRightEdge dx i, W (x_j - s)) -
        dx * W (x_j - cellCenter dx i)| ≤ (M₂ / 24) * dx ^ 3 := by
  set u := cellLeftEdge dx i; set v := cellRightEdge dx i
  have huv := cellLeftEdge_lt_cellRightEdge hdx i
  obtain ⟨hcont, hf, hf'⟩ := contDiffOn_shift_hasDeriv hW
  have hm_eq : (u + v) / 2 = cellCenter dx i := (cellCenter_eq_midpoint dx i).symm
  have hvu_eq : v - u = dx := cellRightEdge_sub_cellLeftEdge dx i
  have hh : 0 ≤ (v - u) / 2 := by linarith
  have ⟨hp, hn⟩ := intervalIntegrable_shift huv.le hcont
  rw [integral_symm_fold huv.le hcont,
    show (∫ t in (0 : ℝ)..((v - u) / 2), (W (x_j - ((u + v) / 2 + t)) +
        W (x_j - ((u + v) / 2 - t)))) - dx * W (x_j - cellCenter dx i) =
      ∫ t in (0 : ℝ)..((v - u) / 2), (W (x_j - ((u + v) / 2 + t)) +
        W (x_j - ((u + v) / 2 - t)) - (W (x_j - ((u + v) / 2 + 0)) +
        W (x_j - ((u + v) / 2 - 0)))) by
    rw [intervalIntegral.integral_sub (hp.add hn) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hm_eq, hvu_eq]; simp only [add_zero, sub_zero]
    ring]
  refine ((intervalIntegral.abs_integral_le_integral_abs hh).trans
    (intervalIntegral.integral_mono_on hh ((hp.add hn).sub intervalIntegrable_const).abs
      ((by fun_prop : Continuous (fun t : ℝ ↦ M₂ * t ^ 2)).intervalIntegrable 0 ((v - u) / 2))
      fun t ht ↦ ?_)).trans_eq
    (by rw [intervalIntegral.integral_const_mul, integral_pow, hvu_eq]; norm_num; ring)
  simpa using abs_symm_second_diff_le hcont hf hf'
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hM₂ x (Set.Ioo_subset_Icc_self hx))
    le_rfl ht.1 ht.2

/-- Trapezoidal quadrature error bound on cell `i` for a $C^2$ kernel `W`. -/
theorem abs_integral_sub_trapezoidal_kernel_le {W : ℝ → ℝ} {dx x_j M₂ : ℝ} {i : ℤ} (hdx : 0 < dx)
    (hW : ContDiffOn ℝ 2 W (Set.Icc (x_j - cellRightEdge dx i) (x_j - cellLeftEdge dx i)))
    (hM₂ : ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
      ‖iteratedDeriv 2 W (x_j - x)‖ ≤ M₂) :
    |(∫ s in cellLeftEdge dx i..cellRightEdge dx i, W (x_j - s)) -
        (dx / 2) * (W (x_j - cellLeftEdge dx i) + W (x_j - cellRightEdge dx i))| ≤
      (M₂ / 12) * dx ^ 3 := by
  set u := cellLeftEdge dx i; set v := cellRightEdge dx i
  have huv := cellLeftEdge_lt_cellRightEdge hdx i
  obtain ⟨hcont, hf, hf'⟩ := contDiffOn_shift_hasDeriv hW
  have hvu_eq : v - u = dx := cellRightEdge_sub_cellLeftEdge dx i
  have hh : 0 ≤ (v - u) / 2 := by linarith
  have ⟨hp, hn⟩ := intervalIntegrable_shift huv.le hcont
  rw [integral_symm_fold huv.le hcont,
    show (∫ t in (0 : ℝ)..((v - u) / 2), (W (x_j - ((u + v) / 2 + t)) +
        W (x_j - ((u + v) / 2 - t)))) - (dx / 2) * (W (x_j - u) + W (x_j - v)) =
      ∫ t in (0 : ℝ)..((v - u) / 2), (W (x_j - ((u + v) / 2 + t)) +
        W (x_j - ((u + v) / 2 - t)) - (W (x_j - u) + W (x_j - v))) by
    rw [intervalIntegral.integral_sub (hp.add hn) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hvu_eq]; simp only [sub_zero]; ring]
  refine ((intervalIntegral.abs_integral_le_integral_abs hh).trans
    (intervalIntegral.integral_mono_on hh ((hp.add hn).sub intervalIntegrable_const).abs
      ((by fun_prop : Continuous (fun t : ℝ ↦ M₂ * (((v - u) / 2) ^ 2 - t ^ 2))).intervalIntegrable
        0 ((v - u) / 2)) fun t ht ↦ ?_)).trans_eq ?_
  · have hbd := abs_symm_second_diff_le hcont hf hf'
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hM₂ x (Set.Ioo_subset_Icc_self hx))
      ht.1 ht.2 le_rfl
    rw [show (u + v) / 2 - (v - u) / 2 = u by ring, show (u + v) / 2 + (v - u) / 2 = v by ring,
      add_comm (W (x_j - v)), abs_sub_comm] at hbd; exact hbd
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable 0 ((v - u) / 2)),
      intervalIntegral.integral_const, smul_eq_mul, integral_pow, hvu_eq]; norm_num; ring

/-- Antisymmetric first-moment integral bound on cell `i`. -/
theorem abs_integral_kernel_mul_sub_center_le {W : ℝ → ℝ} {dx x_j M₁ : ℝ} {i : ℤ} (hdx : 0 < dx)
    (hW : ContDiffOn ℝ 1 W (Set.Icc (x_j - cellRightEdge dx i) (x_j - cellLeftEdge dx i)))
    (hM₁ : ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i), ‖deriv W (x_j - x)‖ ≤ M₁) :
    |∫ s in cellLeftEdge dx i..cellRightEdge dx i, W (x_j - s) * (s - cellCenter dx i)| ≤
      (M₁ / 12) * dx ^ 3 := by
  set u := cellLeftEdge dx i; set v := cellRightEdge dx i
  have huv := cellLeftEdge_lt_cellRightEdge hdx i
  have hvu : v - u = dx := cellRightEdge_sub_cellLeftEdge dx i
  have hh : 0 ≤ (v - u) / 2 := by linarith
  have hcont : ContinuousOn (fun s ↦ W (x_j - s) * (s - (u + v) / 2)) (Set.Icc u v) :=
    (hW.continuousOn.comp (by fun_prop : Continuous (fun s ↦ x_j - s)).continuousOn
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).mul
      (continuous_id.sub continuous_const).continuousOn
  have ⟨hp, hn⟩ := intervalIntegrable_shift huv.le hcont
  have hW_oo := hW.mono Set.Ioo_subset_Icc_self
  rw [cellCenter_eq_midpoint dx i, integral_symm_fold huv.le hcont,
    show ∫ t in (0 : ℝ)..((v - u) / 2),
        (W (x_j - ((u + v) / 2 + t)) * ((u + v) / 2 + t - (u + v) / 2) +
          W (x_j - ((u + v) / 2 - t)) * ((u + v) / 2 - t - (u + v) / 2)) =
      ∫ t in (0 : ℝ)..((v - u) / 2),
        (W (x_j - ((u + v) / 2 + t)) - W (x_j - ((u + v) / 2 - t))) * t from
      intervalIntegral.integral_congr fun t _ ↦ by ring]
  have hint_sub : IntervalIntegrable (fun t : ℝ ↦
      (W (x_j - ((u + v) / 2 + t)) - W (x_j - ((u + v) / 2 - t))) * t)
      MeasureTheory.volume 0 ((v - u) / 2) := (hp.add hn).congr_uIoo fun t _ ↦ by dsimp only; ring
  refine ((intervalIntegral.abs_integral_le_integral_abs hh).trans
    (intervalIntegral.integral_mono_on hh hint_sub.abs ((by fun_prop :
      Continuous (fun t : ℝ ↦ 2 * M₁ * t ^ 2)).intervalIntegrable 0 ((v - u) / 2))
      fun t ht ↦ ?_)).trans_eq
    (by rw [intervalIntegral.integral_const_mul, integral_pow, hvu]; norm_num; ring)
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · simp
  · have hsub_oo : Set.Ioo (x_j - ((u + v) / 2 + t)) (x_j - ((u + v) / 2 - t)) ⊆
        Set.Ioo (x_j - v) (x_j - u) := fun _ hx ↦
      ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.2]⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W (deriv W) (by linarith)
      (hW.continuousOn.mono fun _ hx ↦ ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.2]⟩)
      (fun z hz ↦ ((hW_oo.contDiffAt (isOpen_Ioo.mem_nhds
        (hsub_oo hz))).differentiableAt one_ne_zero).hasDerivAt)
    have hdiff : W (x_j - ((u + v) / 2 + t)) - W (x_j - ((u + v) / 2 - t)) =
        -(deriv W ξ * (2 * t)) := by
      rw [show (x_j - ((u + v) / 2 - t)) - (x_j - ((u + v) / 2 + t)) = 2 * t by ring] at hslope
      linarith [show W (x_j - ((u + v) / 2 - t)) - W (x_j - ((u + v) / 2 + t)) =
        deriv W ξ * (2 * t) by rw [hslope, div_mul_cancel₀ _ (by linarith)]]
    have hM := hM₁ (x_j - ξ) (Set.Ioo_subset_Icc_self
      ⟨by have := (hsub_oo hξ).2; linarith, by have := (hsub_oo hξ).1; linarith⟩)
    rw [show x_j - (x_j - ξ) = ξ by ring, Real.norm_eq_abs] at hM
    rw [abs_mul, hdiff, abs_neg, abs_mul, abs_of_pos htpos, abs_of_pos (by linarith : 0 < 2 * t)]
    nlinarith

/-- Global `O(dx^2)` convolution truncation error bound for Equation (2.8). -/
theorem abs_sum_integral_reconstructedPoly1D_sub_discrete_le {W : ℝ → ℝ} {ρ slope : ℤ → ℝ}
    {M : ℕ} {dx R₀ R₁ M₁ M₂ : ℝ} {j : ℤ} (hdx : 0 < dx)
    (hW : ∀ i ∈ Finset.Icc (-(M : ℤ)) M, ContDiffOn ℝ 2 W
      (Set.Icc (cellCenter dx j - cellRightEdge dx i) (cellCenter dx j - cellLeftEdge dx i)))
    (hρ : ∀ i ∈ Finset.Icc (-(M : ℤ)) M, |ρ i| ≤ R₀)
    (hs : ∀ i ∈ Finset.Icc (-(M : ℤ)) M, |slope i| ≤ R₁)
    (hM₁ : ∀ i ∈ Finset.Icc (-(M : ℤ)) M,
      ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i), ‖deriv W (cellCenter dx j - x)‖ ≤ M₁)
    (hM₂ : ∀ i ∈ Finset.Icc (-(M : ℤ)) M,
      ∀ x ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
        ‖iteratedDeriv 2 W (cellCenter dx j - x)‖ ≤ M₂) :
    |(∑ i ∈ Finset.Icc (-(M : ℤ)) M, ∫ s in cellLeftEdge dx i..cellRightEdge dx i,
          W (cellCenter dx j - s) * reconstructedPoly1D ρ slope dx i s) -
        dx * ∑ i ∈ Finset.Icc (-(M : ℤ)) M, W (cellCenter dx (j - i)) * ρ i| ≤
      ((2 * (M : ℝ) + 1) * dx) * (R₀ * M₂ / 24 + R₁ * M₁ / 12) * dx ^ 2 := by
  have hterm : ∀ i ∈ Finset.Icc (-(M : ℤ)) M,
      |(∫ s in cellLeftEdge dx i..cellRightEdge dx i,
          W (cellCenter dx j - s) * reconstructedPoly1D ρ slope dx i s) -
          dx * (W (cellCenter dx (j - i)) * ρ i)| ≤ (R₀ * M₂ / 24 + R₁ * M₁ / 12) * dx ^ 3 :=
    fun i hi ↦ by
    have hWi := hW i hi; have huv := cellLeftEdge_lt_cellRightEdge hdx i
    have hmaps : Set.MapsTo (fun s : ℝ ↦ cellCenter dx j - s)
        (Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i))
        (Set.Icc (cellCenter dx j - cellRightEdge dx i) (cellCenter dx j - cellLeftEdge dx i)) :=
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hint1 : IntervalIntegrable (fun s ↦ W (cellCenter dx j - s)) MeasureTheory.volume
        (cellLeftEdge dx i) (cellRightEdge dx i) := by
      have hc := hWi.continuousOn.comp
        (by fun_prop : Continuous (fun s ↦ cellCenter dx j - s)).continuousOn hmaps
      rw [← Set.uIcc_of_le huv.le] at hc; exact hc.intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ W (cellCenter dx j - s) * (s - cellCenter dx i))
        MeasureTheory.volume (cellLeftEdge dx i) (cellRightEdge dx i) :=
      hint1.mul_continuousOn (continuous_id.sub continuous_const).continuousOn
    rw [show (∫ s in cellLeftEdge dx i..cellRightEdge dx i,
          W (cellCenter dx j - s) * reconstructedPoly1D ρ slope dx i s) =
        ρ i * (∫ s in cellLeftEdge dx i..cellRightEdge dx i, W (cellCenter dx j - s)) +
          slope i * (∫ s in cellLeftEdge dx i..cellRightEdge dx i,
            W (cellCenter dx j - s) * (s - cellCenter dx i)) by
        rw [show (fun s ↦ W (cellCenter dx j - s) * reconstructedPoly1D ρ slope dx i s) =
            fun s ↦ ρ i * W (cellCenter dx j - s) +
              slope i * (W (cellCenter dx j - s) * (s - cellCenter dx i)) by
          funext s; rw [reconstructedPoly1D_def]; ring,
          intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul],
      show cellCenter dx (j - i) = cellCenter dx j - cellCenter dx i by
        rw [cellCenter_def, cellCenter_def, cellCenter_def, Int.cast_sub]; ring,
      show ρ i * (∫ s in cellLeftEdge dx i..cellRightEdge dx i, W (cellCenter dx j - s)) +
          slope i * (∫ s in cellLeftEdge dx i..cellRightEdge dx i,
            W (cellCenter dx j - s) * (s - cellCenter dx i)) -
          dx * (W (cellCenter dx j - cellCenter dx i) * ρ i) =
        ρ i * ((∫ s in cellLeftEdge dx i..cellRightEdge dx i, W (cellCenter dx j - s)) -
            dx * W (cellCenter dx j - cellCenter dx i)) +
          slope i * (∫ s in cellLeftEdge dx i..cellRightEdge dx i,
            W (cellCenter dx j - s) * (s - cellCenter dx i)) by ring]
    exact ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans
      ((add_le_add (mul_le_mul (hρ i hi) (abs_integral_sub_midpoint_kernel_le hdx hWi (hM₂ i hi))
          (abs_nonneg _) ((abs_nonneg _).trans (hρ i hi)))
        (mul_le_mul (hs i hi) (abs_integral_kernel_mul_sub_center_le hdx (hWi.of_le (by norm_num))
          (hM₁ i hi)) (abs_nonneg _) ((abs_nonneg _).trans (hs i hi)))).trans_eq (by ring))
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_eq ?_
  rw [Finset.sum_const, show (Finset.Icc (-(M : ℤ)) M).card = 2 * M + 1 by
    rw [Int.card_Icc]; omega, nsmul_eq_mul]; push_cast; ring

private lemma integral_abs_sub_rpow_cell {dx r : ℝ} (hdx : 0 < dx) (hr : -1 < r) (i : ℤ) :
    ∫ s in cellLeftEdge dx i..cellRightEdge dx i, |s - cellCenter dx i| ^ r =
      2 * (dx / 2) ^ (r + 1) / (r + 1) := by
  set m := cellCenter dx i; set h := dx / 2; have hh : 0 < h := by positivity
  have hshift : ∫ s in cellLeftEdge dx i..cellRightEdge dx i, |s - m| ^ r =
      ∫ u in (-h)..h, |u| ^ r := by
    have hc := intervalIntegral.integral_comp_add_right (fun s : ℝ ↦ |s - m| ^ r) m (a := -h)
      (b := h)
    rw [show -h + m = cellLeftEdge dx i by
        rw [cellLeftEdge_def]; dsimp [m, h]; rw [cellCenter_def]; ring,
      show h + m = cellRightEdge dx i by
        rw [cellRightEdge_def]; dsimp [m, h]; rw [cellCenter_def]; ring] at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun u _ ↦ by simp
  have hpos_int : ∫ u in (0 : ℝ)..h, |u| ^ r = h ^ (r + 1) / (r + 1) := by
    have heq : (∫ u in (0 : ℝ)..h, |u| ^ r) = ∫ u in (0 : ℝ)..h, u ^ r :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hh.le] at hu; rw [abs_of_nonneg hu.1]
    rw [heq, integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]
  have hneg_int : ∫ u in (-h)..(0 : ℝ), |u| ^ r = h ^ (r + 1) / (r + 1) := by
    have hc := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ |u| ^ r) (a := -h) (b := 0)
    rw [neg_zero, neg_neg] at hc
    rw [show (∫ u in (-h)..(0 : ℝ), |u| ^ r) = ∫ u in (-h)..(0 : ℝ), |(-u)| ^ r from
      intervalIntegral.integral_congr fun u _ ↦ by rw [abs_neg], hc, hpos_int]
  have hint_pos : IntervalIntegrable (fun u : ℝ ↦ |u| ^ r) MeasureTheory.volume 0 h :=
    (intervalIntegral.intervalIntegrable_rpow' hr).congr_uIoo fun u hu ↦ by
      rw [Set.uIoo_of_le hh.le] at hu; rw [abs_of_pos hu.1]
  have hint_neg : IntervalIntegrable (fun u : ℝ ↦ |u| ^ r) MeasureTheory.volume (-h) 0 := by
    have hc := hint_pos.symm.comp_sub_left 0; rw [sub_zero, sub_eq_neg_add, add_zero] at hc
    exact hc.congr_uIoo fun u _ ↦ by simp only [zero_sub, abs_neg]
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos,
    hneg_int, hpos_int]; ring

/-- Symmetry cancellation at `i = j` for even (possibly singular) kernels `W`. -/
theorem integral_kernel_mul_sub_center_self_eq_zero {W : ℝ → ℝ} {dx : ℝ} {j : ℤ}
    (heven : ∀ z, W (-z) = W z) :
    ∫ s in cellLeftEdge dx j..cellRightEdge dx j,
      W (cellCenter dx j - s) * (s - cellCenter dx j) = 0 := by
  set m := cellCenter dx j; set h := dx / 2
  have hshift : ∫ s in cellLeftEdge dx j..cellRightEdge dx j, W (m - s) * (s - m) =
      ∫ u in (-h)..h, W (-u) * u := by
    have hc := intervalIntegral.integral_comp_add_right (fun s ↦ W (m - s) * (s - m)) m (a := -h)
      (b := h)
    rw [show -h + m = cellLeftEdge dx j by
        rw [cellLeftEdge_def]; dsimp [m, h]; rw [cellCenter_def]; ring,
      show h + m = cellRightEdge dx j by
        rw [cellRightEdge_def]; dsimp [m, h]; rw [cellCenter_def]; ring] at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf
  have hneg : ∫ u in (-h)..h, W (-u) * u = -∫ u in (-h)..h, W (-u) * u := by
    have hc := intervalIntegral.integral_comp_neg (fun u ↦ W (-u) * u) (a := -h) (b := h)
    rw [neg_neg] at hc
    calc ∫ u in (-h)..h, W (-u) * u = ∫ u in (-h)..h, -(W (- -u) * (-u)) :=
          intervalIntegral.integral_congr fun u _ ↦ by rw [neg_neg, heven u]; ring
      _ = -∫ u in (-h)..h, W (- -u) * (-u) := intervalIntegral.integral_neg
      _ = -∫ u in (-h)..h, W (-u) * u := by rw [hc]
  linarith

/-- Singular power-law kernel self-cell bound (`α < 1`, including `0 < α < 1`). -/
theorem abs_integral_kernel_mul_sub_center_self_rpow_le {W : ℝ → ℝ} {dx α C : ℝ} {j : ℤ}
    (hdx : 0 < dx) (hα1 : α < 1) (hW : ∀ z ≠ 0, |W z| ≤ C * |z| ^ (-α))
    (hint : IntervalIntegrable (fun s ↦ W (cellCenter dx j - s) * (s - cellCenter dx j))
      MeasureTheory.volume (cellLeftEdge dx j) (cellRightEdge dx j)) :
    |∫ s in cellLeftEdge dx j..cellRightEdge dx j,
        W (cellCenter dx j - s) * (s - cellCenter dx j)| ≤
      (2 * C / (2 - α)) * (dx / 2) ^ (2 - α) := by
  have huv := (cellLeftEdge_lt_cellRightEdge hdx j).le
  have hpoint : ∀ s ∈ Set.Icc (cellLeftEdge dx j) (cellRightEdge dx j),
      |W (cellCenter dx j - s) * (s - cellCenter dx j)| ≤ C * |s - cellCenter dx j| ^ (1 - α) :=
    fun s _ ↦ by
      rcases eq_or_ne s (cellCenter dx j) with rfl | hsm
      · simp only [sub_self, mul_zero, abs_zero, Real.zero_rpow (by linarith : (1 : ℝ) - α ≠ 0),
          le_refl]
      · have hWs := hW (cellCenter dx j - s) (sub_ne_zero.mpr hsm.symm)
        rw [abs_sub_comm (cellCenter dx j) s] at hWs
        have hpos : 0 < |s - cellCenter dx j| := abs_pos.mpr (sub_ne_zero.mpr hsm)
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hWs hpos.le).trans_eq (by
          rw [mul_assoc]; nth_rw 2 [← Real.rpow_one |s - cellCenter dx j|]
          rw [← Real.rpow_add hpos, neg_add_eq_sub])
  rw [← (by rw [intervalIntegral.integral_const_mul,
    integral_abs_sub_rpow_cell hdx (by linarith : (-1 : ℝ) < 1 - α) j,
    show (1 : ℝ) - α + 1 = 2 - α by ring]; ring :
      ∫ s in cellLeftEdge dx j..cellRightEdge dx j, C * |s - cellCenter dx j| ^ (1 - α) =
        (2 * C / (2 - α)) * (dx / 2) ^ (2 - α))]
  exact (intervalIntegral.abs_integral_le_integral_abs huv).trans
    (intervalIntegral.integral_mono_on huv hint.abs ((continuous_const.mul
      ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by linarith))).intervalIntegrable _ _) hpoint)

/-- Singular power-law kernel off-diagonal / adjacent cell bound for `i ≠ j` (`0 < α < 1`). -/
theorem abs_integral_kernel_mul_sub_center_ne_rpow_le {W : ℝ → ℝ} {dx α C : ℝ} {i j : ℤ}
    (hdx : 0 < dx) (hα0 : 0 < α) (hα1 : α < 1) (hij : i ≠ j)
    (hW : ∀ z ≠ 0, |W z| ≤ C * |z| ^ (-α))
    (hint : IntervalIntegrable (fun s ↦ W (cellCenter dx j - s) * (s - cellCenter dx i))
      MeasureTheory.volume (cellLeftEdge dx i) (cellRightEdge dx i)) :
    |∫ s in cellLeftEdge dx i..cellRightEdge dx i,
        W (cellCenter dx j - s) * (s - cellCenter dx i)| ≤ C * (dx / 2) ^ (2 - α) ∧
      C * (dx / 2) ^ (2 - α) ≤ (2 * C / (2 - α)) * (dx / 2) ^ (2 - α) := by
  have huv := (cellLeftEdge_lt_cellRightEdge hdx i).le; have hh : 0 < dx / 2 := by positivity
  have hC0 : 0 ≤ C := (abs_nonneg _).trans
    (by simpa [abs_one, Real.one_rpow] using hW 1 one_ne_zero)
  have hpoint : ∀ s ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
      |W (cellCenter dx j - s) * (s - cellCenter dx i)| ≤
        C * (dx / 2) ^ (-α) * |s - cellCenter dx i| := fun s hs ↦ by
    have hs_bd : |s - cellCenter dx i| ≤ dx / 2 := by
      rw [cellLeftEdge_def, cellRightEdge_def] at hs; rw [cellCenter_def, abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hji_ge : (1 : ℝ) ≤ |(j : ℝ) - i| := by
      have h1 : (1 : ℝ) ≤ ((|j - i| : ℤ) : ℝ) := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij.symm)
      simpa [Int.cast_abs, Int.cast_sub] using h1
    have hdist_ge : dx / 2 ≤ |cellCenter dx j - s| := by
      have hxm : dx ≤ |cellCenter dx j - cellCenter dx i| := by
        rw [cellCenter_def, cellCenter_def, ← sub_mul, abs_mul, abs_of_pos hdx]
        exact le_mul_of_one_le_left hdx.le hji_ge
      have hrev := abs_sub_abs_le_abs_sub (cellCenter dx j - cellCenter dx i) (s - cellCenter dx i)
      rw [show cellCenter dx j - cellCenter dx i - (s - cellCenter dx i) =
        cellCenter dx j - s by ring] at hrev; linarith
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hW _ (fun hz ↦ by
      rw [hz, abs_zero] at hdist_ge; linarith)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hh hdist_ge (neg_nonpos.mpr hα0.le)) hC0)) (abs_nonneg _)
  have habs_int : ∫ s in cellLeftEdge dx i..cellRightEdge dx i,
      C * (dx / 2) ^ (-α) * |s - cellCenter dx i| = C * (dx / 2) ^ (2 - α) := by
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_abs_sub_rpow_cell hdx (by norm_num : (-1 : ℝ) < 1) i
    simp only [Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num] at h1
    rw [h1, show 2 * (dx / 2) ^ (2 : ℝ) / 2 = (dx / 2) ^ (2 : ℝ) by ring, mul_assoc,
      ← Real.rpow_add hh, neg_add_eq_sub]
  refine ⟨?_, mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith [hα1])).mpr
    (by nlinarith [hα0, hC0])) (Real.rpow_nonneg hh.le _)⟩
  rw [← habs_int]; exact (intervalIntegral.abs_integral_le_integral_abs huv).trans
    (intervalIntegral.integral_mono_on huv hint.abs ((continuous_const.mul (continuous_abs.comp
      (continuous_id.sub continuous_const))).intervalIntegrable _ _) hpoint)

end QuadratureAndTruncation

end Papers.arxiv_1402_4252
