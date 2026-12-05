module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dehghani, B. Mojaveri, "Generalized
   $su(2)$ coherent states for the Landau levels and their nonclassical properties",
   arXiv:1404.3838 (v1), https://arxiv.org/abs/1404.3838, DOI:
   https://doi.org/10.1140/epjd/e2013-40550-2. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_3838.Defs

import Papers.arxiv_1404_3838.CoherentStates
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Meijer `G` Mellin–Barnes Moments for Generalized `su(2)` Coherent States (`arXiv:1404.3838v1`)

This module develops the Mellin–Barnes contour shift, vertical-strip decay bounds, Mellin
transform evaluation of the weight kernel `weightMeijerKernel`, and the radial moment integral
`radial_moment_integral_eq` (`Text.TEX:336-345`, Eq. 17) used for the resolution of the identity.
-/

namespace Papers.arxiv_1404_3838

open Filter MeasureTheory Set
open scoped Topology Interval ComplexConjugate FourierTransform

noncomputable section

public section

/-- Upper parameter vector `[-(n + 1)]` of the resolution-of-identity Meijer `G` weight. -/
def weightAParam (n : ℕ) : Fin 1 → ℝ := ![-((n : ℝ) + 1)]

theorem weightAParam_def (n : ℕ) : weightAParam n = ![-((n : ℝ) + 1)] := by rfl

/-- Lower parameter vector `[0, n - 1, n - 1, ..., n + r - 3, n + r - 3]` of length `2r - 1`
for the resolution-of-identity Meijer `G` weight. -/
def weightBParams (n r : ℕ) : Fin (2 * r - 1) → ℝ :=
  fun j ↦ if j.1 = 0 then 0 else ((n + (j.1 - 1) / 2 - 1 : ℕ) : ℝ)

theorem weightBParams_def (n r : ℕ) (j : Fin (2 * r - 1)) :
    weightBParams n r j = if j.1 = 0 then 0 else ((n + (j.1 - 1) / 2 - 1 : ℕ) : ℝ) := by rfl

/-- Mellin–Barnes Gamma-quotient kernel for the resolution-of-identity Meijer `G` weight. -/
def weightMeijerKernel (n r : ℕ) (u : ℂ) : ℂ :=
  Complex.meijerGKernel (2 * r - 1) 1 (fun j ↦ (weightAParam n j : ℂ))
    (fun j ↦ (weightBParams n r j : ℂ)) u

theorem weightMeijerKernel_def (n r : ℕ) (u : ℂ) :
    weightMeijerKernel n r u =
      Complex.meijerGKernel (2 * r - 1) 1 (fun j ↦ (weightAParam n j : ℂ))
        (fun j ↦ (weightBParams n r j : ℂ)) u := by rfl

/-- Pole separation for the Meijer `G` parameters `(weightAParam n, weightBParams n r)`. -/
theorem weightMeijerGSeparated (n r : ℕ) :
    Real.MeijerGSeparated (2 * r - 1) 1 (weightAParam n) (weightBParams n r) := by
  rw [Real.meijerGSeparated_iff]
  refine ⟨le_rfl, le_rfl, fun j k _ _ ↦ ?_⟩
  fin_cases j
  have h1 : 1 - weightAParam n 0 = (n : ℝ) + 2 := by
    simp only [weightAParam_def, Matrix.cons_val_zero]; ring
  have h2 : 0 ≤ weightBParams n r k := by
    rw [weightBParams_def]; split_ifs <;> positivity
  change -weightBParams n r k < 1 - weightAParam n 0
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma norm_gamma_strip_le {α β : ℝ} (hα : 0 < α) (_hαβ : α ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, α ≤ s.re → s.re ≤ β →
      ‖Complex.Gamma s‖ ≤ C * (1 + s.im ^ 2)⁻¹ := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.Gamma (x + 2)) (Icc α β) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (Real.differentiableAt_Gamma (fun m hm ↦ by
        have := x.2.1; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)).continuousAt.comp
        (by fun_prop))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let c₀ : ℝ := min (α ^ 2) 1 * min ((α + 1) ^ 2) 1
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let M' : ℝ := max M 1
  refine ⟨M' / c₀, div_pos (by positivity) hc₀, fun s hs1 hs2 ↦ ?_⟩
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs1; linarith
  have hs1_ne : s + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hgamma2 : Complex.Gamma (s + 2) = (s + 1) * s * Complex.Gamma s := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one _ hs1_ne,
      Complex.Gamma_add_one _ hs_ne]; ring
  have hnorm_g2 : ‖Complex.Gamma (s + 2)‖ ≤ M' := by
    have h1 : ‖Complex.Gamma (s + 2)‖ ≤ Real.Gamma (s.re + 2) := by
      simpa using Complex.norm_Gamma_le_Gamma_re (by simp; linarith : 0 < (s + 2).re)
    exact h1.trans ((le_abs_self _).trans ((hM s.re ⟨hs1, hs2⟩).trans (le_max_left _ _)))
  have hsq1 : min (α ^ 2) 1 * (1 + s.im ^ 2) ≤ ‖s‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [min_le_left (α ^ 2) 1, min_le_right (α ^ 2) 1, sq_nonneg s.im,
      le_min (sq_nonneg α) zero_le_one]
  have hsq2 : min ((α + 1) ^ 2) 1 * (1 + s.im ^ 2) ≤ ‖s + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    nlinarith [min_le_left ((α + 1) ^ 2) 1, min_le_right ((α + 1) ^ 2) 1, sq_nonneg s.im,
      le_min (sq_nonneg (α + 1)) zero_le_one]
  have hmin_prod : min (α ^ 2) 1 * min ((α + 1) ^ 2) 1 ≤ 1 := by
    have h1 : 0 ≤ min (α ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    calc min (α ^ 2) 1 * min ((α + 1) ^ 2) 1 ≤ min (α ^ 2) 1 * 1 :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) h1
      _ ≤ 1 := by linarith [min_le_right (α ^ 2) 1]
  have hprod : c₀ * (1 + s.im ^ 2) ≤ ‖s + 1‖ * ‖s‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc (c₀ * (1 + s.im ^ 2)) ^ 2
        = (min (α ^ 2) 1 * (1 + s.im ^ 2)) * (min ((α + 1) ^ 2) 1 * (1 + s.im ^ 2)) *
            (min (α ^ 2) 1 * min ((α + 1) ^ 2) 1) := by dsimp [c₀]; ring
      _ ≤ ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 * 1 := by gcongr
      _ = (‖s + 1‖ * ‖s‖) ^ 2 := by ring
  rw [show (M' / c₀) * (1 + s.im ^ 2)⁻¹ = M' / (c₀ * (1 + s.im ^ 2)) by field_simp,
    le_div_iff₀ (by positivity)]
  calc ‖Complex.Gamma s‖ * (c₀ * (1 + s.im ^ 2))
      ≤ ‖Complex.Gamma s‖ * (‖s + 1‖ * ‖s‖) := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖Complex.Gamma (s + 2)‖ := by rw [hgamma2, norm_mul, norm_mul]; ring
    _ ≤ M' := hnorm_g2

private lemma norm_weightMeijerKernel_strip_le {n r : ℕ} (_hn : 1 ≤ n) (hr : 1 ≤ r)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : σ₂ < (n : ℝ) + 2) (hσ₁₂ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, σ₁ ≤ w.re → w.re ≤ σ₂ →
      ‖weightMeijerKernel n r w‖ ≤ C * ((1 + w.im ^ 2) ^ 2)⁻¹ := by
  obtain ⟨C₁, hC₁, hG₁⟩ := norm_gamma_strip_le hσ₁ hσ₁₂
  obtain ⟨C₂, hC₂, hG₂⟩ := norm_gamma_strip_le (α := (n : ℝ) + 2 - σ₂)
    (β := (n : ℝ) + 2 - σ₁) (by linarith) (by linarith)
  have hb_bound : ∀ j : Fin (2 * r - 1), ∃ M : ℝ, 0 < M ∧
      ∀ w : ℂ, σ₁ ≤ w.re → w.re ≤ σ₂ →
        ‖Complex.Gamma ((weightBParams n r j : ℂ) + w)‖ ≤ M := by
    intro j
    have hb_nonneg : 0 ≤ weightBParams n r j := by
      rw [weightBParams_def]; split_ifs <;> positivity
    have hcont : ContinuousOn (fun x : ℝ ↦ Real.Gamma (weightBParams n r j + x)) (Icc σ₁ σ₂) :=
      continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun x ↦
        (Real.differentiableAt_Gamma (fun m hm ↦ by
          have := x.2.1; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)).continuousAt.comp
          (by fun_prop))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max M 1, by positivity, fun w hw1 hw2 ↦ ?_⟩
    have hre : ((weightBParams n r j : ℂ) + w).re = weightBParams n r j + w.re := by simp
    have h1 : ‖Complex.Gamma ((weightBParams n r j : ℂ) + w)‖ ≤
        Real.Gamma (weightBParams n r j + w.re) := by
      rw [← hre]; exact Complex.norm_Gamma_le_Gamma_re (by rw [hre]; linarith)
    exact h1.trans ((le_abs_self _).trans ((hM w.re ⟨hw1, hw2⟩).trans (le_max_left _ _)))
  choose M hM_pos hM_le using hb_bound
  let j₀ : Fin (2 * r - 1) := ⟨0, by omega⟩
  let P_rest : ℝ := ∏ j ∈ Finset.univ.erase j₀, M j
  have hP_pos : 0 < P_rest := Finset.prod_pos fun j _ ↦ hM_pos j
  refine ⟨C₁ * C₂ * P_rest, by positivity, fun w hw1 hw2 ↦ ?_⟩
  have hK_eq : weightMeijerKernel n r w =
      Complex.Gamma w * Complex.Gamma (((n : ℝ) + 2 : ℂ) - w) *
        ∏ j ∈ Finset.univ.erase j₀, Complex.Gamma ((weightBParams n r j : ℂ) + w) := by
    rw [weightMeijerKernel_def, Complex.meijerGKernel_def, Fin.prod_univ_one]
    simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, weightAParam_def, Matrix.cons_val_zero]
    have hq1 : (∏ j : Fin (2 * r - 1), if j.1 < 2 * r - 1 then
        Complex.Gamma ((weightBParams n r j : ℂ) + w)
        else (Complex.Gamma (1 - (weightBParams n r j : ℂ) - w))⁻¹) =
        Complex.Gamma w * ∏ j ∈ Finset.univ.erase j₀,
          Complex.Gamma ((weightBParams n r j : ℂ) + w) := by
      have hsimp : (∏ j : Fin (2 * r - 1), if j.1 < 2 * r - 1 then
          Complex.Gamma ((weightBParams n r j : ℂ) + w)
          else (Complex.Gamma (1 - (weightBParams n r j : ℂ) - w))⁻¹) =
          ∏ j : Fin (2 * r - 1), Complex.Gamma ((weightBParams n r j : ℂ) + w) :=
        Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.2 h
      rw [hsimp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      simp [j₀, weightBParams_def]
    have ha0 : 1 - ((-((n : ℝ) + 1) : ℝ) : ℂ) - w = ((n : ℝ) + 2 : ℂ) - w := by
      push_cast; ring
    rw [hq1, ha0]; ring
  rw [hK_eq, norm_mul, norm_mul]
  have hb1 := hG₁ w hw1 hw2
  have hb2 := hG₂ (((n : ℝ) + 2 : ℂ) - w) (by simp; linarith) (by simp; linarith)
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofNat,
    zero_add, zero_sub, neg_sq] at hb2
  have hb3 : ‖∏ j ∈ Finset.univ.erase j₀, Complex.Gamma ((weightBParams n r j : ℂ) + w)‖ ≤
      P_rest := by
    dsimp only [P_rest]
    exact (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hM_le j w hw1 hw2)
  calc ‖Complex.Gamma w‖ * ‖Complex.Gamma (((n : ℝ) + 2 : ℂ) - w)‖ *
        ‖∏ j ∈ Finset.univ.erase j₀, Complex.Gamma ((weightBParams n r j : ℂ) + w)‖
      ≤ (C₁ * (1 + w.im ^ 2)⁻¹) * (C₂ * (1 + w.im ^ 2)⁻¹) * P_rest := by gcongr
    _ = C₁ * C₂ * P_rest * ((1 + w.im ^ 2)⁻¹ * (1 + w.im ^ 2)⁻¹) := by ring
    _ = C₁ * C₂ * P_rest * ((1 + w.im ^ 2) ^ 2)⁻¹ := by rw [← mul_inv, ← sq]

/-- Complex differentiability of `weightMeijerKernel n r` in the strip `0 < Re(w) < n + 2`. -/
theorem differentiableAt_weightMeijerKernel {n r : ℕ} (_hn : 1 ≤ n) (_hr : 1 ≤ r)
    {w : ℂ} (hw1 : 0 < w.re) (hw2 : w.re < (n : ℝ) + 2) :
    DifferentiableAt ℂ (weightMeijerKernel n r) w := by
  have hfun : weightMeijerKernel n r = fun u ↦
      (∏ j : Fin (2 * r - 1), Complex.Gamma ((weightBParams n r j : ℂ) + u)) *
        Complex.Gamma (1 - (weightAParam n 0 : ℂ) - u) := by
    ext u
    rw [weightMeijerKernel_def, Complex.meijerGKernel_def, Fin.prod_univ_one]
    simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.2 h
  rw [hfun]
  refine (DifferentiableAt.fun_finsetProd fun j _ ↦ ?_).mul ?_
  · have hb_nonneg : 0 ≤ weightBParams n r j := by
      rw [weightBParams_def]; split_ifs <;> positivity
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp w (differentiableAt_id.const_add _)
    have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  · simp only [weightAParam_def, Matrix.cons_val_zero]
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp w
      ((differentiableAt_const _).sub differentiableAt_id)
    have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Vertical decay bound for `weightMeijerKernel n r` along `Re(w) = σ ∈ (0, n + 2)`. -/
theorem norm_weightMeijerKernel_vertical_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {σ : ℝ} (hσ1 : 0 < σ) (hσ2 : σ < (n : ℝ) + 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖weightMeijerKernel n r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨C, hC, hstrip⟩ := norm_weightMeijerKernel_strip_le hn hr hσ1 hσ2 le_rfl
  refine ⟨C, hC, fun t ↦ ?_⟩
  have hk := hstrip ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)
  simp only [Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, add_zero, Complex.add_im, Complex.mul_im, zero_add] at hk
  have hT : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hsq : ((1 + t ^ 2) ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]; nlinarith
  exact hk.trans (mul_le_mul_of_nonneg_left hsq hC.le)

private lemma integrable_vertical_weightMeijerKernel {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {x σ : ℝ} (hx : 0 < x) (hσ1 : 0 < σ) (hσ2 : σ < (n : ℝ) + 2) :
    Integrable (fun t : ℝ ↦
      (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        weightMeijerKernel n r ((σ : ℂ) + (t : ℂ) * Complex.I)) volume := by
  obtain ⟨C, _, hbound⟩ := norm_weightMeijerKernel_vertical_le hn hr hσ1 hσ2
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        weightMeijerKernel n r ((σ : ℂ) + (t : ℂ) * Complex.I)) volume := by
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ -((σ : ℂ) + z * Complex.I)) (t : ℂ) :=
      ((differentiableAt_id.mul (differentiableAt_const _)).const_add _).neg
    have hcpow : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (-((σ : ℂ) + z * Complex.I))) (t : ℂ) :=
      DifferentiableAt.const_cpow hlin (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    have hK : DifferentiableAt ℂ (fun z : ℂ ↦ weightMeijerKernel n r ((σ : ℂ) + z * Complex.I))
        (t : ℂ) :=
      (differentiableAt_weightMeijerKernel hn hr (by simp [hσ1]) (by simp [hσ2])).comp (t : ℂ)
        ((differentiableAt_id.mul (differentiableAt_const _)).const_add _)
    exact ((hcpow.mul hK).hasDerivAt.comp_ofReal).continuousAt
  refine (integrable_inv_one_add_sq.const_mul (x ^ (-σ) * C)).mono' hmeas
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ := by simp
  rw [hre]
  calc x ^ (-σ) * ‖weightMeijerKernel n r ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ x ^ (-σ) * (C * (1 + t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (hbound t) (Real.rpow_nonneg hx.le _)
    _ = x ^ (-σ) * C * (1 + t ^ 2)⁻¹ := by ring

/-- Contour invariance of the Mellin-inversion integral for `weightMeijerKernel n r` across any
vertical abscissa `σ ∈ (0, n + 2)`. -/
theorem mellinInv_weightMeijerKernel_eq_of_mem_Ioo {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {x σ : ℝ} (hx : 0 < x) (hσ1 : 0 < σ) (hσ2 : σ < (n : ℝ) + 2) :
    mellinInv σ (weightMeijerKernel n r) x =
      (Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x : ℂ) := by
  have hsep := weightMeijerGSeparated n r
  rw [Real.ofReal_meijerG_eq_mellinInv hx hsep]
  set σ₀ : ℝ := Real.meijerGAbscissa (2 * r - 1) 1 (weightAParam n) (weightBParams n r)
  have hvalid := Real.meijerGValidAbscissa_iff.mp (Real.meijerGValidAbscissa_meijerGAbscissa hsep)
  have hσ₀_pos : 0 < σ₀ := by
    simpa [weightBParams_def] using hvalid.2.2.1 ⟨0, by omega⟩ (by omega)
  have hσ₀_lt : σ₀ < (n : ℝ) + 2 := by
    have h0 := hvalid.2.2.2 0 Nat.zero_lt_one
    have ha0 : weightAParam n 0 = -((n : ℝ) + 1) := by simp [weightAParam_def]
    rw [ha0] at h0; linarith
  rw [mellinInv, mellinInv]
  congr 1
  simp_rw [smul_eq_mul, ← weightMeijerKernel_def]
  let F : ℂ → ℂ := fun w ↦ (x : ℂ) ^ (-w) * weightMeijerKernel n r w
  have hint_σ := integrable_vertical_weightMeijerKernel hn hr hx hσ1 hσ2
  have hint_σ₀ := integrable_vertical_weightMeijerKernel hn hr hx hσ₀_pos hσ₀_lt
  have hlim_σ : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint_σ tendsto_neg_atTop_atBot tendsto_id
  have hlim_σ₀ : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, F ((σ₀ : ℂ) + (t : ℂ) * Complex.I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint_σ₀ tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨C, _, hstrip⟩ := norm_weightMeijerKernel_strip_le hn hr
    (lt_min hσ₀_pos hσ1) (max_lt hσ₀_lt hσ2) min_le_max
  have hdiff : ∀ T : ℝ,
      Complex.I * ((∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * Complex.I))) =
      (∫ u in σ₀..σ, F ((u : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ u in σ₀..σ, F ((u : ℂ) + (-T : ℝ) * Complex.I)) := by
    intro T
    let z₁ : ℂ := (σ₀ : ℂ) + (-T : ℝ) * Complex.I
    let z₂ : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z₁ z₂
      (fun w hw ↦ by
        have hw_uIcc : w.re ∈ uIcc σ₀ σ := by simpa [z₁, z₂] using hw.1
        rw [Set.mem_uIcc] at hw_uIcc
        have hw_re1 : min σ₀ σ ≤ w.re := by
          rcases hw_uIcc with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [min_le_left σ₀ σ, min_le_right σ₀ σ]
        have hw_re2 : w.re ≤ max σ₀ σ := by
          rcases hw_uIcc with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [le_max_left σ₀ σ, le_max_right σ₀ σ]
        have hcpow : DifferentiableAt ℂ (fun u : ℂ ↦ (x : ℂ) ^ (-u)) w :=
          DifferentiableAt.const_cpow differentiableAt_id.neg
            (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
        have hK := differentiableAt_weightMeijerKernel hn hr
          (lt_of_lt_of_le (lt_min hσ₀_pos hσ1) hw_re1)
          (lt_of_le_of_lt hw_re2 (max_lt hσ₀_lt hσ2))
        exact (hcpow.mul hK).differentiableWithinAt)
    have hz1_re : z₁.re = σ₀ := by simp [z₁]
    have hz1_im : z₁.im = -T := by simp [z₁]
    have hz2_re : z₂.re = σ := by simp [z₂]
    have hz2_im : z₂.im = T := by simp [z₂]
    rw [hz1_re, hz1_im, hz2_re, hz2_im] at hrect
    simp only [smul_eq_mul] at hrect
    linear_combination hrect
  have hhoriz : ∀ (s : ℝ → ℝ), (∀ T : ℝ, s T = T ∨ s T = -T) →
      Tendsto (fun T : ℝ ↦ ∫ u in σ₀..σ, F ((u : ℂ) + (s T : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro s hs
    let M_x : ℝ := max (x ^ (-min σ₀ σ)) (x ^ (-max σ₀ σ))
    have hM_x : 0 ≤ M_x := le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun T : ℝ ↦ (M_x * C * |σ - σ₀|) * ((1 + T ^ 2) ^ 2)⁻¹)
      (fun _ ↦ norm_nonneg _) (fun T ↦ ?_) ?_
    · calc ‖∫ u in σ₀..σ, F ((u : ℂ) + (s T : ℂ) * Complex.I)‖
          ≤ (M_x * C * ((1 + T ^ 2) ^ 2)⁻¹) * |σ - σ₀| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
            have hu_icc := Set.uIoc_subset_uIcc hu
            rw [Set.mem_uIcc] at hu_icc
            have hu1 : min σ₀ σ ≤ u := by
              rcases hu_icc with ⟨h, _⟩ | ⟨h, _⟩ <;>
                linarith [min_le_left σ₀ σ, min_le_right σ₀ σ]
            have hu2 : u ≤ max σ₀ σ := by
              rcases hu_icc with ⟨_, h⟩ | ⟨_, h⟩ <;>
                linarith [le_max_left σ₀ σ, le_max_right σ₀ σ]
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
            have hre : (-((u : ℂ) + (s T : ℂ) * Complex.I)).re = -u := by simp
            rw [hre]
            have hxrpow : x ^ (-u) ≤ M_x := by
              rcases le_total x 1 with hx1 | hx1
              · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (neg_le_neg hu2)).trans
                  (le_max_right _ _)
              · exact (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hu1)).trans
                  (le_max_left _ _)
            have hk := hstrip ((u : ℂ) + (s T : ℂ) * Complex.I) (by simp [hu1]) (by simp [hu2])
            have him_sq : (((u : ℂ) + (s T : ℂ) * Complex.I).im) ^ 2 = T ^ 2 := by
              simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
              rcases hs T with hT | hT <;> simp [hT]
            rw [him_sq] at hk
            calc x ^ (-u) * ‖weightMeijerKernel n r ((u : ℂ) + (s T : ℂ) * Complex.I)‖
                ≤ M_x * (C * ((1 + T ^ 2) ^ 2)⁻¹) := mul_le_mul hxrpow hk (norm_nonneg _) hM_x
              _ = M_x * C * ((1 + T ^ 2) ^ 2)⁻¹ := by ring
      _ = (M_x * C * |σ - σ₀|) * ((1 + T ^ 2) ^ 2)⁻¹ := by ring
    · have h1 : Tendsto (fun T : ℝ ↦ (1 + T ^ 2) ^ 2) atTop atTop :=
        tendsto_pow_atTop (by decide) |>.comp
          (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by decide)))
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  have hlim_diff : Tendsto (fun T : ℝ ↦
      Complex.I * ((∫ t in (-T)..T, F ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * Complex.I)))) atTop (𝓝 0) := by
    simpa [hdiff] using (hhoriz (fun T ↦ T) (fun _ ↦ Or.inl rfl)).sub
      (hhoriz (fun T ↦ -T) (fun _ ↦ Or.inr rfl))
  have heq0 : Complex.I * ((∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ, F ((σ₀ : ℂ) + (t : ℂ) * Complex.I))) = 0 :=
    tendsto_nhds_unique ((hlim_σ.sub hlim_σ₀).const_mul Complex.I) hlim_diff
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left Complex.I_ne_zero)

private lemma mellin_meijerG_eq_kernel {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {σ : ℝ} (hσ1 : 0 < σ) (hσ2 : σ < (n : ℝ) + 2) :
    mellin (fun x : ℝ ↦ (Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x : ℂ))
      (σ : ℂ) = weightMeijerKernel n r (σ : ℂ) := by
  let R : ℝ := min (σ / 2) (((n : ℝ) + 2 - σ) / 2)
  have hR : 0 < R := lt_min (half_pos hσ1) (half_pos (by linarith))
  have hσR1 : 0 < σ - R := by have : R ≤ σ / 2 := min_le_left _ _; linarith
  have hσR2 : σ + R < (n : ℝ) + 2 := by
    have : R ≤ ((n : ℝ) + 2 - σ) / 2 := min_le_right _ _; linarith
  obtain ⟨C, hC, hstrip⟩ := norm_weightMeijerKernel_strip_le hn hr hσR1 hσR2 (by linarith)
  let C_sph : ℝ := C * (2 * (1 + R ^ 2)) ^ 2
  have hC_sph : 0 < C_sph := by positivity
  have hK_deriv_bound : ∀ (m : ℕ) (t : ℝ),
      ‖iteratedDeriv m (weightMeijerKernel n r) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (m.factorial * C_sph / R ^ m) * ((1 + t ^ 2) ^ 2)⁻¹ := by
    intro m t
    let c : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hdiff : DiffContOnCl ℂ (weightMeijerKernel n r) (Metric.ball c R) := by
      refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
      have hdist : ‖w - c‖ ≤ R := by
        simpa [Complex.dist_eq] using
          Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hw)
      have hre_diff : |w.re - σ| ≤ R := by
        have h1 : |(w - c).re| ≤ ‖w - c‖ := Complex.abs_re_le_norm (w - c)
        simp only [c, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
          add_zero] at h1
        exact h1.trans hdist
      exact (differentiableAt_weightMeijerKernel hn hr
        (by linarith [(abs_le.mp hre_diff).1])
        (by linarith [(abs_le.mp hre_diff).2])).differentiableWithinAt
    have hball : ∀ w ∈ Metric.sphere c R,
        ‖weightMeijerKernel n r w‖ ≤ C_sph * ((1 + t ^ 2) ^ 2)⁻¹ := by
      intro w hw
      have hdist : ‖w - c‖ = R := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hw
      have hre_diff : |w.re - σ| ≤ R := by
        have h1 : |(w - c).re| ≤ ‖w - c‖ := Complex.abs_re_le_norm (w - c)
        simp only [c, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
          add_zero] at h1
        exact h1.trans hdist.le
      have him_diff : |w.im - t| ≤ R := by
        have h1 : |(w - c).im| ≤ ‖w - c‖ := Complex.abs_im_le_norm (w - c)
        simp only [c, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
          zero_add] at h1
        exact h1.trans hdist.le
      have hle := hstrip w (by linarith [(abs_le.mp hre_diff).1])
        (by linarith [(abs_le.mp hre_diff).2])
      have him_sq : 1 + t ^ 2 ≤ 2 * (1 + R ^ 2) * (1 + w.im ^ 2) := by
        have ht_le : |t| ≤ |w.im| + R := by
          have := abs_sub_abs_le_abs_sub t w.im; rw [abs_sub_comm] at this; linarith
        have ht2 : t ^ 2 ≤ 2 * w.im ^ 2 + 2 * R ^ 2 := by
          have h1 : t ^ 2 ≤ (|w.im| + R) ^ 2 := by
            rw [← sq_abs t]
            exact sq_le_sq' (by linarith [abs_nonneg t, abs_nonneg w.im, hR.le]) ht_le
          nlinarith [sq_abs w.im, sq_nonneg (|w.im| - R)]
        nlinarith [sq_nonneg w.im, sq_nonneg R]
      have hinv_le : ((1 + w.im ^ 2) ^ 2)⁻¹ ≤ (2 * (1 + R ^ 2)) ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 + t ^ 2) ^ 2 ≤ (2 * (1 + R ^ 2) * (1 + w.im ^ 2)) ^ 2 :=
          sq_le_sq' (by nlinarith [sq_nonneg R, sq_nonneg w.im, sq_nonneg t]) him_sq
        nlinarith
      calc ‖weightMeijerKernel n r w‖ ≤ C * ((1 + w.im ^ 2) ^ 2)⁻¹ := hle
        _ ≤ C * ((2 * (1 + R ^ 2)) ^ 2 * ((1 + t ^ 2) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv_le hC.le
        _ = C_sph * ((1 + t ^ 2) ^ 2)⁻¹ := by dsimp [C_sph]; ring
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR hdiff hball
    calc ‖iteratedDeriv m (weightMeijerKernel n r) ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (m.factorial : ℝ) * (C_sph * ((1 + t ^ 2) ^ 2)⁻¹) / R ^ m := hc
      _ = (m.factorial * C_sph / R ^ m) * ((1 + t ^ 2) ^ 2)⁻¹ := by ring
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < (n : ℝ) + 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hK_diffOn : DifferentiableOn ℂ (weightMeijerKernel n r) U :=
    fun w hw ↦ (differentiableAt_weightMeijerKernel hn hr hw.1 hw.2).differentiableWithinAt
  have hK_contDiff : ContDiffOn ℂ ⊤ (weightMeijerKernel n r) U := hK_diffOn.contDiffOn hU_open
  let L : ℝ → ℂ := fun y ↦ (σ : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I
  let f : ℝ → ℂ := fun y ↦ weightMeijerKernel n r (L y)
  have hL_smooth : ContDiff ℝ ⊤ L := by
    have h1 : ContDiff ℝ ⊤ (fun y : ℝ ↦ ((2 * Real.pi * y : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact contDiff_const.add (h1.mul contDiff_const)
  have hL_maps : ∀ y : ℝ, L y ∈ U := fun y ↦ by simp [U, L, hσ1, hσ2]
  have hf_smooth : ContDiff ℝ ⊤ f :=
    (hK_contDiff.restrict_scalars ℝ).comp_contDiff hL_smooth hL_maps
  let v₀ : ℂ := (2 * Real.pi : ℂ) * Complex.I
  have hL_has : ∀ y : ℝ, HasDerivAt L v₀ y := fun y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((2 * Real.pi * t : ℝ) : ℂ)) (2 * Real.pi : ℂ) y := by
      simpa using ((hasDerivAt_id y).const_mul (2 * Real.pi)).ofReal_comp
    simpa [L, v₀] using (h1.mul_const Complex.I).const_add (σ : ℂ)
  have hf_deriv1 : ∀ y : ℝ, deriv f y = v₀ * deriv (weightMeijerKernel n r) (L y) := fun y ↦ by
    rw [show f = weightMeijerKernel n r ∘ L from rfl,
      ((differentiableAt_weightMeijerKernel hn hr (hL_maps y).1 (hL_maps y).2).hasDerivAt.comp
        y (hL_has y)).deriv, mul_comm]
  have hf_deriv2 : ∀ y : ℝ,
      iteratedDeriv 2 f y = v₀ ^ 2 * iteratedDeriv 2 (weightMeijerKernel n r) (L y) := by
    intro y
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h_eq : deriv f = fun t : ℝ ↦ v₀ * (deriv (weightMeijerKernel n r) ∘ L) t :=
      funext hf_deriv1
    rw [h_eq]
    have hK'_has : HasDerivAt (deriv (weightMeijerKernel n r))
        (deriv (deriv (weightMeijerKernel n r)) (L y)) (L y) :=
      ((hK_diffOn.deriv hU_open).differentiableAt (hU_open.mem_nhds (hL_maps y))).hasDerivAt
    have hcomp := hK'_has.comp y (hL_has y)
    rw [deriv_const_mul _ hcomp.differentiableAt, hcomp.deriv, iteratedDeriv_succ,
      iteratedDeriv_one]
    ring
  have hf_int_k : ∀ k ≤ 2, Integrable (iteratedDeriv k f) volume := by
    intro k hk
    have hmeas : AEStronglyMeasurable (iteratedDeriv k f) volume :=
      (hf_smooth.continuous_iteratedDeriv k le_top).aestronglyMeasurable
    have hbound_k : ∀ y : ℝ, ‖iteratedDeriv k f y‖ ≤
        (‖v₀‖ ^ k * (k.factorial * C_sph / R ^ k)) * ((1 + (2 * Real.pi * y) ^ 2) ^ 2)⁻¹ := by
      intro y
      have hk_bound := hK_deriv_bound k (2 * Real.pi * y)
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · simpa [iteratedDeriv_zero, f, L] using hk_bound
      · rw [iteratedDeriv_one, hf_deriv1, norm_mul, pow_one]
        have hk1 : ‖deriv (weightMeijerKernel n r) (L y)‖ ≤
            ((1 : ℕ).factorial * C_sph / R ^ 1) * ((1 + (2 * Real.pi * y) ^ 2) ^ 2)⁻¹ := by
          simpa [iteratedDeriv_one, L] using hk_bound
        calc ‖v₀‖ * ‖deriv (weightMeijerKernel n r) (L y)‖
            ≤ ‖v₀‖ * (((1 : ℕ).factorial * C_sph / R ^ 1) *
                ((1 + (2 * Real.pi * y) ^ 2) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hk1 (norm_nonneg _)
          _ = _ := by ring
      · rw [hf_deriv2, norm_mul, norm_pow]
        calc ‖v₀‖ ^ 2 * ‖iteratedDeriv 2 (weightMeijerKernel n r) (L y)‖
            ≤ ‖v₀‖ ^ 2 * (((2 : ℕ).factorial * C_sph / R ^ 2) *
                ((1 + (2 * Real.pi * y) ^ 2) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hk_bound (sq_nonneg _)
          _ = _ := by ring
    refine ((integrable_inv_one_add_sq.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)).const_mul
      (‖v₀‖ ^ k * (k.factorial * C_sph / R ^ k))).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    have hT : 1 ≤ 1 + (2 * Real.pi * y) ^ 2 := by nlinarith [sq_nonneg (2 * Real.pi * y)]
    have hsq : ((1 + (2 * Real.pi * y) ^ 2) ^ 2)⁻¹ ≤ (1 + (2 * Real.pi * y) ^ 2)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]; nlinarith
    exact (hbound_k y).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hf_int0 : Integrable f volume := by simpa [iteratedDeriv_zero] using hf_int_k 0 (by decide)
  have hf_cont0 : Continuous (𝓕 f) :=
    (Real.contDiff_fourier (N := 0) fun k hk ↦ by
      obtain rfl : k = 0 := by simpa using hk
      simpa using hf_int0.norm).continuous
  have hfinv_cont : Continuous (𝓕⁻ f) := by
    rw [funext fun u ↦ Real.fourierInv_eq_fourier_neg f u]
    exact hf_cont0.comp continuous_neg
  have hft_int : Integrable (𝓕 f) volume := by
    let B : ℝ := (∫ v : ℝ, ‖f v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v : ℝ, ‖iteratedDeriv 2 f v‖
    have hB : 0 ≤ B := by positivity
    refine (integrable_inv_one_add_sq.const_mul B).mono' hf_cont0.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hdec := Real.one_add_sq_mul_norm_fourier_le (hf_smooth.of_le (by norm_num)) hf_int_k u
    rw [← div_eq_mul_inv, le_div_iff₀' (by positivity : 0 < 1 + u ^ 2)]
    exact hdec
  have hinv0 : 𝓕 (𝓕⁻ f) 0 = weightMeijerKernel n r (σ : ℂ) := by
    rw [hf_smooth.continuous.fourier_fourierInv_eq hf_int0 hft_int]; simp [f, L]
  have hfourier_eq_mellin :
      𝓕 (𝓕⁻ f) 0 =
        mellin (fun x : ℝ ↦
          (Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x : ℂ)) (σ : ℂ) := by
    rw [Real.fourier_eq]
    simp only [inner_zero_right, neg_zero]
    have hrexp_deriv : ∀ u ∈ univ, HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-u)) univ u :=
      fun u _ ↦ mul_neg_one (Real.exp (-u)) ▸
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).hasDerivWithinAt
    have hrexp_img : (Real.exp ∘ Neg.neg) '' univ = Ioi (0 : ℝ) := by
      rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
        Real.range_exp]
    have hrexp_inj : univ.InjOn (Real.exp ∘ Neg.neg) :=
      Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)
    rw [mellin, ← hrexp_img,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hrexp_deriv hrexp_inj]
    rw [← setIntegral_univ]
    refine setIntegral_congr_fun MeasurableSet.univ fun u _ ↦ ?_
    have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hinv_u := mellinInv_eq_fourierInv σ (weightMeijerKernel n r) hexp_pos
    rw [mellinInv_weightMeijerKernel_eq_of_mem_Ioo hn hr hexp_pos hσ1 hσ2] at hinv_u
    have hf_eq : (fun y : ℝ ↦ weightMeijerKernel n r ((σ : ℂ) + 2 * Real.pi * y * Complex.I)) =
      f := by
      ext y; simp [f, L, mul_assoc]
    rw [show -Real.log (Real.exp (-u)) = u by simp, hf_eq, smul_eq_mul] at hinv_u
    have hcpow_neg : ((Real.exp (-u) : ℝ) : ℂ) ^ (-(σ : ℂ)) = ((Real.exp (σ * u) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hexp_pos.le,
        Real.rpow_def_of_pos hexp_pos, Real.log_exp]; ring_nf
    rw [hcpow_neg] at hinv_u
    have hfinv_u : 𝓕⁻ f u = ((Real.exp (-σ * u) : ℝ) : ℂ) *
        (Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (Real.exp (-u)) : ℂ) := by
      have hmul := congrArg (fun z : ℂ ↦ ((Real.exp (-σ * u) : ℝ) : ℂ) * z) hinv_u
      calc 𝓕⁻ f u = (1 : ℂ) * 𝓕⁻ f u := (one_mul _).symm
        _ = ((Real.exp (-σ * u) : ℝ) : ℂ) * ((Real.exp (σ * u) : ℝ) : ℂ) * 𝓕⁻ f u := by
            rw [← Complex.ofReal_mul, ← Real.exp_add, show -σ * u + σ * u = 0 by ring,
              Real.exp_zero, Complex.ofReal_one]
        _ = ((Real.exp (-σ * u) : ℝ) : ℂ) * (((Real.exp (σ * u) : ℝ) : ℂ) * 𝓕⁻ f u) := by
            rw [mul_assoc]
        _ = _ := hmul.symm
    rw [hfinv_u, AddChar.map_zero_eq_one Real.fourierChar, one_smul]
    have hexp_c : ((Real.exp (-σ * u) : ℝ) : ℂ) =
        ((Real.exp (-u) : ℝ) : ℂ) * ((Real.exp (-u * (σ - 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    dsimp only [Function.comp_apply]
    rw [abs_of_neg (neg_lt_zero.mpr hexp_pos), neg_neg, smul_eq_mul, Complex.real_smul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hexp_pos.le,
      Real.rpow_def_of_pos hexp_pos, Real.log_exp, ← mul_assoc, hexp_c]
  exact hfourier_eq_mellin.symm.trans hinv0

private lemma prod_range_two_mul_div_two' {α : Type*} [CommMonoid α] (g : ℕ → α) (m : ℕ) :
    (∏ j ∈ Finset.range (2 * m), g (j / 2)) = (∏ s ∈ Finset.range m, g s) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, ih, show (2 * m) / 2 = m by omega,
      show (2 * m + 1) / 2 = m by omega, mul_pow, sq, sq]
    ac_rfl

private lemma prod_range_eq_prod_Icc_one' {α : Type*} [CommMonoid α] (g : ℕ → α) (m : ℕ) :
    (∏ s ∈ Finset.range m, g (s + 1)) = ∏ l ∈ Finset.Icc 1 m, g l := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.prod_range_succ, hIcc, Finset.prod_insert (by simp), ih, mul_comm]

private lemma weightMeijerKernel_eval_nat_succ {n r k : ℕ} (_hn : 1 ≤ n) (hr : 1 ≤ r)
    (hk : k ≤ n) :
    weightMeijerKernel n r (((k + 1 : ℕ) : ℝ) : ℂ) =
      (((n - k).factorial * k.factorial : ℕ) : ℂ) *
        (((∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + k + l - 1 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [weightMeijerKernel_def, Complex.meijerGKernel_def]
  have hp1 : (∏ j : Fin 1, if j.1 < 1 then
      Complex.Gamma (1 - (weightAParam n j : ℂ) - (((k + 1 : ℕ) : ℝ) : ℂ))
      else (Complex.Gamma ((weightAParam n j : ℂ) + (((k + 1 : ℕ) : ℝ) : ℂ)))⁻¹) =
      (((n - k).factorial : ℕ) : ℂ) := by
    rw [Fin.prod_univ_one]
    simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, weightAParam_def, Matrix.cons_val_zero]
    have harg : (1 - ((-((n : ℝ) + 1) : ℝ) : ℂ) - (((k + 1 : ℕ) : ℝ) : ℂ)) =
        (((n - k : ℕ) : ℝ) : ℂ) + 1 := by
      have hC := congrArg Complex.ofReal (show ((n - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) =
          (n : ℝ) + 1 by exact_mod_cast (show n - k + (k + 1) = n + 1 by omega))
      push_cast at hC ⊢; linear_combination -hC
    rw [harg, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]
  have hlen : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
  have hq1 : (∏ j : Fin (2 * r - 1), if j.1 < 2 * r - 1 then
      Complex.Gamma ((weightBParams n r j : ℂ) + (((k + 1 : ℕ) : ℝ) : ℂ))
      else (Complex.Gamma (1 - (weightBParams n r j : ℂ) - (((k + 1 : ℕ) : ℝ) : ℂ)))⁻¹) =
      ((k.factorial : ℕ) : ℂ) *
        (((∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + k + l - 1 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ) := by
    have hsimp : (∏ j : Fin (2 * r - 1), if j.1 < 2 * r - 1 then
        Complex.Gamma ((weightBParams n r j : ℂ) + (((k + 1 : ℕ) : ℝ) : ℂ))
        else (Complex.Gamma (1 - (weightBParams n r j : ℂ) - (((k + 1 : ℕ) : ℝ) : ℂ)))⁻¹) =
        ∏ j : Fin (2 * r - 1), Complex.Gamma ((weightBParams n r j : ℂ) + (((k +
          1 : ℕ) : ℝ) : ℂ)) :=
      Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.2 h
    rw [hsimp]
    have hreidx : (∏ j : Fin (2 * r - 1),
        Complex.Gamma ((weightBParams n r j : ℂ) + (((k + 1 : ℕ) : ℝ) : ℂ))) =
        ∏ j : Fin (2 * (r - 1) + 1),
          Complex.Gamma ((weightBParams n r (Fin.cast hlen.symm j) : ℂ) +
            (((k + 1 : ℕ) : ℝ) : ℂ)) := by
      exact Fintype.prod_equiv (finCongr hlen) _ _ fun _ ↦ rfl
    rw [hreidx, Fin.prod_univ_succ]
    have hj0_val : Complex.Gamma ((weightBParams n r (Fin.cast hlen.symm 0) : ℂ) +
        (((k + 1 : ℕ) : ℝ) : ℂ)) = ((k.factorial : ℕ) : ℂ) := by
      simp only [weightBParams_def, Fin.val_cast, Fin.val_zero, ↓reduceIte, Complex.ofReal_zero,
        zero_add]
      push_cast
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.Gamma_ofReal, Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]
    rw [hj0_val]
    congr 1
    have hsucc_prod : (∏ i : Fin (2 * (r - 1)),
        Complex.Gamma ((weightBParams n r (Fin.cast hlen.symm i.succ) : ℂ) +
          (((k + 1 : ℕ) : ℝ) : ℂ))) =
        ∏ s ∈ Finset.range (2 * (r - 1)),
          Complex.Gamma (((n + k + s / 2 : ℕ) : ℝ) : ℂ) := by
      rw [← Fin.prod_univ_eq_prod_range
        (fun s ↦ Complex.Gamma (((n + k + s / 2 : ℕ) : ℝ) : ℂ))]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [weightBParams_def]
      simp only [Fin.val_cast, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      congr 1
      have hidx : ((n + (s.1 + 1 - 1) / 2 - 1 : ℕ) : ℝ) + ((k : ℝ) + 1) =
          ((n + k + s.1 / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show n + (s.1 + 1 - 1) / 2 - 1 + (k + 1) = n + k + s.1 / 2 by omega)
      have hC := congrArg Complex.ofReal hidx
      push_cast at hC ⊢; exact hC
    rw [hsucc_prod,
      prod_range_two_mul_div_two' (fun s ↦ Complex.Gamma (((n + k + s : ℕ) : ℝ) : ℂ)),
      ← prod_range_eq_prod_Icc_one' (fun l ↦ Real.Gamma ((n + k + l - 1 : ℕ) : ℝ)),
      Complex.ofReal_pow, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp only [Complex.Gamma_ofReal]; rfl
  rw [hq1, hp1]; push_cast; ring

/-- Radial moment integral identity for `1 ≤ n`, `1 ≤ r`, `k ≤ n` (`Text.TEX:341-345`, Eq. 17). -/
theorem radial_moment_integral_eq {n r k : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hk : k ≤ n) :
    ∫ ρ in Set.Ioi (0 : ℝ),
      ρ ^ (2 * k + 1) * (Real.pi * weightMeijerG n r (ρ ^ 2) / normConstM n r (ρ ^ 2)) =
      (pochhammerRatio n r k)⁻¹ ^ 2 *
        (((n - k).factorial * k.factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
  let G_prod : ℝ := ∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + l - 1 : ℕ) : ℝ)
  have hG_pos : 0 < G_prod := Finset.prod_pos fun l hl ↦
    Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hl).1; omega))
  have hfn_eq : ∀ ρ : ℝ,
      ρ ^ (2 * k + 1) * (Real.pi * weightMeijerG n r (ρ ^ 2) / normConstM n r (ρ ^ 2)) =
        (((n.factorial : ℝ) * G_prod ^ 2)⁻¹) *
          ((2 * ρ) * ((ρ ^ 2) ^ k *
            Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2))) := by
    intro ρ
    have hM_pos : 0 < normConstM n r (ρ ^ 2) := normConstM_pos hn hr (sq_nonneg ρ)
    have hM_eq := normConstM_eq_generalizedHypergeometric hn hr (ρ ^ 2)
    rw [weightMeijerG_def]
    change ρ ^ (2 * k + 1) * (Real.pi * (2 * Hypergeometric.generalized ![-(n : ℝ)]
      (lowerParamsM n r) (-(ρ ^ 2)) / (Real.pi * (n.factorial : ℝ) * G_prod ^ 2) *
      Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2)) /
      normConstM n r (ρ ^ 2)) = _
    rw [← hM_eq]
    have hpow : ρ ^ (2 * k + 1) = ρ * (ρ ^ 2) ^ k := by rw [← pow_mul, pow_add, pow_one]; ring
    rw [hpow]
    field_simp [hM_pos.ne', Real.pi_ne_zero,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), hG_pos.ne']
  simp_rw [hfn_eq, MeasureTheory.integral_const_mul]
  have hsq_deriv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * ρ) (Ioi 0) ρ :=
    fun ρ _ ↦ by simpa using (hasDerivAt_pow 2 ρ).hasDerivWithinAt
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_image, mem_Ioi]
    exact ⟨by rintro ⟨t, ht, rfl⟩; positivity,
      fun hx ↦ ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩⟩
  have hsq_inj : (Ioi (0 : ℝ)).InjOn (fun t : ℝ ↦ t ^ 2) := fun a ha b hb hab ↦ by
    nlinarith [mem_Ioi.mp ha, mem_Ioi.mp hb]
  have hsubst :
      (∫ ρ in Ioi (0 : ℝ), (2 * ρ) * ((ρ ^ 2) ^ k *
        Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) (ρ ^ 2))) =
      ∫ x in Ioi (0 : ℝ), x ^ k *
        Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x := by
    conv_rhs =>
      rw [← hsq_img,
        MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hsq_deriv hsq_inj]
    refine (setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_).symm
    rw [abs_of_pos (mul_pos zero_lt_two (mem_Ioi.mp hρ)), smul_eq_mul]
  rw [hsubst]
  have hmellin_re :
      (∫ x in Ioi (0 : ℝ), x ^ k *
        Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x) =
      (mellin (fun x : ℝ ↦
        (Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x : ℂ))
        (((k + 1 : ℕ) : ℝ) : ℂ)).re := by
    rw [← show ((∫ x in Ioi (0 : ℝ), x ^ k *
          Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x : ℝ) : ℂ) =
        mellin (fun x : ℝ ↦
          (Real.meijerG (2 * r - 1) 1 (weightAParam n) (weightBParams n r) x : ℂ))
          (((k + 1 : ℕ) : ℝ) : ℂ) by
      rw [mellin, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [show (((k + 1 : ℕ) : ℝ) : ℂ) - 1 = (k : ℂ) by push_cast; ring, smul_eq_mul,
        Complex.cpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow], Complex.ofReal_re]
  rw [hmellin_re,
    mellin_meijerG_eq_kernel hn hr (Nat.cast_pos.mpr (Nat.succ_pos k))
      (by exact_mod_cast (show k + 1 < n + 2 by omega)),
    weightMeijerKernel_eval_nat_succ hn hr hk]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.natCast_re, Complex.natCast_im]
  have hpoch_inv : (pochhammerRatio n r k)⁻¹ =
      (∏ l ∈ Finset.Icc 1 (r - 1), Real.Gamma ((n + k + l - 1 : ℕ) : ℝ)) / G_prod := by
    rw [pochhammerRatio_def, Finset.prod_div_distrib, inv_div]
  rw [hpoch_inv]; push_cast
  field_simp [hG_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

end
end
end Papers.arxiv_1404_3838
