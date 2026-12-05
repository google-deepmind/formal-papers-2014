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

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_1402_4252.Continuous

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# One-Dimensional Gradient-Flow Examples and Regularity

Formalization of the 1D interaction kernels, initial data, Hölder regularity estimates, and
exact convolutions from Subsection 3.1 (Examples 1 and 2) of Carrillo, Chertock, and Huang
(`arXiv:1402.4252v2`). Multi-bump decoupling and double-well steady states (Examples 3 and 4) are
formalized in `Papers.arxiv_1402_4252.Multistable1D`.

## Main declarations

* **Example 1**: `quadLogKernel1D`, `quadLogKernel1D_def`, `quadLogKernel1D_zero`,
  `quadLogKernel1D_neg`, `semicircleSteadyState1D`, `semicircleSteadyState1D_def`,
  `semicircleSteadyState1D_nonneg`, `semicircleSteadyState1D_neg`,
  `semicircleSteadyState1D_of_le`, `semicircleSteadyState1D_of_gt`,
  `support_semicircleSteadyState1D`, `semicircleSteadyState1D_holder_ineq`,
  `holderWith_semicircleSteadyState1D`, `integrable_semicircleSteadyState1D`,
  `integral_semicircleSteadyState1D`, `quadConvolution_semicircleSteadyState1D`,
  `integrable_log_sub_mul_semicircleSteadyState1D`, `logConvolution_semicircleSteadyState1D`,
  `quadLogConvolution_semicircleSteadyState1D`,
  `semicircleSteadyState1D_entropyDissipation_eq_zero`, `gaussianInitial1D`,
  `gaussianInitial1D_def`, `gaussianInitial1D_nonneg`, `integrable_gaussianInitial1D`,
  `integral_gaussianInitial1D`.
* **Example 2**: `porousMediumEnergy`, `porousMediumEnergy_def`,
  `porousMediumEnergy_zero`, `hasDerivAt_porousMediumEnergy_pos`,
  `hasDerivAt_porousMediumEnergy`, `negGaussianKernel1D`, `negGaussianKernel1D_def`,
  `negGaussianKernel1D_neg`, `contDiff_negGaussianKernel1D`, `strictMonoOn_negGaussianKernel1D`,
  `integrable_negGaussianKernel1D`, `integral_abs_negGaussianKernel1D`,
  `deriv_negGaussianKernel1D`, `integrable_deriv_negGaussianKernel1D`,
  `integral_abs_deriv_negGaussianKernel1D`, `twoGaussianInitial1D`, `twoGaussianInitial1D_def`,
  `twoGaussianInitial1D_nonneg`, `integrable_twoGaussianInitial1D`,
  `integral_twoGaussianInitial1D`, `barenblattProfile1D`, `barenblattProfile1D_def`,
  `barenblattProfile1D_nonneg`, `barenblattProfile1D_holder_ineq`,
  `holderWith_barenblattProfile1D`.

## Source correspondence

* `arxiv_preprint.tex`, Subsection 3.1:
  - Example 1 (lines 532–558): `quadLogKernel1D`, `semicircleSteadyState1D`,
    `holderWith_semicircleSteadyState1D`, `integral_semicircleSteadyState1D`,
    `quadLogConvolution_semicircleSteadyState1D`, `gaussianInitial1D`.
  - Example 2 (lines 560–610): `porousMediumEnergy`, `negGaussianKernel1D`,
    `twoGaussianInitial1D`, `barenblattProfile1D`, `holderWith_barenblattProfile1D`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1402_4252

open MeasureTheory Real Set Filter Topology
open scoped NNReal ENNReal

/-! ### 0. Shared Helpers -/

section Helpers

private lemma integral_euclideanSpace_finOne (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), f (x 0) = ∫ t : ℝ, f t := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving (⇑e) volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hfun : (fun t : ℝ ↦ f (e.symm t 0)) = f := by ext t; simp [e]
  rw [← he.symm.integral_comp', hfun]

private lemma nonlocalConvolution_finOne (W ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    nonlocalConvolution (fun z : EuclideanSpace ℝ (Fin 1) ↦ W (z 0))
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ ρ (z 0)) x =
      ∫ y : ℝ, W (x 0 - y) * ρ y := by
  rw [nonlocalConvolution_def]
  exact integral_euclideanSpace_finOne (fun y ↦ W (x 0 - y) * ρ y)

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp [mem_Iio]
  have hIio : ∫ x in Iio (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    have hcongr : ∫ x in Iio (0 : ℝ), f x =
        ∫ x in (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ), f (-x) := by
      rw [hpre]; exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦ (heven x).symm
    rw [hcongr, hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding f (Ioi 0)]
  have hsplit := integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) hf
  rw [compl_Iio, setIntegral_congr_set Ioi_ae_eq_Ici.symm, hIio] at hsplit
  linarith

private lemma abs_clamp_sub_clamp_le {R : ℝ} (hR : 0 ≤ R) (x y : ℝ) :
    |max (-R) (min R x) - max (-R) (min R y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (max (-R) (min R x)), abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  have hmono : max (-R) (min R x) ≤ max (-R) (min R y) :=
    max_le_max le_rfl (min_le_min le_rfl hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hxy)]
  have h1 : ∀ z, max (-R) (min R z) = if z ≤ -R then -R else if R ≤ z then R else z :=
    fun z ↦ by
      split_ifs with hz1 hz2
      · rw [min_eq_right (hz1.trans (by linarith)), max_eq_left hz1]
      · rw [min_eq_left hz2, max_eq_right (by linarith)]
      · rw [min_eq_right (le_of_not_ge hz2), max_eq_right (le_of_not_ge hz1)]
  rw [h1 x, h1 y]; split_ifs <;> linarith

private lemma lipschitz_max_sub_sq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (x y : ℝ) :
    |max (A - B * x ^ 2) 0 - max (A - B * y ^ 2) 0| ≤ 2 * √(A * B) * |x - y| := by
  let R : ℝ := √(A / B)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let cl : ℝ → ℝ := fun t ↦ max (-R) (min R t)
  have hcl_eq : ∀ t : ℝ, max (A - B * t ^ 2) 0 = A - B * cl t ^ 2 := fun t ↦ by
    by_cases ht : |t| ≤ R
    · have hbd := abs_le.mp ht
      have hct : cl t = t := by dsimp [cl]; rw [min_eq_right hbd.2, max_eq_right hbd.1]
      have hsq : t ^ 2 ≤ A / B := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg t) ht 2).trans_eq (Real.sq_sqrt (by positivity))
      rw [max_eq_left (by nlinarith [(le_div_iff₀ hB).mp hsq]), hct]
    · have hgt : R < |t| := lt_of_not_ge ht
      have hsq : A / B < t ^ 2 := by
        rw [← sq_abs]
        calc A / B = R ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ < |t| ^ 2 := pow_lt_pow_left₀ hgt hR two_ne_zero
      have hct_sq : cl t ^ 2 = A / B := by
        rcases lt_or_gt_of_ne (fun h0 ↦ by simp [h0] at hgt; linarith : t ≠ 0) with hn | hp
        · have htl : t < -R := by rw [abs_of_neg hn] at hgt; linarith
          have hc : cl t = -R := by
            dsimp [cl]; rw [min_eq_right (htl.le.trans (by linarith)), max_eq_left htl.le]
          rw [hc, neg_sq]; exact Real.sq_sqrt (by positivity)
        · have htg : R < t := by rwa [abs_of_pos hp] at hgt
          have hc : cl t = R := by
            dsimp [cl]; rw [min_eq_left htg.le, max_eq_right (by linarith)]
          rw [hc]; exact Real.sq_sqrt (by positivity)
      rw [max_eq_right (by nlinarith [(div_lt_iff₀ hB).mp hsq]), hct_sq, mul_div_cancel₀ _ hB.ne',
        sub_self]
  rw [hcl_eq x, hcl_eq y, show (A - B * cl x ^ 2) - (A - B * cl y ^ 2) =
    B * ((cl y - cl x) * (cl y + cl x)) by ring, abs_mul, abs_mul, abs_of_pos hB]
  have hbd : ∀ t, |cl t| ≤ R := fun t ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hsum : |cl y + cl x| ≤ 2 * R := (abs_add_le _ _).trans (by linarith [hbd y, hbd x])
  have hcl : |cl y - cl x| ≤ |x - y| := by
    rw [abs_sub_comm x y]; exact abs_clamp_sub_clamp_le hR y x
  have hconst : B * (2 * R) = 2 * √(A * B) := by
    have hBs : B = √B * √B := (Real.mul_self_sqrt hB.le).symm
    calc B * (2 * √(A / B)) = 2 * (√B * (√B * (√A / √B))) := by
          rw [Real.sqrt_div hA]; nth_rw 1 [hBs]; ring
      _ = 2 * (√A * √B) := by rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hB)]; ring
      _ = 2 * √(A * B) := by rw [← Real.sqrt_mul hA]
  calc B * (|cl y - cl x| * |cl y + cl x|)
      ≤ B * (|x - y| * (2 * R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcl hsum (abs_nonneg _) (abs_nonneg _)) hB.le
    _ = 2 * √(A * B) * |x - y| := by rw [← hconst]; ring

private lemma holderWith_of_abs_le {f : ℝ → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ r) :
    HolderWith (⟨C, hC⟩ : ℝ≥0) (⟨r, hr⟩ : ℝ≥0) f := by
  intro x y
  let cNN : ℝ≥0 := ⟨C, hC⟩
  have h1 : ENNReal.ofReal (C * |x - y| ^ r) = ENNReal.ofReal C * ENNReal.ofReal |x - y| ^ r := by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr]
  have hcoe : (cNN : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_eq_coe_nnreal hC).symm
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  change ENNReal.ofReal |f x - f y| ≤ (cNN : ℝ≥0∞) * ENNReal.ofReal |x - y| ^ r
  rw [hcoe, ← h1]; exact ENNReal.ofReal_le_ofReal (h x y)

end Helpers

/-! ### 1. Example 1: Quadratic-Logarithmic Kernel and Semicircle Steady State -/

section Example1

/-- 1D quadratic-attractive, logarithmic-repulsive kernel $W(x) = x^2 / 2 - \log |x|$. -/
def quadLogKernel1D (x : ℝ) : ℝ := x ^ 2 / 2 - Real.log |x|

/-- Definitional unfolding of `quadLogKernel1D`. -/
theorem quadLogKernel1D_def (x : ℝ) : quadLogKernel1D x = x ^ 2 / 2 - Real.log |x| := rfl

@[simp, grind =]
theorem quadLogKernel1D_zero : quadLogKernel1D 0 = 0 := by simp [quadLogKernel1D_def]

@[simp, grind =]
theorem quadLogKernel1D_neg (x : ℝ) : quadLogKernel1D (-x) = quadLogKernel1D x := by
  simp [quadLogKernel1D_def]

/-- Wigner semicircle steady state $\rho_\infty(x) = \frac{1}{\pi}\sqrt{2 - x^2}$ on
$[-\sqrt{2}, \sqrt{2}]$ and $0$ outside. -/
def semicircleSteadyState1D (x : ℝ) : ℝ :=
  if |x| ≤ √2 then (1 / π) * √(2 - x ^ 2) else 0

/-- Definitional unfolding of `semicircleSteadyState1D`. -/
theorem semicircleSteadyState1D_def (x : ℝ) :
    semicircleSteadyState1D x = if |x| ≤ √2 then (1 / π) * √(2 - x ^ 2) else 0 := rfl

/-- Nonnegativity of `semicircleSteadyState1D`. -/
theorem semicircleSteadyState1D_nonneg (x : ℝ) : 0 ≤ semicircleSteadyState1D x := by
  rw [semicircleSteadyState1D_def]; split_ifs <;> positivity

@[simp, grind =]
theorem semicircleSteadyState1D_neg (x : ℝ) :
    semicircleSteadyState1D (-x) = semicircleSteadyState1D x := by
  simp [semicircleSteadyState1D_def]

/-- Evaluation of `semicircleSteadyState1D` on `[-\sqrt{2}, \sqrt{2}]`. -/
theorem semicircleSteadyState1D_of_le {x : ℝ} (hx : |x| ≤ √2) :
    semicircleSteadyState1D x = (1 / π) * √(2 - x ^ 2) := by
  simp [semicircleSteadyState1D_def, hx]

/-- Vanishing of `semicircleSteadyState1D` outside `[-\sqrt{2}, \sqrt{2}]`. -/
theorem semicircleSteadyState1D_of_gt {x : ℝ} (hx : √2 < |x|) :
    semicircleSteadyState1D x = 0 := by
  simp [semicircleSteadyState1D_def, hx.not_ge]

/-- Exact open support of `semicircleSteadyState1D` is `(-√2, √2)`. -/
theorem support_semicircleSteadyState1D :
    Function.support semicircleSteadyState1D = Set.Ioo (-√2) √2 := by
  ext x; simp only [Function.mem_support, ne_eq, Set.mem_Ioo]
  by_cases hx : |x| ≤ √2
  · have hsq : x ^ 2 ≤ 2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans_eq (Real.sq_sqrt (by norm_num))
    rw [semicircleSteadyState1D_of_le hx, mul_eq_zero, one_div, inv_eq_zero,
      or_iff_right Real.pi_ne_zero, Real.sqrt_eq_zero (sub_nonneg.mpr hsq), sub_eq_zero, ← abs_lt]
    constructor
    · intro hne; refine lt_of_le_of_ne hx fun heq ↦ hne ?_
      rw [← sq_abs, heq, Real.sq_sqrt (by norm_num)]
    · intro _ heq
      have h1 : |x| = √2 := (sq_eq_sq₀ (abs_nonneg x) (Real.sqrt_nonneg 2)).mp
        (by rw [sq_abs, ← heq, Real.sq_sqrt (by norm_num)])
      linarith
  · have hgt : √2 < |x| := lt_of_not_ge hx
    rw [semicircleSteadyState1D_of_gt hgt]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (abs_lt.mpr h) hgt.not_gt⟩

private lemma abs_sqrt_sub_sqrt_le (a b : ℝ) : |√a - √b| ≤ √|a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
  rcases le_or_gt b 0 with hb | hb
  · rw [Real.sqrt_eq_zero_of_nonpos hb, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases le_or_gt a 0 with ha | ha
    · rw [Real.sqrt_eq_zero_of_nonpos ha]; exact Real.sqrt_nonneg _
    · exact Real.sqrt_le_sqrt (by linarith [le_abs_self (a - b)])
  · have ha : 0 < a := hb.trans_le hab
    have h1 : √b ≤ √a := Real.sqrt_le_sqrt hab
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hab)]
    refine (sq_le_sq₀ (sub_nonneg.mpr h1) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (sub_nonneg.mpr hab)]
    have hsq : (√a - √b) ^ 2 = a - b - 2 * √b * (√a - √b) := by
      nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * √b) (sub_nonneg.mpr h1)]

/-- `1/2`-Hölder inequality for `semicircleSteadyState1D` on `ℝ`. -/
theorem semicircleSteadyState1D_holder_ineq (x y : ℝ) :
    |semicircleSteadyState1D x - semicircleSteadyState1D y| ≤
      (√(2 * √2) / π) * |x - y| ^ (1 / 2 : ℝ) := by
  have hrep : ∀ t : ℝ, semicircleSteadyState1D t = (1 / π) * √(max (2 - 1 * t ^ 2) 0) :=
    fun t ↦ by
      by_cases ht : |t| ≤ √2
      · have hsq : t ^ 2 ≤ 2 := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg t) ht 2).trans_eq (Real.sq_sqrt (by norm_num))
        rw [semicircleSteadyState1D_of_le ht, one_mul, max_eq_left (by linarith)]
      · have hsq : 2 < t ^ 2 := by
          rw [← sq_abs]
          calc (2 : ℝ) = (√2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
            _ < |t| ^ 2 := pow_lt_pow_left₀ (lt_of_not_ge ht) (Real.sqrt_nonneg 2) two_ne_zero
        rw [semicircleSteadyState1D_of_gt (lt_of_not_ge ht), one_mul, max_eq_right (by linarith),
          Real.sqrt_zero, mul_zero]
  rw [hrep x, hrep y, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hlip := lipschitz_max_sub_sq (by norm_num : (0 : ℝ) ≤ 2) one_pos x y
  rw [mul_one] at hlip
  calc (1 / π) * |√(max (2 - 1 * x ^ 2) 0) - √(max (2 - 1 * y ^ 2) 0)|
      ≤ (1 / π) * √|max (2 - 1 * x ^ 2) 0 - max (2 - 1 * y ^ 2) 0| :=
        mul_le_mul_of_nonneg_left (abs_sqrt_sub_sqrt_le _ _) (by positivity)
    _ ≤ (1 / π) * √(2 * √2 * |x - y|) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlip) (by positivity)
    _ = (√(2 * √2) / π) * |x - y| ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]; ring

/-- `semicircleSteadyState1D` is `1/2`-Hölder continuous on `ℝ` (`HolderWith`). -/
theorem holderWith_semicircleSteadyState1D :
    HolderWith (⟨√(2 * √2) / π, by positivity⟩ : ℝ≥0) (1 / 2 : ℝ≥0) semicircleSteadyState1D :=
  holderWith_of_abs_le (by positivity) (by norm_num) semicircleSteadyState1D_holder_ineq

private lemma integral_mul_semicircleSteadyState1D (f : ℝ → ℝ) :
    ∫ y : ℝ, f y * semicircleSteadyState1D y =
      (2 / π) * ∫ φ in (0 : ℝ)..π, f (√2 * Real.cos φ) * Real.sin φ ^ 2 := by
  have hind : (fun y : ℝ ↦ f y * semicircleSteadyState1D y) =ᵐ[volume]
      (Ioo (-√2) √2).indicator (fun y ↦ f y * ((1 / π) * √(2 - y ^ 2))) := by
    filter_upwards [Measure.ae_ne volume (-√2), Measure.ae_ne volume √2] with y hy1 hy2
    by_cases hy : |y| ≤ √2
    · have hy_oo : y ∈ Ioo (-√2) √2 :=
        ⟨lt_of_le_of_ne (abs_le.mp hy).1 hy1.symm, lt_of_le_of_ne (abs_le.mp hy).2 hy2⟩
      rw [semicircleSteadyState1D_of_le hy, indicator_of_mem hy_oo]
    · have hy_not : y ∉ Ioo (-√2) √2 := fun h ↦ hy (abs_lt.mpr h).le
      rw [semicircleSteadyState1D_of_gt (lt_of_not_ge hy), mul_zero, indicator_of_notMem hy_not]
  have himg : (fun t : ℝ ↦ √2 * Real.cos t) '' Ioo 0 π = Ioo (-√2) √2 := by
    ext y; constructor
    · rintro ⟨φ, hφ, rfl⟩
      have h1 : -1 < Real.cos φ := by
        simpa [Real.cos_pi] using Real.strictAntiOn_cos (Ioo_subset_Icc_self hφ)
          (right_mem_Icc.mpr Real.pi_pos.le) hφ.2
      have h2 : Real.cos φ < 1 := by
        simpa [Real.cos_zero] using Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
          (Ioo_subset_Icc_self hφ) hφ.1
      exact ⟨by nlinarith [Real.sqrt_pos.mpr two_pos], by nlinarith [Real.sqrt_pos.mpr two_pos]⟩
    · intro hy
      have hb1 : -1 < y / √2 := (lt_div_iff₀ (Real.sqrt_pos.mpr two_pos)).mpr (by linarith [hy.1])
      have hb2 : y / √2 < 1 := (div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)).mpr (by linarith [hy.2])
      refine ⟨Real.arccos (y / √2), ?_, ?_⟩
      · refine ⟨lt_of_le_of_ne (Real.arccos_nonneg _) fun h0 ↦ ?_,
          lt_of_le_of_ne (Real.arccos_le_pi _) fun hpi ↦ ?_⟩
        · have hcos := congrArg Real.cos h0
          rw [Real.cos_arccos hb1.le hb2.le, Real.cos_zero] at hcos; linarith
        · have hcos := congrArg Real.cos hpi
          rw [Real.cos_arccos hb1.le hb2.le, Real.cos_pi] at hcos; linarith
      · dsimp only
        rw [Real.cos_arccos hb1.le hb2.le, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
  have hinj : InjOn (fun t : ℝ ↦ √2 * Real.cos t) (Ioo 0 π) := fun _ ha _ hb hab ↦
    Real.strictAntiOn_cos.injOn (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
      (mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos) hab)
  have hderiv : ∀ φ ∈ Ioo 0 π,
      HasDerivWithinAt (fun t : ℝ ↦ √2 * Real.cos t) (-√2 * Real.sin φ) (Ioo 0 π) φ :=
    fun φ _ ↦ by
      simpa [mul_neg, neg_mul] using ((Real.hasDerivAt_cos φ).const_mul √2).hasDerivWithinAt
  rw [integral_congr_ae hind, integral_indicator measurableSet_Ioo, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hderiv_abs : |-√2 * Real.sin φ| = √2 * Real.sin φ := by
    rw [abs_mul, abs_neg, abs_of_pos (Real.sqrt_pos.mpr two_pos), abs_of_pos hsin_pos]
  have hsqrt : √(2 - (√2 * Real.cos φ) ^ 2) = √2 * Real.sin φ := by
    have heq : 2 - (√2 * Real.cos φ) ^ 2 = 2 * Real.sin φ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq φ
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hsin_pos.le]
  have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [smul_eq_mul, hderiv_abs, hsqrt]
  calc √2 * Real.sin φ * (f (√2 * Real.cos φ) * (1 / π * (√2 * Real.sin φ)))
      = (√2 * √2) / π * (f (√2 * Real.cos φ) * Real.sin φ ^ 2) := by ring
    _ = 2 / π * (f (√2 * Real.cos φ) * Real.sin φ ^ 2) := by rw [h2sq]

/-- `semicircleSteadyState1D` is integrable on `ℝ`. -/
theorem integrable_semicircleSteadyState1D : Integrable semicircleSteadyState1D :=
  (holderWith_semicircleSteadyState1D.continuous (by norm_num)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -√2) (b := √2))
      (by rw [support_semicircleSteadyState1D]; exact Ioo_subset_Icc_self))

/-- Unit total mass of `semicircleSteadyState1D`. -/
theorem integral_semicircleSteadyState1D : ∫ x : ℝ, semicircleSteadyState1D x = 1 := by
  have h := integral_mul_semicircleSteadyState1D (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at h
  rw [h, integral_sin_sq]; simp [Real.sin_pi, Real.pi_ne_zero]

/-- Exact quadratic convolution of `semicircleSteadyState1D` on `ℝ`. -/
theorem quadConvolution_semicircleSteadyState1D (x : ℝ) :
    ∫ y : ℝ, ((x - y) ^ 2 / 2) * semicircleSteadyState1D y = x ^ 2 / 2 + 1 / 4 := by
  rw [integral_mul_semicircleSteadyState1D (fun y ↦ (x - y) ^ 2 / 2)]
  have hexpand : ∀ φ : ℝ, ((x - √2 * Real.cos φ) ^ 2 / 2) * Real.sin φ ^ 2 =
      (x ^ 2 / 2) * Real.sin φ ^ 2 - (x * √2) * (Real.sin φ ^ 2 * Real.cos φ) +
        (1 / 4 : ℝ) * (1 - Real.cos (2 * φ) ^ 2) := fun φ ↦ by
    have h4 : Real.cos φ ^ 2 * Real.sin φ ^ 2 = (1 - Real.cos (2 * φ) ^ 2) / 4 := by
      rw [← mul_pow, show Real.cos φ * Real.sin φ = Real.sin (2 * φ) / 2 by
        rw [Real.sin_two_mul]; ring, div_pow, ← Real.sin_sq_add_cos_sq (2 * φ)]; ring
    calc ((x - √2 * Real.cos φ) ^ 2 / 2) * Real.sin φ ^ 2
        = (x ^ 2 / 2) * Real.sin φ ^ 2 - (x * √2) * (Real.sin φ ^ 2 * Real.cos φ) +
            ((√2 * Real.cos φ) ^ 2 / 2) * Real.sin φ ^ 2 := by ring
      _ = (x ^ 2 / 2) * Real.sin φ ^ 2 - (x * √2) * (Real.sin φ ^ 2 * Real.cos φ) +
            (1 / 4 : ℝ) * (1 - Real.cos (2 * φ) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith [h4]
  simp_rw [hexpand]
  have hi1 : IntervalIntegrable (fun φ : ℝ ↦ (x ^ 2 / 2) * Real.sin φ ^ 2) volume 0 π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun φ : ℝ ↦ (x * √2) * (Real.sin φ ^ 2 * Real.cos φ))
      volume 0 π := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun φ : ℝ ↦ (1 / 4 : ℝ) * (1 - Real.cos (2 * φ) ^ 2))
      volume 0 π := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hmid : ∫ φ in (0 : ℝ)..π, Real.sin φ ^ 2 * Real.cos φ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ by
      convert ((Real.hasDerivAt_sin φ).pow 3).div_const 3 using 1; ring)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [Real.sin_pi]
  have hcos2 : ∫ φ in (0 : ℝ)..π, (1 - Real.cos (2 * φ) ^ 2) = π / 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u ^ 2)
      (two_ne_zero : (2 : ℝ) ≠ 0) (a := 0) (b := π)
    rw [mul_zero, smul_eq_mul, integral_cos_sq] at hcomp
    simp only [Real.sin_zero, mul_zero, sub_zero, Real.sin_two_pi] at hcomp
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hcomp]; ring
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_sq, hmid, hcos2]
  simp only [Real.sin_zero, zero_mul, Real.sin_pi, sub_zero]
  field_simp [Real.pi_ne_zero]; ring

private lemma sin_abs_log_periodic : Function.Periodic (fun u : ℝ ↦ Real.log |Real.sin u|) π :=
  fun u ↦ by simp [Real.sin_add_pi]

private lemma intervalIntegrable_log_abs_sin (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ Real.log |Real.sin u|) volume a b := by
  have hIoc : IntegrableOn (fun u : ℝ ↦ Real.log |Real.sin u|) (Ioc 0 (π / 2)) := by
    have hl : IntegrableOn (fun u : ℝ ↦ Real.log u) (Ioc 0 (π / 2)) :=
      ((TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact
        (isCompact_Icc (a := (0 : ℝ)) (b := π / 2))).mono_set Ioc_subset_Icc_self).congr_fun
        (fun u hu ↦ by simp [Real.norm_of_nonneg hu.1.le]) measurableSet_Ioc
    refine ((integrableOn_const (by simp) :
      IntegrableOn (fun _ : ℝ ↦ -Real.log (2 / π)) (Ioc 0 (π / 2))).sub hl).mono'
      (Real.continuous_sin.abs.measurable.log.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hsin_low := Real.mul_le_sin hu.1.le hu.2
    have hmul_pos : 0 < (2 / π) * u := mul_pos (div_pos two_pos Real.pi_pos) hu.1
    have hsin_pos : 0 < Real.sin u := hmul_pos.trans_le hsin_low
    have hlog_low := Real.log_le_log hmul_pos hsin_low
    rw [Real.norm_eq_abs, abs_of_pos hsin_pos,
      abs_of_nonpos (Real.log_nonpos hsin_pos.le (Real.sin_le_one u)),
      Real.log_mul (div_pos two_pos Real.pi_pos).ne' hu.1.ne'] at *
    dsimp only [Pi.sub_apply]; linarith
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ Real.log |Real.sin u|) volume 0 (π / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2 hIoc
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ Real.log |Real.sin u|) volume (π / 2) π := by
    have hc := hi1.symm.comp_sub_left π
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at hc
    exact hc.congr_uIoo fun u _ ↦ by dsimp only; rw [Real.sin_pi_sub]
  refine sin_abs_log_periodic.intervalIntegrable Real.pi_ne_zero (t := 0) ?_ a b
  rw [zero_add]; exact hi1.trans hi2

private lemma integral_log_abs_sin_zero_pi :
    ∫ u in (0 : ℝ)..π, Real.log |Real.sin u| = -π * Real.log 2 := by
  set J := ∫ u in (0 : ℝ)..π, Real.log |Real.sin u|
  have hint_sin := intervalIntegrable_log_abs_sin 0 π
  have hcos_fn : (fun u : ℝ ↦ Real.log |Real.cos u|) =
      fun u ↦ Real.log |Real.sin (u + π / 2)| := funext fun u ↦ by rw [Real.sin_add_pi_div_two]
  have hint_cos : IntervalIntegrable (fun u : ℝ ↦ Real.log |Real.cos u|) volume 0 π := by
    rw [hcos_fn]
    simpa using (intervalIntegrable_log_abs_sin (0 + π / 2) (π + π / 2)).comp_add_right (π / 2)
  have hleft : ∫ u in (0 : ℝ)..π, Real.log |Real.sin (2 * u)| = J := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun v : ℝ ↦ Real.log |Real.sin v|) (two_ne_zero : (2 : ℝ) ≠ 0) (a := 0) (b := π)
    rw [mul_zero, smul_eq_mul, ← intervalIntegral.integral_add_adjacent_intervals hint_sin
      (intervalIntegrable_log_abs_sin π (2 * π))] at hcomp
    have hper := sin_abs_log_periodic.intervalIntegral_add_eq π 0
    rw [zero_add, show π + π = 2 * π by ring] at hper
    rw [hcomp, hper]; change (2 : ℝ)⁻¹ * (J + J) = J; ring
  have hcos_eq : ∫ u in (0 : ℝ)..π, Real.log |Real.cos u| = J := by
    rw [hcos_fn, intervalIntegral.integral_comp_add_right
      (fun v : ℝ ↦ Real.log |Real.sin v|) (π / 2), zero_add,
      show π + π / 2 = (π / 2) + π by ring]
    simpa [J] using sin_abs_log_periodic.intervalIntegral_add_eq (π / 2) 0
  have hae : ∀ᵐ u : ℝ ∂volume, u ∈ uIoc 0 π → Real.log |Real.sin (2 * u)| =
      Real.log 2 + Real.log |Real.sin u| + Real.log |Real.cos u| := by
    filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume (π / 2),
      Measure.ae_ne volume π] with u _ hhalf hpi hu
    rw [uIoc_of_le Real.pi_pos.le] at hu
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hu.1 (lt_of_le_of_ne hu.2 hpi)
    have hcos_ne : Real.cos u ≠ 0 := fun hc ↦ by
      rcases Real.cos_eq_zero_iff.mp hc with ⟨k, hk⟩
      have hk_gt : (-1 : ℤ) < 2 * k := by
        exact_mod_cast (by nlinarith [hu.1, Real.pi_pos, hk] : (-1 : ℝ) < 2 * (k : ℝ))
      have hk_lt : 2 * k < (1 : ℤ) := by
        exact_mod_cast (by nlinarith [lt_of_le_of_ne hu.2 hpi, Real.pi_pos, hk] : 2 * (k : ℝ) < 1)
      have hk0 : k = 0 := by omega
      subst hk0; exact hhalf (by simpa using hk)
    rw [Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      Real.log_mul (mul_pos two_pos (abs_pos.mpr hsin_pos.ne')).ne' (abs_pos.mpr hcos_ne).ne',
      Real.log_mul two_pos.ne' (abs_pos.mpr hsin_pos.ne').ne']
  have hright : ∫ u in (0 : ℝ)..π, Real.log |Real.sin (2 * u)| = π * Real.log 2 + J + J := by
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add (intervalIntegrable_const.add hint_sin) hint_cos,
      intervalIntegral.integral_add intervalIntegrable_const hint_sin,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hcos_eq]
  linarith

private lemma integral_sin_four_mul_log_abs_sin :
    ∫ u in (0 : ℝ)..π, Real.sin (4 * u) * Real.log |Real.sin u| = 0 := by
  let f : ℝ → ℝ := fun u ↦ Real.sin (4 * u) * Real.log |Real.sin u|
  have hcomp := intervalIntegral.integral_comp_sub_left f π (a := 0) (b := π)
  rw [sub_zero, sub_self] at hcomp
  have hneg : ∫ u in (0 : ℝ)..π, f (π - u) = -∫ u in (0 : ℝ)..π, f u := by
    rw [show (fun u : ℝ ↦ f (π - u)) = fun u ↦ -f u from funext fun u ↦ by
      dsimp only [f]
      rw [show 4 * (π - u) = ((4 : ℤ) : ℝ) * π - 4 * u by push_cast; ring,
        Real.sin_int_mul_pi_sub, show (-1 : ℝ) ^ (4 : ℤ) = 1 by norm_num, one_mul,
        Real.sin_pi_sub]; ring, intervalIntegral.integral_neg]
  change ∫ u in (0 : ℝ)..π, f u = 0; linarith

private lemma intervalIntegrable_trig_mul_log_abs_sin (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ g u * Real.log |Real.sin u|) volume a b :=
  (intervalIntegrable_log_abs_sin a b).continuousOn_mul hg.continuousOn

private lemma integral_cos_four_mul_log_abs_sin :
    ∫ u in (0 : ℝ)..π, Real.cos (4 * u) * Real.log |Real.sin u| = -π / 4 := by
  let f : ℝ → ℝ := fun u ↦ Real.cos (4 * u) * Real.log |Real.sin u|
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun a b ↦ intervalIntegrable_trig_mul_log_abs_sin _ (by fun_prop) a b
  let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive hf_int 0
  have hL_tend : Tendsto (fun ε : ℝ ↦ ∫ u in ε..(π - ε), f u) (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..π, f u)) := by
    rw [show (fun ε : ℝ ↦ ∫ u in ε..(π - ε), f u) = fun ε ↦ F (π - ε) - F ε from funext fun ε ↦
      (intervalIntegral.integral_interval_sub_left (hf_int 0 (π - ε)) (hf_int 0 ε)).symm]
    have ht1 : Tendsto (fun ε : ℝ ↦ F (π - ε)) (𝓝[>] 0) (𝓝 (F π)) := by
      have h0 : Tendsto (fun ε : ℝ ↦ π - ε) (𝓝[>] 0) (𝓝 π) := by
        simpa using ((tendsto_const_nhds (x := π)).sub
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      exact hF_cont.continuousAt.tendsto.comp h0
    simpa [F, intervalIntegral.integral_same] using
      ht1.sub (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  let g : ℝ → ℝ := fun t ↦ 1 + 2 * Real.cos (2 * t) + Real.cos (4 * t)
  have hg_cont : Continuous g := by fun_prop
  have hR_val : ∀ ε ∈ Ioo (0 : ℝ) (π / 2), ∫ u in ε..(π - ε), f u =
      -(1 / 2 : ℝ) * Real.sin (4 * ε) * Real.log (Real.sin ε) -
        (1 / 4 : ℝ) * ∫ u in ε..(π - ε), g u := fun ε hε ↦ by
    have hsin_pos : ∀ t ∈ uIcc ε (π - ε), 0 < Real.sin t := fun t ht ↦ by
      rw [uIcc_of_le (by linarith [hε.2])] at ht
      exact Real.sin_pos_of_pos_of_lt_pi (hε.1.trans_le ht.1) (ht.2.trans_lt (by linarith [hε.1]))
    have hcongr : ∫ u in ε..(π - ε), f u =
        ∫ u in ε..(π - ε), Real.log (Real.sin u) * Real.cos (4 * u) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        dsimp only [f]; rw [abs_of_pos (hsin_pos t ht), mul_comm]
    have hu : ∀ t ∈ uIcc ε (π - ε),
        HasDerivAt (fun s : ℝ ↦ Real.log (Real.sin s)) (Real.cos t / Real.sin t) t := fun t ht ↦
      ((Real.hasDerivAt_sin t).log (hsin_pos t ht).ne').congr_deriv (by ring)
    have hv : ∀ t ∈ uIcc ε (π - ε),
        HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.sin (4 * s)) (Real.cos (4 * t)) t :=
      fun t _ ↦ (((Real.hasDerivAt_sin (4 * t)).comp t
        ((hasDerivAt_id t).const_mul 4)).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (ContinuousOn.intervalIntegrable (continuousOn_cos.div continuousOn_sin
        fun t ht ↦ (hsin_pos t ht).ne')) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hibp_eq :
        ∫ t in ε..(π - ε), (Real.cos t / Real.sin t) * ((1 / 4 : ℝ) * Real.sin (4 * t)) =
          (1 / 4 : ℝ) * ∫ t in ε..(π - ε), g t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hsin4 : Real.sin (4 * t) = 4 * Real.sin t * Real.cos t * Real.cos (2 * t) := by
        rw [show 4 * t = 2 * (2 * t) by ring, Real.sin_two_mul, Real.sin_two_mul]; ring
      have hcos2 : 2 * Real.cos t ^ 2 = 1 + Real.cos (2 * t) := by rw [Real.cos_two_mul]; ring
      have hcos4 : 2 * Real.cos (2 * t) ^ 2 = 1 + Real.cos (4 * t) := by
        have h := Real.cos_two_mul (2 * t); rw [show 2 * (2 * t) = 4 * t by ring] at h; linarith
      rw [hsin4]; field_simp [(hsin_pos t ht).ne']
      dsimp only [g]; linear_combination (2 * Real.cos (2 * t)) * hcos2 + hcos4
    have hbd_eq :
        Real.log (Real.sin (π - ε)) * ((1 / 4 : ℝ) * Real.sin (4 * (π - ε))) -
            Real.log (Real.sin ε) * ((1 / 4 : ℝ) * Real.sin (4 * ε)) =
          -(1 / 2 : ℝ) * Real.sin (4 * ε) * Real.log (Real.sin ε) := by
      rw [Real.sin_pi_sub, show 4 * (π - ε) = ((4 : ℤ) : ℝ) * π - 4 * ε by push_cast; ring,
        Real.sin_int_mul_pi_sub, show (-1 : ℝ) ^ (4 : ℤ) = 1 by norm_num, one_mul]; ring
    rw [hibp_eq, hbd_eq]
  have hR_tend :
      Tendsto (fun ε : ℝ ↦ -(1 / 2 : ℝ) * Real.sin (4 * ε) * Real.log (Real.sin ε) -
          (1 / 4 : ℝ) * ∫ u in ε..(π - ε), g u) (𝓝[>] 0) (𝓝 (-π / 4)) := by
    have hbd_tend :
        Tendsto (fun ε : ℝ ↦ -(1 / 2 : ℝ) * Real.sin (4 * ε) * Real.log (Real.sin ε))
          (𝓝[>] 0) (𝓝 0) := by
      rw [show (fun ε : ℝ ↦ -(1 / 2 : ℝ) * Real.sin (4 * ε) * Real.log (Real.sin ε)) =
          fun ε ↦ (-2 * Real.cos ε * Real.cos (2 * ε)) * (Real.sin ε * Real.log (Real.sin ε)) from
        funext fun ε ↦ by
          rw [show 4 * ε = 2 * (2 * ε) by ring, Real.sin_two_mul, Real.sin_two_mul]; ring]
      have h1 : Tendsto (fun ε : ℝ ↦ -2 * Real.cos ε * Real.cos (2 * ε)) (𝓝[>] 0) (𝓝 (-2)) :=
        ((by fun_prop : Continuous (fun ε : ℝ ↦ -2 * Real.cos ε *
          Real.cos (2 * ε))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
      have h2 : Tendsto (fun ε : ℝ ↦ Real.sin ε * Real.log (Real.sin ε)) (𝓝[>] 0) (𝓝 0) :=
        ((Real.continuous_mul_log.comp
          Real.continuous_sin).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp)
      simpa using h1.mul h2
    have hg_tend : Tendsto (fun ε : ℝ ↦ (1 / 4 : ℝ) * ∫ u in ε..(π - ε), g u)
        (𝓝[>] 0) (𝓝 (π / 4)) := by
      let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
      have hG_cont : Continuous G :=
        intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
      rw [show (fun ε : ℝ ↦ (1 / 4 : ℝ) * ∫ u in ε..(π - ε), g u) =
          fun ε ↦ (1 / 4 : ℝ) * (G (π - ε) - G ε) from funext fun ε ↦ by
        rw [intervalIntegral.integral_interval_sub_left (hg_cont.intervalIntegrable 0 (π - ε))
          (hg_cont.intervalIntegrable 0 ε)]]
      have hG_pi : G π = π := by
        have h1 : ∫ u in (0 : ℝ)..π, Real.cos (2 * u) = 0 := by
          have h := intervalIntegral.integral_comp_mul_left Real.cos (two_ne_zero : (2 : ℝ) ≠ 0)
            (a := 0) (b := π)
          rw [mul_zero, integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, smul_zero] at h
          exact h
        have h2 : ∫ u in (0 : ℝ)..π, Real.cos (4 * u) = 0 := by
          have h := intervalIntegral.integral_comp_mul_left Real.cos (by norm_num : (4 : ℝ) ≠ 0)
            (a := 0) (b := π)
          rw [mul_zero, integral_cos, show (4 : ℝ) * π = ((4 : ℤ) : ℝ) * π by push_cast; ring,
            Real.sin_int_mul_pi, Real.sin_zero, sub_self, smul_zero] at h
          exact h
        dsimp only [G, g]
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_add intervalIntegrable_const
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h1, h2]
        simp
      have ht1 : Tendsto (fun ε : ℝ ↦ G (π - ε)) (𝓝[>] 0) (𝓝 (G π)) := by
        have h0 : Tendsto (fun ε : ℝ ↦ π - ε) (𝓝[>] 0) (𝓝 π) := by
          simpa using ((tendsto_const_nhds (x := π)).sub
            (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        exact hG_cont.continuousAt.tendsto.comp h0
      have hlim := (ht1.sub (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).const_mul
        (1 / 4 : ℝ)
      rw [hG_pi, show G 0 = 0 from intervalIntegral.integral_same, sub_zero,
        show (1 / 4 : ℝ) * π = π / 4 by ring] at hlim
      exact hlim
    simpa [sub_eq_add_neg, neg_div] using hbd_tend.sub hg_tend
  exact tendsto_nhds_unique hL_tend (hR_tend.congr' (Filter.eventually_of_mem
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)) fun ε hε ↦ (hR_val ε hε).symm))

/-- Integrability of `y ↦ Real.log |x - y| * semicircleSteadyState1D y` on `ℝ` for every `x`. -/
theorem integrable_log_sub_mul_semicircleSteadyState1D (x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.log |x - y| * semicircleSteadyState1D y) := by
  have h0 : IntegrableOn (fun u : ℝ ↦ Real.log ‖u‖) (Metric.closedBall (0 : ℝ) (|x| + √2)) :=
    TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall _ _)
  have hcomp : IntegrableOn (fun y : ℝ ↦ Real.log ‖y - x‖)
      ((fun y : ℝ ↦ y - x) ⁻¹' Metric.closedBall (0 : ℝ) (|x| + √2)) :=
    ((measurePreserving_sub_right volume x).integrableOn_comp_preimage
      (Homeomorph.subRight x).measurableEmbedding).mpr h0
  have hsubset : Icc (-√2) √2 ⊆
      (fun y : ℝ ↦ y - x) ⁻¹' Metric.closedBall (0 : ℝ) (|x| + √2) := fun y hy ↦ by
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    calc |y - x| ≤ |y| + |x| := abs_sub y x
      _ ≤ √2 + |x| := add_le_add (abs_le.mpr hy) le_rfl
      _ = |x| + √2 := by ring
  have hsub : IntegrableOn (fun y : ℝ ↦ Real.log |x - y|) (Icc (-√2) √2) :=
    (hcomp.mono_set hsubset).congr_fun (fun y _ ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_sub_comm]) measurableSet_Icc
  have hmul := hsub.mul_continuousOn
    (holderWith_semicircleSteadyState1D.continuous (by norm_num)).continuousOn isCompact_Icc
  rw [← integrable_indicator_iff measurableSet_Icc] at hmul
  have hind : (Icc (-√2) √2).indicator (fun y : ℝ ↦ Real.log |x - y| * semicircleSteadyState1D y) =
      fun y : ℝ ↦ Real.log |x - y| * semicircleSteadyState1D y := by
    ext y; by_cases hy : y ∈ Icc (-√2) √2
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy,
        semicircleSteadyState1D_of_gt (lt_of_not_ge fun h ↦ hy (abs_le.mp h)), mul_zero]
  rwa [hind] at hmul

/-- Exact logarithmic convolution of `semicircleSteadyState1D` on `[-\sqrt{2}, \sqrt{2}]`:
`∫ y, Real.log |x - y| * semicircleSteadyState1D y = x ^ 2 / 2 - 1 / 2 - Real.log 2 / 2`. -/
theorem logConvolution_semicircleSteadyState1D {x : ℝ} (hx : |x| ≤ √2) :
    ∫ y : ℝ, Real.log |x - y| * semicircleSteadyState1D y =
      x ^ 2 / 2 - 1 / 2 - Real.log 2 / 2 := by
  let θ₀ := Real.arccos (x / √2)
  have hbd : -1 ≤ x / √2 ∧ x / √2 ≤ 1 := by
    have h1 := abs_le.mp hx; have hs : 0 < √2 := Real.sqrt_pos.mpr two_pos
    exact ⟨(le_div_iff₀ hs).mpr (by linarith), (div_le_iff₀ hs).mpr (by linarith)⟩
  have hx_eq : x = √2 * Real.cos θ₀ := by
    rw [Real.cos_arccos hbd.1 hbd.2, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
  rw [integral_mul_semicircleSteadyState1D (fun y ↦ Real.log |x - y|)]
  let L : ℝ → ℝ := fun u ↦ Real.log |Real.sin u|
  let G : ℝ → ℝ := fun u ↦ L u * (1 - Real.cos (4 * u - 2 * θ₀))
  have hsplit_ae : ∀ᵐ φ : ℝ ∂volume, φ ∈ uIoc 0 π →
      Real.log |x - √2 * Real.cos φ| * Real.sin φ ^ 2 =
        Real.log (2 * √2) * Real.sin φ ^ 2 +
          L ((φ + θ₀) / 2) * ((1 - Real.cos (2 * φ)) / 2) +
          L ((φ - θ₀) / 2) * ((1 - Real.cos (2 * φ)) / 2) := by
    filter_upwards [Measure.ae_ne volume θ₀, Measure.ae_ne volume π] with φ hne_th hne_pi hφ
    rw [uIoc_of_le Real.pi_pos.le] at hφ
    have hφ_lt : φ < π := lt_of_le_of_ne hφ.2 hne_pi
    have hθ_ge : 0 ≤ θ₀ := Real.arccos_nonneg (x / √2)
    have hθ_le : θ₀ ≤ π := Real.arccos_le_pi (x / √2)
    have hsum_pos : 0 < (φ + θ₀) / 2 ∧ (φ + θ₀) / 2 < π := ⟨by linarith [hφ.1], by linarith⟩
    have hsin_sum_ne := (Real.sin_pos_of_pos_of_lt_pi hsum_pos.1 hsum_pos.2).ne'
    have hsin_diff_ne : Real.sin ((φ - θ₀) / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne (fun h0 ↦ hne_th (by linarith) : (φ - θ₀) / 2 ≠ 0) with hd | hd
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hd (by linarith [Real.pi_pos])).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_pos])).ne'
    have htrig : x - √2 * Real.cos φ =
        (2 * √2) * Real.sin ((φ + θ₀) / 2) * Real.sin ((φ - θ₀) / 2) := by
      rw [hx_eq, ← mul_sub, Real.cos_sub_cos, show (θ₀ + φ) / 2 = (φ + θ₀) / 2 by ring,
        show (θ₀ - φ) / 2 = -((φ - θ₀) / 2) by ring, Real.sin_neg]; ring
    have hlog : Real.log |x - √2 * Real.cos φ| =
        Real.log (2 * √2) + L ((φ + θ₀) / 2) + L ((φ - θ₀) / 2) := by
      dsimp only [L]
      rw [htrig, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * √2),
        Real.log_mul (mul_pos (by positivity) (abs_pos.mpr hsin_sum_ne)).ne'
          (abs_pos.mpr hsin_diff_ne).ne',
        Real.log_mul (by positivity) (abs_pos.mpr hsin_sum_ne).ne']
    have hsin_sq : Real.sin φ ^ 2 = (1 - Real.cos (2 * φ)) / 2 := by
      have := Real.sin_sq_add_cos_sq φ; rw [Real.cos_two_mul]; linarith
    rw [hlog, hsin_sq]; ring
  have hi_aff : ∀ s : ℝ, IntervalIntegrable
      (fun φ : ℝ ↦ L ((φ + s) / 2) * ((1 - Real.cos (2 * φ)) / 2)) volume 0 π := fun s ↦ by
    have hc := (intervalIntegrable_log_abs_sin (s / 2) ((π + s) / 2)).comp_mul_left
      (c := (1 / 2 : ℝ))
    rw [show (s / 2) / (1 / 2 : ℝ) = s by ring,
      show ((π + s) / 2) / (1 / 2 : ℝ) = π + s by ring] at hc
    have hd := hc.comp_add_right s
    rw [sub_self, add_sub_cancel_right] at hd
    exact (hd.congr_uIoo fun φ _ ↦ by
      rw [show (1 / 2 : ℝ) * (φ + s) = (φ + s) / 2 by ring]).mul_continuousOn
      (by fun_prop : Continuous _).continuousOn
  have hi_c : IntervalIntegrable (fun φ : ℝ ↦ Real.log (2 * √2) * Real.sin φ ^ 2) volume 0 π :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi_m : IntervalIntegrable
      (fun φ : ℝ ↦ L ((φ - θ₀) / 2) * ((1 - Real.cos (2 * φ)) / 2)) volume 0 π := by
    simpa [sub_eq_add_neg] using hi_aff (-θ₀)
  have h1 : ∫ φ in (0 : ℝ)..π, Real.log (2 * √2) * Real.sin φ ^ 2 = (3 * π / 4) * Real.log 2 := by
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_zero, zero_mul, Real.sin_pi, sub_zero]
    rw [Real.log_mul two_pos.ne' (Real.sqrt_pos.mpr two_pos).ne',
      Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hIp : ∫ φ in (0 : ℝ)..π, L ((φ + θ₀) / 2) * ((1 - Real.cos (2 * φ)) / 2) =
      ∫ u in (θ₀ / 2)..(θ₀ / 2 + π / 2), G u := by
    have hcomp := intervalIntegral.integral_comp_mul_add G (by norm_num : (1 / 2 : ℝ) ≠ 0) (θ₀ / 2)
      (a := 0) (b := π)
    rw [mul_zero, zero_add, show (1 / 2 : ℝ) * π + θ₀ / 2 = θ₀ / 2 + π / 2 by ring,
      smul_eq_mul, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hcomp
    have hmatch : ∫ φ in (0 : ℝ)..π, L ((φ + θ₀) / 2) * ((1 - Real.cos (2 * φ)) / 2) =
        (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..π, G ((1 / 2 : ℝ) * φ + θ₀ / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      dsimp only [G]; rw [show (1 / 2 : ℝ) * φ + θ₀ / 2 = (φ + θ₀) / 2 by ring,
        show 4 * ((φ + θ₀) / 2) - 2 * θ₀ = 2 * φ by ring]; ring
    rw [hmatch, hcomp]; ring
  have hIm : ∫ φ in (0 : ℝ)..π, L ((φ - θ₀) / 2) * ((1 - Real.cos (2 * φ)) / 2) =
      ∫ u in (θ₀ / 2 - π / 2)..(θ₀ / 2), G u := by
    have hcomp := intervalIntegral.integral_comp_mul_add G (by norm_num : -(1 / 2 : ℝ) ≠ 0)
      (θ₀ / 2) (a := 0) (b := π)
    rw [mul_zero, zero_add, show -(1 / 2 : ℝ) * π + θ₀ / 2 = θ₀ / 2 - π / 2 by ring,
      smul_eq_mul, show (-(1 / 2 : ℝ))⁻¹ = -2 by norm_num,
      intervalIntegral.integral_symm (θ₀ / 2 - π / 2) (θ₀ / 2)] at hcomp
    have hmatch : ∫ φ in (0 : ℝ)..π, L ((φ - θ₀) / 2) * ((1 - Real.cos (2 * φ)) / 2) =
        (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..π, G (-(1 / 2 : ℝ) * φ + θ₀ / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      dsimp only [G, L]; rw [show -(1 / 2 : ℝ) * φ + θ₀ / 2 = -((φ - θ₀) / 2) by ring,
        Real.sin_neg, abs_neg, show 4 * (-((φ - θ₀) / 2)) - 2 * θ₀ = -(2 * φ) by ring,
        Real.cos_neg]; ring
    rw [hmatch, hcomp]; ring
  have hG_int : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b ↦ by
    rw [show G = fun u ↦ (1 - Real.cos (4 * u - 2 * θ₀)) * L u by ext u; dsimp [G]; ring]
    exact intervalIntegrable_trig_mul_log_abs_sin _ (by fun_prop) a b
  have hG_per : Function.Periodic G π := fun u ↦ by
    dsimp only [G]
    have hsin : L (u + π) = L u := sin_abs_log_periodic u
    rw [hsin, show 4 * (u + π) - 2 * θ₀ = ((4 * u - 2 * θ₀) + 2 * π) + 2 * π by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hcomb : (∫ u in (θ₀ / 2)..(θ₀ / 2 + π / 2), G u) +
      ∫ u in (θ₀ / 2 - π / 2)..(θ₀ / 2), G u = ∫ u in (0 : ℝ)..π, G u := by
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals (hG_int _ _) (hG_int _ _),
      show θ₀ / 2 + π / 2 = (θ₀ / 2 - π / 2) + π by ring]
    simpa using hG_per.intervalIntegral_add_eq (θ₀ / 2 - π / 2) 0
  have hG_eval : ∫ u in (0 : ℝ)..π, G u = -π * Real.log 2 + (π / 4) * Real.cos (2 * θ₀) := by
    simp_rw [show ∀ u : ℝ, G u = L u - Real.cos (2 * θ₀) * (Real.cos (4 * u) * L u) -
      Real.sin (2 * θ₀) * (Real.sin (4 * u) * L u) from fun u ↦ by
        dsimp only [G]; rw [Real.cos_sub]; ring]
    have ha1 := intervalIntegrable_log_abs_sin 0 π
    have ha2 := (intervalIntegrable_trig_mul_log_abs_sin (fun u ↦ Real.cos (4 * u))
      (by fun_prop) 0 π).const_mul (Real.cos (2 * θ₀))
    have ha3 := (intervalIntegrable_trig_mul_log_abs_sin (fun u ↦ Real.sin (4 * u))
      (by fun_prop) 0 π).const_mul (Real.sin (2 * θ₀))
    rw [intervalIntegral.integral_sub (ha1.sub ha2) ha3, intervalIntegral.integral_sub ha1 ha2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_log_abs_sin_zero_pi, integral_cos_four_mul_log_abs_sin,
      integral_sin_four_mul_log_abs_sin]
    ring
  have hcos2 : Real.cos (2 * θ₀) = x ^ 2 - 1 := by
    rw [Real.cos_two_mul, show Real.cos θ₀ = x / √2 from Real.cos_arccos hbd.1 hbd.2,
      div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [intervalIntegral.integral_congr_ae hsplit_ae,
    intervalIntegral.integral_add (hi_c.add (hi_aff θ₀)) hi_m,
    intervalIntegral.integral_add hi_c (hi_aff θ₀), h1, add_assoc, hIp, hIm, hcomb, hG_eval, hcos2]
  field_simp [Real.pi_ne_zero]; ring

/-- Exact quadratic-logarithmic convolution of `semicircleSteadyState1D` on `[-\sqrt{2}, \sqrt{2}]`:
constant value `3 / 4 + Real.log 2 / 2`, verifying Equation (1.5). -/
theorem quadLogConvolution_semicircleSteadyState1D {x : ℝ} (hx : |x| ≤ √2) :
    ∫ y : ℝ, quadLogKernel1D (x - y) * semicircleSteadyState1D y = 3 / 4 + Real.log 2 / 2 := by
  have hquad_int : Integrable (fun y : ℝ ↦ ((x - y) ^ 2 / 2) * semicircleSteadyState1D y) :=
    ((by fun_prop : Continuous _).mul
      (holderWith_semicircleSteadyState1D.continuous
        (by norm_num))).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -√2) (b := √2))
        (by rw [support_semicircleSteadyState1D]; exact Ioo_subset_Icc_self)).mul_left)
  rw [show (fun y : ℝ ↦ quadLogKernel1D (x - y) * semicircleSteadyState1D y) =
      fun y ↦ ((x - y) ^ 2 / 2) * semicircleSteadyState1D y -
        Real.log |x - y| * semicircleSteadyState1D y from funext fun y ↦ by
      rw [quadLogKernel1D_def]; ring,
    integral_sub hquad_int (integrable_log_sub_mul_semicircleSteadyState1D x),
    quadConvolution_semicircleSteadyState1D x, logConvolution_semicircleSteadyState1D hx]
  ring

/-- Vanishing of `entropyDissipation` on `EuclideanSpace ℝ (Fin 1)` for
`semicircleSteadyState1D` with `quadLogKernel1D` (`H = 0, V = 0`). -/
theorem semicircleSteadyState1D_entropyDissipation_eq_zero :
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ semicircleSteadyState1D (z 0)
    let W : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ quadLogKernel1D (z 0)
    let ξ : EuclideanSpace ℝ (Fin 1) → ℝ := chemicalPotential (fun _ ↦ 0) (fun _ ↦ 0) W ρ
    entropyDissipation ρ ξ = 0 := by
  intro ρ W ξ
  refine (entropyDissipation_eq_zero_of_locally_const fun x hx ↦ ?_).2
  have hx_supp : x 0 ∈ Function.support semicircleSteadyState1D := by simpa [ρ] using hx
  rw [support_semicircleSteadyState1D] at hx_supp
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {z | z 0 ∈ Ioo (-√2) √2}
  refine ⟨U, isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous, hx_supp,
    fun y hy ↦ ?_⟩
  have hξ_eval : ∀ z ∈ U, ξ z = 3 / 4 + Real.log 2 / 2 := fun z hz ↦ by
    dsimp only [ξ]; rw [chemicalPotential_def, zero_add, zero_add, nonlocalConvolution_finOne]
    exact quadLogConvolution_semicircleSteadyState1D (abs_lt.mpr hz).le
  rw [hξ_eval y hy, hξ_eval x hx_supp]

/-- Unit-mass Gaussian initial condition $\rho(x, 0) = \frac{1}{\sqrt{2\pi}} e^{-x^2/2}$. -/
def gaussianInitial1D (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2) / √(2 * π)

/-- Definitional unfolding of `gaussianInitial1D`. -/
theorem gaussianInitial1D_def (x : ℝ) :
    gaussianInitial1D x = Real.exp (-x ^ 2 / 2) / √(2 * π) := rfl

/-- Nonnegativity of `gaussianInitial1D`. -/
theorem gaussianInitial1D_nonneg (x : ℝ) : 0 ≤ gaussianInitial1D x := by
  rw [gaussianInitial1D_def]; positivity

/-- Integrability of `gaussianInitial1D` on `ℝ`. -/
theorem integrable_gaussianInitial1D : Integrable gaussianInitial1D := by
  rw [show gaussianInitial1D = fun x : ℝ ↦ (1 / √(2 * π)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) by
    ext x; rw [gaussianInitial1D_def]; ring_nf]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

/-- Unit total mass of `gaussianInitial1D`. -/
theorem integral_gaussianInitial1D : ∫ x : ℝ, gaussianInitial1D x = 1 := by
  rw [show gaussianInitial1D = fun x : ℝ ↦ (1 / √(2 * π)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) by
    ext x; rw [gaussianInitial1D_def]; ring_nf, integral_const_mul, integral_gaussian (1 / 2 : ℝ),
    show π / (1 / 2 : ℝ) = 2 * π by ring, one_div,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos))]

end Example1

/-! ### 2. Example 2: Porous Medium Diffusion and Gaussian Attraction -/

section Example2

/-- Porous medium internal energy density $H(\rho) = \frac{\nu}{m} \rho^m$. -/
def porousMediumEnergy (ν m r : ℝ) : ℝ := (ν / m) * r ^ m

/-- Definitional unfolding of `porousMediumEnergy`. -/
theorem porousMediumEnergy_def (ν m r : ℝ) : porousMediumEnergy ν m r = (ν / m) * r ^ m := rfl

@[simp, grind =]
theorem porousMediumEnergy_zero (ν m : ℝ) : porousMediumEnergy ν m 0 = 0 := by
  rw [porousMediumEnergy_def]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [Real.zero_rpow hm]

/-- Derivative $H'(r) = \nu r^{m - 1}$ for `1 < m` and `0 < r`. -/
theorem hasDerivAt_porousMediumEnergy_pos {ν m r : ℝ} (hm : 1 < m) (hr : 0 < r) :
    HasDerivAt (porousMediumEnergy ν m) (ν * r ^ (m - 1)) r := by
  have hm0 : m ≠ 0 := by linarith
  rw [show porousMediumEnergy ν m = fun y ↦ (ν / m) * y ^ m from rfl]
  convert ((Real.hasDerivAt_rpow_const (Or.inl hr.ne') :
    HasDerivAt (fun x : ℝ ↦ x ^ m) (m * r ^ (m - 1)) r).const_mul (ν / m)) using 1
  field_simp [hm0]

/-- Derivative $H'(r) = \nu r^{m - 1}$ for `1 < m` and any `r : ℝ` (including `r = 0`). -/
theorem hasDerivAt_porousMediumEnergy {ν m r : ℝ} (hm : 1 < m) :
    HasDerivAt (porousMediumEnergy ν m) (ν * r ^ (m - 1)) r := by
  have hm0 : m ≠ 0 := by linarith
  rw [show porousMediumEnergy ν m = fun y ↦ (ν / m) * y ^ m from rfl]
  convert ((Real.hasDerivAt_rpow_const (Or.inr hm.le) :
    HasDerivAt (fun x : ℝ ↦ x ^ m) (m * r ^ (m - 1)) r).const_mul (ν / m)) using 1
  field_simp [hm0]

/-- Negative Gaussian attraction kernel $W(x) = -e^{-x^2/(2\sigma)} / \sqrt{2\pi\sigma}$. -/
def negGaussianKernel1D (σ x : ℝ) : ℝ := -Real.exp (-x ^ 2 / (2 * σ)) / √(2 * π * σ)

/-- Definitional unfolding of `negGaussianKernel1D`. -/
theorem negGaussianKernel1D_def (σ x : ℝ) :
    negGaussianKernel1D σ x = -Real.exp (-x ^ 2 / (2 * σ)) / √(2 * π * σ) := rfl

@[simp, grind =]
theorem negGaussianKernel1D_neg (σ x : ℝ) :
    negGaussianKernel1D σ (-x) = negGaussianKernel1D σ x := by
  simp [negGaussianKernel1D_def]

/-- Smoothness (`C²`) of `negGaussianKernel1D σ` on `ℝ`. -/
theorem contDiff_negGaussianKernel1D (σ : ℝ) : ContDiff ℝ 2 (negGaussianKernel1D σ) := by
  rw [show negGaussianKernel1D σ = fun x ↦ -Real.exp (-x ^ 2 / (2 * σ)) / √(2 * π * σ) from rfl]
  fun_prop

/-- `negGaussianKernel1D σ` is strictly increasing on `[0, ∞)` when `0 < σ`. -/
theorem strictMonoOn_negGaussianKernel1D {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (negGaussianKernel1D σ) (Set.Ici 0) := fun x hx y hy hxy ↦ by
  rw [negGaussianKernel1D_def, negGaussianKernel1D_def]
  have hsq : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [mem_Ici.mp hx, mem_Ici.mp hy]) hxy
  have hexp : Real.exp (-y ^ 2 / (2 * σ)) < Real.exp (-x ^ 2 / (2 * σ)) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity))
  exact div_lt_div_of_pos_right (neg_lt_neg hexp) (Real.sqrt_pos.mpr (by positivity))

/-- Integrability of `negGaussianKernel1D σ` on `ℝ` for `0 < σ`. -/
theorem integrable_negGaussianKernel1D {σ : ℝ} (hσ : 0 < σ) :
    Integrable (negGaussianKernel1D σ) := by
  rw [show negGaussianKernel1D σ =
      fun x : ℝ ↦ (-1 / √(2 * π * σ)) * Real.exp (-(1 / (2 * σ)) * x ^ 2) by
    ext x; rw [negGaussianKernel1D_def]; ring_nf]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ))).const_mul _

/-- Unit `L¹` norm of `negGaussianKernel1D σ` for `0 < σ`. -/
theorem integral_abs_negGaussianKernel1D {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, |negGaussianKernel1D σ x| = 1 := by
  rw [show (fun x : ℝ ↦ |negGaussianKernel1D σ x|) =
      fun x : ℝ ↦ (1 / √(2 * π * σ)) * Real.exp (-(1 / (2 * σ)) * x ^ 2) by
    ext x; rw [negGaussianKernel1D_def, abs_div, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.sqrt_pos.mpr (by positivity))]; ring_nf,
    integral_const_mul, integral_gaussian (1 / (2 * σ)),
    show π / (1 / (2 * σ)) = 2 * π * σ by field_simp [hσ.ne'], one_div,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]

/-- Explicit derivative of `negGaussianKernel1D σ`. -/
theorem deriv_negGaussianKernel1D (σ x : ℝ) :
    deriv (negGaussianKernel1D σ) x = (x / (σ * √(2 * π * σ))) * Real.exp (-x ^ 2 / (2 * σ)) := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [show negGaussianKernel1D 0 = fun _ ↦ 0 from funext fun t ↦ by
        simp [negGaussianKernel1D_def], deriv_const']; simp
  by_cases hrt : √(2 * π * σ) = 0
  · rw [show negGaussianKernel1D σ = fun _ ↦ 0 from funext fun t ↦ by
        simp [negGaussianKernel1D_def, hrt], deriv_const']
    simp [hrt]
  have hd : HasDerivAt (negGaussianKernel1D σ)
      ((x / (σ * √(2 * π * σ))) * Real.exp (-x ^ 2 / (2 * σ))) x := by
    rw [show negGaussianKernel1D σ = fun t ↦ (-Real.exp (-t ^ 2 / (2 * σ))) / √(2 * π * σ) from rfl]
    have h1 := (((((hasDerivAt_pow 2 x).neg.div_const (2 * σ)).exp).neg).div_const √(2 * π * σ))
    convert h1 using 1
    simp only [Pi.neg_apply]; field_simp [hσ, hrt]; ring
  exact hd.deriv

/-- Integrability of `deriv (negGaussianKernel1D σ)` on `ℝ` (`W^{1,1}`) for `0 < σ`. -/
theorem integrable_deriv_negGaussianKernel1D {σ : ℝ} (hσ : 0 < σ) :
    Integrable (deriv (negGaussianKernel1D σ)) := by
  rw [show deriv (negGaussianKernel1D σ) =
      fun x : ℝ ↦ (1 / (σ * √(2 * π * σ))) * (x * Real.exp (-(1 / (2 * σ)) * x ^ 2)) by
    ext x; rw [deriv_negGaussianKernel1D]; ring_nf]
  exact (integrable_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ))).const_mul _

/-- Exact `W^{1,1}` derivative norm `∫ |deriv (negGaussianKernel1D σ)| = √(2 / (π * σ))`. -/
theorem integral_abs_deriv_negGaussianKernel1D {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, |deriv (negGaussianKernel1D σ) x| = √(2 / (π * σ)) := by
  have heq : (fun x : ℝ ↦ |deriv (negGaussianKernel1D σ) x|) =
      fun x : ℝ ↦ (1 / (σ * √(2 * π * σ))) * (|x| * Real.exp (-(1 / (2 * σ)) * x ^ 2)) := by
    ext x; rw [deriv_negGaussianKernel1D, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < σ * √(2 * π * σ)), abs_of_pos (Real.exp_pos _)]; ring_nf
  have hint_abs : Integrable (fun x : ℝ ↦ |x| * Real.exp (-(1 / (2 * σ)) * x ^ 2)) := by
    have hcongr : (fun x : ℝ ↦ |x| * Real.exp (-(1 / (2 * σ)) * x ^ 2)) =
        fun x ↦ |x * Real.exp (-(1 / (2 * σ)) * x ^ 2)| := funext fun x ↦ by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [hcongr]
    exact (integrable_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ))).abs
  have hIoi : ∫ x in Ioi (0 : ℝ), |x| * Real.exp (-(1 / (2 * σ)) * x ^ 2) = σ := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos (mem_Ioi.mp hx)]]
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -σ * Real.exp (-(1 / (2 * σ)) * t ^ 2))
        (x * Real.exp (-(1 / (2 * σ)) * x ^ 2)) x := fun x _ ↦ by
      have h1 := (((hasDerivAt_pow 2 x).const_mul (-(1 / (2 * σ)))).exp).const_mul (-σ)
      convert h1 using 1; field_simp [hσ.ne']; ring
    have htend : Tendsto (fun t : ℝ ↦ -σ * Real.exp (-(1 / (2 * σ)) * t ^ 2)) atTop (𝓝 0) := by
      have hneg : -(1 / (2 * σ)) < 0 := neg_lt_zero.mpr (div_pos one_pos (mul_pos two_pos hσ))
      have hlin :=
        tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg hneg)
      simpa using hlin.const_mul (-σ)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrable_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * σ))).integrableOn htend]
    simp
  rw [heq, integral_const_mul, integral_even_eq_two_mul_Ioi hint_abs (fun x ↦ by simp), hIoi,
    show 2 * π * σ = (π * σ) * 2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_div (by norm_num)]
  have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpi_ne : √(π * σ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h2_ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  field_simp [hσ.ne', hpi_ne, h2_ne]; nlinarith [h2sq]

/-- Double-Gaussian initial condition
$\rho_0(x) = \frac{1}{\sqrt{8\pi}}[e^{-\frac{1}{2}(x-3)^2} + e^{-\frac{1}{2}(x+3)^2}]$. -/
def twoGaussianInitial1D (x : ℝ) : ℝ :=
  (Real.exp (-(1 / 2 : ℝ) * (x - 3) ^ 2) + Real.exp (-(1 / 2 : ℝ) * (x + 3) ^ 2)) / √(8 * π)

/-- Definitional unfolding of `twoGaussianInitial1D`. -/
theorem twoGaussianInitial1D_def (x : ℝ) : twoGaussianInitial1D x =
    (Real.exp (-(1 / 2 : ℝ) * (x - 3) ^ 2) +
      Real.exp (-(1 / 2 : ℝ) * (x + 3) ^ 2)) / √(8 * π) := rfl

/-- Nonnegativity of `twoGaussianInitial1D`. -/
theorem twoGaussianInitial1D_nonneg (x : ℝ) : 0 ≤ twoGaussianInitial1D x := by
  rw [twoGaussianInitial1D_def]; positivity

/-- Integrability of `twoGaussianInitial1D` on `ℝ`. -/
theorem integrable_twoGaussianInitial1D : Integrable twoGaussianInitial1D := by
  have hi := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show twoGaussianInitial1D = fun x ↦ (1 / √(8 * π)) *
      (Real.exp (-(1 / 2 : ℝ) * (x - 3) ^ 2) + Real.exp (-(1 / 2 : ℝ) * (x + 3) ^ 2)) from
    funext fun x ↦ by rw [twoGaussianInitial1D_def]; ring]
  exact ((hi.comp_sub_right 3).add (hi.comp_add_right 3)).const_mul _

/-- Unit total mass of `twoGaussianInitial1D`. -/
theorem integral_twoGaussianInitial1D : ∫ x : ℝ, twoGaussianInitial1D x = 1 := by
  have hi := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * (x - 3) ^ 2) = √(2 * π) := by
    rw [integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) 3,
      integral_gaussian (1 / 2 : ℝ), show π / (1 / 2 : ℝ) = 2 * π by ring]
  have h2 : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * (x + 3) ^ 2) = √(2 * π) := by
    rw [integral_add_right_eq_self (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) 3,
      integral_gaussian (1 / 2 : ℝ), show π / (1 / 2 : ℝ) = 2 * π by ring]
  have h8 : √(8 * π) = 2 * √(2 * π) := by
    rw [show 8 * π = 2 ^ 2 * (2 * π) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [show twoGaussianInitial1D = fun x ↦ (1 / √(8 * π)) *
      (Real.exp (-(1 / 2 : ℝ) * (x - 3) ^ 2) + Real.exp (-(1 / 2 : ℝ) * (x + 3) ^ 2)) from
    funext fun x ↦ by rw [twoGaussianInitial1D_def]; ring,
    integral_const_mul, integral_add (hi.comp_sub_right 3) (hi.comp_add_right 3), h1, h2, h8]
  field_simp [(Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']; ring

/-- Barenblatt compactly supported profile $\big((C - k x^2) / \nu\big)_+^{1/(m-1)}$. -/
def barenblattProfile1D (ν m C k x : ℝ) : ℝ :=
  (max ((C - k * x ^ 2) / ν) 0) ^ (1 / (m - 1))

/-- Definitional unfolding of `barenblattProfile1D`. -/
theorem barenblattProfile1D_def (ν m C k x : ℝ) :
    barenblattProfile1D ν m C k x = (max ((C - k * x ^ 2) / ν) 0) ^ (1 / (m - 1)) := rfl

/-- Nonnegativity of `barenblattProfile1D`. -/
theorem barenblattProfile1D_nonneg (ν m C k x : ℝ) : 0 ≤ barenblattProfile1D ν m C k x :=
  Real.rpow_nonneg (le_max_right _ _) _

/-- Exact Hölder inequality with exponent `min 1 (1 / (m - 1))` for `barenblattProfile1D` on `ℝ`
when `0 < ν`, `1 < m`, `0 < C`, `0 < k`. -/
theorem barenblattProfile1D_holder_ineq {ν m C k : ℝ}
    (hν : 0 < ν) (hm : 1 < m) (hC : 0 < C) (hk : 0 < k) :
    ∃ L ≥ 0, ∀ x y : ℝ, |barenblattProfile1D ν m C k x - barenblattProfile1D ν m C k y| ≤
      L * |x - y| ^ min 1 (1 / (m - 1)) := by
  let p : ℝ := 1 / (m - 1)
  have hp_pos : 0 < p := div_pos one_pos (sub_pos.mpr hm)
  let f : ℝ → ℝ := fun t ↦ max ((C - k * t ^ 2) / ν) 0
  let Lf : ℝ := 2 * √((C / ν) * (k / ν))
  have hf_lip : ∀ x y : ℝ, |f x - f y| ≤ Lf * |x - y| := fun x y ↦ by
    have hrep : ∀ t : ℝ, f t = max ((C / ν) - (k / ν) * t ^ 2) 0 := fun t ↦ by
      dsimp [f]; rw [show (C - k * t ^ 2) / ν = C / ν - k / ν * t ^ 2 by ring]
    rw [hrep x, hrep y]
    exact lipschitz_max_sub_sq (by positivity) (div_pos hk hν) x y
  rcases le_or_gt 1 p with hp1 | hp1
  · rw [min_eq_left hp1]
    let M : ℝ := C / ν
    have hf_bd : ∀ t : ℝ, 0 ≤ f t ∧ f t ≤ M := fun t ↦
      ⟨le_max_right _ _, max_le (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg t]) hν.le)
        (by positivity)⟩
    have hrpow_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M →
        |a ^ p - b ^ p| ≤ (p * M ^ (p - 1)) * |a - b| := by
      intro a b ha haM hb hbM
      wlog hab : a ≤ b generalizing a b
      · rw [abs_sub_comm (a ^ p), abs_sub_comm a b]; exact this b a hb hbM ha haM (le_of_not_ge hab)
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hlt (Real.continuous_rpow_const hp_pos.le).continuousOn
        (fun t _ ↦ Real.hasDerivAt_rpow_const (Or.inr hp1))
      have hξ0 : 0 ≤ ξ := ha.trans hξ.1.le
      have hdiff : b ^ p - a ^ p = (p * ξ ^ (p - 1)) * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [abs_sub_comm (a ^ p), abs_sub_comm a b, hdiff, abs_mul,
        abs_of_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hξ0 _)),
        abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hξ0 (hξ.2.le.trans hbM) (sub_nonneg.mpr hp1)) hp_pos.le)
        (sub_nonneg.mpr hlt.le)
    refine ⟨(p * M ^ (p - 1)) * Lf, by positivity, fun x y ↦ ?_⟩
    rw [Real.rpow_one]
    calc |barenblattProfile1D ν m C k x - barenblattProfile1D ν m C k y|
        = |f x ^ p - f y ^ p| := rfl
      _ ≤ (p * M ^ (p - 1)) * |f x - f y| :=
          hrpow_lip (f x) (f y) (hf_bd x).1 (hf_bd x).2 (hf_bd y).1 (hf_bd y).2
      _ ≤ (p * M ^ (p - 1)) * (Lf * |x - y|) :=
          mul_le_mul_of_nonneg_left (hf_lip x y) (by positivity)
      _ = (p * M ^ (p - 1) * Lf) * |x - y| := by ring
  · rw [min_eq_right hp1.le]
    have hrpow_sub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |a ^ p - b ^ p| ≤ |a - b| ^ p := by
      intro a b ha hb
      wlog hab : b ≤ a generalizing a b
      · rw [abs_sub_comm (a ^ p), abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hab)
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hp_pos.le)),
        abs_of_nonneg (sub_nonneg.mpr hab)]
      have hadd := Real.rpow_add_le_add_rpow hb (sub_nonneg.mpr hab) hp_pos.le hp1.le
      rw [add_sub_cancel] at hadd; linarith
    refine ⟨Lf ^ p, Real.rpow_nonneg (by positivity) _, fun x y ↦ ?_⟩
    calc |barenblattProfile1D ν m C k x - barenblattProfile1D ν m C k y|
        = |f x ^ p - f y ^ p| := rfl
      _ ≤ |f x - f y| ^ p := hrpow_sub (f x) (f y) (le_max_right _ _) (le_max_right _ _)
      _ ≤ (Lf * |x - y|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (hf_lip x y) hp_pos.le
      _ = Lf ^ p * |x - y| ^ p := Real.mul_rpow (by positivity) (abs_nonneg _)

/-- `barenblattProfile1D ν m C k` satisfies `HolderWith` with exponent `min 1 (1 / (m - 1))`. -/
theorem holderWith_barenblattProfile1D {ν m C k : ℝ}
    (hν : 0 < ν) (hm : 1 < m) (hC : 0 < C) (hk : 0 < k) :
    ∃ L : ℝ≥0, HolderWith L ⟨min 1 (1 / (m - 1)),
      le_min zero_le_one (div_nonneg zero_le_one (sub_pos.mpr hm).le)⟩
      (barenblattProfile1D ν m C k) := by
  obtain ⟨L, hL, hineq⟩ := barenblattProfile1D_holder_ineq hν hm hC hk
  exact ⟨⟨L, hL⟩, holderWith_of_abs_le hL
    (le_min zero_le_one (div_nonneg zero_le_one (sub_pos.mpr hm).le)) hineq⟩

end Example2

end Papers.arxiv_1402_4252

end
