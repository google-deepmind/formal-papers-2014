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

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_1402_4252.Continuous

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# One-Dimensional Multi-Bump Decoupling and Double-Well Steady States

Formalization of the 1D compactly supported / exponential attraction kernels, multi-bump
decoupling with distinct chemical potentials, and double-well asymmetric steady-state families from
Subsection 3.1 (Examples 3 and 4) of Carrillo, Chertock, and Huang (`arXiv:1402.4252v2`).
Examples 1 and 2 live in `Papers.arxiv_1402_4252.Examples1D`.

## Main declarations

* **Example 3**: `compactAttrKernel1D`, `compactAttrKernel1D_def`,
  `compactAttrKernel1D_neg`, `compactAttrKernel1D_eq_zero_of_one_le`,
  `lipschitzWith_compactAttrKernel1D`, `monotoneOn_compactAttrKernel1D`,
  `integral_abs_compactAttrKernel1D`, `negExpKernel1D`, `negExpKernel1D_def`,
  `negExpKernel1D_neg`, `strictMonoOn_negExpKernel1D`, `integrable_negExpKernel1D`,
  `integral_abs_negExpKernel1D`, `intervalChar1D`, `intervalChar1D_def`,
  `intervalChar1D_nonneg`, `integral_intervalChar1D`, `integral_intervalChar1D_two`,
  `integral_intervalChar1D_three`, `compactAttrConvolution_decouple`,
  `compactAttrConvolution_decouple_nhds`, `multibump_steadyState_entropyDissipation_eq_zero`.
* **Example 4**: `doubleWellPotential1D`, `doubleWellPotential1D_def`,
  `doubleWellPotential1D_neg`, `doubleWellPotential1D_ge_neg_quarter`,
  `doubleWellPotential1D_nonneg_of_sqrt_two_le`, `doubleWellSteadyState1D`,
  `doubleWellSteadyState1D_def`, `doubleWellSteadyState1D_nonneg`,
  `doubleWellSteadyState1D_stationary_on_support`, `doubleWellSteadyState1D_twoComponent_props`,
  `doubleWellSteadyState1D_barrier_mass_pos`,
  `exists_infinite_asymmetric_doubleWellSteadyState1D`, `gaussianPacket1D`,
  `gaussianPacket1D_def`, `gaussianPacket1D_nonneg`, `integrable_gaussianPacket1D`,
  `integral_gaussianPacket1D`.

## Source correspondence

* `arxiv_preprint.tex`, Subsection 3.1:
  - Example 3 (lines 612–656): `compactAttrKernel1D`, `negExpKernel1D`, `intervalChar1D`,
    `compactAttrConvolution_decouple`, `multibump_steadyState_entropyDissipation_eq_zero`.
  - Example 4 (lines 658–692): `doubleWellPotential1D`, `doubleWellSteadyState1D`,
    `doubleWellSteadyState1D_twoComponent_props`,
    `exists_infinite_asymmetric_doubleWellSteadyState1D`, `gaussianPacket1D`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1402_4252

open MeasureTheory Real Set Filter Topology

/-! ### 0. Shared Fin 1 and Even-Integral Helpers -/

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

end Helpers

/-! ### 1. Example 3: Compactly Supported & Exponential Attraction, Decoupling -/

section Example3

/-- Compactly supported triangular attraction kernel $W(x) = -(1 - |x|)_+$. -/
def compactAttrKernel1D (x : ℝ) : ℝ := -max (1 - |x|) 0

/-- Definitional unfolding of `compactAttrKernel1D`. -/
theorem compactAttrKernel1D_def (x : ℝ) : compactAttrKernel1D x = -max (1 - |x|) 0 := rfl

@[simp, grind =]
theorem compactAttrKernel1D_neg (x : ℝ) : compactAttrKernel1D (-x) = compactAttrKernel1D x := by
  simp [compactAttrKernel1D_def]

/-- Vanishing of `compactAttrKernel1D` outside `(-1, 1)`. -/
theorem compactAttrKernel1D_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) :
    compactAttrKernel1D x = 0 := by
  rw [compactAttrKernel1D_def, max_eq_right (by linarith), neg_zero]

/-- `compactAttrKernel1D` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_compactAttrKernel1D : LipschitzWith 1 compactAttrKernel1D := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, compactAttrKernel1D_def,
    compactAttrKernel1D_def, neg_sub_neg, abs_sub_comm (max (1 - |y|) 0)]
  have h1 : |max (1 - |x|) 0 - max (1 - |y|) 0| ≤ |(1 - |x|) - (1 - |y|)| := by
    wlog hxy : 1 - |x| ≤ 1 - |y| generalizing x y
    · rw [abs_sub_comm (max (1 - |x|) 0), abs_sub_comm (1 - |x|)]; exact this y x (le_of_not_ge hxy)
    rw [abs_of_nonpos (sub_nonpos.mpr (max_le_max hxy le_rfl)),
      abs_of_nonpos (sub_nonpos.mpr hxy), max_def, max_def]
    split_ifs <;> linarith
  calc |max (1 - |x|) 0 - max (1 - |y|) 0| ≤ |(1 - |x|) - (1 - |y|)| := h1
    _ = |(|y| - |x|)| := by rw [show (1 - |x|) - (1 - |y|) = |y| - |x| by ring]
    _ ≤ |x - y| := by rw [abs_sub_comm |y| |x|]; exact abs_abs_sub_abs_le_abs_sub x y

/-- `compactAttrKernel1D` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_compactAttrKernel1D : MonotoneOn compactAttrKernel1D (Set.Ici 0) :=
  fun _ hx _ hy hxy ↦ by
    rw [compactAttrKernel1D_def, compactAttrKernel1D_def, abs_of_nonneg (mem_Ici.mp hx),
      abs_of_nonneg (mem_Ici.mp hy)]
    exact neg_le_neg (max_le_max (by linarith) le_rfl)

/-- Unit `L¹` norm of `compactAttrKernel1D`. -/
theorem integral_abs_compactAttrKernel1D : ∫ x : ℝ, |compactAttrKernel1D x| = 1 := by
  have heq : (fun x : ℝ ↦ |compactAttrKernel1D x|) =
      (Icc (-1 : ℝ) 1).indicator (fun x ↦ 1 - |x|) := by
    ext x; rw [compactAttrKernel1D_def, abs_neg, abs_of_nonneg (le_max_right _ _),
      Set.indicator_apply]
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · simp only [hx, ↓reduceIte]; rw [max_eq_left (by linarith [abs_le.mpr hx])]
    · simp only [hx, ↓reduceIte]; rw [max_eq_right]
      by_contra hlt; push Not at hlt
      have habs := abs_lt.mp (by linarith : |x| < 1)
      exact hx ⟨habs.1.le, habs.2.le⟩
  have hint : Integrable (fun x : ℝ ↦ |compactAttrKernel1D x|) := by
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (by fun_prop : Continuous (fun x : ℝ ↦ 1 - |x|)).continuousOn.integrableOn_Icc
  have hIoi : ∫ x in Ioi (0 : ℝ), |compactAttrKernel1D x| = 1 / 2 := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext x; simp only [mem_union, mem_Ioi, mem_Ioc]
      exact ⟨fun hx ↦ by
        by_cases h : x ≤ 1 <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)],
        fun h ↦ h.elim (fun h1 ↦ h1.1) one_pos.trans⟩
    have h1 : ∫ x in Ioc (0 : ℝ) 1, |compactAttrKernel1D x| = 1 / 2 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_congr (fun x hx ↦ by
          dsimp only
          rw [uIcc_of_le zero_le_one] at hx
          rw [compactAttrKernel1D_def, abs_neg, abs_of_nonneg (le_max_right _ _),
            abs_of_nonneg hx.1, max_eq_left (sub_nonneg.mpr hx.2)] :
          EqOn (fun x : ℝ ↦ |compactAttrKernel1D x|) (fun x : ℝ ↦ 1 - x) (uIcc 0 1)),
        intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous (fun x : ℝ ↦ x)).intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_id]
      norm_num
    have h2 : ∫ x in Ioi (1 : ℝ), |compactAttrKernel1D x| = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [compactAttrKernel1D_eq_zero_of_one_le (by
          rw [abs_of_pos (one_pos.trans (mem_Ioi.mp hx))]; exact (mem_Ioi.mp hx).le), abs_zero]
    rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn, h1, h2, add_zero]
  rw [integral_even_eq_two_mul_Ioi hint (fun x ↦ by simp), hIoi]; norm_num

/-- Exponential attraction kernel $W(x) = -\frac{1}{2} e^{-|x|}$. -/
def negExpKernel1D (x : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.exp (-|x|)

/-- Definitional unfolding of `negExpKernel1D`. -/
theorem negExpKernel1D_def (x : ℝ) : negExpKernel1D x = -(1 / 2 : ℝ) * Real.exp (-|x|) := rfl

@[simp, grind =]
theorem negExpKernel1D_neg (x : ℝ) : negExpKernel1D (-x) = negExpKernel1D x := by
  simp [negExpKernel1D_def]

/-- `negExpKernel1D` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_negExpKernel1D : StrictMonoOn negExpKernel1D (Set.Ici 0) :=
  fun x hx y hy hxy ↦ by
    rw [negExpKernel1D_def, negExpKernel1D_def, abs_of_nonneg (mem_Ici.mp hx),
      abs_of_nonneg (mem_Ici.mp hy)]
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]

/-- Integrability of `negExpKernel1D` on `ℝ`. -/
theorem integrable_negExpKernel1D : Integrable negExpKernel1D := by
  have heven : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx ↦ by
      rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Iic 0) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext; simp
    have hici : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Ici 0) :=
      heven.congr_set_ae Ioi_ae_eq_Ici.symm
    have hcomp : IntegrableOn (fun x : ℝ ↦ Real.exp (-|-x|)) ((Neg.neg : ℝ → ℝ) ⁻¹' Ici (0 : ℝ)) :=
      (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hici
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun x _ ↦ by simp) measurableSet_Iic
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hneg.union heven
  rw [show negExpKernel1D = fun x ↦ -(1 / 2 : ℝ) * Real.exp (-|x|) from rfl]
  exact hint.const_mul _

/-- Unit `L¹` norm of `negExpKernel1D`. -/
theorem integral_abs_negExpKernel1D : ∫ x : ℝ, |negExpKernel1D x| = 1 := by
  have heq : (fun x : ℝ ↦ |negExpKernel1D x|) = fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-|x|) := by
    ext x; rw [negExpKernel1D_def, abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_pos (Real.exp_pos _)]
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
    convert (integrable_negExpKernel1D.abs).const_mul (2 : ℝ) using 1
    ext x; rw [congrFun heq x]; ring
  have hIoi : ∫ x in Ioi (0 : ℝ), Real.exp (-|x|) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos (mem_Ioi.mp hx)]]
    simpa using integral_exp_neg_Ioi (0 : ℝ)
  rw [heq, integral_const_mul, integral_even_eq_two_mul_Ioi hint_exp (fun x ↦ by simp), hIoi]
  norm_num

/-- Characteristic initial data $\chi_{[-R, R]}$. -/
def intervalChar1D (R x : ℝ) : ℝ := if |x| ≤ R then 1 else 0

/-- Definitional unfolding of `intervalChar1D`. -/
theorem intervalChar1D_def (R x : ℝ) : intervalChar1D R x = if |x| ≤ R then 1 else 0 := rfl

/-- Nonnegativity of `intervalChar1D`. -/
theorem intervalChar1D_nonneg (R x : ℝ) : 0 ≤ intervalChar1D R x := by
  rw [intervalChar1D_def]; split_ifs <;> norm_num

/-- Total mass of `intervalChar1D R` equals `2 * R` for `0 ≤ R`. -/
theorem integral_intervalChar1D {R : ℝ} (hR : 0 ≤ R) :
    ∫ x : ℝ, intervalChar1D R x = 2 * R := by
  rw [show intervalChar1D R = (Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) from
      funext fun x ↦ by simp [intervalChar1D_def, Set.indicator_apply, abs_le],
    integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  ring

/-- Total mass of `\chi_{[-2, 2]}` equals `4`. -/
theorem integral_intervalChar1D_two : ∫ x : ℝ, intervalChar1D 2 x = 4 := by
  rw [integral_intervalChar1D (by norm_num)]; norm_num

/-- Total mass of `\chi_{[-3, 3]}` equals `6`. -/
theorem integral_intervalChar1D_three : ∫ x : ℝ, intervalChar1D 3 x = 6 := by
  rw [integral_intervalChar1D (by norm_num)]; norm_num

private lemma integrable_compactAttr_mul (x : ℝ) {ρ : ℝ → ℝ} (hρ : LocallyIntegrable ρ) :
    Integrable (fun y : ℝ ↦ compactAttrKernel1D (x - y) * ρ y) := by
  have hmul : IntegrableOn (fun y : ℝ ↦ compactAttrKernel1D (x - y) * ρ y) (Icc (x - 1) (x + 1)) :=
    (hρ.integrableOn_isCompact isCompact_Icc).continuousOn_mul
      (lipschitzWith_compactAttrKernel1D.continuous.comp
        (continuous_const.sub continuous_id)).continuousOn isCompact_Icc
  rw [← integrable_indicator_iff measurableSet_Icc] at hmul
  have hind : (Icc (x - 1) (x + 1)).indicator (fun y : ℝ ↦ compactAttrKernel1D (x - y) * ρ y) =
      fun y : ℝ ↦ compactAttrKernel1D (x - y) * ρ y := by
    ext y; by_cases hy : y ∈ Icc (x - 1) (x + 1)
    · rw [indicator_of_mem hy]
    · have h1 : 1 ≤ |x - y| := by
        by_contra hlt; push Not at hlt
        exact hy ⟨by linarith [(abs_lt.mp hlt).2], by linarith [(abs_lt.mp hlt).1]⟩
      rw [indicator_of_notMem hy, compactAttrKernel1D_eq_zero_of_one_le h1, zero_mul]
  rwa [hind] at hmul

/-- **Multi-bump interaction decoupling**: if components `ρ_comp : Fin N → ℝ → ℝ` vanish outside
`supp i` and `∀ i ≠ j, ∀ x ∈ supp i, ∀ y ∈ supp j, 1 ≤ |x - y|`, then on `supp i` the nonlocal
convolution with `compactAttrKernel1D` decouples completely across components. -/
theorem compactAttrConvolution_decouple {N : ℕ} {ρ_comp : Fin N → ℝ → ℝ} {supp : Fin N → Set ℝ}
    (hsupp : ∀ i x, x ∉ supp i → ρ_comp i x = 0)
    (hdist : ∀ i j, i ≠ j → ∀ x ∈ supp i, ∀ y ∈ supp j, 1 ≤ |x - y|)
    (hloc : ∀ i, LocallyIntegrable (ρ_comp i)) {i : Fin N} {x : ℝ} (hx : x ∈ supp i) :
    ∫ y : ℝ, compactAttrKernel1D (x - y) * (∑ j : Fin N, ρ_comp j y) =
      ∫ y : ℝ, compactAttrKernel1D (x - y) * ρ_comp i y := by
  rw [show (fun y : ℝ ↦ compactAttrKernel1D (x - y) * (∑ j : Fin N, ρ_comp j y)) =
      fun y ↦ ∑ j : Fin N, compactAttrKernel1D (x - y) * ρ_comp j y from
    funext fun y ↦ Finset.mul_sum _ _ _,
    MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_compactAttr_mul x (hloc j)]
  refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  change compactAttrKernel1D (x - y) * ρ_comp j y = 0
  by_cases hy : y ∈ supp j
  · rw [compactAttrKernel1D_eq_zero_of_one_le (hdist i j hji.symm x hx y hy), zero_mul]
  · rw [hsupp j y hy, mul_zero]

/-- **Open-neighborhood multi-bump decoupling**: when pairwise support distances exceed `1`
(`1 + δ ≤ |a - b|` for `δ > 0`), there is an open neighborhood `U` of `supp i` disjoint from all
other `supp j` (`j ≠ i`) on which both `∑ j, ρ_comp j` and its interaction convolution with
`compactAttrKernel1D` agree identically with component `i`. -/
theorem compactAttrConvolution_decouple_nhds {N : ℕ} {ρ_comp : Fin N → ℝ → ℝ}
    {supp : Fin N → Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ i x, x ∉ supp i → ρ_comp i x = 0)
    (hdist : ∀ i j, i ≠ j → ∀ a ∈ supp i, ∀ b ∈ supp j, 1 + δ ≤ |a - b|)
    (hloc : ∀ i, LocallyIntegrable (ρ_comp i)) (i : Fin N) :
    ∃ U : Set ℝ, IsOpen U ∧ supp i ⊆ U ∧ (∀ j ≠ i, Disjoint U (supp j)) ∧
      ∀ x ∈ U, (∑ j : Fin N, ρ_comp j x) = ρ_comp i x ∧
        ∫ y : ℝ, compactAttrKernel1D (x - y) * (∑ j : Fin N, ρ_comp j y) =
          ∫ y : ℝ, compactAttrKernel1D (x - y) * ρ_comp i y := by
  let U : Set ℝ := ⋃ a ∈ supp i, Metric.ball a δ
  refine ⟨U, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball,
    fun a ha ↦ mem_biUnion ha (Metric.mem_ball_self hδ), fun j hji ↦ ?_, fun x hx ↦ ?_⟩
  · refine disjoint_left.2 fun x hxU hxj ↦ ?_
    rcases Set.mem_iUnion₂.mp hxU with ⟨a, ha, hxa⟩
    have hax : |x - a| < δ := by simpa [Real.dist_eq] using hxa
    have h1 := hdist i j hji.symm a ha x hxj
    rw [abs_sub_comm] at h1; linarith
  · rcases Set.mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
    have hax : |a - x| < δ := by rw [abs_sub_comm]; simpa [Real.dist_eq] using hxa
    refine ⟨Finset.sum_eq_single i (fun j _ hji ↦ hsupp j x fun hxj ↦ by
      linarith [hdist i j hji.symm a ha x hxj]) (fun hi ↦ absurd (Finset.mem_univ i) hi), ?_⟩
    rw [show (fun y : ℝ ↦ compactAttrKernel1D (x - y) * (∑ j : Fin N, ρ_comp j y)) =
        fun y ↦ ∑ j : Fin N, compactAttrKernel1D (x - y) * ρ_comp j y from
      funext fun y ↦ Finset.mul_sum _ _ _,
      MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_compactAttr_mul x (hloc j)]
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    change compactAttrKernel1D (x - y) * ρ_comp j y = 0
    by_cases hy : y ∈ supp j
    · have h1 : 1 ≤ |x - y| := by linarith [abs_sub_le a x y, hdist i j hji.symm a ha y hy]
      rw [compactAttrKernel1D_eq_zero_of_one_le h1, zero_mul]
    · rw [hsupp j y hy, mul_zero]

/-- **Multi-bump steady-state theorem with distinct chemical potentials**: when components separated
by `≥ 1 + δ` (`δ > 0`) individually satisfy `H'(ρ_comp i) + V + W * ρ_comp i = C i` locally near
`supp i`, the combined density `ρ = ∑ j, ρ_comp j` satisfies Equation (1.5) with possibly
distinct constants `C i`, `ρ * deriv ξ = 0`, and `entropyDissipation = 0` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem multibump_steadyState_entropyDissipation_eq_zero
    {N : ℕ} {H' V : ℝ → ℝ} {ρ_comp : Fin N → ℝ → ℝ} {supp : Fin N → Set ℝ}
    {C : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ i x, x ∉ supp i → ρ_comp i x = 0)
    (hdist : ∀ i j, i ≠ j → ∀ a ∈ supp i, ∀ b ∈ supp j, 1 + δ ≤ |a - b|)
    (hloc : ∀ i, LocallyIntegrable (ρ_comp i))
    (hcomp : ∀ i, ∀ a ∈ supp i, ∃ W_a : Set ℝ, IsOpen W_a ∧ a ∈ W_a ∧
      ∀ x ∈ W_a,
        H' (ρ_comp i x) + V x + ∫ y : ℝ, compactAttrKernel1D (x - y) * ρ_comp i y = C i) :
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ∑ j : Fin N, ρ_comp j (z 0)
    let W₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ compactAttrKernel1D (z 0)
    let V₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ V (z 0)
    (∀ i, ∀ x ∈ supp i,
      H' (∑ j : Fin N, ρ_comp j x) + V x +
        ∫ y : ℝ, compactAttrKernel1D (x - y) * (∑ j : Fin N, ρ_comp j y) = C i) ∧
    (∀ x : ℝ,
      (∑ j : Fin N, ρ_comp j x) *
        deriv (fun t ↦ H' (∑ j : Fin N, ρ_comp j t) + V t +
          ∫ y : ℝ, compactAttrKernel1D (t - y) * (∑ j : Fin N, ρ_comp j y)) x = 0) ∧
    entropyDissipation ρ (chemicalPotential H' V₁ W₁ ρ) = 0 := by
  intro ρ W₁ V₁
  let ξ₁ : ℝ → ℝ := fun t ↦ H' (∑ j : Fin N, ρ_comp j t) + V t +
    ∫ y : ℝ, compactAttrKernel1D (t - y) * (∑ j : Fin N, ρ_comp j y)
  have hnhd : ∀ i, ∀ a ∈ supp i, ∃ O : Set ℝ, IsOpen O ∧ a ∈ O ∧ ∀ x ∈ O, ξ₁ x = C i := by
    intro i a ha
    obtain ⟨U, hUo, hU_sub, _, hU_eq⟩ := compactAttrConvolution_decouple_nhds hδ hsupp hdist hloc i
    obtain ⟨W_a, hWo, haW, hW_eq⟩ := hcomp i a ha
    refine ⟨U ∩ W_a, hUo.inter hWo, ⟨hU_sub ha, haW⟩, fun x hx ↦ ?_⟩
    dsimp only [ξ₁]; rw [(hU_eq x hx.1).1, (hU_eq x hx.1).2]; exact hW_eq x hx.2
  refine ⟨fun i x hx ↦ by obtain ⟨O, _, hxO, hO⟩ := hnhd i x hx; exact hO x hxO, fun x ↦ ?_, ?_⟩
  · by_cases hx : ∃ i, x ∈ supp i
    · rcases hx with ⟨i, hi⟩
      obtain ⟨O, hOo, hxO, hO⟩ := hnhd i x hi
      have hev : ξ₁ =ᶠ[𝓝 x] fun _ ↦ C i := eventuallyEq_of_mem (hOo.mem_nhds hxO) hO
      rw [hev.deriv_eq, deriv_const', mul_zero]
    · push Not at hx
      rw [Finset.sum_eq_zero fun j _ ↦ hsupp j x (hx j), zero_mul]
  · refine (entropyDissipation_eq_zero_of_locally_const fun z hz ↦ ?_).2
    have hz_supp : ∑ j : Fin N, ρ_comp j (z 0) ≠ 0 := by simpa [ρ] using hz
    have hex : ∃ i, z 0 ∈ supp i := by
      by_contra hnone; push Not at hnone
      exact hz_supp (Finset.sum_eq_zero fun j _ ↦ hsupp j (z 0) (hnone j))
    rcases hex with ⟨i, hi⟩
    obtain ⟨O, hOo, hzO, hO⟩ := hnhd i (z 0) hi
    let proj := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    refine ⟨proj ⁻¹' O, hOo.preimage proj.continuous, hzO, fun w hw ↦ ?_⟩
    have hξ_eval : ∀ u ∈ proj ⁻¹' O, chemicalPotential H' V₁ W₁ ρ u = C i := fun u hu ↦ by
      dsimp only [ρ, V₁, W₁]
      rw [chemicalPotential_def,
        nonlocalConvolution_finOne compactAttrKernel1D (fun t ↦ ∑ j, ρ_comp j t) u]
      exact hO (u 0) hu
    rw [hξ_eval w hw, hξ_eval z hzO]

end Example3

/-! ### 2. Example 4: Double-Well Potential and Infinitely Many Steady States -/

section Example4

/-- Double-well confinement potential $V(x) = \frac{x^4}{4} - \frac{x^2}{2}$. -/
def doubleWellPotential1D (x : ℝ) : ℝ := x ^ 4 / 4 - x ^ 2 / 2

/-- Definitional unfolding of `doubleWellPotential1D`. -/
theorem doubleWellPotential1D_def (x : ℝ) :
    doubleWellPotential1D x = x ^ 4 / 4 - x ^ 2 / 2 := rfl

@[simp, grind =]
theorem doubleWellPotential1D_neg (x : ℝ) :
    doubleWellPotential1D (-x) = doubleWellPotential1D x := by
  simp [doubleWellPotential1D_def]; ring

/-- Global minimum bound `-1 / 4 ≤ doubleWellPotential1D x`. -/
theorem doubleWellPotential1D_ge_neg_quarter (x : ℝ) : -1 / 4 ≤ doubleWellPotential1D x := by
  rw [doubleWellPotential1D_def]; nlinarith [sq_nonneg (x ^ 2 - 1)]

/-- Outside `(-√2, √2)`, `doubleWellPotential1D x ≥ 0`. -/
theorem doubleWellPotential1D_nonneg_of_sqrt_two_le {x : ℝ} (hx : √2 ≤ |x|) :
    0 ≤ doubleWellPotential1D x := by
  have hsq : 2 ≤ x ^ 2 := by
    rw [← sq_abs]
    calc (2 : ℝ) = (√2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ |x| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hx 2
  rw [doubleWellPotential1D_def, show x ^ 4 / 4 - x ^ 2 / 2 = x ^ 2 * (x ^ 2 - 2) / 4 by ring]
  exact div_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hsq)) (by norm_num)

/-- Double-well porous-medium steady-state profile
$\rho_\infty(x) = \big((C(x) - V(x))/\nu\big)_+^{1/(m-1)}$. -/
def doubleWellSteadyState1D (ν m : ℝ) (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  (max ((C x - doubleWellPotential1D x) / ν) 0) ^ (1 / (m - 1))

/-- Definitional unfolding of `doubleWellSteadyState1D`. -/
theorem doubleWellSteadyState1D_def (ν m : ℝ) (C : ℝ → ℝ) (x : ℝ) :
    doubleWellSteadyState1D ν m C x =
      (max ((C x - doubleWellPotential1D x) / ν) 0) ^ (1 / (m - 1)) := rfl

/-- Nonnegativity of `doubleWellSteadyState1D`. -/
theorem doubleWellSteadyState1D_nonneg (ν m : ℝ) (C : ℝ → ℝ) (x : ℝ) :
    0 ≤ doubleWellSteadyState1D ν m C x := Real.rpow_nonneg (le_max_right _ _) _

/-- Exact stationarity on support: whenever `doubleWellPotential1D x < C x` (`0 < ν`, `1 < m`),
$\nu \rho_\infty(x)^{m-1} + V(x) = C(x)$. -/
theorem doubleWellSteadyState1D_stationary_on_support {ν m : ℝ} (hν : 0 < ν) (hm : 1 < m)
    {C : ℝ → ℝ} {x : ℝ} (hx : doubleWellPotential1D x < C x) :
    ν * (doubleWellSteadyState1D ν m C x) ^ (m - 1) + doubleWellPotential1D x = C x := by
  have hpos : 0 < (C x - doubleWellPotential1D x) / ν := div_pos (sub_pos.mpr hx) hν
  rw [doubleWellSteadyState1D_def, max_eq_left hpos.le, ← Real.rpow_mul hpos.le,
    one_div_mul_cancel (sub_pos.mpr hm).ne', Real.rpow_one, mul_div_cancel₀ _ hν.ne']
  ring

/-- **Two-component asymmetric steady-state family**: for `C_left, C_right ∈ Ioo (-1 / 4) 0`,
`ρ := doubleWellSteadyState1D ν m (fun x ↦ if x ≤ 0 then C_left else C_right)` vanishes in an open
neighborhood of `0` and outside `(-√2, √2)`, has positive support in both `(-√2, 0)` and
`(0, √2)` with distinct chemical potentials `C_left` vs `C_right`, and has zero continuous
`entropyDissipation` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem doubleWellSteadyState1D_twoComponent_props {ν m C_left C_right : ℝ}
    (hν : 0 < ν) (hm : 1 < m)
    (hL : C_left ∈ Set.Ioo (-1 / 4 : ℝ) 0) (hR : C_right ∈ Set.Ioo (-1 / 4 : ℝ) 0) :
    let C : ℝ → ℝ := fun x ↦ if x ≤ 0 then C_left else C_right
    let ρ : ℝ → ℝ := doubleWellSteadyState1D ν m C
    (∃ δ > 0, ∀ x ∈ Set.Ioo (-δ) δ, ρ x = 0) ∧
    (∀ x : ℝ, √2 ≤ |x| → ρ x = 0) ∧
    (0 < ρ (-1) ∧ 0 < ρ 1) ∧
    (∀ x < 0, ρ x ≠ 0 → ν * (ρ x) ^ (m - 1) + doubleWellPotential1D x = C_left) ∧
    (∀ x > 0, ρ x ≠ 0 → ν * (ρ x) ^ (m - 1) + doubleWellPotential1D x = C_right) ∧
    entropyDissipation (fun z : EuclideanSpace ℝ (Fin 1) ↦ ρ (z 0))
      (chemicalPotential (fun r ↦ ν * r ^ (m - 1))
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ doubleWellPotential1D (z 0)) 0
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ ρ (z 0))) = 0 := by
  intro C ρ
  have hp_pos : 0 < 1 / (m - 1) := div_pos one_pos (sub_pos.mpr hm)
  let cMax : ℝ := max C_left C_right
  have hcMax_neg : cMax < 0 := max_lt hL.2 hR.2
  have hzero_of_le : ∀ x : ℝ, C x ≤ doubleWellPotential1D x → ρ x = 0 := fun x hx ↦ by
    dsimp only [ρ, doubleWellSteadyState1D]
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hν.le),
      Real.zero_rpow hp_pos.ne']
  have hnear0 : ∃ δ > 0, ∀ x ∈ Set.Ioo (-δ) δ, ρ x = 0 := by
    refine ⟨√(-2 * cMax), Real.sqrt_pos.mpr (by linarith), fun x hx ↦ hzero_of_le x ?_⟩
    have hx_sq : x ^ 2 < -2 * cMax := by
      rw [← sq_abs]
      calc |x| ^ 2 < (√(-2 * cMax)) ^ 2 :=
            pow_lt_pow_left₀ (abs_lt.mpr hx) (abs_nonneg x) two_ne_zero
        _ = -2 * cMax := Real.sq_sqrt (by linarith)
    have hV : cMax ≤ doubleWellPotential1D x := by
      rw [doubleWellPotential1D_def]; nlinarith [sq_nonneg x]
    have hC_le : C x ≤ cMax := by
      dsimp only [C]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
    linarith
  have hout : ∀ x : ℝ, √2 ≤ |x| → ρ x = 0 := fun x hx ↦ hzero_of_le x (by
    have hC_neg : C x < 0 := by dsimp only [C]; split_ifs <;> [exact hL.2; exact hR.2]
    linarith [doubleWellPotential1D_nonneg_of_sqrt_two_le hx])
  have hneg1 : 0 < ρ (-1) := by
    have hpos : 0 < (C (-1) - doubleWellPotential1D (-1)) / ν := by
      have : doubleWellPotential1D (-1) = -1 / 4 := by norm_num [doubleWellPotential1D_def]
      have : C (-1) = C_left := by simp [C]
      exact div_pos (by linarith [hL.1]) hν
    dsimp only [ρ, doubleWellSteadyState1D]
    rw [max_eq_left hpos.le]; exact Real.rpow_pos_of_pos hpos _
  have hpos1 : 0 < ρ 1 := by
    have hpos : 0 < (C 1 - doubleWellPotential1D 1) / ν := by
      have : doubleWellPotential1D 1 = -1 / 4 := by norm_num [doubleWellPotential1D_def]
      have : C 1 = C_right := by simp [C]
      exact div_pos (by linarith [hR.1]) hν
    dsimp only [ρ, doubleWellSteadyState1D]
    rw [max_eq_left hpos.le]; exact Real.rpow_pos_of_pos hpos _
  have hstat_L : ∀ x < 0, ρ x ≠ 0 → ν * (ρ x) ^ (m - 1) + doubleWellPotential1D x = C_left :=
    fun x hx hne ↦ by
      have hV : doubleWellPotential1D x < C x := by
        by_contra hle; push Not at hle; exact hne (hzero_of_le x hle)
      simpa [C, hx.le] using doubleWellSteadyState1D_stationary_on_support hν hm hV
  have hstat_R : ∀ x > 0, ρ x ≠ 0 → ν * (ρ x) ^ (m - 1) + doubleWellPotential1D x = C_right :=
    fun x hx hne ↦ by
      have hV : doubleWellPotential1D x < C x := by
        by_contra hle; push Not at hle; exact hne (hzero_of_le x hle)
      simpa [C, hx.not_ge] using doubleWellSteadyState1D_stationary_on_support hν hm hV
  have hed : entropyDissipation (fun z : EuclideanSpace ℝ (Fin 1) ↦ ρ (z 0))
      (chemicalPotential (fun r ↦ ν * r ^ (m - 1))
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ doubleWellPotential1D (z 0)) 0
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ ρ (z 0))) = 0 := by
    refine (entropyDissipation_eq_zero_of_locally_const fun z hz ↦ ?_).2
    have hz_ne : ρ (z 0) ≠ 0 := by simpa using hz
    have hV_lt : doubleWellPotential1D (z 0) < C (z 0) := by
      by_contra hle; push Not at hle; exact hz_ne (hzero_of_le (z 0) hle)
    have hz0_ne : z 0 ≠ 0 := fun hz0 ↦ by
      have hC0 : C 0 = C_left := by simp [C]
      have hV0 : doubleWellPotential1D 0 = 0 := by norm_num [doubleWellPotential1D_def]
      rw [hz0, hC0, hV0] at hV_lt; linarith [hL.2]
    let proj := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let side : Set ℝ := if z 0 < 0 then Iio 0 else Ioi 0
    have hside_open : IsOpen side := by
      dsimp [side]; split_ifs <;> [exact isOpen_Iio; exact isOpen_Ioi]
    have hz_side : z 0 ∈ side := by
      dsimp [side]; split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (le_of_not_gt h) hz0_ne.symm
    let U₁ : Set ℝ := {t | doubleWellPotential1D t < C (z 0)} ∩ side
    have hV_cont : Continuous doubleWellPotential1D := by
      rw [show doubleWellPotential1D = fun t ↦ t ^ 4 / 4 - t ^ 2 / 2 from rfl]; fun_prop
    refine ⟨proj ⁻¹' U₁, ((isOpen_lt hV_cont continuous_const).inter hside_open).preimage
      proj.continuous, ⟨hV_lt, hz_side⟩, fun w hw ↦ ?_⟩
    have hC_eq : ∀ t ∈ U₁, C t = C (z 0) := fun t ht ↦ by
      dsimp only [U₁, side] at ht
      by_cases hz_neg : z 0 < 0
      · simp only [hz_neg, ↓reduceIte, mem_inter_iff, mem_Iio] at ht
        simp only [C, ht.2.le, hz_neg.le, ↓reduceIte]
      · simp only [hz_neg, ↓reduceIte, mem_inter_iff, mem_Ioi] at ht
        have hnz : ¬ z 0 ≤ 0 := fun h ↦ hz_neg (lt_of_le_of_ne h hz0_ne)
        simp only [C, ht.2.not_ge, hnz, ↓reduceIte]
    have hξ_eval : ∀ u ∈ proj ⁻¹' U₁,
        chemicalPotential (fun r ↦ ν * r ^ (m - 1))
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ doubleWellPotential1D (z 0)) 0
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ ρ (z 0)) u = C (z 0) := fun u hu ↦ by
      rw [chemicalPotential_def, nonlocalConvolution_zero_left, add_zero]
      have hu_lt : doubleWellPotential1D (u 0) < C (u 0) := by
        rw [hC_eq (u 0) hu]; exact hu.1
      rw [doubleWellSteadyState1D_stationary_on_support hν hm hu_lt, hC_eq (u 0) hu]
    rw [hξ_eval w hw, hξ_eval z ⟨hV_lt, hz_side⟩]
  exact ⟨hnear0, hout, ⟨hneg1, hpos1⟩, hstat_L, hstat_R, hed⟩

private noncomputable def doubleWellHalfMass (ν m c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..√2, doubleWellSteadyState1D ν m (fun _ ↦ min c 0) x

private lemma doubleWellSteadyState1D_const_continuous {ν m c : ℝ} (hm : 1 < m) :
    Continuous (doubleWellSteadyState1D ν m (fun _ ↦ c)) := by
  have hp : 0 ≤ 1 / (m - 1) := div_nonneg zero_le_one (sub_pos.mpr hm).le
  rw [show doubleWellSteadyState1D ν m (fun _ ↦ c) =
      fun x ↦ (max ((c - (x ^ 4 / 4 - x ^ 2 / 2)) / ν) 0) ^ (1 / (m - 1)) from rfl]
  exact ((continuous_const.sub ((continuous_pow 4).div_const 4 |>.sub
    ((continuous_pow 2).div_const 2))).div_const ν |>.max continuous_const).rpow_const
    fun _ ↦ Or.inr hp

private lemma integral_doubleWellSteadyState1D_twoPiece {ν m cL cR : ℝ}
    (hν : 0 < ν) (hm : 1 < m) (hcL : cL ≤ 0) (hcR : cR ≤ 0) :
    ∫ x : ℝ, doubleWellSteadyState1D ν m (fun t ↦ if t ≤ 0 then cL else cR) x =
      doubleWellHalfMass ν m cL + doubleWellHalfMass ν m cR := by
  let ρ := doubleWellSteadyState1D ν m (fun t ↦ if t ≤ 0 then cL else cR)
  let ρL := doubleWellSteadyState1D ν m (fun _ ↦ cL)
  let ρR := doubleWellSteadyState1D ν m (fun _ ↦ cR)
  have hp_ne : (1 / (m - 1) : ℝ) ≠ 0 := (div_pos one_pos (sub_pos.mpr hm)).ne'
  have hout : ∀ (c : ℝ), c ≤ 0 → ∀ x : ℝ, √2 ≤ |x| →
      doubleWellSteadyState1D ν m (fun _ ↦ c) x = 0 := fun c hc x hx ↦ by
    rw [doubleWellSteadyState1D_def, max_eq_right (div_nonpos_of_nonpos_of_nonneg
      (by linarith [doubleWellPotential1D_nonneg_of_sqrt_two_le hx]) hν.le),
      Real.zero_rpow hp_ne]
  have hsupp_sub : ∀ (c : ℝ), c ≤ 0 →
      HasCompactSupport (doubleWellSteadyState1D ν m (fun _ ↦ c)) := fun c hc ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -√2) (b := √2))
      fun x hx ↦ abs_le.mp (le_of_not_gt fun hgt ↦ hx (hout c hc x hgt.le))
  have hiL : Integrable ρL :=
    (doubleWellSteadyState1D_const_continuous hm).integrable_of_hasCompactSupport (hsupp_sub cL hcL)
  have hiR : Integrable ρR :=
    (doubleWellSteadyState1D_const_continuous hm).integrable_of_hasCompactSupport (hsupp_sub cR hcR)
  have heq_Iio : EqOn ρ ρL (Iio 0) := fun x hx ↦ by
    dsimp only [ρ, ρL, doubleWellSteadyState1D]; simp only [(mem_Iio.mp hx).le, ↓reduceIte]
  have heq_Ioi : EqOn ρ ρR (Ioi 0) := fun x hx ↦ by
    dsimp only [ρ, ρR, doubleWellSteadyState1D]; simp only [(mem_Ioi.mp hx).not_ge, ↓reduceIte]
  have hint_ρ : Integrable ρ := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
    exact (hiL.integrableOn.congr_fun heq_Iio.symm measurableSet_Iio).union
      ((hiR.integrableOn.congr_fun heq_Ioi.symm measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm)
  have hsplit : ∫ x : ℝ, ρ x = (∫ x in Iio (0 : ℝ), ρL x) + ∫ x in Ioi (0 : ℝ), ρR x := by
    have h := integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) hint_ρ
    rw [compl_Iio, setIntegral_congr_set Ioi_ae_eq_Ici.symm,
      setIntegral_congr_fun measurableSet_Iio heq_Iio,
      setIntegral_congr_fun measurableSet_Ioi heq_Ioi] at h
    exact h.symm
  have hsplitR : Ioi (0 : ℝ) = Ioc 0 √2 ∪ Ioi √2 := by
    ext x; simp only [mem_union, mem_Ioi, mem_Ioc]
    exact ⟨fun hx ↦ by
      by_cases h : x ≤ √2 <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)],
      fun h ↦ h.elim (fun h1 ↦ h1.1) (Real.sqrt_pos.mpr two_pos).trans⟩
  have hL_mass : ∫ x in Iio (0 : ℝ), ρL x = doubleWellHalfMass ν m cL := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext; simp [mem_Iio]
    have hcongr : ∫ x in Iio (0 : ℝ), ρL x =
        ∫ x in (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ), ρL (-x) := by
      rw [hpre]; exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦ by
        dsimp [ρL, doubleWellSteadyState1D]; rw [doubleWellPotential1D_neg]
    rw [hcongr, hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding ρL (Ioi 0)]
    have hzR : ∫ x in Ioi √2, ρL x = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      hout cL hcL x (by
        rw [abs_of_pos ((Real.sqrt_pos.mpr two_pos).trans (mem_Ioi.mp hx))]
        exact (mem_Ioi.mp hx).le)
    rw [hsplitR, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hiL.integrableOn hiL.integrableOn, hzR, add_zero,
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg 2)]
    dsimp [doubleWellHalfMass, ρL]; rw [min_eq_left hcL]
  have hR_mass : ∫ x in Ioi (0 : ℝ), ρR x = doubleWellHalfMass ν m cR := by
    have hzR : ∫ x in Ioi √2, ρR x = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      hout cR hcR x (by
        rw [abs_of_pos ((Real.sqrt_pos.mpr two_pos).trans (mem_Ioi.mp hx))]
        exact (mem_Ioi.mp hx).le)
    rw [hsplitR, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hiR.integrableOn hiR.integrableOn, hzR, add_zero,
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg 2)]
    dsimp [doubleWellHalfMass, ρR]; rw [min_eq_left hcR]
  rw [hsplit, hL_mass, hR_mass]

private lemma continuous_doubleWellHalfMass {ν m : ℝ} (hν : 0 < ν) (hm : 1 < m) :
    Continuous (doubleWellHalfMass ν m) := by
  let p : ℝ := 1 / (m - 1)
  have hp : 0 ≤ p := (div_pos one_pos (sub_pos.mpr hm)).le
  let F : ℝ → ℝ → ℝ := fun c x ↦ doubleWellSteadyState1D ν m (fun _ ↦ min c 0) x
  refine intervalIntegral.continuous_of_dominated_interval
    (F := F) (bound := fun _ ↦ ((1 / 4 : ℝ) / ν) ^ p) ?_ ?_ intervalIntegrable_const ?_
  · intro c; exact (doubleWellSteadyState1D_const_continuous hm).aestronglyMeasurable
  · intro c; refine Filter.Eventually.of_forall fun x _ ↦ ?_
    have hnn : 0 ≤ F c x := doubleWellSteadyState1D_nonneg _ _ _ _
    have hnum : (min c 0 - doubleWellPotential1D x) / ν ≤ (1 / 4 : ℝ) / ν :=
      div_le_div_of_nonneg_right
        (by linarith [min_le_right c 0, doubleWellPotential1D_ge_neg_quarter x]) hν.le
    rw [Real.norm_of_nonneg hnn]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le hnum (by positivity)) hp
  · refine Filter.Eventually.of_forall fun x _ ↦ ?_
    dsimp only [F, doubleWellSteadyState1D]
    exact (((continuous_id.min continuous_const).sub continuous_const).div_const ν |>.max
      continuous_const).rpow_const fun _ ↦ Or.inr hp

private lemma strictMonoOn_doubleWellHalfMass {ν m : ℝ} (hν : 0 < ν) (hm : 1 < m) :
    StrictMonoOn (doubleWellHalfMass ν m) (Set.Icc (-1 / 4 : ℝ) 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hp : 0 < 1 / (m - 1) := div_pos one_pos (sub_pos.mpr hm)
  let f₁ := doubleWellSteadyState1D ν m (fun _ ↦ c₁)
  let f₂ := doubleWellSteadyState1D ν m (fun _ ↦ c₂)
  have hf₁_cont : Continuous f₁ := doubleWellSteadyState1D_const_continuous hm
  have hf₂_cont : Continuous f₂ := doubleWellSteadyState1D_const_continuous hm
  have hle : ∀ x : ℝ, f₁ x ≤ f₂ x := fun x ↦ Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max (div_le_div_of_nonneg_right (by linarith) hν.le) le_rfl) hp.le
  have h1_lt : f₁ 1 < f₂ 1 := by
    have hV1 : doubleWellPotential1D 1 = -1 / 4 := by norm_num [doubleWellPotential1D_def]
    have h1 : 0 ≤ (c₁ - doubleWellPotential1D 1) / ν := div_nonneg (by linarith [hc₁.1]) hν.le
    have h2 : (c₁ - doubleWellPotential1D 1) / ν < (c₂ - doubleWellPotential1D 1) / ν :=
      div_lt_div_of_pos_right (by linarith) hν
    dsimp [f₁, f₂, doubleWellSteadyState1D]; rw [max_eq_left h1, max_eq_left (h1.trans h2.le)]
    exact Real.rpow_lt_rpow h1 h2 hp
  have h1_mem : (1 : ℝ) ∈ Icc 0 √2 := ⟨zero_le_one, by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)⟩
  have hpos_diff := intervalIntegral.integral_pos (Real.sqrt_pos.mpr two_pos)
    (hf₂_cont.sub hf₁_cont).continuousOn (fun x _ ↦ sub_nonneg.mpr (hle x))
    ⟨1, h1_mem, sub_pos.mpr h1_lt⟩
  change 0 < ∫ x in (0 : ℝ)..√2, (f₂ x - f₁ x) at hpos_diff
  rw [intervalIntegral.integral_sub (hf₂_cont.intervalIntegrable _ _)
    (hf₁_cont.intervalIntegrable _ _)] at hpos_diff
  dsimp [doubleWellHalfMass]; rw [min_eq_left hc₁.2, min_eq_left hc₂.2]; linarith

/-- The symmetric barrier mass `∫ x, doubleWellSteadyState1D ν m (fun _ ↦ 0) x` is strictly
positive. -/
theorem doubleWellSteadyState1D_barrier_mass_pos {ν m : ℝ} (hν : 0 < ν) (hm : 1 < m) :
    0 < ∫ x : ℝ, doubleWellSteadyState1D ν m (fun _ ↦ 0) x := by
  have h1 := integral_doubleWellSteadyState1D_twoPiece hν hm (cL := 0) (cR := 0) le_rfl le_rfl
  have heq : (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else 0) = fun _ ↦ 0 := by ext; simp
  rw [heq] at h1
  have hmono := strictMonoOn_doubleWellHalfMass hν hm
    (show (-1 / 4 : ℝ) ∈ Icc (-1 / 4) 0 by norm_num) (show (0 : ℝ) ∈ Icc (-1 / 4) 0 by norm_num)
    (by norm_num)
  have h0 : doubleWellHalfMass ν m (-1 / 4) = 0 := by
    dsimp [doubleWellHalfMass]; rw [min_eq_left (by norm_num)]
    exact intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x _ ↦ by
      rw [doubleWellSteadyState1D_def, max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (by linarith [doubleWellPotential1D_ge_neg_quarter x]) hν.le),
        Real.zero_rpow (div_pos one_pos (sub_pos.mpr hm)).ne'])
  linarith

/-- **Infinitely many asymmetric two-component steady states of any prescribed small mass**:
for any `ν > 0`, `m > 1`, and `0 < M` strictly below the symmetric barrier mass
`∫ x, doubleWellSteadyState1D ν m (fun _ ↦ 0) x`, there exist infinitely many distinct asymmetric
two-component steady-state profiles of exact total mass `M` with `C_left ≠ C_right`. -/
theorem exists_infinite_asymmetric_doubleWellSteadyState1D {ν m M : ℝ}
    (hν : 0 < ν) (hm : 1 < m) (hM_pos : 0 < M)
    (hM_lt : M < ∫ x : ℝ, doubleWellSteadyState1D ν m (fun _ ↦ 0) x) :
    Set.Infinite {ρ : ℝ → ℝ | ∃ C_left ∈ Set.Ioo (-1 / 4 : ℝ) 0,
      ∃ C_right ∈ Set.Ioo (-1 / 4 : ℝ) 0, C_left ≠ C_right ∧
        ρ = doubleWellSteadyState1D ν m (fun x ↦ if x ≤ 0 then C_left else C_right) ∧
        (∫ x : ℝ, ρ x) = M ∧
        (∀ x < 0, ρ x ≠ 0 → ν * (ρ x) ^ (m - 1) + doubleWellPotential1D x = C_left) ∧
        (∀ x > 0, ρ x ≠ 0 → ν * (ρ x) ^ (m - 1) + doubleWellPotential1D x = C_right)} := by
  let g := doubleWellHalfMass ν m
  have hg_cont : Continuous g := continuous_doubleWellHalfMass hν hm
  have hg_mono : StrictMonoOn g (Icc (-1 / 4 : ℝ) 0) := strictMonoOn_doubleWellHalfMass hν hm
  have hg_neg : g (-1 / 4) = 0 := by
    dsimp [g, doubleWellHalfMass]; rw [min_eq_left (by norm_num)]
    exact intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x _ ↦ by
      rw [doubleWellSteadyState1D_def, max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (by linarith [doubleWellPotential1D_ge_neg_quarter x]) hν.le),
        Real.zero_rpow (div_pos one_pos (sub_pos.mpr hm)).ne'])
  have hbarrier : ∫ x : ℝ, doubleWellSteadyState1D ν m (fun _ ↦ 0) x = 2 * g 0 := by
    have h1 := integral_doubleWellSteadyState1D_twoPiece hν hm (cL := 0) (cR := 0) le_rfl le_rfl
    have heq : (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else 0) = fun _ ↦ 0 := by ext; simp
    rw [heq] at h1; linarith
  have hM_mem : M / 2 ∈ Ioo (g (-1 / 4)) (g 0) := ⟨by linarith, by linarith⟩
  obtain ⟨cStar, hcStar_mem, hcStar_eq⟩ := intermediate_value_Ioo (by norm_num : (-1 / 4 : ℝ) ≤ 0)
    hg_cont.continuousOn hM_mem
  have hcStar_nhd : ∀ᶠ c in 𝓝 cStar, M - g 0 < g c :=
    hg_cont.continuousAt.eventually (lt_mem_nhds (by linarith))
  rcases Metric.mem_nhds_iff.mp hcStar_nhd with ⟨δ, hδ, hball⟩
  let a : ℝ := max (-1 / 4 : ℝ) (cStar - δ / 2)
  have ha_lt : a < cStar := max_lt hcStar_mem.1 (by linarith)
  let pickCR : ℝ → ℝ := fun cL ↦
    if h : cL ∈ Ioo a cStar then
      (intermediate_value_Ioo hcStar_mem.2.le hg_cont.continuousOn
        (show M - g cL ∈ Ioo (g cStar) (g 0) by
          have h1 : g cL < g cStar := hg_mono
            ⟨le_trans (le_max_left _ _) h.1.le, h.2.le.trans hcStar_mem.2.le⟩
            (Ioo_subset_Icc_self hcStar_mem) h.2
          have h2 : M - g 0 < g cL := hball (Metric.mem_ball.mpr (by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [le_trans (le_max_right _ _) h.1.le], by linarith [h.2]⟩))
          exact ⟨by linarith, by linarith⟩)).choose
    else 0
  let φ : ℝ → (ℝ → ℝ) := fun cL ↦
    doubleWellSteadyState1D ν m (fun x ↦ if x ≤ 0 then cL else pickCR cL)
  have hφ_in : ∀ cL ∈ Ioo a cStar, φ cL ∈
      {ρ : ℝ → ℝ | ∃ C_left ∈ Set.Ioo (-1 / 4 : ℝ) 0, ∃ C_right ∈ Set.Ioo (-1 / 4 : ℝ) 0,
        C_left ≠ C_right ∧
        ρ = doubleWellSteadyState1D ν m (fun x ↦ if x ≤ 0 then C_left else C_right) ∧
        (∫ x : ℝ, ρ x) = M ∧
        (∀ x < 0, ρ x ≠ 0 → ν * (ρ x) ^ (m - 1) + doubleWellPotential1D x = C_left) ∧
        (∀ x > 0, ρ x ≠ 0 → ν * (ρ x) ^ (m - 1) + doubleWellPotential1D x = C_right)} := by
    intro cL hcL
    have hcL_Ioo : cL ∈ Ioo (-1 / 4 : ℝ) 0 :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hcL.1, hcL.2.trans hcStar_mem.2⟩
    have h1 : g cL < g cStar :=
      hg_mono (Ioo_subset_Icc_self hcL_Ioo) (Ioo_subset_Icc_self hcStar_mem) hcL.2
    have h2 : M - g 0 < g cL := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_trans (le_max_right _ _) hcL.1.le], by linarith [hcL.2]⟩))
    have hspec := (intermediate_value_Ioo hcStar_mem.2.le hg_cont.continuousOn
      (show M - g cL ∈ Ioo (g cStar) (g 0) from ⟨by linarith, by linarith⟩)).choose_spec
    have hcR_eq : pickCR cL = _ := dite_eq_left_of_eq_true (eq_true hcL)
    set cR := pickCR cL
    have hcR_Ioo : cR ∈ Ioo cStar 0 := by rw [hcR_eq]; exact hspec.1
    have hg_cR : g cR = M - g cL := by rw [hcR_eq]; exact hspec.2
    have hcR_full : cR ∈ Ioo (-1 / 4 : ℝ) 0 := ⟨hcStar_mem.1.trans hcR_Ioo.1, hcR_Ioo.2⟩
    have hmass : ∫ x : ℝ, φ cL x = M := by
      dsimp [φ]
      rw [integral_doubleWellSteadyState1D_twoPiece hν hm hcL_Ioo.2.le hcR_full.2.le]
      change g cL + g cR = M; linarith
    have hprops := doubleWellSteadyState1D_twoComponent_props hν hm hcL_Ioo hcR_full
    exact ⟨cL, hcL_Ioo, cR, hcR_full, (hcL.2.trans hcR_Ioo.1).ne, rfl, hmass,
      hprops.2.2.2.1, hprops.2.2.2.2.1⟩
  have hφ_inj : Set.InjOn φ (Ioo a cStar) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hval := congrFun heq (-1)
    have hV1 : doubleWellPotential1D (-1) = -1 / 4 := by norm_num [doubleWellPotential1D_def]
    have ha_ge : (-1 / 4 : ℝ) ≤ a := le_max_left (-1 / 4 : ℝ) (cStar - δ / 2)
    have h1 : 0 < (c₁ - doubleWellPotential1D (-1)) / ν :=
      div_pos (by linarith [ha_ge, hc₁.1, hV1]) hν
    have h2 : 0 < (c₂ - doubleWellPotential1D (-1)) / ν :=
      div_pos (by linarith [ha_ge, hc₂.1, hV1]) hν
    dsimp [φ, doubleWellSteadyState1D] at hval
    simp only [show (-1 : ℝ) ≤ 0 by norm_num, ↓reduceIte] at hval
    rw [max_eq_left h1.le, max_eq_left h2.le] at hval
    have hpow := congrArg (fun t : ℝ ↦ t ^ (m - 1)) hval
    rw [← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le, one_div_mul_cancel (sub_pos.mpr hm).ne',
      Real.rpow_one, Real.rpow_one] at hpow
    have := mul_right_cancel₀ (inv_ne_zero hν.ne') (by simpa [div_eq_mul_inv] using hpow)
    linarith
  refine ((Set.Ioo_infinite ha_lt).image hφ_inj).mono ?_
  rintro _ ⟨cL, hcL, rfl⟩
  exact hφ_in cL hcL

/-- Shifted Gaussian initial packet (Equation (3.3)):
$\rho_0(x) = \frac{M}{\sqrt{2\pi\sigma^2}} e^{-\frac{(x - x_c)^2}{2\sigma^2}}$. -/
def gaussianPacket1D (M σsq x_c x : ℝ) : ℝ :=
  (M / √(2 * π * σsq)) * Real.exp (-(x - x_c) ^ 2 / (2 * σsq))

/-- Definitional unfolding of `gaussianPacket1D`. -/
theorem gaussianPacket1D_def (M σsq x_c x : ℝ) :
    gaussianPacket1D M σsq x_c x =
      (M / √(2 * π * σsq)) * Real.exp (-(x - x_c) ^ 2 / (2 * σsq)) := rfl

/-- Nonnegativity of `gaussianPacket1D` for `0 ≤ M`. -/
theorem gaussianPacket1D_nonneg {M : ℝ} (hM : 0 ≤ M) (σsq x_c x : ℝ) :
    0 ≤ gaussianPacket1D M σsq x_c x := by
  rw [gaussianPacket1D_def]; positivity

/-- Integrability of `gaussianPacket1D M σsq x_c` on `ℝ` for `0 < σsq`. -/
theorem integrable_gaussianPacket1D {σsq : ℝ} (hσ : 0 < σsq) (M x_c : ℝ) :
    Integrable (gaussianPacket1D M σsq x_c) := by
  rw [show gaussianPacket1D M σsq x_c =
      fun x : ℝ ↦ (M / √(2 * π * σsq)) * Real.exp (-(1 / (2 * σsq)) * (x - x_c) ^ 2) by
    ext x; rw [gaussianPacket1D_def]; ring_nf]
  exact ((integrable_exp_neg_mul_sq
    (by positivity : 0 < 1 / (2 * σsq))).comp_sub_right x_c).const_mul _

/-- Exact total mass `M` of `gaussianPacket1D M σsq x_c` for `0 < σsq`. -/
theorem integral_gaussianPacket1D {σsq : ℝ} (hσ : 0 < σsq) (M x_c : ℝ) :
    ∫ x : ℝ, gaussianPacket1D M σsq x_c x = M := by
  rw [show gaussianPacket1D M σsq x_c =
      fun x : ℝ ↦ (M / √(2 * π * σsq)) * Real.exp (-(1 / (2 * σsq)) * (x - x_c) ^ 2) by
    ext x; rw [gaussianPacket1D_def]; ring_nf,
    integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(1 / (2 * σsq)) * x ^ 2)) x_c,
    integral_gaussian (1 / (2 * σsq)),
    show π / (1 / (2 * σsq)) = 2 * π * σsq by field_simp [hσ.ne']]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * π * σsq)).ne']

end Example4

end Papers.arxiv_1402_4252

end
