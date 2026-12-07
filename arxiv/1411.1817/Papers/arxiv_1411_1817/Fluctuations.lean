module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanial Burch, Marta D'Elia, R. B.
   Lehoucq, "The exit-time problem for a Markov jump process", arXiv:1411.1817 (v1),
   https://arxiv.org/abs/1411.1817, DOI: https://doi.org/10.1140/epjst/e2014-02331-7. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Sobolev.FractionalDirichlet
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ConvSemigroup

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fluctuations, Compound Poisson Approximation, and Truncated Fractional Energy

Formalization of Section 4 (Fluctuations) and the truncated-fractional convergence remark in
Section 9 of Nathanial Burch, Marta D'Elia, and R. B. Lehoucq, *The exit-time problem for a
Markov jump process* (`arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under
standard Lean axioms.

## Main declarations

* **Infinite activity condition**: `IsInfiniteActivityKernel`, `isInfiniteActivityKernel_def`,
  `isInfiniteActivityKernel_iff`, `not_integrableOn_of_isInfiniteActivityKernel`,
  `isInfiniteActivityKernel_iff_not_integrableOn`.
* **Truncated $\alpha$-stable radial jump-rate kernel and measure**:
  `truncAlphaStableKernel`, `truncAlphaStableMeasure`, infinite activity for $\alpha \ge 0$,
  finite-variation integrability for $\alpha < 1$, infinite variation for $\alpha \ge 1$,
  second-moment finiteness for $\alpha < 2$, and the `ProbabilityTheory.IsLevyMeasure` /
  `ProbabilityTheory.IsFiniteVariationLevyMeasure` classification.
* **Compound Poisson approximation**: `truncAlphaStableApprox`, `truncAlphaStableApproxMeasure`,
  boundedness, compact support, integrability for $\varepsilon > 0$, `IsFiniteMeasure`,
  `ProbabilityTheory.compoundPoissonSemigroup` / `IsConvSemigroup` /
  `ProbabilityTheory.compoundPoissonGenerator` realization, monotonicity in $\varepsilon$,
  kernel majorization, and pointwise convergence as $\varepsilon \to 0^+$.
* **Truncated fractional energy convergence**: `truncatedFractionalEnergy`, relation to
  `truncAlphaStableKernel`, domination by `MeasureTheory.fractionalDirichletForm`, and convergence
  as $\lambda \to \infty$ on `MeasureTheory.MemFractionalDirichletDomain`.

## Source correspondence

* Section 4 (Fluctuations), infinite-activity condition (Eq. (6)):
  `IsInfiniteActivityKernel`, `not_integrableOn_of_isInfiniteActivityKernel`.
* Section 4, truncated $\alpha$-stable radial kernel (Eq. (7a)) and variation regimes
  (Eqs. (7b)–(7c)):
  `truncAlphaStableKernel`, `truncAlphaStableMeasure`,
  `isInfiniteActivityKernel_truncAlphaStableKernel`,
  `integrable_abs_mul_truncAlphaStableKernel`, `not_integrable_abs_mul_truncAlphaStableKernel`,
  `integrable_sq_mul_truncAlphaStableKernel`, `isLevyMeasure_truncAlphaStableMeasure`,
  `isFiniteVariationLevyMeasure_truncAlphaStableMeasure_of_lt_one`,
  `not_isFiniteVariationLevyMeasure_truncAlphaStableMeasure_of_one_le`.
* Section 4, compound Poisson approximation (Eq. (7d)):
  `truncAlphaStableApprox`, `truncAlphaStableApproxMeasure`, `integrable_truncAlphaStableApprox`,
  `isConvSemigroup_compoundPoissonSemigroup_truncAlphaStableApprox`,
  `compoundPoissonGenerator_truncAlphaStableApprox_eq`, `truncAlphaStableApprox_le_kernel`,
  `truncAlphaStableApprox_anti`, `tendsto_truncAlphaStableApprox`.
* Section 9, truncated fractional energy convergence as $\lambda \to \infty$:
  `truncatedFractionalEnergy`, `truncatedFractionalEnergy_eq_integral_truncAlphaStableKernel`,
  `tendsto_truncatedFractionalEnergy`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_1411_1817

/-! ### Infinite activity condition -/

section InfiniteActivity

/-- A two-point jump-rate kernel `γ : ℝ → ℝ → ℝ` satisfies the **infinite activity condition** if
for every base point `x` and every cutoff radius `lam > 0`, `γ x` has infinite integral on
`(-lam, lam)`. -/
def IsInfiniteActivityKernel (γ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x, ∀ lam > 0, ∫⁻ y in Set.Ioo (-lam) lam, ENNReal.ofReal (γ x y) = ⊤

/-- Defining identity for `IsInfiniteActivityKernel`. -/
theorem isInfiniteActivityKernel_def (γ : ℝ → ℝ → ℝ) :
    IsInfiniteActivityKernel γ =
      (∀ x, ∀ lam > 0, ∫⁻ y in Set.Ioo (-lam) lam, ENNReal.ofReal (γ x y) = ⊤) := by rfl

/-- Unfolding characterization of `IsInfiniteActivityKernel`. -/
@[simp, grind =]
theorem isInfiniteActivityKernel_iff (γ : ℝ → ℝ → ℝ) :
    IsInfiniteActivityKernel γ ↔
      ∀ x, ∀ lam > 0, ∫⁻ y in Set.Ioo (-lam) lam, ENNReal.ofReal (γ x y) = ⊤ := by rfl

/-- An infinite-activity kernel `γ x` is not Lebesgue integrable on `(-lam, lam)` for any `x` and
`lam > 0`. -/
theorem not_integrableOn_of_isInfiniteActivityKernel {γ : ℝ → ℝ → ℝ}
    (hγ : IsInfiniteActivityKernel γ) (x : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IntegrableOn (γ x) (Set.Ioo (-lam) lam) volume := by
  intro hint
  have hle : ∫⁻ y in Set.Ioo (-lam) lam, ENNReal.ofReal (γ x y) ≤
      ∫⁻ y in Set.Ioo (-lam) lam, ‖γ x y‖ₑ := by
    refine lintegral_mono fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have htop := hγ x lam hlam
  rw [htop] at hle
  exact not_lt_of_ge hle hint.hasFiniteIntegral

/-- For nonnegative measurable jump-rate kernels, `IsInfiniteActivityKernel` is equivalent to
non-integrability of `γ x` on `(-lam, lam)` for every `x` and `lam > 0`. -/
theorem isInfiniteActivityKernel_iff_not_integrableOn {γ : ℝ → ℝ → ℝ}
    (hmeas : ∀ x, AEStronglyMeasurable (γ x) volume) (hnn : ∀ x y, 0 ≤ γ x y) :
    IsInfiniteActivityKernel γ ↔
      ∀ x, ∀ lam > 0, ¬ IntegrableOn (γ x) (Set.Ioo (-lam) lam) volume := by
  refine ⟨fun hγ x lam hlam ↦ not_integrableOn_of_isInfiniteActivityKernel hγ x hlam,
    fun hnot x lam hlam ↦ ?_⟩
  by_contra hne
  apply hnot x lam hlam
  refine ⟨(hmeas x).restrict, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ y in Set.Ioo (-lam) lam, ‖γ x y‖ₑ =
      ∫⁻ y in Set.Ioo (-lam) lam, ENNReal.ofReal (γ x y) :=
    setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ Real.eNorm_eq_ofReal (hnn x y)
  rw [heq]
  exact lt_top_iff_ne_top.mpr hne

end InfiniteActivity

/-! ### Truncated `α`-stable radial jump-rate kernel -/

section TruncatedAlphaStable

/-- Truncated `α`-stable radial jump-rate kernel `(1 / m) * (1 / |y| ^ (1 + alpha))` on
`0 < |y| < lam` and `0` elsewhere. -/
def truncAlphaStableKernel (m alpha lam y : ℝ) : ℝ :=
  if 0 < |y| ∧ |y| < lam then (1 / m) * (1 / |y| ^ (1 + alpha)) else 0

/-- Defining identity for `truncAlphaStableKernel`. -/
theorem truncAlphaStableKernel_def (m alpha lam y : ℝ) :
    truncAlphaStableKernel m alpha lam y =
      if 0 < |y| ∧ |y| < lam then (1 / m) * (1 / |y| ^ (1 + alpha)) else 0 := by rfl

/-- Evaluation of `truncAlphaStableKernel` when `0 < |y| < lam`. -/
@[simp, grind =]
theorem truncAlphaStableKernel_of_pos {m alpha lam y : ℝ} (hy0 : 0 < |y|) (hlam : |y| < lam) :
    truncAlphaStableKernel m alpha lam y = (1 / m) * (1 / |y| ^ (1 + alpha)) :=
  ite_eq_left ⟨hy0, hlam⟩

/-- Evaluation of `truncAlphaStableKernel` when `y ≠ 0` and `|y| < lam`. -/
theorem truncAlphaStableKernel_of_ne_zero {m alpha lam y : ℝ} (hy0 : y ≠ 0) (hlam : |y| < lam) :
    truncAlphaStableKernel m alpha lam y = (1 / m) * (1 / |y| ^ (1 + alpha)) :=
  truncAlphaStableKernel_of_pos (abs_pos.mpr hy0) hlam

/-- The truncated `α`-stable kernel vanishes at the origin. -/
@[simp, grind =]
theorem truncAlphaStableKernel_of_zero (m alpha lam : ℝ) :
    truncAlphaStableKernel m alpha lam 0 = 0 := by
  simp [truncAlphaStableKernel_def]

/-- Finite-range property: `truncAlphaStableKernel` vanishes for `|y| ≥ lam`. -/
@[simp, grind =]
theorem truncAlphaStableKernel_of_ge {m alpha lam y : ℝ} (hlam : lam ≤ |y|) :
    truncAlphaStableKernel m alpha lam y = 0 :=
  ite_eq_right fun h ↦ not_lt_of_ge hlam h.2

/-- Finite-range property in difference coordinates: `truncAlphaStableKernel m alpha lam (x - y)`
vanishes whenever `|x - y| ≥ lam`. -/
theorem truncAlphaStableKernel_sub_eq_zero_of_ge {m alpha lam x y : ℝ} (hlam : lam ≤ |x - y|) :
    truncAlphaStableKernel m alpha lam (x - y) = 0 :=
  truncAlphaStableKernel_of_ge hlam

/-- Nonnegativity of `truncAlphaStableKernel` for `0 ≤ m`. -/
theorem truncAlphaStableKernel_nonneg {m : ℝ} (hm : 0 ≤ m) (alpha lam y : ℝ) :
    0 ≤ truncAlphaStableKernel m alpha lam y := by
  rw [truncAlphaStableKernel_def]
  split_ifs with h
  · exact mul_nonneg (one_div_nonneg.mpr hm)
      (one_div_nonneg.mpr (Real.rpow_nonneg (abs_nonneg _) _))
  · exact le_rfl

/-- Symmetry of the radial kernel `truncAlphaStableKernel`. -/
@[simp, grind =]
theorem truncAlphaStableKernel_symm (m alpha lam y : ℝ) :
    truncAlphaStableKernel m alpha lam (-y) = truncAlphaStableKernel m alpha lam y := by
  simp [truncAlphaStableKernel_def]

/-- Measurability of `truncAlphaStableKernel m alpha lam`. -/
@[fun_prop]
theorem measurable_truncAlphaStableKernel (m alpha lam : ℝ) :
    Measurable (truncAlphaStableKernel m alpha lam) := by
  have hS : MeasurableSet {y : ℝ | 0 < |y| ∧ |y| < lam} :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  exact Measurable.ite hS (by fun_prop) measurable_const

private theorem integrable_of_even_Ioi {f : ℝ → ℝ} (hf_even : ∀ y, f (-y) = f y)
    (hf_ioi : IntegrableOn f (Set.Ioi 0) volume) : Integrable f volume := by
  have hf_iio : IntegrableOn f (Set.Iio 0) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext y; simp
    have hneg := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hf_ioi
    rw [hpre] at hneg
    exact hneg.congr_fun (fun y _ ↦ hf_even y) measurableSet_Iio
  have hdiff : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) = {0} := by
    ext y; simp [le_antisymm_iff]
  have huni := hf_iio.union hf_ioi
  rw [← integrableOn_univ]
  refine huni.congr_set_ae (ae_eq_set.mpr ⟨by rw [hdiff]; exact measure_singleton 0, by simp⟩)

/-- Infinite activity of `truncAlphaStableKernel`: for `0 < m`, `0 ≤ alpha`, `0 < lam`, and every
`r > 0`, the integral over `(-r, r)` diverges to `⊤`. -/
theorem lintegral_Ioo_truncAlphaStableKernel_eq_top {m alpha lam r : ℝ} (hm : 0 < m)
    (halpha : 0 ≤ alpha) (hlam : 0 < lam) (hr : 0 < r) :
    ∫⁻ y in Set.Ioo (-r) r, ENNReal.ofReal (truncAlphaStableKernel m alpha lam y) = ⊤ := by
  set δ := min r lam
  have hδ : 0 < δ := lt_min hr hlam
  have hsub : Set.Ioo 0 δ ⊆ Set.Ioo (-r) r := fun y hy ↦
    ⟨by linarith [hy.1], hy.2.trans_le (min_le_left _ _)⟩
  have hlow : ∫⁻ y in Set.Ioo 0 δ, ENNReal.ofReal ((1 / m) * y ^ (-(1 + alpha))) ≤
      ∫⁻ y in Set.Ioo (-r) r, ENNReal.ofReal (truncAlphaStableKernel m alpha lam y) := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_).trans_le
      (lintegral_mono_set hsub)
    rw [truncAlphaStableKernel_of_pos (by simpa [abs_of_pos hy.1] using hy.1)
      (by simpa [abs_of_pos hy.1] using hy.2.trans_le (min_le_right _ _)),
      abs_of_pos hy.1, one_div, Real.rpow_neg hy.1.le, one_div]
  have hinf : ∫⁻ y in Set.Ioo 0 δ, ENNReal.ofReal ((1 / m) * y ^ (-(1 + alpha))) = ⊤ := by
    have hmul : ∫⁻ y in Set.Ioo 0 δ, ENNReal.ofReal ((1 / m) * y ^ (-(1 + alpha))) =
        ENNReal.ofReal (1 / m) * ∫⁻ y in Set.Ioo 0 δ, ENNReal.ofReal (y ^ (-(1 + alpha))) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      exact setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦
        ENNReal.ofReal_mul (one_div_nonneg.mpr hm.le)
    rw [hmul]
    have hpow : ∫⁻ y in Set.Ioo 0 δ, ENNReal.ofReal (y ^ (-(1 + alpha))) = ⊤ := by
      by_contra hne
      have hint : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 + alpha))) (Set.Ioo 0 δ) volume := by
        refine ⟨by fun_prop, ?_⟩
        rw [HasFiniteIntegral]
        exact (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦
          Real.eNorm_eq_ofReal (Real.rpow_nonneg hy.1.le _)).trans_lt (lt_top_iff_ne_top.mpr hne)
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ] at hint
      linarith
    rw [hpow, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hm)).ne']
  exact top_unique (hinf ▸ hlow)

/-- `truncAlphaStableKernel` satisfies the infinite activity condition when `0 < m`, `0 ≤ alpha`,
and `0 < lam`. -/
theorem isInfiniteActivityKernel_truncAlphaStableKernel {m alpha lam : ℝ} (hm : 0 < m)
    (halpha : 0 ≤ alpha) (hlam : 0 < lam) :
    IsInfiniteActivityKernel (fun _ y ↦ truncAlphaStableKernel m alpha lam y) :=
  fun _ _ hr ↦ lintegral_Ioo_truncAlphaStableKernel_eq_top hm halpha hlam hr

/-- `truncAlphaStableKernel` is not integrable on `(-r, r)` for any `r > 0` when `0 < m`,
`0 ≤ alpha`, and `0 < lam`. -/
theorem not_integrableOn_truncAlphaStableKernel {m alpha lam r : ℝ} (hm : 0 < m)
    (halpha : 0 ≤ alpha) (hlam : 0 < lam) (hr : 0 < r) :
    ¬ IntegrableOn (truncAlphaStableKernel m alpha lam) (Set.Ioo (-r) r) volume :=
  not_integrableOn_of_isInfiniteActivityKernel
    (isInfiniteActivityKernel_truncAlphaStableKernel hm halpha hlam) 0 hr

private lemma Ioi_zero_eq_Ioo_union_Ici {lam : ℝ} (hlam : 0 < lam) :
    Set.Ioi (0 : ℝ) = Set.Ioo 0 lam ∪ Set.Ici lam := by
  ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
  constructor
  · intro hy; exact (lt_or_ge y lam).imp (fun h ↦ ⟨hy, h⟩) id
  · rintro (⟨hy, _⟩ | hy)
    · exact hy
    · exact hlam.trans_le hy

/-- Finite-variation regime: for `alpha < 1`, `y ↦ |y| * truncAlphaStableKernel m alpha lam y` is
integrable on `ℝ`. -/
theorem integrable_abs_mul_truncAlphaStableKernel (m : ℝ) {alpha : ℝ} (halpha : alpha < 1)
    (lam : ℝ) : Integrable (fun y ↦ |y| * truncAlphaStableKernel m alpha lam y) volume := by
  refine integrable_of_even_Ioi (fun y ↦ by simp) ?_
  rcases le_or_gt lam 0 with hlam | hlam
  · refine integrableOn_zero.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    rw [truncAlphaStableKernel_of_ge (hlam.trans (abs_nonneg y)), mul_zero]
  · have hpow : IntegrableOn (fun y : ℝ ↦ (1 / m) * y ^ (-alpha)) (Set.Ioo 0 lam) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hlam).mpr (by linarith)).const_mul (1 / m)
    have hIoo : IntegrableOn (fun y ↦ |y| * truncAlphaStableKernel m alpha lam y)
        (Set.Ioo 0 lam) volume := by
      refine hpow.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [truncAlphaStableKernel_of_pos (by simpa [abs_of_pos hy.1] using hy.1)
        (by simpa [abs_of_pos hy.1] using hy.2), abs_of_pos hy.1, one_div, one_div,
        ← Real.rpow_neg hy.1.le, mul_left_comm]
      have hy_eq : y * y ^ (-(1 + alpha)) = y ^ (-alpha) := by
        nth_rw 1 [← Real.rpow_one y]
        rw [← Real.rpow_add hy.1]
        ring_nf
      rw [hy_eq]
    rw [Ioi_zero_eq_Ioo_union_Ici hlam]
    refine hIoo.union (integrableOn_zero.congr_fun (fun y (hy : lam ≤ y) ↦ ?_) measurableSet_Ici)
    rw [truncAlphaStableKernel_of_ge (by simpa [abs_of_pos (hlam.trans_le hy)] using hy), mul_zero]

/-- Infinite-variation regime: for `0 < m`, `1 ≤ alpha`, and `0 < lam`,
`y ↦ |y| * truncAlphaStableKernel m alpha lam y` is not integrable on `ℝ`. -/
theorem not_integrable_abs_mul_truncAlphaStableKernel {m alpha lam : ℝ} (hm : 0 < m)
    (halpha : 1 ≤ alpha) (hlam : 0 < lam) :
    ¬ Integrable (fun y ↦ |y| * truncAlphaStableKernel m alpha lam y) volume := by
  intro hint
  have hIoo : IntegrableOn (fun y ↦ |y| * truncAlphaStableKernel m alpha lam y)
      (Set.Ioo 0 lam) volume := hint.integrableOn
  have hmul : IntegrableOn (fun y ↦ m * (|y| * truncAlphaStableKernel m alpha lam y))
      (Set.Ioo 0 lam) volume := hIoo.const_mul m
  have hpow : IntegrableOn (fun y : ℝ ↦ y ^ (-alpha)) (Set.Ioo 0 lam) volume := by
    refine hmul.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [truncAlphaStableKernel_of_pos (by simpa [abs_of_pos hy.1] using hy.1)
      (by simpa [abs_of_pos hy.1] using hy.2), abs_of_pos hy.1, one_div, one_div,
      ← Real.rpow_neg hy.1.le, show m * (y * (m⁻¹ * y ^ (-(1 + alpha)))) =
        (m * m⁻¹) * (y ^ (1 : ℝ) * y ^ (-(1 + alpha))) by rw [Real.rpow_one]; ring,
      mul_inv_cancel₀ hm.ne', one_mul, ← Real.rpow_add hy.1,
      show (1 : ℝ) + -(1 + alpha) = -alpha by ring]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hlam] at hpow
  linarith

/-- Second-moment finiteness: for all `alpha < 2`,
`y ↦ y ^ 2 * truncAlphaStableKernel m alpha lam y` is integrable on `ℝ`. -/
theorem integrable_sq_mul_truncAlphaStableKernel (m : ℝ) {alpha : ℝ} (halpha : alpha < 2)
    (lam : ℝ) : Integrable (fun y ↦ y ^ 2 * truncAlphaStableKernel m alpha lam y) volume := by
  refine integrable_of_even_Ioi (fun y ↦ by simp) ?_
  rcases le_or_gt lam 0 with hlam | hlam
  · refine integrableOn_zero.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    rw [truncAlphaStableKernel_of_ge (hlam.trans (abs_nonneg y)), mul_zero]
  · have hpow : IntegrableOn (fun y : ℝ ↦ (1 / m) * y ^ (1 - alpha)) (Set.Ioo 0 lam) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hlam).mpr (by linarith)).const_mul (1 / m)
    have hIoo : IntegrableOn (fun y ↦ y ^ 2 * truncAlphaStableKernel m alpha lam y)
        (Set.Ioo 0 lam) volume := by
      refine hpow.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
      rw [truncAlphaStableKernel_of_pos (by simpa [abs_of_pos hy.1] using hy.1)
        (by simpa [abs_of_pos hy.1] using hy.2), abs_of_pos hy.1, one_div, one_div,
        ← Real.rpow_neg hy.1.le, mul_left_comm, ← Real.rpow_natCast y 2, ← Real.rpow_add hy.1]
      ring_nf
    rw [Ioi_zero_eq_Ioo_union_Ici hlam]
    refine hIoo.union (integrableOn_zero.congr_fun (fun y (hy : lam ≤ y) ↦ ?_) measurableSet_Ici)
    rw [truncAlphaStableKernel_of_ge (by simpa [abs_of_pos (hlam.trans_le hy)] using hy), mul_zero]

/-- Sharpness of the second-moment condition at `alpha ≥ 2`. -/
theorem not_integrable_sq_mul_truncAlphaStableKernel {m alpha lam : ℝ} (hm : 0 < m)
    (halpha : 2 ≤ alpha) (hlam : 0 < lam) :
    ¬ Integrable (fun y ↦ y ^ 2 * truncAlphaStableKernel m alpha lam y) volume := by
  intro hint
  have hIoo : IntegrableOn (fun y ↦ y ^ 2 * truncAlphaStableKernel m alpha lam y)
      (Set.Ioo 0 lam) volume := hint.integrableOn
  have hmul : IntegrableOn (fun y ↦ m * (y ^ 2 * truncAlphaStableKernel m alpha lam y))
      (Set.Ioo 0 lam) volume := hIoo.const_mul m
  have hpow : IntegrableOn (fun y : ℝ ↦ y ^ (1 - alpha)) (Set.Ioo 0 lam) volume := by
    refine hmul.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [truncAlphaStableKernel_of_pos (by simpa [abs_of_pos hy.1] using hy.1)
      (by simpa [abs_of_pos hy.1] using hy.2), abs_of_pos hy.1, one_div, one_div,
      ← Real.rpow_neg hy.1.le, show m * (y ^ 2 * (m⁻¹ * y ^ (-(1 + alpha)))) =
        (m * m⁻¹) * (y ^ 2 * y ^ (-(1 + alpha))) by ring, mul_inv_cancel₀ hm.ne', one_mul,
      ← Real.rpow_natCast y 2, ← Real.rpow_add hy.1,
      show ((2 : ℕ) : ℝ) + -(1 + alpha) = 1 - alpha by push_cast; ring]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hlam] at hpow
  linarith

/-- Truncated `α`-stable Lévy measure on `ℝ` with density `truncAlphaStableKernel m alpha lam`. -/
def truncAlphaStableMeasure (m alpha lam : ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (truncAlphaStableKernel m alpha lam y)

/-- Defining identity for `truncAlphaStableMeasure`. -/
theorem truncAlphaStableMeasure_def (m alpha lam : ℝ) :
    truncAlphaStableMeasure m alpha lam =
      volume.withDensity fun y ↦ ENNReal.ofReal (truncAlphaStableKernel m alpha lam y) := by rfl

/-- `truncAlphaStableMeasure` is `σ`-finite for all parameters. -/
instance instSigmaFiniteTruncAlphaStableMeasure (m alpha lam : ℝ) :
    SigmaFinite (truncAlphaStableMeasure m alpha lam) := by
  rw [truncAlphaStableMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

/-- For all `alpha < 2`, `truncAlphaStableMeasure m alpha lam` is a Lévy measure. -/
theorem isLevyMeasure_truncAlphaStableMeasure (m : ℝ) {alpha : ℝ} (halpha : alpha < 2)
    (lam : ℝ) : IsLevyMeasure (truncAlphaStableMeasure m alpha lam) := by
  refine ⟨?_, ?_⟩
  · rw [truncAlphaStableMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]
  · rw [truncAlphaStableMeasure_def, lintegral_withDensity_eq_lintegral_mul _
      (measurable_truncAlphaStableKernel m alpha lam).ennreal_ofReal (by fun_prop)]
    refine (lintegral_mono fun y ↦ ?_).trans_lt
      (integrable_sq_mul_truncAlphaStableKernel m halpha lam).hasFiniteIntegral
    simp only [Pi.mul_apply, Real.eNorm_eq_ofReal_abs]
    have hmin : min (‖y‖ ^ 2) 1 ≤ y ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      exact min_le_left _ _
    rcases le_total 0 (truncAlphaStableKernel m alpha lam y) with hk | hk
    · rw [← ENNReal.ofReal_mul hk]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hmin hk).trans
        ((mul_comm _ _).le.trans (le_abs_self _)))
    · rw [ENNReal.ofReal_of_nonpos hk, zero_mul]
      exact zero_le

/-- Finite-variation Lévy measure classification for `alpha < 1`. -/
theorem isFiniteVariationLevyMeasure_truncAlphaStableMeasure_of_lt_one (m : ℝ) {alpha : ℝ}
    (halpha : alpha < 1) (lam : ℝ) :
    IsFiniteVariationLevyMeasure (truncAlphaStableMeasure m alpha lam) := by
  refine ⟨isLevyMeasure_truncAlphaStableMeasure m (by linarith) lam, ?_⟩
  rw [truncAlphaStableMeasure_def, lintegral_withDensity_eq_lintegral_mul _
    (measurable_truncAlphaStableKernel m alpha lam).ennreal_ofReal (by fun_prop)]
  refine (lintegral_mono fun y ↦ ?_).trans_lt
    (integrable_abs_mul_truncAlphaStableKernel m halpha lam).hasFiniteIntegral
  simp only [Pi.mul_apply, Real.eNorm_eq_ofReal_abs]
  have hmin : min ‖y‖ 1 ≤ |y| := by
    rw [Real.norm_eq_abs]
    exact min_le_left _ _
  rcases le_total 0 (truncAlphaStableKernel m alpha lam y) with hk | hk
  · rw [← ENNReal.ofReal_mul hk]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hmin hk).trans
      ((mul_comm _ _).le.trans (le_abs_self _)))
  · rw [ENNReal.ofReal_of_nonpos hk, zero_mul]
    exact zero_le

/-- Infinite-variation Lévy measure classification for `1 ≤ alpha` when `0 < m` and `0 < lam`. -/
theorem not_isFiniteVariationLevyMeasure_truncAlphaStableMeasure_of_one_le {m alpha lam : ℝ}
    (hm : 0 < m) (halpha : 1 ≤ alpha) (hlam : 0 < lam) :
    ¬ IsFiniteVariationLevyMeasure (truncAlphaStableMeasure m alpha lam) := by
  intro hfv
  set r := min 1 lam
  have hr : 0 < r := lt_min zero_lt_one hlam
  have hsmall :
      ∫⁻ y in Set.Ioo 0 r, ENNReal.ofReal y ∂(truncAlphaStableMeasure m alpha lam) < ∞ := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_).trans_lt
      ((setLIntegral_le_lintegral _ _).trans_lt hfv.2)
    rw [Real.norm_eq_abs, abs_of_pos hy.1, min_eq_left (hy.2.le.trans (min_le_left _ _))]
  rw [truncAlphaStableMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_truncAlphaStableKernel m alpha lam).ennreal_ofReal ENNReal.measurable_ofReal
    measurableSet_Ioo] at hsmall
  have hmul : ∫⁻ y in Set.Ioo 0 r,
      ((fun y ↦ ENNReal.ofReal (truncAlphaStableKernel m alpha lam y)) * ENNReal.ofReal) y =
      ENNReal.ofReal (1 / m) * ∫⁻ y in Set.Ioo 0 r, ENNReal.ofReal (y ^ (-alpha)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    simp only [Pi.mul_apply]
    rw [truncAlphaStableKernel_of_pos (by simpa [abs_of_pos hy.1] using hy.1)
        (by simpa [abs_of_pos hy.1] using hy.2.trans_le (min_le_right _ _)),
      abs_of_pos hy.1, one_div (m : ℝ), one_div (y ^ (1 + alpha)), ← Real.rpow_neg hy.1.le,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hm.le) (Real.rpow_nonneg hy.1.le _)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]
    congr 1
    rw [mul_assoc, ← Real.rpow_add_one hy.1.ne']
    ring_nf
  rw [hmul] at hsmall
  have hlt : ∫⁻ y in Set.Ioo 0 r, ENNReal.ofReal (y ^ (-alpha)) < ∞ := by
    by_contra hge
    have htop : ∫⁻ y in Set.Ioo 0 r, ENNReal.ofReal (y ^ (-alpha)) = ∞ :=
      top_le_iff.mp (not_lt.mp hge)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hm)).ne'] at hsmall
    exact lt_irrefl ∞ hsmall
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (-alpha)) (Set.Ioo 0 r) volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    exact (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hy.1.le _)).trans_lt hlt
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr] at hint
  linarith

/-- Exact finite-variation dichotomy for `truncAlphaStableMeasure` on `0 < alpha < 2` with
`0 < m` and `0 < lam`. -/
theorem isFiniteVariationLevyMeasure_truncAlphaStableMeasure_iff {m alpha lam : ℝ} (hm : 0 < m)
    (hlam : 0 < lam) :
    IsFiniteVariationLevyMeasure (truncAlphaStableMeasure m alpha lam) ↔ alpha < 1 :=
  ⟨fun h ↦ lt_of_not_ge fun hge ↦
      not_isFiniteVariationLevyMeasure_truncAlphaStableMeasure_of_one_le hm hge hlam h,
    fun h ↦ isFiniteVariationLevyMeasure_truncAlphaStableMeasure_of_lt_one m h lam⟩

/-- Benchmark witness (infinite activity, finite variation) at `m = 1`, `alpha = 1 / 2`,
`lam = 1`. -/
theorem witness_truncAlphaStable_finiteVariation :
    IsInfiniteActivityKernel (fun _ y ↦ truncAlphaStableKernel 1 (1 / 2) 1 y) ∧
      IsFiniteVariationLevyMeasure (truncAlphaStableMeasure 1 (1 / 2) 1) :=
  ⟨isInfiniteActivityKernel_truncAlphaStableKernel one_pos (by norm_num) one_pos,
    isFiniteVariationLevyMeasure_truncAlphaStableMeasure_of_lt_one 1 (by norm_num) 1⟩

/-- Benchmark witness (infinite activity, infinite variation Lévy measure) at `m = 1000`,
`alpha = 3 / 2`, `lam = 1`. -/
theorem witness_truncAlphaStable_infiniteVariation :
    IsInfiniteActivityKernel (fun _ y ↦ truncAlphaStableKernel 1000 (3 / 2) 1 y) ∧
      IsLevyMeasure (truncAlphaStableMeasure 1000 (3 / 2) 1) ∧
      ¬ IsFiniteVariationLevyMeasure (truncAlphaStableMeasure 1000 (3 / 2) 1) :=
  ⟨isInfiniteActivityKernel_truncAlphaStableKernel (by norm_num) (by norm_num) one_pos,
    isLevyMeasure_truncAlphaStableMeasure 1000 (by norm_num) 1,
    not_isFiniteVariationLevyMeasure_truncAlphaStableMeasure_of_one_le
      (by norm_num) (by norm_num) one_pos⟩

end TruncatedAlphaStable

/-! ### Compound Poisson approximation -/

section CompoundPoissonApprox

/-- Truncated compound Poisson approximation `ν_ε` of the truncated `α`-stable kernel. -/
def truncAlphaStableApprox (m alpha lam eps y : ℝ) : ℝ :=
  if |y| < eps then (1 / m) * (1 / eps ^ (1 + alpha))
  else if |y| < lam then (1 / m) * (1 / |y| ^ (1 + alpha))
  else 0

/-- Defining identity for `truncAlphaStableApprox`. -/
theorem truncAlphaStableApprox_def (m alpha lam eps y : ℝ) :
    truncAlphaStableApprox m alpha lam eps y =
      if |y| < eps then (1 / m) * (1 / eps ^ (1 + alpha))
      else if |y| < lam then (1 / m) * (1 / |y| ^ (1 + alpha))
      else 0 := by rfl

/-- Evaluation of `truncAlphaStableApprox` on the inner plateau `|y| < eps`. -/
@[simp, grind =]
theorem truncAlphaStableApprox_of_lt {m alpha lam eps y : ℝ} (hy : |y| < eps) :
    truncAlphaStableApprox m alpha lam eps y = (1 / m) * (1 / eps ^ (1 + alpha)) :=
  ite_eq_left hy

/-- Evaluation of `truncAlphaStableApprox` in the intermediate annulus `eps ≤ |y| < lam`. -/
@[simp, grind =]
theorem truncAlphaStableApprox_of_le_lt {m alpha lam eps y : ℝ} (hlo : eps ≤ |y|)
    (hhi : |y| < lam) :
    truncAlphaStableApprox m alpha lam eps y = (1 / m) * (1 / |y| ^ (1 + alpha)) := by
  rw [truncAlphaStableApprox_def, ite_eq_right (not_lt.mpr hlo), ite_eq_left hhi]

/-- Evaluation of `truncAlphaStableApprox` outside both cutoffs (`eps ≤ |y|` and `lam ≤ |y|`). -/
@[simp, grind =]
theorem truncAlphaStableApprox_of_ge {m alpha lam eps y : ℝ} (heps : eps ≤ |y|)
    (hlam : lam ≤ |y|) : truncAlphaStableApprox m alpha lam eps y = 0 := by
  rw [truncAlphaStableApprox_def, ite_eq_right (not_lt.mpr heps), ite_eq_right (not_lt.mpr hlam)]

/-- Nonnegativity of `truncAlphaStableApprox` for `0 ≤ m`. -/
theorem truncAlphaStableApprox_nonneg {m : ℝ} (hm : 0 ≤ m) (alpha lam eps y : ℝ) :
    0 ≤ truncAlphaStableApprox m alpha lam eps y := by
  rw [truncAlphaStableApprox_def]
  split_ifs with h1 h2
  · have heps : 0 ≤ eps := (abs_nonneg y).trans h1.le
    exact mul_nonneg (one_div_nonneg.mpr hm) (one_div_nonneg.mpr (Real.rpow_nonneg heps _))
  · exact mul_nonneg (one_div_nonneg.mpr hm)
      (one_div_nonneg.mpr (Real.rpow_nonneg (abs_nonneg y) _))
  · exact le_rfl

/-- Symmetry of `truncAlphaStableApprox`. -/
@[simp, grind =]
theorem truncAlphaStableApprox_symm (m alpha lam eps y : ℝ) :
    truncAlphaStableApprox m alpha lam eps (-y) = truncAlphaStableApprox m alpha lam eps y := by
  simp [truncAlphaStableApprox_def]

/-- Measurability of `truncAlphaStableApprox m alpha lam eps`. -/
@[fun_prop]
theorem measurable_truncAlphaStableApprox (m alpha lam eps : ℝ) :
    Measurable (truncAlphaStableApprox m alpha lam eps) :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
      (by fun_prop) measurable_const)

/-- Sharp uniform upper bound `(1 / m) * (1 / eps ^ (1 + alpha))` for `-1 ≤ alpha`, `0 ≤ m`,
`0 < eps`. -/
theorem truncAlphaStableApprox_le_of_nonneg {m alpha : ℝ} (hm : 0 ≤ m) (halpha : -1 ≤ alpha)
    (lam : ℝ) {eps : ℝ} (heps : 0 < eps) (y : ℝ) :
    truncAlphaStableApprox m alpha lam eps y ≤ (1 / m) * (1 / eps ^ (1 + alpha)) := by
  rw [truncAlphaStableApprox_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have hpow : eps ^ (1 + alpha) ≤ |y| ^ (1 + alpha) :=
      Real.rpow_le_rpow heps.le (not_lt.mp h1) (by linarith)
    have hdiv : 1 / |y| ^ (1 + alpha) ≤ 1 / eps ^ (1 + alpha) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos heps _) hpow
    exact mul_le_mul_of_nonneg_left hdiv (one_div_nonneg.mpr hm)
  · exact mul_nonneg (one_div_nonneg.mpr hm) (one_div_nonneg.mpr (Real.rpow_nonneg heps.le _))

/-- General uniform norm bound for `truncAlphaStableApprox m alpha lam eps` when `0 < eps`. -/
theorem norm_truncAlphaStableApprox_le (m alpha lam : ℝ) {eps : ℝ} (heps : 0 < eps) (y : ℝ) :
    ‖truncAlphaStableApprox m alpha lam eps y‖ ≤
      |1 / m| * max (eps ^ (-(1 + alpha))) ((max lam eps) ^ (-(1 + alpha))) := by
  set R := max lam eps
  have hR_nn : 0 ≤ max (eps ^ (-(1 + alpha))) (R ^ (-(1 + alpha))) :=
    le_trans (Real.rpow_nonneg heps.le _) (le_max_left _ _)
  rw [Real.norm_eq_abs, truncAlphaStableApprox_def]
  split_ifs with h1 h2
  · rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg heps.le _)),
      one_div (eps ^ (1 + alpha)), ← Real.rpow_neg heps.le]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  · have hy_lo : eps ≤ |y| := not_lt.mp h1
    have hy_hi : |y| ≤ R := h2.le.trans (le_max_left _ _)
    have hy0 : 0 < |y| := heps.trans_le hy_lo
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hy0.le _)),
      one_div (|y| ^ (1 + alpha)), ← Real.rpow_neg hy0.le]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_total 0 (-(1 + alpha)) with hpow | hpow
    · exact (Real.rpow_le_rpow hy0.le hy_hi hpow).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos heps hy_lo hpow).trans (le_max_left _ _)
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) hR_nn

/-- When `eps ≤ lam`, `truncAlphaStableApprox` vanishes outside `[-lam, lam]`. -/
theorem truncAlphaStableApprox_eq_zero_of_notMem_Icc {m alpha lam eps y : ℝ}
    (heps : eps ≤ lam) (hy : y ∉ Set.Icc (-lam) lam) :
    truncAlphaStableApprox m alpha lam eps y = 0 := by
  have hge : lam ≤ |y| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hy | hy
    · exact (by linarith : lam ≤ -y).trans (neg_le_abs y)
    · exact hy.le.trans (le_abs_self y)
  exact truncAlphaStableApprox_of_ge (heps.trans hge) hge

/-- Support inclusion in `[-lam, lam]` when `eps ≤ lam`. -/
theorem support_truncAlphaStableApprox_subset_Icc {m alpha lam eps : ℝ} (heps : eps ≤ lam) :
    Function.support (truncAlphaStableApprox m alpha lam eps) ⊆ Set.Icc (-lam) lam := by
  intro y hy
  by_contra hnot
  exact hy (truncAlphaStableApprox_eq_zero_of_notMem_Icc heps hnot)

private lemma support_truncAlphaStableApprox_subset_Icc_max (m alpha lam eps : ℝ) :
    Function.support (truncAlphaStableApprox m alpha lam eps) ⊆
      Set.Icc (-max lam eps) (max lam eps) := by
  intro y hy
  by_contra hnot
  apply hy
  have hge : max lam eps ≤ |y| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · exact (by linarith : max lam eps ≤ -y).trans (neg_le_abs y)
    · exact h.le.trans (le_abs_self y)
  exact truncAlphaStableApprox_of_ge ((le_max_right lam eps).trans hge)
    ((le_max_left lam eps).trans hge)

/-- Unconditional compact support of `truncAlphaStableApprox m alpha lam eps`. -/
theorem hasCompactSupport_truncAlphaStableApprox (m alpha lam eps : ℝ) :
    HasCompactSupport (truncAlphaStableApprox m alpha lam eps) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -max lam eps) (b := max lam eps))
    (support_truncAlphaStableApprox_subset_Icc_max m alpha lam eps)

/-- Integrability of `truncAlphaStableApprox m alpha lam eps` on `ℝ` for every `eps > 0`. -/
theorem integrable_truncAlphaStableApprox (m alpha lam : ℝ) {eps : ℝ} (heps : 0 < eps) :
    Integrable (truncAlphaStableApprox m alpha lam eps) volume := by
  set R := max lam eps
  set C := |1 / m| * max (eps ^ (-(1 + alpha))) (R ^ (-(1 + alpha)))
  rw [← integrableOn_iff_integrable_of_support_subset
    (support_truncAlphaStableApprox_subset_Icc_max m alpha lam eps)]
  refine (integrableOn_const (measure_Icc_lt_top (μ := volume)).ne (C := C)).mono'
    (measurable_truncAlphaStableApprox m alpha lam eps).aestronglyMeasurable ?_
  filter_upwards with y
  exact norm_truncAlphaStableApprox_le m alpha lam heps y

/-- Failure of integrability when `eps ≤ 0` (`m ≠ 0`, `0 ≤ alpha`, `0 < lam`). -/
theorem not_integrable_truncAlphaStableApprox_of_nonpos {m alpha lam eps : ℝ} (hm : m ≠ 0)
    (halpha : 0 ≤ alpha) (hlam : 0 < lam) (heps : eps ≤ 0) :
    ¬ Integrable (truncAlphaStableApprox m alpha lam eps) volume := by
  intro hint
  have heq : Set.EqOn (truncAlphaStableApprox m alpha lam eps)
      (fun y ↦ (1 / m) * (1 / |y| ^ (1 + alpha))) (Set.Ioo 0 lam) := fun y hy ↦
    truncAlphaStableApprox_of_le_lt (heps.trans (abs_nonneg y))
      (by simpa [abs_of_pos hy.1] using hy.2)
  have hIoo : IntegrableOn (fun y : ℝ ↦ (1 / m) * y ^ (-(1 + alpha))) (Set.Ioo 0 lam) volume := by
    refine hint.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    rw [heq hy]
    dsimp only
    rw [abs_of_pos hy.1, one_div (y ^ (1 + alpha)), Real.rpow_neg hy.1.le]
  have hpow : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 + alpha))) (Set.Ioo 0 lam) volume := by
    have hmul : IntegrableOn (fun y : ℝ ↦ m * ((1 / m) * y ^ (-(1 + alpha))))
        (Set.Ioo 0 lam) volume := hIoo.const_mul m
    refine hmul.congr_fun (fun y _ ↦ ?_) measurableSet_Ioo
    simp [hm]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hlam] at hpow
  linarith

/-- Finite jump-intensity measure associated with the compound Poisson approximation `ν_ε`. -/
def truncAlphaStableApproxMeasure (m alpha lam eps : ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (truncAlphaStableApprox m alpha lam eps y)

/-- Defining identity for `truncAlphaStableApproxMeasure`. -/
theorem truncAlphaStableApproxMeasure_def (m alpha lam eps : ℝ) :
    truncAlphaStableApproxMeasure m alpha lam eps =
      volume.withDensity fun y ↦ ENNReal.ofReal (truncAlphaStableApprox m alpha lam eps y) := by rfl

/-- For every `eps > 0`, `truncAlphaStableApproxMeasure m alpha lam eps` is a finite measure. -/
theorem isFiniteMeasure_truncAlphaStableApproxMeasure (m alpha lam : ℝ) {eps : ℝ}
    (heps : 0 < eps) : IsFiniteMeasure (truncAlphaStableApproxMeasure m alpha lam eps) := by
  refine ⟨?_⟩
  rw [truncAlphaStableApproxMeasure_def, withDensity_apply _ .univ, Measure.restrict_univ]
  refine (lintegral_mono fun y ↦ ?_).trans_lt
    (integrable_truncAlphaStableApprox m alpha lam heps).hasFiniteIntegral
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- Every finite jump-intensity measure `truncAlphaStableApproxMeasure` with `eps > 0` is a
finite-variation Lévy measure (no atom at `0`). -/
theorem isFiniteVariationLevyMeasure_truncAlphaStableApproxMeasure (m alpha lam : ℝ) {eps : ℝ}
    (heps : 0 < eps) :
    IsFiniteVariationLevyMeasure (truncAlphaStableApproxMeasure m alpha lam eps) := by
  let := isFiniteMeasure_truncAlphaStableApproxMeasure m alpha lam heps
  have h0 : truncAlphaStableApproxMeasure m alpha lam eps {0} = 0 := by
    rw [truncAlphaStableApproxMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]
  have hbd : ∀ f : ℝ → ℝ,
      ∫⁻ y, ENNReal.ofReal (min (f y) 1) ∂(truncAlphaStableApproxMeasure m alpha lam eps) < ⊤ :=
    fun _ ↦ (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt
      (by simp [measure_lt_top])
  exact ⟨⟨h0, hbd _⟩, hbd _⟩

/-- For every `eps > 0`, the compound Poisson semigroup induced by `truncAlphaStableApproxMeasure`
is a continuous-time convolution semigroup of probability measures. -/
theorem isConvSemigroup_compoundPoissonSemigroup_truncAlphaStableApprox (m alpha lam : ℝ)
    {eps : ℝ} (heps : 0 < eps) :
    IsConvSemigroup (compoundPoissonSemigroup (truncAlphaStableApproxMeasure m alpha lam eps)) := by
  let := isFiniteMeasure_truncAlphaStableApproxMeasure m alpha lam heps
  exact isConvSemigroup_compoundPoissonSemigroup _

/-- At every nonnegative time `t`, the compound Poisson law induced by
`truncAlphaStableApproxMeasure` is a probability measure. -/
theorem isProbabilityMeasure_compoundPoissonSemigroup_truncAlphaStableApprox (m alpha lam : ℝ)
    {eps : ℝ} (heps : 0 < eps) (t : ℝ≥0) :
    IsProbabilityMeasure
      (compoundPoissonSemigroup (truncAlphaStableApproxMeasure m alpha lam eps) t) := by
  let := isFiniteMeasure_truncAlphaStableApproxMeasure m alpha lam heps
  infer_instance

/-- Explicit integral formula for the compound Poisson generator induced by
`truncAlphaStableApproxMeasure`. -/
theorem compoundPoissonGenerator_truncAlphaStableApprox_eq {m : ℝ} (hm : 0 ≤ m)
    (alpha lam eps : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    compoundPoissonGenerator (truncAlphaStableApproxMeasure m alpha lam eps) f x =
      ∫ z, truncAlphaStableApprox m alpha lam eps z * (f (x + z) - f x) := by
  rw [compoundPoissonGenerator_apply, truncAlphaStableApproxMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_truncAlphaStableApprox m alpha lam eps).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (truncAlphaStableApprox_nonneg hm alpha lam eps z), smul_eq_mul]

/-- Agreement of `truncAlphaStableApprox` and `truncAlphaStableKernel` outside `(-eps, eps)`. -/
theorem truncAlphaStableApprox_eq_kernel_of_le (m alpha lam : ℝ) {eps y : ℝ} (heps : 0 < eps)
    (hy : eps ≤ |y|) :
    truncAlphaStableApprox m alpha lam eps y = truncAlphaStableKernel m alpha lam y := by
  have hy0 : 0 < |y| := heps.trans_le hy
  by_cases hlam : |y| < lam
  · rw [truncAlphaStableApprox_of_le_lt hy hlam, truncAlphaStableKernel_of_pos hy0 hlam]
  · rw [truncAlphaStableApprox_of_ge hy (not_lt.mp hlam),
      truncAlphaStableKernel_of_ge (not_lt.mp hlam)]

/-- On the exterior `{y | eps ≤ |y|}`, the approximating measure equals
`truncAlphaStableMeasure`. -/
theorem truncAlphaStableApproxMeasure_restrict_eq (m alpha lam : ℝ) {eps : ℝ} (heps : 0 < eps) :
    (truncAlphaStableApproxMeasure m alpha lam eps).restrict {y : ℝ | eps ≤ |y|} =
      (truncAlphaStableMeasure m alpha lam).restrict {y : ℝ | eps ≤ |y|} := by
  have hS : MeasurableSet {y : ℝ | eps ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [truncAlphaStableApproxMeasure_def, truncAlphaStableMeasure_def,
    restrict_withDensity hS, restrict_withDensity hS]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hS] with y hy
  rw [truncAlphaStableApprox_eq_kernel_of_le m alpha lam heps hy]

/-- Majorization by the exact truncated `α`-stable kernel for `0 < eps ≤ lam` and `y ≠ 0`
(`0 ≤ m`, `-1 ≤ alpha`). -/
theorem truncAlphaStableApprox_le_kernel {m alpha lam eps y : ℝ} (hm : 0 ≤ m)
    (halpha : -1 ≤ alpha) (heps : 0 < eps) (heps_lam : eps ≤ lam) (hy : y ≠ 0) :
    truncAlphaStableApprox m alpha lam eps y ≤ truncAlphaStableKernel m alpha lam y := by
  by_cases hy_eps : |y| < eps
  · have hy0 : 0 < |y| := abs_pos.mpr hy
    rw [truncAlphaStableApprox_of_lt hy_eps,
      truncAlphaStableKernel_of_pos hy0 (hy_eps.trans_le heps_lam)]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hy0 _)
        (Real.rpow_le_rpow hy0.le hy_eps.le (by linarith)))
      (one_div_nonneg.mpr hm)
  · rw [truncAlphaStableApprox_eq_kernel_of_le m alpha lam heps (not_lt.mp hy_eps)]

/-- Monotone (antitone) increase of `truncAlphaStableApprox` as `eps` decreases within `(0, lam]`.
-/
theorem truncAlphaStableApprox_anti {m alpha lam eps₁ eps₂ : ℝ} (hm : 0 ≤ m)
    (halpha : -1 ≤ alpha) (heps1 : 0 < eps₁) (h12 : eps₁ ≤ eps₂) (h2lam : eps₂ ≤ lam) (y : ℝ) :
    truncAlphaStableApprox m alpha lam eps₂ y ≤ truncAlphaStableApprox m alpha lam eps₁ y := by
  by_cases hlt1 : |y| < eps₁
  · rw [truncAlphaStableApprox_of_lt (hlt1.trans_le h12), truncAlphaStableApprox_of_lt hlt1]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos heps1 _)
        (Real.rpow_le_rpow heps1.le h12 (by linarith)))
      (one_div_nonneg.mpr hm)
  · have hle1 : eps₁ ≤ |y| := not_lt.mp hlt1
    have hy0 : 0 < |y| := heps1.trans_le hle1
    by_cases hlt2 : |y| < eps₂
    · rw [truncAlphaStableApprox_of_lt hlt2,
        truncAlphaStableApprox_of_le_lt hle1 (hlt2.trans_le h2lam)]
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hy0 _)
          (Real.rpow_le_rpow hy0.le hlt2.le (by linarith)))
        (one_div_nonneg.mpr hm)
    · have hle2 : eps₂ ≤ |y| := not_lt.mp hlt2
      rw [truncAlphaStableApprox_eq_kernel_of_le m alpha lam (heps1.trans_le h12) hle2,
        truncAlphaStableApprox_eq_kernel_of_le m alpha lam heps1 hle1]

/-- Pointwise convergence of `truncAlphaStableApprox m alpha lam eps y` to
`truncAlphaStableKernel m alpha lam y` as `eps → 0⁺` for every `y ≠ 0`. -/
theorem tendsto_truncAlphaStableApprox (m alpha lam : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun eps ↦ truncAlphaStableApprox m alpha lam eps y) (𝓝[>] 0)
      (𝓝 (truncAlphaStableKernel m alpha lam y)) := by
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) |y| ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (abs_pos.mpr hy)
  filter_upwards [hmem] with eps heps
  exact (truncAlphaStableApprox_eq_kernel_of_le m alpha lam heps.1 heps.2.le).symm

end CompoundPoissonApprox

/-! ### Truncated fractional energy convergence (§9) -/

section TruncatedFractionalEnergy

/-- Truncated fractional Dirichlet energy on `ℝ` with horizon `lam`, approximating the
fractional Dirichlet form `fractionalDirichletForm volume alpha u u` as `lam → ∞`. -/
def truncatedFractionalEnergy (lam alpha : ℝ) (u : ℝ → ℝ) : ℝ :=
  (1 / 2) * fractionalKernelConst 1 alpha *
    ∫ z : ℝ × ℝ,
      (if ‖z.1 - z.2‖ < lam then (u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (1 + alpha) else 0)
      ∂(volume.prod volume)

/-- Defining identity for `truncatedFractionalEnergy`. -/
theorem truncatedFractionalEnergy_def (lam alpha : ℝ) (u : ℝ → ℝ) :
    truncatedFractionalEnergy lam alpha u =
      (1 / 2) * fractionalKernelConst 1 alpha *
        ∫ z : ℝ × ℝ,
          (if ‖z.1 - z.2‖ < lam then (u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (1 + alpha) else 0)
          ∂(volume.prod volume) := by rfl

/-- Nonnegativity of `truncatedFractionalEnergy` for `0 < alpha < 2`. -/
theorem truncatedFractionalEnergy_nonneg (lam : ℝ) {alpha : ℝ} (halpha0 : 0 < alpha)
    (halpha2 : alpha < 2) (u : ℝ → ℝ) : 0 ≤ truncatedFractionalEnergy lam alpha u := by
  rw [truncatedFractionalEnergy_def]
  have hk := fractionalKernelConst_pos 1 halpha0 halpha2
  refine mul_nonneg (by positivity) (integral_nonneg fun z ↦ ?_)
  split_ifs
  · exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact le_rfl

/-- Representation of `truncatedFractionalEnergy` via `truncAlphaStableKernel`. -/
theorem truncatedFractionalEnergy_eq_integral_truncAlphaStableKernel {m : ℝ} (hm : m ≠ 0)
    (lam alpha : ℝ) (u : ℝ → ℝ) :
    truncatedFractionalEnergy lam alpha u =
      (1 / 2) * fractionalKernelConst 1 alpha * m *
        ∫ z : ℝ × ℝ, (u z.1 - u z.2) ^ 2 * truncAlphaStableKernel m alpha lam (z.1 - z.2)
        ∂(volume.prod volume) := by
  have hint :
      (∫ z : ℝ × ℝ,
          if ‖z.1 - z.2‖ < lam then (u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (1 + alpha) else 0
          ∂(volume.prod volume)) =
        ∫ z : ℝ × ℝ, m * ((u z.1 - u z.2) ^ 2 * truncAlphaStableKernel m alpha lam (z.1 - z.2))
          ∂(volume.prod volume) := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z.1 = z.2
    · simp [hz]
    · have hne : z.1 - z.2 ≠ 0 := sub_ne_zero.mpr hz
      have hpos : 0 < |z.1 - z.2| := abs_pos.mpr hne
      simp only [Real.norm_eq_abs]
      by_cases hlt : |z.1 - z.2| < lam
      · rw [ite_eq_left hlt, truncAlphaStableKernel_of_pos hpos hlt]
        field_simp [hm]
      · rw [ite_eq_right hlt, truncAlphaStableKernel_of_ge (not_lt.mp hlt), mul_zero, mul_zero]
  rw [truncatedFractionalEnergy_def, hint, integral_const_mul]
  ring

/-- Monotonicity: for `u ∈ MemFractionalDirichletDomain volume alpha` and `0 < alpha < 2`, the
truncated fractional energy is bounded above by the full fractional Dirichlet form. -/
theorem truncatedFractionalEnergy_le_fractionalDirichletForm (lam : ℝ) {alpha : ℝ}
    (halpha0 : 0 < alpha) (halpha2 : alpha < 2) {u : ℝ → ℝ}
    (hu : MemFractionalDirichletDomain (volume : Measure ℝ) alpha u) :
    truncatedFractionalEnergy lam alpha u ≤ fractionalDirichletForm volume alpha u u := by
  rw [truncatedFractionalEnergy_def, fractionalDirichletForm_self_eq]
  simp only [Module.finrank_self, Nat.cast_one]
  have hk := fractionalKernelConst_pos 1 halpha0 halpha2
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hf_int : Integrable
      (fun z : ℝ × ℝ ↦ (u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (1 + alpha))
      (volume.prod volume) := by
    simpa only [Module.finrank_self, Nat.cast_one] using hu.integrable_energy
  have hS : MeasurableSet {z : ℝ × ℝ | ‖z.1 - z.2‖ < lam} :=
    measurableSet_lt (continuous_fst.sub continuous_snd).norm.measurable measurable_const
  have hF_int : Integrable
      (fun z : ℝ × ℝ ↦
        if ‖z.1 - z.2‖ < lam then (u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (1 + alpha) else 0)
      (volume.prod volume) := by
    rw [show (fun z : ℝ × ℝ ↦
        if ‖z.1 - z.2‖ < lam then (u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (1 + alpha) else 0) =
        {z : ℝ × ℝ | ‖z.1 - z.2‖ < lam}.indicator
          (fun z : ℝ × ℝ ↦ (u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (1 + alpha)) by
      ext z; simp [Set.indicator]]
    exact hf_int.indicator hS
  refine integral_mono hF_int hf_int fun z ↦ ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Truncated fractional energy convergence** as `lam → ∞`: for every `u` in the fractional
Dirichlet domain `MemFractionalDirichletDomain volume alpha`,
`truncatedFractionalEnergy lam alpha u` converges to `fractionalDirichletForm volume alpha u u`
as `lam → ∞`. -/
theorem tendsto_truncatedFractionalEnergy {alpha : ℝ} {u : ℝ → ℝ}
    (hu : MemFractionalDirichletDomain (volume : Measure ℝ) alpha u) :
    Tendsto (fun lam ↦ truncatedFractionalEnergy lam alpha u) atTop
      (𝓝 (fractionalDirichletForm volume alpha u u)) := by
  rw [fractionalDirichletForm_self_eq]
  simp only [Module.finrank_self, Nat.cast_one]
  set f : ℝ × ℝ → ℝ := fun z ↦ (u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (1 + alpha)
  have hf_int : Integrable f (volume.prod volume) := by
    simpa only [f, Module.finrank_self, Nat.cast_one] using hu.integrable_energy
  let F : ℝ → ℝ × ℝ → ℝ := fun lam z ↦ if ‖z.1 - z.2‖ < lam then f z else 0
  have hint_lim : Tendsto (fun lam ↦ ∫ z, F lam z ∂(volume.prod volume)) atTop
      (𝓝 (∫ z, f z ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := f) f
      (.of_forall fun lam ↦ ?_) (.of_forall fun lam ↦ ae_of_all _ fun z ↦ ?_)
      hf_int (ae_of_all _ fun z ↦ ?_)
    · have hS : MeasurableSet {z : ℝ × ℝ | ‖z.1 - z.2‖ < lam} :=
        measurableSet_lt (continuous_fst.sub continuous_snd).norm.measurable measurable_const
      rw [show F lam = {z : ℝ × ℝ | ‖z.1 - z.2‖ < lam}.indicator f by
        ext z; simp [F, Set.indicator]]
      exact hf_int.aestronglyMeasurable.indicator hS
    · have hf_nn : 0 ≤ f z := div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      dsimp only [F]
      split_ifs
      · exact (Real.norm_of_nonneg hf_nn).le
      · simpa using hf_nn
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖z.1 - z.2‖] with lam hlam
      exact (ite_eq_left hlam).symm
  simpa only [truncatedFractionalEnergy_def] using
    hint_lim.const_mul ((1 / 2) * fractionalKernelConst 1 alpha)

/-- Non-vacuity witness on `ℝ`: the radial cutoff `radialCutoff 1` belongs to
`MemFractionalDirichletDomain volume alpha` and its truncated fractional energy converges to the
strictly positive fractional Dirichlet form `fractionalDirichletForm volume alpha (radialCutoff 1)
(radialCutoff 1)`. -/
theorem witness_truncatedFractionalEnergy_radialCutoff {alpha : ℝ} (halpha0 : 0 < alpha)
    (halpha2 : alpha < 2) :
    MemFractionalDirichletDomain (volume : Measure ℝ) alpha (radialCutoff (E := ℝ) (1 : ℝ)) ∧
      0 < fractionalDirichletForm (volume : Measure ℝ) alpha
        (radialCutoff (E := ℝ) (1 : ℝ)) (radialCutoff (E := ℝ) (1 : ℝ)) ∧
      Tendsto (fun lam ↦ truncatedFractionalEnergy lam alpha (radialCutoff (E := ℝ) (1 : ℝ))) atTop
        (𝓝 (fractionalDirichletForm (volume : Measure ℝ) alpha
          (radialCutoff (E := ℝ) (1 : ℝ)) (radialCutoff (E := ℝ) (1 : ℝ)))) :=
  have hu : MemFractionalDirichletDomain (volume : Measure ℝ) alpha
      (radialCutoff (E := ℝ) (1 : ℝ)) :=
    memFractionalDirichletDomain_radialCutoff halpha0 halpha2 one_pos
  ⟨hu, fractionalDirichletForm_radialCutoff_one_pos halpha0 halpha2,
    tendsto_truncatedFractionalEnergy hu⟩

end TruncatedFractionalEnergy

end Papers.arxiv_1411_1817
