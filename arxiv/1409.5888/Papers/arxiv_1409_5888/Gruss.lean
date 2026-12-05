module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Taylor's formula and
   integral inequalities for conformable fractional derivatives", arXiv:1409.5888 (v1),
   https://arxiv.org/abs/1409.5888. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1409_5888.MontgomeryOstrowski

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral

/-!
# Conformable Jensen, Grüss, and Hermite–Hadamard III Inequalities

Formalizes Section 7 of Douglas R. Anderson, *Taylor's formula and integral inequalities for
conformable fractional derivatives* (`arXiv:1409.5888v1`, `main.tex`,
lines 607–718): the conformable Jensen inequality, a bounded-product integrability helper, the
conformable Grüss inequality (for bounded `α`-fractionally integrable functions and for continuous
functions), the Montgomery–Grüss inequality, the Hermite–Hadamard III inequality, and concrete
non-constant witnesses on `[0, 1]`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for arbitrary orders `α > 0`, generalizing the
source restriction `α ∈ (0, 1]`.

## Main declarations

- `Papers.arxiv_1409_5888.fractional_jensen`.
- `Papers.arxiv_1409_5888.aestronglyMeasurable_of_alphaFractionalIntegrable`,
  `Papers.arxiv_1409_5888.alphaFractionalIntegrable_mul_of_bounded`.
- `Papers.arxiv_1409_5888.fractional_gruss_of_integrable`,
  `Papers.arxiv_1409_5888.fractional_gruss`.
- `Papers.arxiv_1409_5888.fractional_montgomery_gruss`,
  `Papers.arxiv_1409_5888.fractional_hermite_hadamard_three`.
- `Papers.arxiv_1409_5888.fractional_jensen_witness`,
  `Papers.arxiv_1409_5888.fractional_gruss_montgomery_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1409.5888v1`, Section 7,
lines 607–718):
- Conformable Jensen inequality (`\label{thm71}`, lines 613–620):
  `Papers.arxiv_1409_5888.fractional_jensen`.
- Conformable Grüss inequality (`\label{gruss}`, `\eqref{72}`, lines 624–665):
  `Papers.arxiv_1409_5888.alphaFractionalIntegrable_mul_of_bounded`,
  `Papers.arxiv_1409_5888.fractional_gruss_of_integrable`,
  `Papers.arxiv_1409_5888.fractional_gruss`.
- Montgomery–Grüss inequality (`\eqref{73}`, lines 669–701):
  `Papers.arxiv_1409_5888.fractional_montgomery_gruss` (proved via
  `Papers.arxiv_1409_5888.fractional_gruss_of_integrable`, covering the jump-discontinuous
  kernel `Papers.arxiv_1409_5888.montgomeryKernel`).
- Hermite–Hadamard inequality III (lines 707–717):
  `Papers.arxiv_1409_5888.fractional_hermite_hadamard_three`.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal Interval NNReal Topology

namespace Papers.arxiv_1409_5888

/-! ### Conformable Jensen Inequality -/

section Jensen

/-- **Conformable Jensen inequality**: for `α > 0`, `a, b ≥ 0`, continuous nonnegative weight
`w` on `[[a, b]]` with `0 < conformableIntegral α w a b`, continuous `g` mapping `[[a, b]]` into
`Ioo x y`, and continuous convex `F` on `Ioo x y`, the weighted conformable average satisfies
`F ((∫_a^b w g d_α) / (∫_a^b w d_α)) ≤ (∫_a^b w (F ∘ g) d_α) / (∫_a^b w d_α)`. -/
theorem fractional_jensen {α a b x y : ℝ} {w g F : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hw_cont : ContinuousOn w [[a, b]])
    (hw_nonneg : ∀ t ∈ [[a, b]], 0 ≤ w t) (hw_pos : 0 < conformableIntegral α w a b)
    (hg_cont : ContinuousOn g [[a, b]]) (hg_mem : ∀ t ∈ [[a, b]], g t ∈ Ioo x y)
    (hF_conv : ConvexOn ℝ (Ioo x y) F) (hF_cont : ContinuousOn F (Ioo x y)) :
    F (conformableIntegral α (fun t ↦ w t * g t) a b / conformableIntegral α w a b) ≤
      conformableIntegral α (fun t ↦ w t * F (g t)) a b / conformableIntegral α w a b := by
  have hab : a < b := by
    by_contra hle
    have hba : b ≤ a := not_lt.mp hle
    have hnonneg : 0 ≤ conformableIntegral α w b a :=
      conformableIntegral_nonneg hba hb fun t ht ↦ hw_nonneg t (uIcc_of_ge hba ▸ ht)
    have hneg : conformableIntegral α w a b ≤ 0 := by
      rw [← neg_neg (conformableIntegral α w a b), ← conformableIntegral_symm]
      linarith
    linarith
  have hw_icc : ContinuousOn w (Icc a b) := uIcc_of_le hab.le ▸ hw_cont
  have hg_icc : ContinuousOn g (Icc a b) := uIcc_of_le hab.le ▸ hg_cont
  have hFg_icc : ContinuousOn (F ∘ g) (Icc a b) :=
    hF_cont.comp hg_icc fun t ht ↦ hg_mem t (uIcc_of_le hab.le ▸ ht)
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨tmin, htmin_mem, htmin⟩ := isCompact_Icc.exists_isMinOn hne hg_icc
  obtain ⟨tmax, htmax_mem, htmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_icc
  set m := g tmin
  set M := g tmax
  have hm_mem : m ∈ Ioo x y := hg_mem tmin (uIcc_of_le hab.le ▸ htmin_mem)
  have hM_mem : M ∈ Ioo x y := hg_mem tmax (uIcc_of_le hab.le ▸ htmax_mem)
  have hsub : Icc m M ⊆ Ioo x y := fun _ hz ↦ ⟨hm_mem.1.trans_le hz.1, hz.2.trans_lt hM_mem.2⟩
  set u₀ := conformableTime α a
  set v₀ := conformableTime α b
  have hu₀v₀ : u₀ < v₀ := strictMonoOn_conformableTime hα ha hb hab
  have hmaps : MapsTo (conformableInvTime α) (Icc u₀ v₀) (Icc a b) := fun u hu ↦ by
    have hu0 : 0 ≤ u := (conformableTime_nonneg hα ha).trans hu.1
    exact ⟨by simpa [u₀, conformableInvTime_conformableTime hα ha] using
        (strictMonoOn_conformableInvTime hα).monotoneOn (conformableTime_nonneg hα ha) hu0 hu.1,
      by simpa [v₀, conformableInvTime_conformableTime hα hb] using
        (strictMonoOn_conformableInvTime hα).monotoneOn hu0 (conformableTime_nonneg hα hb) hu.2⟩
  have hw_comp : ContinuousOn (w ∘ conformableInvTime α) (Icc u₀ v₀) :=
    continuousOn_comp_conformableInvTime hα ha hb hw_icc
  have hwg_comp : ContinuousOn ((fun t ↦ w t * g t) ∘ conformableInvTime α) (Icc u₀ v₀) :=
    continuousOn_comp_conformableInvTime hα ha hb (hw_icc.mul hg_icc)
  have hwFg_comp : ContinuousOn ((fun t ↦ w t * F (g t)) ∘ conformableInvTime α) (Icc u₀ v₀) :=
    continuousOn_comp_conformableInvTime hα ha hb (hw_icc.mul hFg_icc)
  classical
  let w_real : ℝ → ℝ := (Icc u₀ v₀).piecewise (w ∘ conformableInvTime α) 0
  let w_nn : ℝ → ℝ≥0 := fun u ↦ Real.toNNReal (w_real u)
  have hw_nn_meas : Measurable w_nn :=
    continuous_real_toNNReal.measurable.comp
      (hw_comp.measurable_piecewise continuousOn_const measurableSet_Icc)
  let μ₀ : Measure ℝ := volume.restrict (Ioc u₀ v₀)
  let μ : Measure ℝ := μ₀.withDensity (fun u ↦ (w_nn u : ℝ≥0∞))
  have hw_nn_ae : (fun u ↦ (w_nn u : ℝ)) =ᵐ[μ₀] (w ∘ conformableInvTime α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_icc : u ∈ Icc u₀ v₀ := Ioc_subset_Icc_self hu
    have hw_nn_nonneg : 0 ≤ w (conformableInvTime α u) :=
      hw_nonneg _ (uIcc_of_le hab.le ▸ hmaps hu_icc)
    simp only [w_nn, w_real, Set.piecewise_eq_of_mem _ _ _ hu_icc,
      Real.coe_toNNReal _ hw_nn_nonneg, Function.comp_apply]
  have hint_eq : ∀ φ : ℝ → ℝ,
      ∫ u, φ (conformableInvTime α u) ∂μ = conformableIntegral α (fun t ↦ w t * φ t) a b := by
    intro φ
    rw [integral_withDensity_eq_integral_smul hw_nn_meas]
    have hae : (fun u ↦ w_nn u • φ (conformableInvTime α u)) =ᵐ[μ₀]
        (fun u ↦ w (conformableInvTime α u) * φ (conformableInvTime α u)) :=
      hw_nn_ae.mono fun u hu ↦ by simp only [NNReal.smul_def, smul_eq_mul, Function.comp_apply, hu]
    rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hu₀v₀.le,
      conformableIntegral_eq_integral_comp (f := fun t ↦ w t * φ t) hα ha hb]
  have hw_int_μ₀ : Integrable (fun u ↦ (w_nn u : ℝ)) μ₀ :=
    (hw_comp.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr hw_nn_ae.symm
  have hμ_univ : μ univ = ENNReal.ofReal (conformableIntegral α w a b) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_coe_eq_integral w_nn hw_int_μ₀, integral_congr_ae hw_nn_ae,
      ← intervalIntegral.integral_of_le hu₀v₀.le,
      conformableIntegral_eq_integral_comp (f := w) hα ha hb]
    rfl
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  have : NeZero μ :=
    ⟨mt Measure.measure_univ_eq_zero.mpr
      (by rw [hμ_univ]; exact (ENNReal.ofReal_pos.mpr hw_pos).ne')⟩
  have hμ_real : μ.real univ = conformableIntegral α w a b := by
    rw [measureReal_def, hμ_univ, ENNReal.toReal_ofReal hw_pos.le]
  have hg_int_μ : Integrable (g ∘ conformableInvTime α) μ := by
    rw [integrable_withDensity_iff_integrable_smul hw_nn_meas]
    refine (hwg_comp.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
    filter_upwards [hw_nn_ae] with u hu
    simp only [NNReal.smul_def, smul_eq_mul, Function.comp_apply, hu]
  have hFg_int_μ : Integrable (F ∘ (g ∘ conformableInvTime α)) μ := by
    rw [integrable_withDensity_iff_integrable_smul hw_nn_meas]
    refine (hwFg_comp.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr ?_
    filter_upwards [hw_nn_ae] with u hu
    simp only [NNReal.smul_def, smul_eq_mul, Function.comp_apply, hu]
  have hmem_μ : ∀ᵐ u ∂μ, (g ∘ conformableInvTime α) u ∈ Icc m M := by
    refine withDensity_absolutelyContinuous μ₀ _ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have ht_mem : conformableInvTime α u ∈ Icc a b := hmaps (Ioc_subset_Icc_self hu)
    exact ⟨htmin ht_mem, htmax ht_mem⟩
  have hjensen := (hF_conv.subset hsub (convex_Icc m M)).map_average_le (hF_cont.mono hsub)
    isClosed_Icc hmem_μ hg_int_μ hFg_int_μ
  have hFg_eq : ∫ u, F (g (conformableInvTime α u)) ∂μ =
      conformableIntegral α (fun t ↦ w t * F (g t)) a b := hint_eq (fun t ↦ F (g t))
  simpa only [average_eq, hμ_real, smul_eq_mul, inv_mul_eq_div, Function.comp_apply,
    hint_eq g, hFg_eq] using hjensen

end Jensen

/-! ### Bounded Integrable Products and Conformable Grüss Inequality -/

section Gruss

/-- If `f` is `α`-fractionally integrable on `a..b` with `0 ≤ a < b`, then `f` is almost
everywhere strongly measurable with respect to `volume.restrict (Ioc a b)`. -/
theorem aestronglyMeasurable_of_alphaFractionalIntegrable {α a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hf : AlphaFractionalIntegrable α f a b) :
    AEStronglyMeasurable f (volume.restrict (Ioc a b)) := by
  rw [alphaFractionalIntegrable_iff] at hf
  have hmeas : AEStronglyMeasurable (fun t ↦ (f t * t ^ (α - 1)) * t ^ (1 - α))
      (volume.restrict (Ioc a b)) := by
    have h1 := uIoc_of_le hab.le ▸ hf.aestronglyMeasurable_restrict_uIoc
    exact h1.mul (measurable_id.pow_const (1 - α)).aestronglyMeasurable
  refine hmeas.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_pos : 0 < t := ha.trans_lt ht.1
  rw [mul_assoc, ← rpow_add ht_pos, show (α - 1) + (1 - α) = 0 by ring, rpow_zero, mul_one]

/-- Multiplying two `α`-fractionally integrable functions on `a..b` (`0 ≤ a < b`) when one factor
is bounded on `Icc a b` preserves `AlphaFractionalIntegrable`. -/
theorem alphaFractionalIntegrable_mul_of_bounded {α a b C : ℝ} {f g : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hf : AlphaFractionalIntegrable α f a b)
    (hg : AlphaFractionalIntegrable α g a b) (hg_bdd : ∀ t ∈ Icc a b, |g t| ≤ C) :
    AlphaFractionalIntegrable α (fun t ↦ f t * g t) a b := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc a b)) :=
    aestronglyMeasurable_of_alphaFractionalIntegrable ha hab hg
  rw [alphaFractionalIntegrable_iff] at hf ⊢
  have hf_meas : AEStronglyMeasurable (fun t ↦ f t * t ^ (α - 1))
      (volume.restrict (Ioc a b)) := uIoc_of_le hab.le ▸ hf.aestronglyMeasurable_restrict_uIoc
  refine (hf.norm.const_mul C).mono_fun' ?_ ?_
  · rw [uIoc_of_le hab.le]
    exact (hg_meas.mul hf_meas).congr (ae_of_all _ fun t ↦ by dsimp only [Pi.mul_apply]; ring)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht_icc : t ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab.le ▸ ht)
    rw [show (f t * g t) * t ^ (α - 1) = g t * (f t * t ^ (α - 1)) by ring, norm_mul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hg_bdd t ht_icc) (norm_nonneg _)

private lemma alphaFractionalIntegrable_mul_of_Icc_bounds {α a b m M : ℝ} {f g : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hf : AlphaFractionalIntegrable α f a b)
    (hg : AlphaFractionalIntegrable α g a b) (hg_bdd : ∀ t ∈ Icc a b, m ≤ g t ∧ g t ≤ M) :
    AlphaFractionalIntegrable α (fun t ↦ f t * g t) a b :=
  alphaFractionalIntegrable_mul_of_bounded ha hab hf hg (C := max |m| |M|) fun t ht ↦
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le m).trans (hg_bdd t ht).1),
      (hg_bdd t ht).2.trans ((le_abs_self M).trans (le_max_right _ _))⟩

private lemma conformableAverage_sq_sub_le {α a b m M : ℝ} {φ : ℝ → ℝ} (hα : 0 < α)
    (ha : 0 ≤ a) (hab : a < b) (hφ_int : AlphaFractionalIntegrable α φ a b)
    (hφ_bdd : ∀ t ∈ Icc a b, m ≤ φ t ∧ φ t ≤ M) :
    let c := α / (b ^ α - a ^ α)
    let μ := c * conformableIntegral α φ a b
    c * conformableIntegral α (fun t ↦ (φ t - μ) ^ 2) a b ≤ (1 / 4 : ℝ) * (M - m) ^ 2 := by
  intro c μ
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hc_nonneg : 0 ≤ c := div_nonneg hα.le hden.le
  have h1_int : AlphaFractionalIntegrable α (fun _ ↦ (1 : ℝ)) a b :=
    ContinuousOn.alphaFractionalIntegrable hα continuousOn_const
  have hφsq_int : AlphaFractionalIntegrable α (fun t ↦ φ t * φ t) a b :=
    alphaFractionalIntegrable_mul_of_Icc_bounds ha hab hφ_int hφ_int hφ_bdd
  have h1_avg : c * conformableIntegral α (fun _ ↦ (1 : ℝ)) a b = 1 := by
    rw [conformableIntegral_const_one hα]
    dsimp only [c]
    field_simp [hα.ne', hden.ne']
  have hrem_nonneg : 0 ≤ c * conformableIntegral α (fun t ↦ (φ t - m) * (M - φ t)) a b :=
    mul_nonneg hc_nonneg (conformableIntegral_nonneg hab.le ha fun t ht ↦
      mul_nonneg (sub_nonneg.mpr (hφ_bdd t ht).1) (sub_nonneg.mpr (hφ_bdd t ht).2))
  have hid : (fun t ↦ (φ t - μ) ^ 2) + (fun t ↦ (φ t - m) * (M - φ t)) =
      (fun t ↦ (M + m - 2 * μ) * φ t) + (fun _ ↦ μ ^ 2 - m * M) := by
    ext t
    simp only [Pi.add_apply]
    ring
  have hLHS_int : AlphaFractionalIntegrable α (fun t ↦ (φ t - μ) ^ 2) a b := by
    have heq : (fun t ↦ (φ t - μ) ^ 2) =
        (fun t ↦ φ t * φ t) - (fun t ↦ (2 * μ) * φ t) + (fun _ ↦ μ ^ 2 * (1 : ℝ)) := by
      ext t; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [heq]
    exact (hφsq_int.sub (hφ_int.const_mul (2 * μ))).add (h1_int.const_mul (μ ^ 2))
  have hrem_int : AlphaFractionalIntegrable α (fun t ↦ (φ t - m) * (M - φ t)) a b := by
    have heq : (fun t ↦ (φ t - m) * (M - φ t)) =
        (fun t ↦ (M + m) * φ t) - (fun t ↦ φ t * φ t) - (fun _ ↦ (m * M) * (1 : ℝ)) := by
      ext t; simp only [Pi.sub_apply]; ring
    rw [heq]
    exact ((hφ_int.const_mul (M + m)).sub hφsq_int).sub (h1_int.const_mul (m * M))
  have hsum : conformableIntegral α (fun t ↦ (φ t - μ) ^ 2) a b +
      conformableIntegral α (fun t ↦ (φ t - m) * (M - φ t)) a b =
      (M + m - 2 * μ) * conformableIntegral α φ a b +
        (μ ^ 2 - m * M) * conformableIntegral α (fun _ ↦ (1 : ℝ)) a b := by
    have hconst_eq : (fun _ : ℝ ↦ μ ^ 2 - m * M) = fun _ ↦ (μ ^ 2 - m * M) * (1 : ℝ) := by
      ext; ring
    rw [← conformableIntegral_add hLHS_int hrem_int, hid, hconst_eq,
      conformableIntegral_add (hφ_int.const_mul _) (h1_int.const_mul _),
      conformableIntegral_const_mul, conformableIntegral_const_mul]
  have havg_sum : c * conformableIntegral α (fun t ↦ (φ t - μ) ^ 2) a b +
      c * conformableIntegral α (fun t ↦ (φ t - m) * (M - φ t)) a b = (μ - m) * (M - μ) := by
    calc c * conformableIntegral α (fun t ↦ (φ t - μ) ^ 2) a b +
          c * conformableIntegral α (fun t ↦ (φ t - m) * (M - φ t)) a b
        = c * (conformableIntegral α (fun t ↦ (φ t - μ) ^ 2) a b +
            conformableIntegral α (fun t ↦ (φ t - m) * (M - φ t)) a b) := by ring
      _ = (M + m - 2 * μ) * (c * conformableIntegral α φ a b) +
            (μ ^ 2 - m * M) * (c * conformableIntegral α (fun _ ↦ (1 : ℝ)) a b) := by
          rw [hsum]; ring
      _ = (μ - m) * (M - μ) := by rw [h1_avg]; dsimp only [μ]; ring
  have hquad : (μ - m) * (M - μ) ≤ (1 / 4 : ℝ) * (M - m) ^ 2 := by
    nlinarith [sq_nonneg ((μ - m) - (M - μ))]
  linarith

/-- **Conformable Grüss inequality** for bounded `α`-fractionally integrable functions on `Icc a b`
(`α > 0`, `0 ≤ a < b`). -/
theorem fractional_gruss_of_integrable {α a b m₁ M₁ m₂ M₂ : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (ha : 0 ≤ a) (hab : a < b) (hf_int : AlphaFractionalIntegrable α f a b)
    (hg_int : AlphaFractionalIntegrable α g a b)
    (hf_bdd : ∀ t ∈ Icc a b, m₁ ≤ f t ∧ f t ≤ M₁)
    (hg_bdd : ∀ t ∈ Icc a b, m₂ ≤ g t ∧ g t ≤ M₂) :
    |(α / (b ^ α - a ^ α)) * conformableIntegral α (fun t ↦ f t * g t) a b -
      (α / (b ^ α - a ^ α)) ^ 2 * conformableIntegral α f a b * conformableIntegral α g a b| ≤
      (1 / 4 : ℝ) * (M₁ - m₁) * (M₂ - m₂) := by
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hc_nonneg : 0 ≤ α / (b ^ α - a ^ α) := div_nonneg hα.le hden.le
  set c := α / (b ^ α - a ^ α)
  set μ₁ := c * conformableIntegral α f a b
  set μ₂ := c * conformableIntegral α g a b
  set δ₁ : ℝ → ℝ := fun t ↦ f t - μ₁
  set δ₂ : ℝ → ℝ := fun t ↦ g t - μ₂
  have h1_int : AlphaFractionalIntegrable α (fun _ ↦ (1 : ℝ)) a b :=
    ContinuousOn.alphaFractionalIntegrable hα continuousOn_const
  have h1_avg : c * conformableIntegral α (fun _ ↦ (1 : ℝ)) a b = 1 := by
    rw [conformableIntegral_const_one hα]
    dsimp only [c]
    field_simp [hα.ne', hden.ne']
  have hδ₁_int : AlphaFractionalIntegrable α δ₁ a b :=
    hf_int.sub (ContinuousOn.alphaFractionalIntegrable hα continuousOn_const)
  have hδ₂_int : AlphaFractionalIntegrable α δ₂ a b :=
    hg_int.sub (ContinuousOn.alphaFractionalIntegrable hα continuousOn_const)
  have hδ₁_bdd : ∀ t ∈ Icc a b, m₁ - μ₁ ≤ δ₁ t ∧ δ₁ t ≤ M₁ - μ₁ := fun t ht ↦
    ⟨sub_le_sub_right (hf_bdd t ht).1 μ₁, sub_le_sub_right (hf_bdd t ht).2 μ₁⟩
  have hδ₂_bdd : ∀ t ∈ Icc a b, m₂ - μ₂ ≤ δ₂ t ∧ δ₂ t ≤ M₂ - μ₂ := fun t ht ↦
    ⟨sub_le_sub_right (hg_bdd t ht).1 μ₂, sub_le_sub_right (hg_bdd t ht).2 μ₂⟩
  have hfg_int : AlphaFractionalIntegrable α (fun t ↦ f t * g t) a b :=
    alphaFractionalIntegrable_mul_of_Icc_bounds ha hab hf_int hg_int hg_bdd
  have hδ₁₂_int : AlphaFractionalIntegrable α (fun t ↦ δ₁ t * δ₂ t) a b :=
    alphaFractionalIntegrable_mul_of_Icc_bounds ha hab hδ₁_int hδ₂_int hδ₂_bdd
  have hδ₁sq_int : AlphaFractionalIntegrable α (fun t ↦ δ₁ t ^ 2) a b := by
    simpa only [sq] using
      alphaFractionalIntegrable_mul_of_Icc_bounds ha hab hδ₁_int hδ₁_int hδ₁_bdd
  have hδ₂sq_int : AlphaFractionalIntegrable α (fun t ↦ δ₂ t ^ 2) a b := by
    simpa only [sq] using
      alphaFractionalIntegrable_mul_of_Icc_bounds ha hab hδ₂_int hδ₂_int hδ₂_bdd
  have hcov_eq : c * conformableIntegral α (fun t ↦ δ₁ t * δ₂ t) a b =
      c * conformableIntegral α (fun t ↦ f t * g t) a b -
        c ^ 2 * conformableIntegral α f a b * conformableIntegral α g a b := by
    have heq : (fun t ↦ δ₁ t * δ₂ t) =
        ((fun t ↦ f t * g t) - (fun t ↦ μ₂ * f t)) -
          ((fun t ↦ μ₁ * g t) - (fun _ ↦ (μ₁ * μ₂) * (1 : ℝ))) := by
      ext t; simp only [δ₁, δ₂, Pi.sub_apply]; ring
    rw [heq, conformableIntegral_sub (hfg_int.sub (hf_int.const_mul μ₂))
        ((hg_int.const_mul μ₁).sub (h1_int.const_mul _)),
      conformableIntegral_sub hfg_int (hf_int.const_mul μ₂),
      conformableIntegral_sub (hg_int.const_mul μ₁) (h1_int.const_mul _),
      conformableIntegral_const_mul, conformableIntegral_const_mul, conformableIntegral_const_mul]
    calc c * (conformableIntegral α (fun t ↦ f t * g t) a b - μ₂ * conformableIntegral α f a b -
            (μ₁ * conformableIntegral α g a b - μ₁ * μ₂ * conformableIntegral α (fun _ ↦ 1) a b))
        = c * conformableIntegral α (fun t ↦ f t * g t) a b -
            μ₂ * (c * conformableIntegral α f a b) - μ₁ * (c * conformableIntegral α g a b) +
            μ₁ * μ₂ * (c * conformableIntegral α (fun _ ↦ 1) a b) := by ring
      _ = c * conformableIntegral α (fun t ↦ f t * g t) a b -
            c ^ 2 * conformableIntegral α f a b * conformableIntegral α g a b := by
          rw [h1_avg]; dsimp only [μ₁, μ₂]; ring
  set A := c * conformableIntegral α (fun t ↦ δ₁ t ^ 2) a b
  set B := 2 * (c * conformableIntegral α (fun t ↦ δ₁ t * δ₂ t) a b)
  set C := c * conformableIntegral α (fun t ↦ δ₂ t ^ 2) a b
  have hpoly : ∀ x : ℝ, 0 ≤ A * (x * x) + B * x + C := by
    intro x
    have hnonneg : 0 ≤ c * conformableIntegral α (fun t ↦ (x * δ₁ t + δ₂ t) ^ 2) a b :=
      mul_nonneg hc_nonneg (conformableIntegral_nonneg hab.le ha fun t _ ↦ sq_nonneg _)
    have hexp : (fun t ↦ (x * δ₁ t + δ₂ t) ^ 2) =
        (fun t ↦ (x * x) * δ₁ t ^ 2) + (fun t ↦ (2 * x) * (δ₁ t * δ₂ t)) +
          (fun t ↦ δ₂ t ^ 2) := by
      ext t; simp only [Pi.add_apply]; ring
    rw [hexp, conformableIntegral_add ((hδ₁sq_int.const_mul _).add (hδ₁₂_int.const_mul _))
        hδ₂sq_int,
      conformableIntegral_add (hδ₁sq_int.const_mul _) (hδ₁₂_int.const_mul _),
      conformableIntegral_const_mul, conformableIntegral_const_mul] at hnonneg
    linarith [hnonneg]
  have hdisc := discrim_le_zero hpoly
  rw [discrim] at hdisc
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg hc_nonneg (conformableIntegral_nonneg hab.le ha fun t _ ↦ sq_nonneg _)
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg hc_nonneg (conformableIntegral_nonneg hab.le ha fun t _ ↦ sq_nonneg _)
  have hA_le : A ≤ (1 / 4 : ℝ) * (M₁ - m₁) ^ 2 :=
    conformableAverage_sq_sub_le hα ha hab hf_int hf_bdd
  have hC_le : C ≤ (1 / 4 : ℝ) * (M₂ - m₂) ^ 2 :=
    conformableAverage_sq_sub_le hα ha hab hg_int hg_bdd
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hm₁M₁ : 0 ≤ M₁ - m₁ := sub_nonneg.mpr ((hf_bdd a ha_mem).1.trans (hf_bdd a ha_mem).2)
  have hm₂M₂ : 0 ≤ M₂ - m₂ := sub_nonneg.mpr ((hg_bdd a ha_mem).1.trans (hg_bdd a ha_mem).2)
  have hrhs_nonneg : 0 ≤ (1 / 4 : ℝ) * (M₁ - m₁) * (M₂ - m₂) := by positivity
  have hsq : (c * conformableIntegral α (fun t ↦ δ₁ t * δ₂ t) a b) ^ 2 ≤
      ((1 / 4 : ℝ) * (M₁ - m₁) * (M₂ - m₂)) ^ 2 := by
    have hAC : (c * conformableIntegral α (fun t ↦ δ₁ t * δ₂ t) a b) ^ 2 ≤ A * C := by
      dsimp only [B] at hdisc
      linarith [hdisc]
    calc (c * conformableIntegral α (fun t ↦ δ₁ t * δ₂ t) a b) ^ 2
        ≤ A * C := hAC
      _ ≤ ((1 / 4 : ℝ) * (M₁ - m₁) ^ 2) * ((1 / 4 : ℝ) * (M₂ - m₂) ^ 2) :=
          mul_le_mul hA_le hC_le hC_nonneg (by positivity)
      _ = ((1 / 4 : ℝ) * (M₁ - m₁) * (M₂ - m₂)) ^ 2 := by ring
  rw [← hcov_eq]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hrhs_nonneg)

/-- **Conformable Grüss inequality** for continuous functions `f, g` on `Icc a b` (`α > 0`,
`0 ≤ a < b`). -/
theorem fractional_gruss {α a b m₁ M₁ m₂ M₂ : ℝ} {f g : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_bdd : ∀ t ∈ Icc a b, m₁ ≤ f t ∧ f t ≤ M₁)
    (hg_bdd : ∀ t ∈ Icc a b, m₂ ≤ g t ∧ g t ≤ M₂) :
    |(α / (b ^ α - a ^ α)) * conformableIntegral α (fun t ↦ f t * g t) a b -
      (α / (b ^ α - a ^ α)) ^ 2 * conformableIntegral α f a b * conformableIntegral α g a b| ≤
      (1 / 4 : ℝ) * (M₁ - m₁) * (M₂ - m₂) :=
  fractional_gruss_of_integrable hα ha hab
    (ContinuousOn.alphaFractionalIntegrable hα (uIcc_of_le hab.le ▸ hf_cont))
    (ContinuousOn.alphaFractionalIntegrable hα (uIcc_of_le hab.le ▸ hg_cont))
    hf_bdd hg_bdd

end Gruss

/-! ### Montgomery–Grüss and Hermite–Hadamard III Inequalities -/

section MontgomeryGruss

private lemma conformableIntegral_conformableDerivWithin_Icc {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hdf_int : AlphaFractionalIntegrable α (conformableDerivWithin α f (Icc a b)) a b) :
    conformableIntegral α (conformableDerivWithin α f (Icc a b)) a b = f b - f a := by
  have hf_cont : ContinuousOn f (Icc a b) := by
    intro s hs
    rcases (ha.trans hs.1).eq_or_lt with hs0 | hs_pos
    · have ha0 : a = 0 := le_antisymm (hs.1.trans hs0.symm.le) ha
      simpa [← hs0] using hf0 ha0
    · exact (hf s hs).continuousWithinAt hs_pos
  have hderiv : ∀ s ∈ Ioo a b,
      HasConformableDerivAt α f (conformableDerivWithin α f (Icc a b) s) s := by
    intro s hs
    have hs_pos : 0 < s := ha.trans_lt hs.1
    have hs_mem : s ∈ Icc a b := Ioo_subset_Icc_self hs
    obtain ⟨d, hd⟩ := hf s hs_mem
    rw [hd.conformableDerivWithin_of_pos hs_pos (uniqueDiffOn_Icc hab s hs_mem)]
    exact (hasConformableDerivAt_iff_hasDerivAt hs_pos).mpr
      ((hd.hasDerivWithinAt hs_pos).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  refine conformableIntegral_eq_sub_of_hasConformableDerivAt hα ha (ha.trans hab.le)
    (uIcc_of_le hab.le ▸ hf_cont) ?_ hdf_int
  rw [min_eq_left hab.le, max_eq_right hab.le]
  exact hderiv

/-- **Conformable Montgomery–Grüss inequality**: for `α > 0`, `0 ≤ a < b`, `t ∈ Icc a b`, and a
function `f` that is `α`-conformably differentiable on `Icc a b` (right-continuous at `0` if
`a = 0`) with continuous conformable derivative bounded between `m` and `M`, the Montgomery–Grüss
remainder error is at most `(1 / 4) * ((b ^ α - a ^ α) / α) * (M - m)`. -/
theorem fractional_montgomery_gruss {α a b t m M : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a < b) (ht : t ∈ Icc a b) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hdf_cont : ContinuousOn (conformableDerivWithin α f (Icc a b)) (Icc a b))
    (hdf_bdd : ∀ s ∈ Icc a b,
      m ≤ conformableDerivWithin α f (Icc a b) s ∧
        conformableDerivWithin α f (Icc a b) s ≤ M) :
    |f t - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b -
      ((2 * t ^ α - a ^ α - b ^ α) / (2 * (b ^ α - a ^ α))) * (f b - f a)| ≤
      (1 / 4 : ℝ) * ((b ^ α - a ^ α) / α) * (M - m) := by
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hdf_int : AlphaFractionalIntegrable α (conformableDerivWithin α f (Icc a b)) a b :=
    ContinuousOn.alphaFractionalIntegrable hα (uIcc_of_le hab.le ▸ hdf_cont)
  have hker_int : AlphaFractionalIntegrable α (montgomeryKernel α a b t) a b :=
    alphaFractionalIntegrable_montgomeryKernel hα
  have hker_bdd : ∀ s ∈ Icc a b,
      (t ^ α - b ^ α) / α ≤ montgomeryKernel α a b t s ∧
        montgomeryKernel α a b t s ≤ (t ^ α - a ^ α) / α :=
    fun s hs ↦ montgomeryKernel_mem_Icc hα ha ht hs
  have hgruss := fractional_gruss_of_integrable hα ha hab hker_int hdf_int hker_bdd hdf_bdd
  have hmont := montgomery_identity hα ha hab ht hf hf0 hdf_int
  have hker_eval := conformableIntegral_montgomeryKernel hα ha ht.1 ht.2
  have hdf_eval := conformableIntegral_conformableDerivWithin_Icc hα ha hab hf hf0 hdf_int
  rw [hker_eval, hdf_eval] at hgruss
  have hlhs : (α / (b ^ α - a ^ α)) * conformableIntegral α
        (fun s ↦ montgomeryKernel α a b t s * conformableDerivWithin α f (Icc a b) s) a b -
      (α / (b ^ α - a ^ α)) ^ 2 *
        ((b ^ α - a ^ α) * (2 * t ^ α - a ^ α - b ^ α) / (2 * α ^ 2)) * (f b - f a) =
      f t - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b -
        ((2 * t ^ α - a ^ α - b ^ α) / (2 * (b ^ α - a ^ α))) * (f b - f a) := by
    have hmul : (α / (b ^ α - a ^ α)) * conformableIntegral α
          (fun s ↦ montgomeryKernel α a b t s * conformableDerivWithin α f (Icc a b) s) a b =
        f t - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b := by linarith [hmont]
    rw [hmul]
    field_simp [hα.ne', hden.ne']
  have hrhs : (1 / 4 : ℝ) * ((t ^ α - a ^ α) / α - (t ^ α - b ^ α) / α) * (M - m) =
      (1 / 4 : ℝ) * ((b ^ α - a ^ α) / α) * (M - m) := by
    field_simp [hα.ne']
    ring
  rwa [hlhs, hrhs] at hgruss

/-- **Conformable Hermite–Hadamard inequality III**: for `α > 0`, `0 ≤ a < b`, and `f`
conformably differentiable on `Icc a b` (right-continuous at `0` if `a = 0`) with continuous
conformable derivative bounded between `m` and `M`,
`|(f b + f a) / 2 - (α / (b ^ α - a ^ α)) * ∫_a^b f d_α|` is bounded by
`(1 / 4) * ((b ^ α - a ^ α) / α) * (M - m)`. -/
theorem fractional_hermite_hadamard_three {α a b m M : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a < b) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hdf_cont : ContinuousOn (conformableDerivWithin α f (Icc a b)) (Icc a b))
    (hdf_bdd : ∀ s ∈ Icc a b,
      m ≤ conformableDerivWithin α f (Icc a b) s ∧
        conformableDerivWithin α f (Icc a b) s ≤ M) :
    |(f b + f a) / 2 - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b| ≤
      (1 / 4 : ℝ) * ((b ^ α - a ^ α) / α) * (M - m) := by
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hmg := fractional_montgomery_gruss hα ha hab ⟨hab.le, le_rfl⟩ hf hf0 hdf_cont hdf_bdd
  have hlhs : f b - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b -
        ((2 * b ^ α - a ^ α - b ^ α) / (2 * (b ^ α - a ^ α))) * (f b - f a) =
      (f b + f a) / 2 - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b := by
    field_simp [hden.ne']
    ring
  rwa [hlhs] at hmg

end MontgomeryGruss

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Non-constant intended-domain witness for `fractional_jensen` on `[0, 1]` at `α = 1 / 2`
with weight `w t = 1 + t`, inner function `g t = 1 + t`, and strictly convex `F x = x ^ 2`. -/
theorem fractional_jensen_witness :
    (conformableIntegral (1 / 2) (fun t ↦ (1 + t) * (1 + t)) 0 1 /
        conformableIntegral (1 / 2) (fun t ↦ 1 + t) 0 1) ^ 2 ≤
      conformableIntegral (1 / 2) (fun t ↦ (1 + t) * (1 + t) ^ 2) 0 1 /
        conformableIntegral (1 / 2) (fun t ↦ 1 + t) 0 1 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hw_pos : 0 < conformableIntegral (1 / 2) (fun t ↦ 1 + t) 0 1 := by
    have h1_le : conformableIntegral (1 / 2) (fun _ ↦ (1 : ℝ)) 0 1 ≤
        conformableIntegral (1 / 2) (fun t ↦ 1 + t) 0 1 :=
      conformableIntegral_mono zero_le_one le_rfl
        (ContinuousOn.alphaFractionalIntegrable hα continuousOn_const)
        (ContinuousOn.alphaFractionalIntegrable hα (by fun_prop))
        fun t ht ↦ by linarith [ht.1]
    rw [conformableIntegral_const_one hα, Real.one_rpow,
      Real.zero_rpow hα.ne'] at h1_le
    linarith
  have hF_conv : ConvexOn ℝ (Ioo (0 : ℝ) 3) (fun z : ℝ ↦ z ^ 2) :=
    ⟨convex_Ioo 0 3, fun x _ y _ a b ha hb hab ↦ by
      have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (x - y) ^ 2 := by ring
      have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      simpa only [smul_eq_mul] using sub_nonneg.mp (hdiff ▸ hnonneg)⟩
  exact fractional_jensen hα le_rfl zero_le_one (by fun_prop)
    (fun t ht ↦ by rw [uIcc_of_le zero_le_one] at ht; linarith [ht.1])
    hw_pos (by fun_prop)
    (fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hF_conv (by fun_prop)

/-- Non-constant nonlinear witness `f t = (conformableTime (1 / 2) t) ^ 2` on `[0, 1]` satisfying
both `fractional_montgomery_gruss` and `fractional_hermite_hadamard_three` with `m = 0` and
`M = 4`. -/
theorem fractional_gruss_montgomery_witness {t : ℝ} (ht : t ∈ Icc 0 1) :
    |(conformableTime (1 / 2) t) ^ 2 -
        ((1 / 2 : ℝ) / ((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ))) *
          conformableIntegral (1 / 2) (fun s ↦ (conformableTime (1 / 2) s) ^ 2) 0 1 -
        ((2 * t ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ) - (1 : ℝ) ^ (1 / 2 : ℝ)) /
          (2 * ((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)))) *
          ((conformableTime (1 / 2) 1) ^ 2 - (conformableTime (1 / 2) 0) ^ 2)| ≤
      (1 / 4 : ℝ) * (((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * (4 - 0) ∧
    |((conformableTime (1 / 2) 1) ^ 2 + (conformableTime (1 / 2) 0) ^ 2) / 2 -
        ((1 / 2 : ℝ) / ((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ))) *
          conformableIntegral (1 / 2) (fun s ↦ (conformableTime (1 / 2) s) ^ 2) 0 1| ≤
      (1 / 4 : ℝ) * (((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * (4 - 0) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let f : ℝ → ℝ := fun s ↦ (conformableTime (1 / 2) s) ^ 2
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  let g' : ℝ → ℝ := fun u ↦ 2 * u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
    simpa only [g, g', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 u
  have hmaps : MapsTo (conformableTime (1 / 2)) (Icc 0 1)
      (Icc 0 (conformableTime (1 / 2) 1)) := fun x hx ↦
    ⟨conformableTime_nonneg hα hx.1,
      (strictMonoOn_conformableTime hα).monotoneOn hx.1 zero_le_one hx.2⟩
  have hhas : ∀ s ∈ Icc (0 : ℝ) 1,
      HasConformableDerivWithinAt (1 / 2) f (2 * conformableTime (1 / 2) s) (Icc 0 1) s := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · have htend : Tendsto g' (𝓝[Icc 0 (conformableTime (1 / 2) 1) ∩ Ioi 0] 0)
          (𝓝 (g' 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      change HasConformableDerivWithinAt (1 / 2) (g ∘ conformableTime (1 / 2))
        (2 * conformableTime (1 / 2) 0) (Icc 0 1) 0
      rw [conformableTime_zero hα.ne', mul_zero]
      exact hasConformableDerivWithinAt_comp_conformableTime_zero hα hmaps
        (fun u _ ↦ (hg_deriv u).hasDerivWithinAt) (by simpa only [g', mul_zero] using htend)
    · change HasConformableDerivWithinAt (1 / 2) (g ∘ conformableTime (1 / 2))
        (g' (conformableTime (1 / 2) s)) (Icc 0 1) s
      exact hasConformableDerivWithinAt_comp_conformableTime hα.ne' hs_pos
        (hg_deriv _).hasDerivWithinAt hmaps
  have hf_diff : ConformableDifferentiableOn (1 / 2) f (Icc 0 1) := fun s hs ↦ ⟨_, hhas s hs⟩
  have hf0 : (0 : ℝ) = 0 → ContinuousWithinAt f (Icc 0 1) 0 := fun _ ↦
    ((continuous_conformableTime hα.le).pow 2).continuousWithinAt
  have hderiv_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      conformableDerivWithin (1 / 2) f (Icc 0 1) s = 2 * conformableTime (1 / 2) s :=
    fun s hs ↦ (hhas s hs).conformableDerivWithin (fun _ hx ↦ hx.1)
      (uniqueDiffOn_Icc zero_lt_one) hs
  have hdf_cont : ContinuousOn (conformableDerivWithin (1 / 2) f (Icc 0 1)) (Icc 0 1) :=
    ((continuous_const.mul (continuous_conformableTime hα.le)).continuousOn).congr
      fun s hs ↦ hderiv_eq s hs
  have hdf_bdd : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ conformableDerivWithin (1 / 2) f (Icc 0 1) s ∧
        conformableDerivWithin (1 / 2) f (Icc 0 1) s ≤ 4 := by
    intro s hs
    rw [hderiv_eq s hs]
    have h0 : 0 ≤ conformableTime (1 / 2) s := conformableTime_nonneg hα hs.1
    have hle : conformableTime (1 / 2) s ≤ conformableTime (1 / 2) 1 :=
      (strictMonoOn_conformableTime hα).monotoneOn hs.1 zero_le_one hs.2
    have hval : conformableTime (1 / 2) 1 = 2 := by
      rw [conformableTime_def, Real.one_rpow]; norm_num
    exact ⟨by linarith, by linarith⟩
  exact ⟨fractional_montgomery_gruss hα le_rfl zero_lt_one ht hf_diff hf0 hdf_cont hdf_bdd,
    fractional_hermite_hadamard_three hα le_rfl zero_lt_one hf_diff hf0 hdf_cont hdf_bdd⟩

end Witnesses

end Papers.arxiv_1409_5888
