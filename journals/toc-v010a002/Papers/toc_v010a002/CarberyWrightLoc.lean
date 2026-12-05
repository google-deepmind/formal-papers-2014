module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Diakonikolas, Rocco A. Servedio,
   Li-Yang Tan, and Andrew Wan, "A Regularity Lemma and Low-Weight Approximators for Low-Degree
   Polynomial Threshold Functions", toc-v010a002, DOI: https://doi.org/10.4086/toc.2014.v010a002.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
   See README.md.
-/

public import CslibFrontier.Foundations.Probability.Multilinear.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.toc_v010a002.Defs
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
public import Papers.toc_v010a002.CarberyWright1D
import TauCeti.Analysis.Convex.LogConcave
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# KLS Localization and 1D Gaussian Marginals for Carbery–Wright

Proves the geometric localization and Prékopa–Leindler marginal ingredients for the multivariate
Gaussian Carbery–Wright inequality (`Papers.toc_v010a002.CarberyWright`), strictly under
standard Lean axioms:

* `Papers.toc_v010a002.carberyWright_along_dir`: directional 1D Carbery–Wright bound on a
  compact convex body under the standard Gaussian measure via Prékopa–Leindler.
* `Papers.toc_v010a002.localization_to_line`: Lovász–Simonovits / KLS bisection localization
  reducing integral inequalities on a compact convex body to an `η`-tube around a line.
* `Papers.toc_v010a002.exists_line_poly`: univariate polynomial restriction of a degree-`d`
  multilinear polynomial along an affine line.
-/

public section

namespace Papers.toc_v010a002

open Cslib Cslib.BitString Finset MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators ENNReal RealInnerProductSpace

section GaussianMarginals

/-! ### Part 1: Log-concavity of 1D marginals of Gaussian measures on convex bodies -/

/-- The standard 1D Gaussian PDF is log-concave in `ℝ≥0∞`. -/
private theorem logConcave_gaussianPDF_zero_one : TauCeti.LogConcave (gaussianPDF 0 1) := by
  have heq : gaussianPDF 0 1 =
      (fun _ : ℝ ↦ ENNReal.ofReal (√(2 * Real.pi))⁻¹) *
      (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) := by
    funext x
    simp only [gaussianPDF, gaussianPDFReal, Pi.mul_apply, sub_zero, NNReal.coe_one, mul_one,
      Real.norm_eq_abs, sq_abs]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  rw [heq]
  exact (TauCeti.logConcave_const _).mul
    (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by norm_num))

/-- The standard 1D Gaussian measure has the Prékopa–Leindler property at every weight `θ ∈ [0, 1]`.
-/
private theorem hasPrekopaLeindler_gaussianReal {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (gaussianReal 0 1).HasPrekopaLeindler θ := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact (TauCeti.Real.hasPrekopaLeindler_volume hθ0 hθ1).withDensity hθ0 hθ1
    (measurable_gaussianPDF 0 1) logConcave_gaussianPDF_zero_one

/-- Applying 1D log-concave Carbery–Wright along a unit direction `u` on a compact convex body
`K ⊆ closedBall 0 R` under `stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))`. -/
theorem carberyWright_along_dir {m d : ℕ} (hd : 1 ≤ d) {R : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_sub : K ⊆ Metric.closedBall 0 R)
    (hK_pos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real K)
    {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1)
    {q : ℝ[X]} (hq : q.natDegree ≤ d) {α : ℝ} (hα : 0 < α) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
    ((γ.real (K ∩ {x | |q.eval ⟪u, x⟫| ≤ α})) / (γ.real K)) *
        ((∫ x in K, |q.eval ⟪u, x⟫| ∂γ) / (γ.real K)) ^ (1 / (d : ℝ)) ≤
      500000 * (d : ℝ) * α ^ (1 / (d : ℝ)) := by
  intro γ
  -- Extend `{u}` to an orthonormal basis `b` with `b 0 = u`.
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = Fintype.card (Fin (m + 1)) := by
    simp
  let v0 : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun _ ↦ u
  have hv0 : Orthonormal ℝ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict v0) := by
    refine ⟨fun i ↦ hu, fun i j hij ↦ ?_⟩
    exfalso
    exact hij (Subtype.ext (by
      have hi : i.1 = 0 := i.2
      have hj : j.1 = 0 := j.2
      rw [hi, hj]))
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv0
  have hb0 : b 0 = u := hb 0 rfl
  -- Define the measure-preserving map `Φ : ℝ × (Fin m → ℝ) → E`.
  let Φ : ℝ × (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p ↦ p.1 • b 0 + ∑ j : Fin m, p.2 j • b j.succ
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  have hΦ_inner : ∀ p : ℝ × (Fin m → ℝ), ⟪u, Φ p⟫ = p.1 := by
    intro ⟨t, y⟩
    dsimp [Φ]
    rw [← hb0, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 0,
      one_pow, mul_one, inner_sum]
    have hsum0 : ∑ j : Fin m, ⟪b 0, y j • b j.succ⟫ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_right, b.orthonormal.2 (Fin.succ_ne_zero j).symm, mul_zero]
    rw [hsum0, add_zero]
  have hΦ_norm : ∀ p : ℝ × (Fin m → ℝ), |p.1| ≤ ‖Φ p‖ := by
    intro p
    calc |p.1| = |⟪u, Φ p⟫| := by rw [hΦ_inner p]
      _ ≤ ‖u‖ * ‖Φ p‖ := abs_real_inner_le_norm u (Φ p)
      _ = ‖Φ p‖ := by rw [hu, one_mul]
  have hΦ_linear : ∀ (p₁ p₂ : ℝ × (Fin m → ℝ)) (a c : ℝ),
      Φ (a • p₁ + c • p₂) = a • Φ p₁ + c • Φ p₂ := by
    intro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ a c
    dsimp [Φ]
    simp only [smul_add, add_smul, mul_smul, Finset.smul_sum, Finset.sum_add_distrib]
    abel
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have hΦ_mp : MeasurePreserving Φ ((gaussianReal 0 1).prod ν) γ := by
    refine ⟨hΦ_meas, ?_⟩
    let e0 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
    have hmp0 : MeasurePreserving e0 (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1)
        ((gaussianReal 0 1).prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0
    rw [← hmp0.map_eq, Measure.map_map hΦ_meas e0.measurable]
    have hcomp : Φ ∘ e0 = fun x : Fin (m + 1) → ℝ ↦ ∑ i : Fin (m + 1), x i • b i := by
      funext x
      simp only [Function.comp_apply, Φ, e0, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.sum_univ_succ]
      rfl
    rw [hcomp]
    exact (stdGaussian_eq_map_pi_orthonormalBasis b).symm
  -- Pull `K` back to `S := Φ ⁻¹' K` and construct the 1D density `h`.
  let S : Set (ℝ × (Fin m → ℝ)) := Φ ⁻¹' K
  have hS_closed : IsClosed S := hK_closed.preimage hΦ_cont
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hS_conv : Convex ℝ S := by
    intro p₁ hp₁ p₂ hp₂ a c ha hc hac
    change Φ (a • p₁ + c • p₂) ∈ K
    rw [hΦ_linear]
    exact hK_conv hp₁ hp₂ ha hc hac
  let Z : ℝ := γ.real K
  let h : ℝ → ℝ := fun t ↦ Z⁻¹ * gaussianPDFReal 0 1 t * (ν (Prod.mk t ⁻¹' S)).toReal
  -- Pushforward integral identity for any measurable bounded `f : ℝ → ℝ`.
  have hpush : ∀ {f : ℝ → ℝ}, Measurable f → (∃ M : ℝ, ∀ t, |f t| ≤ M) →
      ∫ t, f t * h t = Z⁻¹ * ∫ x in K, f ⟪u, x⟫ ∂γ := by
    intro f hf ⟨Mf, hMf⟩
    have h1 : ∫ x in K, f ⟪u, x⟫ ∂γ =
        ∫ p, S.indicator (fun p ↦ f p.1) p ∂((gaussianReal 0 1).prod ν) := by
      have hf_comp : Measurable fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ f ⟪u, x⟫ :=
        hf.comp (continuous_const.inner continuous_id).measurable
      rw [← integral_indicator hK_closed.measurableSet, ← hΦ_mp.map_eq,
        integral_map hΦ_meas.aemeasurable
          (hf_comp.indicator hK_closed.measurableSet).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      by_cases hpS : p ∈ S
      · simp [Set.indicator, hpS, show Φ p ∈ K from hpS, hΦ_inner p]
      · simp [Set.indicator, hpS, show Φ p ∉ K from hpS]
    have hint_prod : Integrable (S.indicator fun p : ℝ × (Fin m → ℝ) ↦ f p.1)
        ((gaussianReal 0 1).prod ν) := by
      refine Integrable.of_bound ((hf.comp measurable_fst).indicator hS_meas).aestronglyMeasurable
        (max Mf 0) (ae_of_all _ fun p ↦ ?_)
      by_cases hpS : p ∈ S
      · simp only [Set.indicator_of_mem hpS, Real.norm_eq_abs]
        exact (hMf p.1).trans (le_max_left _ _)
      · simp [Set.indicator_of_notMem hpS]
    rw [h1, integral_prod _ hint_prod]
    have hinner_eval : ∀ t : ℝ, (∫ y, S.indicator (fun p : ℝ × (Fin m → ℝ) ↦ f p.1) (t, y) ∂ν) =
        (ν (Prod.mk t ⁻¹' S)).toReal * f t := by
      intro t
      have heq : (fun y ↦ S.indicator (fun p : ℝ × (Fin m → ℝ) ↦ f p.1) (t, y)) =
          (Prod.mk t ⁻¹' S).indicator (fun _ ↦ f t) := by
        funext y; by_cases hy : (t, y) ∈ S <;> simp [Set.indicator, hy]
      rw [heq, integral_indicator (measurable_prodMk_left hS_meas), setIntegral_const, smul_eq_mul,
        Measure.real_def]
    simp_rw [hinner_eval]
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [smul_eq_mul, h]
    ring
  -- Verify hypotheses of `carberyWright_one_dim`.
  have hh_meas : Measurable h := by
    have h1 : Measurable fun t : ℝ ↦ ν (Prod.mk t ⁻¹' S) := measurable_measure_prodMk_left hS_meas
    exact (measurable_const.mul (measurable_gaussianPDFReal 0 1)).mul h1.ennreal_toReal
  have hh_nn : ∀ t, 0 ≤ h t := fun t ↦
    mul_nonneg (mul_nonneg (inv_nonneg.2 hK_pos.le)
      (gaussianPDFReal_nonneg 0 1 t)) ENNReal.toReal_nonneg
  have hh_bdd : ∃ B : ℝ, ∀ t, h t ≤ B := by
    refine ⟨Z⁻¹ * (√(2 * Real.pi))⁻¹, fun t ↦ ?_⟩
    have hpdf : gaussianPDFReal 0 1 t ≤ (√(2 * Real.pi))⁻¹ := by
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      have hexp : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
      have hpos : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
      calc (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) ≤ (√(2 * Real.pi))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp hpos
        _ = (√(2 * Real.pi))⁻¹ := mul_one _
    have hprob : (ν (Prod.mk t ⁻¹' S)).toReal ≤ 1 := by
      calc (ν (Prod.mk t ⁻¹' S)).toReal ≤ (ν Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.subset_univ _))
        _ = 1 := by simp [measure_univ]
    calc h t ≤ Z⁻¹ * (√(2 * Real.pi))⁻¹ * 1 := by
          dsimp [h]
          have h1 : Z⁻¹ * gaussianPDFReal 0 1 t ≤ Z⁻¹ * (√(2 * Real.pi))⁻¹ :=
            mul_le_mul_of_nonneg_left hpdf (inv_nonneg.2 hK_pos.le)
          exact mul_le_mul h1 hprob ENNReal.toReal_nonneg (by positivity)
      _ = Z⁻¹ * (√(2 * Real.pi))⁻¹ := mul_one _
  have hh_supp : ∀ t, t ∉ Set.Icc (-R) R → h t = 0 := by
    intro t ht
    have hempty : Prod.mk t ⁻¹' S = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hball : Φ (t, y) ∈ Metric.closedBall 0 R := hK_sub hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      have habs : |t| ≤ R := (hΦ_norm (t, y)).trans hball
      exact ht (abs_le.1 habs)
    simp [h, hempty]
  have hh_lc : ∀ x y a c : ℝ, 0 ≤ a → 0 ≤ c → a + c = 1 →
      h x ^ a * h y ^ c ≤ h (a * x + c * y) := by
    have hν_pl : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ :=
      fun _ h0 h1 ↦ Measure.HasPrekopaLeindler.pi fun _ ↦ hasPrekopaLeindler_gaussianReal h0 h1
    have hslice_lc : TauCeti.LogConcave fun t : ℝ ↦ ν (Prod.mk t ⁻¹' S) :=
      hS_conv.logConcave_measure_preimage_prodMk hν_pl hS_meas
    have hH_lc : TauCeti.LogConcave (fun t : ℝ ↦ ENNReal.ofReal (h t)) := by
      have heq : (fun t : ℝ ↦ ENNReal.ofReal (h t)) =
          ((fun _ : ℝ ↦ ENNReal.ofReal Z⁻¹) * gaussianPDF 0 1) *
          (fun t : ℝ ↦ ν (Prod.mk t ⁻¹' S)) := by
        funext t
        simp only [Pi.mul_apply, h, gaussianPDF]
        rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hK_pos.le) (gaussianPDFReal_nonneg 0 1 t)),
          ENNReal.ofReal_mul (inv_nonneg.2 hK_pos.le), ENNReal.ofReal_toReal (measure_ne_top ν _)]
      rw [heq]
      exact ((TauCeti.logConcave_const _).mul logConcave_gaussianPDF_zero_one).mul hslice_lc
    intro x y a c ha hc hac
    have h1 := hH_lc.rpow_mul_rpow_le (x := x) (y := y) ha hc hac
    simp only [smul_eq_mul] at h1
    rw [ENNReal.ofReal_rpow_of_nonneg (hh_nn x) ha, ENNReal.ofReal_rpow_of_nonneg (hh_nn y) hc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hh_nn x) a)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hh_nn _)).1 h1
  have hh_int : ∫ t, h t = 1 := by
    have h1 := hpush (f := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
    simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    exact inv_mul_cancel₀ hK_pos.ne'
  -- Apply 1D Carbery–Wright.
  have hcw := carberyWright_one_dim hh_meas hh_nn hh_bdd hh_supp hh_lc hh_int hd hq hα
  -- Identify the two 1D integrals with the `γ`-integrals on `K`.
  have hmeas_eq : ∫ t in {t : ℝ | |q.eval t| ≤ α}, h t =
      γ.real (K ∩ {x | |q.eval ⟪u, x⟫| ≤ α}) / Z := by
    let E1 : Set ℝ := {t : ℝ | |q.eval t| ≤ α}
    have hE1_meas : MeasurableSet E1 :=
      (isClosed_le q.continuous.abs continuous_const).measurableSet
    have h1 := hpush (f := E1.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hE1_meas)
      ⟨1, fun t ↦ by by_cases ht : t ∈ E1 <;> simp [Set.indicator, ht]⟩
    have hlhs : ∫ t, (E1.indicator fun _ ↦ (1 : ℝ)) t * h t = ∫ t in E1, h t := by
      rw [← integral_indicator hE1_meas]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ E1 <;> simp [Set.indicator, ht]
    have hrhs : ∫ x in K, (E1.indicator fun _ ↦ (1 : ℝ)) ⟪u, x⟫ ∂γ =
        γ.real (K ∩ {x | |q.eval ⟪u, x⟫| ≤ α}) := by
      rw [← integral_indicator hK_closed.measurableSet]
      have hmeas_int : MeasurableSet (K ∩ {x | |q.eval ⟪u, x⟫| ≤ α}) :=
        hK_closed.measurableSet.inter
          ((isClosed_le (q.continuous.comp (continuous_const.inner continuous_id)).abs
            continuous_const).measurableSet)
      have heq : (K.indicator fun x ↦ (E1.indicator fun _ ↦ (1 : ℝ)) ⟪u, x⟫) =
          (K ∩ {x | |q.eval ⟪u, x⟫| ≤ α}).indicator (fun _ ↦ (1 : ℝ)) := by
        funext x
        by_cases hxK : x ∈ K
        · by_cases hxE : |q.eval ⟪u, x⟫| ≤ α
          · simp [Set.indicator, E1, hxK, hxE]
          · simp [Set.indicator, E1, hxK, hxE]
        · simp [Set.indicator, hxK]
      rw [heq, integral_indicator hmeas_int, setIntegral_const, smul_eq_mul, mul_one]
    rw [← hlhs, h1, hrhs, div_eq_inv_mul]
  have hmom_eq : ∫ t, |q.eval t| * h t = (∫ x in K, |q.eval ⟪u, x⟫| ∂γ) / Z := by
    -- Truncate `|q.eval t|` outside `[-R, R]` where `h t = 0`.
    obtain ⟨Mq, hMq⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      q.continuous.abs.continuousOn
    let f : ℝ → ℝ := (Set.Icc (-R) R).indicator fun t ↦ |q.eval t|
    have hf_meas : Measurable f := q.continuous.abs.measurable.indicator isClosed_Icc.measurableSet
    have hf_bdd : ∃ M : ℝ, ∀ t, |f t| ≤ M := ⟨max Mq 0, fun t ↦ by
      by_cases ht : t ∈ Set.Icc (-R) R
      · simp only [f, Set.indicator_of_mem ht, abs_abs]
        have h1 := hMq t ht
        rw [Real.norm_of_nonneg (abs_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      · simp [f, Set.indicator_of_notMem ht]⟩
    have h1 := hpush hf_meas hf_bdd
    have hlhs : ∫ t, f t * h t = ∫ t, |q.eval t| * h t := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Set.Icc (-R) R
      · simp [f, Set.indicator_of_mem ht]
      · simp [f, Set.indicator_of_notMem ht, hh_supp t ht]
    have hrhs : ∫ x in K, f ⟪u, x⟫ ∂γ = ∫ x in K, |q.eval ⟪u, x⟫| ∂γ := by
      refine setIntegral_congr_fun hK_closed.measurableSet fun x hx ↦ ?_
      have hxIcc : ⟪u, x⟫ ∈ Set.Icc (-R) R := by
        have hball := hK_sub hx
        rw [Metric.mem_closedBall, dist_zero_right] at hball
        have habs : |⟪u, x⟫| ≤ R := by
          calc |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
            _ = ‖x‖ := by rw [hu, one_mul]
            _ ≤ R := hball
        exact abs_le.1 habs
      simp [f, Set.indicator_of_mem hxIcc]
    rw [← hlhs, h1, hrhs, div_eq_inv_mul]
  rwa [hmeas_eq, hmom_eq] at hcw

end GaussianMarginals

section Localization

/-! ### Part 2: Lovász–Simonovits / KLS bisection localization onto a line neighborhood -/

/-- A hyperplane `{x | ⟪w, x⟫ = c}` with `w ≠ 0` has standard Gaussian measure zero. -/
private theorem stdGaussian_hyperplane_eq_zero {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) (c : ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) {x | ⟪w, x⟫ = c} = 0 := by
  have hle := stdGaussian_inner_mem_le (E := EuclideanSpace ℝ (Fin n)) hw
    (s := {c}) (measurableSet_singleton c)
  simp only [Real.volume_singleton, mul_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- One KLS bisection step: given compact convex `K ⊆ closedBall 0 R`, continuous `g₁, g₂`,
`∫ x in K, g₁ x ∂γ = 0`, `∫ x in K, g₂ x ∂γ > 0`, and linearly independent `a, b` with offsets
`r₁, r₂`, there exists `θ ∈ [0, π]` and a sign `s ∈ {1, -1}` such that intersecting `K` with the
closed halfspace `{x | 0 ≤ s * (⟪cos θ • a + sin θ • b, x⟫ - (cos θ * r₁ + sin θ * r₂))}`
preserves `∫ g₁ = 0` and `∫ g₂ > 0`. -/
private theorem kls_bisect_step {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hint₁ : ∫ x in K, g₁ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0)
    (hint₂ : 0 < ∫ x in K, g₂ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
    {a b : EuclideanSpace ℝ (Fin n)} (hind : ∀ c₁ c₂ : ℝ, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    (r₁ r₂ : ℝ) :
    ∃ (θ : ℝ) (pos : Bool),
      let w : EuclideanSpace ℝ (Fin n) := Real.cos θ • a + Real.sin θ • b
      let c : ℝ := Real.cos θ * r₁ + Real.sin θ * r₂
      let H : Set (EuclideanSpace ℝ (Fin n)) :=
        if pos then {x | c ≤ ⟪w, x⟫} else {x | ⟪w, x⟫ ≤ c}
      IsCompact (K ∩ H) ∧ Convex ℝ (K ∩ H) ∧
      ∫ x in K ∩ H, g₁ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 ∧
      0 < ∫ x in K ∩ H, g₂ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let w (θ : ℝ) : EuclideanSpace ℝ (Fin n) := Real.cos θ • a + Real.sin θ • b
  let c (θ : ℝ) : ℝ := Real.cos θ * r₁ + Real.sin θ * r₂
  let Hpos (θ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | c θ ≤ ⟪w θ, x⟫}
  let Hneg (θ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ⟪w θ, x⟫ ≤ c θ}
  have hw_ne : ∀ θ, w θ ≠ 0 := by
    intro θ h0
    have ⟨hc, hs⟩ := hind (Real.cos θ) (Real.sin θ) h0
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [hc, hs] at h1
    norm_num at h1
  have hHpos_cl : ∀ θ, IsClosed (Hpos θ) := fun θ ↦
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hHneg_cl : ∀ θ, IsClosed (Hneg θ) := fun θ ↦
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hHpos_conv : ∀ θ, Convex ℝ (Hpos θ) := fun θ x hx y hy s t hs ht hst ↦ by
    change c θ ≤ ⟪w θ, s • x + t • y⟫
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : s * c θ ≤ s * ⟪w θ, x⟫ := mul_le_mul_of_nonneg_left hx hs
    have h2 : t * c θ ≤ t * ⟪w θ, y⟫ := mul_le_mul_of_nonneg_left hy ht
    calc c θ = (s + t) * c θ := by rw [hst, one_mul]
      _ = s * c θ + t * c θ := by ring
      _ ≤ s * ⟪w θ, x⟫ + t * ⟪w θ, y⟫ := add_le_add h1 h2
  have hHneg_conv : ∀ θ, Convex ℝ (Hneg θ) := fun θ x hx y hy s t hs ht hst ↦ by
    change ⟪w θ, s • x + t • y⟫ ≤ c θ
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : s * ⟪w θ, x⟫ ≤ s * c θ := mul_le_mul_of_nonneg_left hx hs
    have h2 : t * ⟪w θ, y⟫ ≤ t * c θ := mul_le_mul_of_nonneg_left hy ht
    calc s * ⟪w θ, x⟫ + t * ⟪w θ, y⟫ ≤ s * c θ + t * c θ := add_le_add h1 h2
      _ = (s + t) * c θ := by ring
      _ = c θ := by rw [hst, one_mul]
  have hint_on : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous g → IntegrableOn g K γ := by
    intro g hg
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hg.continuousOn
    refine IntegrableOn.of_bound (measure_lt_top γ K) hg.aestronglyMeasurable (max M 0) ?_
    filter_upwards [ae_restrict_mem hK_comp.isClosed.measurableSet] with x hx
    exact (hM x hx).trans (le_max_left _ _)
  have hsplit : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous g → ∀ θ,
      (∫ x in K ∩ Hpos θ, g x ∂γ) + (∫ x in K ∩ Hneg θ, g x ∂γ) = ∫ x in K, g x ∂γ := by
    intro g hg θ
    have hunion : (K ∩ Hpos θ) ∪ (K ∩ Hneg θ) = K := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Hpos, Hneg, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; rcases le_total (c θ) ⟪w θ, x⟫ with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hae : AEDisjoint γ (K ∩ Hpos θ) (K ∩ Hneg θ) := by
      change γ ((K ∩ Hpos θ) ∩ (K ∩ Hneg θ)) = 0
      refine measure_mono_null (fun x hx ↦ ?_) (stdGaussian_hyperplane_eq_zero (hw_ne θ) (c θ))
      exact le_antisymm hx.2.2 hx.1.2
    rw [← setIntegral_union₀ hae
      (hK_comp.isClosed.inter (hHneg_cl θ)).measurableSet.nullMeasurableSet
      ((hint_on hg).mono_set Set.inter_subset_left) ((hint_on hg).mono_set Set.inter_subset_left),
      hunion]
  -- Continuity of `F θ := ∫ x in K ∩ Hpos θ, g₁ x ∂γ` via dominated convergence.
  let F : ℝ → ℝ := fun θ ↦ ∫ x in K ∩ Hpos θ, g₁ x ∂γ
  have hF_cont : Continuous F := by
    rw [continuous_iff_seqContinuous]
    intro seq θ₀ hlim
    obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn hg₁.continuousOn
    have hF_ind : ∀ θ, F θ = ∫ x, (K ∩ Hpos θ).indicator g₁ x ∂γ := fun θ ↦
      (integral_indicator (hK_comp.isClosed.inter (hHpos_cl θ)).measurableSet).symm
    change Filter.Tendsto (fun k ↦ F (seq k)) Filter.atTop (nhds (F θ₀))
    simp_rw [hF_ind]
    refine tendsto_integral_of_dominated_convergence (μ := γ) (fun _ ↦ max M₁ 0)
      (fun k ↦ (hg₁.measurable.indicator
        (hK_comp.isClosed.inter (hHpos_cl (seq k))).measurableSet).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ ae_of_all _ fun x ↦ ?_) ?_
    · by_cases hx : x ∈ K ∩ Hpos (seq k)
      · rw [Set.indicator_of_mem hx]
        exact (hM₁ x hx.1).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact le_max_right _ _
    · have hhyp : {x : EuclideanSpace ℝ (Fin n) | ⟪w θ₀, x⟫ = c θ₀}ᶜ ∈ ae γ := by
        rw [mem_ae_iff, compl_compl]
        exact stdGaussian_hyperplane_eq_zero (hw_ne θ₀) (c θ₀)
      filter_upwards [hhyp] with x hx_not
      have hne : ⟪w θ₀, x⟫ ≠ c θ₀ := hx_not
      have hcont_val : Continuous fun θ : ℝ ↦ ⟪w θ, x⟫ - c θ := by
        dsimp [w, c]
        have : (fun θ : ℝ ↦ ⟪Real.cos θ • a + Real.sin θ • b, x⟫ -
            (Real.cos θ * r₁ + Real.sin θ * r₂)) =
            fun θ ↦ Real.cos θ * (⟪a, x⟫ - r₁) + Real.sin θ * (⟪b, x⟫ - r₂) := by
          funext θ
          rw [inner_add_left, inner_smul_left, inner_smul_left]
          simp only [conj_trivial]
          ring
        rw [this]
        fun_prop
      have htend : Filter.Tendsto (fun k ↦ ⟪w (seq k), x⟫ - c (seq k)) Filter.atTop
          (nhds (⟪w θ₀, x⟫ - c θ₀)) := (hcont_val.tendsto θ₀).comp hlim
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ k in Filter.atTop, ⟪w (seq k), x⟫ - c (seq k) < 0 :=
          htend.eventually (gt_mem_nhds (sub_neg.2 hlt))
        have heq : (fun k ↦ (K ∩ Hpos (seq k)).indicator g₁ x) =ᶠ[Filter.atTop]
            fun _ ↦ (K ∩ Hpos θ₀).indicator g₁ x := hev.mono fun k hk ↦ by
          have h1 : x ∉ Hpos (seq k) := by dsimp [Hpos]; linarith
          have h2 : x ∉ Hpos θ₀ := by dsimp [Hpos]; linarith
          simp [Set.indicator, h1, h2]
        exact tendsto_const_nhds.congr' heq.symm
      · have hev : ∀ᶠ k in Filter.atTop, 0 < ⟪w (seq k), x⟫ - c (seq k) :=
          htend.eventually (lt_mem_nhds (sub_pos.2 hgt))
        have heq : (fun k ↦ (K ∩ Hpos (seq k)).indicator g₁ x) =ᶠ[Filter.atTop]
            fun _ ↦ (K ∩ Hpos θ₀).indicator g₁ x := hev.mono fun k hk ↦ by
          have h1 : x ∈ Hpos (seq k) := by dsimp [Hpos]; linarith
          have h2 : x ∈ Hpos θ₀ := by dsimp [Hpos]; linarith
          by_cases hxK : x ∈ K <;> simp [Set.indicator, hxK, h1, h2]
        exact tendsto_const_nhds.congr' heq.symm
  -- Observe `F π = -F 0` since `Hpos π = Hneg 0`.
  have hHpi : Hpos Real.pi = Hneg 0 := by
    ext x
    simp only [Hpos, Hneg, w, c, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero,
      Set.mem_ofPred_eq, zero_smul, add_zero, zero_mul, one_smul, one_mul, neg_smul,
      inner_neg_left, neg_mul, neg_le_neg_iff]
  have hFpi : F Real.pi = -F 0 := by
    have h0 := hsplit hg₁ 0
    dsimp [F] at *
    rw [hHpi]
    linarith
  -- Find `θ* ∈ [0, π]` with `F θ* = 0` by IVT.
  have hex_zero : ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, F θ = 0 := by
    rcases le_total (F 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hF_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hF_cont.continuousOn ⟨by linarith, hge⟩
  obtain ⟨θ, _, hFθ⟩ := hex_zero
  have hneg1 : ∫ x in K ∩ Hneg θ, g₁ x ∂γ = 0 := by
    have := hsplit hg₁ θ; dsimp [F] at hFθ; linarith
  have hsplit2 := hsplit hg₂ θ
  rcases lt_or_ge 0 (∫ x in K ∩ Hpos θ, g₂ x ∂γ) with hpos2 | hle2
  · refine ⟨θ, true, ?_⟩
    dsimp only [↓reduceIte]
    exact ⟨hK_comp.inter_right (hHpos_cl θ), hK_conv.inter (hHpos_conv θ), hFθ, hpos2⟩
  · refine ⟨θ, false, ?_⟩
    change IsCompact (K ∩ Hneg θ) ∧ Convex ℝ (K ∩ Hneg θ) ∧
      (∫ x in K ∩ Hneg θ, g₁ x ∂γ = 0) ∧ (0 < ∫ x in K ∩ Hneg θ, g₂ x ∂γ)
    exact ⟨hK_comp.inter_right (hHneg_cl θ), hK_conv.inter (hHneg_conv θ), hneg1, by linarith⟩

/-- Pure linear-independence helper: two vectors within `1 / 8` of an orthonormal pair are linearly
independent. -/
private theorem linIndep_of_approx_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₁ e₂ q₁ q₂ : E}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0)
    (hq₁ : ‖q₁ - e₁‖ ≤ 1 / 8) (hq₂ : ‖q₂ - e₂‖ ≤ 1 / 8)
    (c₁ c₂ : ℝ) (h0 : c₁ • q₁ + c₂ • q₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have htri : ‖c₁ • e₁ + c₂ • e₂‖ ≤ (1 / 8 : ℝ) * (|c₁| + |c₂|) := by
    have heq : c₁ • e₁ + c₂ • e₂ = -(c₁ • (q₁ - e₁) + c₂ • (q₂ - e₂)) := by
      rw [smul_sub, smul_sub, neg_add, neg_sub, neg_sub]
      calc c₁ • e₁ + c₂ • e₂
          = (c₁ • e₁ + c₂ • e₂) - (c₁ • q₁ + c₂ • q₂) := by rw [h0, sub_zero]
        _ = (c₁ • e₁ - c₁ • q₁) + (c₂ • e₂ - c₂ • q₂) := by abel
    rw [heq, norm_neg]
    calc ‖c₁ • (q₁ - e₁) + c₂ • (q₂ - e₂)‖
        ≤ ‖c₁ • (q₁ - e₁)‖ + ‖c₂ • (q₂ - e₂)‖ := norm_add_le _ _
      _ = |c₁| * ‖q₁ - e₁‖ + |c₂| * ‖q₂ - e₂‖ := by simp [norm_smul]
      _ ≤ |c₁| * (1 / 8) + |c₂| * (1 / 8) := by gcongr
      _ = (1 / 8 : ℝ) * (|c₁| + |c₂|) := by ring
  have horth_sq : ‖c₁ • e₁ + c₂ • e₂‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
    rw [norm_add_sq_real, norm_smul c₁ e₁, norm_smul c₂ e₂, he₁, he₂,
      inner_smul_left, inner_smul_right, conj_trivial, horth]
    simp [sq_abs]
  have hsq : c₁ ^ 2 + c₂ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 * (|c₁| + |c₂|) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [horth_sq, mul_pow] at h1
    exact h1
  have hsum_sq : (|c₁| + |c₂|) ^ 2 ≤ 2 * (c₁ ^ 2 + c₂ ^ 2) := by
    nlinarith [sq_nonneg (|c₁| - |c₂|), sq_abs c₁, sq_abs c₂]
  have hzero : c₁ ^ 2 + c₂ ^ 2 ≤ 0 := by nlinarith
  constructor <;> nlinarith [sq_nonneg c₁, sq_nonneg c₂]

/-- Pure 2D separation helper: if three centered points `y 0, y 1, y 2 ∈ ℝ²` form a non-degenerate
triangle (`y 1 - y 0 = (a, 0)` with `a > 0` and `y 2 - y 0 = (b, c)` with `c > 0`), then every
unit projection `(cos θ, sin θ)` attains both `≤ -(δ₀ / 4)` and `≥ δ₀ / 4`. -/
private theorem triangle_proj_sep {y : Fin 3 → ℝ × ℝ} {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hysum1 : (y 0).1 + (y 1).1 + (y 2).1 = 0)
    (hysum2 : (y 0).2 + (y 1).2 + (y 2).2 = 0)
    (hydiff1 : (y 1).1 - (y 0).1 = a ∧ (y 1).2 - (y 0).2 = 0)
    (hydiff2 : (y 2).1 - (y 0).1 = b ∧ (y 2).2 - (y 0).2 = c)
    (θ : ℝ) :
    let δ₀ : ℝ := min (a / 4) (c / (4 * (1 + |b| / a)))
    (∃ j : Fin 3, Real.cos θ * (y j).1 + Real.sin θ * (y j).2 ≤ -(δ₀ / 4)) ∧
    (∃ j : Fin 3, δ₀ / 4 ≤ Real.cos θ * (y j).1 + Real.sin θ * (y j).2) := by
  intro δ₀
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  let u0 := Real.cos θ * (y 0).1 + Real.sin θ * (y 0).2
  let u1 := Real.cos θ * (y 1).1 + Real.sin θ * (y 1).2
  let u2 := Real.cos θ * (y 2).1 + Real.sin θ * (y 2).2
  have hsum : u0 + u1 + u2 = 0 := by
    calc u0 + u1 + u2
        = Real.cos θ * ((y 0).1 + (y 1).1 + (y 2).1) +
            Real.sin θ * ((y 0).2 + (y 1).2 + (y 2).2) := by dsimp [u0, u1, u2]; ring
      _ = 0 := by rw [hysum1, hysum2]; ring
  have hd1 : u1 - u0 = Real.cos θ * a := by
    dsimp [u0, u1]; rw [show Real.cos θ * (y 1).1 + Real.sin θ * (y 1).2 -
      (Real.cos θ * (y 0).1 + Real.sin θ * (y 0).2) =
      Real.cos θ * ((y 1).1 - (y 0).1) + Real.sin θ * ((y 1).2 - (y 0).2) by ring,
      hydiff1.1, hydiff1.2]; ring
  have hd2 : u2 - u0 = Real.cos θ * b + Real.sin θ * c := by
    dsimp [u0, u2]; rw [show Real.cos θ * (y 2).1 + Real.sin θ * (y 2).2 -
      (Real.cos θ * (y 0).1 + Real.sin θ * (y 0).2) =
      Real.cos θ * ((y 2).1 - (y 0).1) + Real.sin θ * ((y 2).2 - (y 0).2) by ring,
      hydiff2.1, hydiff2.2]
  have hbig_diff : δ₀ ≤ |u1 - u0| ∨ δ₀ ≤ |u2 - u0| := by
    by_cases hc2 : (1 / 2 : ℝ) ≤ |Real.cos θ|
    · left
      rw [hd1, abs_mul, abs_of_pos ha]
      have h1 : δ₀ ≤ a / 4 := min_le_left _ _
      nlinarith
    · push Not at hc2
      have hs2 : (1 / 2 : ℝ) ≤ |Real.sin θ| := by
        have hsq := Real.cos_sq_add_sin_sq θ
        have hcsq : Real.cos θ ^ 2 < 1 / 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos θ)]
        have hssq : 1 / 4 ≤ Real.sin θ ^ 2 := by linarith
        rw [← sq_abs] at hssq
        nlinarith [abs_nonneg (Real.sin θ)]
      by_cases hc_small : |Real.cos θ| * |b| ≤ c / 4
      · right
        have htri : |Real.sin θ| * c - |Real.cos θ| * |b| ≤ |u2 - u0| := by
          rw [hd2]
          have h1 := abs_sub_abs_le_abs_add (Real.sin θ * c) (Real.cos θ * b)
          rw [add_comm (Real.sin θ * c), abs_mul, abs_mul, abs_of_pos hc] at h1
          linarith [le_abs_self (|Real.sin θ| * c - |Real.cos θ| * |b|)]
        have h2 : δ₀ ≤ c / 4 := by
          refine (min_le_right _ _).trans ?_
          refine div_le_div_of_nonneg_left hc.le (by norm_num) ?_
          have : 0 ≤ |b| / a := by positivity
          linarith
        nlinarith
      · left
        push Not at hc_small
        rw [hd1, abs_mul, abs_of_pos ha]
        have h2 : δ₀ ≤ c / (4 * (1 + |b| / a)) := min_le_right _ _
        have hpos : 0 < 4 * (1 + |b| / a) := by positivity
        have h3 : δ₀ * (|b| / a) ≤ c / 4 := by
          have h4 := (le_div_iff₀ hpos).1 h2
          nlinarith
        have h4 : 0 < |b| := by
          by_contra hnp
          have h0 : |b| = 0 := le_antisymm (not_lt.1 hnp) (abs_nonneg _)
          rw [h0, mul_zero] at hc_small
          linarith
        have h5 : δ₀ * |b| ≤ (c / 4) * a := by
          have := mul_le_mul_of_nonneg_right h3 ha.le
          have heq : δ₀ * (|b| / a) * a = δ₀ * |b| := by field_simp
          linarith
        nlinarith
  have hmax_abs : δ₀ / 2 ≤ |u0| ∨ δ₀ / 2 ≤ |u1| ∨ δ₀ / 2 ≤ |u2| := by
    rcases hbig_diff with h1 | h2
    · have := abs_sub u1 u0
      by_cases h : δ₀ / 2 ≤ |u0|
      · exact Or.inl h
      · exact Or.inr (Or.inl (by linarith))
    · have := abs_sub u2 u0
      by_cases h : δ₀ / 2 ≤ |u0|
      · exact Or.inl h
      · exact Or.inr (Or.inr (by linarith))
  constructor
  · by_contra hall
    push Not at hall
    have h0 : -(δ₀ / 4) < u0 := hall 0
    have h1 : -(δ₀ / 4) < u1 := hall 1
    have h2 : -(δ₀ / 4) < u2 := hall 2
    rcases hmax_abs with ha' | ha' | ha' <;> rcases le_abs.1 ha' with hpos | hneg <;> linarith
  · by_contra hall
    push Not at hall
    have h0 : u0 < δ₀ / 4 := hall 0
    have h1 : u1 < δ₀ / 4 := hall 1
    have h2 : u2 < δ₀ / 4 := hall 2
    rcases hmax_abs with ha' | ha' | ha' <;> rcases le_abs.1 ha' with hpos | hneg <;> linarith

/-- Any compact convex body `K₀` with `∫_{K₀} g₁ = 0` and `∫_{K₀} g₂ > 0` contains a
nested compact convex sub-body `K ⊆ K₀` with `∫_K g₁ = 0`, `∫_K g₂ > 0`, lying inside the
`η`-tubular neighborhood of some line `{x₀ + t • u}` (`‖u‖ = 1`). -/
theorem localization_to_line {m : ℕ}
    {K₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK₀_comp : IsCompact K₀) (hK₀_conv : Convex ℝ K₀)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hint₁ : ∫ x in K₀, g₁ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) = 0)
    (hint₂ : 0 < ∫ x in K₀, g₂ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))
    {η : ℝ} (hη : 0 < η) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin (m + 1)))) (x₀ u : EuclideanSpace ℝ (Fin (m + 1))),
      K ⊆ K₀ ∧ IsCompact K ∧ Convex ℝ K ∧
      ∫ x in K, g₁ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) = 0 ∧
      0 < ∫ x in K, g₂ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) ∧
      ‖u‖ = 1 ∧
      ∀ x ∈ K, ‖(x - x₀) - ⟪u, x - x₀⟫ • u‖ < η := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let γ := stdGaussian E
  -- Enumerate all rational tuples `(q₁, q₂, r₁, r₂)`.
  let QTuple := (Fin (m + 1) → ℚ) × (Fin (m + 1) → ℚ) × ℚ × ℚ
  have : Nonempty QTuple := ⟨(0, 0, 0, 0)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat QTuple
  let toE (q : Fin (m + 1) → ℚ) : E := WithLp.toLp 2 fun i ↦ (q i : ℝ)
  -- State structure for the recursive bisection sequence.
  let Good (K : Set E) : Prop :=
    IsCompact K ∧ Convex ℝ K ∧ (∫ x in K, g₁ x ∂γ = 0) ∧ (0 < ∫ x in K, g₂ x ∂γ)
  have hstep : ∀ (k : ℕ) (K : Set E), Good K →
      ∃ K' : Set E, K' ⊆ K ∧ Good K' ∧
        (∀ hind : ∀ c₁ c₂ : ℝ, c₁ • toE (enum k).1 + c₂ • toE (enum k).2.1 = 0 → c₁ = 0 ∧ c₂ = 0,
          ∃ (θ : ℝ) (pos : Bool),
            let w := Real.cos θ • toE (enum k).1 + Real.sin θ • toE (enum k).2.1
            let c := Real.cos θ * ((enum k).2.2.1 : ℝ) + Real.sin θ * ((enum k).2.2.2 : ℝ)
            ∀ x ∈ K', if pos then c ≤ ⟪w, x⟫ else ⟪w, x⟫ ≤ c) := by
    intro k K ⟨hKc, hKv, h1, h2⟩
    by_cases hind : ∀ c₁ c₂ : ℝ, c₁ • toE (enum k).1 + c₂ • toE (enum k).2.1 = 0 → c₁ = 0 ∧ c₂ = 0
    · obtain ⟨θ, pos, hK'c, hK'v, h1', h2'⟩ :=
        kls_bisect_step hKc hKv hg₁ hg₂ h1 h2 hind ((enum k).2.2.1 : ℝ) ((enum k).2.2.2 : ℝ)
      refine ⟨_, Set.inter_subset_left, ⟨hK'c, hK'v, h1', h2'⟩,
        fun _ ↦ ⟨θ, pos, fun x hx ↦ by cases pos <;> exact hx.2⟩⟩
    · exact ⟨K, subset_rfl, ⟨hKc, hKv, h1, h2⟩, fun h ↦ absurd h hind⟩
  -- Build the antitone sequence `seq : ℕ → {K // Good K}` via `Nat.rec`.
  choose nextK hnext_sub hnext_good hnext_sep using hstep
  let seqSub : ℕ → {K : Set E // Good K} := fun k ↦
    Nat.rec ⟨K₀, hK₀_comp, hK₀_conv, hint₁, hint₂⟩
      (fun n prev ↦ ⟨nextK n prev.1 prev.2, hnext_good n prev.1 prev.2⟩) k
  let Kseq (k : ℕ) : Set E := (seqSub k).1
  have hKseq_good : ∀ k, Good (Kseq k) := fun k ↦ (seqSub k).2
  have hKseq_step : ∀ k, Kseq (k + 1) ⊆ Kseq k := fun k ↦ hnext_sub k (seqSub k).1 (seqSub k).2
  have hKseq_anti : Antitone Kseq := antitone_nat_of_succ_le hKseq_step
  have hKseq_sub0 : ∀ k, Kseq k ⊆ K₀ := fun k ↦ hKseq_anti (Nat.zero_le k)
  have hKseq_ne : ∀ k, (Kseq k).Nonempty := by
    intro k
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h2 := (hKseq_good k).2.2.2
    rw [hempty, setIntegral_empty] at h2
    exact lt_irrefl 0 h2
  -- Cantor intersection helper for nested closed subsets of compact `K₀`.
  have hcantor : ∀ (T : ℕ → Set E), Antitone T → (∀ k, T k ⊆ K₀) → (∀ k, IsClosed (T k)) →
      (∀ k, (T k).Nonempty) → (⋂ k, T k).Nonempty := by
    intro T hTanti hTsub hTcl hTne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcov : K₀ ⊆ ⋃ k, (T k)ᶜ := by
      intro x _
      by_contra hnot
      have hmem : x ∈ ⋂ k, T k := Set.mem_iInter.2 fun k ↦ by
        by_contra hxk
        exact hnot (Set.mem_iUnion.2 ⟨k, hxk⟩)
      rw [hempty] at hmem
      exact hmem
    obtain ⟨F, hF⟩ :=
      hK₀_comp.elim_finite_subcover (fun k ↦ (T k)ᶜ) (fun k ↦ (hTcl k).isOpen_compl) hcov
    let N : ℕ := F.sup id
    obtain ⟨x, hx⟩ := hTne N
    have hxU := hF (hTsub N hx)
    obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.1 hxU
    have hkN : k ≤ N := Finset.le_sup (f := id) hkF
    exact hxk (hTanti hkN hx)
  let Kinf : Set E := ⋂ k, Kseq k
  have hKinf_ne : Kinf.Nonempty :=
    hcantor Kseq hKseq_anti hKseq_sub0 (fun k ↦ (hKseq_good k).1.isClosed) hKseq_ne
  -- Show `Kinf` has NO 3 non-collinear points.
  have hno_tri : ∀ p₀ p₁ p₂ : E, p₀ ∈ Kinf → p₁ ∈ Kinf → p₂ ∈ Kinf →
      ¬ (∀ c₁ c₂ : ℝ, c₁ • (p₁ - p₀) + c₂ • (p₂ - p₀) = 0 → c₁ = 0 ∧ c₂ = 0) := by
    intro p₀ p₁ p₂ hp₀ hp₁ hp₂ hind
    let v₁ : E := p₁ - p₀
    let v₂ : E := p₂ - p₀
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0; have := hind 1 0 (by simp [v₁, h0]); norm_num at this
    have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.2 hv₁_ne
    let e₁ : E := ‖v₁‖⁻¹ • v₁
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv₁_pos.le), inv_mul_cancel₀ hv₁_pos.ne']
    let v₂' : E := v₂ - ⟪e₁, v₂⟫ • e₁
    have hv₂'_ne : v₂' ≠ 0 := by
      intro h0
      have hlin : (-(⟪e₁, v₂⟫ * ‖v₁‖⁻¹)) • v₁ + (1 : ℝ) • v₂ = 0 := by
        rw [neg_smul, mul_smul, one_smul]
        change -(⟪e₁, v₂⟫ • e₁) + v₂ = 0
        rw [neg_add_eq_zero]
        exact (sub_eq_zero.1 h0).symm
      have := (hind _ _ hlin).2
      norm_num at this
    have hv₂'_pos : 0 < ‖v₂'‖ := norm_pos_iff.2 hv₂'_ne
    let e₂ : E := ‖v₂'‖⁻¹ • v₂'
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv₂'_pos.le), inv_mul_cancel₀ hv₂'_pos.ne']
    have he12_orth : ⟪e₁, e₂⟫ = 0 := by
      calc ⟪e₁, e₂⟫ = ‖v₂'‖⁻¹ * ⟪e₁, v₂'⟫ := inner_smul_right e₁ v₂' ‖v₂'‖⁻¹
        _ = ‖v₂'‖⁻¹ * (⟪e₁, v₂⟫ - ⟪e₁, ⟪e₁, v₂⟫ • e₁⟫) := by rw [inner_sub_right]
        _ = ‖v₂'‖⁻¹ * (⟪e₁, v₂⟫ - ⟪e₁, v₂⟫ * ⟪e₁, e₁⟫) := by rw [inner_smul_right]
        _ = 0 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one, sub_self, mul_zero]
    let xc : E := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
    let y : Fin 3 → ℝ × ℝ := fun j ↦
      let pj : E := match j with | 0 => p₀ | 1 => p₁ | 2 => p₂
      (⟪e₁, pj - xc⟫, ⟪e₂, pj - xc⟫)
    have hysum1 : (y 0).1 + (y 1).1 + (y 2).1 = 0 := by
      simp only [y]
      rw [← inner_add_right, ← inner_add_right]
      have h0 : (p₀ - xc) + (p₁ - xc) + (p₂ - xc) = 0 := by dsimp [xc]; module
      rw [h0, inner_zero_right]
    have hysum2 : (y 0).2 + (y 1).2 + (y 2).2 = 0 := by
      simp only [y]
      rw [← inner_add_right, ← inner_add_right]
      have h0 : (p₀ - xc) + (p₁ - xc) + (p₂ - xc) = 0 := by dsimp [xc]; module
      rw [h0, inner_zero_right]
    have hydiff1 : (y 1).1 - (y 0).1 = ‖v₁‖ ∧ (y 1).2 - (y 0).2 = 0 := by
      have hsub : (p₁ - xc) - (p₀ - xc) = v₁ := by dsimp [v₁]; abel
      constructor
      · simp only [y, ← inner_sub_right, hsub]
        dsimp [e₁]
        rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hv₁_pos.ne', one_mul]
      · simp only [y, ← inner_sub_right, hsub]
        have hv1_eq : v₁ = ‖v₁‖ • e₁ := by
          dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ hv₁_pos.ne', one_smul]
        rw [hv1_eq, inner_smul_right, real_inner_comm, he12_orth, mul_zero]
    have hydiff2 : (y 2).1 - (y 0).1 = ⟪e₁, v₂⟫ ∧ (y 2).2 - (y 0).2 = ‖v₂'‖ := by
      have hsub : (p₂ - xc) - (p₀ - xc) = v₂ := by dsimp [v₂]; abel
      constructor
      · simp only [y, ← inner_sub_right, hsub]
      · simp only [y, ← inner_sub_right, hsub]
        have hv2_eq : v₂ = ⟪e₁, v₂⟫ • e₁ + ‖v₂'‖ • e₂ := by
          have h1 : ‖v₂'‖ • e₂ = v₂' := by
            dsimp [e₂]; rw [smul_smul, mul_inv_cancel₀ hv₂'_pos.ne', one_smul]
          rw [h1]; dsimp [v₂']; abel
        have h1 : ⟪e₂, ⟪e₁, v₂⟫ • e₁ + ‖v₂'‖ • e₂⟫ =
            ⟪e₁, v₂⟫ * ⟪e₂, e₁⟫ + ‖v₂'‖ * ⟪e₂, e₂⟫ := by
          rw [inner_add_right, inner_smul_right e₂ e₁, inner_smul_right e₂ e₂]
        have h2 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he12_orth
        rw [hv2_eq, h1, h2, mul_zero, zero_add, real_inner_self_eq_norm_sq, he₂_norm,
          one_pow, mul_one]
    -- Quantitative separation `δ₀ > 0` for any unit `(c, s)`.
    let δ₀ : ℝ := min (‖v₁‖ / 4) (‖v₂'‖ / (4 * (1 + |⟪e₁, v₂⟫| / ‖v₁‖)))
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hquant : ∀ θ : ℝ,
        (∃ j : Fin 3, Real.cos θ * (y j).1 + Real.sin θ * (y j).2 ≤ -(δ₀ / 4)) ∧
        (∃ j : Fin 3, δ₀ / 4 ≤ Real.cos θ * (y j).1 + Real.sin θ * (y j).2) :=
      fun θ ↦ triangle_proj_sep hv₁_pos hv₂'_pos hysum1 hysum2 hydiff1 hydiff2 θ
    -- Approximate `(e₁, e₂, ⟪e₁, xc⟫, ⟪e₂, xc⟫)` by rationals `(q₁, q₂, r₁, r₂)`.
    let Pmax : ℝ := max (‖p₀‖) (max (‖p₁‖) (‖p₂‖)) + 1
    have hPmax_pos : 0 < Pmax := by dsimp [Pmax]; positivity
    let εq : ℝ := min (1 / 8) (δ₀ / (32 * Pmax))
    have hεq_pos : 0 < εq := by dsimp [εq]; positivity
    let εcoord : ℝ := εq / ((m + 1 : ℕ) : ℝ)
    have hεcoord_pos : 0 < εcoord := by dsimp [εcoord]; positivity
    have hex_rat : ∀ t : ℝ, ∃ r : ℚ, |(r : ℝ) - t| < εcoord := fun t ↦ by
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - εcoord < t + εcoord by linarith)
      exact ⟨r, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    choose q₁ hq₁ using fun i : Fin (m + 1) ↦ hex_rat (e₁ i)
    choose q₂ hq₂ using fun i : Fin (m + 1) ↦ hex_rat (e₂ i)
    obtain ⟨r₁, hr₁⟩ := hex_rat ⟪e₁, xc⟫
    obtain ⟨r₂, hr₂⟩ := hex_rat ⟪e₂, xc⟫
    have hq₁_dist : ‖toE q₁ - e₁‖ ≤ εq := by
      have hsq : ‖toE q₁ - e₁‖ ^ 2 ≤ εq ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin (m + 1), ‖(toE q₁ - e₁) i‖ ^ 2
            ≤ ∑ _i : Fin (m + 1), εcoord ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 : ‖(toE q₁ - e₁) i‖ = |(q₁ i : ℝ) - e₁ i| := rfl
              rw [h1]
              exact pow_le_pow_left₀ (abs_nonneg _) (hq₁ i).le 2
          _ = ((m + 1 : ℕ) : ℝ) * εcoord ^ 2 := by simp [Finset.sum_const]
          _ ≤ (((m + 1 : ℕ) : ℝ) * εcoord) ^ 2 := by
              rw [mul_pow]
              have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
              have hle1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg εcoord)
          _ = εq ^ 2 := by
              dsimp [εcoord]
              have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
              rw [mul_div_cancel₀ _ hne]
      rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg hεq_pos.le]
      exact sq_le_sq.1 hsq
    have hq₂_dist : ‖toE q₂ - e₂‖ ≤ εq := by
      have hsq : ‖toE q₂ - e₂‖ ^ 2 ≤ εq ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin (m + 1), ‖(toE q₂ - e₂) i‖ ^ 2
            ≤ ∑ _i : Fin (m + 1), εcoord ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h1 : ‖(toE q₂ - e₂) i‖ = |(q₂ i : ℝ) - e₂ i| := rfl
              rw [h1]
              exact pow_le_pow_left₀ (abs_nonneg _) (hq₂ i).le 2
          _ = ((m + 1 : ℕ) : ℝ) * εcoord ^ 2 := by simp [Finset.sum_const]
          _ ≤ (((m + 1 : ℕ) : ℝ) * εcoord) ^ 2 := by
              rw [mul_pow]
              have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
              have hle1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg εcoord)
          _ = εq ^ 2 := by
              dsimp [εcoord]
              have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
              rw [mul_div_cancel₀ _ hne]
      rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg hεq_pos.le]
      exact sq_le_sq.1 hsq
    have hεq_le : εq ≤ 1 / 8 := min_le_left _ _
    have hr₁_dist : |(r₁ : ℝ) - ⟪e₁, xc⟫| ≤ εq := by
      have h1 : εcoord ≤ εq := div_le_self hεq_pos.le (by exact_mod_cast Nat.succ_pos m)
      linarith [hr₁]
    have hr₂_dist : |(r₂ : ℝ) - ⟪e₂, xc⟫| ≤ εq := by
      have h1 : εcoord ≤ εq := div_le_self hεq_pos.le (by exact_mod_cast Nat.succ_pos m)
      linarith [hr₂]
    -- Linear independence of `toE q₁, toE q₂`.
    have hq_ind : ∀ c₁ c₂ : ℝ, c₁ • toE q₁ + c₂ • toE q₂ = 0 → c₁ = 0 ∧ c₂ = 0 :=
      fun c₁ c₂ h0 ↦ linIndep_of_approx_orthonormal he₁_norm he₂_norm he12_orth
        (hq₁_dist.trans hεq_le) (hq₂_dist.trans hεq_le) c₁ c₂ h0
    -- Find index `k` with `enum k = (q₁, q₂, r₁, r₂)`.
    obtain ⟨k, hk⟩ := henum (q₁, q₂, r₁, r₂)
    obtain ⟨θ, pos, hsep⟩ := hnext_sep k (seqSub k).1 (seqSub k).2 (by rw [hk]; exact hq_ind)
    rw [hk] at hsep
    -- Bound perturbation error for each `j : Fin 3`.
    have herr : ∀ j : Fin 3,
        let pj : E := match j with | 0 => p₀ | 1 => p₁ | 2 => p₂
        let w := Real.cos θ • toE q₁ + Real.sin θ • toE q₂
        let c := Real.cos θ * (r₁ : ℝ) + Real.sin θ * (r₂ : ℝ)
        |(⟪w, pj⟫ - c) - (Real.cos θ * (y j).1 + Real.sin θ * (y j).2)| ≤ δ₀ / 8 := by
      intro j pj w c
      have hpj_norm : ‖pj‖ ≤ Pmax := by
        dsimp [Pmax]
        fin_cases j
        · exact le_trans (le_max_left _ _) (by linarith)
        · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
        · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
      have hdiff_eq : (⟪w, pj⟫ - c) - (Real.cos θ * (y j).1 + Real.sin θ * (y j).2) =
          Real.cos θ * (⟪toE q₁ - e₁, pj⟫ - ((r₁ : ℝ) - ⟪e₁, xc⟫)) +
          Real.sin θ * (⟪toE q₂ - e₂, pj⟫ - ((r₂ : ℝ) - ⟪e₂, xc⟫)) := by
        dsimp [w, c, y, pj]
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_sub_left,
          inner_sub_right, inner_sub_right]
        simp only [conj_trivial]
        ring
      rw [hdiff_eq]
      have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      have h1 : |⟪toE q₁ - e₁, pj⟫ - ((r₁ : ℝ) - ⟪e₁, xc⟫)| ≤ εq * Pmax + εq := by
        calc |⟪toE q₁ - e₁, pj⟫ - ((r₁ : ℝ) - ⟪e₁, xc⟫)|
            ≤ |⟪toE q₁ - e₁, pj⟫| + |(r₁ : ℝ) - ⟪e₁, xc⟫| := abs_sub _ _
          _ ≤ ‖toE q₁ - e₁‖ * ‖pj‖ + εq := by
              gcongr
              exact abs_real_inner_le_norm _ _
          _ ≤ εq * Pmax + εq := by gcongr
      have h2 : |⟪toE q₂ - e₂, pj⟫ - ((r₂ : ℝ) - ⟪e₂, xc⟫)| ≤ εq * Pmax + εq := by
        calc |⟪toE q₂ - e₂, pj⟫ - ((r₂ : ℝ) - ⟪e₂, xc⟫)|
            ≤ |⟪toE q₂ - e₂, pj⟫| + |(r₂ : ℝ) - ⟪e₂, xc⟫| := abs_sub _ _
          _ ≤ ‖toE q₂ - e₂‖ * ‖pj‖ + εq := by
              gcongr
              exact abs_real_inner_le_norm _ _
          _ ≤ εq * Pmax + εq := by gcongr
      have hP1 : 1 ≤ Pmax := by
        dsimp [Pmax]; linarith [norm_nonneg p₀, le_max_left ‖p₀‖ (max ‖p₁‖ ‖p₂‖)]
      have hεP : εq * Pmax ≤ δ₀ / 32 := by
        have hle : εq ≤ δ₀ / (32 * Pmax) := min_le_right _ _
        have hpos : 0 < 32 * Pmax := by positivity
        have := (le_div_iff₀ hpos).1 hle
        linarith
      calc |Real.cos θ * (⟪toE q₁ - e₁, pj⟫ - ((r₁ : ℝ) - ⟪e₁, xc⟫)) +
              Real.sin θ * (⟪toE q₂ - e₂, pj⟫ - ((r₂ : ℝ) - ⟪e₂, xc⟫))|
          ≤ |Real.cos θ| * |⟪toE q₁ - e₁, pj⟫ - ((r₁ : ℝ) - ⟪e₁, xc⟫)| +
              |Real.sin θ| * |⟪toE q₂ - e₂, pj⟫ - ((r₂ : ℝ) - ⟪e₂, xc⟫)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 * (εq * Pmax + εq) + 1 * (εq * Pmax + εq) := by gcongr
        _ ≤ 4 * (εq * Pmax) := by
            have hle : εq ≤ εq * Pmax := le_mul_of_one_le_right hεq_pos.le hP1
            linarith
        _ ≤ δ₀ / 8 := by linarith
    have hp_in : ∀ j : Fin 3, (match j with | 0 => p₀ | 1 => p₁ | 2 => p₂) ∈ Kseq (k + 1) := by
      intro j
      fin_cases j
      · exact Set.mem_iInter.1 hp₀ (k + 1)
      · exact Set.mem_iInter.1 hp₁ (k + 1)
      · exact Set.mem_iInter.1 hp₂ (k + 1)
    cases pos
    · obtain ⟨j, hj⟩ := (hquant θ).2
      have hse := hsep _ (hp_in j)
      simp only [Bool.false_eq_true, ↓reduceIte] at hse
      have he := (abs_le.1 (herr j)).1
      linarith
    · obtain ⟨j, hj⟩ := (hquant θ).1
      have hse := hsep _ (hp_in j)
      simp only [↓reduceIte] at hse
      have he := (abs_le.1 (herr j)).2
      linarith
  -- Deduce `Kinf ⊆ {x₀ + t • u | t : ℝ}` for some `x₀` and unit `u`.
  obtain ⟨x₀, hx₀⟩ := hKinf_ne
  have hex_u : ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ Kinf, (x - x₀) - ⟪u, x - x₀⟫ • u = 0 := by
    by_cases hall : ∀ x ∈ Kinf, x = x₀
    · refine ⟨EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0,
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.1 0, fun x hx ↦ ?_⟩
      rw [hall x hx, sub_self, inner_zero_right, zero_smul, sub_zero]
    · push Not at hall
      obtain ⟨x₁, hx₁, hne⟩ := hall
      have hv_pos : 0 < ‖x₁ - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      let u : E := ‖x₁ - x₀‖⁻¹ • (x₁ - x₀)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      refine ⟨u, hu, fun x hx ↦ ?_⟩
      have hdep := hno_tri x₀ x₁ x hx₀ hx₁ hx
      push Not at hdep
      obtain ⟨c₁, c₂, hcomb, hcne⟩ := hdep
      have hc₂_ne : c₂ ≠ 0 := by
        intro hc₂
        rw [hc₂, zero_smul, add_zero] at hcomb
        have hc₁ : c₁ = 0 := (smul_eq_zero.1 hcomb).resolve_right (sub_ne_zero.2 hne)
        exact hcne hc₁ hc₂
      have hx_eq : x - x₀ = (-(c₁ / c₂) * ‖x₁ - x₀‖) • u := by
        have h1 : x - x₀ = -(c₁ / c₂) • (x₁ - x₀) := by
          have h2 : c₂ • (x - x₀) = (-c₁) • (x₁ - x₀) := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hcomb
          have h3 := congrArg (fun z : E ↦ c₂⁻¹ • z) h2
          simp only [smul_smul, inv_mul_cancel₀ hc₂_ne, one_smul] at h3
          rw [h3, show -(c₁ / c₂) = c₂⁻¹ * -c₁ by ring]
        rw [h1]
        dsimp [u]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
      rw [hx_eq, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]
  obtain ⟨u, hu, hKinf_line⟩ := hex_u
  -- By compactness, some `Kseq k` lies inside the open `η`-tube around `{x₀ + t • u}`.
  let U : Set E := {x : E | ‖(x - x₀) - ⟪u, x - x₀⟫ • u‖ < η}
  have hU_open : IsOpen U :=
    isOpen_lt (by fun_prop) continuous_const
  have hKinf_sub_U : Kinf ⊆ U := fun x hx ↦ by
    change ‖(x - x₀) - ⟪u, x - x₀⟫ • u‖ < η
    rw [hKinf_line x hx, norm_zero]
    exact hη
  have hex_k : ∃ k : ℕ, Kseq k ⊆ U := by
    by_contra hall
    push Not at hall
    have hTne : ∀ k, (Kseq k \ U).Nonempty := fun k ↦ Set.not_subset.1 (hall k)
    have hTanti : Antitone fun k ↦ Kseq k \ U := fun i j hij ↦
      Set.sdiff_subset_sdiff_left (hKseq_anti hij)
    have hTsub : ∀ k, Kseq k \ U ⊆ K₀ := fun k ↦ Set.sdiff_subset.trans (hKseq_sub0 k)
    have hTcl : ∀ k, IsClosed (Kseq k \ U) := fun k ↦ (hKseq_good k).1.isClosed.sdiff hU_open
    obtain ⟨x, hx⟩ := hcantor (fun k ↦ Kseq k \ U) hTanti hTsub hTcl hTne
    have hxK : x ∈ Kinf := Set.mem_iInter.2 fun k ↦ (Set.mem_iInter.1 hx k).1
    have hxU : x ∉ U := (Set.mem_iInter.1 hx 0).2
    exact hxU (hKinf_sub_U hxK)
  obtain ⟨k, hkU⟩ := hex_k
  exact ⟨Kseq k, x₀, u, hKseq_sub0 k, (hKseq_good k).1, (hKseq_good k).2.1,
    (hKseq_good k).2.2.1, (hKseq_good k).2.2.2, hu, fun x hx ↦ hkU hx⟩

/-- Restricting a multilinear polynomial `multilinearEval c` to an affine line `t ↦ w₀ + t • u`
gives a univariate real polynomial of `natDegree ≤ d`. -/
theorem exists_line_poly {n d : ℕ} {c : Finset (Fin n) → ℝ} (hc : ∀ S, d < #S → c S = 0)
    (w₀ u : EuclideanSpace ℝ (Fin n)) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧
      ∀ t : ℝ, q.eval t = multilinearEval c (WithLp.ofLp (w₀ + t • u)) := by
  let q : ℝ[X] := ∑ S : Finset (Fin n),
    C (c S) * ∏ i ∈ S, (C (w₀ i) + C (u i) * X)
  refine ⟨q, ?_, fun t ↦ ?_⟩
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun S _ ↦ ?_⟩
    by_cases hS : #S ≤ d
    · refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_prod_le _ _).trans ?_
      calc ∑ i ∈ S, (C (w₀ i) + C (u i) * X).natDegree
          ≤ ∑ _i ∈ S, 1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact (natDegree_C_mul_le _ _).trans (by simp)
        _ = #S := by simp
        _ ≤ d := hS
    · have h0 : c S = 0 := hc S (Nat.lt_of_not_ge hS)
      simp [h0]
  · change evalRingHom t q = _
    simp only [q, map_sum, map_mul, map_prod, map_add, coe_evalRingHom, eval_C, eval_X,
      multilinearEval_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [mul_comm]

end Localization

end Papers.toc_v010a002
