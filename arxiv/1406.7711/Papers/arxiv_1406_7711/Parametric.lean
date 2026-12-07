module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henryk Zähle, "A definition of qualitative
   robustness for general point estimators, and examples", arXiv:1406.7711,
   https://arxiv.org/abs/1406.7711. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_7711.Criteria
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.Probability.Density
import TauCeti.Probability.Quantile

/-!
# Estimators in Dominated Parametric Statistical Models

This module formalizes the general dominated parametric theory of Subsection 3.2
(`main.tex` L698–795) of Henryk Zähle, *"A definition of qualitative robustness for general point
estimators, and examples"* (`arXiv:1406.7711v3`).
Concrete Bernoulli, Poisson, exponential, and normal MLE examples (Examples 3.14 and 3.17) are
formalized in `Papers.«arxiv-1406.7711».ParametricExamples`.

## Main declarations

- `levyProkhorovDist_withDensity_le_of_integral_abs_sub_le`,
  `parametric_finiteSample_robust_of_metrizes`, `parametric_finiteSample_robust`
- `integral_abs_prod_sub_prod_le`, `iid_l1_density_continuity`,
  `parametric_iid_finiteSample_robust`, `l1_continuous_of_continuousOn_density`
- `fisherInfoParam`, `IsCramerRaoEfficient`, `cramerRao_ineq`, `fisherInfoParam_pi_eq_mul`,
  `parametric_asymptotic_robust`, `parametric_iid_asymptotic_robust`
- `IsExponentialModel`, `isCramerRaoEfficient_of_isExponentialModel`,
  `exists_ae_exponentialModel_of_isCramerRaoEfficient`,
  `wassersteinEDist_one_map_eq_of_isCramerRaoEfficient`,
  `parametric_cramerRao_qualitative_robust`, `parametric_cramerRao_asymptotic_robust`

## Source correspondence

From `main.tex` (`arXiv:1406.7711v3`, Subsection 3.2):
- Theorem 3.13 (L709–735):
  `levyProkhorovDist_withDensity_le_of_integral_abs_sub_le`,
  `parametric_finiteSample_robust_of_metrizes`, `parametric_finiteSample_robust`.
- Example 3.14 (L738–742):
  `integral_abs_prod_sub_prod_le`, `iid_l1_density_continuity`,
  `parametric_iid_finiteSample_robust`, `l1_continuous_of_continuousOn_density`.
- Eq. (21) and Eq. (22) (L749–766):
  `fisherInfoParam`, `IsCramerRaoEfficient`, `cramerRao_ineq`, `fisherInfoParam_pi_eq_mul`.
- Theorem 3.15 (L755–785):
  `parametric_asymptotic_robust`, `parametric_iid_asymptotic_robust`,
  `parametric_cramerRao_qualitative_robust`, `parametric_cramerRao_asymptotic_robust`.
- Remark 3.16 (L788–795):
  `IsExponentialModel`, `isCramerRaoEfficient_of_isExponentialModel`,
  `exists_ae_exponentialModel_of_isCramerRaoEfficient`.

## Formalization Notes

- Proof of Theorem 3.15 (`main.tex` L755–785): L784 invokes the i.i.d. scaling
  $I_n(\cdot) = n I_1(\cdot)$ without including an i.i.d. or scaling hypothesis among conditions
  (i)–(viii). `parametric_asymptotic_robust` and `parametric_iid_asymptotic_robust` follow that
  variance-scaling proof explicitly (omitting the redundant positivity hypothesis on
  `fisherInfoParam`). Nevertheless, Wijsman's necessity theorem
  (`exists_ae_exponentialModel_of_isCramerRaoEfficient`) plus monotone likelihood ratio stochastic
  dominance yields `wassersteinEDist_one_map_eq_of_isCramerRaoEfficient`, proving both full
  qualitative robustness (`parametric_cramerRao_qualitative_robust`) and asymptotic robustness
  (`parametric_cramerRao_asymptotic_robust`) for general non-i.i.d. models under (i)–(vii) alone,
  without $I_n = n I_1$ or condition (viii).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

/-! ### Section 1: Finite-sample robustness in dominated parametric models -/

/-- The Lévy–Prokhorov distance between two probability measures given by nonnegative densities
`f₁, f₂` with respect to a common measure `μ` is bounded above by the `L¹(μ)` distance
`∫ x, |f₁ x - f₂ x| ∂μ`. -/
theorem levyProkhorovDist_withDensity_le_of_integral_abs_sub_le {α : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ ν₁ ν₂ : Measure α} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {f₁ f₂ : α → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hf₁_meas : AEMeasurable f₁ μ) (hf₂_meas : AEMeasurable f₂ μ)
    (hf₁_nn : 0 ≤ᵐ[μ] f₁) (hf₂_nn : 0 ≤ᵐ[μ] f₂)
    (hν₁ : ν₁ = μ.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hν₂ : ν₂ = μ.withDensity (fun x ↦ ENNReal.ofReal (f₂ x)))
    (hl1 : ∫ x, |f₁ x - f₂ x| ∂μ ≤ ε) :
    levyProkhorovDist ν₁ ν₂ ≤ ε := by
  have hf₁_int := TauCeti.Probability.integrable_of_eq_withDensity hν₁ hf₁_meas hf₁_nn
  have hf₂_int := TauCeti.Probability.integrable_of_eq_withDensity hν₂ hf₂_meas hf₂_nn
  refine levyProkhorovDist_le_of_forall_le ν₁ ν₂ hε fun r B hr hB ↦ ?_
  have hpt : ∀ x, ENNReal.ofReal (f₁ x) ≤
      ENNReal.ofReal (f₂ x) + ENNReal.ofReal |f₁ x - f₂ x| := fun x ↦
    (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (f₁ x - f₂ x)])).trans ENNReal.ofReal_add_le
  have hlint_diff : ∫⁻ x, ENNReal.ofReal |f₁ x - f₂ x| ∂μ =
      ENNReal.ofReal (∫ x, |f₁ x - f₂ x| ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hf₁_int.sub hf₂_int).abs
      (.of_forall fun _ ↦ abs_nonneg _)).symm
  calc ν₁ B
      = ∫⁻ x in B, ENNReal.ofReal (f₁ x) ∂μ := by rw [hν₁, withDensity_apply _ hB]
    _ ≤ ∫⁻ x in B, (ENNReal.ofReal (f₂ x) + ENNReal.ofReal |f₁ x - f₂ x|) ∂μ :=
        lintegral_mono hpt
    _ = (∫⁻ x in B, ENNReal.ofReal (f₂ x) ∂μ) +
          ∫⁻ x in B, ENNReal.ofReal |f₁ x - f₂ x| ∂μ :=
        lintegral_add_left' hf₂_meas.ennreal_ofReal.restrict _
    _ ≤ ν₂ B + ∫⁻ x, ENNReal.ofReal |f₁ x - f₂ x| ∂μ := by
        rw [hν₂, withDensity_apply _ hB]
        exact add_le_add le_rfl (setLIntegral_le_lintegral B _)
    _ = ν₂ B + ENNReal.ofReal (∫ x, |f₁ x - f₂ x| ∂μ) := by rw [hlint_diff]
    _ ≤ ν₂ (thickening r B) + ENNReal.ofReal r :=
        add_le_add (measure_mono (self_subset_thickening (lt_of_le_of_lt hε hr) B))
          (ENNReal.ofReal_le_ofReal (hl1.trans hr.le))

/-- Finite-sample `(dΘ, ρ)`-robustness in a dominated parametric model for any metric `ρ`
metrizing the weak topology on `ProbabilityMeasure Γ`, when each `n`-sample estimator `t_hat n` is
continuous and the `n`-sample densities are `L¹(μ_n n)`-continuous on `Θ₀`. -/
theorem parametric_finiteSample_robust_of_metrizes {Θ E Γ : Type*}
    [PseudoMetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {dΘ : Θ → Θ → ℝ} {ρ : ProbabilityMeasure Γ → ProbabilityMeasure Γ → ℝ}
    {P : Θ → ProbabilityMeasure (ℕ → E)} {T_hat : ℕ → (ℕ → E) → Γ}
    {t_hat : ∀ n, (Fin n → E) → Γ} {μ_n : ∀ n, Measure (Fin n → E)}
    {L_n : ∀ n, (Fin n → E) → Θ → ℝ} {Θ₀ : Set Θ}
    (hρ : Topology.MetrizesTopology ρ)
    (hL_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (fun x ↦ L_n n x θ) (μ_n n))
    (hL_nn : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, 0 ≤ᵐ[μ_n n] fun x ↦ L_n n x θ)
    (hdom : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀,
      (P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i) =
        (μ_n n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x θ)))
    (hT_hat : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (fun i : Fin n ↦ x i))
    (ht_cont : ∀ n, 1 ≤ n → Continuous (t_hat n))
    (hL_cont : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ n, 1 ≤ n → ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
      ∫ x, |L_n n x θ₁ - L_n n x θ₂| ∂(μ_n n) ≤ ε) :
    IsFiniteSampleRobust dΘ ρ P T_hat Θ₀ := by
  have hproj_eq : ∀ n, (fun x : ℕ → E ↦ fun i : Fin n ↦ x i) =
      TauCeti.Probability.prefixProj E n := fun n ↦ by
    ext x i; exact (TauCeti.Probability.prefixProj_apply n x i).symm
  refine isFiniteSampleRobust_of_prefixProj_continuous hρ ht_cont
    (fun n hn x ↦ by rw [← hproj_eq n]; exact hT_hat n hn x) ?_
  intro n hn θ₁ hθ₁ ε hε
  obtain ⟨δ, hδ, hδL⟩ := hL_cont θ₁ hθ₁ ε hε n hn
  refine ⟨δ, hδ, fun θ₂ hθ₂ hle ↦ levyProkhorovDist_withDensity_le_of_integral_abs_sub_le hε.le
    (hL_meas n hn θ₁ hθ₁) (hL_meas n hn θ₂ hθ₂) (hL_nn n hn θ₁ hθ₁) (hL_nn n hn θ₂ hθ₂) ?_ ?_
    (hδL θ₂ hθ₂ hle)⟩
  · rw [ProbabilityMeasure.toMeasure_map, ← hproj_eq n, hdom n hn θ₁ hθ₁]
  · rw [ProbabilityMeasure.toMeasure_map, ← hproj_eq n, hdom n hn θ₂ hθ₂]

/-- Finite-sample `(dΘ, prohorovDist)`-robustness criterion in a dominated parametric statistical
model from continuity of finite-sample maps `t_hat n` and `L¹`-continuity of the finite-sample
densities `L_n`. -/
theorem parametric_finiteSample_robust {Θ E Γ : Type*}
    [PseudoMetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Γ] [SeparableSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {dΘ : Θ → Θ → ℝ} {P : Θ → ProbabilityMeasure (ℕ → E)} {T_hat : ℕ → (ℕ → E) → Γ}
    {t_hat : ∀ n, (Fin n → E) → Γ} {μ_n : ∀ n, Measure (Fin n → E)}
    {L_n : ∀ n, (Fin n → E) → Θ → ℝ} {Θ₀ : Set Θ}
    (hL_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (fun x ↦ L_n n x θ) (μ_n n))
    (hL_nn : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, 0 ≤ᵐ[μ_n n] fun x ↦ L_n n x θ)
    (hdom : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀,
      (P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i) =
        (μ_n n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x θ)))
    (hT_hat : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (fun i : Fin n ↦ x i))
    (ht_cont : ∀ n, 1 ≤ n → Continuous (t_hat n))
    (hL_cont : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ n, 1 ≤ n → ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
      ∫ x, |L_n n x θ₁ - L_n n x θ₂| ∂(μ_n n) ≤ ε) :
    IsFiniteSampleRobust dΘ prohorovDist P T_hat Θ₀ :=
  parametric_finiteSample_robust_of_metrizes metrizesTopology_prohorovDist
    hL_meas hL_nn hdom hT_hat ht_cont hL_cont

/-! ### Section 2: Product-density telescoping and Scheffé $L^1$-continuity -/

private lemma abs_prod_sub_prod_le_sum {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |∏ i : Fin n, a i - ∏ i : Fin n, b i| ≤
      ∑ j : Fin n, ∏ i : Fin n,
        (if i < j then a i else if i = j then |a i - b i| else b i) := by
  let s : ℕ → ℝ := fun k ↦ ∏ i : Fin n, if (i : ℕ) < k then a i else b i
  have hsn : s n = ∏ i : Fin n, a i :=
    Finset.prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
  have hstep : ∀ j : Fin n, s ((j : ℕ) + 1) - s (j : ℕ) =
      (a j - b j) * ∏ i ∈ Finset.univ.erase j, if i < j then a i else b i := fun j ↦ by
    have h1 : s ((j : ℕ) + 1) =
        a j * ∏ i ∈ Finset.univ.erase j, if i < j then a i else b i := by
      dsimp only [s]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun i hi ↦ ?_)
      have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      have hiff : ((i : ℕ) < (j : ℕ) + 1) ↔ (i < j) := by rw [Fin.lt_def]; omega
      simp [hiff]
    have h2 : s (j : ℕ) =
        b j * ∏ i ∈ Finset.univ.erase j, if i < j then a i else b i := by
      dsimp only [s]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp
    rw [h1, h2, sub_mul]
  have htel : ∏ i : Fin n, a i - ∏ i : Fin n, b i =
      ∑ j : Fin n, (s ((j : ℕ) + 1) - s (j : ℕ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ s (k + 1) - s k) n,
      Finset.sum_range_sub s n, hsn]; simp [s]
  rw [htel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j, if i < j then a i else b i :=
    Finset.prod_nonneg fun i _ ↦ by split_ifs <;> [exact ha i; exact hb i]
  rw [hstep j, abs_mul, abs_of_nonneg hprod_nn, ← Finset.mul_prod_erase Finset.univ
    (fun i : Fin n ↦ if i < j then a i else if i = j then |a i - b i| else b i)
    (Finset.mem_univ j)]
  exact le_of_eq (congrArg₂ (· * ·) (by simp)
    (Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]))

/-- A nonnegative Radon–Nikodym density of a probability measure integrates to `1`. -/
lemma integral_density_eq_one {E : Type*} [MeasurableSpace E] {μ₁ : Measure E}
    {P₁ : ProbabilityMeasure E} {f : E → ℝ} (hf_meas : AEMeasurable f μ₁)
    (hf_nn : ∀ x, 0 ≤ f x)
    (hdom : (P₁ : Measure E) = μ₁.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    ∫ x, f x ∂μ₁ = 1 := by
  have h1 : (P₁ : Measure E).real Set.univ = 1 := by simp [Measure.real]
  rw [hdom, TauCeti.Probability.measureReal_withDensity_ofReal (.of_forall hf_nn)
    MeasurableSet.univ hf_meas.restrict, setIntegral_univ] at h1
  exact h1

/-- For two single-observation probability densities `f, g` with respect to a σ-finite measure
`μ₁`, the `L¹` distance between the `n`-fold product densities `∏ i, f (x i)` and `∏ i, g (x i)`
with respect to `Measure.pi (fun _ : Fin n ↦ μ₁)` is at most `n * ∫ y, |f y - g y| ∂μ₁`. -/
theorem integral_abs_prod_sub_prod_le {E : Type*} [MeasurableSpace E]
    (μ₁ : Measure E) [SigmaFinite μ₁] {P₁ P₂ : ProbabilityMeasure E} {f g : E → ℝ}
    (hf_meas : AEMeasurable f μ₁) (hg_meas : AEMeasurable g μ₁)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_dom : (P₁ : Measure E) = μ₁.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hg_dom : (P₂ : Measure E) = μ₁.withDensity (fun x ↦ ENNReal.ofReal (g x))) (n : ℕ) :
    ∫ x : Fin n → E, |∏ i : Fin n, f (x i) - ∏ i : Fin n, g (x i)|
        ∂(Measure.pi fun _ : Fin n ↦ μ₁) ≤
      (n : ℝ) * ∫ y, |f y - g y| ∂μ₁ := by
  have hf_int := TauCeti.Probability.integrable_of_eq_withDensity hf_dom hf_meas (.of_forall hf_nn)
  have hg_int := TauCeti.Probability.integrable_of_eq_withDensity hg_dom hg_meas (.of_forall hg_nn)
  have hfg_int : Integrable (fun y ↦ |f y - g y|) μ₁ := (hf_int.sub hg_int).abs
  have hf_one := integral_density_eq_one hf_meas hf_nn hf_dom
  have hg_one := integral_density_eq_one hg_meas hg_nn hg_dom
  let μn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ₁
  let h : Fin n → Fin n → E → ℝ := fun j i y ↦
    if i < j then f y else if i = j then |f y - g y| else g y
  have hprod_int : ∀ (φ : Fin n → E → ℝ), (∀ i y, 0 ≤ φ i y) → (∀ i, Integrable (φ i) μ₁) →
      Integrable (fun x : Fin n → E ↦ ∏ i : Fin n, φ i (x i)) μn := fun φ hφ_nn hφ_int ↦ by
    refine ⟨Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
      (hφ_int i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ μ₁) i), ?_⟩
    have hnorm : ∀ x : Fin n → E, ‖∏ i : Fin n, φ i (x i)‖ₑ =
        ∏ i : Fin n, ENNReal.ofReal (φ i (x i)) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun i _ ↦ hφ_nn i (x i)),
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hφ_nn i (x i)]
    rw [HasFiniteIntegral]; simp_rw [hnorm]
    rw [TauCeti.lintegral_fintype_prod_eq_prod₀ (fun _ : Fin n ↦ μ₁)
      (fun i ↦ (hφ_int i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    exact ENNReal.prod_lt_top fun i _ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hφ_int i) (.of_forall (hφ_nn i))]
      exact ENNReal.ofReal_lt_top
  have hterm_int : ∀ j : Fin n, Integrable (fun x : Fin n → E ↦ ∏ i : Fin n, h j i (x i)) μn :=
    fun j ↦ hprod_int (h j) (fun i y ↦ by
      dsimp only [h]; split_ifs <;> [exact hf_nn y; exact abs_nonneg _; exact hg_nn y])
      (fun i ↦ by dsimp only [h]; split_ifs <;> assumption)
  have hlhs_int : Integrable (fun x : Fin n → E ↦ |∏ i : Fin n, f (x i) - ∏ i : Fin n, g (x i)|)
      μn := ((hprod_int (fun _ ↦ f) (fun _ ↦ hf_nn) (fun _ ↦ hf_int)).sub
        (hprod_int (fun _ ↦ g) (fun _ ↦ hg_nn) (fun _ ↦ hg_int))).abs
  calc ∫ x : Fin n → E, |∏ i : Fin n, f (x i) - ∏ i : Fin n, g (x i)| ∂μn
      ≤ ∫ x : Fin n → E, (∑ j : Fin n, ∏ i : Fin n, h j i (x i)) ∂μn :=
        integral_mono hlhs_int (integrable_finsetSum Finset.univ fun j _ ↦ hterm_int j) fun x ↦
          abs_prod_sub_prod_le_sum (fun i ↦ hf_nn (x i)) (fun i ↦ hg_nn (x i))
    _ = ∑ j : Fin n, ∫ x : Fin n → E, (∏ i : Fin n, h j i (x i)) ∂μn :=
        integral_finsetSum Finset.univ fun j _ ↦ hterm_int j
    _ = ∑ j : Fin n, ∫ y, |f y - g y| ∂μ₁ := Finset.sum_congr rfl fun j _ ↦ by
        rw [MeasureTheory.integral_fintype_prod_eq_prod (h j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have herase : ∏ i ∈ Finset.univ.erase j, ∫ y, h j i y ∂μ₁ = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            simp only [h, Finset.ne_of_mem_erase hi, ↓reduceIte]; split_ifs <;> assumption
        rw [show ∫ y, h j j y ∂μ₁ = ∫ y, |f y - g y| ∂μ₁ by simp [h], herase, mul_one]
    _ = (n : ℝ) * ∫ y, |f y - g y| ∂μ₁ := by simp [nsmul_eq_mul]

/-- Single-observation `L¹(μ₁)`-continuity of a dominated density family implies `L¹`-continuity
of the `n`-fold product densities for every sample size `n ≥ 1`. -/
theorem iid_l1_density_continuity {Θ E : Type*} [MeasurableSpace E]
    {dΘ : Θ → Θ → ℝ} {μ₁ : Measure E} [SigmaFinite μ₁]
    {P₁ : Θ → ProbabilityMeasure E} {L₁ : E → Θ → ℝ} {Θ₀ : Set Θ}
    (hL₁_meas : ∀ θ ∈ Θ₀, AEMeasurable (fun x ↦ L₁ x θ) μ₁)
    (hL₁_nn : ∀ x, ∀ θ ∈ Θ₀, 0 ≤ L₁ x θ)
    (hdom₁ : ∀ θ ∈ Θ₀,
      (P₁ θ : Measure E) = μ₁.withDensity (fun x ↦ ENNReal.ofReal (L₁ x θ)))
    (hL₁_cont : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
      ∫ y, |L₁ y θ₁ - L₁ y θ₂| ∂μ₁ ≤ ε) :
    ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∀ n : ℕ, 1 ≤ n → ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
      ∫ x : Fin n → E, |∏ i : Fin n, L₁ (x i) θ₁ - ∏ i : Fin n, L₁ (x i) θ₂|
        ∂(Measure.pi fun _ : Fin n ↦ μ₁) ≤ ε := by
  intro θ₁ hθ₁ ε hε n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨δ, hδ, hδ₁⟩ := hL₁_cont θ₁ hθ₁ (ε / (n : ℝ)) (div_pos hε hn_pos)
  refine ⟨δ, hδ, fun θ₂ hθ₂ hle ↦ ?_⟩
  exact (integral_abs_prod_sub_prod_le μ₁ (hL₁_meas θ₁ hθ₁) (hL₁_meas θ₂ hθ₂)
    (fun x ↦ hL₁_nn x θ₁ hθ₁) (fun x ↦ hL₁_nn x θ₂ hθ₂) (hdom₁ θ₁ hθ₁) (hdom₁ θ₂ hθ₂) n).trans
    ((mul_le_mul_of_nonneg_left (hδ₁ θ₂ hθ₂ hle) hn_pos.le).trans_eq
      (mul_div_cancel₀ ε hn_pos.ne'))

/-- Finite-sample `(dΘ, prohorovDist)`-robustness in an i.i.d. dominated parametric model
`P θ = (P₁ θ)^{⊗ ℕ}` from continuity of each `t_hat n` and single-observation `L¹(μ₁)`-continuity
of `θ ↦ L₁ · θ`. -/
theorem parametric_iid_finiteSample_robust {Θ E Γ : Type*}
    [PseudoMetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace Γ] [SeparableSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    {dΘ : Θ → Θ → ℝ} {μ₁ : Measure E} [SigmaFinite μ₁]
    {P₁ : Θ → ProbabilityMeasure E} {P : Θ → ProbabilityMeasure (ℕ → E)}
    {T_hat : ℕ → (ℕ → E) → Γ} {t_hat : ∀ n, (Fin n → E) → Γ}
    {L₁ : E → Θ → ℝ} {Θ₀ : Set Θ}
    (hP : ∀ θ ∈ Θ₀, (P θ : Measure (ℕ → E)) =
      Measure.infinitePi (fun _ : ℕ ↦ (P₁ θ : Measure E)))
    (hL₁_meas : ∀ θ ∈ Θ₀, AEMeasurable (fun x ↦ L₁ x θ) μ₁)
    (hL₁_nn : ∀ x, ∀ θ ∈ Θ₀, 0 ≤ L₁ x θ)
    (hdom₁ : ∀ θ ∈ Θ₀,
      (P₁ θ : Measure E) = μ₁.withDensity (fun x ↦ ENNReal.ofReal (L₁ x θ)))
    (hT_hat : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (fun i : Fin n ↦ x i))
    (ht_cont : ∀ n, 1 ≤ n → Continuous (t_hat n))
    (hL₁_cont : ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dΘ θ₁ θ₂ ≤ δ →
      ∫ y, |L₁ y θ₁ - L₁ y θ₂| ∂μ₁ ≤ ε) :
    IsFiniteSampleRobust dΘ prohorovDist P T_hat Θ₀ := by
  refine parametric_finiteSample_robust
    (μ_n := fun n ↦ Measure.pi fun _ : Fin n ↦ μ₁)
    (L_n := fun n x θ ↦ ∏ i : Fin n, L₁ (x i) θ)
    (fun n _ θ hθ ↦ Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
      (hL₁_meas θ hθ).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ μ₁) i))
    (fun n _ θ hθ ↦ .of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hL₁_nn (x i) θ hθ)
    (fun n _ θ hθ ↦ by
      rw [hP θ hθ, TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (P₁ θ) n]
      have hsf : SigmaFinite (μ₁.withDensity fun x ↦ ENNReal.ofReal (L₁ x θ)) := by
        rw [← hdom₁ θ hθ]; infer_instance
      have hpi := @TauCeti.pi_withDensity₀ (Fin n) _ (fun _ ↦ E) (fun _ ↦ inferInstance)
        (fun _ ↦ μ₁) (fun _ ↦ inferInstance) (fun _ x ↦ ENNReal.ofReal (L₁ x θ))
        (fun _ ↦ (hL₁_meas θ hθ).ennreal_ofReal) (fun _ ↦ hsf)
      simp_rw [← hdom₁ θ hθ] at hpi
      rw [hpi]
      exact withDensity_congr_ae (.of_forall fun x ↦
        (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hL₁_nn (x i) θ hθ).symm))
    hT_hat ht_cont (iid_l1_density_continuity hL₁_meas hL₁_nn hdom₁ hL₁_cont)

/-- Scheffé's lemma for parametric densities: pointwise continuity of probability densities
`θ ↦ L₁ x θ` on `Θ₀` implies `L¹(μ₁)`-continuity on `Θ₀`. -/
lemma l1_continuous_of_continuousOn_density {E : Type*} [MeasurableSpace E]
    {μ₁ : Measure E} {P₁ : ℝ → ProbabilityMeasure E} {L₁ : E → ℝ → ℝ} {Θ₀ : Set ℝ}
    (hL₁_meas : ∀ θ ∈ Θ₀, AEMeasurable (fun x ↦ L₁ x θ) μ₁)
    (hL₁_nn : ∀ x, ∀ θ ∈ Θ₀, 0 ≤ L₁ x θ)
    (hdom₁ : ∀ θ ∈ Θ₀,
      (P₁ θ : Measure E) = μ₁.withDensity (fun x ↦ ENNReal.ofReal (L₁ x θ)))
    (hcont : ∀ x, ContinuousOn (fun θ ↦ L₁ x θ) Θ₀) :
    ∀ θ₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dist θ₁ θ₂ ≤ δ →
      ∫ y, |L₁ y θ₁ - L₁ y θ₂| ∂μ₁ ≤ ε := by
  intro θ₁ hθ₁ ε hε
  have hf₁_int := TauCeti.Probability.integrable_of_eq_withDensity (hdom₁ θ₁ hθ₁)
    (hL₁_meas θ₁ hθ₁) (.of_forall fun y ↦ hL₁_nn y θ₁ hθ₁)
  have hf_one : ∀ θ ∈ Θ₀, ∫ y, L₁ y θ ∂μ₁ = 1 := fun θ hθ ↦
    integral_density_eq_one (hL₁_meas θ hθ) (fun y ↦ hL₁_nn y θ hθ) (hdom₁ θ hθ)
  let F : ℝ → E → ℝ := fun θ₂ y ↦ max (L₁ y θ₁ - L₁ y θ₂) 0
  have hF_meas : ∀ᶠ θ₂ in 𝓝[Θ₀] θ₁, AEStronglyMeasurable (F θ₂) μ₁ :=
    Eventually.mono self_mem_nhdsWithin fun θ₂ hθ₂ ↦ (hf₁_int.aestronglyMeasurable.sub
      (hL₁_meas θ₂ hθ₂).aestronglyMeasurable).sup aestronglyMeasurable_const
  have hF_bound : ∀ᶠ θ₂ in 𝓝[Θ₀] θ₁, ∀ᵐ y ∂μ₁, ‖F θ₂ y‖ ≤ L₁ y θ₁ :=
    Eventually.mono self_mem_nhdsWithin fun θ₂ hθ₂ ↦ .of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (hL₁_nn y θ₂ hθ₂)) (hL₁_nn y θ₁ hθ₁)
  have hF_lim : ∀ᵐ y ∂μ₁, Tendsto (fun θ₂ ↦ F θ₂ y) (𝓝[Θ₀] θ₁) (𝓝 0) := .of_forall fun y ↦ by
    have hsub : Tendsto (fun θ₂ ↦ L₁ y θ₁ - L₁ y θ₂) (𝓝[Θ₀] θ₁) (𝓝 (L₁ y θ₁ - L₁ y θ₁)) :=
      tendsto_const_nhds.sub (hcont y θ₁ hθ₁).tendsto
    simpa [F] using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
  have htend := tendsto_integral_filter_of_dominated_convergence (fun y ↦ L₁ y θ₁)
    hF_meas hF_bound hf₁_int hF_lim
  rw [integral_zero] at htend
  have hev : ∀ᶠ θ₂ in 𝓝[Θ₀] θ₁, ∫ y, F θ₂ y ∂μ₁ < ε / 2 := htend (Iio_mem_nhds (half_pos hε))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδF⟩ := hev
  refine ⟨δ / 2, half_pos hδ, fun θ₂ hθ₂ hle ↦ ?_⟩
  have hF_lt : ∫ y, F θ₂ y ∂μ₁ < ε / 2 :=
    hδF (by rw [dist_comm]; exact hle.trans_lt (half_lt_self hδ)) hθ₂
  have hf₂_int := TauCeti.Probability.integrable_of_eq_withDensity (hdom₁ θ₂ hθ₂)
    (hL₁_meas θ₂ hθ₂) (.of_forall fun y ↦ hL₁_nn y θ₂ hθ₂)
  have hpt : ∀ y, |L₁ y θ₁ - L₁ y θ₂| = 2 * F θ₂ y - (L₁ y θ₁ - L₁ y θ₂) := fun y ↦ by
    dsimp only [F]; by_cases h : 0 ≤ L₁ y θ₁ - L₁ y θ₂
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · push Not at h; rw [abs_of_neg h, max_eq_right h.le]; ring
  have hF_int : Integrable (F θ₂) μ₁ :=
    ⟨(hf₁_int.aestronglyMeasurable.sub hf₂_int.aestronglyMeasurable).sup
      aestronglyMeasurable_const, hf₁_int.hasFiniteIntegral.mono' <| .of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (hL₁_nn y θ₂ hθ₂)) (hL₁_nn y θ₁ hθ₁)⟩
  have hsub_int : Integrable (fun y ↦ L₁ y θ₁ - L₁ y θ₂) μ₁ := hf₁_int.sub hf₂_int
  have heq : ∫ y, |L₁ y θ₁ - L₁ y θ₂| ∂μ₁ = 2 * ∫ y, F θ₂ y ∂μ₁ := by
    simp_rw [hpt]
    rw [integral_sub (hF_int.const_mul 2) hsub_int, integral_const_mul,
      integral_sub hf₁_int hf₂_int, hf_one θ₁ hθ₁, hf_one θ₂ hθ₂, sub_self, sub_zero]
  linarith

/-! ### Section 3: Fisher information, Cramér–Rao inequality, and asymptotic robustness -/

/-- Parametric Fisher information `I(θ) = ∫ (∂_θ log L(x; θ))^2 L(x; θ) dμ(x)` of a density family
`L : α → ℝ → ℝ` with respect to a dominating measure `μ`. -/
def fisherInfoParam {α : Type*} [MeasurableSpace α] (μ : Measure α) (L : α → ℝ → ℝ)
    (θ : ℝ) : ℝ :=
  ∫ x, (deriv (fun t ↦ Real.log (L x t)) θ) ^ 2 * L x θ ∂μ

/-- Definitional expansion of `fisherInfoParam`. -/
lemma fisherInfoParam_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (L : α → ℝ → ℝ)
    (θ : ℝ) :
    fisherInfoParam μ L θ = ∫ x, (deriv (fun t ↦ Real.log (L x t)) θ) ^ 2 * L x θ ∂μ := by rfl

/-- An estimator `T_hat` is *Cramér–Rao efficient* for `T(θ)` under `P` and `(μ, L)` at `θ` if
`T_hat ∈ L²(P)` and `variance T_hat P = (deriv T θ) ^ 2 / fisherInfoParam μ L θ`. -/
def IsCramerRaoEfficient {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure α) (L : α → ℝ → ℝ) (P : Measure Ω) (T : ℝ → ℝ) (T_hat : Ω → ℝ)
    (θ : ℝ) : Prop :=
  MemLp T_hat 2 P ∧ variance T_hat P = (deriv T θ) ^ 2 / fisherInfoParam μ L θ

/-- Definitional expansion of `IsCramerRaoEfficient`. -/
lemma isCramerRaoEfficient_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure α) (L : α → ℝ → ℝ) (P : Measure Ω) (T : ℝ → ℝ) (T_hat : Ω → ℝ)
    (θ : ℝ) : IsCramerRaoEfficient μ L P T T_hat θ =
      (MemLp T_hat 2 P ∧ variance T_hat P = (deriv T θ) ^ 2 / fisherInfoParam μ L θ) := by rfl

/-- Characterization of `IsCramerRaoEfficient`. -/
@[simp, grind =]
lemma isCramerRaoEfficient_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure α} {L : α → ℝ → ℝ} {P : Measure Ω} {T : ℝ → ℝ} {T_hat : Ω → ℝ} {θ : ℝ} :
    IsCramerRaoEfficient μ L P T T_hat θ ↔
      MemLp T_hat 2 P ∧ variance T_hat P = (deriv T θ) ^ 2 / fisherInfoParam μ L θ := by rfl

private lemma deriv_log_eq_div {f : ℝ → ℝ} {θ : ℝ} (hpos : 0 < f θ)
    (hdiff : DifferentiableAt ℝ f θ) :
    deriv (fun t ↦ Real.log (f t)) θ = deriv f θ / f θ :=
  (hdiff.hasDerivAt.log hpos.ne').deriv

private lemma deriv_log_mul_self {f : ℝ → ℝ} {θ : ℝ} (hpos : 0 < f θ)
    (hdiff : DifferentiableAt ℝ f θ) :
    deriv (fun t ↦ Real.log (f t)) θ * f θ = deriv f θ := by
  rw [deriv_log_eq_div hpos hdiff, div_mul_cancel₀ _ hpos.ne']

private lemma measurable_deriv_density {α : Type*} [MeasurableSpace α] {L : α → ℝ → ℝ}
    {Θ : Set ℝ} {θ : ℝ} (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ)
    (hL_meas : ∀ t ∈ Θ, Measurable (fun x ↦ L x t))
    (hL_diff : ∀ x, DifferentiableAt ℝ (L x) θ) :
    Measurable (fun x ↦ deriv (L x) θ) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΘ_open θ hθ
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / r)
  let step : ℕ → ℝ := fun k ↦ ((k : ℝ) + (K : ℝ) + 1)⁻¹
  have hstep_pos : ∀ k, 0 < step k := fun k ↦ by positivity
  have hstep_mem : ∀ k, θ + step k ∈ Θ := fun k ↦ hball <| by
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (hstep_pos k).le]
    exact inv_lt_of_inv_lt₀ hr (by rw [← one_div]; linarith)
  have hstep_tend : Tendsto step atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (K : ℝ) + 1)))).congr fun k ↦ by simp [step, add_assoc])
      (.of_forall fun k ↦ (hstep_pos k).ne')
  refine measurable_of_tendsto_metrizable
    (f := fun k x ↦ (step k)⁻¹ * (L x (θ + step k) - L x θ))
    (fun k ↦ ((hL_meas _ (hstep_mem k)).sub (hL_meas θ hθ)).const_mul _) ?_
  rw [tendsto_pi_nhds]; intro x
  exact ((hasDerivAt_iff_tendsto_slope_zero.mp (hL_diff x).hasDerivAt).comp hstep_tend).congr
    fun k ↦ by simp [smul_eq_mul]

private lemma integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ν) (hg2 : Integrable (fun x ↦ g x ^ 2) ν) :
    Integrable (fun x ↦ f x * g x) ν := by
  refine ((hf2.add hg2).div_const 2).mono (hf.mul hg) (.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _
  have h2 : |f x * g x| ≤ (f x ^ 2 + g x ^ 2) / 2 := by
    rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]; linarith
  simp only [Pi.add_apply, Real.norm_eq_abs]; exact h2.trans (le_abs_self _)

private lemma cauchy_schwarz_sq_div_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ν) (hg2 : Integrable (fun x ↦ g x ^ 2) ν)
    (hg_pos : 0 < ∫ x, g x ^ 2 ∂ν) :
    (∫ x, f x * g x ∂ν) ^ 2 / (∫ x, g x ^ 2 ∂ν) ≤ ∫ x, f x ^ 2 ∂ν := by
  have hfg : Integrable (fun x ↦ f x * g x) ν := integrable_mul_of_integrable_sq hf hg hf2 hg2
  let c : ℝ := (∫ x, f x * g x ∂ν) / (∫ x, g x ^ 2 ∂ν)
  have hnn : 0 ≤ ∫ x, (f x ^ 2 - 2 * c * (f x * g x) + c ^ 2 * g x ^ 2) ∂ν :=
    integral_nonneg fun x ↦ by
      have : f x ^ 2 - 2 * c * (f x * g x) + c ^ 2 * g x ^ 2 = (f x - c * g x) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
  have h1 : Integrable (fun x ↦ f x ^ 2 - 2 * c * (f x * g x)) ν := hf2.sub (hfg.const_mul _)
  have h2 : Integrable (fun x ↦ 2 * c * (f x * g x)) ν := hfg.const_mul _
  have h3 : Integrable (fun x ↦ c ^ 2 * g x ^ 2) ν := hg2.const_mul _
  have hexp : ∫ x, (f x ^ 2 - 2 * c * (f x * g x) + c ^ 2 * g x ^ 2) ∂ν =
      (∫ x, f x ^ 2 ∂ν) - 2 * c * (∫ x, f x * g x ∂ν) + c ^ 2 * (∫ x, g x ^ 2 ∂ν) := by
    rw [integral_add h1 h3, integral_sub hf2 h2, integral_const_mul, integral_const_mul]
  rw [hexp] at hnn
  have hsub : (∫ x, f x * g x ∂ν) ^ 2 / (∫ x, g x ^ 2 ∂ν) =
      2 * c * (∫ x, f x * g x ∂ν) - c ^ 2 * (∫ x, g x ^ 2 ∂ν) := by
    dsimp only [c]; field_simp [hg_pos.ne']; ring
  linarith

private lemma deriv_integral_density_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L : α → ℝ → ℝ} {Θ : Set ℝ} {θ : ℝ}
    (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ)
    (hL_meas : ∀ t ∈ Θ, AEMeasurable (fun x ↦ L x t) μ)
    (hL_nn : ∀ x, ∀ t ∈ Θ, 0 ≤ L x t)
    (hP_one : ∀ t ∈ Θ, IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (L x t))))
    (hii : ∫ x, deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, L x t ∂μ) θ) :
    ∫ x, deriv (L x) θ ∂μ = 0 := by
  have hev : (fun t ↦ ∫ x, L x t ∂μ) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hΘ_open.mem_nhds hθ] with t ht
    let Pt : ProbabilityMeasure α := ⟨μ.withDensity (fun x ↦ ENNReal.ofReal (L x t)), hP_one t ht⟩
    exact integral_density_eq_one (P₁ := Pt) (hL_meas t ht) (fun x ↦ hL_nn x t ht) rfl
  rw [hii, hev.deriv_eq, deriv_const]

private lemma score_identities {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L : α → ℝ → ℝ} {P : Measure α}
    {Θ : Set ℝ} {θ : ℝ} (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ)
    (hL_meas : ∀ t ∈ Θ, Measurable (fun x ↦ L x t))
    (hL_pos : ∀ x, ∀ t ∈ Θ, 0 < L x t) (hL_diff : ∀ x, DifferentiableAt ℝ (L x) θ)
    (hdom : ∀ t ∈ Θ, IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (L x t))))
    (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (L x θ)))
    (hii : ∫ x, deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, L x t ∂μ) θ)
    (hI_int : Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L x t)) θ) ^ 2 * L x θ) μ) :
    let S : α → ℝ := fun x ↦ deriv (fun t ↦ Real.log (L x t)) θ
    Measurable S ∧ Integrable (fun x ↦ S x ^ 2) P ∧
      fisherInfoParam μ L θ = ∫ x, S x ^ 2 ∂P ∧ ∫ x, S x ∂P = 0 := by
  intro S
  have hS_meas : Measurable S := by
    rw [show S = fun x ↦ deriv (L x) θ / L x θ from
      funext fun x ↦ deriv_log_eq_div (hL_pos x θ hθ) (hL_diff x)]
    exact (measurable_deriv_density hΘ_open hθ hL_meas hL_diff).div (hL_meas θ hθ)
  have hS_sq_int : Integrable (fun x ↦ S x ^ 2) P := by
    rw [hP, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (hL_meas θ hθ).aemeasurable (.of_forall fun x ↦ (hL_pos x θ hθ).le)]
    simpa [S, smul_eq_mul, mul_comm] using hI_int
  have hI_eq : fisherInfoParam μ L θ = ∫ x, S x ^ 2 ∂P := by
    rw [fisherInfoParam_def, hP, TauCeti.Probability.integral_withDensity_ofReal
      (hL_meas θ hθ).aemeasurable (.of_forall fun x ↦ (hL_pos x θ hθ).le)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [S]; rw [smul_eq_mul, mul_comm])
  have hS_mean : ∫ x, S x ∂P = 0 := by
    rw [hP, TauCeti.Probability.integral_withDensity_ofReal
      (hL_meas θ hθ).aemeasurable (.of_forall fun x ↦ (hL_pos x θ hθ).le)]
    have hcongr : (fun x ↦ L x θ • S x) = fun x ↦ deriv (L x) θ := funext fun x ↦ by
      rw [smul_eq_mul, mul_comm, deriv_log_mul_self (hL_pos x θ hθ) (hL_diff x)]
    rw [hcongr]
    exact deriv_integral_density_zero hΘ_open hθ (fun t ht ↦ (hL_meas t ht).aemeasurable)
      (fun x t ht ↦ (hL_pos x t ht).le) hdom hii
  exact ⟨hS_meas, hS_sq_int, hI_eq, hS_mean⟩

private lemma estimator_score_cov {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L : α → ℝ → ℝ} {P : Measure α} [IsProbabilityMeasure P]
    {T : ℝ → ℝ} {t_hat : α → ℝ} {Θ : Set ℝ} {θ : ℝ}
    (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ)
    (hL_meas : ∀ t ∈ Θ, Measurable (fun x ↦ L x t))
    (hL_pos : ∀ x, ∀ t ∈ Θ, 0 < L x t) (hL_diff : ∀ x, DifferentiableAt ℝ (L x) θ)
    (hdom : ∀ t ∈ Θ, IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (L x t))))
    (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (L x θ)))
    (hii : ∫ x, deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, L x t ∂μ) θ)
    (hI_int : Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L x t)) θ) ^ 2 * L x θ) μ)
    (ht_mem : MemLp t_hat 2 P)
    (hunbiased : (fun t ↦ ∫ x, t_hat x * L x t ∂μ) =ᶠ[𝓝 θ] T)
    (hvi : ∫ x, t_hat x * deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, t_hat x * L x t ∂μ) θ) :
    ∫ x, t_hat x ∂P = T θ ∧
      ∫ x, (t_hat x - T θ) * deriv (fun t ↦ Real.log (L x t)) θ ∂P = deriv T θ := by
  let S : α → ℝ := fun x ↦ deriv (fun t ↦ Real.log (L x t)) θ
  obtain ⟨hS_meas, hS_sq_int, _, hS_mean⟩ :=
    score_identities hΘ_open hθ hL_meas hL_pos hL_diff hdom hP hii hI_int
  have hS_int : Integrable S P :=
    ((memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mpr hS_sq_int).integrable one_le_two
  have hcent_mem : MemLp (fun x ↦ t_hat x - T θ) 2 P := ht_mem.sub (memLp_const _)
  have hcent_sq : Integrable (fun x ↦ (t_hat x - T θ) ^ 2) P :=
    (memLp_two_iff_integrable_sq hcent_mem.aestronglyMeasurable).mp hcent_mem
  have hprod_int : Integrable (fun x ↦ (t_hat x - T θ) * S x) P :=
    integrable_mul_of_integrable_sq hcent_mem.aestronglyMeasurable hS_meas.aestronglyMeasurable
      hcent_sq hS_sq_int
  have hTS_int : Integrable (fun x ↦ t_hat x * S x) P := by
    have heq : (fun x ↦ t_hat x * S x) = fun x ↦ (t_hat x - T θ) * S x + T θ * S x :=
      funext fun x ↦ by ring
    rw [heq]; exact hprod_int.add (hS_int.const_mul _)
  have hmean_T : ∫ x, t_hat x ∂P = T θ := by
    rw [hP, TauCeti.Probability.integral_withDensity_ofReal
      (hL_meas θ hθ).aemeasurable (.of_forall fun x ↦ (hL_pos x θ hθ).le)]
    simp_rw [smul_eq_mul, mul_comm (L _ θ)]; exact hunbiased.eq_of_nhds
  have hcov : ∫ x, (t_hat x - T θ) * S x ∂P = deriv T θ := by
    have heq : (fun x ↦ (t_hat x - T θ) * S x) = fun x ↦ t_hat x * S x - T θ * S x :=
      funext fun x ↦ by ring
    have hTmul : Integrable (fun x ↦ T θ * S x) P := hS_int.const_mul _
    rw [heq, integral_sub hTS_int hTmul, integral_const_mul, hS_mean, mul_zero,
      sub_zero, hP, TauCeti.Probability.integral_withDensity_ofReal
        (hL_meas θ hθ).aemeasurable (.of_forall fun x ↦ (hL_pos x θ hθ).le)]
    have hcongr : (fun x ↦ L x θ • (t_hat x * S x)) = fun x ↦ t_hat x * deriv (L x) θ :=
      funext fun x ↦ by
        rw [smul_eq_mul, ← deriv_log_mul_self (hL_pos x θ hθ) (hL_diff x)]; ring
    rw [hcongr, hvi, hunbiased.deriv_eq]
  exact ⟨hmean_T, hcov⟩

/-- **Cramér–Rao–Fréchet information inequality** for a regular dominated statistical model on an
open parameter set `Θ ⊆ ℝ`. -/
theorem cramerRao_ineq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L : α → ℝ → ℝ} {P : Measure α} [IsProbabilityMeasure P]
    {T : ℝ → ℝ} {T_hat : α → ℝ} {Θ : Set ℝ} {θ : ℝ}
    (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ)
    (hL_meas : ∀ t ∈ Θ, Measurable (fun x ↦ L x t))
    (hL_pos : ∀ x, ∀ t ∈ Θ, 0 < L x t)
    (hL_diff : ∀ x, DifferentiableAt ℝ (L x) θ)
    (hdom : ∀ t ∈ Θ, IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (L x t))))
    (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (L x θ)))
    (hii : ∫ x, deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, L x t ∂μ) θ)
    (hI_int : Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L x t)) θ) ^ 2 * L x θ) μ)
    (hI_pos : 0 < fisherInfoParam μ L θ)
    (hT_hat_mem : MemLp T_hat 2 P)
    (hunbiased : (fun t ↦ ∫ x, T_hat x * L x t ∂μ) =ᶠ[𝓝 θ] T)
    (hvi : ∫ x, T_hat x * deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, T_hat x * L x t ∂μ) θ) :
    (deriv T θ) ^ 2 / fisherInfoParam μ L θ ≤ variance T_hat P := by
  let S : α → ℝ := fun x ↦ deriv (fun t ↦ Real.log (L x t)) θ
  obtain ⟨hS_meas, hS_sq_int, hI_eq, _⟩ :=
    score_identities hΘ_open hθ hL_meas hL_pos hL_diff hdom hP hii hI_int
  obtain ⟨hmean_T, hcov⟩ := estimator_score_cov hΘ_open hθ hL_meas hL_pos hL_diff hdom hP hii
    hI_int hT_hat_mem hunbiased hvi
  have hcent_mem : MemLp (fun x ↦ T_hat x - T θ) 2 P := hT_hat_mem.sub (memLp_const _)
  have hcent_sq : Integrable (fun x ↦ (T_hat x - T θ) ^ 2) P :=
    (memLp_two_iff_integrable_sq hcent_mem.aestronglyMeasurable).mp hcent_mem
  have hvar : variance T_hat P = ∫ x, (T_hat x - T θ) ^ 2 ∂P := by
    rw [variance_eq_integral hT_hat_mem.aestronglyMeasurable.aemeasurable, hmean_T]
  rw [hI_eq, hvar, ← hcov]
  exact cauchy_schwarz_sq_div_le hcent_mem.aestronglyMeasurable hS_meas.aestronglyMeasurable
    hcent_sq hS_sq_int (hI_eq ▸ hI_pos)

/-- **I.i.d. tensorization of Fisher information**: for product densities
`L_n x θ = ∏ i : Fin n, L₁ (x i) θ` with respect to `Measure.pi (fun _ : Fin n ↦ μ₁)`,
`fisherInfoParam (Measure.pi _) L_n θ = n * fisherInfoParam μ₁ L₁ θ`. -/
theorem fisherInfoParam_pi_eq_mul {E : Type*} [MeasurableSpace E]
    {μ₁ : Measure E} [SigmaFinite μ₁] {L₁ : E → ℝ → ℝ} {Θ : Set ℝ} {θ : ℝ}
    (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ)
    (hL₁_meas : ∀ t ∈ Θ, Measurable (fun x ↦ L₁ x t))
    (hL₁_pos : ∀ x, ∀ t ∈ Θ, 0 < L₁ x t)
    (hL₁_diff : ∀ x, DifferentiableAt ℝ (L₁ x) θ)
    (hdom₁ : ∀ t ∈ Θ, IsProbabilityMeasure (μ₁.withDensity (fun x ↦ ENNReal.ofReal (L₁ x t))))
    (hii : ∫ x, deriv (L₁ x) θ ∂μ₁ = deriv (fun t ↦ ∫ x, L₁ x t ∂μ₁) θ)
    (hI₁_int : Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L₁ x t)) θ) ^ 2 * L₁ x θ) μ₁)
    (n : ℕ) :
    fisherInfoParam (Measure.pi fun _ : Fin n ↦ μ₁) (fun x t ↦ ∏ i : Fin n, L₁ (x i) t) θ =
      (n : ℝ) * fisherInfoParam μ₁ L₁ θ := by
  let P₁ : ProbabilityMeasure E := ⟨μ₁.withDensity (fun x ↦ ENNReal.ofReal (L₁ x θ)), hdom₁ θ hθ⟩
  have hP₁_eq : (P₁ : Measure E) = μ₁.withDensity (fun x ↦ ENNReal.ofReal (L₁ x θ)) := rfl
  let μn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ₁
  let Pn : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ (P₁ : Measure E)
  let S₁ : E → ℝ := fun x ↦ deriv (fun t ↦ Real.log (L₁ x t)) θ
  obtain ⟨hS₁_meas, hS₁_sq, hI₁_int_eq, hS₁_mean⟩ :=
    score_identities hΘ_open hθ hL₁_meas hL₁_pos hL₁_diff hdom₁ hP₁_eq hii hI₁_int
  have hS₁_mem : MemLp S₁ 2 (P₁ : Measure E) :=
    (memLp_two_iff_integrable_sq hS₁_meas.aestronglyMeasurable).mpr hS₁_sq
  have hlog_deriv : ∀ x : Fin n → E,
      deriv (fun t ↦ Real.log (∏ i : Fin n, L₁ (x i) t)) θ = ∑ i : Fin n, S₁ (x i) := fun x ↦ by
    have hfin_eq : (fun t ↦ Real.log (∏ i : Fin n, L₁ (x i) t)) =ᶠ[𝓝 θ]
        ∑ i : Fin n, fun t ↦ Real.log (L₁ (x i) t) := by
      filter_upwards [hΘ_open.mem_nhds hθ] with t ht
      rw [Finset.sum_fn]
      exact Real.log_prod fun i _ ↦ (hL₁_pos (x i) t ht).ne'
    rw [hfin_eq.deriv_eq, deriv_sum]
    exact fun i _ ↦ ((hL₁_diff (x i)).hasDerivAt.log (hL₁_pos (x i) θ hθ).ne').differentiableAt
  have hPn_eq : Pn = μn.withDensity (fun x ↦ ENNReal.ofReal (∏ i : Fin n, L₁ (x i) θ)) := by
    change (Measure.pi fun _ : Fin n ↦ (P₁ : Measure E)) = _
    simp_rw [hP₁_eq]
    rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ μ₁) (fun _ ↦ (hL₁_meas θ hθ).ennreal_ofReal)]
    exact withDensity_congr_ae (.of_forall fun x ↦
      (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hL₁_pos (x i) θ hθ).le).symm)
  have hLn_meas : Measurable (fun x : Fin n → E ↦ ∏ i : Fin n, L₁ (x i) θ) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hL₁_meas θ hθ).comp (measurable_pi_apply i)
  have hLn_nn : ∀ x : Fin n → E, 0 ≤ ∏ i : Fin n, L₁ (x i) θ :=
    fun x ↦ Finset.prod_nonneg fun i _ ↦ (hL₁_pos (x i) θ hθ).le
  have hI₁_eq : fisherInfoParam μ₁ L₁ θ = variance S₁ (P₁ : Measure E) := by
    rw [variance_eq_integral hS₁_meas.aemeasurable, hS₁_mean, hI₁_int_eq]; simp
  have hlaw_i : ∀ i : Fin n, HasLaw (fun x : Fin n → E ↦ S₁ (x i))
      ((P₁ : Measure E).map S₁) Pn := fun i ↦
    ⟨(hS₁_meas.comp (measurable_pi_apply i)).aemeasurable, by
      have hmp : Pn.map (Function.eval i) = (P₁ : Measure E) :=
        (measurePreserving_eval (fun _ : Fin n ↦ (P₁ : Measure E)) i).map_eq
      rw [← hmp, Measure.map_map hS₁_meas (measurable_pi_apply i)]; rfl⟩
  have hcoord_mem : ∀ i : Fin n, MemLp (fun x : Fin n → E ↦ S₁ (x i)) 2 Pn := fun i ↦
    hS₁_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ (P₁ : Measure E)) i)
  have hindep : Pairwise fun i j : Fin n ↦
      IndepFun (fun x : Fin n → E ↦ S₁ (x i)) (fun x : Fin n → E ↦ S₁ (x j)) Pn :=
    fun _ _ hij ↦ (iIndepFun_pi (fun _ ↦ hS₁_meas.aemeasurable)).indepFun hij
  have hsum_meas : Measurable (fun x : Fin n → E ↦ ∑ i : Fin n, S₁ (x i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hS₁_meas.comp (measurable_pi_apply i)
  have hsum_mean : ∫ x : Fin n → E, (∑ i : Fin n, S₁ (x i)) ∂Pn = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hcoord_mem i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(hlaw_i i).integral_eq,
      integral_map hS₁_meas.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
    exact hS₁_mean
  have hvar_sum : variance (fun x : Fin n → E ↦ ∑ i : Fin n, S₁ (x i)) Pn =
      (n : ℝ) * variance S₁ (P₁ : Measure E) := by
    have hvs := IndepFun.variance_sum (s := Finset.univ)
      (X := fun (i : Fin n) (x : Fin n → E) ↦ S₁ (x i)) (fun i _ ↦ hcoord_mem i)
      (fun i _ j _ hij ↦ hindep hij)
    have hfn : (∑ i : Fin n, fun x : Fin n → E ↦ S₁ (x i)) =
        fun x : Fin n → E ↦ ∑ i : Fin n, S₁ (x i) := by ext x; simp
    rw [← hfn, hvs]
    have hvar_i : ∀ i : Fin n,
        variance (fun x : Fin n → E ↦ S₁ (x i)) Pn = variance S₁ (P₁ : Measure E) := fun i ↦ by
      rw [(hlaw_i i).variance_eq, variance_map aemeasurable_id hS₁_meas.aemeasurable]; rfl
    simp_rw [hvar_i]; simp
  rw [fisherInfoParam_def]; simp_rw [hlog_deriv]
  have hint_eq : ∫ x : Fin n → E, (∑ i : Fin n, S₁ (x i)) ^ 2 ∂Pn =
      ∫ x : Fin n → E, (∑ i : Fin n, S₁ (x i)) ^ 2 * ∏ i : Fin n, L₁ (x i) θ ∂μn := by
    rw [hPn_eq, TauCeti.Probability.integral_withDensity_ofReal
      hLn_meas.aemeasurable (.of_forall hLn_nn)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [← hint_eq, ← show variance (fun x : Fin n → E ↦ ∑ i : Fin n, S₁ (x i)) Pn =
      ∫ x : Fin n → E, (∑ i : Fin n, S₁ (x i)) ^ 2 ∂Pn by
    rw [variance_eq_integral hsum_meas.aemeasurable, hsum_mean]; simp, hvar_sum, hI₁_eq]

/-- **Asymptotic robustness of Cramér–Rao efficient unbiased estimators** under explicit
Fisher-information scaling `I_n(θ) = n * I₁(θ)` (Theorem 3.15, following the proof at `main.tex`
L784). -/
theorem parametric_asymptotic_robust {E : Type*} [MeasurableSpace E]
    {P : ℝ → ProbabilityMeasure (ℕ → E)} {T : ℝ → ℝ} {T_hat : ℕ → (ℕ → E) → ℝ}
    {t_hat : ∀ n, (Fin n → E) → ℝ} {μ_n : ∀ n, Measure (Fin n → E)}
    {L_n : ∀ n, (Fin n → E) → ℝ → ℝ} {Θ₀ : Set ℝ}
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT_hat_eq : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (fun i : Fin n ↦ x i))
    (hT_cont : ContinuousOn T Θ₀)
    (hunbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, ∫ x, T_hat n x ∂(P θ : Measure (ℕ → E)) = T θ)
    (heff : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀,
      IsCramerRaoEfficient (μ_n n) (L_n n)
        ((P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i)) T (t_hat n) θ)
    (hbdd : ∀ θ₁ ∈ Θ₀, ∃ δ > 0, ∃ M : ℝ, ∀ θ ∈ Θ₀, dist θ₁ θ ≤ δ →
      (deriv T θ) ^ 2 / fisherInfoParam (μ_n 1) (L_n 1) θ ≤ M)
    (hI_scale : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀,
      fisherInfoParam (μ_n n) (L_n n) θ = (n : ℝ) * fisherInfoParam (μ_n 1) (L_n 1) θ) :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ) prohorovDist P T_hat Θ₀ := by
  have hproj_eq : ∀ n, (fun x : ℕ → E ↦ fun i : Fin n ↦ x i) =
      TauCeti.Probability.prefixProj E n := fun n ↦ by
    ext x i; exact (TauCeti.Probability.prefixProj_apply n x i).symm
  have hmem : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, MemLp (T_hat n) 2 (P θ) := fun n hn θ hθ ↦ by
    rw [show T_hat n = (t_hat n) ∘ TauCeti.Probability.prefixProj E n from
      funext fun x ↦ by rw [← hproj_eq n]; exact hT_hat_eq n hn x]
    have heff_mem : MemLp (t_hat n) 2
        ((P θ : Measure (ℕ → E)).map (TauCeti.Probability.prefixProj E n)) := by
      rw [← hproj_eq n]; exact (heff n hn θ hθ).1
    exact heff_mem.comp_of_map (TauCeti.Probability.measurable_prefixProj n).aemeasurable
  have hT_cont' : ∀ θ₁ ∈ Θ₀, ∀ η > 0, ∃ δ > 0, ∀ θ₂ ∈ Θ₀, dist θ₁ θ₂ ≤ δ →
      dist (T θ₁) (T θ₂) ≤ η := fun θ₁ hθ₁ η hη ↦ by
    obtain ⟨δ, hδ, hδT⟩ := Metric.continuousOn_iff.mp hT_cont θ₁ hθ₁ η hη
    exact ⟨δ / 2, half_pos hδ, fun θ₂ hθ₂ hle ↦ by
      rw [dist_comm]
      exact (hδT θ₂ hθ₂ (by rw [dist_comm]; exact hle.trans_lt (half_lt_self hδ))).le⟩
  refine hampel_huber_asymptotic_of_variance_le_id (fun _ _ ↦ dist_self _)
    hT_hat_meas hT_cont' hmem hunbiased ?_
  intro θ₁ hθ₁ ε hε
  obtain ⟨δ, hδ, M, hM⟩ := hbdd θ₁ hθ₁
  have hMpos : 0 < max M 1 := lt_max_of_lt_right one_pos
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (div_pos hε hMpos)
  refine ⟨δ, hδ, n₀ + 1, Nat.le_add_left 1 n₀, fun θ₂ hθ₂ hle n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 n₀) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hvar_eq : variance (T_hat n) (P θ₂) =
      variance (t_hat n) ((P θ₂ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i)) := by
    have hcomp : T_hat n = (t_hat n) ∘ TauCeti.Probability.prefixProj E n :=
      funext fun x ↦ by rw [← hproj_eq n]; exact hT_hat_eq n hn1 x
    have hvar_map := (variance_map (by rw [← hproj_eq n]; exact
      (heff n hn1 θ₂ hθ₂).1.aestronglyMeasurable.aemeasurable)
      (TauCeti.Probability.measurable_prefixProj n).aemeasurable).symm
    rw [← hcomp] at hvar_map; simpa [hproj_eq n] using hvar_map
  rw [hvar_eq, (heff n hn1 θ₂ hθ₂).2, hI_scale n hn1 θ₂ hθ₂, mul_comm (n : ℝ), ← div_div]
  have hM2 : (deriv T θ₂) ^ 2 / fisherInfoParam (μ_n 1) (L_n 1) θ₂ ≤ max M 1 :=
    (hM θ₂ hθ₂ hle).trans (le_max_left M 1)
  have h1n : (1 : ℝ) / (n : ℝ) ≤ ε / max M 1 :=
    le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)) hn₀.le
  calc ((deriv T θ₂) ^ 2 / fisherInfoParam (μ_n 1) (L_n 1) θ₂) / (n : ℝ)
      ≤ max M 1 * (1 / (n : ℝ)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hM2 (by positivity)
    _ ≤ max M 1 * (ε / max M 1) := mul_le_mul_of_nonneg_left h1n (by positivity)
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- I.i.d. specialization of `parametric_asymptotic_robust`, automatically discharging the
Fisher-information scaling `I_n(θ) = n * I₁(θ)` via `fisherInfoParam_pi_eq_mul`. -/
theorem parametric_iid_asymptotic_robust {E : Type*} [MeasurableSpace E]
    {μ₁ : Measure E} [SigmaFinite μ₁] {P₁ : ℝ → ProbabilityMeasure E}
    {P : ℝ → ProbabilityMeasure (ℕ → E)} {T : ℝ → ℝ} {T_hat : ℕ → (ℕ → E) → ℝ}
    {t_hat : ∀ n, (Fin n → E) → ℝ} {L₁ : E → ℝ → ℝ} {Θ : Set ℝ} {Θ₀ : Set ℝ}
    (hΘ_open : IsOpen Θ) (hΘ₀_sub : Θ₀ ⊆ Θ)
    (hL₁_meas : ∀ t ∈ Θ, Measurable (fun x ↦ L₁ x t))
    (hL₁_pos : ∀ x, ∀ t ∈ Θ, 0 < L₁ x t)
    (hL₁_diff : ∀ x, ∀ θ ∈ Θ₀, DifferentiableAt ℝ (L₁ x) θ)
    (hdom₁ : ∀ t ∈ Θ,
      (P₁ t : Measure E) = μ₁.withDensity (fun x ↦ ENNReal.ofReal (L₁ x t)))
    (hii : ∀ θ ∈ Θ₀, ∫ x, deriv (L₁ x) θ ∂μ₁ = deriv (fun t ↦ ∫ x, L₁ x t ∂μ₁) θ)
    (hI₁_int : ∀ θ ∈ Θ₀,
      Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L₁ x t)) θ) ^ 2 * L₁ x θ) μ₁)
    (hT_hat_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, AEMeasurable (T_hat n) (P θ))
    (hT_hat_eq : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (fun i : Fin n ↦ x i))
    (hT_cont : ContinuousOn T Θ₀)
    (hunbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀, ∫ x, T_hat n x ∂(P θ : Measure (ℕ → E)) = T θ)
    (heff : ∀ n, 1 ≤ n → ∀ θ ∈ Θ₀,
      IsCramerRaoEfficient (Measure.pi fun _ : Fin n ↦ μ₁)
        (fun x t ↦ ∏ i : Fin n, L₁ (x i) t)
        ((P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i)) T (t_hat n) θ)
    (hbdd : ∀ θ₁ ∈ Θ₀, ∃ δ > 0, ∃ M : ℝ, ∀ θ ∈ Θ₀, dist θ₁ θ ≤ δ →
      (deriv T θ) ^ 2 / fisherInfoParam μ₁ L₁ θ ≤ M) :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ) prohorovDist P T_hat Θ₀ := by
  have hpi_one : ∀ θ ∈ Θ₀, fisherInfoParam (Measure.pi fun _ : Fin 1 ↦ μ₁)
      (fun x t ↦ ∏ i : Fin 1, L₁ (x i) t) θ = fisherInfoParam μ₁ L₁ θ := fun θ hθ ↦ by
    simpa using fisherInfoParam_pi_eq_mul hΘ_open (hΘ₀_sub hθ) hL₁_meas hL₁_pos
      (fun x ↦ hL₁_diff x θ hθ) (fun t ht ↦ by rw [← hdom₁ t ht]; infer_instance)
      (hii θ hθ) (hI₁_int θ hθ) 1
  refine parametric_asymptotic_robust (μ_n := fun n ↦ Measure.pi fun _ : Fin n ↦ μ₁)
    (L_n := fun n x t ↦ ∏ i : Fin n, L₁ (x i) t) hT_hat_meas hT_hat_eq hT_cont hunbiased heff ?_ ?_
  · intro θ₁ hθ₁
    obtain ⟨δ, hδ, M, hM⟩ := hbdd θ₁ hθ₁
    exact ⟨δ, hδ, M, fun θ hθ hle ↦ by rw [hpi_one θ hθ]; exact hM θ hθ hle⟩
  · intro n _ θ hθ
    rw [hpi_one θ hθ]
    exact fisherInfoParam_pi_eq_mul hΘ_open (hΘ₀_sub hθ) hL₁_meas hL₁_pos
      (fun x ↦ hL₁_diff x θ hθ) (fun t ht ↦ by rw [← hdom₁ t ht]; infer_instance)
      (hii θ hθ) (hI₁_int θ hθ) n

/-! ### Section 4: Exponential models, Wijsman necessity, and verbatim Theorem 3.15 -/

/-- A density family `L : α → ℝ → ℝ` on `Θ ⊆ ℝ` forms an *exponential statistical model* for
estimator `t_hat : α → ℝ` if there exist a measurable carrier `h : α → ℝ` and functions
`c q : ℝ → ℝ` such that `L x θ = h x * c θ * Real.exp (q θ * t_hat x)` for all `x : α` and
`θ ∈ Θ`. -/
def IsExponentialModel {α : Type*} [MeasurableSpace α] (L : α → ℝ → ℝ) (t_hat : α → ℝ)
    (Θ : Set ℝ) : Prop :=
  ∃ (h : α → ℝ) (c q : ℝ → ℝ), Measurable h ∧ DifferentiableOn ℝ q Θ ∧
    ∀ x, ∀ θ ∈ Θ, L x θ = h x * c θ * Real.exp (q θ * t_hat x)

/-- Definitional expansion of `IsExponentialModel`. -/
lemma isExponentialModel_def {α : Type*} [MeasurableSpace α] (L : α → ℝ → ℝ) (t_hat : α → ℝ)
    (Θ : Set ℝ) : IsExponentialModel L t_hat Θ =
      (∃ (h : α → ℝ) (c q : ℝ → ℝ), Measurable h ∧ DifferentiableOn ℝ q Θ ∧
        ∀ x, ∀ θ ∈ Θ, L x θ = h x * c θ * Real.exp (q θ * t_hat x)) := by rfl

/-- Characterization of `IsExponentialModel`. -/
@[simp, grind =]
lemma isExponentialModel_iff {α : Type*} [MeasurableSpace α] {L : α → ℝ → ℝ} {t_hat : α → ℝ}
    {Θ : Set ℝ} : IsExponentialModel L t_hat Θ ↔
      ∃ (h : α → ℝ) (c q : ℝ → ℝ), Measurable h ∧ DifferentiableOn ℝ q Θ ∧
        ∀ x, ∀ θ ∈ Θ, L x θ = h x * c θ * Real.exp (q θ * t_hat x) := by rfl

/-- **Sufficiency of exponential-family structure for Cramér–Rao efficiency** (Remark 3.16): if an
exponential statistical model satisfies the regularity conditions `(i)–(vi)` on an open set
`Θ ⊆ ℝ` with `θ ∈ Θ`, then `t_hat` is Cramér–Rao efficient at `θ`. -/
theorem isCramerRaoEfficient_of_isExponentialModel {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L : α → ℝ → ℝ} {P : Measure α} [IsProbabilityMeasure P]
    {T : ℝ → ℝ} {t_hat : α → ℝ} {Θ : Set ℝ} {θ : ℝ}
    (hΘ_open : IsOpen Θ) (hθ : θ ∈ Θ)
    (hL_meas : ∀ t ∈ Θ, Measurable (fun x ↦ L x t))
    (hL_pos : ∀ x, ∀ t ∈ Θ, 0 < L x t)
    (hL_diff : ∀ x, DifferentiableAt ℝ (L x) θ)
    (hdom : ∀ t ∈ Θ, IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (L x t))))
    (hP : P = μ.withDensity (fun x ↦ ENNReal.ofReal (L x θ)))
    (hii : ∫ x, deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, L x t ∂μ) θ)
    (hI_int : Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L x t)) θ) ^ 2 * L x θ) μ)
    (hI_pos : 0 < fisherInfoParam μ L θ)
    (ht_meas : Measurable t_hat)
    (hunbiased : (fun t ↦ ∫ x, t_hat x * L x t ∂μ) =ᶠ[𝓝 θ] T)
    (hvi : ∫ x, t_hat x * deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, t_hat x * L x t ∂μ) θ)
    (hexp : IsExponentialModel L t_hat Θ) :
    IsCramerRaoEfficient μ L P T t_hat θ := by
  obtain ⟨h, c, q, _, hq_diff, hL_eq⟩ := hexp
  have hne_alpha : Nonempty α := by_contra fun hempty ↦ by
    have : IsEmpty α := not_nonempty_iff.mp hempty
    have hP0 : P Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set α)]
    exact absurd hP0 (by simp [measure_univ])
  obtain ⟨x₀⟩ := hne_alpha
  have hq_at : DifferentiableAt ℝ q θ := (hq_diff θ hθ).differentiableAt (hΘ_open.mem_nhds hθ)
  have hc_ne : c θ ≠ 0 := fun hc0 ↦ by
    have h0 := hL_eq x₀ θ hθ; rw [hc0, mul_zero, zero_mul] at h0; linarith [hL_pos x₀ θ hθ]
  have hh_ne : h x₀ ≠ 0 := fun hh0 ↦ by
    have h0 := hL_eq x₀ θ hθ; rw [hh0, zero_mul, zero_mul] at h0; linarith [hL_pos x₀ θ hθ]
  have hc_eq : c =ᶠ[𝓝 θ] fun t ↦ L x₀ t / (h x₀ * Real.exp (q t * t_hat x₀)) :=
    Filter.Eventually.mono (hΘ_open.mem_nhds hθ) fun t ht ↦ by
      dsimp only; rw [hL_eq x₀ t ht]; field_simp [hh_ne, (Real.exp_pos _).ne']
  have hc_diff : DifferentiableAt ℝ c θ :=
    ((hL_diff x₀).div ((hq_at.mul_const _).exp.const_mul _)
      (mul_ne_zero hh_ne (Real.exp_pos _).ne')).congr_of_eventuallyEq hc_eq
  let a : ℝ := deriv c θ / c θ
  let b : ℝ := deriv q θ
  let S : α → ℝ := fun x ↦ deriv (fun t ↦ Real.log (L x t)) θ
  have hS_eq : ∀ x, S x = a + b * t_hat x := fun x ↦ by
    have hL_ev : (fun t ↦ L x t) =ᶠ[𝓝 θ] fun t ↦ h x * c t * Real.exp (q t * t_hat x) :=
      Filter.Eventually.mono (hΘ_open.mem_nhds hθ) fun t ht ↦ hL_eq x t ht
    have hg_diff : HasDerivAt (fun t ↦ h x * c t * Real.exp (q t * t_hat x))
        ((h x * deriv c θ) * Real.exp (q θ * t_hat x) +
          (h x * c θ) * (Real.exp (q θ * t_hat x) * (b * t_hat x))) θ :=
      ((hc_diff.hasDerivAt.const_mul _).mul ((hq_at.hasDerivAt.mul_const _).exp))
    have hderiv_L : deriv (L x) θ = (a + b * t_hat x) * L x θ := by
      rw [hL_ev.deriv_eq, hg_diff.deriv, hL_eq x θ hθ]
      dsimp only [a, b]; field_simp [hc_ne]
    rw [show S x = deriv (L x) θ / L x θ from deriv_log_eq_div (hL_pos x θ hθ) (hL_diff x),
      hderiv_L, mul_div_cancel_right₀ _ (hL_pos x θ hθ).ne']
  obtain ⟨hS_meas, hS_sq_int, hI_eq, hS_mean⟩ :=
    score_identities hΘ_open hθ hL_meas hL_pos hL_diff hdom hP hii hI_int
  have hS_mem : MemLp S 2 P :=
    (memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mpr hS_sq_int
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have hS_const : ∀ x, S x = a := fun x ↦ by rw [hS_eq x, hb0, zero_mul, add_zero]
    have ha0 : a = 0 := by
      have h1 : ∫ _x, a ∂P = 0 := by
        simpa only [show (fun x ↦ deriv (fun t ↦ Real.log (L x t)) θ) = fun _ ↦ a from
          funext hS_const] using hS_mean
      simpa using h1
    have hI0 : fisherInfoParam μ L θ = 0 := by
      rw [hI_eq]
      exact integral_eq_zero_of_ae (.of_forall fun x ↦ by
        change deriv (fun t ↦ Real.log (L x t)) θ ^ 2 = 0
        rw [show deriv (fun t ↦ Real.log (L x t)) θ = a from hS_const x, ha0]; ring)
    linarith
  have ht_mem : MemLp t_hat 2 P := by
    have hbt_mem : MemLp (fun x ↦ b * t_hat x) 2 P := by
      rw [show (fun x ↦ b * t_hat x) = fun x ↦ S x - a from funext fun x ↦ by rw [hS_eq x]; ring]
      exact hS_mem.sub (memLp_const a)
    simpa [inv_mul_cancel_left₀ hb_ne] using hbt_mem.const_mul b⁻¹
  have ht_int : Integrable t_hat P := ht_mem.integrable one_le_two
  obtain ⟨hmean_T, hcov⟩ := estimator_score_cov hΘ_open hθ hL_meas hL_pos hL_diff hdom hP hii
    hI_int ht_mem hunbiased hvi
  have ha_eq : a = -(b * T θ) := by
    have hsum : ∫ x, S x ∂P = a + b * T θ := by
      simp_rw [hS_eq]
      rw [integral_add (integrable_const a) (ht_int.const_mul b), integral_const,
        integral_const_mul, hmean_T]; simp
    linarith
  have hS_cent : ∀ x, S x = b * (t_hat x - T θ) := fun x ↦ by rw [hS_eq x, ha_eq]; ring
  have hvar_eq : variance t_hat P = ∫ x, (t_hat x - T θ) ^ 2 ∂P := by
    rw [variance_eq_integral ht_meas.aemeasurable, hmean_T]
  have hI_val : fisherInfoParam μ L θ = b ^ 2 * variance t_hat P := by
    rw [hI_eq, hvar_eq, show (fun x ↦ S x ^ 2) = fun x ↦ b ^ 2 * (t_hat x - T θ) ^ 2 from
      funext fun x ↦ by rw [hS_cent x]; ring, integral_const_mul]
  have hdT : deriv T θ = b * variance t_hat P := by
    rw [← hcov, hvar_eq, show (fun x ↦ (t_hat x - T θ) * S x) = fun x ↦ b * (t_hat x - T θ) ^ 2
      from funext fun x ↦ by rw [hS_cent x]; ring, integral_const_mul]
  have hvar_ne : variance t_hat P ≠ 0 := fun hv0 ↦ by rw [hv0, mul_zero] at hI_val; linarith
  refine ⟨ht_mem, ?_⟩
  rw [hdT, hI_val]; field_simp [hb_ne, hvar_ne]

/-- **Wijsman's necessity theorem** (Wijsman 1973; Remark 3.16, `main.tex` L793–794): if a regular
dominated statistical model on an open interval `Θ ⊆ ℝ` satisfies conditions `(i)–(vi)` and `t_hat`
is Cramér–Rao efficient for `T` across `Θ` with `T' ≠ 0`, then `L` admits an exponential-family
representation `L x θ = h x * c θ * exp (q θ * t_hat x)` for `μ`-a.e. `x` uniformly across all
`θ ∈ Θ`, with `h` measurable and `c, q` continuously differentiable on `Θ` satisfying
`q' = I / T'`. -/
theorem exists_ae_exponentialModel_of_isCramerRaoEfficient {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L : α → ℝ → ℝ} {P : ℝ → ProbabilityMeasure α}
    {T : ℝ → ℝ} {t_hat : α → ℝ} {Θ : Set ℝ}
    (hΘ_open : IsOpen Θ) (hΘ_ord : Θ.OrdConnected)
    (hL_meas : ∀ t ∈ Θ, Measurable (fun x ↦ L x t))
    (hL_pos : ∀ x, ∀ t ∈ Θ, 0 < L x t)
    (hL_contDiff : ∀ x, ContDiffOn ℝ 1 (L x) Θ)
    (hdom : ∀ t ∈ Θ, (P t : Measure α) = μ.withDensity (fun x ↦ ENNReal.ofReal (L x t)))
    (hii : ∀ θ ∈ Θ, ∫ x, deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, L x t ∂μ) θ)
    (hI_int : ∀ θ ∈ Θ, Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L x t)) θ) ^ 2 * L x θ) μ)
    (hI_pos : ∀ θ ∈ Θ, 0 < fisherInfoParam μ L θ)
    (hT_deriv_ne : ∀ θ ∈ Θ, deriv T θ ≠ 0)
    (ht_meas : Measurable t_hat)
    (hunbiased : ∀ θ ∈ Θ, ∫ x, t_hat x ∂(P θ : Measure α) = T θ)
    (hvi : ∀ θ ∈ Θ, ∫ x, t_hat x * deriv (L x) θ ∂μ = deriv (fun t ↦ ∫ x, t_hat x * L x t ∂μ) θ)
    (heff : ∀ θ ∈ Θ, IsCramerRaoEfficient μ L (P θ : Measure α) T t_hat θ) :
    ∃ (h : α → ℝ) (c q : ℝ → ℝ),
      Measurable h ∧ ContDiffOn ℝ 1 c Θ ∧ ContDiffOn ℝ 1 q Θ ∧
      (∀ x, 0 < h x) ∧ (∀ θ ∈ Θ, 0 < c θ) ∧
      (∀ θ ∈ Θ, deriv q θ = fisherInfoParam μ L θ / deriv T θ) ∧
      (∀ᵐ x ∂μ, ∀ θ ∈ Θ, L x θ = h x * c θ * Real.exp (q θ * t_hat x)) := by
  classical
  by_cases hne : Θ.Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hne
    let S : ℝ → α → ℝ := fun θ x ↦ deriv (fun t ↦ Real.log (L x t)) θ
    let I : ℝ → ℝ := fisherInfoParam μ L
    have hL_diff : ∀ x, ∀ θ ∈ Θ, DifferentiableAt ℝ (L x) θ := fun x θ hθ ↦
      ((hL_contDiff x).differentiableOn one_ne_zero θ hθ).differentiableAt (hΘ_open.mem_nhds hθ)
    have hS_cont : ∀ x, ContinuousOn (fun θ ↦ S θ x) Θ := fun x ↦
      (((hL_contDiff x).log fun t ht ↦ (hL_pos x t ht).ne').continuousOn_derivWithin
        hΘ_open.uniqueDiffOn le_rfl).congr fun t ht ↦ (derivWithin_of_isOpen hΘ_open ht).symm
    have hdom_prob : ∀ t ∈ Θ,
        IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (L x t))) := fun t ht ↦ by
      rw [← hdom t ht]; infer_instance
    have h_ae_θ : ∀ θ ∈ Θ, Measurable (S θ) ∧
        ∀ᵐ x ∂μ, S θ x = (I θ / deriv T θ) * (t_hat x - T θ) := fun θ hθ ↦ by
      have hunb_ev : (fun t ↦ ∫ x, t_hat x * L x t ∂μ) =ᶠ[𝓝 θ] T := by
        filter_upwards [hΘ_open.mem_nhds hθ] with t ht
        rw [← hunbiased t ht, hdom t ht, TauCeti.Probability.integral_withDensity_ofReal
          (hL_meas t ht).aemeasurable (.of_forall fun x ↦ (hL_pos x t ht).le)]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
      obtain ⟨hS_meas, hS_sq_int, hI_eq, _⟩ := score_identities hΘ_open hθ hL_meas hL_pos
        (fun x ↦ hL_diff x θ hθ) hdom_prob (hdom θ hθ) (hii θ hθ) (hI_int θ hθ)
      obtain ⟨hmean_T, hcov⟩ := estimator_score_cov hΘ_open hθ hL_meas hL_pos
        (fun x ↦ hL_diff x θ hθ) hdom_prob (hdom θ hθ) (hii θ hθ) (hI_int θ hθ)
        (heff θ hθ).1 hunb_ev (hvi θ hθ)
      have hcent_mem : MemLp (fun x ↦ t_hat x - T θ) 2 (P θ : Measure α) :=
        (heff θ hθ).1.sub (memLp_const _)
      have hcent_sq : Integrable (fun x ↦ (t_hat x - T θ) ^ 2) (P θ : Measure α) :=
        (memLp_two_iff_integrable_sq hcent_mem.aestronglyMeasurable).mp hcent_mem
      have hprod_int : Integrable (fun x ↦ (t_hat x - T θ) * S θ x) (P θ : Measure α) :=
        integrable_mul_of_integrable_sq hcent_mem.aestronglyMeasurable hS_meas.aestronglyMeasurable
          hcent_sq hS_sq_int
      have hvar : variance t_hat (P θ : Measure α) = ∫ x, (t_hat x - T θ) ^ 2 ∂(P θ : Measure α) :=
        by rw [variance_eq_integral ht_meas.aemeasurable, hmean_T]
      let k : ℝ := I θ / deriv T θ
      let F : α → ℝ := fun x ↦ (S θ x - k * (t_hat x - T θ)) ^ 2
      have hF_eq : F = fun x ↦ S θ x ^ 2 - 2 * k * ((t_hat x - T θ) * S θ x) +
          k ^ 2 * (t_hat x - T θ) ^ 2 := funext fun x ↦ by dsimp only [F]; ring
      have hF1 : Integrable (fun x ↦ S θ x ^ 2 - 2 * k * ((t_hat x - T θ) * S θ x))
          (P θ : Measure α) := hS_sq_int.sub (hprod_int.const_mul _)
      have hF_zero : ∫ x, F x ∂(P θ : Measure α) = 0 := by
        rw [hF_eq, integral_add hF1 (hcent_sq.const_mul _),
          integral_sub hS_sq_int (hprod_int.const_mul _), integral_const_mul,
          integral_const_mul, ← hI_eq, hcov, ← hvar, (heff θ hθ).2]
        dsimp only [k]; field_simp [(hI_pos θ hθ).ne', hT_deriv_ne θ hθ]; ring
      have hF_int : Integrable F (P θ : Measure α) := by
        rw [hF_eq]; exact hF1.add (hcent_sq.const_mul _)
      have hP_ae : ∀ᵐ x ∂(P θ : Measure α), S θ x = k * (t_hat x - T θ) :=
        ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          hF_int).mp hF_zero).mono fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
      rw [hdom θ hθ, ae_withDensity_iff (hL_meas θ hθ).ennreal_ofReal] at hP_ae
      exact ⟨hS_meas, hP_ae.mono fun x hx ↦ hx (ENNReal.ofReal_pos.mpr (hL_pos x θ hθ)).ne'⟩
    have h_two_pts : ∀ θ ∈ Θ, ∀ Z : Set α, MeasurableSet Z → μ Z = 0 →
        ∃ y₁ ∈ Zᶜ, ∃ y₂ ∈ Zᶜ, t_hat y₁ ≠ t_hat y₂ := by
      intro θ hθ Z hZ_meas hZ_null
      have hPZ : (P θ : Measure α) Z = 0 := by
        rw [hdom θ hθ, withDensity_apply _ hZ_meas, Measure.restrict_eq_zero.mpr hZ_null,
          lintegral_zero_measure]
      by_contra! hconst
      have hZc_ne : Zᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h_empty ↦ by
        have h1 : (P θ : Measure α) Z = 1 := by
          rw [Set.compl_empty_iff.mp h_empty, measure_univ]
        exact one_ne_zero (h1 ▸ hPZ)
      obtain ⟨y₀, hy₀⟩ := hZc_ne
      have hae : ∀ᵐ y ∂(P θ : Measure α), t_hat y = t_hat y₀ := by
        refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_) hPZ)
        by_contra hyZ; exact hy (hconst y hyZ y₀ hy₀)
      have hvar0 : variance t_hat (P θ : Measure α) = 0 := by
        rw [variance_eq_integral ht_meas.aemeasurable,
          show ∫ y, t_hat y ∂(P θ : Measure α) = t_hat y₀ by rw [integral_congr_ae hae]; simp]
        rw [integral_congr_ae (hae.mono fun y hy ↦
          show (t_hat y - t_hat y₀) ^ 2 = 0 by simp [hy]), integral_zero]
      have hvar_pos : 0 < variance t_hat (P θ : Measure α) := by
        rw [(heff θ hθ).2]; exact div_pos (sq_pos_iff.mpr (hT_deriv_ne θ hθ)) (hI_pos θ hθ)
      linarith
    let D : Set ℝ := Set.range (Rat.cast : ℚ → ℝ) ∩ Θ
    have hD_count : D.Countable := (Set.countable_range _).mono Set.inter_subset_left
    let E_bad : ℝ → Set α := fun r ↦ {x | S r x ≠ (I r / deriv T r) * (t_hat x - T r)}
    let N : Set α := ⋃ r ∈ D, E_bad r
    have hN_meas : MeasurableSet N := MeasurableSet.biUnion hD_count fun r hr ↦
      (measurableSet_eq_fun (h_ae_θ r hr.2).1 ((ht_meas.sub_const _).const_mul _)).compl
    have hN_null : μ N = 0 :=
      (measure_biUnion_null_iff hD_count).mpr fun r hr ↦ ae_iff.mp (h_ae_θ r hr.2).2
    obtain ⟨x₁, hx₁, x₂, hx₂, hx_ne⟩ := h_two_pts θ₀ hθ₀ N hN_meas hN_null
    let b : ℝ → ℝ := fun θ ↦ (S θ x₁ - S θ x₂) / (t_hat x₁ - t_hat x₂)
    let a : ℝ → ℝ := fun θ ↦ S θ x₁ - b θ * t_hat x₁
    have hb_cont : ContinuousOn b Θ := ((hS_cont x₁).sub (hS_cont x₂)).div_const _
    have ha_cont : ContinuousOn a Θ := (hS_cont x₁).sub (hb_cont.mul continuousOn_const)
    have h_on_D : ∀ x ∈ Nᶜ, ∀ r ∈ D, S r x = a r + b r * t_hat x := by
      intro x hx r hr
      have hmem : ∀ y ∈ Nᶜ, S r y = (I r / deriv T r) * (t_hat y - T r) := fun y hy ↦ by
        by_contra hne_r; exact hy (Set.mem_biUnion hr hne_r)
      have hxr := hmem x hx; have hx1r := hmem x₁ hx₁; have hx2r := hmem x₂ hx₂
      have hb_r : b r = I r / deriv T r := by
        dsimp only [b]; rw [hx1r, hx2r]; field_simp [sub_ne_zero.mpr hx_ne]; ring
      have ha_r : a r = -(I r / deriv T r) * T r := by dsimp only [a]; rw [hx1r, hb_r]; ring
      rw [hxr, ha_r, hb_r]; ring
    have hS_eq_all : ∀ x ∈ Nᶜ, ∀ θ ∈ Θ, S θ x = a θ + b θ * t_hat x := by
      intro x hx θ hθ
      have hθ_clos : θ ∈ closure D := by
        rw [Metric.mem_closure_iff]; intro ε hε
        obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.mp hΘ_open θ hθ
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right θ (lt_min hε hr0))
        refine ⟨(q : ℝ), ⟨⟨q, rfl⟩, hball ?_⟩, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]
          exact (sub_lt_iff_lt_add'.mpr hq2).trans_le (min_le_right _ _)
        · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq1), neg_sub]
          exact (sub_lt_iff_lt_add'.mpr hq2).trans_le (min_le_left _ _)
      have hφ_D : ContinuousWithinAt (fun t ↦ S t x - (a t + b t * t_hat x)) D θ :=
        (((hS_cont x).sub (ha_cont.add (hb_cont.mul continuousOn_const))) θ hθ).mono
          Set.inter_subset_right
      have hne_bot : (𝓝[D] θ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hθ_clos
      have htend0 : Tendsto (fun t ↦ S t x - (a t + b t * t_hat x)) (𝓝[D] θ) (𝓝 0) :=
        tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun r hr ↦ by
          dsimp only; rw [h_on_D x hx r hr, sub_self]
      exact sub_eq_zero.mp (tendsto_nhds_unique hφ_D.tendsto htend0)
    have hb_eq : ∀ θ ∈ Θ, b θ = I θ / deriv T θ := fun θ hθ ↦ by
      have hM_meas : MeasurableSet (E_bad θ) :=
        (measurableSet_eq_fun (h_ae_θ θ hθ).1 ((ht_meas.sub_const _).const_mul _)).compl
      obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := h_two_pts θ hθ (N ∪ E_bad θ)
        (hN_meas.union hM_meas) (measure_union_null hN_null (ae_iff.mp (h_ae_θ θ hθ).2))
      have hM : ∀ y ∈ (N ∪ E_bad θ)ᶜ, S θ y = (I θ / deriv T θ) * (t_hat y - T θ) := fun y hy ↦ by
        by_contra hne_y; exact hy (Or.inr hne_y)
      have hy1_N : S θ y₁ = a θ + b θ * t_hat y₁ := hS_eq_all y₁ (fun h ↦ hy₁ (Or.inl h)) θ hθ
      have hy2_N : S θ y₂ = a θ + b θ * t_hat y₂ := hS_eq_all y₂ (fun h ↦ hy₂ (Or.inl h)) θ hθ
      have hy1_M := hM y₁ hy₁; have hy2_M := hM y₂ hy₂
      exact mul_right_cancel₀ (sub_ne_zero.mpr hy_ne) (by linarith)
    let q : ℝ → ℝ := fun θ ↦ ∫ t in θ₀..θ, b t
    let ψ : ℝ → ℝ := fun θ ↦ ∫ t in θ₀..θ, a t
    let c : ℝ → ℝ := fun θ ↦ Real.exp (ψ θ)
    let h : α → ℝ := fun x ↦ if x ∈ N then 1 else L x θ₀
    have hq_deriv : ∀ θ ∈ Θ, HasDerivAt q (b θ) θ := fun θ hθ ↦
      intervalIntegral.integral_hasDerivAt_right
        ((hb_cont.mono (hΘ_ord.uIcc_subset hθ₀ hθ)).intervalIntegrable)
        (hb_cont.stronglyMeasurableAtFilter hΘ_open θ hθ)
        (hb_cont.continuousAt (hΘ_open.mem_nhds hθ))
    have hψ_deriv : ∀ θ ∈ Θ, HasDerivAt ψ (a θ) θ := fun θ hθ ↦
      intervalIntegral.integral_hasDerivAt_right
        ((ha_cont.mono (hΘ_ord.uIcc_subset hθ₀ hθ)).intervalIntegrable)
        (ha_cont.stronglyMeasurableAtFilter hΘ_open θ hθ)
        (ha_cont.continuousAt (hΘ_open.mem_nhds hθ))
    have hq_contDiff : ContDiffOn ℝ 1 q Θ :=
      (contDiffOn_succ_iff_derivWithin (n := 0) hΘ_open.uniqueDiffOn).mpr
        ⟨fun θ hθ ↦ (hq_deriv θ hθ).differentiableAt.differentiableWithinAt,
         fun h0 ↦ absurd h0 (by simp), contDiffOn_zero.mpr <| hb_cont.congr fun θ hθ ↦ by
           rw [derivWithin_of_isOpen hΘ_open hθ, (hq_deriv θ hθ).deriv]⟩
    have hψ_contDiff : ContDiffOn ℝ 1 ψ Θ :=
      (contDiffOn_succ_iff_derivWithin (n := 0) hΘ_open.uniqueDiffOn).mpr
        ⟨fun θ hθ ↦ (hψ_deriv θ hθ).differentiableAt.differentiableWithinAt,
         fun h0 ↦ absurd h0 (by simp), contDiffOn_zero.mpr <| ha_cont.congr fun θ hθ ↦ by
           rw [derivWithin_of_isOpen hΘ_open hθ, (hψ_deriv θ hθ).deriv]⟩
    have hc_contDiff : ContDiffOn ℝ 1 c Θ :=
      Real.contDiff_exp.contDiffOn.comp hψ_contDiff (Set.mapsTo_univ _ _)
    refine ⟨h, c, q, Measurable.ite hN_meas measurable_const (hL_meas θ₀ hθ₀), hc_contDiff,
      hq_contDiff, fun x ↦ by by_cases hx : x ∈ N <;> simp [h, hx, hL_pos x θ₀ hθ₀],
      fun θ _ ↦ Real.exp_pos _, fun θ hθ ↦ by rw [(hq_deriv θ hθ).deriv, hb_eq θ hθ], ?_⟩
    · have hN_ae : ∀ᵐ x ∂μ, x ∈ Nᶜ := ae_iff.mpr (by simpa [Set.compl_def] using hN_null)
      filter_upwards [hN_ae] with x hxN θ hθ
      have hx_h : h x = L x θ₀ := by simp [h, show x ∉ N from hxN]
      let g : ℝ → ℝ := fun t ↦ Real.log (L x t) - (ψ t + q t * t_hat x)
      have hg_diff : ∀ t ∈ Θ, DifferentiableWithinAt ℝ g Θ t := fun t ht ↦
        (((hL_diff x t ht).log (hL_pos x t ht).ne').fun_sub
          ((hψ_deriv t ht).differentiableAt.fun_add
            ((hq_deriv t ht).differentiableAt.mul_const _))).differentiableWithinAt
      have hg_deriv0 : ∀ t ∈ Θ, deriv g t = 0 := fun t ht ↦ by
        have h1 := (hL_diff x t ht).log (hL_pos x t ht).ne'
        have h2a := (hψ_deriv t ht).differentiableAt
        have h2b := (hq_deriv t ht).differentiableAt.mul_const (t_hat x)
        change deriv (fun u ↦ Real.log (L x u) - (ψ u + q u * t_hat x)) t = 0
        rw [deriv_fun_sub h1 (h2a.fun_add h2b), deriv_fun_add h2a h2b, (hψ_deriv t ht).deriv,
          ((hq_deriv t ht).mul_const (t_hat x)).deriv]
        change S t x - (a t + b t * t_hat x) = 0
        rw [hS_eq_all x hxN t ht, sub_self]
      have hg_const : g θ = g θ₀ := hΘ_open.is_const_of_deriv_eq_zero
        (isPreconnected_iff_ordConnected.mpr hΘ_ord) hg_diff hg_deriv0 hθ hθ₀
      have hlog_eq : Real.log (L x θ) = Real.log (L x θ₀) + ψ θ + q θ * t_hat x := by
        dsimp only [g, ψ, q] at hg_const
        rw [intervalIntegral.integral_same, intervalIntegral.integral_same, zero_mul, add_zero,
          sub_zero] at hg_const; linarith
      calc L x θ = Real.exp (Real.log (L x θ)) := (Real.exp_log (hL_pos x θ hθ)).symm
        _ = Real.exp (Real.log (L x θ₀) + ψ θ + q θ * t_hat x) := by rw [hlog_eq]
        _ = Real.exp (Real.log (L x θ₀)) * Real.exp (ψ θ) * Real.exp (q θ * t_hat x) := by
            rw [Real.exp_add, Real.exp_add]
        _ = h x * c θ * Real.exp (q θ * t_hat x) := by
            rw [Real.exp_log (hL_pos x θ₀ hθ₀), hx_h]
  · exact ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, measurable_const, contDiffOn_const,
      contDiffOn_const, fun _ ↦ one_pos, fun θ hθ ↦ absurd ⟨θ, hθ⟩ hne,
      fun θ hθ ↦ absurd ⟨θ, hθ⟩ hne, .of_forall fun _ θ hθ ↦ absurd ⟨θ, hθ⟩ hne⟩

private lemma cdf_le_of_withDensity_monotone {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {g : ℝ → ℝ}
    (hg_pos : ∀ u, 0 < g u) (hg_mono : Monotone g)
    (hν : ν₂ = ν₁.withDensity (fun u ↦ ENNReal.ofReal (g u))) (s : ℝ) :
    cdf ν₂ s ≤ cdf ν₁ s := by
  have hA : MeasurableSet (Set.Iic s) := measurableSet_Iic
  have hB : MeasurableSet (Set.Ioi s) := measurableSet_Ioi
  have h_left : ν₂ (Set.Iic s) ≤ ENNReal.ofReal (g s) * ν₁ (Set.Iic s) := by
    rw [hν, withDensity_apply _ hA]
    exact (lintegral_mono_ae ((ae_restrict_iff' hA).mpr
      (.of_forall fun u hu ↦ ENNReal.ofReal_le_ofReal (hg_mono hu)))).trans_eq
      (setLIntegral_const _ _)
  have h_right : ENNReal.ofReal (g s) * ν₁ (Set.Ioi s) ≤ ν₂ (Set.Ioi s) := by
    rw [hν, withDensity_apply _ hB, ← setLIntegral_const]
    exact lintegral_mono_ae ((ae_restrict_iff' hB).mpr
      (.of_forall fun u hu ↦ ENNReal.ofReal_le_ofReal (hg_mono (le_of_lt hu))))
  have hmul : ENNReal.ofReal (g s) * (ν₂ (Set.Iic s) * ν₁ (Set.Ioi s)) ≤
      ENNReal.ofReal (g s) * (ν₁ (Set.Iic s) * ν₂ (Set.Ioi s)) := by
    calc ENNReal.ofReal (g s) * (ν₂ (Set.Iic s) * ν₁ (Set.Ioi s))
        = ν₂ (Set.Iic s) * (ENNReal.ofReal (g s) * ν₁ (Set.Ioi s)) := by ring
      _ ≤ (ENNReal.ofReal (g s) * ν₁ (Set.Iic s)) * ν₂ (Set.Ioi s) := mul_le_mul' h_left h_right
      _ = ENNReal.ofReal (g s) * (ν₁ (Set.Iic s) * ν₂ (Set.Ioi s)) := by ring
  have hcancel : ν₂ (Set.Iic s) * ν₁ (Set.Ioi s) ≤ ν₁ (Set.Iic s) * ν₂ (Set.Ioi s) := by
    have hmul' := mul_le_mul_right hmul (ENNReal.ofReal (g s))⁻¹
    simp only [← mul_assoc, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (hg_pos s)).ne' ENNReal.ofReal_ne_top, one_mul] at hmul'
    exact hmul'
  have hreal : (ν₂ (Set.Iic s)).toReal * (ν₁ (Set.Ioi s)).toReal ≤
      (ν₁ (Set.Iic s)).toReal * (ν₂ (Set.Ioi s)).toReal := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hcancel
  have hc₁ : (ν₁ (Set.Ioi s)).toReal = 1 - cdf ν₁ s := by
    rw [cdf_eq_real, ← Set.compl_Iic, ← measureReal_def, measureReal_compl hA, probReal_univ]
  have hc₂ : (ν₂ (Set.Ioi s)).toReal = 1 - cdf ν₂ s := by
    rw [cdf_eq_real, ← Set.compl_Iic, ← measureReal_def, measureReal_compl hA, probReal_univ]
  have hl₁ : (ν₁ (Set.Iic s)).toReal = cdf ν₁ s := by rw [cdf_eq_real, measureReal_def]
  have hl₂ : (ν₂ (Set.Iic s)).toReal = cdf ν₂ s := by rw [cdf_eq_real, measureReal_def]
  rw [hl₁, hl₂, hc₁, hc₂] at hreal
  linarith

private lemma wassersteinEDist_one_eq_of_cdf_le {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h1 : Integrable id ν₁) (h2 : Integrable id ν₂) (hcdf : ∀ s, cdf ν₂ s ≤ cdf ν₁ s) :
    TauCeti.wassersteinEDist 1 ν₁ ν₂ = ENNReal.ofReal |(∫ x, x ∂ν₁) - ∫ x, x ∂ν₂| := by
  have hq_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ν₁.quantile u ≤ ν₂.quantile u := fun u hu ↦
    (Measure.cdf_le_iff_quantile_le ν₁ ν₂).mp hcdf u hu.1 hu.2
  have hq1_int : IntegrableOn ν₁.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff ν₁).mpr h1
  have hq2_int : IntegrableOn ν₂.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff ν₂).mpr h2
  have hdiff_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun u ↦ ν₂.quantile u - ν₁.quantile u :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ sub_nonneg.mpr (hq_le u hu))
  have hlint : ∫⁻ u, ‖ν₁.quantile u - ν₂.quantile u‖ₑ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) 1, (ν₂.quantile u - ν₁.quantile u)) := by
    have hcongr : (fun u ↦ ‖ν₁.quantile u - ν₂.quantile u‖ₑ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun u ↦ ENNReal.ofReal (ν₂.quantile u - ν₁.quantile u) :=
      hdiff_nn.mono fun u hu ↦ by dsimp only; rw [← eNorm_neg, neg_sub, Real.eNorm_eq_ofReal hu]
    rw [lintegral_congr_ae hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal (f := fun u ↦ ν₂.quantile u - ν₁.quantile u)
      (hq2_int.sub hq1_int) hdiff_nn).symm
  have hint_eq : ∫ u in Set.Ioo (0 : ℝ) 1, (ν₂.quantile u - ν₁.quantile u) =
      |(∫ x, x ∂ν₁) - ∫ x, x ∂ν₂| := by
    have hnonneg : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) 1, (ν₂.quantile u - ν₁.quantile u) :=
      integral_nonneg_of_ae hdiff_nn
    rw [integral_sub hq2_int hq1_int, Measure.setIntegral_quantile_eq_integral ν₂,
      Measure.setIntegral_quantile_eq_integral ν₁] at hnonneg ⊢
    rw [abs_sub_comm, abs_of_nonneg hnonneg]
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
    ← TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub, hlint, hint_eq]

private lemma measurable_fin_of_measurable_pi {E : Type*} [MeasurableSpace E] {n : ℕ} (hn : 1 ≤ n)
    {T_hat : (ℕ → E) → ℝ} {t_hat : (Fin n → E) → ℝ}
    (hT_meas : Measurable T_hat) (hT_eq : ∀ x, T_hat x = t_hat (fun i : Fin n ↦ x i)) :
    Measurable t_hat := by
  by_cases hE : Nonempty E
  · obtain ⟨e₀⟩ := hE
    let ι : (Fin n → E) → (ℕ → E) := fun v k ↦ if hk : k < n then v ⟨k, hk⟩ else e₀
    have hι : Measurable ι := measurable_pi_iff.mpr fun k ↦ by
      by_cases hk : k < n
      · rw [show (fun v : Fin n → E ↦ ι v k) = fun v ↦ v ⟨k, hk⟩ from
          funext fun v ↦ by simp [ι, hk]]
        exact measurable_pi_apply _
      · rw [show (fun v : Fin n → E ↦ ι v k) = fun _ ↦ e₀ from funext fun v ↦ by simp [ι, hk]]
        exact measurable_const
    rw [show t_hat = T_hat ∘ ι from funext fun v ↦ by
      rw [Function.comp_apply, hT_eq]; congr 1; ext i; simp [ι, i.isLt]]
    exact hT_meas.comp hι
  · have : IsEmpty (Fin n → E) := ⟨fun v ↦ hE ⟨v ⟨0, hn⟩⟩⟩
    exact fun _ hs ↦ by simp [Set.eq_empty_of_isEmpty _]

/-- **Exact $W_1$-distance formula for Cramér–Rao efficient estimators** on an open interval
`Θ ⊆ ℝ`: without assuming $I_n = n I_1$, Wijsman's exponential-family necessity and monotone
likelihood ratio stochastic dominance imply that for every `n ≥ 1` and `θ₁, θ₂ ∈ Θ`,
`W₁((P θ₁).map (T_hat n), (P θ₂).map (T_hat n)) = |T θ₁ - T θ₂|` independently of `n`. -/
theorem wassersteinEDist_one_map_eq_of_isCramerRaoEfficient {E : Type*} [MeasurableSpace E]
    {P : ℝ → ProbabilityMeasure (ℕ → E)} {T : ℝ → ℝ} {T_hat : ℕ → (ℕ → E) → ℝ}
    {t_hat : ∀ n, (Fin n → E) → ℝ} {μ_n : ∀ n, Measure (Fin n → E)}
    {L_n : ∀ n, (Fin n → E) → ℝ → ℝ} {Θ : Set ℝ}
    (hΘ_open : IsOpen Θ) (hΘ_ord : Θ.OrdConnected)
    (hL_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, Measurable (fun x ↦ L_n n x θ))
    (hL_pos : ∀ n, 1 ≤ n → ∀ x, ∀ θ ∈ Θ, 0 < L_n n x θ)
    (hL_contDiff : ∀ n, 1 ≤ n → ∀ x, ContDiffOn ℝ 1 (L_n n x) Θ)
    (hdom : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      (P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i) =
        (μ_n n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x θ)))
    (hii : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      ∫ x, deriv (L_n n x) θ ∂(μ_n n) = deriv (fun t ↦ ∫ x, L_n n x t ∂(μ_n n)) θ)
    (hI_int : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L_n n x t)) θ) ^ 2 * L_n n x θ) (μ_n n))
    (hI_pos : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, 0 < fisherInfoParam (μ_n n) (L_n n) θ)
    (hT_deriv_ne : ∀ θ ∈ Θ, deriv T θ ≠ 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → Measurable (T_hat n))
    (hT_hat_eq : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (fun i : Fin n ↦ x i))
    (hunbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, ∫ x, T_hat n x ∂(P θ : Measure (ℕ → E)) = T θ)
    (hvi : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      ∫ x, t_hat n x * deriv (L_n n x) θ ∂(μ_n n) =
        deriv (fun t ↦ ∫ x, t_hat n x * L_n n x t ∂(μ_n n)) θ)
    (heff : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      IsCramerRaoEfficient (μ_n n) (L_n n)
        ((P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i)) T (t_hat n) θ)
    {n : ℕ} (hn : 1 ≤ n) {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    TauCeti.wassersteinEDist 1
        ((P θ₁ : Measure (ℕ → E)).map (T_hat n)) ((P θ₂ : Measure (ℕ → E)).map (T_hat n)) =
      ENNReal.ofReal |T θ₁ - T θ₂| := by
  let proj : (ℕ → E) → (Fin n → E) := fun x i ↦ x i
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
  have ht_meas : Measurable (t_hat n) :=
    measurable_fin_of_measurable_pi hn (hT_hat_meas n hn) (hT_hat_eq n hn)
  let Q : ℝ → ProbabilityMeasure (Fin n → E) := fun θ ↦ ⟨(P θ : Measure (ℕ → E)).map proj,
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr inferInstance⟩
  have hunb_t : ∀ θ ∈ Θ, ∫ x, t_hat n x ∂(Q θ : Measure (Fin n → E)) = T θ := fun θ hθ ↦ by
    change ∫ x, t_hat n x ∂((P θ : Measure (ℕ → E)).map proj) = T θ
    rw [integral_map hproj_meas.aemeasurable ht_meas.aestronglyMeasurable]
    simpa only [proj, ← hT_hat_eq n hn] using hunbiased n hn θ hθ
  obtain ⟨h, c, q, _, _, _, _, hc_pos, _, hL_ae⟩ :=
    exists_ae_exponentialModel_of_isCramerRaoEfficient hΘ_open hΘ_ord (hL_meas n hn)
      (hL_pos n hn) (hL_contDiff n hn) (fun t ht ↦ by simpa [Q, proj] using hdom n hn t ht)
      (hii n hn) (hI_int n hn) (hI_pos n hn) hT_deriv_ne ht_meas hunb_t (hvi n hn)
      (fun t ht ↦ by simpa [Q, proj] using heff n hn t ht)
  have h_one_side : ∀ a b : ℝ, a ∈ Θ → b ∈ Θ → 0 ≤ q b - q a →
      TauCeti.wassersteinEDist 1
        ((P a : Measure (ℕ → E)).map (T_hat n)) ((P b : Measure (ℕ → E)).map (T_hat n)) =
      ENNReal.ofReal |T a - T b| := by
    intro a b ha hb hq_nonneg
    let νa : Measure ℝ := (P a : Measure (ℕ → E)).map (T_hat n)
    let νb : Measure ℝ := (P b : Measure (ℕ → E)).map (T_hat n)
    have hPa : IsProbabilityMeasure νa :=
      (Measure.isProbabilityMeasure_map_iff (hT_hat_meas n hn).aemeasurable).mpr inferInstance
    have hPb : IsProbabilityMeasure νb :=
      (Measure.isProbabilityMeasure_map_iff (hT_hat_meas n hn).aemeasurable).mpr inferInstance
    let g : ℝ → ℝ := fun u ↦ (c b / c a) * Real.exp ((q b - q a) * u)
    have hg_meas : Measurable g := by dsimp only [g]; fun_prop
    have hg_pos : ∀ u, 0 < g u := fun u ↦
      mul_pos (div_pos (hc_pos b hb) (hc_pos a ha)) (Real.exp_pos _)
    have hg_mono : Monotone g := fun u v huv ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hq_nonneg))
      (div_pos (hc_pos b hb) (hc_pos a ha)).le
    have hν_eq : νb = νa.withDensity (fun u ↦ ENNReal.ofReal (g u)) := by
      have hν_map : ∀ t, (P t : Measure (ℕ → E)).map (T_hat n) =
          (Q t : Measure (Fin n → E)).map (t_hat n) := fun t ↦ by
        change (P t : Measure (ℕ → E)).map (T_hat n) =
          ((P t : Measure (ℕ → E)).map proj).map (t_hat n)
        rw [Measure.map_map ht_meas hproj_meas]
        exact congrArg (fun f ↦ (P t : Measure (ℕ → E)).map f) (funext fun x ↦ hT_hat_eq n hn x)
      refine Measure.ext fun B hB ↦ ?_
      dsimp only [νb, νa]
      rw [hν_map b, Measure.map_apply ht_meas hB, show (Q b : Measure (Fin n → E)) =
        (μ_n n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x b)) from hdom n hn b hb,
        withDensity_apply _ (ht_meas hB)]
      have hL_rel : (fun x ↦ ENNReal.ofReal (L_n n x b)) =ᵐ[μ_n n]
          fun x ↦ ENNReal.ofReal (L_n n x a) * ENNReal.ofReal (g (t_hat n x)) :=
        hL_ae.mono fun x hx ↦ by
          have hmul_eq : L_n n x b = L_n n x a * g (t_hat n x) := by
            dsimp only [g]; rw [hx a ha, hx b hb]
            have hca : c a ≠ 0 := (hc_pos a ha).ne'
            have hexp : Real.exp ((q b - q a) * t_hat n x) * Real.exp (q a * t_hat n x) =
                Real.exp (q b * t_hat n x) := by
              rw [← Real.exp_add]; congr 1; ring
            calc h x * c b * Real.exp (q b * t_hat n x)
                = (h x * c a) * (c b / c a) *
                    (Real.exp ((q b - q a) * t_hat n x) * Real.exp (q a * t_hat n x)) := by
                  rw [hexp]; field_simp [hca]
              _ = (h x * c a * Real.exp (q a * t_hat n x)) *
                    ((c b / c a) * Real.exp ((q b - q a) * t_hat n x)) := by ring
          dsimp only; rw [hmul_eq, ENNReal.ofReal_mul (hL_pos n hn x a ha).le]
      rw [lintegral_congr_ae (ae_restrict_of_ae hL_rel)]
      change ∫⁻ x in t_hat n ⁻¹' B,
          ((fun x ↦ ENNReal.ofReal (L_n n x a)) *
            fun x ↦ ENNReal.ofReal ((g ∘ t_hat n) x)) x ∂(μ_n n) = _
      rw [← setLIntegral_withDensity_eq_lintegral_mul₀
          (hL_meas n hn a ha).aemeasurable.ennreal_ofReal
          (hg_meas.comp ht_meas).aemeasurable.ennreal_ofReal (ht_meas hB),
        ← show (Q a : Measure (Fin n → E)) = _ from hdom n hn a ha]
      rw [show ∫⁻ x in t_hat n ⁻¹' B,
            ENNReal.ofReal ((g ∘ t_hat n) x) ∂(Q a : Measure (Fin n → E)) =
          ∫⁻ u in B, ENNReal.ofReal (g u) ∂((Q a : Measure (Fin n → E)).map (t_hat n)) from
        (setLIntegral_map hB hg_meas.ennreal_ofReal ht_meas).symm,
        ← hν_map a, ← withDensity_apply _ hB]
    have hint : ∀ t ∈ Θ, Integrable id ((P t : Measure (ℕ → E)).map (T_hat n)) := fun t ht ↦
      (integrable_map_measure aestronglyMeasurable_id (hT_hat_meas n hn).aemeasurable).mpr <| by
        rw [show T_hat n = (t_hat n) ∘ proj from funext (hT_hat_eq n hn)]
        exact ((heff n hn t ht).1.comp_of_map hproj_meas.aemeasurable).integrable one_le_two
    have hmean : ∀ t ∈ Θ, ∫ x, x ∂((P t : Measure (ℕ → E)).map (T_hat n)) = T t := fun t ht ↦ by
      change ∫ x, id x ∂((P t : Measure (ℕ → E)).map (T_hat n)) = T t
      rw [integral_map (hT_hat_meas n hn).aemeasurable aestronglyMeasurable_id]
      exact hunbiased n hn t ht
    rw [wassersteinEDist_one_eq_of_cdf_le (hint a ha) (hint b hb)
      (cdf_le_of_withDensity_monotone hg_pos hg_mono hν_eq), hmean a ha, hmean b hb]
  rcases le_total 0 (q θ₂ - q θ₁) with hle | hle
  · exact h_one_side θ₁ θ₂ hθ₁ hθ₂ hle
  · rw [TauCeti.wassersteinEDist_comm measurable_edist,
      h_one_side θ₂ θ₁ hθ₂ hθ₁ (by linarith), abs_sub_comm]

/-- **Scaling-free qualitative robustness of Cramér–Rao efficient estimators**: under conditions
`(i)–(vii)` on an open interval `Θ ⊆ ℝ`, without assuming $I_n = n I_1$ or condition `(viii)`,
`(T_hat n)` is qualitatively `(dist, prohorovDist)`-robust on every `Θ₀ ⊆ Θ`. -/
theorem parametric_cramerRao_qualitative_robust {E : Type*} [MeasurableSpace E]
    {P : ℝ → ProbabilityMeasure (ℕ → E)} {T : ℝ → ℝ} {T_hat : ℕ → (ℕ → E) → ℝ}
    {t_hat : ∀ n, (Fin n → E) → ℝ} {μ_n : ∀ n, Measure (Fin n → E)}
    {L_n : ∀ n, (Fin n → E) → ℝ → ℝ} {Θ Θ₀ : Set ℝ}
    (hΘ_open : IsOpen Θ) (hΘ_ord : Θ.OrdConnected) (hΘ₀_sub : Θ₀ ⊆ Θ)
    (hL_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, Measurable (fun x ↦ L_n n x θ))
    (hL_pos : ∀ n, 1 ≤ n → ∀ x, ∀ θ ∈ Θ, 0 < L_n n x θ)
    (hL_contDiff : ∀ n, 1 ≤ n → ∀ x, ContDiffOn ℝ 1 (L_n n x) Θ)
    (hdom : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      (P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i) =
        (μ_n n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x θ)))
    (hii : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      ∫ x, deriv (L_n n x) θ ∂(μ_n n) = deriv (fun t ↦ ∫ x, L_n n x t ∂(μ_n n)) θ)
    (hI_int : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L_n n x t)) θ) ^ 2 * L_n n x θ) (μ_n n))
    (hI_pos : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, 0 < fisherInfoParam (μ_n n) (L_n n) θ)
    (hT_contDiff : ContDiffOn ℝ 1 T Θ)
    (hT_deriv_ne : ∀ θ ∈ Θ, deriv T θ ≠ 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → Measurable (T_hat n))
    (hT_hat_eq : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (fun i : Fin n ↦ x i))
    (hunbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, ∫ x, T_hat n x ∂(P θ : Measure (ℕ → E)) = T θ)
    (hvi : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      ∫ x, t_hat n x * deriv (L_n n x) θ ∂(μ_n n) =
        deriv (fun t ↦ ∫ x, t_hat n x * L_n n x t ∂(μ_n n)) θ)
    (heff : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      IsCramerRaoEfficient (μ_n n) (L_n n)
        ((P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i)) T (t_hat n) θ) :
    IsQualitativelyRobust (dist : ℝ → ℝ → ℝ) prohorovDist P T_hat Θ₀ := by
  rw [ProbabilityTheory.isQualitativelyRobust_iff]
  intro θ₁ hθ₁ ε hε
  have hT_cont : ContinuousAt T θ₁ :=
    hT_contDiff.continuousOn.continuousAt (hΘ_open.mem_nhds (hΘ₀_sub hθ₁))
  obtain ⟨δ, hδ, hδT⟩ := Metric.continuousAt_iff.mp hT_cont (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun θ₂ hθ₂ hle n hn ↦ ?_⟩
  have hdist_lt : |T θ₁ - T θ₂| < ε * ε := by
    have h1 : dist θ₂ θ₁ < δ := by rw [dist_comm]; exact hle.trans_lt (half_lt_self hδ)
    simpa only [Real.dist_eq, abs_sub_comm, sq] using hδT h1
  have hW : TauCeti.wassersteinEDist 1
      ((P θ₁ : Measure (ℕ → E)).map (T_hat n)) ((P θ₂ : Measure (ℕ → E)).map (T_hat n)) <
      ENNReal.ofReal ε * ENNReal.ofReal ε := by
    rw [wassersteinEDist_one_map_eq_of_isCramerRaoEfficient hΘ_open hΘ_ord hL_meas hL_pos
      hL_contDiff hdom hii hI_int hI_pos hT_deriv_ne hT_hat_meas hT_hat_eq hunbiased hvi heff hn
      (hΘ₀_sub hθ₁) (hΘ₀_sub hθ₂), ← ENNReal.ofReal_mul hε.le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hε)]
    exact hdist_lt
  have hP1 : IsProbabilityMeasure ((P θ₁ : Measure (ℕ → E)).map (T_hat n)) :=
    (Measure.isProbabilityMeasure_map_iff (hT_hat_meas n hn).aemeasurable).mpr inferInstance
  have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
    (μ := (P θ₁ : Measure (ℕ → E)).map (T_hat n))
    (ν := (P θ₂ : Measure (ℕ → E)).map (T_hat n)) measurable_edist le_rfl hW
  rw [prohorovDist_apply, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    levyProkhorovDist]
  simpa only [ENNReal.toReal_ofReal hε.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hLP

/-- **Theorem 3.15** (`main.tex` L755–781, verbatim without `I_n = n I_1` or `(viii)`): under
conditions `(i)–(vii)` on an open interval `Θ ⊆ ℝ`, any sequence of Cramér–Rao efficient unbiased
estimators `(T_hat n)` is asymptotically `(dist, prohorovDist)`-robust on every `Θ₀ ⊆ Θ`. -/
theorem parametric_cramerRao_asymptotic_robust {E : Type*} [MeasurableSpace E]
    {P : ℝ → ProbabilityMeasure (ℕ → E)} {T : ℝ → ℝ} {T_hat : ℕ → (ℕ → E) → ℝ}
    {t_hat : ∀ n, (Fin n → E) → ℝ} {μ_n : ∀ n, Measure (Fin n → E)}
    {L_n : ∀ n, (Fin n → E) → ℝ → ℝ} {Θ Θ₀ : Set ℝ}
    (hΘ_open : IsOpen Θ) (hΘ_ord : Θ.OrdConnected) (hΘ₀_sub : Θ₀ ⊆ Θ)
    (hL_meas : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, Measurable (fun x ↦ L_n n x θ))
    (hL_pos : ∀ n, 1 ≤ n → ∀ x, ∀ θ ∈ Θ, 0 < L_n n x θ)
    (hL_contDiff : ∀ n, 1 ≤ n → ∀ x, ContDiffOn ℝ 1 (L_n n x) Θ)
    (hdom : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      (P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i) =
        (μ_n n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x θ)))
    (hii : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      ∫ x, deriv (L_n n x) θ ∂(μ_n n) = deriv (fun t ↦ ∫ x, L_n n x t ∂(μ_n n)) θ)
    (hI_int : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L_n n x t)) θ) ^ 2 * L_n n x θ) (μ_n n))
    (hI_pos : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, 0 < fisherInfoParam (μ_n n) (L_n n) θ)
    (hT_contDiff : ContDiffOn ℝ 1 T Θ)
    (hT_deriv_ne : ∀ θ ∈ Θ, deriv T θ ≠ 0)
    (hT_hat_meas : ∀ n, 1 ≤ n → Measurable (T_hat n))
    (hT_hat_eq : ∀ n, 1 ≤ n → ∀ x, T_hat n x = t_hat n (fun i : Fin n ↦ x i))
    (hunbiased : ∀ n, 1 ≤ n → ∀ θ ∈ Θ, ∫ x, T_hat n x ∂(P θ : Measure (ℕ → E)) = T θ)
    (hvi : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      ∫ x, t_hat n x * deriv (L_n n x) θ ∂(μ_n n) =
        deriv (fun t ↦ ∫ x, t_hat n x * L_n n x t ∂(μ_n n)) θ)
    (heff : ∀ n, 1 ≤ n → ∀ θ ∈ Θ,
      IsCramerRaoEfficient (μ_n n) (L_n n)
        ((P θ : Measure (ℕ → E)).map (fun x (i : Fin n) ↦ x i)) T (t_hat n) θ) :
    IsAsymptoticallyRobust (dist : ℝ → ℝ → ℝ) prohorovDist P T_hat Θ₀ :=
  (isQualitativelyRobust_iff_asymptotic_and_finiteSample.mp
    (parametric_cramerRao_qualitative_robust hΘ_open hΘ_ord hΘ₀_sub hL_meas hL_pos hL_contDiff
      hdom hii hI_int hI_pos hT_contDiff hT_deriv_ne hT_hat_meas hT_hat_eq hunbiased hvi heff)).1

end Papers.arxiv_1406_7711
