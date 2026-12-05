module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsien-Pu Chen, Laszlo B. Kish, Claes-Goran
   Granqvist, Gabor Schmera, "On the "cracking" scheme in the paper "A directional coupler
   attack against the Kish key distribution system" by Gunn, Allison and Abbott",
   arXiv:1405.2034, https://arxiv.org/abs/1405.2034, DOI: https://doi.org/10.2478/mms-2014-0033.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Pinsker
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1405_2034.CircuitModel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.TotalVariation.Map

/-!
# Information-Theoretic Security Comparison and Gaussian Sample-Complexity Bounds

This module formalizes Sections 2.1, 2.4, and 3.1 (Eqs. (7)–(9) and (24)) of Chen, Kish,
Granqvist, and Schmera (`arXiv:1405.2034`).

## Main definitions

* `Papers.arxiv_1405_2034.relVarDiff`: relative variance difference `|v₁ - v₂| / max v₁ v₂`.
* `Papers.arxiv_1405_2034.bayesGuessProb`: Eve's binary Bayes guessing probability
  `(μ₀.real sᶜ + μ₁.real s) / 2` for a measurable decision rule `s`.
* `Papers.arxiv_1405_2034.scheuerYarivVar`, `gaaSeparatorVar`: `ℝ≥0` variance parameters for
  the Scheuer–Yariv end-voltage attack and GAA's separator output.

## Main results

* `Papers.arxiv_1405_2034.klDiv_gaussianReal`: exact closed-form Kullback–Leibler divergence
  between two nondegenerate 1D real Gaussian measures `gaussianReal m₁ v₁` and
  `gaussianReal m₂ v₂`.
* `Papers.arxiv_1405_2034.klDiv_pi_const`: additivity of `klDiv` on `N`-fold i.i.d. product
  measures `Measure.pi (fun _ : Fin N ↦ μ)`.
* `Papers.arxiv_1405_2034.klDiv_gaussianReal_add_variance_lt`,
  `relVarDiff_add_const_lt`, `tvDist_gaussianReal_add_variance_le`: adding a common positive noise
  variance `c > 0` to distinct centered Gaussian variances strictly decreases relative variance
  difference and `N`-sample KL divergence (for all `N ≥ 1`) and cannot increase total variation
  distance.
* `Papers.arxiv_1405_2034.gaa_lossless_klDiv_lt_scheuerYariv` and
  `gaa_lossy_klDiv_lt_scheuerYariv`: main security comparison of Section 2.4 (`paper.md:220`),
  proving that GAA's scheme provides strictly less KL divergence (and strictly smaller relative
  variance difference) than the Scheuer–Yariv end-voltage attack in both lossless and lossy
  cables, and zero information (`gaa_zero_info_of_zero_impedance`) under Rel. (6).
* `Papers.arxiv_1405_2034.relVarDiff_lossy_lt_sq_div_mul`,
  `literal_eq24_arithmetic_disproof`, `eq24_exact_evaluation`,
  `eq24_gaa_circuit_relVarDiff_lt`: exact Eq. (24) relative mean-square bound and arithmetic
  note (`0.07² / 10⁷ = 4.9 × 10⁻¹⁰ < 10⁻⁸`, documenting the missing square in `paper.md:236`).
* `Papers.arxiv_1405_2034.bayesGuessProb_le_of_gaussianReal_pi`,
  `gaa_few_correlation_times_bound`, `gaa_sample_complexity_lower_bound`: unconditional Pinsker
  sample-complexity bounds refuting GAA's claim `p ≈ 1` over a few correlation times
  (`paper.md:108,239`).
-/

public section

namespace Papers.arxiv_1405_2034

open MeasureTheory InformationTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### Exact KL divergence of 1D real Gaussians and `N`-fold i.i.d. products -/

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Additivity of Kullback–Leibler divergence on binary products of probability measures. -/
theorem klDiv_prod_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (μ' ν' : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    klDiv (μ.prod μ') (ν.prod ν') = klDiv μ ν + klDiv μ' ν' := by
  have hprod : ∀ (ρ : Measure α) (σ : Measure β) [SFinite ρ] [SFinite σ],
      ρ.prod σ = ρ ⊗ₘ Kernel.const α σ := fun ρ σ _ _ ↦ by
    rw [Measure.compProd_const]
  rw [hprod μ μ', hprod ν ν', klDiv_compProd_eq_add, ← hprod μ μ', ← hprod μ ν']
  congr 1
  have hswap : (⇑(MeasurableEquiv.prodComm (α := α) (β := β))) = Prod.swap := rfl
  rw [← klDiv_map_measurableEquiv (μ.prod μ') (μ.prod ν') MeasurableEquiv.prodComm,
    hswap, Measure.prod_swap, Measure.prod_swap,
    ← Measure.compProd_const (μ := μ') (ν := μ),
    ← Measure.compProd_const (μ := ν') (ν := μ),
    klDiv_compProd_left]

/-- Additivity of Kullback–Leibler divergence on `N`-fold i.i.d. product measures
`Measure.pi (fun _ : Fin N ↦ μ)`. -/
theorem klDiv_pi_const {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N : ℕ) :
    klDiv (Measure.pi fun _ : Fin N ↦ μ) (Measure.pi fun _ : Fin N ↦ ν) =
      (N : ℝ≥0∞) * klDiv μ ν := by
  induction N with
  | zero =>
    have heq : (Measure.pi fun _ : Fin 0 ↦ μ) = Measure.pi fun _ : Fin 0 ↦ ν := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs_univ : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
          rwa [Subsingleton.elim y x]
        rw [hs_univ, measure_univ, measure_univ]
    rw [heq, klDiv_self]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hμ : (Measure.pi fun _ : Fin (n + 1) ↦ μ).map e =
        μ.prod (Measure.pi fun _ : Fin n ↦ μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).map_eq
    have hν : (Measure.pi fun _ : Fin (n + 1) ↦ ν).map e =
        ν.prod (Measure.pi fun _ : Fin n ↦ ν) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).map_eq
    rw [← klDiv_map_measurableEquiv _ _ e, hμ, hν, klDiv_prod_prod, ih]
    push_cast
    rw [add_mul, one_mul, add_comm]

private lemma integral_sub_sq_gaussianReal (m₁ m₂ : ℝ) (v₁ : ℝ≥0) :
    ∫ x, (x - m₂) ^ 2 ∂(gaussianReal m₁ v₁) = (v₁ : ℝ) + (m₁ - m₂) ^ 2 := by
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal m₁ v₁) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m₁ v₁) := hmem.integrable_sq
  have hlin : Integrable (fun x : ℝ ↦ x) (gaussianReal m₁ v₁) := hmem.integrable one_le_two
  have hint_sq : ∫ x, x ^ 2 ∂(gaussianReal m₁ v₁) = (v₁ : ℝ) + m₁ ^ 2 := by
    have hv := variance_eq_sub (μ := gaussianReal m₁ v₁) hmem
    rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at hv
    simp only [Pi.pow_apply] at hv
    linarith
  have hexp : (fun x : ℝ ↦ (x - m₂) ^ 2) =
      fun x ↦ x ^ 2 + (-(2 * m₂) * x + m₂ ^ 2) := by
    funext x; ring
  rw [hexp,
    integral_add hsq ((hlin.const_mul _).fun_add (integrable_const _)),
    integral_add (hlin.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    hint_sq, integral_id_gaussianReal]
  ring

/-- Exact closed-form Kullback–Leibler divergence between two nondegenerate 1D real Gaussian
measures:
`klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =`
`  ENNReal.ofReal ((Real.log (v₂ / v₁) + (v₁ + (m₁ - m₂) ^ 2) / v₂ - 1) / 2)`. -/
theorem klDiv_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal ((Real.log ((v₂ : ℝ) / (v₁ : ℝ)) +
        ((v₁ : ℝ) + (m₁ - m₂) ^ 2) / (v₂ : ℝ) - 1) / 2) := by
  have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hac₁ : gaussianReal m₁ v₁ ≪ volume := gaussianReal_absolutelyContinuous m₁ hv₁
  have hac₂ : gaussianReal m₂ v₂ ≪ volume := gaussianReal_absolutelyContinuous m₂ hv₂
  have hac₂' : volume ≪ gaussianReal m₂ v₂ := gaussianReal_absolutelyContinuous' m₂ hv₂
  have h12 : gaussianReal m₁ v₁ ≪ gaussianReal m₂ v₂ := hac₁.trans hac₂'
  have hrn_div : (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₂ v₂]
      fun x ↦ (gaussianReal m₁ v₁).rnDeriv volume x /
        (gaussianReal m₂ v₂).rnDeriv volume x :=
    Measure.rnDeriv_eq_div hac₁ hac₂
  have hrn_ae : (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₁ v₁]
      fun x ↦ gaussianPDF m₁ v₁ x / gaussianPDF m₂ v₂ x := by
    have h1 := hac₁ (rnDeriv_gaussianReal m₁ v₁)
    have h2 := hac₁ (rnDeriv_gaussianReal m₂ v₂)
    filter_upwards [h12 hrn_div, h1, h2] with x hx hx1 hx2
    rw [hx, hx1, hx2]
  let f : ℝ → ℝ := fun x ↦
    Real.log ((v₂ : ℝ) / (v₁ : ℝ)) / 2 +
      ((x - m₂) ^ 2 / (2 * (v₂ : ℝ)) - (x - m₁) ^ 2 / (2 * (v₁ : ℝ)))
  have hllr_ae : llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₁ v₁] f := by
    filter_upwards [hrn_ae] with x hx
    rw [llr_def]
    dsimp only
    rw [hx]
    have hp₁ : 0 < gaussianPDFReal m₁ v₁ x := gaussianPDFReal_pos m₁ v₁ x hv₁
    have hp₂ : 0 < gaussianPDFReal m₂ v₂ x := gaussianPDFReal_pos m₂ v₂ x hv₂
    have htoReal : (gaussianPDF m₁ v₁ x / gaussianPDF m₂ v₂ x).toReal =
        gaussianPDFReal m₁ v₁ x / gaussianPDFReal m₂ v₂ x := by
      simp only [gaussianPDF, ENNReal.toReal_div, ENNReal.toReal_ofReal hp₁.le,
        ENNReal.toReal_ofReal hp₂.le]
    rw [htoReal, gaussianPDFReal_def, gaussianPDFReal_def]
    have hratio : ((√(2 * π * (v₁ : ℝ)))⁻¹ * Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ)))) /
        ((√(2 * π * (v₂ : ℝ)))⁻¹ * Real.exp (-(x - m₂) ^ 2 / (2 * (v₂ : ℝ)))) =
        √((v₂ : ℝ) / (v₁ : ℝ)) *
          Real.exp ((x - m₂) ^ 2 / (2 * (v₂ : ℝ)) - (x - m₁) ^ 2 / (2 * (v₁ : ℝ))) := by
      rw [div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg]
      have hsq : (√(2 * π * (v₁ : ℝ)))⁻¹ * √(2 * π * (v₂ : ℝ)) = √((v₂ : ℝ) / (v₁ : ℝ)) := by
        rw [inv_mul_eq_div, ← Real.sqrt_div (by positivity)]
        congr 1
        have h2π : (2 * π : ℝ) ≠ 0 := by positivity
        field_simp [h2π, hv₁_pos.ne']
      calc
        (√(2 * π * (v₁ : ℝ)))⁻¹ * Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ))) *
            (√(2 * π * (v₂ : ℝ)) * Real.exp (-(-(x - m₂) ^ 2 / (2 * (v₂ : ℝ))))) =
            ((√(2 * π * (v₁ : ℝ)))⁻¹ * √(2 * π * (v₂ : ℝ))) *
              (Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ))) *
                Real.exp (-(-(x - m₂) ^ 2 / (2 * (v₂ : ℝ))))) := by ring
        _ = √((v₂ : ℝ) / (v₁ : ℝ)) *
              Real.exp ((x - m₂) ^ 2 / (2 * (v₂ : ℝ)) - (x - m₁) ^ 2 / (2 * (v₁ : ℝ))) := by
          rw [hsq, ← Real.exp_add]
          congr 2
          ring
    rw [hratio, Real.log_mul (Real.sqrt_pos.mpr (div_pos hv₂_pos hv₁_pos)).ne'
      (Real.exp_pos _).ne', Real.log_sqrt (div_pos hv₂_pos hv₁_pos).le, Real.log_exp]
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal m₁ v₁) := memLp_id_gaussianReal 2
  have hsub_int : ∀ m : ℝ, Integrable (fun x : ℝ ↦ (x - m) ^ 2) (gaussianReal m₁ v₁) := fun m ↦ by
    have hfun : (fun x : ℝ ↦ (x - m) ^ 2) = fun x ↦ x ^ 2 + (-(2 * m) * x + m ^ 2) := by
      funext x; ring
    rw [hfun]
    exact hmem.integrable_sq.fun_add
      (((hmem.integrable one_le_two).const_mul _).fun_add (integrable_const _))
  have hf_diff_int : Integrable
      (fun x : ℝ ↦ (x - m₂) ^ 2 / (2 * (v₂ : ℝ)) - (x - m₁) ^ 2 / (2 * (v₁ : ℝ)))
      (gaussianReal m₁ v₁) :=
    ((hsub_int m₂).div_const _).sub ((hsub_int m₁).div_const _)
  have hf_int : Integrable f (gaussianReal m₁ v₁) := (integrable_const _).fun_add hf_diff_int
  have hllr_int : Integrable (llr (gaussianReal m₁ v₁) (gaussianReal m₂ v₂))
      (gaussianReal m₁ v₁) := hf_int.congr hllr_ae.symm
  rw [klDiv_of_ac_of_integrable h12 hllr_int]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr_ae]
  have hint_f : ∫ x, f x ∂(gaussianReal m₁ v₁) =
      (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + ((v₁ : ℝ) + (m₁ - m₂) ^ 2) / (v₂ : ℝ) - 1) / 2 := by
    simp only [f]
    rw [integral_add (integrable_const _) hf_diff_int,
      integral_sub ((hsub_int m₂).div_const _) ((hsub_int m₁).div_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, integral_div,
      integral_sub_sq_gaussianReal m₁ m₂ v₁, integral_sub_sq_gaussianReal m₁ m₁ v₁,
      sub_self, zero_pow two_ne_zero, add_zero]
    field_simp [hv₁_pos.ne', hv₂_pos.ne']
    ring
  rw [hint_f]

/-- Centered 1D real Gaussian KL divergence as a function of the variance ratio `v₁ / v₂`. -/
theorem klDiv_gaussianReal_zero {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal 0 v₁) (gaussianReal 0 v₂) =
      ENNReal.ofReal (((v₁ : ℝ) / (v₂ : ℝ) - 1 - Real.log ((v₁ : ℝ) / (v₂ : ℝ))) / 2) := by
  have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  rw [klDiv_gaussianReal 0 0 hv₁ hv₂, sub_self, zero_pow two_ne_zero, add_zero]
  congr 1
  have hlog : Real.log ((v₂ : ℝ) / (v₁ : ℝ)) = -Real.log ((v₁ : ℝ) / (v₂ : ℝ)) := by
    rw [Real.log_div hv₂_pos.ne' hv₁_pos.ne', Real.log_div hv₁_pos.ne' hv₂_pos.ne']
    ring
  rw [hlog]
  ring

/-! ### Elementary log inequalities and strict additive-variance contraction -/

private lemma sub_one_sub_log_strictAntiOn :
    StrictAntiOn (fun r : ℝ ↦ r - 1 - Real.log r) (Set.Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
  · intro r hr
    exact ((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log hr.1.ne')).continuousWithinAt
  · intro r hr
    rw [interior_Ioc] at hr
    have hd : HasDerivAt (fun t : ℝ ↦ t - 1 - Real.log t) (1 - r⁻¹) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 r := (hasDerivAt_id' r).sub_const 1
      exact h1.fun_sub (Real.hasDerivAt_log hr.1.ne')
    rw [hd.deriv]
    have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr.1).mpr hr.2
    linarith

private lemma sub_one_sub_log_strictMonoOn :
    StrictMonoOn (fun r : ℝ ↦ r - 1 - Real.log r) (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · intro r hr
    have hr0 : (r : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp hr]
    exact ((continuousAt_id.sub continuousAt_const).sub
      (Real.continuousAt_log hr0)).continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    have hr0 : (0 : ℝ) < r := by linarith [Set.mem_Ioi.mp hr]
    have hd : HasDerivAt (fun t : ℝ ↦ t - 1 - Real.log t) (1 - r⁻¹) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 r := (hasDerivAt_id' r).sub_const 1
      exact h1.fun_sub (Real.hasDerivAt_log hr0.ne')
    rw [hd.deriv]
    have hinv : r⁻¹ < 1 := (inv_lt_one₀ hr0).mpr hr
    linarith

/-- Nonnegativity of `r - 1 - log r` for `r > 0`. -/
theorem sub_one_sub_log_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ r - 1 - Real.log r := by
  have h := Real.log_le_sub_one_of_pos hr
  linarith

/-- Quadratic upper bound `r - 1 - log r ≤ (r - 1) ^ 2 / 2` for `r ≥ 1`. -/
theorem sub_one_sub_log_le_half_sq {r : ℝ} (hr : 1 ≤ r) :
    r - 1 - Real.log r ≤ (r - 1) ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 / 2 - (t - 1 - Real.log t)
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro t ht
      have ht0 : (t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have hc1 : ContinuousAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) t :=
        ((continuousAt_id.sub continuousAt_const).pow 2).div_const 2
      have hc2 : ContinuousAt (fun s : ℝ ↦ s - 1 - Real.log s) t :=
        (continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log ht0)
      exact (hc1.sub hc2).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) (t - 1) t := by
        have hp := ((hasDerivAt_id' t).sub_const 1).pow 2
        convert hp.div_const 2 using 1
        ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ s - 1 - Real.log s) (1 - t⁻¹) t :=
        ((hasDerivAt_id' t).sub_const 1).fun_sub (Real.hasDerivAt_log ht0.ne')
      exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) (t - 1) t := by
        have hp := ((hasDerivAt_id' t).sub_const 1).pow 2
        convert hp.div_const 2 using 1
        ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ s - 1 - Real.log s) (1 - t⁻¹) t :=
        ((hasDerivAt_id' t).sub_const 1).fun_sub (Real.hasDerivAt_log ht0.ne')
      rw [(hd1.fun_sub hd2).deriv]
      have heq : (t - 1) - (1 - t⁻¹) = (t - 1) ^ 2 / t := by
        field_simp [ht0.ne']
      rw [heq]
      positivity
  have h1 : g 1 ≤ g r := hmono (Set.mem_Ici.mpr le_rfl) hr hr
  simp only [g, sub_self, zero_pow two_ne_zero, zero_div, Real.log_one] at h1
  linarith

/-- Adding a strictly positive common variance `c > 0` to two distinct positive Gaussian variances
`v₁ ≠ v₂` strictly decreases their Kullback–Leibler divergence. -/
theorem klDiv_gaussianReal_add_variance_lt {v₁ v₂ c : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) (hc : 0 < c) :
    klDiv (gaussianReal 0 (v₁ + c)) (gaussianReal 0 (v₂ + c)) <
      klDiv (gaussianReal 0 v₁) (gaussianReal 0 v₂) := by
  have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
  have h1c : v₁ + c ≠ 0 := by positivity
  have h2c : v₂ + c ≠ 0 := by positivity
  rw [klDiv_gaussianReal_zero h1c h2c, klDiv_gaussianReal_zero hv₁ hv₂]
  set r := (v₁ : ℝ) / (v₂ : ℝ)
  set r' := ((v₁ : ℝ) + (c : ℝ)) / ((v₂ : ℝ) + (c : ℝ))
  have hr_pos : 0 < r := div_pos hv₁_pos hv₂_pos
  have hr'_pos : 0 < r' := div_pos (by linarith) (by linarith)
  have hstrict : r' - 1 - Real.log r' < r - 1 - Real.log r := by
    rcases lt_or_gt_of_ne (NNReal.coe_injective.ne hne) with hlt | hgt
    · have hr_lt1 : r < 1 := (div_lt_one hv₂_pos).mpr hlt
      have hr'_lt1 : r' < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hr_lt_r' : r < r' := by
        simp only [r, r']
        rw [div_lt_div_iff₀ hv₂_pos (by linarith)]
        nlinarith
      exact sub_one_sub_log_strictAntiOn ⟨hr_pos, hr_lt1.le⟩ ⟨hr'_pos, hr'_lt1.le⟩ hr_lt_r'
    · have hr_gt1 : 1 < r := (one_lt_div hv₂_pos).mpr hgt
      have hr'_gt1 : 1 < r' := (one_lt_div (by linarith)).mpr (by linarith)
      have hr'_lt_r : r' < r := by
        simp only [r, r']
        rw [div_lt_div_iff₀ (by linarith) hv₂_pos]
        nlinarith
      exact sub_one_sub_log_strictMonoOn hr'_gt1.le hr_gt1.le hr'_lt_r
  have hpos_rhs : 0 < (r - 1 - Real.log r) / 2 := by
    have hnn := sub_one_sub_log_nonneg hr'_pos
    linarith
  have hcast : (((v₁ + c : ℝ≥0) : ℝ) / ((v₂ + c : ℝ≥0) : ℝ)) = r' := by
    simp only [NNReal.coe_add, r']
  rw [hcast]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr (by linarith)

/-- Strict contraction of `N`-fold i.i.d. centered Gaussian KL divergence under common additive
variance shift `c > 0`, for every `N ≥ 1`. -/
theorem klDiv_pi_gaussianReal_add_variance_lt {v₁ v₂ c : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    klDiv (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (v₁ + c))
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (v₂ + c)) <
      klDiv (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₁)
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₂) := by
  rw [klDiv_pi_const, klDiv_pi_const, mul_comm (N : ℝ≥0∞), mul_comm (N : ℝ≥0∞)]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  exact ENNReal.mul_lt_mul_left hN0 hNtop
    (klDiv_gaussianReal_add_variance_lt hv₁ hv₂ hne hc)

/-- Data-processing contraction of total variation distance under adding an independent centered
Gaussian noise `gaussianReal 0 c` (`v₁, v₂ ↦ v₁ + c, v₂ + c`). -/
theorem tvDist_gaussianReal_add_variance_le (v₁ v₂ c : ℝ≥0) :
    tvDist (gaussianReal 0 (v₁ + c)) (gaussianReal 0 (v₂ + c)) ≤
      tvDist (gaussianReal 0 v₁) (gaussianReal 0 v₂) := by
  by_cases hv₁ : v₁ = 0
  · subst hv₁
    by_cases hv₂ : v₂ = 0
    · subst hv₂; simp
    · have hmut0 : gaussianReal 0 0 ⟂ₘ gaussianReal 0 v₂ := by
        refine ⟨{0}ᶜ, (measurableSet_singleton 0).compl, ?_, ?_⟩
        · rw [gaussianReal_zero_var]; simp
        · rw [compl_compl]
          exact (gaussianReal_absolutelyContinuous 0 hv₂) Real.volume_singleton
      rw [tvDist_of_mutuallySingular hmut0, probReal_univ, probReal_univ]
      have hle := tvDist_le_add (μ := gaussianReal 0 (0 + c)) (ν := gaussianReal 0 (v₂ + c))
      simpa only [probReal_univ] using hle
  · by_cases hv₂ : v₂ = 0
    · subst hv₂
      rw [tvDist_comm, tvDist_comm (gaussianReal 0 v₁)]
      have hmut0 : gaussianReal 0 0 ⟂ₘ gaussianReal 0 v₁ := by
        refine ⟨{0}ᶜ, (measurableSet_singleton 0).compl, ?_, ?_⟩
        · rw [gaussianReal_zero_var]; simp
        · rw [compl_compl]
          exact (gaussianReal_absolutelyContinuous 0 hv₁) Real.volume_singleton
      rw [tvDist_of_mutuallySingular hmut0, probReal_univ, probReal_univ]
      have hle := tvDist_le_add (μ := gaussianReal 0 (0 + c)) (ν := gaussianReal 0 (v₁ + c))
      simpa only [probReal_univ] using hle
    · have hconv₁ : gaussianReal 0 (v₁ + c) =
          Measure.map (fun p : ℝ × ℝ ↦ p.1 + p.2)
            ((gaussianReal 0 v₁).prod (gaussianReal 0 c)) := by
        have h := (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v₁) (v₂ := c)).symm
        rw [zero_add] at h
        exact h
      have hconv₂ : gaussianReal 0 (v₂ + c) =
          Measure.map (fun p : ℝ × ℝ ↦ p.1 + p.2)
            ((gaussianReal 0 v₂).prod (gaussianReal 0 c)) := by
        have h := (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v₂) (v₂ := c)).symm
        rw [zero_add] at h
        exact h
      rw [hconv₁, hconv₂]
      refine (tvDist_map_le _ _ (measurable_fst.add measurable_snd)).trans ?_
      have h12 : gaussianReal 0 v₁ ≪ gaussianReal 0 v₂ :=
        (gaussianReal_absolutelyContinuous 0 hv₁).trans
          (gaussianReal_absolutelyContinuous' 0 hv₂)
      have hprod_ac : (gaussianReal 0 v₁).prod (gaussianReal 0 c) ≪
          (gaussianReal 0 v₂).prod (gaussianReal 0 c) :=
        h12.prod Measure.AbsolutelyContinuous.rfl
      rw [tvDist_eq_integral_abs_rnDeriv_of_ac hprod_ac,
        tvDist_eq_integral_abs_rnDeriv_of_ac h12]
      have hrn : ((gaussianReal 0 v₁).prod (gaussianReal 0 c)).rnDeriv
          ((gaussianReal 0 v₂).prod (gaussianReal 0 c))
          =ᵐ[(gaussianReal 0 v₂).prod (gaussianReal 0 c)]
          fun p ↦ (gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) p.1 := by
        have h1 : ((gaussianReal 0 v₂).prod (gaussianReal 0 c)).withDensity
            (fun p ↦ (gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) p.1) =
            (gaussianReal 0 v₁).prod (gaussianReal 0 c) := by
          ext s hs
          have hind_meas : AEMeasurable
              (s.indicator (fun p : ℝ × ℝ ↦ (gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) p.1))
              ((gaussianReal 0 v₂).prod (gaussianReal 0 c)) :=
            (((Measure.measurable_rnDeriv _ _).comp measurable_fst).indicator hs).aemeasurable
          rw [withDensity_apply _ hs, ← lintegral_indicator hs,
            lintegral_prod _ hind_meas, Measure.prod_apply hs]
          calc
            ∫⁻ x, ∫⁻ y, s.indicator
                (fun p : ℝ × ℝ ↦ (gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) p.1) (x, y)
                ∂gaussianReal 0 c ∂gaussianReal 0 v₂ =
              ∫⁻ x, (gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) x *
                gaussianReal 0 c (Prod.mk x ⁻¹' s) ∂gaussianReal 0 v₂ := by
              congr 1; funext x
              have hsec : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
              have hind : (fun y ↦ s.indicator
                  (fun p : ℝ × ℝ ↦ (gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) p.1) (x, y)) =
                  (Prod.mk x ⁻¹' s).indicator
                    (fun _ ↦ (gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) x) := by
                funext y
                by_cases hy : (x, y) ∈ s <;> simp [hy]
              rw [hind, lintegral_indicator_const hsec]
            _ = ∫⁻ x, gaussianReal 0 c (Prod.mk x ⁻¹' s) ∂(gaussianReal 0 v₂).withDensity
                  ((gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂)) := by
              rw [lintegral_withDensity_eq_lintegral_mul₀
                (Measure.measurable_rnDeriv _ _).aemeasurable
                (measurable_measure_prodMk_left hs).aemeasurable]
              rfl
            _ = ∫⁻ x, gaussianReal 0 c (Prod.mk x ⁻¹' s) ∂gaussianReal 0 v₁ := by
              rw [Measure.withDensity_rnDeriv_eq _ _ h12]
        have hrn_wd := Measure.rnDeriv_withDensity ((gaussianReal 0 v₂).prod (gaussianReal 0 c))
          (f := fun p : ℝ × ℝ ↦ (gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) p.1)
          ((Measure.measurable_rnDeriv _ _).comp measurable_fst)
        rwa [h1] at hrn_wd
      have hcongr : (fun p : ℝ × ℝ ↦ |1 - (((gaussianReal 0 v₁).prod (gaussianReal 0 c)).rnDeriv
            ((gaussianReal 0 v₂).prod (gaussianReal 0 c)) p).toReal|)
          =ᵐ[(gaussianReal 0 v₂).prod (gaussianReal 0 c)]
          fun p ↦ |1 - ((gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) p.1).toReal| := by
        filter_upwards [hrn] with p hp
        rw [hp]
      rw [integral_congr_ae hcongr]
      have hint_base : Integrable
          (fun x ↦ |1 - ((gaussianReal 0 v₁).rnDeriv (gaussianReal 0 v₂) x).toReal|)
          (gaussianReal 0 v₂) :=
        ((integrable_const (1 : ℝ)).sub
          (Measure.integrable_toReal_rnDeriv (μ := gaussianReal 0 v₁) (ν := gaussianReal 0 v₂))).abs
      rw [integral_prod _ (hint_base.comp_fst (gaussianReal 0 c))]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, le_refl]

/-! ### Relative variance difference and Section 2.4 security comparison -/

/-- Relative variance difference `|v₁ - v₂| / max v₁ v₂` between two positive variances. -/
noncomputable def relVarDiff (v₁ v₂ : ℝ) : ℝ := |v₁ - v₂| / max v₁ v₂

/-- Adding a common positive variance `c > 0` strictly decreases `relVarDiff` for distinct
variances with `0 < v₁`. -/
theorem relVarDiff_add_const_lt {v₁ v₂ c : ℝ} (hv₁ : 0 < v₁)
    (hne : v₁ ≠ v₂) (hc : 0 < c) :
    relVarDiff (v₁ + c) (v₂ + c) < relVarDiff v₁ v₂ := by
  simp only [relVarDiff]
  have hsub : v₁ + c - (v₂ + c) = v₁ - v₂ := by ring
  have hmax : max (v₁ + c) (v₂ + c) = max v₁ v₂ + c := max_add_add_right v₁ v₂ c
  rw [hsub, hmax]
  have hnum : 0 < |v₁ - v₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hden : 0 < max v₁ v₂ := lt_max_of_lt_left hv₁
  exact div_lt_div_of_pos_left hnum hden (by linarith)

/-- `KLJNLoop.voltage1PSD` and `voltage2PSD` are strictly distinct whenever `R_A ≠ R_B`,
`Z_c ≠ 0`, and `α > 0`. -/
theorem KLJNLoop.voltage1PSD_ne_voltage2PSD (c : KLJNLoop) {α : ℝ}
    (hα : 0 < α) (hZ : c.Z_c ≠ 0) (hne : c.R_A ≠ c.R_B) :
    c.voltage1PSD α ≠ c.voltage2PSD α := by
  intro heq
  have hdiff := c.voltage1PSD_sub_voltage2PSD α
  rw [heq, sub_self] at hdiff
  have hnum : α * ‖c.Z_c‖ ^ 2 * (c.R_A - c.R_B) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)))
      (sub_ne_zero.mpr hne)
  exact (div_ne_zero hnum c.norm_sq_totalImpedance_pos.ne') hdiff.symm

/-- Nonnegative real variance parameter `S_{U_2}` of the Scheuer–Yariv end-voltage observation on a
KLJN loop `c` with Johnson–Nyquist scale `α > 0`. -/
noncomputable def scheuerYarivVar (c : KLJNLoop) {α : ℝ} (hα : 0 < α) : ℝ≥0 :=
  ⟨c.voltage2PSD α, (c.voltage2PSD_pos hα).le⟩

/-- Nonnegative real variance parameter `S_{U_2} + γ² S_I` of GAA's separator output with current
gain `γ` (`γ = R_g` in the lossless cable; `γ = R_g R_c / (ω L_c)` in the lossy cable). -/
noncomputable def gaaSeparatorVar (c : KLJNLoop) {α : ℝ} (hα : 0 < α) (γ : ℝ) : ℝ≥0 :=
  scheuerYarivVar c hα + ⟨γ ^ 2 * c.currentPSD α, mul_nonneg (sq_nonneg γ) (c.currentPSD_pos hα).le⟩

/-- **Main Security Comparison — Lossless Cable (Section 2.4, `paper.md:220`)**:
For a lossless inductive cable (`Z_c = j ω L_c`, `ω ≠ 0`, `L_c ≠ 0`) with mixed resistors
`R_L ≠ R_H` and any guessed resistance `R_g ≠ 0`:
1. The relative variance difference of GAA's lossless separator output between bit states
   `(R_L, R_H)` and `(R_H, R_L)` is **strictly smaller** than that of the Scheuer–Yariv
   end-voltage attack.
2. For every `N ≥ 1` independent correlation times, the KL divergence of GAA's Gaussian output
   distributions is **strictly smaller** than that of the Scheuer–Yariv end-voltage attack.
3. The single-sample total variation distance of GAA's Gaussian output is at most that of the
   Scheuer–Yariv attack. -/
theorem gaa_lossless_klDiv_lt_scheuerYariv {R_L R_H ω L_c α R_g : ℝ}
    (hL : 0 < R_L) (hH : 0 < R_H) (hne : R_L ≠ R_H)
    (hω : ω ≠ 0) (hLc : L_c ≠ 0) (hα : 0 < α) (hRg : R_g ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    relVarDiff (gaaSeparatorVar (KLJNLoop.lossless R_L R_H hL hH ω L_c) hα R_g : ℝ)
        (gaaSeparatorVar (KLJNLoop.lossless R_L R_H hL hH ω L_c).swap hα R_g : ℝ) <
      relVarDiff (scheuerYarivVar (KLJNLoop.lossless R_L R_H hL hH ω L_c) hα : ℝ)
        (scheuerYarivVar (KLJNLoop.lossless R_L R_H hL hH ω L_c).swap hα : ℝ) ∧
      klDiv
          (Measure.pi fun _ : Fin N ↦
            gaussianReal 0 (gaaSeparatorVar (KLJNLoop.lossless R_L R_H hL hH ω L_c) hα R_g))
          (Measure.pi fun _ : Fin N ↦
            gaussianReal 0 (gaaSeparatorVar (KLJNLoop.lossless R_L R_H hL hH ω L_c).swap hα R_g)) <
        klDiv
          (Measure.pi fun _ : Fin N ↦
            gaussianReal 0 (scheuerYarivVar (KLJNLoop.lossless R_L R_H hL hH ω L_c) hα))
          (Measure.pi fun _ : Fin N ↦
            gaussianReal 0 (scheuerYarivVar (KLJNLoop.lossless R_L R_H hL hH ω L_c).swap hα)) ∧
      tvDist
          (gaussianReal 0 (gaaSeparatorVar (KLJNLoop.lossless R_L R_H hL hH ω L_c) hα R_g))
          (gaussianReal 0 (gaaSeparatorVar (KLJNLoop.lossless R_L R_H hL hH ω L_c).swap hα R_g)) ≤
        tvDist
          (gaussianReal 0 (scheuerYarivVar (KLJNLoop.lossless R_L R_H hL hH ω L_c) hα))
          (gaussianReal 0 (scheuerYarivVar (KLJNLoop.lossless R_L R_H hL hH ω L_c).swap hα)) := by
  set c := KLJNLoop.lossless R_L R_H hL hH ω L_c
  set vSY0 := scheuerYarivVar c hα
  set vSY1 := scheuerYarivVar c.swap hα
  set extra : ℝ≥0 := ⟨R_g ^ 2 * c.currentPSD α, mul_nonneg (sq_nonneg R_g) (c.currentPSD_pos hα).le⟩
  have hgaa0 : gaaSeparatorVar c hα R_g = vSY0 + extra := rfl
  have hgaa1 : gaaSeparatorVar c.swap hα R_g = vSY1 + extra := by
    apply NNReal.coe_injective
    simp only [gaaSeparatorVar, vSY1, extra, c.currentPSD_swap]
  have hZc_ne : c.Z_c ≠ 0 := by
    simp only [c, KLJNLoop.lossless_Z_c]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hω hLc))
  have hc_ne : c.R_A ≠ c.R_B := by
    simpa only [c, KLJNLoop.lossless_R_A, KLJNLoop.lossless_R_B] using hne
  have hv_ne_real : (vSY0 : ℝ) ≠ (vSY1 : ℝ) := by
    simp only [vSY0, vSY1, scheuerYarivVar, c.voltage2PSD_swap]
    exact (c.voltage1PSD_ne_voltage2PSD hα hZc_ne hc_ne).symm
  have hv_ne : vSY0 ≠ vSY1 := fun h ↦ hv_ne_real (congrArg NNReal.toReal h)
  have hv0_pos : 0 < (vSY0 : ℝ) := c.voltage2PSD_pos hα
  have hv1_pos : 0 < (vSY1 : ℝ) := c.swap.voltage2PSD_pos hα
  have hv0_ne : vSY0 ≠ 0 := NNReal.coe_ne_zero.mp hv0_pos.ne'
  have hv1_ne : vSY1 ≠ 0 := NNReal.coe_ne_zero.mp hv1_pos.ne'
  have hextra_pos : 0 < (extra : ℝ) := mul_pos (sq_pos_of_ne_zero hRg) (c.currentPSD_pos hα)
  have hextra_nn_pos : 0 < extra := NNReal.coe_pos.mp hextra_pos
  rw [hgaa0, hgaa1]
  refine ⟨?_, klDiv_pi_gaussianReal_add_variance_lt hv0_ne hv1_ne hv_ne hextra_nn_pos hN,
    tvDist_gaussianReal_add_variance_le vSY0 vSY1 extra⟩
  simpa only [NNReal.coe_add] using relVarDiff_add_const_lt hv0_pos hv_ne_real hextra_pos

/-- **Main Security Comparison — Lossy Cable (Section 2.4, `paper.md:220`)**:
For a loss-dominated resistive cable (`Z_c = R_c > 0`) with mixed resistors `R_L ≠ R_H`,
nonzero frequency `ω`, assumed inductance `L_c ≠ 0`, and guessed resistance `R_g ≠ 0`:
1. The relative variance difference of GAA's lossy separator Eq. (22) output between bit states
   `(R_L, R_H)` and `(R_H, R_L)` is **strictly smaller** than that of the Scheuer–Yariv
   end-voltage attack.
2. For every `N ≥ 1` independent correlation times, the KL divergence of GAA's Gaussian output
   distributions is **strictly smaller** than that of the Scheuer–Yariv end-voltage attack.
3. The single-sample total variation distance is at most that of the Scheuer–Yariv attack. -/
theorem gaa_lossy_klDiv_lt_scheuerYariv {R_L R_H R_c ω L_c α R_g : ℝ}
    (hL : 0 < R_L) (hH : 0 < R_H) (hne : R_L ≠ R_H) (hRc : 0 < R_c)
    (hω : ω ≠ 0) (hLc : L_c ≠ 0) (hα : 0 < α) (hRg : R_g ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    relVarDiff
        (gaaSeparatorVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le) hα (R_g * R_c / (ω * L_c)) : ℝ)
        (gaaSeparatorVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le).swap hα
          (R_g * R_c / (ω * L_c)) : ℝ) <
      relVarDiff (scheuerYarivVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le) hα : ℝ)
        (scheuerYarivVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le).swap hα : ℝ) ∧
      klDiv
          (Measure.pi fun _ : Fin N ↦
            gaussianReal 0 (gaaSeparatorVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le) hα
              (R_g * R_c / (ω * L_c))))
          (Measure.pi fun _ : Fin N ↦
            gaussianReal 0 (gaaSeparatorVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le).swap hα
              (R_g * R_c / (ω * L_c)))) <
        klDiv
          (Measure.pi fun _ : Fin N ↦
            gaussianReal 0 (scheuerYarivVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le) hα))
          (Measure.pi fun _ : Fin N ↦
            gaussianReal 0 (scheuerYarivVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le).swap hα)) ∧
      tvDist
          (gaussianReal 0 (gaaSeparatorVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le) hα
            (R_g * R_c / (ω * L_c))))
          (gaussianReal 0 (gaaSeparatorVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le).swap hα
            (R_g * R_c / (ω * L_c)))) ≤
        tvDist
          (gaussianReal 0 (scheuerYarivVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le) hα))
          (gaussianReal 0 (scheuerYarivVar (KLJNLoop.lossy R_L R_H R_c hL hH hRc.le).swap hα)) := by
  set c := KLJNLoop.lossy R_L R_H R_c hL hH hRc.le
  set γ := R_g * R_c / (ω * L_c)
  set vSY0 := scheuerYarivVar c hα
  set vSY1 := scheuerYarivVar c.swap hα
  set extra : ℝ≥0 := ⟨γ ^ 2 * c.currentPSD α, mul_nonneg (sq_nonneg γ) (c.currentPSD_pos hα).le⟩
  have hgaa0 : gaaSeparatorVar c hα γ = vSY0 + extra := rfl
  have hgaa1 : gaaSeparatorVar c.swap hα γ = vSY1 + extra := by
    apply NNReal.coe_injective
    simp only [gaaSeparatorVar, vSY1, extra, c.currentPSD_swap]
  have hZc_ne : c.Z_c ≠ 0 := by
    simp only [c, KLJNLoop.lossy_Z_c]
    exact Complex.ofReal_ne_zero.mpr hRc.ne'
  have hc_ne : c.R_A ≠ c.R_B := by
    simpa only [c, KLJNLoop.lossy_R_A, KLJNLoop.lossy_R_B] using hne
  have hv_ne_real : (vSY0 : ℝ) ≠ (vSY1 : ℝ) := by
    simp only [vSY0, vSY1, scheuerYarivVar, c.voltage2PSD_swap]
    exact (c.voltage1PSD_ne_voltage2PSD hα hZc_ne hc_ne).symm
  have hv_ne : vSY0 ≠ vSY1 := fun h ↦ hv_ne_real (congrArg NNReal.toReal h)
  have hv0_pos : 0 < (vSY0 : ℝ) := c.voltage2PSD_pos hα
  have hv1_pos : 0 < (vSY1 : ℝ) := c.swap.voltage2PSD_pos hα
  have hv0_ne : vSY0 ≠ 0 := NNReal.coe_ne_zero.mp hv0_pos.ne'
  have hv1_ne : vSY1 ≠ 0 := NNReal.coe_ne_zero.mp hv1_pos.ne'
  have hcoeff_ne : γ ≠ 0 := div_ne_zero (mul_ne_zero hRg hRc.ne') (mul_ne_zero hω hLc)
  have hextra_pos : 0 < (extra : ℝ) := mul_pos (sq_pos_of_ne_zero hcoeff_ne) (c.currentPSD_pos hα)
  have hextra_nn_pos : 0 < extra := NNReal.coe_pos.mp hextra_pos
  rw [hgaa0, hgaa1]
  refine ⟨?_, klDiv_pi_gaussianReal_add_variance_lt hv0_ne hv1_ne hv_ne hextra_nn_pos hN,
    tvDist_gaussianReal_add_variance_le vSY0 vSY1 extra⟩
  simpa only [NNReal.coe_add] using relVarDiff_add_const_lt hv0_pos hv_ne_real hextra_pos

/-- Eve's binary Bayes guessing probability `(μ₀.real sᶜ + μ₁.real s) / 2` for deciding between
equiprobable hypotheses `μ₀` and `μ₁` using a measurable acceptance region `s` for `μ₁`. -/
noncomputable def bayesGuessProb {α : Type*} [MeasurableSpace α]
    (μ₀ μ₁ : Measure α) (s : Set α) : ℝ :=
  (μ₀.real sᶜ + μ₁.real s) / 2

/-- Identity `bayesGuessProb μ₀ μ₁ s = 1 / 2 + (μ₁.real s - μ₀.real s) / 2` for a probability
measure `μ₀` and measurable `s`. -/
theorem bayesGuessProb_eq_half_add {α : Type*} [MeasurableSpace α]
    (μ₀ μ₁ : Measure α) [IsProbabilityMeasure μ₀]
    {s : Set α} (hs : MeasurableSet s) :
    bayesGuessProb μ₀ μ₁ s = 1 / 2 + (μ₁.real s - μ₀.real s) / 2 := by
  simp only [bayesGuessProb, probReal_compl_eq_one_sub hs]
  ring

/-- When the two bit-state output distributions coincide (`μ₀ = μ₁`), every measurable decision
rule achieves guessing probability exactly `1 / 2` (unconditional security). -/
theorem bayesGuessProb_eq_half_of_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    bayesGuessProb μ μ s = 1 / 2 := by
  rw [bayesGuessProb_eq_half_add μ μ hs, sub_self, zero_div, add_zero]

/-- **Ideal Zero-Impedance Limit Security (Sections 2.2–2.4, Rel. 6, `paper.md:199,220`)**:
When Rel. (6) holds exactly (`Z_c = 0`), GAA's separator output variance `S_{U_2} + γ² S_I` is
strictly invariant under swapping `(R_L, R_H) ↔ (R_H, R_L)`, so the two bit-state Gaussian
distributions are identical: `klDiv = 0`, and `bayesGuessProb = 1 / 2` on any `N` samples and any
measurable test `s`. -/
theorem gaa_zero_info_of_zero_impedance (c : KLJNLoop) (hZ : c.Z_c = 0) {α : ℝ} (hα : 0 < α)
    (γ : ℝ) (N : ℕ) {s : Set (Fin N → ℝ)} (hs : MeasurableSet s) :
    gaaSeparatorVar c hα γ = gaaSeparatorVar c.swap hα γ ∧
      klDiv (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (gaaSeparatorVar c hα γ))
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (gaaSeparatorVar c.swap hα γ)) = 0 ∧
      bayesGuessProb (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (gaaSeparatorVar c hα γ))
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (gaaSeparatorVar c.swap hα γ)) s = 1 / 2 := by
  have hdiff := c.voltage1PSD_sub_voltage2PSD α
  rw [hZ, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, zero_div] at hdiff
  have hv_eq : c.voltage1PSD α = c.voltage2PSD α := sub_eq_zero.mp hdiff
  have hv01 : gaaSeparatorVar c hα γ = gaaSeparatorVar c.swap hα γ := by
    apply NNReal.coe_injective
    simp only [gaaSeparatorVar, scheuerYarivVar, c.voltage2PSD_swap,
      c.currentPSD_swap, hv_eq]
  rw [hv01]
  exact ⟨rfl, klDiv_self _, bayesGuessProb_eq_half_of_eq _ hs⟩

/-! ### Section 3.1: Exact Eq. (24) bound, arithmetic note, Eqs. (7)–(8), and sample complexity -/

/-- Exact relative mean-square voltage difference bound for a resistive cable (Eq. 24,
`paper.md:236`): for all `R_A, R_B, R_c > 0` with `R_A ≠ R_B`, both
`|S_{U_1} - S_{U_2}| / S_{U_1}` and `|S_{U_1} - S_{U_2}| / S_{U_2}` are strictly bounded above
by `R_c² / (R_A R_B)`. -/
theorem relVarDiff_lossy_lt_sq_div_mul {R_A R_B R_c α : ℝ}
    (hA : 0 < R_A) (hB : 0 < R_B) (hRc : 0 < R_c) (hα : 0 < α) :
    |(KLJNLoop.lossy R_A R_B R_c hA hB hRc.le).voltage1PSD α -
        (KLJNLoop.lossy R_A R_B R_c hA hB hRc.le).voltage2PSD α| /
        (KLJNLoop.lossy R_A R_B R_c hA hB hRc.le).voltage1PSD α < R_c ^ 2 / (R_A * R_B) ∧
      |(KLJNLoop.lossy R_A R_B R_c hA hB hRc.le).voltage1PSD α -
        (KLJNLoop.lossy R_A R_B R_c hA hB hRc.le).voltage2PSD α| /
        (KLJNLoop.lossy R_A R_B R_c hA hB hRc.le).voltage2PSD α < R_c ^ 2 / (R_A * R_B) := by
  set c := KLJNLoop.lossy R_A R_B R_c hA hB hRc.le
  have hdiff : c.voltage1PSD α - c.voltage2PSD α =
      α * R_c ^ 2 * (R_A - R_B) / ‖c.totalImpedance‖ ^ 2 := by
    rw [c.voltage1PSD_sub_voltage2PSD α]
    simp only [c, KLJNLoop.lossy_R_A, KLJNLoop.lossy_R_B, KLJNLoop.lossy_Z_c,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htot_pos : 0 < ‖c.totalImpedance‖ ^ 2 := c.norm_sq_totalImpedance_pos
  have habs_lt : |R_A - R_B| < R_A + R_B := by
    rw [abs_lt]
    constructor <;> linarith
  have hnum_eq : |c.voltage1PSD α - c.voltage2PSD α| =
      α * R_c ^ 2 * |R_A - R_B| / ‖c.totalImpedance‖ ^ 2 := by
    rw [hdiff, abs_div, abs_of_pos htot_pos, abs_mul, abs_of_pos (mul_pos hα (sq_pos_of_pos hRc))]
  have hv1_eq : c.voltage1PSD α =
      α * ((R_B + R_c) ^ 2 * R_A + R_A ^ 2 * R_B) / ‖c.totalImpedance‖ ^ 2 :=
    KLJNLoop.voltage1PSD_lossy hA hB hRc.le α
  have hv2_eq : c.voltage2PSD α =
      α * (R_B ^ 2 * R_A + (R_A + R_c) ^ 2 * R_B) / ‖c.totalImpedance‖ ^ 2 :=
    KLJNLoop.voltage2PSD_lossy hA hB hRc.le α
  constructor
  · rw [hnum_eq, hv1_eq, div_div_div_cancel_right₀ htot_pos.ne']
    have hden1 : 0 < α * ((R_B + R_c) ^ 2 * R_A + R_A ^ 2 * R_B) := by positivity
    rw [div_lt_div_iff₀ hden1 (mul_pos hA hB)]
    have h1 : |R_A - R_B| * (R_A * R_B) < (R_A + R_B) * (R_A * R_B) :=
      mul_lt_mul_of_pos_right habs_lt (mul_pos hA hB)
    have h2 : (R_A + R_B) * (R_A * R_B) < (R_B + R_c) ^ 2 * R_A + R_A ^ 2 * R_B := by
      have hextra : 0 < R_A * R_c * (2 * R_B + R_c) := by positivity
      linarith
    have hkey : |R_A - R_B| * (R_A * R_B) < (R_B + R_c) ^ 2 * R_A + R_A ^ 2 * R_B := h1.trans h2
    have hpos : 0 < α * R_c ^ 2 := mul_pos hα (sq_pos_of_pos hRc)
    nlinarith
  · rw [hnum_eq, hv2_eq, div_div_div_cancel_right₀ htot_pos.ne']
    have hden2 : 0 < α * (R_B ^ 2 * R_A + (R_A + R_c) ^ 2 * R_B) := by positivity
    rw [div_lt_div_iff₀ hden2 (mul_pos hA hB)]
    have h1 : |R_A - R_B| * (R_A * R_B) < (R_A + R_B) * (R_A * R_B) :=
      mul_lt_mul_of_pos_right habs_lt (mul_pos hA hB)
    have h2 : (R_A + R_B) * (R_A * R_B) < R_B ^ 2 * R_A + (R_A + R_c) ^ 2 * R_B := by
      have hextra : 0 < R_B * R_c * (2 * R_A + R_c) := by positivity
      linarith
    have hkey : |R_A - R_B| * (R_A * R_B) < R_B ^ 2 * R_A + (R_A + R_c) ^ 2 * R_B := h1.trans h2
    have hpos : 0 < α * R_c ^ 2 := mul_pos hα (sq_pos_of_pos hRc)
    nlinarith

/-- Disproof of the literal arithmetic substitution in Eq. (24) (`paper.md:236`), where `R_c = 0.07`
was substituted unsquared into `R_c² / (R_A R_B)`: `0.07² / (10³ * 10⁴) ≠ 7 * 10⁻⁹`. -/
theorem literal_eq24_arithmetic_disproof :
    (0.07 : ℝ) ^ 2 / (10 ^ 3 * 10 ^ 4) ≠ 7 * (10 : ℝ) ^ (-9 : ℤ) := by
  norm_num

/-- Sharp evaluation of `R_c² / (R_A R_B)` for GAA's parameters (`R_c = 0.07 Ω`, `R_A = 1 kΩ`,
`R_B = 10 kΩ`, `paper.md:230-239`): the true value is `4.9 × 10⁻¹⁰`, which satisfies the paper's
conclusion `< 10⁻⁸` even more strongly. -/
theorem eq24_exact_evaluation :
    (0.07 : ℝ) ^ 2 / (10 ^ 3 * 10 ^ 4) = 4.9 * (10 : ℝ) ^ (-10 : ℤ) ∧
      (0.07 : ℝ) ^ 2 / (10 ^ 3 * 10 ^ 4) < (10 : ℝ) ^ (-8 : ℤ) := by
  constructor <;> norm_num

/-- Exact circuit verification of Eq. (24) (`paper.md:236-239`): for GAA's parameters
`R_A = 1000 Ω`, `R_B = 10000 Ω`, `R_c = 0.07 Ω`, the exact relative mean-square end-voltage
difference is strictly less than `10⁻⁸`. -/
theorem eq24_gaa_circuit_relVarDiff_lt {α : ℝ} (hα : 0 < α) :
    |(KLJNLoop.lossy 1000 10000 0.07 (by norm_num) (by norm_num) (by norm_num)).voltage1PSD α -
        (KLJNLoop.lossy 1000 10000 0.07 (by norm_num) (by norm_num) (by norm_num)).voltage2PSD α| /
        (KLJNLoop.lossy 1000 10000 0.07 (by norm_num) (by norm_num) (by norm_num)).voltage1PSD α <
        (10 : ℝ) ^ (-8 : ℤ) ∧
      |(KLJNLoop.lossy 1000 10000 0.07 (by norm_num) (by norm_num) (by norm_num)).voltage1PSD α -
        (KLJNLoop.lossy 1000 10000 0.07 (by norm_num) (by norm_num) (by norm_num)).voltage2PSD α| /
        (KLJNLoop.lossy 1000 10000 0.07 (by norm_num) (by norm_num) (by norm_num)).voltage2PSD α <
        (10 : ℝ) ^ (-8 : ℤ) := by
  have h := relVarDiff_lossy_lt_sq_div_mul (R_A := 1000) (R_B := 10000) (R_c := 0.07)
    (by norm_num) (by norm_num) (by norm_num) hα
  have hlt : (0.07 : ℝ) ^ 2 / (1000 * 10000) < (10 : ℝ) ^ (-8 : ℤ) := by norm_num
  exact ⟨h.1.trans hlt, h.2.trans hlt⟩

/-- Eqs. (7)–(8) scaling calculation (`paper.md:93-103`): under `p = 0.5 + θ |Z_c|² / (R_A R_B)`,
reducing `|Z_c|²` by a factor of `10⁵` from the baseline `p₀ = 0.525` at fixed `R_A R_B` yields
`p₁ = 0.50000025 < 0.5006`. -/
theorem eq7_eq8_guessing_probability_scaling {θ Z₀Sq Rprod : ℝ}
    (hbase : (0.5 : ℝ) + θ * (Z₀Sq / Rprod) = 0.525) :
    (0.5 : ℝ) + θ * ((Z₀Sq / 10 ^ 5) / Rprod) = 0.50000025 ∧
      (0.5 : ℝ) + θ * ((Z₀Sq / 10 ^ 5) / Rprod) < 0.5006 := by
  have h1 : θ * (Z₀Sq / Rprod) = 0.025 := by linarith
  have h2 : θ * ((Z₀Sq / 10 ^ 5) / Rprod) = θ * (Z₀Sq / Rprod) / 10 ^ 5 := by ring
  rw [h2, h1]
  constructor <;> norm_num

/-- **Unconditional Pinsker Sample-Complexity Bound for Zero-Mean Gaussians (Section 3.1,
`paper.md:239`)**: for `N` i.i.d. samples from `N(0, v₁)` vs `N(0, v₂)` with `0 < v₁ ≤ v₂` and
relative variance difference `δ = (v₂ - v₁) / v₁`, every measurable test `s : Set (Fin N → ℝ)`
satisfies:
1. `|(P₂^N).real s - (P₁^N).real s| ≤ Real.sqrt N * δ / (2 * Real.sqrt 2)`
2. `bayesGuessProb P₁^N P₂^N s ≤ 1 / 2 + Real.sqrt N * δ / (4 * Real.sqrt 2)`. -/
theorem bayesGuessProb_le_of_gaussianReal_pi {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hle : v₁ ≤ v₂)
    (N : ℕ) {s : Set (Fin N → ℝ)} (hs : MeasurableSet s) :
    |(Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₂).real s -
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₁).real s| ≤
        Real.sqrt (N : ℝ) * (((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ)) / (2 * Real.sqrt 2) ∧
      bayesGuessProb (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₁)
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₂) s ≤
        1 / 2 + Real.sqrt (N : ℝ) * (((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ)) / (4 * Real.sqrt 2) := by
  set P₁ := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₁
  set P₂ := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₂
  set δ : ℝ := ((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ)
  have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) := lt_of_lt_of_le hv₁_pos (NNReal.coe_le_coe.mpr hle)
  have hv₂ : v₂ ≠ 0 := NNReal.coe_ne_zero.mp hv₂_pos.ne'
  have hr_ge : (1 : ℝ) ≤ (v₂ : ℝ) / (v₁ : ℝ) := (one_le_div hv₁_pos).mpr (NNReal.coe_le_coe.mpr hle)
  have hδ_eq : (v₂ : ℝ) / (v₁ : ℝ) - 1 = δ := by
    simp only [δ]
    field_simp [hv₁_pos.ne']
  have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)) hv₁_pos.le
  have hpinsker : ENNReal.ofReal (2 * (P₂.real s - P₁.real s) ^ 2) ≤ klDiv P₂ P₁ :=
    Cslib.Probability.ofReal_two_mul_sq_measureReal_sub_le_klDiv hs
  have hkl_le : klDiv P₂ P₁ ≤ ENNReal.ofReal ((N : ℝ) * δ ^ 2 / 4) := by
    rw [klDiv_pi_const, klDiv_gaussianReal_zero hv₂ hv₁]
    have h1 : ((v₂ : ℝ) / (v₁ : ℝ) - 1 - Real.log ((v₂ : ℝ) / (v₁ : ℝ))) / 2 ≤ δ ^ 2 / 4 := by
      have hq := sub_one_sub_log_le_half_sq hr_ge
      rw [hδ_eq] at hq
      linarith
    calc
      (N : ℝ≥0∞) * ENNReal.ofReal
          (((v₂ : ℝ) / (v₁ : ℝ) - 1 - Real.log ((v₂ : ℝ) / (v₁ : ℝ))) / 2) ≤
          (N : ℝ≥0∞) * ENNReal.ofReal (δ ^ 2 / 4) := by gcongr
      _ = ENNReal.ofReal ((N : ℝ) * (δ ^ 2 / 4)) := by
          rw [← ENNReal.ofReal_natCast N, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ = ENNReal.ofReal ((N : ℝ) * δ ^ 2 / 4) := by ring_nf
  have hsq_le : 2 * (P₂.real s - P₁.real s) ^ 2 ≤ (N : ℝ) * δ ^ 2 / 4 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hpinsker.trans hkl_le)
  have habs : |P₂.real s - P₁.real s| ≤ Real.sqrt (N : ℝ) * δ / (2 * Real.sqrt 2) := by
    have hrhs_nn : 0 ≤ Real.sqrt (N : ℝ) * δ / (2 * Real.sqrt 2) := by positivity
    rw [← Real.sqrt_sq_eq_abs]
    have hsq_rhs : (Real.sqrt (N : ℝ) * δ / (2 * Real.sqrt 2)) ^ 2 = (N : ℝ) * δ ^ 2 / 8 := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    calc
      Real.sqrt ((P₂.real s - P₁.real s) ^ 2) ≤ Real.sqrt ((N : ℝ) * δ ^ 2 / 8) := by
        apply Real.sqrt_le_sqrt
        linarith
      _ = Real.sqrt ((Real.sqrt (N : ℝ) * δ / (2 * Real.sqrt 2)) ^ 2) := by rw [hsq_rhs]
      _ = Real.sqrt (N : ℝ) * δ / (2 * Real.sqrt 2) := Real.sqrt_sq hrhs_nn
  refine ⟨habs, ?_⟩
  rw [bayesGuessProb_eq_half_add P₁ P₂ hs]
  have hle_abs : P₂.real s - P₁.real s ≤ |P₂.real s - P₁.real s| := le_abs_self _
  have hhalf : Real.sqrt (N : ℝ) * δ / (2 * Real.sqrt 2) / 2 =
      Real.sqrt (N : ℝ) * δ / (4 * Real.sqrt 2) := by ring
  linarith

/-- Quantitative refutation of GAA's claim `p ≈ 1` over a few correlation times
(`paper.md:108,239`): when two centered Gaussians have relative variance difference
`(v₂ - v₁) / v₁ ≤ 10⁻⁸` and Eve observes at most `N ≤ 100` independent correlation times, EVERY
measurable distinguisher has Bayes guessing probability strictly below `0.50000004`. -/
theorem gaa_few_correlation_times_bound {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hle : v₁ ≤ v₂)
    (hδ : ((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ) ≤ (10 : ℝ) ^ (-8 : ℤ))
    {N : ℕ} (hN : N ≤ 100) {s : Set (Fin N → ℝ)} (hs : MeasurableSet s) :
    bayesGuessProb (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₁)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₂) s < 0.50000004 := by
  have hbound := (bayesGuessProb_le_of_gaussianReal_pi hv₁ hle N hs).2
  have hsqrtN : Real.sqrt (N : ℝ) ≤ 10 := by
    calc
      Real.sqrt (N : ℝ) ≤ Real.sqrt 100 := Real.sqrt_le_sqrt (by exact_mod_cast hN)
      _ = 10 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hδ_nn : 0 ≤ ((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ) :=
    div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)) (NNReal.coe_nonneg v₁)
  have hfrac : Real.sqrt (N : ℝ) * (((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ)) / (4 * Real.sqrt 2) <
      0.00000004 := by
    have h1 : Real.sqrt (N : ℝ) * (((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ)) ≤
        10 * (10 : ℝ) ^ (-8 : ℤ) :=
      mul_le_mul hsqrtN hδ hδ_nn (by norm_num)
    have h3 : (10 * (10 : ℝ) ^ (-8 : ℤ)) / (4 * Real.sqrt 2) <
        (10 * (10 : ℝ) ^ (-8 : ℤ)) / 4 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    have h4 : Real.sqrt (N : ℝ) * (((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ)) / (4 * Real.sqrt 2) ≤
        (10 * (10 : ℝ) ^ (-8 : ℤ)) / (4 * Real.sqrt 2) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h5 : (10 * (10 : ℝ) ^ (-8 : ℤ)) / 4 < (0.00000004 : ℝ) := by norm_num
    linarith
  linarith

/-- Sample-complexity lower bound (`paper.md:239`): to distinguish two centered Gaussians with
relative variance difference `≤ 10⁻⁸` at guessing probability `≥ 0.51`, any measurable
distinguisher requires strictly more than `10⁸` ("hundreds of millions of") correlation times
(in fact `N > 3 × 10¹³`). -/
theorem gaa_sample_complexity_lower_bound {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hle : v₁ ≤ v₂)
    (hδ : ((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ) ≤ (10 : ℝ) ^ (-8 : ℤ))
    {N : ℕ} {s : Set (Fin N → ℝ)} (hs : MeasurableSet s)
    (hp : 0.51 ≤ bayesGuessProb (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₁)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v₂) s) :
    10 ^ 8 < N := by
  by_contra hleN
  push Not at hleN
  have hbound := (bayesGuessProb_le_of_gaussianReal_pi hv₁ hle N hs).2
  have hsqrtN : Real.sqrt (N : ℝ) ≤ 10 ^ 4 := by
    calc
      Real.sqrt (N : ℝ) ≤ Real.sqrt ((10 ^ 8 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hleN)
      _ = 10 ^ 4 := by
        rw [show ((10 ^ 8 : ℕ) : ℝ) = (10 ^ 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hδ_nn : 0 ≤ ((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ) :=
    div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)) (NNReal.coe_nonneg v₁)
  have h1 : Real.sqrt (N : ℝ) * (((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ)) ≤
      (10 ^ 4 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) :=
    mul_le_mul hsqrtN hδ hδ_nn (by norm_num)
  have h2 : Real.sqrt (N : ℝ) * (((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ)) / (4 * Real.sqrt 2) ≤
      ((10 ^ 4 : ℝ) * (10 : ℝ) ^ (-8 : ℤ)) / 4 := by
    calc
      Real.sqrt (N : ℝ) * (((v₂ : ℝ) - (v₁ : ℝ)) / (v₁ : ℝ)) / (4 * Real.sqrt 2) ≤
          ((10 ^ 4 : ℝ) * (10 : ℝ) ^ (-8 : ℤ)) / (4 * Real.sqrt 2) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ ((10 ^ 4 : ℝ) * (10 : ℝ) ^ (-8 : ℤ)) / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h3 : ((10 ^ 4 : ℝ) * (10 : ℝ) ^ (-8 : ℤ)) / 4 < 0.01 := by norm_num
  linarith

end Papers.arxiv_1405_2034
