module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, "Random Attractors of Stochastic
   Lattice Dynamical Systems Driven by Fractional Brownian Motions and its Erratum",
   arXiv:1408.6128 (v1), https://arxiv.org/abs/1408.6128, DOI:
   https://doi.org/10.1142/S0218127413500417. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1408_6128.TwoSidedFbm

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Instances.Rat
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Continuous Modification and Path-Space Law of Two-Sided `ℓ²`-Valued fBm

This module constructs the Kolmogorov–Chentsov continuous path-space modification
`fbmContinuousMod` and the canonical probability law `fbmPathLaw` on `FbmPathSpace := C(ℝ, L2Z)₀`
for the infinite-dimensional two-sided fractional Brownian motion
`W(t) = ∑_{i ∈ ℤ} σ_i β_i^H(t) e^i` (`1 / 2 < H ≤ 1`) from Section 3 of Gu (2013/2014)
(`arXiv:1408.6128v1`, Eqs. (5)–(6), lines 291–343).

## Main declarations

* `Papers.«arxiv-1408.6128».rawFbmVec`,
  `Papers.«arxiv-1408.6128».isAEKolmogorovProcess_rawFbmVec`: raw product fBm series in `L2Z`
  and its fourth-moment Kolmogorov continuity bound
  `E[‖W_raw(t) - W_raw(s)‖⁴] ≤ 3 ‖σ‖⁴ |t - s|^{4H}`.
* `Papers.«arxiv-1408.6128».fbmContinuousMod`,
  `Papers.«arxiv-1408.6128».measurable_fbmContinuousMod`: stitched continuous `FbmPathSpace`-valued
  modification with `W(0) = 0` everywhere.
* `Papers.«arxiv-1408.6128».fbmPathLaw`,
  `Papers.«arxiv-1408.6128».hasLaw_coord_fbmPathLaw`,
  `Papers.«arxiv-1408.6128».hasLaw_coord_eval_fbmPathLaw`,
  `Papers.«arxiv-1408.6128».integral_sq_norm_fbmPathLaw`: canonical law `ℙ` on `FbmPathSpace`,
  coordinate Gaussian laws, and the `L2Z` second-moment identity `E[‖W(t)‖²] = ‖σ‖² |t|^{2H}`.

## Source correspondence

* Section 3 (`fBm_RA12.tex`, lines 291–343, Eqs. (5)–(6)): `fbmContinuousMod`,
  `fbmPathLaw`, `hasLaw_coord_fbmPathLaw`, `integral_sq_norm_fbmPathLaw`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero Papers.arxiv_1408_6128

/-! ### Coordinate moments and raw `L2Z`-valued fBm process -/

section RawFbmProcess

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_coordProdMeasure_eval {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (i : ℤ) {f : (ℝ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ξ, f (ξ i) ∂(coordProdMeasure H hH0 hH1) = ∫⁻ β, f β ∂(coordFbmLaw H hH0 hH1) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ coordFbmLaw H hH0 hH1) i
  have h1 : ∫⁻ ξ, f (Function.eval i ξ)
      ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H hH0 hH1) =
      ∫⁻ β, f β ∂((Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H hH0 hH1).map
        (Function.eval i)) :=
    (lintegral_map hf (measurable_pi_apply i)).symm
  rw [hmp.map_eq] at h1
  exact h1

private lemma integral_coordProdMeasure_eval {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (i : ℤ) {f : (ℝ → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ξ, f (ξ i) ∂(coordProdMeasure H hH0 hH1) = ∫ β, f β ∂(coordFbmLaw H hH0 hH1) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ coordFbmLaw H hH0 hH1) i
  have h1 : ∫ ξ, f (Function.eval i ξ)
      ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H hH0 hH1) =
      ∫ β, f β ∂((Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H hH0 hH1).map
        (Function.eval i)) :=
    (integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm
  rw [hmp.map_eq] at h1
  exact h1

lemma integral_sq_coord_eval {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (t : ℝ) :
    ∫ β : ℝ → ℝ, (β t) ^ 2 ∂(coordFbmLaw H hH0 hH1) = |t| ^ (2 * H) := by
  have hlaw := hasLaw_eval_gaussianProcessLaw (0 : ℝ → ℝ) (twoSidedFbmCov H)
    (isCovarianceKernel_twoSidedFbmCov hH0 hH1) t
  have hcomp : ∫ β : ℝ → ℝ, (β t) ^ 2 ∂(coordFbmLaw H hH0 hH1) =
      ∫ β : ℝ → ℝ, ((fun z : ℝ ↦ z ^ 2) ∘ fun β : ℝ → ℝ ↦ β t) β
        ∂gaussianProcessLaw (0 : ℝ → ℝ) (twoSidedFbmCov H)
          (isCovarianceKernel_twoSidedFbmCov hH0 hH1) := rfl
  rw [hcomp, hlaw.integral_comp (f := fun z : ℝ ↦ z ^ 2) (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal, twoSidedFbmCov_self hH0.ne' t,
    Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), Pi.zero_apply]
  ring

lemma hasLaw_coord_sub {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (s t : ℝ) :
    HasLaw (fun β : ℝ → ℝ ↦ β t - β s)
      (gaussianReal 0 ((|t - s| ^ (2 * H)).toNNReal)) (coordFbmLaw H hH0 hH1) := by
  set hK := isCovarianceKernel_twoSidedFbmCov hH0 hH1
  have hgp : IsGaussianProcess (fun r (β : ℝ → ℝ) ↦ β r) (coordFbmLaw H hH0 hH1) :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK
  have hgauss : HasGaussianLaw (fun β : ℝ → ℝ ↦ β t - β s) (coordFbmLaw H hH0 hH1) :=
    hgp.hasGaussianLaw_fun_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hmean : ∫ β, (β t - β s) ∂(coordFbmLaw H hH0 hH1) = 0 := by
    rw [integral_sub (hgp.hasGaussianLaw_eval t).integrable (hgp.hasGaussianLaw_eval s).integrable]
    change ∫ ω, ω t ∂gaussianProcessLaw 0 (twoSidedFbmCov H) hK -
        ∫ ω, ω s ∂gaussianProcessLaw 0 (twoSidedFbmCov H) hK = 0
    rw [integral_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK t,
      integral_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK s]
    simp
  have hvar : Var[fun β : ℝ → ℝ ↦ β t - β s; coordFbmLaw H hH0 hH1] = |t - s| ^ (2 * H) := by
    change Var[(fun β : ℝ → ℝ ↦ β t) - (fun β : ℝ → ℝ ↦ β s); coordFbmLaw H hH0 hH1] = _
    rw [variance_sub (hgp.hasGaussianLaw_eval t).memLp_two (hgp.hasGaussianLaw_eval s).memLp_two]
    change Var[fun ω ↦ ω t; gaussianProcessLaw 0 (twoSidedFbmCov H) hK] -
        2 * cov[fun ω ↦ ω t, fun ω ↦ ω s; gaussianProcessLaw 0 (twoSidedFbmCov H) hK] +
        Var[fun ω ↦ ω s; gaussianProcessLaw 0 (twoSidedFbmCov H) hK] = |t - s| ^ (2 * H)
    rw [variance_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK t,
      variance_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK s,
      covariance_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK t s,
      twoSidedFbmCov_self hH0.ne' t, twoSidedFbmCov_self hH0.ne' s, twoSidedFbmCov_symm,
      twoSidedFbmCov_apply]
    ring
  rw [hmean, hvar]

lemma integral_pow_four_coord_sub {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (s t : ℝ) :
    ∫ β : ℝ → ℝ, (β t - β s) ^ 4 ∂(coordFbmLaw H hH0 hH1) = 3 * |t - s| ^ (4 * H) := by
  have hlaw := hasLaw_coord_sub hH0 hH1 s t
  have hcomp : ∫ β : ℝ → ℝ, (β t - β s) ^ 4 ∂(coordFbmLaw H hH0 hH1) =
      ∫ β : ℝ → ℝ, ((fun z : ℝ ↦ z ^ 4) ∘ fun β : ℝ → ℝ ↦ β t - β s) β
        ∂(coordFbmLaw H hH0 hH1) := rfl
  have heq : (fun z : ℝ ↦ z ^ 4) = fun z : ℝ ↦ (z - 0) ^ 4 := by ext z; ring
  rw [hcomp, hlaw.integral_comp (f := fun z : ℝ ↦ z ^ 4) (by fun_prop), heq,
    TauCeti.Probability.integral_sub_pow_four_gaussianReal,
    Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_natCast (|t - s| ^ (2 * H)) 2, ← Real.rpow_mul (abs_nonneg _),
    show 2 * H * (2 : ℕ) = 4 * H by ring]

private lemma integrable_pow_four_coord_sub {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (s t : ℝ) :
    Integrable (fun β : ℝ → ℝ ↦ (β t - β s) ^ 4) (coordFbmLaw H hH0 hH1) := by
  have hlaw := hasLaw_coord_sub hH0 hH1 s t
  have hmem4 : MemLp (fun β : ℝ → ℝ ↦ β t - β s) 4 (coordFbmLaw H hH0 hH1) := by
    have hmem_id : MemLp id 4 ((coordFbmLaw H hH0 hH1).map (fun β : ℝ → ℝ ↦ β t - β s)) := by
      rw [hlaw.map_eq]
      exact memLp_id_gaussianReal 4
    exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp hmem_id
  have hnorm4 := hmem4.integrable_norm_pow (by norm_num)
  refine hnorm4.congr (.of_forall fun β ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (Even.pow_nonneg (by decide : Even 4) _)]

private lemma summable_sq_of_ennreal_tsum_ne_top {f : ℤ → ℝ}
    (h : (∑' i : ℤ, ENNReal.ofReal ((f i) ^ 2)) ≠ ⊤) :
    Summable fun i : ℤ ↦ (f i) ^ 2 := by
  let g : ℤ → ℝ≥0 := fun i ↦ ⟨(f i) ^ 2, sq_nonneg _⟩
  have hg : ∀ i : ℤ, ENNReal.ofReal ((f i) ^ 2) = (g i : ℝ≥0∞) :=
    fun i ↦ ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)
  simp_rw [hg] at h
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h)

/-- Raw product noise `W_raw(t, ξ) = ∑_{i ∈ ℤ} σ_i ξ_i(t) e^i` on `ℤ → ℝ → ℝ`, totalized to `0`
outside the `ℓ²` convergence set. -/
noncomputable def rawFbmVec (σ : L2Z) (t : ℝ) (ξ : ℤ → ℝ → ℝ) : L2Z := by
  classical
  exact if h : Memℓp (fun i : ℤ ↦ σ i * ξ i t) 2 then ⟨fun i ↦ σ i * ξ i t, h⟩ else 0

lemma rawFbmVec_ae_memℓp {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (σ : L2Z) (t : ℝ) :
    ∀ᵐ ξ ∂(coordProdMeasure H hH0 hH1), Memℓp (fun i : ℤ ↦ σ i * ξ i t) 2 := by
  have hmeas_term : ∀ i : ℤ, Measurable fun ξ : ℤ → ℝ → ℝ ↦ ENNReal.ofReal ((σ i * ξ i t) ^ 2) :=
    fun i ↦ by fun_prop
  have hterm_lint : ∀ i : ℤ,
      ∫⁻ ξ, ENNReal.ofReal ((σ i * ξ i t) ^ 2) ∂(coordProdMeasure H hH0 hH1) =
        ENNReal.ofReal ((σ i) ^ 2 * |t| ^ (2 * H)) := by
    intro i
    rw [lintegral_coordProdMeasure_eval hH0 hH1 i
      (f := fun β : ℝ → ℝ ↦ ENNReal.ofReal ((σ i * β t) ^ 2)) (by fun_prop)]
    have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (twoSidedFbmCov H)
      (isCovarianceKernel_twoSidedFbmCov hH0 hH1)
    have hint : Integrable (fun β : ℝ → ℝ ↦ (σ i * β t) ^ 2) (coordFbmLaw H hH0 hH1) := by
      have hmem2 := (hgp.hasGaussianLaw_eval t).memLp_two.const_mul (σ i)
      have hsq := (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
      refine hsq.congr (.of_forall fun β ↦ ?_)
      simp [← abs_mul, sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    have hpull : (fun β : ℝ → ℝ ↦ (σ i * β t) ^ 2) = fun β ↦ (σ i) ^ 2 * (β t) ^ 2 := by
      ext β; ring
    rw [hpull, integral_const_mul, integral_sq_coord_eval hH0 hH1 t]
  have hsum_finite :
      (∫⁻ ξ, ∑' i : ℤ, ENNReal.ofReal ((σ i * ξ i t) ^ 2) ∂(coordProdMeasure H hH0 hH1)) ≠ ⊤ := by
    rw [lintegral_tsum fun i ↦ (hmeas_term i).aemeasurable]
    simp_rw [hterm_lint]
    have hsumm : Summable fun i : ℤ ↦ (σ i) ^ 2 * |t| ^ (2 * H) := by
      have hs := (lp.memℓp σ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      have hs2 : Summable fun i : ℤ ↦ (σ i) ^ 2 := by
        simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
      exact hs2.mul_right _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hmeas_term) hsum_finite] with ξ hξ
  rw [memℓp_gen_iff (by norm_num)]
  have hsumm_real := summable_sq_of_ennreal_tsum_ne_top hξ.ne
  simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow] using hsumm_real

private noncomputable def partialRawFbmVec (σ : L2Z) (t : ℝ) (N : ℕ) (ξ : ℤ → ℝ → ℝ) : L2Z :=
  ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (σ i * ξ i t) • basisVec i

private lemma measurable_partialRawFbmVec (σ : L2Z) (t : ℝ) (N : ℕ) :
    Measurable (partialRawFbmVec σ t N) := by
  unfold partialRawFbmVec
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hcoord : Measurable fun ξ : ℤ → ℝ → ℝ ↦ ξ i t := by fun_prop
  exact (measurable_const.mul hcoord).smul_const _

private lemma tendsto_partialRawFbmVec_of_memℓp {σ : L2Z} {t : ℝ} {ξ : ℤ → ℝ → ℝ}
    (h : Memℓp (fun i : ℤ ↦ σ i * ξ i t) 2) :
    Tendsto (fun N : ℕ ↦ partialRawFbmVec σ t N ξ) atTop (𝓝 (rawFbmVec σ t ξ)) := by
  classical
  have hraw : rawFbmVec σ t ξ = ⟨fun i ↦ σ i * ξ i t, h⟩ := dite_eq_left h
  rw [hraw]
  have hhas : HasSum (fun i : ℤ ↦ lp.single 2 i (σ i * ξ i t)) ⟨fun i ↦ σ i * ξ i t, h⟩ :=
    lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top ⟨fun i ↦ σ i * ξ i t, h⟩
  have hsingle : ∀ i : ℤ, lp.single 2 i (σ i * ξ i t) = (σ i * ξ i t) • basisVec i := fun i ↦ by
    ext j; simp [basisVec_def, lp.coeFn_smul, lp.coeFn_single, Pi.single_apply]
  simp_rw [hsingle] at hhas
  rw [HasSum, Metric.tendsto_nhds] at hhas
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hhas ε hε)
  obtain ⟨N₀, hN₀⟩ := Finset.bddAbove (s.image Int.natAbs)
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ hs (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun i hi ↦ ?_⟩
  have habs : i.natAbs ≤ N := le_trans (hN₀ (Finset.mem_image_of_mem Int.natAbs hi)) hN
  rw [Finset.mem_Icc]
  omega

lemma measurable_rawFbmVec (σ : L2Z) (t : ℝ) : Measurable (rawFbmVec σ t) := by
  classical
  have hset : MeasurableSet {ξ : ℤ → ℝ → ℝ | Memℓp (fun i : ℤ ↦ σ i * ξ i t) 2} := by
    have heq : {ξ : ℤ → ℝ → ℝ | Memℓp (fun i : ℤ ↦ σ i * ξ i t) 2} =
        {ξ : ℤ → ℝ → ℝ | (∑' i : ℤ, ENNReal.ofReal ((σ i * ξ i t) ^ 2)) ≠ ⊤} := by
      ext ξ
      simp only [mem_ofPred_eq, memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal),
        two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      refine ⟨fun hs ↦ ?_, summable_sq_of_ennreal_tsum_ne_top⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs]
      exact ENNReal.ofReal_ne_top
    rw [heq]
    have hm : Measurable fun ξ : ℤ → ℝ → ℝ ↦ ∑' i : ℤ, ENNReal.ofReal ((σ i * ξ i t) ^ 2) :=
      Measurable.tsum fun i ↦ by fun_prop
    exact hm (measurableSet_singleton ⊤).compl
  have hlim : Tendsto (fun N : ℕ ↦ fun ξ : ℤ → ℝ → ℝ ↦
      if ξ ∈ {ξ | Memℓp (fun i : ℤ ↦ σ i * ξ i t) 2} then partialRawFbmVec σ t N ξ else 0)
      atTop (𝓝 (rawFbmVec σ t)) := by
    rw [tendsto_pi_nhds]
    intro ξ
    by_cases h : Memℓp (fun i : ℤ ↦ σ i * ξ i t) 2
    · simp only [mem_ofPred_eq, h, ↓reduceIte]
      exact tendsto_partialRawFbmVec_of_memℓp h
    · simp [h, rawFbmVec]
  exact measurable_of_tendsto_metrizable
    (fun N ↦ (measurable_partialRawFbmVec σ t N).ite hset measurable_const) hlim

lemma rawFbmVec_ae_sub_norm_pow_four {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (σ : L2Z) (s t : ℝ) :
    ∀ᵐ ξ ∂(coordProdMeasure H hH0 hH1),
      ‖rawFbmVec σ t ξ - rawFbmVec σ s ξ‖ ^ 4 =
        (∑' i : ℤ, (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2 := by
  classical
  filter_upwards [rawFbmVec_ae_memℓp hH0 hH1 σ t, rawFbmVec_ae_memℓp hH0 hH1 σ s] with ξ ht hs
  have hsub_mem : Memℓp (fun i : ℤ ↦ σ i * (ξ i t - ξ i s)) 2 := by
    have hsub : (fun i : ℤ ↦ σ i * (ξ i t - ξ i s)) =
        fun i ↦ (σ i * ξ i t) - (σ i * ξ i s) := funext fun i ↦ mul_sub (σ i) (ξ i t) (ξ i s)
    rw [hsub]
    exact ht.sub hs
  have hdiff : rawFbmVec σ t ξ - rawFbmVec σ s ξ =
      ⟨fun i ↦ σ i * (ξ i t - ξ i s), hsub_mem⟩ := by
    ext i
    simp [rawFbmVec, dite_eq_left ht, dite_eq_left hs, mul_sub]
    rfl
  have hsq : ‖rawFbmVec σ t ξ - rawFbmVec σ s ξ‖ ^ 2 = ∑' i : ℤ, (σ i * (ξ i t - ξ i s)) ^ 2 := by
    rw [norm_sq_eq_tsum_L2Z, hdiff]
  calc
    ‖rawFbmVec σ t ξ - rawFbmVec σ s ξ‖ ^ 4
        = (‖rawFbmVec σ t ξ - rawFbmVec σ s ξ‖ ^ 2) ^ 2 := by ring
    _ = (∑' i : ℤ, (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2 := by rw [hsq]

lemma lintegral_edist_rawFbmVec_pow_four_le {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (σ : L2Z) (s t : ℝ) :
    ∫⁻ ξ, edist (rawFbmVec σ s ξ) (rawFbmVec σ t ξ) ^ (4 : ℝ) ∂(coordProdMeasure H hH0 hH1) ≤
      ((3 * ‖σ‖ ^ 4).toNNReal : ℝ≥0∞) * edist s t ^ (4 * H) := by
  classical
  set P := coordProdMeasure H hH0 hH1
  let good (ξ : ℤ → ℝ → ℝ) : Prop := Summable fun i : ℤ ↦ (σ i * (ξ i t - ξ i s)) ^ 2
  let g (N : ℕ) (ξ : ℤ → ℝ → ℝ) : ℝ≥0∞ :=
    if good ξ then
      ENNReal.ofReal ((∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2)
    else 0
  let glim (ξ : ℤ → ℝ → ℝ) : ℝ≥0∞ :=
    if good ξ then ENNReal.ofReal ((∑' i : ℤ, (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2) else 0
  have hae : (fun ξ : ℤ → ℝ → ℝ ↦ edist (rawFbmVec σ s ξ) (rawFbmVec σ t ξ) ^ (4 : ℝ)) =ᵐ[P]
      glim := by
    filter_upwards [rawFbmVec_ae_memℓp hH0 hH1 σ t, rawFbmVec_ae_memℓp hH0 hH1 σ s,
      rawFbmVec_ae_sub_norm_pow_four hH0 hH1 σ s t] with ξ ht hs hξ
    have hsub_mem : Memℓp (fun i : ℤ ↦ σ i * (ξ i t - ξ i s)) 2 := by
      have hsub : (fun i : ℤ ↦ σ i * (ξ i t - ξ i s)) =
          fun i ↦ (σ i * ξ i t) - (σ i * ξ i s) := funext fun i ↦ mul_sub (σ i) (ξ i t) (ξ i s)
      rw [hsub]; exact ht.sub hs
    have hgood : good ξ := by
      have hs2 := hsub_mem.summable (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa [good, two_toReal, Real.rpow_two, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs] using hs2
    simp only [glim, hgood, ↓reduceIte]
    rw [edist_comm, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hξ]
  rw [lintegral_congr_ae hae]
  have hlim_term : ∀ ξ : ℤ → ℝ → ℝ, Tendsto (fun N : ℕ ↦ g N ξ) atTop (𝓝 (glim ξ)) := by
    intro ξ
    by_cases hsum : good ξ
    · simp only [g, glim, hsum, ↓reduceIte]
      have hhas := hsum.hasSum
      rw [HasSum, Metric.tendsto_nhds] at hhas
      have htend_real : Tendsto (fun N : ℕ ↦
          ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (σ i * (ξ i t - ξ i s)) ^ 2)
          atTop (𝓝 (∑' i : ℤ, (σ i * (ξ i t - ξ i s)) ^ 2)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨F, hF⟩ := eventually_atTop.mp (hhas ε hε)
        obtain ⟨N₀, hN₀⟩ := Finset.bddAbove (F.image Int.natAbs)
        refine eventually_atTop.mpr ⟨N₀, fun N hN ↦
          hF (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun i hi ↦ ?_⟩
        have habs : i.natAbs ≤ N := le_trans (hN₀ (Finset.mem_image_of_mem Int.natAbs hi)) hN
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (ENNReal.continuous_ofReal.tendsto _).comp (htend_real.pow 2)
    · simp [g, glim, hsum]
  have hmono : ∀ ξ : ℤ → ℝ → ℝ, Monotone fun N : ℕ ↦ g N ξ := by
    intro ξ m n hmn
    by_cases hsum : good ξ
    · simp only [g, hsum, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
          fun _ _ _ ↦ sq_nonneg _) 2)
    · simp [g, hsum]
  have hgood_meas : MeasurableSet {ξ : ℤ → ℝ → ℝ | good ξ} := by
    have heq : {ξ : ℤ → ℝ → ℝ | good ξ} =
        {ξ : ℤ → ℝ → ℝ | (∑' i : ℤ, ENNReal.ofReal ((σ i * (ξ i t - ξ i s)) ^ 2)) ≠ ⊤} := by
      ext ξ
      refine ⟨fun hs ↦ ?_, summable_sq_of_ennreal_tsum_ne_top⟩
      simp only [Set.mem_ofPred_eq]
      have hts := ENNReal.ofReal_tsum_of_nonneg
        (f := fun i : ℤ ↦ (σ i * (ξ i t - ξ i s)) ^ 2) (fun _ ↦ sq_nonneg _) hs
      rw [← hts]
      exact ENNReal.ofReal_ne_top
    rw [heq]
    have hm : Measurable fun ξ : ℤ → ℝ → ℝ ↦
        ∑' i : ℤ, ENNReal.ofReal ((σ i * (ξ i t - ξ i s)) ^ 2) :=
      Measurable.tsum fun i ↦ by fun_prop
    exact hm (measurableSet_singleton ⊤).compl
  have hmeas_N : ∀ N : ℕ, Measurable (g N) := fun N ↦
    (by fun_prop : Measurable fun ξ : ℤ → ℝ → ℝ ↦ ENNReal.ofReal
      ((∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2)).ite
      hgood_meas measurable_const
  have hlim_int := lintegral_tendsto_of_tendsto_of_monotone
    (fun N ↦ (hmeas_N N).aemeasurable) (ae_of_all P hmono) (ae_of_all P hlim_term)
  refine le_of_tendsto' hlim_int fun N ↦ ?_
  let F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hle_uncond : ∫⁻ ξ, g N ξ ∂P ≤
      ∫⁻ ξ, ENNReal.ofReal ((∑ i ∈ F, (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2) ∂P := by
    refine lintegral_mono fun ξ ↦ ?_
    by_cases hsum : good ξ <;> simp [g, F, hsum]
  refine hle_uncond.trans ?_
  have hint_i : ∀ i : ℤ, Integrable (fun ξ : ℤ → ℝ → ℝ ↦ (ξ i t - ξ i s) ^ 4) P := by
    intro i
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ coordFbmLaw H hH0 hH1) i
    change Integrable ((fun β : ℝ → ℝ ↦ (β t - β s) ^ 4) ∘ Function.eval i)
      (Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H hH0 hH1)
    rw [hmp.integrable_comp
      (by fun_prop : Measurable fun β : ℝ → ℝ ↦ (β t - β s) ^ 4).aestronglyMeasurable]
    exact integrable_pow_four_coord_sub hH0 hH1 s t
  have hint_sum : Integrable
      (fun ξ : ℤ → ℝ → ℝ ↦ (∑ i ∈ F, (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2) P := by
    have hdom : Integrable
        (fun ξ : ℤ → ℝ → ℝ ↦ (F.card : ℝ) * ∑ i ∈ F, (σ i) ^ 4 * (ξ i t - ξ i s) ^ 4) P :=
      (integrable_sum_finset F fun i _ ↦ (hint_i i).const_mul _).const_mul _
    refine hdom.mono' (by fun_prop) (ae_of_all P fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun _ ↦ (1 : ℝ)) (fun i ↦ (σ i * (ξ i t - ξ i s)) ^ 2)
    have hsimp : (∑ x ∈ F, (1 : ℝ) ^ 2) * ∑ x ∈ F, ((σ x * (ξ x t - ξ x s)) ^ 2) ^ 2 =
        (F.card : ℝ) * ∑ i ∈ F, (σ i) ^ 4 * (ξ i t - ξ i s) ^ 4 := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : ∑ i ∈ F, (1 : ℝ) * (σ i * (ξ i t - ξ i s)) ^ 2 =
        ∑ i ∈ F, (σ i * (ξ i t - ξ i s)) ^ 2 := by simp
    rw [h1] at hcs
    exact hcs.trans_eq hsimp
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all P fun _ ↦ sq_nonneg _)]
  have hreal_bound :
      (∫ ξ, (∑ i ∈ F, (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2 ∂P) ≤ 3 * ‖σ‖ ^ 4 * |t - s| ^ (4 * H) := by
    have hpt : ∀ ξ : ℤ → ℝ → ℝ,
        (∑ i ∈ F, (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2 ≤
          (∑ i ∈ F, (σ i) ^ 2) * ∑ i ∈ F, (σ i) ^ 2 * (ξ i t - ξ i s) ^ 4 := by
      intro ξ
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
        (fun i ↦ |σ i|) (fun i ↦ |σ i| * (ξ i t - ξ i s) ^ 2)
      have hleft : ∑ i ∈ F, |σ i| * (|σ i| * (ξ i t - ξ i s) ^ 2) =
          ∑ i ∈ F, (σ i * (ξ i t - ξ i s)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, ← sq, sq_abs]; ring
      have hr1 : ∑ i ∈ F, |σ i| ^ 2 = ∑ i ∈ F, (σ i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ sq_abs _
      have hr2 : ∑ i ∈ F, (|σ i| * (ξ i t - ξ i s) ^ 2) ^ 2 =
          ∑ i ∈ F, (σ i) ^ 2 * (ξ i t - ξ i s) ^ 4 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, sq_abs]; ring
      rw [hleft, hr1, hr2] at hcs
      exact hcs
    have hint_rhs : Integrable
        (fun ξ : ℤ → ℝ → ℝ ↦ (∑ i ∈ F, (σ i) ^ 2) * ∑ i ∈ F, (σ i) ^ 2 * (ξ i t - ξ i s) ^ 4) P :=
      (integrable_sum_finset F fun i _ ↦ (hint_i i).const_mul _).const_mul _
    calc
      (∫ ξ, (∑ i ∈ F, (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2 ∂P)
          ≤ ∫ ξ, (∑ i ∈ F, (σ i) ^ 2) * ∑ i ∈ F, (σ i) ^ 2 * (ξ i t - ξ i s) ^ 4 ∂P :=
            integral_mono hint_sum hint_rhs hpt
      _ = (∑ i ∈ F, (σ i) ^ 2) * ∑ i ∈ F, (σ i) ^ 2 * (3 * |t - s| ^ (4 * H)) := by
            rw [integral_const_mul,
              integral_sum_finset F fun i _ ↦ (hint_i i).const_mul _]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_const_mul]
            congr 1
            rw [integral_coordProdMeasure_eval hH0 hH1 i
              (f := fun β : ℝ → ℝ ↦ (β t - β s) ^ 4) (by fun_prop),
              integral_pow_four_coord_sub hH0 hH1 s t]
      _ = 3 * (∑ i ∈ F, (σ i) ^ 2) ^ 2 * |t - s| ^ (4 * H) := by
            rw [← Finset.sum_mul]; ring
      _ ≤ 3 * ‖σ‖ ^ 4 * |t - s| ^ (4 * H) := by
            have hs_sum : Summable fun i : ℤ ↦ (σ i) ^ 2 := by
              have hs := (lp.memℓp σ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
              simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
            have hle_norm : ∑ i ∈ F, (σ i) ^ 2 ≤ ‖σ‖ ^ 2 := by
              rw [norm_sq_eq_tsum_L2Z]
              exact hs_sum.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
            have hsq_le : (∑ i ∈ F, (σ i) ^ 2) ^ 2 ≤ ‖σ‖ ^ 4 := by
              calc
                (∑ i ∈ F, (σ i) ^ 2) ^ 2 ≤ (‖σ‖ ^ 2) ^ 2 :=
                  pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle_norm 2
                _ = ‖σ‖ ^ 4 := by ring
            gcongr
  calc
    ENNReal.ofReal (∫ ξ, (∑ i ∈ F, (σ i * (ξ i t - ξ i s)) ^ 2) ^ 2 ∂P)
        ≤ ENNReal.ofReal (3 * ‖σ‖ ^ 4 * |t - s| ^ (4 * H)) := ENNReal.ofReal_le_ofReal hreal_bound
    _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
            ← Real.dist_eq, dist_comm, ← edist_dist,
            ENNReal.ofReal_eq_coe_nnreal (by positivity)]
          congr 2
          exact (Real.toNNReal_of_nonneg
            (mul_nonneg (by norm_num) (pow_nonneg (norm_nonneg σ) 4))).symm

lemma isAEKolmogorovProcess_rawFbmVec {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    IsAEKolmogorovProcess (rawFbmVec σ) (coordProdMeasure H hH0 hH1)
      4 (4 * H) (3 * ‖σ‖ ^ 4).toNNReal := by
  refine ⟨rawFbmVec σ, IsKolmogorovProcess.mk_of_secondCountableTopology
    (measurable_rawFbmVec σ) (lintegral_edist_rawFbmVec_pow_four_le hH0 hH1 σ)
    (by norm_num) (by positivity), fun _ ↦ EventuallyEq.rfl⟩

end RawFbmProcess

/-! ### Kolmogorov–Chentsov continuous path-space modification and canonical law `fbmPathLaw` -/

section ContinuousModification

private noncomputable def fbmPieceMod {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z)
    (n : ℤ) : Icc (n : ℝ) ((n : ℝ) + 1) → (ℤ → ℝ → ℝ) → L2Z :=
  ProbabilityTheory.IsAEKolmogorovProcess.holderModificationIcc (by linarith)
    ((isAEKolmogorovProcess_rawFbmVec (by linarith) hH1 σ).restrict
      (Icc (n : ℝ) ((n : ℝ) + 1))) (by linarith : 1 < 4 * H)

private noncomputable def fbmStitchedRaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z)
    (t : ℝ) (ξ : ℤ → ℝ → ℝ) : L2Z :=
  fbmPieceMod hH_half hH1 σ ⌊t⌋ ⟨t, ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩⟩ ξ

private lemma fbmPieceMod_congr_idx {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z)
    {n m : ℤ} (hnm : n = m) {s : ℝ} (hs : s ∈ Icc (n : ℝ) ((n : ℝ) + 1)) (ξ : ℤ → ℝ → ℝ) :
    fbmPieceMod hH_half hH1 σ n ⟨s, hs⟩ ξ =
      fbmPieceMod hH_half hH1 σ m ⟨s, hnm ▸ hs⟩ ξ := by
  subst hnm; rfl

private lemma fbmPieceMod_ae_eq {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z)
    (n : ℤ) (s : Icc (n : ℝ) ((n : ℝ) + 1)) :
    ∀ᵐ ξ ∂(coordProdMeasure H (by linarith) hH1),
      fbmPieceMod hH_half hH1 σ n s ξ = rawFbmVec σ s ξ :=
  (ProbabilityTheory.IsAEKolmogorovProcess.isModification_holderModificationIcc (by linarith)
    ((isAEKolmogorovProcess_rawFbmVec (by linarith) hH1 σ).restrict
      (Icc (n : ℝ) ((n : ℝ) + 1))) (by linarith : 1 < 4 * H) s).symm

private lemma continuous_fbmStitchedRaw_of_agree {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) {ξ : ℤ → ℝ → ℝ}
    (hagree : ∀ (n : ℤ) (q : ℚ) (hq : (q : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1)),
      fbmPieceMod hH_half hH1 σ n ⟨q, hq⟩ ξ = rawFbmVec σ q ξ) :
    Continuous (fun t : ℝ ↦ fbmStitchedRaw hH_half hH1 σ t ξ) := by
  have hpiece_cont : ∀ n : ℤ, Continuous (fbmPieceMod hH_half hH1 σ n · ξ) := by
    intro n
    unfold fbmPieceMod
    exact ProbabilityTheory.IsAEKolmogorovProcess.continuous_holderModificationIcc (by linarith)
      ((isAEKolmogorovProcess_rawFbmVec (by linarith) hH1 σ).restrict
        (Icc (n : ℝ) ((n : ℝ) + 1))) (by linarith : 1 < 4 * H) ξ
  have hbdry : ∀ n : ℤ,
      fbmPieceMod hH_half hH1 σ (n - 1)
        ⟨(n : ℝ), ⟨by push_cast; linarith, by push_cast; linarith⟩⟩ ξ =
      fbmPieceMod hH_half hH1 σ n ⟨(n : ℝ), ⟨le_rfl, by linarith⟩⟩ ξ := by
    intro n
    have hq : ((n : ℚ) : ℝ) = (n : ℝ) := by norm_cast
    have h1 := hagree (n - 1) (n : ℚ)
      ⟨by rw [hq]; push_cast; linarith, by rw [hq]; push_cast; linarith⟩
    have h2 := hagree n (n : ℚ) ⟨by rw [hq], by rw [hq]; linarith⟩
    convert h1.trans h2.symm using 2 <;> exact Subtype.ext hq.symm
  have hpiece_eq : ∀ (n : ℤ) (t : ℝ) (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)),
      fbmStitchedRaw hH_half hH1 σ t ξ = fbmPieceMod hH_half hH1 σ n ⟨t, ht⟩ ξ := by
    intro n t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact fbmPieceMod_congr_idx hH_half hH1 σ (Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩) _ ξ
    · have hfl : ⌊(n : ℝ) + 1⌋ = n + 1 := by
        rw [show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast]
      have hcast : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      have hmem_sub : ((n + 1 : ℤ) : ℝ) ∈
          Icc (((n + 1 : ℤ) - 1 : ℤ) : ℝ) ((((n + 1 : ℤ) - 1 : ℤ) : ℝ) + 1) := by
        simp only [Set.mem_Icc]
        push_cast
        constructor <;> linarith
      have h1 : fbmStitchedRaw hH_half hH1 σ ((n : ℝ) + 1) ξ =
          fbmPieceMod hH_half hH1 σ (n + 1) ⟨((n + 1 : ℤ) : ℝ), ⟨le_rfl, by linarith⟩⟩ ξ :=
        (fbmPieceMod_congr_idx hH_half hH1 σ hfl _ ξ).trans
          (congrArg (fun x ↦ fbmPieceMod hH_half hH1 σ (n + 1) x ξ) (Subtype.ext hcast.symm))
      have h2 : fbmPieceMod hH_half hH1 σ (n + 1) ⟨((n + 1 : ℤ) : ℝ), ⟨le_rfl, by linarith⟩⟩ ξ =
          fbmPieceMod hH_half hH1 σ ((n + 1) - 1) ⟨((n + 1 : ℤ) : ℝ), hmem_sub⟩ ξ :=
        (hbdry (n + 1)).symm
      have h3 : fbmPieceMod hH_half hH1 σ ((n + 1) - 1) ⟨((n + 1 : ℤ) : ℝ), hmem_sub⟩ ξ =
          fbmPieceMod hH_half hH1 σ n ⟨(n : ℝ) + 1, ht⟩ ξ :=
        (fbmPieceMod_congr_idx hH_half hH1 σ (by omega : (n + 1 : ℤ) - 1 = n) _ ξ).trans
          (congrArg (fun x ↦ fbmPieceMod hH_half hH1 σ n x ξ) (Subtype.ext hcast))
      exact h1.trans (h2.trans h3)
  rw [continuous_iff_continuousAt]
  intro t
  let n : ℤ := ⌊t⌋
  have ht_mem : t ∈ Ioo ((n : ℝ) - 1) ((n : ℝ) + 1) :=
    ⟨by have := Int.floor_le t; linarith, Int.lt_floor_add_one t⟩
  have hleft : ContinuousOn (fun s : ℝ ↦ fbmStitchedRaw hH_half hH1 σ s ξ)
      (Icc ((n : ℝ) - 1) (n : ℝ)) := by
    have hmap : Continuous (fun s : Icc (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1) ↦
        fbmPieceMod hH_half hH1 σ (n - 1) s ξ) := hpiece_cont (n - 1)
    have hsub : ∀ s ∈ Icc ((n : ℝ) - 1) (n : ℝ),
        s ∈ Icc (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1) := by
      intro s hs
      simp only [Set.mem_Icc] at hs ⊢
      push_cast
      constructor <;> linarith
    have hc : ContinuousOn (fun s : ℝ ↦
        if hs : s ∈ Icc (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1) then
          fbmPieceMod hH_half hH1 σ (n - 1) ⟨s, hs⟩ ξ else 0)
        (Icc (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hmap.congr fun s ↦ ?_
      simp only [Set.domRestrict_apply, dite_eq_left s.2]
    refine (hc.mono hsub).congr fun s hs ↦ ?_
    change fbmStitchedRaw hH_half hH1 σ s ξ =
      if hs' : s ∈ Icc (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1) then
        fbmPieceMod hH_half hH1 σ (n - 1) ⟨s, hs'⟩ ξ else 0
    rw [hpiece_eq (n - 1) s (hsub s hs), dite_eq_left (hsub s hs)]
  have hright : ContinuousOn (fun s : ℝ ↦ fbmStitchedRaw hH_half hH1 σ s ξ)
      (Icc (n : ℝ) ((n : ℝ) + 1)) := by
    have hc : ContinuousOn (fun s : ℝ ↦
        if hs : s ∈ Icc (n : ℝ) ((n : ℝ) + 1) then
          fbmPieceMod hH_half hH1 σ n ⟨s, hs⟩ ξ else 0)
        (Icc (n : ℝ) ((n : ℝ) + 1)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hpiece_cont n).congr fun s ↦ ?_
      simp only [Set.domRestrict_apply, dite_eq_left s.2]
    refine hc.congr fun s hs ↦ ?_
    change fbmStitchedRaw hH_half hH1 σ s ξ =
      if hs' : s ∈ Icc (n : ℝ) ((n : ℝ) + 1) then
        fbmPieceMod hH_half hH1 σ n ⟨s, hs'⟩ ξ else 0
    rw [hpiece_eq n s hs, dite_eq_left hs]
  have hunion : Icc ((n : ℝ) - 1) (n : ℝ) ∪ Icc (n : ℝ) ((n : ℝ) + 1) =
      Icc ((n : ℝ) - 1) ((n : ℝ) + 1) :=
    Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)
  have hcont_on : ContinuousOn (fun s : ℝ ↦ fbmStitchedRaw hH_half hH1 σ s ξ)
      (Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) :=
    hunion ▸ hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  exact hcont_on.continuousAt (Icc_mem_nhds ht_mem.1 ht_mem.2)

private lemma exists_goodGlueSet {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    ∃ E₀ : Set (ℤ → ℝ → ℝ), MeasurableSet E₀ ∧
      coordProdMeasure H (by linarith) hH1 E₀ᶜ = 0 ∧
      ∀ ξ ∈ E₀, ∀ (n : ℤ) (q : ℚ) (hq : (q : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1)),
        fbmPieceMod hH_half hH1 σ n ⟨q, hq⟩ ξ = rawFbmVec σ q ξ := by
  have hae : ∀ᵐ ξ ∂(coordProdMeasure H (by linarith) hH1),
      ∀ (n : ℤ) (q : ℚ) (hq : (q : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1)),
        fbmPieceMod hH_half hH1 σ n ⟨q, hq⟩ ξ = rawFbmVec σ q ξ := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro q
    by_cases hq : (q : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1)
    · filter_upwards [fbmPieceMod_ae_eq hH_half hH1 σ n ⟨q, hq⟩] with ξ hξ _
      exact hξ
    · exact .of_forall fun _ hq' ↦ False.elim (hq hq')
  obtain ⟨S, hGS, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  exact ⟨Sᶜ, hS_meas.compl, by simpa using hS_null, fun ξ hξ ↦ by
    by_contra hnot; exact hξ (hGS hnot)⟩

private noncomputable def goodGlueSet {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    Set (ℤ → ℝ → ℝ) :=
  (exists_goodGlueSet hH_half hH1 σ).choose

private lemma measurableSet_goodGlueSet {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    MeasurableSet (goodGlueSet hH_half hH1 σ) :=
  (exists_goodGlueSet hH_half hH1 σ).choose_spec.1

private lemma compl_goodGlueSet_null {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    coordProdMeasure H (by linarith) hH1 (goodGlueSet hH_half hH1 σ)ᶜ = 0 :=
  (exists_goodGlueSet hH_half hH1 σ).choose_spec.2.1

private lemma mem_goodGlueSet_spec {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z)
    {ξ : ℤ → ℝ → ℝ} (hξ : ξ ∈ goodGlueSet hH_half hH1 σ) (n : ℤ) (q : ℚ)
    (hq : (q : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    fbmPieceMod hH_half hH1 σ n ⟨q, hq⟩ ξ = rawFbmVec σ q ξ :=
  (exists_goodGlueSet hH_half hH1 σ).choose_spec.2.2 ξ hξ n q hq

end ContinuousModification
end Papers.arxiv_1408_6128
end

public section
namespace Papers.arxiv_1408_6128

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero Papers.arxiv_1408_6128

section ContinuousModification

/-- Continuous path-space modification `W : (ℤ → ℝ → ℝ) → C(ℝ, L2Z)₀` of the two-sided
`L2Z`-valued fractional Brownian motion (`1 / 2 < H ≤ 1`), with `W(0) = 0` everywhere. -/
noncomputable def fbmContinuousMod {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z)
    (ξ : ℤ → ℝ → ℝ) : FbmPathSpace := by
  classical
  exact if hξ : ξ ∈ goodGlueSet hH_half hH1 σ then
    ⟨⟨fun t ↦ fbmStitchedRaw hH_half hH1 σ t ξ - fbmStitchedRaw hH_half hH1 σ 0 ξ,
      (continuous_fbmStitchedRaw_of_agree hH_half hH1 σ
        (mem_goodGlueSet_spec hH_half hH1 σ hξ)).sub continuous_const⟩, sub_self _⟩
  else 0

private lemma fbmContinuousMod_apply_of_mem {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) {ξ : ℤ → ℝ → ℝ} (hξ : ξ ∈ goodGlueSet hH_half hH1 σ) (t : ℝ) :
    fbmContinuousMod hH_half hH1 σ ξ t =
      fbmStitchedRaw hH_half hH1 σ t ξ - fbmStitchedRaw hH_half hH1 σ 0 ξ := by
  classical
  change (if h : ξ ∈ goodGlueSet hH_half hH1 σ then _ else (0 : FbmPathSpace)) t = _
  rw [dite_eq_left hξ]
  rfl

private lemma rawFbmVec_zero_ae {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    ∀ᵐ ξ ∂(coordProdMeasure H hH0 hH1), rawFbmVec σ 0 ξ = 0 := by
  have hcoord0 : ∀ᵐ β ∂(coordFbmLaw H hH0 hH1), β 0 = 0 := by
    have hint : Integrable (fun β : ℝ → ℝ ↦ (β 0) ^ 2) (coordFbmLaw H hH0 hH1) := by
      have hgp := isGaussianProcess_eval_gaussianProcessLaw 0 (twoSidedFbmCov H)
        (isCovarianceKernel_twoSidedFbmCov hH0 hH1)
      have hmem2 := (hgp.hasGaussianLaw_eval 0).memLp_two
      simpa [coordFbmLaw_def, Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
    have h0 : ∫ β : ℝ → ℝ, (β 0) ^ 2 ∂(coordFbmLaw H hH0 hH1) = 0 := by
      rw [integral_sq_coord_eval hH0 hH1 0, abs_zero, Real.zero_rpow (by positivity)]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint).mp h0
    filter_upwards [hae] with β hβ
    exact sq_eq_zero_iff.mp hβ
  have hall : ∀ᵐ ξ ∂(coordProdMeasure H hH0 hH1), ∀ i : ℤ, ξ i 0 = 0 := by
    rw [ae_all_iff]; intro i
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ coordFbmLaw H hH0 hH1) i
    exact hmp.quasiMeasurePreserving.ae_eq_comp hcoord0
  filter_upwards [hall] with ξ hξ
  ext i
  have hmem : Memℓp (fun j : ℤ ↦ σ j * ξ j 0) 2 := by
    convert zero_memℓp (E := fun _ : ℤ ↦ ℝ) (p := 2) using 1
    ext j; simp [hξ j]
  simp [rawFbmVec, dite_eq_left hmem, hξ i]

lemma fbmContinuousMod_ae_eq {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) (t : ℝ) :
    ∀ᵐ ξ ∂(coordProdMeasure H (by linarith) hH1),
      fbmContinuousMod hH_half hH1 σ ξ t = rawFbmVec σ t ξ := by
  have hgood : ∀ᵐ ξ ∂(coordProdMeasure H (by linarith) hH1),
      ξ ∈ goodGlueSet hH_half hH1 σ :=
    ae_iff.mpr (compl_goodGlueSet_null hH_half hH1 σ)
  have hpiece_t := fbmPieceMod_ae_eq hH_half hH1 σ ⌊t⌋
    ⟨t, ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩⟩
  have hpiece_0 := fbmPieceMod_ae_eq hH_half hH1 σ 0
    ⟨(0 : ℝ), ⟨by simp, by norm_num⟩⟩
  filter_upwards [hgood, hpiece_t, hpiece_0,
    rawFbmVec_zero_ae (by linarith : 0 < H) hH1 σ] with ξ hξ ht h0 hraw0
  rw [fbmContinuousMod_apply_of_mem hH_half hH1 σ hξ]
  have hst : fbmStitchedRaw hH_half hH1 σ t ξ = rawFbmVec σ t ξ := ht
  have hs0 : fbmStitchedRaw hH_half hH1 σ 0 ξ = 0 := by
    have hsub0 : fbmStitchedRaw hH_half hH1 σ 0 ξ =
        fbmPieceMod hH_half hH1 σ 0 ⟨(0 : ℝ), ⟨by simp, by norm_num⟩⟩ ξ :=
      fbmPieceMod_congr_idx hH_half hH1 σ Int.floor_zero _ ξ
    rw [hsub0, h0, hraw0]
  rw [hst, hs0, sub_zero]

lemma measurable_fbmContinuousMod {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    Measurable (fbmContinuousMod hH_half hH1 σ) := by
  classical
  rw [measurable_FbmPathSpace_iff_eval]
  intro t
  let n : ℤ := ⌊t⌋
  have ht_mem : t ∈ Icc (n : ℝ) ((n : ℝ) + 1) := ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_lim⟩ :=
    mem_closure_iff_seq_limit.mp ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq.symm ▸ mem_univ t)
  choose q₀ hq₀_eq using hx₀_mem
  have hq₀ : Tendsto (fun k : ℕ ↦ (q₀ k : ℝ)) atTop (𝓝 t) := by
    simpa only [hq₀_eq] using hx₀_lim
  let q : ℕ → ℚ := fun k ↦ max (n : ℚ) (min ((n + 1 : ℤ) : ℚ) (q₀ k))
  have hq_cast : ∀ k : ℕ, (q k : ℝ) = max (n : ℝ) (min ((n : ℝ) + 1) (q₀ k : ℝ)) := by
    intro k
    dsimp [q]
    push_cast
    rfl
  have hq_mem : ∀ k : ℕ, (q k : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1) := by
    intro k
    rw [hq_cast k]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hq_tendsto : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 t) := by
    rw [funext hq_cast]
    have hfix : max (n : ℝ) (min ((n : ℝ) + 1) t) = t := by
      rw [min_eq_right ht_mem.2, max_eq_right ht_mem.1]
    rw [← hfix]
    exact tendsto_const_nhds.max (tendsto_const_nhds.min hq₀)
  have hpiece_cont : ∀ ξ : ℤ → ℝ → ℝ, Continuous (fbmPieceMod hH_half hH1 σ n · ξ) := by
    intro ξ
    unfold fbmPieceMod
    exact ProbabilityTheory.IsAEKolmogorovProcess.continuous_holderModificationIcc (by linarith)
      ((isAEKolmogorovProcess_rawFbmVec (by linarith) hH1 σ).restrict
        (Icc (n : ℝ) ((n : ℝ) + 1))) (by linarith : 1 < 4 * H) ξ
  have hlim : Tendsto (fun k : ℕ ↦ fun ξ : ℤ → ℝ → ℝ ↦
      if ξ ∈ goodGlueSet hH_half hH1 σ then
        rawFbmVec σ (q k) ξ - rawFbmVec σ (0 : ℚ) ξ
      else 0) atTop (𝓝 fun ξ ↦ fbmContinuousMod hH_half hH1 σ ξ t) := by
    rw [tendsto_pi_nhds]
    intro ξ
    by_cases hξ : ξ ∈ goodGlueSet hH_half hH1 σ
    · simp only [hξ, ↓reduceIte]
      rw [fbmContinuousMod_apply_of_mem hH_half hH1 σ hξ]
      have hs0 : fbmStitchedRaw hH_half hH1 σ 0 ξ = rawFbmVec σ (0 : ℚ) ξ := by
        have hsub0 : fbmStitchedRaw hH_half hH1 σ 0 ξ =
            fbmPieceMod hH_half hH1 σ 0 ⟨((0 : ℚ) : ℝ), ⟨by simp, by norm_num⟩⟩ ξ :=
          (fbmPieceMod_congr_idx hH_half hH1 σ Int.floor_zero _ ξ).trans
            (congrArg (fun x ↦ fbmPieceMod hH_half hH1 σ 0 x ξ) (Subtype.ext (by simp)))
        rw [hsub0, mem_goodGlueSet_spec hH_half hH1 σ hξ 0 0 ⟨by simp, by norm_num⟩]
      rw [hs0]
      have hsub_lim : Tendsto (fun k : ℕ ↦ (⟨(q k : ℝ), hq_mem k⟩ : Icc (n : ℝ) ((n : ℝ) + 1)))
          atTop (𝓝 ⟨t, ht_mem⟩) :=
        tendsto_subtype_rng.mpr hq_tendsto
      have hconv := ((hpiece_cont ξ).tendsto ⟨t, ht_mem⟩).comp hsub_lim
      refine hconv.sub_const _ |>.congr fun k ↦ ?_
      dsimp only [Function.comp]
      rw [mem_goodGlueSet_spec hH_half hH1 σ hξ n (q k) (hq_mem k)]
    · simp [hξ, fbmContinuousMod]
  refine measurable_of_tendsto_metrizable (fun k ↦ ?_) hlim
  exact ((measurable_rawFbmVec σ (q k)).sub (measurable_rawFbmVec σ (0 : ℚ))).ite
    (measurableSet_goodGlueSet hH_half hH1 σ) measurable_const

/-- Canonical probability law `ℙ` on `FbmPathSpace = C(ℝ, L2Z)₀` of the two-sided `L2Z`-valued
fractional Brownian motion `W(t) = ∑_{i ∈ ℤ} σ_i w_i(t) e^i` (`1 / 2 < H ≤ 1`). -/
noncomputable def fbmPathLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    Measure FbmPathSpace :=
  (coordProdMeasure H (by linarith) hH1).map (fbmContinuousMod hH_half hH1 σ)

lemma fbmPathLaw_eq {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    fbmPathLaw hH_half hH1 σ =
      (coordProdMeasure H (by linarith) hH1).map (fbmContinuousMod hH_half hH1 σ) := by
  rw [fbmPathLaw]

instance instIsProbabilityMeasureFbmPathLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    IsProbabilityMeasure (fbmPathLaw hH_half hH1 σ) :=
  ⟨by
    rw [fbmPathLaw,
      Measure.map_apply (measurable_fbmContinuousMod hH_half hH1 σ) MeasurableSet.univ,
      Set.preimage_univ]
    exact measure_univ⟩

lemma coord_eval_ae_eq_fbmContinuousMod {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) (i : ℤ) (t : ℝ) :
    ∀ᵐ ξ ∂(coordProdMeasure H (by linarith) hH1),
      (fbmContinuousMod hH_half hH1 σ ξ t) i = σ i * ξ i t := by
  classical
  filter_upwards [fbmContinuousMod_ae_eq hH_half hH1 σ t,
    rawFbmVec_ae_memℓp (by linarith : 0 < H) hH1 σ t] with ξ hmod hmem
  rw [hmod]
  simp [rawFbmVec, dite_eq_left hmem]

lemma hasLaw_coord_fbmPathLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) (i : ℤ) :
    HasLaw (fun w : FbmPathSpace ↦ fun t : ℝ ↦ (w t) i)
      ((coordFbmLaw H (by linarith) hH1).map (fun β : ℝ → ℝ ↦ fun t : ℝ ↦ σ i * β t))
      (fbmPathLaw hH_half hH1 σ) := by
  classical
  have hmeas_proj : Measurable fun w : FbmPathSpace ↦ fun t : ℝ ↦ (w t) i :=
    measurable_pi_iff.mpr fun t ↦ measurable_coord_FbmPathSpace t i
  refine ⟨hmeas_proj.aemeasurable, ?_⟩
  rw [fbmPathLaw, Measure.map_map hmeas_proj (measurable_fbmContinuousMod hH_half hH1 σ)]
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1) i
  have hmeas_scale : Measurable fun β : ℝ → ℝ ↦ fun t : ℝ ↦ σ i * β t :=
    measurable_pi_iff.mpr fun t ↦ measurable_const.mul (measurable_pi_apply t)
  have hmeas_prod_scale : Measurable fun ξ : ℤ → ℝ → ℝ ↦ fun t : ℝ ↦ σ i * ξ i t :=
    measurable_pi_iff.mpr fun t ↦
      measurable_const.mul ((measurable_pi_apply t).comp (measurable_pi_apply i))
  have hrhs : (coordFbmLaw H (by linarith) hH1).map (fun β : ℝ → ℝ ↦ fun t : ℝ ↦ σ i * β t) =
      (coordProdMeasure H (by linarith) hH1).map
        (fun ξ : ℤ → ℝ → ℝ ↦ fun t : ℝ ↦ σ i * ξ i t) := by
    have h1 : (Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1).map
        ((fun β : ℝ → ℝ ↦ fun t : ℝ ↦ σ i * β t) ∘ fun ξ : ℤ → ℝ → ℝ ↦ ξ i) =
        ((Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1).map
          (fun ξ : ℤ → ℝ → ℝ ↦ ξ i)).map (fun β : ℝ → ℝ ↦ fun t : ℝ ↦ σ i * β t) :=
      (Measure.map_map (g := fun β : ℝ → ℝ ↦ fun t : ℝ ↦ σ i * β t)
        (f := fun ξ : ℤ → ℝ → ℝ ↦ ξ i) hmeas_scale (measurable_pi_apply i)).symm
    rw [hmp.map_eq] at h1
    exact h1.symm
  rw [hrhs]
  let C : Set (Set (ℝ → ℝ)) :=
    {S | ∃ (s : Finset ℝ) (B : ℝ → Set ℝ),
      (∀ t ∈ s, MeasurableSet (B t)) ∧ (↑s : Set ℝ).pi B = S}
  have hgen : (inferInstance : MeasurableSpace (ℝ → ℝ)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, E, hE, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{t}, fun _ ↦ E, fun _ _ ↦ hE, ?_⟩
      ext f
      simp
    · rintro _ ⟨s, B, hB, rfl⟩
      exact MeasurableSet.pi s.countable_toSet hB
  have hpi : IsPiSystem C := by
    rintro _ ⟨s₁, B₁, hB₁, rfl⟩ _ ⟨s₂, B₂, hB₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂,
      fun t ↦ (if t ∈ s₁ then B₁ t else univ) ∩ (if t ∈ s₂ then B₂ t else univ),
      fun t _ ↦ ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · split_ifs with h1
        · exact hB₁ t h1
        · exact MeasurableSet.univ
      · split_ifs with h2
        · exact hB₂ t h2
        · exact MeasurableSet.univ
    · ext f
      simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_union, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨fun t ht1 ↦ ?_, fun t ht2 ↦ ?_⟩
        · have h1 := (h t (Or.inl ht1)).1
          simpa [ht1] using h1
        · have h2 := (h t (Or.inr ht2)).2
          simpa [ht2] using h2
      · rintro ⟨h1, h2⟩ t (ht1 | ht2)
        · refine ⟨by simpa [ht1] using h1 t ht1, ?_⟩
          split_ifs with h2'
          · exact h2 t h2'
          · exact trivial
        · refine ⟨?_, by simpa [ht2] using h2 t ht2⟩
          split_ifs with h1'
          · exact h1 t h1'
          · exact trivial
  have : IsFiniteMeasure
      ((coordProdMeasure H (by linarith) hH1).map
        ((fun w : FbmPathSpace ↦ fun t : ℝ ↦ (w t) i) ∘ fbmContinuousMod hH_half hH1 σ)) :=
    ⟨by
      rw [Measure.map_apply (hmeas_proj.comp (measurable_fbmContinuousMod hH_half hH1 σ))
        MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top _ _⟩
  refine MeasureTheory.ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro _ ⟨s, B, hB, rfl⟩
  have hmeas_cyl : MeasurableSet ((↑s : Set ℝ).pi B) :=
    MeasurableSet.pi s.countable_toSet hB
  rw [Measure.map_apply (hmeas_proj.comp (measurable_fbmContinuousMod hH_half hH1 σ)) hmeas_cyl,
    Measure.map_apply hmeas_prod_scale hmeas_cyl]
  have hae_set : ∀ᵐ ξ ∂(coordProdMeasure H (by linarith) hH1),
      ∀ t ∈ s, (fbmContinuousMod hH_half hH1 σ ξ t) i = σ i * ξ i t :=
    (Filter.eventually_all_finset (I := s)).mpr fun t _ ↦
      coord_eval_ae_eq_fbmContinuousMod hH_half hH1 σ i t
  refine measure_congr (Filter.mem_of_superset hae_set fun ξ hξ ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Function.comp_apply]
  exact ⟨fun h t ht ↦ hξ t ht ▸ h t ht, fun h t ht ↦ (hξ t ht).symm ▸ h t ht⟩

lemma hasLaw_coord_eval_fbmPathLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) (i : ℤ) (t : ℝ) :
    HasLaw (fun w : FbmPathSpace ↦ (w t) i)
      (gaussianReal 0 (((σ i) ^ 2 * |t| ^ (2 * H)).toNNReal))
      (fbmPathLaw hH_half hH1 σ) := by
  have hmeas_w : Measurable fun w : FbmPathSpace ↦ (w t) i := measurable_coord_FbmPathSpace t i
  refine ⟨hmeas_w.aemeasurable, ?_⟩
  rw [fbmPathLaw, Measure.map_map hmeas_w (measurable_fbmContinuousMod hH_half hH1 σ)]
  have hcongr : (coordProdMeasure H (by linarith) hH1).map
      ((fun w : FbmPathSpace ↦ (w t) i) ∘ fbmContinuousMod hH_half hH1 σ) =
      (coordProdMeasure H (by linarith) hH1).map (fun ξ : ℤ → ℝ → ℝ ↦ σ i * ξ i t) :=
    Measure.map_congr (coord_eval_ae_eq_fbmContinuousMod hH_half hH1 σ i t)
  rw [hcongr]
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1) i
  have hprod : (coordProdMeasure H (by linarith) hH1).map (fun ξ : ℤ → ℝ → ℝ ↦ σ i * ξ i t) =
      (coordFbmLaw H (by linarith) hH1).map (fun β : ℝ → ℝ ↦ σ i * β t) := by
    have h1 : (Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1).map
        ((fun β : ℝ → ℝ ↦ σ i * β t) ∘ fun ξ : ℤ → ℝ → ℝ ↦ ξ i) =
        ((Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1).map
          (fun ξ : ℤ → ℝ → ℝ ↦ ξ i)).map (fun β : ℝ → ℝ ↦ σ i * β t) :=
      (Measure.map_map (g := fun β : ℝ → ℝ ↦ σ i * β t) (f := fun ξ : ℤ → ℝ → ℝ ↦ ξ i)
        ((measurable_const_mul (σ i)).comp (measurable_pi_apply t))
        (measurable_pi_apply i)).symm
    rw [hmp.map_eq] at h1
    exact h1
  rw [hprod]
  have hlaw0 := hasLaw_eval_gaussianProcessLaw (0 : ℝ → ℝ) (twoSidedFbmCov H)
    (isCovarianceKernel_twoSidedFbmCov (by linarith : 0 < H) hH1) t
  have hcoord : (coordFbmLaw H (by linarith) hH1).map (fun β : ℝ → ℝ ↦ (σ i : ℝ) * β t) =
      (gaussianReal 0 ((twoSidedFbmCov H t t).toNNReal)).map (fun z : ℝ ↦ (σ i : ℝ) * z) := by
    have h2 : (gaussianProcessLaw (0 : ℝ → ℝ) (twoSidedFbmCov H)
        (isCovarianceKernel_twoSidedFbmCov (by linarith : 0 < H) hH1)).map
        ((fun z : ℝ ↦ (σ i : ℝ) * z) ∘ fun β : ℝ → ℝ ↦ β t) =
        ((gaussianProcessLaw (0 : ℝ → ℝ) (twoSidedFbmCov H)
          (isCovarianceKernel_twoSidedFbmCov (by linarith : 0 < H) hH1)).map
          (fun β : ℝ → ℝ ↦ β t)).map (fun z : ℝ ↦ (σ i : ℝ) * z) :=
      (Measure.map_map (g := fun z : ℝ ↦ (σ i : ℝ) * z) (f := fun β : ℝ → ℝ ↦ β t)
        (measurable_const_mul (σ i : ℝ)) (measurable_pi_apply t)).symm
    rw [hlaw0.map_eq] at h2
    exact h2
  rw [hcoord, gaussianReal_map_const_mul, mul_zero,
    twoSidedFbmCov_self (by linarith : H ≠ 0) t]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk,
    Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _),
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]

lemma integral_sq_coord_eval_fbmPathLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) (i : ℤ) (t : ℝ) :
    ∫ w : FbmPathSpace, ((w t) i) ^ 2 ∂(fbmPathLaw hH_half hH1 σ) =
      (σ i) ^ 2 * |t| ^ (2 * H) := by
  have hlaw := hasLaw_coord_eval_fbmPathLaw hH_half hH1 σ i t
  have hcomp : ∫ w : FbmPathSpace, ((w t) i) ^ 2 ∂(fbmPathLaw hH_half hH1 σ) =
      ∫ w : FbmPathSpace, ((fun z : ℝ ↦ z ^ 2) ∘ fun w : FbmPathSpace ↦ (w t) i) w
        ∂(fbmPathLaw hH_half hH1 σ) := rfl
  rw [hcomp, hlaw.integral_comp (f := fun z : ℝ ↦ z ^ 2) (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
  ring

lemma integral_sq_norm_fbmPathLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) (t : ℝ) :
    ∫ w : FbmPathSpace, ‖w t‖ ^ 2 ∂(fbmPathLaw hH_half hH1 σ) =
      ‖σ‖ ^ 2 * |t| ^ (2 * H) := by
  have hmeas_w : Measurable fun w : FbmPathSpace ↦ w t :=
    (continuous_eval_FbmPathSpace t).measurable
  have hmeas_norm : Measurable fun w : FbmPathSpace ↦ ‖w t‖ ^ 2 := by fun_prop
  have hmeas_term : ∀ i : ℤ, Measurable fun w : FbmPathSpace ↦ ENNReal.ofReal (((w t) i) ^ 2) :=
    fun i ↦ Measurable.ennreal_ofReal ((measurable_coord_FbmPathSpace t i).pow_const 2)
  have hlint : ∫⁻ w : FbmPathSpace, ENNReal.ofReal (‖w t‖ ^ 2) ∂(fbmPathLaw hH_half hH1 σ) =
      ENNReal.ofReal (‖σ‖ ^ 2 * |t| ^ (2 * H)) := by
    have heq : (fun w : FbmPathSpace ↦ ENNReal.ofReal (‖w t‖ ^ 2)) =
        fun w ↦ ∑' i : ℤ, ENNReal.ofReal (((w t) i) ^ 2) := by
      ext w
      rw [norm_sq_eq_tsum_L2Z, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) _]
      have hs := (lp.memℓp (w t)).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
    rw [heq, lintegral_tsum fun i ↦ (hmeas_term i).aemeasurable]
    have hterm : ∀ i : ℤ,
        ∫⁻ w : FbmPathSpace, ENNReal.ofReal (((w t) i) ^ 2) ∂(fbmPathLaw hH_half hH1 σ) =
          ENNReal.ofReal ((σ i) ^ 2 * |t| ^ (2 * H)) := by
      intro i
      have hlaw := hasLaw_coord_eval_fbmPathLaw hH_half hH1 σ i t
      have hint_i :
          Integrable (fun w : FbmPathSpace ↦ ((w t) i) ^ 2) (fbmPathLaw hH_half hH1 σ) := by
        have hmem2 : MemLp (fun w : FbmPathSpace ↦ (w t) i) 2 (fbmPathLaw hH_half hH1 σ) := by
          have hmem_id :
              MemLp id 2 ((fbmPathLaw hH_half hH1 σ).map (fun w : FbmPathSpace ↦ (w t) i)) := by
            rw [hlaw.map_eq]
            exact memLp_id_gaussianReal 2
          exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp hmem_id
        simpa [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
      rw [← ofReal_integral_eq_lintegral_ofReal hint_i (.of_forall fun _ ↦ sq_nonneg _),
        integral_sq_coord_eval_fbmPathLaw hH_half hH1 σ i t]
    simp_rw [hterm]
    have hs_σ : Summable fun i : ℤ ↦ (σ i) ^ 2 := by
      have hs := (lp.memℓp σ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hs_σ.mul_right _),
      tsum_mul_right, ← norm_sq_eq_tsum_L2Z]
  have hint_norm : Integrable (fun w : FbmPathSpace ↦ ‖w t‖ ^ 2) (fbmPathLaw hH_half hH1 σ) := by
    refine ⟨hmeas_norm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnn : (fun w : FbmPathSpace ↦ ‖‖w t‖ ^ 2‖ₑ) =
        fun w ↦ ENNReal.ofReal (‖w t‖ ^ 2) := by
      ext w; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnn, hlint]
    exact ENNReal.ofReal_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint_norm (.of_forall fun _ ↦ sq_nonneg _)
  rw [hlint] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).mp hof

end ContinuousModification

end Papers.arxiv_1408_6128
