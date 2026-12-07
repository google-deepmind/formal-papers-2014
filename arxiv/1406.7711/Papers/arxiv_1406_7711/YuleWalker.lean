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

public import Papers.arxiv_1406_7711.SampleAutocov
public import PaperLib.Statistics.Robust.Qualitative
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.MeasureTheory.OptimalTransport.Strassen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Independence.InfinitePi

/-!
# Qualitative Robustness of the Yule–Walker Estimator

This module formalizes Lemma 3.21 and Theorem 3.19 of Subsection 3.3
(`main.tex` L850–853, L916–996) of Henryk Zähle, *"A definition of qualitative robustness for
general point estimators, and examples"* (`arXiv:1406.7711v3`), building on
`Papers.«arxiv-1406.7711».LinearProcess` and the uniform sample autocovariance LLN (`Lemma 3.20`)
in `Papers.«arxiv-1406.7711».SampleAutocov`:

1. **Weak continuity of finite-dimensional linear-process marginals** (Lemma 3.21):
   `linearProcessLaw_prefixProj_continuous` and `continuousOn_linearProcessLaw_prefixProj`.
2. **Qualitative robustness of the Yule–Walker estimator and Gaussian noise witness**
   (Theorem 3.19): `linearProcessLaw_prefixProj_singleton_zero`, `yuleWalker_asymptotic_robust`,
   `yuleWalker_finite_sample_robust`, `yuleWalker_qualitatively_robust`, `gaussianNoiseProba`, and
   `isQualitativelyRobust_yuleWalker_gaussianNoise`.

## Main declarations

- `linearProcessLaw_prefixProj_continuous`, `continuousOn_linearProcessLaw_prefixProj`.
- `linearProcessLaw_prefixProj_singleton_zero`, `yuleWalker_asymptotic_robust`,
  `yuleWalker_finite_sample_robust`, `yuleWalker_qualitatively_robust`.
- `gaussianNoiseProba`, `isQualitativelyRobust_yuleWalker_gaussianNoise`.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v3`, Subsection 3.3):
- Lemma 3.21 (L916–973):
  `linearProcessLaw_prefixProj_continuous`, `continuousOn_linearProcessLaw_prefixProj`.
- Theorem 3.19 (L851–853, L977–995):
  `linearProcessLaw_prefixProj_singleton_zero`, `yuleWalker_asymptotic_robust`,
  `yuleWalker_finite_sample_robust`, `yuleWalker_qualitatively_robust`,
  `isQualitativelyRobust_yuleWalker_gaussianNoise`.

## Formalization Notes

- Codomain of `\widehat T_n` (L843): the paper writes `\Sigma = (-1, 1)`, whereas `yuleWalkerEstFin`
  and `yuleWalkerEst` take values in `ℝ` because finite-sample realizations can exceed `1` in
  magnitude (e.g. `yuleWalkerEstFin 3 ![1, 3 / 2, 1] = 18 / 17 > 1`; see `Errata.lean`); we
  formalize Theorem 3.19 with codomain `ℝ` (`dist`) and `prohorovDist` on `ProbabilityMeasure ℝ`.
- Proof of Theorem 3.19 (L978): `𝔼[X_0 * X_1] / 𝔼[X_0 ^ 2] = a` (`autocov_ratio_linearProcessLaw`)
  and `𝔼[X_0 ^ 2] > 0` (`integral_sq_coord_linearProcessLaw_pos`) hold for all
  `(a, μ) ∈ yuleWalkerParamSet` including `a = 0`, so asymptotic robustness handles `a = 0` and
  `a ≠ 0` uniformly without claiming `\widehat T_n = 0` almost surely when `a = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

private lemma metrizesTopology_subset {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    {A B : Set X} (hd : Topology.MetrizesTopology (fun x y : B ↦ d x.1 y.1)) (hsub : A ⊆ B) :
    Topology.MetrizesTopology (fun x y : A ↦ d x.1 y.1) := by
  let ι : A → B := Set.inclusion hsub
  refine Topology.metrizesTopology_iff.mpr ⟨Metric.isMetricFun_iff.mpr
    ⟨fun x y ↦ hd.isMetricFun.nonneg (ι x) (ι y), fun x ↦ hd.isMetricFun.self (ι x),
     fun x y h ↦ Set.inclusion_injective hsub (hd.isMetricFun.eq_of_eq_zero h),
     fun x y ↦ hd.isMetricFun.comm (ι x) (ι y),
     fun x y z ↦ hd.isMetricFun.triangle (ι x) (ι y) (ι z)⟩, fun x s ↦ ?_⟩
  rw [mem_nhds_subtype]
  refine ⟨fun ⟨t, ht, hts⟩ ↦ ?_, fun ⟨ε, hε, hs⟩ ↦ ?_⟩
  · obtain ⟨ε, hε, hεt⟩ := (hd.mem_nhds_iff (x := ι x)).mp <|
      continuous_subtype_val.continuousAt.preimage_mem_nhds ht
    exact ⟨ε, hε, fun y hy ↦ hts (hεt (ι y) hy)⟩
  · have hnhds : {q : B | d (ι x).1 q.1 < ε} ∈ 𝓝 (ι x) :=
      (hd.mem_nhds_iff (x := ι x)).mpr ⟨ε, hε, fun _ hq ↦ hq⟩
    obtain ⟨t, ht, htt⟩ := (mem_nhds_subtype _ _ _).mp
      ((continuous_inclusion hsub).continuousAt.preimage_mem_nhds hnhds)
    exact ⟨t, ht, fun y hy ↦ hs y (htt hy)⟩

private lemma isLocallyUniformlyPsiIntegrating_one_of_two {ℳ₀ : Set (ProbabilityMeasure ℝ)}
    (h : IsLocallyUniformlyPsiIntegrating (psiPow 2) ℳ₀) :
    IsLocallyUniformlyPsiIntegrating (psiPow 1) ℳ₀ := by
  rw [isLocallyUniformlyPsiIntegrating_iff] at h ⊢
  intro μ₁ hμ₁ ε hε; obtain ⟨U, hU, a, ha, hbound⟩ := h μ₁ hμ₁ ε hε
  refine ⟨U, hU, a, ha, fun μ₂ hμ₂ ↦ ?_⟩; obtain ⟨hint₂, hle₂⟩ := hbound μ₂ hμ₂
  have hs₁ : MeasurableSet {x : ℝ | a ≤ psiPow 1 x} :=
    (isClosed_le continuous_const (continuous_psiPow 1)).measurableSet
  have hsub : {x : ℝ | a ≤ psiPow 1 x} ⊆ {x : ℝ | a ≤ psiPow 2 x} :=
    fun x hx ↦ hx.trans (psiPow_mono_exponent one_le_two x)
  have hint₁ : IntegrableOn (psiPow 1) {x : ℝ | a ≤ psiPow 1 x} (μ₂ : Measure ℝ) :=
    (hint₂.mono_set hsub).mono' (continuous_psiPow 1).measurable.aestronglyMeasurable.restrict <| by
      filter_upwards [ae_restrict_mem hs₁] with x _
      rw [Real.norm_eq_abs, abs_of_pos (psiPow_pos 1 x)]
      exact psiPow_mono_exponent one_le_two x
  exact ⟨hint₁, ((setIntegral_mono_on hint₁ (hint₂.mono_set hsub) hs₁
    fun x _ ↦ psiPow_mono_exponent one_le_two x).trans
    (setIntegral_mono_set hint₂ (.of_forall fun x ↦ (psiPow_pos 2 x).le)
      (.of_forall hsub))).trans hle₂⟩

/-! ### 2. Weak Continuity of Finite-Dimensional Linear-Process Marginals -/

private def truncLinearPrefix (n h : ℕ) (a : ℝ) (z : ℤ → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ k ∈ Finset.range (h + 1), a ^ k * z ((i : ℤ) - (k : ℤ))

private lemma measurable_truncLinearPrefix (n h : ℕ) (a : ℝ) :
    Measurable (truncLinearPrefix n h a) :=
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_pi_apply ((i : ℤ) - (k : ℤ)))

private lemma prohorovDist_map_le_of_l1_bound {Ω Γ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    [OpensMeasurableSpace (Γ × Γ)] {P : ProbabilityMeasure Ω} {f g : Ω → Γ}
    (hf : Measurable f) (hg : Measurable g) {δ B : ℝ} (hδ : 0 < δ)
    (hInt : Integrable (fun ω ↦ dist (f ω) (g ω)) (P : Measure Ω))
    (hMean : ∫ ω, dist (f ω) (g ω) ∂(P : Measure Ω) ≤ B) (hB : B ≤ δ ^ 2) :
    prohorovDist (P.map f) (P.map g) ≤ δ := by
  have hπ : TauCeti.IsCoupling
      ((P : Measure Ω).map fun ω ↦ (f ω, g ω))
      ((P.map f : ProbabilityMeasure Γ) : Measure Γ)
      ((P.map g : ProbabilityMeasure Γ) : Measure Γ) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf.aemeasurable hg.aemeasurable rfl rfl
  rw [prohorovDist_apply]
  refine MeasureTheory.levyProkhorovDist_le_of_isCoupling hπ ?_
  have hopen : MeasurableSet {z : Γ × Γ | δ < dist z.1 z.2} :=
    (isOpen_lt continuous_const continuous_dist).measurableSet
  rw [Measure.map_apply (hf.prodMk hg) hopen]
  have hsub : {ω : Ω | δ < dist (f ω) (g ω)} ⊆ {ω : Ω | δ ≤ dist (f ω) (g ω)} :=
    fun _ (h : δ < dist (f _) (g _)) ↦ le_of_lt h
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ dist_nonneg) hInt δ
  have hreal : (P : Measure Ω).real {ω : Ω | δ ≤ dist (f ω) (g ω)} ≤ δ :=
    le_of_mul_le_mul_left ((hmarkov.trans hMean).trans (by simpa only [sq] using hB)) hδ
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P : Measure Ω) _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma integrable_sum_abs_of_summable_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ℕ → Ω → ℝ} (hg_meas : ∀ j, Measurable (g j))
    (hg_nn : ∀ j ω, 0 ≤ g j ω) (hg_int : ∀ j, Integrable (g j) P)
    (hg_sum : Summable fun j ↦ ∫ ω, g j ω ∂P) :
    (∀ᵐ ω ∂P, Summable fun j ↦ g j ω) ∧
      Integrable (fun ω ↦ ∑' j, g j ω) P ∧
      ∫ ω, (∑' j, g j ω) ∂P = ∑' j, ∫ ω, g j ω ∂P := by
  have hl_eq : ∀ j, ∫⁻ ω, ‖g j ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, g j ω ∂P) := fun j ↦ by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg_int j)]
    congr 1; exact integral_congr_ae (.of_forall fun ω ↦ by
      change ‖g j ω‖ = g j ω; rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn j ω)])
  have htsum_lt : ∫⁻ ω, ∑' j, ‖g j ω‖ₑ ∂P < ⊤ := by
    rw [lintegral_tsum fun j ↦ (hg_meas j).eNorm.aemeasurable]; simp_rw [hl_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ integral_nonneg (hg_nn j)) hg_sum]
    exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ ω ∂P, Summable fun j ↦ g j ω := by
    filter_upwards [ae_lt_top (Measurable.tsum fun j ↦ (hg_meas j).eNorm) htsum_lt.ne]
      with ω hω
    have hs : Summable fun j ↦ ‖g j ω‖ := by
      simp_rw [eNorm_eq_nnNorm] at hω
      exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)
    exact hs.congr fun j ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn j ω)]
  have hmeas_sum : Measurable fun ω ↦ ∑' j, g j ω := by
    have hnn_eq : (fun ω ↦ ∑' j, g j ω) = fun ω ↦ (∑' j, ENNReal.ofReal (g j ω)).toReal := by
      ext ω; by_cases hs : Summable fun j ↦ g j ω
      · rw [← ENNReal.ofReal_tsum_of_nonneg (hg_nn · ω) hs,
          ENNReal.toReal_ofReal (tsum_nonneg (hg_nn · ω))]
      · rw [tsum_eq_zero_of_not_summable hs]
        have htop : (∑' j, ENNReal.ofReal (g j ω)) = ⊤ := by
          by_contra hne
          exact hs ((NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
            (by simpa [ENNReal.ofReal] using hne))).congr fun j ↦
            Real.coe_toNNReal (g j ω) (hg_nn j ω))
        rw [htop, ENNReal.toReal_top]
    rw [hnn_eq]
    exact (Measurable.tsum fun j ↦
      ENNReal.continuous_ofReal.measurable.comp (hg_meas j)).ennreal_toReal
  have hint : Integrable (fun ω ↦ ∑' j, g j ω) P := by
    refine ⟨hmeas_sum.aestronglyMeasurable, (lintegral_mono fun ω ↦ ?_).trans_lt htsum_lt⟩
    rw [Real.eNorm_of_nonneg (tsum_nonneg (hg_nn · ω))]
    by_cases hs : Summable fun j ↦ g j ω
    · rw [ENNReal.ofReal_tsum_of_nonneg (hg_nn · ω) hs]
      exact tsum_le_tsum fun j ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn j ω)]
    · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]; exact bot_le
  have hsum_norm : Summable fun j ↦ ∫ ω, ‖g j ω‖ ∂P := hg_sum.congr fun j ↦
    integral_congr_ae (.of_forall fun ω ↦ (by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn j ω)] : g j ω = ‖g j ω‖))
  exact ⟨hae, hint, (integral_tsum_of_summable_integral_norm hg_int hsum_norm).symm⟩

private lemma truncLinearPrefix_tail_prohorov_le {n : ℕ} (hn : 1 ≤ n) (h : ℕ) {a : ℝ}
    (ha : |a| < 1) {μ : ProbabilityMeasure ℝ}
    (h1 : Integrable (fun x : ℝ ↦ |x|) (μ : Measure ℝ))
    {M δ : ℝ} (hδ : 0 < δ) (hM : ∫ x, |x| ∂(μ : Measure ℝ) ≤ M)
    (htail : (n : ℝ) * M * (|a| ^ (h + 1) / (1 - |a|)) ≤ δ ^ 2) :
    prohorovDist ((linearProcessLaw a μ).map (prefixProj n))
      ((noiseMeasure μ).map (truncLinearPrefix n h a)) ≤ δ := by
  let P : Measure (ℤ → ℝ) := noiseMeasure μ
  have hmap_eq : (linearProcessLaw a μ).map (prefixProj n) =
      (noiseMeasure μ).map (prefixProj n ∘ linearProcessPath a) :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, linearProcessLaw_toMeasure,
        ProbabilityMeasure.toMeasure_map,
        Measure.map_map (measurable_prefixProj n) (measurable_linearProcessPath a)]
  rw [hmap_eq]
  let F := prefixProj n ∘ linearProcessPath a; let G := truncLinearPrefix n h a
  have hF_meas : Measurable F := (measurable_prefixProj n).comp (measurable_linearProcessPath a)
  have hG_meas : Measurable G := measurable_truncLinearPrefix n h a
  have hid : Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) :=
    h1.mono' measurable_id.aestronglyMeasurable (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have hcoord_tail : ∀ i : Fin n,
      (∀ᵐ z ∂P, |F z i - G z i| ≤
        ∑' j : ℕ, |a ^ (h + 1 + j) * z ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))|) ∧
      Integrable (fun z ↦ ∑' j : ℕ,
        |a ^ (h + 1 + j) * z ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))|) P ∧
      ∫ z, (∑' j : ℕ, |a ^ (h + 1 + j) * z ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))|) ∂P ≤
        M * (|a| ^ (h + 1) / (1 - |a|)) := fun i ↦ by
    let g : ℕ → (ℤ → ℝ) → ℝ :=
      fun j z ↦ |a ^ (h + 1 + j) * z ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))|
    have hg_meas : ∀ j, Measurable (g j) := fun j ↦
      continuous_abs.measurable.comp (measurable_const.mul (measurable_pi_apply _))
    have hg_int : ∀ j, Integrable (g j) P := fun j ↦
      ((integrable_noise_coord hid ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))).const_mul _).abs
    have hg_int_eq : ∀ j, ∫ z, g j z ∂P = |a| ^ (h + 1 + j) * ∫ x, |x| ∂(μ : Measure ℝ) := by
      intro j; simp only [g, abs_mul, abs_pow, integral_const_mul]
      rw [integral_noise_coord h1.aestronglyMeasurable ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))]
    have hg_sum : Summable fun j ↦ ∫ z, g j z ∂P := by
      simp_rw [hg_int_eq, pow_add, mul_assoc]
      exact (((summable_geometric_of_lt_one (abs_nonneg a) ha).mul_right _).mul_left
        (|a| ^ 1)).mul_left (|a| ^ h)
    obtain ⟨_, hint_g, heq_g⟩ :=
      integrable_sum_abs_of_summable_integral hg_meas (fun _ _ ↦ abs_nonneg _) hg_int hg_sum
    have hae_sub : ∀ᵐ z ∂P, |F z i - G z i| ≤ ∑' j : ℕ, g j z := by
      filter_upwards [ae_summable_linearProcessCoord ha h1 i] with z hz
      have hz' : Summable (fun k : ℕ ↦ a ^ k * z ((i : ℤ) - (k : ℤ))) :=
        summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using hz)
      have hdiff : F z i - G z i =
          ∑' j : ℕ, a ^ (j + (h + 1)) * z ((i : ℤ) - ((j + (h + 1) : ℕ) : ℤ)) := by
        simp only [F, G, Function.comp_apply, prefixProj_apply, linearProcessPath_apply,
          linearProcessCoord_apply, truncLinearPrefix]
        linarith [(hz'.sum_add_tsum_nat_add (h + 1)).symm]
      have hsh : Summable (fun j : ℕ ↦
          ‖a ^ (j + (h + 1)) * z ((i : ℤ) - ((j + (h + 1) : ℕ) : ℤ))‖) := by
        simpa only [Real.norm_eq_abs] using (summable_nat_add_iff (h + 1)).mpr hz
      rw [hdiff]; simpa only [g, Real.norm_eq_abs, add_comm] using norm_tsum_le_tsum_norm hsh
    have hint_le : ∫ z, (∑' j : ℕ, g j z) ∂P ≤ M * (|a| ^ (h + 1) / (1 - |a|)) := by
      rw [heq_g]
      have h1_le : ∑' j : ℕ, ∫ z, g j z ∂P =
          (∫ x, |x| ∂(μ : Measure ℝ)) * (|a| ^ (h + 1) / (1 - |a|)) := by
        simp_rw [hg_int_eq, pow_add]
        rw [show (fun j : ℕ ↦ |a| ^ h * |a| ^ 1 * |a| ^ j * ∫ x, |x| ∂(μ : Measure ℝ)) =
            fun j ↦ (|a| ^ (h + 1) * ∫ x, |x| ∂(μ : Measure ℝ)) * |a| ^ j from
          funext fun j ↦ by rw [pow_add]; ring,
          tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg a) ha]; ring
      rw [h1_le]; exact mul_le_mul_of_nonneg_right hM (by positivity)
    exact ⟨hae_sub, hint_g, hint_le⟩
  have hdist_le : ∀ᵐ z ∂P, dist (F z) (G z) ≤ ∑ i : Fin n,
      ∑' j : ℕ, |a ^ (h + 1 + j) * z ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))| := by
    filter_upwards [eventually_all.mpr fun i ↦ (hcoord_tail i).1] with z hz
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)]
    intro i; rw [Real.dist_eq]
    exact (hz i).trans (Finset.single_le_sum (f := fun i' : Fin n ↦
        ∑' j : ℕ, |a ^ (h + 1 + j) * z ((i' : ℤ) - ((h + 1 + j : ℕ) : ℤ))|)
      (fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hsum_int : Integrable (fun z ↦ ∑ i : Fin n,
      ∑' j : ℕ, |a ^ (h + 1 + j) * z ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))|) P :=
    integrable_finsetSum _ fun i _ ↦ (hcoord_tail i).2.1
  have hdist_int : Integrable (fun z ↦ dist (F z) (G z)) P :=
    hsum_int.mono' (hF_meas.dist hG_meas).aestronglyMeasurable <| by
      filter_upwards [hdist_le] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; exact hz
  have hdist_mean : ∫ z, dist (F z) (G z) ∂P ≤ (n : ℝ) * M * (|a| ^ (h + 1) / (1 - |a|)) :=
    calc ∫ z, dist (F z) (G z) ∂P
        ≤ ∫ z, (∑ i : Fin n,
            ∑' j : ℕ, |a ^ (h + 1 + j) * z ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))|) ∂P :=
          integral_mono_ae hdist_int hsum_int hdist_le
      _ = ∑ i : Fin n, ∫ z,
            ∑' j : ℕ, |a ^ (h + 1 + j) * z ((i : ℤ) - ((h + 1 + j : ℕ) : ℤ))| ∂P :=
          integral_finsetSum _ fun i _ ↦ (hcoord_tail i).2.1
      _ ≤ ∑ _ : Fin n, M * (|a| ^ (h + 1) / (1 - |a|)) :=
          Finset.sum_le_sum fun i _ ↦ (hcoord_tail i).2.2
      _ = (n : ℝ) * M * (|a| ^ (h + 1) / (1 - |a|)) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  exact prohorovDist_map_le_of_l1_bound hF_meas hG_meas hδ hdist_int hdist_mean htail

private lemma truncLinearPrefix_coeff_prohorov_le {n : ℕ} (hn : 1 ≤ n) (h : ℕ) (a₁ a₂ : ℝ)
    {μ : ProbabilityMeasure ℝ} (h1 : Integrable (fun x : ℝ ↦ |x|) (μ : Measure ℝ))
    {M δ : ℝ} (hδ : 0 < δ) (hM : ∫ x, |x| ∂(μ : Measure ℝ) ≤ M)
    (hdiff : (n : ℝ) * M * (∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a₂ ^ k|) ≤ δ ^ 2) :
    prohorovDist ((noiseMeasure μ).map (truncLinearPrefix n h a₁))
      ((noiseMeasure μ).map (truncLinearPrefix n h a₂)) ≤ δ := by
  let P : Measure (ℤ → ℝ) := noiseMeasure μ
  let F := truncLinearPrefix n h a₁; let G := truncLinearPrefix n h a₂
  have hF_meas : Measurable F := measurable_truncLinearPrefix n h a₁
  have hG_meas : Measurable G := measurable_truncLinearPrefix n h a₂
  have hint_t : ∀ t : ℤ, Integrable (fun z : ℤ → ℝ ↦ |z t|) P := fun t ↦ integrable_noise_coord h1 t
  have hbound_int : Integrable (fun z : ℤ → ℝ ↦
      ∑ i : Fin n, ∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a₂ ^ k| * |z ((i : ℤ) - (k : ℤ))|) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (hint_t ((i : ℤ) - (k : ℤ))).const_mul _
  have hdist_pt : ∀ z : ℤ → ℝ, dist (F z) (G z) ≤
      ∑ i : Fin n, ∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a₂ ^ k| * |z ((i : ℤ) - (k : ℤ))| := by
    intro z; let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    intro i; rw [Real.dist_eq]
    calc |F z i - G z i|
        = |∑ k ∈ Finset.range (h + 1), (a₁ ^ k - a₂ ^ k) * z ((i : ℤ) - (k : ℤ))| := by
          simp only [F, G, truncLinearPrefix, ← Finset.sum_sub_distrib, sub_mul]
      _ ≤ ∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a₂ ^ k| * |z ((i : ℤ) - (k : ℤ))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
      _ ≤ ∑ j : Fin n, ∑ k ∈ Finset.range (h + 1),
            |a₁ ^ k - a₂ ^ k| * |z ((j : ℤ) - (k : ℤ))| :=
          Finset.single_le_sum (f := fun j : Fin n ↦
            ∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a₂ ^ k| * |z ((j : ℤ) - (k : ℤ))|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
  have hdist_int : Integrable (fun z ↦ dist (F z) (G z)) P :=
    hbound_int.mono' (hF_meas.dist hG_meas).aestronglyMeasurable <| .of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; exact hdist_pt z
  have hdist_mean : ∫ z, dist (F z) (G z) ∂P ≤
      (n : ℝ) * M * (∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a₂ ^ k|) :=
    calc ∫ z, dist (F z) (G z) ∂P
        ≤ ∫ z, (∑ i : Fin n, ∑ k ∈ Finset.range (h + 1),
            |a₁ ^ k - a₂ ^ k| * |z ((i : ℤ) - (k : ℤ))|) ∂P :=
          integral_mono hdist_int hbound_int hdist_pt
      _ = ∑ i : Fin n, ∑ k ∈ Finset.range (h + 1),
            |a₁ ^ k - a₂ ^ k| * ∫ z, |z ((i : ℤ) - (k : ℤ))| ∂P := by
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
            (hint_t _).const_mul _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun k _ ↦ (hint_t _).const_mul _]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ ≤ ∑ _ : Fin n, ∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a₂ ^ k| * M :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
            rw [integral_noise_coord h1.aestronglyMeasurable _]
            exact mul_le_mul_of_nonneg_left hM (abs_nonneg _)
      _ = (n : ℝ) * M * (∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a₂ ^ k|) := by
          rw [← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  exact prohorovDist_map_le_of_l1_bound hF_meas hG_meas hδ hdist_int hdist_mean hdiff

private lemma continuous_map_truncLinearPrefix (n h : ℕ) (a : ℝ) :
    Continuous (fun μ : ProbabilityMeasure ℝ ↦ (noiseMeasure μ).map (truncLinearPrefix n h a)) := by
  let idx : Fin (n + h) → ℤ := fun j ↦ (j : ℤ) - (h : ℤ)
  let φ : (Fin (n + h) → ℝ) → (Fin n → ℝ) := fun y i ↦
    ∑ k ∈ Finset.range (h + 1), a ^ k * y ⟨i.1 + h - k, by omega⟩
  have hφ_cont : Continuous φ := by fun_prop
  have hcomp : (fun μ : ProbabilityMeasure ℝ ↦ (noiseMeasure μ).map (truncLinearPrefix n h a)) =
      fun μ : ProbabilityMeasure ℝ ↦ (ProbabilityMeasure.pi fun _ : Fin (n + h) ↦ μ).map φ := by
    ext1 μ; apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_pi, noiseMeasure_toMeasure]
    have hidx_inj : Function.Injective idx :=
      fun j₁ j₂ h_eq ↦ Fin.ext (by dsimp [idx] at h_eq; omega)
    have hsel_meas : Measurable (fun (z : ℤ → ℝ) (j : Fin (n + h)) ↦ z (idx j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (idx j)
    have htrunc_eq : truncLinearPrefix n h a =
        φ ∘ (fun (z : ℤ → ℝ) (j : Fin (n + h)) ↦ z (idx j)) := by
      ext z i; simp only [truncLinearPrefix, Function.comp_apply, φ, idx]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk_le : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); congr 2; omega
    rw [htrunc_eq, ← Measure.map_map hφ_cont.measurable hsel_meas,
      Measure.map_infinitePi_infinitePi_of_inj hidx_inj, Measure.infinitePi_eq_pi]
  rw [hcomp]
  exact (ProbabilityMeasure.continuous_map hφ_cont).comp
    (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_id))

private lemma prohorovDist_linearProcessLaw_prefixProj_le
    {d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hd02 : Topology.MetrizesTopology (fun μ ν : meanZeroSecondMomentProbSet ↦ d02 μ.1 ν.1))
    {Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)} (hΘ₀ : Θ₀ ⊆ yuleWalkerParamSet)
    (hloc : IsLocallyUniformlyPsiIntegrating (psiPow 1) (yuleWalkerNoiseSet Θ₀))
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ p₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ p₂ ∈ Θ₀, yuleWalkerDist d02 p₁ p₂ ≤ δ →
      prohorovDist ((linearProcessLaw p₁.1 p₁.2).map (prefixProj n))
        ((linearProcessLaw p₂.1 p₂.2).map (prefixProj n)) ≤ ε := by
  have hℳ₀_sub : yuleWalkerNoiseSet Θ₀ ⊆ meanZeroSecondMomentProbSet := fun μ hμ ↦
    let ⟨_, ha⟩ := mem_yuleWalkerNoiseSet_iff.mp hμ; (mem_yuleWalkerParamSet_iff.mp (hΘ₀ ha)).2
  intro ⟨a₁, μ₁⟩ hp₁ ε hε
  have hp₁_param := hΘ₀ hp₁; have hp₁_mem := mem_yuleWalkerParamSet_iff.mp hp₁_param
  have hμ₁_1 : Integrable (fun x : ℝ ↦ |x|) (μ₁ : Measure ℝ) :=
    integrable_abs_of_integrable_sq (mem_meanZeroSecondMomentProbSet_iff.mp hp₁_mem.2).1
  have ha₁ : |a₁| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet hp₁_param
  let δ_a1 : ℝ := (1 - |a₁|) / 2; have hδ_a1 : 0 < δ_a1 := by dsimp [δ_a1]; linarith
  let r : ℝ := max (|a₁| + δ_a1) (1 / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt (by dsimp [δ_a1]; linarith) (by norm_num)
  have hf_abs : IsPsiBounded (psiPow 1) (fun x : ℝ ↦ |x|) := isPsiBounded_iff.mpr
    ⟨continuous_abs, 1, fun x ↦ by rw [one_mul, abs_abs]; exact abs_le_psiPow_one x⟩
  obtain ⟨δ_mom, hδ_mom, hmom_le⟩ := moment_continuous_on_noiseSet zero_le_one hf_abs hd02
    hℳ₀_sub hloc (mem_yuleWalkerNoiseSet_iff.mpr ⟨a₁, hp₁⟩) one_pos
  let M : ℝ := (∫ x, |x| ∂(μ₁ : Measure ℝ)) + 1
  have hM_pos : 0 < M := by
    dsimp [M]; linarith [integral_nonneg (μ := (μ₁ : Measure ℝ)) fun x : ℝ ↦ abs_nonneg x]
  have hlim_tail : Tendsto (fun h : ℕ ↦ (n : ℝ) * M * (r ^ (h + 1) / (1 - r))) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    simpa using ((hpow.comp ((tendsto_add_atTop_nat 1).comp tendsto_id)).div_const
      (1 - r)).const_mul ((n : ℝ) * M)
  obtain ⟨h, hh⟩ := (hlim_tail.eventually (gt_mem_nhds (by positivity : 0 < (ε / 4) ^ 2))).exists
  let τ : ℝ := ε / 4; have hτ : 0 < τ := by positivity
  have hm_fin := metrizesTopology_prohorovDist (Γ := Fin n → ℝ)
  have hev_map : {μ₂ : meanZeroSecondMomentProbSet |
      prohorovDist ((noiseMeasure μ₁).map (truncLinearPrefix n h a₁))
        ((noiseMeasure μ₂.1).map (truncLinearPrefix n h a₁)) < τ} ∈
      𝓝 (⟨μ₁, hp₁_mem.2⟩ : meanZeroSecondMomentProbSet) := by
    have ht := ((continuous_map_truncLinearPrefix n h a₁).comp
      continuous_subtype_val).continuousAt (x := ⟨μ₁, hp₁_mem.2⟩)
    exact (hm_fin.tendsto_iff.mp ht) τ hτ
  rw [hd02.mem_nhds_iff] at hev_map
  obtain ⟨δ_map, hδ_map, hmap_ball⟩ := hev_map
  have hev_poly : ∀ᶠ a₂ in 𝓝 a₁,
      (n : ℝ) * M * (∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a₂ ^ k|) < τ ^ 2 :=
    (by fun_prop : Continuous fun a : ℝ ↦
        (n : ℝ) * M * ∑ k ∈ Finset.range (h + 1), |a₁ ^ k - a ^ k|).continuousAt.eventually
      (gt_mem_nhds (by simp [pow_pos hτ 2]))
  obtain ⟨δ_poly, hδ_poly, hpoly_ball⟩ := Metric.mem_nhds_iff.mp hev_poly
  let δ := min (min δ_a1 (δ_poly / 2)) (min δ_mom (δ_map / 2))
  refine ⟨δ, lt_min (lt_min hδ_a1 (half_pos hδ_poly)) (lt_min hδ_mom (half_pos hδ_map)),
    fun ⟨a₂, μ₂⟩ hp₂ hd ↦ ?_⟩
  have hp₂_param := hΘ₀ hp₂; have hp₂_mem := mem_yuleWalkerParamSet_iff.mp hp₂_param
  have hμ₂_1 : Integrable (fun x : ℝ ↦ |x|) (μ₂ : Measure ℝ) :=
    integrable_abs_of_integrable_sq (mem_meanZeroSecondMomentProbSet_iff.mp hp₂_mem.2).1
  have ha₂ : |a₂| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet hp₂_param
  have hd' : max |a₁ - a₂| (d02 μ₁ μ₂) ≤ δ := by simpa only [yuleWalkerDist_apply] using hd
  have hda : |a₁ - a₂| ≤ δ := (le_max_left _ _).trans hd'
  have hdm : d02 μ₁ μ₂ ≤ δ := (le_max_right _ _).trans hd'
  have ha₂_r : |a₂| ≤ r := by
    have htri : |a₂| ≤ |a₁ - a₂| + |a₁| := by
      have := abs_sub_le a₂ a₁ 0; rw [sub_zero, sub_zero, abs_sub_comm] at this; exact this
    linarith [hda.trans ((min_le_left _ _).trans (min_le_left _ _)),
      le_max_left (|a₁| + δ_a1) (1 / 2 : ℝ)]
  have ha₁_r : |a₁| ≤ r := (le_add_of_nonneg_right hδ_a1.le).trans (le_max_left _ _)
  have hM₁ : ∫ x, |x| ∂(μ₁ : Measure ℝ) ≤ M := by dsimp [M]; linarith
  have hM₂ : ∫ x, |x| ∂(μ₂ : Measure ℝ) ≤ M := by
    have hm_diff := hmom_le μ₂ (mem_yuleWalkerNoiseSet_iff.mpr ⟨a₂, hp₂⟩)
      (hdm.trans ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp [M]; linarith [(abs_le.mp hm_diff).2]
  have htail_le : ∀ a : ℝ, |a| ≤ r → (n : ℝ) * M * (|a| ^ (h + 1) / (1 - |a|)) ≤ τ ^ 2 :=
    fun a har ↦ (mul_le_mul_of_nonneg_left (div_le_div₀ (pow_nonneg hr0.le _)
      (pow_le_pow_left₀ (abs_nonneg _) har _) (sub_pos.mpr hr1) (by linarith))
      (by positivity)).trans hh.le
  have hS1 := truncLinearPrefix_tail_prohorov_le hn h ha₁ hμ₁_1 hτ hM₁ (htail_le a₁ ha₁_r)
  have hS21 : prohorovDist ((noiseMeasure μ₁).map (truncLinearPrefix n h a₁))
      ((noiseMeasure μ₂).map (truncLinearPrefix n h a₁)) ≤ τ :=
    (hmap_ball ⟨μ₂, hp₂_mem.2⟩ ((hdm.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hδ_map))).le
  have hS22 : prohorovDist ((noiseMeasure μ₂).map (truncLinearPrefix n h a₁))
      ((noiseMeasure μ₂).map (truncLinearPrefix n h a₂)) ≤ τ := by
    have hlt_a : a₂ ∈ Metric.ball a₁ δ_poly := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
      exact (hda.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hδ_poly)
    exact truncLinearPrefix_coeff_prohorov_le hn h a₁ a₂ hμ₂_1 hτ hM₂ (hpoly_ball hlt_a).le
  have hS23 : prohorovDist ((noiseMeasure μ₂).map (truncLinearPrefix n h a₂))
      ((linearProcessLaw a₂ μ₂).map (prefixProj n)) ≤ τ := by
    rw [prohorovDist_apply, MeasureTheory.levyProkhorovDist_comm, ← prohorovDist_apply]
    exact truncLinearPrefix_tail_prohorov_le hn h ha₂ hμ₂_1 hτ hM₂ (htail_le a₂ ha₂_r)
  have ht1 := MeasureTheory.levyProkhorovDist_triangle
    ((linearProcessLaw a₁ μ₁).map (prefixProj n) : Measure (Fin n → ℝ))
    ((noiseMeasure μ₁).map (truncLinearPrefix n h a₁) : Measure (Fin n → ℝ))
    ((linearProcessLaw a₂ μ₂).map (prefixProj n) : Measure (Fin n → ℝ))
  have ht2 := MeasureTheory.levyProkhorovDist_triangle
    ((noiseMeasure μ₁).map (truncLinearPrefix n h a₁) : Measure (Fin n → ℝ))
    ((noiseMeasure μ₂).map (truncLinearPrefix n h a₁) : Measure (Fin n → ℝ))
    ((linearProcessLaw a₂ μ₂).map (prefixProj n) : Measure (Fin n → ℝ))
  have ht3 := MeasureTheory.levyProkhorovDist_triangle
    ((noiseMeasure μ₂).map (truncLinearPrefix n h a₁) : Measure (Fin n → ℝ))
    ((noiseMeasure μ₂).map (truncLinearPrefix n h a₂) : Measure (Fin n → ℝ))
    ((linearProcessLaw a₂ μ₂).map (prefixProj n) : Measure (Fin n → ℝ))
  simp only [← prohorovDist_apply] at ht1 ht2 ht3
  linarith [show τ + (τ + (τ + τ)) = ε by dsimp [τ]; ring]

/-- **Lemma 3.21** (`main.tex` L916–973):
when `Θ₀ ⊆ yuleWalkerParamSet` has locally uniformly `ψ₁`-integrating noise marginal
`yuleWalkerNoiseSet Θ₀`, `d02` metrizes `meanZeroSecondMomentProbSet`, and `ρn` metrizes
`ProbabilityMeasure (Fin n → ℝ)` (`1 ≤ n`), the finite-dimensional marginal map
`p ↦ (linearProcessLaw p.1 p.2).map (prefixProj n)` is `(yuleWalkerDist d02, ρn)`-continuous
on `Θ₀`. -/
theorem linearProcessLaw_prefixProj_continuous
    {d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hd02 : Topology.MetrizesTopology (fun μ ν : meanZeroSecondMomentProbSet ↦ d02 μ.1 ν.1))
    {Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)} (hΘ₀ : Θ₀ ⊆ yuleWalkerParamSet)
    (hloc : IsLocallyUniformlyPsiIntegrating (psiPow 1) (yuleWalkerNoiseSet Θ₀))
    {n : ℕ} (hn : 1 ≤ n)
    {ρn : ProbabilityMeasure (Fin n → ℝ) → ProbabilityMeasure (Fin n → ℝ) → ℝ}
    (hρn : Topology.MetrizesTopology ρn) :
    ∀ p₁ ∈ Θ₀, ∀ ε > 0, ∃ δ > 0, ∀ p₂ ∈ Θ₀, yuleWalkerDist d02 p₁ p₂ ≤ δ →
      ρn ((linearProcessLaw p₁.1 p₁.2).map (prefixProj n))
        ((linearProcessLaw p₂.1 p₂.2).map (prefixProj n)) ≤ ε := by
  intro p₁ hp₁ ε hε
  have heq := (metrizesTopology_prohorovDist (Γ := Fin n → ℝ)).areEquivalentMetrics hρn
  obtain ⟨η, hη, hη_ball⟩ := (Metric.areEquivalentMetrics_iff.mp heq
    ((linearProcessLaw p₁.1 p₁.2).map (prefixProj n))).1 ε hε
  obtain ⟨δ, hδ, hδ_p⟩ := prohorovDist_linearProcessLaw_prefixProj_le hd02 hΘ₀ hloc hn
    p₁ hp₁ (η / 2) (half_pos hη)
  exact ⟨δ, hδ, fun p₂ hp₂ hd ↦ (hη_ball _ ((hδ_p p₂ hp₂ hd).trans_lt (half_lt_self hη))).le⟩

/-- Topological `ContinuousOn` form of Lemma 3.21 (`linearProcessLaw_prefixProj_continuous`). -/
theorem continuousOn_linearProcessLaw_prefixProj
    {Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)} (hΘ₀ : Θ₀ ⊆ yuleWalkerParamSet)
    (hloc : IsLocallyUniformlyPsiIntegrating (psiPow 1) (yuleWalkerNoiseSet Θ₀))
    {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fun p : ℝ × ProbabilityMeasure ℝ ↦
      (linearProcessLaw p.1 p.2).map (prefixProj n)) Θ₀ := by
  let dW : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ :=
    fun μ ν ↦ levyProkhorovDist (μ : Measure ℝ) (ν : Measure ℝ)
  have hdW_sub : Topology.MetrizesTopology
      (fun μ ν : meanZeroSecondMomentProbSet ↦ dW μ.1 ν.1) :=
    (metrizesTopology_levyProkhorovDist (E := ℝ)).restrict meanZeroSecondMomentProbSet
  have hsub := linearProcessLaw_prefixProj_continuous hdW_sub hΘ₀ hloc hn
    (metrizesTopology_prohorovDist (Γ := Fin n → ℝ))
  have hm_Θ₀ := metrizesTopology_subset (metrizesTopology_yuleWalkerDist hdW_sub) hΘ₀
  let φ : Θ₀ → ProbabilityMeasure (Fin n → ℝ) :=
    fun p ↦ (linearProcessLaw p.1.1 p.1.2).map (prefixProj n)
  have hcont_φ : Continuous φ :=
    (hm_Θ₀.continuous_iff (metrizesTopology_prohorovDist (Γ := Fin n → ℝ))).mpr fun p₁ ε hε ↦ by
      obtain ⟨δ, hδ, hδ_p⟩ := hsub p₁.1 p₁.2 (ε / 2) (half_pos hε)
      exact ⟨δ, hδ, fun p₂ hlt ↦ (hδ_p p₂.1 p₂.2 hlt.le).trans_lt (half_lt_self hε)⟩
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_φ

/-! ### 3. Qualitative Robustness of the Yule–Walker Estimator -/

private lemma measurable_real_tsum_YW {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ k, Measurable (f k)) : Measurable (fun ω ↦ ∑' k : ℕ, f k ω) := by
  let S : Set Ω := ⋃ B : ℕ, ⋂ N : ℕ, {ω | ∑ k ∈ Finset.range N, ‖f k ω‖ ≤ (B : ℝ)}
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun B ↦ MeasurableSet.iInter fun N ↦
    measurableSet_le (Finset.measurable_sum _ fun k _ ↦ (hf k).norm) measurable_const
  have hS_mem : ∀ ω, ω ∈ S ↔ Summable (fun k ↦ f k ω) := fun ω ↦ by
    rw [← summable_norm_iff]; simp only [S, mem_iUnion, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨B, hB⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hB, fun hs ↦ ?_⟩
    obtain ⟨B, hB⟩ := exists_nat_ge (∑' k, ‖f k ω‖)
    exact ⟨B, fun N ↦ (hs.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans hB⟩
  refine measurable_of_tendsto_metrizable
    (fun N ↦ (Finset.measurable_sum _ fun k _ ↦ hf k).indicator hS_meas)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    (f := fun N ω ↦ S.indicator (fun ω' ↦ ∑ k ∈ Finset.range N, f k ω') ω)
  by_cases hω : ω ∈ S
  · simp only [indicator_of_mem hω]; exact ((hS_mem ω).mp hω).hasSum.tendsto_sum_nat
  · simp only [indicator_of_notMem hω, tsum_eq_zero_of_not_summable ((hS_mem ω).not.mp hω),
      tendsto_const_nhds]

/-- When the noise distribution `μ` is absolutely continuous with respect to Lebesgue measure
`volume` on `ℝ`, the `n`-dimensional marginal `(linearProcessLaw a μ).map (prefixProj n)` assigns
zero measure to `{0}` for every `1 ≤ n` and `|a| < 1`. -/
theorem linearProcessLaw_prefixProj_singleton_zero {a : ℝ} (ha : |a| < 1)
    {μ : ProbabilityMeasure ℝ} (h1 : Integrable (fun x : ℝ ↦ |x|) (μ : Measure ℝ))
    (hac : (μ : Measure ℝ) ≪ volume) {n : ℕ} (hn : 1 ≤ n) :
    ((linearProcessLaw a μ).map (prefixProj n) : Measure (Fin n → ℝ)) {0} = 0 := by
  let P : Measure (ℤ → ℝ) := noiseMeasure μ
  let S_set : Set ℤ := {0}; let T_set : Set ℤ := {j : ℤ | j < 0}
  have hST : Disjoint S_set T_set := Set.disjoint_left.mpr fun x hxS hxT ↦ by
    simp only [S_set, T_set, mem_singleton_iff, mem_ofPred_eq] at hxS hxT; omega
  let Z0 : (ℤ → ℝ) → ℝ := fun z ↦ (S_set.domRestrict z) ⟨0, mem_singleton 0⟩
  let φT : (T_set → ℝ) → ℝ := fun y ↦
    -∑' k : ℕ, a ^ (k + 1) * y ⟨-((k + 1 : ℕ) : ℤ), by
      change -((k + 1 : ℕ) : ℤ) < 0; linarith [show (0 : ℤ) < ((k + 1 : ℕ) : ℤ) by positivity]⟩
  let R : (ℤ → ℝ) → ℝ := φT ∘ T_set.domRestrict
  have hφT_meas : Measurable φT := (measurable_real_tsum_YW fun k ↦
    measurable_const.mul (measurable_pi_apply _)).neg
  have hZ0_meas : Measurable Z0 := measurable_pi_apply _
  have hR_meas : Measurable R :=
    hφT_meas.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  have hind : IndepFun Z0 R P := by
    have hind0 : IndepFun S_set.domRestrict T_set.domRestrict P := by
      simpa only [P, noiseMeasure_toMeasure] using
        TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ (μ : Measure ℝ)) hST
    exact hind0.comp (measurable_pi_apply _) hφT_meas
  have hdiag : P {z : ℤ → ℝ | Z0 z = R z} = 0 := by
    have hmeas_diag : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hZ0_law : P.map Z0 = (μ : Measure ℝ) := by
      have hZ0_eq : Z0 = fun z : ℤ → ℝ ↦ z 0 := rfl
      rw [hZ0_eq]; simpa only [P, noiseMeasure_toMeasure] using
        Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ (μ : Measure ℝ)) 0
    rw [show {z : ℤ → ℝ | Z0 z = R z} = (fun z ↦ (Z0 z, R z)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} from rfl,
      ← Measure.map_apply (hZ0_meas.prodMk hR_meas) hmeas_diag,
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hZ0_meas.aemeasurable
        hR_meas.aemeasurable).mp hind,
      Measure.prod_apply_symm hmeas_diag, hZ0_law]
    have hnull_y : ∀ y : ℝ,
        (μ : Measure ℝ) ((fun x : ℝ ↦ (x, y)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0 := fun y ↦ by
      rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {y} from by ext x; simp]
      exact hac Real.volume_singleton
    simp_rw [hnull_y, lintegral_zero]
  have hae_ne : ∀ᵐ z ∂P, linearProcessCoord a 0 z ≠ 0 := by
    have hdiag_ae : ∀ᵐ z ∂P, Z0 z ≠ R z := ae_iff.mpr (by simpa [not_not] using hdiag)
    filter_upwards [ae_summable_linearProcessCoord ha h1 0, hdiag_ae] with z hz hne
    have hz' : Summable (fun k : ℕ ↦ a ^ k * z ((0 : ℤ) - (k : ℤ))) :=
      summable_norm_iff.mp (by simpa only [Real.norm_eq_abs, Nat.cast_zero] using hz)
    have hsplit : linearProcessCoord a 0 z = z 0 - R z := by
      rw [linearProcessCoord_apply, Nat.cast_zero, hz'.tsum_eq_zero_add,
        show (fun k : ℕ ↦ a ^ (k + 1) * z ((0 : ℤ) - ((k + 1 : ℕ) : ℤ))) =
          fun k : ℕ ↦ a ^ (k + 1) * z (-((k + 1 : ℕ) : ℤ)) from
          funext fun k ↦ by simp only [zero_sub]]
      simp only [Nat.cast_zero, sub_zero, pow_zero, one_mul, R,
        Function.comp_apply, φT, Set.domRestrict_apply, sub_neg_eq_add]
    exact fun hzero ↦ hne (sub_eq_zero.mp (hsplit ▸ hzero))
  have hzero_sub : (prefixProj n ∘ linearProcessPath a) ⁻¹' ({0} : Set (Fin n → ℝ)) ⊆
      {z : ℤ → ℝ | linearProcessCoord a 0 z = 0} :=
    fun z (hz : prefixProj n (linearProcessPath a z) = 0) ↦ by
      change linearProcessCoord a 0 z = 0
      simpa only [prefixProj_apply, linearProcessPath_apply, Pi.zero_apply] using
        congrFun hz ⟨0, hn⟩
  rw [ProbabilityMeasure.toMeasure_map, linearProcessLaw_toMeasure,
    Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton 0),
    Measure.map_apply (measurable_linearProcessPath a)
      ((measurable_prefixProj n) (measurableSet_singleton 0))]
  change P ((prefixProj n ∘ linearProcessPath a) ⁻¹' {0}) = 0
  exact measure_mono_null hzero_sub (by simpa [not_not] using ae_iff.mp hae_ne)

/-- **Asymptotic robustness of the Yule–Walker estimator**: under local uniform `ψ₂`-integrability
of `yuleWalkerNoiseSet Θ₀`, `yuleWalkerEst` is asymptotically `(yuleWalkerDist d02, prohorovDist)`-
robust on `Θ₀` (uniformly handling `a = 0` and `a ≠ 0` without assuming `μ ≪ volume`). -/
theorem yuleWalker_asymptotic_robust
    {d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hd02 : Topology.MetrizesTopology (fun μ ν : meanZeroSecondMomentProbSet ↦ d02 μ.1 ν.1))
    {Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)} (hΘ₀ : Θ₀ ⊆ yuleWalkerParamSet)
    (hloc : IsLocallyUniformlyPsiIntegrating (psiPow 2) (yuleWalkerNoiseSet Θ₀)) :
    ProbabilityTheory.IsAsymptoticallyRobust (yuleWalkerDist d02) prohorovDist
      (fun p : ℝ × ProbabilityMeasure ℝ ↦ linearProcessLaw p.1 p.2) yuleWalkerEst Θ₀ := by
  have hm_Θ₀ := metrizesTopology_subset (metrizesTopology_yuleWalkerDist hd02) hΘ₀
  refine hampel_huber_asymptotic_id_metric (T := fun p : ℝ × ProbabilityMeasure ℝ ↦ p.1)
    (fun p hp ↦ hm_Θ₀.isMetricFun.self ⟨p, hp⟩)
    (fun n _ _ _ ↦ (measurable_yuleWalkerEst n).aemeasurable) ?_ ?_
  · intro p₁ _ η hη; refine ⟨η, hη, fun p₂ _ hle ↦ ?_⟩
    rw [Real.dist_eq]
    exact (le_max_left _ _).trans (by simpa only [yuleWalkerDist_apply] using hle)
  · intro p₁ hp₁ ε hε
    have hp₁_param := hΘ₀ hp₁
    have hℳ₀_sub : yuleWalkerNoiseSet Θ₀ ⊆ meanZeroSecondMomentProbSet := fun μ hμ ↦
      let ⟨_, ha⟩ := mem_yuleWalkerNoiseSet_iff.mp hμ; (mem_yuleWalkerParamSet_iff.mp (hΘ₀ ha)).2
    let γ₀ : (ℝ × ProbabilityMeasure ℝ) → ℝ := fun p ↦
      ∫ y, (y 0) ^ 2 ∂(linearProcessLaw p.1 p.2 : Measure (ℕ → ℝ))
    have hγ₀_pos : 0 < γ₀ p₁ := (integral_sq_coord_linearProcessLaw_pos hp₁_param 0).2
    have hγ₀_cont : ∀ p ∈ Θ₀, γ₀ p = (∫ x, x ^ 2 ∂(p.2 : Measure ℝ)) / (1 - p.1 ^ 2) :=
      fun p hp ↦ (integral_sq_coord_linearProcessLaw_pos (hΘ₀ hp) 0).1
    have hf_sq : IsPsiBounded (psiPow 2) (fun x : ℝ ↦ x ^ 2) := isPsiBounded_iff.mpr ⟨by fun_prop,
      1, fun x ↦ by rw [one_mul, abs_of_nonneg (sq_nonneg x)]; exact sq_le_psiPow_two x⟩
    have ha₁_lt : |p₁.1| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet hp₁_param
    have h1a₁ : 0 < 1 - p₁.1 ^ 2 := sub_pos.mpr <| by
      simpa [sq_abs] using pow_lt_pow_left₀ ha₁_lt (abs_nonneg _) two_ne_zero
    let S₁ : ℝ := ∫ x, x ^ 2 ∂(p₁.2 : Measure ℝ)
    have hS₁_pos : 0 < S₁ := (mem_meanZeroSecondMomentProbSet_iff.mp
      (mem_yuleWalkerParamSet_iff.mp hp₁_param).2).2.2
    obtain ⟨δ_m, hδ_m, hδ_m_le⟩ := moment_continuous_on_noiseSet zero_le_two hf_sq hd02 hℳ₀_sub
      hloc (mem_yuleWalkerNoiseSet_iff.mpr ⟨p₁.1, hp₁⟩) (ε := S₁ / 2) (half_pos hS₁_pos)
    let δ_a : ℝ := (1 - p₁.1 ^ 2) / 2; have hδ_a : 0 < δ_a := half_pos h1a₁
    let δ_γ : ℝ := min δ_a δ_m
    have hγ_lb : ∀ p₂ ∈ Θ₀, yuleWalkerDist d02 p₁ p₂ ≤ δ_γ → γ₀ p₁ / 4 ≤ γ₀ p₂ := fun p₂ hp₂ hd ↦ by
      have hd' : max |p₁.1 - p₂.1| (d02 p₁.2 p₂.2) ≤ min δ_a δ_m := by
        simpa only [yuleWalkerDist_apply] using hd
      have hda := (le_max_left _ _).trans (hd'.trans (min_le_left _ _))
      have hdm := (le_max_right _ _).trans (hd'.trans (min_le_right _ _))
      have ha₂ : |p₂.1| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet (hΘ₀ hp₂)
      have h1a₂ : 0 < 1 - p₂.1 ^ 2 := sub_pos.mpr <| by
        simpa [sq_abs] using pow_lt_pow_left₀ ha₂ (abs_nonneg _) two_ne_zero
      have hS₂_lb : S₁ / 2 ≤ ∫ x, x ^ 2 ∂(p₂.2 : Measure ℝ) := by
        linarith [(abs_le.mp (hδ_m_le p₂.2 (mem_yuleWalkerNoiseSet_iff.mpr ⟨p₂.1, hp₂⟩) hdm)).1]
      have h1a₂_ub : 1 - p₂.1 ^ 2 ≤ 2 * (1 - p₁.1 ^ 2) := by
        have hsum : |p₁.1 + p₂.1| ≤ 2 := (abs_add_le _ _).trans (by linarith [ha₁_lt, ha₂])
        have hdiff_mul : |(p₁.1 - p₂.1) * (p₁.1 + p₂.1)| ≤ 1 - p₁.1 ^ 2 := by
          rw [abs_mul]
          exact (mul_le_mul hda hsum (abs_nonneg _) (by positivity)).trans_eq (by dsimp [δ_a]; ring)
        linarith [(abs_le.mp hdiff_mul).2,
          show 1 - p₂.1 ^ 2 = (1 - p₁.1 ^ 2) + (p₁.1 - p₂.1) * (p₁.1 + p₂.1) by ring]
      rw [hγ₀_cont p₁ hp₁, hγ₀_cont p₂ hp₂]
      calc (S₁ / (1 - p₁.1 ^ 2)) / 4
          = (S₁ / 2) / (2 * (1 - p₁.1 ^ 2)) := by field_simp [h1a₁.ne']; ring
        _ ≤ (∫ x, x ^ 2 ∂(p₂.2 : Measure ℝ)) / (1 - p₂.1 ^ 2) :=
            div_le_div₀ (by positivity) hS₂_lb h1a₂ h1a₂_ub
    let η₀ : ℝ := min (γ₀ p₁ / 8) (γ₀ p₁ * (ε / 2) / 16)
    let η₁ : ℝ := γ₀ p₁ * (ε / 2) / 16
    obtain ⟨δ₀, hδ₀, n₀, _, hdev₀⟩ :=
      sampleAutocov_measure_ge_le_of_isLocallyUniformlyPsiIntegrating hd02 hΘ₀ hloc 0 hp₁
        (half_pos hε) (lt_min (by positivity) (by positivity) : 0 < η₀)
    obtain ⟨δ₁, hδ₁, n₁, _, hdev₁⟩ :=
      sampleAutocov_measure_ge_le_of_isLocallyUniformlyPsiIntegrating hd02 hΘ₀ hloc 1 hp₁
        (half_pos hε) (by positivity : 0 < η₁)
    refine ⟨min δ_γ (min δ₀ δ₁), lt_min (lt_min hδ_a hδ_m) (lt_min hδ₀ hδ₁), max n₀ (n₁ + 1),
      by omega, fun p₂ hp₂ hd n hn ↦ ?_⟩
    have hm0' := hdev₀ n ((le_max_left _ _).trans hn) p₂ hp₂
      (hd.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hm1' := hdev₁ (n - 1) (by have := (le_max_right n₀ (n₁ + 1)).trans hn; omega) p₂ hp₂
      (hd.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hγ₂_pos : 0 < γ₀ p₂ :=
      lt_of_lt_of_le (by positivity) (hγ_lb p₂ hp₂ (hd.trans (min_le_left _ _)))
    have ha₂ : |p₂.1| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet (hΘ₀ hp₂)
    have hratio :
        ∫ y, y 0 * y 1 ∂(linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ)) = p₂.1 * γ₀ p₂ := by
      have hr := autocov_ratio_linearProcessLaw (hΘ₀ hp₂)
      change
        (∫ y, y 0 * y 1 ∂(linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))) / γ₀ p₂ = p₂.1 at hr
      exact (div_eq_iff hγ₂_pos.ne').mp hr
    let E₀ : Set (ℕ → ℝ) := {x | η₀ ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, x i * x ((i : ℕ) + 0)) -
      ∫ y, y 0 * y 0 ∂(linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))|}
    let E₁ : Set (ℕ → ℝ) := {x | η₁ ≤ |(((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1),
        x i * x ((i : ℕ) + 1)) -
      ∫ y, y 0 * y 1 ∂(linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))|}
    have hsub : {x : ℕ → ℝ | ε / 2 ≤ dist (yuleWalkerEst n x) p₂.1} ⊆ E₀ ∪ E₁ := by
      intro x hx; by_contra hnot
      have hx0 : |((n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2) - γ₀ p₂| < η₀ := by
        have hlt0 : |((n : ℝ)⁻¹ * ∑ i : Fin n, x i * x ((i : ℕ) + 0)) -
            ∫ y, y 0 * y 0 ∂(linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))| < η₀ :=
          lt_of_not_ge fun h ↦ hnot (Or.inl h)
        simpa [γ₀, sq] using hlt0
      have hx1 : |(((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1), x i * x ((i : ℕ) + 1)) -
          p₂.1 * γ₀ p₂| < η₁ := by
        have hlt1 : |(((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1), x i * x ((i : ℕ) + 1)) -
            ∫ y, y 0 * y 1 ∂(linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))| < η₁ :=
          lt_of_not_ge fun h ↦ hnot (Or.inr h)
        rwa [hratio] at hlt1
      let den : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ 2
      let num : ℝ := ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1),
        prefixProj n x ⟨i.1, by omega⟩ * prefixProj n x ⟨i.1 + 1, by omega⟩
      have hden_lb : γ₀ p₁ / 8 < den := by
        have h1 : γ₀ p₂ - η₀ < den := by linarith [(abs_lt.mp hx0).1]
        have h2 : γ₀ p₁ / 4 ≤ γ₀ p₂ := hγ_lb p₂ hp₂ (hd.trans (min_le_left _ _))
        have h3 : η₀ ≤ γ₀ p₁ / 8 := min_le_left _ _
        linarith
      have hden_pos : 0 < den := lt_trans (by positivity) hden_lb
      have hsum_pos : 0 < ∑ i : Fin n, (prefixProj n x i) ^ 2 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [show (∑ i : Fin n, (prefixProj n x i) ^ 2) = (n : ℝ) * den by
          dsimp [den]; simp_rw [prefixProj_apply]; field_simp [hn_pos.ne']]
        exact mul_pos hn_pos hden_pos
      have hest_eq : yuleWalkerEst n x = num / den := by
        rw [yuleWalkerEst_apply, yuleWalkerEstFin_of_pos hsum_pos]
        simp only [den, num, prefixProj_apply]
      have hdiff_id : yuleWalkerEst n x - p₂.1 =
          ((num - p₂.1 * γ₀ p₂) - p₂.1 * (den - γ₀ p₂)) / den := by
        rw [hest_eq]; field_simp [hden_lb.ne']; ring
      have hdist_lt : dist (yuleWalkerEst n x) p₂.1 < ε / 2 := by
        rw [Real.dist_eq, hdiff_id, abs_div, abs_of_pos hden_pos]
        have htop_lt : |(num - p₂.1 * γ₀ p₂) - p₂.1 * (den - γ₀ p₂)| < η₁ + 1 * η₀ := by
          have h1 : |num - p₂.1 * γ₀ p₂| < η₁ := by simpa [num, prefixProj_apply] using hx1
          have h2 : |p₂.1 * (den - γ₀ p₂)| ≤ 1 * η₀ := by
            rw [abs_mul]; exact mul_le_mul ha₂.le hx0.le (abs_nonneg _) zero_le_one
          linarith [abs_sub (num - p₂.1 * γ₀ p₂) (p₂.1 * (den - γ₀ p₂))]
        have hlt_frac : |(num - p₂.1 * γ₀ p₂) - p₂.1 * (den - γ₀ p₂)| / den <
            (η₁ + η₀) / (γ₀ p₁ / 8) :=
          (div_lt_div_of_pos_right htop_lt hden_pos).trans_le <| by
            rw [one_mul]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb.le
        have hfrac_le : (η₁ + η₀) / (γ₀ p₁ / 8) ≤ ε / 2 := by
          have hnum_le : η₁ + η₀ ≤ (γ₀ p₁ / 8) * (ε / 2) := by
            have hη₀ : η₀ ≤ γ₀ p₁ * (ε / 2) / 16 := min_le_right _ _
            dsimp [η₁]; linarith
          exact (div_le_iff₀ (by positivity : 0 < γ₀ p₁ / 8)).mpr (by linarith)
        exact hlt_frac.trans_le hfrac_le
      exact absurd hdist_lt (not_lt.mpr hx)
    calc ((linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))
          {x | ε / 2 ≤ dist (yuleWalkerEst n x) p₂.1})
        ≤ (linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ)) E₀ +
            (linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ)) E₁ :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hm0' hm1'
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Finite-sample robustness of the Yule–Walker estimator**: under local uniform `ψ₁`-
integrability and Lebesgue absolute continuity of `yuleWalkerNoiseSet Θ₀`, `yuleWalkerEst` is
finite-sample `(yuleWalkerDist d02, prohorovDist)`-robust on `Θ₀`. -/
theorem yuleWalker_finite_sample_robust
    {d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hd02 : Topology.MetrizesTopology (fun μ ν : meanZeroSecondMomentProbSet ↦ d02 μ.1 ν.1))
    {Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)} (hΘ₀ : Θ₀ ⊆ yuleWalkerParamSet)
    (hloc : IsLocallyUniformlyPsiIntegrating (psiPow 1) (yuleWalkerNoiseSet Θ₀))
    (hac : ∀ μ ∈ yuleWalkerNoiseSet Θ₀, (μ : Measure ℝ) ≪ volume) :
    ProbabilityTheory.IsFiniteSampleRobust (yuleWalkerDist d02) prohorovDist
      (fun p : ℝ × ProbabilityMeasure ℝ ↦ linearProcessLaw p.1 p.2) yuleWalkerEst Θ₀ := by
  refine hampel_huber_finite_sample_product_ae (t_hat := yuleWalkerEstFin)
    (metrizesTopology_prohorovDist (Γ := ℝ)) (fun n _ ↦ measurable_yuleWalkerEstFin n)
    ?_ (fun n _ x ↦ yuleWalkerEst_apply n x)
    (fun n hn p₁ hp₁ ε hε ↦
      prohorovDist_linearProcessLaw_prefixProj_le hd02 hΘ₀ hloc hn p₁ hp₁ ε hε)
  intro n hn p hp
  have hp_param := hΘ₀ hp
  have h1 : Integrable (fun x : ℝ ↦ |x|) (p.2 : Measure ℝ) :=
    integrable_abs_of_integrable_sq
      (mem_meanZeroSecondMomentProbSet_iff.mp (mem_yuleWalkerParamSet_iff.mp hp_param).2).1
  have hzero : ((linearProcessLaw p.1 p.2).map (prefixProj n) : Measure (Fin n → ℝ)) {0} = 0 :=
    linearProcessLaw_prefixProj_singleton_zero (abs_fst_lt_one_of_mem_yuleWalkerParamSet hp_param)
      h1 (hac p.2 (mem_yuleWalkerNoiseSet_iff.mpr ⟨p.1, hp⟩)) hn
  have hne : ∀ᵐ v ∂((linearProcessLaw p.1 p.2).map (prefixProj n) : Measure (Fin n → ℝ)),
      v ≠ 0 := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using hzero
  filter_upwards [hne] with v hv
  exact (continuousOn_yuleWalkerEstFin_ne_zero n).continuousAt
    ((isOpen_ne (x := (0 : Fin n → ℝ))).mem_nhds hv)

/-- **Theorem 3.19** (`main.tex` L851–853, L977–995): if `Θ₀ ⊆ yuleWalkerParamSet` has locally
uniformly `ψ₂`-integrating noise marginal `yuleWalkerNoiseSet Θ₀` whose elements are all absolutely
continuous with respect to Lebesgue measure, and `d02` metrizes the weak topology on
`meanZeroSecondMomentProbSet`, then the Yule–Walker estimator `yuleWalkerEst` is qualitatively
`(yuleWalkerDist d02, prohorovDist)`-robust on `Θ₀`. -/
theorem yuleWalker_qualitatively_robust
    {d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hd02 : Topology.MetrizesTopology (fun μ ν : meanZeroSecondMomentProbSet ↦ d02 μ.1 ν.1))
    {Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)} (hΘ₀ : Θ₀ ⊆ yuleWalkerParamSet)
    (hloc : IsLocallyUniformlyPsiIntegrating (psiPow 2) (yuleWalkerNoiseSet Θ₀))
    (hac : ∀ μ ∈ yuleWalkerNoiseSet Θ₀, (μ : Measure ℝ) ≪ volume) :
    ProbabilityTheory.IsQualitativelyRobust (yuleWalkerDist d02) prohorovDist
      (fun p : ℝ × ProbabilityMeasure ℝ ↦ linearProcessLaw p.1 p.2) yuleWalkerEst Θ₀ :=
  isQualitativelyRobust_iff_asymptotic_and_finiteSample.mpr
    ⟨yuleWalker_asymptotic_robust hd02 hΘ₀ hloc,
      yuleWalker_finite_sample_robust hd02 hΘ₀ (isLocallyUniformlyPsiIntegrating_one_of_two hloc)
        hac⟩

/-- Standard Gaussian probability measure `N(0, 1)` on `ℝ`. -/
def gaussianNoiseProba : ProbabilityMeasure ℝ :=
  ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩

/-- Definitional expansion of `gaussianNoiseProba`. -/
lemma gaussianNoiseProba_def :
    gaussianNoiseProba = ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ := by
  rfl

@[simp]
lemma gaussianNoiseProba_toMeasure :
    (gaussianNoiseProba : Measure ℝ) = ProbabilityTheory.gaussianReal 0 1 := by
  rfl

/-- Concrete non-vacuity witness for Theorem 3.19: on the Gaussian AR(1) submodel
`(-1, 1) × {N(0, 1)}`, all hypotheses of `yuleWalker_qualitatively_robust` hold and the
Yule–Walker estimator `yuleWalkerEst` is qualitatively `(yuleWalkerDist d02, prohorovDist)`-robust.
-/
theorem isQualitativelyRobust_yuleWalker_gaussianNoise
    {d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hd02 : Topology.MetrizesTopology (fun μ ν : meanZeroSecondMomentProbSet ↦ d02 μ.1 ν.1)) :
    ProbabilityTheory.IsQualitativelyRobust (yuleWalkerDist d02) prohorovDist
      (fun p : ℝ × ProbabilityMeasure ℝ ↦ linearProcessLaw p.1 p.2) yuleWalkerEst
      (Set.Ioo (-1 : ℝ) 1 ×ˢ {gaussianNoiseProba}) := by
  have hgauss_mem : gaussianNoiseProba ∈ meanZeroSecondMomentProbSet := by
    rw [mem_meanZeroSecondMomentProbSet_iff, gaussianNoiseProba_toMeasure]
    have hmean : ∫ x, x ∂ProbabilityTheory.gaussianReal 0 1 = 0 :=
      ProbabilityTheory.integral_id_gaussianReal
    have hv := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hv
    exact ⟨(ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq, hmean,
      (by simpa [hmean] using hv : ∫ x, x ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1) ▸
        zero_lt_one⟩
  have hΘ₀ : Set.Ioo (-1 : ℝ) 1 ×ˢ {gaussianNoiseProba} ⊆ yuleWalkerParamSet := fun p hp ↦
    mem_yuleWalkerParamSet_iff.mpr ⟨hp.1, by rw [mem_singleton_iff.mp hp.2]; exact hgauss_mem⟩
  have hsub_noise : yuleWalkerNoiseSet (Set.Ioo (-1 : ℝ) 1 ×ˢ {gaussianNoiseProba}) ⊆
      {gaussianNoiseProba} := fun μ hμ ↦
    let ⟨_, ha⟩ := mem_yuleWalkerNoiseSet_iff.mp hμ; ha.2
  have hunif : IsUniformlyPsiIntegrating (psiPow 2) {gaussianNoiseProba} := by
    have hψ : Integrable (psiPow 2) (gaussianNoiseProba : Measure ℝ) :=
      mem_psiProbSet_iff.mp (meanZeroSecondMomentProbSet_subset_psiProbSet_two hgauss_mem)
    have hs_m : ∀ n : ℕ, MeasurableSet {x : ℝ | (n : ℝ) ≤ psiPow 2 x} := fun n ↦
      (isClosed_le continuous_const (continuous_psiPow 2)).measurableSet
    have hlim : Tendsto (fun n : ℕ ↦
        ∫ x in {x : ℝ | (n : ℝ) ≤ psiPow 2 x}, psiPow 2 x ∂(gaussianNoiseProba : Measure ℝ))
        atTop (𝓝 0) := by
      have hdom := tendsto_integral_of_dominated_convergence (psiPow 2)
        (fun n ↦ ((continuous_psiPow 2).measurable.indicator (hs_m n)).aestronglyMeasurable) hψ
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦
            (psiPow_pos 2 _).le) _)]
          exact Set.indicator_le_self' (fun _ _ ↦ (psiPow_pos 2 _).le) _)
        (Eventually.of_forall fun x ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt (psiPow 2 x)
          exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
            rw [Set.indicator_of_notMem (not_le.mpr (hN.trans_le (Nat.cast_le.mpr hn)))])
      rw [integral_zero] at hdom; exact hdom.congr fun n ↦ integral_indicator (hs_m n)
    rw [isUniformlyPsiIntegrating_iff]
    intro ε hε; obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    let a : ℝ := max (N : ℝ) 1
    refine ⟨a, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun μ hμ ↦ ?_⟩
    rw [mem_singleton_iff.mp hμ]
    exact ⟨hψ.integrableOn, (setIntegral_mono_set hψ.integrableOn
      (.of_forall fun x ↦ (psiPow_pos 2 x).le)
      (.of_forall fun _ (hx : a ≤ psiPow 2 _) ↦ (le_max_left _ _).trans hx)).trans hN.le⟩
  have hloc : IsLocallyUniformlyPsiIntegrating (psiPow 2)
      (yuleWalkerNoiseSet (Set.Ioo (-1 : ℝ) 1 ×ˢ {gaussianNoiseProba})) :=
    IsUniformlyPsiIntegrating.isLocallyUniformlyPsiIntegrating <|
      isUniformlyPsiIntegrating_iff.mpr fun ε hε ↦
        let ⟨a, ha, hb⟩ := isUniformlyPsiIntegrating_iff.mp hunif ε hε
        ⟨a, ha, fun μ hμ ↦ hb μ (hsub_noise hμ)⟩
  have hac : ∀ μ ∈ yuleWalkerNoiseSet (Set.Ioo (-1 : ℝ) 1 ×ˢ {gaussianNoiseProba}),
      (μ : Measure ℝ) ≪ volume := fun μ hμ ↦ by
    rw [mem_singleton_iff.mp (hsub_noise hμ), gaussianNoiseProba_toMeasure]
    exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
  exact yuleWalker_qualitatively_robust hd02 hΘ₀ hloc hac

end Papers.arxiv_1406_7711
