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

public import Papers.arxiv_1406_7711.Nonparametric
public import Papers.arxiv_1406_7711.StrongMixing
public import Papers.arxiv_1406_7711.YuleWalker
public import Papers.arxiv_1406_7711.Parametric
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Formal Counterexamples and Disproofs for Source Discrepancies

This module establishes formal, standard-Lean-axiom counterexamples and disproofs for the five
source-text discrepancies in Henryk Zähle, *"A definition of qualitative robustness for general
point estimators, and examples"* (`arXiv:1406.7711v3`):

1. **Mizera (2010) Lemma 4 global supremum failure on `ℝ`** (proof of Theorem 3.5(i),
   `main.tex` L490): `mizera_global_sup_prohorov_fails` and
   `not_tendsto_iSup_prohorov_empProbMeasure`.
2. **Literal Theorem 3.6(i) `Θ₀` quantifier shadowing** (`main.tex` L522–526):
   `literal_strongMixing_shadowing_counterexample`.
3. **Yule–Walker estimator codomain exceeding `(-1, 1)`** (Subsection 3.3 / Theorem 3.19,
   `main.tex` L843): `yuleWalkerEstFin_sample_gt_one` and
   `linearProcessLaw_yuleWalkerEst_notMem_Ioo_pos`.
4. **Theorem 3.15 unstated `I_n = n I_1` scaling step** (`main.tex` L784):
   `nonIid_regular_model_fisherInfo_not_scaled`.
5. **Rate-parameterized exponential impossibility for `T(θ) = θ`** (Examples 3.14 and 3.17,
   `main.tex` L743, L799): `expRate_no_cramerRao_efficient_for_id` and
   `not_integrable_inv_expMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

/-! ### 1. Mizera (2010) Lemma 4 Global Supremum Failure on `ℝ` -/

section MizeraFailure

/-- On `E = ℝ`, for every `n ≥ 1` there exists a finitely supported probability measure `μ`
(uniform on `{0, 2, ..., 2(4n - 1)}`) such that `prohorovDist (empProbMeasure n x) μ ≥ 1 / 2`
holds identically, giving
`(infinitePiProba μ) {x | 1 / 2 ≤ prohorovDist (empProbMeasure n x) μ} = 1`
and refuting a global uniform Prohorov bound over all probability measures on `ℝ`. -/
theorem mizera_global_sup_prohorov_fails {n : ℕ} (hn : 1 ≤ n) :
    ∃ μ : ProbabilityMeasure ℝ, μ ∈ MeasureTheory.compactSupportProbSet ℝ ∧
      (infinitePiProba μ : Measure (ℕ → ℝ))
        {x | (1 / 2 : ℝ) ≤ prohorovDist (empProbMeasure n x) μ} = 1 := by
  have hn4 : 1 ≤ 4 * n := by omega
  let μ : ProbabilityMeasure ℝ := empProbMeasureFin hn4 (fun k : Fin (4 * n) ↦ 2 * (k : ℝ))
  have hK : IsCompact (Set.Icc (0 : ℝ) (8 * (n : ℝ))) := isCompact_Icc
  have hμ_supp : (μ : Measure ℝ) (Set.Icc (0 : ℝ) (8 * (n : ℝ)))ᶜ = 0 := by
    rw [empProbMeasureFin_apply hn4 _ hK.isClosed.measurableSet.compl]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
    have hk_mem : 2 * (k : ℝ) ∈ Set.Icc (0 : ℝ) (8 * (n : ℝ)) := by
      have hkn : (k : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast k.isLt.le
      exact ⟨by positivity, by linarith⟩
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hk_mem)]
  have hμ_compact : μ ∈ MeasureTheory.compactSupportProbSet ℝ :=
    MeasureTheory.mem_compactSupportProbSet_iff.mpr ⟨_, hK, hμ_supp⟩
  have h_all : ∀ x : ℕ → ℝ, (1 / 2 : ℝ) ≤ prohorovDist (empProbMeasure n x) μ := by
    intro x
    let S : Fin n → Finset (Fin (4 * n)) :=
      fun i ↦ Finset.univ.filter fun k : Fin (4 * n) ↦ |x i - 2 * (k : ℝ)| < 1
    have hS_le : ∀ i : Fin n, (S i).card ≤ 1 := fun i ↦
      Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        have hdist : |2 * (k₁ : ℝ) - 2 * (k₂ : ℝ)| < 2 := by
          have htri := abs_add_le (2 * (k₁ : ℝ) - x i) (x i - 2 * (k₂ : ℝ))
          rw [show (2 * (k₁ : ℝ) - x i) + (x i - 2 * (k₂ : ℝ)) =
            2 * (k₁ : ℝ) - 2 * (k₂ : ℝ) by ring] at htri
          rw [abs_sub_comm (x i) (2 * (k₁ : ℝ))] at h1
          linarith
        have hk_lt : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 := by
          rw [show 2 * (k₁ : ℝ) - 2 * (k₂ : ℝ) = 2 * ((k₁ : ℝ) - (k₂ : ℝ)) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdist
          linarith
        have hnat : (k₁ : ℕ) = (k₂ : ℕ) := by
          rcases lt_trichotomy (k₁ : ℕ) (k₂ : ℕ) with hlt | heq | hgt
          · have hcast : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
            linarith [(abs_lt.mp hk_lt).1]
          · exact heq
          · have hcast : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
            linarith [(abs_lt.mp hk_lt).2]
        exact Fin.ext hnat
    let bad : Finset (Fin (4 * n)) := Finset.univ.biUnion S
    have hbad_le : bad.card ≤ n := by
      calc bad.card ≤ ∑ i : Fin n, (S i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ hS_le i
        _ = n := by simp
    let good : Finset (Fin (4 * n)) := Finset.univ \ bad
    have hgood_ge : 3 * n ≤ good.card := by
      have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (4 * n))) bad
      have hinter : Finset.univ ∩ bad = bad := Finset.univ_inter bad
      rw [hinter, Finset.card_univ, Fintype.card_fin] at hsub
      dsimp only [good]
      omega
    let A : Set ℝ := (fun k : Fin (4 * n) ↦ 2 * (k : ℝ)) '' (good : Set (Fin (4 * n)))
    have hA_meas : MeasurableSet A :=
      (good.finite_toSet.image (fun k : Fin (4 * n) ↦ 2 * (k : ℝ))).measurableSet
    have hA_far : ∀ y ∈ A, ∀ i : Fin n, 1 ≤ |x i - y| := by
      rintro y ⟨k, hk, rfl⟩ i
      have hk_nbad : k ∉ bad := (Finset.mem_sdiff.mp hk).2
      have hk_nS : k ∉ S i := fun h ↦ hk_nbad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
      exact not_lt.mp (by simpa [S] using hk_nS)
    have hμA_ge : ENNReal.ofReal (3 / 4 : ℝ) ≤ (μ : Measure ℝ) A := by
      have hsum_le : ∑ k ∈ good, ((4 * n : ℕ) : ℝ≥0∞)⁻¹ ≤ (μ : Measure ℝ) A := by
        rw [empProbMeasureFin_apply hn4 _ hA_meas, Finset.mul_sum]
        calc ∑ k ∈ good, ((4 * n : ℕ) : ℝ≥0∞)⁻¹
            = ∑ k ∈ good, ((4 * n : ℕ) : ℝ≥0∞)⁻¹ *
                A.indicator (1 : ℝ → ℝ≥0∞) (2 * (k : ℝ)) :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [Set.indicator_of_mem (⟨k, hk, rfl⟩ : 2 * (k : ℝ) ∈ A), Pi.one_apply, mul_one]
          _ ≤ ∑ k : Fin (4 * n), ((4 * n : ℕ) : ℝ≥0∞)⁻¹ *
                A.indicator (1 : ℝ → ℝ≥0∞) (2 * (k : ℝ)) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hcard_eq : (∑ _k ∈ good, ((4 * n : ℕ) : ℝ≥0∞)⁻¹) =
          ENNReal.ofReal ((good.card : ℝ) / ((4 * n : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hn4),
          ENNReal.ofReal_natCast]
      have hreal_ge : (3 / 4 : ℝ) ≤ (good.card : ℝ) / ((4 * n : ℕ) : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hgc : (3 : ℝ) * (n : ℝ) ≤ (good.card : ℝ) := by exact_mod_cast hgood_ge
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((4 * n : ℕ) : ℝ))]
        push_cast; linarith
      exact (ENNReal.ofReal_le_ofReal hreal_ge).trans (hcard_eq ▸ hsum_le)
    by_contra! hlt
    let r : ℝ := prohorovDist (empProbMeasure n x) μ
    have hr0 : 0 ≤ r := by
      dsimp only [r]; rw [prohorovDist_apply, levyProkhorovDist]
      exact ENNReal.toReal_nonneg
    have hproh : prohorovDist μ (empProbMeasure n x) ≤ r := by
      dsimp only [r]
      rw [prohorovDist_apply, levyProkhorovDist_comm, ← prohorovDist_apply]
    have hstr := (prohorovDist_le_iff_forall_cthickening μ (empProbMeasure n x) hr0).mp hproh A
      hA_meas
    have hemp_zero : (empProbMeasure n x : Measure ℝ) (Metric.cthickening r A) = 0 := by
      rw [empProbMeasure_of_one_le hn,
        empProbMeasureFin_apply hn _ Metric.isClosed_cthickening.measurableSet]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      have hnot : x i ∉ Metric.cthickening r A := fun hx_mem ↦ by
        have hlt1 : r < 1 := hlt.trans (by norm_num)
        have hinf : Metric.infEDist (x i) A < ENNReal.ofReal 1 :=
          (Metric.mem_cthickening_iff.mp hx_mem).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hlt1)
        obtain ⟨y, hyA, hy_ed⟩ := Metric.infEDist_lt_iff.mp hinf
        have hy_dist : dist (x i) y < 1 := by
          rw [edist_dist] at hy_ed
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mp hy_ed
        rw [Real.dist_eq] at hy_dist
        linarith [hA_far y hyA i]
      simp [prefixProj_apply, Set.indicator_of_notMem hnot]
    rw [hemp_zero, zero_add] at hstr
    have hlt' : (μ : Measure ℝ) A < ENNReal.ofReal (1 / 2 : ℝ) :=
      hstr.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt)
    have h34 : ENNReal.ofReal (1 / 2 : ℝ) ≤ ENNReal.ofReal (3 / 4 : ℝ) :=
      ENNReal.ofReal_le_ofReal (by norm_num)
    exact (h34.trans hμA_ge).not_gt hlt'
  refine ⟨μ, hμ_compact, ?_⟩
  have huniv : {x : ℕ → ℝ | (1 / 2 : ℝ) ≤ prohorovDist (empProbMeasure n x) μ} = Set.univ :=
    Set.eq_univ_iff_forall.mpr h_all
  rw [huniv, measure_univ]

/-- Global supremum over `μ : ProbabilityMeasure ℝ` fails to converge to `0` as `n → ∞`. -/
theorem not_tendsto_iSup_prohorov_empProbMeasure :
    ¬ Tendsto (fun n : ℕ ↦ ⨆ μ : ProbabilityMeasure ℝ,
        (infinitePiProba μ : Measure (ℕ → ℝ))
          {x | (1 / 2 : ℝ) ≤ prohorovDist (empProbMeasure n x) μ})
      atTop (𝓝 0) := by
  intro htend
  have h1 : ∀ n : ℕ, 1 ≤ n →
      ⨆ μ : ProbabilityMeasure ℝ, (infinitePiProba μ : Measure (ℕ → ℝ))
        {x | (1 / 2 : ℝ) ≤ prohorovDist (empProbMeasure n x) μ} = 1 := fun n hn ↦ by
    obtain ⟨μ, _, hμ⟩ := mizera_global_sup_prohorov_fails hn
    exact le_antisymm (iSup_le fun ν ↦ prob_le_one) (hμ ▸ le_iSup (fun ν : ProbabilityMeasure ℝ ↦
      (infinitePiProba ν : Measure (ℕ → ℝ))
        {x | (1 / 2 : ℝ) ≤ prohorovDist (empProbMeasure n x) ν}) μ)
  have htend1 : Tendsto (fun n : ℕ ↦ ⨆ μ : ProbabilityMeasure ℝ,
      (infinitePiProba μ : Measure (ℕ → ℝ))
        {x | (1 / 2 : ℝ) ≤ prohorovDist (empProbMeasure n x) μ}) atTop (𝓝 (1 : ℝ≥0∞)) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) h1
  exact zero_ne_one (tendsto_nhds_unique htend htend1)

end MizeraFailure

/-! ### 2. Literal Theorem 3.6(i) `Θ₀` Quantifier Shadowing Counterexample -/

section StrongMixingShadowing

/-- Counterexample refuting the literal quantifier-shadowed reading of the strong-mixing plug-in
asymptotic robustness claim, where mixing is assumed on a subset `Θ_mix ⊆ Θ` while robustness is
claimed on an arbitrary locally uniformly `ψ`-integrating subset `Θ₀ ⊆ Θ`. -/
theorem literal_strongMixing_shadowing_counterexample :
    ∃ (P : ProbabilityMeasure ℝ → ProbabilityMeasure (ℕ → ℝ)) (T : ProbabilityMeasure ℝ → ℝ),
      HasIdenticalCoordMarginals P Set.univ ∧
      (∃ Θ_mix ⊆ Set.univ, IsLocallyUniformlyCoordMixing prohorovDist P Θ_mix) ∧
      (∀ n, 1 ≤ n → Measurable (plugInEst (fun _ ↦ T) n)) ∧
      @Topology.MetrizesTopology (Set.univ : Set (ProbabilityMeasure ℝ))
        (MeasureTheory.psiWeakOnSetTopology (fun _ : ℝ ↦ (1 : ℝ)) Set.univ)
        (fun μ ν ↦
          MeasureTheory.psiWeakDist prohorovDist (fun _ : ℝ ↦ (1 : ℝ)) μ.1 ν.1) ∧
      ProbabilityTheory.IsAsymptoticallyContinuous
        (fun μ ν : (Set.univ : Set (ProbabilityMeasure ℝ)) ↦
          MeasureTheory.psiWeakDist prohorovDist (fun _ : ℝ ↦ (1 : ℝ)) μ.1 ν.1)
        dist (fun _ (μ : (Set.univ : Set (ProbabilityMeasure ℝ))) ↦ T μ.1) ∧
      MeasureTheory.IsLocallyUniformlyPsiIntegrating (fun _ : ℝ ↦ (1 : ℝ)) Set.univ ∧
      ¬ ProbabilityTheory.IsAsymptoticallyRobust prohorovDist prohorovDist P
        (plugInEst (fun _ ↦ T)) Set.univ := by
  classical
  let φ : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hφ_bdd : ∀ y : ℝ, |φ y| ≤ 1 := fun y ↦ by
    rw [abs_le]
    exact ⟨by linarith [le_max_left 0 (min y 1)], max_le (by norm_num) (min_le_right y 1)⟩
  let φ_bcf : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨φ, hφ_cont⟩ 2 fun x y ↦ by
      rw [Real.dist_eq]
      exact (abs_sub (φ x) (φ y)).trans (by linarith [hφ_bdd x, hφ_bdd y])
  let T : ProbabilityMeasure ℝ → ℝ := fun μ ↦ ∫ x, φ x ∂(μ : Measure ℝ)
  let μ₀ : ProbabilityMeasure ℝ := diracProba (0 : ℝ)
  let μ₁ : ProbabilityMeasure ℝ :=
    MeasureTheory.twoDiracProba (0 : ℝ) 1 (p := 1 / 2) (by norm_num) (by norm_num)
  have hconst_meas : Measurable (fun (r : ℝ) (_ : ℕ) ↦ r) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  let constProba : ProbabilityMeasure ℝ → ProbabilityMeasure (ℕ → ℝ) := fun μ ↦
    ⟨(μ : Measure ℝ).map (fun r _ ↦ r),
      (Measure.isProbabilityMeasure_map_iff hconst_meas.aemeasurable).mpr inferInstance⟩
  let P : ProbabilityMeasure ℝ → ProbabilityMeasure (ℕ → ℝ) := fun μ ↦
    if μ = μ₀ ∨ μ = μ₁ then infinitePiProba μ else constProba μ
  have hmarg : HasIdenticalCoordMarginals P Set.univ := by
    rw [hasIdenticalCoordMarginals_iff]
    intro μ _ i
    dsimp only [P]
    split_ifs
    · exact infinitePiProba_map_eval μ i
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change ((μ : Measure ℝ).map (fun r _ ↦ r)).map (fun x : ℕ → ℝ ↦ x i) = (μ : Measure ℝ)
      rw [Measure.map_map (measurable_pi_apply i) hconst_meas]
      exact Measure.map_id
  have hmix : ∃ Θ_mix ⊆ (Set.univ : Set (ProbabilityMeasure ℝ)),
      IsLocallyUniformlyCoordMixing prohorovDist P Θ_mix := by
    refine ⟨{μ₀}, Set.subset_univ _, isLocallyUniformlyCoordMixing_iff.mpr fun ν₁ hν₁ ε hε ↦
      ⟨1, one_pos, 1, le_rfl, fun ν₂ hν₂ _ n hn ↦ ?_⟩⟩
    rw [mem_singleton_iff.mp hν₂]
    have hP0 : P μ₀ = infinitePiProba μ₀ := by simp [P]
    rw [hP0, coordAlphaMixingCoeff_infinitePiProba_eq_zero μ₀ hn]
    exact hε.le
  have hT_meas : ∀ n, 1 ≤ n → Measurable (plugInEst (fun _ ↦ T) n) := fun n hn ↦ by
    have heq : plugInEst (fun _ ↦ T) n =
        fun x : ℕ → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ (x i) := funext fun x ↦ by
      rw [plugInEst_apply]
      exact integral_empProbMeasure hn x hφ_cont.stronglyMeasurable
    rw [heq]
    exact (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
      hφ_meas.comp (measurable_pi_apply (i : ℕ))).const_mul _
  have hΘ_psi : (Set.univ : Set (ProbabilityMeasure ℝ)) ⊆
      MeasureTheory.psiProbSet (fun _ ↦ (1 : ℝ)) := fun μ _ ↦
    MeasureTheory.mem_psiProbSet_iff.mpr (integrable_const (1 : ℝ))
  have hdψ : @Topology.MetrizesTopology (Set.univ : Set (ProbabilityMeasure ℝ))
      (MeasureTheory.psiWeakOnSetTopology (fun _ ↦ 1) Set.univ)
      (fun μ ν ↦ MeasureTheory.psiWeakDist prohorovDist (fun _ ↦ 1) μ.1 ν.1) :=
    metrizes_psiWeakOnSetTopology_psiWeakDist metrizesTopology_prohorovDist continuous_const
      (fun _ ↦ le_rfl) hΘ_psi
  have hT_acont : ProbabilityTheory.IsAsymptoticallyContinuous
      (fun μ ν : (Set.univ : Set (ProbabilityMeasure ℝ)) ↦
        MeasureTheory.psiWeakDist prohorovDist (fun _ ↦ 1) μ.1 ν.1)
      dist (fun _ (μ : (Set.univ : Set (ProbabilityMeasure ℝ))) ↦ T μ.1) := by
    have hT_cont : Continuous (fun μ : (Set.univ : Set (ProbabilityMeasure ℝ)) ↦ T μ.1) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ_bcf).comp
        continuous_subtype_val
    have hd_met : Topology.MetrizesTopology
        (fun μ ν : (Set.univ : Set (ProbabilityMeasure ℝ)) ↦
          MeasureTheory.psiWeakDist prohorovDist (fun _ ↦ 1) μ.1 ν.1) := by
      have heq_fn : (fun μ ν : (Set.univ : Set (ProbabilityMeasure ℝ)) ↦
          MeasureTheory.psiWeakDist prohorovDist (fun _ ↦ 1) μ.1 ν.1) =
          fun μ ν : (Set.univ : Set (ProbabilityMeasure ℝ)) ↦ prohorovDist μ.1 ν.1 := by
        ext μ ν
        simp [MeasureTheory.psiWeakDist_apply]
      rw [heq_fn]
      exact metrizesTopology_prohorovDist.restrict Set.univ
    rw [ProbabilityTheory.isAsymptoticallyContinuous_iff]
    intro ν₁
    rw [ProbabilityTheory.isAsymptoticallyContinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hd_met.mem_nhds_iff.mp
      ((hT_cont.continuousAt (x := ν₁)).tendsto (Metric.ball_mem_nhds (T ν₁.1) hε))
    exact ⟨δ / 2, half_pos hδ, 1, le_rfl, fun ν₂ hle _ _ ↦
      (dist_comm (T ν₁.1) (T ν₂.1) ▸
        (hball ν₂ (hle.trans_lt (half_lt_self hδ))).le)⟩
  have hloc : MeasureTheory.IsLocallyUniformlyPsiIntegrating (fun _ : ℝ ↦ (1 : ℝ)) Set.univ := by
    have hunif : MeasureTheory.IsUniformlyPsiIntegrating (fun _ : ℝ ↦ (1 : ℝ)) Set.univ :=
      MeasureTheory.isUniformlyPsiIntegrating_iff.mpr fun ε hε ↦ ⟨2, by norm_num, fun μ _ ↦ by
        simp [hε.le]⟩
    exact hunif.isLocallyUniformlyPsiIntegrating
  have hnot_rob : ¬ ProbabilityTheory.IsAsymptoticallyRobust prohorovDist prohorovDist P
      (plugInEst (fun _ ↦ T)) Set.univ := by
    intro hrob
    obtain ⟨δ, hδ, n₀, hn₀, hbound⟩ :=
      (ProbabilityTheory.isAsymptoticallyRobust_iff.mp hrob) μ₁ (mem_univ _) (1 / 8) (by norm_num)
    let δ' : ℝ := min δ (1 / 4)
    have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
    let μ₂ : ProbabilityMeasure ℝ :=
      MeasureTheory.twoDiracProba (0 : ℝ) 1 (p := 1 / 2 - δ') (by linarith [min_le_right δ (1 / 4)])
        (by linarith [min_le_right δ (1 / 4)])
    have hδ'_le : δ' ≤ 1 / 4 := min_le_right _ _
    have hμ₂_ne₀ : μ₂ ≠ μ₀ := fun h ↦ by
      have h1 : (μ₂ : Measure ℝ) {1} = (μ₀ : Measure ℝ) {1} := by rw [h]
      have hL : (μ₂ : Measure ℝ) {1} = ENNReal.ofReal (1 / 2 - δ') := by
        simp [μ₂, MeasureTheory.twoDiracProba_toMeasure]
      have hR : (μ₀ : Measure ℝ) {1} = 0 := by
        change Measure.dirac (0 : ℝ) {1} = 0
        simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
      rw [hL, hR] at h1
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' h1
    have hμ₂_ne₁ : μ₂ ≠ μ₁ := fun h ↦ by
      have h1 : (μ₂ : Measure ℝ) {1} = (μ₁ : Measure ℝ) {1} := by rw [h]
      have hL : (μ₂ : Measure ℝ) {1} = ENNReal.ofReal (1 / 2 - δ') := by
        simp [μ₂, MeasureTheory.twoDiracProba_toMeasure]
      have hR : (μ₁ : Measure ℝ) {1} = ENNReal.ofReal (1 / 2) := by
        simp [μ₁, MeasureTheory.twoDiracProba_toMeasure]
      rw [hL, hR, ENNReal.ofReal_eq_ofReal_iff (by linarith) (by norm_num)] at h1
      linarith
    have hproh_le : prohorovDist μ₁ μ₂ ≤ δ := by
      refine ((prohorovDist_le_iff_forall_cthickening μ₁ μ₂ hδ'_pos.le).mpr fun A _ ↦ ?_).trans
        (min_le_left _ _)
      have h0 : ENNReal.ofReal (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 - (1 / 2 - δ')) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      have h1 : ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 - δ') + ENNReal.ofReal δ' := by
        rw [← ENNReal.ofReal_add (by linarith) hδ'_pos.le]; ring_nf
      have hμ₁_eval : (μ₁ : Measure ℝ) A =
          ENNReal.ofReal (1 / 2 : ℝ) * Measure.dirac (0 : ℝ) A +
            ENNReal.ofReal (1 / 2 : ℝ) * Measure.dirac (1 : ℝ) A := by
        dsimp only [μ₁]
        rw [MeasureTheory.twoDiracProba_toMeasure, add_apply, smul_apply,
          smul_apply, smul_eq_mul, smul_eq_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      have hμ₂_eval : (μ₂ : Measure ℝ) A =
          ENNReal.ofReal (1 - (1 / 2 - δ')) * Measure.dirac (0 : ℝ) A +
            ENNReal.ofReal (1 / 2 - δ') * Measure.dirac (1 : ℝ) A := by
        dsimp only [μ₂]
        rw [MeasureTheory.twoDiracProba_toMeasure, add_apply, smul_apply,
          smul_apply, smul_eq_mul, smul_eq_mul]
      calc (μ₁ : Measure ℝ) A
          = ENNReal.ofReal (1 / 2 : ℝ) * Measure.dirac (0 : ℝ) A +
              ENNReal.ofReal (1 / 2 : ℝ) * Measure.dirac (1 : ℝ) A := hμ₁_eval
        _ ≤ ENNReal.ofReal (1 - (1 / 2 - δ')) * Measure.dirac (0 : ℝ) A +
              (ENNReal.ofReal (1 / 2 - δ') * Measure.dirac (1 : ℝ) A + ENNReal.ofReal δ') := by
            refine add_le_add (mul_le_mul_of_nonneg_right h0 bot_le) ?_
            rw [h1, add_mul]
            refine add_le_add le_rfl (mul_le_of_le_one_right bot_le ?_)
            exact prob_le_one
        _ = (μ₂ : Measure ℝ) A + ENNReal.ofReal δ' := by rw [hμ₂_eval, add_assoc]
        _ ≤ (μ₂ : Measure ℝ) (Metric.cthickening δ' A) + ENNReal.ofReal δ' :=
            add_le_add (measure_mono (Metric.self_subset_cthickening A)) le_rfl
    let n : ℕ := max n₀ 2000
    have hn_ge : n₀ ≤ n := le_max_left _ _
    have hn1 : 1 ≤ n := hn₀.trans hn_ge
    have hn2000 : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₀ 2000
    have hP_proh : prohorovDist ((P μ₁).map (plugInEst (fun _ ↦ T) n))
        ((P μ₂).map (plugInEst (fun _ ↦ T) n)) ≤ 1 / 8 :=
      hbound μ₂ (mem_univ _) hproh_le n hn_ge
    have hP1 : P μ₁ = infinitePiProba μ₁ := by simp [P]
    have hP2 : P μ₂ = constProba μ₂ := by simp [P, hμ₂_ne₀, hμ₂_ne₁]
    let A : Set ℝ := Set.Icc (3 / 8 : ℝ) (5 / 8)
    have hA_meas : MeasurableSet A := isClosed_Icc.measurableSet
    have hT_eq : ∀ x : ℕ → ℝ, plugInEst (fun _ ↦ T) n x =
        ∫ y, φ y ∂(empProbMeasure n x : Measure ℝ) := fun x ↦ by
      rw [plugInEst_apply]
    have hT_μ₁ : ∫ y, φ y ∂(μ₁ : Measure ℝ) = 1 / 2 := by
      rw [MeasureTheory.integral_twoDiracProba 0 1 _ _ hφ_cont.stronglyMeasurable]
      simp [φ]
    have hcheb := strongMixing_sample_mean_meas_ge_le (infinitePiProba μ₁) μ₁
      (infinitePiProba_map_eval μ₁) hφ_meas hφ_bdd hn1 (by norm_num : (0 : ℝ) < 1 / 8)
    have hmix_sum :
        ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (infinitePiProba μ₁) (r - 1) ≤ 1 := by
      have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hrest : ∑ r ∈ Finset.Icc 2 n, coordAlphaMixingCoeff (infinitePiProba μ₁) (r - 1) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
          exact coordAlphaMixingCoeff_infinitePiProba_eq_zero μ₁ (by omega)
      rw [hrest, add_zero]
      exact (coordAlphaMixingCoeff_le_quarter _ 0).trans (by norm_num)
    have htail_le : (P μ₁ : Measure (ℕ → ℝ))
        {x | 1 / 8 ≤ |plugInEst (fun _ ↦ T) n x - 1 / 2|} ≤ ENNReal.ofReal (512 / (n : ℝ)) := by
      rw [hP1]
      simp_rw [hT_eq, ← hT_μ₁]
      refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (8 * (1 : ℝ) ^ 2 / (1 / 8 : ℝ) ^ 2) *
          ((n : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 n, coordAlphaMixingCoeff (infinitePiProba μ₁) (r - 1)) ≤
          (8 * (1 : ℝ) ^ 2 / (1 / 8 : ℝ) ^ 2) * ((n : ℝ)⁻¹ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmix_sum (by positivity)) (by positivity)
      refine h1.trans_eq ?_
      ring
    have hμ₁_A : ENNReal.ofReal (1 / 2 : ℝ) <
        ((P μ₁).map (plugInEst (fun _ ↦ T) n) : Measure ℝ) A := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hT_meas n hn1) hA_meas]
      have hcompl_sub : (plugInEst (fun _ ↦ T) n ⁻¹' A)ᶜ ⊆
          {x | 1 / 8 ≤ |plugInEst (fun _ ↦ T) n x - 1 / 2|} := fun x hx ↦ by
        by_contra hlt
        simp only [mem_ofPred_eq, not_le] at hlt
        have h := abs_lt.mp hlt
        exact hx ⟨by linarith, by linarith⟩
      have hcompl_le : (P μ₁ : Measure (ℕ → ℝ)) (plugInEst (fun _ ↦ T) n ⁻¹' A)ᶜ ≤
          ENNReal.ofReal (512 / 2000 : ℝ) :=
        (measure_mono hcompl_sub).trans (htail_le.trans (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hn2000)))
      have hadd := measure_add_measure_compl (μ := (P μ₁ : Measure (ℕ → ℝ)))
        ((hT_meas n hn1) hA_meas)
      rw [measure_univ] at hadd
      have hlt_one : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (512 / 2000 : ℝ) < 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff one_pos]
        norm_num
      by_contra! hle
      have hsum_le : (P μ₁ : Measure (ℕ → ℝ)) (plugInEst (fun _ ↦ T) n ⁻¹' A) +
          (P μ₁ : Measure (ℕ → ℝ)) (plugInEst (fun _ ↦ T) n ⁻¹' A)ᶜ ≤
          ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (512 / 2000 : ℝ) :=
        add_le_add hle hcompl_le
      rw [hadd] at hsum_le
      exact hlt_one.not_ge hsum_le
    have hμ₂_cthick : ((P μ₂).map (plugInEst (fun _ ↦ T) n) : Measure ℝ)
        (Metric.cthickening (1 / 8) A) = 0 := by
      rw [ProbabilityMeasure.toMeasure_map, hP2]
      change (((μ₂ : Measure ℝ).map (fun r _ ↦ r)).map (plugInEst (fun _ ↦ T) n))
        (Metric.cthickening (1 / 8) A) = 0
      rw [Measure.map_map (hT_meas n hn1) hconst_meas]
      have hcomp_eq : ∀ r : ℝ, plugInEst (fun _ ↦ T) n (fun _ ↦ r) = φ r := fun r ↦ by
        rw [hT_eq, integral_empProbMeasure hn1 _ hφ_cont.stronglyMeasurable]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega)) _
      have hm_comp : Measurable (fun r : ℝ ↦ plugInEst (fun _ ↦ T) n (fun _ ↦ r)) := by
        simp_rw [hcomp_eq]; exact hφ_meas
      change ((μ₂ : Measure ℝ).map (fun r : ℝ ↦ plugInEst (fun _ ↦ T) n (fun _ ↦ r)))
        (Metric.cthickening (1 / 8) A) = 0
      rw [Measure.map_apply hm_comp Metric.isClosed_cthickening.measurableSet]
      have h0_not : (0 : ℝ) ∉ Metric.cthickening (1 / 8) A := fun h0 ↦ by
        have hinf : Metric.infEDist (0 : ℝ) A < ENNReal.ofReal (1 / 4) :=
          (Metric.mem_cthickening_iff.mp h0).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
        obtain ⟨a, haA, ha_ed⟩ := Metric.infEDist_lt_iff.mp hinf
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num), Real.dist_eq] at ha_ed
        linarith [haA.1, (abs_lt.mp ha_ed).1]
      have h1_not : (1 : ℝ) ∉ Metric.cthickening (1 / 8) A := fun h1 ↦ by
        have hinf : Metric.infEDist (1 : ℝ) A < ENNReal.ofReal (1 / 4) :=
          (Metric.mem_cthickening_iff.mp h1).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
        obtain ⟨a, haA, ha_ed⟩ := Metric.infEDist_lt_iff.mp hinf
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num), Real.dist_eq] at ha_ed
        linarith [haA.2, (abs_lt.mp ha_ed).2]
      have hpre_eq : (fun r : ℝ ↦ plugInEst (fun _ ↦ T) n (fun _ ↦ r)) ⁻¹'
          Metric.cthickening (1 / 8) A ⊆ ({0, 1} : Set ℝ)ᶜ := fun r hr ↦ by
        simp only [mem_preimage, hcomp_eq] at hr
        rintro (rfl | rfl)
        · exact h0_not (by simpa [φ] using hr)
        · exact h1_not (by simpa [φ] using hr)
      have hμ₂_null : (μ₂ : Measure ℝ) ({0, 1} : Set ℝ)ᶜ = 0 := by
        have hcomp_m : MeasurableSet ({0, 1} : Set ℝ)ᶜ :=
          ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl
        simp [μ₂, MeasureTheory.twoDiracProba_toMeasure, Measure.dirac_apply' _ hcomp_m]
      exact measure_mono_null hpre_eq hμ₂_null
    have hstr := (prohorovDist_le_iff_forall_cthickening _ _ (by norm_num : (0 : ℝ) ≤ 1 / 8)).mp
      hP_proh A hA_meas
    rw [hμ₂_cthick, zero_add] at hstr
    have hlt18 : ENNReal.ofReal (1 / 8 : ℝ) < ENNReal.ofReal (1 / 2 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact (hlt18.trans hμ₁_A).not_ge hstr
  exact ⟨P, T, hmarg, hmix, hT_meas, hdψ, hT_acont, hloc, hnot_rob⟩

end StrongMixingShadowing

/-! ### 3. Yule–Walker Estimator Codomain Exceeding `(-1, 1)` -/

section YuleWalkerCodomain

/-- Explicit sample realization of size `3` whose sample Yule–Walker estimator evaluates to
`18 / 17 > 1`, refuting a `(-1, 1)` codomain for the finite-sample estimator. -/
theorem yuleWalkerEstFin_sample_gt_one :
    yuleWalkerEstFin 3 ![1, 3 / 2, 1] = 18 / 17 ∧ 1 < yuleWalkerEstFin 3 ![1, 3 / 2, 1] := by
  have hsq : ∑ i : Fin 3, (![1, 3 / 2, 1] i : ℝ) ^ 2 = 17 / 4 := by
    rw [Fin.sum_univ_three]
    norm_num
  have hval : yuleWalkerEstFin 3 ![1, 3 / 2, 1] = 18 / 17 := by
    rw [yuleWalkerEstFin_of_pos (hsq ▸ by norm_num), Fin.sum_univ_two, hsq]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- For the valid parameter `(0, N(0, 1)) ∈ yuleWalkerParamSet`, the sample Yule–Walker estimator
at `n = 3` exits `(-1, 1)` with strictly positive probability. -/
theorem linearProcessLaw_yuleWalkerEst_notMem_Ioo_pos :
    (0, gaussianNoiseProba) ∈ yuleWalkerParamSet ∧
      0 < (linearProcessLaw 0 gaussianNoiseProba : Measure (ℕ → ℝ))
        {x | yuleWalkerEst 3 x ∉ Set.Ioo (-1 : ℝ) 1} := by
  have hmem : (0, gaussianNoiseProba) ∈ yuleWalkerParamSet := by
    refine mem_yuleWalkerParamSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rw [mem_meanZeroSecondMomentProbSet_iff, gaussianNoiseProba_toMeasure]
    have hmean : ∫ x, x ∂ProbabilityTheory.gaussianReal 0 1 = 0 :=
      ProbabilityTheory.integral_id_gaussianReal
    have hv := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hv
    exact ⟨(ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq, hmean,
      (by simpa [hmean] using hv : ∫ x, x ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 = 1) ▸
        zero_lt_one⟩
  refine ⟨hmem, ?_⟩
  have hmap_eq : (linearProcessLaw 0 gaussianNoiseProba : Measure (ℕ → ℝ)).map (prefixProj 3) =
      Measure.pi (fun _ : Fin 3 ↦ ProbabilityTheory.gaussianReal 0 1) := by
    rw [linearProcessLaw_toMeasure, Measure.map_map (measurable_prefixProj 3)
      (measurable_linearProcessPath 0), noiseMeasure_toMeasure]
    have hcomp : (prefixProj 3 ∘ linearProcessPath 0) =
        fun (z : ℤ → ℝ) (i : Fin 3) ↦ id (z (i : ℤ)) := by
      ext z i
      simp only [Function.comp_apply, prefixProj_apply, linearProcessPath_apply,
        linearProcessCoord_apply, id_eq]
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        simp [zero_pow hk]
    rw [hcomp]
    have hinj : Function.Injective (fun i : Fin 3 ↦ (i : ℤ)) := fun i j h ↦ by
      ext; exact Int.ofNat.inj h
    have hinj_eq := TauCeti.MeasureTheory.map_infinitePi_comp_injective gaussianNoiseProba hinj
      measurable_id
    have hmap_id : gaussianNoiseProba.map id = gaussianNoiseProba :=
      ProbabilityMeasure.toMeasure_injective (by simp [ProbabilityMeasure.toMeasure_map])
    rw [hmap_id,
      Measure.infinitePi_eq_pi (fun _ : Fin 3 ↦ (gaussianNoiseProba : Measure ℝ))] at hinj_eq
    simpa only [gaussianNoiseProba_toMeasure] using hinj_eq
  let v₀ : Fin 3 → ℝ := ![1, 3 / 2, 1]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have : v₀ 0 = 0 := by rw [h]; rfl
    norm_num [v₀] at this
  have hv₀_cont : ContinuousAt (yuleWalkerEstFin 3) v₀ :=
    (continuousOn_yuleWalkerEstFin_ne_zero 3).continuousAt (isOpen_ne.mem_nhds hv₀_ne)
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp <|
    hv₀_cont.tendsto (Ioi_mem_nhds yuleWalkerEstFin_sample_gt_one.2)
  let B : Set (Fin 3 → ℝ) := Set.univ.pi fun i : Fin 3 ↦ Metric.ball (v₀ i) r
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  have hB_sub : B ⊆ {v : Fin 3 → ℝ | yuleWalkerEstFin 3 v ∉ Set.Ioo (-1 : ℝ) 1} := fun v hv ↦ by
    have hdist : dist v v₀ < r := (dist_pi_lt_iff hr).mpr fun i ↦ hv i (mem_univ i)
    have hgt : 1 < yuleWalkerEstFin 3 v := hr_ball hdist
    exact fun hmem_Ioo ↦ hgt.not_ge hmem_Ioo.2.le
  have hB_pos : 0 < (Measure.pi fun _ : Fin 3 ↦ ProbabilityTheory.gaussianReal 0 1) B := by
    rw [Measure.pi_pi, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
    have hvol_pos : 0 < volume (Metric.ball (v₀ i) r) := Metric.measure_ball_pos volume (v₀ i) hr
    exact hvol_pos.ne'
      (ProbabilityTheory.gaussianReal_absolutelyContinuous' (0 : ℝ) one_ne_zero h0)
  have hpre_sub : prefixProj 3 ⁻¹' B ⊆ {x | yuleWalkerEst 3 x ∉ Set.Ioo (-1 : ℝ) 1} :=
    fun x hx ↦ show yuleWalkerEst 3 x ∉ Set.Ioo (-1 : ℝ) 1 by
      rw [yuleWalkerEst_apply]; exact hB_sub hx
  have hmap_pos :
      0 < (linearProcessLaw 0 gaussianNoiseProba : Measure (ℕ → ℝ)) (prefixProj 3 ⁻¹' B) := by
    rw [← Measure.map_apply (measurable_prefixProj 3) hB_meas, hmap_eq]
    exact hB_pos
  exact hmap_pos.trans_le (measure_mono hpre_sub)

end YuleWalkerCodomain

/-! ### 4. Theorem 3.15 Unstated `I_n = n I_1` Scaling Step -/

section NonIidFisherScaling

/-- Concrete non-i.i.d. regular dominated model (`X_0 ~ N(θ, 1)`, `X_k ~ N(0, 1)` independently
for `k ≥ 1`, `T̂_n = X_0`, `T = id`) satisfying all parametric regularity and Cramér–Rao
efficiency hypotheses on `Θ = Θ₀ = ℝ`, while `I_n(θ) = 1` for all `n ≥ 1` (`I_2 ≠ 2 * I_1`). -/
theorem nonIid_regular_model_fisherInfo_not_scaled :
    ∃ (P : ℝ → ProbabilityMeasure (ℕ → ℝ)) (μ_n : ∀ n, Measure (Fin n → ℝ))
      (L_n : ∀ n, (Fin n → ℝ) → ℝ → ℝ) (T_hat : ℕ → (ℕ → ℝ) → ℝ)
      (t_hat : ∀ n, (Fin n → ℝ) → ℝ),
      (∀ n, SigmaFinite (μ_n n)) ∧
      (∀ n, 1 ≤ n → ∀ θ : ℝ, Measurable (fun x ↦ L_n n x θ)) ∧
      (∀ n, 1 ≤ n → ∀ x, ∀ θ : ℝ, 0 < L_n n x θ) ∧
      (∀ n, 1 ≤ n → ∀ x, ContDiffOn ℝ 1 (L_n n x) Set.univ) ∧
      (∀ n, 1 ≤ n → ∀ θ : ℝ,
        (P θ : Measure (ℕ → ℝ)).map (fun x (i : Fin n) ↦ x i) =
          (μ_n n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x θ))) ∧
      (∀ n, 1 ≤ n → ∀ θ : ℝ,
        ∫ x, deriv (L_n n x) θ ∂(μ_n n) = deriv (fun t ↦ ∫ x, L_n n x t ∂(μ_n n)) θ) ∧
      (∀ n, 1 ≤ n → ∀ θ : ℝ,
        Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L_n n x t)) θ) ^ 2 * L_n n x θ)
          (μ_n n) ∧ 0 < fisherInfoParam (μ_n n) (L_n n) θ) ∧
      (ContDiffOn ℝ 1 (id : ℝ → ℝ) Set.univ ∧ ∀ θ : ℝ, deriv id θ ≠ 0) ∧
      (∀ n, 1 ≤ n → Measurable (T_hat n) ∧
        (∀ x, T_hat n x = t_hat n (fun i : Fin n ↦ x i)) ∧
        (∀ θ : ℝ, ∫ x, T_hat n x ∂(P θ : Measure (ℕ → ℝ)) = id θ)) ∧
      (∀ n, 1 ≤ n → ∀ θ : ℝ,
        ∫ x, t_hat n x * deriv (L_n n x) θ ∂(μ_n n) =
          deriv (fun t ↦ ∫ x, t_hat n x * L_n n x t ∂(μ_n n)) θ) ∧
      (∀ n, 1 ≤ n → ∀ θ : ℝ,
        IsCramerRaoEfficient (μ_n n) (L_n n)
          ((P θ : Measure (ℕ → ℝ)).map (fun x (i : Fin n) ↦ x i)) id (t_hat n) θ) ∧
      (∀ θ₁ : ℝ, ∃ δ > 0, ∃ M : ℝ, ∀ θ : ℝ, dist θ₁ θ ≤ δ →
        (deriv (id : ℝ → ℝ) θ) ^ 2 / fisherInfoParam (μ_n 1) (L_n 1) θ ≤ M) ∧
      (∀ θ : ℝ,
        fisherInfoParam (μ_n 2) (L_n 2) θ = 1 ∧
        2 * fisherInfoParam (μ_n 1) (L_n 1) θ = 2 ∧
        fisherInfoParam (μ_n 2) (L_n 2) θ ≠ 2 * fisherInfoParam (μ_n 1) (L_n 1) θ) := by
  let gProb : ℝ → ProbabilityMeasure ℝ := fun m ↦
    ⟨ProbabilityTheory.gaussianReal m 1, inferInstance⟩
  let P : ℝ → ProbabilityMeasure (ℕ → ℝ) := fun θ ↦
    ⟨Measure.infinitePi fun k : ℕ ↦ (gProb (if k = 0 then θ else 0) : Measure ℝ), inferInstance⟩
  let μ_n : ∀ n, Measure (Fin n → ℝ) := fun n ↦ (volume : Measure (Fin n → ℝ))
  let L_n : ∀ n, (Fin n → ℝ) → ℝ → ℝ := fun n x θ ↦
    ∏ i : Fin n, ProbabilityTheory.gaussianPDFReal (if i.1 = 0 then θ else 0) 1 (x i)
  let T_hat : ℕ → (ℕ → ℝ) → ℝ := fun _ x ↦ x 0
  let t_hat : ∀ n, (Fin n → ℝ) → ℝ := fun n x ↦ if hn : 1 ≤ n then x ⟨0, hn⟩ else 0
  have hgauss_withDensity : ∀ m : ℝ, ProbabilityTheory.gaussianReal m 1 =
      volume.withDensity (fun y ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal m 1 y)) :=
    fun m ↦ by rw [ProbabilityTheory.gaussianReal_of_var_ne_zero m one_ne_zero]; rfl
  have hgauss_int : ∀ m : ℝ, Integrable (fun y ↦ ProbabilityTheory.gaussianPDFReal m 1 y) volume :=
    fun m ↦ TauCeti.Probability.integrable_of_eq_withDensity (hgauss_withDensity m)
      (ProbabilityTheory.measurable_gaussianPDFReal m 1).aemeasurable
      (.of_forall fun y ↦ ProbabilityTheory.gaussianPDFReal_nonneg m 1 y)
  have hgauss_one : ∀ m : ℝ, ∫ y, ProbabilityTheory.gaussianPDFReal m 1 y ∂volume = 1 := fun m ↦
    integral_density_eq_one (P₁ := gProb m)
      (ProbabilityTheory.measurable_gaussianPDFReal m 1).aemeasurable
      (fun y ↦ ProbabilityTheory.gaussianPDFReal_nonneg m 1 y) (hgauss_withDensity m)
  have hgauss_shift : ∀ u y : ℝ, ProbabilityTheory.gaussianPDFReal u 1 y =
      ProbabilityTheory.gaussianPDFReal 0 1 (y - u) := fun u y ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one]
    simp
  have hgauss_deriv : ∀ y t : ℝ, HasDerivAt (fun u ↦ ProbabilityTheory.gaussianPDFReal u 1 y)
      ((y - t) * ProbabilityTheory.gaussianPDFReal t 1 y) t := fun y t ↦ by
    have heq : (fun u : ℝ ↦ ProbabilityTheory.gaussianPDFReal u 1 y) =
        fun u : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 (y - u) := funext fun u ↦ hgauss_shift u y
    rw [heq]
    have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (y - t)).comp t
      ((hasDerivAt_const t y).sub (hasDerivAt_id t))
    refine hd.congr_deriv ?_
    rw [hgauss_shift t y]
    norm_num [sub_zero]; ring
  have hgauss_log_deriv : ∀ y θ : ℝ,
      deriv (fun t ↦ Real.log (ProbabilityTheory.gaussianPDFReal t 1 y)) θ = y - θ := fun y θ ↦ by
    have hpos := ProbabilityTheory.gaussianPDFReal_pos θ 1 y one_ne_zero
    rw [((hgauss_deriv y θ).log hpos.ne').deriv]
    field_simp [hpos.ne']
  have hgauss_score_int : ∀ θ : ℝ,
      Integrable (fun y ↦ (y - θ) ^ 2 * ProbabilityTheory.gaussianPDFReal θ 1 y) volume :=
    fun θ ↦ by
      have hm : MemLp (fun y : ℝ ↦ y - θ) 2 (ProbabilityTheory.gaussianReal θ 1) :=
        (ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const θ)
      have hsq := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
      rw [hgauss_withDensity θ, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (ProbabilityTheory.measurable_gaussianPDFReal θ 1).aemeasurable
        (.of_forall fun y ↦ ProbabilityTheory.gaussianPDFReal_nonneg θ 1 y)] at hsq
      simpa [smul_eq_mul, mul_comm] using hsq
  have hgauss_factor_deriv : ∀ {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (θ : ℝ),
      deriv (L_n n x) θ =
        ((x ⟨0, hn⟩ - θ) * ProbabilityTheory.gaussianPDFReal θ 1 (x ⟨0, hn⟩)) *
          ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ProbabilityTheory.gaussianPDFReal 0 1 (x i) := by
    intro n hn x θ
    have hsplit : ∀ t : ℝ, L_n n x t = ProbabilityTheory.gaussianPDFReal t 1 (x ⟨0, hn⟩) *
        ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ProbabilityTheory.gaussianPDFReal 0 1 (x i) := fun t ↦ by
      dsimp only [L_n]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
      simp only [↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by
        have hne : i.1 ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hi (Fin.ext h0)
        simp [hne]
    rw [show L_n n x = fun t ↦ _ from funext hsplit,
      ((hgauss_deriv (x ⟨0, hn⟩) θ).mul_const _).deriv]
  have hdom : ∀ n, 1 ≤ n → ∀ θ : ℝ,
      (P θ : Measure (ℕ → ℝ)).map (fun x (i : Fin n) ↦ x i) =
        (μ_n n).withDensity (fun x ↦ ENNReal.ofReal (L_n n x θ)) := fun n _ θ ↦ by
    change (Measure.infinitePi fun k : ℕ ↦ (gProb (if k = 0 then θ else 0) : Measure ℝ)).map
      (fun x (i : Fin n) ↦ x i) = _
    rw [TauCeti.MeasureTheory.map_prefixProj_infinitePi
      (fun k : ℕ ↦ gProb (if k = 0 then θ else 0)) n]
    simp_rw [show ∀ i : Fin n, (gProb (if i.1 = 0 then θ else 0) : Measure ℝ) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (ProbabilityTheory.gaussianPDFReal (if i.1 = 0 then θ else 0) 1 y)) from
      fun i ↦ hgauss_withDensity _]
    have hsf : ∀ i : Fin n, SigmaFinite (volume.withDensity (fun y ↦ ENNReal.ofReal
        (ProbabilityTheory.gaussianPDFReal (if i.1 = 0 then θ else 0) 1 y))) := fun i ↦ by
      rw [← hgauss_withDensity]; infer_instance
    rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ volume)
      (fun i ↦ (ProbabilityTheory.measurable_gaussianPDFReal _ 1).ennreal_ofReal)]
    exact withDensity_congr_ae (.of_forall fun x ↦ (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg _ 1 (x i)).symm)
  have hI_eq : ∀ n, 1 ≤ n → ∀ θ : ℝ, fisherInfoParam (μ_n n) (L_n n) θ = 1 ∧
      Integrable (fun x ↦ (deriv (fun t ↦ Real.log (L_n n x t)) θ) ^ 2 * L_n n x θ) (μ_n n) := by
    intro n hn θ
    have hlog_eq : ∀ x : Fin n → ℝ,
        deriv (fun t ↦ Real.log (L_n n x t)) θ = x ⟨0, hn⟩ - θ := fun x ↦ by
      let C : ℝ := ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ProbabilityTheory.gaussianPDFReal 0 1 (x i)
      have hC_pos : 0 < C := Finset.prod_pos fun i _ ↦
        ProbabilityTheory.gaussianPDFReal_pos 0 1 (x i) one_ne_zero
      have hsplit : ∀ t : ℝ, Real.log (L_n n x t) =
          Real.log (ProbabilityTheory.gaussianPDFReal t 1 (x ⟨0, hn⟩)) + Real.log C := fun t ↦ by
        have heq : L_n n x t = ProbabilityTheory.gaussianPDFReal t 1 (x ⟨0, hn⟩) * C := by
          dsimp only [L_n, C]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
          simp only [↓reduceIte]
          congr 1
          exact Finset.prod_congr rfl fun i hi ↦ by
            simp [show i.1 ≠ 0 from fun h0 ↦ Finset.ne_of_mem_erase hi (Fin.ext h0)]
        rw [heq, Real.log_mul (ProbabilityTheory.gaussianPDFReal_pos t 1 _ one_ne_zero).ne'
          hC_pos.ne']
      rw [show (fun t ↦ Real.log (L_n n x t)) = fun t ↦
          Real.log (ProbabilityTheory.gaussianPDFReal t 1 (x ⟨0, hn⟩)) + Real.log C from
        funext hsplit, deriv_add_const, hgauss_log_deriv]
    let f : Fin n → ℝ → ℝ := fun i y ↦
      if i = ⟨0, hn⟩ then (y - θ) ^ 2 * ProbabilityTheory.gaussianPDFReal θ 1 y
      else ProbabilityTheory.gaussianPDFReal 0 1 y
    have hf_eq : ∀ x : Fin n → ℝ,
        (deriv (fun t ↦ Real.log (L_n n x t)) θ) ^ 2 * L_n n x θ = ∏ i : Fin n, f i (x i) :=
      fun x ↦ by
        rw [hlog_eq x, ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (x i))
          (Finset.mem_univ ⟨0, hn⟩)]
        dsimp only [L_n]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
        simp only [f, ↓reduceIte, mul_assoc]
        congr 2
        exact Finset.prod_congr rfl fun i hi ↦ by
          have hne : i ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hi
          have hne0 : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
          simp [hne, hne0]
    have hf_int : ∀ i : Fin n, Integrable (f i) volume := fun i ↦ by
      dsimp only [f]; split_ifs
      · exact hgauss_score_int θ
      · exact hgauss_int 0
    have hint_prod : Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, f i (x i)) (μ_n n) := by
      refine ⟨Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
        (hf_int i).aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ volume) i), ?_⟩
      have hprod_enorm : ∀ x : Fin n → ℝ,
          ‖∏ i : Fin n, f i (x i)‖ₑ = ∏ i : Fin n, ‖f i (x i)‖ₑ := fun x ↦ by
        simp only [Real.eNorm_eq_ofReal_abs, Finset.abs_prod]
        exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _
      rw [HasFiniteIntegral]
      simp_rw [hprod_enorm]
      change ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, ‖f i (x i)‖ₑ ∂(Measure.pi fun _ : Fin n ↦ volume) < ⊤
      rw [TauCeti.lintegral_fintype_prod_eq_prod₀ (fun _ : Fin n ↦ volume)
        (fun i ↦ (hf_int i).aestronglyMeasurable.aemeasurable.eNorm)]
      exact ENNReal.prod_lt_top fun i _ ↦ (hf_int i).2
    have hvar_int : ∫ y, (y - θ) ^ 2 * ProbabilityTheory.gaussianPDFReal θ 1 y ∂volume = 1 := by
      have heq : (fun y ↦ (y - θ) ^ 2 * ProbabilityTheory.gaussianPDFReal θ 1 y) =
          fun y ↦ ProbabilityTheory.gaussianPDFReal θ 1 y • (y - θ) ^ 2 := funext fun y ↦ by
        rw [smul_eq_mul, mul_comm]
      rw [heq, ← TauCeti.Probability.integral_withDensity_ofReal
          (ProbabilityTheory.measurable_gaussianPDFReal θ 1).aemeasurable
          (.of_forall fun y ↦ ProbabilityTheory.gaussianPDFReal_nonneg θ 1 y),
        ← hgauss_withDensity θ]
      have hsq_eq : ∫ y, (y - θ) ^ 2 ∂ProbabilityTheory.gaussianReal θ 1 =
          ∫ y, y ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 := by
        have hmap := ProbabilityTheory.gaussianReal_map_add_const (μ := θ) (v := 1) (-θ)
        rw [add_neg_cancel] at hmap
        rw [← hmap, integral_map (f := fun x : ℝ ↦ x ^ 2) (φ := fun x : ℝ ↦ x + -θ)
          (by fun_prop) (by fun_prop)]
        simp [sub_eq_add_neg]
      rw [hsq_eq, TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num
    refine ⟨?_, by simp_rw [hf_eq]; exact hint_prod⟩
    rw [fisherInfoParam_def]; simp_rw [hf_eq]
    change ∫ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂(Measure.pi fun _ : Fin n ↦ volume) = 1
    rw [MeasureTheory.integral_fintype_prod_eq_prod f,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
    have herase : ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ∫ y, f i y ∂volume = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp only [f, Finset.ne_of_mem_erase hi, ↓reduceIte]; exact hgauss_one 0
    simp only [f, ↓reduceIte, herase, mul_one, hvar_int]
  have hL_meas : ∀ n, 1 ≤ n → ∀ θ : ℝ, Measurable (fun x ↦ L_n n x θ) := fun n _ θ ↦
    Finset.measurable_prod Finset.univ fun i _ ↦
      (ProbabilityTheory.measurable_gaussianPDFReal _ 1).comp (measurable_pi_apply i)
  have hL_pos : ∀ n, 1 ≤ n → ∀ x, ∀ θ : ℝ, 0 < L_n n x θ := fun n _ x θ ↦
    Finset.prod_pos fun i _ ↦ ProbabilityTheory.gaussianPDFReal_pos _ 1 (x i) one_ne_zero
  have hL_contDiff : ∀ n, 1 ≤ n → ∀ x, ContDiffOn ℝ 1 (L_n n x) Set.univ := fun n hn x ↦ by
    have hsplit : L_n n x = fun θ ↦ ProbabilityTheory.gaussianPDFReal 0 1 (x ⟨0, hn⟩ - θ) *
        ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ProbabilityTheory.gaussianPDFReal 0 1 (x i) := by
      ext θ
      dsimp only [L_n]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
      simp only [↓reduceIte, hgauss_shift θ (x ⟨0, hn⟩)]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp [show i.1 ≠ 0 from fun h0 ↦ Finset.ne_of_mem_erase hi (Fin.ext h0)]
    rw [hsplit]
    exact (((TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 1)).comp
      (contDiff_const.sub contDiff_id)).mul contDiff_const).contDiffOn
  have hcoord_law : ∀ (n : ℕ) (hn : 1 ≤ n) (θ : ℝ),
      HasLaw (fun x : Fin n → ℝ ↦ x ⟨0, hn⟩) (ProbabilityTheory.gaussianReal θ 1)
        ((P θ : Measure (ℕ → ℝ)).map (fun x (i : Fin n) ↦ x i)) := fun n hn θ ↦
    ⟨(measurable_pi_apply _).aemeasurable, by
      change ((Measure.infinitePi fun k : ℕ ↦ (gProb (if k = 0 then θ else 0) : Measure ℝ)).map
        (fun x (i : Fin n) ↦ x i)).map (fun x : Fin n → ℝ ↦ x ⟨0, hn⟩) = _
      rw [TauCeti.MeasureTheory.map_prefixProj_infinitePi
          (fun k : ℕ ↦ gProb (if k = 0 then θ else 0)) n,
        (measurePreserving_eval (fun i : Fin n ↦
          (gProb (if i.1 = 0 then θ else 0) : Measure ℝ)) ⟨0, hn⟩).map_eq]
      simp [gProb]⟩
  have hP0_law : ∀ θ : ℝ, HasLaw (fun x : ℕ → ℝ ↦ x 0) (ProbabilityTheory.gaussianReal θ 1)
      (P θ : Measure (ℕ → ℝ)) := fun θ ↦
    ⟨(measurable_pi_apply 0).aemeasurable, by
      simpa [P, gProb] using Measure.infinitePi_map_eval
        (μ := fun k : ℕ ↦ (gProb (if k = 0 then θ else 0) : Measure ℝ)) 0⟩
  have hii : ∀ n, 1 ≤ n → ∀ θ : ℝ,
      ∫ x, deriv (L_n n x) θ ∂(μ_n n) = deriv (fun t ↦ ∫ x, L_n n x t ∂(μ_n n)) θ := by
    intro n hn θ
    have hone_int : ∀ t : ℝ, ∫ x, L_n n x t ∂(μ_n n) = 1 := fun t ↦ by
      have hpt : IsProbabilityMeasure ((P t : Measure (ℕ → ℝ)).map (fun x (i : Fin n) ↦ x i)) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.mpr fun i : Fin n ↦
          measurable_pi_apply (i : ℕ)).aemeasurable).mpr inferInstance
      let Pt : ProbabilityMeasure (Fin n → ℝ) :=
        ⟨(P t : Measure (ℕ → ℝ)).map (fun x (i : Fin n) ↦ x i), hpt⟩
      exact integral_density_eq_one (P₁ := Pt)
        (hL_meas n hn t).aemeasurable (fun x ↦ (hL_pos n hn x t).le) (hdom n hn t)
    simp_rw [hone_int, deriv_const]
    let f : Fin n → ℝ → ℝ := fun i y ↦
      if i = ⟨0, hn⟩ then (y - θ) * ProbabilityTheory.gaussianPDFReal θ 1 y
      else ProbabilityTheory.gaussianPDFReal 0 1 y
    have hderiv_eq : ∀ x, deriv (L_n n x) θ = ∏ i : Fin n, f i (x i) := fun x ↦ by
      rw [hgauss_factor_deriv hn x θ, ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (x i))
        (Finset.mem_univ ⟨0, hn⟩)]
      simp only [f, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp [Finset.ne_of_mem_erase hi]
    simp_rw [hderiv_eq]
    change ∫ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂(Measure.pi fun _ : Fin n ↦ volume) = 0
    rw [MeasureTheory.integral_fintype_prod_eq_prod f,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
    have h0_int : ∫ y, f ⟨0, hn⟩ y ∂volume = 0 := by
      have heq : (fun y ↦ f ⟨0, hn⟩ y) =
          fun y ↦ ProbabilityTheory.gaussianPDFReal θ 1 y • (y - θ) := funext fun y ↦ by
        simp [f, smul_eq_mul, mul_comm]
      have hint1 : Integrable (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal θ 1) :=
        (ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two
      rw [heq, ← TauCeti.Probability.integral_withDensity_ofReal
          (ProbabilityTheory.measurable_gaussianPDFReal θ 1).aemeasurable
          (.of_forall fun y ↦ ProbabilityTheory.gaussianPDFReal_nonneg θ 1 y),
        ← hgauss_withDensity θ,
        integral_sub hint1 (integrable_const θ), ProbabilityTheory.integral_id_gaussianReal]
      simp
    rw [h0_int, zero_mul]
  have hvi : ∀ n, 1 ≤ n → ∀ θ : ℝ,
      ∫ x, t_hat n x * deriv (L_n n x) θ ∂(μ_n n) =
        deriv (fun t ↦ ∫ x, t_hat n x * L_n n x t ∂(μ_n n)) θ := by
    intro n hn θ
    have hmean_t : ∀ t : ℝ, ∫ x, t_hat n x * L_n n x t ∂(μ_n n) = t := fun t ↦ by
      have heq : (fun x ↦ t_hat n x * L_n n x t) = fun x ↦ L_n n x t • t_hat n x :=
        funext fun x ↦ by rw [smul_eq_mul, mul_comm]
      rw [heq, ← TauCeti.Probability.integral_withDensity_ofReal (hL_meas n hn t).aemeasurable
          (.of_forall fun x ↦ (hL_pos n hn x t).le), ← hdom n hn t]
      have hts : t_hat n = fun x : Fin n → ℝ ↦ x ⟨0, hn⟩ := funext fun x ↦ by simp [t_hat, hn]
      rw [hts, (hcoord_law n hn t).integral_eq, ProbabilityTheory.integral_id_gaussianReal]
    simp_rw [hmean_t, deriv_id'']
    let f : Fin n → ℝ → ℝ := fun i y ↦
      if i = ⟨0, hn⟩ then y * ((y - θ) * ProbabilityTheory.gaussianPDFReal θ 1 y)
      else ProbabilityTheory.gaussianPDFReal 0 1 y
    have hderiv_eq : ∀ x, t_hat n x * deriv (L_n n x) θ = ∏ i : Fin n, f i (x i) := fun x ↦ by
      rw [hgauss_factor_deriv hn x θ, ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (x i))
        (Finset.mem_univ ⟨0, hn⟩)]
      simp only [f, t_hat, hn, ↓reduceDIte, ↓reduceIte, mul_assoc]
      congr 3
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp [Finset.ne_of_mem_erase hi]
    simp_rw [hderiv_eq]
    change ∫ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂(Measure.pi fun _ : Fin n ↦ volume) = 1
    rw [MeasureTheory.integral_fintype_prod_eq_prod f,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
    have h0_int : ∫ y, f ⟨0, hn⟩ y ∂volume = 1 := by
      have heq : (fun y ↦ f ⟨0, hn⟩ y) =
          fun y ↦ ProbabilityTheory.gaussianPDFReal θ 1 y • (y ^ 2 - θ * y) := funext fun y ↦ by
        simp only [f, ↓reduceIte, smul_eq_mul]; ring
      have hint2 : Integrable (fun y : ℝ ↦ y ^ 2) (ProbabilityTheory.gaussianReal θ 1) := by
        simpa only [id_eq] using (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
      have hint1 : Integrable (fun y : ℝ ↦ θ * y) (ProbabilityTheory.gaussianReal θ 1) := by
        simpa only [id_eq] using
          ((ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two).const_mul θ
      rw [heq, ← TauCeti.Probability.integral_withDensity_ofReal
          (ProbabilityTheory.measurable_gaussianPDFReal θ 1).aemeasurable
          (.of_forall fun y ↦ ProbabilityTheory.gaussianPDFReal_nonneg θ 1 y),
        ← hgauss_withDensity θ,
        integral_sub hint2 hint1, TauCeti.Probability.integral_sq_gaussianReal θ 1,
        integral_const_mul, ProbabilityTheory.integral_id_gaussianReal]
      norm_num; ring
    have herase : ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ∫ y, f i y ∂volume = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp only [f, Finset.ne_of_mem_erase hi, ↓reduceIte]; exact hgauss_one 0
    rw [h0_int, herase, mul_one]
  refine ⟨P, μ_n, L_n, T_hat, t_hat, fun _ ↦ inferInstance, hL_meas, hL_pos, hL_contDiff, hdom,
    hii, fun n hn θ ↦ ⟨(hI_eq n hn θ).2, (hI_eq n hn θ).1.symm ▸ zero_lt_one⟩,
    ⟨contDiff_id.contDiffOn, fun _ ↦ by rw [deriv_id]; exact one_ne_zero⟩,
    fun n hn ↦ ⟨measurable_pi_apply 0, fun x ↦ by simp [T_hat, t_hat, hn], fun θ ↦ by
      rw [(hP0_law θ).integral_eq, ProbabilityTheory.integral_id_gaussianReal]; rfl⟩,
    hvi, fun n hn θ ↦ ?_,
    fun θ₁ ↦ ⟨1, one_pos, 1, fun θ _ ↦ by
      rw [deriv_id, (hI_eq 1 le_rfl θ).1]; norm_num⟩,
    fun θ ↦ ?_⟩
  · have hts : t_hat n = fun x : Fin n → ℝ ↦ x ⟨0, hn⟩ := funext fun x ↦ by simp [t_hat, hn]
    rw [isCramerRaoEfficient_iff, hts, (hI_eq n hn θ).1, deriv_id]
    refine ⟨(hcoord_law n hn θ).memLp (ProbabilityTheory.memLp_id_gaussianReal 2), ?_⟩
    rw [(hcoord_law n hn θ).variance_eq]
    simp
  · rw [(hI_eq 2 (by norm_num) θ).1, (hI_eq 1 le_rfl θ).1]
    norm_num

end NonIidFisherScaling

/-! ### 5. Rate-Parameterized Exponential Impossibility for `T(θ) = θ` -/

section ExpRateImpossibility

/-- For every `θ > 0`, `x ↦ x⁻¹` is not integrable under `ProbabilityTheory.expMeasure θ`, so the
`n = 1` rate MLE `1 / X_1` fails integrability (and unbiasedness for `T(θ) = θ`). -/
theorem not_integrable_inv_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    ¬ Integrable (fun x : ℝ ↦ x⁻¹) (ProbabilityTheory.expMeasure θ) := by
  have heq : (fun x : ℝ ↦ x⁻¹) = fun x : ℝ ↦ x ^ (-1 : ℝ) :=
    funext fun x ↦ (Real.rpow_neg_one x).symm
  rw [heq, TauCeti.Probability.integrable_rpow_expMeasure_iff hθ (-1)]
  norm_num

/-- On `E = (0, ∞)` and `Θ = (0, ∞)` with rate-parameterized exponential density
`L_n(x; θ) = ∏ i, θ exp(-θ x_i)`, for every sample size `n ≥ 1` there exists NO measurable
estimator `t_hat : (Fin n → Ioi 0) → ℝ` satisfying conditions `(v)–(vii)` (unbiasedness for
`T(θ) = θ`, differentiation under the integral, and Cramér–Rao efficiency across `Θ = (0, ∞)`). -/
theorem expRate_no_cramerRao_efficient_for_id {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ t_hat : (Fin n → Set.Ioi (0 : ℝ)) → ℝ,
      Measurable t_hat ∧
      (∀ θ ∈ Set.Ioi (0 : ℝ),
        ∫ x, t_hat x ∂((Measure.infinitePi fun _ : ℕ ↦
          (ProbabilityTheory.expMeasure θ).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).map
            (fun x (i : Fin n) ↦ x i)) = θ) ∧
      (∀ θ ∈ Set.Ioi (0 : ℝ),
        ∫ x, t_hat x * deriv (fun t ↦ ∏ i : Fin n, t * Real.exp (-(t * (x i).1))) θ
          ∂(Measure.pi fun _ : Fin n ↦ volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) =
        deriv (fun t ↦ ∫ x, t_hat x * (∏ i : Fin n, t * Real.exp (-(t * (x i).1)))
          ∂(Measure.pi fun _ : Fin n ↦ volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))) θ) ∧
      (∀ θ ∈ Set.Ioi (0 : ℝ),
        IsCramerRaoEfficient
          (Measure.pi fun _ : Fin n ↦ volume.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))
          (fun x t ↦ ∏ i : Fin n, t * Real.exp (-(t * (x i).1)))
          ((Measure.infinitePi fun _ : ℕ ↦
            (ProbabilityTheory.expMeasure θ).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)).map
              (fun x (i : Fin n) ↦ x i))
          id t_hat θ) := by
  rintro ⟨t_hat, ht_meas, hunbiased, hvi, heff⟩
  let ι : Set.Ioi (0 : ℝ) → ℝ := Subtype.val
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  let μ₁ : Measure (Set.Ioi (0 : ℝ)) := volume.comap ι
  have hμ₁_sf : SigmaFinite μ₁ := by
    refine ⟨⟨⟨fun k : ℕ ↦ ι ⁻¹' Set.Ioc 0 ((k : ℝ) + 1),
      fun _ ↦ trivial,
      fun k ↦ by
        dsimp only [ι]
        rw [hι.comap_preimage, Subtype.range_coe,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioi_self), Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top,
      Set.iUnion_eq_univ_iff.mpr fun x ↦ by
        obtain ⟨k, hk⟩ := exists_nat_gt x.1
        exact ⟨k, mem_preimage.mpr ⟨x.2, by linarith⟩⟩⟩⟩⟩
  let L₁ : Set.Ioi (0 : ℝ) → ℝ → ℝ := fun y θ ↦ θ * Real.exp (-(θ * y.1))
  have hL₁_meas : ∀ t ∈ Set.Ioi (0 : ℝ), Measurable (fun y ↦ L₁ y t) := fun t _ ↦ by
    dsimp only [L₁]; fun_prop
  have hL₁_pos : ∀ y, ∀ t ∈ Set.Ioi (0 : ℝ), 0 < L₁ y t := fun y t ht ↦
    mul_pos ht (Real.exp_pos _)
  have hdom₁ : ∀ t ∈ Set.Ioi (0 : ℝ),
      (ProbabilityTheory.expMeasure t).comap ι =
        μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y t)) := fun t ht ↦ by
    refine Measure.ext fun s hs ↦ ?_
    have hmap_vol : μ₁.map ι = volume.restrict (Set.Ioi (0 : ℝ)) := by
      refine Measure.ext fun B hB ↦ ?_
      dsimp only [ι]
      rw [Measure.map_apply hι.measurable hB, hι.comap_preimage, Subtype.range_coe,
        Measure.restrict_apply hB]
    rw [hι.comap_apply, TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi t,
      withDensity_apply _ (hι.measurableSet_image.mpr hs), withDensity_apply _ hs,
      ← lintegral_indicator (hι.measurableSet_image.mpr hs), ← lintegral_indicator hs,
      ← hmap_vol, hι.lintegral_map]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s
    · have hyi : ι y ∈ ι '' s := ⟨y, hy, rfl⟩
      rw [Set.indicator_of_mem hyi, Set.indicator_of_mem hy,
        ProbabilityTheory.exponentialPDF_of_nonneg (le_of_lt y.2)]
    · have hyi : ι y ∉ ι '' s := fun ⟨z, hz, heq⟩ ↦ hy (Subtype.val_injective heq ▸ hz)
      rw [Set.indicator_of_notMem hyi, Set.indicator_of_notMem hy]
  have hP₁_prob : ∀ t ∈ Set.Ioi (0 : ℝ),
      IsProbabilityMeasure ((ProbabilityTheory.expMeasure t).comap ι) := fun t ht ↦ by
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure t) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure ht
    constructor
    dsimp only [ι]
    rw [hι.comap_apply, Set.image_univ, Subtype.range_coe]
    have hc : (ProbabilityTheory.expMeasure t) (Set.Ioi (0 : ℝ))ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure t)
    rw [← add_zero ((ProbabilityTheory.expMeasure t) (Set.Ioi (0 : ℝ))), ← hc,
      measure_add_measure_compl measurableSet_Ioi, measure_univ]
  let P₁ : ℝ → ProbabilityMeasure (Set.Ioi (0 : ℝ)) := fun t ↦
    if ht : t ∈ Set.Ioi (0 : ℝ) then
      ⟨(ProbabilityTheory.expMeasure t).comap ι, hP₁_prob t ht⟩
    else ⟨(ProbabilityTheory.expMeasure 1).comap ι, hP₁_prob 1 one_pos⟩
  have hP₁_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (P₁ t : Measure (Set.Ioi (0 : ℝ))) = (ProbabilityTheory.expMeasure t).comap ι :=
    fun t ht ↦ by simp [P₁, ht]
  have hL₁_deriv : ∀ y : Set.Ioi (0 : ℝ), ∀ θ : ℝ,
      HasDerivAt (L₁ y) ((1 - θ * y.1) * Real.exp (-(θ * y.1))) θ := fun y θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 θ := hasDerivAt_id θ
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * y.1)))
        (Real.exp (-(θ * y.1)) * (-y.1)) θ := by
      simpa [mul_comm] using (((hasDerivAt_id θ).mul_const y.1).neg.exp)
    exact (h1.mul h2).congr_deriv (by ring)
  have hL₁_log_deriv : ∀ y : Set.Ioi (0 : ℝ), ∀ θ ∈ Set.Ioi (0 : ℝ),
      deriv (fun t ↦ Real.log (L₁ y t)) θ = θ⁻¹ - y.1 := fun y θ hθ ↦ by
    have hpos := hL₁_pos y θ hθ
    rw [((hL₁_deriv y θ).log hpos.ne').deriv]
    dsimp only [L₁]; field_simp [hθ.ne', (Real.exp_pos _).ne']
  have hlaw₁ : ∀ θ ∈ Set.Ioi (0 : ℝ), HasLaw ι (ProbabilityTheory.expMeasure θ)
      (P₁ θ : Measure (Set.Ioi (0 : ℝ))) := fun θ hθ ↦
    ⟨hι.measurable.aemeasurable, by
      rw [hP₁_eq θ hθ]
      refine Measure.ext fun B hB ↦ ?_
      dsimp only [ι]
      rw [Measure.map_apply hι.measurable hB, hι.comap_preimage, Subtype.range_coe]
      have hc : (ProbabilityTheory.expMeasure θ) (Set.Ioi (0 : ℝ))ᶜ = 0 :=
        ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure θ)
      have hinter := measure_inter_add_sdiff (μ := ProbabilityTheory.expMeasure θ)
        (t := Set.Ioi (0 : ℝ)) B measurableSet_Ioi
      have hB_diff : B \ Set.Ioi (0 : ℝ) ⊆ (Set.Ioi (0 : ℝ))ᶜ := fun x hx ↦ hx.2
      rw [measure_mono_null hB_diff hc, add_zero] at hinter
      exact hinter⟩
  have hI₁_int : ∀ θ ∈ Set.Ioi (0 : ℝ),
      Integrable (fun y ↦ (deriv (fun t ↦ Real.log (L₁ y t)) θ) ^ 2 * L₁ y θ) μ₁ := fun θ hθ ↦ by
    have hmem : MemLp (fun y : Set.Ioi (0 : ℝ) ↦ θ⁻¹ - y.1) 2 (P₁ θ : Measure _) :=
      (memLp_const θ⁻¹).sub ((hlaw₁ θ hθ).memLp (TauCeti.Probability.memLp_id_expMeasure hθ))
    have hsq := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    rw [hP₁_eq θ hθ, hdom₁ θ hθ, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (hL₁_meas θ hθ).aemeasurable (.of_forall fun y ↦ (hL₁_pos y θ hθ).le)] at hsq
    refine hsq.congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [hL₁_log_deriv y θ hθ, smul_eq_mul, mul_comm]
  have hI₁_val : ∀ θ ∈ Set.Ioi (0 : ℝ), fisherInfoParam μ₁ L₁ θ = (θ ^ 2)⁻¹ := fun θ hθ ↦ by
    rw [fisherInfoParam_def]
    simp_rw [fun y ↦ hL₁_log_deriv y θ hθ]
    have heq : (fun y ↦ (θ⁻¹ - y.1) ^ 2 * L₁ y θ) = fun y ↦ L₁ y θ • (θ⁻¹ - y.1) ^ 2 :=
      funext fun y ↦ by rw [smul_eq_mul, mul_comm]
    rw [heq, ← TauCeti.Probability.integral_withDensity_ofReal (hL₁_meas θ hθ).aemeasurable
        (.of_forall fun y ↦ (hL₁_pos y θ hθ).le), ← hdom₁ θ hθ, ← hP₁_eq θ hθ]
    have heq2 : (fun y : Set.Ioi (0 : ℝ) ↦ (θ⁻¹ - y.1) ^ 2) =
        fun y : Set.Ioi (0 : ℝ) ↦ (ι y - θ⁻¹) ^ 2 := funext fun y ↦ by dsimp only [ι]; ring
    rw [heq2, ← integral_map hι.measurable.aemeasurable
        (by fun_prop : Continuous (fun r : ℝ ↦ (r - θ⁻¹) ^ 2)).aestronglyMeasurable,
      (hlaw₁ θ hθ).map_eq]
    have hvar := TauCeti.Probability.variance_id_expMeasure hθ
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id_eq] at hvar
    rw [TauCeti.Probability.integral_id_expMeasure hθ] at hvar
    exact hvar
  have hL₁_deriv_int : ∀ θ ∈ Set.Ioi (0 : ℝ), Integrable (fun y ↦ deriv (L₁ y) θ) μ₁ :=
    fun θ hθ ↦ by
      have hid : Integrable (fun y : Set.Ioi (0 : ℝ) ↦ θ⁻¹ - y.1) (P₁ θ : Measure _) :=
        (integrable_const θ⁻¹).sub
          (((hlaw₁ θ hθ).memLp (TauCeti.Probability.memLp_id_expMeasure hθ)).integrable one_le_two)
      rw [hP₁_eq θ hθ, hdom₁ θ hθ, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (hL₁_meas θ hθ).aemeasurable (.of_forall fun y ↦ (hL₁_pos y θ hθ).le)] at hid
      refine hid.congr (.of_forall fun y ↦ ?_)
      dsimp only
      rw [(hL₁_deriv y θ).deriv, smul_eq_mul]
      dsimp only [L₁]; field_simp [hθ.ne']
  have hii₁ : ∀ θ ∈ Set.Ioi (0 : ℝ),
      ∫ y, deriv (L₁ y) θ ∂μ₁ = deriv (fun t ↦ ∫ y, L₁ y t ∂μ₁) θ := fun θ hθ ↦ by
    have hone : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ y, L₁ y t ∂μ₁ = 1 := fun t ht ↦
      integral_density_eq_one (P₁ := P₁ t) (hL₁_meas t ht).aemeasurable
        (fun y ↦ (hL₁_pos y t ht).le) ((hP₁_eq t ht).trans (hdom₁ t ht))
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hθ) hone).deriv_eq, deriv_const]
    have heq : (fun y ↦ deriv (L₁ y) θ) = fun y ↦ L₁ y θ • (θ⁻¹ - y.1) := funext fun y ↦ by
      rw [(hL₁_deriv y θ).deriv, smul_eq_mul]; dsimp only [L₁]; field_simp [hθ.ne']
    rw [heq, ← TauCeti.Probability.integral_withDensity_ofReal (hL₁_meas θ hθ).aemeasurable
        (.of_forall fun y ↦ (hL₁_pos y θ hθ).le), ← hdom₁ θ hθ, ← hP₁_eq θ hθ,
      integral_sub (integrable_const θ⁻¹)
        (((hlaw₁ θ hθ).memLp (TauCeti.Probability.memLp_id_expMeasure hθ)).integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      show (fun y : Set.Ioi (0 : ℝ) ↦ y.1) = ι from rfl,
      (hlaw₁ θ hθ).integral_eq, TauCeti.Probability.integral_id_expMeasure hθ, sub_self]
  let μn : Measure (Fin n → Set.Ioi (0 : ℝ)) := Measure.pi fun _ : Fin n ↦ μ₁
  let Ln : (Fin n → Set.Ioi (0 : ℝ)) → ℝ → ℝ := fun x t ↦ ∏ i : Fin n, L₁ (x i) t
  let Pn : ℝ → ProbabilityMeasure (Fin n → Set.Ioi (0 : ℝ)) := fun t ↦
    ⟨Measure.pi fun _ : Fin n ↦ (P₁ t : Measure (Set.Ioi (0 : ℝ))), inferInstance⟩
  have hPn_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (Pn t : Measure (Fin n → Set.Ioi (0 : ℝ))) =
        (Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.expMeasure t).comap ι).map
          (fun x (i : Fin n) ↦ x i) := fun t ht ↦ by
    have heq : (Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.expMeasure t).comap ι) =
        Measure.infinitePi fun _ : ℕ ↦ (P₁ t : Measure (Set.Ioi (0 : ℝ))) := by
      simp_rw [hP₁_eq t ht]
    rw [heq, TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (P₁ t) n]; rfl
  have hdom_n : ∀ t ∈ Set.Ioi (0 : ℝ),
      (Pn t : Measure (Fin n → Set.Ioi (0 : ℝ))) =
        μn.withDensity (fun x ↦ ENNReal.ofReal (Ln x t)) := fun t ht ↦ by
    dsimp only [Pn, ProbabilityMeasure.coe_mk]
    simp_rw [hP₁_eq t ht, hdom₁ t ht]
    have hsf : SigmaFinite (μ₁.withDensity (fun y ↦ ENNReal.ofReal (L₁ y t))) := by
      rw [← hdom₁ t ht, ← hP₁_eq t ht]; infer_instance
    rw [TauCeti.pi_withDensity (fun _ : Fin n ↦ μ₁)
      (fun _ ↦ (hL₁_meas t ht).ennreal_ofReal)]
    exact withDensity_congr_ae (.of_forall fun x ↦
      (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hL₁_pos (x i) t ht).le).symm)
  have hLn_meas : ∀ t ∈ Set.Ioi (0 : ℝ), Measurable (fun x ↦ Ln x t) := fun t ht ↦
    Finset.measurable_prod Finset.univ fun i _ ↦ (hL₁_meas t ht).comp (measurable_pi_apply i)
  have hLn_pos : ∀ x, ∀ t ∈ Set.Ioi (0 : ℝ), 0 < Ln x t := fun x t ht ↦
    Finset.prod_pos fun i _ ↦ hL₁_pos (x i) t ht
  have hLn_contDiff : ∀ x, ContDiffOn ℝ 1 (Ln x) (Set.Ioi (0 : ℝ)) := fun x ↦
    (contDiff_prod fun i _ ↦
      (contDiff_id.mul ((contDiff_id.mul contDiff_const).neg.exp))).contDiffOn
  have hI_n_val : ∀ θ ∈ Set.Ioi (0 : ℝ),
      fisherInfoParam μn Ln θ = (n : ℝ) / θ ^ 2 := fun θ hθ ↦ by
    rw [fisherInfoParam_pi_eq_mul isOpen_Ioi hθ hL₁_meas hL₁_pos
      (fun y ↦ (hL₁_deriv y θ).differentiableAt)
      (fun t ht ↦ by rw [← hdom₁ t ht, ← hP₁_eq t ht]; infer_instance) (hii₁ θ hθ) (hI₁_int θ hθ)
      n, hI₁_val θ hθ, div_eq_mul_inv]
  have hI_n_int : ∀ θ ∈ Set.Ioi (0 : ℝ),
      Integrable (fun x ↦ (deriv (fun t ↦ Real.log (Ln x t)) θ) ^ 2 * Ln x θ) μn :=
    fun θ hθ ↦ by
      have hlog : ∀ x : Fin n → Set.Ioi (0 : ℝ),
          deriv (fun t ↦ Real.log (Ln x t)) θ = ∑ i : Fin n, (θ⁻¹ - (x i).1) := fun x ↦ by
        have hfin : (fun t ↦ Real.log (Ln x t)) =ᶠ[𝓝 θ]
            ∑ i : Fin n, fun t ↦ Real.log (L₁ (x i) t) := by
          filter_upwards [isOpen_Ioi.mem_nhds hθ] with t ht
          rw [Finset.sum_fn]
          exact Real.log_prod fun i _ ↦ (hL₁_pos (x i) t ht).ne'
        rw [hfin.deriv_eq, deriv_sum]
        · exact Finset.sum_congr rfl fun i _ ↦ hL₁_log_deriv (x i) θ hθ
        · exact fun i _ ↦ ((hL₁_deriv (x i) θ).log (hL₁_pos (x i) θ hθ).ne').differentiableAt
      have hsum_mem : MemLp (fun x : Fin n → Set.Ioi (0 : ℝ) ↦
          ∑ i : Fin n, (θ⁻¹ - (x i).1)) 2
          (Measure.pi fun _ : Fin n ↦ (P₁ θ : Measure (Set.Ioi (0 : ℝ)))) :=
        memLp_finsetSum Finset.univ fun i _ ↦
          ((memLp_const θ⁻¹).sub ((hlaw₁ θ hθ).memLp
            (TauCeti.Probability.memLp_id_expMeasure hθ))).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin n ↦ (P₁ θ : Measure (Set.Ioi (0 : ℝ)))) i)
      have hsum_sq := (memLp_two_iff_integrable_sq hsum_mem.aestronglyMeasurable).mp hsum_mem
      rw [show (Measure.pi fun _ : Fin n ↦ (P₁ θ : Measure (Set.Ioi (0 : ℝ)))) =
        (Pn θ : Measure _) from rfl, hdom_n θ hθ,
        TauCeti.Probability.integrable_withDensity_ofReal_iff (hLn_meas θ hθ).aemeasurable
          (.of_forall fun x ↦ (hLn_pos x θ hθ).le)] at hsum_sq
      refine hsum_sq.congr (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hlog x, smul_eq_mul, mul_comm]
  have hii_n : ∀ θ ∈ Set.Ioi (0 : ℝ),
      ∫ x, deriv (Ln x) θ ∂μn = deriv (fun t ↦ ∫ x, Ln x t ∂μn) θ := fun θ hθ ↦ by
    have hone_n : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ x, Ln x t ∂μn = 1 := fun t ht ↦
      integral_density_eq_one (P₁ := Pn t) (hLn_meas t ht).aemeasurable
        (fun x ↦ (hLn_pos x t ht).le) (hdom_n t ht)
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hθ) hone_n).deriv_eq, deriv_const]
    have hL₁_int_t : Integrable (fun y ↦ L₁ y θ) μ₁ :=
      TauCeti.Probability.integrable_of_eq_withDensity ((hP₁_eq θ hθ).trans (hdom₁ θ hθ))
        (hL₁_meas θ hθ).aemeasurable (.of_forall fun y ↦ (hL₁_pos y θ hθ).le)
    have hderiv0 : ∫ y, deriv (L₁ y) θ ∂μ₁ = 0 := by
      have h1 := hii₁ θ hθ
      have hone1 : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ y, L₁ y t ∂μ₁ = 1 := fun t ht ↦
        integral_density_eq_one (P₁ := P₁ t) (hL₁_meas t ht).aemeasurable
          (fun y ↦ (hL₁_pos y t ht).le) ((hP₁_eq t ht).trans (hdom₁ t ht))
      rwa [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hθ) hone1).deriv_eq, deriv_const] at h1
    have hprod_deriv : ∀ x : Fin n → Set.Ioi (0 : ℝ), deriv (Ln x) θ =
        ∑ i : Fin n, ∏ j : Fin n, (if j = i then deriv (L₁ (x j)) θ else L₁ (x j) θ) := by
      intro x
      have hu : ∀ i : Fin n, HasDerivAt (fun t ↦ L₁ (x i) t) (deriv (L₁ (x i)) θ) θ :=
        fun i ↦ (hL₁_deriv (x i) θ).congr_deriv (hL₁_deriv (x i) θ).deriv.symm
      have hp : HasDerivAt (Ln x) (∑ i ∈ (Finset.univ : Finset (Fin n)),
          deriv (L₁ (x i)) θ * ∏ j ∈ Finset.univ.erase i, L₁ (x j) θ) θ := by
        have hind : ∀ s : Finset (Fin n), HasDerivAt (fun t ↦ ∏ i ∈ s, L₁ (x i) t)
            (∑ i ∈ s, deriv (L₁ (x i)) θ * ∏ j ∈ s.erase i, L₁ (x j) θ) θ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using hasDerivAt_const θ (1 : ℝ)
          | insert a s ha ih =>
            refine ((hu a).mul ih).congr_of_eventuallyEq
              (.of_forall fun t ↦ Finset.prod_insert ha) |>.congr_deriv ?_
            rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
            refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
            have hne : a ≠ i := (ne_of_mem_of_not_mem hi ha).symm
            rw [Finset.erase_insert_of_ne hne,
              Finset.prod_insert fun hm ↦ ha (Finset.erase_subset _ _ hm)]
            ring
        exact hind Finset.univ
      rw [hp.deriv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    have hterm_int : ∀ i : Fin n, Integrable (fun x : Fin n → Set.Ioi (0 : ℝ) ↦
        ∏ j : Fin n, (if j = i then deriv (L₁ (x j)) θ else L₁ (x j) θ)) μn := fun i ↦ by
      let g : Fin n → Set.Ioi (0 : ℝ) → ℝ := fun j y ↦
        if j = i then deriv (L₁ y) θ else L₁ y θ
      change Integrable (fun x : Fin n → Set.Ioi (0 : ℝ) ↦ ∏ j : Fin n, g j (x j)) μn
      have hg_int : ∀ j : Fin n, Integrable (g j) μ₁ := fun j ↦ by
        dsimp only [g]; split_ifs; exacts [hL₁_deriv_int θ hθ, hL₁_int_t]
      refine ⟨Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
        (hg_int j).aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ μ₁) j), ?_⟩
      have hprod_enorm : ∀ x : Fin n → Set.Ioi (0 : ℝ),
          ‖∏ j : Fin n, g j (x j)‖ₑ = ∏ j : Fin n, ‖g j (x j)‖ₑ := fun x ↦ by
        simp only [Real.eNorm_eq_ofReal_abs, Finset.abs_prod]
        exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _
      rw [HasFiniteIntegral]
      simp_rw [hprod_enorm]
      change ∫⁻ x : Fin n → Set.Ioi (0 : ℝ), ∏ j : Fin n, ‖g j (x j)‖ₑ
        ∂(Measure.pi fun _ : Fin n ↦ μ₁) < ⊤
      rw [TauCeti.lintegral_fintype_prod_eq_prod₀ (fun _ : Fin n ↦ μ₁)
        (fun j ↦ (hg_int j).aestronglyMeasurable.aemeasurable.eNorm)]
      exact ENNReal.prod_lt_top fun j _ ↦ (hg_int j).2
    simp_rw [hprod_deriv]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [MeasureTheory.integral_fintype_prod_eq_prod
          (fun j y ↦ if j = i then deriv (L₁ y) θ else L₁ y θ),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, hderiv0, zero_mul]
  obtain ⟨h, c, q, _, _, hq_contDiff, _, hc_pos, hq_deriv, hL_ae⟩ :=
    exists_ae_exponentialModel_of_isCramerRaoEfficient isOpen_Ioi ordConnected_Ioi
      hLn_meas hLn_pos hLn_contDiff hdom_n hii_n hI_n_int
      (fun θ hθ ↦ by rw [hI_n_val θ hθ]; exact div_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos hθ))
      (fun _ _ ↦ by rw [deriv_id]; exact one_ne_zero) ht_meas
      (fun θ hθ ↦ by rw [hPn_eq θ hθ]; exact hunbiased θ hθ) hvi
      (fun θ hθ ↦ by rw [hPn_eq θ hθ]; exact heff θ hθ)
  have hq_diff : ∀ θ ∈ Set.Ioi (0 : ℝ),
      deriv (fun t ↦ q t + (n : ℝ) / t) θ = 0 := fun θ hθ ↦ by
    have hq_at : DifferentiableAt ℝ q θ :=
      (hq_contDiff.differentiableOn one_ne_zero θ hθ).differentiableAt (isOpen_Ioi.mem_nhds hθ)
    have hinv_at : HasDerivAt (fun t : ℝ ↦ (n : ℝ) / t) (-(n : ℝ) / θ ^ 2) θ := by
      have hd := (hasDerivAt_inv hθ.ne').const_mul (n : ℝ)
      refine (hd.congr_of_eventuallyEq (.of_forall fun t ↦
        div_eq_mul_inv (n : ℝ) t)).congr_deriv ?_
      ring
    rw [deriv_fun_add hq_at hinv_at.differentiableAt, hq_deriv θ hθ, deriv_id, div_one,
      hI_n_val θ hθ, hinv_at.deriv]
    ring
  have hq_const : ∀ θ ∈ Set.Ioi (0 : ℝ), q θ - q 1 = (n : ℝ) * (1 - θ⁻¹) := fun θ hθ ↦ by
    have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := one_pos
    have hd_within : ∀ t ∈ Set.Ioi (0 : ℝ),
        DifferentiableWithinAt ℝ (fun u ↦ q u + (n : ℝ) / u) (Set.Ioi (0 : ℝ)) t := fun t ht ↦
      ((hq_contDiff.differentiableOn one_ne_zero t ht).differentiableAt
        (isOpen_Ioi.mem_nhds ht)).fun_add
        ((hasDerivAt_inv ht.ne').const_mul (n : ℝ) |>.congr_of_eventuallyEq
          (.of_forall fun u ↦ div_eq_mul_inv (n : ℝ) u) |>.differentiableAt)
        |>.differentiableWithinAt
    have heq := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hd_within hq_diff hθ h1
    rw [div_one] at heq
    linarith [show (n : ℝ) / θ = (n : ℝ) * θ⁻¹ from div_eq_mul_inv _ _]
  have hq_rel : 4 * (q 2 - q 1) = 3 * (q 3 - q 1) := by
    rw [hq_const 2 (by norm_num), hq_const 3 (by norm_num)]
    ring
  let C₀ : ℝ := (4 * (Real.log (c 2) - Real.log (c 1)) -
    3 * (Real.log (c 3) - Real.log (c 1)) -
    (4 * (n : ℝ) * Real.log 2 - 3 * (n : ℝ) * Real.log 3)) / 2
  have hae_const : ∀ᵐ x ∂μn, ∑ i : Fin n, (x i).1 = C₀ := by
    filter_upwards [hL_ae] with x hx
    have hlog_eq : ∀ θ ∈ Set.Ioi (0 : ℝ),
        (n : ℝ) * Real.log θ - θ * ∑ i : Fin n, (x i).1 =
          Real.log (h x) + Real.log (c θ) + q θ * t_hat x := fun θ hθ ↦ by
      have hL1 : Real.log (Ln x θ) = (n : ℝ) * Real.log θ - θ * ∑ i : Fin n, (x i).1 := by
        dsimp only [Ln]
        rw [Real.log_prod fun i _ ↦ (hL₁_pos (x i) θ hθ).ne']
        simp_rw [L₁, Real.log_mul hθ.ne' (Real.exp_pos _).ne', Real.log_exp,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← sub_eq_add_neg]
      have hh_pos : 0 < h x := by
        have hpos := hLn_pos x θ hθ
        rw [hx θ hθ] at hpos
        by_contra! hh0
        have hle : h x * c θ * Real.exp (q θ * t_hat x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hh0 (hc_pos θ hθ).le)
            (Real.exp_pos _).le
        linarith
      have hL2 : Real.log (Ln x θ) = Real.log (h x) + Real.log (c θ) + q θ * t_hat x := by
        rw [hx θ hθ, Real.log_mul (mul_pos hh_pos (hc_pos θ hθ)).ne' (Real.exp_pos _).ne',
          Real.log_mul hh_pos.ne' (hc_pos θ hθ).ne', Real.log_exp]
      exact hL1.symm.trans hL2
    have h1 := hlog_eq 1 one_pos
    have h2 := hlog_eq 2 (by norm_num)
    have h3 := hlog_eq 3 (by norm_num)
    simp only [Real.log_one, mul_zero, zero_sub, one_mul] at h1
    have hd2 : (n : ℝ) * Real.log 2 - ∑ i : Fin n, (x i).1 =
        (Real.log (c 2) - Real.log (c 1)) + (q 2 - q 1) * t_hat x := by linarith
    have hd3 : (n : ℝ) * Real.log 3 - 2 * ∑ i : Fin n, (x i).1 =
        (Real.log (c 3) - Real.log (c 1)) + (q 3 - q 1) * t_hat x := by linarith
    have hcomb : 4 * ((n : ℝ) * Real.log 2 - ∑ i : Fin n, (x i).1) -
        3 * ((n : ℝ) * Real.log 3 - 2 * ∑ i : Fin n, (x i).1) =
        4 * (Real.log (c 2) - Real.log (c 1)) - 3 * (Real.log (c 3) - Real.log (c 1)) := by
      rw [hd2, hd3]
      calc 4 * ((Real.log (c 2) - Real.log (c 1)) + (q 2 - q 1) * t_hat x) -
            3 * ((Real.log (c 3) - Real.log (c 1)) + (q 3 - q 1) * t_hat x)
          = 4 * (Real.log (c 2) - Real.log (c 1)) - 3 * (Real.log (c 3) - Real.log (c 1)) +
              (4 * (q 2 - q 1) - 3 * (q 3 - q 1)) * t_hat x := by ring
        _ = 4 * (Real.log (c 2) - Real.log (c 1)) - 3 * (Real.log (c 3) - Real.log (c 1)) := by
            rw [hq_rel, sub_self, zero_mul, add_zero]
    dsimp only [C₀]; linarith
  have hbox_meas : ∀ a b : ℝ, a < b → 0 ≤ a →
      μ₁ (ι ⁻¹' Set.Ioo a b) = ENNReal.ofReal (b - a) := fun a b hab ha0 ↦ by
    dsimp only [ι]
    rw [hι.comap_preimage, Subtype.range_coe,
      Set.inter_eq_left.mpr (fun _ hx ↦ ha0.trans_lt (Set.mem_Ioo.mp hx).1), Real.volume_Ioo]
  have hpi_box_one : ∀ a b : ℝ, b - a = 1 → 0 ≤ a →
      μn (Set.univ.pi fun _ : Fin n ↦ ι ⁻¹' Set.Ioo a b) = 1 := fun a b hlen ha0 ↦ by
    rw [Measure.pi_pi]
    simp_rw [hbox_meas a b (by linarith) ha0, hlen, ENNReal.ofReal_one, Finset.prod_const_one]
  by_cases hC : (n : ℝ) ≤ C₀
  · have hsub : Set.univ.pi (fun _ : Fin n ↦ ι ⁻¹' Set.Ioo (0 : ℝ) 1) ⊆
        {x : Fin n → Set.Ioi (0 : ℝ) | ∑ i : Fin n, (x i).1 ≠ C₀} := fun x hx hsum ↦ by
      have hlt : ∑ i : Fin n, (x i).1 < (n : ℝ) := by
        calc ∑ i : Fin n, (x i).1 < ∑ _i : Fin n, (1 : ℝ) :=
              Finset.sum_lt_sum (fun i _ ↦ (hx i (mem_univ i)).2.le)
                ⟨⟨0, hn⟩, Finset.mem_univ _, (hx ⟨0, hn⟩ (mem_univ _)).2⟩
          _ = (n : ℝ) := by simp
      linarith
    have hnull : μn (Set.univ.pi fun _ : Fin n ↦ ι ⁻¹' Set.Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae_const)
    rw [hpi_box_one 0 1 (by norm_num) le_rfl] at hnull
    exact one_ne_zero hnull
  · push Not at hC
    have hsub : Set.univ.pi (fun _ : Fin n ↦ ι ⁻¹' Set.Ioo (1 : ℝ) 2) ⊆
        {x : Fin n → Set.Ioi (0 : ℝ) | ∑ i : Fin n, (x i).1 ≠ C₀} := fun x hx hsum ↦ by
      have hgt : (n : ℝ) < ∑ i : Fin n, (x i).1 := by
        calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
          _ < ∑ i : Fin n, (x i).1 :=
              Finset.sum_lt_sum (fun i _ ↦ (hx i (mem_univ i)).1.le)
                ⟨⟨0, hn⟩, Finset.mem_univ _, (hx ⟨0, hn⟩ (mem_univ _)).1⟩
      linarith
    have hnull : μn (Set.univ.pi fun _ : Fin n ↦ ι ⁻¹' Set.Ioo (1 : ℝ) 2) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae_const)
    rw [hpi_box_one 1 2 (by norm_num) zero_le_one] at hnull
    exact one_ne_zero hnull

end ExpRateImpossibility

end Papers.arxiv_1406_7711
