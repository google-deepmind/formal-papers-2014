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

public import Papers.arxiv_1406_7711.LinearProcess

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Law of Large Numbers for Sample Autocovariances of Linear Processes

This module formalizes Lemma 3.20 (`main.tex` L857–914) of Henryk Zähle, *"A definition of
qualitative robustness for general point estimators, and examples"* (`arXiv:1406.7711v1`),
together with the moment-continuity transfer on locally uniformly `ψ`-integrating noise families
needed in `Papers.«arxiv-1406.7711».YuleWalker`.

## Main declarations

- `moment_continuous_on_noiseSet`: metric continuity of `ψ`-bounded integrals on locally uniformly
  `ψ`-integrating noise marginal subsets `ℳ₀ ⊆ meanZeroSecondMomentProbSet`.
- `sampleAutocov_measure_ge_le_of_isLocallyUniformlyPsiIntegrating`: locally uniform weak law of
  large numbers for sample autocovariances under local uniform `ψ₂`-integrability.
- `sampleAutocov_measure_ge_le_of_isUniformlyPsiIntegrating`: globally uniform weak law of large
  numbers on `{p ∈ Θ₀ | |p.1| ≤ α}` under uniform `ψ₂`-integrability.

## Source correspondence

From `main.tex` (`arXiv:1406.7711v1`, Subsection 3.3):
- Lemma 3.20 (L857–914):
  `sampleAutocov_measure_ge_le_of_isLocallyUniformlyPsiIntegrating`,
  `sampleAutocov_measure_ge_le_of_isUniformlyPsiIntegrating`.

## Formalization Notes

- Proof of Lemma 3.20 (L875, L899, L903–910): the geometric series union bound uses
  `|a₂| ≤ q₀ * q₁` without dividing by `a₂` (covering `a₂ = 0` uniformly), the `k = m = 0`
  threshold in `P₃` uses `q₀ ^ (k + m) ≤ 1`, and the truncated-product covariance bound in `P₁`
  uses `u₁ ^ 4` rather than `u₁ ^ 2`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1406_7711

/-! ### 1. Moment Continuity and Uniform Sample Autocovariance LLN -/

private lemma metrizesTopology_subset_sa {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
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

private lemma continuous_psiWeak_integral {p : ℝ} {f : ℝ → ℝ}
    (hf : IsPsiBounded (psiPow (E := ℝ) p) f) :
    @Continuous (psiProbSet (psiPow (E := ℝ) p)) ℝ
      (psiWeakTopology (psiPow (E := ℝ) p)) inferInstance
      (fun μ ↦ ∫ x, f x ∂((μ.1 : ProbabilityMeasure ℝ) : Measure ℝ)) := by
  let _ : TopologicalSpace (psiProbSet (psiPow (E := ℝ) p)) := psiWeakTopology (psiPow (E := ℝ) p)
  exact continuous_iff_continuousAt.mpr fun _ ↦
    (tendsto_nhds_psiWeakTopology_iff_forall_integral_tendsto.mp tendsto_id) f hf

/-- On a locally uniformly `ψ_p`-integrating noise subset `ℳ₀ ⊆ meanZeroSecondMomentProbSet`,
the expectation `μ ↦ ∫ f dμ` of any `ψ_p`-bounded continuous function is continuous with respect to
any weak-metrizing distance `d02` on `meanZeroSecondMomentProbSet`. -/
theorem moment_continuous_on_noiseSet {p : ℝ} (hp : 0 ≤ p) {f : ℝ → ℝ}
    (hf : IsPsiBounded (psiPow (E := ℝ) p) f)
    {d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hd02 : Topology.MetrizesTopology (fun μ ν : meanZeroSecondMomentProbSet ↦ d02 μ.1 ν.1))
    {ℳ₀ : Set (ProbabilityMeasure ℝ)} (hsub : ℳ₀ ⊆ meanZeroSecondMomentProbSet)
    (hloc : IsLocallyUniformlyPsiIntegrating (psiPow (E := ℝ) p) ℳ₀)
    {μ₁ : ProbabilityMeasure ℝ} (hμ₁ : μ₁ ∈ ℳ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ μ₂ ∈ ℳ₀, d02 μ₁ μ₂ ≤ δ →
      |∫ x, f x ∂(μ₂ : Measure ℝ) - ∫ x, f x ∂(μ₁ : Measure ℝ)| ≤ ε := by
  have hψ : ℳ₀ ⊆ psiProbSet (psiPow p) :=
    hloc.subset_psiProbSet (continuous_psiPow p) (fun x ↦ (psiPow_pos p x).le)
  obtain ⟨δ, hδ, hδc⟩ := metric_continuous_transfer_of_isLocallyUniformlyPsiIntegrating
    (T := fun μ : psiProbSet (psiPow (E := ℝ) p) ↦
      ∫ x, f x ∂((μ.1 : ProbabilityMeasure ℝ) : Measure ℝ))
    (continuous_psiPow p) (psiPow_ge_one hp) hψ hloc (metrizesTopology_subset_sa hd02 hsub)
    Topology.metrizesTopology_dist (continuous_psiWeak_integral hf) ⟨μ₁, hμ₁⟩ ε hε
  refine ⟨δ / 2, half_pos hδ, fun μ₂ hμ₂ hle ↦ ?_⟩
  have hlt := hδc ⟨μ₂, hμ₂⟩ (hle.trans_lt (half_lt_self hδ))
  rw [Real.dist_eq, abs_sub_comm] at hlt
  exact hlt.le

private lemma sq_tail_le_of_psiPow_two_tail {μ : ProbabilityMeasure ℝ}
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ)) {a τ : ℝ}
    (htail : ∫ x in {x : ℝ | a ≤ psiPow 2 x}, psiPow 2 x ∂(μ : Measure ℝ) ≤ τ) :
    ∫ x in {x : ℝ | max a 1 < |x|}, x ^ 2 ∂(μ : Measure ℝ) ≤ τ := by
  let u := max a 1
  have hψ_int : Integrable (psiPow 2) (μ : Measure ℝ) :=
    ((integrable_const (2 : ℝ)).add (h2.const_mul 2)).mono'
      (continuous_psiPow 2).measurable.aestronglyMeasurable (.of_forall fun x ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_pos (psiPow_pos 2 x)]
        exact psiPow_two_le_two_add_two_sq x)
  have hm : MeasurableSet {x : ℝ | u < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hsub : {x : ℝ | u < |x|} ⊆ {x : ℝ | a ≤ psiPow 2 x} := fun x hx ↦ by
    change u < |x| at hx; change a ≤ psiPow 2 x; rw [psiPow_two_eq]
    nlinarith [le_max_right a 1, le_max_left a 1]
  exact ((setIntegral_mono_on h2.integrableOn hψ_int.integrableOn hm
      fun x _ ↦ sq_le_psiPow_two x).trans
    (setIntegral_mono_set hψ_int.integrableOn (.of_forall fun x ↦ (psiPow_pos 2 x).le)
      (.of_forall hsub))).trans htail

private def truncCoord (u x : ℝ) : ℝ := if |x| ≤ u then x else 0

private lemma measurable_truncCoord (u : ℝ) : Measurable (truncCoord u) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

private lemma abs_truncCoord_le {u : ℝ} (hu : 0 ≤ u) (x : ℝ) : |truncCoord u x| ≤ u := by
  unfold truncCoord; split_ifs with h <;> [exact h; simpa using hu]

private lemma memLp_truncProd {μ : ProbabilityMeasure ℝ} {u : ℝ} (hu : 0 ≤ u) (j₁ j₂ : ℤ) :
    MemLp (fun z : ℤ → ℝ ↦ truncCoord u (z j₁) * truncCoord u (z j₂)) 2 (noiseMeasure μ) :=
  MemLp.of_bound (((measurable_truncCoord u).comp (measurable_pi_apply j₁)).mul
      ((measurable_truncCoord u).comp (measurable_pi_apply j₂))).aestronglyMeasurable (u ^ 2)
    (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (abs_truncCoord_le hu _) (abs_truncCoord_le hu _) (abs_nonneg _) hu)

private lemma truncCoord_prod_cov_sum_le {μ : ProbabilityMeasure ℝ} {u : ℝ} (hu : 0 < u)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (d : ℤ) :
    variance (fun z : ℤ → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      truncCoord u (z ((i : ℤ) - (k : ℤ))) * truncCoord u (z ((i : ℤ) - (k : ℤ) + d)))
      (noiseMeasure μ) ≤ 6 * u ^ 4 / (n : ℝ) := by
  let P : Measure (ℤ → ℝ) := noiseMeasure μ
  let W : ℤ → (ℤ → ℝ) → ℝ := fun j z ↦ truncCoord u (z j) * truncCoord u (z (j + d))
  have hW_bdd : ∀ j z, |W j z| ≤ u ^ 2 := fun j z ↦ by
    dsimp [W]; rw [abs_mul, sq]
    exact mul_le_mul (abs_truncCoord_le hu.le _) (abs_truncCoord_le hu.le _) (abs_nonneg _) hu.le
  have hW_lp : ∀ j, MemLp (W j) 2 P := fun j ↦ memLp_truncProd hu.le j (j + d)
  have hcov_le : ∀ j₁ j₂ : ℤ, cov[W j₁, W j₂; P] ≤ 2 * u ^ 4 := fun j₁ j₂ ↦ by
    rw [covariance_eq_sub (hW_lp j₁) (hW_lp j₂)]
    have hm12 : |∫ z, W j₁ z * W j₂ z ∂P| ≤ u ^ 4 := abs_integral_le_integral_abs.trans <|
      (integral_mono (((hW_lp j₁).integrable_mul (hW_lp j₂)).abs) (integrable_const (u ^ 4))
        fun z ↦ by
          dsimp only [Pi.mul_apply]; rw [abs_mul]
          nlinarith [hW_bdd j₁ z, hW_bdd j₂ z, abs_nonneg (W j₁ z)]).trans (by simp [P])
    have hm : ∀ j, |∫ z, W j z ∂P| ≤ u ^ 2 := fun j ↦ abs_integral_le_integral_abs.trans <|
      (integral_mono ((hW_lp j).integrable one_le_two).abs (integrable_const _) (hW_bdd j)).trans
        (by simp [P])
    have hmul : |∫ z, W j₁ z ∂P| * |∫ z, W j₂ z ∂P| ≤ u ^ 4 := by
      nlinarith [hm j₁, hm j₂, abs_nonneg (∫ z, W j₁ z ∂P), abs_nonneg (∫ z, W j₂ z ∂P)]
    have h1 : ∫ z, (W j₁ * W j₂) z ∂P ≤ |∫ z, W j₁ z * W j₂ z ∂P| := le_abs_self _
    have h2 := neg_abs_le ((∫ z, W j₁ z ∂P) * ∫ z, W j₂ z ∂P)
    rw [abs_mul] at h2; linarith
  have hcov_zero : ∀ j₁ j₂ : ℤ, j₂ ≠ j₁ → j₂ ≠ j₁ + d → j₂ ≠ j₁ - d →
      cov[W j₁, W j₂; P] = 0 := fun j₁ j₂ h1 h2 h3 ↦ by
    let S : Set ℤ := {j₁, j₁ + d}; let T : Set ℤ := {j₂, j₂ + d}
    have hST : Disjoint S T := Set.disjoint_left.mpr fun x hxS hxT ↦ by
      simp only [S, T, mem_insert_iff, mem_singleton_iff] at hxS hxT; omega
    have hφ : ∀ {A : Set ℤ} (a b : A), Measurable (fun y : A → ℝ ↦
        truncCoord u (y a) * truncCoord u (y b)) := fun _ _ ↦
      ((measurable_truncCoord u).comp (measurable_pi_apply _)).mul
        ((measurable_truncCoord u).comp (measurable_pi_apply _))
    have hind : IndepFun ((fun y : S → ℝ ↦ truncCoord u (y ⟨j₁, Or.inl rfl⟩) *
        truncCoord u (y ⟨j₁ + d, Or.inr rfl⟩)) ∘ S.domRestrict)
        ((fun y : T → ℝ ↦ truncCoord u (y ⟨j₂, Or.inl rfl⟩) *
        truncCoord u (y ⟨j₂ + d, Or.inr rfl⟩)) ∘ T.domRestrict) P := by
      simpa only [P, noiseMeasure_toMeasure] using
        (TauCeti.Probability.indepFun_domRestrict_infinitePi
          (fun _ : ℤ ↦ (μ : Measure ℝ)) hST).comp
          (hφ ⟨j₁, Or.inl rfl⟩ ⟨j₁ + d, Or.inr rfl⟩)
          (hφ ⟨j₂, Or.inl rfl⟩ ⟨j₂ + d, Or.inr rfl⟩)
    exact hind.covariance_eq_zero (hW_lp j₁) (hW_lp j₂)
  rw [variance_const_mul, variance_fun_sum fun i : Fin n ↦ hW_lp ((i : ℤ) - (k : ℤ))]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, cov[W ((i : ℤ) - (k : ℤ)), W ((j : ℤ) - (k : ℤ)); P]) ≤ 6 * u ^ 4 := by
    intro i; classical
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
      (j : ℤ) = (i : ℤ) ∨ (j : ℤ) = (i : ℤ) + d ∨ (j : ℤ) = (i : ℤ) - d
    have hsum_eq : (∑ j : Fin n, cov[W ((i : ℤ) - (k : ℤ)), W ((j : ℤ) - (k : ℤ)); P]) =
        ∑ j ∈ J, cov[W ((i : ℤ) - (k : ℤ)), W ((j : ℤ) - (k : ℤ)); P] := by
      refine (Finset.sum_subset (Finset.subset_univ J) fun j _ hjJ ↦ ?_).symm
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hjJ
      exact hcov_zero _ _ (by omega) (by omega) (by omega)
    have hcard : J.card ≤ 3 := by
      let Tf : Finset ℤ := {(i : ℤ), (i : ℤ) + d, (i : ℤ) - d}
      have hinj : Set.InjOn (fun j : Fin n ↦ (j : ℤ)) J :=
        fun a _ b _ hab ↦ Fin.ext (Int.ofNat.inj hab)
      have hmaps : Set.MapsTo (fun j : Fin n ↦ (j : ℤ)) J Tf := fun j hj ↦ by
        rw [Finset.mem_coe] at hj ⊢
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simpa [Tf] using hj
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans <|
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (by simp)))
    rw [hsum_eq]
    calc ∑ j ∈ J, cov[W ((i : ℤ) - (k : ℤ)), W ((j : ℤ) - (k : ℤ)); P]
        ≤ ∑ _ ∈ J, (2 * u ^ 4) := Finset.sum_le_sum fun j _ ↦ hcov_le _ _
      _ = (J.card : ℝ) * (2 * u ^ 4) := by simp
      _ ≤ 3 * (2 * u ^ 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 6 * u ^ 4 := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          cov[W ((i : ℤ) - (k : ℤ)), W ((j : ℤ) - (k : ℤ)); P]
      ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _ : Fin n, (6 * u ^ 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) (by positivity)
    _ = 6 * u ^ 4 / (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']

private lemma tailProd_integral_le {μ : ProbabilityMeasure ℝ}
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ)) {C τ u δ : ℝ}
    (hC : 0 < C) (hu : 0 ≤ u) (hδ : 0 < δ) (hμC : ∫ x, x ^ 2 ∂(μ : Measure ℝ) ≤ C)
    (hμτ : ∫ x in {x : ℝ | u < |x|}, x ^ 2 ∂(μ : Measure ℝ) ≤ τ)
    (hτ : τ ≤ δ ^ 2 / (4 * C)) (j₁ j₂ : ℤ) :
    ∫ z, |z j₁ * z j₂ - truncCoord u (z j₁) * truncCoord u (z j₂)|
      ∂(noiseMeasure μ : Measure (ℤ → ℝ)) ≤ δ := by
  let P : Measure (ℤ → ℝ) := noiseMeasure μ; let r : ℝ := 2 * C / δ
  have hr : 0 < r := by positivity
  let indSq : ℝ → ℝ := Set.indicator {t : ℝ | u < |t|} (fun t ↦ t ^ 2)
  have hm_set : MeasurableSet {t : ℝ | u < |t|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hind_int : Integrable indSq (μ : Measure ℝ) := h2.indicator hm_set
  have hind_le : ∫ t, indSq t ∂(μ : Measure ℝ) ≤ τ := by
    simpa [indSq, integral_indicator hm_set] using hμτ
  have hyoung : ∀ a b : ℝ, |a| * |b| ≤ (r / 2) * a ^ 2 + (1 / (2 * r)) * b ^ 2 := fun a b ↦ by
    have hmul : 2 * r * (|a| * |b|) ≤ r ^ 2 * a ^ 2 + b ^ 2 := by
      nlinarith [sq_nonneg (r * |a| - |b|), sq_abs a, sq_abs b]
    rw [show (r / 2) * a ^ 2 + (1 / (2 * r)) * b ^ 2 = (r ^ 2 * a ^ 2 + b ^ 2) / (2 * r) by
      field_simp [hr.ne']]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hpt : ∀ x y : ℝ, |x * y - truncCoord u x * truncCoord u y| ≤
      (r / 2) * (indSq x + indSq y) + (1 / (2 * r)) * (x ^ 2 + y ^ 2) := fun x y ↦ by
    have hi_nn : ∀ t, 0 ≤ indSq t := fun t ↦ Set.indicator_nonneg (fun s _ ↦ sq_nonneg s) t
    unfold truncCoord; split_ifs with hx hy
    · simp only [sub_self, abs_zero]; have := hi_nn x; have := hi_nn y; positivity
    · rw [mul_zero, sub_zero, abs_mul]
      have hy' : indSq y = y ^ 2 := Set.indicator_of_mem (not_le.mp hy) _
      have h1 := hyoung y x; rw [mul_comm] at h1
      rw [hy']; nlinarith [hi_nn x, show 0 ≤ (1 / (2 * r)) * y ^ 2 by positivity]
    · rw [zero_mul, sub_zero, abs_mul]
      have hx' : indSq x = x ^ 2 := Set.indicator_of_mem (not_le.mp hx) _
      rw [hx']; nlinarith [hyoung x y, hi_nn y, show 0 ≤ (1 / (2 * r)) * x ^ 2 by positivity]
    · rw [zero_mul, sub_zero, abs_mul]
      have hx' : indSq x = x ^ 2 := Set.indicator_of_mem (not_le.mp hx) _
      rw [hx']; nlinarith [hyoung x y, hi_nn y, show 0 ≤ (1 / (2 * r)) * x ^ 2 by positivity]
  have hL_int : Integrable (fun z : ℤ → ℝ ↦
      |z j₁ * z j₂ - truncCoord u (z j₁) * truncCoord u (z j₂)|) P :=
    ((noise_mul_integrable_and_norm h2 j₁ j₂).1.sub
      ((memLp_truncProd hu j₁ j₂).integrable one_le_two)).abs
  have hi1 := integrable_noise_coord hind_int j₁; have hi2 := integrable_noise_coord hind_int j₂
  have hs1 := integrable_noise_coord h2 j₁; have hs2 := integrable_noise_coord h2 j₂
  have hR_int : Integrable (fun z : ℤ → ℝ ↦
      (r / 2) * (indSq (z j₁) + indSq (z j₂)) + (1 / (2 * r)) * ((z j₁) ^ 2 + (z j₂) ^ 2)) P :=
    ((hi1.add hi2).const_mul _).add ((hs1.add hs2).const_mul _)
  calc ∫ z, |z j₁ * z j₂ - truncCoord u (z j₁) * truncCoord u (z j₂)| ∂P
      ≤ ∫ z, ((r / 2) * (indSq (z j₁) + indSq (z j₂)) +
          (1 / (2 * r)) * ((z j₁) ^ 2 + (z j₂) ^ 2)) ∂P :=
        integral_mono hL_int hR_int fun z ↦ hpt (z j₁) (z j₂)
    _ = (r / 2) * (∫ t, indSq t ∂(μ : Measure ℝ) + ∫ t, indSq t ∂(μ : Measure ℝ)) +
          (1 / (2 * r)) * (∫ t, t ^ 2 ∂(μ : Measure ℝ) + ∫ t, t ^ 2 ∂(μ : Measure ℝ)) := by
        have hI1 : Integrable (fun z : ℤ → ℝ ↦ (r / 2) * (indSq (z j₁) + indSq (z j₂))) P :=
          (hi1.add hi2).const_mul _
        have hI2 : Integrable (fun z : ℤ → ℝ ↦ (1 / (2 * r)) * ((z j₁) ^ 2 + (z j₂) ^ 2)) P :=
          (hs1.add hs2).const_mul _
        rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul,
          integral_add hi1 hi2, integral_add hs1 hs2,
          integral_noise_coord hind_int.aestronglyMeasurable j₁,
          integral_noise_coord hind_int.aestronglyMeasurable j₂,
          integral_noise_coord h2.aestronglyMeasurable j₁,
          integral_noise_coord h2.aestronglyMeasurable j₂]
    _ ≤ (r / 2) * (τ + τ) + (1 / (2 * r)) * (C + C) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hind_le hind_le) (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add hμC hμC) (by positivity))
    _ ≤ r * (δ ^ 2 / (4 * C)) + C / r := by
        have h1 : (r / 2) * (τ + τ) ≤ r * (δ ^ 2 / (4 * C)) := by nlinarith
        have h2' : (1 / (2 * r)) * (C + C) = C / r := by ring
        linarith
    _ = δ := by dsimp only [r]; field_simp [hC.ne', hδ.ne']; ring

private lemma sampleAutocov_diff_le_prod_tsum {a σ2 : ℝ} (ha : |a| < 1) {n ℓ : ℕ} (hn : 1 ≤ n)
    {γ : ℕ → ℕ → ℝ} (hγ : ∀ k m, |γ k m| ≤ σ2) {z : ℤ → ℝ}
    (hz : ∀ i : Fin n, Summable (fun k : ℕ ↦ |a ^ k * z ((i : ℤ) - (k : ℤ))|) ∧
      Summable (fun m : ℕ ↦ |a ^ m * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ))|)) :
    let Δ : ℕ → ℕ → ℝ := fun k m ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, z ((i : ℤ) - (k : ℤ)) *
        z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ))) - γ k m
    Summable (fun p : ℕ × ℕ ↦ |a| ^ (p.1 + p.2) * |Δ p.1 p.2|) ∧
      |((n : ℝ)⁻¹ * ∑ i : Fin n, linearProcessCoord a i z * linearProcessCoord a ((i : ℕ) + ℓ) z) -
        ∑' k : ℕ, ∑' m : ℕ, a ^ (k + m) * γ k m| ≤
      ∑' p : ℕ × ℕ, |a| ^ (p.1 + p.2) * |Δ p.1 p.2| := by
  intro Δ
  have hσ2 : 0 ≤ σ2 := (abs_nonneg _).trans (hγ 0 0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : ∀ i : Fin n,
      Summable (fun p : ℕ × ℕ ↦ ‖a ^ (p.1 + p.2) * (z ((i : ℤ) - (p.1 : ℤ)) *
        z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ)))‖) ∧
      linearProcessCoord a i z * linearProcessCoord a ((i : ℤ) + ℓ).toNat z =
        ∑' p : ℕ × ℕ, a ^ (p.1 + p.2) * (z ((i : ℤ) - (p.1 : ℤ)) *
          z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ))) := by
    intro i
    have hk : Summable (fun k : ℕ ↦ ‖a ^ k * z ((i : ℤ) - (k : ℤ))‖) :=
      (hz i).1.congr fun k ↦ (Real.norm_eq_abs _).symm
    have hm : Summable (fun m : ℕ ↦ ‖a ^ m * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ))‖) :=
      (hz i).2.congr fun m ↦ (Real.norm_eq_abs _).symm
    have heq : (fun p : ℕ × ℕ ↦ (a ^ p.1 * z ((i : ℤ) - (p.1 : ℤ))) *
        (a ^ p.2 * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ)))) =
        fun p : ℕ × ℕ ↦ a ^ (p.1 + p.2) * (z ((i : ℤ) - (p.1 : ℤ)) *
          z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ))) := funext fun p ↦ by rw [pow_add]; ring
    have hmn : Summable (fun p : ℕ × ℕ ↦ ‖a ^ (p.1 + p.2) * (z ((i : ℤ) - (p.1 : ℤ)) *
        z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ)))‖) :=
      (summable_mul_of_summable_norm hk hm).norm.congr fun p ↦ by
        rw [← congrFun heq p, Real.norm_eq_abs]
    refine ⟨hmn, ?_⟩
    have hid_n : ((i : ℤ) + ℓ).toNat = (i : ℕ) + ℓ := by omega
    rw [hid_n, linearProcessCoord_apply, linearProcessCoord_apply,
      tsum_mul_tsum_of_summable_norm hk hm, ← heq]
  have hpi' : ∀ i : Fin n, linearProcessCoord a i z * linearProcessCoord a ((i : ℕ) + ℓ) z =
      ∑' p : ℕ × ℕ, a ^ (p.1 + p.2) * (z ((i : ℤ) - (p.1 : ℤ)) *
        z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ))) := fun i ↦ by
    simpa [show ((i : ℤ) + ℓ).toNat = (i : ℕ) + ℓ by omega] using (hpi i).2
  have havg_sum : Summable (fun p : ℕ × ℕ ↦ ‖a ^ (p.1 + p.2) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      z ((i : ℤ) - (p.1 : ℤ)) * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ)))‖) := by
    have hsum_fin : Summable (fun p : ℕ × ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖a ^ (p.1 + p.2) * (z ((i : ℤ) - (p.1 : ℤ)) *
          z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ)))‖) :=
      (summable_sum (s := (Finset.univ : Finset (Fin n))) fun i _ ↦ (hpi i).1).mul_left (n : ℝ)⁻¹
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hsum_fin
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
      Finset.mul_sum]
    calc |a ^ (p.1 + p.2)| * ((n : ℝ)⁻¹ * |∑ i : Fin n,
          z ((i : ℤ) - (p.1 : ℤ)) * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ))|)
        = (n : ℝ)⁻¹ * (|a ^ (p.1 + p.2)| * |∑ i : Fin n,
          z ((i : ℤ) - (p.1 : ℤ)) * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ))|) := by ring
      _ ≤ (n : ℝ)⁻¹ * (|a ^ (p.1 + p.2)| * ∑ i : Fin n, |z ((i : ℤ) - (p.1 : ℤ)) *
            z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ))|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)) (by positivity)
      _ = ∑ i : Fin n, (n : ℝ)⁻¹ * ‖a ^ (p.1 + p.2) * (z ((i : ℤ) - (p.1 : ℤ)) *
            z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ)))‖ := by
          simp [Real.norm_eq_abs, abs_mul, Finset.mul_sum]
  have hγ_norm : Summable (fun p : ℕ × ℕ ↦ ‖a ^ (p.1 + p.2) * γ p.1 p.2‖) := by
    have hg := summable_geometric_of_lt_one (abs_nonneg a) ha
    have hgeom : Summable (fun p : ℕ × ℕ ↦ |a| ^ p.1 * |a| ^ p.2) :=
      summable_mul_of_summable_norm (by simpa using hg) (by simpa using hg)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (hgeom.mul_right σ2)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_add]
    exact mul_le_mul_of_nonneg_left (hγ p.1 p.2) (by positivity)
  have hΔ_norm : Summable (fun p : ℕ × ℕ ↦ ‖a ^ (p.1 + p.2) * Δ p.1 p.2‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
      dsimp only [Δ]; rw [mul_sub]; exact norm_sub_le _ _) (havg_sum.add hγ_norm)
  have havg_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, linearProcessCoord a i z *
      linearProcessCoord a ((i : ℕ) + ℓ) z =
      ∑' p : ℕ × ℕ, a ^ (p.1 + p.2) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        z ((i : ℤ) - (p.1 : ℤ)) * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ))) := by
    simp_rw [hpi']
    rw [← Summable.tsum_finsetSum fun i _ ↦ summable_norm_iff.mp (hpi i).1, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hγ_prod : (∑' k : ℕ, ∑' m : ℕ, a ^ (k + m) * γ k m) =
      ∑' p : ℕ × ℕ, a ^ (p.1 + p.2) * γ p.1 p.2 :=
    ((summable_norm_iff.mp hγ_norm).tsum_prod' fun k ↦
      (summable_norm_iff.mp hγ_norm).comp_injective (Prod.mk_right_injective k)).symm
  refine ⟨hΔ_norm.congr fun p ↦ by simp only [Real.norm_eq_abs, abs_mul, abs_pow], ?_⟩
  rw [havg_eq, hγ_prod, ← (summable_norm_iff.mp havg_sum).tsum_sub (summable_norm_iff.mp hγ_norm),
    show (fun p : ℕ × ℕ ↦ a ^ (p.1 + p.2) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
      z ((i : ℤ) - (p.1 : ℤ)) * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (p.2 : ℤ))) -
      a ^ (p.1 + p.2) * γ p.1 p.2) = fun p ↦ a ^ (p.1 + p.2) * Δ p.1 p.2 from
    funext fun p ↦ by dsimp [Δ]; ring]
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using norm_tsum_le_tsum_norm hΔ_norm

private lemma sampleAutocov_measure_ge_le_km_bound {μ : ProbabilityMeasure ℝ}
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ)) (ℓ : ℕ) {n : ℕ} (hn1 : 1 ≤ n)
    {C τ u δ_tail q₀ q₁ η : ℝ} (hC : 0 < C) (hu : 0 < u) (hδ_tail : 0 < δ_tail)
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) (h1q₁ : 0 < 1 - q₁) (hη : 0 < η)
    (hδ_le : δ_tail ≤ η * (1 - q₁) ^ 2 / 4) (hμC : ∫ x, x ^ 2 ∂(μ : Measure ℝ) ≤ C)
    (hμτ : ∫ x in {x : ℝ | u < |x|}, x ^ 2 ∂(μ : Measure ℝ) ≤ τ)
    (hτ : τ ≤ δ_tail ^ 2 / (4 * C)) (k m : ℕ) :
    let P : Measure (ℤ → ℝ) := noiseMeasure μ
    let γ : ℝ := ∫ z, z (-(k : ℤ)) * z ((ℓ : ℤ) - (m : ℤ)) ∂P
    let Δ : (ℤ → ℝ) → ℝ := fun z ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, z ((i : ℤ) - (k : ℤ)) * z (((i : ℕ) + ℓ : ℕ) - (m : ℤ))) - γ
    P {z | η * (1 - q₁) ^ 2 ≤ q₀ ^ (k + m) * |Δ z|} ≤
      ENNReal.ofReal ((6 * u ^ 4 / (n : ℝ)) *
        (9 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4 * (q₀ ^ 2) ^ (k + m))) +
      ENNReal.ofReal (3 * η⁻¹ * (1 - q₁)⁻¹ ^ 2 * δ_tail * q₀ ^ (k + m)) := by
  intro P γ Δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let d : ℤ := (k : ℤ) + (ℓ : ℤ) - (m : ℤ)
  let avgW : (ℤ → ℝ) → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
    truncCoord u (z ((i : ℤ) - (k : ℤ))) * truncCoord u (z ((i : ℤ) - (k : ℤ) + d))
  let avgTail : (ℤ → ℝ) → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
    (z ((i : ℤ) - (k : ℤ)) * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ)) -
      truncCoord u (z ((i : ℤ) - (k : ℤ))) *
        truncCoord u (z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ))))
  have hidx : ∀ i : Fin n, (((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ) = (i : ℤ) - (k : ℤ) + d :=
    fun _ ↦ by dsimp [d]; omega
  have hEW_shift : ∀ i : Fin n,
      ∫ z, truncCoord u (z ((i : ℤ) - (k : ℤ))) * truncCoord u (z ((i : ℤ) - (k : ℤ) + d)) ∂P =
        ∫ z, truncCoord u (z (-(k : ℤ))) * truncCoord u (z ((ℓ : ℤ) - (m : ℤ))) ∂P := fun i ↦ by
    have hm_fn : Measurable (fun z : ℤ → ℝ ↦
        truncCoord u (z (-(k : ℤ))) * truncCoord u (z ((ℓ : ℤ) - (m : ℤ)))) :=
      ((measurable_truncCoord u).comp (measurable_pi_apply _)).mul
        ((measurable_truncCoord u).comp (measurable_pi_apply _))
    have hsh_meas : Measurable (fun (z : ℤ → ℝ) (t : ℤ) ↦ z (t + (i : ℤ))) :=
      measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (t + (i : ℤ))
    calc ∫ z, truncCoord u (z ((i : ℤ) - (k : ℤ))) *
            truncCoord u (z ((i : ℤ) - (k : ℤ) + d)) ∂P
        = ∫ z, truncCoord u (z (-(k : ℤ) + (i : ℤ))) *
            truncCoord u (z (((ℓ : ℤ) - (m : ℤ)) + (i : ℤ))) ∂P := by
          congr 1; ext z; congr 2 <;> [ring_nf; (dsimp [d]; ring_nf)]
      _ = ∫ z, truncCoord u (z (-(k : ℤ))) * truncCoord u (z ((ℓ : ℤ) - (m : ℤ)))
            ∂(P.map (fun (z : ℤ → ℝ) (t : ℤ) ↦ z (t + (i : ℤ)))) :=
          (integral_map hsh_meas.aemeasurable hm_fn.aestronglyMeasurable).symm
      _ = ∫ z, truncCoord u (z (-(k : ℤ))) * truncCoord u (z ((ℓ : ℤ) - (m : ℤ))) ∂P := by
          rw [map_shiftInt_noiseMeasure μ (i : ℤ)]
  have hEavgW : ∫ z, avgW z ∂P =
      ∫ z, truncCoord u (z (-(k : ℤ))) * truncCoord u (z ((ℓ : ℤ) - (m : ℤ))) ∂P := by
    dsimp only [avgW]
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ ↦ (memLp_truncProd hu.le _ _).integrable one_le_two]
    have hsum : (∑ i : Fin n, ∫ z, truncCoord u (z ((i : ℤ) - (k : ℤ))) *
        truncCoord u (z ((i : ℤ) - (k : ℤ) + d)) ∂P) =
        (n : ℝ) * ∫ z, truncCoord u (z (-(k : ℤ))) * truncCoord u (z ((ℓ : ℤ) - (m : ℤ))) ∂P := by
      simp_rw [hEW_shift, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  let remExp : ℝ := ∫ z, (z (-(k : ℤ)) * z ((ℓ : ℤ) - (m : ℤ)) -
    truncCoord u (z (-(k : ℤ))) * truncCoord u (z ((ℓ : ℤ) - (m : ℤ)))) ∂P
  have hremExp_le : q₀ ^ (k + m) * |remExp| < η * (1 - q₁) ^ 2 / 3 := by
    have h1_le : |remExp| ≤ δ_tail := abs_integral_le_integral_abs.trans
      (tailProd_integral_le h2 hC hu.le hδ_tail hμC hμτ hτ (-(k : ℤ)) ((ℓ : ℤ) - (m : ℤ)))
    calc q₀ ^ (k + m) * |remExp| ≤ 1 * δ_tail :=
          mul_le_mul (pow_le_one₀ hq₀_pos.le hq₀_lt.le) h1_le (abs_nonneg _) zero_le_one
      _ ≤ η * (1 - q₁) ^ 2 / 4 := by rw [one_mul]; exact hδ_le
      _ < η * (1 - q₁) ^ 2 / 3 := by linarith [show 0 < η * (1 - q₁) ^ 2 by positivity]
  have hΔ_decomp : ∀ z, Δ z = (avgW z - ∫ z', avgW z' ∂P) + avgTail z - remExp := fun z ↦ by
    have hγ_split : γ = (∫ z', avgW z' ∂P) + remExp := by
      rw [hEavgW]; dsimp only [γ, remExp]
      rw [integral_sub (noise_mul_integrable_and_norm h2 _ _).1
        ((memLp_truncProd hu.le _ _).integrable one_le_two)]; ring
    have hsum_id : (∑ i : Fin n, truncCoord u (z ((i : ℤ) - (k : ℤ))) *
          truncCoord u (z ((i : ℤ) - (k : ℤ) + d))) +
        ∑ i : Fin n, (z ((i : ℤ) - (k : ℤ)) * z ((i : ℤ) - (k : ℤ) + d) -
          truncCoord u (z ((i : ℤ) - (k : ℤ))) *
            truncCoord u (z ((i : ℤ) - (k : ℤ) + d))) =
        ∑ i : Fin n, z ((i : ℤ) - (k : ℤ)) * z ((i : ℤ) - (k : ℤ) + d) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [Δ, avgW, avgTail]; simp_rw [hidx]; rw [hγ_split]
    linarith [show (n : ℝ)⁻¹ * ∑ i : Fin n, truncCoord u (z ((i : ℤ) - (k : ℤ))) *
        truncCoord u (z ((i : ℤ) - (k : ℤ) + d)) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, (z ((i : ℤ) - (k : ℤ)) * z ((i : ℤ) - (k : ℤ) + d) -
        truncCoord u (z ((i : ℤ) - (k : ℤ))) *
          truncCoord u (z ((i : ℤ) - (k : ℤ) + d))) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, z ((i : ℤ) - (k : ℤ)) * z ((i : ℤ) - (k : ℤ) + d) by
      rw [← mul_add, hsum_id]]
  let c : ℝ := η * (1 - q₁) ^ 2 / (3 * q₀ ^ (k + m))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hsub_12 : {z | η * (1 - q₁) ^ 2 ≤ q₀ ^ (k + m) * |Δ z|} ⊆
      {z | c ≤ |avgW z - ∫ z', avgW z' ∂P|} ∪ {z | c ≤ |avgTail z|} := by
    intro z hz; change η * (1 - q₁) ^ 2 ≤ q₀ ^ (k + m) * |Δ z| at hz; by_contra hnot
    have hq_pos : 0 < q₀ ^ (k + m) := pow_pos hq₀_pos _
    have hqc : q₀ ^ (k + m) * c = η * (1 - q₁) ^ 2 / 3 := by dsimp [c]; field_simp [hq_pos.ne']
    have h1'' : q₀ ^ (k + m) * |avgW z - ∫ z', avgW z' ∂P| < η * (1 - q₁) ^ 2 / 3 :=
      (mul_lt_mul_of_pos_left (lt_of_not_ge fun h ↦ hnot (Or.inl h)) hq_pos).trans_eq hqc
    have h2'' : q₀ ^ (k + m) * |avgTail z| < η * (1 - q₁) ^ 2 / 3 :=
      (mul_lt_mul_of_pos_left (lt_of_not_ge fun h ↦ hnot (Or.inr h)) hq_pos).trans_eq hqc
    have htri : |Δ z| ≤ |avgW z - ∫ z', avgW z' ∂P| + |avgTail z| + |remExp| := by
      rw [hΔ_decomp z]
      linarith [abs_add_le (avgW z - ∫ z', avgW z' ∂P) (avgTail z),
        abs_sub (avgW z - ∫ z', avgW z' ∂P + avgTail z) remExp]
    linarith [mul_le_mul_of_nonneg_left htri hq_pos.le]
  have havgW_lp : MemLp avgW 2 P :=
    (memLp_finsetSum Finset.univ fun i _ ↦ memLp_truncProd hu.le _ _).const_mul (n : ℝ)⁻¹
  have hP1 : P {z | c ≤ |avgW z - ∫ z', avgW z' ∂P|} ≤ ENNReal.ofReal ((6 * u ^ 4 / (n : ℝ)) *
      (9 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4 * (q₀ ^ 2) ^ (k + m))) := by
    refine (meas_ge_le_variance_div_sq havgW_lp hc_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    have hc2 : c ^ 2 = (9 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4 * (q₀ ^ 2) ^ (k + m))⁻¹ := by
      dsimp [c]; field_simp [hη.ne', h1q₁.ne', (pow_pos hq₀_pos _).ne']; ring
    rw [div_eq_mul_inv, hc2, inv_inv]
    exact mul_le_mul_of_nonneg_right
      (truncCoord_prod_cov_sum_le (μ := μ) hu hn1 k d) (by positivity)
  have hP2 : P {z | c ≤ |avgTail z|} ≤
      ENNReal.ofReal (3 * η⁻¹ * (1 - q₁)⁻¹ ^ 2 * δ_tail * q₀ ^ (k + m)) := by
    let termT : Fin n → (ℤ → ℝ) → ℝ := fun i z ↦
      z ((i : ℤ) - (k : ℤ)) * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ)) -
        truncCoord u (z ((i : ℤ) - (k : ℤ))) *
          truncCoord u (z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ)))
    have hterm_int : ∀ i : Fin n, Integrable (termT i) P := fun i ↦
      (noise_mul_integrable_and_norm h2 _ _).1.sub
        ((memLp_truncProd hu.le _ _).integrable one_le_two)
    have havgT_int : Integrable (fun z ↦ |avgTail z|) P :=
      ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul (n : ℝ)⁻¹).abs
    have hE_avgT : ∫ z, |avgTail z| ∂P ≤ δ_tail := by
      calc ∫ z, |avgTail z| ∂P
          ≤ ∫ z, (n : ℝ)⁻¹ * ∑ i : Fin n, |termT i z| ∂P :=
            integral_mono havgT_int
              ((integrable_finsetSum _ fun i _ ↦ (hterm_int i).abs).const_mul _) fun z ↦ by
                dsimp only [avgTail, termT]; rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
                exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, |termT i z| ∂P := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hterm_int i).abs]
        _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, δ_tail := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ ↦ tailProd_integral_le h2 hC hu.le hδ_tail hμC hμτ hτ _ _)
            (by positivity)
        _ = δ_tail := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; refine ENNReal.ofReal_le_ofReal ?_
    refine ((le_div_iff₀' hc_pos).mpr
      ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) havgT_int c).trans
        hE_avgT)).trans_eq ?_
    dsimp [c]; field_simp [hη.ne', h1q₁.ne', (pow_pos hq₀_pos _).ne']
  exact (measure_mono hsub_12).trans ((measure_union_le _ _).trans (add_le_add hP1 hP2))

private lemma sampleAutocov_measure_ge_le_tsum_helper {A1 A2 q₀ ε : ℝ}
    (hq₀_pos : 0 < q₀) (hq₀_lt : q₀ < 1) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (h1 : A1 * (1 - q₀ ^ 2)⁻¹ ^ 2 ≤ ε / 2) (h2 : A2 * (1 - q₀)⁻¹ ^ 2 ≤ ε / 2) :
    (∑' p : ℕ × ℕ, (ENNReal.ofReal (A1 * (q₀ ^ 2) ^ (p.1 + p.2)) +
      ENNReal.ofReal (A2 * q₀ ^ (p.1 + p.2)))) ≤ ENNReal.ofReal ε := by
  have hq02 : q₀ ^ 2 < 1 := by nlinarith
  have hq2_n : Summable fun k : ℕ ↦ ‖(q₀ ^ 2) ^ k‖ := by
    simpa using summable_geometric_of_lt_one (sq_nonneg q₀) hq02
  have hq1_n : Summable fun k : ℕ ↦ ‖q₀ ^ k‖ := by
    simpa using summable_geometric_of_lt_one hq₀_pos.le hq₀_lt
  have hs1 : Summable (fun p : ℕ × ℕ ↦ A1 * ((q₀ ^ 2) ^ p.1 * (q₀ ^ 2) ^ p.2)) :=
    (summable_mul_of_summable_norm hq2_n hq2_n).mul_left _
  have hs2 : Summable (fun p : ℕ × ℕ ↦ A2 * (q₀ ^ p.1 * q₀ ^ p.2)) :=
    (summable_mul_of_summable_norm hq1_n hq1_n).mul_left _
  have hadd_eq : (fun p : ℕ × ℕ ↦ ENNReal.ofReal (A1 * (q₀ ^ 2) ^ (p.1 + p.2)) +
      ENNReal.ofReal (A2 * q₀ ^ (p.1 + p.2))) =
      fun p : ℕ × ℕ ↦ ENNReal.ofReal (A1 * ((q₀ ^ 2) ^ p.1 * (q₀ ^ 2) ^ p.2) +
        A2 * (q₀ ^ p.1 * q₀ ^ p.2)) := funext fun p ↦ by
    rw [pow_add, pow_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  have hval : (∑' p : ℕ × ℕ, (A1 * ((q₀ ^ 2) ^ p.1 * (q₀ ^ 2) ^ p.2) +
      A2 * (q₀ ^ p.1 * q₀ ^ p.2))) = A1 * (1 - q₀ ^ 2)⁻¹ ^ 2 + A2 * (1 - q₀)⁻¹ ^ 2 := by
    rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
      show ∑' p : ℕ × ℕ, (q₀ ^ 2) ^ p.1 * (q₀ ^ 2) ^ p.2 = (1 - q₀ ^ 2)⁻¹ ^ 2 by
        rw [← tsum_mul_tsum_of_summable_norm hq2_n hq2_n,
          tsum_geometric_of_lt_one (sq_nonneg q₀) hq02]; ring,
      show ∑' p : ℕ × ℕ, q₀ ^ p.1 * q₀ ^ p.2 = (1 - q₀)⁻¹ ^ 2 by
        rw [← tsum_mul_tsum_of_summable_norm hq1_n hq1_n,
          tsum_geometric_of_lt_one hq₀_pos.le hq₀_lt]; ring]
  rw [hadd_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hs1.add hs2), hval]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma sampleAutocov_measure_ge_le_core (ℓ : ℕ) {α C ε η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C) (hε : 0 < ε) (hη : 0 < η) :
    ∃ τ > 0, ∀ u > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n →
      ∀ p : ℝ × ProbabilityMeasure ℝ, p ∈ yuleWalkerParamSet → |p.1| ≤ α →
        ∫ x, x ^ 2 ∂(p.2 : Measure ℝ) ≤ C →
        ∫ x in {x : ℝ | u < |x|}, x ^ 2 ∂(p.2 : Measure ℝ) ≤ τ →
        (linearProcessLaw p.1 p.2 : Measure (ℕ → ℝ))
          {x | η ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, x i * x ((i : ℕ) + ℓ)) -
            ∫ y, y 0 * y ℓ ∂(linearProcessLaw p.1 p.2 : Measure (ℕ → ℝ))|} ≤
          ENNReal.ofReal ε := by
  let q₁ : ℝ := (1 + α) / 2
  have hq₁_gt : α < q₁ := by dsimp [q₁]; linarith
  have hq₁_lt : q₁ < 1 := by dsimp [q₁]; linarith
  have hq₁_pos : 0 < q₁ := hα0.trans hq₁_gt; have h1q₁ : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt
  let q₀ : ℝ := α / q₁
  have hq₀_pos : 0 < q₀ := div_pos hα0 hq₁_pos
  have hq₀_lt : q₀ < 1 := (div_lt_one hq₁_pos).mpr hq₁_gt
  have h1q₀ : 0 < 1 - q₀ := sub_pos.mpr hq₀_lt; have hq₀2_lt : q₀ ^ 2 < 1 := by nlinarith
  let δ_tail : ℝ := min (ε * η * (1 - q₁) ^ 2 * (1 - q₀) ^ 2 / 6) (η * (1 - q₁) ^ 2 / 4)
  have hδ_tail : 0 < δ_tail := lt_min (by positivity) (by positivity)
  refine ⟨δ_tail ^ 2 / (4 * C), by positivity, fun u hu ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge
    (108 * u ^ 4 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4 * (1 - q₀ ^ 2)⁻¹ ^ 2 * ε⁻¹)
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun n hn ⟨a, μ⟩ hp _ hμC hμτ ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn; have hnN : N₀ ≤ n := (le_max_right 1 N₀).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have ha : |a| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet hp
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) :=
    (mem_meanZeroSecondMomentProbSet_iff.mp (mem_yuleWalkerParamSet_iff.mp hp).2).1
  have h1 : Integrable (fun x : ℝ ↦ |x|) (μ : Measure ℝ) := integrable_abs_of_integrable_sq h2
  let P : Measure (ℤ → ℝ) := noiseMeasure μ
  let γ : ℕ → ℕ → ℝ := fun k m ↦ ∫ z, z (-(k : ℤ)) * z ((ℓ : ℤ) - (m : ℤ)) ∂P
  let Δ : ℕ → ℕ → (ℤ → ℝ) → ℝ := fun k m z ↦
    ((n : ℝ)⁻¹ * ∑ i : Fin n, z ((i : ℤ) - (k : ℤ)) * z (((i : ℕ) + ℓ : ℕ) - (m : ℤ))) - γ k m
  have hEX_eq : ∫ y, y 0 * y ℓ ∂(linearProcessLaw a μ : Measure (ℕ → ℝ)) =
      ∑' k : ℕ, ∑' m : ℕ, a ^ (k + m) * γ k m := by
    have h0ℓ : (fun y : ℕ → ℝ ↦ y 0 * y ℓ) = fun y : ℕ → ℝ ↦ y 0 * y (0 + ℓ) := by
      ext y; rw [zero_add]
    rw [linearProcessLaw_toMeasure, h0ℓ]
    have hint_eq := @integral_map (ℤ → ℝ) ℝ _ _ _ (noiseMeasure μ : Measure (ℤ → ℝ))
      (ℕ → ℝ) _ (linearProcessPath a) (measurable_linearProcessPath a).aemeasurable
      (fun y : ℕ → ℝ ↦ y 0 * y (0 + ℓ))
      ((measurable_pi_apply 0).mul (measurable_pi_apply (0 + ℓ))).aestronglyMeasurable
    have hrhs_eq := (linearProcess_prod_integrable_and_tsum ha h2 0 ℓ).2
    simp only [← linearProcessPath_apply] at hrhs_eq
    dsimp [γ, P]
    simpa only [Nat.cast_zero, zero_add, zero_sub] using hint_eq.trans hrhs_eq
  have hgood : ∀ᵐ z ∂P, ∀ i : Fin n,
      Summable (fun k : ℕ ↦ |a ^ k * z ((i : ℤ) - (k : ℤ))|) ∧
        Summable (fun m : ℕ ↦ |a ^ m * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ))|) :=
    eventually_all.mpr fun i ↦ (ae_summable_linearProcessCoord ha h1 i).and
      (ae_summable_linearProcessCoord ha h1 ((i : ℕ) + ℓ))
  let E_X : Set (ℕ → ℝ) := {x | η ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, x i * x ((i : ℕ) + ℓ)) -
    ∫ y, y 0 * y ℓ ∂(linearProcessLaw a μ : Measure (ℕ → ℝ))|}
  change (linearProcessLaw a μ : Measure (ℕ → ℝ)) E_X ≤ ENNReal.ofReal ε
  rw [linearProcessLaw_toMeasure, Measure.map_apply (measurable_linearProcessPath a)
    (measurableSet_le measurable_const (by fun_prop))]
  have hunion : P (linearProcessPath a ⁻¹' E_X) ≤
      ∑' p : ℕ × ℕ, P {z | η * (1 - q₁) ^ 2 ≤ q₀ ^ (p.1 + p.2) * |Δ p.1 p.2 z|} := by
    let Good : Set (ℤ → ℝ) := {z | ∀ i : Fin n,
      Summable (fun k : ℕ ↦ |a ^ k * z ((i : ℤ) - (k : ℤ))|) ∧
        Summable (fun m : ℕ ↦ |a ^ m * z ((((i : ℕ) + ℓ : ℕ) : ℤ) - (m : ℤ))|)}
    have hsub : linearProcessPath a ⁻¹' E_X ⊆ Goodᶜ ∪
        ⋃ p : ℕ × ℕ, {z | η * (1 - q₁) ^ 2 ≤ q₀ ^ (p.1 + p.2) * |Δ p.1 p.2 z|} := by
      intro z hz
      by_cases hzG : z ∈ Good
      · refine Or.inr ?_; by_contra hnot
        have hlt_all' : ∀ p : ℕ × ℕ, q₀ ^ (p.1 + p.2) * |Δ p.1 p.2 z| < η * (1 - q₁) ^ 2 :=
          fun p ↦ lt_of_not_ge fun hge ↦ hnot (mem_iUnion.mpr ⟨p, hge⟩)
        have hγ_le : ∀ k m, |γ k m| ≤ ∫ x, x ^ 2 ∂(μ : Measure ℝ) := fun k m ↦
          abs_integral_le_integral_abs.trans <| by
            simpa only [Real.norm_eq_abs] using
              (noise_mul_integrable_and_norm h2 (-(k : ℤ)) ((ℓ : ℤ) - (m : ℤ))).2
        obtain ⟨hΔ_s, hId_z⟩ := sampleAutocov_diff_le_prod_tsum ha hn1 hγ_le hzG
        have ha_q : |a| ≤ q₀ * q₁ := by dsimp [q₀]; rwa [div_mul_cancel₀ _ hq₁_pos.ne']
        have hterm_le : ∀ p : ℕ × ℕ,
            |a| ^ (p.1 + p.2) * |Δ p.1 p.2 z| ≤ η * (1 - q₁) ^ 2 * (q₁ ^ p.1 * q₁ ^ p.2) := fun p ↦
          calc |a| ^ (p.1 + p.2) * |Δ p.1 p.2 z|
              ≤ (q₀ * q₁) ^ (p.1 + p.2) * |Δ p.1 p.2 z| :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) ha_q _) (abs_nonneg _)
            _ = q₁ ^ (p.1 + p.2) * (q₀ ^ (p.1 + p.2) * |Δ p.1 p.2 z|) := by rw [mul_pow]; ring
            _ ≤ q₁ ^ (p.1 + p.2) * (η * (1 - q₁) ^ 2) :=
                mul_le_mul_of_nonneg_left (hlt_all' p).le (by positivity)
            _ = η * (1 - q₁) ^ 2 * (q₁ ^ p.1 * q₁ ^ p.2) := by rw [pow_add]; ring
        have hq1_norm : Summable fun k : ℕ ↦ ‖q₁ ^ k‖ := by
          simpa using summable_geometric_of_lt_one hq₁_pos.le hq₁_lt
        have hgeom : Summable (fun p : ℕ × ℕ ↦ η * (1 - q₁) ^ 2 * (q₁ ^ p.1 * q₁ ^ p.2)) :=
          (summable_mul_of_summable_norm hq1_norm hq1_norm).mul_left _
        have hgeom_val : ∑' p : ℕ × ℕ, η * (1 - q₁) ^ 2 * (q₁ ^ p.1 * q₁ ^ p.2) = η := by
          rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hq1_norm hq1_norm,
            tsum_geometric_of_lt_one hq₁_pos.le hq₁_lt]; field_simp [h1q₁.ne']
        have htot_lt : (∑' p : ℕ × ℕ, |a| ^ (p.1 + p.2) * |Δ p.1 p.2 z|) < η :=
          hgeom_val ▸ hΔ_s.tsum_lt_tsum (i := (0, 0)) hterm_le
            (by simpa using hlt_all' (0, 0)) hgeom
        have hz' : η ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, linearProcessCoord a i z *
            linearProcessCoord a ((i : ℕ) + ℓ) z) -
            ∑' k : ℕ, ∑' m : ℕ, a ^ (k + m) * γ k m| := by
          rw [← hEX_eq]
          simpa only [mem_preimage, E_X, mem_ofPred_eq, Function.comp_apply,
            linearProcessPath_apply] using hz
        linarith
      · exact Or.inl hzG
    have hGood0 : P Goodᶜ = 0 := ae_iff.mp hgood
    calc P (linearProcessPath a ⁻¹' E_X)
        ≤ P Goodᶜ + P (⋃ p : ℕ × ℕ, {z | η * (1 - q₁) ^ 2 ≤ q₀ ^ (p.1 + p.2) * |Δ p.1 p.2 z|}) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ∑' p : ℕ × ℕ, P {z | η * (1 - q₁) ^ 2 ≤ q₀ ^ (p.1 + p.2) * |Δ p.1 p.2 z|} := by
          rw [hGood0, zero_add]; exact measure_iUnion_le _
  let A1 : ℝ := (6 * u ^ 4 / (n : ℝ)) * (9 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4)
  let A2 : ℝ := 3 * η⁻¹ * (1 - q₁)⁻¹ ^ 2 * δ_tail
  have hkm_le : ∀ p : ℕ × ℕ,
      P {z | η * (1 - q₁) ^ 2 ≤ q₀ ^ (p.1 + p.2) * |Δ p.1 p.2 z|} ≤
        ENNReal.ofReal (A1 * (q₀ ^ 2) ^ (p.1 + p.2)) + ENNReal.ofReal (A2 * q₀ ^ (p.1 + p.2)) := by
    rintro ⟨k, m⟩
    simpa only [A1, A2, mul_assoc] using
      sampleAutocov_measure_ge_le_km_bound h2 ℓ hn1 hC hu hδ_tail hq₀_pos hq₀_lt
        h1q₁ hη (min_le_right _ _) hμC hμτ le_rfl k m
  have h1_half : A1 * (1 - q₀ ^ 2)⁻¹ ^ 2 ≤ ε / 2 := by
    have hn_ge : 108 * u ^ 4 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4 * (1 - q₀ ^ 2)⁻¹ ^ 2 * ε⁻¹ ≤ (n : ℝ) :=
      hN₀.trans (by exact_mod_cast hnN)
    dsimp [A1]
    rw [show (6 * u ^ 4 / (n : ℝ)) * (9 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4) * (1 - q₀ ^ 2)⁻¹ ^ 2 =
      (54 * u ^ 4 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4 * (1 - q₀ ^ 2)⁻¹ ^ 2) / (n : ℝ) by ring,
      div_le_iff₀ hn_pos]
    calc 54 * u ^ 4 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4 * (1 - q₀ ^ 2)⁻¹ ^ 2
        = (ε / 2) * (108 * u ^ 4 * η⁻¹ ^ 2 * (1 - q₁)⁻¹ ^ 4 * (1 - q₀ ^ 2)⁻¹ ^ 2 * ε⁻¹) := by
          field_simp [hε.ne']; ring
      _ ≤ (ε / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge (half_pos hε).le
  have h2_half : A2 * (1 - q₀)⁻¹ ^ 2 ≤ ε / 2 := by
    dsimp [A2]
    calc 3 * η⁻¹ * (1 - q₁)⁻¹ ^ 2 * δ_tail * (1 - q₀)⁻¹ ^ 2
        = (3 * η⁻¹ * (1 - q₁)⁻¹ ^ 2 * (1 - q₀)⁻¹ ^ 2) * δ_tail := by ring
      _ ≤ (3 * η⁻¹ * (1 - q₁)⁻¹ ^ 2 * (1 - q₀)⁻¹ ^ 2) *
            (ε * η * (1 - q₁) ^ 2 * (1 - q₀) ^ 2 / 6) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = ε / 2 := by field_simp [hη.ne', h1q₁.ne', h1q₀.ne']; ring
  exact hunion.trans ((tsum_le_tsum hkm_le).trans
    (sampleAutocov_measure_ge_le_tsum_helper hq₀_pos hq₀_lt (by positivity) (by positivity)
      h1_half h2_half))

/-- **Uniform sample autocovariance law of large numbers (local `ψ₂` form)**: when `Θ₀ ⊆
yuleWalkerParamSet` has locally uniformly `ψ₂`-integrating noise marginal `ℳ₀`, the sample
autocovariance at lag `ℓ` converges in probability locally uniformly on `Θ₀`. -/
theorem sampleAutocov_measure_ge_le_of_isLocallyUniformlyPsiIntegrating
    {d02 : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ → ℝ}
    (hd02 : Topology.MetrizesTopology (fun μ ν : meanZeroSecondMomentProbSet ↦ d02 μ.1 ν.1))
    {Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)} (hΘ₀ : Θ₀ ⊆ yuleWalkerParamSet)
    (hloc : IsLocallyUniformlyPsiIntegrating (psiPow 2) (yuleWalkerNoiseSet Θ₀))
    (ℓ : ℕ) {p₁ : ℝ × ProbabilityMeasure ℝ} (hp₁ : p₁ ∈ Θ₀)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → ∀ p₂ ∈ Θ₀, yuleWalkerDist d02 p₁ p₂ ≤ δ →
      (linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))
        {x | η ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, x i * x ((i : ℕ) + ℓ)) -
          ∫ y, y 0 * y ℓ ∂(linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))|} ≤
        ENNReal.ofReal ε := by
  have hp₁_param := hΘ₀ hp₁
  have hp₁_μ := mem_meanZeroSecondMomentProbSet_iff.mp (mem_yuleWalkerParamSet_iff.mp hp₁_param).2
  have ha₁ : |p₁.1| < 1 := abs_fst_lt_one_of_mem_yuleWalkerParamSet hp₁_param
  have hℳ₀_sub : yuleWalkerNoiseSet Θ₀ ⊆ meanZeroSecondMomentProbSet := fun μ hμ ↦
    let ⟨_, ha⟩ := mem_yuleWalkerNoiseSet_iff.mp hμ; (mem_yuleWalkerParamSet_iff.mp (hΘ₀ ha)).2
  let δ₁ : ℝ := (1 - |p₁.1|) / 2
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
  let α : ℝ := max (|p₁.1| + δ₁) (1 / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hα1 : α < 1 := max_lt (by dsimp [δ₁]; linarith) (by norm_num)
  have hf_sq : IsPsiBounded (psiPow 2) (fun x : ℝ ↦ x ^ 2) := isPsiBounded_iff.mpr
    ⟨by fun_prop, 1, fun x ↦ by rw [one_mul, abs_of_nonneg (sq_nonneg x)]; exact sq_le_psiPow_two x⟩
  have hμ₁_mem : p₁.2 ∈ yuleWalkerNoiseSet Θ₀ := mem_yuleWalkerNoiseSet_iff.mpr ⟨p₁.1, hp₁⟩
  obtain ⟨δ₂, hδ₂, hδ₂_mom⟩ := moment_continuous_on_noiseSet zero_le_two hf_sq hd02 hℳ₀_sub hloc
    hμ₁_mem one_pos
  let C : ℝ := (∫ x, x ^ 2 ∂(p₁.2 : Measure ℝ)) + 1
  have hC : 0 < C := by dsimp [C]; linarith [hp₁_μ.2.2]
  obtain ⟨τ, hτ, hcore⟩ := sampleAutocov_measure_ge_le_core ℓ hα0 hα1 hC hε hη
  have hd_ℳ₀ := metrizesTopology_subset_sa hd02 hℳ₀_sub
  obtain ⟨δ₃, hδ₃, a, _, htail⟩ := isLocallyUniformlyPsiIntegratingWithMetric_iff.mp
    ((isLocallyUniformlyPsiIntegrating_iff_metric hd_ℳ₀ (psiPow 2)).mp hloc) ⟨p₁.2, hμ₁_mem⟩ τ hτ
  let u : ℝ := max a 1
  obtain ⟨n₀, hn₀, hn₀_bound⟩ := hcore u (lt_of_lt_of_le zero_lt_one (le_max_right a 1))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), n₀, hn₀, fun n hn p₂ hp₂ hd ↦ ?_⟩
  have hp₂_param := hΘ₀ hp₂
  have hp₂_μ := mem_meanZeroSecondMomentProbSet_iff.mp (mem_yuleWalkerParamSet_iff.mp hp₂_param).2
  have hd' : max |p₁.1 - p₂.1| (d02 p₁.2 p₂.2) ≤ min δ₁ (min δ₂ δ₃) := by
    simpa only [yuleWalkerDist_apply] using hd
  have hd1 : |p₁.1 - p₂.1| ≤ δ₁ := (le_max_left _ _).trans (hd'.trans (min_le_left _ _))
  have hd2 : d02 p₁.2 p₂.2 ≤ δ₂ :=
    (le_max_right _ _).trans (hd'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd3 : d02 p₁.2 p₂.2 ≤ δ₃ :=
    (le_max_right _ _).trans (hd'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ha₂_le : |p₂.1| ≤ α := by
    have htri : |p₂.1| ≤ |p₁.1| + |p₁.1 - p₂.1| := by
      have := abs_sub_le p₂.1 p₁.1 0; rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith
    exact (htri.trans (add_le_add_right hd1 |p₁.1|)).trans (le_max_left _ _)
  have hμ₂_mem : p₂.2 ∈ yuleWalkerNoiseSet Θ₀ := mem_yuleWalkerNoiseSet_iff.mpr ⟨p₂.1, hp₂⟩
  have hC₂ : ∫ x, x ^ 2 ∂(p₂.2 : Measure ℝ) ≤ C := by
    dsimp [C]; linarith [(abs_le.mp (hδ₂_mom p₂.2 hμ₂_mem hd2)).2]
  have hτ₂ : ∫ x in {x : ℝ | u < |x|}, x ^ 2 ∂(p₂.2 : Measure ℝ) ≤ τ :=
    sq_tail_le_of_psiPow_two_tail hp₂_μ.1 (htail ⟨p₂.2, hμ₂_mem⟩ hd3).2
  exact hn₀_bound n hn p₂ hp₂_param ha₂_le hC₂ hτ₂

/-- **Uniform sample autocovariance law of large numbers (global `ψ₂` form)**: when `Θ₀ ⊆
yuleWalkerParamSet` has uniformly `ψ₂`-integrating noise marginal `ℳ₀`, the sample autocovariance
converges in probability uniformly on `{p ∈ Θ₀ | |p.1| ≤ α}` for every `α ∈ (0, 1)`. -/
theorem sampleAutocov_measure_ge_le_of_isUniformlyPsiIntegrating
    {Θ₀ : Set (ℝ × ProbabilityMeasure ℝ)} (hΘ₀ : Θ₀ ⊆ yuleWalkerParamSet)
    (hunif : IsUniformlyPsiIntegrating (psiPow 2) (yuleWalkerNoiseSet Θ₀))
    (ℓ : ℕ) {α ε η : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n → ∀ p₂ ∈ Θ₀, |p₂.1| ≤ α →
      (linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))
        {x | η ≤ |((n : ℝ)⁻¹ * ∑ i : Fin n, x i * x ((i : ℕ) + ℓ)) -
          ∫ y, y 0 * y ℓ ∂(linearProcessLaw p₂.1 p₂.2 : Measure (ℕ → ℝ))|} ≤
        ENNReal.ofReal ε := by
  obtain ⟨a₀, ha₀, hbound₀⟩ := isUniformlyPsiIntegrating_iff.mp hunif 1 one_pos
  let C : ℝ := a₀ + 1
  have hC : 0 < C := by dsimp [C]; linarith
  obtain ⟨τ, hτ, hcore⟩ := sampleAutocov_measure_ge_le_core ℓ hα.1 hα.2 hC hε hη
  obtain ⟨a₁, _, htail₁⟩ := isUniformlyPsiIntegrating_iff.mp hunif τ hτ
  let u : ℝ := max a₁ 1
  obtain ⟨n₀, hn₀, hn₀_bound⟩ := hcore u (lt_of_lt_of_le zero_lt_one (le_max_right a₁ 1))
  refine ⟨n₀, hn₀, fun n hn p₂ hp₂ ha₂_le ↦ ?_⟩
  have hp₂_param := hΘ₀ hp₂
  have hp₂_mem := mem_yuleWalkerParamSet_iff.mp hp₂_param
  have hp₂_μ := mem_meanZeroSecondMomentProbSet_iff.mp hp₂_mem.2
  have hμ₂_mem : p₂.2 ∈ yuleWalkerNoiseSet Θ₀ := mem_yuleWalkerNoiseSet_iff.mpr ⟨p₂.1, hp₂⟩
  have hψ_int : Integrable (psiPow 2) (p₂.2 : Measure ℝ) :=
    mem_psiProbSet_iff.mp (meanZeroSecondMomentProbSet_subset_psiProbSet_two hp₂_mem.2)
  have hC₂ : ∫ x, x ^ 2 ∂(p₂.2 : Measure ℝ) ≤ C := by
    have hs_m : MeasurableSet {x : ℝ | a₀ ≤ psiPow 2 x} :=
      (isClosed_le continuous_const (continuous_psiPow 2)).measurableSet
    have hhead : ∫ x in {x : ℝ | a₀ ≤ psiPow 2 x}ᶜ, psiPow 2 x ∂(p₂.2 : Measure ℝ) ≤ a₀ :=
      ((setIntegral_mono_on hψ_int.integrableOn integrableOn_const hs_m.compl
          fun x hx ↦ (not_le.mp hx).le).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans
        ((mul_le_mul_of_nonneg_left (by simp) ha₀.le).trans_eq (mul_one a₀))
    have htot : ∫ x, psiPow 2 x ∂(p₂.2 : Measure ℝ) ≤ C := by
      dsimp [C]; linarith [integral_add_compl hs_m hψ_int, (hbound₀ p₂.2 hμ₂_mem).2]
    exact (integral_mono hp₂_μ.1 hψ_int sq_le_psiPow_two).trans htot
  have hτ₂ : ∫ x in {x : ℝ | u < |x|}, x ^ 2 ∂(p₂.2 : Measure ℝ) ≤ τ :=
    sq_tail_le_of_psiPow_two_tail hp₂_μ.1 (htail₁ p₂.2 hμ₂_mem).2
  exact hn₀_bound n hn p₂ hp₂_param ha₂_le hC₂ hτ₂

end Papers.arxiv_1406_7711
