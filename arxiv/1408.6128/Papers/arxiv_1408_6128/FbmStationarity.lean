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

public import Papers.arxiv_1408_6128.FbmProcess

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Wiener Shifts and Stationarity of Two-Sided Fractional Brownian Motion

This module defines the Wiener shift flow `θ_t` on the canonical path space `FbmPathSpace` and
establishes the stationary metric dynamical system structure `(FbmPathSpace, ℱ, ℙ, θ)` from
Section 3 of Gu (2013/2014) (`arXiv:1408.6128v1`, Eqs. (3), (18), lines 295–313 and
558–563):

* `Papers.«arxiv-1408.6128».wienerShift`, `Papers.«arxiv-1408.6128».wienerShift_zero`,
  `Papers.«arxiv-1408.6128».wienerShift_add`: the Wiener shift flow `(θ_t ω)(s) = ω(s + t) - ω(t)`
  on `FbmPathSpace = C(ℝ, L2Z)₀` and the cocycle increment identity Eq. (18).
* `Papers.«arxiv-1408.6128».finEval`, `Papers.«arxiv-1408.6128».charFun_finEval_fbmPathLaw`:
  joint Gaussian characteristic function of finite-dimensional projections under `fbmPathLaw`.
* `Papers.«arxiv-1408.6128».measurePreserving_wienerShift`,
  `Papers.«arxiv-1408.6128».isMetricDynamicalSystem_wienerShift`: stationarity of `fbmPathLaw`
  under `θ_t` (`Measure.ext_of_charFun` on finite cylinders).

## Source correspondence

* Section 3 (`fBm_RA12.tex`, lines 295–313, Eq. (3), and lines 558–563, Eq. (18)):
  `wienerShift`, `wienerShift_apply`, `wienerShift_zero`, `wienerShift_add`,
  `fbm_cocycle_increment`, `measurePreserving_wienerShift`, `isMetricDynamicalSystem_wienerShift`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero RealInnerProductSpace Papers.arxiv_1408_6128

/-! ### Wiener shift flow `θ_t` on `FbmPathSpace` -/

section WienerShift

/-- The Wiener shift `(θ_t ω)(s) = ω(s + t) - ω(t)` on `FbmPathSpace := C(ℝ, L2Z)₀`. -/
noncomputable def wienerShift (t : ℝ) (ω : FbmPathSpace) : FbmPathSpace where
  toContinuousMap :=
    { toFun := fun s ↦ ω (s + t) - ω t
      continuous_toFun :=
        (ω.continuous.comp (continuous_id.add continuous_const)).sub continuous_const }
  map_zero' := by simp

@[simp]
lemma wienerShift_apply (t : ℝ) (ω : FbmPathSpace) (s : ℝ) :
    wienerShift t ω s = ω (s + t) - ω t := rfl

lemma wienerShift_zero : wienerShift 0 = id := by
  ext ω s
  simp

lemma wienerShift_add (t s : ℝ) :
    wienerShift (t + s) = wienerShift t ∘ wienerShift s := by
  ext ω r
  simp only [Function.comp_apply, wienerShift_apply]
  rw [← add_assoc]
  abel_nf

lemma wienerShift_iterate (t : ℝ) (n : ℕ) :
    (wienerShift t)^[n] = wienerShift ((n : ℝ) * t) := by
  induction n with
  | zero =>
      simp [wienerShift_zero]
  | succ n ih =>
      rw [Function.iterate_succ', ih, ← wienerShift_add]
      congr 1
      push_cast
      ring

/-- Cocycle increment identity for paths in `FbmPathSpace`:
`W(τ + t, ω) = W(τ, θ_t ω) + W(t, ω)`. -/
lemma fbm_cocycle_increment (τ t : ℝ) (ω : FbmPathSpace) :
    ω (τ + t) = wienerShift t ω τ + ω t := by
  simp

lemma continuous_wienerShift_eval (s : ℝ) :
    Continuous (fun p : ℝ × FbmPathSpace ↦ wienerShift p.1 p.2 s) := by
  have h1 : Continuous (fun p : ℝ × FbmPathSpace ↦ p.2 (s + p.1)) :=
    continuous_eval.comp
      (Continuous.prodMk
        (ContinuousMapZero.isEmbedding_toContinuousMap.continuous.comp continuous_snd)
        (continuous_const.add continuous_fst))
  have h2 : Continuous (fun p : ℝ × FbmPathSpace ↦ p.2 p.1) :=
    continuous_eval.comp
      (Continuous.prodMk
        (ContinuousMapZero.isEmbedding_toContinuousMap.continuous.comp continuous_snd)
        continuous_fst)
  exact h1.sub h2

lemma measurable_wienerShift_uncurry :
    Measurable (fun p : ℝ × FbmPathSpace ↦ wienerShift p.1 p.2) := by
  rw [measurable_FbmPathSpace_iff_eval]
  intro s
  exact (continuous_wienerShift_eval s).measurable

lemma measurable_wienerShift (t : ℝ) : Measurable (wienerShift t) :=
  measurable_wienerShift_uncurry.comp (measurable_const.prodMk measurable_id)

end WienerShift

/-! ### Finite-dimensional Gaussian characteristic functions and stationarity -/

section Stationarity

/-- Finite-dimensional coordinate evaluation `(w(t_1)_{i_1}, ..., w(t_m)_{i_m})` in
`EuclideanSpace ℝ s`. -/
noncomputable def finEval (s : Finset (ℝ × ℤ)) (w : FbmPathSpace) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 (fun p : s ↦ (w p.1.1) p.1.2)

@[simp]
lemma finEval_ofLp (s : Finset (ℝ × ℤ)) (w : FbmPathSpace) (p : s) :
    (finEval s w).ofLp p = (w p.1.1) p.1.2 := rfl

lemma measurable_finEval (s : Finset (ℝ × ℤ)) : Measurable (finEval s) := by
  unfold finEval
  refine (WithLp.measurable_toLp 2 _).comp ?_
  rw [measurable_pi_iff]
  intro p
  exact measurable_coord_FbmPathSpace p.1.1 p.1.2

/-- Finite-dimensional cylinder sets on `FbmPathSpace`. -/
def FiniteCylinders : Set (Set FbmPathSpace) :=
  {S | ∃ (s : Finset (ℝ × ℤ)) (E : Set (EuclideanSpace ℝ s)),
    MeasurableSet E ∧ finEval s ⁻¹' E = S}

private def liftFinEvalSet {s₁ s₂ : Finset (ℝ × ℤ)} (hsub : s₁ ⊆ s₂)
    (E : Set (EuclideanSpace ℝ s₁)) : Set (EuclideanSpace ℝ s₂) :=
  (fun x : EuclideanSpace ℝ s₂ ↦ WithLp.toLp 2 (fun p : s₁ ↦ x.ofLp ⟨p.1, hsub p.2⟩)) ⁻¹' E

private lemma measurableSet_liftFinEvalSet {s₁ s₂ : Finset (ℝ × ℤ)} (hsub : s₁ ⊆ s₂)
    {E : Set (EuclideanSpace ℝ s₁)} (hE : MeasurableSet E) :
    MeasurableSet (liftFinEvalSet hsub E) := by
  have hm : Measurable
      (fun x : EuclideanSpace ℝ s₂ ↦ WithLp.toLp 2 (fun p : s₁ ↦ x.ofLp ⟨p.1, hsub p.2⟩)) := by
    refine (WithLp.measurable_toLp 2 _).comp ?_
    rw [measurable_pi_iff]
    intro p
    exact (measurable_pi_apply _).comp (WithLp.measurable_ofLp 2 _)
  exact hm hE

private lemma preimage_liftFinEvalSet {s₁ s₂ : Finset (ℝ × ℤ)} (hsub : s₁ ⊆ s₂)
    (E : Set (EuclideanSpace ℝ s₁)) :
    finEval s₂ ⁻¹' liftFinEvalSet hsub E = finEval s₁ ⁻¹' E := by
  ext w
  simp [liftFinEvalSet, finEval]

lemma isSetRing_finiteCylinders : IsSetRing FiniteCylinders where
  empty_mem := ⟨∅, ∅, MeasurableSet.empty, by simp⟩
  union_mem := by
    rintro _ _ ⟨s₁, E₁, hE₁, rfl⟩ ⟨s₂, E₂, hE₂, rfl⟩
    refine ⟨s₁ ∪ s₂,
      liftFinEvalSet Finset.subset_union_left E₁ ∪ liftFinEvalSet Finset.subset_union_right E₂,
      (measurableSet_liftFinEvalSet _ hE₁).union (measurableSet_liftFinEvalSet _ hE₂), ?_⟩
    rw [Set.preimage_union, preimage_liftFinEvalSet, preimage_liftFinEvalSet]
  sdiff_mem := by
    rintro _ _ ⟨s₁, E₁, hE₁, rfl⟩ ⟨s₂, E₂, hE₂, rfl⟩
    refine ⟨s₁ ∪ s₂,
      liftFinEvalSet Finset.subset_union_left E₁ \ liftFinEvalSet Finset.subset_union_right E₂,
      (measurableSet_liftFinEvalSet _ hE₁).diff (measurableSet_liftFinEvalSet _ hE₂), ?_⟩
    rw [Set.preimage_sdiff, preimage_liftFinEvalSet, preimage_liftFinEvalSet]

lemma generateFrom_finiteCylinders :
    (inferInstance : MeasurableSpace FbmPathSpace) =
      MeasurableSpace.generateFrom FiniteCylinders := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have hid : @Measurable FbmPathSpace FbmPathSpace
        (MeasurableSpace.generateFrom FiniteCylinders)
        (inferInstance : MeasurableSpace FbmPathSpace) id := by
      rw [@measurable_FbmPathSpace_iff_eval FbmPathSpace
        (MeasurableSpace.generateFrom FiniteCylinders) id]
      intro t
      have hball_meas : ∀ (x₀ : L2Z) (r : ℝ), 0 < r →
          MeasurableSet[(MeasurableSpace.generateFrom FiniteCylinders)]
            ((fun w : FbmPathSpace ↦ w t) ⁻¹' Metric.ball x₀ r) := by
        intro x₀ r hr
        have hball_eq : (fun w : FbmPathSpace ↦ w t) ⁻¹' Metric.ball x₀ r =
            ⋃ N : ℕ, ⋂ M : ℕ,
              {w : FbmPathSpace | ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                ((w t) i - x₀ i) ^ 2 < r ^ 2 - 1 / ((N : ℝ) + 1)} := by
          ext w
          simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_iUnion,
            Set.mem_iInter, Set.mem_ofPred_eq]
          have hsq_lt : ‖w t - x₀‖ < r ↔ ‖w t - x₀‖ ^ 2 < r ^ 2 :=
            ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]),
             fun h ↦ by
               have habs := sq_lt_sq.mp h
               rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr] at habs⟩
          rw [hsq_lt, norm_sq_eq_tsum_L2Z]
          have hsub_apply : ∀ i : ℤ, (w t - x₀) i = (w t) i - x₀ i := fun _ ↦ rfl
          simp_rw [hsub_apply]
          have hsumm : Summable fun i : ℤ ↦ ((w t) i - x₀ i) ^ 2 := by
            have hs := (lp.memℓp (w t - x₀)).summable (by norm_num : 0 < (2 : ENNReal).toReal)
            simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
          constructor
          · intro hlt
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r ^ 2 - ∑' i : ℤ, ((w t) i - x₀ i) ^ 2))
            refine ⟨N, fun M ↦ ?_⟩
            have hgap : 0 < r ^ 2 - ∑' i : ℤ, ((w t) i - x₀ i) ^ 2 := sub_pos.mpr hlt
            have hinv : 1 / ((N : ℝ) + 1) < r ^ 2 - ∑' i : ℤ, ((w t) i - x₀ i) ^ 2 := by
              rw [div_lt_iff₀ (by positivity)]
              have h1 : 1 < (N : ℝ) * (r ^ 2 - ∑' i : ℤ, ((w t) i - x₀ i) ^ 2) :=
                (div_lt_iff₀ hgap).mp hN
              nlinarith
            have hle := hsumm.sum_le_tsum (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun _ _ ↦ sq_nonneg _)
            linarith
          · rintro ⟨N, hN⟩
            have hhas := hsumm.hasSum
            rw [HasSum, Metric.tendsto_nhds] at hhas
            have htend : Tendsto
                (fun M : ℕ ↦ ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((w t) i - x₀ i) ^ 2)
                atTop (𝓝 (∑' i : ℤ, ((w t) i - x₀ i) ^ 2)) := by
              rw [Metric.tendsto_nhds]
              intro ε hε
              obtain ⟨F, hF⟩ := eventually_atTop.mp (hhas ε hε)
              obtain ⟨M₀, hM₀⟩ := Finset.bddAbove (F.image Int.natAbs)
              refine eventually_atTop.mpr ⟨M₀, fun M hM ↦
                hF (Finset.Icc (-(M : ℤ)) (M : ℤ)) fun i hi ↦ ?_⟩
              have habs : i.natAbs ≤ M := le_trans (hM₀ (Finset.mem_image_of_mem Int.natAbs hi)) hM
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hle : ∑' i : ℤ, ((w t) i - x₀ i) ^ 2 ≤ r ^ 2 - 1 / ((N : ℝ) + 1) :=
              le_of_tendsto' htend fun M ↦ (hN M).le
            have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
            linarith
        rw [hball_eq]
        refine MeasurableSet.iUnion (m := MeasurableSpace.generateFrom FiniteCylinders) fun N ↦
          MeasurableSet.iInter (m := MeasurableSpace.generateFrom FiniteCylinders) fun M ↦ ?_
        refine MeasurableSpace.measurableSet_generateFrom ?_
        let sM : Finset (ℝ × ℤ) := (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun i ↦ (t, i))
        let EM : Set (EuclideanSpace ℝ sM) :=
          {y | ∑ i ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).attach,
            (y.ofLp ⟨(t, i.1), Finset.mem_image_of_mem _ i.2⟩ - x₀ i.1) ^ 2 <
              r ^ 2 - 1 / ((N : ℝ) + 1)}
        refine ⟨sM, EM, ?_, ?_⟩
        · have hcont : Continuous (fun y : EuclideanSpace ℝ sM ↦
              ∑ i ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).attach,
                (y.ofLp ⟨(t, i.1), Finset.mem_image_of_mem _ i.2⟩ - x₀ i.1) ^ 2) := by
            fun_prop
          exact isOpen_lt hcont continuous_const |>.measurableSet
        · ext w
          simp only [EM, finEval, Set.mem_preimage, Set.mem_ofPred_eq]
          rw [Finset.sum_attach (Finset.Icc (-(M : ℤ)) (M : ℤ))
            (fun i ↦ ((w t) i - x₀ i) ^ 2)]
      obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq L2Z
      change @Measurable FbmPathSpace L2Z (MeasurableSpace.generateFrom FiniteCylinders)
        (MeasurableSpace.generateFrom {U : Set L2Z | IsOpen U}) (fun w ↦ w t)
      refine @measurable_generateFrom FbmPathSpace L2Z
        (MeasurableSpace.generateFrom FiniteCylinders) {U : Set L2Z | IsOpen U} (fun w ↦ w t) ?_
      intro U hU
      have hU_eq : U = ⋃ p : {p : ℕ × ℕ // Metric.ball (seq p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U},
          Metric.ball (seq p.1.1) (1 / ((p.1.2 : ℝ) + 1)) := by
        ext x
        simp only [Set.mem_iUnion, Subtype.exists]
        constructor
        · intro hx
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr_pos)
          have hmem_cl : x ∈ closure (Set.range seq) := by rw [hseq.closure_range]; trivial
          obtain ⟨_, ⟨k, rfl⟩, hz_ball⟩ :=
            Metric.mem_closure_iff.mp hmem_cl (1 / ((m : ℝ) + 1)) (by positivity)
          refine ⟨(k, m), fun y hy ↦ hr_sub ?_, ?_⟩
          · rw [Metric.mem_ball] at hy ⊢
            rw [dist_comm] at hz_ball
            calc
              dist y x ≤ dist y (seq k) + dist (seq k) x := dist_triangle _ _ _
              _ < 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_lt_add hy hz_ball
              _ < r / 2 + r / 2 := add_lt_add hm hm
              _ = r := add_halves r
          · simpa [Metric.mem_ball] using hz_ball
        · rintro ⟨p, hp_sub, hx⟩
          exact hp_sub hx
      rw [hU_eq, Set.preimage_iUnion]
      exact MeasurableSet.iUnion (m := MeasurableSpace.generateFrom FiniteCylinders) fun p ↦
        hball_meas (seq p.1.1) (1 / ((p.1.2 : ℝ) + 1)) (by positivity)
    exact fun s hs ↦ hid hs
  · rintro _ ⟨s, E, hE, rfl⟩
    exact (measurable_finEval s) hE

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

private noncomputable def coordLinComb
    (s : Finset (ℝ × ℤ)) (c : s → ℝ) (i : ℤ) (β : ℝ → ℝ) : ℝ :=
  ∑ p ∈ s.attach with p.1.2 = i, c p * β p.1.1

private lemma hasGaussianLaw_coordLinComb {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (s : Finset (ℝ × ℤ)) (c : s → ℝ) (i : ℤ) :
    HasGaussianLaw (coordLinComb s c i) (coordFbmLaw H hH0 hH1) := by
  set hK := isCovarianceKernel_twoSidedFbmCov hH0 hH1
  have hgp : IsGaussianProcess (fun r (β : ℝ → ℝ) ↦ β r) (coordFbmLaw H hH0 hH1) :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK
  have hgp_scaled : IsGaussianProcess (fun (p : s) (β : ℝ → ℝ) ↦ c p * β p.1.1)
      (coordFbmLaw H hH0 hH1) := by
    refine hgp.of_isGaussianProcess fun p ↦ ?_
    refine ⟨{p.1.1},
      c p • ContinuousLinearMap.proj (R := ℝ) (ι := ({p.1.1} : Finset ℝ))
        (φ := fun _ ↦ ℝ) ⟨p.1.1, Finset.mem_singleton_self _⟩,
      fun β ↦ ?_⟩
    simp [smul_eq_mul]
  exact hgp_scaled.hasGaussianLaw_fun_sum (I := s.attach.filter fun p : s ↦ p.1.2 = i)

private lemma integral_coordLinComb {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (s : Finset (ℝ × ℤ)) (c : s → ℝ) (i : ℤ) :
    ∫ β : ℝ → ℝ, coordLinComb s c i β ∂(coordFbmLaw H hH0 hH1) = 0 := by
  set hK := isCovarianceKernel_twoSidedFbmCov hH0 hH1
  have hgp : IsGaussianProcess (fun r (β : ℝ → ℝ) ↦ β r) (coordFbmLaw H hH0 hH1) :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK
  unfold coordLinComb
  rw [integral_sum_finset _ fun p _ ↦
    ((hgp.hasGaussianLaw_eval p.1.1).integrable.const_mul (c p))]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [integral_const_mul]
  have hmean : ∫ a : ℝ → ℝ, a p.1.1 ∂(coordFbmLaw H hH0 hH1) = 0 := by
    simp [coordFbmLaw_def]
  rw [hmean, mul_zero]

private lemma variance_coordLinComb {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (s : Finset (ℝ × ℤ)) (c : s → ℝ) (i : ℤ) :
    Var[coordLinComb s c i; coordFbmLaw H hH0 hH1] =
      ∑ p ∈ s.attach with p.1.2 = i, ∑ q ∈ s.attach with q.1.2 = i,
        c p * c q * twoSidedFbmCov H p.1.1 q.1.1 := by
  set hK := isCovarianceKernel_twoSidedFbmCov hH0 hH1
  have hgp : IsGaussianProcess (fun r (β : ℝ → ℝ) ↦ β r) (coordFbmLaw H hH0 hH1) :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK
  have hmem : ∀ p : s, MemLp (fun β : ℝ → ℝ ↦ c p * β p.1.1) 2 (coordFbmLaw H hH0 hH1) :=
    fun p ↦ (hgp.hasGaussianLaw_eval p.1.1).memLp_two.const_mul (c p)
  have hvar := variance_fun_sum' (μ := coordFbmLaw H hH0 hH1)
    (X := fun (p : s) (β : ℝ → ℝ) ↦ c p * β p.1.1)
    (s := s.attach.filter fun p : s ↦ p.1.2 = i)
    (fun p _ ↦ hmem p)
  unfold coordLinComb
  rw [hvar]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have hcov : cov[fun β : ℝ → ℝ ↦ β p.1.1, fun β : ℝ → ℝ ↦ β q.1.1; coordFbmLaw H hH0 hH1] =
      twoSidedFbmCov H p.1.1 q.1.1 :=
    covariance_eval_gaussianProcessLaw 0 (twoSidedFbmCov H) hK p.1.1 q.1.1
  rw [hcov]
  ring

private lemma charFun_coordLinComb {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (s : Finset (ℝ × ℤ)) (c : s → ℝ) (i : ℤ) :
    charFun ((coordFbmLaw H hH0 hH1).map (coordLinComb s c i)) 1 =
      Complex.exp (- (1 / 2 : ℂ) *
        ((∑ p ∈ s.attach with p.1.2 = i, ∑ q ∈ s.attach with q.1.2 = i,
          c p * c q * twoSidedFbmCov H p.1.1 q.1.1 : ℝ) : ℂ)) := by
  have hgauss := hasGaussianLaw_coordLinComb hH0 hH1 s c i
  rw [hgauss.charFun_map_eq 1]
  simp only [RCLike.inner_apply, conj_trivial, mul_one]
  rw [integral_coordLinComb hH0 hH1 s c i, variance_coordLinComb hH0 hH1 s c i]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  ring

/-- Characteristic function of any finite-dimensional projection `finEval s` under `fbmPathLaw`. -/
theorem charFun_finEval_fbmPathLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) (s : Finset (ℝ × ℤ)) (ξ : EuclideanSpace ℝ s) :
    charFun ((fbmPathLaw hH_half hH1 σ).map (finEval s)) ξ =
      Complex.exp (- (1 / 2 : ℂ) *
        ((∑ p : s, ∑ q : s, ξ.ofLp p * ξ.ofLp q *
          (if p.1.2 = q.1.2 then
            (σ p.1.2) ^ 2 * twoSidedFbmCov H p.1.1 q.1.1 else 0) : ℝ) : ℂ)) := by
  have hmeas_fe : Measurable (finEval s) := measurable_finEval s
  have hmap_eq : (fbmPathLaw hH_half hH1 σ).map (finEval s) =
      (coordProdMeasure H (by linarith) hH1).map
        (finEval s ∘ fbmContinuousMod hH_half hH1 σ) := by
    rw [fbmPathLaw_eq]
    exact Measure.map_map hmeas_fe (measurable_fbmContinuousMod hH_half hH1 σ)
  rw [hmap_eq]
  have hae_inner : ∀ᵐ η ∂(coordProdMeasure H (by linarith) hH1),
      ⟪finEval s (fbmContinuousMod hH_half hH1 σ η), ξ⟫ =
        ∑ i ∈ s.image Prod.snd,
          coordLinComb s (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) := by
    have hall : ∀ᵐ η ∂(coordProdMeasure H (by linarith) hH1),
        ∀ p : s, (fbmContinuousMod hH_half hH1 σ η p.1.1) p.1.2 = σ p.1.2 * η p.1.2 p.1.1 := by
      rw [ae_all_iff]
      intro p
      exact coord_eval_ae_eq_fbmContinuousMod hH_half hH1 σ p.1.2 p.1.1
    filter_upwards [hall] with η hη
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [finEval, WithLp.ofLp_toLp, star_trivial, dotProduct, hη]
    calc
      ∑ p ∈ (Finset.univ : Finset s), ξ.ofLp p * (σ p.1.2 * η p.1.2 p.1.1)
          = ∑ p ∈ s.attach, ξ.ofLp p * σ p.1.2 * η p.1.2 p.1.1 := by
            rw [Finset.univ_eq_attach]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
      _ = ∑ i ∈ s.image Prod.snd, ∑ p ∈ s.attach with p.1.2 = i,
            ξ.ofLp p * σ p.1.2 * η p.1.2 p.1.1 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : s ↦ p.1.2)]
          intro p _
          exact Finset.mem_image_of_mem Prod.snd p.2
      _ = ∑ i ∈ s.image Prod.snd,
            coordLinComb s (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          unfold coordLinComb
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          dsimp only
          rw [(Finset.mem_filter.mp hp).2]
  rw [charFun_apply]
  have hint_congr :
      (∫ x, Complex.exp (⟪x, ξ⟫ * Complex.I)
        ∂((coordProdMeasure H (by linarith) hH1).map
          (finEval s ∘ fbmContinuousMod hH_half hH1 σ))) =
      ∫ η, ∏ i ∈ s.image Prod.snd,
        Complex.exp ((coordLinComb s
          (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) : ℂ) * Complex.I)
        ∂(coordProdMeasure H (by linarith) hH1) := by
    rw [integral_map (hmeas_fe.comp (measurable_fbmContinuousMod hH_half hH1 σ)).aemeasurable
      (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [hae_inner] with η hη
    simp only [Function.comp_apply, hη, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hint_congr]
  let J : Finset ℤ := s.image Prod.snd
  have hindepJ : iIndepFun
      (fun (j : J) (η : ℤ → ℝ → ℝ) ↦ Complex.exp ((coordLinComb s
        (fun p ↦ ξ.ofLp p * σ p.1.2) j.1 (η j.1) : ℂ) * Complex.I))
      (Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1) :=
    (iIndepFun_infinitePi
      (P := fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1)
      (X := fun i (β : ℝ → ℝ) ↦ Complex.exp ((coordLinComb s
        (fun p ↦ ξ.ofLp p * σ p.1.2) i β : ℂ) * Complex.I))
      (fun i ↦ by unfold coordLinComb; fun_prop)).precomp Subtype.val_injective
  have hint_prod :
      (∫ η, ∏ i ∈ J, Complex.exp ((coordLinComb s
        (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) : ℂ) * Complex.I)
        ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1)) =
      ∏ i ∈ J, ∫ η, Complex.exp ((coordLinComb s
        (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) : ℂ) * Complex.I)
        ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1) := by
    have hattach := hindepJ.integral_fun_prod_eq_prod_integral
      (fun j ↦ (by unfold coordLinComb; fun_prop : Measurable _).aestronglyMeasurable)
    have hL : (∫ η, ∏ i ∈ J, Complex.exp ((coordLinComb s
          (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) : ℂ) * Complex.I)
          ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1)) =
        ∫ η, ∏ j : J, Complex.exp ((coordLinComb s
          (fun p ↦ ξ.ofLp p * σ p.1.2) j.1 (η j.1) : ℂ) * Complex.I)
          ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1) := by
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only
      rw [← Finset.prod_attach J (fun i ↦ Complex.exp
        ((coordLinComb s (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) : ℂ) * Complex.I))]
      rw [← Finset.univ_eq_attach]
    have hR : (∏ j : J, ∫ η, Complex.exp ((coordLinComb s
          (fun p ↦ ξ.ofLp p * σ p.1.2) j.1 (η j.1) : ℂ) * Complex.I)
          ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1)) =
        ∏ i ∈ J, ∫ η, Complex.exp ((coordLinComb s
          (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) : ℂ) * Complex.I)
          ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1) := by
      rw [Finset.univ_eq_attach]
      exact Finset.prod_attach J (fun i ↦ ∫ η, Complex.exp
        ((coordLinComb s (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) : ℂ) * Complex.I)
        ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1))
    exact hL.trans (hattach.trans hR)
  change ∫ η, ∏ i ∈ J, _
      ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1) = _
  rw [hint_prod]
  have hfac : ∀ i ∈ J,
      (∫ η, Complex.exp ((coordLinComb s
        (fun p ↦ ξ.ofLp p * σ p.1.2) i (η i) : ℂ) * Complex.I)
        ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1)) =
      charFun ((coordFbmLaw H (by linarith) hH1).map
        (coordLinComb s (fun p ↦ ξ.ofLp p * σ p.1.2) i)) 1 := by
    intro i _
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1) i
    have hmeas_lc : Measurable
        (coordLinComb s (fun p ↦ ξ.ofLp p * σ p.1.2) i) := by
      unfold coordLinComb; fun_prop
    have hexp_meas : Measurable (fun β : ℝ → ℝ ↦ Complex.exp ((coordLinComb s
        (fun p ↦ ξ.ofLp p * σ p.1.2) i β : ℂ) * Complex.I)) := by
      unfold coordLinComb; fun_prop
    rw [charFun_apply_real, integral_map hmeas_lc.aemeasurable (by fun_prop)]
    have h1 : (∫ η, Complex.exp ((coordLinComb s
          (fun p ↦ ξ.ofLp p * σ p.1.2) i (Function.eval i η) : ℂ) * Complex.I)
          ∂(Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1)) =
        ∫ β, Complex.exp ((coordLinComb s
          (fun p ↦ ξ.ofLp p * σ p.1.2) i β : ℂ) * Complex.I)
          ∂((Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H (by linarith) hH1).map
            (Function.eval i)) :=
      (integral_map (f := fun β : ℝ → ℝ ↦ Complex.exp ((coordLinComb s
        (fun p ↦ ξ.ofLp p * σ p.1.2) i β : ℂ) * Complex.I))
        hmp.aemeasurable hexp_meas.aestronglyMeasurable).symm
    rw [hmp.map_eq] at h1
    simpa [one_mul] using h1
  rw [Finset.prod_congr rfl hfac]
  simp_rw [charFun_coordLinComb]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  norm_cast
  have hinner : ∀ i ∈ J,
      (∑ p ∈ s.attach with p.1.2 = i, ∑ q ∈ s.attach with q.1.2 = i,
        (ξ.ofLp p * σ p.1.2) * (ξ.ofLp q * σ q.1.2) * twoSidedFbmCov H p.1.1 q.1.1) =
      ∑ p ∈ s.attach with p.1.2 = i, ∑ q ∈ s.attach,
        ξ.ofLp p * ξ.ofLp q *
          (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 * twoSidedFbmCov H p.1.1 q.1.1 else 0) := by
    intro i _
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpi : p.1.2 = i := (Finset.mem_filter.mp hp).2
    have hite : ∀ q ∈ s.attach,
        ξ.ofLp p * ξ.ofLp q *
          (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 * twoSidedFbmCov H p.1.1 q.1.1 else 0) =
        if q.1.2 = i then
          (ξ.ofLp p * σ p.1.2) * (ξ.ofLp q * σ q.1.2) * twoSidedFbmCov H p.1.1 q.1.1
        else 0 := by
      intro q _
      by_cases hq : q.1.2 = i
      · simp only [hpi, hq, ↓reduceIte]
        ring
      · have hpq : p.1.2 ≠ q.1.2 := by rw [hpi]; exact Ne.symm hq
        simp [hq, hpq]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
  rw [Finset.sum_congr rfl hinner,
    Finset.sum_fiberwise_of_maps_to (g := fun p : s ↦ p.1.2)
      (fun p _ ↦ Finset.mem_image_of_mem Prod.snd p.2)]
  simp only [Finset.univ_eq_attach]

lemma twoSidedFbmCov_shift_sub_add {H : ℝ} (hH0 : 0 < H) (u v t : ℝ) :
    twoSidedFbmCov H (u + t) (v + t) - twoSidedFbmCov H (u + t) t -
      twoSidedFbmCov H t (v + t) + twoSidedFbmCov H t t = twoSidedFbmCov H u v := by
  simp only [twoSidedFbmCov_apply, add_sub_add_right_eq_sub, add_sub_cancel_right,
    sub_add_cancel_right, abs_neg, sub_self, abs_zero,
    Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne')]
  ring

private noncomputable def shiftAugSet (t : ℝ) (s : Finset (ℝ × ℤ)) : Finset (ℝ × ℤ) := by
  classical
  exact s.image (fun p ↦ (p.1 + t, p.2)) ∪ s.image (fun p ↦ (t, p.2))

private lemma mem_shiftAugSet_left {t : ℝ} {s : Finset (ℝ × ℤ)} {p : ℝ × ℤ} (hp : p ∈ s) :
    (p.1 + t, p.2) ∈ shiftAugSet t s := by
  classical
  unfold shiftAugSet
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)

private lemma mem_shiftAugSet_right {t : ℝ} {s : Finset (ℝ × ℤ)} {p : ℝ × ℤ} (hp : p ∈ s) :
    (t, p.2) ∈ shiftAugSet t s := by
  classical
  unfold shiftAugSet
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)

private noncomputable def shiftDiffMap (t : ℝ) (s : Finset (ℝ × ℤ)) :
    EuclideanSpace ℝ (shiftAugSet t s) → EuclideanSpace ℝ s :=
  fun x ↦ WithLp.toLp 2 (fun p : s ↦
    x.ofLp ⟨(p.1.1 + t, p.1.2), mem_shiftAugSet_left p.2⟩ -
      x.ofLp ⟨(t, p.1.2), mem_shiftAugSet_right p.2⟩)

private lemma map_finEval_wienerShift_eq {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) (t : ℝ) (s : Finset (ℝ × ℤ)) :
    (fbmPathLaw hH_half hH1 σ).map (finEval s ∘ wienerShift t) =
      (fbmPathLaw hH_half hH1 σ).map (finEval s) := by
  classical
  have : IsProbabilityMeasure ((fbmPathLaw hH_half hH1 σ).map (finEval s ∘ wienerShift t)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_finEval s).comp (measurable_wienerShift t)).aemeasurable).mpr
      (instIsProbabilityMeasureFbmPathLaw hH_half hH1 σ)
  have : IsProbabilityMeasure ((fbmPathLaw hH_half hH1 σ).map (finEval s)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_finEval s).aemeasurable).mpr
      (instIsProbabilityMeasureFbmPathLaw hH_half hH1 σ)
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  let s' : Finset (ℝ × ℤ) := shiftAugSet t s
  have hL_comp : ∀ w : FbmPathSpace,
      finEval s (wienerShift t w) = shiftDiffMap t s (finEval s' w) := by
    intro w
    ext p
    simp [finEval, wienerShift_apply, shiftDiffMap, s']
  let η : EuclideanSpace ℝ s' := WithLp.toLp 2 (fun r : s' ↦
    (∑ p : s with (p.1.1 + t, p.1.2) = r.1, ξ.ofLp p) -
    (∑ p : s with (t, p.1.2) = r.1, ξ.ofLp p))
  have hadj : ∀ x : EuclideanSpace ℝ s', ⟪shiftDiffMap t s x, ξ⟫ = ⟪x, η⟫ := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ p : s, ξ.ofLp p * (shiftDiffMap t s x).ofLp p = ∑ r : s', η.ofLp r * x.ofLp r
    dsimp only [shiftDiffMap, η]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_filter]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single ⟨(p.1.1 + t, p.1.2), mem_shiftAugSet_left p.2⟩]
      · simp
      · intro r _ hr
        have hne : ((p.1.1 + t, p.1.2) : ℝ × ℤ) ≠ r.1 := fun h ↦ hr (Subtype.ext h.symm)
        simp [hne]
      · intro hm; exfalso; exact hm (Finset.mem_univ _)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single ⟨(t, p.1.2), mem_shiftAugSet_right p.2⟩]
      · simp
      · intro r _ hr
        have hne : ((t, p.1.2) : ℝ × ℤ) ≠ r.1 := fun h ↦ hr (Subtype.ext h.symm)
        simp [hne]
      · intro hm; exfalso; exact hm (Finset.mem_univ _)
  have hcf_eq : charFun ((fbmPathLaw hH_half hH1 σ).map (finEval s ∘ wienerShift t)) ξ =
      charFun ((fbmPathLaw hH_half hH1 σ).map (finEval s')) η := by
    rw [charFun_apply, charFun_apply]
    rw [integral_map ((measurable_finEval s).comp (measurable_wienerShift t)).aemeasurable
        (by fun_prop),
      integral_map (measurable_finEval s').aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    simp only [Function.comp_apply, hL_comp w]
    rw [hadj]
  rw [hcf_eq, charFun_finEval_fbmPathLaw hH_half hH1 σ s' η,
    charFun_finEval_fbmPathLaw hH_half hH1 σ s ξ]
  congr 2
  norm_cast
  have hsplit_r : ∀ (g : (ℝ × ℤ) → ℝ),
      (∑ r : s', η.ofLp r * g r.1) =
      ∑ p : s, ξ.ofLp p * (g (p.1.1 + t, p.1.2) - g (t, p.1.2)) := by
    intro g
    dsimp only [η]
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_filter]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single ⟨(p.1.1 + t, p.1.2), mem_shiftAugSet_left p.2⟩]
      · simp
      · intro r _ hr
        have hne : ((p.1.1 + t, p.1.2) : ℝ × ℤ) ≠ r.1 := fun h ↦ hr (Subtype.ext h.symm)
        simp [hne]
      · intro hm; exfalso; exact hm (Finset.mem_univ _)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single ⟨(t, p.1.2), mem_shiftAugSet_right p.2⟩]
      · simp
      · intro r _ hr
        have hne : ((t, p.1.2) : ℝ × ℤ) ≠ r.1 := fun h ↦ hr (Subtype.ext h.symm)
        simp [hne]
      · intro hm; exfalso; exact hm (Finset.mem_univ _)
  have hbilinear (K : (ℝ × ℤ) → (ℝ × ℤ) → ℝ) :
      (∑ r₁ : s', ∑ r₂ : s', η.ofLp r₁ * η.ofLp r₂ * K r₁.1 r₂.1) =
      ∑ p : s, ∑ q : s, ξ.ofLp p * ξ.ofLp q *
        (K (p.1.1 + t, p.1.2) (q.1.1 + t, q.1.2) -
         K (p.1.1 + t, p.1.2) (t, q.1.2) -
         K (t, p.1.2) (q.1.1 + t, q.1.2) +
         K (t, p.1.2) (t, q.1.2)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hsplit_r (fun a ↦ ∑ r₂ : s', η.ofLp r₂ * K a r₂.1)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    rw [hsplit_r (fun b ↦ K (p.1.1 + t, p.1.2) b), hsplit_r (fun b ↦ K (t, p.1.2) b),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hbilinear (fun a b ↦ if a.2 = b.2 then (σ a.2) ^ 2 * twoSidedFbmCov H a.1 b.1 else 0)]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only
  split_ifs with hpq
  · rw [← twoSidedFbmCov_shift_sub_add (by linarith : 0 < H) p.1.1 q.1.1 t]
    ring
  · simp

/-- Stationarity of `fbmPathLaw` under `wienerShift t`. -/
theorem measurePreserving_wienerShift {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) (t : ℝ) :
    MeasurePreserving (wienerShift t) (fbmPathLaw hH_half hH1 σ) (fbmPathLaw hH_half hH1 σ) := by
  refine ⟨measurable_wienerShift t, ?_⟩
  refine MeasureTheory.ext_of_generate_finite FiniteCylinders generateFrom_finiteCylinders
    isSetRing_finiteCylinders.isSetSemiring.isPiSystem ?_ (by simp)
  rintro _ ⟨s, E, hE, rfl⟩
  have heq := congrArg (fun μ ↦ μ E) (map_finEval_wienerShift_eq hH_half hH1 σ t s)
  rw [Measure.map_apply ((measurable_finEval s).comp (measurable_wienerShift t)) hE,
    Measure.map_apply (measurable_finEval s) hE, Set.preimage_comp] at heq
  rw [Measure.map_apply (measurable_wienerShift t) (measurable_finEval s hE)]
  exact heq

/-- `(FbmPathSpace, ℱ, ℙ, θ)` is a metric dynamical system. -/
theorem isMetricDynamicalSystem_wienerShift {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) :
    IsMetricDynamicalSystem (fbmPathLaw hH_half hH1 σ) wienerShift where
  isProbabilityMeasure := instIsProbabilityMeasureFbmPathLaw hH_half hH1 σ
  measurable_uncurry := measurable_wienerShift_uncurry
  map_zero ω := congrFun wienerShift_zero ω
  map_add t s ω := congrFun (wienerShift_add t s) ω
  measurePreserving := measurePreserving_wienerShift hH_half hH1 σ

end Stationarity

end Papers.arxiv_1408_6128
