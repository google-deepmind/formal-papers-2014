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

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.ContinuousMapZero
public import Papers.arxiv_1408_6128.LatticeOperators
public import Papers.arxiv_1408_6128.RandomDynamicalSystem

import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Two-Sided Fractional Brownian Covariance and Canonical Path Space

This module sets up the topological/measurable canonical path space and the two-sided fractional
Brownian covariance kernel and coordinate product measure from Section 3 of Gu (2013/2014)
(`arXiv:1408.6128v1`, lines 264–305):

1. Canonical path space `FbmPathSpace := C(ℝ, L2Z)₀` equipped with scoped `SeparableSpace`,
   `SecondCountableTopology`, and Borel `MeasurableSpace` instances and coordinate evaluation rules.
2. Two-sided fBm covariance kernel
   `twoSidedFbmCov H s t = (|s|^{2H} + |t|^{2H} - |t - s|^{2H}) / 2`,
   proven positive semidefinite for `0 < H ≤ 1` by shifting finite index subsets to `[0, ∞)` and
   applying `ProbabilityTheory.isCovarianceKernel_fbmCov`.
3. One-dimensional two-sided fBm law `coordFbmLaw H := gaussianProcessLaw 0 (twoSidedFbmCov H)`
   and independent coordinate product measure `coordProdMeasure H := Measure.infinitePi (fun _ : ℤ ↦
   coordFbmLaw H)` on `ℤ → ℝ → ℝ`.

## Main declarations

* `Papers.«arxiv-1408.6128».FbmPathSpace`: canonical path space `C(ℝ, L2Z)₀`.
* `Papers.«arxiv-1408.6128».twoSidedFbmCov`,
  `Papers.«arxiv-1408.6128».isCovarianceKernel_twoSidedFbmCov`: two-sided fBm covariance kernel
  and its positive semidefiniteness for `0 < H ≤ 1`.
* `Papers.«arxiv-1408.6128».coordFbmLaw`,
  `Papers.«arxiv-1408.6128».coordProdMeasure`: coordinate fBm law and independent product measure.

## Source correspondence

* Section 3 (`fBm_RA12.tex`, lines 264–305): `FbmPathSpace`, `twoSidedFbmCov`, `coordFbmLaw`,
  `coordProdMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero RealInnerProductSpace

/-! ### Second-countability and Borel structure of `L2Z` and `C(ℝ, L2Z)₀` -/

section PathSpaceTopology

/-- Canonical path space `C₀(ℝ, ℓ²(ℤ, ℝ))` of continuous `ℓ²`-valued paths vanishing at `0`. -/
abbrev FbmPathSpace : Type := C(ℝ, L2Z)₀

/-- `L2Z := lp (fun _ : ℤ ↦ ℝ) 2` is separable via rational finite combinations of basis vectors. -/
scoped instance instSeparableSpaceL2Z : TopologicalSpace.SeparableSpace L2Z := by
  let denseFn : (ℤ →₀ ℚ) → L2Z := fun c ↦ c.sum fun i q ↦ (q : ℝ) • basisVec i
  let _ : TopologicalSpace (ℤ →₀ ℚ) := ⊥
  have : DiscreteTopology (ℤ →₀ ℚ) := discreteTopology_bot _
  have hdense : DenseRange denseFn := by
    rw [denseRange_iff_closure_range]
    ext x
    simp only [Set.mem_univ, iff_true, _root_.mem_closure_iff]
    intro U hU hxU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    have hhas : HasSum (fun i : ℤ ↦ lp.single 2 i (x i)) x :=
      lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top x
    rw [HasSum, Metric.tendsto_nhds] at hhas
    obtain ⟨s, hs⟩ := eventually_atTop.mp (hhas (ε / 2) (half_pos hε))
    let δ : ℝ := (ε / 2) / ((s.card : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hrat : ∀ i : ℤ, ∃ q : ℚ, |x i - (q : ℝ)| < δ := fun i ↦ by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (x i) hδ)
      refine ⟨q, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith
    choose q hq using hrat
    let c : ℤ →₀ ℚ := Finsupp.onFinset s (fun i ↦ if i ∈ s then q i else 0) fun i hi ↦ by
      by_contra hns; simp [hns] at hi
    have hsingle : ∀ i : ℤ, lp.single 2 i (x i) = x i • basisVec i := fun i ↦ by
      ext j; simp [basisVec_def, lp.coeFn_smul, lp.coeFn_single, Pi.single_apply]
    have hc_eq : denseFn c = ∑ i ∈ s, (q i : ℝ) • basisVec i := by
      dsimp [denseFn]
      rw [Finsupp.sum, Finset.sum_subset (Finsupp.support_onFinset_subset) fun i _ hni ↦ by
        rw [Finsupp.notMem_support_iff.mp hni, Rat.cast_zero, zero_smul]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hi]
    have hdiff1 : dist (∑ i ∈ s, (q i : ℝ) • basisVec i) (∑ i ∈ s, x i • basisVec i) < ε / 2 := by
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      calc
        ‖∑ i ∈ s, ((q i : ℝ) • basisVec i - x i • basisVec i)‖
            ≤ ∑ i ∈ s, ‖(q i : ℝ) • basisVec i - x i • basisVec i‖ := norm_sum_le _ _
        _ = ∑ i ∈ s, |((q i : ℝ) - x i)| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← sub_smul, norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs]
        _ ≤ ∑ _i ∈ s, δ := Finset.sum_le_sum fun i _ ↦ (abs_sub_comm (q i : ℝ) (x i) ▸ (hq i).le)
        _ = (s.card : ℝ) * δ := by simp
        _ < ε / 2 := by
            dsimp [δ]
            have hcard : (s.card : ℝ) / ((s.card : ℝ) + 1) < 1 := by
              rw [div_lt_one (by positivity)]; linarith
            rw [mul_div_assoc', mul_comm (s.card : ℝ), mul_div_assoc]
            nlinarith [half_pos hε]
    have hdiff2 : dist (∑ i ∈ s, x i • basisVec i) x < ε / 2 := by
      simpa [hsingle] using hs s le_rfl
    refine ⟨denseFn c, hball ?_, mem_range_self c⟩
    rw [hc_eq, Metric.mem_ball]
    calc
      dist (∑ i ∈ s, (q i : ℝ) • basisVec i) x
          ≤ dist (∑ i ∈ s, (q i : ℝ) • basisVec i) (∑ i ∈ s, x i • basisVec i) +
            dist (∑ i ∈ s, x i • basisVec i) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff1 hdiff2
      _ = ε := add_halves ε
  exact hdense.separableSpace continuous_of_discreteTopology

/-- Scoped second-countable topology on `L2Z := lp (fun _ : ℤ ↦ ℝ) 2`. -/
scoped instance instSecondCountableTopologyL2Z : SecondCountableTopology L2Z :=
  UniformSpace.secondCountable_of_separable L2Z

/-- Scoped Borel measurable space on `L2Z`. -/
@[instance_reducible, scoped instance]
noncomputable def instMeasurableSpaceL2Z : MeasurableSpace L2Z := borel L2Z

/-- Scoped Borel-space witness for `L2Z`. -/
scoped instance instBorelSpaceL2Z : BorelSpace L2Z := ⟨rfl⟩

/-- Scoped second-countable topology on `FbmPathSpace := C(ℝ, L2Z)₀`. -/
scoped instance instSecondCountableTopologyFbmPathSpace : SecondCountableTopology FbmPathSpace :=
  ContinuousMapZero.isEmbedding_toContinuousMap.secondCountableTopology

/-- Scoped Borel measurable space on `FbmPathSpace`. -/
@[instance_reducible, scoped instance]
noncomputable def instMeasurableSpaceFbmPathSpace : MeasurableSpace FbmPathSpace :=
  borel FbmPathSpace

/-- Scoped Borel-space witness for `FbmPathSpace`. -/
scoped instance instBorelSpaceFbmPathSpace : BorelSpace FbmPathSpace := ⟨rfl⟩

/-- Coordinate evaluation `ω ↦ ω t` on `FbmPathSpace` is continuous. -/
@[scoped fun_prop]
lemma continuous_eval_FbmPathSpace (t : ℝ) : Continuous (fun ω : FbmPathSpace ↦ ω t) :=
  continuous_eval_const t

/-- Coordinate evaluation `ω ↦ ω t` on `FbmPathSpace` is Borel measurable. -/
@[scoped fun_prop]
lemma measurable_eval_FbmPathSpace (t : ℝ) : Measurable (fun ω : FbmPathSpace ↦ ω t) :=
  (continuous_eval_FbmPathSpace t).measurable

/-- Single-site evaluation `ω ↦ ω t i` on `FbmPathSpace` is Borel measurable. -/
@[scoped fun_prop]
lemma measurable_coord_FbmPathSpace (t : ℝ) (i : ℤ) :
    Measurable (fun ω : FbmPathSpace ↦ ω t i) := by
  have hcomp : Continuous (fun x : L2Z ↦ x i) :=
    (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i).continuous
  exact hcomp.measurable.comp (measurable_eval_FbmPathSpace t)

lemma continuous_of_continuous_toContinuousMap {α : Type*} [TopologicalSpace α]
    {f : α → FbmPathSpace} (hf : Continuous fun a ↦ (f a : C(ℝ, L2Z))) : Continuous f :=
  ContinuousMapZero.isEmbedding_toContinuousMap.continuous_iff.mpr hf

lemma measurable_FbmPathSpace_iff_eval {α : Type*} [MeasurableSpace α] {g : α → FbmPathSpace} :
    Measurable g ↔ ∀ t : ℝ, Measurable fun a ↦ g a t := by
  constructor
  · intro hg t
    exact (measurable_eval_FbmPathSpace t).comp hg
  · intro h
    have hme : MeasurableEmbedding (ContinuousMapZero.toContinuousMap : FbmPathSpace → C(ℝ, L2Z)) :=
      ContinuousMapZero.isClosedEmbedding_toContinuousMap.measurableEmbedding
    rw [← hme.measurable_comp_iff]
    exact ContinuousMap.measurable_iff_eval.mpr h

end PathSpaceTopology

/-! ### Two-sided fractional Brownian covariance kernel and product process -/

section TwoSidedFbmCov

/-- Two-sided fractional Brownian covariance kernel on `ℝ`:
`K_H(s, t) = (|s|^{2H} + |t|^{2H} - |t - s|^{2H}) / 2`. -/
noncomputable def twoSidedFbmCov (H s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H))

lemma twoSidedFbmCov_apply (H s t : ℝ) :
    twoSidedFbmCov H s t = (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) :=
  rfl

lemma twoSidedFbmCov_symm (H s t : ℝ) : twoSidedFbmCov H s t = twoSidedFbmCov H t s := by
  simp only [twoSidedFbmCov_apply, abs_sub_comm]
  ring

@[simp]
lemma twoSidedFbmCov_self {H : ℝ} (hH : H ≠ 0) (t : ℝ) :
    twoSidedFbmCov H t t = |t| ^ (2 * H) := by
  rw [twoSidedFbmCov_apply, sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH)]
  ring

@[simp]
lemma twoSidedFbmCov_zero_left {H : ℝ} (hH : H ≠ 0) (t : ℝ) :
    twoSidedFbmCov H 0 t = 0 := by
  rw [twoSidedFbmCov_apply, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH), sub_zero]
  ring

@[simp]
lemma twoSidedFbmCov_zero_right {H : ℝ} (hH : H ≠ 0) (s : ℝ) :
    twoSidedFbmCov H s 0 = 0 := by
  rw [twoSidedFbmCov_symm, twoSidedFbmCov_zero_left hH]

lemma fbmCov_shift_sub_add {H : ℝ} (hH0 : H ≠ 0) {a u v : ℝ} (ha0 : a ≤ 0) (hau : a ≤ u)
    (hav : a ≤ v) :
    fbmCov H ⟨u - a, sub_nonneg.mpr hau⟩ ⟨v - a, sub_nonneg.mpr hav⟩ -
        fbmCov H ⟨u - a, sub_nonneg.mpr hau⟩ ⟨0 - a, sub_nonneg.mpr ha0⟩ -
        fbmCov H ⟨0 - a, sub_nonneg.mpr ha0⟩ ⟨v - a, sub_nonneg.mpr hav⟩ +
        fbmCov H ⟨0 - a, sub_nonneg.mpr ha0⟩ ⟨0 - a, sub_nonneg.mpr ha0⟩ =
      twoSidedFbmCov H u v := by
  simp only [twoSidedFbmCov_apply]
  change (1 / 2 : ℝ) * ((u - a) ^ (2 * H) + (v - a) ^ (2 * H) - |(v - a) - (u - a)| ^ (2 * H)) -
      (1 / 2 : ℝ) * ((u - a) ^ (2 * H) + (0 - a) ^ (2 * H) - |(0 - a) - (u - a)| ^ (2 * H)) -
      (1 / 2 : ℝ) * ((0 - a) ^ (2 * H) + (v - a) ^ (2 * H) - |(v - a) - (0 - a)| ^ (2 * H)) +
      (1 / 2 : ℝ) * ((0 - a) ^ (2 * H) + (0 - a) ^ (2 * H) - |(0 - a) - (0 - a)| ^ (2 * H)) =
    (1 / 2 : ℝ) * (|u| ^ (2 * H) + |v| ^ (2 * H) - |v - u| ^ (2 * H))
  have h1 : |(0 - a) - (u - a)| = |u| := by
    rw [show (0 - a) - (u - a) = -u by ring, abs_neg]
  have h2 : |(v - a) - (0 - a)| = |v| := by
    rw [show (v - a) - (0 - a) = v by ring]
  have h3 : |(v - a) - (u - a)| = |v - u| := by
    rw [show (v - a) - (u - a) = v - u by ring]
  rw [h1, h2, h3, sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH0)]
  ring

/-- Positive semidefiniteness of `twoSidedFbmCov H` on all of `ℝ` for `0 < H ≤ 1`, obtained by
shifting any finite subset `I : Finset ℝ` to `[0, ∞)` relative to `a := min (insert 0 I).min 0` and
reducing to `isCovarianceKernel_fbmCov`. -/
theorem isCovarianceKernel_twoSidedFbmCov {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsCovarianceKernel (twoSidedFbmCov H) := by
  intro I
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      simpa only [Matrix.of_apply, star_trivial] using twoSidedFbmCov_symm H j.1 i.1) fun c ↦ ?_
  let J : Finset ℝ := insert 0 I
  have hJ_ne : J.Nonempty := Finset.insert_nonempty 0 I
  let a : ℝ := J.min' hJ_ne
  have ha_le : ∀ x ∈ I, a ≤ x := fun x hx ↦ Finset.min'_le J x (Finset.mem_insert_of_mem hx)
  have ha0 : a ≤ 0 := Finset.min'_le J 0 (Finset.mem_insert_self 0 I)
  let shift (x : ℝ) (hx : a ≤ x) : ℝ≥0 := ⟨x - a, sub_nonneg.mpr hx⟩
  let z0 : ℝ≥0 := shift 0 ha0
  let S : Finset ℝ≥0 := insert z0 (I.attach.image fun x ↦ shift x.1 (ha_le x.1 x.2))
  have hS := isCovarianceKernel_fbmCov hH0 hH1 S
  let v : S → ℝ := fun s ↦
    (∑ i : I with shift i.1 (ha_le i.1 i.2) = s.1, c i) -
      if s.1 = z0 then ∑ i : I, c i else 0
  have hv := hS.dotProduct_mulVec_nonneg v
  have hs_z0 : z0 ∈ S := Finset.mem_insert_self z0 _
  have hs_mem : ∀ i : I, shift i.1 (ha_le i.1 i.2) ∈ S := fun i ↦
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_attach I i, rfl⟩)
  have hsum_v : ∀ (g : S → ℝ),
      (∑ s : S, v s * g s) =
        ∑ i : I, c i * (g ⟨shift i.1 (ha_le i.1 i.2), hs_mem i⟩ - g ⟨z0, hs_z0⟩) := by
    intro g
    simp only [v, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    have h1 : (∑ s : S, (∑ i : I with shift i.1 (ha_le i.1 i.2) = s.1, c i) * g s) =
        ∑ i : I, c i * g ⟨shift i.1 (ha_le i.1 i.2), hs_mem i⟩ := by
      simp_rw [Finset.sum_mul]
      have hcomm :
          (∑ x : S, ∑ i ∈ Finset.univ.filter (fun i : I ↦ shift i.1 (ha_le i.1 i.2) = x.1),
            c i * g x) =
          ∑ i : I, ∑ x ∈ Finset.univ.filter (fun x : S ↦ shift i.1 (ha_le i.1 i.2) = x.1),
            c i * g x := by
        simp_rw [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_eq_single ⟨shift i.1 (ha_le i.1 i.2), hs_mem i⟩]
      · simp
      · intro s _ hne
        have hns : shift i.1 (ha_le i.1 i.2) ≠ s.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hns]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have h2 : (∑ s : S, if s.1 = z0 then (∑ i : I, c i) * g s else 0) =
        ∑ i : I, c i * g ⟨z0, hs_z0⟩ := by
      rw [Finset.sum_eq_single ⟨z0, hs_z0⟩]
      · simp [Finset.sum_mul]
      · intro s _ hne
        have hns : s.1 ≠ z0 := fun h ↦ hne (Subtype.ext h)
        simp [hns]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hid :
      star v ⬝ᵥ Matrix.mulVec (Matrix.of fun s t : S ↦ fbmCov H s.1 t.1) v =
        star c ⬝ᵥ Matrix.mulVec (Matrix.of fun i j : I ↦ twoSidedFbmCov H i.1 j.1) c := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    have hL : (∑ s : S, v s * ∑ t : S, fbmCov H s.1 t.1 * v t) =
        ∑ i : I, c i * ∑ j : I, c j *
          (fbmCov H (shift i.1 (ha_le i.1 i.2)) (shift j.1 (ha_le j.1 j.2)) -
            fbmCov H (shift i.1 (ha_le i.1 i.2)) z0 -
            fbmCov H z0 (shift j.1 (ha_le j.1 j.2)) + fbmCov H z0 z0) := by
      rw [hsum_v (fun s ↦ ∑ t : S, fbmCov H s.1 t.1 * v t)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ∀ x : S, (∑ t : S, fbmCov H x.1 t.1 * v t) =
          ∑ j : I, c j * (fbmCov H x.1 (shift j.1 (ha_le j.1 j.2)) - fbmCov H x.1 z0) :=
        fun x ↦ by
          rw [show (∑ t : S, fbmCov H x.1 t.1 * v t) = ∑ t : S, v t * fbmCov H x.1 t.1 from
            Finset.sum_congr rfl fun t _ ↦ mul_comm _ _]
          exact hsum_v (fun t ↦ fbmCov H x.1 t.1)
      rw [hinner ⟨shift i.1 (ha_le i.1 i.2), hs_mem i⟩, hinner ⟨z0, hs_z0⟩,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hL]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcov := fbmCov_shift_sub_add hH0.ne' ha0 (ha_le i.1 i.2) (ha_le j.1 j.2)
    rw [hcov]; ring
  simpa only [hid] using hv

/-- One-dimensional centered two-sided fBm law on `ℝ → ℝ` with covariance `twoSidedFbmCov H`. -/
noncomputable def coordFbmLaw (H : ℝ) (hH0 : 0 < H) (hH1 : H ≤ 1) : Measure (ℝ → ℝ) :=
  gaussianProcessLaw (0 : ℝ → ℝ) (twoSidedFbmCov H) (isCovarianceKernel_twoSidedFbmCov hH0 hH1)

lemma coordFbmLaw_def (H : ℝ) (hH0 : 0 < H) (hH1 : H ≤ 1) :
    coordFbmLaw H hH0 hH1 =
      gaussianProcessLaw (0 : ℝ → ℝ) (twoSidedFbmCov H)
        (isCovarianceKernel_twoSidedFbmCov hH0 hH1) := rfl

instance instIsProbabilityMeasureCoordFbmLaw {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsProbabilityMeasure (coordFbmLaw H hH0 hH1) := by
  dsimp [coordFbmLaw]
  infer_instance

/-- Infinite product measure of i.i.d. coordinate two-sided fBms on `ℤ → ℝ → ℝ`. -/
noncomputable def coordProdMeasure (H : ℝ) (hH0 : 0 < H) (hH1 : H ≤ 1) : Measure (ℤ → ℝ → ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ coordFbmLaw H hH0 hH1

instance instIsProbabilityMeasureCoordProdMeasure {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsProbabilityMeasure (coordProdMeasure H hH0 hH1) := by
  dsimp [coordProdMeasure]
  infer_instance

end TwoSidedFbmCov

end Papers.arxiv_1408_6128



