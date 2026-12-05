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

public import Papers.arxiv_1408_6128.FbmStationarity
public import PaperLib.Analysis.LectureErgodicTransformations.Mixing

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Strong Mixing and Ergodicity of Two-Sided Fractional Brownian Motion

This module proves that for Hurst parameter `1 / 2 < H < 1`, every nontrivial Wiener shift
`θ_t` (`t ≠ 0`) on `(FbmPathSpace, ℱ, ℙ)` is strongly mixing and ergodic, establishing that
`(FbmPathSpace, ℱ, ℙ, θ)` is an ergodic metric dynamical system (`arXiv:1408.6128v1`, Section 3,
lines 305–307):

* `Papers.«arxiv-1408.6128».tendsto_fbmCov_increment_shift_atTop`: asymptotic covariance decay
  `Cov(β^H(s + n t) - β^H(n t), β^H(r)) → 0` as `n → ∞` for `1 / 2 < H < 1` and `t ≠ 0`.
* `Papers.«arxiv-1408.6128».isStronglyMixing_wienerShift`: strong mixing of `wienerShift t` via
  Lévy continuity (`ProbabilityMeasure.tendsto_of_tendsto_charFun`), the Portmanteau theorem on
  zero-free open coordinate boxes, and `IsStronglyMixing.of_generateFrom_isSetSemiring`.
* `Papers.«arxiv-1408.6128».ergodic_wienerShift`,
  `Papers.«arxiv-1408.6128».isErgodicMDS_wienerShift`: ergodicity of `(FbmPathSpace, ℱ, ℙ, θ)`.

## Source correspondence

* Section 3 (`fBm_RA12.tex`, lines 305–307): `tendsto_fbmCov_increment_shift_atTop`,
  `isStronglyMixing_wienerShift`, `ergodic_wienerShift`, `isErgodicMDS_wienerShift`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero RealInnerProductSpace Papers.arxiv_1408_6128

/-! ### Strong mixing and ergodicity of `(FbmPathSpace, ℱ, ℙ, θ)` for `1 / 2 < H < 1` -/

section Ergodicity

private lemma rpow_sub_rpow_le_mvt {α a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hα : α ≤ 0) :
    |a ^ α - b ^ α| ≤ |α| * m ^ (α - 1) * |a - b| := by
  let u₁ := min a b
  let u₂ := max a b
  have hu₁_ge : m ≤ u₁ := le_min ha hb
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hm hu₁_ge
  have hderiv : ∀ y ∈ Icc u₁ u₂,
      HasDerivWithinAt (fun z : ℝ ↦ z ^ α) (α * y ^ (α - 1)) (Icc u₁ u₂) y :=
    fun y hy ↦ (Real.hasDerivAt_rpow_const
      (Or.inl (lt_of_lt_of_le hu₁_pos hy.1).ne')).hasDerivWithinAt
  have hnorm_deriv : ∀ y ∈ Icc u₁ u₂,
      ‖α * y ^ (α - 1)‖ ≤ |α| * m ^ (α - 1) := by
    intro y hy
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (le_trans hm.le (le_trans hu₁_ge hy.1)) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hm (le_trans hu₁_ge hy.1) (by linarith)) (abs_nonneg _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hnorm_deriv (convex_Icc u₁ u₂) (left_mem_Icc.mpr min_le_max)
    (right_mem_Icc.mpr min_le_max)
  rcases le_total a b with hle | hge
  · have hmin : u₁ = a := min_eq_left hle
    have hmax : u₂ = b := max_eq_right hle
    rw [hmin, hmax, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (b ^ α),
      abs_sub_comm b a] at hmvt
    exact hmvt
  · have hmin : u₁ = b := min_eq_right hge
    have hmax : u₂ = a := max_eq_left hge
    rw [hmin, hmax, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt

private lemma twoSidedFbmCov_neg (H s r : ℝ) :
    twoSidedFbmCov H (-s) (-r) = twoSidedFbmCov H s r := by
  simp only [twoSidedFbmCov_apply, abs_neg]
  have hsub : |-r - -s| = |r - s| := by
    have : -r - -s = -(r - s) := by ring
    rw [this, abs_neg]
  rw [hsub]

private lemma fbmCov_increment_shift_bound_pos {H : ℝ} (hH_half : 1 / 2 < H) (hH_lt : H < 1)
    {r u v M : ℝ} (hM : 0 < M) (hu : M + |r| ≤ u) (hv : M + |r| ≤ v) :
    |twoSidedFbmCov H u r - twoSidedFbmCov H v r| ≤
      H * (2 * H - 1) * M ^ (2 * H - 2) * |r| * |u - v| := by
  let ψ : ℝ → ℝ := fun z ↦ z ^ (2 * H) - (z - r) ^ (2 * H)
  let ψ' : ℝ → ℝ := fun z ↦ (2 * H) * (z ^ (2 * H - 1) - (z - r) ^ (2 * H - 1))
  let a := min u v
  let b := max u v
  have ha_ge : M + |r| ≤ a := le_min hu hv
  have hderiv : ∀ z ∈ Icc a b, HasDerivWithinAt ψ (ψ' z) (Icc a b) z := by
    intro z hz
    have hz_ge : M + |r| ≤ z := le_trans ha_ge hz.1
    have hz_pos : 0 < z := by linarith [abs_nonneg r]
    have hzr_pos : 0 < z - r := by linarith [le_abs_self r]
    have hd1 : HasDerivAt (fun w : ℝ ↦ w ^ (2 * H)) ((2 * H) * z ^ (2 * H - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')
    have hd2 : HasDerivAt (fun w : ℝ ↦ (w - r) ^ (2 * H))
        ((2 * H) * (z - r) ^ (2 * H - 1)) z := by
      have hsub : HasDerivAt (fun w : ℝ ↦ w - r) 1 z := (hasDerivAt_id z).sub_const r
      have hc := (Real.hasDerivAt_rpow_const (p := 2 * H) (Or.inl hzr_pos.ne')).comp z hsub
      rw [mul_one] at hc
      exact hc
    have hsubd := hd1.sub hd2
    have hval : (2 * H) * z ^ (2 * H - 1) - (2 * H) * (z - r) ^ (2 * H - 1) = ψ' z := by
      dsimp [ψ']; ring
    rw [hval] at hsubd
    exact hsubd.hasDerivWithinAt
  have hnorm_deriv : ∀ z ∈ Icc a b,
      ‖ψ' z‖ ≤ (2 * H) * (2 * H - 1) * M ^ (2 * H - 2) * |r| := by
    intro z hz
    have hz_ge : M + |r| ≤ z := le_trans ha_ge hz.1
    have hzr_ge : M ≤ z - r := by linarith [le_abs_self r]
    have hz_geM : M ≤ z := by linarith [abs_nonneg r]
    have hzr_pos : 0 < z - r := by linarith
    have hz_pos : 0 < z := by linarith
    let u₁ := min z (z - r)
    let u₂ := max z (z - r)
    have hu₁_ge : M ≤ u₁ := le_min hz_geM hzr_ge
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hM hu₁_ge
    have hd_rpow : ∀ y ∈ Icc u₁ u₂, HasDerivWithinAt (fun w : ℝ ↦ w ^ (2 * H - 1))
        ((2 * H - 1) * y ^ (2 * H - 2)) (Icc u₁ u₂) y := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hu₁_pos hy.1
      have hd := (Real.hasDerivAt_rpow_const (p := 2 * H - 1) (Or.inl hy_pos.ne')).hasDerivWithinAt
        (s := Icc u₁ u₂)
      rwa [show (2 * H - 1 - 1 : ℝ) = 2 * H - 2 by ring] at hd
    have hnd_rpow : ∀ y ∈ Icc u₁ u₂,
        ‖(2 * H - 1) * y ^ (2 * H - 2)‖ ≤ (2 * H - 1) * M ^ (2 * H - 2) := by
      intro y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 2 * H - 1),
        abs_of_nonneg (Real.rpow_nonneg (le_trans hM.le (le_trans hu₁_ge hy.1)) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hM (le_trans hu₁_ge hy.1) (by linarith)) (by linarith)
    have hmvt_raw := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hd_rpow hnd_rpow (convex_Icc u₁ u₂) (left_mem_Icc.mpr min_le_max)
      (right_mem_Icc.mpr min_le_max)
    have hmvt1 : |z ^ (2 * H - 1) - (z - r) ^ (2 * H - 1)| ≤
        (2 * H - 1) * M ^ (2 * H - 2) * |r| := by
      rcases le_total z (z - r) with hle | hge
      · have hmin : u₁ = z := min_eq_left hle
        have hmax : u₂ = z - r := max_eq_right hle
        rw [hmin, hmax, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_sub_comm ((z - r) ^ (2 * H - 1)), show z - r - z = -r by ring, abs_neg] at hmvt_raw
        exact hmvt_raw
      · have hmin : u₁ = z - r := min_eq_right hge
        have hmax : u₂ = z := max_eq_left hge
        rw [hmin, hmax, Real.norm_eq_abs, Real.norm_eq_abs,
          show z - (z - r) = r by ring] at hmvt_raw
        exact hmvt_raw
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < 2 * H)]
    calc
      (2 * H) * |z ^ (2 * H - 1) - (z - r) ^ (2 * H - 1)|
          ≤ (2 * H) * ((2 * H - 1) * M ^ (2 * H - 2) * |r|) :=
            mul_le_mul_of_nonneg_left hmvt1 (by linarith)
      _ = (2 * H) * (2 * H - 1) * M ^ (2 * H - 2) * |r| := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hnorm_deriv (convex_Icc a b) (left_mem_Icc.mpr min_le_max)
    (right_mem_Icc.mpr min_le_max)
  have hψ_diff : |ψ u - ψ v| ≤ (2 * H) * (2 * H - 1) * M ^ (2 * H - 2) * |r| * |u - v| := by
    rcases le_total u v with hle | hge
    · have hmin : a = u := min_eq_left hle
      have hmax : b = v := max_eq_right hle
      rw [hmin, hmax, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (ψ v),
        abs_sub_comm v u] at hmvt
      exact hmvt
    · have hmin : a = v := min_eq_right hge
      have hmax : b = u := max_eq_left hge
      rw [hmin, hmax, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact hmvt
  have hu_pos : 0 ≤ u := by linarith [abs_nonneg r]
  have hur_pos : 0 ≤ u - r := by linarith [le_abs_self r]
  have hv_pos : 0 ≤ v := by linarith [abs_nonneg r]
  have hvr_pos : 0 ≤ v - r := by linarith [le_abs_self r]
  have hcov_eq : twoSidedFbmCov H u r - twoSidedFbmCov H v r = (1 / 2 : ℝ) * (ψ u - ψ v) := by
    simp only [twoSidedFbmCov_apply, ψ, abs_sub_comm r u, abs_sub_comm r v,
      abs_of_nonneg hu_pos, abs_of_nonneg hur_pos, abs_of_nonneg hv_pos, abs_of_nonneg hvr_pos]
    ring
  rw [hcov_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    (1 / 2 : ℝ) * |ψ u - ψ v|
        ≤ (1 / 2 : ℝ) * ((2 * H) * (2 * H - 1) * M ^ (2 * H - 2) * |r| * |u - v|) :=
          mul_le_mul_of_nonneg_left hψ_diff (by norm_num)
    _ = H * (2 * H - 1) * M ^ (2 * H - 2) * |r| * |u - v| := by ring

/-- Asymptotic decorrelation of shifted fBm increments for `1 / 2 < H < 1`:
`Cov(β^H(s + n t) - β^H(n t), β^H(r)) → 0` as `n → ∞` whenever `t ≠ 0`. -/
theorem tendsto_fbmCov_increment_shift_atTop {H : ℝ} (hH_half : 1 / 2 < H) (hH_lt : H < 1)
    (s r t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun n : ℕ ↦
      twoSidedFbmCov H (s + (n : ℝ) * t) r - twoSidedFbmCov H ((n : ℝ) * t) r)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases eq_or_ne r 0 with rfl | hr
  · have hr0 : ∀ x : ℝ, twoSidedFbmCov H x 0 = 0 := fun x ↦ by
      rw [twoSidedFbmCov_apply, abs_zero, zero_sub, abs_neg,
        Real.zero_rpow (by linarith : 2 * H ≠ 0)]
      ring
    exact ⟨0, fun n _ ↦ by simpa [hr0] using hε⟩
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨0, fun n _ ↦ by simpa using hε⟩
  let C : ℝ := H * (2 * H - 1) * |r| * |s|
  have hC : 0 < C := by
    have h2H1 : 0 < 2 * H - 1 := by linarith
    positivity
  have htend_rpow : Tendsto (fun M : ℝ ↦ C * M ^ (2 * H - 2)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * H - 2))).const_mul C
    simpa [neg_sub] using h0
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend_rpow ε hε
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B : ℝ := M + |s| + |r| + 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / |t|)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_gt : M + |s| + |r| + 1 < (n : ℝ) * |t| := by
    have h1 : B < (N₀ : ℝ) * |t| := (div_lt_iff₀ (abs_pos.mpr ht)).mp hN₀
    have h2 : (N₀ : ℝ) * |t| ≤ (n : ℝ) * |t| :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (abs_nonneg t)
    dsimp [B] at h1
    linarith
  have hsmall := hM₀ M (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  rw [Real.dist_eq, sub_zero]
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have habs_t : |t| = -t := abs_of_neg ht_neg
    rw [habs_t] at hn_gt
    have hu : M + |-r| ≤ -(s + (n : ℝ) * t) := by
      rw [abs_neg]; linarith [le_abs_self s]
    have hv : M + |-r| ≤ -((n : ℝ) * t) := by
      rw [abs_neg]; linarith [abs_nonneg s]
    have hneg_eq : twoSidedFbmCov H (s + (n : ℝ) * t) r - twoSidedFbmCov H ((n : ℝ) * t) r =
        twoSidedFbmCov H (-(s + (n : ℝ) * t)) (-r) - twoSidedFbmCov H (-((n : ℝ) * t)) (-r) := by
      rw [twoSidedFbmCov_neg, twoSidedFbmCov_neg]
    rw [hneg_eq]
    have hb := fbmCov_increment_shift_bound_pos hH_half hH_lt hM_pos hu hv
    rw [abs_neg, show -(s + (n : ℝ) * t) - -((n : ℝ) * t) = -s by ring, abs_neg] at hb
    calc
      |twoSidedFbmCov H (-(s + (n : ℝ) * t)) (-r) - twoSidedFbmCov H (-((n : ℝ) * t)) (-r)|
          ≤ H * (2 * H - 1) * M ^ (2 * H - 2) * |r| * |s| := hb
      _ = C * M ^ (2 * H - 2) := by dsimp [C]; ring
      _ < ε := hsmall
  · have habs_t : |t| = t := abs_of_pos ht_pos
    rw [habs_t] at hn_gt
    have hu : M + |r| ≤ s + (n : ℝ) * t := by linarith [neg_le_abs s]
    have hv : M + |r| ≤ (n : ℝ) * t := by linarith [abs_nonneg s]
    have hb := fbmCov_increment_shift_bound_pos hH_half hH_lt hM_pos hu hv
    rw [show s + (n : ℝ) * t - (n : ℝ) * t = s by ring] at hb
    calc
      |twoSidedFbmCov H (s + (n : ℝ) * t) r - twoSidedFbmCov H ((n : ℝ) * t) r|
          ≤ H * (2 * H - 1) * M ^ (2 * H - 2) * |r| * |s| := hb
      _ = C * M ^ (2 * H - 2) := by dsimp [C]; ring
      _ < ε := hsmall

private noncomputable def finEvalSum {sA sB : Finset (ℝ × ℤ)} (n : ℕ) (t : ℝ)
    (w : FbmPathSpace) : EuclideanSpace ℝ (sA ⊕ sB) :=
  WithLp.toLp 2 (Sum.elim
    (fun p : sA ↦ (wienerShift ((n : ℝ) * t) w p.1.1) p.1.2)
    (fun q : sB ↦ (w q.1.1) q.1.2))

private lemma measurable_finEvalSum {sA sB : Finset (ℝ × ℤ)} (n : ℕ) (t : ℝ) :
    Measurable (finEvalSum (sA := sA) (sB := sB) n t) := by
  unfold finEvalSum
  refine (WithLp.measurable_toLp 2 _).comp ?_
  rw [measurable_pi_iff]
  rintro (p | q)
  · exact (measurable_coord_FbmPathSpace p.1.1 p.1.2).comp (measurable_wienerShift ((n : ℝ) * t))
  · exact measurable_coord_FbmPathSpace q.1.1 q.1.2

private def openBoxZeroFree {ι : Type*} : Set (Set (EuclideanSpace ℝ ι)) :=
  {U | ∃ (a b : ι → ℝ), (∀ k, a k ≠ 0 ∧ b k ≠ 0) ∧
    U = {x : EuclideanSpace ℝ ι | ∀ k, x.ofLp k ∈ Ioo (a k) (b k)}}

private lemma isPiSystem_openBoxZeroFree {ι : Type*} :
    IsPiSystem (openBoxZeroFree (ι := ι)) := by
  rintro _ ⟨a₁, b₁, h₁, rfl⟩ _ ⟨a₂, b₂, h₂, rfl⟩ _
  refine ⟨fun k ↦ max (a₁ k) (a₂ k), fun k ↦ min (b₁ k) (b₂ k), fun k ↦ ?_, ?_⟩
  · dsimp only
    constructor
    · rcases le_total (a₁ k) (a₂ k) with h | h
      · rw [max_eq_right h]; exact (h₂ k).1
      · rw [max_eq_left h]; exact (h₁ k).1
    · rcases le_total (b₁ k) (b₂ k) with h | h
      · rw [min_eq_left h]; exact (h₁ k).2
      · rw [min_eq_right h]; exact (h₂ k).2
  · ext x
    simp [Set.mem_Ioo, max_lt_iff, lt_min_iff]
    grind

private lemma generateFrom_openBoxZeroFree {ι : Type*} [Finite ι] :
    (inferInstance : MeasurableSpace (EuclideanSpace ℝ ι)) =
      MeasurableSpace.generateFrom (openBoxZeroFree (ι := ι)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · intro S hS
    have hofLp : @Measurable (EuclideanSpace ℝ ι) (ι → ℝ)
        (MeasurableSpace.generateFrom (openBoxZeroFree (ι := ι))) inferInstance
        (WithLp.ofLp (p := 2)) := by
      rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine @measurable_generateFrom (EuclideanSpace ℝ ι) (ι → ℝ)
        (MeasurableSpace.generateFrom (openBoxZeroFree (ι := ι))) _ _ ?_
      rintro _ ⟨k, E, hE, rfl⟩
      have : Nonempty ι := ⟨k⟩
      have hgen_R : (inferInstance : MeasurableSpace ℝ) =
          MeasurableSpace.generateFrom
            {I : Set ℝ | ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ I = Ioo a b} := by
        refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
        · rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Ioo_rat]
          refine MeasurableSpace.generateFrom_le ?_
          intro s hs
          simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
          rcases hs with ⟨qa, qb, hqab, rfl⟩
          let a : ℝ := qa
          let b : ℝ := qb
          have hab : a < b := Rat.cast_lt.mpr hqab
          let δ : ℝ := (b - a) / 3
          have hδ : 0 < δ := by dsimp [δ]; linarith
          let an : ℕ → ℝ := fun n ↦
            if a + δ / ((n : ℝ) + 1) = 0 then a + δ / (2 * ((n : ℝ) + 1))
            else a + δ / ((n : ℝ) + 1)
          let bn : ℕ → ℝ := fun n ↦
            if b - δ / ((n : ℝ) + 1) = 0 then b - δ / (2 * ((n : ℝ) + 1))
            else b - δ / ((n : ℝ) + 1)
          have hhalf_lt : ∀ n : ℕ, δ / (2 * ((n : ℝ) + 1)) < δ / ((n : ℝ) + 1) := fun n ↦
            div_lt_div_of_pos_left hδ (by positivity) (by linarith)
          have han_ne : ∀ n, an n ≠ 0 := by
            intro n; dsimp [an]; split_ifs with h0
            · linarith [hhalf_lt n]
            · exact h0
          have hbn_ne : ∀ n, bn n ≠ 0 := by
            intro n; dsimp [bn]; split_ifs with h0
            · linarith [hhalf_lt n]
            · exact h0
          have hunion : Ioo a b = ⋃ n : ℕ, Ioo (an n) (bn n) := by
            ext z
            simp only [Set.mem_Ioo, Set.mem_iUnion]
            constructor
            · rintro ⟨hza, hzb⟩
              obtain ⟨n, hn⟩ := exists_nat_gt (δ / min (z - a) (b - z))
              have hm_pos : 0 < min (z - a) (b - z) := lt_min (by linarith) (by linarith)
              have hstep : δ / ((n : ℝ) + 1) < min (z - a) (b - z) := by
                rw [div_lt_iff₀ (by positivity)]
                have h1 : δ < (n : ℝ) * min (z - a) (b - z) := (div_lt_iff₀ hm_pos).mp hn
                nlinarith
              have hstep1 : δ / ((n : ℝ) + 1) < z - a := (lt_min_iff.mp hstep).1
              have hstep2 : δ / ((n : ℝ) + 1) < b - z := (lt_min_iff.mp hstep).2
              refine ⟨n, ?_, ?_⟩
              · dsimp [an]; split_ifs <;> linarith [hhalf_lt n]
              · dsimp [bn]; split_ifs <;> linarith [hhalf_lt n]
            · rintro ⟨n, hza, hzb⟩
              have han_gt : a < an n := by
                dsimp [an]; split_ifs <;> linarith [
                  show (0 : ℝ) < δ / ((n : ℝ) + 1) by positivity,
                  show (0 : ℝ) < δ / (2 * ((n : ℝ) + 1)) by positivity]
              have hbn_lt : bn n < b := by
                dsimp [bn]; split_ifs <;> linarith [
                  show (0 : ℝ) < δ / ((n : ℝ) + 1) by positivity,
                  show (0 : ℝ) < δ / (2 * ((n : ℝ) + 1)) by positivity]
              exact ⟨lt_trans han_gt hza, lt_trans hzb hbn_lt⟩
          let S_gen : Set (Set ℝ) := {I : Set ℝ | ∃ c d : ℝ, c ≠ 0 ∧ d ≠ 0 ∧ I = Ioo c d}
          let mR := MeasurableSpace.generateFrom S_gen
          change MeasurableSet[mR] (Ioo a b)
          rw [hunion]
          exact @MeasurableSet.iUnion ℝ ℕ mR _ (fun n ↦ Ioo (an n) (bn n)) fun n ↦
            MeasurableSpace.measurableSet_generateFrom (s := S_gen)
              ⟨an n, bn n, han_ne n, hbn_ne n, rfl⟩
        · rintro _ ⟨a, b, _, _, rfl⟩
          exact isOpen_Ioo.measurableSet
      have hproj : @Measurable (EuclideanSpace ℝ ι) ℝ
          (MeasurableSpace.generateFrom (openBoxZeroFree (ι := ι))) inferInstance
          (fun x : EuclideanSpace ℝ ι ↦ x.ofLp k) := by
        rw [hgen_R]
        refine @measurable_generateFrom (EuclideanSpace ℝ ι) ℝ
          (MeasurableSpace.generateFrom (openBoxZeroFree (ι := ι))) _ _ ?_
        rintro _ ⟨a₀, b₀, ha₀, hb₀, rfl⟩
        have hrepr : (fun x : EuclideanSpace ℝ ι ↦ x.ofLp k) ⁻¹' Ioo a₀ b₀ =
            ⋃ M : ℕ, {x : EuclideanSpace ℝ ι | ∀ j : ι,
              x.ofLp j ∈ Ioo (if j = k then a₀ else -((M : ℝ) + 1))
                (if j = k then b₀ else ((M : ℝ) + 1))} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_iUnion, mem_ofPred_eq]
          constructor
          · intro hxk
            obtain ⟨M, hM⟩ := exists_nat_gt (Finset.sup' Finset.univ Finset.univ_nonempty
              fun j : ι ↦ |x.ofLp j|)
            refine ⟨M, fun j ↦ ?_⟩
            by_cases hjk : j = k
            · subst hjk; simpa using hxk
            · simp only [hjk, ↓reduceIte]
              have hle : |x.ofLp j| ≤ Finset.sup' Finset.univ Finset.univ_nonempty
                  fun j : ι ↦ |x.ofLp j| :=
                Finset.le_sup' (fun j : ι ↦ |x.ofLp j|) (Finset.mem_univ j)
              have habs_lt : |x.ofLp j| < (M : ℝ) + 1 := by linarith
              exact abs_lt.mp habs_lt
          · rintro ⟨M, hM⟩
            simpa using hM k
        rw [hrepr]
        refine MeasurableSet.iUnion fun M ↦ MeasurableSpace.measurableSet_generateFrom ?_
        refine ⟨fun j ↦ if j = k then a₀ else -((M : ℝ) + 1),
          fun j ↦ if j = k then b₀ else ((M : ℝ) + 1), fun j ↦ ?_, rfl⟩
        by_cases hjk : j = k
        · subst hjk; simp [ha₀, hb₀]
        · simp only [hjk, ↓reduceIte]
          constructor <;> linarith
      exact hproj hE
    have hcomp : @Measurable (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
        (MeasurableSpace.generateFrom (openBoxZeroFree (ι := ι))) inferInstance
        (WithLp.toLp 2 ∘ WithLp.ofLp (p := 2)) :=
      (WithLp.measurable_toLp 2 _).comp hofLp
    exact hcomp hS
  · rintro _ ⟨a, b, _, _, rfl⟩
    have hopen : IsOpen {x : EuclideanSpace ℝ ι | ∀ k, x.ofLp k ∈ Ioo (a k) (b k)} := by
      have heq : {x : EuclideanSpace ℝ ι | ∀ k, x.ofLp k ∈ Ioo (a k) (b k)} =
          ⋂ k : ι, {x : EuclideanSpace ℝ ι | x.ofLp k ∈ Ioo (a k) (b k)} := by
        ext x; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun k ↦
        isOpen_Ioo.preimage ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))
    exact hopen.measurableSet

private lemma tendsto_finEvalSum_box {H : ℝ} (hH_half : 1 / 2 < H) (hH_lt : H < 1)
    (σ : L2Z) {t : ℝ} (ht : t ≠ 0) (sA sB : Finset (ℝ × ℤ))
    {a b : sA → ℝ} (hab : ∀ p, a p ≠ 0 ∧ b p ≠ 0)
    {c d : sB → ℝ} (hcd : ∀ q, c q ≠ 0 ∧ d q ≠ 0) :
    let P := fbmPathLaw hH_half hH_lt.le σ
    let UA : Set (EuclideanSpace ℝ sA) := {x | ∀ p, x.ofLp p ∈ Ioo (a p) (b p)}
    let UB : Set (EuclideanSpace ℝ sB) := {y | ∀ q, y.ofLp q ∈ Ioo (c q) (d q)}
    Tendsto (fun n : ℕ ↦
      P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' UB)))
      atTop (𝓝 (P.real (finEval sA ⁻¹' UA) * P.real (finEval sB ⁻¹' UB))) := by
  intro P UA UB
  let toSum : EuclideanSpace ℝ sA × EuclideanSpace ℝ sB ≃ₜ EuclideanSpace ℝ (sA ⊕ sB) :=
    { toFun := fun xy ↦ WithLp.toLp 2 (Sum.elim xy.1.ofLp xy.2.ofLp)
      invFun := fun z ↦
        (WithLp.toLp 2 (fun p : sA ↦ z.ofLp (Sum.inl p)),
         WithLp.toLp 2 (fun q : sB ↦ z.ofLp (Sum.inr q)))
      left_inv := fun ⟨x, y⟩ ↦ by ext p <;> rfl
      right_inv := fun z ↦ by ext (p | q) <;> rfl
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 _).comp ?_
        rw [continuous_pi_iff]
        rintro (p | q)
        · exact (continuous_apply p).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
        · exact (continuous_apply q).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
      continuous_invFun := by
        refine Continuous.prodMk ?_ ?_
        · refine (PiLp.continuous_toLp 2 _).comp ?_
          rw [continuous_pi_iff]
          intro p
          exact (continuous_apply (Sum.inl p)).comp (PiLp.continuous_ofLp 2 _)
        · refine (PiLp.continuous_toLp 2 _).comp ?_
          rw [continuous_pi_iff]
          intro q
          exact (continuous_apply (Sum.inr q)).comp (PiLp.continuous_ofLp 2 _) }
  let μA : Measure (EuclideanSpace ℝ sA) := P.map (finEval sA)
  let μB : Measure (EuclideanSpace ℝ sB) := P.map (finEval sB)
  have : IsProbabilityMeasure μA :=
    (Measure.isProbabilityMeasure_map_iff (measurable_finEval sA).aemeasurable).mpr
      (instIsProbabilityMeasureFbmPathLaw hH_half hH_lt.le σ)
  have : IsProbabilityMeasure μB :=
    (Measure.isProbabilityMeasure_map_iff (measurable_finEval sB).aemeasurable).mpr
      (instIsProbabilityMeasureFbmPathLaw hH_half hH_lt.le σ)
  let μinf : Measure (EuclideanSpace ℝ (sA ⊕ sB)) := (μA.prod μB).map toSum
  have : IsProbabilityMeasure μinf :=
    (Measure.isProbabilityMeasure_map_iff toSum.measurable.aemeasurable).mpr inferInstance
  let μn : ℕ → Measure (EuclideanSpace ℝ (sA ⊕ sB)) := fun n ↦ P.map (finEvalSum n t)
  have : ∀ n, IsProbabilityMeasure (μn n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_finEvalSum n t).aemeasurable).mpr
      (instIsProbabilityMeasureFbmPathLaw hH_half hH_lt.le σ)
  have hcf_conv : ∀ ζ : EuclideanSpace ℝ (sA ⊕ sB),
      Tendsto (fun n : ℕ ↦ charFun (μn n) ζ) atTop (𝓝 (charFun μinf ζ)) := by
    intro ζ
    let ξA : EuclideanSpace ℝ sA := WithLp.toLp 2 (fun p ↦ ζ.ofLp (Sum.inl p))
    let ξB : EuclideanSpace ℝ sB := WithLp.toLp 2 (fun q ↦ ζ.ofLp (Sum.inr q))
    have hinf_cf : charFun μinf ζ = charFun μA ξA * charFun μB ξB := by
      rw [charFun_apply, charFun_apply, charFun_apply,
        integral_map toSum.measurable.aemeasurable (by fun_prop)]
      have hinner : ∀ xy : EuclideanSpace ℝ sA × EuclideanSpace ℝ sB,
          ⟪toSum xy, ζ⟫ = ⟪xy.1, ξA⟫ + ⟪xy.2, ξB⟫ := by
        intro ⟨x, y⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct]
        change (∑ k : sA ⊕ sB, ζ.ofLp k * Sum.elim x.ofLp y.ofLp k) =
          (∑ p : sA, ζ.ofLp (Sum.inl p) * x.ofLp p) + (∑ q : sB, ζ.ofLp (Sum.inr q) * y.ofLp q)
        exact Fintype.sum_sum_type _
      simp_rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [MeasureTheory.integral_prod_mul (f := fun x ↦ Complex.exp (⟪x, ξA⟫ * Complex.I))
        (g := fun y ↦ Complex.exp (⟪y, ξB⟫ * Complex.I))]
    rw [hinf_cf, charFun_finEval_fbmPathLaw hH_half hH_lt.le σ sA ξA,
      charFun_finEval_fbmPathLaw hH_half hH_lt.le σ sB ξB, ← Complex.exp_add]
    have hcf_n : ∀ n : ℕ, charFun (μn n) ζ =
        Complex.exp (- (1 / 2 : ℂ) *
          (((∑ p : sA, ∑ p' : sA, ξA.ofLp p * ξA.ofLp p' *
              (if p.1.2 = p'.1.2 then (σ p.1.2) ^ 2 * twoSidedFbmCov H p.1.1 p'.1.1 else 0)) +
            (∑ q : sB, ∑ q' : sB, ξB.ofLp q * ξB.ofLp q' *
              (if q.1.2 = q'.1.2 then (σ q.1.2) ^ 2 * twoSidedFbmCov H q.1.1 q'.1.1 else 0)) +
            2 * ∑ p : sA, ∑ q : sB, ξA.ofLp p * ξB.ofLp q *
              (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 *
                (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
                 twoSidedFbmCov H ((n : ℝ) * t) q.1.1) else 0) : ℝ) : ℂ)) := by
      intro n
      classical
      let sn : Finset (ℝ × ℤ) :=
        sA.image (fun p ↦ (p.1 + (n : ℝ) * t, p.2)) ∪
        sA.image (fun p ↦ ((n : ℝ) * t, p.2)) ∪ sB
      let ηn : EuclideanSpace ℝ sn := WithLp.toLp 2 (fun r : sn ↦
        (∑ p : sA with (p.1.1 + (n : ℝ) * t, p.1.2) = r.1, ξA.ofLp p) -
        (∑ p : sA with ((n : ℝ) * t, p.1.2) = r.1, ξA.ofLp p) +
        (∑ q : sB with q.1 = r.1, ξB.ofLp q))
      have hinner_n : ∀ w : FbmPathSpace, ⟪finEvalSum n t w, ζ⟫ = ⟪finEval sn w, ηn⟫ := by
        intro w
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        change (∑ k : sA ⊕ sB, ζ.ofLp k *
          Sum.elim (fun p : sA ↦ (wienerShift ((n : ℝ) * t) w p.1.1) p.1.2)
            (fun q : sB ↦ (w q.1.1) q.1.2) k) =
          ∑ r : sn,
            ((∑ p : sA with (p.1.1 + (n : ℝ) * t, p.1.2) = r.1, ζ.ofLp (Sum.inl p)) -
             (∑ p : sA with ((n : ℝ) * t, p.1.2) = r.1, ζ.ofLp (Sum.inl p)) +
             (∑ q : sB with q.1 = r.1, ζ.ofLp (Sum.inr q))) * ((w r.1.1) r.1.2)
        rw [Fintype.sum_sum_type]
        have hlhs : ∀ p : sA,
            ζ.ofLp (Sum.inl p) *
              Sum.elim (fun p : sA ↦ (wienerShift ((n : ℝ) * t) w p.1.1) p.1.2)
                (fun q : sB ↦ (w q.1.1) q.1.2) (Sum.inl p) =
            ζ.ofLp (Sum.inl p) * ((w (p.1.1 + (n : ℝ) * t)) p.1.2) -
            ζ.ofLp (Sum.inl p) * ((w ((n : ℝ) * t)) p.1.2) := fun p ↦ by
          dsimp only [Sum.elim_inl]
          rw [wienerShift_apply]
          exact mul_sub _ _ _
        have hrhs_q : ∀ q : sB,
            ζ.ofLp (Sum.inr q) *
              Sum.elim (fun p : sA ↦ (wienerShift ((n : ℝ) * t) w p.1.1) p.1.2)
                (fun q : sB ↦ (w q.1.1) q.1.2) (Sum.inr q) =
            ζ.ofLp (Sum.inr q) * ((w q.1.1) q.1.2) := fun _ ↦ rfl
        simp_rw [hlhs, hrhs_q, Finset.sum_sub_distrib, add_mul, sub_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
        congr 1
        · congr 1
          · have hs1 : ∀ p : sA, ζ.ofLp (Sum.inl p) * ((w (p.1.1 + (n : ℝ) * t)) p.1.2) =
                ∑ r : sn with (p.1.1 + (n : ℝ) * t, p.1.2) = r.1,
                  ζ.ofLp (Sum.inl p) * ((w r.1.1) r.1.2) := by
              intro p
              symm
              refine Finset.sum_eq_single (⟨(p.1.1 + (n : ℝ) * t, p.1.2),
                Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ p.2))⟩ : sn) ?_ ?_
              · intro r hr hne
                exfalso; apply hne; ext1; exact (Finset.mem_filter.mp hr).2.symm
              · intro hm
                exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            simp_rw [hs1, Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : (p.1.1 + (n : ℝ) * t, p.1.2) = r.1 <;> simp [hp]
          · have hs2 : ∀ p : sA, ζ.ofLp (Sum.inl p) * ((w ((n : ℝ) * t)) p.1.2) =
                ∑ r : sn with ((n : ℝ) * t, p.1.2) = r.1,
                  ζ.ofLp (Sum.inl p) * ((w r.1.1) r.1.2) := by
              intro p
              symm
              refine Finset.sum_eq_single (⟨((n : ℝ) * t, p.1.2),
                Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ p.2))⟩ : sn) ?_ ?_
              · intro r hr hne
                exfalso; apply hne; ext1; exact (Finset.mem_filter.mp hr).2.symm
              · intro hm
                exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            simp_rw [hs2, Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : ((n : ℝ) * t, p.1.2) = r.1 <;> simp [hp]
        · have hs3 : ∀ q : sB, ζ.ofLp (Sum.inr q) * ((w q.1.1) q.1.2) =
              ∑ r : sn with q.1 = r.1, ζ.ofLp (Sum.inr q) * ((w r.1.1) r.1.2) := by
            intro q
            symm
            refine Finset.sum_eq_single (⟨q.1, Finset.mem_union_right _ q.2⟩ : sn) ?_ ?_
            · intro r hr hne
              exfalso; apply hne; ext1; exact (Finset.mem_filter.mp hr).2.symm
            · intro hm
              exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          simp_rw [hs3, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hq : q.1 = r.1 <;> simp [hq]
      have hcf_sn : charFun (μn n) ζ = charFun (P.map (finEval sn)) ηn := by
        rw [charFun_apply, charFun_apply,
          integral_map (measurable_finEvalSum n t).aemeasurable (by fun_prop),
          integral_map (measurable_finEval sn).aemeasurable (by fun_prop)]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        dsimp only
        rw [hinner_n w]
      rw [hcf_sn, charFun_finEval_fbmPathLaw hH_half hH_lt.le σ sn ηn]
      congr 2
      norm_cast
      let K : (ℝ × ℤ) → (ℝ × ℤ) → ℝ :=
        fun a b ↦ if a.2 = b.2 then (σ a.2) ^ 2 * twoSidedFbmCov H a.1 b.1 else 0
      have hK_symm : ∀ a b, K a b = K b a := by
        intro a b; dsimp only [K]
        split_ifs with h1 h2 h2
        · rw [h1, twoSidedFbmCov_symm]
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · rfl
      have hsplit_sn : ∀ g : (ℝ × ℤ) → ℝ,
          (∑ r : sn, ηn.ofLp r * g r.1) =
          (∑ p : sA, ξA.ofLp p * (g (p.1.1 + (n : ℝ) * t, p.1.2) - g ((n : ℝ) * t, p.1.2))) +
          ∑ q : sB, ξB.ofLp q * g q.1 := by
        intro g
        dsimp only [ηn]
        simp_rw [add_mul, sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_mul, Finset.sum_filter]
        congr 1
        · congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_eq_single ⟨(p.1.1 + (n : ℝ) * t, p.1.2),
              Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem _ p.2))⟩]
            · simp only [↓reduceIte]
            · intro r _ hr
              have hne : ((p.1.1 + (n : ℝ) * t, p.1.2) : ℝ × ℤ) ≠ r.1 :=
                fun h ↦ hr (Subtype.ext h.symm)
              simp only [hne, ↓reduceIte]
            · intro hm; exfalso; exact hm (Finset.mem_univ _)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_eq_single ⟨((n : ℝ) * t, p.1.2),
              Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem _ p.2))⟩]
            · simp only [↓reduceIte]
            · intro r _ hr
              have hne : (((n : ℝ) * t, p.1.2) : ℝ × ℤ) ≠ r.1 :=
                fun h ↦ hr (Subtype.ext h.symm)
              simp only [hne, ↓reduceIte]
            · intro hm; exfalso; exact hm (Finset.mem_univ _)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_eq_single ⟨q.1, Finset.mem_union_right _ q.2⟩]
          · simp only [↓reduceIte]
          · intro r _ hr
            have hne : (q.1 : ℝ × ℤ) ≠ r.1 := fun h ↦ hr (Subtype.ext h.symm)
            simp only [hne, ↓reduceIte]
          · intro hm; exfalso; exact hm (Finset.mem_univ _)
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hsplit_sn (fun a ↦ ∑ r₂ : sn, ηn.ofLp r₂ * K a r₂.1)]
      have htermA :
          (∑ p : sA, ξA.ofLp p * ((∑ r₂ : sn, ηn.ofLp r₂ * K (p.1.1 + (n : ℝ) * t, p.1.2) r₂.1) -
            ∑ r₂ : sn, ηn.ofLp r₂ * K ((n : ℝ) * t, p.1.2) r₂.1)) =
          (∑ p : sA, ∑ p' : sA, ξA.ofLp p * (ξA.ofLp p' * K p.1 p'.1)) +
          ∑ p : sA, ∑ q : sB, ξA.ofLp p * (ξB.ofLp q *
            (K (p.1.1 + (n : ℝ) * t, p.1.2) q.1 - K ((n : ℝ) * t, p.1.2) q.1)) := by
        simp_rw [hsplit_sn]
        have hrow : ∀ p : sA,
            ξA.ofLp p * (((∑ p' : sA, ξA.ofLp p' *
              (K (p.1.1 + (n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
               K (p.1.1 + (n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2))) +
              ∑ q : sB, ξB.ofLp q * K (p.1.1 + (n : ℝ) * t, p.1.2) q.1) -
              ((∑ p' : sA, ξA.ofLp p' *
              (K ((n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
               K ((n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2))) +
              ∑ q : sB, ξB.ofLp q * K ((n : ℝ) * t, p.1.2) q.1)) =
            (∑ p' : sA, ξA.ofLp p * (ξA.ofLp p' * K p.1 p'.1)) +
            ∑ q : sB, ξA.ofLp p * (ξB.ofLp q *
              (K (p.1.1 + (n : ℝ) * t, p.1.2) q.1 - K ((n : ℝ) * t, p.1.2) q.1)) := by
          intro p
          have hsub_sum :
              ((∑ p' : sA, ξA.ofLp p' *
                (K (p.1.1 + (n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                 K (p.1.1 + (n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2))) +
                ∑ q : sB, ξB.ofLp q * K (p.1.1 + (n : ℝ) * t, p.1.2) q.1) -
              ((∑ p' : sA, ξA.ofLp p' *
                (K ((n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                 K ((n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2))) +
                ∑ q : sB, ξB.ofLp q * K ((n : ℝ) * t, p.1.2) q.1) =
              (∑ p' : sA, (ξA.ofLp p' *
                (K (p.1.1 + (n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                 K (p.1.1 + (n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2)) -
                ξA.ofLp p' *
                (K ((n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                 K ((n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2)))) +
              ∑ q : sB, (ξB.ofLp q * K (p.1.1 + (n : ℝ) * t, p.1.2) q.1 -
                ξB.ofLp q * K ((n : ℝ) * t, p.1.2) q.1) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            ring
          rw [hsub_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun p' _ ↦ ?_
            have hshift :
                (K (p.1.1 + (n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                 K (p.1.1 + (n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2)) -
                (K ((n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                 K ((n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2)) = K p.1 p'.1 := by
              dsimp only [K]
              split_ifs with hpq
              · have hcov := twoSidedFbmCov_shift_sub_add (by linarith : 0 < H)
                  p.1.1 p'.1.1 ((n : ℝ) * t)
                linear_combination (σ p.1.2) ^ 2 * hcov
              · ring
            calc
              ξA.ofLp p * (ξA.ofLp p' *
                (K (p.1.1 + (n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                 K (p.1.1 + (n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2)) -
                ξA.ofLp p' *
                (K ((n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                 K ((n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2)))
                  = ξA.ofLp p * (ξA.ofLp p' *
                    ((K (p.1.1 + (n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                      K (p.1.1 + (n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2)) -
                     (K ((n : ℝ) * t, p.1.2) (p'.1.1 + (n : ℝ) * t, p'.1.2) -
                      K ((n : ℝ) * t, p.1.2) ((n : ℝ) * t, p'.1.2)))) := by ring
              _ = ξA.ofLp p * (ξA.ofLp p' * K p.1 p'.1) := by rw [hshift]
          · refine Finset.sum_congr rfl fun q _ ↦ by ring
        simp_rw [hrow, Finset.sum_add_distrib]
      have htermB :
          (∑ q : sB, ξB.ofLp q * ∑ r₂ : sn, ηn.ofLp r₂ * K q.1 r₂.1) =
          (∑ q : sB, ∑ q' : sB, ξB.ofLp q * (ξB.ofLp q' * K q.1 q'.1)) +
          ∑ p : sA, ∑ q : sB, ξA.ofLp p * (ξB.ofLp q *
            (K (p.1.1 + (n : ℝ) * t, p.1.2) q.1 - K ((n : ℝ) * t, p.1.2) q.1)) := by
        simp_rw [hsplit_sn]
        have hrowB : ∀ q : sB,
            ξB.ofLp q * ((∑ p : sA, ξA.ofLp p *
              (K q.1 (p.1.1 + (n : ℝ) * t, p.1.2) - K q.1 ((n : ℝ) * t, p.1.2))) +
              ∑ q' : sB, ξB.ofLp q' * K q.1 q'.1) =
            (∑ q' : sB, ξB.ofLp q * (ξB.ofLp q' * K q.1 q'.1)) +
            ∑ p : sA, ξA.ofLp p * (ξB.ofLp q *
              (K (p.1.1 + (n : ℝ) * t, p.1.2) q.1 - K ((n : ℝ) * t, p.1.2) q.1)) := by
          intro q
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          have h1 : (∑ p : sA, ξB.ofLp q * (ξA.ofLp p *
              (K q.1 (p.1.1 + (n : ℝ) * t, p.1.2) - K q.1 ((n : ℝ) * t, p.1.2)))) =
              ∑ p : sA, ξA.ofLp p * (ξB.ofLp q *
                (K (p.1.1 + (n : ℝ) * t, p.1.2) q.1 - K ((n : ℝ) * t, p.1.2) q.1)) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [hK_symm q.1 (p.1.1 + (n : ℝ) * t, p.1.2), hK_symm q.1 ((n : ℝ) * t, p.1.2)]
            ring
          rw [h1, add_comm]
        simp_rw [hrowB, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
      rw [htermA, htermB]
      have hcross : ∀ (p : sA) (q : sB),
          K (p.1.1 + (n : ℝ) * t, p.1.2) q.1 - K ((n : ℝ) * t, p.1.2) q.1 =
          if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 *
            (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
             twoSidedFbmCov H ((n : ℝ) * t) q.1.1) else 0 := by
        intro p q
        dsimp only [K]
        split_ifs with hpq
        · ring
        · ring
      simp_rw [hcross]
      let SA : ℝ := ∑ p : sA, ∑ p' : sA, ξA.ofLp p * (ξA.ofLp p' * K p.1 p'.1)
      let SB : ℝ := ∑ q : sB, ∑ q' : sB, ξB.ofLp q * (ξB.ofLp q' * K q.1 q'.1)
      let SC : ℝ := ∑ p : sA, ∑ q : sB, ξA.ofLp p * (ξB.ofLp q *
        (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 *
          (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
           twoSidedFbmCov H ((n : ℝ) * t) q.1.1) else 0))
      have hSA : SA = ∑ p : sA, ξA.ofLp p * ∑ p' : sA, ξA.ofLp p' *
          (if p.1.2 = p'.1.2 then (σ p.1.2) ^ 2 * twoSidedFbmCov H p.1.1 p'.1.1 else 0) := by
        dsimp only [SA, K]; simp_rw [Finset.mul_sum]
      have hSB : SB = ∑ q : sB, ξB.ofLp q * ∑ q' : sB, ξB.ofLp q' *
          (if q.1.2 = q'.1.2 then (σ q.1.2) ^ 2 * twoSidedFbmCov H q.1.1 q'.1.1 else 0) := by
        dsimp only [SB, K]; simp_rw [Finset.mul_sum]
      have hSC : SC = ∑ p : sA, ξA.ofLp p * ∑ q : sB, ξB.ofLp q *
          (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 *
            (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
             twoSidedFbmCov H ((n : ℝ) * t) q.1.1) else 0) := by
        dsimp only [SC]; simp_rw [Finset.mul_sum]
      change (SA + SC) + (SB + SC) = _
      rw [← hSA, ← hSB, ← hSC]
      ring
    have htend_finset_zero : ∀ {α : Type} (s : Finset α) {f : α → ℕ → ℝ},
        (∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) →
        Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 0) := by
      intro α s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          have h1 := hf a (Finset.mem_insert_self a s)
          have h2 := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
          simpa [Finset.sum_insert ha] using h1.add h2
    have hcross_tend : Tendsto (fun n : ℕ ↦
        ∑ p : sA, ∑ q : sB, ξA.ofLp p * ξB.ofLp q *
          (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 *
            (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
             twoSidedFbmCov H ((n : ℝ) * t) q.1.1) else 0)) atTop (𝓝 0) := by
      refine htend_finset_zero (Finset.univ : Finset sA) fun p _ ↦
        htend_finset_zero (Finset.univ : Finset sB) fun q _ ↦ ?_
      by_cases hpq : p.1.2 = q.1.2
      · have hd := tendsto_fbmCov_increment_shift_atTop hH_half hH_lt p.1.1 q.1.1 t ht
        have hd2 := (hd.const_mul ((σ p.1.2) ^ 2)).const_mul (ξA.ofLp p * ξB.ofLp q)
        rw [mul_zero, mul_zero] at hd2
        refine hd2.congr fun n ↦ ?_
        have hite : (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 *
            (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
             twoSidedFbmCov H ((n : ℝ) * t) q.1.1) else 0) =
            (σ p.1.2) ^ 2 * (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
             twoSidedFbmCov H ((n : ℝ) * t) q.1.1) := by
          split_ifs; rfl
        rw [hite]
      · refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ ?_
        have hite : (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 *
            (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
             twoSidedFbmCov H ((n : ℝ) * t) q.1.1) else 0) = 0 := by
          split_ifs; rfl
        rw [hite, mul_zero]
    let cAB : ℝ :=
      (∑ p : sA, ∑ p' : sA, ξA.ofLp p * ξA.ofLp p' *
        (if p.1.2 = p'.1.2 then (σ p.1.2) ^ 2 * twoSidedFbmCov H p.1.1 p'.1.1 else 0)) +
      (∑ q : sB, ∑ q' : sB, ξB.ofLp q * ξB.ofLp q' *
        (if q.1.2 = q'.1.2 then (σ q.1.2) ^ 2 * twoSidedFbmCov H q.1.1 q'.1.1 else 0))
    have hsum_tend : Tendsto (fun n : ℕ ↦ cAB +
        2 * ∑ p : sA, ∑ q : sB, ξA.ofLp p * ξB.ofLp q *
          (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 *
            (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
             twoSidedFbmCov H ((n : ℝ) * t) q.1.1) else 0)) atTop (𝓝 cAB) := by
      have h0 := (tendsto_const_nhds (x := cAB)).add (hcross_tend.const_mul 2)
      rwa [mul_zero, add_zero] at h0
    have hexp_tend : Tendsto (fun n : ℕ ↦ Complex.exp (-(1 / 2 : ℂ) *
        ((cAB + 2 * ∑ p : sA, ∑ q : sB, ξA.ofLp p * ξB.ofLp q *
          (if p.1.2 = q.1.2 then (σ p.1.2) ^ 2 *
            (twoSidedFbmCov H (p.1.1 + (n : ℝ) * t) q.1.1 -
             twoSidedFbmCov H ((n : ℝ) * t) q.1.1) else 0) : ℝ) : ℂ)))
        atTop (𝓝 (Complex.exp (-(1 / 2 : ℂ) * (cAB : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds (x := (-(1 / 2) : ℂ))).mul
          ((Complex.continuous_ofReal.tendsto cAB).comp hsum_tend))
    have htarget : Complex.exp
        (-(1 / 2 : ℂ) *
            ((∑ p : sA, ∑ p' : sA, ξA.ofLp p * ξA.ofLp p' *
              (if p.1.2 = p'.1.2 then
                (σ p.1.2) ^ 2 * twoSidedFbmCov H p.1.1 p'.1.1 else 0) : ℝ) : ℂ) +
          -(1 / 2 : ℂ) *
            ((∑ q : sB, ∑ q' : sB, ξB.ofLp q * ξB.ofLp q' *
              (if q.1.2 = q'.1.2 then
                (σ q.1.2) ^ 2 * twoSidedFbmCov H q.1.1 q'.1.1 else 0) : ℝ) : ℂ)) =
        Complex.exp (-(1 / 2 : ℂ) * (cAB : ℂ)) := by
      congr 1
      dsimp only [cAB]
      push_cast
      ring
    rw [htarget]
    exact hexp_tend.congr fun n ↦ (hcf_n n).symm
  let μnProb : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (sA ⊕ sB)) :=
    fun n ↦ ⟨μn n, inferInstance⟩
  let μinfProb : ProbabilityMeasure (EuclideanSpace ℝ (sA ⊕ sB)) :=
    ⟨μinf, inferInstance⟩
  have hweak : Tendsto μnProb atTop (𝓝 μinfProb) :=
    ProbabilityMeasure.tendsto_of_tendsto_charFun hcf_conv
  let U : Set (EuclideanSpace ℝ (sA ⊕ sB)) :=
    {z | (∀ p : sA, z.ofLp (Sum.inl p) ∈ Ioo (a p) (b p)) ∧
      (∀ q : sB, z.ofLp (Sum.inr q) ∈ Ioo (c q) (d q))}
  let F : Set (EuclideanSpace ℝ (sA ⊕ sB)) :=
    {z | (∀ p : sA, z.ofLp (Sum.inl p) ∈ Icc (a p) (b p)) ∧
      (∀ q : sB, z.ofLp (Sum.inr q) ∈ Icc (c q) (d q))}
  have hU_open : IsOpen U := by
    have heq : U = (⋂ p : sA, {z : EuclideanSpace ℝ (sA ⊕ sB) |
        z.ofLp (Sum.inl p) ∈ Ioo (a p) (b p)}) ∩
        (⋂ q : sB, {z : EuclideanSpace ℝ (sA ⊕ sB) |
        z.ofLp (Sum.inr q) ∈ Ioo (c q) (d q)}) := by
      ext z; simp [U]
    rw [heq]
    exact (isOpen_iInter_of_finite fun p ↦
      isOpen_Ioo.preimage
        ((continuous_apply (Sum.inl p)).comp (PiLp.continuous_ofLp 2 _))).inter
      (isOpen_iInter_of_finite fun q ↦
      isOpen_Ioo.preimage
        ((continuous_apply (Sum.inr q)).comp (PiLp.continuous_ofLp 2 _)))
  have hF_closed : IsClosed F := by
    have heq : F = (⋂ p : sA, {z : EuclideanSpace ℝ (sA ⊕ sB) |
        z.ofLp (Sum.inl p) ∈ Icc (a p) (b p)}) ∩
        (⋂ q : sB, {z : EuclideanSpace ℝ (sA ⊕ sB) |
        z.ofLp (Sum.inr q) ∈ Icc (c q) (d q)}) := by
      ext z; simp [F]
    rw [heq]
    exact (isClosed_iInter fun p ↦
      isClosed_Icc.preimage
        ((continuous_apply (Sum.inl p)).comp (PiLp.continuous_ofLp 2 _))).inter
      (isClosed_iInter fun q ↦
      isClosed_Icc.preimage
        ((continuous_apply (Sum.inr q)).comp (PiLp.continuous_ofLp 2 _)))
  have hUF : U ⊆ F := fun z hz ↦ ⟨fun p ↦ Ioo_subset_Icc_self (hz.1 p),
    fun q ↦ Ioo_subset_Icc_self (hz.2 q)⟩
  have hcoord_null : ∀ (r : ℝ) (i : ℤ) (x₀ : ℝ), x₀ ≠ 0 →
      P {w : FbmPathSpace | (w r) i = x₀} = 0 := by
    intro r i x₀ hx₀
    have hlaw := hasLaw_coord_eval_fbmPathLaw hH_half hH_lt.le σ i r
    have hpre : {w : FbmPathSpace | (w r) i = x₀} =
        (fun w : FbmPathSpace ↦ (w r) i) ⁻¹' {x₀} := rfl
    rw [hpre, ← Measure.map_apply (measurable_coord_FbmPathSpace r i) (measurableSet_singleton x₀),
      hlaw.map_eq]
    by_cases hv : ((σ i) ^ 2 * |r| ^ (2 * H)).toNNReal = 0
    · rw [hv, gaussianReal_zero_var, Measure.dirac_apply' 0 (measurableSet_singleton x₀)]
      exact Set.indicator_of_notMem (by simp [Ne.symm hx₀]) _
    · have : NullSingletonClass (gaussianReal 0 ((σ i) ^ 2 * |r| ^ (2 * H)).toNNReal) :=
        nullSingletonClass_gaussianReal hv
      exact measure_singleton x₀
  have hF_diff_U : μinf (F \ U) = 0 := by
    have hsub : F \ U ⊆
        (⋃ p : sA, {z : EuclideanSpace ℝ (sA ⊕ sB) | z.ofLp (Sum.inl p) = a p} ∪
          {z | z.ofLp (Sum.inl p) = b p}) ∪
        (⋃ q : sB, {z : EuclideanSpace ℝ (sA ⊕ sB) | z.ofLp (Sum.inr q) = c q} ∪
          {z | z.ofLp (Sum.inr q) = d q}) := by
      intro z ⟨hzF, hzU⟩
      simp only [U, mem_ofPred_eq, not_and_or, not_forall] at hzU
      rcases hzU with ⟨p, hp⟩ | ⟨q, hq⟩
      · refine Or.inl (Set.mem_iUnion.mpr ⟨p, ?_⟩)
        have hpF := hzF.1 p
        rw [Set.mem_Icc] at hpF
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hp
        rcases hp with hle | hge
        · exact Or.inl (le_antisymm hle hpF.1)
        · exact Or.inr (le_antisymm hpF.2 hge)
      · refine Or.inr (Set.mem_iUnion.mpr ⟨q, ?_⟩)
        have hqF := hzF.2 q
        rw [Set.mem_Icc] at hqF
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hq
        rcases hq with hle | hge
        · exact Or.inl (le_antisymm hle hqF.1)
        · exact Or.inr (le_antisymm hqF.2 hge)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · refine measure_iUnion_null fun p ↦ measure_union_null ?_ ?_
      · have hmeas1 : MeasurableSet {z : EuclideanSpace ℝ (sA ⊕ sB) | z.ofLp (Sum.inl p) = a p} :=
          (isClosed_eq ((continuous_apply (Sum.inl p)).comp (PiLp.continuous_ofLp 2 _))
            continuous_const).measurableSet
        have hmeas2 : MeasurableSet {x : EuclideanSpace ℝ sA | x.ofLp p = a p} :=
          (isClosed_eq ((continuous_apply p).comp (PiLp.continuous_ofLp 2 _))
            continuous_const).measurableSet
        dsimp only [μinf, μA]
        rw [Measure.map_apply toSum.measurable hmeas1]
        have hpre : toSum ⁻¹' {z | z.ofLp (Sum.inl p) = a p} =
            {x : EuclideanSpace ℝ sA | x.ofLp p = a p} ×ˢ Set.univ := by
          ext ⟨x, y⟩; simp [toSum]
        rw [hpre, Measure.prod_prod, Measure.map_apply (measurable_finEval sA) hmeas2]
        have hpre2 : finEval sA ⁻¹' {x | x.ofLp p = a p} =
            {w : FbmPathSpace | (w p.1.1) p.1.2 = a p} := by
          ext w; simp
        rw [hpre2, hcoord_null p.1.1 p.1.2 (a p) (hab p).1, zero_mul]
      · have hmeas1 : MeasurableSet {z : EuclideanSpace ℝ (sA ⊕ sB) | z.ofLp (Sum.inl p) = b p} :=
          (isClosed_eq ((continuous_apply (Sum.inl p)).comp (PiLp.continuous_ofLp 2 _))
            continuous_const).measurableSet
        have hmeas2 : MeasurableSet {x : EuclideanSpace ℝ sA | x.ofLp p = b p} :=
          (isClosed_eq ((continuous_apply p).comp (PiLp.continuous_ofLp 2 _))
            continuous_const).measurableSet
        dsimp only [μinf, μA]
        rw [Measure.map_apply toSum.measurable hmeas1]
        have hpre : toSum ⁻¹' {z | z.ofLp (Sum.inl p) = b p} =
            {x : EuclideanSpace ℝ sA | x.ofLp p = b p} ×ˢ Set.univ := by
          ext ⟨x, y⟩; simp [toSum]
        rw [hpre, Measure.prod_prod, Measure.map_apply (measurable_finEval sA) hmeas2]
        have hpre2 : finEval sA ⁻¹' {x | x.ofLp p = b p} =
            {w : FbmPathSpace | (w p.1.1) p.1.2 = b p} := by
          ext w; simp
        rw [hpre2, hcoord_null p.1.1 p.1.2 (b p) (hab p).2, zero_mul]
    · refine measure_iUnion_null fun q ↦ measure_union_null ?_ ?_
      · have hmeas1 : MeasurableSet {z : EuclideanSpace ℝ (sA ⊕ sB) | z.ofLp (Sum.inr q) = c q} :=
          (isClosed_eq ((continuous_apply (Sum.inr q)).comp (PiLp.continuous_ofLp 2 _))
            continuous_const).measurableSet
        have hmeas2 : MeasurableSet {y : EuclideanSpace ℝ sB | y.ofLp q = c q} :=
          (isClosed_eq ((continuous_apply q).comp (PiLp.continuous_ofLp 2 _))
            continuous_const).measurableSet
        dsimp only [μinf, μB]
        rw [Measure.map_apply toSum.measurable hmeas1]
        have hpre : toSum ⁻¹' {z | z.ofLp (Sum.inr q) = c q} =
            Set.univ ×ˢ {y : EuclideanSpace ℝ sB | y.ofLp q = c q} := by
          ext ⟨x, y⟩; simp [toSum]
        rw [hpre, Measure.prod_prod, Measure.map_apply (measurable_finEval sB) hmeas2]
        have hpre2 : finEval sB ⁻¹' {y | y.ofLp q = c q} =
            {w : FbmPathSpace | (w q.1.1) q.1.2 = c q} := by
          ext w; simp
        rw [hpre2, hcoord_null q.1.1 q.1.2 (c q) (hcd q).1, mul_zero]
      · have hmeas1 : MeasurableSet {z : EuclideanSpace ℝ (sA ⊕ sB) | z.ofLp (Sum.inr q) = d q} :=
          (isClosed_eq ((continuous_apply (Sum.inr q)).comp (PiLp.continuous_ofLp 2 _))
            continuous_const).measurableSet
        have hmeas2 : MeasurableSet {y : EuclideanSpace ℝ sB | y.ofLp q = d q} :=
          (isClosed_eq ((continuous_apply q).comp (PiLp.continuous_ofLp 2 _))
            continuous_const).measurableSet
        dsimp only [μinf, μB]
        rw [Measure.map_apply toSum.measurable hmeas1]
        have hpre : toSum ⁻¹' {z | z.ofLp (Sum.inr q) = d q} =
            Set.univ ×ˢ {y : EuclideanSpace ℝ sB | y.ofLp q = d q} := by
          ext ⟨x, y⟩; simp [toSum]
        rw [hpre, Measure.prod_prod, Measure.map_apply (measurable_finEval sB) hmeas2]
        have hpre2 : finEval sB ⁻¹' {y | y.ofLp q = d q} =
            {w : FbmPathSpace | (w q.1.1) q.1.2 = d q} := by
          ext w; simp
        rw [hpre2, hcoord_null q.1.1 q.1.2 (d q) (hcd q).2, mul_zero]
  have hliminf : μinf U ≤ atTop.liminf (fun n ↦ μn n U) := by
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hU_open
    simpa [μnProb, μinfProb] using h1
  have hlimsup : atTop.limsup (fun n ↦ μn n F) ≤ μinf F := by
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak hF_closed
    simpa [μnProb, μinfProb] using h1
  have htend_U : Tendsto (fun n : ℕ ↦ (μn n).real U) atTop (𝓝 (μinf.real U)) := by
    have h_enn := tendsto_measure_of_le_liminf_measure_of_limsup_measure_le
      (subset_refl U) hUF hF_diff_U hliminf hlimsup
    exact (ENNReal.tendsto_toReal (measure_ne_top μinf U)).comp h_enn
  have hU_n_eq : ∀ n : ℕ, (μn n).real U =
      P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' UB)) := by
    intro n
    simp only [Measure.real, μn]
    rw [Measure.map_apply (measurable_finEvalSum n t) hU_open.measurableSet]
    congr 2
    ext w
    simp [U, UA, UB, finEvalSum, wienerShift_iterate]
  have hU_inf_eq : μinf.real U =
      P.real (finEval sA ⁻¹' UA) * P.real (finEval sB ⁻¹' UB) := by
    simp only [Measure.real, μinf, μA, μB]
    rw [Measure.map_apply toSum.measurable hU_open.measurableSet]
    have hpre : toSum ⁻¹' U = UA ×ˢ UB := by
      ext ⟨x, y⟩; simp [U, UA, UB, toSum]
    have hUA_meas : MeasurableSet UA := by
      have heq : UA = ⋂ p : sA, {x : EuclideanSpace ℝ sA | x.ofLp p ∈ Ioo (a p) (b p)} := by
        ext x; simp [UA]
      rw [heq]
      exact MeasurableSet.iInter fun p ↦ isOpen_Ioo.measurableSet.preimage
        ((measurable_pi_apply p).comp (WithLp.measurable_ofLp 2 _))
    have hUB_meas : MeasurableSet UB := by
      have heq : UB = ⋂ q : sB, {y : EuclideanSpace ℝ sB | y.ofLp q ∈ Ioo (c q) (d q)} := by
        ext y; simp [UB]
      rw [heq]
      exact MeasurableSet.iInter fun q ↦ isOpen_Ioo.measurableSet.preimage
        ((measurable_pi_apply q).comp (WithLp.measurable_ofLp 2 _))
    rw [hpre, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.map_apply (measurable_finEval sA) hUA_meas,
      Measure.map_apply (measurable_finEval sB) hUB_meas]
  simpa only [hU_n_eq, hU_inf_eq] using htend_U

/-- Strong mixing of `wienerShift t` on `(FbmPathSpace, ℱ, ℙ)` for `t ≠ 0` and `1 / 2 < H < 1`. -/
theorem isStronglyMixing_wienerShift {H : ℝ} (hH_half : 1 / 2 < H) (hH_lt : H < 1)
    (σ : L2Z) {t : ℝ} (ht : t ≠ 0) :
    IsStronglyMixing (wienerShift t) (fbmPathLaw hH_half hH_lt.le σ) := by
  let P := fbmPathLaw hH_half hH_lt.le σ
  have : IsProbabilityMeasure P := instIsProbabilityMeasureFbmPathLaw hH_half hH_lt.le σ
  have hmp := measurePreserving_wienerShift hH_half hH_lt.le σ t
  refine IsStronglyMixing.of_generateFrom_isSetSemiring hmp isSetRing_finiteCylinders.isSetSemiring
    ⟨{Set.univ}, countable_singleton _, ?_, by simp⟩ generateFrom_finiteCylinders ?_
  · rintro _ rfl
    exact ⟨∅, Set.univ, MeasurableSet.univ, by simp⟩
  · rintro _ _ ⟨sA, EA, hEA, rfl⟩ ⟨sB, EB, hEB, rfl⟩
    have htsum_real : ∀ {g : ℕ → Set FbmPathSpace}, Pairwise (Function.onFun Disjoint g) →
        (∀ k, MeasurableSet (g k)) →
        P.real (⋃ k, g k) = ∑' k, P.real (g k) ∧ Summable (fun k ↦ P.real (g k)) := by
      intro g hdisj hg
      have htsum_ne_top : (∑' k, P (g k)) ≠ ⊤ := by
        rw [← measure_iUnion hdisj hg]
        exact measure_ne_top P _
      have hne_top : ∀ k, P (g k) ≠ ⊤ := fun k ↦ measure_ne_top P (g k)
      refine ⟨?_, ENNReal.summable_toReal htsum_ne_top⟩
      simp only [Measure.real, measure_iUnion hdisj hg, ENNReal.tsum_toReal_eq hne_top]
    have huniv : P.real Set.univ = 1 := probReal_univ
    change Tendsto (fun n : ℕ ↦
      P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' EA) ∩ (finEval sB ⁻¹' EB)) *
        P.real Set.univ)
      atTop (𝓝 (P.real (finEval sA ⁻¹' EA) * P.real (finEval sB ⁻¹' EB)))
    simp_rw [huniv, mul_one]
    have hstep1 : ∀ {a b : sA → ℝ}, (∀ p, a p ≠ 0 ∧ b p ≠ 0) →
        ∀ {E : Set (EuclideanSpace ℝ sB)}, MeasurableSet E →
          Tendsto (fun n : ℕ ↦ P.real ((wienerShift t)^[n] ⁻¹'
            (finEval sA ⁻¹' {x | ∀ p, x.ofLp p ∈ Ioo (a p) (b p)}) ∩ (finEval sB ⁻¹' E)))
            atTop (𝓝 (P.real (finEval sA ⁻¹' {x | ∀ p, x.ofLp p ∈ Ioo (a p) (b p)}) *
              P.real (finEval sB ⁻¹' E))) := by
      intro a b hab E hE
      let UA : Set (EuclideanSpace ℝ sA) := {x | ∀ p, x.ofLp p ∈ Ioo (a p) (b p)}
      have hUA_meas : MeasurableSet UA := by
        have heq : UA = ⋂ p : sA, {x : EuclideanSpace ℝ sA | x.ofLp p ∈ Ioo (a p) (b p)} := by
          ext x; simp [UA]
        rw [heq]
        exact MeasurableSet.iInter fun p ↦ isOpen_Ioo.measurableSet.preimage
          ((measurable_pi_apply p).comp (WithLp.measurable_ofLp 2 _))
      refine MeasurableSpace.induction_on_inter
        generateFrom_openBoxZeroFree isPiSystem_openBoxZeroFree ?_ ?_ ?_ ?_ E hE
      · simp
      · rintro U ⟨c, d, hcd, rfl⟩
        exact tendsto_finEvalSum_box hH_half hH_lt σ ht sA sB hab hcd
      · intro E hE ih
        have hpre_c : ∀ n : ℕ,
            P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' Eᶜ)) =
            P.real (finEval sA ⁻¹' UA) -
            P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' E)) := by
          intro n
          have hA_n : MeasurableSet ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA)) :=
            ((measurable_finEval sA hUA_meas).preimage ((measurable_wienerShift t).iterate n))
          have hdisj : Disjoint
              ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' E))
              ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' Eᶜ)) :=
            disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
          have hunion :
              ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' E)) ∪
              ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' Eᶜ)) =
              (wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) := by
            ext w; constructor
            · rintro (h | h) <;> exact h.1
            · intro h
              by_cases hw : finEval sB w ∈ E
              · exact Or.inl ⟨h, hw⟩
              · exact Or.inr ⟨h, hw⟩
          have hadd := measureReal_union (μ := P) hdisj
            (hA_n.inter (measurable_finEval sB hE.compl)) (measure_ne_top P _) (measure_ne_top P _)
          rw [hunion, (hmp.iterate n).measureReal_preimage
            (measurable_finEval sA hUA_meas).nullMeasurableSet] at hadd
          linarith
        have hrhs_c : P.real (finEval sA ⁻¹' UA) * P.real (finEval sB ⁻¹' Eᶜ) =
            P.real (finEval sA ⁻¹' UA) -
            P.real (finEval sA ⁻¹' UA) * P.real (finEval sB ⁻¹' E) := by
          rw [Set.preimage_compl, probReal_compl_eq_one_sub (measurable_finEval sB hE)]
          ring
        change Tendsto (fun n : ℕ ↦
          P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' Eᶜ)))
          atTop (𝓝 (P.real (finEval sA ⁻¹' UA) * P.real (finEval sB ⁻¹' Eᶜ)))
        simp_rw [hpre_c, hrhs_c]
        exact tendsto_const_nhds.sub ih
      · intro f hdisj hf ih
        have hpre_u : ∀ n : ℕ,
            P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' ⋃ k, f k)) =
            ∑' k : ℕ, P.real
              ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' f k)) := by
          intro n
          have heq : (wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' ⋃ k, f k) =
              ⋃ k : ℕ, ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' f k)) := by
            ext w; simp
          rw [heq]
          exact (htsum_real
            (g := fun k ↦ (wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' f k))
            (fun i j hij ↦ Set.disjoint_left.mpr fun w h1 h2 ↦
              Set.disjoint_left.mp (hdisj hij) h1.2 h2.2)
            (fun k ↦ ((measurable_finEval sA hUA_meas).preimage
              ((measurable_wienerShift t).iterate n)).inter (measurable_finEval sB (hf k)))).1
        have hB_u := htsum_real (g := fun k ↦ finEval sB ⁻¹' f k)
          (fun i j hij ↦ (hdisj hij).preimage (finEval sB))
          (fun k ↦ measurable_finEval sB (hf k))
        have hrhs_u : P.real (finEval sA ⁻¹' UA) * P.real (finEval sB ⁻¹' ⋃ k, f k) =
            ∑' k : ℕ, P.real (finEval sA ⁻¹' UA) * P.real (finEval sB ⁻¹' f k) := by
          rw [Set.preimage_iUnion, hB_u.1, tsum_mul_left]
        change Tendsto (fun n : ℕ ↦
          P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' UA) ∩ (finEval sB ⁻¹' ⋃ k, f k)))
          atTop (𝓝 (P.real (finEval sA ⁻¹' UA) * P.real (finEval sB ⁻¹' ⋃ k, f k)))
        simp_rw [hpre_u, hrhs_u]
        refine tendsto_tsum_of_dominated_convergence hB_u.2 ih ?_
        filter_upwards with n k
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_mono Set.inter_subset_right (measure_ne_top P _)
    refine MeasurableSpace.induction_on_inter
      generateFrom_openBoxZeroFree isPiSystem_openBoxZeroFree ?_ ?_ ?_ ?_ EA hEA
    · simp
    · rintro U ⟨a, b, hab, rfl⟩
      exact hstep1 hab hEB
    · intro E hE ih
      have hEB_meas : MeasurableSet (finEval sB ⁻¹' EB) := measurable_finEval sB hEB
      have hpre_c : ∀ n : ℕ,
          P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' Eᶜ) ∩ (finEval sB ⁻¹' EB)) =
          P.real (finEval sB ⁻¹' EB) -
          P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' E) ∩ (finEval sB ⁻¹' EB)) := by
        intro n
        have hdisj : Disjoint
            ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' E) ∩ (finEval sB ⁻¹' EB))
            ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' Eᶜ) ∩ (finEval sB ⁻¹' EB)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
        have hunion :
            ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' E) ∩ (finEval sB ⁻¹' EB)) ∪
            ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' Eᶜ) ∩ (finEval sB ⁻¹' EB)) =
            finEval sB ⁻¹' EB := by
          ext w; constructor
          · rintro (h | h) <;> exact h.2
          · intro h
            by_cases hw : finEval sA ((wienerShift t)^[n] w) ∈ E
            · exact Or.inl ⟨hw, h⟩
            · exact Or.inr ⟨hw, h⟩
        have hadd := measureReal_union (μ := P) hdisj
          (((measurable_finEval sA hE.compl).preimage
            ((measurable_wienerShift t).iterate n)).inter
            hEB_meas) (measure_ne_top P _) (measure_ne_top P _)
        rw [hunion] at hadd
        linarith
      have hrhs_c : P.real (finEval sA ⁻¹' Eᶜ) * P.real (finEval sB ⁻¹' EB) =
          P.real (finEval sB ⁻¹' EB) -
          P.real (finEval sA ⁻¹' E) * P.real (finEval sB ⁻¹' EB) := by
        rw [Set.preimage_compl, probReal_compl_eq_one_sub (measurable_finEval sA hE)]
        ring
      simp_rw [hpre_c, hrhs_c]
      exact tendsto_const_nhds.sub ih
    · intro f hdisj hf ih
      have hEB_meas : MeasurableSet (finEval sB ⁻¹' EB) := measurable_finEval sB hEB
      have hpre_u : ∀ n : ℕ,
          P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' ⋃ k, f k) ∩ (finEval sB ⁻¹' EB)) =
          ∑' k : ℕ, P.real
            ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' f k) ∩ (finEval sB ⁻¹' EB)) := by
        intro n
        have heq : (wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' ⋃ k, f k) ∩ (finEval sB ⁻¹' EB) =
            ⋃ k : ℕ, ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' f k) ∩ (finEval sB ⁻¹' EB)) := by
          ext w; simp
        rw [heq]
        exact (htsum_real
          (g := fun k ↦ (wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' f k) ∩ (finEval sB ⁻¹' EB))
          (fun i j hij ↦ Set.disjoint_left.mpr fun w h1 h2 ↦
            Set.disjoint_left.mp (hdisj hij) h1.1 h2.1)
          (fun k ↦ ((measurable_finEval sA (hf k)).preimage
            ((measurable_wienerShift t).iterate n)).inter hEB_meas)).1
      have hA_u := htsum_real (g := fun k ↦ finEval sA ⁻¹' f k)
        (fun i j hij ↦ (hdisj hij).preimage (finEval sA))
        (fun k ↦ measurable_finEval sA (hf k))
      have hrhs_u : P.real (finEval sA ⁻¹' ⋃ k, f k) * P.real (finEval sB ⁻¹' EB) =
          ∑' k : ℕ, P.real (finEval sA ⁻¹' f k) * P.real (finEval sB ⁻¹' EB) := by
        rw [Set.preimage_iUnion, hA_u.1, tsum_mul_right]
      simp_rw [hpre_u, hrhs_u]
      refine tendsto_tsum_of_dominated_convergence hA_u.2 ih ?_
      filter_upwards with n k
      rw [Real.norm_of_nonneg measureReal_nonneg]
      calc
        P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' f k) ∩ (finEval sB ⁻¹' EB))
            ≤ P.real ((wienerShift t)^[n] ⁻¹' (finEval sA ⁻¹' f k)) :=
              measureReal_mono Set.inter_subset_left (measure_ne_top P _)
        _ = P.real (finEval sA ⁻¹' f k) :=
              (hmp.iterate n).measureReal_preimage
                (measurable_finEval sA (hf k)).nullMeasurableSet

/-- Ergodicity of `wienerShift t` for `t ≠ 0` and `1 / 2 < H < 1`. -/
theorem ergodic_wienerShift {H : ℝ} (hH_half : 1 / 2 < H) (hH_lt : H < 1)
    (σ : L2Z) {t : ℝ} (ht : t ≠ 0) :
    Ergodic (wienerShift t) (fbmPathLaw hH_half hH_lt.le σ) :=
  (isStronglyMixing_wienerShift hH_half hH_lt σ ht).ergodic

/-- `(FbmPathSpace, ℱ, ℙ, θ)` is an ergodic metric dynamical system for `1 / 2 < H < 1`. -/
theorem isErgodicMDS_wienerShift {H : ℝ} (hH_half : 1 / 2 < H) (hH_lt : H < 1)
    (σ : L2Z) :
    IsErgodicMDS (fbmPathLaw hH_half hH_lt.le σ) wienerShift where
  toIsMetricDynamicalSystem := isMetricDynamicalSystem_wienerShift hH_half hH_lt.le σ
  ergodic ht := ergodic_wienerShift hH_half hH_lt σ ht

end Ergodicity

end Papers.arxiv_1408_6128
