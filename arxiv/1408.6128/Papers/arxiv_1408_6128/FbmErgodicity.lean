module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, "Random Attractors of Stochastic
   Lattice Dynamical Systems Driven by Fractional Brownian Motions and its Erratum",
   arXiv:1408.6128 (v2), https://arxiv.org/abs/1408.6128, DOI:
   https://doi.org/10.1142/S0218127413500417. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1408_6128.FbmMixing

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Subquadratic Growth Set and Tempered Pathwise Growth Bound (Eq. (16))

This module establishes the `θ_t`-invariant full-measure subspace `\bar{\Omega} ⊆ FbmPathSpace`
and the tempered positive random variable `ρ₀ : FbmPathSpace → ℝ` satisfying
`‖W(t, ω)‖ ≤ ρ₀(ω) (1 + t²)` for all `t ∈ ℝ` and `ω ∈ \bar{\Omega}` (`arXiv:1408.6128v2`,
Section 3, Lemma 1, Eq. (16), lines 521–540):

* `Papers.«arxiv-1408.6128».subquadraticGrowthSet`: `\bar{\Omega}` of paths with at most
  quadratic growth (`∃ C > 0, ∀ t : ℝ, ‖ω t‖ ≤ C * (1 + t ^ 2)`).
* `Papers.«arxiv-1408.6128».wienerShift_preimage_subquadraticGrowthSet`: invariance
  `θ_t⁻¹(\bar{\Omega}) = \bar{\Omega}` for all `t : ℝ`.
* `Papers.«arxiv-1408.6128».compl_subquadraticGrowthSet_null`: `ℙ(\bar{\Omega}ᶜ) = 0` via dyadic
  chaining on `[0, 1]`, fourth-moment Markov bounds, and Borel–Cantelli.
* `Papers.«arxiv-1408.6128».growthBoundRV`, `Papers.«arxiv-1408.6128».norm_le_growthBoundRV`,
  `Papers.«arxiv-1408.6128».isTemperedPositiveRV_growthBoundRV`: construction and temperedness of
  the measurable positive random bound `ρ₀`.

## Source correspondence

* Section 3 (`fBm_RA12.tex`, lines 521–540, Lemma 1, Eq. (16)):
  `subquadraticGrowthSet`, `measurableSet_subquadraticGrowthSet`,
  `wienerShift_preimage_subquadraticGrowthSet`, `compl_subquadraticGrowthSet_null`,
  `growthBoundRV`, `norm_le_growthBoundRV`, `isTemperedPositiveRV_growthBoundRV`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero RealInnerProductSpace Papers.arxiv_1408_6128

/-! ### Subquadratic growth set `\bar{\Omega}` and tempered random bound `ρ₀` (Eq. (16)) -/

section SubquadraticGrowth

/-- The full-measure `θ_t`-invariant subset `\bar{\Omega} ⊆ FbmPathSpace` of sample paths with
at most quadratic growth (`∃ C > 0, ∀ t : ℝ, ‖ω t‖ ≤ C * (1 + t ^ 2)`). -/
def subquadraticGrowthSet : Set FbmPathSpace :=
  {ω : FbmPathSpace | ∃ C > 0, ∀ t : ℝ, ‖ω t‖ ≤ C * (1 + t ^ 2)}

lemma measurableSet_subquadraticGrowthSet : MeasurableSet subquadraticGrowthSet := by
  have heq : subquadraticGrowthSet =
      ⋃ M : ℕ, ⋂ q : ℚ, {ω : FbmPathSpace | ‖ω q‖ ≤ ((M : ℝ) + 1) * (1 + (q : ℝ) ^ 2)} := by
    ext ω
    simp only [subquadraticGrowthSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨C, _, hC⟩
      obtain ⟨M, hM⟩ := exists_nat_gt C
      refine ⟨M, fun q ↦ (hC q).trans ?_⟩
      gcongr
      linarith
    · rintro ⟨M, hM⟩
      refine ⟨(M : ℝ) + 1, by positivity, fun t ↦ ?_⟩
      have hcont : Continuous fun s : ℝ ↦ ((M : ℝ) + 1) * (1 + s ^ 2) - ‖ω s‖ :=
        (continuous_const.mul (continuous_const.add (continuous_id.pow 2))).sub
          (map_continuous ω).norm
      have hnonneg : ∀ q : ℚ, 0 ≤ ((M : ℝ) + 1) * (1 + (q : ℝ) ^ 2) - ‖ω q‖ :=
        fun q ↦ sub_nonneg.mpr (hM q)
      have hcl : IsClosed {s : ℝ | 0 ≤ ((M : ℝ) + 1) * (1 + s ^ 2) - ‖ω s‖} :=
        isClosed_le continuous_const hcont
      have hsub_univ : Set.range (Rat.cast : ℚ → ℝ) ⊆
          {s : ℝ | 0 ≤ ((M : ℝ) + 1) * (1 + s ^ 2) - ‖ω s‖} := by
        rintro _ ⟨q, rfl⟩
        exact hnonneg q
      have hmem : t ∈ {s : ℝ | 0 ≤ ((M : ℝ) + 1) * (1 + s ^ 2) - ‖ω s‖} :=
        hcl.closure_subset_iff.mpr hsub_univ (Rat.denseRange_cast t)
      exact sub_nonneg.mp hmem
  rw [heq]
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun q ↦ ?_
  exact (isClosed_le (continuous_eval_FbmPathSpace q).norm continuous_const).measurableSet

lemma wienerShift_preimage_subquadraticGrowthSet (t : ℝ) :
    wienerShift t ⁻¹' subquadraticGrowthSet = subquadraticGrowthSet := by
  ext ω
  simp only [Set.mem_preimage, subquadraticGrowthSet, Set.mem_ofPred_eq, wienerShift_apply]
  constructor
  · rintro ⟨C, hC0, hC⟩
    refine ⟨C * (2 * (1 + t ^ 2)) + ‖ω t‖, by positivity, fun s ↦ ?_⟩
    have h1 := hC (s - t)
    rw [sub_add_cancel] at h1
    have hsq : 1 + (s - t) ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + s ^ 2) := by
      nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg (s + t)]
    have htri : ‖ω s‖ ≤ ‖ω s - ω t‖ + ‖ω t‖ := by
      simpa [sub_add_cancel] using norm_add_le (ω s - ω t) (ω t)
    have hwt_le : ‖ω t‖ ≤ ‖ω t‖ * (1 + s ^ 2) :=
      le_mul_of_one_le_right (norm_nonneg _) (by nlinarith [sq_nonneg s])
    calc
      ‖ω s‖ ≤ ‖ω s - ω t‖ + ‖ω t‖ := htri
      _ ≤ C * (1 + (s - t) ^ 2) + ‖ω t‖ := add_le_add h1 le_rfl
      _ ≤ C * (2 * (1 + t ^ 2) * (1 + s ^ 2)) + ‖ω t‖ * (1 + s ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hsq hC0.le) hwt_le
      _ = (C * (2 * (1 + t ^ 2)) + ‖ω t‖) * (1 + s ^ 2) := by ring
  · rintro ⟨C, hC0, hC⟩
    refine ⟨C * (2 * (1 + t ^ 2)) + ‖ω t‖, by positivity, fun s ↦ ?_⟩
    have hsq : 1 + (s + t) ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + s ^ 2) := by
      nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg (s - t)]
    have hwt_le : ‖ω t‖ ≤ ‖ω t‖ * (1 + s ^ 2) :=
      le_mul_of_one_le_right (norm_nonneg _) (by nlinarith [sq_nonneg s])
    calc
      ‖ω (s + t) - ω t‖ ≤ ‖ω (s + t)‖ + ‖ω t‖ := norm_sub_le _ _
      _ ≤ C * (1 + (s + t) ^ 2) + ‖ω t‖ := add_le_add (hC (s + t)) le_rfl
      _ ≤ C * (2 * (1 + t ^ 2) * (1 + s ^ 2)) + ‖ω t‖ * (1 + s ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hsq hC0.le) hwt_le
      _ = (C * (2 * (1 + t ^ 2)) + ‖ω t‖) * (1 + s ^ 2) := by ring

private lemma lintegral_norm_pow_four_fbmPathLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) (t : ℝ) :
    ∫⁻ w : FbmPathSpace, ENNReal.ofReal (‖w t‖ ^ 4) ∂(fbmPathLaw hH_half hH1 σ) ≤
      ENNReal.ofReal (3 * ‖σ‖ ^ 4 * |t| ^ (4 * H)) := by
  rw [fbmPathLaw_eq hH_half hH1 σ,
    lintegral_map (by fun_prop) (measurable_fbmContinuousMod hH_half hH1 σ)]
  have hae : (fun ξ : ℤ → ℝ → ℝ ↦ ENNReal.ofReal (‖fbmContinuousMod hH_half hH1 σ ξ t‖ ^ 4)) =ᵐ[
      coordProdMeasure H (by linarith) hH1]
      fun ξ ↦ edist (rawFbmVec σ 0 ξ) (rawFbmVec σ t ξ) ^ (4 : ℝ) := by
    filter_upwards [fbmContinuousMod_ae_eq hH_half hH1 σ t,
      fbmContinuousMod_ae_eq hH_half hH1 σ 0] with ξ ht h0
    have hraw0 : rawFbmVec σ 0 ξ = 0 := by
      rw [← h0]
      exact map_zero _
    rw [ht, hraw0, edist_dist, dist_zero_left,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [lintegral_congr_ae hae]
  calc
    ∫⁻ ξ, edist (rawFbmVec σ 0 ξ) (rawFbmVec σ t ξ) ^ (4 : ℝ)
        ∂(coordProdMeasure H (by linarith) hH1)
        ≤ ((3 * ‖σ‖ ^ 4).toNNReal : ℝ≥0∞) * edist (0 : ℝ) t ^ (4 * H) :=
          lintegral_edist_rawFbmVec_pow_four_le (by linarith) hH1 σ 0 t
    _ = ENNReal.ofReal (3 * ‖σ‖ ^ 4 * |t| ^ (4 * H)) := by
          rw [edist_dist, dist_zero_left, Real.norm_eq_abs,
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t) (by positivity)]
          rfl

private lemma unit_interval_sup_tail_le {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) {R : ℝ} (hR : 0 < R) :
    let P := fbmPathLaw hH_half hH1 σ
    P {w : FbmPathSpace | ∃ t ∈ Icc (0 : ℝ) 1, R < ‖w t‖} ≤
      ENNReal.ofReal ((3 * ‖σ‖ ^ 4 / (R * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4) *
        ∑' m : ℕ, ((2 : ℝ) ^ (2 - 4 * H)) ^ m) := by
  intro P
  let r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  let c : ℝ := R * (1 - r)
  have hc_pos : 0 < c := mul_pos hR (sub_pos.mpr hr_lt1)
  have hsub : {w : FbmPathSpace | ∃ t ∈ Icc (0 : ℝ) 1, R < ‖w t‖} ⊆
      ⋃ m : ℕ, ⋃ k ∈ Finset.range (2 ^ m),
        {w : FbmPathSpace | c * r ^ m <
          ‖w (((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ m) - w ((k : ℝ) * (2⁻¹ : ℝ) ^ m)‖} := by
    intro w ⟨t, ht, hwt⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hdyadic : ∀ (m k : ℕ), k ≤ 2 ^ m →
        ‖w ((k : ℝ) * (2⁻¹ : ℝ) ^ m)‖ ≤ ∑ l ∈ Finset.range (m + 1), c * r ^ l := by
      intro m
      induction m with
      | zero =>
          intro k hk
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
          · simp [hc_pos.le]
          · have h0 := hnot 0 0 Nat.zero_lt_one
            simpa using h0
      | succ m ih =>
          intro k hk
          rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · have hj : j ≤ 2 ^ m := by rw [pow_succ'] at hk; omega
            have hcast : ((j + j : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) = (j : ℝ) * (2⁻¹ : ℝ) ^ m := by
              push_cast; rw [pow_succ']; ring
            rw [hcast]
            exact (ih j hj).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.le_succ _)) fun _ _ _ ↦ by positivity)
          · have hj : j < 2 ^ m := by rw [pow_succ'] at hk; omega
            have hstep := hnot (m + 1) (2 * j) (by rw [pow_succ']; omega)
            have hcast : ((2 * j : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) = (j : ℝ) * (2⁻¹ : ℝ) ^ m := by
              push_cast; rw [pow_succ']; ring
            have hcast1 : (((2 * j : ℕ) : ℝ) + 1) * (2⁻¹ : ℝ) ^ (m + 1) =
                ((2 * j + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (m + 1) := by
              push_cast; ring
            rw [hcast1] at hstep
            rw [hcast] at hstep
            rw [Finset.sum_range_succ]
            have htri : ‖w (((2 * j + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (m + 1))‖ ≤
                ‖w (((2 * j + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (m + 1)) -
                  w ((j : ℝ) * (2⁻¹ : ℝ) ^ m)‖ + ‖w ((j : ℝ) * (2⁻¹ : ℝ) ^ m)‖ := by
              simpa [sub_add_cancel] using norm_add_le
                (w (((2 * j + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (m + 1)) - w ((j : ℝ) * (2⁻¹ : ℝ) ^ m))
                (w ((j : ℝ) * (2⁻¹ : ℝ) ^ m))
            calc
              ‖w (((2 * j + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (m + 1))‖
                  ≤ ‖w (((2 * j + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (m + 1)) -
                      w ((j : ℝ) * (2⁻¹ : ℝ) ^ m)‖ + ‖w ((j : ℝ) * (2⁻¹ : ℝ) ^ m)‖ := htri
              _ ≤ c * r ^ (m + 1) + ∑ l ∈ Finset.range (m + 1), c * r ^ l :=
                    add_le_add hstep (ih j hj.le)
              _ = (∑ l ∈ Finset.range (m + 1), c * r ^ l) + c * r ^ (m + 1) := add_comm _ _
    have hdyadic_le_R : ∀ (m k : ℕ), k ≤ 2 ^ m → ‖w ((k : ℝ) * (2⁻¹ : ℝ) ^ m)‖ ≤ R := by
      intro m k hk
      refine (hdyadic m k hk).trans ?_
      rw [← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
      have hgeom : (r ^ (m + 1) - 1) / (r - 1) = (1 - r ^ (m + 1)) / (1 - r) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [hgeom]
      dsimp [c]
      rw [mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr hr_lt1.ne')]
      exact mul_le_of_le_one_right hR.le (sub_le_self _ (pow_nonneg hr_pos.le _))
    have happrox : ∀ ε > 0, ∃ (m k : ℕ), k ≤ 2 ^ m ∧
        dist t ((k : ℝ) * (2⁻¹ : ℝ) ^ m) < ε := by
      intro ε hε
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
      let k : ℕ := ⌊t * (2 : ℝ) ^ m⌋₊
      have ht_nonneg : 0 ≤ t * (2 : ℝ) ^ m := mul_nonneg ht.1 (by positivity)
      have hk_le : k ≤ 2 ^ m := by
        rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat]
        refine (Nat.floor_le ht_nonneg).trans ?_
        nlinarith [ht.2, show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
      refine ⟨m, k, hk_le, ?_⟩
      have hfl1 : (k : ℝ) ≤ t * (2 : ℝ) ^ m := Nat.floor_le ht_nonneg
      have hfl2 : t * (2 : ℝ) ^ m < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hpow_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ m := by positivity
      rw [Real.dist_eq, abs_lt]
      constructor
      · have h1 : ((k : ℝ) - 1) * (2⁻¹ : ℝ) ^ m < t := by
          have : t * (2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ m = t := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
          have hkm : (k : ℝ) - 1 < t * (2 : ℝ) ^ m := by linarith
          linarith [mul_lt_mul_of_pos_right hkm hpow_pos]
        linarith
      · have h2 : t < ((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ m := by
          have : t * (2 : ℝ) ^ m * (2⁻¹ : ℝ) ^ m = t := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
          linarith [mul_lt_mul_of_pos_right hfl2 hpow_pos]
        linarith
    have hle_R : ‖w t‖ ≤ R := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcont := (continuous_norm.comp (map_continuous w)).tendsto t
      rw [Metric.tendsto_nhds] at hcont
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp (hcont ε hε)
      obtain ⟨m, k, hk, hdist⟩ := happrox δ hδ
      have hclose : dist ‖w ((k : ℝ) * (2⁻¹ : ℝ) ^ m)‖ ‖w t‖ < ε := by
        simpa only [Function.comp_apply] using hδ_lt (by simpa [dist_comm] using hdist)
      rw [Real.dist_eq, abs_lt] at hclose
      linarith [hdyadic_le_R m k hk]
    linarith
  have hpiece : ∀ (m k : ℕ),
      P {w : FbmPathSpace | c * r ^ m <
        ‖w (((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ m) - w ((k : ℝ) * (2⁻¹ : ℝ) ^ m)‖} ≤
      ENNReal.ofReal ((3 * ‖σ‖ ^ 4 / c ^ 4) * ((2 : ℝ) ^ (1 - 4 * H)) ^ m) := by
    intro m k
    let s₀ : ℝ := (k : ℝ) * (2⁻¹ : ℝ) ^ m
    let δm : ℝ := (2⁻¹ : ℝ) ^ m
    have hδm_pos : 0 < δm := by positivity
    have hshift : {w : FbmPathSpace | c * r ^ m <
        ‖w (((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ m) - w ((k : ℝ) * (2⁻¹ : ℝ) ^ m)‖} =
        wienerShift s₀ ⁻¹' {w : FbmPathSpace | c * r ^ m < ‖w δm‖} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, wienerShift_apply, s₀, δm]
      have harg : δm + s₀ = ((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ m := by dsimp [δm, s₀]; ring
      rw [harg]
    have hmp_eq : P (wienerShift s₀ ⁻¹' {w : FbmPathSpace | c * r ^ m < ‖w δm‖}) =
        P {w : FbmPathSpace | c * r ^ m < ‖w δm‖} :=
      (measurePreserving_wienerShift hH_half hH1 σ s₀).measure_preimage
        (isOpen_lt continuous_const
          (continuous_norm.comp (continuous_eval_FbmPathSpace δm))).measurableSet.nullMeasurableSet
    rw [hshift, hmp_eq]
    have hmeas_f : Measurable fun w : FbmPathSpace ↦ ENNReal.ofReal (‖w δm‖ ^ 4) := by fun_prop
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hmeas_f.aemeasurable
      (ENNReal.ofReal ((c * r ^ m) ^ 4))
    have hsubset : {w : FbmPathSpace | c * r ^ m < ‖w δm‖} ⊆
        {w : FbmPathSpace | ENNReal.ofReal ((c * r ^ m) ^ 4) ≤ ENNReal.ofReal (‖w δm‖ ^ 4)} := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw ⊢
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hw.le 4)
    have hpos_enn : ENNReal.ofReal ((c * r ^ m) ^ 4) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have htop_enn : ENNReal.ofReal ((c * r ^ m) ^ 4) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hle_div : P {w : FbmPathSpace | c * r ^ m < ‖w δm‖} ≤
        ENNReal.ofReal (3 * ‖σ‖ ^ 4 * |δm| ^ (4 * H)) / ENNReal.ofReal ((c * r ^ m) ^ 4) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hpos_enn) (Or.inl htop_enn), mul_comm]
      exact ((mul_le_mul_of_nonneg_left (measure_mono hsubset) zero_le).trans hmarkov).trans
        (lintegral_norm_pow_four_fbmPathLaw hH_half hH1 σ δm)
    refine hle_div.trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    rw [abs_of_pos hδm_pos]
    have hr4 : (r ^ m) ^ 4 = ((2⁻¹ : ℝ) ^ m) := by
      rw [pow_right_comm]
      congr 1
      dsimp [r]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul zero_le_two,
        show -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num,
        Real.rpow_neg zero_le_two, Real.rpow_one]
    have hpow4H : ((2⁻¹ : ℝ) ^ m) ^ (4 * H) = ((2 : ℝ) ^ (-4 * H)) ^ m := by
      have h2inv : (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_one]
      calc
        ((2⁻¹ : ℝ) ^ m) ^ (4 * H)
            = (((2 : ℝ) ^ (-1 : ℝ)) ^ ((m : ℕ) : ℝ)) ^ (4 * H) := by
                rw [h2inv, Real.rpow_natCast]
        _ = (2 : ℝ) ^ ((-1 : ℝ) * (m : ℝ) * (4 * H)) := by
              rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        _ = (2 : ℝ) ^ ((-4 * H) * (m : ℝ)) := by ring_nf
        _ = ((2 : ℝ) ^ (-4 * H)) ^ m := by
              rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
    calc
      3 * ‖σ‖ ^ 4 * δm ^ (4 * H) / (c * r ^ m) ^ 4
          = 3 * ‖σ‖ ^ 4 * ((2 : ℝ) ^ (-4 * H)) ^ m / (c ^ 4 * (2⁻¹ : ℝ) ^ m) := by
            rw [mul_pow, hr4]; dsimp [δm]; rw [hpow4H]
      _ = (3 * ‖σ‖ ^ 4 / c ^ 4) * (((2 : ℝ) ^ (-4 * H)) ^ m * (2 : ℝ) ^ m) := by
            rw [inv_pow, div_mul_eq_div_div, div_inv_eq_mul]
            ring
      _ = (3 * ‖σ‖ ^ 4 / c ^ 4) * ((2 : ℝ) ^ (1 - 4 * H)) ^ m := by
            rw [← mul_pow]
            congr 2
            calc
              (2 : ℝ) ^ (-4 * H) * 2
                  = (2 : ℝ) ^ (-4 * H) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (2 : ℝ) ^ (-4 * H + 1) := (Real.rpow_add zero_lt_two _ _).symm
              _ = (2 : ℝ) ^ (1 - 4 * H) := by ring_nf
  have hsumm_geom : Summable fun m : ℕ ↦ ((2 : ℝ) ^ (2 - 4 * H)) ^ m :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  calc
    P {w : FbmPathSpace | ∃ t ∈ Icc (0 : ℝ) 1, R < ‖w t‖}
        ≤ P (⋃ m : ℕ, ⋃ k ∈ Finset.range (2 ^ m),
            {w : FbmPathSpace | c * r ^ m <
              ‖w (((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ m) - w ((k : ℝ) * (2⁻¹ : ℝ) ^ m)‖}) :=
          measure_mono hsub
    _ ≤ ∑' m : ℕ, P (⋃ k ∈ Finset.range (2 ^ m),
          {w : FbmPathSpace | c * r ^ m <
            ‖w (((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ m) - w ((k : ℝ) * (2⁻¹ : ℝ) ^ m)‖}) :=
          measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ∑ k ∈ Finset.range (2 ^ m),
          P {w : FbmPathSpace | c * r ^ m <
            ‖w (((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ m) - w ((k : ℝ) * (2⁻¹ : ℝ) ^ m)‖} :=
          tsum_le_tsum fun m ↦ measure_biUnion_finset_le _ _
    _ ≤ ∑' m : ℕ, ∑ _k ∈ Finset.range (2 ^ m),
          ENNReal.ofReal ((3 * ‖σ‖ ^ 4 / c ^ 4) * ((2 : ℝ) ^ (1 - 4 * H)) ^ m) :=
          tsum_le_tsum fun m ↦ Finset.sum_le_sum fun k _ ↦ hpiece m k
    _ = ∑' m : ℕ, ENNReal.ofReal ((3 * ‖σ‖ ^ 4 / c ^ 4) * ((2 : ℝ) ^ (2 - 4 * H)) ^ m) := by
          refine tsum_congr fun m ↦ ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Nat.cast_pow, Nat.cast_ofNat]
          have hmul2 : (2 : ℝ) * (2 : ℝ) ^ (1 - 4 * H) = (2 : ℝ) ^ (2 - 4 * H) := by
            calc
              (2 : ℝ) * (2 : ℝ) ^ (1 - 4 * H)
                  = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - 4 * H) := by rw [Real.rpow_one]
              _ = (2 : ℝ) ^ (1 + (1 - 4 * H)) := (Real.rpow_add zero_lt_two _ _).symm
              _ = (2 : ℝ) ^ (2 - 4 * H) := by ring_nf
          calc
            (2 : ℝ) ^ m * ((3 * ‖σ‖ ^ 4 / c ^ 4) * ((2 : ℝ) ^ (1 - 4 * H)) ^ m)
                = (3 * ‖σ‖ ^ 4 / c ^ 4) * (((2 : ℝ) * (2 : ℝ) ^ (1 - 4 * H)) ^ m) := by
                  rw [mul_pow]; ring
            _ = (3 * ‖σ‖ ^ 4 / c ^ 4) * ((2 : ℝ) ^ (2 - 4 * H)) ^ m := by rw [hmul2]
    _ = ENNReal.ofReal ((3 * ‖σ‖ ^ 4 / c ^ 4) * ∑' m : ℕ, ((2 : ℝ) ^ (2 - 4 * H)) ^ m) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsumm_geom.mul_left _),
            tsum_mul_left]

/-- `\bar{\Omega}` (`subquadraticGrowthSet`) has full measure under `fbmPathLaw`. -/
theorem compl_subquadraticGrowthSet_null {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) :
    fbmPathLaw hH_half hH1 σ (subquadraticGrowthSet)ᶜ = 0 := by
  let P := fbmPathLaw hH_half hH1 σ
  let B : ℤ → Set FbmPathSpace := fun n ↦
    {w : FbmPathSpace | ∃ t ∈ Icc (n : ℝ) ((n : ℝ) + 1), 1 + (n : ℝ) ^ 2 < ‖w t‖}
  have hunit_meas : ∀ R : ℝ,
      MeasurableSet {w : FbmPathSpace | ∃ s ∈ Icc (0 : ℝ) 1, R < ‖w s‖} := by
    intro R
    have heq : {w : FbmPathSpace | ∃ s ∈ Icc (0 : ℝ) 1, R < ‖w s‖} =
        {w : FbmPathSpace | R < ‖w 0‖} ∪ {w : FbmPathSpace | R < ‖w 1‖} ∪
          ⋃ q : ℚ, if (q : ℝ) ∈ Ioo (0 : ℝ) 1 then {w : FbmPathSpace | R < ‖w q‖} else ∅ := by
      ext w
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨s, hs, hws⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · exact Or.inl (Or.inl hws)
        rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · exact Or.inl (Or.inr hws)
        have hopen : IsOpen ({t : ℝ | R < ‖w t‖} ∩ Ioo (0 : ℝ) 1) :=
          (isOpen_lt continuous_const (continuous_norm.comp (map_continuous w))).inter isOpen_Ioo
        obtain ⟨q, hq1, hq2⟩ :=
          Rat.denseRange_cast.exists_mem_open hopen ⟨s, hws, hs0, hs1⟩
        refine Or.inr ⟨q, ?_⟩
        simp only [hq2, ↓reduceIte]
        exact hq1
      · rintro ((hw0 | hw1) | ⟨q, hq⟩)
        · exact ⟨0, left_mem_Icc.mpr zero_le_one, hw0⟩
        · exact ⟨1, right_mem_Icc.mpr zero_le_one, hw1⟩
        · split_ifs at hq with hq_ioo
          · exact ⟨q, Ioo_subset_Icc_self hq_ioo, hq⟩
          · cases hq
    rw [heq]
    refine ((isOpen_lt continuous_const
      (continuous_norm.comp (continuous_eval_FbmPathSpace 0))).measurableSet.union
      (isOpen_lt continuous_const
        (continuous_norm.comp (continuous_eval_FbmPathSpace 1))).measurableSet).union ?_
    refine MeasurableSet.iUnion fun q ↦ ?_
    split_ifs
    · exact (isOpen_lt continuous_const
        (continuous_norm.comp (continuous_eval_FbmPathSpace q))).measurableSet
    · exact MeasurableSet.empty
  have hB_bound : ∀ n : ℤ,
      P (B n) ≤
        ENNReal.ofReal (‖σ‖ ^ 2 * |n| ^ (2 * H) / ((1 + (n : ℝ) ^ 2) / 2) ^ 2) +
        ENNReal.ofReal ((3 * ‖σ‖ ^ 4 /
          (((1 + (n : ℝ) ^ 2) / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4) *
          ∑' m : ℕ, ((2 : ℝ) ^ (2 - 4 * H)) ^ m) := by
    intro n
    let R : ℝ := (1 + (n : ℝ) ^ 2) / 2
    have hR : 0 < R := by dsimp [R]; positivity
    have hsub : B n ⊆ {w : FbmPathSpace | R < ‖w n‖} ∪
        wienerShift (n : ℝ) ⁻¹' {w : FbmPathSpace | ∃ s ∈ Icc (0 : ℝ) 1, R < ‖w s‖} := by
      intro w ⟨t, ht, hwt⟩
      by_cases hn : R < ‖w n‖
      · exact Or.inl hn
      · refine Or.inr ⟨t - n, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        simp only [wienerShift_apply, sub_add_cancel]
        have htri : ‖w t‖ ≤ ‖w t - w n‖ + ‖w n‖ := by
          simpa [sub_add_cancel] using norm_add_le (w t - w n) (w n)
        dsimp [R] at hn hwt ⊢
        linarith
    have hmarkov1 : P {w : FbmPathSpace | R < ‖w n‖} ≤
        ENNReal.ofReal (‖σ‖ ^ 2 * |n| ^ (2 * H) / R ^ 2) := by
      have hmeas : Measurable fun w : FbmPathSpace ↦ ENNReal.ofReal (‖w n‖ ^ 2) := by fun_prop
      have hm := mul_meas_ge_le_lintegral₀ (μ := P) hmeas.aemeasurable (ENNReal.ofReal (R ^ 2))
      have hsub1 : {w : FbmPathSpace | R < ‖w n‖} ⊆
          {w : FbmPathSpace | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖w n‖ ^ 2)} :=
        fun w hw ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR.le (le_of_lt hw) 2)
      have hlint : ∫⁻ w : FbmPathSpace, ENNReal.ofReal (‖w n‖ ^ 2) ∂P =
          ENNReal.ofReal (‖σ‖ ^ 2 * |n| ^ (2 * H)) := by
        have hint : Integrable (fun w : FbmPathSpace ↦ ‖w n‖ ^ 2) P := by
          refine ⟨(by fun_prop : Measurable fun w : FbmPathSpace ↦ ‖w n‖ ^ 2).aestronglyMeasurable,
            ?_⟩
          unfold HasFiniteIntegral
          have hnn : (fun w : FbmPathSpace ↦ ‖‖w n‖ ^ 2‖ₑ) =
              fun w ↦ ENNReal.ofReal (‖w n‖ ^ 2) := by
            ext w; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
          rw [hnn]
          have hle_14 : ∫⁻ w : FbmPathSpace, ENNReal.ofReal (‖w n‖ ^ 2) ∂P ≤
              ∫⁻ w : FbmPathSpace, (1 + ENNReal.ofReal (‖w n‖ ^ 4)) ∂P := by
            refine lintegral_mono fun w ↦ ?_
            have hsq4 : ‖w n‖ ^ 2 ≤ 1 + ‖w n‖ ^ 4 := by nlinarith [sq_nonneg (‖w n‖ ^ 2 - 1)]
            calc
              ENNReal.ofReal (‖w n‖ ^ 2) ≤ ENNReal.ofReal (1 + ‖w n‖ ^ 4) :=
                ENNReal.ofReal_le_ofReal hsq4
              _ = 1 + ENNReal.ofReal (‖w n‖ ^ 4) := by
                rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
          refine hle_14.trans_lt ?_
          rw [lintegral_add_left measurable_const, lintegral_const]
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.one_lt_top (measure_lt_top P _),
            (lintegral_norm_pow_four_fbmPathLaw hH_half hH1 σ n).trans_lt ENNReal.ofReal_lt_top⟩
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
          integral_sq_norm_fbmPathLaw hH_half hH1 σ n, Int.cast_abs]
      have hpos : ENNReal.ofReal (R ^ 2) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact ((mul_le_mul_of_nonneg_left (measure_mono hsub1) zero_le).trans hm).trans
        (le_of_eq hlint)
    calc
      P (B n) ≤ P {w : FbmPathSpace | R < ‖w n‖} +
          P (wienerShift (n : ℝ) ⁻¹' {w : FbmPathSpace | ∃ s ∈ Icc (0 : ℝ) 1, R < ‖w s‖}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ = P {w : FbmPathSpace | R < ‖w n‖} +
          P {w : FbmPathSpace | ∃ s ∈ Icc (0 : ℝ) 1, R < ‖w s‖} := by
          rw [(measurePreserving_wienerShift hH_half hH1 σ n).measure_preimage
            (hunit_meas R).nullMeasurableSet]
      _ ≤ _ := add_le_add hmarkov1 (unit_interval_sup_tail_le hH_half hH1 σ hR)
  let G : ℝ := ∑' m : ℕ, ((2 : ℝ) ^ (2 - 4 * H)) ^ m
  let C_tail : ℝ := 4 * ‖σ‖ ^ 2 +
    (3 * ‖σ‖ ^ 4 / ((1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4) * G
  have hB_nat_le : ∀ (s : ℝ) (n : ℕ), 1 ≤ n →
      P (B (if s = 1 then (n : ℤ) else -(n : ℤ))) ≤
        ENNReal.ofReal (C_tail * (1 / ((n : ℝ) ^ 2))) := by
    intro s n hn
    let k : ℤ := if s = 1 then (n : ℤ) else -(n : ℤ)
    have hk_sq : (k : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      dsimp [k]; split_ifs <;> simp
    have hk_abs : |(k : ℝ)| = (n : ℝ) := by
      dsimp [k]; split_ifs <;> simp
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hR_ge : (n : ℝ) ^ 2 / 2 ≤ (1 + (k : ℝ) ^ 2) / 2 := by rw [hk_sq]; linarith
    have h1 : ‖σ‖ ^ 2 * |(k : ℝ)| ^ (2 * H) / ((1 + (k : ℝ) ^ 2) / 2) ^ 2 ≤
        4 * ‖σ‖ ^ 2 * (1 / ((n : ℝ) ^ 2)) := by
      have hp1 : |(k : ℝ)| ^ (2 * H) ≤ (n : ℝ) ^ 2 := by
        rw [hk_abs, ← Real.rpow_natCast (n : ℝ) 2, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hp2 : ((n : ℝ) ^ 2 / 2) ^ 2 ≤ ((1 + (k : ℝ) ^ 2) / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hR_ge 2
      have hstep1 : ‖σ‖ ^ 2 * |(k : ℝ)| ^ (2 * H) / ((1 + (k : ℝ) ^ 2) / 2) ^ 2 ≤
          ‖σ‖ ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 / 2) ^ 2 := by
        calc
          ‖σ‖ ^ 2 * |(k : ℝ)| ^ (2 * H) / ((1 + (k : ℝ) ^ 2) / 2) ^ 2
              ≤ ‖σ‖ ^ 2 * (n : ℝ) ^ 2 / ((1 + (k : ℝ) ^ 2) / 2) ^ 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp1 (sq_nonneg _)) (by positivity)
          _ ≤ ‖σ‖ ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 / 2) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hp2
      refine hstep1.trans_eq ?_
      field_simp [hn_pos.ne']
      ring
    have h2 : (3 * ‖σ‖ ^ 4 /
        (((1 + (k : ℝ) ^ 2) / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4) * G ≤
        ((3 * ‖σ‖ ^ 4 / ((1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4) * G) *
          (1 / ((n : ℝ) ^ 2)) := by
      have hr1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
      have hG_nonneg : 0 ≤ G := tsum_nonneg fun _ ↦ by positivity
      have hbase4 :
          ((1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4 * (n : ℝ) ^ 2 ≤
          (((1 + (k : ℝ) ^ 2) / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4 := by
        have h1_le_sq : (n : ℝ) ^ 2 ≤ (1 + (k : ℝ) ^ 2) ^ 4 := by
          rw [hk_sq]
          nlinarith [sq_nonneg ((n : ℝ) ^ 2)]
        have hrew : (((1 + (k : ℝ) ^ 2) / 2) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4 =
            ((1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4 * (1 + (k : ℝ) ^ 2) ^ 4 := by
          ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left h1_le_sq (by positivity)
      have hden_pos : 0 < ((1 / 2 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))) ^ 4 *
          (n : ℝ) ^ 2 := by positivity
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3 * ‖σ‖ ^ 4) hden_pos hbase4
      have hmulG := mul_le_mul_of_nonneg_right hdiv hG_nonneg
      refine hmulG.trans_eq ?_
      rw [div_mul_eq_div_div]
      ring
    refine (hB_bound k).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Int.cast_abs]
    have hsum_le := add_le_add h1 h2
    refine hsum_le.trans_eq ?_
    dsimp only [C_tail, G]
    ring
  have hsumm_inv : Summable fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have htsum_tail_ne_top :
      (∑' n : ℕ, if n = 0 then P (B 0) else ENNReal.ofReal (C_tail * (1 / ((n : ℝ) ^ 2)))) ≠
        ⊤ := by
    let f_enn : ℕ → ℝ≥0∞ :=
      fun n ↦ if n = 0 then P (B 0) else ENNReal.ofReal (C_tail * (1 / ((n : ℝ) ^ 2)))
    change (∑' n : ℕ, f_enn n) ≠ ⊤
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have hf0 : f_enn 0 < ⊤ := measure_lt_top P (B 0)
    have hshift_summ : Summable fun n : ℕ ↦ C_tail * (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (hsumm_inv.mul_left C_tail).comp_injective (add_left_injective 1)
    have htail_eq : (∑' n : ℕ, f_enn (n + 1)) =
        ENNReal.ofReal (∑' n : ℕ, C_tail * (1 / (((n + 1 : ℕ) : ℝ) ^ 2))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hshift_summ]
      refine tsum_congr fun n ↦ ?_
      simp [f_enn]
    rw [htail_eq]
    exact (ENNReal.add_lt_top.mpr ⟨hf0, ENNReal.ofReal_lt_top⟩).ne
  have hlim_pos : P (limsup (fun n : ℕ ↦ B (n : ℤ)) atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero ?_
    refine ne_top_of_le_ne_top htsum_tail_ne_top (tsum_le_tsum fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      simpa using hB_nat_le 1 n (Nat.pos_of_ne_zero hn)
  have hlim_neg : P (limsup (fun n : ℕ ↦ B (-(n : ℤ))) atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero ?_
    refine ne_top_of_le_ne_top htsum_tail_ne_top (tsum_le_tsum fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
      simpa [hneg1] using hB_nat_le (-1) n (Nat.pos_of_ne_zero hn)
  have hcompl_sub : (subquadraticGrowthSet)ᶜ ⊆
      limsup (fun n : ℕ ↦ B (n : ℤ)) atTop ∪ limsup (fun n : ℕ ↦ B (-(n : ℤ))) atTop := by
    intro w hw
    by_contra hnot
    simp only [Set.mem_union, not_or, Filter.mem_limsup_iff_frequently_mem,
      Filter.not_frequently] at hnot
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hnot.1
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hnot.2
    let N₀ : ℕ := max N₁ N₂ + 1
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_Icc (a := -(N₀ : ℝ)) (b := (N₀ : ℝ))).exists_bound_of_continuousOn
        (map_continuous w).continuousOn
    let C : ℝ := max (max M₀ 0) 4
    apply hw
    refine ⟨C, by positivity, fun t ↦ ?_⟩
    by_cases hmid : -(N₀ : ℝ) ≤ t ∧ t ≤ (N₀ : ℝ)
    · have h1 := hM₀ t hmid
      have hC1 : M₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
      have hC2 : 0 ≤ C := by positivity
      nlinarith [sq_nonneg t]
    · by_cases ht_pos : (N₀ : ℝ) < t
      · let n : ℕ := ⌊t⌋₊
        have hn_ge : N₀ ≤ n := Nat.le_floor (by linarith)
        have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) hn_ge
        have hnotB := hN₁ n hn1
        simp only [B, Int.cast_natCast, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnotB
        have hmem : t ∈ Icc (n : ℝ) ((n : ℝ) + 1) :=
          ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one t).le⟩
        have hwt := hnotB t hmem
        have hn_le_t : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hC_ge1 : 1 ≤ C := le_trans (by norm_num) (le_max_right (max M₀ 0) 4)
        nlinarith [sq_nonneg t]
      · have ht_lt : t < -(N₀ : ℝ) := by
          by_contra hge
          exact hmid ⟨not_lt.mp hge, not_lt.mp ht_pos⟩
        let n : ℕ := ⌊-t⌋₊ + 1
        have hn_ge : N₀ < n := Nat.lt_succ_of_le (Nat.le_floor (by linarith))
        have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) hn_ge.le
        have hnotB := hN₂ n hn2
        simp only [B, Int.cast_neg, Int.cast_natCast, Set.mem_ofPred_eq, not_exists,
          not_and, not_lt] at hnotB
        have hfl1 : (⌊-t⌋₊ : ℝ) ≤ -t := Nat.floor_le (by linarith)
        have hfl2 : -t < (⌊-t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (-t)
        have hn_cast : (n : ℝ) = (⌊-t⌋₊ : ℝ) + 1 := by dsimp [n]; push_cast; ring
        have hmem : t ∈ Icc (-(n : ℝ)) (-(n : ℝ) + 1) := ⟨by linarith, by linarith⟩
        have hwt := hnotB t hmem
        have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by
          have : 1 ≤ N₀ := Nat.succ_pos _
          exact_mod_cast this
        have hn_le : (n : ℝ) ≤ -t + 1 := by linarith
        have hn_sq : (n : ℝ) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
        have hC_ge4 : 4 ≤ C := le_max_right _ _
        nlinarith [sq_nonneg t]
  exact measure_mono_null hcompl_sub (measure_union_null hlim_pos hlim_neg)

/-- Positive measurable random variable `ρ₀ : FbmPathSpace → ℝ` bounding `‖ω(t)‖ / (1 + t²)` on
`subquadraticGrowthSet`. -/
noncomputable def growthBoundRV (ω : FbmPathSpace) : ℝ :=
  1 + max 0 (⨆ q : ℚ, ‖ω q‖ / (1 + (q : ℝ) ^ 2))

lemma growthBoundRV_pos (ω : FbmPathSpace) : 0 < growthBoundRV ω := by
  have h0 : 0 ≤ max 0 (⨆ q : ℚ, ‖ω q‖ / (1 + (q : ℝ) ^ 2)) := le_max_left _ _
  dsimp [growthBoundRV]
  linarith

lemma one_le_growthBoundRV (ω : FbmPathSpace) : 1 ≤ growthBoundRV ω := by
  have h0 : 0 ≤ max 0 (⨆ q : ℚ, ‖ω q‖ / (1 + (q : ℝ) ^ 2)) := le_max_left _ _
  dsimp [growthBoundRV]
  linarith

lemma measurable_growthBoundRV : Measurable growthBoundRV := by
  unfold growthBoundRV
  refine measurable_const.add (measurable_const.max (Measurable.iSup fun q : ℚ ↦ ?_))
  exact (continuous_norm.comp (continuous_eval_FbmPathSpace q)).measurable.div_const _

private lemma bddAbove_growthRatios {ω : FbmPathSpace} (hω : ω ∈ subquadraticGrowthSet) :
    BddAbove (Set.range fun q : ℚ ↦ ‖ω q‖ / (1 + (q : ℝ) ^ 2)) := by
  rcases hω with ⟨C, _, hC⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (div_le_iff₀ (by positivity)).mpr (hC q)

/-- Quadratic growth bound on `subquadraticGrowthSet`: `‖W(t, ω)‖ ≤ ρ₀(ω)(1 + t²)` for all
`t ∈ ℝ` and `ω ∈ subquadraticGrowthSet`. -/
lemma norm_le_growthBoundRV {ω : FbmPathSpace} (hω : ω ∈ subquadraticGrowthSet) (t : ℝ) :
    ‖ω t‖ ≤ growthBoundRV ω * (1 + t ^ 2) := by
  have hbdd := bddAbove_growthRatios hω
  have hq_le : ∀ q : ℚ, ‖ω q‖ ≤ growthBoundRV ω * (1 + (q : ℝ) ^ 2) := by
    intro q
    rw [← div_le_iff₀ (by positivity)]
    have hci : ‖ω q‖ / (1 + (q : ℝ) ^ 2) ≤ ⨆ r : ℚ, ‖ω r‖ / (1 + (r : ℝ) ^ 2) :=
      le_ciSup hbdd q
    dsimp [growthBoundRV]
    linarith [le_max_right (0 : ℝ) (⨆ r : ℚ, ‖ω r‖ / (1 + (r : ℝ) ^ 2))]
  have hcont : Continuous fun s : ℝ ↦ growthBoundRV ω * (1 + s ^ 2) - ‖ω s‖ :=
    (continuous_const.mul (continuous_const.add (continuous_id.pow 2))).sub
      (continuous_norm.comp (map_continuous ω))
  have hcl : IsClosed {s : ℝ | 0 ≤ growthBoundRV ω * (1 + s ^ 2) - ‖ω s‖} :=
    isClosed_le continuous_const hcont
  have hsub_univ : Set.range (Rat.cast : ℚ → ℝ) ⊆
      {s : ℝ | 0 ≤ growthBoundRV ω * (1 + s ^ 2) - ‖ω s‖} := by
    rintro _ ⟨q, rfl⟩
    exact sub_nonneg.mpr (hq_le q)
  exact sub_nonneg.mp (hcl.closure_subset_iff.mpr hsub_univ (Rat.denseRange_cast t))

lemma growthBoundRV_wienerShift_le {ω : FbmPathSpace} (hω : ω ∈ subquadraticGrowthSet) (t : ℝ) :
    growthBoundRV (wienerShift t ω) ≤ 4 * growthBoundRV ω * (1 + t ^ 2) := by
  have hsup_le : (⨆ q : ℚ, ‖wienerShift t ω q‖ / (1 + (q : ℝ) ^ 2)) ≤
      3 * growthBoundRV ω * (1 + t ^ 2) := by
    refine ciSup_le fun q ↦ ?_
    rw [div_le_iff₀ (by positivity), wienerShift_apply]
    have hsq : 1 + ((q : ℝ) + t) ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + (q : ℝ) ^ 2) := by
      nlinarith [sq_nonneg (q : ℝ), sq_nonneg t, sq_nonneg ((q : ℝ) - t)]
    have h1 := norm_le_growthBoundRV hω ((q : ℝ) + t)
    have h2 := norm_le_growthBoundRV hω t
    have hr_pos := growthBoundRV_pos ω
    have hterm1 : growthBoundRV ω * (1 + ((q : ℝ) + t) ^ 2) ≤
        growthBoundRV ω * (2 * (1 + t ^ 2) * (1 + (q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq hr_pos.le
    have hterm2 : growthBoundRV ω * (1 + t ^ 2) ≤
        growthBoundRV ω * (1 + t ^ 2) * (1 + (q : ℝ) ^ 2) :=
      le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (q : ℝ)])
    calc
      ‖ω ((q : ℝ) + t) - ω t‖ ≤ ‖ω ((q : ℝ) + t)‖ + ‖ω t‖ := norm_sub_le _ _
      _ ≤ growthBoundRV ω * (1 + ((q : ℝ) + t) ^ 2) + growthBoundRV ω * (1 + t ^ 2) :=
            add_le_add h1 h2
      _ ≤ growthBoundRV ω * (2 * (1 + t ^ 2) * (1 + (q : ℝ) ^ 2)) +
            growthBoundRV ω * (1 + t ^ 2) * (1 + (q : ℝ) ^ 2) :=
            add_le_add hterm1 hterm2
      _ = 3 * growthBoundRV ω * (1 + t ^ 2) * (1 + (q : ℝ) ^ 2) := by ring
  have hr_ge1 := one_le_growthBoundRV ω
  have ht_ge1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hmax : max 0 (⨆ q : ℚ, ‖wienerShift t ω q‖ / (1 + (q : ℝ) ^ 2)) ≤
      3 * growthBoundRV ω * (1 + t ^ 2) :=
    max_le (by have := growthBoundRV_pos ω; positivity) hsup_le
  have hprod_ge1 : 1 ≤ growthBoundRV ω * (1 + t ^ 2) :=
    one_le_mul_of_one_le_of_one_le hr_ge1 ht_ge1
  change 1 + max 0 (⨆ q : ℚ, ‖wienerShift t ω q‖ / (1 + (q : ℝ) ^ 2)) ≤
      4 * growthBoundRV ω * (1 + t ^ 2)
  linarith

/-- `growthBoundRV` (`ρ₀`) is a tempered positive random variable over `(FbmPathSpace, ℱ, ℙ, θ)`. -/
theorem isTemperedPositiveRV_growthBoundRV {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) :
    IsTemperedPositiveRV wienerShift (fbmPathLaw hH_half hH1 σ) growthBoundRV where
  measurable := measurable_growthBoundRV
  pos := growthBoundRV_pos
  tendsto_top := by
    have hae : ∀ᵐ ω ∂(fbmPathLaw hH_half hH1 σ), ω ∈ subquadraticGrowthSet := by
      rw [ae_iff]
      exact compl_subquadraticGrowthSet_null hH_half hH1 σ
    filter_upwards [hae] with ω hω
    have hr_ge1 := one_le_growthBoundRV ω
    have htend_u : Tendsto (fun u : ℝ ↦ Real.log (4 * growthBoundRV ω * (1 + u ^ 2)) / u)
        atTop (𝓝 0) := by
      let C : ℝ := 8 * growthBoundRV ω
      have hC : 0 < C := by have := growthBoundRV_pos ω; positivity
      have hdom : ∀ᶠ u : ℝ in atTop,
          Real.log (4 * growthBoundRV ω * (1 + u ^ 2)) / u ≤
            Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu_pos : 0 < u := by linarith
        have hu_sq : 1 ≤ u ^ 2 := by nlinarith
        have harg : 4 * growthBoundRV ω * (1 + u ^ 2) ≤ C * u ^ 2 := by
          dsimp [C]; have := growthBoundRV_pos ω; nlinarith
        have hlog1 : Real.log (4 * growthBoundRV ω * (1 + u ^ 2)) ≤ Real.log (C * u ^ 2) :=
          Real.log_le_log (by have := growthBoundRV_pos ω; positivity) harg
        rw [Real.log_mul hC.ne' (pow_ne_zero 2 hu_pos.ne'), Real.log_pow, Nat.cast_ofNat] at hlog1
        have hsqrt : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
          have h1 : Real.log (u ^ (1 / 2 : ℝ)) ≤ u ^ (1 / 2 : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)
          rw [Real.log_rpow hu_pos] at h1
          linarith
        have hdiv : Real.log u / u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
          rw [div_le_iff₀ hu_pos]
          calc
            Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := hsqrt
            _ = 2 * (u ^ (-(1 / 2 : ℝ)) * u ^ (1 : ℝ)) := by
                  rw [← Real.rpow_add hu_pos]; congr 2; norm_num
            _ = 2 * u ^ (-(1 / 2 : ℝ)) * u := by rw [Real.rpow_one]; ring
        calc
          Real.log (4 * growthBoundRV ω * (1 + u ^ 2)) / u
              ≤ (Real.log C + 2 * Real.log u) / u := div_le_div_of_nonneg_right hlog1 hu_pos.le
          _ = Real.log C / u + 2 * (Real.log u / u) := by ring
          _ ≤ Real.log C / u + 2 * (2 * u ^ (-(1 / 2 : ℝ))) := by linarith
          _ = Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ)) := by ring
      have hzero : Tendsto (fun u : ℝ ↦ Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 4)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ hdom
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg u])) hu.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_u ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [abs_of_pos ht]
      exact div_nonneg (Real.log_nonneg (one_le_growthBoundRV _)) ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [abs_of_pos ht]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (growthBoundRV_pos _) (growthBoundRV_wienerShift_le hω t)) ht.le
  tendsto_bot := by
    have hae : ∀ᵐ ω ∂(fbmPathLaw hH_half hH1 σ), ω ∈ subquadraticGrowthSet := by
      rw [ae_iff]
      exact compl_subquadraticGrowthSet_null hH_half hH1 σ
    filter_upwards [hae] with ω hω
    have hr_ge1 := one_le_growthBoundRV ω
    have htend_u : Tendsto (fun u : ℝ ↦ Real.log (4 * growthBoundRV ω * (1 + u ^ 2)) / u)
        atTop (𝓝 0) := by
      let C : ℝ := 8 * growthBoundRV ω
      have hC : 0 < C := by have := growthBoundRV_pos ω; positivity
      have hdom : ∀ᶠ u : ℝ in atTop,
          Real.log (4 * growthBoundRV ω * (1 + u ^ 2)) / u ≤
            Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu_pos : 0 < u := by linarith
        have hu_sq : 1 ≤ u ^ 2 := by nlinarith
        have harg : 4 * growthBoundRV ω * (1 + u ^ 2) ≤ C * u ^ 2 := by
          dsimp [C]; have := growthBoundRV_pos ω; nlinarith
        have hlog1 : Real.log (4 * growthBoundRV ω * (1 + u ^ 2)) ≤ Real.log (C * u ^ 2) :=
          Real.log_le_log (by have := growthBoundRV_pos ω; positivity) harg
        rw [Real.log_mul hC.ne' (pow_ne_zero 2 hu_pos.ne'), Real.log_pow, Nat.cast_ofNat] at hlog1
        have hsqrt : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
          have h1 : Real.log (u ^ (1 / 2 : ℝ)) ≤ u ^ (1 / 2 : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)
          rw [Real.log_rpow hu_pos] at h1
          linarith
        have hdiv : Real.log u / u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
          rw [div_le_iff₀ hu_pos]
          calc
            Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := hsqrt
            _ = 2 * (u ^ (-(1 / 2 : ℝ)) * u ^ (1 : ℝ)) := by
                  rw [← Real.rpow_add hu_pos]; congr 2; norm_num
            _ = 2 * u ^ (-(1 / 2 : ℝ)) * u := by rw [Real.rpow_one]; ring
        calc
          Real.log (4 * growthBoundRV ω * (1 + u ^ 2)) / u
              ≤ (Real.log C + 2 * Real.log u) / u := div_le_div_of_nonneg_right hlog1 hu_pos.le
          _ = Real.log C / u + 2 * (Real.log u / u) := by ring
          _ ≤ Real.log C / u + 2 * (2 * u ^ (-(1 / 2 : ℝ))) := by linarith
          _ = Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ)) := by ring
      have hzero : Tendsto (fun u : ℝ ↦ Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 4)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ hdom
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg u])) hu.le
    have htend_abs : Tendsto (fun t : ℝ ↦ Real.log (4 * growthBoundRV ω * (1 + |t| ^ 2)) / |t|)
        atBot (𝓝 0) :=
      htend_u.comp tendsto_abs_atBot_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_abs ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      exact div_nonneg (Real.log_nonneg (one_le_growthBoundRV _)) (abs_pos.mpr ht.ne).le
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      have habs_pos : 0 < |t| := abs_pos.mpr ht.ne
      refine div_le_div_of_nonneg_right
        (Real.log_le_log (growthBoundRV_pos _) ?_) habs_pos.le
      calc
        growthBoundRV (wienerShift t ω) ≤ 4 * growthBoundRV ω * (1 + t ^ 2) :=
          growthBoundRV_wienerShift_le hω t
        _ = 4 * growthBoundRV ω * (1 + |t| ^ 2) := by rw [sq_abs]

end SubquadraticGrowth

end Papers.arxiv_1408_6128
