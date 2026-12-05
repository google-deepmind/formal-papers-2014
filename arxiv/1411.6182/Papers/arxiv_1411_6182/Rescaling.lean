module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyun Ma, Hongliang Gao, Tianlan Chen,
   "Spectrum structure for eigenvalue problems involving mean curvature operators in Euclidean
   and Minkowski spaces", arXiv:1411.6182 (v1), https://arxiv.org/abs/1411.6182. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1411_6182.NodalPeriodicity

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Interval Rescaling `[0, 1 / n] ↔ [0, 1]` for `arXiv:1411.6182v1`

This module establishes the bijective rescaling correspondence between `S^+_n`-solutions of
`(1.4)` at `(κ, λ)` and `S^+_1`-solutions at `(n² κ, λ / n²)` via `v(y) = u(y / n)` and
alternating tiling `u(x) = (-1)^m v(n x - m)`.

## Main declarations

* `rescaleDown`, `rescaleDown_isNodalCurvatureSol`: restriction from `[0, 1/n]` to `[0, 1]`.
* `rescaleUp`, `rescaleUp_isNodalCurvatureSol`: alternating tiling from `[0, 1]` to `[0, 1]`.
* `rescaleDown_rescaleUp`, `rescaleUp_rescaleDown`, `nodal_norm_eq_first_hump_norm`: mutual
  inverse identities and equality of $L^\infty$ norms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 3 (`main.tex:520-558`): transformations `(3.1)`–`(3.4)`.
* Section 5 (`main.tex:825-856`): transformations `(5.9)`–`(5.12)`.
-/

public section

open Filter Set Topology
open scoped ContDiff Real Topology

namespace Papers.arxiv_1411_6182

/-! ### Punctured-Neighborhood Derivative Lemma and Reflection -/

private lemma hasDerivAt_of_continuousAt_of_nhdsNE {f g : ℝ → ℝ} {c δ : ℝ}
    (hδ : 0 < δ) (hf : ContinuousAt f c) (hg : ContinuousAt g c)
    (hd : ∀ t ∈ Set.Ioo (c - δ) (c + δ), t ≠ c → HasDerivAt f (g t) t) :
    HasDerivAt f (g c) c := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hg_ball⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun x hne hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hlt_δ : |x - c| < δ := hdist.trans_le (min_le_left _ _)
  have hd_mem : ∀ t ∈ Set.Icc (min c x) (max c x), t ≠ c →
      t ∈ Set.Ioo (c - δ) (c + δ) := by
    intro t ht _
    have h1 : |t - c| ≤ |x - c| := by
      rcases le_total c x with hcx | hxc
      · rw [min_eq_left hcx, max_eq_right hcx] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hcx)]
        linarith [ht.2]
      · rw [min_eq_right hxc, max_eq_left hxc] at ht
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hxc)]
        linarith [ht.1]
    exact Set.mem_Ioo.mpr ⟨by linarith [abs_lt.mp (h1.trans_lt hlt_δ)],
      by linarith [abs_lt.mp (h1.trans_lt hlt_δ)]⟩
  have hf_on : ContinuousOn f (Set.Icc (min c x) (max c x)) := by
    intro t ht
    by_cases htc : t = c
    · subst htc
      exact hf.continuousWithinAt
    · exact (hd t (hd_mem t ht htc) htc).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hxc | hcx
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f g hxc
      (by rwa [min_eq_right hxc.le, max_eq_left hxc.le] at hf_on)
      fun t ht ↦ hd t (hd_mem t (by
        rw [min_eq_right hxc.le, max_eq_left hxc.le]
        exact Set.Ioo_subset_Icc_self ht) ht.2.ne) ht.2.ne
    have hξ_dist : dist ξ c < δ₁ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hξ.2)]
      have : |x - c| = c - x := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hxc)]
      have hlt_δ₁ : |x - c| < δ₁ := hdist.trans_le (min_le_right _ _)
      linarith [hξ.1]
    have hslope' : slope f c x = g ξ := by
      rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact hslope.symm
    rw [Real.dist_eq, hslope']
    simpa [Real.dist_eq] using hg_ball hξ_dist
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f g hcx
      (by rwa [min_eq_left hcx.le, max_eq_right hcx.le] at hf_on)
      fun t ht ↦ hd t (hd_mem t (by
        rw [min_eq_left hcx.le, max_eq_right hcx.le]
        exact Set.Ioo_subset_Icc_self ht) ht.1.ne') ht.1.ne'
    have hξ_dist : dist ξ c < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      have : |x - c| = x - c := abs_of_pos (sub_pos.mpr hcx)
      have hlt_δ₁ : |x - c| < δ₁ := hdist.trans_le (min_le_right _ _)
      linarith [hξ.2]
    have hslope' : slope f c x = g ξ := by
      rw [slope_def_field]
      exact hslope.symm
    rw [Real.dist_eq, hslope']
    simpa [Real.dist_eq] using hg_ball hξ_dist


/-! ### Rescaling Correspondence `[0, 1 / n] ↔ [0, 1]` -/

/-- Rescale `u ∈ C^2([0, 1])` on `[0, 1/n]` to `v(y) = u(y / n)` on `[0, 1]`
(`(3.2)` / `(5.10)`). -/
noncomputable def rescaleDown (n : ℕ) (hn : 0 < n) (u : ContDiffIcc 2 0 1 ℝ) :
    ContDiffIcc 2 0 1 ℝ :=
  ContDiffIcc.ofJet
    (J := fun m t ↦
      if m = 0 then u.extend (t / n)
      else if m = 1 then (n : ℝ)⁻¹ * u.derivMap 1 (Set.projIcc 0 1 zero_le_one (t / n))
      else ((n : ℝ)⁻¹) ^ 2 * u.derivMap 2 (Set.projIcc 0 1 zero_le_one (t / n)))
    zero_lt_one
    (fun j hj ↦ by
      rcases j with _ | _ | _ | j
      · simp only [↓reduceIte]
        exact (u.continuous_extend.comp (continuous_id.div_const _)).continuousOn
      · simp only [↓reduceIte, Nat.reduceEqDiff]
        exact (continuous_const.mul ((u.derivMap 1).continuous.comp
          (continuous_projIcc.comp (continuous_id.div_const _)))).continuousOn
      · simp only [↓reduceIte, Nat.reduceEqDiff]
        exact (continuous_const.mul ((u.derivMap 2).continuous.comp
          (continuous_projIcc.comp (continuous_id.div_const _)))).continuousOn
      · exfalso; omega)
    (fun j hj t ht ↦ by
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmap : t / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos ht.1 hn_posR, ?_⟩
        rw [div_lt_one hn_posR]
        exact ht.2.trans_le (by exact_mod_cast hn)
      have hlin : HasDerivAt (fun s : ℝ ↦ s / (n : ℝ)) ((n : ℝ)⁻¹) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' t).mul_const ((n : ℝ)⁻¹)
      rcases j with _ | _ | j
      · have hd := (hasDerivAt_extend_Ioo zero_lt_one u hmap).scomp t hlin
        refine hd.congr_deriv ?_
        change (n : ℝ)⁻¹ * u.derivMap 1 ⟨t / n, Set.Ioo_subset_Icc_self hmap⟩ =
          (n : ℝ)⁻¹ * u.derivMap 1 (Set.projIcc 0 1 zero_le_one (t / n))
        rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmap)]
      · have hd := ((hasDerivAt_derivMap1_Ioo zero_lt_one u hmap).scomp t hlin).const_mul
            ((n : ℝ)⁻¹)
        refine hd.congr_deriv ?_
        change (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * u.derivMap 2 ⟨t / n, Set.Ioo_subset_Icc_self hmap⟩) =
          ((n : ℝ)⁻¹) ^ 2 * u.derivMap 2 (Set.projIcc 0 1 zero_le_one (t / n))
        rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmap)]
        ring
      · exfalso; omega)

@[simp]
theorem rescaleDown_apply (n : ℕ) (hn : 0 < n) (u : ContDiffIcc 2 0 1 ℝ)
    (y : Set.Icc (0 : ℝ) 1) :
    rescaleDown n hn u y =
      u ⟨y.1 / n, ⟨div_nonneg y.2.1 (Nat.cast_nonneg n),
        div_le_one_of_le₀ (y.2.2.trans (by exact_mod_cast hn)) (Nat.cast_nonneg n)⟩⟩ := by
  rw [rescaleDown, ContDiffIcc.ofJet_apply]
  simp only [↓reduceIte]
  exact u.extend_of_mem ⟨div_nonneg y.2.1 (Nat.cast_nonneg n),
    div_le_one_of_le₀ (y.2.2.trans (by exact_mod_cast hn)) (Nat.cast_nonneg n)⟩

theorem rescaleDown_derivMap_one (n : ℕ) (hn : 0 < n) (u : ContDiffIcc 2 0 1 ℝ)
    (y : Set.Icc (0 : ℝ) 1) :
    (rescaleDown n hn u).derivMap 1 y =
      (n : ℝ)⁻¹ * u.derivMap 1 ⟨y.1 / n, ⟨div_nonneg y.2.1 (Nat.cast_nonneg n),
        div_le_one_of_le₀ (y.2.2.trans (by exact_mod_cast hn)) (Nat.cast_nonneg n)⟩⟩ := by
  rw [rescaleDown, ContDiffIcc.ofJet_derivMap_apply]
  simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
  simp [Set.projIcc_of_mem zero_le_one ⟨div_nonneg y.2.1 (Nat.cast_nonneg n),
    div_le_one_of_le₀ (y.2.2.trans (by exact_mod_cast hn)) (Nat.cast_nonneg n)⟩]

theorem rescaleDown_derivMap_two (n : ℕ) (hn : 0 < n) (u : ContDiffIcc 2 0 1 ℝ)
    (y : Set.Icc (0 : ℝ) 1) :
    (rescaleDown n hn u).derivMap 2 y =
      ((n : ℝ)⁻¹) ^ 2 * u.derivMap 2 ⟨y.1 / n, ⟨div_nonneg y.2.1 (Nat.cast_nonneg n),
        div_le_one_of_le₀ (y.2.2.trans (by exact_mod_cast hn)) (Nat.cast_nonneg n)⟩⟩ := by
  rw [rescaleDown, ContDiffIcc.ofJet_derivMap_apply]
  simp only [Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  simp [Set.projIcc_of_mem zero_le_one ⟨div_nonneg y.2.1 (Nat.cast_nonneg n),
    div_le_one_of_le₀ (y.2.2.trans (by exact_mod_cast hn)) (Nat.cast_nonneg n)⟩]

theorem rescaleDown_isNodalCurvatureSol {κ lam : ℝ} (hκ : κ ≠ 0) {n : ℕ}
    {u : ContDiffIcc 2 0 1 ℝ} (hu : IsNodalCurvatureSol κ .pos n lam u) :
    let hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
    IsNodalCurvatureSol ((n : ℝ) ^ 2 * κ) .pos 1 (lam / (n : ℝ) ^ 2) (rescaleDown n hn u) := by
  intro hn
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_posR.ne'
  let v := rescaleDown n hn u
  have hv0 : v ⟨0, by norm_num⟩ = 0 := by
    dsimp [v]
    rw [rescaleDown_apply]
    exact (congrArg u (Subtype.ext (zero_div _) :
      (⟨(0 : ℝ) / n, ⟨div_nonneg le_rfl (Nat.cast_nonneg n),
        div_le_one_of_le₀ (zero_le_one.trans (by exact_mod_cast hn)) (Nat.cast_nonneg n)⟩⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩)).trans hu.to_sol.bc_left
  have hv1 : v ⟨1, by norm_num⟩ = 0 := by
    dsimp [v]
    rw [rescaleDown_apply]
    exact (nodal_bump_zeros_eq hκ hu _).mpr ⟨1, hn, by simp⟩
  have hv_sol : IsCurvatureSol ((n : ℝ) ^ 2 * κ) (lam / (n : ℝ) ^ 2) v := by
    have hsq_id : ∀ z : ℝ, ((n : ℝ) ^ 2 * κ) * ((n : ℝ)⁻¹ * z) ^ 2 = κ * z ^ 2 := fun z ↦ by
      field_simp [hn_ne]
    refine isCurvatureSol_iff.mpr (IsCurvatureSolOn.of_Ioo zero_lt_one (fun y ↦ ?_)
      (fun y hy ↦ ?_) hv0 hv1)
    · rw [rescaleDown_derivMap_one, hsq_id]
      exact hu.to_sol.spacelike _
    · rw [rescaleDown_derivMap_two, rescaleDown_derivMap_one, rescaleDown_apply, hsq_id]
      let py : Set.Icc (0 : ℝ) 1 := ⟨y / n, ⟨div_nonneg hy.1.le hn_posR.le,
        div_le_one_of_le₀ (hy.2.le.trans (by exact_mod_cast hn)) hn_posR.le⟩⟩
      have hode := hu.to_sol.ode py
      have heq : -(((n : ℝ)⁻¹) ^ 2 * u.derivMap 2 py) =
          ((n : ℝ)⁻¹) ^ 2 * -(u.derivMap 2 py) := by ring
      change -(((n : ℝ)⁻¹) ^ 2 * u.derivMap 2 py) =
        (lam / (n : ℝ) ^ 2) * u py * (1 + κ * (u.derivMap 1 py) ^ 2) ^ (3 / 2 : ℝ)
      rw [heq, hode]
      field_simp [hn_ne]
  refine IsNodalCurvatureSol.of_sol_mem hv_sol ?_
  have hpos_v : ∀ (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1),
      0 < v ⟨y, Set.Ioo_subset_Icc_self hy⟩ := fun y hy ↦ by
    dsimp [v]
    rw [rescaleDown_apply]
    exact nodal_bump_first_hump_sign hκ hu
      ⟨div_pos hy.1 hn_posR, div_lt_div_of_pos_right hy.2 hn_posR⟩ |>.trans_eq (by simp)
  refine mem_nodalClass_iff_deriv_pos.mpr ⟨one_pos, ?_, ?_, ?_⟩
  · intro y hyz
    rcases eq_or_lt_of_le y.2.1 with hy0 | hy0
    · have hpt : y = ⟨0, by norm_num⟩ := Subtype.ext hy0.symm
      rw [hpt, toC1Zero_derivMap_one, rescaleDown_derivMap_one]
      have hmem := mem_nodalClass_iff_deriv_pos.mp hu.toC1Zero_mem
      have h0 : 0 < u.derivMap 1 ⟨0, by norm_num⟩ := by
        simpa [toC1Zero_derivMap_one] using hmem.2.2.2
      exact (mul_pos (inv_pos.mpr hn_posR)
        (by convert h0; exact zero_div _)).ne'
    · rcases eq_or_lt_of_le y.2.2 with hy1 | hy1
      · have hpt : y = ⟨1, by norm_num⟩ := Subtype.ext hy1
        rw [hpt, toC1Zero_derivMap_one]
        exact simple_zeros_of_isCurvatureSol hv_sol (fun hv0' ↦ by
          have hp := hpos_v (1 / 2) ⟨by norm_num, by norm_num⟩
          rw [hv0', ContDiffIcc.zero_apply] at hp
          exact lt_irrefl 0 hp) ⟨1, by norm_num⟩ hv1
      · rw [toC1Zero_apply] at hyz
        exact absurd hyz (hpos_v y.1 ⟨hy0, hy1⟩).ne'
  · have hemp : {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
        (toC1Zero v hv0 hv1).1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        toC1Zero_apply]
      intro hy
      exact (hpos_v y hy).ne'
    rw [hemp]
    simp
  · rw [toC1Zero_derivMap_one, Set.Icc.mk_zero, rescaleDown_derivMap_one]
    have hmem := mem_nodalClass_iff_deriv_pos.mp hu.toC1Zero_mem
    have h0 : 0 < u.derivMap 1 ⟨0, by norm_num⟩ := by
      simpa [toC1Zero_derivMap_one] using hmem.2.2.2
    simp only [Sign.toReal_pos, one_mul]
    exact mul_pos (inv_pos.mpr hn_posR) (by convert h0; exact zero_div _)

private def altSign (m : ℤ) : ℝ := if m % 2 = 0 then 1 else -1

private lemma altSign_add_one (m : ℤ) : altSign (m + 1) = -altSign m := by
  simp only [altSign]
  have hmod : (m + 1) % 2 = (m % 2 + 1) % 2 := by omega
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;> simp [hm, hmod]

private lemma altSign_sub_one (m : ℤ) : altSign (m - 1) = -altSign m := by
  have h := altSign_add_one (m - 1)
  rw [sub_add_cancel] at h
  linarith

private lemma altSign_nat (m : ℕ) : altSign (m : ℤ) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp [altSign]
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, altSign_add_one, ih, pow_succ]
    ring

private lemma altSign_sq (m : ℤ) : altSign m ^ 2 = 1 := by
  simp only [altSign]
  split_ifs <;> norm_num

private noncomputable def tileJet (n : ℕ) (v : ContDiffIcc 2 0 1 ℝ) : ℕ → ℝ → ℝ
  | 0, t => altSign ⌊(n : ℝ) * t⌋ * v.derivMap 0 (Set.projIcc 0 1 zero_le_one
      ((n : ℝ) * t - ⌊(n : ℝ) * t⌋))
  | 1, t => altSign ⌊(n : ℝ) * t⌋ * (n : ℝ) * v.derivMap 1 (Set.projIcc 0 1 zero_le_one
      ((n : ℝ) * t - ⌊(n : ℝ) * t⌋))
  | 2, t => altSign ⌊(n : ℝ) * t⌋ * (n : ℝ) ^ 2 * v.derivMap 2 (Set.projIcc 0 1 zero_le_one
      ((n : ℝ) * t - ⌊(n : ℝ) * t⌋))
  | _ + 3, _ => 0

private lemma tileJet_formula {n : ℕ} {v : ContDiffIcc 2 0 1 ℝ} {j : ℕ} (hj : j < 3) (t : ℝ) :
    tileJet n v j t = altSign ⌊(n : ℝ) * t⌋ * (n : ℝ) ^ j *
      v.derivMap ⟨j, hj⟩ (Set.projIcc 0 1 zero_le_one ((n : ℝ) * t - ⌊(n : ℝ) * t⌋)) := by
  rcases j with _ | _ | _ | _
  · rw [tileJet, pow_zero, mul_one]; rfl
  · rw [tileJet, pow_one]; rfl
  · rw [tileJet]; rfl
  · exfalso; omega

private lemma tileJet_on_Ico {n : ℕ} (v : ContDiffIcc 2 0 1 ℝ) {j : ℕ} (hj : j < 3)
    (m : ℤ) {s : ℝ} (hs1 : (m : ℝ) ≤ (n : ℝ) * s) (hs2 : (n : ℝ) * s < (m : ℝ) + 1) :
    tileJet n v j s = altSign m * (n : ℝ) ^ j *
      v.derivMap ⟨j, hj⟩ (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m)) := by
  have hfl : ⌊(n : ℝ) * s⌋ = m := Int.floor_eq_iff.mpr ⟨hs1, hs2⟩
  rw [tileJet_formula hj, hfl]

private lemma continuousAt_tileJet {n : ℕ} (hn : 0 < n) (v : ContDiffIcc 2 0 1 ℝ)
    (hv0 : v ⟨0, by norm_num⟩ = 0) (hv1 : v ⟨1, by norm_num⟩ = 0)
    (hvd : v.derivMap 1 ⟨1, by norm_num⟩ = -(v.derivMap 1 ⟨0, by norm_num⟩))
    (hvd20 : v.derivMap 2 ⟨0, by norm_num⟩ = 0) (hvd21 : v.derivMap 2 ⟨1, by norm_num⟩ = 0)
    (j : Fin 3) (t : ℝ) : ContinuousAt (tileJet n v j) t := by
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m : ℤ := ⌊(n : ℝ) * t⌋
  have hm_le : (m : ℝ) ≤ (n : ℝ) * t := Int.floor_le _
  have hm_lt : (n : ℝ) * t < (m : ℝ) + 1 := Int.lt_floor_add_one _
  rcases eq_or_lt_of_le hm_le with hmt | hmt
  · rw [continuousAt_iff_continuous_left'_right']
    have hmatch :
        altSign (m - 1) * (n : ℝ) ^ (j : ℕ) * v.derivMap ⟨j, j.isLt⟩ ⟨1, by norm_num⟩ =
        altSign m * (n : ℝ) ^ (j : ℕ) * v.derivMap ⟨j, j.isLt⟩ ⟨0, by norm_num⟩ := by
      rw [altSign_sub_one]
      rcases j with ⟨_ | _ | _ | _, hj⟩
      · change -altSign m * (n : ℝ) ^ 0 * v.derivMap 0 ⟨1, by norm_num⟩ =
          altSign m * (n : ℝ) ^ 0 * v.derivMap 0 ⟨0, by norm_num⟩
        rw [ContDiffIcc.derivMap_zero_apply, ContDiffIcc.derivMap_zero_apply, hv0, hv1]
        ring
      · change -altSign m * (n : ℝ) ^ 1 * v.derivMap 1 ⟨1, by norm_num⟩ =
          altSign m * (n : ℝ) ^ 1 * v.derivMap 1 ⟨0, by norm_num⟩
        rw [hvd]
        ring
      · change -altSign m * (n : ℝ) ^ 2 * v.derivMap 2 ⟨1, by norm_num⟩ =
          altSign m * (n : ℝ) ^ 2 * v.derivMap 2 ⟨0, by norm_num⟩
        rw [hvd20, hvd21]
        ring
      · exfalso; omega
    have hval_t : tileJet n v j t =
        altSign m * (n : ℝ) ^ (j : ℕ) * v.derivMap ⟨j, j.isLt⟩ ⟨0, by norm_num⟩ := by
      rw [tileJet_on_Ico v j.isLt m hmt.le hm_lt, ← hmt, sub_self,
        Set.projIcc_of_mem zero_le_one (by norm_num)]
    constructor
    · let F : ℝ → ℝ := fun s ↦ altSign (m - 1) * (n : ℝ) ^ (j : ℕ) *
          v.derivMap ⟨j, j.isLt⟩ (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - (m - 1 : ℤ)))
      have hF_cont : ContinuousAt F t := by
        refine Continuous.continuousAt ?_
        exact continuous_const.mul ((v.derivMap ⟨j, j.isLt⟩).continuous.comp
          (continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const)))
      have hF_val : F t = tileJet n v j t := by
        dsimp [F]
        have heq1 : (n : ℝ) * t - ((m - 1 : ℤ) : ℝ) = 1 := by push_cast; linarith [hmt]
        rw [heq1, Set.projIcc_of_mem zero_le_one (by norm_num), hmatch, ← hval_t]
      have hev : ∀ᶠ s in 𝓝[<] t, tileJet n v j s = F s := by
        have hmem : Set.Ioo (t - 1 / (n : ℝ)) t ∈ 𝓝[<] t :=
          Ioo_mem_nhdsLT (by linarith [div_pos one_pos hn_posR])
        filter_upwards [hmem] with s hs
        have hs1 : ((m - 1 : ℤ) : ℝ) ≤ (n : ℝ) * s := by
          push_cast
          have h1 : (n : ℝ) * (t - 1 / n) = (m : ℝ) - 1 := by
            rw [mul_sub, ← hmt, mul_one_div_cancel hn_posR.ne']
          linarith [mul_lt_mul_of_pos_left hs.1 hn_posR]
        have hs2 : (n : ℝ) * s < ((m - 1 : ℤ) : ℝ) + 1 := by
          push_cast
          nlinarith [hs.2, hmt, hn_posR]
        exact tileJet_on_Ico v j.isLt (m - 1) hs1 hs2
      rw [ContinuousWithinAt, ← hF_val]
      exact (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hev.mono fun _ h ↦ h.symm)
    · let G : ℝ → ℝ := fun s ↦ altSign m * (n : ℝ) ^ (j : ℕ) *
          v.derivMap ⟨j, j.isLt⟩ (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m))
      have hG_cont : ContinuousAt G t := by
        refine Continuous.continuousAt ?_
        exact continuous_const.mul ((v.derivMap ⟨j, j.isLt⟩).continuous.comp
          (continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const)))
      have hG_val : G t = tileJet n v j t := by
        dsimp [G]
        rw [← hmt, sub_self, Set.projIcc_of_mem zero_le_one (by norm_num), ← hval_t]
      have hev : ∀ᶠ s in 𝓝[>] t, tileJet n v j s = G s := by
        have hmem : Set.Ioo t (t + 1 / (n : ℝ)) ∈ 𝓝[>] t :=
          Ioo_mem_nhdsGT (by linarith [div_pos one_pos hn_posR])
        filter_upwards [hmem] with s hs
        have hs1 : (m : ℝ) ≤ (n : ℝ) * s := by nlinarith [hs.1, hmt, hn_posR]
        have hs2 : (n : ℝ) * s < (m : ℝ) + 1 := by
          have h1 : (n : ℝ) * (t + 1 / n) = (m : ℝ) + 1 := by
            rw [mul_add, ← hmt, mul_one_div_cancel hn_posR.ne']
          linarith [mul_lt_mul_of_pos_left hs.2 hn_posR]
        exact tileJet_on_Ico v j.isLt m hs1 hs2
      rw [ContinuousWithinAt, ← hG_val]
      exact (hG_cont.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hev.mono fun _ h ↦ h.symm)
  · let G : ℝ → ℝ := fun s ↦ altSign m * (n : ℝ) ^ (j : ℕ) *
        v.derivMap ⟨j, j.isLt⟩ (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m))
    have hG_cont : ContinuousAt G t := Continuous.continuousAt <|
      continuous_const.mul ((v.derivMap ⟨j, j.isLt⟩).continuous.comp
        (continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const)))
    have hmem : Set.Ioo ((m : ℝ) / n) (((m : ℝ) + 1) / n) ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ⟨(div_lt_iff₀ hn_posR).mpr (by linarith [hmt]),
        (lt_div_iff₀ hn_posR).mpr (by linarith [hm_lt])⟩
    have hev : ∀ᶠ s in 𝓝 t, tileJet n v j s = G s := by
      filter_upwards [hmem] with s hs
      have hs1 : (m : ℝ) ≤ (n : ℝ) * s := by
        have h := (div_lt_iff₀ hn_posR).mp hs.1
        linarith
      have hs2 : (n : ℝ) * s < (m : ℝ) + 1 := by
        have h := (lt_div_iff₀ hn_posR).mp hs.2
        linarith
      exact tileJet_on_Ico v j.isLt m hs1 hs2
    exact hG_cont.congr_of_eventuallyEq hev

private lemma hasDerivAt_tileJet_strict {n : ℕ} (hn : 0 < n) (v : ContDiffIcc 2 0 1 ℝ)
    {j : Fin 2} {t : ℝ} (hgt : (⌊(n : ℝ) * t⌋ : ℝ) < (n : ℝ) * t) :
    HasDerivAt (tileJet n v j.castSucc) (tileJet n v j.succ t) t := by
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m : ℤ := ⌊(n : ℝ) * t⌋
  have hm_lt : (n : ℝ) * t < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hmem : Set.Ioo ((m : ℝ) / n) (((m : ℝ) + 1) / n) ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ⟨(div_lt_iff₀ hn_posR).mpr (by linarith [hgt]),
      (lt_div_iff₀ hn_posR).mpr (by linarith [hm_lt])⟩
  have hmap : (n : ℝ) * t - m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hgt], by linarith [hm_lt]⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s - m) (n : ℝ) t := by
    simpa using ((hasDerivAt_id' t).const_mul (n : ℝ)).sub_const (m : ℝ)
  have hev : ∀ᶠ s in 𝓝 t, tileJet n v j.castSucc s =
      altSign m * (n : ℝ) ^ (j : ℕ) *
        v.derivMap ⟨j, by omega⟩ (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m)) := by
    filter_upwards [hmem] with s hs
    exact tileJet_on_Ico v (by omega : (j.castSucc : ℕ) < 3) m
      (by have h := (div_lt_iff₀ hn_posR).mp hs.1; linarith)
      (by have h := (lt_div_iff₀ hn_posR).mp hs.2; linarith)
  have hdrv : HasDerivAt (fun s : ℝ ↦ altSign m * (n : ℝ) ^ (j : ℕ) *
      v.derivMap ⟨j, by omega⟩ (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m)))
      (tileJet n v j.succ t) t := by
    rcases j with ⟨_ | _ | _, hj⟩
    · change HasDerivAt (fun s : ℝ ↦ altSign m * (n : ℝ) ^ 0 *
          v.derivMap 0 (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m)))
          (tileJet n v 1 t) t
      have h0 : (fun s : ℝ ↦ altSign m * (n : ℝ) ^ 0 *
          v.derivMap 0 (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m))) =
          fun s : ℝ ↦ altSign m * v.extend ((n : ℝ) * s - m) := by
        ext s
        simp [ContDiffIcc.derivMap_zero_apply, ContDiffIcc.extend_eq_IccExtend, Set.IccExtend]
      rw [h0]
      have hd := ((hasDerivAt_extend_Ioo zero_lt_one v hmap).scomp t hlin).const_mul (altSign m)
      refine hd.congr_deriv ?_
      rw [tileJet_on_Ico v (by norm_num : (1 : ℕ) < 3) m hgt.le hm_lt]
      simp only [pow_one, smul_eq_mul,
        Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmap)]
      change altSign m * ((n : ℝ) * v.derivMap 1 ⟨(n : ℝ) * t - m,
          Set.Ioo_subset_Icc_self hmap⟩) =
        altSign m * (n : ℝ) * v.derivMap 1 ⟨(n : ℝ) * t - m, Set.Ioo_subset_Icc_self hmap⟩
      ring
    · change HasDerivAt (fun s : ℝ ↦ altSign m * (n : ℝ) ^ 1 *
          v.derivMap 1 (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m)))
          (tileJet n v 2 t) t
      have h1fn : (fun s : ℝ ↦ altSign m * (n : ℝ) ^ 1 *
          v.derivMap 1 (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m))) =
          fun s : ℝ ↦ (altSign m * (n : ℝ)) *
            v.derivMap 1 (Set.projIcc 0 1 zero_le_one ((n : ℝ) * s - m)) := by
        ext s; ring
      rw [h1fn]
      have hd := ((hasDerivAt_derivMap1_Ioo zero_lt_one v hmap).scomp t hlin).const_mul
            (altSign m * (n : ℝ))
      refine hd.congr_deriv ?_
      rw [tileJet_on_Ico v (by norm_num : (2 : ℕ) < 3) m hgt.le hm_lt]
      simp only [smul_eq_mul,
        Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmap)]
      change altSign m * (n : ℝ) * ((n : ℝ) * v.derivMap 2 ⟨(n : ℝ) * t - m,
          Set.Ioo_subset_Icc_self hmap⟩) =
        altSign m * (n : ℝ) ^ 2 * v.derivMap 2 ⟨(n : ℝ) * t - m, Set.Ioo_subset_Icc_self hmap⟩
      ring
    · exfalso; omega
  exact hdrv.congr_of_eventuallyEq hev

private lemma hasDerivAt_tileJet_node {n : ℕ} (hn : 0 < n) (v : ContDiffIcc 2 0 1 ℝ)
    (hv0 : v ⟨0, by norm_num⟩ = 0) (hv1 : v ⟨1, by norm_num⟩ = 0)
    (hvd : v.derivMap 1 ⟨1, by norm_num⟩ = -(v.derivMap 1 ⟨0, by norm_num⟩))
    (hvd20 : v.derivMap 2 ⟨0, by norm_num⟩ = 0) (hvd21 : v.derivMap 2 ⟨1, by norm_num⟩ = 0)
    (j : Fin 2) (t : ℝ) : HasDerivAt (tileJet n v j.castSucc) (tileJet n v j.succ t) t := by
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m : ℤ := ⌊(n : ℝ) * t⌋
  rcases eq_or_lt_of_le (Int.floor_le ((n : ℝ) * t)) with hmt | hgt
  · refine hasDerivAt_of_continuousAt_of_nhdsNE (δ := 1 / (2 * (n : ℝ))) (by positivity)
      (continuousAt_tileJet hn v hv0 hv1 hvd hvd20 hvd21 j.castSucc t)
      (continuousAt_tileJet hn v hv0 hv1 hvd hvd20 hvd21 j.succ t)
      fun s hs hne ↦ ?_
    have hns_gt : (⌊(n : ℝ) * s⌋ : ℝ) < (n : ℝ) * s := by
      have hstep1 : |((n : ℝ) * s) - (m : ℝ)| < 1 / 2 := by
        rw [hmt, ← mul_sub, abs_mul, abs_of_pos hn_posR]
        have hsub : |s - t| < 1 / (2 * (n : ℝ)) :=
          abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        calc (n : ℝ) * |s - t| < (n : ℝ) * (1 / (2 * (n : ℝ))) :=
              mul_lt_mul_of_pos_left hsub hn_posR
          _ = 1 / 2 := by field_simp [hn_posR.ne']
      rcases lt_or_gt_of_ne hne with hst | hts
      · have hfl : ⌊(n : ℝ) * s⌋ = m - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [abs_lt.mp hstep1],
           by push_cast; nlinarith [hst, hmt, hn_posR]⟩
        rw [hfl]; push_cast; linarith [abs_lt.mp hstep1]
      · have hfl : ⌊(n : ℝ) * s⌋ = m := Int.floor_eq_iff.mpr
          ⟨by nlinarith [hts, hmt, hn_posR], by linarith [abs_lt.mp hstep1]⟩
        rw [hfl]; nlinarith [hts, hmt, hn_posR]
    exact hasDerivAt_tileJet_strict hn v hns_gt
  · exact hasDerivAt_tileJet_strict hn v hgt

/-- Rescale a symmetric positive `S^+_1` bump `v` into an `S^+_n` solution on `[0, 1]` by
alternating tiling `x ↦ (-1)^m v(n x - m)` (`(3.2)` / `(5.10)`). -/
noncomputable def rescaleUp (n : ℕ) (hn : 0 < n) (v : ContDiffIcc 2 0 1 ℝ)
    (hv0 : v ⟨0, by norm_num⟩ = 0) (hv1 : v ⟨1, by norm_num⟩ = 0)
    (hvd : v.derivMap 1 ⟨1, by norm_num⟩ = -(v.derivMap 1 ⟨0, by norm_num⟩))
    (hvd20 : v.derivMap 2 ⟨0, by norm_num⟩ = 0) (hvd21 : v.derivMap 2 ⟨1, by norm_num⟩ = 0) :
    ContDiffIcc 2 0 1 ℝ :=
  ContDiffIcc.ofJet (J := tileJet n v) zero_lt_one
    (fun j hj ↦ by
      rcases j with _ | _ | _ | j
      · exact (continuous_iff_continuousAt.mpr
          (continuousAt_tileJet hn v hv0 hv1 hvd hvd20 hvd21 0)).continuousOn
      · exact (continuous_iff_continuousAt.mpr
          (continuousAt_tileJet hn v hv0 hv1 hvd hvd20 hvd21 1)).continuousOn
      · exact (continuous_iff_continuousAt.mpr
          (continuousAt_tileJet hn v hv0 hv1 hvd hvd20 hvd21 2)).continuousOn
      · exfalso; omega)
    (fun j hj t _ ↦ by
      rcases j with _ | _ | j
      · exact hasDerivAt_tileJet_node hn v hv0 hv1 hvd hvd20 hvd21 0 t
      · exact hasDerivAt_tileJet_node hn v hv0 hv1 hvd hvd20 hvd21 1 t
      · exfalso; omega)

theorem rescaleUp_apply_node (n : ℕ) (hn : 0 < n) (v : ContDiffIcc 2 0 1 ℝ)
    (hv0 : v ⟨0, by norm_num⟩ = 0) (hv1 : v ⟨1, by norm_num⟩ = 0)
    (hvd : v.derivMap 1 ⟨1, by norm_num⟩ = -(v.derivMap 1 ⟨0, by norm_num⟩))
    (hvd20 : v.derivMap 2 ⟨0, by norm_num⟩ = 0) (hvd21 : v.derivMap 2 ⟨1, by norm_num⟩ = 0)
    {j : ℕ} (hj : j ≤ n) :
    rescaleUp n hn v hv0 hv1 hvd hvd20 hvd21
      ⟨(j : ℝ) / n, ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg _)⟩⟩ = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rescaleUp, ContDiffIcc.ofJet_apply, tileJet_formula (by norm_num : (0 : ℕ) < 3)]
  have heq : (n : ℝ) * ((j : ℝ) / n) = ((j : ℤ) : ℝ) := by
    push_cast
    field_simp [hn_ne]
  rw [heq, Int.floor_intCast, sub_self, Set.projIcc_of_mem zero_le_one (by norm_num)]
  change altSign (j : ℤ) * (n : ℝ) ^ 0 * v.derivMap 0 ⟨0, by norm_num⟩ = 0
  rw [ContDiffIcc.derivMap_zero_apply, hv0, mul_zero]

theorem rescaleUp_derivMap_one_node (n : ℕ) (hn : 0 < n) (v : ContDiffIcc 2 0 1 ℝ)
    (hv0 : v ⟨0, by norm_num⟩ = 0) (hv1 : v ⟨1, by norm_num⟩ = 0)
    (hvd : v.derivMap 1 ⟨1, by norm_num⟩ = -(v.derivMap 1 ⟨0, by norm_num⟩))
    (hvd20 : v.derivMap 2 ⟨0, by norm_num⟩ = 0) (hvd21 : v.derivMap 2 ⟨1, by norm_num⟩ = 0)
    {j : ℕ} (hj : j ≤ n) :
    (rescaleUp n hn v hv0 hv1 hvd hvd20 hvd21).derivMap 1
      ⟨(j : ℝ) / n, ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg _)⟩⟩ =
      (-1 : ℝ) ^ j * n * v.derivMap 1 ⟨0, by norm_num⟩ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rescaleUp, ContDiffIcc.ofJet_derivMap_apply]
  change tileJet n v 1 ((j : ℝ) / n) = _
  rw [tileJet_formula (by norm_num : (1 : ℕ) < 3)]
  have heq : (n : ℝ) * ((j : ℝ) / n) = ((j : ℤ) : ℝ) := by
    push_cast
    field_simp [hn_ne]
  rw [heq, Int.floor_intCast, sub_self, Set.projIcc_of_mem zero_le_one (by norm_num),
    show (j : ℤ) = ((j : ℕ) : ℤ) from rfl, altSign_nat]
  change (-1 : ℝ) ^ j * (n : ℝ) ^ 1 * v.derivMap 1 ⟨0, by norm_num⟩ = _
  rw [pow_one]

theorem rescaleUp_isNodalCurvatureSol {κ lam : ℝ} {n : ℕ} (hn : 0 < n)
    {v : ContDiffIcc 2 0 1 ℝ} (hκ : κ ≠ 0)
    (hv : IsNodalCurvatureSol ((n : ℝ) ^ 2 * κ) .pos 1 (lam / (n : ℝ) ^ 2) v) :
    ∃ (hv0 : v ⟨0, by norm_num⟩ = 0) (hv1 : v ⟨1, by norm_num⟩ = 0)
      (hvd : v.derivMap 1 ⟨1, by norm_num⟩ = -(v.derivMap 1 ⟨0, by norm_num⟩))
      (hvd20 : v.derivMap 2 ⟨0, by norm_num⟩ = 0) (hvd21 : v.derivMap 2 ⟨1, by norm_num⟩ = 0),
      IsNodalCurvatureSol κ .pos n lam (rescaleUp n hn v hv0 hv1 hvd hvd20 hvd21) := by
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_posR.ne'
  have hκ' : (n : ℝ) ^ 2 * κ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hn_ne) hκ
  have hv_pos : ∀ (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 1),
      0 < v ⟨y, Set.Ioo_subset_Icc_self hy⟩ := fun y hy ↦ by
    simpa using nodal_bump_first_hump_sign hκ' hv (x := y) (by simpa using hy)
  have hv0 : v ⟨0, by norm_num⟩ = 0 := hv.to_sol.bc_left
  have hv1 : v ⟨1, by norm_num⟩ = 0 := hv.to_sol.bc_right
  have hvd : v.derivMap 1 ⟨1, by norm_num⟩ = -(v.derivMap 1 ⟨0, by norm_num⟩) :=
    positive_bump_deriv_right_eq_neg_left (isCurvatureSol_iff.mp hv.to_sol) hκ' hv_pos
  have hvd20 : v.derivMap 2 ⟨0, by norm_num⟩ = 0 := by
    have h := hv.to_sol.ode ⟨0, by norm_num⟩
    rw [hv0, mul_zero, zero_mul, neg_eq_zero] at h
    exact h
  have hvd21 : v.derivMap 2 ⟨1, by norm_num⟩ = 0 := by
    have h := hv.to_sol.ode ⟨1, by norm_num⟩
    rw [hv1, mul_zero, zero_mul, neg_eq_zero] at h
    exact h
  let u := rescaleUp n hn v hv0 hv1 hvd hvd20 hvd21
  have hu0 : u ⟨0, by norm_num⟩ = 0 := by
    simpa [zero_div] using rescaleUp_apply_node n hn v hv0 hv1 hvd hvd20 hvd21 (j := 0) hn.le
  have hu1 : u ⟨1, by norm_num⟩ = 0 := by
    simpa [div_self hn_ne] using rescaleUp_apply_node n hn v hv0 hv1 hvd hvd20 hvd21 (j := n) le_rfl
  have hu_sol : IsCurvatureSol κ lam u := by
    refine isCurvatureSol_iff.mpr (IsCurvatureSolOn.of_Ioo zero_lt_one (fun x ↦ ?_)
      (fun x hx ↦ ?_) hu0 hu1)
    · dsimp [u]
      rw [rescaleUp, ContDiffIcc.ofJet_derivMap_apply]
      change 0 ≤ 1 + κ * (tileJet n v 1 x.1) ^ 2
      rw [tileJet_formula (by norm_num : (1 : ℕ) < 3)]
      rw [pow_one, mul_pow, mul_pow, altSign_sq, one_mul]
      have hmul : κ * ((n : ℝ) ^ 2 *
          (v.derivMap 1 (Set.projIcc 0 1 zero_le_one ((n : ℝ) * x.1 - ⌊(n : ℝ) * x.1⌋))) ^ 2) =
          ((n : ℝ) ^ 2 * κ) *
          (v.derivMap 1 (Set.projIcc 0 1 zero_le_one ((n : ℝ) * x.1 - ⌊(n : ℝ) * x.1⌋))) ^ 2 := by
        ring
      change 0 ≤ 1 + κ * ((n : ℝ) ^ 2 * (v.derivMap 1
          (Set.projIcc 0 1 zero_le_one ((n : ℝ) * x.1 - ⌊(n : ℝ) * x.1⌋))) ^ 2)
      rw [hmul]
      exact hv.to_sol.spacelike _
    · dsimp [u]
      rw [rescaleUp, ContDiffIcc.ofJet_derivMap_apply, ContDiffIcc.ofJet_derivMap_apply,
        ContDiffIcc.ofJet_apply]
      change -(tileJet n v 2 x) =
        lam * tileJet n v 0 x * (1 + κ * (tileJet n v 1 x) ^ 2) ^ (3 / 2 : ℝ)
      rw [tileJet_formula (by norm_num : (0 : ℕ) < 3),
        tileJet_formula (by norm_num : (1 : ℕ) < 3),
        tileJet_formula (by norm_num : (2 : ℕ) < 3)]
      let q : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one ((n : ℝ) * x - ⌊(n : ℝ) * x⌋)
      change -(altSign ⌊(n : ℝ) * x⌋ * (n : ℝ) ^ 2 * v.derivMap 2 q) =
        lam * (altSign ⌊(n : ℝ) * x⌋ * (n : ℝ) ^ 0 * v.derivMap 0 q) *
          (1 + κ * (altSign ⌊(n : ℝ) * x⌋ * (n : ℝ) ^ 1 * v.derivMap 1 q) ^ 2) ^ (3 / 2 : ℝ)
      rw [pow_zero, pow_one, mul_one, ContDiffIcc.derivMap_zero_apply]
      have hsq : κ * (altSign ⌊(n : ℝ) * x⌋ * (n : ℝ) * v.derivMap 1 q) ^ 2 =
          ((n : ℝ) ^ 2 * κ) * (v.derivMap 1 q) ^ 2 := by
        calc κ * (altSign ⌊(n : ℝ) * x⌋ * (n : ℝ) * v.derivMap 1 q) ^ 2
            = κ * (altSign ⌊(n : ℝ) * x⌋ ^ 2 * (n : ℝ) ^ 2 * (v.derivMap 1 q) ^ 2) := by ring
          _ = κ * (1 * (n : ℝ) ^ 2 * (v.derivMap 1 q) ^ 2) := by rw [altSign_sq]
          _ = ((n : ℝ) ^ 2 * κ) * (v.derivMap 1 q) ^ 2 := by ring
      rw [hsq]
      have hode := hv.to_sol.ode q
      have heq : -(altSign ⌊(n : ℝ) * x⌋ * (n : ℝ) ^ 2 * v.derivMap 2 q) =
          altSign ⌊(n : ℝ) * x⌋ * (n : ℝ) ^ 2 * -(v.derivMap 2 q) := by ring
      rw [heq, hode]
      field_simp [hn_ne]
  have hv0_pos : 0 < v.derivMap 1 ⟨0, by norm_num⟩ :=
    positive_bump_deriv_pos_left (isCurvatureSol_iff.mp hv.to_sol) hv_pos
  have hu_zeros : {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
      (toC1Zero u hu0 hu1).1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0} =
      ↑((Finset.Ico 1 n).image fun j : ℕ ↦ (j : ℝ) / n) := by
    ext x
    simp only [Set.mem_ofPred_eq, toC1Zero_apply, Finset.coe_image, Finset.coe_Ico,
      Set.mem_image, Set.mem_Ico]
    constructor
    · rintro ⟨hx, hzx⟩
      have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_posR hx.1
      let m : ℕ := ⌊(n : ℝ) * x⌋₊
      have hm_lt : m < n := (Nat.floor_lt hnx_pos.le).mpr (by nlinarith [hx.2, hn_posR])
      have hm_le : (m : ℝ) ≤ (n : ℝ) * x := Nat.floor_le hnx_pos.le
      have hm_lt1 : (n : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfl : ⌊(n : ℝ) * x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast hm_le, by exact_mod_cast hm_lt1⟩
      have hval : u ⟨x, Set.Ioo_subset_Icc_self hx⟩ =
          altSign (m : ℤ) * v ⟨(n : ℝ) * x - m, ⟨by linarith, by linarith⟩⟩ := by
        dsimp [u]
        rw [rescaleUp, ContDiffIcc.ofJet_apply]
        change tileJet n v 0 x = _
        rw [tileJet_formula (by norm_num : (0 : ℕ) < 3), hfl]
        change altSign (m : ℤ) * (n : ℝ) ^ 0 *
            v.derivMap 0 (Set.projIcc 0 1 zero_le_one ((n : ℝ) * x - m)) = _
        rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩,
          ContDiffIcc.derivMap_zero_apply, pow_zero, mul_one]
      rw [hzx, eq_comm, mul_eq_zero] at hval
      have hv_z : v ⟨(n : ℝ) * x - m, ⟨by linarith, by linarith⟩⟩ = 0 := by
        refine hval.resolve_left ?_
        rw [altSign_nat]
        exact pow_ne_zero m (by norm_num)
      have hdiff0 : (n : ℝ) * x - m = 0 := by
        by_contra hne
        have hpos : 0 < (n : ℝ) * x - m := lt_of_le_of_ne (by linarith) (fun h ↦ hne h.symm)
        have hlt1 : (n : ℝ) * x - m < 1 := by linarith
        exact (hv_pos _ ⟨hpos, hlt1⟩).ne' hv_z
      have hx_eq : x = (m : ℝ) / n := eq_div_of_mul_eq hn_ne (by linarith)
      have hm_ge1 : 1 ≤ m := by
        by_contra hm0
        have hm_eq0 : m = 0 := by omega
        rw [hm_eq0, Nat.cast_zero, zero_div] at hx_eq
        linarith [hx.1]
      exact ⟨m, ⟨hm_ge1, hm_lt⟩, hx_eq.symm⟩
    · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
      have hx : (j : ℝ) / n ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by exact_mod_cast hj1) hn_posR,
          (div_lt_one hn_posR).mpr (by exact_mod_cast hjn)⟩
      exact ⟨hx, rescaleUp_apply_node n hn v hv0 hv1 hvd hvd20 hvd21 hjn.le⟩
  refine ⟨hv0, hv1, hvd, hvd20, hvd21, IsNodalCurvatureSol.of_sol_mem hu_sol ?_⟩
  refine mem_nodalClass_iff_deriv_pos.mpr ⟨hn, ?_, ?_, ?_⟩
  · intro x hzx
    rw [toC1Zero_derivMap_one]
    exact simple_zeros_of_isCurvatureSol hu_sol (fun hu_zero ↦ by
      have h0d := rescaleUp_derivMap_one_node n hn v hv0 hv1 hvd hvd20 hvd21
        (j := 0) (Nat.zero_le n)
      change rescaleUp n hn v hv0 hv1 hvd hvd20 hvd21 = 0 at hu_zero
      rw [hu_zero, ContDiffIcc.derivMap_zero, ContinuousMap.zero_apply] at h0d
      simp only [pow_zero, one_mul] at h0d
      nlinarith [hn_posR, hv0_pos]) x (by simpa [toC1Zero_apply] using hzx)
  · rw [hu_zeros, Set.ncard_coe_finset, Finset.card_image_of_injective, Nat.card_Ico]
    intro a b hab
    have hab' : (a : ℝ) / n = (b : ℝ) / n := hab
    have : (a : ℝ) = (b : ℝ) := by
      calc (a : ℝ) = ((a : ℝ) / n) * n := by field_simp [hn_ne]
        _ = ((b : ℝ) / n) * n := by rw [hab']
        _ = (b : ℝ) := by field_simp [hn_ne]
    exact_mod_cast this
  · rw [toC1Zero_derivMap_one, Set.Icc.mk_zero]
    have h0d := rescaleUp_derivMap_one_node n hn v hv0 hv1 hvd hvd20 hvd21
      (j := 0) (Nat.zero_le n)
    have hpt0 : (⟨((0 : ℕ) : ℝ) / n, ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast Nat.zero_le n) (Nat.cast_nonneg _)⟩⟩ :
        Set.Icc (0 : ℝ) 1) = 0 := Subtype.ext (by simp)
    rw [hpt0] at h0d
    simp only [pow_zero, one_mul] at h0d
    simp only [Sign.toReal_pos, one_mul]
    change 0 < (rescaleUp n hn v hv0 hv1 hvd hvd20 hvd21).derivMap 1 0
    rw [h0d]
    exact mul_pos hn_posR hv0_pos

theorem rescaleDown_rescaleUp (n : ℕ) (hn : 0 < n) (v : ContDiffIcc 2 0 1 ℝ)
    (hv0 : v ⟨0, by norm_num⟩ = 0) (hv1 : v ⟨1, by norm_num⟩ = 0)
    (hvd : v.derivMap 1 ⟨1, by norm_num⟩ = -(v.derivMap 1 ⟨0, by norm_num⟩))
    (hvd20 : v.derivMap 2 ⟨0, by norm_num⟩ = 0) (hvd21 : v.derivMap 2 ⟨1, by norm_num⟩ = 0) :
    rescaleDown n hn (rescaleUp n hn v hv0 hv1 hvd hvd20 hvd21) = v := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext y
  rw [rescaleDown_apply, rescaleUp, ContDiffIcc.ofJet_apply]
  change tileJet n v 0 (y.1 / n) = v y
  rw [tileJet_formula (by norm_num : (0 : ℕ) < 3)]
  have heq : (n : ℝ) * (y.1 / n) = y.1 := by field_simp [hn_ne]
  rcases eq_or_lt_of_le y.2.2 with hy1 | hy1
  · have hpt : y = ⟨1, by norm_num⟩ := Subtype.ext hy1
    subst hpt
    have heq1 : (n : ℝ) * (1 / (n : ℝ)) = ((1 : ℤ) : ℝ) := by
      push_cast
      field_simp [hn_ne]
    change altSign ⌊(n : ℝ) * (1 / (n : ℝ))⌋ * (n : ℝ) ^ 0 * v.derivMap 0 _ = v ⟨1, by norm_num⟩
    rw [heq1, Int.floor_intCast, sub_self, Set.projIcc_of_mem zero_le_one (by norm_num),
      ContDiffIcc.derivMap_zero_apply, hv0, hv1, mul_zero]
  · have hfl : ⌊(n : ℝ) * (y.1 / n)⌋ = 0 := Int.floor_eq_iff.mpr (by
      rw [heq]
      exact ⟨by simpa using y.2.1, by simpa using hy1⟩)
    rw [hfl]
    change altSign 0 * (n : ℝ) ^ 0 *
        v.derivMap 0 (Set.projIcc 0 1 zero_le_one ((n : ℝ) * (y.1 / n) - (0 : ℤ))) = v y
    simp [altSign, heq, ContDiffIcc.derivMap_zero_apply, Set.projIcc_of_mem zero_le_one y.2]

theorem rescaleUp_rescaleDown {κ lam : ℝ} (hκ : κ ≠ 0) {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hu : IsNodalCurvatureSol κ .pos n lam u) :
    let hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
    ∀ (hv0 : rescaleDown n hn u ⟨0, by norm_num⟩ = 0)
      (hv1 : rescaleDown n hn u ⟨1, by norm_num⟩ = 0)
      (hvd : (rescaleDown n hn u).derivMap 1 ⟨1, by norm_num⟩ =
        -((rescaleDown n hn u).derivMap 1 ⟨0, by norm_num⟩))
      (hvd20 : (rescaleDown n hn u).derivMap 2 ⟨0, by norm_num⟩ = 0)
      (hvd21 : (rescaleDown n hn u).derivMap 2 ⟨1, by norm_num⟩ = 0),
      rescaleUp n hn (rescaleDown n hn u) hv0 hv1 hvd hvd20 hvd21 = u := by
  intro hn hv0 hv1 hvd hvd20 hvd21
  have hv := rescaleDown_isNodalCurvatureSol hκ hu
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨_, _, _, _, _, hw_sol⟩ := rescaleUp_isNodalCurvatureSol hn hκ hv
  refine curvature_ivp_unique hw_sol.to_sol.to_ode hu.to_sol.to_ode ⟨0, by norm_num⟩ ?_ ?_
  · rw [hw_sol.to_sol.bc_left, hu.to_sol.bc_left]
  · have h0d := rescaleUp_derivMap_one_node n hn (rescaleDown n hn u)
      hv0 hv1 hvd hvd20 hvd21 (j := 0) (Nat.zero_le n)
    have hpt0u : (⟨((0 : ℕ) : ℝ) / n, ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast Nat.zero_le n) (Nat.cast_nonneg _)⟩⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := Subtype.ext (by simp)
    rw [hpt0u] at h0d
    simp only [pow_zero, one_mul] at h0d
    change (rescaleUp n hn (rescaleDown n hn u) hv0 hv1 hvd hvd20 hvd21).derivMap 1
      ⟨0, by norm_num⟩ = u.derivMap 1 ⟨0, by norm_num⟩
    rw [h0d, rescaleDown_derivMap_one]
    have hpt0 : (⟨(0 : ℝ) / n, ⟨div_nonneg le_rfl (Nat.cast_nonneg n),
        div_le_one_of_le₀ (Nat.cast_nonneg n) (Nat.cast_nonneg n)⟩⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := Subtype.ext (zero_div _)
    rw [hpt0]
    field_simp [hn_ne]

theorem nodal_norm_eq_first_hump_norm {κ lam : ℝ} {ν : Sign} {n : ℕ}
    {u : ContDiffIcc 2 0 1 ℝ} (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ ν n lam u) :
    ‖u.derivMap 0‖ = ‖(rescaleDown n (mem_nodalClass_iff.mp hu.toC1Zero_mem).1 u).derivMap 0‖ := by
  have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    rw [ContDiffIcc.derivMap_zero_apply, Real.norm_eq_abs]
    rcases eq_or_lt_of_le x.2.2 with hx1 | hx_lt1
    · have hpt : x = ⟨1, by norm_num⟩ := Subtype.ext hx1
      rw [hpt, hu.to_sol.bc_right, abs_zero]
      exact norm_nonneg _
    · let m : ℕ := ⌊(n : ℝ) * x.1⌋₊
      have hm_lt : m < n := (Nat.floor_lt (mul_nonneg hn_posR.le x.2.1)).mpr (by
        nlinarith [hx_lt1, hn_posR])
      have hm_le : (m : ℝ) ≤ (n : ℝ) * x.1 := Nat.floor_le (mul_nonneg hn_posR.le x.2.1)
      have hlt_m1 : (n : ℝ) * x.1 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      let t : ℝ := x.1 - (m : ℝ) / n
      have ht_icc : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) := by
        refine ⟨by rw [sub_nonneg, div_le_iff₀ hn_posR]; linarith,
          by rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_posR]; linarith⟩
      have hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [t]
        rw [add_sub_cancel]
        exact x.2
      have hsh := nodal_bump_shift_eq hκ hu ht_icc hmt
      have hpt : (⟨(m : ℝ) / n + t, hmt⟩ : Set.Icc (0 : ℝ) 1) = x := Subtype.ext (by ring)
      rw [hpt] at hsh
      rw [hsh, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      let y : Set.Icc (0 : ℝ) 1 := ⟨(n : ℝ) * t,
        ⟨mul_nonneg hn_posR.le ht_icc.1, by
          calc (n : ℝ) * t ≤ (n : ℝ) * (1 / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left ht_icc.2 hn_posR.le
            _ = 1 := mul_one_div_cancel hn_posR.ne'⟩⟩
      have hdown : (rescaleDown n hn u).derivMap 0 y =
          u ⟨t, ⟨ht_icc.1, ht_icc.2.trans (div_le_one_of_le₀
            (by exact_mod_cast hn) hn_posR.le)⟩⟩ := by
        rw [ContDiffIcc.derivMap_zero_apply, rescaleDown_apply]
        congr 1
        ext
        dsimp [y]
        field_simp [hn_posR.ne']
      rw [← hdown]
      simpa [Real.norm_eq_abs] using ((rescaleDown n hn u).derivMap 0).norm_coe_le_norm y
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro y
    rw [ContDiffIcc.derivMap_zero_apply, rescaleDown_apply, Real.norm_eq_abs]
    simpa [ContDiffIcc.derivMap_zero_apply, Real.norm_eq_abs] using
      (u.derivMap 0).norm_coe_le_norm _


end Papers.arxiv_1411_6182
