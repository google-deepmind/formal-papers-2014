module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, "Low Rank Matrix
   Approximation in Linear Time", arXiv:1410.8802, https://arxiv.org/abs/1410.8802. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Asymmetric John's Ellipsoid Theorem and VC-Dimension of Ellipsoids (`arXiv:1410.8802`)

This module provides the two geometric tools invoked in the proof of Lemma 3.1
(`\lemlab{r:sample}`) of Sariel Har-Peled's *"Low Rank Matrix Approximation in Linear Time"*
(`arXiv:1410.8802`), proved unconditionally under standard Lean axioms:

1. **Asymmetric John's theorem** (`exists_john_ellipsoid`): every compact convex body
   `K ⊆ ℝ^m` (`m ≥ 1`) with nonempty interior contains an ellipsoid `E' = v + A(B_2^m)` such that
   `K ⊆ v + m (E' - v)`. We also package the affine-hull and orthogonal thickening lemma
   (`exists_thickened_john_ellipsoid`) handling lower-dimensional convex hulls `conv(R') ⊆ ℝ^k`
   of arbitrary nonempty finite point sets `R'`.
2. **VC-dimension of ellipsoid complements** (`vcDim_quadClass_le`): lifting `ℝ^k` into
   `ℝ^{k^2 + k}` turns quadratic inequalities (including ellipsoid complements) into linear
   halfspaces, whose VC-dimension is bounded by `k^2 + k + 1` via Radon's theorem
   (`Convex.radon_partition`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1410_8802

open scoped BigOperators RealInnerProductSpace

/-! ### Part 1: Asymmetric John's ellipsoid theorem -/

section AsymmetricJohn

/-- Determinant of `b • I + (a - b) • (e₁ ⊗ e₁)` on `ℝ^m` (`1 ≤ m`) for a unit vector `e₁` equals
`a * b ^ (m - 1)`. -/
private theorem det_rankOne_perturbation {m : ℕ} (hm : 1 ≤ m)
    (e₁ : EuclideanSpace ℝ (Fin m)) (he₁ : ‖e₁‖ = 1) (a b : ℝ) :
    LinearMap.det
      (b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) +
        (a - b) • ((innerSL ℝ e₁).smulRight e₁)).toLinearMap = a * b ^ (m - 1) := by
  let proj₁ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (innerSL ℝ e₁).smulRight e₁
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    b • ContinuousLinearMap.id ℝ _ + (a - b) • proj₁
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ {e₁}
  have hdimL : Module.finrank ℝ L = 1 :=
    finrank_span_singleton (fun h ↦ by simp [h] at he₁)
  have hdimLperp : Module.finrank ℝ Lᗮ = m - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L
    rw [finrank_euclideanSpace_fin, hdimL] at hsum
    omega
  let bperp : OrthonormalBasis (Fin (m - 1)) ℝ Lᗮ :=
    (stdOrthonormalBasis ℝ Lᗮ).reindex (finCongr hdimLperp)
  let f : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦
    if hi : i.1 = 0 then e₁ else (bperp ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin m))
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      simp [f, hj, hij, he₁]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [f, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (bperp ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin m)) ∈ Lᗮ := (bperp _).2
      exact hmem e₁ (Submodule.subset_span rfl)
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [f, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem : (bperp ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin m)) ∈ Lᗮ := (bperp _).2
      rw [real_inner_comm]
      exact hmem e₁ (Submodule.subset_span rfl)
    · simp only [f, hi, hj, ↓reduceDIte]
      have heq : (⟨i.1 - 1, by omega⟩ : Fin (m - 1)) = ⟨j.1 - 1, by omega⟩ ↔ i = j := by
        constructor
        · intro h
          have hval : i.1 - 1 = j.1 - 1 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro h; subst h; rfl
      have hinner := orthonormal_iff_ite.1 bperp.orthonormal
        ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
      simpa [heq] using hinner
  let basisF : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hf_orth (by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv_orth : ∀ i : Fin m, ⟪v, f i⟫ = 0 := fun i ↦ by
        rw [real_inner_comm]
        exact hv (f i) (Submodule.subset_span ⟨i, rfl⟩)
      have hvL : v ∈ Lᗮ := by
        intro x hx
        rcases Submodule.mem_span_singleton.1 hx with ⟨c, rfl⟩
        rw [inner_smul_left, real_inner_comm, show e₁ = f ⟨0, by omega⟩ by simp [f], hv_orth,
          mul_zero]
      have hvperp : ∀ j : Fin (m - 1), ⟪(⟨v, hvL⟩ : Lᗮ), bperp j⟫ = 0 := fun j ↦ by
        have hj : j.1 + 1 < m := by omega
        have := hv_orth ⟨j.1 + 1, hj⟩
        simpa [f] using this
      have hzero : (⟨v, hvL⟩ : Lᗮ) = 0 := by
        apply bperp.repr.injective
        ext j
        rw [map_zero, PiLp.zero_apply, bperp.repr_apply_apply, real_inner_comm]
        exact hvperp j
      exact congrArg Subtype.val hzero)
  have hBeig : ∀ i : Fin m,
      B (basisF.toBasis i) = (if i.1 = 0 then a else b) • basisF.toBasis i := by
    intro i
    have hbi : basisF.toBasis i = f i := by
      simp [basisF]
    rw [hbi]
    by_cases hi : i.1 = 0
    · simp only [f, hi, ↓reduceDIte, ↓reduceIte, B, proj₁, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, he₁, one_pow, one_smul]
      module
    · have horth : ⟪e₁, (bperp ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin m))⟫ = 0 :=
        (bperp _).2 e₁ (Submodule.subset_span rfl)
      simp only [f, hi, ↓reduceDIte, ↓reduceIte, B, proj₁, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        horth, zero_smul, smul_zero, add_zero]
  rw [← LinearMap.det_toMatrix basisF.toBasis]
  have hmat : LinearMap.toMatrix basisF.toBasis basisF.toBasis B.toLinearMap =
      Matrix.diagonal (fun i : Fin m ↦ if i.1 = 0 then a else b) := by
    ext i j
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hBeig j, map_smul,
      Finsupp.smul_apply, basisF.toBasis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hmat, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
  simp only [↓reduceIte]
  congr 1
  calc ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (if i.1 = 0 then a else b)
      = ∏ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), b := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.1 hi).1
        have hval : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        simp [hval]
    _ = b ^ (Finset.univ.erase (⟨0, by omega⟩ : Fin m)).card := Finset.prod_const b
    _ = b ^ (m - 1) := by simp

/-- Algebraic heart of the asymmetric John ellipsoid perturbation (`m ≥ 2`): if `α > m` and the
unit ball `B_2^m` is contained in a convex set `K₀` together with `α • e₁` (for a unit vector `e₁`),
then there exists a translated ellipsoid `w + B(B_2^m) ⊆ K₀` with `|det B| > 1`. -/
private theorem exists_larger_ellipsoid_of_norm_gt {m : ℕ} (hm : 2 ≤ m)
    {K₀ : Set (EuclideanSpace ℝ (Fin m))} (hKconv : Convex ℝ K₀)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 ⊆ K₀)
    {p : EuclideanSpace ℝ (Fin m)} (hpK : p ∈ K₀) (hp : (m : ℝ) < ‖p‖) :
    ∃ (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (w : EuclideanSpace ℝ (Fin m)),
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → w + B x ∈ K₀) ∧
      1 < |LinearMap.det B.toLinearMap| := by
  set α := ‖p‖
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hα_gt_m : (m : ℝ) < α := hp
  have hα_pos : 0 < α := by linarith
  have hα1 : 1 < α := by linarith
  have hα_sub_pos : 0 < α - 1 := by linarith
  have hm_sub_pos : 0 < (m : ℝ) - 1 := by linarith
  set e₁ : EuclideanSpace ℝ (Fin m) := α⁻¹ • p
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα_pos.le), inv_mul_cancel₀ hα_pos.ne']
  have hp_eq : p = α • e₁ := by
    rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
  -- Choose `μ` strictly between `2 / (α - 1)` and `2 / (m - 1)`.
  set μ : ℝ := 1 / (α - 1) + 1 / ((m : ℝ) - 1)
  have hμ_pos : 0 < μ := by positivity
  have hμ_gt : 2 < (α - 1) * μ := by
    have h1 : 1 / (α - 1) < 1 / ((m : ℝ) - 1) :=
      one_div_lt_one_div_of_lt hm_sub_pos (by linarith only [hα_gt_m])
    have h2 : 2 / (α - 1) < μ := by
      have : (2 : ℝ) / (α - 1) = 1 / (α - 1) + 1 / (α - 1) := by ring
      linarith only [this, h1]
    have := mul_lt_mul_of_pos_left h2 hα_sub_pos
    rwa [mul_div_cancel₀ _ hα_sub_pos.ne'] at this
  have hμ_lt : ((m : ℝ) - 1) * μ < 2 := by
    have h1 : 1 / (α - 1) < 1 / ((m : ℝ) - 1) :=
      one_div_lt_one_div_of_lt hm_sub_pos (by linarith only [hα_gt_m])
    have h2 : μ < 2 / ((m : ℝ) - 1) := by
      have : (2 : ℝ) / ((m : ℝ) - 1) = 1 / ((m : ℝ) - 1) + 1 / ((m : ℝ) - 1) := by ring
      linarith only [this, h1]
    have := mul_lt_mul_of_pos_left h2 hm_sub_pos
    rwa [mul_div_cancel₀ _ hm_sub_pos.ne'] at this
  have hgap_pos : 0 < 2 - ((m : ℝ) - 1) * μ := by linarith
  have hprod_pos : 0 < ((m : ℝ) - 1) * μ := mul_pos hm_sub_pos hμ_pos
  set t : ℝ := min ((2 - ((m : ℝ) - 1) * μ) / (4 * (((m : ℝ) - 1) * μ)))
    (min (1 / (2 * (((m : ℝ) - 1) * μ))) ((α - 1) / 4))
  have ht_pos : 0 < t := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ht1 : t ≤ (2 - ((m : ℝ) - 1) * μ) / (4 * (((m : ℝ) - 1) * μ)) := min_le_left _ _
  have ht2 : t ≤ 1 / (2 * (((m : ℝ) - 1) * μ)) := (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : t ≤ (α - 1) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hmμt_le : ((m : ℝ) - 1) * μ * t ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left ht2 hprod_pos.le
    calc ((m : ℝ) - 1) * μ * t ≤ ((m : ℝ) - 1) * μ * (1 / (2 * (((m : ℝ) - 1) * μ))) := this
      _ = 1 / 2 := by field_simp
  have hμt_le : μ * t ≤ 1 / 2 := by
    have h1m : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    nlinarith [mul_nonneg hμ_pos.le ht_pos.le]
  set a : ℝ := 1 + t
  set b : ℝ := √(1 - μ * t)
  have ha_pos : 0 < a := by linarith
  have hb2_pos : 0 < 1 - μ * t := by linarith
  have hb_pos : 0 < b := Real.sqrt_pos.2 hb2_pos
  have hb_sq : b ^ 2 = 1 - μ * t := Real.sq_sqrt hb2_pos.le
  -- Define `B x = b • x + (a - b) • (⟪e₁, x⟫ • e₁)` and `w = t • e₁`.
  let proj₁ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (innerSL ℝ e₁).smulRight e₁
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    b • ContinuousLinearMap.id ℝ _ + (a - b) • proj₁
  let w : EuclideanSpace ℝ (Fin m) := t • e₁
  refine ⟨B, w, ?_, ?_⟩
  · -- Containment: every `z = w + B x` with `‖x‖ ≤ 1` lies in `conv(B_2^m ∪ {p}) ⊆ K₀`.
    intro x hx
    set s := ⟪e₁, x⟫
    set x_perp := x - s • e₁
    have hperp_orth : ⟪e₁, x_perp⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm]
      simp [s]
    have hx_split : x = s • e₁ + x_perp := by simp [x_perp]
    have hx_sq : s ^ 2 + ‖x_perp‖ ^ 2 ≤ 1 := by
      have hnorm : ‖x‖ ^ 2 = s ^ 2 + ‖x_perp‖ ^ 2 := by
        conv_lhs => rw [hx_split]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, sq_abs,
          inner_smul_left, hperp_orth, mul_zero, mul_zero, add_zero]
      have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith only [hx, norm_nonneg x]
      linarith only [hnorm, hx2]
    set z := w + B x
    set x₁ := t + a * s
    set z_perp := b • x_perp
    have hz_split : z = x₁ • e₁ + z_perp := by
      simp only [z, w, B, proj₁, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, x₁, z_perp, s, x_perp]
      rw [smul_sub, smul_smul]
      module
    have hz_perp_orth : ⟪e₁, z_perp⟫ = 0 := by
      rw [inner_smul_right, hperp_orth, mul_zero]
    have hz_norm_sq : ‖z‖ ^ 2 = x₁ ^ 2 + ‖z_perp‖ ^ 2 := by
      rw [hz_split, norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, sq_abs,
        inner_smul_left, hz_perp_orth, mul_zero, mul_zero, add_zero]
    have hz_perp_sq : ‖z_perp‖ ^ 2 ≤ b ^ 2 * (1 - s ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hb_pos.le, mul_pow]
      nlinarith only [hx_sq, sq_nonneg b]
    have hs_abs : |s| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      nlinarith only [hx_sq, sq_nonneg ‖x_perp‖]
    have hs_ge : -1 ≤ s := (abs_le.1 hs_abs).1
    have hs_le : s ≤ 1 := (abs_le.1 hs_abs).2
    have hx₁_ge : -1 ≤ x₁ := by
      have ha_eq : a = 1 + t := rfl
      have hx₁_eq : x₁ = t + a * s := rfl
      nlinarith only [ha_eq, hx₁_eq, ht_pos, hs_ge]
    have hx₁_lt_α : x₁ < α := by
      have ha_eq : a = 1 + t := rfl
      have hx₁_eq : x₁ = t + a * s := rfl
      have h1 : x₁ ≤ 1 + 2 * t := by nlinarith only [ha_eq, hx₁_eq, ht_pos, hs_le]
      linarith only [h1, ht3, hα1]
    by_cases hcase : x₁ ≤ 1 / α
    · -- Case 1: `x₁ ≤ 1 / α`, so `z ∈ closedBall 0 1 ⊆ K₀`.
      refine hball ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [← abs_of_nonneg (norm_nonneg z), ← sq_le_one_iff_abs_le_one, hz_norm_sq]
      set u := x₁ + 1
      have hu0 : 0 ≤ u := by linarith only [hx₁_ge]
      have hu_le : u ≤ 1 + 1 / α := by linarith only [hcase]
      have hs_eq : s = (u - a) / a := by
        have h1 : u - a = a * s := by
          have : a = 1 + t := rfl
          have : x₁ = t + a * s := rfl
          linarith only [this, ‹a = 1 + t›]
        field_simp
        linarith only [h1]
      have hone_sub_s2 : 1 - s ^ 2 = (2 * a * u - u ^ 2) / a ^ 2 := by
        rw [hs_eq]
        field_simp
        ring
      have hlin : 0 ≤ 2 * a * (a - b ^ 2) - u * (a ^ 2 - b ^ 2) := by
        have ha2_sub_b2 : 0 ≤ a ^ 2 - b ^ 2 := by
          rw [hb_sq]
          have h1 : a ^ 2 - (1 - μ * t) = (2 + μ) * t + t ^ 2 := by ring
          nlinarith only [h1, hμ_pos, ht_pos]
        have hstep : 2 * a * (a - b ^ 2) - (1 + 1 / α) * (a ^ 2 - b ^ 2) ≥ 0 := by
          rw [hb_sq]
          have hident : 2 * a * (a - (1 - μ * t)) - (1 + 1 / α) * (a ^ 2 - (1 - μ * t)) =
              t / α * (((α - 1) * μ - 2) + t * ((α - 1) + 2 * α * μ)) := by
            have : a = 1 + t := rfl
            rw [this]
            field_simp
            ring
          rw [hident]
          have hpos1 : 0 < (α - 1) * μ - 2 := by linarith only [hμ_gt]
          have hpos2 : 0 < (α - 1) + 2 * α * μ := by nlinarith only [hα_sub_pos, hα_pos, hμ_pos]
          exact mul_nonneg (div_nonneg ht_pos.le hα_pos.le)
            (by nlinarith only [hpos1, hpos2, ht_pos])
        nlinarith only [hu_le, ha2_sub_b2, hstep]
      have hQ1 : x₁ ^ 2 + b ^ 2 * (1 - s ^ 2) ≤ 1 := by
        rw [hone_sub_s2]
        have hdiff : 1 - x₁ ^ 2 - b ^ 2 * ((2 * a * u - u ^ 2) / a ^ 2) =
            u / a ^ 2 * (2 * a * (a - b ^ 2) - u * (a ^ 2 - b ^ 2)) := by
          have : x₁ = u - 1 := by ring
          rw [this]
          field_simp
          ring
        have hnn : 0 ≤ u / a ^ 2 * (2 * a * (a - b ^ 2) - u * (a ^ 2 - b ^ 2)) :=
          mul_nonneg (div_nonneg hu0 (sq_nonneg a)) hlin
        linarith only [hdiff, hnn]
      linarith only [hQ1, hz_perp_sq]
    · -- Case 2: `1 / α < x₁ < α`, write `z` as a convex combination of a unit vector and `p`.
      push Not at hcase
      have hα2_pos : 0 < α ^ 2 - 1 := by nlinarith only [hα1]
      set r := α - t
      set y := x₁ - t
      have hy_eq : y = a * s := by ring
      have hQ2_pos : 0 ≤ (α - x₁) ^ 2 - (α ^ 2 - 1) * b ^ 2 * (1 - s ^ 2) := by
        set A := 1 + (α ^ 2 - 1) * b ^ 2 / a ^ 2
        set C := r ^ 2 - (α ^ 2 - 1) * b ^ 2
        have hA_pos : 0 < A := by positivity
        have hdisc : 0 ≤ A * C - r ^ 2 := by
          have hident : a ^ 2 * (A * C - r ^ 2) =
              (α ^ 2 - 1) * b ^ 2 * (t * (α + 1) * ((α - 1) * μ - 2)) := by
            simp only [A, C, r]
            rw [hb_sq]
            have ha_eq : a = 1 + t := rfl
            rw [ha_eq]
            field_simp
            ring
          have hpos_rhs : 0 ≤ (α ^ 2 - 1) * b ^ 2 * (t * (α + 1) * ((α - 1) * μ - 2)) := by
            have : 0 < (α - 1) * μ - 2 := by linarith only [hμ_gt]
            positivity
          nlinarith only [hident, hpos_rhs, sq_pos_of_pos ha_pos]
        have hquad : A * ((α - x₁) ^ 2 - (α ^ 2 - 1) * b ^ 2 * (1 - s ^ 2)) =
            (A * y - r) ^ 2 + (A * C - r ^ 2) := by
          have hs_y : s = y / a := by rw [hy_eq]; field_simp
          have hαx : α - x₁ = r - y := by ring
          rw [hs_y, hαx]
          simp only [A, C]
          field_simp
          ring
        nlinarith only [hquad, hdisc, hA_pos, sq_nonneg (A * y - r)]
      have hcone : (α ^ 2 - 1) * ‖z_perp‖ ^ 2 ≤ (α - x₁) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hz_perp_sq hα2_pos.le
        linarith only [h1, hQ2_pos]
      set lam := (α * x₁ - 1) / (α ^ 2 - 1)
      have hlam_pos : 0 < lam := by
        apply div_pos _ hα2_pos
        have h1 := mul_lt_mul_of_pos_left hcase hα_pos
        rw [mul_one_div_cancel hα_pos.ne'] at h1
        linarith only [h1]
      have hlam_lt_one : lam < 1 := by
        rw [div_lt_one hα2_pos]
        nlinarith only [hx₁_lt_α, hα_pos]
      have h1_sub_lam : 1 - lam = α * (α - x₁) / (α ^ 2 - 1) := by
        simp only [lam]
        field_simp
        ring
      have h1_sub_lam_pos : 0 < 1 - lam := by linarith only [hlam_lt_one]
      set q := (1 / α) • e₁ + ((1 - lam)⁻¹) • z_perp
      have hq_ball : q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, ← abs_of_nonneg (norm_nonneg q),
          ← sq_le_one_iff_abs_le_one]
        have hq_orth : ⟪e₁, ((1 - lam)⁻¹) • z_perp⟫ = 0 := by
          rw [inner_smul_right, hz_perp_orth, mul_zero]
        have hq_sq : ‖q‖ ^ 2 = (1 / α) ^ 2 + (1 - lam)⁻¹ ^ 2 * ‖z_perp‖ ^ 2 := by
          have hn1 : ‖(1 / α) • e₁‖ = 1 / α := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), he₁_norm, mul_one]
          have hn2 : ‖(1 - lam)⁻¹ • z_perp‖ = (1 - lam)⁻¹ * ‖z_perp‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          simp only [q]
          rw [norm_add_sq_real, hn1, hn2, mul_pow, inner_smul_left, hq_orth, mul_zero,
            mul_zero, add_zero]
        rw [hq_sq, h1_sub_lam]
        have hαx_pos : 0 < α - x₁ := by linarith only [hx₁_lt_α]
        have hgoal : (1 / α) ^ 2 + (α * (α - x₁) / (α ^ 2 - 1))⁻¹ ^ 2 * ‖z_perp‖ ^ 2 ≤ 1 := by
          have hrew : (α * (α - x₁) / (α ^ 2 - 1))⁻¹ ^ 2 * ‖z_perp‖ ^ 2 =
              (α ^ 2 - 1) / (α ^ 2 * (α - x₁) ^ 2) * ((α ^ 2 - 1) * ‖z_perp‖ ^ 2) := by
            field_simp
          rw [hrew]
          have hstep := mul_le_mul_of_nonneg_left hcone
            (show 0 ≤ (α ^ 2 - 1) / (α ^ 2 * (α - x₁) ^ 2) by positivity)
          have hsimp : (α ^ 2 - 1) / (α ^ 2 * (α - x₁) ^ 2) * (α - x₁) ^ 2 =
              (α ^ 2 - 1) / α ^ 2 := by
            field_simp
          have hsum : (1 / α) ^ 2 + (α ^ 2 - 1) / α ^ 2 = 1 := by
            field_simp
            ring
          linarith only [hstep, hsimp, hsum]
        exact hgoal
      have hz_conv : z = (1 - lam) • q + lam • p := by
        rw [hz_split, hp_eq]
        simp only [q, smul_add, smul_smul]
        rw [mul_inv_cancel₀ h1_sub_lam_pos.ne', one_smul]
        have hcoeff : (1 - lam) * (1 / α) + lam * α = x₁ := by
          simp only [lam]
          field_simp
          ring
        rw [add_right_comm, ← add_smul, hcoeff]
      rw [hz_conv]
      exact hKconv (hball hq_ball) hpK h1_sub_lam_pos.le hlam_pos.le (by ring)
  · -- Determinant > 1: apply `det_rankOne_perturbation`.
    have hdet : LinearMap.det B.toLinearMap = a * b ^ (m - 1) :=
      det_rankOne_perturbation (by omega) e₁ he₁_norm a b
    rw [hdet, abs_of_pos (by positivity)]
    have hdet_sq : 1 < (a * b ^ (m - 1)) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (m - 1) 2, pow_mul, hb_sq]
      have hbern : 1 - ((m - 1 : ℕ) : ℝ) * (μ * t) ≤ (1 - μ * t) ^ (m - 1) := by
        have := one_add_mul_le_pow (a := -(μ * t)) (by linarith : (-2 : ℝ) ≤ -(μ * t)) (m - 1)
        simpa [sub_eq_add_neg, mul_neg] using this
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hm_cast] at hbern
      have h1_sub_pos : 0 ≤ 1 - ((m : ℝ) - 1) * (μ * t) := by linarith only [hmμt_le]
      have h2t : 1 + 2 * t < a ^ 2 := by
        have h1 : a ^ 2 = 1 + 2 * t + t ^ 2 := by ring
        nlinarith only [h1, sq_pos_of_pos ht_pos]
      have h4t : 2 * (((m : ℝ) - 1) * μ) * t ≤ (2 - ((m : ℝ) - 1) * μ) / 2 := by
        have := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ 2 * (((m : ℝ) - 1) * μ))
        calc 2 * (((m : ℝ) - 1) * μ) * t
            ≤ 2 * (((m : ℝ) - 1) * μ) *
                ((2 - ((m : ℝ) - 1) * μ) / (4 * (((m : ℝ) - 1) * μ))) := this
          _ = (2 - ((m : ℝ) - 1) * μ) / 2 := by field_simp; ring
      have hprod_gt : 1 < (1 + 2 * t) * (1 - ((m : ℝ) - 1) * (μ * t)) := by
        have hident : (1 + 2 * t) * (1 - ((m : ℝ) - 1) * (μ * t)) - 1 =
            t * (2 - ((m : ℝ) - 1) * μ - 2 * (((m : ℝ) - 1) * μ) * t) := by ring
        have hbr : 0 < 2 - ((m : ℝ) - 1) * μ - 2 * (((m : ℝ) - 1) * μ) * t := by
          linarith only [hgap_pos, h4t]
        nlinarith only [hident, mul_pos ht_pos hbr]
      have hstep : (1 + 2 * t) * (1 - ((m : ℝ) - 1) * (μ * t)) ≤ a ^ 2 * (1 - μ * t) ^ (m - 1) :=
        mul_le_mul h2t.le hbern h1_sub_pos (sq_nonneg a)
      linarith only [hprod_gt, hstep]
    nlinarith only [hdet_sq, mul_pos ha_pos (pow_pos hb_pos (m - 1))]

/-- One-dimensional case of the asymmetric John ellipsoid perturbation. -/
private theorem exists_larger_ellipsoid_of_norm_gt_one
    {K₀ : Set (EuclideanSpace ℝ (Fin 1))} (hKconv : Convex ℝ K₀)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ K₀)
    {p : EuclideanSpace ℝ (Fin 1)} (hpK : p ∈ K₀) (hp : (1 : ℝ) < ‖p‖) :
    ∃ (B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (w : EuclideanSpace ℝ (Fin 1)),
      (∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ 1 → w + B x ∈ K₀) ∧
      1 < |LinearMap.det B.toLinearMap| := by
  set α := ‖p‖
  have hα_pos : 0 < α := by linarith
  set e₁ : EuclideanSpace ℝ (Fin 1) := α⁻¹ • p
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα_pos.le), inv_mul_cancel₀ hα_pos.ne']
  have hp_eq : p = α • e₁ := by
    rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
  let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((α + 1) / 2) • ContinuousLinearMap.id ℝ _
  let w : EuclideanSpace ℝ (Fin 1) := ((α - 1) / 2) • e₁
  refine ⟨B, w, ?_, ?_⟩
  · intro x hx
    have hcoord : x = ⟪e₁, x⟫ • e₁ := by
      have he0 : |e₁ 0| = 1 := by
        rw [← he₁_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs]
      have he0_sq : e₁ 0 * e₁ 0 = 1 := by
        rw [← sq, ← sq_abs, he0, one_pow]
      ext i
      fin_cases i
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, conj_trivial]
      calc x 0 = x 0 * (e₁ 0 * e₁ 0) := by rw [he0_sq, mul_one]
        _ = x 0 * e₁ 0 * e₁ 0 := by ring
    set s := ⟪e₁, x⟫
    have hs_abs : |s| ≤ 1 := by
      calc |s| = |⟪e₁, x⟫| := rfl
        _ ≤ ‖e₁‖ * ‖x‖ := abs_real_inner_le_norm e₁ x
        _ ≤ 1 * 1 := by rw [he₁_norm]; exact mul_le_mul_of_nonneg_left hx zero_le_one
        _ = 1 := one_mul 1
    set lam := (1 + s) / 2
    have hlam0 : 0 ≤ lam := by
      have h1 : -1 ≤ s := (abs_le.1 hs_abs).1
      have : lam = (1 + s) / 2 := rfl
      linarith only [h1, this]
    have hlam1 : 0 ≤ 1 - lam := by
      have h2 : s ≤ 1 := (abs_le.1 hs_abs).2
      have : lam = (1 + s) / 2 := rfl
      linarith only [h2, this]
    have hneg : -e₁ ∈ K₀ := hball (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he₁_norm])
    have hcomb : w + B x = (1 - lam) • (-e₁) + lam • p := by
      rw [hp_eq]
      simp only [w, B, smul_apply, ContinuousLinearMap.id_apply]
      conv_lhs => rw [hcoord]
      simp only [smul_smul, smul_neg, lam]
      module
    rw [hcomb]
    exact hKconv hneg hpK hlam1 hlam0 (by ring)
  · have hdet : LinearMap.det B.toLinearMap = (α + 1) / 2 := by
      change LinearMap.det (((α + 1) / 2) • LinearMap.id) = (α + 1) / 2
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
    rw [hdet, abs_of_pos (by linarith)]
    linarith

/-- **Asymmetric John's ellipsoid theorem** (Matoušek, *Lectures on Discrete Geometry*, Theorem
8.4.1): every compact convex body `K ⊆ ℝ^m` (`1 ≤ m`) with nonempty interior contains an ellipsoid
`v + A(B_2^m)` whose dilation by factor `m` around its center `v` encloses `K`. -/
theorem exists_john_ellipsoid {m : ℕ} (hm : 1 ≤ m)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hKint : (interior K).Nonempty) :
    ∃ (v : EuclideanSpace ℝ (Fin m))
      (A : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → v + A x ∈ K) ∧
      (∀ y ∈ K, ‖A.symm (y - v)‖ ≤ m) := by
  let E := EuclideanSpace ℝ (Fin m)
  set S : Set ((E →L[ℝ] E) × E) := {p | ∀ x : E, ‖x‖ ≤ 1 → p.2 + p.1 x ∈ K}
  -- Step 1: `S` is compact and contains an element of positive determinant.
  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : E)
  have hR_nn : 0 ≤ R := by
    obtain ⟨y₀, hy₀⟩ := hKint
    have := hR (interior_subset hy₀)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (norm_nonneg y₀).trans this
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ (x : {x : E // ‖x‖ ≤ 1}),
        (fun p : (E →L[ℝ] E) × E ↦ p.2 + p.1 x.1) ⁻¹' K := by
      ext p
      simp [S]
    rw [hS_eq]
    refine isClosed_iInter fun x ↦ hKcomp.isClosed.preimage ?_
    exact continuous_snd.add ((ContinuousLinearMap.apply ℝ E x.1).continuous.comp continuous_fst)
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : (E →L[ℝ] E) × E)) (r := 2 * R)).subset ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hv_mem : p.2 ∈ K := by
      have := hp 0 (by simp)
      simpa using this
    have hv_norm : ‖p.2‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hv_mem
    have hT_norm : ‖p.1‖ ≤ 2 * R := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
        have hmem := hp (‖x‖⁻¹ • x) hunit
        have hnorm_sum : ‖p.2 + p.1 (‖x‖⁻¹ • x)‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
        have h1 : ‖p.1 (‖x‖⁻¹ • x)‖ ≤ 2 * R := by
          calc ‖p.1 (‖x‖⁻¹ • x)‖ = ‖(p.2 + p.1 (‖x‖⁻¹ • x)) - p.2‖ := by abel_nf
            _ ≤ ‖p.2 + p.1 (‖x‖⁻¹ • x)‖ + ‖p.2‖ := norm_sub_le _ _
            _ ≤ R + R := add_le_add hnorm_sum hv_norm
            _ = 2 * R := by ring
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le)] at h1
        have := mul_le_mul_of_nonneg_left h1 hxn.le
        rwa [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul, mul_comm ‖x‖ (2 * R)] at this
    exact max_le hT_norm (by linarith)
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨v₀, hv₀⟩ := hKint
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv₀)
  have hhalf_sub : ∀ x : E, ‖x‖ ≤ 1 → v₀ + ((r₀ / 2) • ContinuousLinearMap.id ℝ E) x ∈ K := by
    intro x hx
    apply hr₀_sub
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [smul_apply, ContinuousLinearMap.id_apply, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r₀ / 2)]
    nlinarith
  have hp₀_mem : ((r₀ / 2) • ContinuousLinearMap.id ℝ E, v₀) ∈ S := hhalf_sub
  let φ : (E →L[ℝ] E) × E → ℝ := fun p ↦ |LinearMap.det p.1.toLinearMap|
  have hφ_cont : Continuous φ :=
    (ContinuousLinearMap.continuous_det.comp continuous_fst).abs
  obtain ⟨⟨T, v⟩, hTv_mem, hTv_max⟩ := hS_comp.exists_isMaxOn ⟨_, hp₀_mem⟩ hφ_cont.continuousOn
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := by
    have h0 : φ ((r₀ / 2) • ContinuousLinearMap.id ℝ E, v₀) = (r₀ / 2) ^ m := by
      simp only [φ]
      change |LinearMap.det ((r₀ / 2) • LinearMap.id)| = (r₀ / 2) ^ m
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
        abs_of_pos (pow_pos (by positivity) m)]
    have hle : φ ((r₀ / 2) • ContinuousLinearMap.id ℝ E, v₀) ≤ φ (T, v) := hTv_max hp₀_mem
    rw [h0] at hle
    exact lt_of_lt_of_le (pow_pos (by positivity) m) hle
  have hdet_ne : T.det ≠ 0 := abs_pos.1 hdet_pos
  -- Step 2: Upgrade `T` to a `ContinuousLinearEquiv` `A` and pull back `K` to `K₀`.
  let A : E ≃L[ℝ] E := T.toContinuousLinearEquivOfDetNeZero hdet_ne
  have hA_apply : ∀ x : E, A x = T x := T.toContinuousLinearEquivOfDetNeZero_apply hdet_ne
  refine ⟨v, A, ?_, ?_⟩
  · intro x hx
    rw [hA_apply]
    exact hTv_mem x hx
  · -- Step 3: Pull back `K` to `K₀ = {z | v + A z ∈ K}` and apply the variational contradiction.
    let K₀ : Set E := {z | v + A z ∈ K}
    have hK₀_conv : Convex ℝ K₀ := by
      intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
      change v + A (c₁ • x + c₂ • y) ∈ K
      have hv_split : v = c₁ • v + c₂ • v := by rw [← add_smul, hsum, one_smul]
      have hcomb : v + A (c₁ • x + c₂ • y) = c₁ • (v + A x) + c₂ • (v + A y) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_add]
        conv_lhs => rw [hv_split]
        abel
      rw [hcomb]
      exact hKconv hx hy hc₁ hc₂ hsum
    have hK₀_ball : Metric.closedBall (0 : E) 1 ⊆ K₀ := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      change v + A x ∈ K
      rw [hA_apply]
      exact hTv_mem x hx
    have hK₀_max : ∀ (B : E →L[ℝ] E) (w : E),
        (∀ x : E, ‖x‖ ≤ 1 → w + B x ∈ K₀) → |LinearMap.det B.toLinearMap| ≤ 1 := by
      intro B w hBw
      have hmem : (T.comp B, v + A w) ∈ S := by
        intro x hx
        have h1 : v + A (w + B x) ∈ K := hBw x hx
        have h2 : v + A w + (T.comp B) x = v + A (w + B x) := by
          rw [map_add, ← add_assoc, ContinuousLinearMap.comp_apply, ← hA_apply (B x)]
        rwa [h2]
      have hle : φ (T.comp B, v + A w) ≤ φ (T, v) := hTv_max hmem
      simp only [φ] at hle
      have hcomp : (T.comp B).toLinearMap = T.toLinearMap.comp B.toLinearMap := rfl
      rw [hcomp, LinearMap.det_comp, abs_mul] at hle
      nlinarith
    intro y hyK
    set z := A.symm (y - v)
    have hzK₀ : z ∈ K₀ := by
      change v + A (A.symm (y - v)) ∈ K
      simpa using hyK
    by_contra hgt
    push Not at hgt
    rcases eq_or_lt_of_le hm with rfl | hm2
    · obtain ⟨B, w, hBw, hdetB⟩ := exists_larger_ellipsoid_of_norm_gt_one hK₀_conv hK₀_ball hzK₀
        (by simpa using hgt)
      linarith [hK₀_max B w hBw]
    · obtain ⟨B, w, hBw, hdetB⟩ := exists_larger_ellipsoid_of_norm_gt hm2 hK₀_conv hK₀_ball hzK₀
        hgt
      linarith [hK₀_max B w hBw]

/-- Every finite point set `R_m ⊆ ℝ^m` containing `0` and spanning `ℝ^m` has a convex hull with
nonempty interior (witnessed by an open ball around the barycenter of a basis extracted from
`R_m`). -/
private theorem interior_convexHull_nonempty_of_span_top {m : ℕ}
    {R_m : Set (EuclideanSpace ℝ (Fin m))} (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ R_m)
    (hspan : Submodule.span ℝ R_m = ⊤) :
    (interior (convexHull ℝ R_m)).Nonempty := by
  classical
  obtain ⟨I, hIR, hspanI, hliI⟩ := exists_linearIndependent ℝ R_m
  rw [hspan] at hspanI
  let b : Module.Basis I ℝ (EuclideanSpace ℝ (Fin m)) :=
    Module.Basis.mk hliI (by rw [Subtype.range_coe_subtype]; exact le_of_eq hspanI.symm)
  have hfinI : Finite I := Module.Finite.finite_basis b
  let _ : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = m := by
    have := Module.finrank_eq_card_basis b
    rw [finrank_euclideanSpace_fin] at this
    exact this.symm
  let bary : EuclideanSpace ℝ (Fin m) :=
    ((m + 1 : ℝ)⁻¹) • ∑ i : I, (i : EuclideanSpace ℝ (Fin m))
  refine ⟨bary, mem_interior.2 ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin m)) :=
    {x | (∀ i : I, 0 < b.coord i x) ∧ ∑ i : I, b.coord i x < 1}
  refine ⟨U, ?_, ?_, ?_⟩
  · -- Every `x ∈ U` is a convex combination of `0` and `{i : I} ⊆ R_m`.
    intro x hx
    have hcoeff_pos : ∀ i : I, 0 < b.coord i x := hx.1
    have hsum_lt : ∑ i : I, b.coord i x < 1 := hx.2
    let S : Finset (EuclideanSpace ℝ (Fin m)) :=
      insert (0 : EuclideanSpace ℝ (Fin m)) (Finset.univ.image (Subtype.val : I → _))
    let w : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦
      if hu : u ∈ I then b.coord ⟨u, hu⟩ x
      else if u = 0 then 1 - ∑ i : I, b.coord i x else 0
    have h0_not_I : (0 : EuclideanSpace ℝ (Fin m)) ∉ I := by
      intro h0I
      have := hliI.ne_zero (⟨0, h0I⟩ : I)
      exact this rfl
    have hw_nn : ∀ u ∈ S, 0 ≤ w u := by
      intro u _
      simp only [w]
      split_ifs with hu h0'
      · exact (hcoeff_pos ⟨u, hu⟩).le
      · linarith
      · exact le_rfl
    have hsum_img : ∑ u ∈ Finset.univ.image (Subtype.val : I → _), w u = ∑ i : I, b.coord i x := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, i.2]
    have hw_sum : ∑ u ∈ S, w u = 1 := by
      have h0_not_img : (0 : EuclideanSpace ℝ (Fin m)) ∉
          Finset.univ.image (Subtype.val : I → _) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi
        exact h0_not_I (hi ▸ i.2)
      rw [Finset.sum_insert h0_not_img, hsum_img]
      simp [w, h0_not_I]
    have hcomb_img : ∑ u ∈ Finset.univ.image (Subtype.val : I → _), w u • u = x := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
      have hrepr := b.sum_repr x
      rw [← hrepr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, i.2, b]
    have hx_eq : ∑ u ∈ S, w u • u = x := by
      have h0_not_img : (0 : EuclideanSpace ℝ (Fin m)) ∉
          Finset.univ.image (Subtype.val : I → _) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi
        exact h0_not_I (hi ▸ i.2)
      rw [Finset.sum_insert h0_not_img, smul_zero, zero_add, hcomb_img]
    have hS_sub : (S : Set (EuclideanSpace ℝ (Fin m))) ⊆ R_m := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu'
      · exact h0
      · rcases Finset.mem_image.1 hu' with ⟨i, -, rfl⟩
        exact hIR i.2
    rw [← hx_eq]
    have hmemS : ∑ u ∈ S, w u • u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m))) :=
      (convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m)))).sum_mem
        (t := S) (w := w) (z := fun u ↦ u) hw_nn hw_sum
        (fun u hu ↦ subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin m))) hu)
    exact convexHull_mono hS_sub hmemS
  · -- `U` is open as a finite intersection of open preimages of linear functionals.
    have hcont : ∀ i : I, Continuous (b.coord i) := fun i ↦
      LinearMap.continuous_of_finiteDimensional (b.coord i)
    have hopen1 : IsOpen {x : EuclideanSpace ℝ (Fin m) | ∀ i : I, 0 < b.coord i x} := by
      have : {x : EuclideanSpace ℝ (Fin m) | ∀ i : I, 0 < b.coord i x} =
          ⋂ i : I, (b.coord i) ⁻¹' Set.Ioi 0 := by ext x; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (hcont i)
    have hopen2 : IsOpen {x : EuclideanSpace ℝ (Fin m) | ∑ i : I, b.coord i x < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact hopen1.inter hopen2
  · -- `bary ∈ U`.
    have hbary_coord : ∀ i : I, b.coord i bary = (m + 1 : ℝ)⁻¹ := by
      intro i
      simp only [bary, map_smul, map_sum, smul_eq_mul]
      have h1 : ∀ j : I, b.coord i (j : EuclideanSpace ℝ (Fin m)) = if i = j then 1 else 0 := by
        intro j
        have hbj : (j : EuclideanSpace ℝ (Fin m)) = b j := by simp [b]
        rw [hbj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      simp [h1]
    refine ⟨fun i ↦ by rw [hbary_coord]; positivity, ?_⟩
    simp only [hbary_coord, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [mul_inv_lt_iff₀ hpos, one_mul]
    linarith

/-- Symmetric bilinear quadratic form evaluation `(x - c)ᵀ Q (x - c)` on `ℝ^k`. -/
def quadFormAt {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) (c x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, Q i j * (x i - c i) * (x j - c j)

/-- **Affine-hull and thickened John ellipsoid lemma** for any nonempty finite set `R' ⊆ ℝ^k`
and any ambient finite set `U' ⊆ ℝ^k`: there exist a center `v`, a subset `E' ⊆ conv(R')`
containing `v`, and a quadratic form `(Q, v)` (an ellipsoid `E_thick = {q ≤ 1}`) such that:
1. `R' ⊆ E_thick`, and
2. every point `u ∈ U' ∩ E_thick` either equals `v` or lies on a ray `v + t (w - v)` with
   `w ∈ E'` and `0 ≤ t ≤ k`. -/
theorem exists_thickened_john_ellipsoid {k : ℕ}
    (R' U' : Finset (EuclideanSpace ℝ (Fin k))) (hRne : R'.Nonempty) :
    ∃ (Q : Matrix (Fin k) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k))
      (E' : Set (EuclideanSpace ℝ (Fin k))),
      v ∈ E' ∧ E' ⊆ convexHull ℝ (R' : Set (EuclideanSpace ℝ (Fin k))) ∧
      (∀ x ∈ R', quadFormAt Q v x ≤ 1) ∧
      (∀ u ∈ U', quadFormAt Q v u ≤ 1 →
        u = v ∨ ∃ w ∈ E', ∃ t : ℝ, 0 ≤ t ∧ t ≤ k ∧ u = v + t • (w - v)) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hRne
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin k)) :=
    Submodule.span ℝ ((fun x ↦ x - a₀) '' (R' : Set (EuclideanSpace ℝ (Fin k))))
  set m := Module.finrank ℝ V
  have hmk : m ≤ k := by
    calc m ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.finrank_le V
      _ = k := finrank_euclideanSpace_fin
  by_cases hm0 : m = 0
  · -- Degenerate 0-dimensional case: all points of `R'` equal `a₀`.
    have hVbot : V = ⊥ := Submodule.finrank_eq_zero.1 hm0
    have hR_eq : ∀ x ∈ R', x = a₀ := by
      intro x hx
      have hmem : x - a₀ ∈ V := Submodule.subset_span ⟨x, hx, rfl⟩
      rw [hVbot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hmem
    -- Pick a large scalar `Λ > 0` separating every `u ∈ U'` with `u ≠ a₀`.
    let Uneq := U'.filter (fun u ↦ u ≠ a₀)
    let Λ : ℝ := 1 + ∑ u ∈ Uneq, (‖u - a₀‖ ^ 2)⁻¹ * 2
    have hΛ_pos : 0 < Λ := by
      have hsum_nn : 0 ≤ ∑ u ∈ Uneq, (‖u - a₀‖ ^ 2)⁻¹ * 2 :=
        Finset.sum_nonneg fun u _ ↦ by positivity
      linarith
    let Q : Matrix (Fin k) (Fin k) ℝ := Λ • (1 : Matrix (Fin k) (Fin k) ℝ)
    refine ⟨Q, a₀, {a₀}, rfl, ?_, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact subset_convexHull ℝ _ ha₀
    · intro x hx
      rw [hR_eq x hx]
      simp [quadFormAt]
    · intro u hu hqu
      left
      by_contra hne
      have hu_mem : u ∈ Uneq := Finset.mem_filter.2 ⟨hu, hne⟩
      have hdist_pos : 0 < ‖u - a₀‖ ^ 2 := by
        rw [sq_pos_iff]
        exact norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
      have hΛ_ge : (‖u - a₀‖ ^ 2)⁻¹ * 2 ≤ Λ := by
        have hsingle := Finset.single_le_sum (f := fun w ↦ (‖w - a₀‖ ^ 2)⁻¹ * 2)
          (fun w _ ↦ by positivity) hu_mem
        linarith
      have hq_val : quadFormAt Q a₀ u = Λ * ‖u - a₀‖ ^ 2 := by
        simp only [quadFormAt, Q, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [sq]; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hq_val] at hqu
      have h2 : 2 ≤ Λ * ‖u - a₀‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hΛ_ge hdist_pos.le
        rwa [mul_comm _ (2 : ℝ), mul_assoc, inv_mul_cancel₀ hdist_pos.ne', mul_one] at this
      linarith
  · -- Positive-dimensional case `1 ≤ m ≤ k`: apply asymmetric John's theorem inside `V ≅ ℝ^m`.
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let bV : OrthonormalBasis (Fin m) ℝ V := stdOrthonormalBasis ℝ V
    let ιV : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      V.subtype.comp bV.repr.symm.toLinearMap
    let πV : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      bV.repr.toLinearMap.comp V.orthogonalProjectionOnto.toLinearMap
    have hπV_ιV : ∀ y, πV (ιV y) = y := fun y ↦ by
      change bV.repr (V.orthogonalProjectionOnto (bV.repr.symm y : EuclideanSpace ℝ (Fin k))) = y
      have hmem : (bV.repr.symm y : EuclideanSpace ℝ (Fin k)) ∈ V := (bV.repr.symm y).2
      have hproj : V.orthogonalProjectionOnto (bV.repr.symm y : EuclideanSpace ℝ (Fin k)) =
          bV.repr.symm y := by
        apply Subtype.ext
        exact Submodule.starProjection_eq_self_iff.2 hmem
      rw [hproj]
      exact bV.repr.apply_symm_apply y
    have hιV_πV : ∀ x ∈ V, ιV (πV x) = x := fun x hx ↦ by
      change (bV.repr.symm (bV.repr (V.orthogonalProjectionOnto x)) :
        EuclideanSpace ℝ (Fin k)) = x
      rw [bV.repr.symm_apply_apply]
      exact Submodule.starProjection_eq_self_iff.2 hx
    -- Map `R' - a₀` into `ℝ^m`.
    let R_m : Set (EuclideanSpace ℝ (Fin m)) := πV '' ((fun x ↦ x - a₀) '' (R' : Set _))
    have hR_m_fin : R_m.Finite := ((R'.finite_toSet.image _).image _)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ R_m :=
      ⟨0, ⟨a₀, ha₀, sub_self a₀⟩, map_zero πV⟩
    have hspan_top : Submodule.span ℝ R_m = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hyV : ιV y ∈ V := (bV.repr.symm y).2
      have hmap : V.map πV = Submodule.span ℝ R_m := by
        rw [Submodule.map_span]
      have hmem : πV (ιV y) ∈ V.map πV := ⟨ιV y, hyV, rfl⟩
      rw [hπV_ιV, hmap] at hmem
      exact hmem
    let K := convexHull ℝ R_m
    have hKcomp : IsCompact K := hR_m_fin.isCompact_convexHull (𝕜 := ℝ)
    have hKconv : Convex ℝ K := convex_convexHull ℝ R_m
    have hKint : (interior K).Nonempty := interior_convexHull_nonempty_of_span_top h0_mem hspan_top
    obtain ⟨v_m, A, hA_in, hA_out⟩ := exists_john_ellipsoid hm1 hKcomp hKconv hKint
    -- Lift `v_m` and the inscribed ellipsoid back to `a₀ + V ⊆ ℝ^k`.
    let v : EuclideanSpace ℝ (Fin k) := a₀ + ιV v_m
    let E' : Set (EuclideanSpace ℝ (Fin k)) :=
      (fun y ↦ v + ιV (A y)) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    have hv_mem : v ∈ E' := ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
    have hE'_sub : E' ⊆ convexHull ℝ (R' : Set (EuclideanSpace ℝ (Fin k))) := by
      rintro z ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have hyK : v_m + A y ∈ convexHull ℝ R_m := hA_in y hy
      -- The affine map `u ↦ a₀ + ιV u` sends `R_m` into `R'` and preserves `convexHull`.
      let aff : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
        (AffineMap.const ℝ _ a₀) + ιV.toAffineMap
      have haff_apply : ∀ u, aff u = a₀ + ιV u := fun u ↦ by
        simp [aff]
      have himg : aff '' R_m ⊆ (R' : Set (EuclideanSpace ℝ (Fin k))) := by
        rintro _ ⟨_, ⟨_, ⟨x, hxR, rfl⟩, rfl⟩, rfl⟩
        rw [haff_apply, hιV_πV (x - a₀) (Submodule.subset_span ⟨x, hxR, rfl⟩), add_sub_cancel]
        exact hxR
      have hmem_img : aff (v_m + A y) ∈ convexHull ℝ (aff '' R_m) := by
        rw [← AffineMap.image_convexHull]
        exact ⟨v_m + A y, hyK, rfl⟩
      have hval : aff (v_m + A y) = v + ιV (A y) := by
        rw [haff_apply, map_add, add_assoc]
      dsimp only
      rw [← hval]
      exact convexHull_mono himg hmem_img
    -- Construct the thickened quadratic form on `ℝ^k`:
    -- `q(x) = m⁻² ‖A.symm (πV (x - v))‖² + Λ ‖x - v - V.starProjection (x - v)‖²`.
    let Uoff := U'.filter (fun u ↦ u - v ∉ V)
    let Λ : ℝ := 1 + ∑ u ∈ Uoff, (‖(u - v) - V.starProjection (u - v)‖ ^ 2)⁻¹ * 2
    have hΛ_pos : 0 < Λ := by
      have hnn : 0 ≤ ∑ u ∈ Uoff, (‖(u - v) - V.starProjection (u - v)‖ ^ 2)⁻¹ * 2 :=
        Finset.sum_nonneg fun u _ ↦ by positivity
      linarith
    let L₁ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      ((m : ℝ)⁻¹ • A.symm.toLinearMap).comp πV
    let L₂ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
      (√Λ) • (LinearMap.id - V.starProjection.toLinearMap)
    let eb := EuclideanSpace.basisFun (Fin k) ℝ
    let Q : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
      ⟪L₁ (eb i), L₁ (eb j)⟫ + ⟪L₂ (eb i), L₂ (eb j)⟫
    have hquad_eq : ∀ x : EuclideanSpace ℝ (Fin k),
        quadFormAt Q v x = ‖L₁ (x - v)‖ ^ 2 + ‖L₂ (x - v)‖ ^ 2 := by
      intro x
      have hx_exp : x - v = ∑ i : Fin k, (x i - v i) • eb i := by
        ext j
        simp [eb, EuclideanSpace.basisFun_apply, Pi.single_apply]
      have hL₁_sq : ‖L₁ (x - v)‖ ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k, ⟪L₁ (eb i), L₁ (eb j)⟫ * (x i - v i) * (x j - v j) := by
        rw [← real_inner_self_eq_norm_sq, hx_exp, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        ring
      have hL₂_sq : ‖L₂ (x - v)‖ ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k, ⟪L₂ (eb i), L₂ (eb j)⟫ * (x i - v i) * (x j - v j) := by
        rw [← real_inner_self_eq_norm_sq, hx_exp, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        ring
      rw [hL₁_sq, hL₂_sq, ← Finset.sum_add_distrib]
      simp only [quadFormAt, Q, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hL₁_norm : ∀ z, ‖L₁ z‖ = (m : ℝ)⁻¹ * ‖A.symm (πV z)‖ := fun z ↦ by
      simp only [L₁, LinearMap.comp_apply, LinearMap.smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]
      rfl
    have hL₂_norm_sq : ∀ z, ‖L₂ z‖ ^ 2 = Λ * ‖z - V.starProjection z‖ ^ 2 := fun z ↦ by
      simp only [L₂, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg Λ),
        mul_pow, Real.sq_sqrt hΛ_pos.le]
    refine ⟨Q, v, E', hv_mem, hE'_sub, ?_, ?_⟩
    · -- Every `x ∈ R'` satisfies `quadFormAt Q v x ≤ 1`.
      intro x hx
      rw [hquad_eq]
      have hxV : x - v ∈ V := by
        have h1 : x - a₀ ∈ V := Submodule.subset_span ⟨x, hx, rfl⟩
        have h2 : ιV v_m ∈ V := (bV.repr.symm v_m).2
        have heq : x - v = (x - a₀) - ιV v_m := by simp [v]; abel
        rw [heq]
        exact V.sub_mem h1 h2
      have hL₂_zero : ‖L₂ (x - v)‖ ^ 2 = 0 := by
        rw [hL₂_norm_sq, Submodule.starProjection_eq_self_iff.2 hxV, sub_self, norm_zero]
        ring
      have hπ_eq : πV (x - v) = πV (x - a₀) - v_m := by
        have heq : x - v = (x - a₀) - ιV v_m := by simp [v]; abel
        rw [heq, map_sub, hπV_ιV]
      have hmemK : πV (x - a₀) ∈ K :=
        subset_convexHull ℝ R_m ⟨x - a₀, ⟨x, hx, rfl⟩, rfl⟩
      have hbound : ‖A.symm (πV (x - v))‖ ≤ m := by
        rw [hπ_eq]
        exact hA_out _ hmemK
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      rw [hL₂_zero, add_zero, hL₁_norm]
      have hle1 : (m : ℝ)⁻¹ * ‖A.symm (πV (x - v))‖ ≤ 1 := by
        rw [inv_mul_le_iff₀ hm_pos, mul_one]
        exact hbound
      nlinarith [mul_nonneg (inv_nonneg.2 hm_pos.le) (norm_nonneg (A.symm (πV (x - v))))]
    · -- Every `u ∈ U'` with `quadFormAt Q v u ≤ 1` lies in `v + m (E' - v)`.
      intro u hu hqu
      rw [hquad_eq] at hqu
      have huV : u - v ∈ V := by
        by_contra hnotV
        have hu_mem : u ∈ Uoff := Finset.mem_filter.2 ⟨hu, hnotV⟩
        have hperp_ne : (u - v) - V.starProjection (u - v) ≠ 0 := by
          intro h0
          apply hnotV
          rw [sub_eq_zero] at h0
          rw [h0]
          exact Submodule.starProjection_apply_mem V _
        have hperp_pos : 0 < ‖(u - v) - V.starProjection (u - v)‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.2 hperp_ne)
        have hΛ_ge : (‖(u - v) - V.starProjection (u - v)‖ ^ 2)⁻¹ * 2 ≤ Λ := by
          have hsingle := Finset.single_le_sum
            (f := fun w ↦ (‖(w - v) - V.starProjection (w - v)‖ ^ 2)⁻¹ * 2)
            (fun w _ ↦ by positivity) hu_mem
          linarith
        have hL₂_ge : 2 ≤ ‖L₂ (u - v)‖ ^ 2 := by
          rw [hL₂_norm_sq]
          have := mul_le_mul_of_nonneg_right hΛ_ge hperp_pos.le
          rwa [mul_comm _ (2 : ℝ), mul_assoc, inv_mul_cancel₀ hperp_pos.ne', mul_one] at this
        nlinarith [sq_nonneg ‖L₁ (u - v)‖]
      by_cases huv : u = v
      · exact Or.inl huv
      · right
        set y := A.symm (πV (u - v))
        set t := ‖y‖
        have ht_pos : 0 < t := by
          rw [norm_pos_iff]
          intro hy0
          apply huv
          have hπ0 : πV (u - v) = 0 := A.symm.injective (by simpa [y] using hy0)
          have := hιV_πV (u - v) huV
          rw [hπ0, map_zero] at this
          exact sub_eq_zero.1 this.symm
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
        have ht_le_m : t ≤ m := by
          have hsq : ((m : ℝ)⁻¹ * t) ^ 2 ≤ 1 := by
            have h1 : ‖L₁ (u - v)‖ = (m : ℝ)⁻¹ * t := hL₁_norm (u - v)
            rw [← h1]
            nlinarith only [hqu, sq_nonneg ‖L₂ (u - v)‖]
          have hle1 : (m : ℝ)⁻¹ * t ≤ 1 := by
            nlinarith only [hsq, mul_pos (inv_pos.2 hm_pos) ht_pos]
          rwa [inv_mul_le_iff₀ hm_pos, mul_one] at hle1
        have ht_le_k : t ≤ k := ht_le_m.trans (by exact_mod_cast hmk)
        let w : EuclideanSpace ℝ (Fin k) := v + ιV (A (t⁻¹ • y))
        have hw_mem : w ∈ E' := by
          refine ⟨t⁻¹ • y, ?_, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
        refine ⟨w, hw_mem, t, ht_pos.le, ht_le_k, ?_⟩
        have hsub : w - v = ιV (A (t⁻¹ • y)) := add_sub_cancel_left v _
        rw [hsub, ← map_smul, ← map_smul, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
        simp only [y, ContinuousLinearEquiv.apply_symm_apply]
        rw [hιV_πV (u - v) huV, add_sub_cancel]

end AsymmetricJohn

/-! ### Part 2: VC-dimension of quadratic inequalities (and ellipsoid complements) -/

section QuadVCDim

/-- Boolean indicator of a strict quadratic inequality `xᵀ Q x + bᵀ x + γ > 0` on `ℝ^k`. -/
noncomputable def quadConcept {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (γ : ℝ) :
    EuclideanSpace ℝ (Fin k) → Bool := by
  classical
  exact fun x ↦ decide ((∑ i : Fin k, ∑ j : Fin k, Q i j * x i * x j) +
    (∑ i : Fin k, b i * x i) + γ > 0)

/-- The concept class of all strict quadratic inequalities on `ℝ^k`, which contains the complement
of every ellipsoid `{x | (x - c)ᵀ Q (x - c) > 1}`. -/
def quadClass (k : ℕ) : Cslib.MachineLearning.PACLearning.ConceptClass
    (EuclideanSpace ℝ (Fin k)) Bool :=
  {g | ∃ (Q : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (γ : ℝ), g = quadConcept Q b γ}

/-- The complement `{x | 1 < quadFormAt Q c x}` of any ellipsoid belongs to `quadClass k`. -/
theorem ellipsoidCompl_mem_quadClass {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (c : EuclideanSpace ℝ (Fin k)) :
    (fun x ↦ @decide (1 < quadFormAt Q c x) (Classical.propDecidable _)) ∈ quadClass k := by
  classical
  let b : Fin k → ℝ := fun i ↦ -(∑ j : Fin k, (Q i j + Q j i) * c j)
  let γ : ℝ := (∑ i : Fin k, ∑ j : Fin k, Q i j * c i * c j) - 1
  refine ⟨Q, b, γ, ?_⟩
  funext x
  simp only [quadConcept]
  have hident : quadFormAt Q c x - 1 =
      (∑ i : Fin k, ∑ j : Fin k, Q i j * x i * x j) + (∑ i : Fin k, b i * x i) + γ := by
    simp only [quadFormAt, b, γ]
    have hsplit : ∑ i : Fin k, ∑ j : Fin k, Q i j * (x i - c i) * (x j - c j) =
        (∑ i : Fin k, ∑ j : Fin k, Q i j * x i * x j) -
        (∑ i : Fin k, ∑ j : Fin k, Q i j * x i * c j) -
        (∑ i : Fin k, ∑ j : Fin k, Q i j * c i * x j) +
        (∑ i : Fin k, ∑ j : Fin k, Q i j * c i * c j) := by
      have hterm : ∀ i j : Fin k,
          Q i j * (x i - c i) * (x j - c j) =
            Q i j * x i * x j - Q i j * x i * c j - Q i j * c i * x j + Q i j * c i * c j :=
        fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hlin : ∑ i : Fin k, -(∑ j : Fin k, (Q i j + Q j i) * c j) * x i =
        -(∑ i : Fin k, ∑ j : Fin k, Q i j * x i * c j) -
        (∑ i : Fin k, ∑ j : Fin k, Q i j * c i * x j) := by
      have h1 : ∑ i : Fin k, -(∑ j : Fin k, (Q i j + Q j i) * c j) * x i =
          -(∑ i : Fin k, ∑ j : Fin k, Q i j * c j * x i) -
          (∑ i : Fin k, ∑ j : Fin k, Q j i * c j * x i) := by
        simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
        ring
      rw [h1]
      have hswap : ∑ i : Fin k, ∑ j : Fin k, Q j i * c j * x i =
          ∑ i : Fin k, ∑ j : Fin k, Q i j * c i * x j := by
        rw [Finset.sum_comm]
      have hcomm : ∑ i : Fin k, ∑ j : Fin k, Q i j * c j * x i =
          ∑ i : Fin k, ∑ j : Fin k, Q i j * x i * c j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hswap, hcomm]
    linarith
  have hiff : 1 < quadFormAt Q c x ↔
      (∑ i : Fin k, ∑ j : Fin k, Q i j * x i * x j) + (∑ i : Fin k, b i * x i) + γ > 0 := by
    rw [gt_iff_lt, ← hident]
    exact sub_pos.symm
  by_cases h : 1 < quadFormAt Q c x
  · simp [h, hiff.1 h]
  · simp [h, mt hiff.2 h]

/-- Lifting map `Φ : ℝ^k → ℝ^{k^2 + k}` sending `x` to `((x_i x_j), (x_i))`. -/
private def quadLift (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) : (Fin k × Fin k) ⊕ Fin k → ℝ
  | Sum.inl (i, j) => x i * x j
  | Sum.inr i => x i

/-- **VC-dimension bound for quadratic inequalities / ellipsoid complements** (Section 3,
`\lemlab{r:sample}`): every finite set `W ⊆ ℝ^k` shattered by `quadClass k` has cardinality at
most `k^2 + k + 1`. Proved via the quadratic lifting to `ℝ^{k^2 + k}` and Radon's partition
theorem (`Convex.radon_partition`). -/
theorem vcDim_quadClass_le (k : ℕ) (W : Finset (EuclideanSpace ℝ (Fin k)))
    (hW : Cslib.MachineLearning.PACLearning.SetShatters (quadClass k) (W : Set _)) :
    W.card ≤ k ^ 2 + k + 1 := by
  classical
  by_contra hgt
  push Not at hgt
  -- The lifted family `f : W → ((Fin k × Fin k) ⊕ Fin k → ℝ)` cannot be affinely independent.
  let V := (Fin k × Fin k) ⊕ Fin k → ℝ
  let f : {x // x ∈ W} → V := fun x ↦ quadLift k x.1
  have hfinrank : Module.finrank ℝ V = k ^ 2 + k := by
    simp only [V, Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have hnot_aff : ¬ AffineIndependent ℝ f := by
    intro haff
    have hcard := AffineIndependent.card_le_finrank_succ haff
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range f)) ≤ Module.finrank ℝ V :=
      Submodule.finrank_le _
    rw [Fintype.card_coe] at hcard
    omega
  obtain ⟨I, z, hzI, hzIc⟩ := Convex.radon_partition hnot_aff
  -- Realize the dichotomy `I` vs `Iᶜ` on `W` using a concept `g ∈ quadClass k`.
  let W' : Set (EuclideanSpace ℝ (Fin k)) := Subtype.val '' I
  have hW'_sub : W' ⊆ (W : Set (EuclideanSpace ℝ (Fin k))) := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  obtain ⟨g, ⟨Q, b, γ, rfl⟩, hg⟩ := hW W' hW'_sub
  -- Define the corresponding linear functional `L`.
  let L : ((Fin k × Fin k) ⊕ Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        (∑ p : Fin k × Fin k, Q p.1 p.2 * v (Sum.inl p)) +
        (∑ i : Fin k, b i * v (Sum.inr i))
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hL_eval : ∀ x : EuclideanSpace ℝ (Fin k),
      L (quadLift k x) + γ =
        (∑ i : Fin k, ∑ j : Fin k, Q i j * x i * x j) + (∑ i : Fin k, b i * x i) + γ := by
    intro x
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, quadLift]
    rw [Fintype.sum_prod_type]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- On `f '' I`, `L v + γ > 0`; on `f '' Iᶜ`, `L v + γ ≤ 0`.
  have hgt_I : f '' I ⊆ {v | 0 < L v + γ} := by
    rintro _ ⟨x, hxI, rfl⟩
    have hxW' : x.1 ∈ W' := ⟨x, hxI, rfl⟩
    rw [← hg] at hxW'
    have hgx : quadConcept Q b γ x.1 = true := hxW'.1
    simp only [quadConcept, decide_eq_true_eq] at hgx
    simpa only [Set.mem_ofPred_eq, f, hL_eval x.1] using hgx
  have hle_Ic : f '' Iᶜ ⊆ {v | L v + γ ≤ 0} := by
    rintro _ ⟨x, hxIc, rfl⟩
    have hxnotW' : x.1 ∉ W' := by
      rintro ⟨y, hyI, hyx⟩
      exact hxIc (Subtype.ext hyx ▸ hyI)
    rw [← hg] at hxnotW'
    have hgx : quadConcept Q b γ x.1 ≠ true := fun ht ↦ hxnotW' ⟨ht, x.2⟩
    have hle : ¬ ((∑ i : Fin k, ∑ j : Fin k, Q i j * x.1 i * x.1 j) +
        (∑ i : Fin k, b i * x.1 i) + γ > 0) := by
      intro hpos
      exact hgx (by simp [quadConcept, hpos])
    rw [gt_iff_lt, not_lt] at hle
    simpa only [Set.mem_ofPred_eq, f, hL_eval x.1] using hle
  -- Convex combinations preserve strict positivity and nonpositivity of `v ↦ L v + γ`.
  have hconv_pos : Convex ℝ {v : (Fin k × Fin k) ⊕ Fin k → ℝ | 0 < L v + γ} := by
    intro u hu v hv a b ha hb hab
    change 0 < L (a • u + b • v) + γ
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * (L u + γ) + b * (L v + γ) = a * L u + b * L v + γ := by
      calc a * (L u + γ) + b * (L v + γ) = a * L u + b * L v + (a + b) * γ := by ring
        _ = a * L u + b * L v + γ := by rw [hab, one_mul]
    rw [← h1]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu) (mul_nonneg hb (le_of_lt hv))
  have hconv_nonpos : Convex ℝ {v : (Fin k × Fin k) ⊕ Fin k → ℝ | L v + γ ≤ 0} := by
    intro u hu v hv a b ha hb hab
    change L (a • u + b • v) + γ ≤ 0
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : a * (L u + γ) + b * (L v + γ) = a * L u + b * L v + γ := by
      calc a * (L u + γ) + b * (L v + γ) = a * L u + b * L v + (a + b) * γ := by ring
        _ = a * L u + b * L v + γ := by rw [hab, one_mul]
    rw [← h1]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hv)
  have hz_pos : 0 < L z + γ := convexHull_min hgt_I hconv_pos hzI
  have hz_nonpos : L z + γ ≤ 0 := convexHull_min hle_Ic hconv_nonpos hzIc
  linarith

end QuadVCDim

end Papers.arxiv_1410_8802
