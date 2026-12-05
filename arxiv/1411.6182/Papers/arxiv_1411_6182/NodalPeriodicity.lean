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

public import Papers.arxiv_1411_6182.BumpStructure

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Nodal Zero Lattice and Bump Congruence for `arXiv:1411.6182v1`

This module determines the exact zero lattice `{j / n : 0 ≤ j ≤ n}` and alternating
shift-congruence `u(m / n + t) = (-1)^m u(t)` of every `S^ν_n`-solution to `(1.4)`, proving that
all positive and negative bumps of `u` share the exact shape of the first bump on `[0, 1 / n]`.

## Main declarations

* `nodal_bump_shift_eq`, `nodal_bump_deriv_shift_eq`: alternating translation across
  `[m / n, (m + 1) / n]`.
* `nodal_bump_first_hump_sign`, `nodal_bump_first_hump_symm`: sign and symmetry on `[0, 1/n]`.
* `nodal_bump_zeros_eq`, `nodal_any_bump_congruence`: exact node characterization and congruence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 2 (`main.tex:420-443`): `(2.7)` and Lemma 2.2(3).
* Section 4 (`main.tex:602-606`): Lemma 4.1(3).
* Section 5 (`main.tex:632-637`): `(5.1)`.
-/

public section

open Filter Set Topology
open scoped ContDiff Real

namespace Papers.arxiv_1411_6182

/-! ### Nodal Zero Lattice and Bump Congruence -/

private noncomputable def shiftScaleIcc {a q : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (haq : a + q ≤ 1)
    (s : ℝ) (u : ContDiffIcc 2 0 1 ℝ) : ContDiffIcc 2 0 q ℝ :=
  ContDiffIcc.ofJet
    (J := fun m t ↦
      if m = 0 then s * u.extend (a + t)
      else if m = 1 then s * u.derivMap 1 (Set.projIcc 0 1 zero_le_one (a + t))
      else s * u.derivMap 2 (Set.projIcc 0 1 zero_le_one (a + t)))
    hq
    (fun j hj ↦ by
      rcases j with _ | _ | _ | j
      · simp only [↓reduceIte]
        exact (continuous_const.mul (u.continuous_extend.comp
          (continuous_const.add continuous_id))).continuousOn
      · simp only [↓reduceIte, Nat.reduceEqDiff]
        exact (continuous_const.mul ((u.derivMap 1).continuous.comp
          (continuous_projIcc.comp (continuous_const.add continuous_id)))).continuousOn
      · simp only [↓reduceIte, Nat.reduceEqDiff]
        exact (continuous_const.mul ((u.derivMap 2).continuous.comp
          (continuous_projIcc.comp (continuous_const.add continuous_id)))).continuousOn
      · exfalso; omega)
    (fun j hj t ht ↦ by
      have hmap : a + t ∈ Set.Ioo 0 1 := ⟨by linarith [ha, ht.1], by linarith [ht.2, haq]⟩
      have hlin : HasDerivAt (fun r : ℝ ↦ a + r) 1 t := (hasDerivAt_id' t).const_add a
      rcases j with _ | _ | j
      · have hd := ((hasDerivAt_extend_Ioo zero_lt_one u hmap).scomp t hlin).const_mul s
        refine hd.congr_deriv ?_
        simp [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmap)]
      · have hd := ((hasDerivAt_derivMap1_Ioo zero_lt_one u hmap).scomp t hlin).const_mul s
        refine hd.congr_deriv ?_
        simp [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmap)]
      · exfalso; omega)

private lemma shiftScaleIcc_apply {a q : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (haq : a + q ≤ 1)
    (s : ℝ) (u : ContDiffIcc 2 0 1 ℝ) (x : Set.Icc 0 q) :
    shiftScaleIcc hq ha haq s u x =
      s * u ⟨a + x.1, ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩⟩ := by
  rw [shiftScaleIcc, ContDiffIcc.ofJet_apply]
  simp only [↓reduceIte]
  rw [u.extend_of_mem ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩]

private lemma shiftScaleIcc_derivMap_one {a q : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (haq : a + q ≤ 1)
    (s : ℝ) (u : ContDiffIcc 2 0 1 ℝ) (x : Set.Icc 0 q) :
    (shiftScaleIcc hq ha haq s u).derivMap 1 x =
      s * u.derivMap 1 ⟨a + x.1, ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩⟩ := by
  rw [shiftScaleIcc, ContDiffIcc.ofJet_derivMap_apply]
  simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
  rw [Set.projIcc_of_mem zero_le_one ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩]

private lemma isCurvatureODEOn_shiftScaleIcc {a q κ lam : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (haq : a + q ≤ 1) {s : ℝ} (hs : s ^ 2 = 1) {u : ContDiffIcc 2 0 1 ℝ}
    (hu : IsCurvatureODEOn κ lam u) :
    IsCurvatureODEOn κ lam (shiftScaleIcc hq ha haq s u) := by
  refine (isCurvatureODEOn_def _ _ _).mpr ⟨hq, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [shiftScaleIcc_derivMap_one, mul_pow, hs, one_mul]
    exact hu.spacelike ⟨a + x.1, ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩⟩
  · have h2 : (shiftScaleIcc hq ha haq s u).derivMap 2 x =
        s * u.derivMap 2 ⟨a + x.1, ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩⟩ := by
      rw [shiftScaleIcc, ContDiffIcc.ofJet_derivMap_apply]
      simp only [Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
      rw [Set.projIcc_of_mem zero_le_one ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩]
    rw [h2, shiftScaleIcc_derivMap_one, shiftScaleIcc_apply, mul_pow, hs, one_mul]
    have hode := hu.ode ⟨a + x.1, ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩⟩
    calc -(s * u.derivMap 2 ⟨a + x.1, ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩⟩)
        = s * -(u.derivMap 2 ⟨a + x.1, ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩⟩) := by
          ring
      _ = lam * (s * u ⟨a + x.1, ⟨by linarith [ha, x.2.1], by linarith [x.2.2, haq]⟩⟩) *
            (1 + κ * u.derivMap 1 ⟨a + x.1, ⟨by linarith [ha, x.2.1],
              by linarith [x.2.2, haq]⟩⟩ ^ 2) ^ (3 / 2 : ℝ) := by
          rw [hode]
          ring

private lemma nodal_pos_period_structure {κ lam : ℝ} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ .pos n lam u) :
    (0 < n) ∧
      (∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ))),
        0 < u ⟨x, ⟨hx.1.le, hx.2.le.trans (div_le_one_of_le₀
          (by exact_mod_cast Nat.succ_le_of_lt (mem_nodalClass_iff.mp hu.toC1Zero_mem).1)
          (by positivity))⟩⟩) ∧
      (∀ (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)))
        (hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1),
        u ⟨(m : ℝ) / n + t, hmt⟩ =
          (-1 : ℝ) ^ m * u ⟨t, ⟨ht.1, ht.2.trans (div_le_one_of_le₀
            (by exact_mod_cast Nat.succ_le_of_lt (mem_nodalClass_iff.mp hu.toC1Zero_mem).1)
            (by positivity))⟩⟩) ∧
      (∀ (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)))
        (hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1),
        u.derivMap 1 ⟨(m : ℝ) / n + t, hmt⟩ =
          (-1 : ℝ) ^ m * u.derivMap 1 ⟨t, ⟨ht.1, ht.2.trans (div_le_one_of_le₀
            (by exact_mod_cast Nat.succ_le_of_lt (mem_nodalClass_iff.mp hu.toC1Zero_mem).1)
            (by positivity))⟩⟩) := by
  classical
  have hsol := hu.to_sol
  have hmem := mem_nodalClass_iff.mp hu.toC1Zero_mem
  rcases hmem with ⟨hn_pos, hsimp, hncard, ⟨δ, hδ, hδ_pos⟩⟩
  let v : C1Zero := toC1Zero u hsol.bc_left hsol.bc_right
  have hv_simp : ∀ x : Set.Icc (0 : ℝ) 1, v.1 x = 0 → v.1.derivMap 1 x ≠ 0 := hsimp
  let Z : Set ℝ := {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, u ⟨x, hx⟩ = 0}
  have hZ_fin : Z.Finite := by
    simpa [Z, v, toC1Zero_apply] using finite_zeros_of_simple hv_simp
  let Zpos : Set ℝ := {x ∈ Z | 0 < x}
  have hZpos_fin : Zpos.Finite := hZ_fin.subset fun _ hx ↦ hx.1
  have h1_mem : (1 : ℝ) ∈ Zpos := ⟨⟨⟨zero_le_one, le_rfl⟩, hsol.bc_right⟩, zero_lt_one⟩
  have hZpos_ne : hZpos_fin.toFinset.Nonempty := ⟨1, hZpos_fin.mem_toFinset.mpr h1_mem⟩
  let p : ℝ := hZpos_fin.toFinset.min' hZpos_ne
  have hp_mem : p ∈ Zpos := hZpos_fin.mem_toFinset.mp (Finset.min'_mem _ hZpos_ne)
  have hp_pos : 0 < p := hp_mem.2
  have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := hp_mem.1.1
  have hp_le1 : p ≤ 1 := hp_icc.2
  have hp_zero : u ⟨p, hp_icc⟩ = 0 := hp_mem.1.2
  have hp_min : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) p),
      u ⟨x, ⟨hx.1.le, hx.2.le.trans hp_le1⟩⟩ ≠ 0 := by
    intro x hx hzx
    have hxZ : x ∈ Zpos := ⟨⟨⟨hx.1.le, hx.2.le.trans hp_le1⟩, hzx⟩, hx.1⟩
    exact hx.2.not_ge (Finset.min'_le _ _ (hZpos_fin.mem_toFinset.mpr hxZ))
  have hp_pos_on : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) p),
      0 < u ⟨x, ⟨hx.1.le, hx.2.le.trans hp_le1⟩⟩ := by
    intro x hx
    by_contra hle
    have hlt : u ⟨x, ⟨hx.1.le, hx.2.le.trans hp_le1⟩⟩ < 0 :=
      lt_of_le_of_ne (not_lt.mp hle) (hp_min x hx)
    let y0 : ℝ := min (δ / 2) (p / 2)
    have hy0_pos : 0 < y0 := lt_min (half_pos hδ) (half_pos hp_pos)
    have hy0_δ : y0 ∈ Set.Ioo (0 : ℝ) δ :=
      ⟨hy0_pos, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
    have hy0_p : y0 ∈ Set.Ioo (0 : ℝ) p :=
      ⟨hy0_pos, (min_le_right _ _).trans_lt (half_lt_self hp_pos)⟩
    have hy0_icc : y0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0_pos.le, hy0_p.2.le.trans hp_le1⟩
    have hy0_val : 0 < u ⟨y0, hy0_icc⟩ := by simpa using hδ_pos y0 hy0_δ hy0_icc
    have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hp_le1⟩
    have hcont : ContinuousOn u.extend (Set.Icc 0 1) := u.continuous_extend.continuousOn
    rcases le_total y0 x with hyx | hxy
    · obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc' hyx
          (hcont.mono (Set.Icc_subset_Icc hy0_icc.1 hx_icc.2))
          (show (0 : ℝ) ∈ Set.Icc (u.extend x) (u.extend y0) from
            ⟨by rw [u.extend_of_mem hx_icc]; exact hlt.le,
             by rw [u.extend_of_mem hy0_icc]; exact hy0_val.le⟩)
      have hz_ioo : z ∈ Set.Ioo 0 p := ⟨hy0_pos.trans_le hz_icc.1, hz_icc.2.trans_lt hx.2⟩
      have hz_icc01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz_ioo.1.le, hz_ioo.2.le.trans hp_le1⟩
      rw [u.extend_of_mem hz_icc01] at hz_eq
      exact hp_min z hz_ioo hz_eq
    · obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc hxy
          (hcont.mono (Set.Icc_subset_Icc hx_icc.1 hy0_icc.2))
          (show (0 : ℝ) ∈ Set.Icc (u.extend x) (u.extend y0) from
            ⟨by rw [u.extend_of_mem hx_icc]; exact hlt.le,
             by rw [u.extend_of_mem hy0_icc]; exact hy0_val.le⟩)
      have hz_ioo : z ∈ Set.Ioo 0 p := ⟨hx.1.trans_le hz_icc.1, hz_icc.2.trans_lt hy0_p.2⟩
      have hz_icc01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz_ioo.1.le, hz_ioo.2.le.trans hp_le1⟩
      rw [u.extend_of_mem hz_icc01] at hz_eq
      exact hp_min z hz_ioo hz_eq
  let u0 : ContDiffIcc 2 0 p ℝ := ContDiffIcc.restrictCLM le_rfl hp_le1 u
  have hu0_sol : IsCurvatureSolOn κ lam u0 := by
    have hode := (isCurvatureSol_iff.mp hsol).to_ode.restrict le_rfl hp_le1 hp_pos
    refine IsCurvatureSolOn.of_Ioo hode.hab hode.spacelike
      (fun x hx ↦ hode.ode ⟨x, Set.Ioo_subset_Icc_self hx⟩) ?_ ?_
    · rw [ContDiffIcc.restrictCLM_apply]; exact hsol.bc_left
    · rw [ContDiffIcc.restrictCLM_apply]; exact hp_zero
  have hu0_pos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo 0 p),
      0 < u0 ⟨x, Set.Ioo_subset_Icc_self hx⟩ := fun x hx ↦ by
    rw [ContDiffIcc.restrictCLM_apply]
    exact hp_pos_on x hx
  have hup_deriv : u.derivMap 1 ⟨p, hp_icc⟩ = -(u.derivMap 1 ⟨0, by norm_num⟩) := by
    have h := positive_bump_deriv_right_eq_neg_left hu0_sol hκ hu0_pos
    rw [ContDiffIcc.restrictCLM_derivMap_apply_of_lt le_rfl hp_le1 hp_pos,
      ContDiffIcc.restrictCLM_derivMap_apply_of_lt le_rfl hp_le1 hp_pos] at h
    exact h
  have hstep : ∀ k : ℕ, (k : ℝ) * p < 1 →
      ∃ hk1 : ((k + 1 : ℕ) : ℝ) * p ≤ 1,
        shiftScaleIcc hp_pos (mul_nonneg (Nat.cast_nonneg k) hp_pos.le)
          (by have h : (k : ℝ) * p + p = ((k + 1 : ℕ) : ℝ) * p := by push_cast; ring
              linarith [hk1])
          ((-1 : ℝ) ^ k) u = u0 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simpa using hp_le1, ?_⟩
      ext x
      rw [shiftScaleIcc_apply, ContDiffIcc.restrictCLM_apply]
      simp
    | succ k ih =>
      intro hkp_lt
      have hk_lt : (k : ℝ) * p < 1 := by
        have : (k : ℝ) * p ≤ ((k + 1 : ℕ) : ℝ) * p := by push_cast; nlinarith [hp_pos]
        exact this.trans_lt hkp_lt
      obtain ⟨hk1, heq⟩ := ih hk_lt
      let pp : Set.Icc 0 p := ⟨p, ⟨hp_pos.le, le_rfl⟩⟩
      have hkp1_le : (k : ℝ) * p + p ≤ 1 := by
        have h : (k : ℝ) * p + p = ((k + 1 : ℕ) : ℝ) * p := by push_cast; ring
        linarith [hk1]
      have hp_z : u ⟨((k + 1 : ℕ) : ℝ) * p, ⟨by positivity, hk1⟩⟩ = 0 := by
        have hval := congr_arg (fun w : ContDiffIcc 2 0 p ℝ ↦ w pp) heq
        rw [shiftScaleIcc_apply, ContDiffIcc.restrictCLM_apply] at hval
        have hpt : (⟨(k : ℝ) * p + p, ⟨by positivity, hkp1_le⟩⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨((k + 1 : ℕ) : ℝ) * p, ⟨by positivity, hk1⟩⟩ := Subtype.ext (by push_cast; ring)
        have hpt' : (⟨p, Set.Icc_subset_Icc le_rfl hp_le1 pp.2⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨p, hp_icc⟩ := rfl
        rw [hpt, hpt', hp_zero] at hval
        exact (mul_eq_zero.mp hval).resolve_left (pow_ne_zero k (by norm_num))
      have hp_d : (-1 : ℝ) ^ (k + 1) *
          u.derivMap 1 ⟨((k + 1 : ℕ) : ℝ) * p, ⟨by positivity, hk1⟩⟩ =
          u.derivMap 1 ⟨0, by norm_num⟩ := by
        have hval := congr_arg (fun w : ContDiffIcc 2 0 p ℝ ↦ w.derivMap 1 pp) heq
        rw [shiftScaleIcc_derivMap_one,
          ContDiffIcc.restrictCLM_derivMap_apply_of_lt le_rfl hp_le1 hp_pos] at hval
        have hpt : (⟨(k : ℝ) * p + p, ⟨by positivity, hkp1_le⟩⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨((k + 1 : ℕ) : ℝ) * p, ⟨by positivity, hk1⟩⟩ := Subtype.ext (by push_cast; ring)
        have hpt' : (⟨p, Set.Icc_subset_Icc le_rfl hp_le1 pp.2⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨p, hp_icc⟩ := rfl
        rw [hpt, hpt', hup_deriv] at hval
        calc (-1 : ℝ) ^ (k + 1) *
              u.derivMap 1 ⟨((k + 1 : ℕ) : ℝ) * p, ⟨by positivity, hk1⟩⟩
            = -((-1 : ℝ) ^ k * u.derivMap 1 ⟨((k + 1 : ℕ) : ℝ) * p, ⟨by positivity, hk1⟩⟩) := by
              rw [pow_succ]; ring
          _ = -(-(u.derivMap 1 ⟨0, by norm_num⟩)) := by rw [hval]
          _ = u.derivMap 1 ⟨0, by norm_num⟩ := neg_neg _
      let q : ℝ := min p (1 - ((k + 1 : ℕ) : ℝ) * p)
      have hq_pos : 0 < q := lt_min hp_pos (sub_pos.mpr hkp_lt)
      have hq_le_p : q ≤ p := min_le_left _ _
      have haq : ((k + 1 : ℕ) : ℝ) * p + q ≤ 1 := by
        linarith [min_le_right p (1 - ((k + 1 : ℕ) : ℝ) * p)]
      let w1 : ContDiffIcc 2 0 q ℝ := ContDiffIcc.restrictCLM le_rfl (hq_le_p.trans hp_le1) u
      let w2 : ContDiffIcc 2 0 q ℝ :=
        shiftScaleIcc hq_pos (by positivity) haq ((-1 : ℝ) ^ (k + 1)) u
      have hw1_ode : IsCurvatureODEOn κ lam w1 :=
        (isCurvatureSol_iff.mp hsol).to_ode.restrict le_rfl (hq_le_p.trans hp_le1) hq_pos
      have hw2_ode : IsCurvatureODEOn κ lam w2 :=
        isCurvatureODEOn_shiftScaleIcc hq_pos (by positivity) haq
          (by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow])
          (isCurvatureSol_iff.mp hsol).to_ode
      have hw_eq : w2 = w1 := by
        refine curvature_ivp_unique hw2_ode hw1_ode ⟨0, ⟨le_rfl, hq_pos.le⟩⟩ ?_ ?_
        · rw [shiftScaleIcc_apply, ContDiffIcc.restrictCLM_apply]
          have hpt : (⟨((k + 1 : ℕ) : ℝ) * p + 0, ⟨by positivity, by linarith [hq_pos]⟩⟩ :
              Set.Icc (0 : ℝ) 1) = ⟨((k + 1 : ℕ) : ℝ) * p, ⟨by positivity, hk1⟩⟩ :=
            Subtype.ext (add_zero _)
          rw [hpt, hp_z, mul_zero, hsol.bc_left]
        · rw [shiftScaleIcc_derivMap_one,
            ContDiffIcc.restrictCLM_derivMap_apply_of_lt le_rfl (hq_le_p.trans hp_le1) hq_pos]
          have hpt : (⟨((k + 1 : ℕ) : ℝ) * p + 0, ⟨by positivity, by linarith [hq_pos]⟩⟩ :
              Set.Icc (0 : ℝ) 1) = ⟨((k + 1 : ℕ) : ℝ) * p, ⟨by positivity, hk1⟩⟩ :=
            Subtype.ext (add_zero _)
          rw [hpt, hp_d]
      have hk2 : ((k + 2 : ℕ) : ℝ) * p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hq_lt_p : q < p :=
          lt_of_le_of_lt (min_le_right _ _) (by push_cast at hgt ⊢; linarith)
        have hq_eq : q = 1 - ((k + 1 : ℕ) : ℝ) * p :=
          min_eq_right (by push_cast at hgt ⊢; linarith)
        have hval := congr_arg (fun w : ContDiffIcc 2 0 q ℝ ↦ w ⟨q, ⟨hq_pos.le, le_rfl⟩⟩) hw_eq
        rw [shiftScaleIcc_apply, ContDiffIcc.restrictCLM_apply] at hval
        have hpt : (⟨((k + 1 : ℕ) : ℝ) * p + q, ⟨by positivity, haq⟩⟩ : Set.Icc (0 : ℝ) 1) =
            ⟨1, by norm_num⟩ := Subtype.ext (by linarith [hq_eq])
        rw [hpt, hsol.bc_right, mul_zero] at hval
        exact hp_min q ⟨hq_pos, hq_lt_p⟩ hval.symm
      refine ⟨hk2, ?_⟩
      have hqp : q = p := min_eq_left (by push_cast at hk2 ⊢; linarith)
      ext x
      have hval := congr_arg
        (fun w : ContDiffIcc 2 0 q ℝ ↦ w ⟨x.1, ⟨x.2.1, x.2.2.trans hqp.symm.le⟩⟩) hw_eq
      rw [shiftScaleIcc_apply, ContDiffIcc.restrictCLM_apply] at hval
      simpa [shiftScaleIcc_apply, ContDiffIcc.restrictCLM_apply, u0] using hval
  have hN_ex : ∃ m : ℕ, 1 ≤ (m : ℝ) * p := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / p)
    refine ⟨m, ?_⟩
    have h1 : 1 / p < m := hm
    rw [div_lt_iff₀ hp_pos] at h1
    linarith
  let K := Nat.find hN_ex
  have hK_ge1 : 1 ≤ (K : ℝ) * p := Nat.find_spec hN_ex
  have hK_ne0 : K ≠ 0 := by
    intro hK0
    rw [hK0, Nat.cast_zero, zero_mul] at hK_ge1
    linarith
  obtain ⟨M, hKM⟩ := Nat.exists_eq_succ_of_ne_zero hK_ne0
  have hM_lt : (M : ℝ) * p < 1 :=
    not_le.mp (Nat.find_min hN_ex (by change M < K; rw [hKM]; exact Nat.lt_succ_self M))
  obtain ⟨hM1, _⟩ := hstep M hM_lt
  have hMp_eq : ((M + 1 : ℕ) : ℝ) * p = 1 := le_antisymm hM1 (by
    have hK_eq : ((M + 1 : ℕ) : ℝ) * p = (K : ℝ) * p := by rw [hKM]
    linarith [hK_ge1])
  let N := M + 1
  have hN_pos : 0 < N := Nat.succ_pos M
  have hp_eq : p = 1 / (N : ℝ) := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    exact eq_div_of_mul_eq hN_ne (by simpa [N, mul_comm] using hMp_eq)
  have hshift_all : ∀ (m : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) p)
      (hmt : (m : ℝ) * p + t ∈ Set.Icc (0 : ℝ) 1),
      u ⟨(m : ℝ) * p + t, hmt⟩ = (-1 : ℝ) ^ m * u ⟨t, ⟨ht.1, ht.2.trans hp_le1⟩⟩ ∧
        u.derivMap 1 ⟨(m : ℝ) * p + t, hmt⟩ =
          (-1 : ℝ) ^ m * u.derivMap 1 ⟨t, ⟨ht.1, ht.2.trans hp_le1⟩⟩ := by
    intro m t ht hmt
    rcases lt_or_ge ((m : ℝ) * p) 1 with hmlt | hmge
    · obtain ⟨hk1, heq⟩ := hstep m hmlt
      have hs1 := congr_arg (fun w : ContDiffIcc 2 0 p ℝ ↦ w ⟨t, ht⟩) heq
      have hs2 := congr_arg (fun w : ContDiffIcc 2 0 p ℝ ↦ w.derivMap 1 ⟨t, ht⟩) heq
      rw [shiftScaleIcc_apply, ContDiffIcc.restrictCLM_apply] at hs1
      rw [shiftScaleIcc_derivMap_one,
        ContDiffIcc.restrictCLM_derivMap_apply_of_lt le_rfl hp_le1 hp_pos] at hs2
      have hs_sq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      constructor
      · have h1 := congr_arg (fun y : ℝ ↦ (-1 : ℝ) ^ m * y) hs1
        dsimp only at h1
        rw [← mul_assoc, ← sq, hs_sq, one_mul] at h1
        exact h1
      · have h2 := congr_arg (fun y : ℝ ↦ (-1 : ℝ) ^ m * y) hs2
        dsimp only at h2
        rw [← mul_assoc, ← sq, hs_sq, one_mul] at h2
        exact h2
    · have hmt_lt : (m : ℝ) * p ≤ 1 := by linarith [ht.1, hmt.2]
      have hm_eq : (m : ℝ) * p = 1 := le_antisymm hmt_lt hmge
      have ht0 : t = 0 := by linarith [ht.1, hmt.2]
      subst ht0
      have hpt : (⟨(m : ℝ) * p + 0, hmt⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ :=
        Subtype.ext (by linarith)
      rw [hpt, hsol.bc_right, hsol.bc_left, mul_zero]
      refine ⟨rfl, ?_⟩
      have hmN : m = N := by
        have h : (m : ℝ) * (1 / (N : ℝ)) = 1 := by rwa [← hp_eq]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        have hmn : (m : ℝ) = (N : ℝ) := by
          calc (m : ℝ) = (m : ℝ) * (1 / (N : ℝ)) * N := by field_simp [hN_ne]
            _ = 1 * N := by rw [h]
            _ = N := one_mul _
        exact_mod_cast hmn
      subst hmN
      obtain ⟨hM1', heqM⟩ := hstep M hM_lt
      have hs2 := congr_arg
        (fun w : ContDiffIcc 2 0 p ℝ ↦ w.derivMap 1 ⟨p, ⟨hp_pos.le, le_rfl⟩⟩) heqM
      rw [shiftScaleIcc_derivMap_one,
        ContDiffIcc.restrictCLM_derivMap_apply_of_lt le_rfl hp_le1 hp_pos] at hs2
      have hptM : (⟨(M : ℝ) * p + p, ⟨by positivity, by push_cast at hM1' ⊢; linarith⟩⟩ :
          Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ :=
        Subtype.ext (by push_cast at hMp_eq ⊢; linarith)
      have hptp : (⟨p, Set.Icc_subset_Icc le_rfl hp_le1 ⟨hp_pos.le, le_rfl⟩⟩ :
          Set.Icc (0 : ℝ) 1) = ⟨p, hp_icc⟩ := rfl
      rw [hptM, hptp, hup_deriv] at hs2
      have hs_sq : ((-1 : ℝ) ^ M) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hmul := congr_arg (fun y : ℝ ↦ (-1 : ℝ) ^ M * y) hs2
      rw [← mul_assoc, ← sq, hs_sq, one_mul] at hmul
      rw [hmul, show N = M + 1 from rfl, pow_succ]
      ring
  have hZint_eq : {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
      u ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0} =
      ↑((Finset.Ico 1 N).image fun j : ℕ ↦ (j : ℝ) / (N : ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_Ico, Set.mem_image,
      Set.mem_Ico]
    constructor
    · rintro ⟨hx, hzx⟩
      have hNx_pos : 0 < (N : ℝ) * x := mul_pos (Nat.cast_pos.mpr hN_pos) hx.1
      let m : ℕ := ⌊(N : ℝ) * x⌋₊
      have hm_le : (m : ℝ) ≤ (N : ℝ) * x := Nat.floor_le hNx_pos.le
      have hlt_m1 : (N : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hm_ltN : m < N := (Nat.floor_lt hNx_pos.le).mpr (by
        have : (N : ℝ) * x < (N : ℝ) := by nlinarith [hx.2, hN_posR]
        exact this)
      have ht_icc : x - (m : ℝ) * p ∈ Set.Icc (0 : ℝ) p := by
        have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
        rw [hp_eq]
        refine ⟨?_, ?_⟩
        · rw [sub_nonneg, mul_one_div, div_le_iff₀ hN_posR]
          linarith
        · rw [sub_le_iff_le_add, mul_one_div, ← add_div, le_div_iff₀ hN_posR]
          linarith
      have hmt_icc : (m : ℝ) * p + (x - (m : ℝ) * p) ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [add_sub_cancel] using Set.Ioo_subset_Icc_self hx
      obtain ⟨hu_eq, _⟩ := hshift_all m (x - (m : ℝ) * p) ht_icc hmt_icc
      have hpt : (⟨(m : ℝ) * p + (x - (m : ℝ) * p), hmt_icc⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨x, Set.Ioo_subset_Icc_self hx⟩ := Subtype.ext (by ring)
      rw [hpt, hzx, eq_comm, mul_eq_zero] at hu_eq
      have ht0 : u ⟨x - (m : ℝ) * p, ⟨ht_icc.1, ht_icc.2.trans hp_le1⟩⟩ = 0 :=
        hu_eq.resolve_left (pow_ne_zero m (by norm_num))
      have hx_eq : x = (m : ℝ) * p := by
        by_contra hne
        have ht_pos : 0 < x - (m : ℝ) * p := lt_of_le_of_ne ht_icc.1 (sub_ne_zero.mpr hne).symm
        rcases eq_or_lt_of_le ht_icc.2 with htp | htlp
        · have h1 : x = ((m + 1 : ℕ) : ℝ) * p := by push_cast; linarith
          rw [h1] at hlt_m1
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          have hprod : (N : ℝ) * (((m + 1 : ℕ) : ℝ) * p) = (m : ℝ) + 1 := by
            rw [hp_eq]
            field_simp [hN_ne]
            push_cast
            ring
          linarith
        · exact hp_min (x - (m : ℝ) * p) ⟨ht_pos, htlp⟩ ht0
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_eq0 : m = 0 := by omega
        rw [hm_eq0, Nat.cast_zero, zero_mul] at hx_eq
        linarith [hx.1]
      refine ⟨m, ⟨hm_pos, hm_ltN⟩, ?_⟩
      rw [hx_eq, hp_eq, mul_one_div]
    · rintro ⟨j, ⟨hj1, hjN⟩, rfl⟩
      have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hj_ioo : (j : ℝ) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos (by exact_mod_cast hj1) hN_posR, ?_⟩
        rw [div_lt_one hN_posR]
        exact_mod_cast hjN
      refine ⟨hj_ioo, ?_⟩
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hmt : (j' : ℝ) * p + p = ((j' + 1 : ℕ) : ℝ) / (N : ℝ) := by
        rw [hp_eq]
        push_cast
        ring
      have hmt_icc : (j' : ℝ) * p + p ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hmt]
        exact Set.Ioo_subset_Icc_self hj_ioo
      obtain ⟨hu_eq, _⟩ := hshift_all j' p ⟨hp_pos.le, le_rfl⟩ hmt_icc
      have hpt1 : (⟨(j' : ℝ) * p + p, hmt_icc⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨((j' + 1 : ℕ) : ℝ) / (N : ℝ), Set.Ioo_subset_Icc_self hj_ioo⟩ := Subtype.ext hmt
      have hpt2 : (⟨p, ⟨hp_pos.le, le_rfl.trans hp_le1⟩⟩ : Set.Icc (0 : ℝ) 1) = ⟨p, hp_icc⟩ := rfl
      rw [hpt1, hpt2, hp_zero, mul_zero] at hu_eq
      exact hu_eq
  have hncard_N : n - 1 = N - 1 := by
    have hZ_eq : ({x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
        v.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}) =
        ↑((Finset.Ico 1 N).image fun j : ℕ ↦ (j : ℝ) / (N : ℝ)) := by
      simpa [v, toC1Zero_apply] using hZint_eq
    rw [hZ_eq, Set.ncard_coe_finset, Finset.card_image_of_injective, Nat.card_Ico] at hncard
    · exact hncard.symm
    · intro a b hab
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hab' : (a : ℝ) / N = (b : ℝ) / N := hab
      have : (a : ℝ) = (b : ℝ) := by
        calc (a : ℝ) = ((a : ℝ) / N) * N := by field_simp [hN_ne]
          _ = ((b : ℝ) / N) * N := by rw [hab']
          _ = (b : ℝ) := by field_simp [hN_ne]
      exact_mod_cast this
  have hNn : N = n := by omega
  subst hNn
  refine ⟨hn_pos, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hp_eq] at hx
    exact hp_pos_on x hx
  · intro m t ht hmt
    have ht_p : t ∈ Set.Icc (0 : ℝ) p := by rwa [hp_eq]
    have hmt_p : (m : ℝ) * p + t ∈ Set.Icc (0 : ℝ) 1 := by
      have heq : (m : ℝ) * p + t = (m : ℝ) / N + t := by rw [hp_eq, mul_one_div]
      rwa [heq]
    have h := (hshift_all m t ht_p hmt_p).1
    have hpt1 : (⟨(m : ℝ) * p + t, hmt_p⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨(m : ℝ) / N + t, hmt⟩ := Subtype.ext (by
      change (m : ℝ) * p + t = (m : ℝ) / N + t
      rw [hp_eq, mul_one_div])
    rwa [hpt1] at h
  · intro m t ht hmt
    have ht_p : t ∈ Set.Icc (0 : ℝ) p := by rwa [hp_eq]
    have hmt_p : (m : ℝ) * p + t ∈ Set.Icc (0 : ℝ) 1 := by
      have heq : (m : ℝ) * p + t = (m : ℝ) / N + t := by rw [hp_eq, mul_one_div]
      rwa [heq]
    have h := (hshift_all m t ht_p hmt_p).2
    have hpt1 : (⟨(m : ℝ) * p + t, hmt_p⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨(m : ℝ) / N + t, hmt⟩ := Subtype.ext (by
      change (m : ℝ) * p + t = (m : ℝ) / N + t
      rw [hp_eq, mul_one_div])
    rwa [hpt1] at h

/-- Periodicity and sign-alternation of any `S^ν_n`-solution across intervals `[m/n, (m+1)/n]`. -/
theorem nodal_bump_shift_eq {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ ν n lam u)
    {m : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)))
    (hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1) :
    u ⟨(m : ℝ) / n + t, hmt⟩ =
      (-1 : ℝ) ^ m * u ⟨t, ⟨ht.1, ht.2.trans (div_le_one_of_le₀
        (by exact_mod_cast Nat.succ_le_of_lt (mem_nodalClass_iff.mp hu.toC1Zero_mem).1)
        (by positivity))⟩⟩ := by
  cases ν with
  | pos => exact (nodal_pos_period_structure hκ hu).2.2.1 m t ht hmt
  | neg =>
    have hu' := isNodalCurvatureSol_neg_iff.mp hu
    have h := (nodal_pos_period_structure hκ hu').2.2.1 m t ht hmt
    simp only [ContDiffIcc.neg_apply] at h
    linarith

theorem nodal_bump_deriv_shift_eq {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ ν n lam u)
    {m : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)))
    (hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1) :
    u.derivMap 1 ⟨(m : ℝ) / n + t, hmt⟩ =
      (-1 : ℝ) ^ m * u.derivMap 1 ⟨t, ⟨ht.1, ht.2.trans (div_le_one_of_le₀
        (by exact_mod_cast Nat.succ_le_of_lt (mem_nodalClass_iff.mp hu.toC1Zero_mem).1)
        (by positivity))⟩⟩ := by
  cases ν with
  | pos => exact (nodal_pos_period_structure hκ hu).2.2.2 m t ht hmt
  | neg =>
    have hu' := isNodalCurvatureSol_neg_iff.mp hu
    have h := (nodal_pos_period_structure hκ hu').2.2.2 m t ht hmt
    simp only [ContDiffIcc.derivMap_neg, ContinuousMap.neg_apply] at h
    linarith

theorem nodal_bump_first_hump_sign {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ ν n lam u)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ))) :
    0 < ν.toReal * u ⟨x, ⟨hx.1.le, hx.2.le.trans (div_le_one_of_le₀
      (by exact_mod_cast Nat.succ_le_of_lt (mem_nodalClass_iff.mp hu.toC1Zero_mem).1)
      (by positivity))⟩⟩ := by
  cases ν with
  | pos =>
    simpa using (nodal_pos_period_structure hκ hu).2.1 x hx
  | neg =>
    have hu' := isNodalCurvatureSol_neg_iff.mp hu
    have h := (nodal_pos_period_structure hκ hu').2.1 x hx
    simpa [Sign.toReal_neg, ContDiffIcc.neg_apply] using h

theorem nodal_bump_first_hump_symm {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ ν n lam u) :
    ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ))),
      u ⟨1 / (n : ℝ) - x, ⟨by linarith [hx.2], by
        have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
        have hle : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
        linarith [hx.1]⟩⟩ =
      u ⟨x, ⟨hx.1, hx.2.trans (div_le_one_of_le₀
        (by exact_mod_cast (mem_nodalClass_iff.mp hu.toC1Zero_mem).1) (by positivity))⟩⟩ := by
  have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := div_pos zero_lt_one hn_posR
  have hinv_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
  let w := if ν = .pos then u else -u
  have hw : IsNodalCurvatureSol κ .pos n lam w := by
    cases ν with
    | pos => simpa [w] using hu
    | neg => simpa [w] using isNodalCurvatureSol_neg_iff.mp hu
  let w0 : ContDiffIcc 2 0 (1 / (n : ℝ)) ℝ := ContDiffIcc.restrictCLM le_rfl hinv_le1 w
  have hw0_pos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) (1 / (n : ℝ))),
      0 < w0 ⟨x, Set.Ioo_subset_Icc_self hx⟩ := fun x hx ↦ by
    rw [ContDiffIcc.restrictCLM_apply]
    exact (nodal_pos_period_structure hκ hw).2.1 x hx
  have hw0_sol : IsCurvatureSolOn κ lam w0 := by
    have hode := (isCurvatureSol_iff.mp hw.to_sol).to_ode.restrict le_rfl hinv_le1 hinv_pos
    refine IsCurvatureSolOn.of_Ioo hode.hab hode.spacelike
      (fun x hx ↦ hode.ode ⟨x, Set.Ioo_subset_Icc_self hx⟩) ?_ ?_
    · rw [ContDiffIcc.restrictCLM_apply]
      exact hw.to_sol.bc_left
    · rw [ContDiffIcc.restrictCLM_apply]
      have h1pt : ((1 : ℕ) : ℝ) / n + 0 ∈ Set.Icc (0 : ℝ) 1 := by
        push_cast
        rw [add_zero]
        exact ⟨hinv_pos.le, hinv_le1⟩
      have hshift := (nodal_pos_period_structure hκ hw).2.2.1 1 0 ⟨le_rfl, hinv_pos.le⟩ h1pt
      have hpt : (⟨((1 : ℕ) : ℝ) / n + 0, h1pt⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨1 / (n : ℝ), ⟨hinv_pos.le, hinv_le1⟩⟩ := Subtype.ext (by push_cast; ring)
      calc w ⟨1 / (n : ℝ), ⟨hinv_pos.le, hinv_le1⟩⟩
          = w ⟨((1 : ℕ) : ℝ) / n + 0, h1pt⟩ := by rw [← hpt]
        _ = (-1 : ℝ) ^ 1 * w ⟨0, _⟩ := hshift
        _ = (-1 : ℝ) ^ 1 * w ⟨0, by norm_num⟩ :=
            congrArg (fun z : Set.Icc (0 : ℝ) 1 ↦ (-1 : ℝ) ^ 1 * w z) (Subtype.ext rfl)
        _ = 0 := by rw [hw.to_sol.bc_left, mul_zero]
  intro x hx
  have hsym := positive_bump_symm hw0_sol hκ hw0_pos ⟨x, hx⟩
  rw [ContDiffIcc.restrictCLM_apply, ContDiffIcc.restrictCLM_apply] at hsym
  cases ν with
  | pos =>
    simpa [w, zero_add] using hsym
  | neg =>
    have h' : (-u) ⟨1 / (n : ℝ) - x, ⟨by linarith [hx.2], by linarith [hx.1, hinv_le1]⟩⟩ =
        (-u) ⟨x, ⟨hx.1, hx.2.trans hinv_le1⟩⟩ := by
      simpa [w, zero_add] using hsym
    simp only [ContDiffIcc.neg_apply] at h'
    linarith

theorem nodal_bump_zeros_eq {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ ν n lam u) (x : Set.Icc (0 : ℝ) 1) :
    u x = 0 ↔ ∃ j ≤ n, x.1 = (j : ℝ) / n := by
  have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · intro hzx
    rcases eq_or_lt_of_le x.2.2 with hx1 | hx_lt1
    · refine ⟨n, le_rfl, ?_⟩
      rw [hx1, div_self hn_posR.ne']
    · let m : ℕ := ⌊(n : ℝ) * x.1⌋₊
      have hm_lt : m < n := (Nat.floor_lt (mul_nonneg hn_posR.le x.2.1)).mpr (by
        have : (n : ℝ) * x.1 < (n : ℝ) := by nlinarith [hx_lt1, hn_posR]
        exact this)
      have hm_le : (m : ℝ) ≤ (n : ℝ) * x.1 := Nat.floor_le (mul_nonneg hn_posR.le x.2.1)
      have hlt_m1 : (n : ℝ) * x.1 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      let t : ℝ := x.1 - (m : ℝ) / n
      have ht_icc : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) := by
        refine ⟨?_, ?_⟩
        · rw [sub_nonneg, div_le_iff₀ hn_posR]
          linarith
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_posR]
          linarith
      have hmt : (m : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1 := by
        simp [t, add_sub_cancel]
      have hsh := nodal_bump_shift_eq hκ hu ht_icc hmt
      have hpt : (⟨(m : ℝ) / n + t, hmt⟩ : Set.Icc (0 : ℝ) 1) = x := Subtype.ext (by ring)
      rw [hpt, hzx, eq_comm, mul_eq_zero] at hsh
      have htu0 := hsh.resolve_left (pow_ne_zero m (by norm_num))
      have ht0 : t = 0 := by
        by_contra ht_ne0
        have ht_pos : 0 < t := lt_of_le_of_ne ht_icc.1 (Ne.symm ht_ne0)
        rcases eq_or_lt_of_le ht_icc.2 with ht_end | ht_lt
        · have : x.1 = ((m + 1 : ℕ) : ℝ) / n := by
            dsimp [t] at ht_end
            push_cast
            rw [add_div]
            linarith [ht_end]
          rw [this] at hlt_m1
          have : (n : ℝ) * (((m + 1 : ℕ) : ℝ) / n) = (m : ℝ) + 1 := by
            field_simp [hn_posR.ne']
            push_cast
            ring
          linarith
        · have hs := nodal_bump_first_hump_sign hκ hu ⟨ht_pos, ht_lt⟩
          rw [htu0, mul_zero] at hs
          exact lt_irrefl 0 hs
      exact ⟨m, hm_lt.le, by dsimp [t] at ht0; linarith⟩
  · rintro ⟨j, hjn, hxj⟩
    rcases eq_or_lt_of_le hjn with rfl | hjt
    · have hpt : x = ⟨1, by norm_num⟩ := Subtype.ext (by rw [hxj, div_self hn_posR.ne'])
      rw [hpt, hu.to_sol.bc_right]
    · have hmt : (j : ℝ) / n + 0 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [add_zero]
        refine ⟨div_nonneg (Nat.cast_nonneg _) hn_posR.le, ?_⟩
        exact div_le_one_of_le₀ (by exact_mod_cast hjt.le) hn_posR.le
      have hsh := nodal_bump_shift_eq hκ hu ⟨le_rfl, (div_pos zero_lt_one hn_posR).le⟩ hmt
      have hpt : (⟨(j : ℝ) / n + 0, hmt⟩ : Set.Icc (0 : ℝ) 1) = x :=
        Subtype.ext (by simp [hxj])
      have h0eq : (⟨0, ⟨le_rfl, (div_pos zero_lt_one hn_posR).le.trans (div_le_one_of_le₀
          (by exact_mod_cast Nat.succ_le_of_lt (mem_nodalClass_iff.mp hu.toC1Zero_mem).1)
          (by positivity))⟩⟩ : Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := rfl
      rw [hpt, h0eq, hu.to_sol.bc_left, mul_zero] at hsh
      exact hsh

/-- Any maximal positive or negative bump `(a, b) ⊆ (0, 1)` of an `S^ν_n`-solution has length
`1/n`, is symmetric about `(a + b)/2`, has strictly monotone derivative, and is congruent to the
first bump (`Lemma 2.2(1)-(3)` and `Lemma 4.1(1)-(3)`). -/
theorem nodal_any_bump_congruence {κ lam : ℝ} {ν : Sign} {n : ℕ} {u : ContDiffIcc 2 0 1 ℝ}
    (hκ : κ ≠ 0) (hu : IsNodalCurvatureSol κ ν n lam u)
    {a b : ℝ} (hab : a < b) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hza : u ⟨a, ha⟩ = 0) (hzb : u ⟨b, hb⟩ = 0)
    (hnz : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
      u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 (Set.Ioo_subset_Icc_self hx)⟩ ≠ 0) :
    b - a = 1 / (n : ℝ) ∧
      (∀ (x : ℝ) (hx : x ∈ Set.Icc a b),
        u ⟨a + b - x, Set.Icc_subset_Icc ha.1 hb.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩ =
          u ⟨x, Set.Icc_subset_Icc ha.1 hb.2 hx⟩) ∧
      (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (b - a)),
        |u ⟨a + t, Set.Icc_subset_Icc ha.1 hb.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩| =
          |u ⟨t, ⟨ht.1, by linarith [ht.2, ha.1, hb.2]⟩⟩|) := by
  have hn := (mem_nodalClass_iff.mp hu.toC1Zero_mem).1
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨j1, hj1n, rfl⟩ := (nodal_bump_zeros_eq hκ hu ⟨a, ha⟩).mp hza
  obtain ⟨j2, hj2n, rfl⟩ := (nodal_bump_zeros_eq hκ hu ⟨b, hb⟩).mp hzb
  have hj12 : j1 < j2 := by
    have : (j1 : ℝ) < (j2 : ℝ) := by
      have hdiv : (j1 : ℝ) / n < (j2 : ℝ) / n := hab
      rwa [div_lt_div_iff_of_pos_right hn_posR] at hdiv
    exact_mod_cast this
  have hj2_eq : j2 = j1 + 1 := by
    by_contra hne
    have hlt : j1 + 1 < j2 := by omega
    have hmid_ioo : ((j1 + 1 : ℕ) : ℝ) / n ∈ Set.Ioo ((j1 : ℝ) / n) ((j2 : ℝ) / n) := by
      refine ⟨div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j1) hn_posR,
        div_lt_div_of_pos_right (by exact_mod_cast hlt) hn_posR⟩
    have hmid_icc : ((j1 + 1 : ℕ) : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc ha.1 hb.2 (Set.Ioo_subset_Icc_self hmid_ioo)
    have hz := (nodal_bump_zeros_eq hκ hu ⟨((j1 + 1 : ℕ) : ℝ) / n, hmid_icc⟩).mpr
      ⟨j1 + 1, by omega, rfl⟩
    exact hnz _ hmid_ioo hz
  subst hj2_eq
  have hlen : ((j1 + 1 : ℕ) : ℝ) / n - (j1 : ℝ) / n = 1 / (n : ℝ) := by
    push_cast
    ring
  refine ⟨hlen, ?_, ?_⟩
  · intro x hx
    let t := x - (j1 : ℝ) / n
    have ht_icc : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) :=
      ⟨by linarith [hx.1], by linarith [hx.2, hlen]⟩
    have hmx : (j1 : ℝ) / n + t ∈ Set.Icc (0 : ℝ) 1 := by
      have : (j1 : ℝ) / n + t = x := by ring
      rw [this]
      exact Set.Icc_subset_Icc ha.1 hb.2 hx
    have h1 := nodal_bump_shift_eq hκ hu ht_icc hmx
    let t' := 1 / (n : ℝ) - t
    have ht'_icc : t' ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) :=
      ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩
    have hmx' : (j1 : ℝ) / n + t' ∈ Set.Icc (0 : ℝ) 1 := by
      have : (j1 : ℝ) / n + t' = (j1 : ℝ) / n + ((j1 + 1 : ℕ) : ℝ) / n - x := by
        dsimp [t', t]; push_cast; ring
      rw [this]
      exact Set.Icc_subset_Icc ha.1 hb.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 := nodal_bump_shift_eq hκ hu ht'_icc hmx'
    have hsym := nodal_bump_first_hump_symm hκ hu t ht_icc
    have hpt1 : (⟨(j1 : ℝ) / n + t, hmx⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨x, Set.Icc_subset_Icc ha.1 hb.2 hx⟩ := Subtype.ext (by dsimp [t]; ring)
    have hpt2 : (⟨(j1 : ℝ) / n + t', hmx'⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨(j1 : ℝ) / n + ((j1 + 1 : ℕ) : ℝ) / n - x,
          Set.Icc_subset_Icc ha.1 hb.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩ :=
      Subtype.ext (by dsimp [t', t]; push_cast; ring)
    rw [hpt1] at h1
    rw [hpt2] at h2
    rw [h2, h1, hsym]
  · intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) := ⟨ht.1, by linarith [ht.2, hlen]⟩
    have ht_in : (j1 : ℝ) / n + t ∈ Set.Icc ((j1 : ℝ) / n) (((j1 + 1 : ℕ) : ℝ) / n) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := nodal_bump_shift_eq hκ hu ht_icc (Set.Icc_subset_Icc ha.1 hb.2 ht_in)
    rw [h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]


end Papers.arxiv_1411_6182
