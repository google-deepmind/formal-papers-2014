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

public import Papers.arxiv_1411_6182.EnergyUniqueness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Single-Bump Reflection, Symmetry, and Monotonicity for `arXiv:1411.6182v1`

This module proves that any positive or negative bump of a classical solution to `(1.4)` on
`[a, b]` is symmetric around its midpoint `(a + b) / 2`, has strictly monotone first derivative,
vanishes in derivative solely at `(a + b) / 2`, and attains its supremum norm at `(a + b) / 2`.

## Main declarations

* `reflectIcc`, `IsCurvatureSolOn.reflectIcc`: reflection `x ↦ u(a + b - x)` on `[a, b]`.
* `positive_bump_reflect_eq`, `positive_bump_symm`, `positive_bump_deriv_strictAnti`,
  `positive_bump_deriv_midpoint`, `positive_bump_norm_eq_midpoint`: single positive bump structure.
* `negative_bump_reflect_eq`, `negative_bump_deriv_strictMono`, `negative_bump_deriv_midpoint`:
  single negative bump structure.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 2 (`main.tex:336-419`): Lemma 2.2(1)–(2) and bump reflection `(2.6)`.
* Section 4 (`main.tex:584-606`): Lemma 4.1(1)–(2).
-/

public section

open Filter Set Topology
open scoped ContDiff Real Topology

namespace Papers.arxiv_1411_6182

/-! ### Reflection Operator on `[a, b]` -/

/-- Reflection `x ↦ u(a + b - x)` of a `C^2([a, b])` function across the midpoint `(a + b) / 2`. -/
noncomputable def reflectIcc {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ) :
    ContDiffIcc 2 a b ℝ :=
  ContDiffIcc.ofJet
    (J := fun m t ↦
      if m = 0 then u.extend (a + b - t)
      else if m = 1 then -(u.derivMap 1 (Set.projIcc a b hab.le (a + b - t)))
      else u.derivMap 2 (Set.projIcc a b hab.le (a + b - t)))
    hab
    (fun j hj ↦ by
      rcases j with _ | _ | _ | j
      · simp only [↓reduceIte]
        exact (u.continuous_extend.comp (continuous_const.sub continuous_id)).continuousOn
      · simp only [↓reduceIte]
        exact (((u.derivMap 1).continuous.comp
          (continuous_projIcc.comp (continuous_const.sub continuous_id))).neg).continuousOn
      · simp only [↓reduceIte, Nat.reduceEqDiff]
        exact ((u.derivMap 2).continuous.comp
          (continuous_projIcc.comp (continuous_const.sub continuous_id))).continuousOn
      · exfalso; omega)
    (fun j hj t ht ↦ by
      have hmap : a + b - t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hlin : HasDerivAt (fun s : ℝ ↦ a + b - s) (-1) t :=
        (hasDerivAt_id' t).const_sub (a + b)
      rcases j with _ | _ | j
      · have hd := (hasDerivAt_extend_Ioo hab u hmap).scomp t hlin
        refine hd.congr_deriv ?_
        simp [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hmap)]
      · have hd := ((hasDerivAt_derivMap1_Ioo hab u hmap).scomp t hlin).neg
        refine hd.congr_deriv ?_
        simp [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hmap)]
      · exfalso; omega)

@[simp]
theorem reflectIcc_apply {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    (x : Set.Icc a b) :
    reflectIcc hab u x = u ⟨a + b - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩ := by
  rw [reflectIcc, ContDiffIcc.ofJet_apply]
  simp only [↓reduceIte]
  exact u.extend_of_mem ⟨by linarith [x.2.2], by linarith [x.2.1]⟩

theorem reflectIcc_derivMap_one {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    (x : Set.Icc a b) :
    (reflectIcc hab u).derivMap 1 x =
      -(u.derivMap 1 ⟨a + b - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩) := by
  rw [reflectIcc, ContDiffIcc.ofJet_derivMap_apply]
  simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
  rw [Set.projIcc_of_mem hab.le ⟨by linarith [x.2.2], by linarith [x.2.1]⟩]

theorem reflectIcc_derivMap_two {a b : ℝ} (hab : a < b) (u : ContDiffIcc 2 a b ℝ)
    (x : Set.Icc a b) :
    (reflectIcc hab u).derivMap 2 x =
      u.derivMap 2 ⟨a + b - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩ := by
  rw [reflectIcc, ContDiffIcc.ofJet_derivMap_apply]
  simp only [Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  rw [Set.projIcc_of_mem hab.le ⟨by linarith [x.2.2], by linarith [x.2.1]⟩]

theorem IsCurvatureODEOn.reflectIcc {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hu : IsCurvatureODEOn κ lam u) : IsCurvatureODEOn κ lam (reflectIcc hu.hab u) := by
  refine (isCurvatureODEOn_def _ _ _).mpr ⟨hu.hab, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [reflectIcc_derivMap_one, neg_sq]
    exact hu.spacelike ⟨a + b - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩
  · rw [reflectIcc_derivMap_two, reflectIcc_derivMap_one, reflectIcc_apply, neg_sq]
    exact hu.ode ⟨a + b - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩

theorem IsCurvatureSolOn.reflectIcc {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hu : IsCurvatureSolOn κ lam u) : IsCurvatureSolOn κ lam (reflectIcc hu.hab u) := by
  have hode := hu.to_ode.reflectIcc
  refine IsCurvatureSolOn.of_Ioo hode.hab hode.spacelike
    (fun x hx ↦ hode.ode ⟨x, Set.Ioo_subset_Icc_self hx⟩) ?_ ?_
  · rw [reflectIcc_apply]
    convert hu.bc_right using 2
    ext
    ring
  · rw [reflectIcc_apply]
    convert hu.bc_left using 2
    ext
    ring

/-! ### Symmetry and Monotonicity of Single Positive and Negative Bumps -/

theorem positive_bump_deriv_pos_left {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    0 < u.derivMap 1 ⟨a, Set.left_mem_Icc.mpr hsol.hab.le⟩ := by
  let hab := hsol.hab
  let pa : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  have hne0 : u.derivMap 1 pa ≠ 0 := by
    intro hd0
    have hu0 := eq_zero_of_isCurvatureODEOn_zero hsol.to_ode pa hsol.bc_left hd0
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hm_pos := hpos ((a + b) / 2) hmid
    rw [hu0, ContDiffIcc.zero_apply] at hm_pos
    exact lt_irrefl 0 hm_pos
  by_contra hle
  have hlt : u.derivMap 1 pa < 0 := lt_of_le_of_ne (not_lt.mp hle) hne0
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_extend_Icc hab u pa)
  have hev : ∀ᶠ x in 𝓝[(Set.Icc a b \ {a})] a, slope u.extend a x < 0 :=
    hslope.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  let x := a + min (r / 2) ((b - a) / 2)
  have hx_lt_b : x < b := by dsimp [x]; linarith [min_le_right (r / 2) ((b - a) / 2)]
  have ha_lt_x : a < x := by
    dsimp [x]
    linarith [lt_min (half_pos hr) (half_pos (sub_pos.mpr hab))]
  have hx_ioo : x ∈ Set.Ioo a b := ⟨ha_lt_x, hx_lt_b⟩
  have hx_dist : dist x a < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha_lt_x)]
    dsimp [x]
    linarith [min_le_left (r / 2) ((b - a) / 2)]
  have hsl := hball hx_dist ⟨Set.Ioo_subset_Icc_self hx_ioo, ha_lt_x.ne'⟩
  rw [slope_def_field, u.extend_of_mem (Set.Ioo_subset_Icc_self hx_ioo),
    u.extend_of_mem pa.2, hsol.bc_left, sub_zero, div_lt_iff₀ (sub_pos.mpr ha_lt_x), zero_mul]
    at hsl
  linarith [hpos x hx_ioo]

theorem positive_bump_deriv_neg_right {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    u.derivMap 1 ⟨b, Set.right_mem_Icc.mpr hsol.hab.le⟩ < 0 := by
  have href : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
      0 < reflectIcc hsol.hab u ⟨x, Set.Ioo_subset_Icc_self hx⟩ := by
    intro x hx
    rw [reflectIcc_apply]
    exact hpos (a + b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hp := positive_bump_deriv_pos_left hsol.reflectIcc href
  rw [reflectIcc_derivMap_one] at hp
  have hpt : (⟨a + b - a, ⟨by linarith [hsol.hab], by linarith [hsol.hab]⟩⟩ : Set.Icc a b) =
      ⟨b, Set.right_mem_Icc.mpr hsol.hab.le⟩ := Subtype.ext (by ring)
  rw [hpt] at hp
  linarith

theorem positive_bump_deriv_strictAnti {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    StrictAntiOn (fun x : ℝ ↦ u.derivMap 1 (Set.projIcc a b hsol.hab.le x)) (Set.Icc a b) := by
  let hab := hsol.hab
  have hne : u ≠ 0 := by
    intro hu0
    have hm := hpos ((a + b) / 2) ⟨by linarith, by linarith⟩
    rw [hu0, ContDiffIcc.zero_apply] at hm
    exact lt_irrefl 0 hm
  have hlam : 0 < lam := lam_pos_of_isCurvatureSolOn hsol hne
  have hsp := spacelike_pos_of_isCurvatureSolOn hsol
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a b) (f' := fun x : ℝ ↦
      u.derivMap 2 (Set.projIcc a b hab.le x)) ?_ (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact ((u.derivMap 1).continuous.comp continuous_projIcc).continuousOn
  · rw [interior_Icc] at hx
    simpa [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hx)] using
      (hasDerivAt_derivMap1_Ioo hab u hx).hasDerivWithinAt
  · rw [interior_Icc] at hx
    let px : Set.Icc a b := ⟨x, Set.Ioo_subset_Icc_self hx⟩
    have hode := hsol.ode px
    have hpow : 0 < (1 + κ * (u.derivMap 1 px) ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (hsp px) _
    have hprod : 0 < lam * u px * (1 + κ * (u.derivMap 1 px) ^ 2) ^ (3 / 2 : ℝ) :=
      mul_pos (mul_pos hlam (hpos x hx)) hpow
    change u.derivMap 2 (Set.projIcc a b hab.le x) < 0
    rw [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hx)]
    linarith

theorem positive_bump_deriv_right_eq_neg_left {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    u.derivMap 1 ⟨b, Set.right_mem_Icc.mpr hsol.hab.le⟩ =
      -(u.derivMap 1 ⟨a, Set.left_mem_Icc.mpr hsol.hab.le⟩) := by
  have hsq := sq_deriv_eq_of_zero_eq hsol.to_ode (spacelike_pos_of_isCurvatureSolOn hsol) hκ
    hsol.bc_right hsol.bc_left
  have ha := positive_bump_deriv_pos_left hsol hpos
  have hb := positive_bump_deriv_neg_right hsol hpos
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · linarith
  · exact h

theorem positive_bump_reflect_eq {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    reflectIcc hsol.hab u = u := by
  let pa : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hsol.hab.le⟩
  refine curvature_ivp_unique hsol.reflectIcc.to_ode hsol.to_ode pa ?_ ?_
  · rw [reflectIcc_apply]
    have hpt : (⟨a + b - a, ⟨by linarith [hsol.hab], by linarith [hsol.hab]⟩⟩ : Set.Icc a b) =
        ⟨b, Set.right_mem_Icc.mpr hsol.hab.le⟩ := Subtype.ext (by ring)
    rw [hpt, hsol.bc_right, hsol.bc_left]
  · rw [reflectIcc_derivMap_one]
    have hpt : (⟨a + b - a, ⟨by linarith [hsol.hab], by linarith [hsol.hab]⟩⟩ : Set.Icc a b) =
        ⟨b, Set.right_mem_Icc.mpr hsol.hab.le⟩ := Subtype.ext (by ring)
    rw [hpt, positive_bump_deriv_right_eq_neg_left hsol hκ hpos, neg_neg]

theorem positive_bump_symm {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩)
    (x : Set.Icc a b) :
    u ⟨a + b - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩ = u x := by
  have h := congr_arg (fun w : ContDiffIcc 2 a b ℝ ↦ w x) (positive_bump_reflect_eq hsol hκ hpos)
  rwa [reflectIcc_apply] at h

theorem positive_bump_deriv_midpoint {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    u.derivMap 1 ⟨(a + b) / 2, ⟨by linarith [hsol.hab], by linarith [hsol.hab]⟩⟩ = 0 := by
  let pm : Set.Icc a b := ⟨(a + b) / 2, ⟨by linarith [hsol.hab], by linarith [hsol.hab]⟩⟩
  have h := congr_arg (fun w : ContDiffIcc 2 a b ℝ ↦ w.derivMap 1 pm)
    (positive_bump_reflect_eq hsol hκ hpos)
  rw [reflectIcc_derivMap_one] at h
  have hpt : (⟨a + b - (a + b) / 2, ⟨by linarith [hsol.hab], by linarith [hsol.hab]⟩⟩ :
      Set.Icc a b) = pm := Subtype.ext (by ring)
  change -(u.derivMap 1 ⟨a + b - (a + b) / 2, _⟩) = u.derivMap 1 pm at h
  rw [hpt] at h
  linarith

theorem positive_bump_deriv_pos_of_lt {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩)
    {x : Set.Icc a b} (hx : x.1 < (a + b) / 2) :
    0 < u.derivMap 1 x := by
  let hab := hsol.hab
  have hm_icc : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hanti := positive_bump_deriv_strictAnti hsol hpos x.2 hm_icc hx
  dsimp only at hanti
  rw [Set.projIcc_of_mem hab.le x.2, Set.projIcc_of_mem hab.le hm_icc] at hanti
  have hm0 := positive_bump_deriv_midpoint hsol hκ hpos
  linarith

theorem positive_bump_deriv_neg_of_gt {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩)
    {x : Set.Icc a b} (hx : (a + b) / 2 < x.1) :
    u.derivMap 1 x < 0 := by
  let hab := hsol.hab
  have hm_icc : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hanti := positive_bump_deriv_strictAnti hsol hpos hm_icc x.2 hx
  dsimp only at hanti
  rw [Set.projIcc_of_mem hab.le x.2, Set.projIcc_of_mem hab.le hm_icc] at hanti
  have hm0 := positive_bump_deriv_midpoint hsol hκ hpos
  linarith

theorem positive_bump_strictMono_left {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    StrictMonoOn u.extend (Set.Icc a ((a + b) / 2)) := by
  let hab := hsol.hab
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a ((a + b) / 2))
    (f' := fun x : ℝ ↦ u.derivMap 1 (Set.projIcc a b hab.le x))
    u.continuous_extend.continuousOn (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [interior_Icc] at hx
    have hx_ioo : x ∈ Set.Ioo a b := ⟨hx.1, by linarith [hx.2]⟩
    simpa [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hx_ioo)] using
      (hasDerivAt_extend_Ioo hab u hx_ioo).hasDerivWithinAt
  · rw [interior_Icc] at hx
    have hx_icc : x ∈ Set.Icc a b := ⟨hx.1.le, by linarith [hx.2]⟩
    simpa [Set.projIcc_of_mem hab.le hx_icc] using
      positive_bump_deriv_pos_of_lt hsol hκ hpos (x := ⟨x, hx_icc⟩) hx.2

theorem positive_bump_strictAnti_right {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    StrictAntiOn u.extend (Set.Icc ((a + b) / 2) b) := by
  let hab := hsol.hab
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ((a + b) / 2) b)
    (f' := fun x : ℝ ↦ u.derivMap 1 (Set.projIcc a b hab.le x))
    u.continuous_extend.continuousOn (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [interior_Icc] at hx
    have hx_ioo : x ∈ Set.Ioo a b := ⟨by linarith [hx.1], hx.2⟩
    simpa [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hx_ioo)] using
      (hasDerivAt_extend_Ioo hab u hx_ioo).hasDerivWithinAt
  · rw [interior_Icc] at hx
    have hx_icc : x ∈ Set.Icc a b := ⟨by linarith [hx.1], hx.2.le⟩
    simpa [Set.projIcc_of_mem hab.le hx_icc] using
      positive_bump_deriv_neg_of_gt hsol hκ hpos (x := ⟨x, hx_icc⟩) hx.1

theorem positive_bump_norm_eq_midpoint {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < u ⟨x, Set.Ioo_subset_Icc_self hx⟩) :
    ‖u.derivMap 0‖ = u ⟨(a + b) / 2, ⟨by linarith [hsol.hab], by linarith [hsol.hab]⟩⟩ := by
  let hab := hsol.hab
  have hm_icc : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hmono := positive_bump_strictMono_left hsol hκ hpos
  have hanti := positive_bump_strictAnti_right hsol hκ hpos
  have hle_m : ∀ x : Set.Icc a b, u x ≤ u ⟨(a + b) / 2, hm_icc⟩ := by
    intro x
    rw [← u.extend_of_mem x.2, ← u.extend_of_mem hm_icc]
    rcases le_total x.1 ((a + b) / 2) with hxm | hmx
    · exact hmono.monotoneOn ⟨x.2.1, hxm⟩ ⟨by linarith, le_rfl⟩ hxm
    · exact hanti.antitoneOn ⟨le_rfl, by linarith⟩ ⟨hmx, x.2.2⟩ hmx
  have hnn : ∀ x : Set.Icc a b, 0 ≤ u x := fun x ↦ by
    rcases eq_or_lt_of_le x.2.1 with hxa | hax
    · have hpt : x = ⟨a, Set.left_mem_Icc.mpr hab.le⟩ := Subtype.ext hxa.symm
      rw [hpt, hsol.bc_left]
    · rcases eq_or_lt_of_le x.2.2 with hxb | hxb
      · have hpt : x = ⟨b, Set.right_mem_Icc.mpr hab.le⟩ := Subtype.ext hxb
        rw [hpt, hsol.bc_right]
      · exact (hpos x.1 ⟨hax, hxb⟩).le
  have hm_pos : 0 < u ⟨(a + b) / 2, hm_icc⟩ := hpos ((a + b) / 2) ⟨by linarith, by linarith⟩
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ hm_pos.le]
    intro x
    rw [ContDiffIcc.derivMap_zero_apply, Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    exact hle_m x
  · have h := (u.derivMap 0).norm_coe_le_norm ⟨(a + b) / 2, hm_icc⟩
    rw [ContDiffIcc.derivMap_zero_apply, Real.norm_eq_abs, abs_of_pos hm_pos] at h
    exact h

theorem negative_bump_reflect_eq {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hneg : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), u ⟨x, Set.Ioo_subset_Icc_self hx⟩ < 0) :
    reflectIcc hsol.hab u = u := by
  have hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < (-u) ⟨x, Set.Ioo_subset_Icc_self hx⟩ :=
    fun x hx ↦ by
      rw [ContDiffIcc.neg_apply]
      linarith [hneg x hx]
  have href := positive_bump_reflect_eq hsol.neg hκ hpos
  ext x
  have hx := congr_arg (fun w : ContDiffIcc 2 a b ℝ ↦ w x) href
  rw [reflectIcc_apply, ContDiffIcc.neg_apply, ContDiffIcc.neg_apply, neg_inj] at hx
  simpa [reflectIcc_apply] using hx

theorem negative_bump_deriv_strictMono {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u)
    (hneg : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), u ⟨x, Set.Ioo_subset_Icc_self hx⟩ < 0) :
    StrictMonoOn (fun x : ℝ ↦ u.derivMap 1 (Set.projIcc a b hsol.hab.le x)) (Set.Icc a b) := by
  have hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < (-u) ⟨x, Set.Ioo_subset_Icc_self hx⟩ :=
    fun x hx ↦ by
      rw [ContDiffIcc.neg_apply]
      linarith [hneg x hx]
  have hanti := positive_bump_deriv_strictAnti hsol.neg hpos
  intro x hx y hy hxy
  have h := hanti hx hy hxy
  simpa [ContDiffIcc.derivMap_neg] using h

theorem negative_bump_deriv_midpoint {a b κ lam : ℝ} {u : ContDiffIcc 2 a b ℝ}
    (hsol : IsCurvatureSolOn κ lam u) (hκ : κ ≠ 0)
    (hneg : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), u ⟨x, Set.Ioo_subset_Icc_self hx⟩ < 0) :
    u.derivMap 1 ⟨(a + b) / 2, ⟨by linarith [hsol.hab], by linarith [hsol.hab]⟩⟩ = 0 := by
  have hpos : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b), 0 < (-u) ⟨x, Set.Ioo_subset_Icc_self hx⟩ :=
    fun x hx ↦ by
      rw [ContDiffIcc.neg_apply]
      linarith [hneg x hx]
  have hm := positive_bump_deriv_midpoint hsol.neg hκ hpos
  simpa [ContDiffIcc.derivMap_neg] using hm


end Papers.arxiv_1411_6182
