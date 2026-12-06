module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Ding, Fode Zhang, Shiqing Zhang, "New
   Quantitative Deformation Lemma and New Mountain Pass Theorem", arXiv:1402.4602 (submitted
   2014-02-19, updated 2014-08-21), https://arxiv.org/abs/1402.4602. Original paper copyright (c)
   2014 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.MountainPass

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_1402_4602.Deformation

/-!
# New Mountain Pass Theorem and Double-Sphere Barrier Critical Points

This module formalizes the midpoint minimax path space, the `supinf` and `infmax` minimax levels
`c_1` and `c_2`, the repaired Section 4 mountain pass theorems, and a concrete non-vacuity witness
on `EuclideanSpace ℝ (Fin 2)` for Liang Ding, Fode Zhang, and Shiqing Zhang, *New Quantitative
Deformation Lemma and New Mountain Pass Theorem* (`arXiv:1402.4602`), in Lean with standard
axioms:

- **Midpoint path space and minimax levels**: the two-point boundary `midpointBoundary`
  `{1 / 4, 1 / 2} ⊆ [0, 1]`, the straight-line witness `midpointStraightLinePath`, the path family
  `midpointMountainPassPaths e`, the path infimum `pathInfimum`, and the minimax levels
  `midpointSupInfLevel` (`c_1`) and `midpointInfMaxLevel` (`c_2`), together with universal bounds
  (`c_1 ≤ min (φ 0) (φ e) ≤ max (φ 0) (φ e) ≤ c_2`) and sphere-barrier estimates.
- **Repaired Section 4 theorems**: `exists_approx_critical_midpointInfMaxLevel` and
  `exists_approx_critical_midpointSupInfLevel` (proved via `quantitative_deformation_lemma`),
  `new_mountain_pass_theorem`, `new_mountain_pass_critical_points` (yielding two distinct critical
  points attaining `c_1` and `c_2` away from `0` and `e`), and
  `exists_critical_points_of_double_sphere_barrier`.
- **Concrete witness**: `doubleBarrierPotential` on `EuclideanSpace ℝ (Fin 2)` with
  `doubleBarrierEndpoint`, proving `ContDiff ℝ 2`, global Palais--Smale via coercive sublevels,
  strict level separation `c_1 ≤ -40 < 0 < 80 ≤ c_2`, and existence of both critical points.

## Main declarations

- `Papers.arxiv_1402_4602.quarterIcc`, `Papers.arxiv_1402_4602.halfIcc`,
  `Papers.arxiv_1402_4602.midpointBoundary`, `Papers.arxiv_1402_4602.midpointStraightLinePath`,
  `Papers.arxiv_1402_4602.midpointMountainPassPaths`
- `Papers.arxiv_1402_4602.pathInfimum`, `Papers.arxiv_1402_4602.midpointSupInfLevel`,
  `Papers.arxiv_1402_4602.midpointInfMaxLevel`
- `Papers.arxiv_1402_4602.exists_approx_critical_midpointInfMaxLevel`,
  `Papers.arxiv_1402_4602.exists_approx_critical_midpointSupInfLevel`,
  `Papers.arxiv_1402_4602.new_mountain_pass_theorem`,
  `Papers.arxiv_1402_4602.new_mountain_pass_critical_points`,
  `Papers.arxiv_1402_4602.exists_critical_points_of_double_sphere_barrier`
- `Papers.arxiv_1402_4602.doubleBarrierPotential`,
  `Papers.arxiv_1402_4602.doubleBarrierEndpoint`,
  `Papers.arxiv_1402_4602.exists_critical_points_doubleBarrierPotential`

## Source correspondence

Corresponds to `main.tex`:
- Section 4 (`main.tex:276–284`) and Remark 4.1 (`main.tex:510–532`): `midpointBoundary`,
  `midpointMountainPassPaths`, `midpointSupInfLevel`, `midpointInfMaxLevel`
- Section 4 (`main.tex:269–297`, repaired) and Remark 4.2 (`main.tex:533–545`):
  `exists_approx_critical_midpointInfMaxLevel`, `exists_approx_critical_midpointSupInfLevel`,
  `new_mountain_pass_theorem`
- Section 4, Remark 4.4 (`main.tex:555–559`, repaired): `new_mountain_pass_critical_points`,
  `exists_critical_points_of_double_sphere_barrier`

In Section 4 (`main.tex:269–297`) and Remark 4.2 (`main.tex:533–545`), the literal hypotheses
`φ(0) = c_1` and `φ(e) = c_2` allow `0` and `e` to lie inside the deformation strip around `c_1`
or `c_2`, invalidating the boundary-fixing step `η(0) = 0`, `η(e) = e`, and are inconsistent with
non-criticality of `0` and `e`. Here those hypotheses are repaired via strict minimax separation
`c_1 < min (φ 0) (φ e)` and `c_2 > max (φ 0) (φ e)` (which follow from double-sphere barriers
separating `0` and `e`), so `0` and `e` remain outside the deformation bands and the critical points
attained under `(PS)_{c_1}` and `(PS)_{c_2}` are distinct from `0` and `e`. See
`README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_1402_4602

/-! ### Midpoint boundary and path space -/

section MidpointPaths

/-- The interior parameter `1 / 4` in the unit interval `[0, 1]`. -/
@[expose] noncomputable def quarterIcc : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num⟩

/-- Coercion of `quarterIcc` to `ℝ` equals `1 / 4`. -/
@[simp] theorem coe_quarterIcc : (quarterIcc : ℝ) = 1 / 4 := rfl

/-- The midpoint parameter `1 / 2` in the unit interval `[0, 1]`. -/
@[expose] noncomputable def halfIcc : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

/-- Coercion of `halfIcc` to `ℝ` equals `1 / 2`. -/
@[simp] theorem coe_halfIcc : (halfIcc : ℝ) = 1 / 2 := rfl

/-- The two-point midpoint boundary `{1 / 4, 1 / 2}` inside `Set.Icc (0 : ℝ) 1`. -/
@[expose] def midpointBoundary : Set (Icc (0 : ℝ) 1) :=
  {t : Icc (0 : ℝ) 1 | (t : ℝ) = 1 / 4 ∨ (t : ℝ) = 1 / 2}

/-- Definitional equality for `midpointBoundary`. -/
theorem midpointBoundary_def :
    midpointBoundary = {t : Icc (0 : ℝ) 1 | (t : ℝ) = 1 / 4 ∨ (t : ℝ) = 1 / 2} := rfl

/-- Membership characterization for `midpointBoundary`. -/
@[simp, grind =] theorem mem_midpointBoundary_iff {t : Icc (0 : ℝ) 1} :
    t ∈ midpointBoundary ↔ (t : ℝ) = 1 / 4 ∨ (t : ℝ) = 1 / 2 := Iff.rfl

/-- The two-point boundary `midpointBoundary` is closed in `[0, 1]`. -/
theorem isClosed_midpointBoundary : IsClosed midpointBoundary :=
  (isClosed_eq continuous_subtype_val continuous_const).union
    (isClosed_eq continuous_subtype_val continuous_const)

section StraightLine

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [ContinuousSMul ℝ E]

/-- The affine path `t ↦ (4 * (t : ℝ) - 1) • e` on `[0, 1]` passing through `0` at `1 / 4` and `e`
at `1 / 2`. -/
@[expose] def midpointStraightLinePath (e : E) : C(Icc (0 : ℝ) 1, E) :=
  ⟨fun t ↦ (4 * (t : ℝ) - 1) • e,
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const⟩

/-- Definitional equality for the underlying function of `midpointStraightLinePath`. -/
theorem midpointStraightLinePath_def (e : E) :
    (midpointStraightLinePath e : Icc (0 : ℝ) 1 → E) =
      fun t : Icc (0 : ℝ) 1 ↦ (4 * (t : ℝ) - 1) • e := rfl

/-- Pointwise evaluation of `midpointStraightLinePath`. -/
@[simp, grind =] theorem midpointStraightLinePath_apply (e : E) (t : Icc (0 : ℝ) 1) :
    midpointStraightLinePath e t = (4 * (t : ℝ) - 1) • e := rfl

/-- Evaluating `midpointStraightLinePath e` at `quarterIcc` gives `0`. -/
@[simp 1100] theorem midpointStraightLinePath_quarter (e : E) :
    midpointStraightLinePath e quarterIcc = 0 := by
  rw [midpointStraightLinePath_apply, coe_quarterIcc]
  norm_num

/-- Evaluating `midpointStraightLinePath e` at `halfIcc` gives `e`. -/
@[simp 1100] theorem midpointStraightLinePath_half (e : E) :
    midpointStraightLinePath e halfIcc = e := by
  rw [midpointStraightLinePath_apply, coe_halfIcc]
  norm_num

end StraightLine

/-- The admissible path family `{γ ∈ C([0, 1], E) : γ(1/4) = 0, γ(1/2) = e}`. -/
@[expose] def midpointMountainPassPaths {E : Type*} [TopologicalSpace E] [Zero E] (e : E) :
    Set C(Icc (0 : ℝ) 1, E) :=
  {γ | γ quarterIcc = 0 ∧ γ halfIcc = e}

/-- Definitional equality for `midpointMountainPassPaths`. -/
theorem midpointMountainPassPaths_def {E : Type*} [TopologicalSpace E] [Zero E] (e : E) :
    midpointMountainPassPaths e = {γ | γ quarterIcc = 0 ∧ γ halfIcc = e} := rfl

/-- Membership characterization for `midpointMountainPassPaths`. -/
@[simp, grind =] theorem mem_midpointMountainPassPaths_iff {E : Type*} [TopologicalSpace E]
    [Zero E] {e : E} {γ : C(Icc (0 : ℝ) 1, E)} :
    γ ∈ midpointMountainPassPaths e ↔ γ quarterIcc = 0 ∧ γ halfIcc = e := Iff.rfl

/-- Identification of `midpointMountainPassPaths e` with `TauCeti.minimaxPathSpace` on
`midpointBoundary` relative to `midpointStraightLinePath e`. -/
theorem midpointMountainPassPaths_eq_minimaxPathSpace {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [ContinuousSMul ℝ E] (e : E) :
    midpointMountainPassPaths e =
      TauCeti.minimaxPathSpace midpointBoundary (midpointStraightLinePath e) := by
  ext γ
  rw [mem_midpointMountainPassPaths_iff, TauCeti.mem_minimaxPathSpace_iff]
  refine ⟨fun ⟨hq, hh⟩ t ht ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · rcases mem_midpointBoundary_iff.mp ht with htq | hth
    · have hteq : t = quarterIcc := Subtype.ext htq
      rw [hteq, hq, midpointStraightLinePath_quarter]
    · have hteq : t = halfIcc := Subtype.ext hth
      rw [hteq, hh, midpointStraightLinePath_half]
  · simpa only [midpointStraightLinePath_quarter] using h quarterIcc (Or.inl rfl)
  · simpa only [midpointStraightLinePath_half] using h halfIcc (Or.inr rfl)

/-- The straight-line path `midpointStraightLinePath e` belongs to
`midpointMountainPassPaths e`. -/
theorem midpointStraightLinePath_mem_midpointMountainPassPaths {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [ContinuousSMul ℝ E] (e : E) :
    midpointStraightLinePath e ∈ midpointMountainPassPaths e :=
  mem_midpointMountainPassPaths_iff.mpr
    ⟨midpointStraightLinePath_quarter e, midpointStraightLinePath_half e⟩

/-- The path family `midpointMountainPassPaths e` is nonempty. -/
theorem nonempty_midpointMountainPassPaths {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [ContinuousSMul ℝ E] (e : E) :
    (midpointMountainPassPaths e).Nonempty :=
  ⟨midpointStraightLinePath e, midpointStraightLinePath_mem_midpointMountainPassPaths e⟩

/-- When `E` is Hausdorff, `midpointMountainPassPaths e` is closed in `C([0, 1], E)`. -/
theorem isClosed_midpointMountainPassPaths {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E]
    (e : E) : IsClosed (midpointMountainPassPaths e) := by
  have heq : midpointMountainPassPaths e =
      {γ : C(Icc (0 : ℝ) 1, E) | γ quarterIcc = 0} ∩
        {γ : C(Icc (0 : ℝ) 1, E) | γ halfIcc = e} := by
    ext γ
    simp only [mem_midpointMountainPassPaths_iff, mem_inter_iff, mem_ofPred_eq]
  rw [heq]
  exact (isClosed_eq (continuous_eval_const quarterIcc) continuous_const).inter
    (isClosed_eq (continuous_eval_const halfIcc) continuous_const)

/-- Postcomposing an admissible path with a continuous map fixing `0` and `e` stays in
`midpointMountainPassPaths e`. -/
theorem comp_mem_midpointMountainPassPaths {E : Type*} [TopologicalSpace E] [Zero E] {e : E}
    {η : C(E, E)} {γ : C(Icc (0 : ℝ) 1, E)} (hη0 : η 0 = 0) (hηe : η e = e)
    (hγ : γ ∈ midpointMountainPassPaths e) :
    η.comp γ ∈ midpointMountainPassPaths e := by
  obtain ⟨hq, hh⟩ := mem_midpointMountainPassPaths_iff.mp hγ
  exact mem_midpointMountainPassPaths_iff.mpr ⟨by simp [hq, hη0], by simp [hh, hηe]⟩

end MidpointPaths

/-! ### Path infimum, minimax levels, and universal bounds -/

section MinimaxLevels

/-- The *path infimum* `inf_{u ∈ K} φ(γ(u))` of `φ : E → ℝ` along `γ : C(K, E)`. -/
@[expose] noncomputable def pathInfimum {K E : Type*} [TopologicalSpace K] [TopologicalSpace E]
    (φ : E → ℝ) (γ : C(K, E)) : ℝ :=
  sInf (Set.range (φ ∘ γ))

/-- Definitional equality for `pathInfimum`. -/
theorem pathInfimum_def {K E : Type*} [TopologicalSpace K] [TopologicalSpace E]
    (φ : E → ℝ) (γ : C(K, E)) :
    pathInfimum φ γ = sInf (Set.range (φ ∘ γ)) := rfl

/-- Duality relating `pathInfimum` to `TauCeti.pathSupremum` of `-φ`. -/
theorem pathInfimum_eq_neg_pathSupremum_neg {K E : Type*} [TopologicalSpace K] [TopologicalSpace E]
    (φ : E → ℝ) (γ : C(K, E)) :
    pathInfimum φ γ = -TauCeti.pathSupremum (fun x ↦ -φ x) γ := by
  have hrng : Set.range ((fun x ↦ -φ x) ∘ γ) = -Set.range (φ ∘ γ) := by
    ext y
    simp only [mem_range, Function.comp_def, Set.mem_neg]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, by simp⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, by linarith⟩
  rw [pathInfimum_def, TauCeti.pathSupremum_def, hrng, Real.sSup_neg, neg_neg]

/-- On compact `K`, continuous `φ` satisfies `pathInfimum φ γ ≤ φ (γ u)` for every `u : K`. -/
theorem pathInfimum_le {K E : Type*} [TopologicalSpace K] [TopologicalSpace E] [CompactSpace K]
    {φ : E → ℝ} (hφ : Continuous φ) (γ : C(K, E)) (u : K) :
    pathInfimum φ γ ≤ φ (γ u) :=
  csInf_le (isCompact_range (hφ.comp γ.continuous)).bddBelow (mem_range_self u)

/-- On nonempty compact `K` with continuous `φ`, `m ≤ pathInfimum φ γ ↔ ∀ u : K, m ≤ φ (γ u)`. -/
theorem le_pathInfimum_iff {K E : Type*} [TopologicalSpace K] [TopologicalSpace E] [CompactSpace K]
    [Nonempty K] {φ : E → ℝ} (hφ : Continuous φ) {γ : C(K, E)} {m : ℝ} :
    m ≤ pathInfimum φ γ ↔ ∀ u : K, m ≤ φ (γ u) :=
  ⟨fun h u ↦ h.trans (pathInfimum_le hφ γ u),
    fun h ↦ le_csInf (range_nonempty (φ ∘ γ)) (forall_mem_range.mpr h)⟩

/-- On nonempty compact `K`, `pathInfimum φ γ` is attained whenever `φ` is continuous. -/
theorem exists_eq_pathInfimum {K E : Type*} [TopologicalSpace K] [TopologicalSpace E]
    [CompactSpace K] [Nonempty K] {φ : E → ℝ} (hφ : Continuous φ) (γ : C(K, E)) :
    ∃ u : K, φ (γ u) = pathInfimum φ γ :=
  mem_range.mp ((isCompact_range (hφ.comp γ.continuous)).sInf_mem (range_nonempty (φ ∘ γ)))

/-- The *sup-inf minimax level* `sup_{γ ∈ Γ} inf_{t ∈ [0, 1]} φ(γ(t))` over
`midpointMountainPassPaths e`. -/
@[expose] noncomputable def midpointSupInfLevel {E : Type*} [TopologicalSpace E] [Zero E]
    (φ : E → ℝ) (e : E) : ℝ :=
  sSup (pathInfimum φ '' midpointMountainPassPaths e)

/-- Definitional equality for `midpointSupInfLevel`. -/
theorem midpointSupInfLevel_def {E : Type*} [TopologicalSpace E] [Zero E]
    (φ : E → ℝ) (e : E) :
    midpointSupInfLevel φ e = sSup (pathInfimum φ '' midpointMountainPassPaths e) := rfl

/-- The *inf-max minimax level* `inf_{γ ∈ Γ} sup_{t ∈ [0, 1]} φ(γ(t))` over
`midpointMountainPassPaths e`. -/
@[expose] noncomputable def midpointInfMaxLevel {E : Type*} [TopologicalSpace E] [Zero E]
    (φ : E → ℝ) (e : E) : ℝ :=
  sInf (TauCeti.pathSupremum φ '' midpointMountainPassPaths e)

/-- Definitional equality for `midpointInfMaxLevel`. -/
theorem midpointInfMaxLevel_def {E : Type*} [TopologicalSpace E] [Zero E]
    (φ : E → ℝ) (e : E) :
    midpointInfMaxLevel φ e = sInf (TauCeti.pathSupremum φ '' midpointMountainPassPaths e) := rfl

/-- Identification of `midpointInfMaxLevel` with `TauCeti.minimaxValue` on `midpointBoundary`. -/
theorem midpointInfMaxLevel_eq_minimaxValue {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [ContinuousSMul ℝ E] (φ : E → ℝ) (e : E) :
    midpointInfMaxLevel φ e =
      TauCeti.minimaxValue φ midpointBoundary (midpointStraightLinePath e) := by
  rw [midpointInfMaxLevel_def, TauCeti.minimaxValue_def,
    midpointMountainPassPaths_eq_minimaxPathSpace]

/-- Duality relating `midpointSupInfLevel φ e` to `-midpointInfMaxLevel (fun x ↦ -φ x) e`. -/
theorem midpointSupInfLevel_eq_neg_midpointInfMaxLevel_neg {E : Type*} [TopologicalSpace E] [Zero E]
    (φ : E → ℝ) (e : E) :
    midpointSupInfLevel φ e = -midpointInfMaxLevel (fun x ↦ -φ x) e := by
  have himg : pathInfimum φ '' midpointMountainPassPaths e =
      -(TauCeti.pathSupremum (fun x ↦ -φ x) '' midpointMountainPassPaths e) := by
    ext y
    simp only [mem_image, Set.mem_neg]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨γ, hγ, by rw [pathInfimum_eq_neg_pathSupremum_neg, neg_neg]⟩
    · rintro ⟨γ, hγ, hy⟩
      exact ⟨γ, hγ, by rw [pathInfimum_eq_neg_pathSupremum_neg]; linarith⟩
  rw [midpointSupInfLevel_def, midpointInfMaxLevel_def, himg, Real.sSup_neg]

/-- For continuous `φ : E → ℝ`, `pathInfimum φ '' midpointMountainPassPaths e` is bounded above. -/
theorem bddAbove_pathInfimum_midpointMountainPassPaths {E : Type*} [TopologicalSpace E] [Zero E]
    {φ : E → ℝ} (hφ : Continuous φ) (e : E) :
    BddAbove (pathInfimum φ '' midpointMountainPassPaths e) := by
  refine ⟨min (φ 0) (φ e), ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨hq, hh⟩ := mem_midpointMountainPassPaths_iff.mp hγ
  exact le_min (hq ▸ pathInfimum_le hφ γ quarterIcc) (hh ▸ pathInfimum_le hφ γ halfIcc)

/-- For continuous `φ : E → ℝ`, `TauCeti.pathSupremum φ '' midpointMountainPassPaths e` is
bounded below. -/
theorem bddBelow_pathSupremum_midpointMountainPassPaths {E : Type*} [TopologicalSpace E] [Zero E]
    {φ : E → ℝ} (hφ : Continuous φ) (e : E) :
    BddBelow (TauCeti.pathSupremum φ '' midpointMountainPassPaths e) := by
  refine ⟨max (φ 0) (φ e), ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨hq, hh⟩ := mem_midpointMountainPassPaths_iff.mp hγ
  exact max_le (hq ▸ TauCeti.le_pathSupremum hφ γ quarterIcc)
    (hh ▸ TauCeti.le_pathSupremum hφ γ halfIcc)

/-- For continuous `φ`, `midpointSupInfLevel φ e ≤ min (φ 0) (φ e)`. -/
theorem midpointSupInfLevel_le_min_endpoints {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [ContinuousSMul ℝ E] {φ : E → ℝ} (hφ : Continuous φ) (e : E) :
    midpointSupInfLevel φ e ≤ min (φ 0) (φ e) := by
  refine csSup_le ((nonempty_midpointMountainPassPaths e).image _) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨hq, hh⟩ := mem_midpointMountainPassPaths_iff.mp hγ
  exact le_min (hq ▸ pathInfimum_le hφ γ quarterIcc) (hh ▸ pathInfimum_le hφ γ halfIcc)

/-- For continuous `φ`, `max (φ 0) (φ e) ≤ midpointInfMaxLevel φ e`. -/
theorem max_endpoints_le_midpointInfMaxLevel {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [ContinuousSMul ℝ E] {φ : E → ℝ} (hφ : Continuous φ) (e : E) :
    max (φ 0) (φ e) ≤ midpointInfMaxLevel φ e := by
  refine le_csInf ((nonempty_midpointMountainPassPaths e).image _) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨hq, hh⟩ := mem_midpointMountainPassPaths_iff.mp hγ
  exact max_le (hq ▸ TauCeti.le_pathSupremum hφ γ quarterIcc)
    (hh ▸ TauCeti.le_pathSupremum hφ γ halfIcc)

/-- For continuous `φ`, `midpointSupInfLevel φ e ≤ midpointInfMaxLevel φ e`. -/
theorem midpointSupInfLevel_le_midpointInfMaxLevel {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [ContinuousSMul ℝ E] {φ : E → ℝ} (hφ : Continuous φ)
    (e : E) :
    midpointSupInfLevel φ e ≤ midpointInfMaxLevel φ e :=
  (midpointSupInfLevel_le_min_endpoints hφ e).trans
    (min_le_max.trans (max_endpoints_le_midpointInfMaxLevel hφ e))

/-- Strict sup-inf separation `midpointSupInfLevel φ e < min (φ 0) (φ e)` forces `e ≠ 0`. -/
theorem ne_zero_of_midpointSupInfLevel_lt {E : Type*} [TopologicalSpace E] [Zero E]
    {φ : E → ℝ} (hφ : Continuous φ) {e : E}
    (hc₁ : midpointSupInfLevel φ e < min (φ 0) (φ e)) : e ≠ 0 := by
  intro he
  subst he
  let γ₀ : C(Icc (0 : ℝ) 1, E) := ContinuousMap.const (Icc (0 : ℝ) 1) (0 : E)
  have hγ₀ : γ₀ ∈ midpointMountainPassPaths (0 : E) :=
    mem_midpointMountainPassPaths_iff.mpr ⟨rfl, rfl⟩
  have hinf : pathInfimum φ γ₀ = φ 0 := by
    have hne : Nonempty (Icc (0 : ℝ) 1) := ⟨quarterIcc⟩
    have hrng : Set.range (φ ∘ γ₀) = {φ 0} := by
      ext y
      simp only [mem_range, Function.comp_def, γ₀, ContinuousMap.const_apply, mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨quarterIcc, hy.symm⟩⟩
    rw [pathInfimum_def, hrng, csInf_singleton]
  have hle : φ 0 ≤ midpointSupInfLevel φ 0 :=
    le_csSup (bddAbove_pathInfimum_midpointMountainPassPaths hφ 0) ⟨γ₀, hγ₀, hinf⟩
  linarith [min_le_left (φ 0) (φ 0)]

/-- Strict inf-max separation `max (φ 0) (φ e) < midpointInfMaxLevel φ e` forces `e ≠ 0`. -/
theorem ne_zero_of_lt_midpointInfMaxLevel {E : Type*} [TopologicalSpace E] [Zero E]
    {φ : E → ℝ} (hφ : Continuous φ) {e : E}
    (hc₂ : max (φ 0) (φ e) < midpointInfMaxLevel φ e) : e ≠ 0 := by
  intro he
  subst he
  let γ₀ : C(Icc (0 : ℝ) 1, E) := ContinuousMap.const (Icc (0 : ℝ) 1) (0 : E)
  have hγ₀ : γ₀ ∈ midpointMountainPassPaths (0 : E) :=
    mem_midpointMountainPassPaths_iff.mpr ⟨rfl, rfl⟩
  have hsup : TauCeti.pathSupremum φ γ₀ = φ 0 := by
    have hne : Nonempty (Icc (0 : ℝ) 1) := ⟨quarterIcc⟩
    exact TauCeti.pathSupremum_const φ 0
  have hle : midpointInfMaxLevel φ 0 ≤ φ 0 :=
    csInf_le (bddBelow_pathSupremum_midpointMountainPassPaths hφ 0) ⟨γ₀, hγ₀, hsup⟩
  linarith [le_max_left (φ 0) (φ 0)]

/-- Every admissible midpoint path `γ ∈ midpointMountainPassPaths e` intersects every intermediate
sphere of radius `ρ ∈ [0, ‖e‖]`. -/
theorem exists_norm_eq_of_mem_midpointMountainPassPaths {E : Type*} [SeminormedAddCommGroup E]
    {e : E} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρe : ρ ≤ ‖e‖) {γ : C(Icc (0 : ℝ) 1, E)}
    (hγ : γ ∈ midpointMountainPassPaths e) :
    ∃ t : Icc (0 : ℝ) 1, ‖γ t‖ = ρ := by
  obtain ⟨hq, hh⟩ := mem_midpointMountainPassPaths_iff.mp hγ
  let g : ℝ → ℝ := fun s ↦ ‖γ (projIcc 0 1 zero_le_one s)‖
  have hg_cont : Continuous g := (γ.continuous.comp continuous_projIcc).norm
  have hgq : g (1 / 4) = 0 := by
    have hproj : projIcc (0 : ℝ) 1 zero_le_one (1 / 4) = quarterIcc := by
      rw [projIcc_of_mem zero_le_one (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 1)]
      exact Subtype.ext rfl
    change ‖γ (projIcc (0 : ℝ) 1 zero_le_one (1 / 4))‖ = 0
    rw [hproj, hq, norm_zero]
  have hgh : g (1 / 2) = ‖e‖ := by
    have hproj : projIcc (0 : ℝ) 1 zero_le_one (1 / 2) = halfIcc := by
      rw [projIcc_of_mem zero_le_one (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)]
      exact Subtype.ext rfl
    change ‖γ (projIcc (0 : ℝ) 1 zero_le_one (1 / 2))‖ = ‖e‖
    rw [hproj, hh]
  have hmem : ρ ∈ Icc (g (1 / 4)) (g (1 / 2)) := by
    rw [hgq, hgh]
    exact ⟨hρ₀, hρe⟩
  obtain ⟨s, hs, hgs⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hg_cont.continuousOn hmem
  have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨⟨s, hs01⟩, by simpa only [g, projIcc_of_mem zero_le_one hs01] using hgs⟩

/-- An upper sphere barrier `∀ u, ‖u‖ = r → φ u ≤ a` with `0 ≤ r ≤ ‖e‖` forces
`midpointSupInfLevel φ e ≤ a`. -/
theorem midpointSupInfLevel_le_of_sphere_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hφ : Continuous φ) {e : E} {r a : ℝ}
    (hr₀ : 0 ≤ r) (hre : r ≤ ‖e‖) (ha : ∀ u : E, ‖u‖ = r → φ u ≤ a) :
    midpointSupInfLevel φ e ≤ a := by
  refine csSup_le ((nonempty_midpointMountainPassPaths e).image _) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨t, ht⟩ := exists_norm_eq_of_mem_midpointMountainPassPaths hr₀ hre hγ
  exact (pathInfimum_le hφ γ t).trans (ha (γ t) ht)

/-- A lower sphere barrier `∀ u, ‖u‖ = r → b ≤ φ u` with `0 ≤ r ≤ ‖e‖` forces
`b ≤ midpointInfMaxLevel φ e`. -/
theorem le_midpointInfMaxLevel_of_sphere_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hφ : Continuous φ) {e : E} {r b : ℝ}
    (hr₀ : 0 ≤ r) (hre : r ≤ ‖e‖) (hb : ∀ u : E, ‖u‖ = r → b ≤ φ u) :
    b ≤ midpointInfMaxLevel φ e := by
  refine le_csInf ((nonempty_midpointMountainPassPaths e).image _) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨t, ht⟩ := exists_norm_eq_of_mem_midpointMountainPassPaths hr₀ hre hγ
  exact (hb (γ t) ht).trans (TauCeti.le_pathSupremum hφ γ t)

end MinimaxLevels

/-! ### Repaired New Mountain Pass Theorem and Critical Point Attainment -/

section NewMountainPass

/-- Approximate critical points at the `infmax` minimax level `c₂ = midpointInfMaxLevel φ e`
under strict endpoint separation `max (φ 0) (φ e) < c₂`. -/
theorem exists_approx_critical_midpointInfMaxLevel {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) {e : X}
    (hc₂ : max (φ 0) (φ e) < midpointInfMaxLevel φ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : X,
      midpointInfMaxLevel φ e - 2 * ε ≤ φ u ∧
        φ u ≤ midpointInfMaxLevel φ e + 2 * ε ∧
        ‖fderiv ℝ φ u‖ < 2 * ε := by
  let c₂ : ℝ := midpointInfMaxLevel φ e
  by_contra! hno
  have hgrad_eps : ∀ u ∈ φ ⁻¹' Set.Icc (c₂ - 2 * ε) (c₂ + 2 * ε), 2 * ε ≤ ‖fderiv ℝ φ u‖ :=
    fun u hu ↦ hno u hu.1 hu.2
  let ε' : ℝ := min ε ((c₂ - max (φ 0) (φ e)) / 3)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hgrad_eps' : ∀ u ∈ φ ⁻¹' Set.Icc (c₂ - 2 * ε') (c₂ + 2 * ε'), 2 * ε' ≤ ‖fderiv ℝ φ u‖ := by
    intro u hu
    have hu' : u ∈ φ ⁻¹' Set.Icc (c₂ - 2 * ε) (c₂ + 2 * ε) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (by linarith : 2 * ε' ≤ 2 * ε).trans (hgrad_eps u hu')
  obtain ⟨η, hη_fix, hη_deform⟩ := quantitative_deformation_lemma hφ hε' hgrad_eps'
  have h0_out : (0 : X) ∉ φ ⁻¹' Set.Icc (c₂ - 2 * ε') (c₂ + 2 * ε') := by
    rintro ⟨hlow, _⟩
    have h2 : 2 * ε' ≤ 2 * ((c₂ - max (φ 0) (φ e)) / 3) := by
      linarith [min_le_right ε ((c₂ - max (φ 0) (φ e)) / 3)]
    linarith [le_max_left (φ 0) (φ e)]
  have he_out : e ∉ φ ⁻¹' Set.Icc (c₂ - 2 * ε') (c₂ + 2 * ε') := by
    rintro ⟨hlow, _⟩
    have h2 : 2 * ε' ≤ 2 * ((c₂ - max (φ 0) (φ e)) / 3) := by
      linarith [min_le_right ε ((c₂ - max (φ 0) (φ e)) / 3)]
    linarith [le_max_right (φ 0) (φ e)]
  have hη0 : η 0 = 0 := hη_fix 0 h0_out
  have hηe : η e = e := hη_fix e he_out
  have himg_ne : (TauCeti.pathSupremum φ '' midpointMountainPassPaths e).Nonempty :=
    (nonempty_midpointMountainPassPaths e).image _
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hγ_lt⟩ :=
    exists_lt_of_csInf_lt himg_ne (lt_add_of_pos_right c₂ hε')
  let β : C(Set.Icc (0 : ℝ) 1, X) := η.comp γ
  have hβ_mem : β ∈ midpointMountainPassPaths e :=
    comp_mem_midpointMountainPassPaths hη0 hηe hγ
  have hne : Nonempty (Icc (0 : ℝ) 1) := ⟨quarterIcc⟩
  have hβ_le : TauCeti.pathSupremum φ β ≤ c₂ - ε' := by
    refine (TauCeti.pathSupremum_le_iff hφ.continuous).mpr fun t ↦ ?_
    have hγt : γ t ∈ φ ⁻¹' Set.Iic (c₂ + ε') :=
      (TauCeti.le_pathSupremum hφ.continuous γ t).trans hγ_lt.le
    exact hη_deform ⟨γ t, hγt, rfl⟩
  have hc₂_le_β : c₂ ≤ TauCeti.pathSupremum φ β :=
    csInf_le (bddBelow_pathSupremum_midpointMountainPassPaths hφ.continuous e) ⟨β, hβ_mem, rfl⟩
  linarith

/-- Approximate critical points at the `supinf` minimax level `c₁ = midpointSupInfLevel φ e`
under strict endpoint separation `c₁ < min (φ 0) (φ e)`. -/
theorem exists_approx_critical_midpointSupInfLevel {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) {e : X}
    (hc₁ : midpointSupInfLevel φ e < min (φ 0) (φ e)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : X,
      midpointSupInfLevel φ e - 2 * ε ≤ φ u ∧
        φ u ≤ midpointSupInfLevel φ e + 2 * ε ∧
        ‖fderiv ℝ φ u‖ < 2 * ε := by
  let ψ : X → ℝ := fun x ↦ -φ x
  have hψ : ContDiff ℝ 2 ψ := hφ.neg
  have hc_eq : midpointInfMaxLevel ψ e = -midpointSupInfLevel φ e := by
    rw [midpointSupInfLevel_eq_neg_midpointInfMaxLevel_neg φ e, neg_neg]
  have hc_max : max (ψ 0) (ψ e) < midpointInfMaxLevel ψ e := by
    rw [hc_eq]
    change max (-φ 0) (-φ e) < -midpointSupInfLevel φ e
    rw [max_neg_neg]
    exact neg_lt_neg hc₁
  obtain ⟨u, hlo, hhi, hdf⟩ := exists_approx_critical_midpointInfMaxLevel hψ hc_max hε
  rw [hc_eq] at hlo hhi
  have hdf_eq : ‖fderiv ℝ ψ u‖ = ‖fderiv ℝ φ u‖ := by
    change ‖fderiv ℝ (-φ) u‖ = ‖fderiv ℝ φ u‖
    rw [fderiv_neg, norm_neg]
  exact ⟨u, by linarith, by linarith, hdf_eq ▸ hdf⟩

/-- Repaired New Mountain Pass Theorem (Section 4, `main.tex:269–297`, and Remark 4.2,
`main.tex:533–545`): under strict minimax separation `midpointSupInfLevel φ e < min (φ 0) (φ e)`
and `max (φ 0) (φ e) < midpointInfMaxLevel φ e`, for every `ε > 0` there exist approximate
critical points `u₁` near `c₁` and `u₂` near `c₂`. -/
theorem new_mountain_pass_theorem {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) {e : X}
    (hc₁ : midpointSupInfLevel φ e < min (φ 0) (φ e))
    (hc₂ : max (φ 0) (φ e) < midpointInfMaxLevel φ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ u₂ : X,
      (midpointSupInfLevel φ e - 2 * ε ≤ φ u₁ ∧ φ u₁ ≤ midpointSupInfLevel φ e + 2 * ε ∧
        ‖fderiv ℝ φ u₁‖ < 2 * ε) ∧
      (midpointInfMaxLevel φ e - 2 * ε ≤ φ u₂ ∧ φ u₂ ≤ midpointInfMaxLevel φ e + 2 * ε ∧
        ‖fderiv ℝ φ u₂‖ < 2 * ε) := by
  obtain ⟨u₁, hu₁⟩ := exists_approx_critical_midpointSupInfLevel hφ hc₁ hε
  obtain ⟨u₂, hu₂⟩ := exists_approx_critical_midpointInfMaxLevel hφ hc₂ hε
  exact ⟨u₁, u₂, hu₁, hu₂⟩

private lemma exists_critical_point_of_approx {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) {c : ℝ}
    (hps : TauCeti.IsPalaisSmaleAt φ c)
    (happrox : ∀ {ε : ℝ}, 0 < ε →
      ∃ u : X, c - 2 * ε ≤ φ u ∧ φ u ≤ c + 2 * ε ∧ ‖fderiv ℝ φ u‖ < 2 * ε) :
    ∃ u : X, φ u = c ∧ fderiv ℝ φ u = 0 := by
  have hstep : ∀ n : ℕ, ∃ x : X,
      |φ x - c| ≤ 1 / ((n : ℝ) + 1) ∧ ‖fderiv ℝ φ x‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : 0 < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨x, hlo, hhi, hdf⟩ := happrox hε
    have h2 : 2 * ((1 : ℝ) / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by
      field_simp
    rw [h2] at hlo hhi hdf
    exact ⟨x, abs_le.mpr ⟨by linarith, by linarith⟩, hdf⟩
  choose u hu_val hu_df using hstep
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hval_lim : Tendsto (φ ∘ u) atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
      (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hu_val n)
  have hdf_lim : Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_df n).le)
  have hps_seq : TauCeti.IsPalaisSmaleSeqAt φ c u :=
    TauCeti.isPalaisSmaleSeqAt_iff.mpr ⟨hval_lim, hdf_lim⟩
  obtain ⟨x₀, σ, hσ, hlim⟩ := TauCeti.isPalaisSmaleAt_iff.mp hps u hps_seq
  have hsub := hps_seq.comp_strictMono hσ
  have hφx : φ x₀ = c :=
    tendsto_nhds_unique ((hφ.continuous.tendsto x₀).comp hlim) hsub.tendsto_apply
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdf_zero : ‖fderiv ℝ φ x₀‖ = 0 := tendsto_nhds_unique
    (((hφ1.continuous_fderiv one_ne_zero).norm.tendsto x₀).comp hlim) hsub.tendsto_norm_fderiv
  exact ⟨x₀, hφx, norm_eq_zero.mp hdf_zero⟩

/-- Under strict minimax separation and the Palais--Smale conditions at `c₁` and `c₂` (repaired
Section 4, Remark 4.4, `main.tex:555–559`), `φ` attains two distinct critical points `u₁` and `u₂`
at levels `c₁` and `c₂`, both distinct from `0` and `e`. -/
theorem new_mountain_pass_critical_points {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) {e : X}
    (hc₁ : midpointSupInfLevel φ e < min (φ 0) (φ e))
    (hc₂ : max (φ 0) (φ e) < midpointInfMaxLevel φ e)
    (hps₁ : TauCeti.IsPalaisSmaleAt φ (midpointSupInfLevel φ e))
    (hps₂ : TauCeti.IsPalaisSmaleAt φ (midpointInfMaxLevel φ e)) :
    ∃ u₁ u₂ : X,
      u₁ ≠ 0 ∧ u₁ ≠ e ∧ φ u₁ = midpointSupInfLevel φ e ∧ fderiv ℝ φ u₁ = 0 ∧
      u₂ ≠ 0 ∧ u₂ ≠ e ∧ φ u₂ = midpointInfMaxLevel φ e ∧ fderiv ℝ φ u₂ = 0 ∧
      u₁ ≠ u₂ := by
  obtain ⟨u₁, hφ₁, hdf₁⟩ := exists_critical_point_of_approx hφ hps₁
    (fun hε ↦ exists_approx_critical_midpointSupInfLevel hφ hc₁ hε)
  obtain ⟨u₂, hφ₂, hdf₂⟩ := exists_critical_point_of_approx hφ hps₂
    (fun hε ↦ exists_approx_critical_midpointInfMaxLevel hφ hc₂ hε)
  have h₁₀ : u₁ ≠ 0 := by
    intro h0
    linarith [h0 ▸ hφ₁, min_le_left (φ 0) (φ e)]
  have h₁e : u₁ ≠ e := by
    intro he
    linarith [he ▸ hφ₁, min_le_right (φ 0) (φ e)]
  have h₂₀ : u₂ ≠ 0 := by
    intro h0
    linarith [h0 ▸ hφ₂, le_max_left (φ 0) (φ e)]
  have h₂e : u₂ ≠ e := by
    intro he
    linarith [he ▸ hφ₂, le_max_right (φ 0) (φ e)]
  have h₁₂ : u₁ ≠ u₂ := by
    intro h12
    linarith [h12 ▸ hφ₁, hφ₂, min_le_max (a := φ 0) (b := φ e)]
  exact ⟨u₁, u₂, h₁₀, h₁e, hφ₁, hdf₁, h₂₀, h₂e, hφ₂, hdf₂, h₁₂⟩

/-- Double-sphere barrier criterion (repaired Section 4, Remark 4.4, `main.tex:555–559`): an upper
barrier `φ ≤ a < min (φ 0) (φ e)` on `{‖u‖ = r₁}` and a lower barrier
`max (φ 0) (φ e) < b ≤ φ` on `{‖u‖ = r₂}` (`0 ≤ r₁, r₂ ≤ ‖e‖`) imply strict minimax separation
`c₁ < min (φ 0) (φ e)` and `max (φ 0) (φ e) < c₂` and yield two distinct critical points
attaining `c₁` and `c₂` away from `0` and `e`. -/
theorem exists_critical_points_of_double_sphere_barrier {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) {e : X}
    {r₁ r₂ a b : ℝ} (hr₁₀ : 0 ≤ r₁) (hr₁e : r₁ ≤ ‖e‖) (ha : a < min (φ 0) (φ e))
    (hsph₁ : ∀ u : X, ‖u‖ = r₁ → φ u ≤ a) (hr₂₀ : 0 ≤ r₂) (hr₂e : r₂ ≤ ‖e‖)
    (hb : max (φ 0) (φ e) < b) (hsph₂ : ∀ u : X, ‖u‖ = r₂ → b ≤ φ u)
    (hps₁ : TauCeti.IsPalaisSmaleAt φ (midpointSupInfLevel φ e))
    (hps₂ : TauCeti.IsPalaisSmaleAt φ (midpointInfMaxLevel φ e)) :
    midpointSupInfLevel φ e < min (φ 0) (φ e) ∧
      max (φ 0) (φ e) < midpointInfMaxLevel φ e ∧
      ∃ u₁ u₂ : X,
        u₁ ≠ 0 ∧ u₁ ≠ e ∧ φ u₁ = midpointSupInfLevel φ e ∧ fderiv ℝ φ u₁ = 0 ∧
        u₂ ≠ 0 ∧ u₂ ≠ e ∧ φ u₂ = midpointInfMaxLevel φ e ∧ fderiv ℝ φ u₂ = 0 ∧
        u₁ ≠ u₂ := by
  have hc₁ : midpointSupInfLevel φ e < min (φ 0) (φ e) :=
    (midpointSupInfLevel_le_of_sphere_le hφ.continuous hr₁₀ hr₁e hsph₁).trans_lt ha
  have hc₂ : max (φ 0) (φ e) < midpointInfMaxLevel φ e :=
    hb.trans_le (le_midpointInfMaxLevel_of_sphere_le hφ.continuous hr₂₀ hr₂e hsph₂)
  exact ⟨hc₁, hc₂, new_mountain_pass_critical_points hφ hc₁ hc₂ hps₁ hps₂⟩

end NewMountainPass

/-! ### Concrete non-vacuity witness on EuclideanSpace ℝ (Fin 2) -/

section Witness

/-- Concrete $C^2$ radial potential on `EuclideanSpace ℝ (Fin 2)` exhibiting both an upper
sphere barrier (`‖u‖ = 1`, value `-40`) and a lower sphere barrier (`‖u‖ = 2`, value `80`). -/
@[expose] noncomputable def doubleBarrierPotential (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let s := ‖u‖ ^ 2
  s * (s - 2) * (s - 6) * (s - 9)

/-- Definitional equality for `doubleBarrierPotential`. -/
theorem doubleBarrierPotential_def (u : EuclideanSpace ℝ (Fin 2)) :
    doubleBarrierPotential u =
      ‖u‖ ^ 2 * (‖u‖ ^ 2 - 2) * (‖u‖ ^ 2 - 6) * (‖u‖ ^ 2 - 9) := rfl

/-- Endpoint `e = (3, 0)` in `EuclideanSpace ℝ (Fin 2)` for `doubleBarrierPotential`. -/
@[expose] def doubleBarrierEndpoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]

/-- Definitional equality for `doubleBarrierEndpoint`. -/
theorem doubleBarrierEndpoint_def :
    doubleBarrierEndpoint = WithLp.toLp 2 ![3, 0] := rfl

/-- Value of `doubleBarrierPotential` at `0`. -/
theorem doubleBarrierPotential_zero : doubleBarrierPotential 0 = 0 := by
  rw [doubleBarrierPotential_def, norm_zero]
  norm_num

/-- Norm of `doubleBarrierEndpoint` equals `3`. -/
theorem norm_doubleBarrierEndpoint : ‖doubleBarrierEndpoint‖ = 3 := by
  have hsq : ‖doubleBarrierEndpoint‖ ^ 2 = 9 := by
    rw [doubleBarrierEndpoint_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(3 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 9
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg doubleBarrierEndpoint), hsq,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Value of `doubleBarrierPotential` at `doubleBarrierEndpoint` equals `0`. -/
theorem doubleBarrierPotential_endpoint :
    doubleBarrierPotential doubleBarrierEndpoint = 0 := by
  rw [doubleBarrierPotential_def, norm_doubleBarrierEndpoint]
  norm_num

/-- The potential `doubleBarrierPotential` is of class $C^2$. -/
theorem contDiff_doubleBarrierPotential : ContDiff ℝ 2 doubleBarrierPotential := by
  have hs : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  have heq : doubleBarrierPotential = fun u ↦
      ‖u‖ ^ 2 * (‖u‖ ^ 2 - 2) * (‖u‖ ^ 2 - 6) * (‖u‖ ^ 2 - 9) := by
    ext u
    exact doubleBarrierPotential_def u
  rw [heq]
  exact (((hs.mul (hs.sub contDiff_const)).mul (hs.sub contDiff_const)).mul
    (hs.sub contDiff_const))

/-- The potential `doubleBarrierPotential` satisfies the global Palais--Smale condition. -/
theorem isPalaisSmale_doubleBarrierPotential : TauCeti.IsPalaisSmale doubleBarrierPotential := by
  refine TauCeti.isPalaisSmale_of_bounded_sublevels fun c ↦ ⟨max 10 c, fun x hx ↦ ?_⟩
  rcases le_total ‖x‖ 10 with hle | hge
  · exact hle.trans (le_max_left 10 c)
  · let s : ℝ := ‖x‖ ^ 2
    have h0 : 0 ≤ s := sq_nonneg ‖x‖
    have hx_le : ‖x‖ ≤ s := by
      change ‖x‖ ≤ ‖x‖ ^ 2
      nlinarith
    have hs_ge : 100 ≤ s := by
      change 100 ≤ ‖x‖ ^ 2
      nlinarith
    have h1 : s ≤ s * (s - 2) := le_mul_of_one_le_right h0 (by linarith)
    have h12 : s ≤ s * (s - 2) * (s - 6) :=
      h1.trans (le_mul_of_one_le_right (h0.trans h1) (by linarith))
    have h123 : s ≤ s * (s - 2) * (s - 6) * (s - 9) :=
      h12.trans (le_mul_of_one_le_right (h0.trans h12) (by linarith))
    have hval_ge : s ≤ doubleBarrierPotential x := by
      rw [doubleBarrierPotential_def]
      exact h123
    exact (hx_le.trans (hval_ge.trans hx)).trans (le_max_right 10 c)

/-- The `supinf` level of `doubleBarrierPotential` relative to `doubleBarrierEndpoint` is at
most `-40`. -/
theorem midpointSupInfLevel_doubleBarrierPotential_le :
    midpointSupInfLevel doubleBarrierPotential doubleBarrierEndpoint ≤ -40 := by
  refine midpointSupInfLevel_le_of_sphere_le (r := 1) (a := -40)
    contDiff_doubleBarrierPotential.continuous zero_le_one
    (by rw [norm_doubleBarrierEndpoint]; norm_num) fun u hu ↦ ?_
  rw [doubleBarrierPotential_def, hu]
  norm_num

/-- The `infmax` level of `doubleBarrierPotential` relative to `doubleBarrierEndpoint` is at
least `80`. -/
theorem le_midpointInfMaxLevel_doubleBarrierPotential :
    80 ≤ midpointInfMaxLevel doubleBarrierPotential doubleBarrierEndpoint := by
  refine le_midpointInfMaxLevel_of_sphere_le (r := 2) (b := 80)
    contDiff_doubleBarrierPotential.continuous (by norm_num)
    (by rw [norm_doubleBarrierEndpoint]; norm_num) fun u hu ↦ ?_
  rw [doubleBarrierPotential_def, hu]
  norm_num

/-- Concrete witness instantiating `new_mountain_pass_critical_points` on
`EuclideanSpace ℝ (Fin 2)` for `doubleBarrierPotential` and `doubleBarrierEndpoint`. -/
theorem exists_critical_points_doubleBarrierPotential :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2),
      u₁ ≠ 0 ∧ u₁ ≠ doubleBarrierEndpoint ∧
      doubleBarrierPotential u₁ =
        midpointSupInfLevel doubleBarrierPotential doubleBarrierEndpoint ∧
      fderiv ℝ doubleBarrierPotential u₁ = 0 ∧
      u₂ ≠ 0 ∧ u₂ ≠ doubleBarrierEndpoint ∧
      doubleBarrierPotential u₂ =
        midpointInfMaxLevel doubleBarrierPotential doubleBarrierEndpoint ∧
      fderiv ℝ doubleBarrierPotential u₂ = 0 ∧
      u₁ ≠ u₂ := by
  have hmin :
      min (doubleBarrierPotential 0) (doubleBarrierPotential doubleBarrierEndpoint) = 0 := by
    rw [doubleBarrierPotential_zero, doubleBarrierPotential_endpoint, min_self]
  have hmax :
      max (doubleBarrierPotential 0) (doubleBarrierPotential doubleBarrierEndpoint) = 0 := by
    rw [doubleBarrierPotential_zero, doubleBarrierPotential_endpoint, max_self]
  have hc₁ : midpointSupInfLevel doubleBarrierPotential doubleBarrierEndpoint <
      min (doubleBarrierPotential 0) (doubleBarrierPotential doubleBarrierEndpoint) := by
    rw [hmin]
    linarith [midpointSupInfLevel_doubleBarrierPotential_le]
  have hc₂ : max (doubleBarrierPotential 0) (doubleBarrierPotential doubleBarrierEndpoint) <
      midpointInfMaxLevel doubleBarrierPotential doubleBarrierEndpoint := by
    rw [hmax]
    linarith [le_midpointInfMaxLevel_doubleBarrierPotential]
  exact new_mountain_pass_critical_points contDiff_doubleBarrierPotential hc₁ hc₂
    (isPalaisSmale_doubleBarrierPotential.isPalaisSmaleAt _)
    (isPalaisSmale_doubleBarrierPotential.isPalaisSmaleAt _)

end Witness

end Papers.arxiv_1402_4602
