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

public import PaperLib.Analysis.FunctionalSpaces.ContDiffInterval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Definitions, Function Spaces, and Nodal Classes for `arXiv:1411.6182v1`

This module defines the orientation signs $\nu \in \{+, -\}$ (`Sign`), the Banach space
$E = C^1_0[0,1]$ (`C1Zero`) via `ContDiffIcc 1 0 1 ℝ`, the Rabinowitz nodal classes
$S^\nu_n \subseteq E$ (`nodalClass`), and proves that each $S^\nu_n$ is open in $E$.

## Main declarations

* `Sign`, `Sign.toReal`, `Sign.flip`: orientation sign $\nu \in \{+, -\}$ near $0$.
* `c1ZeroSubmodule`, `C1Zero`: the closed Banach subspace $E = C^1_0[0,1] \subset C^1([0,1])$
  equipped with norm $\|u\|_1 = \max(\|u\|_\infty, \|u'\|_\infty)$.
* `nodalClass`, `mem_nodalClass_iff`, `mem_nodalClass_iff_deriv_pos`, `isOpen_nodalClass`: the
  nodal class $S^\nu_n \subseteq E$ and proof that $S^\nu_n$ is open in $E$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.6182v1`):
* Section 1 (`main.tex:185-196, 267-272`): norm $\|u\|_1$ on $E = C^1_0[0,1]$, nodal classes
  $S^\nu_n$, and openness of $S^\nu_n$ in $E$.

## Formalization notes

See `Papers/arxiv-1411.6182/README.md` (`## Formalization Notes`). In particular,
`not_isOpen_naiveNodalSet` shows that openness of $S^\nu_n$ in $E$ (`main.tex:271`) requires
simple zeros on all of $[0,1]$ (including endpoints $0$ and $1$).
-/

public section

open Filter Set Topology
open scoped ContDiff Topology

namespace Papers.arxiv_1411_6182

/-! ### Orientation Sign `ν ∈ {+, -}` -/

/-- Orientation sign $\nu \in \{+, -\}$ for nodal classes $S^\nu_n$. -/
inductive Sign : Type
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

namespace Sign

/-- Numeric sign factor `+1` or `-1` associated to `ν : Sign`. -/
@[expose] def toReal : Sign → ℝ
  | pos => 1
  | neg => -1

/-- Opposite orientation sign `-ν`. -/
@[expose] def flip : Sign → Sign
  | pos => neg
  | neg => pos

@[simp] theorem toReal_pos : Sign.pos.toReal = 1 := rfl
@[simp] theorem toReal_neg : Sign.neg.toReal = -1 := rfl
@[simp] theorem flip_pos : Sign.pos.flip = .neg := rfl
@[simp] theorem flip_neg : Sign.neg.flip = .pos := rfl

@[simp]
theorem toReal_flip (ν : Sign) : ν.flip.toReal = -ν.toReal := by
  cases ν <;> simp [toReal, flip]

@[simp]
theorem toReal_ne_zero (ν : Sign) : ν.toReal ≠ 0 := by
  cases ν <;> norm_num

@[simp]
theorem toReal_sq (ν : Sign) : ν.toReal ^ 2 = 1 := by
  cases ν <;> norm_num

@[simp]
theorem abs_toReal (ν : Sign) : |ν.toReal| = 1 := by
  cases ν <;> norm_num

@[simp]
theorem toReal_mul_self (ν : Sign) : ν.toReal * ν.toReal = 1 := by
  cases ν <;> norm_num

theorem eq_pos_or_neg (ν : Sign) : ν = .pos ∨ ν = .neg := by
  cases ν <;> simp

end Sign

/-! ### The Banach Space `E = C¹₀[0,1]` -/

/-- Canonical submodule $E := C^1_0[0,1] \subset C^1([0,1], \mathbb{R})$ of functions vanishing at
both endpoints `0` and `1`, inheriting the norm $\|u\|_1 = \max(\|u\|_\infty, \|u'\|_\infty)$. -/
@[expose] noncomputable def c1ZeroSubmodule : Submodule ℝ (ContDiffIcc 1 0 1 ℝ) where
  carrier := {u | u ⟨0, by norm_num⟩ = 0 ∧ u ⟨1, by norm_num⟩ = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · change (u + v) ⟨0, by norm_num⟩ = 0
      rw [ContDiffIcc.add_apply, hu.1, hv.1, add_zero]
    · change (u + v) ⟨1, by norm_num⟩ = 0
      rw [ContDiffIcc.add_apply, hu.2, hv.2, add_zero]
  smul_mem' c {u} hu := by
    refine ⟨?_, ?_⟩
    · change (c • u) ⟨0, by norm_num⟩ = 0
      rw [ContDiffIcc.smul_apply, hu.1, smul_zero]
    · change (c • u) ⟨1, by norm_num⟩ = 0
      rw [ContDiffIcc.smul_apply, hu.2, smul_zero]

/-- The Banach space $E = C^1_0[0,1]$ normed by $\|u\|_1 = \max(\|u\|_\infty, \|u'\|_\infty)$. -/
abbrev C1Zero : Type := c1ZeroSubmodule

namespace C1Zero

@[ext]
theorem ext {u v : C1Zero} (h : ∀ x : Set.Icc (0 : ℝ) 1, u.1 x = v.1 x) : u = v :=
  Subtype.ext (ContDiffIcc.ext h)

@[simp]
theorem zero_left (u : C1Zero) : u.1 0 = 0 := u.2.1

@[simp]
theorem zero_right (u : C1Zero) : u.1 1 = 0 := u.2.2

/-- Explicit formula $\|u\|_1 = \max(\|u\|_\infty, \|u'\|_\infty)$ matching `main.tex:269`. -/
theorem norm_eq_max (u : C1Zero) :
    ‖u‖ = max ‖u.1.derivMap 0‖ ‖u.1.derivMap 1‖ := by
  change ‖u.1‖ = max ‖u.1.derivMap 0‖ ‖u.1.derivMap 1‖
  refine le_antisymm ?_ (max_le (u.1.norm_derivMap_le 0) (u.1.norm_derivMap_le 1))
  rw [ContDiffIcc.norm_eq_pi_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Pointwise evaluation bound `|u x| ≤ ‖u‖` on `[0, 1]`. -/
theorem abs_apply_le_norm (u : C1Zero) (x : Set.Icc (0 : ℝ) 1) : |u.1 x| ≤ ‖u‖ :=
  u.1.norm_apply_le x

/-- Pointwise derivative bound `|u' x| ≤ ‖u‖` on `[0, 1]`. -/
theorem abs_derivMap_le_norm (u : C1Zero) (x : Set.Icc (0 : ℝ) 1) :
    |u.1.derivMap 1 x| ≤ ‖u‖ :=
  u.1.norm_derivMap_apply_le 1 x

/-- Construct an element of `C1Zero` from an ambient `C^1` function on `[0, 1]` vanishing at
`0` and `1`. -/
@[expose] noncomputable def ofContDiffOn (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (h0 : u 0 = 0) (h1 : u 1 = 0) : C1Zero :=
  ⟨ContDiffIcc.ofContDiffOn u hu, h0, h1⟩

@[simp]
theorem ofContDiffOn_apply (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (h0 : u 0 = 0) (h1 : u 1 = 0) (x : Set.Icc (0 : ℝ) 1) :
    (ofContDiffOn u hu h0 h1).1 x = u x := rfl

theorem ofContDiffOn_derivMap_one (u : ℝ → ℝ) (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    (h0 : u 0 = 0) (h1 : u 1 = 0) (x : Set.Icc (0 : ℝ) 1) :
    (ofContDiffOn u hu h0 h1).1.derivMap 1 x = derivWithin u (Set.Icc 0 1) x := by
  have h := ContDiffIcc.ofContDiffOn_derivMap_apply u hu 1 x
  rwa [Fin.val_one, iteratedDerivWithin_one] at h

/-- `C1Zero` is closed in `ContDiffIcc 1 0 1 ℝ`, hence complete. -/
theorem isClosed_c1Zero : IsClosed (c1ZeroSubmodule : Set (ContDiffIcc 1 0 1 ℝ)) := by
  have heq : (c1ZeroSubmodule : Set (ContDiffIcc 1 0 1 ℝ)) =
      {u | u ⟨0, by norm_num⟩ = 0} ∩ {u | u ⟨1, by norm_num⟩ = 0} := by
    ext u
    simp [c1ZeroSubmodule]
  have heval : ∀ p : Set.Icc (0 : ℝ) 1,
      Continuous fun u : ContDiffIcc 1 0 1 ℝ ↦ u p := fun p ↦ by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist
    rw [Real.dist_eq]
    have hsub : |v p - u p| = |(v - u) p| := rfl
    rw [hsub]
    exact ((v - u).norm_apply_le p).trans_lt hdist
  rw [heq]
  exact (isClosed_eq (heval ⟨0, by norm_num⟩) continuous_const).inter
    (isClosed_eq (heval ⟨1, by norm_num⟩) continuous_const)

instance instCompleteSpace : CompleteSpace C1Zero :=
  isClosed_c1Zero.completeSpace_coe

end C1Zero

/-! ### Nodal Classes `S^ν_n` and Openness in `E` -/

/-- The nodal class $S^\nu_n \subseteq E = C^1_0[0,1]$: functions having only simple zeros on
`[0, 1]`, exactly `n - 1` zeros in `(0, 1)` (with `0 < n`), and `ν u > 0` near `0`. -/
def nodalClass (ν : Sign) (n : ℕ) : Set C1Zero :=
  {u | 0 < n ∧
    (∀ x : Set.Icc (0 : ℝ) 1, u.1 x = 0 → u.1.derivMap 1 x ≠ 0) ∧
    ({x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
      u.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}).ncard = n - 1 ∧
    (∃ δ > 0, ∀ x ∈ Set.Ioo (0 : ℝ) δ,
      ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, 0 < ν.toReal * u.1 ⟨x, hx⟩)}

theorem nodalClass_def (ν : Sign) (n : ℕ) :
    nodalClass ν n =
      {u | 0 < n ∧
        (∀ x : Set.Icc (0 : ℝ) 1, u.1 x = 0 → u.1.derivMap 1 x ≠ 0) ∧
        ({x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
          u.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}).ncard = n - 1 ∧
        (∃ δ > 0, ∀ x ∈ Set.Ioo (0 : ℝ) δ,
          ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, 0 < ν.toReal * u.1 ⟨x, hx⟩)} := by
  rfl

@[simp]
theorem mem_nodalClass_iff {ν : Sign} {n : ℕ} {u : C1Zero} :
    u ∈ nodalClass ν n ↔
      0 < n ∧
        (∀ x : Set.Icc (0 : ℝ) 1, u.1 x = 0 → u.1.derivMap 1 x ≠ 0) ∧
        ({x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
          u.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}).ncard = n - 1 ∧
        (∃ δ > 0, ∀ x ∈ Set.Ioo (0 : ℝ) δ,
          ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, 0 < ν.toReal * u.1 ⟨x, hx⟩) := by
  rfl

private lemma hasDerivWithinAt_extend_Icc01 (u : C1Zero) (x : Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt u.1.extend (u.1.derivMap 1 x) (Set.Icc 0 1) x := by
  have hdiff : DifferentiableWithinAt ℝ u.1.extend (Set.Icc 0 1) x :=
    u.1.contDiffOn_extend.differentiableOn (by norm_num) x x.2
  have hdv : derivWithin u.1.extend (Set.Icc 0 1) x = u.1.derivMap 1 x := by
    rw [ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin, Fin.val_one, iteratedDerivWithin_one]
  rw [← hdv]
  exact hdiff.hasDerivWithinAt

private lemma hasDerivAt_extend_of_mem_Ioo01 (u : C1Zero) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt u.1.extend (u.1.derivMap 1 ⟨x, Set.Ioo_subset_Icc_self hx⟩) x :=
  (hasDerivWithinAt_extend_Icc01 u ⟨x, Set.Ioo_subset_Icc_self hx⟩).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Equivalence between `ν u > 0` near `0` and `0 < ν.toReal * u'(0)` for simple-zero maps. -/
theorem mem_nodalClass_iff_deriv_pos {ν : Sign} {n : ℕ} {u : C1Zero} :
    u ∈ nodalClass ν n ↔
      0 < n ∧
        (∀ x : Set.Icc (0 : ℝ) 1, u.1 x = 0 → u.1.derivMap 1 x ≠ 0) ∧
        ({x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
          u.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}).ncard = n - 1 ∧
        0 < ν.toReal * u.1.derivMap 1 ⟨0, by norm_num⟩ := by
  rw [mem_nodalClass_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hsimp ↦ and_congr_right fun _ ↦ ?_
  have hd0 : HasDerivWithinAt (fun t ↦ ν.toReal * u.1.extend t)
      (ν.toReal * u.1.derivMap 1 ⟨0, by norm_num⟩) (Set.Icc 0 1) 0 :=
    (hasDerivWithinAt_extend_Icc01 u ⟨0, by norm_num⟩).const_mul ν.toReal
  have h0val : ν.toReal * u.1.extend 0 = 0 := by
    rw [ContDiffIcc.extend_of_mem _ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1), Set.Icc.mk_zero,
      u.zero_left, mul_zero]
  have hne : u.1.derivMap 1 ⟨0, by norm_num⟩ ≠ 0 := hsimp _ u.zero_left
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd0
  constructor
  · rintro ⟨δ, hδ, hpos⟩
    rcases le_or_gt (ν.toReal * u.1.derivMap 1 ⟨0, by norm_num⟩) 0 with hle | hgt
    · have hne' : ν.toReal * u.1.derivMap 1 ⟨0, by norm_num⟩ ≠ 0 :=
        mul_ne_zero ν.toReal_ne_zero hne
      have hlt : ν.toReal * u.1.derivMap 1 ⟨0, by norm_num⟩ < 0 := lt_of_le_of_ne hle hne'
      have hev1 : ∀ᶠ t in 𝓝[(Set.Icc (0 : ℝ) 1 \ {0})] 0,
          slope (fun s ↦ ν.toReal * u.1.extend s) 0 t < 0 :=
        hslope.eventually (gt_mem_nhds hlt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
      obtain ⟨r, hr, hball⟩ := hev1
      let t := min (r / 2) (min (δ / 2) (1 / 2))
      have ht_pos : 0 < t := lt_min (half_pos hr) (lt_min (half_pos hδ) (by norm_num))
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ht_pos.le, ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)⟩
      have ht_iδ : t ∈ Set.Ioo (0 : ℝ) δ :=
        ⟨ht_pos, ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)⟩
      have ht_dist : dist t 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      have ht1 := hball ht_dist ⟨ht_icc, ht_pos.ne'⟩
      have hval_pos := hpos t ht_iδ ht_icc
      rw [slope_def_field, h0val, sub_zero, sub_zero, div_lt_iff₀ ht_pos, zero_mul,
        ContDiffIcc.extend_of_mem _ ht_icc] at ht1
      linarith
    · exact hgt
  · intro hgt
    have hev1 : ∀ᶠ t in 𝓝[(Set.Icc (0 : ℝ) 1 \ {0})] 0,
        0 < slope (fun s ↦ ν.toReal * u.1.extend s) 0 t :=
      hslope.eventually (lt_mem_nhds hgt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
    obtain ⟨r, hr, hball⟩ := hev1
    refine ⟨min r 1, lt_min hr zero_lt_one, fun x hx hx_icc ↦ ?_⟩
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 \ {0} := ⟨hx_icc, hx.1.ne'⟩
    have hx_dist : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le (min_le_left _ _)
    have hsl := hball hx_dist hx_mem
    rw [slope_def_field, h0val, sub_zero, sub_zero, lt_div_iff₀ hx.1, zero_mul,
      ContDiffIcc.extend_of_mem _ hx_icc] at hsl
    exact hsl

/-- A `C^1_0[0,1]` function whose zeros on `[0,1]` are all simple has finitely many zeros
in `[0,1]`. -/
theorem finite_zeros_of_simple {u : C1Zero}
    (hsimp : ∀ x : Set.Icc (0 : ℝ) 1, u.1 x = 0 → u.1.derivMap 1 x ≠ 0) :
    {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, u.1 ⟨x, hx⟩ = 0}.Finite := by
  let Z : Set ℝ := {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, u.1 ⟨x, hx⟩ = 0}
  have hcover : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∃ U ∈ 𝓝 x, Set.Finite (Z ∩ U) := by
    intro x hx
    by_cases hzx : u.1 ⟨x, hx⟩ = 0
    · have hne : u.1.derivMap 1 ⟨x, hx⟩ ≠ 0 := hsimp ⟨x, hx⟩ hzx
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_extend_Icc01 u ⟨x, hx⟩)
      have hev : ∀ᶠ y in 𝓝[(Set.Icc (0 : ℝ) 1 \ {x})] x,
          slope u.1.extend x y ≠ 0 :=
        hslope.eventually (isOpen_ne.mem_nhds hne)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, (Set.finite_singleton x).subset ?_⟩
      rintro y ⟨⟨hy, hyz⟩, hyb⟩
      rw [Set.mem_singleton_iff]
      by_contra hne_yx
      have hsl := hball (Metric.mem_ball.mp hyb) ⟨hy, hne_yx⟩
      rw [slope_def_field, ContDiffIcc.extend_of_mem _ hy,
        ContDiffIcc.extend_of_mem _ hx, hyz, hzx, sub_zero, zero_div] at hsl
      exact hsl rfl
    · have hcont : ContinuousAt (fun y : ℝ ↦ u.1.extend y) x := u.1.continuous_extend.continuousAt
      have hne : u.1.extend x ≠ 0 := by rwa [ContDiffIcc.extend_of_mem _ hx]
      have hev : ∀ᶠ y in 𝓝 x, u.1.extend y ≠ 0 := hcont.eventually (isOpen_ne.mem_nhds hne)
      rw [eventually_nhds_iff] at hev
      obtain ⟨U, hU_sub, hU_open, hxU⟩ := hev
      refine ⟨U, hU_open.mem_nhds hxU, Set.finite_empty.subset ?_⟩
      rintro y ⟨⟨hy, hyz⟩, hyU⟩
      exact hU_sub y hyU (by rw [ContDiffIcc.extend_of_mem _ hy, hyz])
  choose U hU_nhds hU_fin using fun (x : Set.Icc (0 : ℝ) 1) ↦ hcover x.1 x.2
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ ⋃ x : Set.Icc (0 : ℝ) 1, interior (U x) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.mpr (hU_nhds ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun x ↦ interior (U x))
    (fun _ ↦ isOpen_interior) hsub
  refine (s.finite_toSet.biUnion fun x _ ↦ hU_fin x).subset ?_
  intro y hy
  have hy_icc : y ∈ Set.Icc (0 : ℝ) 1 := hy.1
  obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs hy_icc)
  exact Set.mem_iUnion₂.mpr ⟨x, hxs, hy, interior_subset hyx⟩

private lemma mul_sub_ge_of_deriv_ge_on_Icc {v : C1Zero} {s a b m : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hd : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), t ∈ Set.Icc a b → m ≤ s * v.1.derivMap 1 ⟨t, ht⟩) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      m * (y - x) ≤ s * v.1.extend y - s * v.1.extend x := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun t ↦ s * v.1.extend t
    have hcc : ContinuousOn g (Set.Icc x y) :=
      (continuous_const.mul v.1.continuous_extend).continuousOn
    have hdrv : ∀ t (ht : t ∈ Set.Ioo x y),
        HasDerivAt g (s * v.1.derivMap 1 ⟨t, ⟨ha.trans (hx.1.trans ht.1.le),
          (ht.2.le.trans hy.2).trans hb⟩⟩) t := fun t ht ↦
      (hasDerivAt_extend_of_mem_Ioo01 v ⟨ha.trans_lt (hx.1.trans_lt ht.1),
        (ht.2.trans_le hy.2).trans_le hb⟩).const_mul s
    have hdrv' : ∀ t ∈ Set.Ioo x y, HasDerivAt g (deriv g t) t := fun t ht ↦
      (hdrv t ht).differentiableAt.hasDerivAt
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt hcc hdrv'
    have hc_icc : c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ha.trans (hx.1.trans hc.1.le), (hc.2.le.trans hy.2).trans hb⟩
    have hceq : deriv g c = s * v.1.derivMap 1 ⟨c, hc_icc⟩ := (hdrv c hc).deriv
    have hcm : m ≤ deriv g c := by
      rw [hceq]
      exact hd c hc_icc ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    rw [hce, le_div_iff₀ (sub_pos.mpr hlt)] at hcm
    exact hcm

/-- Every nodal class $S^\nu_n$ is open in $E = C^1_0[0,1]$ (`main.tex:271`). -/
theorem isOpen_nodalClass (ν : Sign) (n : ℕ) : IsOpen (nodalClass ν n) := by
  rw [Metric.isOpen_iff]
  intro u hu
  rcases mem_nodalClass_iff_deriv_pos.mp hu with ⟨hn, hsimp, hncard, hν0⟩
  let Z : Set ℝ := {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, u.1 ⟨x, hx⟩ = 0}
  have hZ_fin : Z.Finite := finite_zeros_of_simple hsimp
  have h0Z : (0 : ℝ) ∈ Z := ⟨by norm_num, u.zero_left⟩
  have h1Z : (1 : ℝ) ∈ Z := ⟨by norm_num, u.zero_right⟩
  let Zf := hZ_fin.toFinset
  have hZf_ne : Zf.Nonempty := ⟨0, hZ_fin.mem_toFinset.mpr h0Z⟩
  let m : ℝ := (Zf.inf' hZf_ne fun z ↦
    if hz : z ∈ Z then |u.1.derivMap 1 ⟨z, hz.1⟩| else 1) / 2
  have hm_pos : 0 < m := by
    apply half_pos
    rw [Finset.lt_inf'_iff]
    intro z hz
    have hzZ : z ∈ Z := hZ_fin.mem_toFinset.mp hz
    rw [dite_eq_left_of_eq_true (eq_true hzZ)]
    exact abs_pos.mpr (hsimp _ hzZ.2)
  have hm_le : ∀ z (hz : z ∈ Z), 2 * m ≤ |u.1.derivMap 1 ⟨z, hz.1⟩| := by
    intro z hz
    have hinf : Zf.inf' hZf_ne (fun w ↦ if hw : w ∈ Z then |u.1.derivMap 1 ⟨w, hw.1⟩| else 1) ≤
        if hz' : z ∈ Z then |u.1.derivMap 1 ⟨z, hz'.1⟩| else 1 :=
      Finset.inf'_le _ (hZ_fin.mem_toFinset.mpr hz)
    rw [dite_eq_left_of_eq_true (eq_true hz)] at hinf
    dsimp [m]
    linarith
  have hsep : ∃ r1 > 0, r1 < 1 / 2 ∧
      ∀ z₁ ∈ Zf, ∀ z₂ ∈ Zf, z₁ ≠ z₂ → 2 * r1 < |z₁ - z₂| := by
    let P := (Zf ×ˢ Zf).filter fun p ↦ p.1 ≠ p.2
    have hP_ne : P.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hZ_fin.mem_toFinset.mpr h0Z, hZ_fin.mem_toFinset.mpr h1Z⟩,
        by norm_num⟩⟩
    let dmin := P.inf' hP_ne fun p ↦ |p.1 - p.2|
    have hdmin_pos : 0 < dmin := by
      change 0 < P.inf' hP_ne _
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    refine ⟨min (dmin / 4) (1 / 4), lt_min (by positivity) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
    have hmem : (z₁, z₂) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩
    have hle : dmin ≤ |z₁ - z₂| := Finset.inf'_le (fun p ↦ |p.1 - p.2|) hmem
    have hr_le : min (dmin / 4) (1 / 4) ≤ dmin / 4 := min_le_left _ _
    linarith
  obtain ⟨r1, hr1_pos, hr1_half, hr1_sep⟩ := hsep
  have hcont_deriv : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ u.1.derivMap 1 t) :=
    (u.1.derivMap 1).continuous
  have hr2_ex : ∃ r2 > 0, ∀ z ∈ Zf, ∀ x : Set.Icc (0 : ℝ) 1,
      |x.1 - z| ≤ r2 → ∀ hz : z ∈ Z,
        |u.1.derivMap 1 x - u.1.derivMap 1 ⟨z, hz.1⟩| < m := by
    have hpt : ∀ z : Zf, ∃ r > 0, ∀ x : Set.Icc (0 : ℝ) 1,
        |x.1 - z.1| ≤ r → ∀ hz : z.1 ∈ Z,
          |u.1.derivMap 1 x - u.1.derivMap 1 ⟨z.1, hz.1⟩| < m := by
      intro z
      have hzZ : z.1 ∈ Z := hZ_fin.mem_toFinset.mp z.2
      have hc := hcont_deriv.continuousAt (x := ⟨z.1, hzZ.1⟩)
      rw [Metric.continuousAt_iff] at hc
      obtain ⟨δ, hδ, hball⟩ := hc m hm_pos
      refine ⟨δ / 2, half_pos hδ, fun x hx_le hz' ↦ ?_⟩
      have hdist : dist x ⟨z.1, hz'.1⟩ < δ := by
        change |x.1 - z.1| < δ
        linarith
      simpa [Real.dist_eq] using hball hdist
    choose rz hrz_pos hrz using hpt
    have hZfa_ne : Zf.attach.Nonempty :=
      ⟨⟨0, hZ_fin.mem_toFinset.mpr h0Z⟩, Finset.mem_attach _ _⟩
    refine ⟨Zf.attach.inf' hZfa_ne rz,
      by rw [gt_iff_lt, Finset.lt_inf'_iff]; exact fun z _ ↦ hrz_pos z, ?_⟩
    · intro z hz x hx_le hz'
      have hle : Zf.attach.inf' hZfa_ne rz ≤ rz ⟨z, hz⟩ :=
        Finset.inf'_le rz (Finset.mem_attach _ ⟨z, hz⟩)
      exact hrz ⟨z, hz⟩ x (hx_le.trans hle) hz'
  obtain ⟨r2, hr2_pos, hr2_bound⟩ := hr2_ex
  let r := min r1 r2
  have hr_pos : 0 < r := lt_min hr1_pos hr2_pos
  have hr_half : r < 1 / 2 := (min_le_left _ _).trans_lt hr1_half
  have hr_sep : ∀ z₁ ∈ Zf, ∀ z₂ ∈ Zf, z₁ ≠ z₂ → 2 * r < |z₁ - z₂| := fun z₁ hz₁ z₂ hz₂ hne ↦
    lt_of_le_of_lt (by linarith [min_le_left r1 r2]) (hr1_sep z₁ hz₁ z₂ hz₂ hne)
  have hr_deriv : ∀ z ∈ Zf, ∀ x : Set.Icc (0 : ℝ) 1, |x.1 - z| ≤ r → ∀ hz : z ∈ Z,
      |u.1.derivMap 1 x - u.1.derivMap 1 ⟨z, hz.1⟩| < m :=
    fun z hz x hx hz' ↦ hr2_bound z hz x (hx.trans (min_le_right _ _)) hz'
  let K : Set ℝ := Set.Icc 0 1 \ ⋃ z ∈ Zf, Set.Ioo (z - r) (z + r)
  have hK_comp : IsCompact K := isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)
  have hc_ex : ∃ c > 0, ∀ x ∈ K, c ≤ |u.1.extend x| := by
    by_cases hK_ne : K.Nonempty
    · have hcont_abs : ContinuousOn (fun x : ℝ ↦ |u.1.extend x|) K :=
        u.1.continuous_extend.abs.continuousOn
      obtain ⟨x0, hx0K, hx0_min⟩ := hK_comp.exists_isMinOn hK_ne hcont_abs
      refine ⟨|u.1.extend x0|, ?_, fun x hx ↦ hx0_min hx⟩
      refine abs_pos.mpr fun heq ↦ ?_
      have hx0_icc : x0 ∈ Set.Icc (0 : ℝ) 1 := hx0K.1
      rw [ContDiffIcc.extend_of_mem _ hx0_icc] at heq
      have hx0Z : x0 ∈ Zf := hZ_fin.mem_toFinset.mpr ⟨hx0_icc, heq⟩
      exact hx0K.2 (Set.mem_biUnion hx0Z ⟨by linarith, by linarith⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      exact ⟨1, zero_lt_one, fun x hx ↦ by rw [hK_ne] at hx; exact False.elim hx⟩
  obtain ⟨c, hc_pos, hc_bound⟩ := hc_ex
  let ε := min (m / 2) (min (c / 2) (m * r / 2))
  have hε_pos : 0 < ε := lt_min (half_pos hm_pos) (lt_min (half_pos hc_pos) (by positivity))
  refine ⟨ε, hε_pos, fun v hv ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hv
  have hv_val : ∀ x : Set.Icc (0 : ℝ) 1, |v.1 x - u.1 x| < ε := fun x ↦ by
    have h1 : |v.1 x - u.1 x| = |(v - u).1 x| := rfl
    exact h1 ▸ (C1Zero.abs_apply_le_norm (v - u) x).trans_lt hv
  have hv_der : ∀ x : Set.Icc (0 : ℝ) 1, |v.1.derivMap 1 x - u.1.derivMap 1 x| < ε := fun x ↦ by
    have h1 : |v.1.derivMap 1 x - u.1.derivMap 1 x| = |(v - u).1.derivMap 1 x| := by
      change |v.1.derivMap 1 x - u.1.derivMap 1 x| =
        |(v.1 - u.1).derivMap 1 x|
      congr 1
      rw [← ContDiffIcc.derivMapCLM_apply, ← ContDiffIcc.derivMapCLM_apply,
        ← ContDiffIcc.derivMapCLM_apply, map_sub, ContinuousMap.sub_apply]
    exact h1 ▸ (C1Zero.abs_derivMap_le_norm (v - u) x).trans_lt hv
  have hε_m : ε ≤ m / 2 := min_le_left _ _
  have hε_c : ε ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_mr : ε ≤ m * r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsign_box : ∀ z (hz : z ∈ Zf), ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), |t - z| ≤ r → m ≤ s * u.1.derivMap 1 ⟨t, ht⟩) ∧
      (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), |t - z| ≤ r → m / 2 < s * v.1.derivMap 1 ⟨t, ht⟩) := by
    intro z hz
    have hzZ : z ∈ Z := hZ_fin.mem_toFinset.mp hz
    let s : ℝ := if 0 ≤ u.1.derivMap 1 ⟨z, hzZ.1⟩ then 1 else -1
    have hs_pm : s = 1 ∨ s = -1 := by by_cases h : 0 ≤ u.1.derivMap 1 ⟨z, hzZ.1⟩ <;> simp [s, h]
    have hs_eq : s * u.1.derivMap 1 ⟨z, hzZ.1⟩ = |u.1.derivMap 1 ⟨z, hzZ.1⟩| := by
      by_cases h : 0 ≤ u.1.derivMap 1 ⟨z, hzZ.1⟩
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (lt_of_not_ge h)]
    refine ⟨s, hs_pm, ?_, ?_⟩
    · intro t ht htz
      have hd1 := hr_deriv z hz ⟨t, ht⟩ htz hzZ
      have hd2 := hm_le z hzZ
      have hmul : s * (u.1.derivMap 1 ⟨t, ht⟩ - u.1.derivMap 1 ⟨z, hzZ.1⟩) ≥ -m := by
        rcases hs_pm with hs1 | hs1 <;> rw [hs1] <;> linarith [abs_lt.mp hd1]
      linarith
    · intro t ht htz
      have hd1 := hr_deriv z hz ⟨t, ht⟩ htz hzZ
      have hd2 := hm_le z hzZ
      have hd3 := hv_der ⟨t, ht⟩
      have hmul1 : s * (u.1.derivMap 1 ⟨t, ht⟩ - u.1.derivMap 1 ⟨z, hzZ.1⟩) > -m := by
        rcases hs_pm with hs1 | hs1 <;> rw [hs1] <;> linarith [abs_lt.mp hd1]
      have hmul2 : s * (v.1.derivMap 1 ⟨t, ht⟩ - u.1.derivMap 1 ⟨t, ht⟩) > -ε := by
        rcases hs_pm with hs1 | hs1 <;> rw [hs1] <;> linarith [abs_lt.mp hd3]
      linarith
  have hno_K : ∀ x ∈ K, v.1.extend x ≠ 0 := by
    intro x hxK hvx0
    have hc_x := hc_bound x hxK
    have hv_x := hv_val ⟨x, hxK.1⟩
    rw [ContDiffIcc.extend_of_mem _ hxK.1] at hvx0 hc_x
    rw [hvx0, zero_sub, abs_neg] at hv_x
    linarith
  have hv_simp : ∀ x : Set.Icc (0 : ℝ) 1, v.1 x = 0 → v.1.derivMap 1 x ≠ 0 := by
    intro x hvx0
    by_cases hxK : x.1 ∈ K
    · exact absurd (by rwa [ContDiffIcc.extend_of_mem _ x.2]) (hno_K x.1 hxK)
    · have hmem : x.1 ∈ ⋃ z ∈ Zf, Set.Ioo (z - r) (z + r) := by
        by_contra hnot
        exact hxK ⟨x.2, hnot⟩
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨s, _, _, hvs⟩ := hsign_box z hz
      have htz : |x.1 - z| ≤ r := abs_le.mpr ⟨by linarith [hxz.1], by linarith [hxz.2]⟩
      have hpos := hvs x.1 x.2 htz
      intro hdv0
      rw [hdv0, mul_zero] at hpos
      linarith
  have hv_ν : 0 < ν.toReal * v.1.derivMap 1 ⟨0, by norm_num⟩ := by
    obtain ⟨s, hs_pm, hus, hvs⟩ := hsign_box 0 (hZ_fin.mem_toFinset.mpr h0Z)
    have h0_le : |(0 : ℝ) - 0| ≤ r := by simpa using hr_pos.le
    have hu0 := hus 0 (by norm_num) h0_le
    have hv0 := hvs 0 (by norm_num) h0_le
    have hsame : 0 < s * ν.toReal := by
      have hmul := mul_pos (by linarith : 0 < s * u.1.derivMap 1 ⟨0, by norm_num⟩) hν0
      have heq : (s * u.1.derivMap 1 ⟨0, by norm_num⟩) *
          (ν.toReal * u.1.derivMap 1 ⟨0, by norm_num⟩) =
          (s * ν.toReal) * (u.1.derivMap 1 ⟨0, by norm_num⟩) ^ 2 := by ring
      rw [heq] at hmul
      exact pos_of_mul_pos_left hmul (sq_nonneg _)
    have heq : s * ν.toReal = 1 := by
      rcases hs_pm with rfl | rfl <;> cases ν <;> linarith [Sign.toReal_pos, Sign.toReal_neg]
    have hmul' : (s * ν.toReal) * (ν.toReal * v.1.derivMap 1 ⟨0, by norm_num⟩) =
        s * v.1.derivMap 1 ⟨0, by norm_num⟩ := by
      calc (s * ν.toReal) * (ν.toReal * v.1.derivMap 1 ⟨0, by norm_num⟩)
          = s * (ν.toReal * ν.toReal) * v.1.derivMap 1 ⟨0, by norm_num⟩ := by ring
        _ = s * v.1.derivMap 1 ⟨0, by norm_num⟩ := by rw [Sign.toReal_mul_self, mul_one]
    rw [heq, one_mul] at hmul'
    linarith
  have huniq_int : ∀ z ∈ Zf, z ∈ Set.Ioo (0 : ℝ) 1 →
      ∃! x, x ∈ Set.Ioo (z - r) (z + r) ∧
        ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, v.1 ⟨x, hx⟩ = 0 := by
    intro z hz hz_ioo
    have h0_sep := hr_sep z hz 0 (hZ_fin.mem_toFinset.mpr h0Z) hz_ioo.1.ne'
    have h1_sep := hr_sep z hz 1 (hZ_fin.mem_toFinset.mpr h1Z) hz_ioo.2.ne
    rw [sub_zero, abs_of_pos hz_ioo.1] at h0_sep
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hz_ioo.2)] at h1_sep
    have ha0 : 0 ≤ z - r := by linarith
    have hb1 : z + r ≤ 1 := by linarith
    obtain ⟨s, hs_pm, hus, hvs⟩ := hsign_box z hz
    have hzZ := hZ_fin.mem_toFinset.mp hz
    have hus_icc : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), t ∈ Set.Icc (z - r) (z + r) →
        m ≤ s * u.1.derivMap 1 ⟨t, ht⟩ := fun t ht htb ↦
      hus t ht (abs_le.mpr ⟨by linarith [htb.1], by linarith [htb.2]⟩)
    have hvs_icc : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), t ∈ Set.Icc (z - r) (z + r) →
        m / 2 ≤ s * v.1.derivMap 1 ⟨t, ht⟩ := fun t ht htb ↦
      (hvs t ht (abs_le.mpr ⟨by linarith [htb.1], by linarith [htb.2]⟩)).le
    have hu_pos_r : m * r ≤ s * u.1.extend (z + r) := by
      have h := mul_sub_ge_of_deriv_ge_on_Icc ha0 hb1 hus_icc z
        ⟨by linarith, by linarith⟩ (z + r) ⟨by linarith, le_rfl⟩ (by linarith)
      rw [ContDiffIcc.extend_of_mem _ hzZ.1, hzZ.2, mul_zero, sub_zero] at h
      linarith
    have hu_neg_l : s * u.1.extend (z - r) ≤ -(m * r) := by
      have h := mul_sub_ge_of_deriv_ge_on_Icc ha0 hb1 hus_icc (z - r)
        ⟨le_rfl, by linarith⟩ z ⟨by linarith, by linarith⟩ (by linarith)
      rw [ContDiffIcc.extend_of_mem _ hzZ.1, hzZ.2, mul_zero, zero_sub] at h
      linarith
    have hleft_icc : z - r ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, by linarith⟩
    have hright_icc : z + r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb1⟩
    have hv_neg_l : s * v.1.extend (z - r) < 0 := by
      have hd := hv_val ⟨z - r, hleft_icc⟩
      rw [← ContDiffIcc.extend_of_mem _ hleft_icc, ← ContDiffIcc.extend_of_mem _ hleft_icc] at hd
      have hdiff : s * (v.1.extend (z - r) - u.1.extend (z - r)) < ε := by
        rcases hs_pm with hs1 | hs1 <;> rw [hs1] <;> linarith [abs_lt.mp hd]
      linarith
    have hv_pos_r : 0 < s * v.1.extend (z + r) := by
      have hd := hv_val ⟨z + r, hright_icc⟩
      rw [← ContDiffIcc.extend_of_mem _ hright_icc, ← ContDiffIcc.extend_of_mem _ hright_icc] at hd
      have hdiff : s * (u.1.extend (z + r) - v.1.extend (z + r)) < ε := by
        rcases hs_pm with hs1 | hs1 <;> rw [hs1] <;> linarith [abs_lt.mp hd]
      linarith
    have hcont_sv : ContinuousOn (fun t ↦ s * v.1.extend t) (Set.Icc (z - r) (z + r)) :=
      (continuous_const.mul v.1.continuous_extend).continuousOn
    have hivt := intermediate_value_Icc (by linarith : z - r ≤ z + r) hcont_sv
      ⟨hv_neg_l.le, hv_pos_r.le⟩
    obtain ⟨x, hx_icc, hx_eq⟩ := hivt
    have hx_ne_l : x ≠ z - r := by rintro rfl; linarith
    have hx_ne_r : x ≠ z + r := by rintro rfl; linarith
    have hx_ioo : x ∈ Set.Ioo (z - r) (z + r) :=
      ⟨lt_of_le_of_ne hx_icc.1 hx_ne_l.symm, lt_of_le_of_ne hx_icc.2 hx_ne_r⟩
    have hx_icc01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hx_icc.1, hx_icc.2.trans hb1⟩
    have hvx0 : v.1 ⟨x, hx_icc01⟩ = 0 := by
      have hsne : s ≠ 0 := by rcases hs_pm with hs1 | hs1 <;> rw [hs1] <;> norm_num
      have hx_eq' : s * v.1.extend x = 0 := hx_eq
      rw [ContDiffIcc.extend_of_mem _ hx_icc01] at hx_eq'
      exact (mul_eq_zero.mp hx_eq').resolve_left hsne
    refine ⟨x, ⟨hx_ioo, hx_icc01, hvx0⟩, fun y ⟨hy_ioo, hy_icc, hvy0⟩ ↦ ?_⟩
    by_contra hne_yx
    rcases lt_or_gt_of_ne hne_yx with hlt | hgt
    · have h := mul_sub_ge_of_deriv_ge_on_Icc ha0 hb1 hvs_icc y (Set.Ioo_subset_Icc_self hy_ioo)
        x hx_icc hlt.le
      rw [ContDiffIcc.extend_of_mem _ hx_icc01, ContDiffIcc.extend_of_mem _ hy_icc,
        hvx0, hvy0] at h
      simp only [mul_zero, sub_zero] at h
      linarith [mul_pos (half_pos hm_pos) (sub_pos.mpr hlt)]
    · have h := mul_sub_ge_of_deriv_ge_on_Icc ha0 hb1 hvs_icc x hx_icc y
        (Set.Ioo_subset_Icc_self hy_ioo) hgt.le
      rw [ContDiffIcc.extend_of_mem _ hx_icc01, ContDiffIcc.extend_of_mem _ hy_icc,
        hvx0, hvy0] at h
      simp only [mul_zero, sub_zero] at h
      linarith [mul_pos (half_pos hm_pos) (sub_pos.mpr hgt)]
  have hno_left : ∀ x ∈ Set.Ioo (0 : ℝ) r, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, v.1 ⟨x, hx⟩ ≠ 0 := by
    intro x hx hx_icc hvx0
    obtain ⟨s, _, _, hvs⟩ := hsign_box 0 (hZ_fin.mem_toFinset.mpr h0Z)
    have hvs_icc : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), t ∈ Set.Icc (0 : ℝ) (min r 1) →
        m / 2 ≤ s * v.1.derivMap 1 ⟨t, ht⟩ := fun t ht htb ↦
      (hvs t ht (abs_le.mpr ⟨by linarith [htb.1], by linarith [htb.2, min_le_left r 1]⟩)).le
    have h := mul_sub_ge_of_deriv_ge_on_Icc le_rfl (min_le_right r 1) hvs_icc 0
      ⟨le_rfl, le_min hr_pos.le zero_le_one⟩ x ⟨hx.1.le, le_min hx.2.le hx_icc.2⟩ hx.1.le
    rw [ContDiffIcc.extend_of_mem _ hx_icc,
      ContDiffIcc.extend_of_mem _ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1), Set.Icc.mk_zero,
      v.zero_left, hvx0] at h
    simp only [mul_zero, sub_zero] at h
    linarith [mul_pos (half_pos hm_pos) hx.1]
  have hno_right : ∀ x ∈ Set.Ioo (1 - r) 1, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, v.1 ⟨x, hx⟩ ≠ 0 := by
    intro x hx hx_icc hvx0
    obtain ⟨s, _, _, hvs⟩ := hsign_box 1 (hZ_fin.mem_toFinset.mpr h1Z)
    have hvs_icc : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), t ∈ Set.Icc (max 0 (1 - r)) 1 →
        m / 2 ≤ s * v.1.derivMap 1 ⟨t, ht⟩ := fun t ht htb ↦
      (hvs t ht (abs_le.mpr ⟨by linarith [htb.1, le_max_right (0 : ℝ) (1 - r)],
        by linarith [htb.2]⟩)).le
    have h := mul_sub_ge_of_deriv_ge_on_Icc (le_max_left 0 (1 - r)) le_rfl hvs_icc x
      ⟨max_le hx_icc.1 hx.1.le, hx.2.le⟩ 1
      ⟨max_le zero_le_one (by linarith [hr_pos]), le_rfl⟩ hx.2.le
    rw [ContDiffIcc.extend_of_mem _ hx_icc,
      ContDiffIcc.extend_of_mem _ (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1), Set.Icc.mk_one,
      v.zero_right, hvx0] at h
    simp only [mul_zero, sub_zero] at h
    linarith [mul_pos (half_pos hm_pos) (sub_pos.mpr hx.2)]
  let Zu : Set ℝ := {z : ℝ | ∃ hz : z ∈ Set.Ioo (0 : ℝ) 1,
    u.1 ⟨z, Set.Ioo_subset_Icc_self hz⟩ = 0}
  let Zv : Set ℝ := {x : ℝ | ∃ hx : x ∈ Set.Ioo (0 : ℝ) 1,
    v.1 ⟨x, Set.Ioo_subset_Icc_self hx⟩ = 0}
  have hv_card : Zv.ncard = n - 1 := by
    rw [← hncard]
    symm
    refine Set.ncard_congr (fun z hz ↦
      Classical.choose (huniq_int z (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz.1, hz.2⟩)
        hz.1).exists) ?_ ?_ ?_
    · intro z hz
      have hspec := Classical.choose_spec (huniq_int z
        (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz.1, hz.2⟩) hz.1).exists
      have h0_sep := hr_sep z (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz.1, hz.2⟩)
        0 (hZ_fin.mem_toFinset.mpr h0Z) hz.1.1.ne'
      have h1_sep := hr_sep z (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz.1, hz.2⟩)
        1 (hZ_fin.mem_toFinset.mpr h1Z) hz.1.2.ne
      rw [sub_zero, abs_of_pos hz.1.1] at h0_sep
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hz.1.2)] at h1_sep
      have hx_ioo : Classical.choose _ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩
      exact ⟨hx_ioo, hspec.2.2⟩
    · intro z₁ z₂ hz₁ hz₂ heq
      have hs1 := Classical.choose_spec (huniq_int z₁
        (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz₁.1, hz₁.2⟩) hz₁.1).exists
      have hs2 := Classical.choose_spec (huniq_int z₂
        (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz₂.1, hz₂.2⟩) hz₂.1).exists
      by_contra hne
      have hsep12 := hr_sep z₁ (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz₁.1, hz₁.2⟩)
        z₂ (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz₂.1, hz₂.2⟩) hne
      rw [heq] at hs1
      let x1 := Classical.choose (huniq_int z₁
        (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz₁.1, hz₁.2⟩) hz₁.1).exists
      let x2 := Classical.choose (huniq_int z₂
        (hZ_fin.mem_toFinset.mpr ⟨Set.Ioo_subset_Icc_self hz₂.1, hz₂.2⟩) hz₂.1).exists
      change x1 = x2 at heq
      have h1 : |x1 - z₁| < r := abs_lt.mpr ⟨by linarith [hs1.1.1], by linarith [hs1.1.2]⟩
      have h2 : |x2 - z₂| < r := abs_lt.mpr ⟨by linarith [hs2.1.1], by linarith [hs2.1.2]⟩
      have htri : |z₁ - z₂| ≤ |x1 - z₁| + |x2 - z₂| := by
        calc |z₁ - z₂|
            ≤ |z₁ - x1| + |x1 - z₂| := abs_sub_le _ _ _
          _ = |x1 - z₁| + |x2 - z₂| := by rw [abs_sub_comm z₁ x1, heq]
      linarith
    · intro x hx
      have hxK : x ∉ K := fun hxK ↦ hno_K x hxK (by
        rw [ContDiffIcc.extend_of_mem _ (Set.Ioo_subset_Icc_self hx.1)]
        exact hx.2)
      have hmem : x ∈ ⋃ z ∈ Zf, Set.Ioo (z - r) (z + r) := by
        by_contra hnot
        exact hxK ⟨Set.Ioo_subset_Icc_self hx.1, hnot⟩
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hmem
      have hzZ := hZ_fin.mem_toFinset.mp hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact hno_left x ⟨hx.1.1, by linarith [hxz.2]⟩ (Set.Ioo_subset_Icc_self hx.1) hx.2
      have hz1 : z ≠ 1 := by
        rintro rfl
        exact hno_right x ⟨by linarith [hxz.1], hx.1.2⟩ (Set.Ioo_subset_Icc_self hx.1) hx.2
      have hz_ioo : z ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hzZ.1.1 hz0.symm, lt_of_le_of_ne hzZ.1.2 hz1⟩
      refine ⟨z, ⟨hz_ioo, hzZ.2⟩, ?_⟩
      exact (huniq_int z hz hz_ioo).unique
        (Classical.choose_spec (huniq_int z hz hz_ioo).exists)
        ⟨hxz, Set.Ioo_subset_Icc_self hx.1, hx.2⟩
  exact mem_nodalClass_iff_deriv_pos.mpr ⟨hn, hv_simp, hv_card, hv_ν⟩

end Papers.arxiv_1411_6182
