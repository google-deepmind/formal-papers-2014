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

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Quantitative Deformation Lemmas and Mountain Pass Type Theorem

This module formalizes Section 2 and the repaired Section 3 of Liang Ding, Fode Zhang, and Shiqing
Zhang, *New Quantitative Deformation Lemma and New Mountain Pass Theorem* (`arXiv:1402.4602`), in
standard Lean axioms:

- **Section 2 preliminaries**: the classical quantitative deformation lemma on real Hilbert spaces
  (`quantitative_deformation_lemma`) proved via global flows of locally Lipschitz, uniformly bounded
  vector fields (`ODE.boundedLipschitzFlow`); the Mountain Pass type theorem
  (`mountain_pass_type_theorem`) proved by deforming minimax paths in
  `TauCeti.originMountainPassPaths`; and a direct equivalence (`isPalaisSmaleAt_iff_def`)
  bridging `TauCeti.IsPalaisSmaleAt` to the sequence-convergence phrasing of the Palais--Smale
  condition at level `c`.
- **Section 3 repaired quantitative deformation theorem**: `new_quantitative_deformation_lemma` and
  its level-set specialization `new_quantitative_deformation_lemma_level` for `D = φ ⁻¹' {c}`. By
  flowing along the smooth-cutoff upward gradient flow `Φ₊` and time-reparameterizing via a
  continuous piecewise-linear profile `h (φ u)` vanishing outside `[c - 1.5ε, c + 1.5ε]` and on
  `[c - 0.5ε, c + 0.5ε]`, the deformation fixes `X \ (φ⁻¹([c - 2ε, c + 2ε]) \ D)` while pushing
  `φ⁻¹([c - ε, c - 0.6ε])` into `φ⁻¹([c + ε, ∞))` and `φ⁻¹([c + 0.6ε, c + ε])` into
  `φ⁻¹((-∞, c - ε])`.

## Main declarations

- `Papers.arxiv_1402_4602.quantitative_deformation_lemma`
- `Papers.arxiv_1402_4602.mountain_pass_type_theorem`
- `Papers.arxiv_1402_4602.isPalaisSmaleAt_iff_def`
- `Papers.arxiv_1402_4602.new_quantitative_deformation_lemma`
- `Papers.arxiv_1402_4602.new_quantitative_deformation_lemma_level`

## Source correspondence

Corresponds to `main.tex`:
- Section 2, Lemma 2.1 (`main.tex:116–130`): `quantitative_deformation_lemma`
- Section 2, Theorem 2.1 (`main.tex:133–152`): `mountain_pass_type_theorem`
- Section 2, Definition 2.1 (`main.tex:154–161`): `isPalaisSmaleAt_iff_def`
- Section 3, Theorem 3.1 (`main.tex:166–184`, repaired) and Remark 3.1 (`main.tex:256–261`):
  `new_quantitative_deformation_lemma`, `new_quantitative_deformation_lemma_level`

In Section 3 (Theorem 3.1, `main.tex:166–184`), the unguarded inclusion
`D ⊆ φ⁻¹([c - 0.5ε, c + ε])` overlaps `[c + 0.6ε, c + ε]`, which prevents `η` from fixing `D`
while lowering `φ⁻¹([c + 0.6ε, c + ε])` below `c - ε`, and zeroing the vector field on `D`
creates equilibrium obstructions for `D = φ⁻¹({c})`. Here `D` is restricted to
`φ⁻¹([c - 0.5ε, c + 0.5ε])` (which covers the intended level set `D = φ⁻¹({c})`) and the
deformation is realized via a time-reparameterized flow. See `README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1402_4602

/-! ### Private cutoffs, time reparameterization, and upward gradient flow -/

private noncomputable def cutoffChi (c ε r : ℝ) : ℝ :=
  max 0 (min 1 (7 - 4 * |r - c| / ε))

private lemma cutoffChi_nonneg (c ε r : ℝ) : 0 ≤ cutoffChi c ε r :=
  le_max_left 0 _

private lemma cutoffChi_le_one (c ε r : ℝ) : cutoffChi c ε r ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma cutoffChi_eq_one {c ε r : ℝ} (hε : 0 < ε) (hr : |r - c| ≤ (3 / 2 : ℝ) * ε) :
    cutoffChi c ε r = 1 := by
  have h4 : 4 * |r - c| / ε ≤ 6 := by
    rw [div_le_iff₀ hε]
    linarith
  have hmin : min 1 (7 - 4 * |r - c| / ε) = 1 := min_eq_left (by linarith)
  simp only [cutoffChi, hmin]
  norm_num

private lemma cutoffChi_eq_zero {c ε r : ℝ} (hε : 0 < ε) (hr : (7 / 4 : ℝ) * ε ≤ |r - c|) :
    cutoffChi c ε r = 0 := by
  have h4 : 7 ≤ 4 * |r - c| / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hle : min 1 (7 - 4 * |r - c| / ε) ≤ 0 := (min_le_right 1 _).trans (by linarith)
  exact max_eq_left hle

private lemma abs_max_const_sub_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  have h1 : max a x - max a y ≤ |x - y| := by
    rw [sub_le_iff_le_add']
    exact max_le (le_add_of_le_of_nonneg (le_max_left a y) (abs_nonneg _))
      (by linarith [le_max_right a y, le_abs_self (x - y)])
  have h2 : max a y - max a x ≤ |x - y| := by
    rw [sub_le_iff_le_add']
    exact max_le (le_add_of_le_of_nonneg (le_max_left a x) (abs_nonneg _))
      (by linarith [le_max_right a x, neg_le_abs (x - y)])
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma abs_min_const_sub_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  rcases le_total a y with hay | hya
  · rw [min_eq_left hay]
    have h1 : min a x - a ≤ |x - y| := (sub_nonpos.mpr (min_le_left a x)).trans (abs_nonneg _)
    have h2 : a - min a x ≤ |x - y| := by
      rcases le_total a x with hax | hxa
      · rw [min_eq_left hax, sub_self]; exact abs_nonneg _
      · rw [min_eq_right hxa]; linarith [neg_le_abs (x - y)]
    exact abs_le.mpr ⟨by linarith, h1⟩
  · rw [min_eq_right hya]
    have h1 : min a x - y ≤ |x - y| := by linarith [min_le_right a x, le_abs_self (x - y)]
    have h2 : y - min a x ≤ |x - y| := by
      rcases le_total a x with hax | hxa
      · rw [min_eq_left hax]; exact (sub_nonpos.mpr hya).trans (abs_nonneg _)
      · rw [min_eq_right hxa]; linarith [neg_le_abs (x - y)]
    exact abs_le.mpr ⟨by linarith, h1⟩

private lemma lipschitzWith_cutoffChi (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨4 / ε, by positivity⟩ (cutoffChi c ε) := by
  refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |cutoffChi c ε r₁ - cutoffChi c ε r₂| ≤ (4 / ε) * |r₁ - r₂|
  have h1 : |cutoffChi c ε r₁ - cutoffChi c ε r₂| ≤
      |(7 - 4 * |r₁ - c| / ε) - (7 - 4 * |r₂ - c| / ε)| :=
    (abs_max_const_sub_le 0 _ _).trans (abs_min_const_sub_le 1 _ _)
  have h2 : |(7 - 4 * |r₁ - c| / ε) - (7 - 4 * |r₂ - c| / ε)| =
      (4 / ε) * |(|r₁ - c|) - (|r₂ - c|)| := by
    have heq : (7 - 4 * |r₁ - c| / ε) - (7 - 4 * |r₂ - c| / ε) =
        -(4 / ε) * (|r₁ - c| - |r₂ - c|) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hε)]
  have h3 : |(|r₁ - c|) - (|r₂ - c|)| ≤ |r₁ - r₂| := by
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (r₁ - c) (r₂ - c)
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by positivity))

private noncomputable def bumpUnit (s : ℝ) : ℝ :=
  min (min 1 (max 0 (10 * (s - 1 / 2)))) (min 1 (max 0 (3 - 2 * s)))

private lemma bumpUnit_continuous : Continuous bumpUnit := by
  unfold bumpUnit
  fun_prop

private lemma bumpUnit_eq_zero_of_le {s : ℝ} (hs : s ≤ 1 / 2) : bumpUnit s = 0 := by
  have hleft : min 1 (max 0 (10 * (s - 1 / 2))) = 0 := by
    rw [max_eq_left (by linarith)]
    norm_num
  have hright : 0 ≤ min 1 (max 0 (3 - 2 * s)) := le_min zero_le_one (le_max_left 0 _)
  simp only [bumpUnit, hleft]
  exact min_eq_left hright

private lemma bumpUnit_eq_one {s : ℝ} (hs1 : 3 / 5 ≤ s) (hs2 : s ≤ 1) : bumpUnit s = 1 := by
  have hleft : min 1 (max 0 (10 * (s - 1 / 2))) = 1 :=
    min_eq_left (le_trans (by linarith) (le_max_right 0 _))
  have hright : min 1 (max 0 (3 - 2 * s)) = 1 :=
    min_eq_left (le_trans (by linarith) (le_max_right 0 _))
  simp only [bumpUnit, hleft, hright, min_self]

private lemma bumpUnit_eq_zero_of_ge {s : ℝ} (hs : 3 / 2 ≤ s) : bumpUnit s = 0 := by
  have hleft : 0 ≤ min 1 (max 0 (10 * (s - 1 / 2))) := le_min zero_le_one (le_max_left 0 _)
  have hright : min 1 (max 0 (3 - 2 * s)) = 0 := by
    rw [max_eq_left (by linarith)]
    norm_num
  simp only [bumpUnit, hright]
  exact min_eq_right hleft

private noncomputable def timeReparam (c ε r : ℝ) : ℝ :=
  (2 * ε) * (bumpUnit ((c - r) / ε) - bumpUnit ((r - c) / ε))

private lemma timeReparam_continuous (c ε : ℝ) : Continuous (timeReparam c ε) := by
  unfold timeReparam
  exact continuous_const.mul
    ((bumpUnit_continuous.comp ((continuous_const.sub continuous_id).div_const ε)).sub
      (bumpUnit_continuous.comp ((continuous_id.sub continuous_const).div_const ε)))

private lemma timeReparam_eq_zero_of_inner {c ε r : ℝ} (hε : 0 < ε)
    (hr : r ∈ Set.Icc (c - (1 / 2 : ℝ) * ε) (c + (1 / 2 : ℝ) * ε)) :
    timeReparam c ε r = 0 := by
  have h1 : (c - r) / ε ≤ 1 / 2 := (div_le_iff₀ hε).mpr (by linarith [hr.1])
  have h2 : (r - c) / ε ≤ 1 / 2 := (div_le_iff₀ hε).mpr (by linarith [hr.2])
  simp only [timeReparam, bumpUnit_eq_zero_of_le h1, bumpUnit_eq_zero_of_le h2, sub_self, mul_zero]

private lemma timeReparam_eq_zero_of_outer {c ε r : ℝ} (hε : 0 < ε)
    (hr : r ∉ Set.Icc (c - 2 * ε) (c + 2 * ε)) :
    timeReparam c ε r = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
  rcases hr with hlt | hgt
  · have h1 : 3 / 2 ≤ (c - r) / ε := (le_div_iff₀ hε).mpr (by linarith)
    have h2 : (r - c) / ε ≤ 1 / 2 := (div_le_iff₀ hε).mpr (by linarith)
    simp only [timeReparam, bumpUnit_eq_zero_of_ge h1, bumpUnit_eq_zero_of_le h2,
      sub_self, mul_zero]
  · have h1 : (c - r) / ε ≤ 1 / 2 := (div_le_iff₀ hε).mpr (by linarith)
    have h2 : 3 / 2 ≤ (r - c) / ε := (le_div_iff₀ hε).mpr (by linarith)
    simp only [timeReparam, bumpUnit_eq_zero_of_le h1, bumpUnit_eq_zero_of_ge h2,
      sub_self, mul_zero]

private lemma timeReparam_eq_pos {c ε r : ℝ} (hε : 0 < ε)
    (hr : r ∈ Set.Icc (c - ε) (c - (3 / 5 : ℝ) * ε)) :
    timeReparam c ε r = 2 * ε := by
  have h1a : 3 / 5 ≤ (c - r) / ε := (le_div_iff₀ hε).mpr (by linarith [hr.2])
  have h1b : (c - r) / ε ≤ 1 := (div_le_iff₀ hε).mpr (by linarith [hr.1])
  have h2 : (r - c) / ε ≤ 1 / 2 := (div_le_iff₀ hε).mpr (by linarith [hr.2])
  simp only [timeReparam, bumpUnit_eq_one h1a h1b, bumpUnit_eq_zero_of_le h2, sub_zero, mul_one]

private lemma timeReparam_eq_neg {c ε r : ℝ} (hε : 0 < ε)
    (hr : r ∈ Set.Icc (c + (3 / 5 : ℝ) * ε) (c + ε)) :
    timeReparam c ε r = -(2 * ε) := by
  have h1 : (c - r) / ε ≤ 1 / 2 := (div_le_iff₀ hε).mpr (by linarith [hr.1])
  have h2a : 3 / 5 ≤ (r - c) / ε := (le_div_iff₀ hε).mpr (by linarith [hr.1])
  have h2b : (r - c) / ε ≤ 1 := (div_le_iff₀ hε).mpr (by linarith [hr.2])
  simp only [timeReparam, bumpUnit_eq_zero_of_le h1, bumpUnit_eq_one h2a h2b, zero_sub, mul_neg,
    mul_one]

private noncomputable def clampedInvSqSmul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℝ) (w : X) : X :=
  ((max a ‖w‖) ^ 2)⁻¹ • w

private lemma norm_clampedInvSqSmul_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : ℝ} (ha : 0 < a) (w : X) : ‖clampedInvSqSmul a w‖ ≤ a⁻¹ := by
  let m : ℝ := max a ‖w‖
  have hm_a : a ≤ m := le_max_left a ‖w‖
  have hm_pos : 0 < m := ha.trans_le hm_a
  have hw_m : ‖w‖ ≤ m := le_max_right a ‖w‖
  change ‖(m ^ 2)⁻¹ • w‖ ≤ a⁻¹
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (m ^ 2)⁻¹ * ‖w‖ ≤ (m ^ 2)⁻¹ * m := by gcongr
    _ = m⁻¹ := by field_simp
    _ ≤ a⁻¹ := by gcongr

private lemma lipschitzWith_clampedInvSqSmul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : ℝ} (ha : 0 < a) :
    LipschitzWith ⟨3 / a ^ 2, by positivity⟩ (clampedInvSqSmul (X := X) a) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  let m₁ : ℝ := max a ‖w₁‖
  let m₂ : ℝ := max a ‖w₂‖
  have hm₁_a : a ≤ m₁ := le_max_left a ‖w₁‖
  have hm₂_a : a ≤ m₂ := le_max_left a ‖w₂‖
  have hm₁_pos : 0 < m₁ := ha.trans_le hm₁_a
  have hm₂_pos : 0 < m₂ := ha.trans_le hm₂_a
  have hw₁_m₁ : ‖w₁‖ ≤ m₁ := le_max_right a ‖w₁‖
  have hsplit : clampedInvSqSmul a w₁ - clampedInvSqSmul a w₂ =
      ((m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹) • w₁ + (m₂ ^ 2)⁻¹ • (w₁ - w₂) := by
    change (m₁ ^ 2)⁻¹ • w₁ - (m₂ ^ 2)⁻¹ • w₂ = _
    rw [sub_smul, smul_sub]
    abel
  have hcoeff : |(m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹| * ‖w₁‖ ≤ (2 / a ^ 2) * ‖w₁ - w₂‖ := by
    have hdiff : (m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹ = (m₂ - m₁) * ((m₁ + m₂) / (m₁ ^ 2 * m₂ ^ 2)) := by
      field_simp
      ring
    have hfrac_nonneg : 0 ≤ (m₁ + m₂) / (m₁ ^ 2 * m₂ ^ 2) := by positivity
    have habs : |(m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹| =
        |m₂ - m₁| * ((m₁ + m₂) / (m₁ ^ 2 * m₂ ^ 2)) := by
      rw [hdiff, abs_mul, abs_of_nonneg hfrac_nonneg]
    have hmdist : |m₂ - m₁| ≤ ‖w₁ - w₂‖ := by
      calc
        |m₂ - m₁| ≤ |‖w₂‖ - ‖w₁‖| := abs_max_const_sub_le a ‖w₂‖ ‖w₁‖
        _ ≤ ‖w₂ - w₁‖ := abs_norm_sub_norm_le w₂ w₁
        _ = ‖w₁ - w₂‖ := norm_sub_rev w₂ w₁
    have hbound : ((m₁ + m₂) / (m₁ ^ 2 * m₂ ^ 2)) * ‖w₁‖ ≤ 2 / a ^ 2 := by
      calc
        ((m₁ + m₂) / (m₁ ^ 2 * m₂ ^ 2)) * ‖w₁‖
            ≤ ((m₁ + m₂) / (m₁ ^ 2 * m₂ ^ 2)) * m₁ := by gcongr
        _ = 1 / m₂ ^ 2 + 1 / (m₁ * m₂) := by field_simp
        _ ≤ 1 / a ^ 2 + 1 / (a * a) := by gcongr
        _ = 2 / a ^ 2 := by ring
    calc
      |(m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹| * ‖w₁‖
          = |m₂ - m₁| * (((m₁ + m₂) / (m₁ ^ 2 * m₂ ^ 2)) * ‖w₁‖) := by rw [habs]; ring
      _ ≤ ‖w₁ - w₂‖ * (2 / a ^ 2) := by gcongr
      _ = (2 / a ^ 2) * ‖w₁ - w₂‖ := mul_comm _ _
  have hsecond : (m₂ ^ 2)⁻¹ * ‖w₁ - w₂‖ ≤ (1 / a ^ 2) * ‖w₁ - w₂‖ := by
    have hinv : (m₂ ^ 2)⁻¹ ≤ 1 / a ^ 2 := by
      rw [one_div]
      gcongr
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  calc
    ‖clampedInvSqSmul a w₁ - clampedInvSqSmul a w₂‖
        = ‖((m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹) • w₁ + (m₂ ^ 2)⁻¹ • (w₁ - w₂)‖ := by rw [hsplit]
    _ ≤ ‖((m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹) • w₁‖ + ‖(m₂ ^ 2)⁻¹ • (w₁ - w₂)‖ := norm_add_le _ _
    _ = |(m₁ ^ 2)⁻¹ - (m₂ ^ 2)⁻¹| * ‖w₁‖ + (m₂ ^ 2)⁻¹ * ‖w₁ - w₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (sq_nonneg m₂))]
    _ ≤ (2 / a ^ 2) * ‖w₁ - w₂‖ + (1 / a ^ 2) * ‖w₁ - w₂‖ := add_le_add hcoeff hsecond
    _ = ((3 / a ^ 2 : ℝ)) * ‖w₁ - w₂‖ := by ring

private lemma locallyLipschitz_smul_of_bounded {X E : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : X → ℝ} {β : X → E}
    (hα : LocallyLipschitz α) (hβ : LocallyLipschitz β)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hα_bd : ∀ x, |α x| ≤ C) (hβ_bd : ∀ x, ‖β x‖ ≤ M) :
    LocallyLipschitz (fun x ↦ α x • β x) := by
  intro x
  obtain ⟨Kα, t₁, ht₁, hLα⟩ := hα x
  obtain ⟨Kβ, t₂, ht₂, hLβ⟩ := hβ x
  let K : ℝ≥0 := ⟨(Kα : ℝ) * M + C * (Kβ : ℝ), by positivity⟩
  refine ⟨K, t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsplit : α y • β y - α z • β z = (α y - α z) • β y + α z • (β y - β z) := by
    rw [sub_smul, smul_sub]
    abel
  have hα_lip : |α y - α z| ≤ (Kα : ℝ) * ‖y - z‖ := by
    simpa only [Real.norm_eq_abs] using hLα.norm_sub_le hy.1 hz.1
  have hβ_lip : ‖β y - β z‖ ≤ (Kβ : ℝ) * ‖y - z‖ := hLβ.norm_sub_le hy.2 hz.2
  calc
    ‖α y • β y - α z • β z‖
        = ‖(α y - α z) • β y + α z • (β y - β z)‖ := by rw [hsplit]
    _ ≤ ‖(α y - α z) • β y‖ + ‖α z • (β y - β z)‖ := norm_add_le _ _
    _ = |α y - α z| * ‖β y‖ + |α z| * ‖β y - β z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (Kα : ℝ) * ‖y - z‖ * M + C * ((Kβ : ℝ) * ‖y - z‖) := by
        gcongr
        · exact hβ_bd y
        · exact hα_bd z
    _ = (K : ℝ) * ‖y - z‖ := by
        change _ = ((Kα : ℝ) * M + C * (Kβ : ℝ)) * ‖y - z‖
        ring

private noncomputable def grad {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (φ : X → ℝ) (u : X) : X :=
  (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ φ u)

private theorem exists_upwardDeformationFlow {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    {c ε : ℝ} (hε : 0 < ε)
    (hgrad : ∀ u ∈ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), 2 * ε ≤ ‖fderiv ℝ φ u‖) :
    ∃ Φ : X → ℝ → X,
      Continuous (fun p : X × ℝ ↦ Φ p.1 p.2) ∧
      (∀ u, Φ u 0 = u) ∧
      (∀ u ∉ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), ∀ t, Φ u t = u) ∧
      (∀ u, c - ε ≤ φ u → c + ε ≤ φ (Φ u (2 * ε))) ∧
      (∀ u, φ u ≤ c + ε → φ (Φ u (-2 * ε)) ≤ c - ε) := by
  let v : X → X := fun u ↦ cutoffChi c ε (φ u) • clampedInvSqSmul (2 * ε) (grad φ u)
  have hv_lip : ∀ x : X, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L v (Metric.ball x r) := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hdf1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
    have hgrad_ll : LocallyLipschitz (grad φ) :=
      (InnerProductSpace.toDual ℝ X).symm.isometry.lipschitzWith.locallyLipschitz.comp
        hdf1.locallyLipschitz
    have hα_ll : LocallyLipschitz (fun u ↦ cutoffChi c ε (φ u)) :=
      (lipschitzWith_cutoffChi c hε).locallyLipschitz.comp hφ1.locallyLipschitz
    have hβ_ll : LocallyLipschitz (fun u ↦ clampedInvSqSmul (2 * ε) (grad φ u)) :=
      (lipschitzWith_clampedInvSqSmul (X := X) (by positivity : 0 < 2 * ε)).locallyLipschitz.comp
        hgrad_ll
    have hv_ll : LocallyLipschitz v :=
      locallyLipschitz_smul_of_bounded hα_ll hβ_ll zero_le_one (by positivity : 0 ≤ (2 * ε)⁻¹)
        (fun u ↦ by
          rw [abs_of_nonneg (cutoffChi_nonneg c ε (φ u))]
          exact cutoffChi_le_one c ε (φ u))
        (fun u ↦ norm_clampedInvSqSmul_le (by positivity : 0 < 2 * ε) (grad φ u))
    intro x
    obtain ⟨L, t, ht, hL⟩ := hv_ll x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨r, hr, L, hL.mono hball⟩
  have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖v u‖ ≤ M := by
    refine ⟨(2 * ε)⁻¹, by positivity, fun u ↦ ?_⟩
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoffChi_nonneg c ε (φ u))]
    calc
      cutoffChi c ε (φ u) * ‖clampedInvSqSmul (2 * ε) (grad φ u)‖
          ≤ 1 * (2 * ε)⁻¹ := by
            gcongr
            · exact cutoffChi_le_one c ε (φ u)
            · exact norm_clampedInvSqSmul_le (by positivity : 0 < 2 * ε) (grad φ u)
      _ = (2 * ε)⁻¹ := one_mul _
  let Φ := ODE.boundedLipschitzFlow v hv_lip hv_bdd
  have hΦ_cont : Continuous (fun p : X × ℝ ↦ Φ p.1 p.2) :=
    ODE.continuous_boundedLipschitzFlow v hv_lip hv_bdd
  have hΦ_zero : ∀ u, Φ u 0 = u := ODE.boundedLipschitzFlow_zero v hv_lip hv_bdd
  have hv_zero_out : ∀ u ∉ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), v u = 0 := by
    intro u hu
    rw [Set.mem_preimage, Set.mem_Icc, not_and_or, not_le, not_le] at hu
    have hchi : cutoffChi c ε (φ u) = 0 := by
      refine cutoffChi_eq_zero hε ?_
      rcases hu with hlt | hgt
      · have : (7 / 4 : ℝ) * ε ≤ c - φ u := by linarith
        exact abs_sub_comm (φ u) c ▸ this.trans (le_abs_self (c - φ u))
      · have : (7 / 4 : ℝ) * ε ≤ φ u - c := by linarith
        exact this.trans (le_abs_self _)
    simp only [v, hchi, zero_smul]
  have hΦ_fix : ∀ u ∉ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), ∀ t, Φ u t = u :=
    fun u hu t ↦ ODE.boundedLipschitzFlow_eq_self_of_zero v hv_lip hv_bdd (hv_zero_out u hu) t
  have h_pair : ∀ y : X, fderiv ℝ φ y (v y) = cutoffChi c ε (φ y) := by
    intro y
    dsimp only [v, clampedInvSqSmul]
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hinner : fderiv ℝ φ y (grad φ y) = ‖grad φ y‖ ^ 2 := by
      dsimp only [grad]
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), real_inner_self_eq_norm_sq]
    rw [hinner]
    by_cases hy : |φ y - c| < 2 * ε
    · have hy_mem : φ y ∈ Set.Icc (c - 2 * ε) (c + 2 * ε) := by
        obtain ⟨h1, h2⟩ := abs_lt.mp hy
        exact ⟨by linarith, by linarith⟩
      have hgrad_norm : 2 * ε ≤ ‖grad φ y‖ := by
        have hnorm_eq : ‖grad φ y‖ = ‖fderiv ℝ φ y‖ := by
          dsimp only [grad]
          exact (InnerProductSpace.toDual ℝ X).symm.norm_map (fderiv ℝ φ y)
        rw [hnorm_eq]
        exact hgrad y hy_mem
      have hmax : max (2 * ε) ‖grad φ y‖ = ‖grad φ y‖ := max_eq_right hgrad_norm
      have hne : ‖grad φ y‖ ≠ 0 := by linarith
      rw [hmax]
      field_simp [hne]
    · have hge : (7 / 4 : ℝ) * ε ≤ |φ y - c| := by linarith [not_lt.mp hy]
      rw [cutoffChi_eq_zero hε hge]
      ring
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hflow_deriv : ∀ u t, HasDerivAt (fun s ↦ φ (Φ u s)) (cutoffChi c ε (φ (Φ u t))) t := by
    intro u t
    have hcomp := (hφ_diff (Φ u t)).hasFDerivAt.comp_hasDerivAt t
      (ODE.hasDerivAt_boundedLipschitzFlow v hv_lip hv_bdd u t)
    change HasDerivAt (fun s ↦ φ (Φ u s)) (fderiv ℝ φ (Φ u t) (v (Φ u t))) t at hcomp
    rwa [h_pair] at hcomp
  have hflow_mono : ∀ u, Monotone (fun s ↦ φ (Φ u s)) := by
    intro u
    exact monotone_of_deriv_nonneg (fun t ↦ (hflow_deriv u t).differentiableAt)
      (fun t ↦ by rw [(hflow_deriv u t).deriv]; exact cutoffChi_nonneg c ε _)
  have hdiff : ∀ (u : X) (a b : ℝ), a < b →
      (∀ t ∈ Set.Icc a b, |φ (Φ u t) - c| ≤ (3 / 2 : ℝ) * ε) →
      φ (Φ u b) - φ (Φ u a) = b - a := by
    intro u a b hab hmem
    have hderiv1 : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ φ (Φ u s)) 1 t := by
      intro t ht
      have h1 := hflow_deriv u t
      rwa [cutoffChi_eq_one hε (hmem t (Set.Ioo_subset_Icc_self ht))] at h1
    obtain ⟨τ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ φ (Φ u s)) (fun _ ↦ 1) hab
      (fun t _ ↦ (hflow_deriv u t).continuousAt.continuousWithinAt) hderiv1
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne'), one_mul] at hslope
    exact hslope.symm
  have hΦ_up : ∀ u, c - ε ≤ φ u → c + ε ≤ φ (Φ u (2 * ε)) := by
    intro u hu
    by_contra! hlt
    have hmem : ∀ t ∈ Set.Icc 0 (2 * ε), |φ (Φ u t) - c| ≤ (3 / 2 : ℝ) * ε := by
      intro t ht
      have hlow : c - ε ≤ φ (Φ u t) := by
        calc
          c - ε ≤ φ u := hu
          _ = φ (Φ u 0) := by rw [hΦ_zero]
          _ ≤ φ (Φ u t) := hflow_mono u ht.1
      have hhigh : φ (Φ u t) ≤ c + ε :=
        (hflow_mono u ht.2).trans hlt.le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hd := hdiff u 0 (2 * ε) (by linarith) hmem
    rw [hΦ_zero, sub_zero] at hd
    linarith
  have hΦ_down : ∀ u, φ u ≤ c + ε → φ (Φ u (-2 * ε)) ≤ c - ε := by
    intro u hu
    by_contra! hlt
    have hmem : ∀ t ∈ Set.Icc (-2 * ε) 0, |φ (Φ u t) - c| ≤ (3 / 2 : ℝ) * ε := by
      intro t ht
      have hlow : c - ε ≤ φ (Φ u t) := hlt.le.trans (hflow_mono u ht.1)
      have hhigh : φ (Φ u t) ≤ c + ε := by
        calc
          φ (Φ u t) ≤ φ (Φ u 0) := hflow_mono u ht.2
          _ = φ u := by rw [hΦ_zero]
          _ ≤ c + ε := hu
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hd := hdiff u (-2 * ε) 0 (by linarith) hmem
    rw [hΦ_zero] at hd
    linarith
  exact ⟨Φ, hΦ_cont, hΦ_zero, hΦ_fix, hΦ_up, hΦ_down⟩

/-! ### Section 2: Quantitative Deformation Lemma, Mountain Pass Type Theorem, and (PS)_c -/

/-- Quantitative deformation lemma (Section 2, Lemma 2.1, `main.tex:116–130`) on a real Hilbert
space: if `‖fderiv ℝ φ u‖ ≥ 2 * ε` on `φ ⁻¹' [c - 2 * ε, c + 2 * ε]`, then there is a continuous
deformation `η : C(X, X)` fixing the complement of `φ ⁻¹' [c - 2 * ε, c + 2 * ε]` and mapping
`φ ⁻¹' (-∞, c + ε]` into `φ ⁻¹' (-∞, c - ε]`. -/
theorem quantitative_deformation_lemma {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    {c ε : ℝ} (hε : 0 < ε)
    (hgrad : ∀ u ∈ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), 2 * ε ≤ ‖fderiv ℝ φ u‖) :
    ∃ η : C(X, X),
      (∀ u ∉ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), η u = u) ∧
      η '' (φ ⁻¹' Set.Iic (c + ε)) ⊆ φ ⁻¹' Set.Iic (c - ε) := by
  obtain ⟨Φ, hΦ_cont, _, hΦ_fix, _, hΦ_down⟩ := exists_upwardDeformationFlow hφ hε hgrad
  refine ⟨⟨fun u ↦ Φ u (-2 * ε), hΦ_cont.comp (continuous_id.prodMk continuous_const)⟩,
    fun u hu ↦ hΦ_fix u hu (-2 * ε), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hΦ_down u hu

/-- Mountain pass type theorem (Section 2, Theorem 2.1, `main.tex:133–152`) on a real Hilbert
space: if `φ` is `C^2`, `0 < r < ‖e‖`, `φ '' {u | ‖u‖ = r}` is bounded below (guarding
`Real.sInf` on non-compact spheres) with infimum strictly above `φ 0`, and `φ e ≤ φ 0`, then for
every `ε > 0` there exists `u : X` within `2 * ε` of the minimax level
`TauCeti.originMountainPassLevel φ e` satisfying `‖fderiv ℝ φ u‖ < 2 * ε`. -/
theorem mountain_pass_type_theorem {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    {e : X} {r : ℝ} (hr : 0 < r) (her : r < ‖e‖)
    (hbdd_sphere : BddBelow (φ '' {u : X | ‖u‖ = r}))
    (hb : φ 0 < sInf (φ '' {u : X | ‖u‖ = r}))
    (he0 : φ e ≤ φ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : X,
      TauCeti.originMountainPassLevel φ e - 2 * ε ≤ φ u ∧
        φ u ≤ TauCeti.originMountainPassLevel φ e + 2 * ε ∧
        ‖fderiv ℝ φ u‖ < 2 * ε := by
  let c : ℝ := TauCeti.originMountainPassLevel φ e
  let b : ℝ := sInf (φ '' {u : X | ‖u‖ = r})
  have h_le_c : b ≤ c := by
    refine TauCeti.le_minimaxValue fun γ hγ ↦ ?_
    obtain ⟨t, ht⟩ := TauCeti.exists_norm_eq_of_mem_mountainPassPaths hr.le her.le hγ
    have hbt : b ≤ φ (γ t) := csInf_le hbdd_sphere ⟨γ t, ht, rfl⟩
    exact hbt.trans (TauCeti.le_pathSupremum hφ.continuous γ t)
  have hφ0_lt_c : φ 0 < c := hb.trans_le h_le_c
  by_contra! hno
  have hgrad_eps : ∀ u ∈ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), 2 * ε ≤ ‖fderiv ℝ φ u‖ :=
    fun u hu ↦ hno u hu.1 hu.2
  let ε' : ℝ := min ε ((c - φ 0) / 3)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hgrad_eps' : ∀ u ∈ φ ⁻¹' Set.Icc (c - 2 * ε') (c + 2 * ε'), 2 * ε' ≤ ‖fderiv ℝ φ u‖ := by
    intro u hu
    have hu' : u ∈ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (by linarith : 2 * ε' ≤ 2 * ε).trans (hgrad_eps u hu')
  obtain ⟨η, hη_fix, hη_deform⟩ := quantitative_deformation_lemma hφ hε' hgrad_eps'
  have h0_out : (0 : X) ∉ φ ⁻¹' Set.Icc (c - 2 * ε') (c + 2 * ε') := by
    rintro ⟨hlow, _⟩
    have h2 : 2 * ε' ≤ 2 * ((c - φ 0) / 3) := by linarith [min_le_right ε ((c - φ 0) / 3)]
    linarith
  have he_out : e ∉ φ ⁻¹' Set.Icc (c - 2 * ε') (c + 2 * ε') := by
    rintro ⟨hlow, _⟩
    have h2 : 2 * ε' ≤ 2 * ((c - φ 0) / 3) := by linarith [min_le_right ε ((c - φ 0) / 3)]
    linarith
  have hη0 : η 0 = 0 := hη_fix 0 h0_out
  have hηe : η e = e := hη_fix e he_out
  have himg_ne : (TauCeti.pathSupremum φ '' TauCeti.originMountainPassPaths e).Nonempty :=
    (TauCeti.nonempty_mountainPassPaths e).image _
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hγ_lt⟩ :=
    exists_lt_of_csInf_lt himg_ne (lt_add_of_pos_right c hε')
  let β : C(Set.Icc (0 : ℝ) 1, X) := η.comp γ
  have hβ_mem : β ∈ TauCeti.originMountainPassPaths e := by
    obtain ⟨hγ0, hγ1⟩ := TauCeti.mem_originMountainPassPaths_iff.mp hγ
    refine TauCeti.mem_originMountainPassPaths_iff.mpr ⟨?_, ?_⟩
    · change η (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩) = 0
      rw [hγ0, hη0]
    · change η (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) = e
      rw [hγ1, hηe]
  have hβ_le : TauCeti.pathSupremum φ β ≤ c - ε' := by
    refine (TauCeti.pathSupremum_le_iff hφ.continuous).mpr fun t ↦ ?_
    have hγt : γ t ∈ φ ⁻¹' Set.Iic (c + ε') :=
      (TauCeti.le_pathSupremum hφ.continuous γ t).trans hγ_lt.le
    exact hη_deform ⟨γ t, hγt, rfl⟩
  have hc_le_β : c ≤ TauCeti.pathSupremum φ β :=
    TauCeti.mountainPassLevel_le_pathSupremum hφ.continuous hβ_mem
  linarith

/-- Bridge between `TauCeti.IsPalaisSmaleAt φ c` and the classical Palais--Smale sequence
convergence phrasing (Section 2, Definition 2.1, `main.tex:154–161`) on real normed spaces (in
particular Banach spaces with `C^1` functionals). -/
theorem isPalaisSmaleAt_iff_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → ℝ} {c : ℝ} :
    TauCeti.IsPalaisSmaleAt φ c ↔
      ∀ u : ℕ → X,
        Tendsto (fun n ↦ φ (u n)) atTop (𝓝 c) →
        Tendsto (fun n ↦ fderiv ℝ φ (u n)) atTop (𝓝 0) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x₀ : X, Tendsto (u ∘ σ) atTop (𝓝 x₀) := by
  rw [TauCeti.isPalaisSmaleAt_iff]
  constructor
  · intro h u hval hdf
    obtain ⟨x₀, σ, hσ, hlim⟩ :=
      h u (TauCeti.isPalaisSmaleSeqAt_iff.mpr ⟨hval, tendsto_zero_iff_norm_tendsto_zero.mp hdf⟩)
    exact ⟨σ, hσ, x₀, hlim⟩
  · intro h u hu
    obtain ⟨hval, hdf⟩ := TauCeti.isPalaisSmaleSeqAt_iff.mp hu
    obtain ⟨σ, hσ, x₀, hlim⟩ := h u hval (tendsto_zero_iff_norm_tendsto_zero.mpr hdf)
    exact ⟨x₀, σ, hσ, hlim⟩

/-! ### Section 3: Repaired New Quantitative Deformation Lemma -/

/-- Repaired new quantitative deformation lemma (Section 3, Theorem 3.1, `main.tex:166–184`)
avoiding an exceptional subset `D ⊆ φ ⁻¹' [c - (1 / 2) * ε, c + (1 / 2) * ε]`: there exists
`η : C(X, X)` fixing the complement of `φ ⁻¹' [c - 2 * ε, c + 2 * ε] \ D`, pushing
`φ ⁻¹' [c - ε, c - (3 / 5) * ε]` into `φ ⁻¹' [c + ε, ∞)`, and pushing
`φ ⁻¹' [c + (3 / 5) * ε, c + ε]` into `φ ⁻¹' (-∞, c - ε]`. -/
theorem new_quantitative_deformation_lemma {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    {c ε : ℝ} (hε : 0 < ε)
    (hgrad : ∀ u ∈ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), 2 * ε ≤ ‖fderiv ℝ φ u‖)
    {D : Set X} (hD : D ⊆ φ ⁻¹' Set.Icc (c - (1 / 2 : ℝ) * ε) (c + (1 / 2 : ℝ) * ε)) :
    ∃ η : C(X, X),
      (∀ u ∉ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε) \ D, η u = u) ∧
      η '' (φ ⁻¹' Set.Icc (c - ε) (c - (3 / 5 : ℝ) * ε)) ⊆ φ ⁻¹' Set.Ici (c + ε) ∧
      η '' (φ ⁻¹' Set.Icc (c + (3 / 5 : ℝ) * ε) (c + ε)) ⊆ φ ⁻¹' Set.Iic (c - ε) := by
  obtain ⟨Φ, hΦ_cont, hΦ_zero, _, hΦ_up, hΦ_down⟩ := exists_upwardDeformationFlow hφ hε hgrad
  let h : ℝ → ℝ := timeReparam c ε
  let η : C(X, X) :=
    ⟨fun u ↦ Φ u (h (φ u)),
      hΦ_cont.comp (continuous_id.prodMk ((timeReparam_continuous c ε).comp hφ.continuous))⟩
  refine ⟨η, ?_, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_sdiff, not_and_or, not_not] at hu
    rcases hu with hu_out | huD
    · have hh : h (φ u) = 0 := timeReparam_eq_zero_of_outer hε hu_out
      change Φ u (h (φ u)) = u
      rw [hh, hΦ_zero]
    · have hh : h (φ u) = 0 := timeReparam_eq_zero_of_inner hε (hD huD)
      change Φ u (h (φ u)) = u
      rw [hh, hΦ_zero]
  · rintro _ ⟨u, hu, rfl⟩
    change c + ε ≤ φ (Φ u (h (φ u)))
    rw [show h (φ u) = 2 * ε from timeReparam_eq_pos hε hu]
    exact hΦ_up u hu.1
  · rintro _ ⟨u, hu, rfl⟩
    change φ (Φ u (h (φ u))) ≤ c - ε
    have hh : h (φ u) = -2 * ε := by
      simpa only [neg_mul] using timeReparam_eq_neg hε hu
    rw [hh]
    exact hΦ_down u hu.2

/-- Level-set specialization of `new_quantitative_deformation_lemma` for `D = φ ⁻¹' {c}`
(Section 3, Theorem 3.1 and Remark 3.1, `main.tex:166–184, 256–261`). -/
theorem new_quantitative_deformation_lemma_level {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    {c ε : ℝ} (hε : 0 < ε)
    (hgrad : ∀ u ∈ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε), 2 * ε ≤ ‖fderiv ℝ φ u‖) :
    ∃ η : C(X, X),
      (∀ u ∉ φ ⁻¹' Set.Icc (c - 2 * ε) (c + 2 * ε) \ φ ⁻¹' {c}, η u = u) ∧
      η '' (φ ⁻¹' Set.Icc (c - ε) (c - (3 / 5 : ℝ) * ε)) ⊆ φ ⁻¹' Set.Ici (c + ε) ∧
      η '' (φ ⁻¹' Set.Icc (c + (3 / 5 : ℝ) * ε) (c + ε)) ⊆ φ ⁻¹' Set.Iic (c - ε) :=
  new_quantitative_deformation_lemma hφ hε hgrad
    fun _ (hu : φ _ = c) ↦ ⟨by linarith, by linarith⟩

end Papers.arxiv_1402_4602
