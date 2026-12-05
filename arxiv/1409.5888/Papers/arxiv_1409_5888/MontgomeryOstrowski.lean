module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Taylor's formula and
   integral inequalities for conformable fractional derivatives", arXiv:1409.5888 (v1),
   https://arxiv.org/abs/1409.5888. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import PaperLib.Analysis.FractionalCalculus.ConformableExt

/-!
# Montgomery Identity and Conformable Ostrowski Inequality

Formalizes the conformable Montgomery kernel, Montgomery's representation identity, and the
sharp conformable Ostrowski integral inequality from Douglas R. Anderson, *Taylor's formula and
integral inequalities for conformable fractional derivatives* (`arXiv:1409.5888v1`,
`main.tex`, lines 543–603). All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for arbitrary orders `α > 0`,
generalizing the source restriction `α ∈ (0, 1]`.

## Main declarations

- `Papers.arxiv_1409_5888.montgomeryKernel`, `Papers.arxiv_1409_5888.montgomeryKernel_def`,
  `Papers.arxiv_1409_5888.montgomeryKernel_apply`,
  `Papers.arxiv_1409_5888.montgomeryKernel_of_lt`,
  `Papers.arxiv_1409_5888.montgomeryKernel_of_le`,
  `Papers.arxiv_1409_5888.montgomeryKernel_mem_Icc`.
- `Papers.arxiv_1409_5888.alphaFractionalIntegrable_montgomeryKernel_mul`,
  `Papers.arxiv_1409_5888.alphaFractionalIntegrable_montgomeryKernel`,
  `Papers.arxiv_1409_5888.conformableIntegral_montgomeryKernel`,
  `Papers.arxiv_1409_5888.conformableIntegral_abs_montgomeryKernel`.
- `Papers.arxiv_1409_5888.montgomery_identity`,
  `Papers.arxiv_1409_5888.montgomery_identity_deriv`.
- `Papers.arxiv_1409_5888.alphaFractionalIntegrable_conformableDerivWithin_of_bound`,
  `Papers.arxiv_1409_5888.fractional_ostrowski_of_bound`,
  `Papers.arxiv_1409_5888.fractional_ostrowski`,
  `Papers.arxiv_1409_5888.fractional_ostrowski_equality_witness`,
  `Papers.arxiv_1409_5888.fractional_ostrowski_sharp`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1409.5888v1`):
- Montgomery kernel (`\label{62}`, lines 555–557): `Papers.arxiv_1409_5888.montgomeryKernel`
  and its bounds, integrability, and integral evaluations.
- Montgomery identity (`\label{monty}`, lines 549–566):
  `Papers.arxiv_1409_5888.montgomery_identity` and
  `Papers.arxiv_1409_5888.montgomery_identity_deriv`.
- Conformable Ostrowski inequality and sharpness (`\label{63}`, lines 570–603):
  `Papers.arxiv_1409_5888.fractional_ostrowski_of_bound`,
  `Papers.arxiv_1409_5888.fractional_ostrowski`,
  `Papers.arxiv_1409_5888.fractional_ostrowski_equality_witness`,
  `Papers.arxiv_1409_5888.fractional_ostrowski_sharp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Interval

namespace Papers.arxiv_1409_5888

/-! ### Montgomery Kernel -/

section MontgomeryKernel

/-- Montgomery kernel `p(t, s)` on `[a, b]` of order `α`: `(s ^ α - a ^ α) / α` for `s < t` and
`(s ^ α - b ^ α) / α` for `t ≤ s`. -/
noncomputable def montgomeryKernel (α a b t s : ℝ) : ℝ :=
  if s < t then (s ^ α - a ^ α) / α else (s ^ α - b ^ α) / α

/-- Function-level definitional identity for `montgomeryKernel`. -/
lemma montgomeryKernel_def (α a b t : ℝ) :
    montgomeryKernel α a b t =
      fun s ↦ if s < t then (s ^ α - a ^ α) / α else (s ^ α - b ^ α) / α := rfl

/-- Pointwise evaluation of `montgomeryKernel`. -/
@[simp, grind =] theorem montgomeryKernel_apply (α a b t s : ℝ) :
    montgomeryKernel α a b t s =
      if s < t then (s ^ α - a ^ α) / α else (s ^ α - b ^ α) / α := rfl

/-- Left branch of `montgomeryKernel` when `s < t`. -/
theorem montgomeryKernel_of_lt {α a b t s : ℝ} (hs : s < t) :
    montgomeryKernel α a b t s = (s ^ α - a ^ α) / α := by
  simp only [montgomeryKernel_apply, hs, ↓reduceIte]

/-- Right branch of `montgomeryKernel` when `t ≤ s`. -/
theorem montgomeryKernel_of_le {α a b t s : ℝ} (hs : t ≤ s) :
    montgomeryKernel α a b t s = (s ^ α - b ^ α) / α := by
  simp only [montgomeryKernel_apply, not_lt.mpr hs, ↓reduceIte]

/-- Pointwise enclosure of `montgomeryKernel α a b t s` on `Icc a b` for `α > 0` and `0 ≤ a`. -/
theorem montgomeryKernel_mem_Icc {α a b t s : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    (t ^ α - b ^ α) / α ≤ montgomeryKernel α a b t s ∧
      montgomeryKernel α a b t s ≤ (t ^ α - a ^ α) / α := by
  have ha_pow : a ^ α ≤ s ^ α := rpow_le_rpow ha hs.1 hα.le
  have hb_pow : s ^ α ≤ b ^ α := rpow_le_rpow (ha.trans hs.1) hs.2 hα.le
  have ht_le_b : t ^ α ≤ b ^ α := rpow_le_rpow (ha.trans ht.1) ht.2 hα.le
  have ha_le_t : a ^ α ≤ t ^ α := rpow_le_rpow ha ht.1 hα.le
  rcases lt_or_ge s t with hst | hts
  · rw [montgomeryKernel_of_lt hst]
    have hst_pow : s ^ α ≤ t ^ α := rpow_le_rpow (ha.trans hs.1) hst.le hα.le
    exact ⟨div_le_div_of_nonneg_right (by linarith) hα.le,
      div_le_div_of_nonneg_right (by linarith) hα.le⟩
  · rw [montgomeryKernel_of_le hts]
    have hts_pow : t ^ α ≤ s ^ α := rpow_le_rpow (ha.trans ht.1) hts hα.le
    exact ⟨div_le_div_of_nonneg_right (by linarith) hα.le,
      div_le_div_of_nonneg_right (by linarith) hα.le⟩

private lemma continuous_montgomeryBranch {α : ℝ} (hα : 0 < α) (c : ℝ) :
    Continuous fun s : ℝ ↦ (s ^ α - c ^ α) / α :=
  ((continuous_rpow_const hα.le).sub continuous_const).div_const α

/-- Multiplying an `α`-fractionally integrable function by `montgomeryKernel α a b t` preserves
`AlphaFractionalIntegrable` for `α > 0`. -/
theorem alphaFractionalIntegrable_montgomeryKernel_mul {α a b t : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : AlphaFractionalIntegrable α g a b) :
    AlphaFractionalIntegrable α (fun s ↦ montgomeryKernel α a b t s * g s) a b := by
  have hk₁ : Continuous fun s : ℝ ↦ (s ^ α - a ^ α) / α := continuous_montgomeryBranch hα a
  have hk₂ : Continuous fun s : ℝ ↦ (s ^ α - b ^ α) / α := continuous_montgomeryBranch hα b
  have hk_meas : Measurable (montgomeryKernel α a b t) := by
    rw [montgomeryKernel_def]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      hk₁.measurable hk₂.measurable
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((hk₁.abs.add hk₂.abs).continuousOn (s := [[a, b]]))
  rw [alphaFractionalIntegrable_iff] at hg ⊢
  refine (hg.norm.const_mul C).mono_fun'
    ((hk_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable_restrict_uIoc).congr
      (ae_of_all _ fun s ↦ by dsimp only [Pi.mul_apply]; ring)) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  have hbound : |montgomeryKernel α a b t s| ≤ C := by
    have hCi := hC s (uIoc_subset_uIcc hs)
    dsimp only [Pi.add_apply] at hCi
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hCi
    rw [montgomeryKernel_apply]
    split_ifs <;> linarith [abs_nonneg ((s ^ α - a ^ α) / α), abs_nonneg ((s ^ α - b ^ α) / α)]
  calc ‖(montgomeryKernel α a b t s * g s) * s ^ (α - 1)‖
      = |montgomeryKernel α a b t s| * ‖g s * s ^ (α - 1)‖ := by
        rw [mul_assoc, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    _ ≤ C * ‖g s * s ^ (α - 1)‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

/-- For `α > 0`, `montgomeryKernel α a b t` is `α`-fractionally integrable on `a..b`. -/
theorem alphaFractionalIntegrable_montgomeryKernel {α a b t : ℝ} (hα : 0 < α) :
    AlphaFractionalIntegrable α (montgomeryKernel α a b t) a b := by
  have h1 : AlphaFractionalIntegrable α (fun _ ↦ (1 : ℝ)) a b :=
    ContinuousOn.alphaFractionalIntegrable hα continuousOn_const
  simpa only [mul_one] using alphaFractionalIntegrable_montgomeryKernel_mul (t := t) hα h1

private lemma ae_ne_volume (x : ℝ) : ∀ᵐ s ∂volume, s ≠ x :=
  ae_iff.mpr (by simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using measure_singleton x)

private lemma mem_uIcc_of_le_le {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b) : t ∈ [[a, b]] := by
  rw [uIcc_of_le (hat.trans htb)]
  exact ⟨hat, htb⟩

private lemma conformableIntegral_montgomeryKernel_mul_left {α a b t : ℝ} {g : ℝ → ℝ}
    (hat : a ≤ t) :
    conformableIntegral α (fun s ↦ montgomeryKernel α a b t s * g s) a t =
      conformableIntegral α (fun s ↦ ((s ^ α - a ^ α) / α) * g s) a t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_volume t] with s hne hs
  rw [uIoc_of_le hat] at hs
  rw [montgomeryKernel_of_lt (lt_of_le_of_ne hs.2 hne)]

private lemma conformableIntegral_montgomeryKernel_mul_right {α a b t : ℝ} {g : ℝ → ℝ}
    (htb : t ≤ b) :
    conformableIntegral α (fun s ↦ montgomeryKernel α a b t s * g s) t b =
      conformableIntegral α (fun s ↦ ((s ^ α - b ^ α) / α) * g s) t b := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s hs
  rw [uIoc_of_le htb] at hs
  rw [montgomeryKernel_of_le hs.1.le]

/-- Exact conformable fractional integral of `montgomeryKernel α a b t` on `[a, b]`. -/
theorem conformableIntegral_montgomeryKernel {α a b t : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hat : a ≤ t) (htb : t ≤ b) :
    conformableIntegral α (montgomeryKernel α a b t) a b =
      (b ^ α - a ^ α) * (2 * t ^ α - a ^ α - b ^ α) / (2 * α ^ 2) := by
  have hker := alphaFractionalIntegrable_montgomeryKernel (a := a) (b := b) (t := t) hα
  have hsplit := conformableIntegral_add_adjacent
    (hker.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le_le hat htb)))
    (hker.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le_le hat htb)))
  have hL : conformableIntegral α (montgomeryKernel α a b t) a t =
      (t ^ α - a ^ α) ^ 2 / (2 * α ^ 2) := by
    have hcongr := conformableIntegral_montgomeryKernel_mul_left (α := α) (a := a) (b := b)
      (g := fun _ ↦ (1 : ℝ)) hat
    simp only [mul_one] at hcongr
    rw [hcongr, show (fun s : ℝ ↦ (s ^ α - a ^ α) / α) =
        fun s ↦ α⁻¹ * (s ^ α - a ^ α) ^ 1 by ext s; ring,
      conformableIntegral_const_mul, conformableIntegral_rpow_sub_pow (a ^ α) 1 hα ha
        (ha.trans hat)]
    field_simp [hα.ne']
    ring
  have hR : conformableIntegral α (montgomeryKernel α a b t) t b =
      -((b ^ α - t ^ α) ^ 2) / (2 * α ^ 2) := by
    have hcongr := conformableIntegral_montgomeryKernel_mul_right (α := α) (a := a) (b := b)
      (g := fun _ ↦ (1 : ℝ)) htb
    simp only [mul_one] at hcongr
    rw [hcongr, show (fun s : ℝ ↦ (s ^ α - b ^ α) / α) =
        fun s ↦ α⁻¹ * (s ^ α - b ^ α) ^ 1 by ext s; ring,
      conformableIntegral_const_mul, conformableIntegral_rpow_sub_pow (b ^ α) 1 hα
        (ha.trans hat) (ha.trans (hat.trans htb))]
    field_simp [hα.ne']
    ring
  rw [← hsplit, hL, hR]
  ring

/-- Exact conformable fractional integral of `|montgomeryKernel α a b t|` on `[a, b]`. -/
theorem conformableIntegral_abs_montgomeryKernel {α a b t : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hat : a ≤ t) (htb : t ≤ b) :
    conformableIntegral α (fun s ↦ |montgomeryKernel α a b t s|) a b =
      ((t ^ α - a ^ α) ^ 2 + (b ^ α - t ^ α) ^ 2) / (2 * α ^ 2) := by
  have hker := (alphaFractionalIntegrable_montgomeryKernel (a := a) (b := b) (t := t) hα).abs
  have hsplit := conformableIntegral_add_adjacent
    (hker.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le_le hat htb)))
    (hker.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le_le hat htb)))
  have hL : conformableIntegral α (fun s ↦ |montgomeryKernel α a b t s|) a t =
      (t ^ α - a ^ α) ^ 2 / (2 * α ^ 2) := by
    have hcongr : conformableIntegral α (fun s ↦ |montgomeryKernel α a b t s|) a t =
        conformableIntegral α (fun s ↦ (s ^ α - a ^ α) / α) a t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_volume t] with s hne hs
      rw [uIoc_of_le hat] at hs
      rw [montgomeryKernel_of_lt (lt_of_le_of_ne hs.2 hne),
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr (rpow_le_rpow ha hs.1.le hα.le)) hα.le)]
    rw [hcongr, show (fun s : ℝ ↦ (s ^ α - a ^ α) / α) =
        fun s ↦ α⁻¹ * (s ^ α - a ^ α) ^ 1 by ext s; ring,
      conformableIntegral_const_mul, conformableIntegral_rpow_sub_pow (a ^ α) 1 hα ha
        (ha.trans hat)]
    field_simp [hα.ne']
    ring
  have hR : conformableIntegral α (fun s ↦ |montgomeryKernel α a b t s|) t b =
      (b ^ α - t ^ α) ^ 2 / (2 * α ^ 2) := by
    have hcongr : conformableIntegral α (fun s ↦ |montgomeryKernel α a b t s|) t b =
        conformableIntegral α (fun s ↦ (b ^ α - s ^ α) / α) t b := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le htb] at hs
      rw [montgomeryKernel_of_le hs.1.le,
        abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (rpow_le_rpow (ha.trans (hat.trans hs.1.le)) hs.2 hα.le)) hα.le)]
      ring
    rw [hcongr, show (fun s : ℝ ↦ (b ^ α - s ^ α) / α) =
        fun s ↦ α⁻¹ * (b ^ α - s ^ α) ^ 1 by ext s; ring,
      conformableIntegral_const_mul, conformableIntegral_sub_rpow_pow (b ^ α) 1 hα
        (ha.trans hat) (ha.trans (hat.trans htb))]
    field_simp [hα.ne']
    ring
  rw [← hsplit, hL, hR]
  ring

end MontgomeryKernel

/-! ### Montgomery Identity and Conformable Ostrowski Inequality -/

section MontgomeryOstrowski

private lemma continuousOn_Icc_of_conformableDifferentiableOn {α a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0) :
    ContinuousOn f (Icc a b) := by
  intro s hs
  rcases (ha.trans hs.1).eq_or_lt with hs0 | hs_pos
  · have ha0 : a = 0 := le_antisymm (hs.1.trans hs0.symm.le) ha
    simpa [← hs0] using hf0 ha0
  · exact (hf s hs).continuousWithinAt hs_pos

private lemma hasConformableDerivAt_of_conformableDifferentiableOn_Ioo {α a b s : ℝ}
    {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hs : s ∈ Ioo a b) :
    HasConformableDerivAt α f (conformableDerivWithin α f (Icc a b) s) s := by
  have hs_pos : 0 < s := ha.trans_lt hs.1
  have hs_mem : s ∈ Icc a b := Ioo_subset_Icc_self hs
  obtain ⟨d, hd⟩ := hf s hs_mem
  rw [hd.conformableDerivWithin_of_pos hs_pos (uniqueDiffOn_Icc hab s hs_mem)]
  exact (hasConformableDerivAt_iff_hasDerivAt hs_pos).mpr
    ((hd.hasDerivWithinAt hs_pos).hasDerivAt (Icc_mem_nhds hs.1 hs.2))

private lemma hasConformableDerivAt_rpow_sub_div {α c s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    HasConformableDerivAt α (fun x ↦ (x ^ α - c ^ α) / α) 1 s := by
  have heq : EqOn (fun x ↦ conformableTime α x - conformableTime α c)
      (fun x ↦ (x ^ α - c ^ α) / α) (Ici 0) := fun x _ ↦ by
    simp only [conformableTime_def, sub_div]
  simpa only [sub_zero] using
    ((hasConformableDerivAt_conformableTime hα hs).sub
      (hasConformableDerivAt_const hs (conformableTime α c))).congr heq

/-- **Montgomery identity** for the conformable fractional integral (`conformableDerivWithin` form)
for any `α > 0`, `0 ≤ a < b`, and `t ∈ Icc a b`. -/
theorem montgomery_identity {α a b t : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (ht : t ∈ Icc a b) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hf_int : AlphaFractionalIntegrable α (conformableDerivWithin α f (Icc a b)) a b) :
    f t = (α / (b ^ α - a ^ α)) * conformableIntegral α f a b +
      (α / (b ^ α - a ^ α)) *
        conformableIntegral α
          (fun s ↦ montgomeryKernel α a b t s * conformableDerivWithin α f (Icc a b) s) a b := by
  have hf_cont : ContinuousOn f (Icc a b) :=
    continuousOn_Icc_of_conformableDifferentiableOn ha hf hf0
  have hconst_int : ∀ x y : ℝ, AlphaFractionalIntegrable α (fun _ ↦ (1 : ℝ)) x y :=
    fun x y ↦ ContinuousOn.alphaFractionalIntegrable hα continuousOn_const
  have hf_at : ContinuousOn f [[a, t]] :=
    hf_cont.mono (uIcc_of_le ht.1 ▸ fun x hx ↦ ⟨hx.1, hx.2.trans ht.2⟩)
  have hf_tb : ContinuousOn f [[t, b]] :=
    hf_cont.mono (uIcc_of_le ht.2 ▸ fun x hx ↦ ⟨ht.1.trans hx.1, hx.2⟩)
  have h1_at := conformableIntegral_mul_eq_sub_of_hasConformableDerivAt hα ha (ha.trans ht.1)
    (u := fun s ↦ (s ^ α - a ^ α) / α) (v := f) (u' := fun _ ↦ 1)
    (v' := conformableDerivWithin α f (Icc a b))
    (continuous_montgomeryBranch hα a).continuousOn hf_at
    (fun s hs ↦ by
      rw [min_eq_left ht.1] at hs
      exact hasConformableDerivAt_rpow_sub_div hα (ha.trans_lt hs.1).le)
    (fun s hs ↦ hasConformableDerivAt_of_conformableDifferentiableOn_Ioo ha hab hf
      (by rw [min_eq_left ht.1, max_eq_right ht.1] at hs; exact ⟨hs.1, hs.2.trans_le ht.2⟩))
    (hconst_int a t)
    (hf_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab.le]; exact ht)))
  have h1_tb := conformableIntegral_mul_eq_sub_of_hasConformableDerivAt hα (ha.trans ht.1)
    (ha.trans hab.le) (u := fun s ↦ (s ^ α - b ^ α) / α) (v := f) (u' := fun _ ↦ 1)
    (v' := conformableDerivWithin α f (Icc a b))
    (continuous_montgomeryBranch hα b).continuousOn hf_tb
    (fun s hs ↦ by
      rw [min_eq_left ht.2] at hs
      exact hasConformableDerivAt_rpow_sub_div hα ((ha.trans ht.1).trans_lt hs.1).le)
    (fun s hs ↦ hasConformableDerivAt_of_conformableDifferentiableOn_Ioo ha hab hf
      (by rw [min_eq_left ht.2, max_eq_right ht.2] at hs; exact ⟨ht.1.trans_lt hs.1, hs.2⟩))
    (hconst_int t b)
    (hf_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hab.le]; exact ht)))
  simp only [one_mul, sub_self, zero_div, zero_mul, sub_zero, zero_sub] at h1_at h1_tb
  have hker_at := conformableIntegral_montgomeryKernel_mul_left (α := α) (a := a) (b := b)
    (g := conformableDerivWithin α f (Icc a b)) ht.1
  have hker_tb := conformableIntegral_montgomeryKernel_mul_right (α := α) (a := a) (b := b)
    (g := conformableDerivWithin α f (Icc a b)) ht.2
  have hker_int := alphaFractionalIntegrable_montgomeryKernel_mul (t := t) hα hf_int
  have hker_split := conformableIntegral_add_adjacent
    (hker_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab.le]; exact ht)))
    (hker_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hab.le]; exact ht)))
  have hf_int_ab : AlphaFractionalIntegrable α f a b :=
    ContinuousOn.alphaFractionalIntegrable hα (uIcc_of_le hab.le ▸ hf_cont)
  have hf_split := conformableIntegral_add_adjacent
    (hf_int_ab.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab.le]; exact ht)))
    (hf_int_ab.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hab.le]; exact ht)))
  have hsum : conformableIntegral α
      (fun s ↦ montgomeryKernel α a b t s * conformableDerivWithin α f (Icc a b) s) a b =
      ((b ^ α - a ^ α) / α) * f t - conformableIntegral α f a b := by
    rw [← hker_split, hker_at, hker_tb, h1_at, h1_tb, ← hf_split]
    ring
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  rw [hsum]
  field_simp [hα.ne', hden.ne']
  ring

/-- Global `conformableDeriv α f` form of the **Montgomery identity** for `α > 0`, `0 ≤ a < b`,
and `t ∈ Icc a b`. -/
theorem montgomery_identity_deriv {α a b t : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a < b) (ht : t ∈ Icc a b) (hf : ConformableDifferentiableOn α f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hf_int : AlphaFractionalIntegrable α (conformableDeriv α f) a b) :
    f t = (α / (b ^ α - a ^ α)) * conformableIntegral α f a b +
      (α / (b ^ α - a ^ α)) *
        conformableIntegral α
          (fun s ↦ montgomeryKernel α a b t s * conformableDeriv α f s) a b := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ hx ↦ ha.trans hx.1
  have hf_icc : ConformableDifferentiableOn α f (Icc a b) := fun s hs ↦
    let ⟨d, hd⟩ := hf s (hsub hs); ⟨d, hd.mono hsub⟩
  have heq_Ioo : ∀ s ∈ Ioo a b,
      conformableDerivWithin α f (Icc a b) s = conformableDeriv α f s := fun s hs ↦
    conformableDerivWithin_eq_conformableDeriv_of_mem_nhds (ha.trans_lt hs.1)
      (Icc_mem_nhds hs.1 hs.2)
  have hae : ∀ᵐ s ∂volume, s ∈ Ι a b →
      conformableDerivWithin α f (Icc a b) s = conformableDeriv α f s := by
    filter_upwards [ae_ne_volume b] with s hne hs
    rw [uIoc_of_le hab.le] at hs
    exact heq_Ioo s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
  have hf_int_icc : AlphaFractionalIntegrable α (conformableDerivWithin α f (Icc a b)) a b := by
    rw [alphaFractionalIntegrable_iff] at hf_int ⊢
    refine hf_int.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae] with s hs hds
    exact congrArg (· * s ^ (α - 1)) (hds hs).symm
  have hmont := montgomery_identity hα ha hab ht hf_icc (fun _ ↦ hf0.mono hsub) hf_int_icc
  have hint_eq : conformableIntegral α
        (fun s ↦ montgomeryKernel α a b t s * conformableDerivWithin α f (Icc a b) s) a b =
      conformableIntegral α
        (fun s ↦ montgomeryKernel α a b t s * conformableDeriv α f s) a b := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hds hs
    rw [hds hs]
  rwa [hint_eq] at hmont

/-- Boundedness of `conformableDerivWithin α f (Icc a b)` on `Ioo a b` implies
`AlphaFractionalIntegrable` on `a..b` (`α > 0`, `0 ≤ a < b`) via measurability of `deriv`. -/
theorem alphaFractionalIntegrable_conformableDerivWithin_of_bound {α a b M : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDifferentiableOn α f (Icc a b))
    (hM : ∀ s ∈ Ioo a b, |conformableDerivWithin α f (Icc a b) s| ≤ M) :
    AlphaFractionalIntegrable α (conformableDerivWithin α f (Icc a b)) a b := by
  have hae_oo : ∀ᵐ s ∂volume.restrict (Ι a b), s ∈ Ioo a b := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae (ae_ne_volume b)]
      with s hs hnb
    rw [uIoc_of_le hab.le] at hs
    exact ⟨hs.1, lt_of_le_of_ne hs.2 hnb⟩
  have hae_deriv : deriv f =ᵐ[volume.restrict (Ι a b)]
      fun s ↦ conformableDerivWithin α f (Icc a b) s * s ^ (α - 1) :=
    hae_oo.mono fun s hs ↦
      (((hasConformableDerivAt_of_conformableDifferentiableOn_Ioo ha hab hf hs).hasDerivAt
        (ha.trans_lt hs.1)).deriv).trans (mul_comm _ _)
  have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume a b := by
    have h1 := ContinuousOn.alphaFractionalIntegrable (a := a) (b := b) (f := fun _ ↦ (1 : ℝ))
      hα continuousOn_const
    rw [alphaFractionalIntegrable_iff] at h1
    simpa only [one_mul] using h1
  rw [alphaFractionalIntegrable_iff]
  refine (hrpow.norm.const_mul M).mono_fun'
    ((aestronglyMeasurable_deriv f _).congr hae_deriv) ?_
  exact hae_oo.mono fun s hs ↦ by
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le (hM s hs)) (norm_nonneg _)

/-- **Conformable Ostrowski inequality** (explicit derivative-bound form) for `α > 0`, `0 ≤ a < b`,
and `t ∈ Icc a b`. -/
theorem fractional_ostrowski_of_bound {α a b t M : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a < b) (ht : t ∈ Icc a b) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hM : ∀ s ∈ Ioo a b, |conformableDerivWithin α f (Icc a b) s| ≤ M) :
    |f t - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b| ≤
      (M / (2 * α * (b ^ α - a ^ α))) * ((t ^ α - a ^ α) ^ 2 + (b ^ α - t ^ α) ^ 2) := by
  have hf_int := alphaFractionalIntegrable_conformableDerivWithin_of_bound hα ha hab hf hM
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hmont := montgomery_identity hα ha hab ht hf hf0 hf_int
  have hdiff : f t - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b =
      (α / (b ^ α - a ^ α)) * conformableIntegral α
        (fun s ↦ montgomeryKernel α a b t s * conformableDerivWithin α f (Icc a b) s) a b := by
    linarith [hmont]
  have hker_mul := alphaFractionalIntegrable_montgomeryKernel_mul (t := t) hα hf_int
  have hker_abs := (alphaFractionalIntegrable_montgomeryKernel (a := a) (b := b)
    (t := t) hα).abs.const_mul M
  have hmono : conformableIntegral α
      (fun s ↦ |montgomeryKernel α a b t s * conformableDerivWithin α f (Icc a b) s|) a b ≤
      conformableIntegral α (fun s ↦ M * |montgomeryKernel α a b t s|) a b := by
    rw [conformableIntegral_def, conformableIntegral_def]
    refine intervalIntegral.integral_mono_ae_restrict hab.le hker_mul.abs hker_abs ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (ae_ne_volume a),
      ae_restrict_of_ae (ae_ne_volume b)] with s hs hna hnb
    have hs_oo : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 (Ne.symm hna), lt_of_le_of_ne hs.2 hnb⟩
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (ha.trans hs.1) _)
    exact (mul_le_mul_of_nonneg_left (hM s hs_oo) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hbound : |f t - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b| ≤
      (α / (b ^ α - a ^ α)) *
        (M * (((t ^ α - a ^ α) ^ 2 + (b ^ α - t ^ α) ^ 2) / (2 * α ^ 2))) := by
    rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hα.le hden.le)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hα.le hden.le)
    calc |conformableIntegral α
          (fun s ↦ montgomeryKernel α a b t s * conformableDerivWithin α f (Icc a b) s) a b|
        ≤ conformableIntegral α
            (fun s ↦ |montgomeryKernel α a b t s * conformableDerivWithin α f (Icc a b) s|) a b :=
          abs_conformableIntegral_le hab.le ha
      _ ≤ conformableIntegral α (fun s ↦ M * |montgomeryKernel α a b t s|) a b := hmono
      _ = M * (((t ^ α - a ^ α) ^ 2 + (b ^ α - t ^ α) ^ 2) / (2 * α ^ 2)) := by
          rw [conformableIntegral_const_mul,
            conformableIntegral_abs_montgomeryKernel hα ha ht.1 ht.2]
  refine hbound.trans_eq ?_
  field_simp [hα.ne', hden.ne']

/-- **Conformable Ostrowski inequality** (`sSup` norm form) for `α > 0`, `0 ≤ a < b`, and
`t ∈ Icc a b`. -/
theorem fractional_ostrowski {α a b t : ℝ} {f : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (ht : t ∈ Icc a b) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hbdd : BddAbove ((fun s ↦ |conformableDerivWithin α f (Icc a b) s|) '' Ioo a b)) :
    |f t - (α / (b ^ α - a ^ α)) * conformableIntegral α f a b| ≤
      (sSup ((fun s ↦ |conformableDerivWithin α f (Icc a b) s|) '' Ioo a b) /
        (2 * α * (b ^ α - a ^ α))) * ((t ^ α - a ^ α) ^ 2 + (b ^ α - t ^ α) ^ 2) :=
  fractional_ostrowski_of_bound hα ha hab ht hf hf0
    fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩

private lemma conformableDerivWithin_conformableTime_Icc {α a b s : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a < b) (hs : s ∈ Icc a b) :
    conformableDerivWithin α (conformableTime α) (Icc a b) s = 1 :=
  (hasConformableDerivAt_conformableTime hα
    (ha.trans hs.1)).hasConformableDerivWithinAt.conformableDerivWithin
    (fun _ hx ↦ ha.trans hx.1) (uniqueDiffOn_Icc hab) hs

private lemma conformableIntegral_conformableTime {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    conformableIntegral α (conformableTime α) a b =
      ((b ^ α) ^ 2 - (a ^ α) ^ 2) / (2 * α ^ 2) := by
  have heq : conformableTime α = fun t ↦ α⁻¹ * (t ^ α - 0) ^ 1 := by
    ext t; simp only [conformableTime_def, sub_zero, pow_one]; ring
  rw [heq, conformableIntegral_const_mul, conformableIntegral_rpow_sub_pow 0 1 hα ha hb]
  field_simp [hα.ne']
  ring

/-- Exact equality witness for the conformable Ostrowski inequality using `f = conformableTime α`
at both endpoints `t = b` and `t = a`, where the derivative supremum equals `1`. -/
theorem fractional_ostrowski_equality_witness {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a < b) :
    sSup ((fun s ↦ |conformableDerivWithin α (conformableTime α) (Icc a b) s|) '' Ioo a b) = 1 ∧
      |conformableTime α b -
        (α / (b ^ α - a ^ α)) * conformableIntegral α (conformableTime α) a b| =
        (1 / (2 * α * (b ^ α - a ^ α))) * ((b ^ α - a ^ α) ^ 2 + (b ^ α - b ^ α) ^ 2) ∧
      |conformableTime α a -
        (α / (b ^ α - a ^ α)) * conformableIntegral α (conformableTime α) a b| =
        (1 / (2 * α * (b ^ α - a ^ α))) * ((a ^ α - a ^ α) ^ 2 + (b ^ α - a ^ α) ^ 2) := by
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have himg : (fun s ↦ |conformableDerivWithin α (conformableTime α) (Icc a b) s|) '' Ioo a b =
      {1} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [conformableDerivWithin_conformableTime_Icc hα ha hab (Ioo_subset_Icc_self hs), abs_one]
    · rintro rfl
      refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [conformableDerivWithin_conformableTime_Icc hα ha hab ⟨by linarith, by linarith⟩, abs_one]
  have hint := conformableIntegral_conformableTime hα ha (ha.trans hab.le)
  have hb_eq : conformableTime α b -
      (α / (b ^ α - a ^ α)) * conformableIntegral α (conformableTime α) a b =
      (b ^ α - a ^ α) / (2 * α) := by
    rw [hint, conformableTime_def]
    field_simp [hα.ne', hden.ne']
    ring
  have ha_eq : conformableTime α a -
      (α / (b ^ α - a ^ α)) * conformableIntegral α (conformableTime α) a b =
      -((b ^ α - a ^ α) / (2 * α)) := by
    rw [hint, conformableTime_def]
    field_simp [hα.ne', hden.ne']
    ring
  have hrhs : (b ^ α - a ^ α) / (2 * α) =
      (1 / (2 * α * (b ^ α - a ^ α))) * ((b ^ α - a ^ α) ^ 2 + (b ^ α - b ^ α) ^ 2) := by
    field_simp [hα.ne', hden.ne']
    ring
  have hrhs_a : (b ^ α - a ^ α) / (2 * α) =
      (1 / (2 * α * (b ^ α - a ^ α))) * ((a ^ α - a ^ α) ^ 2 + (b ^ α - a ^ α) ^ 2) := by
    field_simp [hα.ne', hden.ne']
    ring
  refine ⟨by rw [himg, csSup_singleton], ?_, ?_⟩
  · rw [hb_eq, abs_of_pos (div_pos hden (by positivity)), hrhs]
  · rw [ha_eq, abs_neg, abs_of_pos (div_pos hden (by positivity)), hrhs_a]

/-- Sharpness of the conformable Ostrowski inequality: no factor `c < 1` on the right-hand side
can hold uniformly, as witnessed by `f = conformableTime α` at `t = b`. -/
theorem fractional_ostrowski_sharp {α a b c : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hc : c < 1) :
    c * ((1 / (2 * α * (b ^ α - a ^ α))) * ((b ^ α - a ^ α) ^ 2 + (b ^ α - b ^ α) ^ 2)) <
      |conformableTime α b -
        (α / (b ^ α - a ^ α)) * conformableIntegral α (conformableTime α) a b| := by
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have heq := (fractional_ostrowski_equality_witness hα ha hab).2.1
  have hrhs_pos : 0 <
      (1 / (2 * α * (b ^ α - a ^ α))) * ((b ^ α - a ^ α) ^ 2 + (b ^ α - b ^ α) ^ 2) := by
    simp only [sub_self]
    positivity
  calc c * ((1 / (2 * α * (b ^ α - a ^ α))) * ((b ^ α - a ^ α) ^ 2 + (b ^ α - b ^ α) ^ 2))
      < 1 * ((1 / (2 * α * (b ^ α - a ^ α))) * ((b ^ α - a ^ α) ^ 2 + (b ^ α - b ^ α) ^ 2)) :=
        mul_lt_mul_of_pos_right hc hrhs_pos
    _ = |conformableTime α b -
          (α / (b ^ α - a ^ α)) * conformableIntegral α (conformableTime α) a b| := by
        rw [one_mul, heq]

end MontgomeryOstrowski

end Papers.arxiv_1409_5888
