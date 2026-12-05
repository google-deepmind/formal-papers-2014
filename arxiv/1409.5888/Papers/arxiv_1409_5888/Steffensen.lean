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


import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import PaperLib.Analysis.FractionalCalculus.ConformableExt

/-!
# Conformable Fractional Steffensen Inequality

Formalizes the Steffensen length `ℓ`, the kernel integral bounds, the conformable fractional
Steffensen inequality (both lower and upper bounds), an antitone-multiplier integrability helper,
and concrete witnesses demonstrating essentiality of nonnegativity and joint hypothesis
consistency from Douglas R. Anderson, *Taylor's formula and integral inequalities for conformable
fractional derivatives* (`arXiv:1409.5888v1`, `main.tex`,
lines 207–276). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1409_5888.steffensenLength`, `Papers.arxiv_1409_5888.steffensenLength_def`,
  `Papers.arxiv_1409_5888.steffensenLength_apply`,
  `Papers.arxiv_1409_5888.steffensenLength_mem_Icc`.
- `Papers.arxiv_1409_5888.steffensen_kernel_bounds`.
- `Papers.arxiv_1409_5888.alphaFractionalIntegrable_mul_of_antitoneOn`,
  `Papers.arxiv_1409_5888.fractional_steffensen`.
- `Papers.arxiv_1409_5888.fractional_steffensen_nonneg_essential`,
  `Papers.arxiv_1409_5888.fractional_steffensen_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1409.5888v1`, Section 2,
lines 207–276):
- Steffensen length (`\eqref{elldef}`, lines 222–224): `Papers.arxiv_1409_5888.steffensenLength`,
  `Papers.arxiv_1409_5888.steffensenLength_def`,
  `Papers.arxiv_1409_5888.steffensenLength_apply`,
  `Papers.arxiv_1409_5888.steffensenLength_mem_Icc`.
- Kernel integral bounds (`\eqref{gbds}`, lines 220–239):
  `Papers.arxiv_1409_5888.steffensen_kernel_bounds`.
- Fractional Steffensen inequality (`\label{t4}`, `\eqref{steff}`, lines 245–268):
  `Papers.arxiv_1409_5888.alphaFractionalIntegrable_mul_of_antitoneOn`,
  `Papers.arxiv_1409_5888.fractional_steffensen`.
- Essentiality of nonnegativity and positive witness (lines 272–276):
  `Papers.arxiv_1409_5888.fractional_steffensen_nonneg_essential`,
  `Papers.arxiv_1409_5888.fractional_steffensen_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped Interval

namespace Papers.arxiv_1409_5888

/-! ### Steffensen Length and Kernel Bounds -/

section SteffensenKernel

/-- Normalized Steffensen length `(α * (b - a) / (b ^ α - a ^ α)) * ∫_a^b g(t) d_α t`. -/
noncomputable def steffensenLength (α a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  (α * (b - a) / (b ^ α - a ^ α)) * conformableIntegral α g a b

/-- Function-level definitional identity for `steffensenLength`. -/
lemma steffensenLength_def (α a b : ℝ) :
    steffensenLength α a b =
      fun g ↦ (α * (b - a) / (b ^ α - a ^ α)) * conformableIntegral α g a b := rfl

/-- Pointwise evaluation of `steffensenLength`. -/
@[simp, grind =] theorem steffensenLength_apply (α a b : ℝ) (g : ℝ → ℝ) :
    steffensenLength α a b g =
      (α * (b - a) / (b ^ α - a ^ α)) * conformableIntegral α g a b := rfl

/-- For `α > 0`, `0 ≤ a < b`, and an `α`-fractionally integrable `g` taking values in `[0, 1]`,
`steffensenLength α a b g` lies in `[0, b - a]`. -/
theorem steffensenLength_mem_Icc {α a b : ℝ} {g : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a < b) (hg_int : AlphaFractionalIntegrable α g a b)
    (hg_mem : ∀ t ∈ Icc a b, g t ∈ Icc 0 1) :
    steffensenLength α a b g ∈ Icc 0 (b - a) := by
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hfac_nonneg : 0 ≤ α * (b - a) / (b ^ α - a ^ α) :=
    div_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hab.le)) hden.le
  have hnonneg : 0 ≤ conformableIntegral α g a b :=
    conformableIntegral_nonneg hab.le ha fun t ht ↦ (hg_mem t ht).1
  have hle : conformableIntegral α g a b ≤ (b ^ α - a ^ α) / α := by
    calc conformableIntegral α g a b
        ≤ conformableIntegral α (fun _ ↦ (1 : ℝ)) a b :=
          conformableIntegral_mono hab.le ha hg_int
            (ContinuousOn.alphaFractionalIntegrable hα continuousOn_const)
            fun t ht ↦ (hg_mem t ht).2
      _ = (b ^ α - a ^ α) / α := conformableIntegral_const_one hα
  rw [steffensenLength_apply]
  refine ⟨mul_nonneg hfac_nonneg hnonneg, ?_⟩
  calc (α * (b - a) / (b ^ α - a ^ α)) * conformableIntegral α g a b
      ≤ (α * (b - a) / (b ^ α - a ^ α)) * ((b ^ α - a ^ α) / α) :=
        mul_le_mul_of_nonneg_left hle hfac_nonneg
    _ = b - a := by
        field_simp [hα.ne', hden.ne']

/-- For `0 < α ≤ 1`, `0 ≤ a < b`, and an `α`-fractionally integrable `g : [a, b] → [0, 1]`, the
conformable integral of `g` on `[a, b]` is bounded below by the conformable integral of `1` on
`[b - ℓ, b]` and above by that on `[a, a + ℓ]`, where `ℓ = steffensenLength α a b g`. -/
theorem steffensen_kernel_bounds {α a b : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) (hg_int : AlphaFractionalIntegrable α g a b)
    (hg_mem : ∀ t ∈ Icc a b, g t ∈ Icc 0 1) :
    let ℓ := steffensenLength α a b g
    conformableIntegral α (fun _ ↦ 1) (b - ℓ) b ≤ conformableIntegral α g a b ∧
      conformableIntegral α g a b ≤ conformableIntegral α (fun _ ↦ 1) a (a + ℓ) := by
  intro ℓ
  have hℓ : ℓ ∈ Icc 0 (b - a) := steffensenLength_mem_Icc hα0 ha hab hg_int hg_mem
  have hba : 0 < b - a := sub_pos.mpr hab
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα0)
  have hlam0 : 0 ≤ ℓ / (b - a) := div_nonneg hℓ.1 hba.le
  have hlam1 : ℓ / (b - a) ≤ 1 := (div_le_one hba).mpr hℓ.2
  have h1lam0 : 0 ≤ 1 - ℓ / (b - a) := sub_nonneg.mpr hlam1
  have hsum : (1 - ℓ / (b - a)) + ℓ / (b - a) = 1 := by ring
  have hconc := Real.concaveOn_rpow hα0.le hα1
  have hcomb_b : (1 - ℓ / (b - a)) * b + (ℓ / (b - a)) * a = b - ℓ := by
    field_simp [hba.ne']; ring
  have hcomb_a : (1 - ℓ / (b - a)) * a + (ℓ / (b - a)) * b = a + ℓ := by
    field_simp [hba.ne']; ring
  have hleft_pow : (1 - ℓ / (b - a)) * b ^ α + (ℓ / (b - a)) * a ^ α ≤ (b - ℓ) ^ α := by
    simpa only [smul_eq_mul, hcomb_b] using
      hconc.2 (ha.trans hab.le) ha h1lam0 hlam0 hsum
  have hright_pow : (1 - ℓ / (b - a)) * a ^ α + (ℓ / (b - a)) * b ^ α ≤ (a + ℓ) ^ α := by
    simpa only [smul_eq_mul, hcomb_a] using
      hconc.2 ha (ha.trans hab.le) h1lam0 hlam0 hsum
  have hg_eq : conformableIntegral α g a b = (ℓ / (b - a)) * (b ^ α - a ^ α) / α := by
    change conformableIntegral α g a b =
      (steffensenLength α a b g / (b - a)) * (b ^ α - a ^ α) / α
    rw [steffensenLength_apply]
    field_simp [hα0.ne', hba.ne', hden.ne']
  have hid_b : (1 - ℓ / (b - a)) * b ^ α + (ℓ / (b - a)) * a ^ α =
      b ^ α - (ℓ / (b - a)) * (b ^ α - a ^ α) := by ring
  have hid_a : (1 - ℓ / (b - a)) * a ^ α + (ℓ / (b - a)) * b ^ α =
      a ^ α + (ℓ / (b - a)) * (b ^ α - a ^ α) := by ring
  rw [conformableIntegral_const_one hα0, conformableIntegral_const_one hα0, hg_eq]
  refine ⟨div_le_div_of_nonneg_right (by linarith [hleft_pow, hid_b]) hα0.le,
    div_le_div_of_nonneg_right (by linarith [hright_pow, hid_a]) hα0.le⟩

end SteffensenKernel

/-! ### Fractional Steffensen Inequality -/

section FractionalSteffensen

/-- Multiplying an `α`-fractionally integrable function by a function antitone on `[a, b]`
(`a ≤ b`) preserves `AlphaFractionalIntegrable`. -/
theorem alphaFractionalIntegrable_mul_of_antitoneOn {α a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) (hg : AlphaFractionalIntegrable α g a b) :
    AlphaFractionalIntegrable α (fun t ↦ f t * g t) a b := by
  have hf_int : IntervalIntegrable f volume a b :=
    (uIcc_of_le hab ▸ hf).intervalIntegrable
  let C : ℝ := max |f a| |f b|
  rw [alphaFractionalIntegrable_iff] at hg ⊢
  refine (hg.norm.const_mul C).mono_fun'
    ((hf_int.aestronglyMeasurable_restrict_uIoc.mul
      hg.aestronglyMeasurable_restrict_uIoc).congr
        (ae_of_all _ fun t ↦ by dsimp only [Pi.mul_apply]; ring)) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have hti : t ∈ Icc a b := uIcc_of_le hab ▸ uIoc_subset_uIcc ht
  have hbound : |f t| ≤ C := abs_le.mpr
    ⟨(neg_le_neg (le_max_right _ _)).trans
        ((neg_abs_le _).trans (hf hti ⟨hab, le_rfl⟩ hti.2)),
     (hf ⟨le_rfl, hab⟩ hti hti.1).trans ((le_abs_self _).trans (le_max_left _ _))⟩
  calc ‖(f t * g t) * t ^ (α - 1)‖
      = |f t| * ‖g t * t ^ (α - 1)‖ := by
        rw [mul_assoc, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    _ ≤ C * ‖g t * t ^ (α - 1)‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

private lemma fractional_steffensen_left {α a b c : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (ha : 0 ≤ a) (hab : a < b) (hc : c ∈ Icc a b) (hfc : 0 ≤ f c)
    (hf_anti : AntitoneOn f (Icc a b)) (hf_int : AlphaFractionalIntegrable α f a b)
    (hg_int : AlphaFractionalIntegrable α g a b)
    (hfg_int : AlphaFractionalIntegrable α (fun t ↦ f t * g t) a b)
    (hg_mem : ∀ t ∈ Icc a b, g t ∈ Icc 0 1)
    (hker : conformableIntegral α (fun _ ↦ 1) c b ≤ conformableIntegral α g a b) :
    conformableIntegral α f c b ≤ conformableIntegral α (fun t ↦ f t * g t) a b := by
  have hc_u : c ∈ [[a, b]] := uIcc_of_le hab.le ▸ hc
  have h1_cb : AlphaFractionalIntegrable α (fun _ ↦ (1 : ℝ)) c b :=
    ContinuousOn.alphaFractionalIntegrable hα continuousOn_const
  have hf_cb := hf_int.mono_set (uIcc_subset_uIcc_right hc_u)
  have hg_ac := hg_int.mono_set (uIcc_subset_uIcc_left hc_u)
  have hg_cb := hg_int.mono_set (uIcc_subset_uIcc_right hc_u)
  have hfg_ac := hfg_int.mono_set (uIcc_subset_uIcc_left hc_u)
  have hfg_cb := hfg_int.mono_set (uIcc_subset_uIcc_right hc_u)
  have hsplit_fg := conformableIntegral_add_adjacent hfg_ac hfg_cb
  have hsplit_g := conformableIntegral_add_adjacent hg_ac hg_cb
  have hmono_cb : conformableIntegral α (f - fun t ↦ f t * g t) c b ≤
      conformableIntegral α (fun t ↦ f c * ((1 : ℝ) - g t)) c b := by
    refine conformableIntegral_mono hc.2 (ha.trans hc.1) (hf_cb.sub hfg_cb)
      ((h1_cb.sub hg_cb).const_mul (f c)) fun t ht ↦ ?_
    have htab : t ∈ Icc a b := ⟨hc.1.trans ht.1, ht.2⟩
    have h1g : 0 ≤ 1 - g t := sub_nonneg.mpr (hg_mem t htab).2
    calc (f - fun t ↦ f t * g t) t
        = f t * (1 - g t) := by dsimp only [Pi.sub_apply]; ring
      _ ≤ f c * (1 - g t) := mul_le_mul_of_nonneg_right (hf_anti hc htab ht.1) h1g
  have hmono_ac : conformableIntegral α (fun t ↦ f c * g t) a c ≤
      conformableIntegral α (fun t ↦ f t * g t) a c := by
    refine conformableIntegral_mono hc.1 ha (hg_ac.const_mul (f c)) hfg_ac fun t ht ↦ ?_
    have htab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hc.2⟩
    exact mul_le_mul_of_nonneg_right (hf_anti htab hc ht.2) (hg_mem t htab).1
  have hmid : conformableIntegral α (fun t ↦ f c * ((1 : ℝ) - g t)) c b ≤
      conformableIntegral α (fun t ↦ f c * g t) a c := by
    rw [show (fun t ↦ f c * ((1 : ℝ) - g t)) = fun t ↦ f c * (((fun _ : ℝ ↦ (1 : ℝ)) - g) t)
        from rfl,
      conformableIntegral_const_mul, conformableIntegral_sub h1_cb hg_cb,
      conformableIntegral_const_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [hker, hsplit_g]) hfc
  rw [conformableIntegral_sub hf_cb hfg_cb] at hmono_cb
  linarith [hsplit_fg, hmono_cb, hmid, hmono_ac]

private lemma fractional_steffensen_right {α a b c : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (ha : 0 ≤ a) (hab : a < b) (hc : c ∈ Icc a b) (hfc : 0 ≤ f c)
    (hf_anti : AntitoneOn f (Icc a b)) (hf_int : AlphaFractionalIntegrable α f a b)
    (hg_int : AlphaFractionalIntegrable α g a b)
    (hfg_int : AlphaFractionalIntegrable α (fun t ↦ f t * g t) a b)
    (hg_mem : ∀ t ∈ Icc a b, g t ∈ Icc 0 1)
    (hker : conformableIntegral α g a b ≤ conformableIntegral α (fun _ ↦ 1) a c) :
    conformableIntegral α (fun t ↦ f t * g t) a b ≤ conformableIntegral α f a c := by
  have hc_u : c ∈ [[a, b]] := uIcc_of_le hab.le ▸ hc
  have h1_ac : AlphaFractionalIntegrable α (fun _ ↦ (1 : ℝ)) a c :=
    ContinuousOn.alphaFractionalIntegrable hα continuousOn_const
  have hf_ac := hf_int.mono_set (uIcc_subset_uIcc_left hc_u)
  have hg_ac := hg_int.mono_set (uIcc_subset_uIcc_left hc_u)
  have hg_cb := hg_int.mono_set (uIcc_subset_uIcc_right hc_u)
  have hfg_ac := hfg_int.mono_set (uIcc_subset_uIcc_left hc_u)
  have hfg_cb := hfg_int.mono_set (uIcc_subset_uIcc_right hc_u)
  have hsplit_fg := conformableIntegral_add_adjacent hfg_ac hfg_cb
  have hsplit_g := conformableIntegral_add_adjacent hg_ac hg_cb
  have hmono_cb : conformableIntegral α (fun t ↦ f t * g t) c b ≤
      conformableIntegral α (fun t ↦ f c * g t) c b := by
    refine conformableIntegral_mono hc.2 (ha.trans hc.1) hfg_cb (hg_cb.const_mul (f c))
      fun t ht ↦ ?_
    have htab : t ∈ Icc a b := ⟨hc.1.trans ht.1, ht.2⟩
    exact mul_le_mul_of_nonneg_right (hf_anti hc htab ht.1) (hg_mem t htab).1
  have hmono_ac : conformableIntegral α (fun t ↦ f c * ((1 : ℝ) - g t)) a c ≤
      conformableIntegral α (f - fun t ↦ f t * g t) a c := by
    refine conformableIntegral_mono hc.1 ha ((h1_ac.sub hg_ac).const_mul (f c))
      (hf_ac.sub hfg_ac) fun t ht ↦ ?_
    have htab : t ∈ Icc a b := ⟨ht.1, ht.2.trans hc.2⟩
    have h1g : 0 ≤ 1 - g t := sub_nonneg.mpr (hg_mem t htab).2
    calc f c * ((1 : ℝ) - g t)
        ≤ f t * (1 - g t) := mul_le_mul_of_nonneg_right (hf_anti htab hc ht.2) h1g
      _ = (f - fun t ↦ f t * g t) t := by dsimp only [Pi.sub_apply]; ring
  have hmid : conformableIntegral α (fun t ↦ f c * g t) c b ≤
      conformableIntegral α (fun t ↦ f c * ((1 : ℝ) - g t)) a c := by
    rw [show (fun t ↦ f c * ((1 : ℝ) - g t)) = fun t ↦ f c * (((fun _ : ℝ ↦ (1 : ℝ)) - g) t)
        from rfl,
      conformableIntegral_const_mul, conformableIntegral_const_mul,
      conformableIntegral_sub h1_ac hg_ac]
    exact mul_le_mul_of_nonneg_left (by linarith [hker, hsplit_g]) hfc
  rw [conformableIntegral_sub hf_ac hfg_ac] at hmono_ac
  linarith [hsplit_fg, hmono_cb, hmid, hmono_ac]

/-- **Conformable fractional Steffensen inequality**: for `0 < α ≤ 1`, `0 ≤ a < b`, a
nonnegative antitone function `f` on `[a, b]`, and an `α`-fractionally integrable function
`g : [a, b] → [0, 1]`, the conformable integral of `f * g` on `[a, b]` lies between the
conformable integrals of `f` on `[b - ℓ, b]` and `[a, a + ℓ]`, where
`ℓ = steffensenLength α a b g`. -/
theorem fractional_steffensen {α a b : ℝ} {f g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) (hf_nonneg : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hf_anti : AntitoneOn f (Icc a b)) (hg_int : AlphaFractionalIntegrable α g a b)
    (hg_mem : ∀ t ∈ Icc a b, g t ∈ Icc 0 1) :
    conformableIntegral α f (b - steffensenLength α a b g) b ≤
        conformableIntegral α (fun t ↦ f t * g t) a b ∧
      conformableIntegral α (fun t ↦ f t * g t) a b ≤
        conformableIntegral α f a (a + steffensenLength α a b g) := by
  have hℓ : steffensenLength α a b g ∈ Icc 0 (b - a) :=
    steffensenLength_mem_Icc hα0 ha hab hg_int hg_mem
  have hker := steffensen_kernel_bounds hα0 hα1 ha hab hg_int hg_mem
  have hf_int : AlphaFractionalIntegrable α f a b :=
    AntitoneOn.alphaFractionalIntegrable hα0 (uIcc_of_le hab.le ▸ hf_anti)
  have hfg_int : AlphaFractionalIntegrable α (fun t ↦ f t * g t) a b :=
    alphaFractionalIntegrable_mul_of_antitoneOn hab.le hf_anti hg_int
  have hbl_mem : b - steffensenLength α a b g ∈ Icc a b := ⟨by linarith [hℓ.2], by linarith [hℓ.1]⟩
  have hal_mem : a + steffensenLength α a b g ∈ Icc a b := ⟨by linarith [hℓ.1], by linarith [hℓ.2]⟩
  exact ⟨fractional_steffensen_left hα0 ha hab hbl_mem (hf_nonneg _ hbl_mem) hf_anti hf_int
      hg_int hfg_int hg_mem hker.1,
    fractional_steffensen_right hα0 ha hab hal_mem (hf_nonneg _ hal_mem) hf_anti hf_int
      hg_int hfg_int hg_mem hker.2⟩

end FractionalSteffensen

/-! ### Essentiality of Nonnegativity and Positive Witness -/

section Witnesses

/-- Counterexample showing nonnegativity of `f` is essential for the fractional Steffensen
inequality: for `a = 0`, `b = 1`, `α = 1 / 2`, `g = 1 / 2`, and `f = -1`, the Steffensen length
is `1 / 2` and `∫_0^1 f(t) g(t) d_{1/2} t = -1 < -2 + √2 = ∫_{1/2}^1 f(t) d_{1/2} t`. -/
theorem fractional_steffensen_nonneg_essential :
    steffensenLength (1 / 2) 0 1 (fun _ ↦ 1 / 2) = 1 / 2 ∧
      conformableIntegral (1 / 2) (fun _ ↦ (-1 : ℝ)) (1 - 1 / 2) 1 = -2 + Real.sqrt 2 ∧
      conformableIntegral (1 / 2) (fun _ ↦ (-1 : ℝ) * (1 / 2 : ℝ)) 0 1 = -1 ∧
      (-1 : ℝ) < -2 + Real.sqrt 2 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hint_g : conformableIntegral (1 / 2) (fun _ ↦ (1 / 2 : ℝ)) 0 1 = 1 := by
    rw [show (fun _ : ℝ ↦ (1 / 2 : ℝ)) = fun _ ↦ (1 / 2 : ℝ) * (1 : ℝ) by ext; ring,
      conformableIntegral_const_mul, conformableIntegral_const_one hα]
    norm_num
  have hlen : steffensenLength (1 / 2) 0 1 (fun _ ↦ 1 / 2) = 1 / 2 := by
    rw [steffensenLength_apply, hint_g]
    norm_num
  have hhalf_rpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one,
      div_eq_div_iff (by positivity) (by norm_num), one_mul, ← sq, Real.sq_sqrt (by norm_num)]
  have hleft : conformableIntegral (1 / 2) (fun _ ↦ (-1 : ℝ)) (1 - 1 / 2) 1 =
      -2 + Real.sqrt 2 := by
    rw [show (fun _ : ℝ ↦ (-1 : ℝ)) = fun _ ↦ (-1 : ℝ) * (1 : ℝ) by ext; ring,
      conformableIntegral_const_mul, conformableIntegral_const_one hα,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.one_rpow, hhalf_rpow]
    ring
  have hmid : conformableIntegral (1 / 2) (fun _ ↦ (-1 : ℝ) * (1 / 2 : ℝ)) 0 1 = -1 := by
    rw [conformableIntegral_const_mul, hint_g]
    norm_num
  have hlt : (-1 : ℝ) < -2 + Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact ⟨hlen, hleft, hmid, hlt⟩

/-- Non-constant positive witness (`a = 0`, `b = 1`, `α = 1 / 2`, `f t = 1 - t`, `g t = t`)
verifying that all hypotheses of `fractional_steffensen` are jointly satisfiable. -/
theorem fractional_steffensen_witness :
    conformableIntegral (1 / 2) (fun t ↦ 1 - t)
        (1 - steffensenLength (1 / 2) 0 1 (fun t ↦ t)) 1 ≤
      conformableIntegral (1 / 2) (fun t ↦ (1 - t) * t) 0 1 ∧
    conformableIntegral (1 / 2) (fun t ↦ (1 - t) * t) 0 1 ≤
      conformableIntegral (1 / 2) (fun t ↦ 1 - t) 0
        (0 + steffensenLength (1 / 2) 0 1 (fun t ↦ t)) :=
  fractional_steffensen (by norm_num) (by norm_num) le_rfl zero_lt_one
    (fun _ ht ↦ sub_nonneg.mpr ht.2) (fun _ _ _ _ h ↦ sub_le_sub_left h 1)
    (ContinuousOn.alphaFractionalIntegrable (by norm_num) continuousOn_id)
    (fun _ ht ↦ ht)

end Witnesses

end Papers.arxiv_1409_5888
