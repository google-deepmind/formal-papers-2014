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

public import Papers.arxiv_1409_5888.TaylorRemainder

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conformable Fractional Chebyshev and Hermite–Hadamard II Inequalities

Formalizes Section 5 of Douglas R. Anderson, *Taylor's formula and integral inequalities for
conformable fractional derivatives* (`arXiv:1409.5888v1`, `main.tex`,
lines 456–537): the conformable fractional Chebyshev integral inequality for synchronous and
asynchronous monotone functions (Theorem 5.1), its Taylor-remainder integral
bounds for functions whose `(n + 1)`-th conformable derivative is monotone or antitone
(Theorem 5.2), the resulting second conformable Hermite–Hadamard inequality
(Corollary 5.3), and intended-domain witnesses. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for arbitrary orders `α > 0`,
generalizing the source restriction `α ∈ (0, 1]`.

## Main declarations

- **Theorem 5.1**: `fractional_chebyshev`, `fractional_chebyshev_anti`,
  `fractional_chebyshev_Ici`, `fractional_chebyshev_anti_Ici`.
- **Theorem 5.2**: `fractional_chebyshev_taylorRemainder_mono`,
  `fractional_chebyshev_taylorRemainder_anti`, `fractional_chebyshev_taylorRemainder_mono_Ici`,
  `fractional_chebyshev_taylorRemainder_anti_Ici`.
- **Corollary 5.3 (`\label{hhII}`, `\eqref{hermite3}`)**: `fractional_hermite_hadamard_two_mono`,
  `fractional_hermite_hadamard_two_anti`, `fractional_hermite_hadamard_two_mono_Ici`,
  `fractional_hermite_hadamard_two_anti_Ici`.
- **Intended-domain witnesses**: `fractional_chebyshev_witness`,
  `fractional_chebyshev_taylorRemainder_witness`, `fractional_hermite_hadamard_two_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped Interval

namespace Papers.arxiv_1409_5888

/-! ### Conformable Fractional Chebyshev Inequality -/

section ChebyshevInequality

private lemma integrableOn_Ioc_of_monotoneOn_or_antitoneOn {A B : ℝ} {F : ℝ → ℝ} (hAB : A ≤ B)
    (hF : MonotoneOn F (Icc A B) ∨ AntitoneOn F (Icc A B)) :
    Integrable F (volume.restrict (Ioc A B)) := by
  have hF_u : MonotoneOn F [[A, B]] ∨ AntitoneOn F [[A, B]] := by rwa [uIcc_of_le hAB]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).mp
    (hF_u.elim MonotoneOn.intervalIntegrable AntitoneOn.intervalIntegrable)

private lemma norm_le_of_monotoneOn_or_antitoneOn {A B u : ℝ} {F : ℝ → ℝ}
    (hF : MonotoneOn F (Icc A B) ∨ AntitoneOn F (Icc A B)) (hu : u ∈ Icc A B) :
    ‖F u‖ ≤ max |F A| |F B| := by
  rw [Real.norm_eq_abs, abs_le]
  have hAB : A ≤ B := hu.1.trans hu.2
  rcases hF with hmono | hanti
  · exact ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (hmono ⟨le_rfl, hAB⟩ hu hu.1)),
      (hmono hu ⟨hAB, le_rfl⟩ hu.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · exact ⟨(neg_le_neg (le_max_right _ _)).trans
        ((neg_abs_le _).trans (hanti hu ⟨hAB, le_rfl⟩ hu.2)),
      (hanti ⟨le_rfl, hAB⟩ hu hu.1).trans ((le_abs_self _).trans (le_max_left _ _))⟩

private lemma classical_chebyshev_interval {A B : ℝ} {F G : ℝ → ℝ} (hAB : A ≤ B)
    (hFG : (MonotoneOn F (Icc A B) ∧ MonotoneOn G (Icc A B)) ∨
      (AntitoneOn F (Icc A B) ∧ AntitoneOn G (Icc A B))) :
    (∫ u in A..B, F u) * (∫ u in A..B, G u) ≤ (B - A) * (∫ u in A..B, F u * G u) := by
  have hF_ma := hFG.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hG_ma := hFG.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
  let μ : Measure ℝ := volume.restrict (Ioc A B)
  have hF_int : Integrable F μ := integrableOn_Ioc_of_monotoneOn_or_antitoneOn hAB hF_ma
  have hG_int : Integrable G μ := integrableOn_Ioc_of_monotoneOn_or_antitoneOn hAB hG_ma
  have hFG_int : Integrable (fun u ↦ F u * G u) μ :=
    hG_int.bdd_mul (c := max |F A| |F B|) hF_int.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioc |>.mono fun _ hu ↦
        norm_le_of_monotoneOn_or_antitoneOn hF_ma (Ioc_subset_Icc_self hu))
  have hi1 : Integrable (fun z : ℝ × ℝ ↦ F z.1 * G z.1) (μ.prod μ) := hFG_int.comp_fst μ
  have hi2 : Integrable (fun z : ℝ × ℝ ↦ F z.1 * G z.2) (μ.prod μ) := hF_int.mul_prod hG_int
  have hi3 : Integrable (fun z : ℝ × ℝ ↦ F z.2 * G z.1) (μ.prod μ) :=
    (hG_int.mul_prod hF_int).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hi4 : Integrable (fun z : ℝ × ℝ ↦ F z.2 * G z.2) (μ.prod μ) := hFG_int.comp_snd μ
  have h_nonneg : 0 ≤ ∫ z : ℝ × ℝ, (F z.1 - F z.2) * (G z.1 - G z.2) ∂(μ.prod μ) := by
    refine integral_nonneg_of_ae ?_
    have hae : ∀ᵐ z : ℝ × ℝ ∂(μ.prod μ), z ∈ Ioc A B ×ˢ Ioc A B := by
      dsimp only [μ]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with z hz
    have hz1 := Ioc_subset_Icc_self hz.1
    have hz2 := Ioc_subset_Icc_self hz.2
    rcases hFG with ⟨hFm, hGm⟩ | ⟨hFa, hGa⟩
    · rcases le_total z.1 z.2 with h12 | h21
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hFm hz1 hz2 h12)) (sub_nonpos.mpr (hGm hz1 hz2 h12))
      · exact mul_nonneg (sub_nonneg.mpr (hFm hz2 hz1 h21)) (sub_nonneg.mpr (hGm hz2 hz1 h21))
    · rcases le_total z.1 z.2 with h12 | h21
      · exact mul_nonneg (sub_nonneg.mpr (hFa hz1 hz2 h12)) (sub_nonneg.mpr (hGa hz1 hz2 h12))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hFa hz2 hz1 h21)) (sub_nonpos.mpr (hGa hz2 hz1 h21))
  have h_expand : ∫ z : ℝ × ℝ, (F z.1 - F z.2) * (G z.1 - G z.2) ∂(μ.prod μ) =
      (∫ z : ℝ × ℝ, F z.1 * G z.1 ∂(μ.prod μ)) -
      (∫ z : ℝ × ℝ, F z.1 * G z.2 ∂(μ.prod μ)) -
      (∫ z : ℝ × ℝ, F z.2 * G z.1 ∂(μ.prod μ)) +
      (∫ z : ℝ × ℝ, F z.2 * G z.2 ∂(μ.prod μ)) := by
    have h12 : Integrable (fun z : ℝ × ℝ ↦ F z.1 * G z.1 - F z.1 * G z.2) (μ.prod μ) := hi1.sub hi2
    have h123 : Integrable (fun z : ℝ × ℝ ↦ F z.1 * G z.1 - F z.1 * G z.2 - F z.2 * G z.1)
        (μ.prod μ) := h12.sub hi3
    rw [show ∫ z : ℝ × ℝ, (F z.1 - F z.2) * (G z.1 - G z.2) ∂(μ.prod μ) =
          ∫ z : ℝ × ℝ, (F z.1 * G z.1 - F z.1 * G z.2 - F z.2 * G z.1) + F z.2 * G z.2
            ∂(μ.prod μ) from integral_congr_ae (ae_of_all _ fun z ↦ by ring),
      integral_add h123 hi4, integral_sub h12 hi3, integral_sub hi1 hi2]
  have h_one : ∫ _, (1 : ℝ) ∂μ = B - A := by
    simp [μ, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hAB)]
  have h_eval1 : ∫ z : ℝ × ℝ, F z.1 * G z.1 ∂(μ.prod μ) = (∫ u, F u * G u ∂μ) * (B - A) := by
    simpa only [mul_one, h_one] using
      integral_prod_mul (μ := μ) (ν := μ) (fun u ↦ F u * G u) (fun _ ↦ 1)
  have h_eval2 : ∫ z : ℝ × ℝ, F z.1 * G z.2 ∂(μ.prod μ) = (∫ u, F u ∂μ) * (∫ v, G v ∂μ) :=
    integral_prod_mul (μ := μ) (ν := μ) F G
  have h_eval3 : ∫ z : ℝ × ℝ, F z.2 * G z.1 ∂(μ.prod μ) = (∫ u, G u ∂μ) * (∫ v, F v ∂μ) := by
    simpa only [mul_comm (F _) (G _)] using integral_prod_mul (μ := μ) (ν := μ) G F
  have h_eval4 : ∫ z : ℝ × ℝ, F z.2 * G z.2 ∂(μ.prod μ) = (B - A) * (∫ v, F v * G v ∂μ) := by
    simpa only [one_mul, h_one] using
      integral_prod_mul (μ := μ) (ν := μ) (fun _ ↦ 1) (fun v ↦ F v * G v)
  rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hAB,
    intervalIntegral.integral_of_le hAB]
  change (∫ u, F u ∂μ) * (∫ u, G u ∂μ) ≤ (B - A) * (∫ u, F u * G u ∂μ)
  rw [h_expand, h_eval1, h_eval2, h_eval3, h_eval4] at h_nonneg
  linarith

private lemma conformableInvTime_mem_Icc {α a b u : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ∈ Icc (conformableTime α a) (conformableTime α b)) :
    conformableInvTime α u ∈ Icc a b := by
  have hm := (strictMonoOn_conformableInvTime hα).monotoneOn
  have ha_t := conformableTime_nonneg hα ha
  exact ⟨by simpa [conformableInvTime_conformableTime hα ha] using hm ha_t (ha_t.trans hu.1) hu.1,
    by simpa [conformableInvTime_conformableTime hα hb] using
      hm (ha_t.trans hu.1) (conformableTime_nonneg hα hb) hu.2⟩

private lemma monotoneOn_comp_conformableInvTime {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : MonotoneOn f (Icc a b)) :
    MonotoneOn (f ∘ conformableInvTime α) (Icc (conformableTime α a) (conformableTime α b)) :=
  fun _ hu _ hv huv ↦ hf (conformableInvTime_mem_Icc hα ha hb hu)
    (conformableInvTime_mem_Icc hα ha hb hv)
    ((strictMonoOn_conformableInvTime hα).monotoneOn
      ((conformableTime_nonneg hα ha).trans hu.1) ((conformableTime_nonneg hα ha).trans hv.1) huv)

private lemma antitoneOn_comp_conformableInvTime {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : AntitoneOn f (Icc a b)) :
    AntitoneOn (f ∘ conformableInvTime α) (Icc (conformableTime α a) (conformableTime α b)) :=
  fun _ hu _ hv huv ↦ hf (conformableInvTime_mem_Icc hα ha hb hu)
    (conformableInvTime_mem_Icc hα ha hb hv)
    ((strictMonoOn_conformableInvTime hα).monotoneOn
      ((conformableTime_nonneg hα ha).trans hu.1) ((conformableTime_nonneg hα ha).trans hv.1) huv)

/-- **Conformable Fractional Chebyshev Inequality (Synchronous Case)**: for `α > 0`, `0 ≤ a < b`,
and `f, g` either both monotone or both antitone on `[a, b]`,
`(α / (b ^ α - a ^ α)) * ∫_a^b f(t) d_α t * ∫_a^b g(t) d_α t ≤ ∫_a^b f(t) g(t) d_α t`. -/
theorem fractional_chebyshev {α a b : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hfg : (MonotoneOn f (Icc a b) ∧ MonotoneOn g (Icc a b)) ∨
      (AntitoneOn f (Icc a b) ∧ AntitoneOn g (Icc a b))) :
    (α / (b ^ α - a ^ α)) * conformableIntegral α f a b * conformableIntegral α g a b ≤
      conformableIntegral α (fun t ↦ f t * g t) a b := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hcl := classical_chebyshev_interval
    ((strictMonoOn_conformableTime hα).monotoneOn ha hb hab.le)
    (hfg.elim
      (fun h ↦ Or.inl ⟨monotoneOn_comp_conformableInvTime hα ha hb h.1,
        monotoneOn_comp_conformableInvTime hα ha hb h.2⟩)
      (fun h ↦ Or.inr ⟨antitoneOn_comp_conformableInvTime hα ha hb h.1,
        antitoneOn_comp_conformableInvTime hα ha hb h.2⟩))
  simp only [Function.comp_apply] at hcl
  rw [← conformableIntegral_eq_integral_comp (f := f) hα ha hb,
    ← conformableIntegral_eq_integral_comp (f := g) hα ha hb,
    ← conformableIntegral_eq_integral_comp (f := fun t ↦ f t * g t) hα ha hb] at hcl
  have hdiff_pos : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  rw [show conformableTime α b - conformableTime α a = (b ^ α - a ^ α) / α by
    simp only [conformableTime_def, sub_div] ] at hcl
  have hmul := mul_le_mul_of_nonneg_left hcl (div_nonneg hα.le hdiff_pos.le)
  have hcancel : (α / (b ^ α - a ^ α)) * (((b ^ α - a ^ α) / α) *
      conformableIntegral α (fun t ↦ f t * g t) a b) =
      conformableIntegral α (fun t ↦ f t * g t) a b := by field_simp [hα.ne', hdiff_pos.ne']
  linarith [hmul, hcancel]

/-- **Conformable Fractional Chebyshev Inequality (Asynchronous Case)**: for `α > 0`, `0 ≤ a < b`,
and one of `f, g` monotone and the other antitone on `[a, b]`,
`∫_a^b f(t) g(t) d_α t ≤ (α / (b ^ α - a ^ α)) * ∫_a^b f(t) d_α t * ∫_a^b g(t) d_α t`. -/
theorem fractional_chebyshev_anti {α a b : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hfg : (MonotoneOn f (Icc a b) ∧ AntitoneOn g (Icc a b)) ∨
      (AntitoneOn f (Icc a b) ∧ MonotoneOn g (Icc a b))) :
    conformableIntegral α (fun t ↦ f t * g t) a b ≤
      (α / (b ^ α - a ^ α)) * conformableIntegral α f a b * conformableIntegral α g a b := by
  have h := fractional_chebyshev hα ha hab
    (hfg.elim (fun h ↦ Or.inl ⟨h.1, h.2.neg⟩) (fun h ↦ Or.inr ⟨h.1, h.2.neg⟩))
  change (α / (b ^ α - a ^ α)) * conformableIntegral α f a b * conformableIntegral α (-g) a b ≤
    conformableIntegral α (fun t ↦ f t * (-g) t) a b at h
  rw [conformableIntegral_neg,
    show (fun t ↦ f t * (-g) t) = -(fun t ↦ f t * g t) by ext t; simp [mul_neg],
    conformableIntegral_neg] at h
  linarith

/-- Global `[0, ∞)` synchronous conformable Chebyshev inequality. -/
theorem fractional_chebyshev_Ici {α a b : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hfg : (MonotoneOn f (Ici 0) ∧ MonotoneOn g (Ici 0)) ∨
      (AntitoneOn f (Ici 0) ∧ AntitoneOn g (Ici 0))) :
    (α / (b ^ α - a ^ α)) * conformableIntegral α f a b * conformableIntegral α g a b ≤
      conformableIntegral α (fun t ↦ f t * g t) a b := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ hx ↦ ha.trans hx.1
  exact fractional_chebyshev hα ha hab
    (hfg.elim (fun h ↦ Or.inl ⟨h.1.mono hsub, h.2.mono hsub⟩)
      (fun h ↦ Or.inr ⟨h.1.mono hsub, h.2.mono hsub⟩))

/-- Global `[0, ∞)` asynchronous conformable Chebyshev inequality. -/
theorem fractional_chebyshev_anti_Ici {α a b : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hfg : (MonotoneOn f (Ici 0) ∧ AntitoneOn g (Ici 0)) ∨
      (AntitoneOn f (Ici 0) ∧ MonotoneOn g (Ici 0))) :
    conformableIntegral α (fun t ↦ f t * g t) a b ≤
      (α / (b ^ α - a ^ α)) * conformableIntegral α f a b * conformableIntegral α g a b := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ hx ↦ ha.trans hx.1
  exact fractional_chebyshev_anti hα ha hab
    (hfg.elim (fun h ↦ Or.inl ⟨h.1.mono hsub, h.2.mono hsub⟩)
      (fun h ↦ Or.inr ⟨h.1.mono hsub, h.2.mono hsub⟩))

end ChebyshevInequality

/-! ### Chebyshev Bounds for Conformable Taylor Remainders and Hermite–Hadamard II -/

section TaylorRemainderChebyshev

private lemma antitoneOn_kernel_Icc {α a b : ℝ} (n : ℕ) (hα : 0 < α) (ha : 0 ≤ a) :
    AntitoneOn (fun t : ℝ ↦ (1 / (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1))
      (Icc a b) := fun x hx y hy hxy ↦
  mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀
      (div_nonneg (sub_nonneg.mpr (rpow_le_rpow (ha.trans hy.1) hy.2 hα.le)) hα.le)
      (div_le_div_of_nonneg_right
        (sub_le_sub_left (rpow_le_rpow (ha.trans hx.1) hxy hα.le) _) hα.le) (n + 1))
    (by positivity)

private lemma hasConformableDerivAt_iterated_Ioo {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasConformableDerivAt α (iteratedConformableDerivWithin α n f (Icc a b))
      (iteratedConformableDerivWithin α (n + 1) f (Icc a b) t) t := by
  have ht_pos : 0 < t := ha.trans_lt ht.1
  obtain ⟨d, hd⟩ := hf n (Nat.lt_succ_self n) t (Ioo_subset_Icc_self ht)
  rw [iteratedConformableDerivWithin_succ_left,
    hd.conformableDerivWithin_of_pos ht_pos (uniqueDiffOn_Icc hab t (Ioo_subset_Icc_self ht))]
  exact (hasConformableDerivAt_iff_hasDerivAt ht_pos).mpr
    ((hd.hasDerivWithinAt ht_pos).hasDerivAt (Icc_mem_nhds ht.1 ht.2))

private lemma conformableIntegral_iterated_succ_Icc {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hf_int :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) a b) :
    conformableIntegral α (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) a b =
      iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) a := by
  have hg_cont : ContinuousOn (iteratedConformableDerivWithin α n f (Icc a b)) [[a, b]] := by
    rw [uIcc_of_le hab.le]
    exact hf.continuousOn_Icc ha hab (Nat.lt_succ_self n) fun h0 _ ↦ hf0 (le_antisymm h0.1 ha)
  refine conformableIntegral_eq_sub_of_hasConformableDerivAt hα ha (ha.trans hab.le) hg_cont
    (fun t ht ↦ hasConformableDerivAt_iterated_Ioo ha hab hf ?_) hf_int
  rwa [min_eq_left hab.le, max_eq_right hab.le] at ht

private lemma conformableIntegral_kernel_Icc {α a b : ℝ} (n : ℕ) (hα : 0 < α)
    (ha : 0 ≤ a) (hab : a < b) :
    conformableIntegral α
        (fun t : ℝ ↦ (1 / (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1)) a b =
      ((b ^ α - a ^ α) / α) ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := by
  rw [show (fun t : ℝ ↦ (1 / (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1)) =
        fun t ↦ (1 / ((Nat.factorial (n + 1) : ℝ) * α ^ (n + 1))) * (b ^ α - t ^ α) ^ (n + 1) by
      ext t; rw [div_pow]; ring,
    conformableIntegral_const_mul,
    conformableIntegral_sub_rpow_pow (b ^ α) (n + 1) hα ha (ha.trans hab.le)]
  have hαn : α ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hα.ne'
  have hfac : (Nat.factorial (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  rw [sub_self, zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero, div_pow,
    pow_succ (b ^ α - a ^ α) (n + 1), pow_succ α (n + 1)]
  field_simp [hα.ne', hαn, hfac, hn2]
  rw [Nat.factorial_succ]; push_cast; ring

/-- **Chebyshev Bounds for Conformable Taylor Remainders (Increasing Case)**: for `α > 0`,
`0 ≤ a < b`, `n : ℕ`, `f` of conformable differentiability order `n + 1` on `[a, b]`
(right-continuous at `0` if `a = 0`), if `D_α^(n+1) f` is increasing on `[a, b]`, then
`((D_α^(n+1) f(a) - D_α^(n+1) f(b)) / (n + 2)!) ((b^α - a^α) / α)^(n+2) ≤
  ∫_a^b R_{n, f}(a, t) d_α t - ((D_α^n f(b) - D_α^n f(a)) / (n + 2)!) ((b^α - a^α) / α)^(n+1)
  ≤ 0`. -/
theorem fractional_chebyshev_taylorRemainder_mono {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hmono : MonotoneOn (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) (Icc a b)) :
    ((iteratedConformableDerivWithin α (n + 1) f (Icc a b) a -
        iteratedConformableDerivWithin α (n + 1) f (Icc a b) b) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) ≤
      conformableIntegral α
        (fun t ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a t) a b -
      ((iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) a) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 1) ∧
    conformableIntegral α
        (fun t ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a t) a b -
      ((iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) a) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 1) ≤ 0 := by
  let F : ℝ → ℝ := iteratedConformableDerivWithin α (n + 1) f (Icc a b)
  let G : ℝ → ℝ := fun t ↦ (1 / (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1)
  have hF_u : MonotoneOn F [[a, b]] := by rwa [uIcc_of_le hab.le]
  have hF_int : AlphaFractionalIntegrable α F a b := MonotoneOn.alphaFractionalIntegrable hα hF_u
  have hG_anti : AntitoneOn G (Icc a b) := antitoneOn_kernel_Icc n hα ha
  have hG_u : AntitoneOn G [[a, b]] := by rwa [uIcc_of_le hab.le]
  have hG_int : AlphaFractionalIntegrable α G a b := AntitoneOn.alphaFractionalIntegrable hα hG_u
  have hcheb := fractional_chebyshev_anti hα ha hab (Or.inl ⟨hmono, hG_anti⟩)
  have hrem_eq : conformableIntegral α (fun t ↦ F t * G t) a b =
      conformableIntegral α
        (fun t ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a t) a b := by
    rw [conformableIntegral_congr (g := fun s ↦ (iteratedConformableDerivWithin α (n + 1) f
          (Icc a b) s / (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - s ^ α) / α) ^ (n + 1))
        fun s _ ↦ by dsimp only [F, G]; ring]
    exact integral_conformableTaylorRemainderWithin_Icc_right hα ha hab
      (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1) hf hf0 hF_int
  have hF_eval := conformableIntegral_iterated_succ_Icc hα ha hab hf hf0 hF_int
  have hG_eval := conformableIntegral_kernel_Icc n hα ha hab
  have hdiff_pos : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hstep_pow : (α / (b ^ α - a ^ α)) * (((b ^ α - a ^ α) / α) ^ (n + 2)) =
      ((b ^ α - a ^ α) / α) ^ (n + 1) := by
    rw [pow_succ']; field_simp [hα.ne', hdiff_pos.ne']
  rw [hrem_eq, hF_eval, hG_eval] at hcheb
  have h1 := hcheb
  have h2 : F a * (((b ^ α - a ^ α) / α) ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) ≤
      conformableIntegral α
        (fun t ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a t) a b := by
    have hcontG : Continuous G := continuous_const.mul
      ((((continuous_const.sub (continuous_rpow_const hα.le)).div_const α).pow (n + 1)))
    have hmono_int := conformableIntegral_mono hab.le ha (hG_int.const_mul (F a))
      (hF_int.mul_continuousOn hcontG.continuousOn) fun t ht ↦
        mul_le_mul_of_nonneg_right (hmono (left_mem_Icc.mpr hab.le) ht ht.1)
          (mul_nonneg (by positivity) (pow_nonneg (div_nonneg
            (sub_nonneg.mpr (rpow_le_rpow (ha.trans ht.1) ht.2 hα.le)) hα.le) (n + 1)))
    change conformableIntegral α (fun t ↦ F a * G t) a b ≤
      conformableIntegral α (fun t ↦ F t * G t) a b at hmono_int
    rwa [conformableIntegral_const_mul, hG_eval, hrem_eq] at hmono_int
  have h3 := conformableIntegral_mono hab.le ha hF_int
    ((ContinuousOn.alphaFractionalIntegrable hα (continuousOn_const (c := (1 : ℝ)))).const_mul
      (F b))
    fun t ht ↦ by simpa only [mul_one] using hmono ht (right_mem_Icc.mpr hab.le) ht.2
  rw [hF_eval, conformableIntegral_const_mul, conformableIntegral_const_one hα] at h3
  have hmul := mul_le_mul_of_nonneg_right h3
    (div_nonneg (pow_nonneg (div_nonneg hdiff_pos.le hα.le) (n + 1))
      (Nat.cast_nonneg (Nat.factorial (n + 2))))
  dsimp only [F] at h2 hmul
  have h1_eq : (α / (b ^ α - a ^ α)) *
      (iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) a) *
      (((b ^ α - a ^ α) / α) ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) =
      ((iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) a) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 1) := by
    rw [← hstep_pow]; ring
  rw [pow_succ'] at hmul
  refine ⟨by ring_nf at h2 hmul ⊢; linarith, by linarith [h1, h1_eq]⟩

/-- **Chebyshev Bounds for Conformable Taylor Remainders (Decreasing Case)**: when
`D_α^(n+1) f` is antitone on `[a, b]`, the inequalities of
`fractional_chebyshev_taylorRemainder_mono` are reversed. -/
theorem fractional_chebyshev_taylorRemainder_anti {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hanti : AntitoneOn (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) (Icc a b)) :
    0 ≤ conformableIntegral α
        (fun t ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a t) a b -
      ((iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) a) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 1) ∧
    conformableIntegral α
        (fun t ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a t) a b -
      ((iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) a) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 1) ≤
      ((iteratedConformableDerivWithin α (n + 1) f (Icc a b) a -
        iteratedConformableDerivWithin α (n + 1) f (Icc a b) b) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) := by
  have hsub_icc : Icc a b ⊆ Ici 0 := fun _ hx ↦ ha.trans hx.1
  have hneg_ord : ConformableDiffOrderOn α (n + 1) (-f) (Icc a b) := by
    simpa [Pi.neg_def, neg_one_mul] using hf.const_mul hsub_icc (uniqueDiffOn_Icc hab) (-1)
  have hneg_eq : ∀ k ≤ n + 1, EqOn (iteratedConformableDerivWithin α k (-f) (Icc a b))
      (fun x ↦ -iteratedConformableDerivWithin α k f (Icc a b) x) (Icc a b) := fun k hk x hx ↦ by
    simpa [Pi.neg_def, neg_one_mul] using
      iteratedConformableDerivWithin_const_mul hsub_icc (uniqueDiffOn_Icc hab) (-1) hf hk hx
  have hmono_neg :
      MonotoneOn (iteratedConformableDerivWithin α (n + 1) (-f) (Icc a b)) (Icc a b) :=
    fun x hx y hy hxy ↦ by
      rw [hneg_eq (n + 1) le_rfl hx, hneg_eq (n + 1) le_rfl hy]; exact neg_le_neg (hanti hx hy hxy)
  have hmain := fractional_chebyshev_taylorRemainder_mono hα ha hab hneg_ord
    (fun h0 ↦ (hf0 h0).neg) hmono_neg
  have hrem_neg : conformableIntegral α
        (fun t ↦ conformableTaylorRemainderWithin α (n : ℤ) (-f) (Icc a b) a t) a b =
      -conformableIntegral α
        (fun t ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a t) a b := by
    rw [← conformableIntegral_neg]
    refine conformableIntegral_congr fun t _ ↦ ?_
    simp only [Pi.neg_apply, conformableTaylorRemainderWithin_ofNat]
    have hsum : ∑ k ∈ Finset.range (n + 1),
          (iteratedConformableDerivWithin α k (-f) (Icc a b) a / (Nat.factorial k : ℝ)) *
            ((t ^ α - a ^ α) / α) ^ k =
        -(∑ k ∈ Finset.range (n + 1),
          (iteratedConformableDerivWithin α k f (Icc a b) a / (Nat.factorial k : ℝ)) *
            ((t ^ α - a ^ α) / α) ^ k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hneg_eq k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ n))
        (left_mem_Icc.mpr hab.le)]
      ring
    rw [hsum]; ring
  rw [hrem_neg, hneg_eq n (Nat.le_succ n) (left_mem_Icc.mpr hab.le),
    hneg_eq n (Nat.le_succ n) (right_mem_Icc.mpr hab.le),
    hneg_eq (n + 1) le_rfl (left_mem_Icc.mpr hab.le),
    hneg_eq (n + 1) le_rfl (right_mem_Icc.mpr hab.le)] at hmain
  dsimp only at hmain
  have h1 := hmain.1; have h2 := hmain.2
  ring_nf at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

private lemma conformableIntegral_taylorRemainderWithin_Icc_eq_Ici {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α (n + 1) f (Ici 0)) :
    conformableIntegral α
        (fun t ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a t) a b =
      conformableIntegral α (fun t ↦ conformableTaylorRemainder α (n : ℤ) f a t) a b := by
  refine conformableIntegral_congr fun t _ ↦ ?_
  simp only [conformableTaylorRemainderWithin_ofNat, conformableTaylorRemainder_ofNat]
  refine congrArg (f t - ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk_le : k ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ n)
  rw [iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf hk_le (left_mem_Icc.mpr hab.le)]

private lemma monotoneOn_iterated_Icc_of_Ici {α a b : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α k f (Ici 0))
    (hmono : MonotoneOn (iteratedConformableDeriv α k f) (Ici 0)) :
    MonotoneOn (iteratedConformableDerivWithin α k f (Icc a b)) (Icc a b) :=
  fun x hx y hy hxy ↦ by
    rw [iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf le_rfl hx,
      iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf le_rfl hy]
    exact hmono (ha.trans hx.1) (ha.trans hy.1) hxy

private lemma antitoneOn_iterated_Icc_of_Ici {α a b : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α k f (Ici 0))
    (hanti : AntitoneOn (iteratedConformableDeriv α k f) (Ici 0)) :
    AntitoneOn (iteratedConformableDerivWithin α k f (Icc a b)) (Icc a b) :=
  fun x hx y hy hxy ↦ by
    rw [iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf le_rfl hx,
      iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf le_rfl hy]
    exact hanti (ha.trans hx.1) (ha.trans hy.1) hxy

/-- Global `[0, ∞)` increasing Chebyshev bounds for conformable Taylor remainders. -/
theorem fractional_chebyshev_taylorRemainder_mono_Ici {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDiffOrderOn α (n + 1) f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hmono : MonotoneOn (iteratedConformableDeriv α (n + 1) f) (Ici 0)) :
    ((iteratedConformableDeriv α (n + 1) f a -
        iteratedConformableDeriv α (n + 1) f b) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) ≤
      conformableIntegral α (fun t ↦ conformableTaylorRemainder α (n : ℤ) f a t) a b -
      ((iteratedConformableDeriv α n f b - iteratedConformableDeriv α n f a) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 1) ∧
    conformableIntegral α (fun t ↦ conformableTaylorRemainder α (n : ℤ) f a t) a b -
      ((iteratedConformableDeriv α n f b - iteratedConformableDeriv α n f a) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 1) ≤ 0 := by
  have heq : ∀ k ≤ n + 1, EqOn (iteratedConformableDerivWithin α k f (Icc a b))
      (iteratedConformableDeriv α k f) (Icc a b) :=
    fun k hk ↦ iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf hk
  have hmain := fractional_chebyshev_taylorRemainder_mono hα ha hab
    (hf.mono_Icc_Ici ha hab) (fun _ ↦ hf0.mono fun _ hx ↦ ha.trans hx.1)
    (monotoneOn_iterated_Icc_of_Ici ha hab hf hmono)
  rwa [conformableIntegral_taylorRemainderWithin_Icc_eq_Ici ha hab hf,
    heq (n + 1) le_rfl (left_mem_Icc.mpr hab.le), heq (n + 1) le_rfl (right_mem_Icc.mpr hab.le),
    heq n (Nat.le_succ n) (left_mem_Icc.mpr hab.le),
    heq n (Nat.le_succ n) (right_mem_Icc.mpr hab.le)] at hmain

/-- Global `[0, ∞)` decreasing Chebyshev bounds for conformable Taylor remainders. -/
theorem fractional_chebyshev_taylorRemainder_anti_Ici {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDiffOrderOn α (n + 1) f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hanti : AntitoneOn (iteratedConformableDeriv α (n + 1) f) (Ici 0)) :
    0 ≤ conformableIntegral α (fun t ↦ conformableTaylorRemainder α (n : ℤ) f a t) a b -
      ((iteratedConformableDeriv α n f b - iteratedConformableDeriv α n f a) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 1) ∧
    conformableIntegral α (fun t ↦ conformableTaylorRemainder α (n : ℤ) f a t) a b -
      ((iteratedConformableDeriv α n f b - iteratedConformableDeriv α n f a) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 1) ≤
      ((iteratedConformableDeriv α (n + 1) f a -
        iteratedConformableDeriv α (n + 1) f b) /
        (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) := by
  have heq : ∀ k ≤ n + 1, EqOn (iteratedConformableDerivWithin α k f (Icc a b))
      (iteratedConformableDeriv α k f) (Icc a b) :=
    fun k hk ↦ iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf hk
  have hmain := fractional_chebyshev_taylorRemainder_anti hα ha hab
    (hf.mono_Icc_Ici ha hab) (fun _ ↦ hf0.mono fun _ hx ↦ ha.trans hx.1)
    (antitoneOn_iterated_Icc_of_Ici ha hab hf hanti)
  rwa [conformableIntegral_taylorRemainderWithin_Icc_eq_Ici ha hab hf,
    heq (n + 1) le_rfl (left_mem_Icc.mpr hab.le), heq (n + 1) le_rfl (right_mem_Icc.mpr hab.le),
    heq n (Nat.le_succ n) (left_mem_Icc.mpr hab.le),
    heq n (Nat.le_succ n) (right_mem_Icc.mpr hab.le)] at hmain

/-! ### Conformable Hermite–Hadamard Inequality II -/

private lemma conformableDiffOrderOn_one_of_differentiableOn {α : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ConformableDifferentiableOn α f s) : ConformableDiffOrderOn α (0 + 1) f s := by
  intro k hk; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
  simpa only [iteratedConformableDerivWithin_zero] using hf

private lemma hh_two_scale_identity {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b) (hf_cont : ContinuousOn f (Icc a b)) :
    (α / (b ^ α - a ^ α)) *
      (conformableIntegral α (fun t ↦ f t - f a) a b -
        (f b - f a) / 2 * ((b ^ α - a ^ α) / α)) =
    (α / (b ^ α - a ^ α)) * conformableIntegral α f a b - (f b + f a) / 2 := by
  have hdiff_pos : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hsub : conformableIntegral α (fun t ↦ f t - f a) a b =
      conformableIntegral α f a b - f a * ((b ^ α - a ^ α) / α) := by
    change conformableIntegral α (f - fun _ ↦ f a) a b = _
    rw [conformableIntegral_sub
        (ContinuousOn.alphaFractionalIntegrable hα (by rwa [uIcc_of_le hab.le]))
        (ContinuousOn.alphaFractionalIntegrable hα continuousOn_const),
      show (fun _ : ℝ ↦ f a) = fun t ↦ f a * (1 : ℝ) by ext; ring,
      conformableIntegral_const_mul, conformableIntegral_const_one hα]
  have hcancel : (α / (b ^ α - a ^ α)) * ((b ^ α - a ^ α) / α) = 1 := by
    field_simp [hα.ne', hdiff_pos.ne']
  rw [hsub]
  calc (α / (b ^ α - a ^ α)) *
      (conformableIntegral α f a b - f a * ((b ^ α - a ^ α) / α) -
        (f b - f a) / 2 * ((b ^ α - a ^ α) / α))
    _ = (α / (b ^ α - a ^ α)) * conformableIntegral α f a b -
        (f a + (f b - f a) / 2) * ((α / (b ^ α - a ^ α)) * ((b ^ α - a ^ α) / α)) := by ring
    _ = (α / (b ^ α - a ^ α)) * conformableIntegral α f a b - (f b + f a) / 2 := by
      rw [hcancel]; ring

/-- **Conformable Hermite–Hadamard Inequality II (Increasing Derivative Case)**: for `α > 0`,
`0 ≤ a < b`, and `f` conformably differentiable on `[a, b]` (right-continuous at `0` if `a = 0`)
with `D_α f` increasing on `[a, b]`,
`(α / (b ^ α - a ^ α)) * ∫_a^b f(t) d_α t ≤ (f(b) + f(a)) / 2`. -/
theorem fractional_hermite_hadamard_two_mono {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hmono : MonotoneOn (conformableDerivWithin α f (Icc a b)) (Icc a b)) :
    (α / (b ^ α - a ^ α)) * conformableIntegral α f a b ≤ (f b + f a) / 2 := by
  have hord := conformableDiffOrderOn_one_of_differentiableOn hf
  have hright := (fractional_chebyshev_taylorRemainder_mono hα ha hab hord hf0
    (by simpa only [zero_add, iteratedConformableDerivWithin_one] using hmono)).2
  simp only [Nat.cast_zero, conformableTaylorRemainderWithin_zero,
    iteratedConformableDerivWithin_zero, zero_add, pow_one, Nat.factorial_two, Nat.cast_ofNat]
    at hright
  have hf_cont : ContinuousOn f (Icc a b) :=
    hord.continuousOn_Icc ha hab (Nat.zero_lt_succ 0) fun h0 _ ↦ hf0 (le_antisymm h0.1 ha)
  have hdiff_pos : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hmul := mul_le_mul_of_nonneg_left hright (div_nonneg hα.le hdiff_pos.le)
  rw [hh_two_scale_identity hα ha hab hf_cont] at hmul; linarith

/-- **Conformable Hermite–Hadamard Inequality II (Decreasing Derivative Case)**: for `α > 0`,
`0 ≤ a < b`, and `f` conformably differentiable on `[a, b]` (right-continuous at `0` if `a = 0`)
with `D_α f` antitone on `[a, b]`,
`(f(b) + f(a)) / 2 ≤ (α / (b ^ α - a ^ α)) * ∫_a^b f(t) d_α t`. -/
theorem fractional_hermite_hadamard_two_anti {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hanti : AntitoneOn (conformableDerivWithin α f (Icc a b)) (Icc a b)) :
    (f b + f a) / 2 ≤ (α / (b ^ α - a ^ α)) * conformableIntegral α f a b := by
  have hord := conformableDiffOrderOn_one_of_differentiableOn hf
  have hleft := (fractional_chebyshev_taylorRemainder_anti hα ha hab hord hf0
    (by simpa only [zero_add, iteratedConformableDerivWithin_one] using hanti)).1
  simp only [Nat.cast_zero, conformableTaylorRemainderWithin_zero,
    iteratedConformableDerivWithin_zero, zero_add, pow_one, Nat.factorial_two, Nat.cast_ofNat]
    at hleft
  have hf_cont : ContinuousOn f (Icc a b) :=
    hord.continuousOn_Icc ha hab (Nat.zero_lt_succ 0) fun h0 _ ↦ hf0 (le_antisymm h0.1 ha)
  have hdiff_pos : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  have hmul := mul_le_mul_of_nonneg_left hleft (div_nonneg hα.le hdiff_pos.le)
  rw [hh_two_scale_identity hα ha hab hf_cont] at hmul; linarith

/-- Global `[0, ∞)` conformable Hermite–Hadamard inequality II (increasing derivative case). -/
theorem fractional_hermite_hadamard_two_mono_Ici {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDifferentiableOn α f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hmono : MonotoneOn (conformableDeriv α f) (Ici 0)) :
    (α / (b ^ α - a ^ α)) * conformableIntegral α f a b ≤ (f b + f a) / 2 := by
  have hord := conformableDiffOrderOn_one_of_differentiableOn hf
  have hm := monotoneOn_iterated_Icc_of_Ici (k := 1) ha hab hord
    (by simpa only [iteratedConformableDeriv_one] using hmono)
  simp only [iteratedConformableDerivWithin_one] at hm
  exact fractional_hermite_hadamard_two_mono hα ha hab
    (by simpa only [iteratedConformableDerivWithin_zero] using
      (hord.mono_Icc_Ici ha hab) 0 (Nat.zero_lt_succ 0))
    (fun _ ↦ hf0.mono fun _ hx ↦ ha.trans hx.1) hm

/-- Global `[0, ∞)` conformable Hermite–Hadamard inequality II (decreasing derivative case). -/
theorem fractional_hermite_hadamard_two_anti_Ici {α a b : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDifferentiableOn α f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hanti : AntitoneOn (conformableDeriv α f) (Ici 0)) :
    (f b + f a) / 2 ≤ (α / (b ^ α - a ^ α)) * conformableIntegral α f a b := by
  have hord := conformableDiffOrderOn_one_of_differentiableOn hf
  have ha' := antitoneOn_iterated_Icc_of_Ici (k := 1) ha hab hord
    (by simpa only [iteratedConformableDeriv_one] using hanti)
  simp only [iteratedConformableDerivWithin_one] at ha'
  exact fractional_hermite_hadamard_two_anti hα ha hab
    (by simpa only [iteratedConformableDerivWithin_zero] using
      (hord.mono_Icc_Ici ha hab) 0 (Nat.zero_lt_succ 0))
    (fun _ ↦ hf0.mono fun _ hx ↦ ha.trans hx.1) ha'

end TaylorRemainderChebyshev

/-! ### Intended-Domain Witnesses -/

section Witnesses

private lemma conformableDiffOrderOn_sq_conformableTime {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ConformableDiffOrderOn α n (fun t ↦ (conformableTime α t) ^ 2) (Ici 0) := by
  change ConformableDiffOrderOn α n ((fun u : ℝ ↦ u ^ 2) ∘ conformableTime α) (Ici 0)
  exact conformableDiffOrderOn_comp_conformableTime hα
    ((contDiff_id.pow 2 : ContDiff ℝ n (fun u : ℝ ↦ u ^ 2)).contDiffOn)

private lemma iteratedConformableDeriv_one_sq_conformableTime {α t : ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) :
    iteratedConformableDeriv α 1 (fun s ↦ (conformableTime α s) ^ 2) t =
      2 * conformableTime α t := by
  change iteratedConformableDeriv α 1 ((fun u : ℝ ↦ u ^ 2) ∘ conformableTime α) t = _
  have hcd : ContDiff ℝ 1 (fun u : ℝ ↦ u ^ 2) := contDiff_id.pow 2
  rw [iteratedConformableDeriv_comp_conformableTime (n := 1) hα hcd.contDiffOn 1 le_rfl t ht,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd.contDiffAt
      (conformableTime_nonneg hα ht),
    iteratedDeriv_one, show deriv (fun u : ℝ ↦ u ^ 2) = fun u : ℝ ↦ 2 * u by ext u; simp]

private lemma monotoneOn_deriv_sq_conformableTime {α : ℝ} (hα : 0 < α) :
    MonotoneOn (iteratedConformableDeriv α 1 (fun s ↦ (conformableTime α s) ^ 2)) (Ici 0) := by
  intro x hx y hy hxy
  rw [iteratedConformableDeriv_one_sq_conformableTime hα hx,
    iteratedConformableDeriv_one_sq_conformableTime hα hy]
  exact mul_le_mul_of_nonneg_left ((strictMonoOn_conformableTime hα).monotoneOn hx hy hxy)
    (by norm_num)

private lemma conformableIntegral_pow_conformableTime_half (k : ℕ) :
    conformableIntegral (1 / 2) (fun t ↦ (conformableTime (1 / 2) t) ^ k) 0 1 =
      (2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  rw [show (fun t : ℝ ↦ (conformableTime (1 / 2) t) ^ k) =
        fun t : ℝ ↦ (2 : ℝ) ^ k * (t ^ (1 / 2 : ℝ) - 0) ^ k by
      ext t; simp only [conformableTime_def, sub_zero]; ring,
    conformableIntegral_const_mul, conformableIntegral_rpow_sub_pow 0 k hα le_rfl zero_le_one,
    Real.one_rpow, Real.zero_rpow hα.ne', pow_succ']
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk]
  ring

/-- Intended-domain witness (`α = 1 / 2`, `a = 0`, `b = 1`): instantiates `fractional_chebyshev` on
`f(t) = g(t) = conformableTime (1 / 2) t = 2 * t ^ (1 / 2)`, evaluating the inequality to
`2 ≤ 8 / 3`. -/
theorem fractional_chebyshev_witness :
    ((1 / 2 : ℝ) / (1 ^ (1 / 2 : ℝ) - 0 ^ (1 / 2 : ℝ))) *
        conformableIntegral (1 / 2) (conformableTime (1 / 2)) 0 1 *
        conformableIntegral (1 / 2) (conformableTime (1 / 2)) 0 1 ≤
      conformableIntegral (1 / 2)
        (fun t ↦ conformableTime (1 / 2) t * conformableTime (1 / 2) t) 0 1 ∧
    ((1 / 2 : ℝ) / (1 ^ (1 / 2 : ℝ) - 0 ^ (1 / 2 : ℝ))) *
        conformableIntegral (1 / 2) (conformableTime (1 / 2)) 0 1 *
        conformableIntegral (1 / 2) (conformableTime (1 / 2)) 0 1 = 2 ∧
    conformableIntegral (1 / 2)
        (fun t ↦ conformableTime (1 / 2) t * conformableTime (1 / 2) t) 0 1 = 8 / 3 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hmono : MonotoneOn (conformableTime (1 / 2)) (Icc 0 1) :=
    (strictMonoOn_conformableTime hα).monotoneOn.mono fun _ hx ↦ hx.1
  have hi1 := conformableIntegral_pow_conformableTime_half 1
  have hi2 := conformableIntegral_pow_conformableTime_half 2
  simp only [pow_one, Nat.cast_one, Nat.cast_ofNat] at hi1 hi2
  refine ⟨fractional_chebyshev hα le_rfl zero_lt_one (Or.inl ⟨hmono, hmono⟩), ?_, ?_⟩
  · rw [hi1, Real.one_rpow, Real.zero_rpow hα.ne']; norm_num
  · simp only [← sq]; rw [hi2]; norm_num

/-- Intended-domain witness (`α = 1 / 2`, `n = 0`, `a = 0`, `b = 1`): instantiates
`fractional_chebyshev_taylorRemainder_mono_Ici` on `f(t) = (conformableTime (1 / 2) t) ^ 2`
(where `D_{1/2} f(t) = 2 * conformableTime (1 / 2) t` is strictly increasing on `[0, 1]`). -/
theorem fractional_chebyshev_taylorRemainder_witness :
    let f : ℝ → ℝ := fun t ↦ (conformableTime (1 / 2) t) ^ 2
    ((iteratedConformableDeriv (1 / 2) 1 f 0 - iteratedConformableDeriv (1 / 2) 1 f 1) /
        (Nat.factorial 2 : ℝ)) * ((1 ^ (1 / 2 : ℝ) - 0 ^ (1 / 2 : ℝ)) / (1 / 2)) ^ 2 ≤
      conformableIntegral (1 / 2) (fun t ↦ conformableTaylorRemainder (1 / 2) 0 f 0 t) 0 1 -
      ((iteratedConformableDeriv (1 / 2) 0 f 1 - iteratedConformableDeriv (1 / 2) 0 f 0) /
        (Nat.factorial 2 : ℝ)) * ((1 ^ (1 / 2 : ℝ) - 0 ^ (1 / 2 : ℝ)) / (1 / 2)) ^ 1 ∧
    conformableIntegral (1 / 2) (fun t ↦ conformableTaylorRemainder (1 / 2) 0 f 0 t) 0 1 -
      ((iteratedConformableDeriv (1 / 2) 0 f 1 - iteratedConformableDeriv (1 / 2) 0 f 0) /
        (Nat.factorial 2 : ℝ)) * ((1 ^ (1 / 2 : ℝ) - 0 ^ (1 / 2 : ℝ)) / (1 / 2)) ^ 1 ≤ 0 := by
  dsimp only
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  simpa only [zero_add, Nat.cast_zero] using
    fractional_chebyshev_taylorRemainder_mono_Ici (n := 0) hα le_rfl zero_lt_one
      (conformableDiffOrderOn_sq_conformableTime hα 1)
      ((continuous_conformableTime hα.le).pow 2).continuousAt.continuousWithinAt
      (by simpa only [zero_add] using monotoneOn_deriv_sq_conformableTime hα)

/-- Intended-domain witness (`α = 1 / 2`, `a = 0`, `b = 1`): instantiates
`fractional_hermite_hadamard_two_mono_Ici` on `f(t) = (conformableTime (1 / 2) t) ^ 2`,
evaluating the inequality to `4 / 3 ≤ 2`. -/
theorem fractional_hermite_hadamard_two_witness :
    ((1 / 2 : ℝ) / (1 ^ (1 / 2 : ℝ) - 0 ^ (1 / 2 : ℝ))) *
        conformableIntegral (1 / 2) (fun t ↦ (conformableTime (1 / 2) t) ^ 2) 0 1 ≤
      ((conformableTime (1 / 2) 1) ^ 2 + (conformableTime (1 / 2) 0) ^ 2) / 2 ∧
    ((1 / 2 : ℝ) / (1 ^ (1 / 2 : ℝ) - 0 ^ (1 / 2 : ℝ))) *
        conformableIntegral (1 / 2) (fun t ↦ (conformableTime (1 / 2) t) ^ 2) 0 1 = 4 / 3 ∧
    ((conformableTime (1 / 2) 1) ^ 2 + (conformableTime (1 / 2) 0) ^ 2) / 2 = 2 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hi2 := conformableIntegral_pow_conformableTime_half 2
  simp only [Nat.cast_ofNat] at hi2
  refine ⟨fractional_hermite_hadamard_two_mono_Ici hα le_rfl zero_lt_one
    (by simpa only [iteratedConformableDerivWithin_zero] using
      (conformableDiffOrderOn_sq_conformableTime hα 1) 0 (Nat.zero_lt_succ 0))
    ((continuous_conformableTime hα.le).pow 2).continuousAt.continuousWithinAt
    (by simpa only [← iteratedConformableDeriv_one] using
      monotoneOn_deriv_sq_conformableTime hα), ?_, ?_⟩
  · rw [hi2, Real.one_rpow, Real.zero_rpow hα.ne']; norm_num
  · rw [conformableTime_zero hα.ne', conformableTime_def, Real.one_rpow]; norm_num

end Witnesses

end Papers.arxiv_1409_5888
