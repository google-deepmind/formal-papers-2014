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

public import Papers.arxiv_1409_5888.Steffensen
public import Papers.arxiv_1409_5888.TaylorRemainder

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Applications of the Conformable Fractional Steffensen Inequality

Formalizes Section 4 of Douglas R. Anderson, *Taylor's formula and integral inequalities for
conformable fractional derivatives* (`arXiv:1409.5888v1`, `main.tex`,
lines 344–450): the Steffensen remainder bounds for monotone `(n + 1)`-th and antitone `n`-th
conformable derivatives (Theorem 4.1), the first conformable Hermite–Hadamard
inequality (Corollary 4.2), two-sided remainder bounds under uniform derivative
bounds `m ≤ D_α^{n+1} f ≤ M` (Theorem 4.3), the first-order integral specialization
(Corollary 4.4), global `[0, ∞)` versions of each result, and non-constant
intended-domain witnesses. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1409_5888.conformable_taylorRemainder_steffensen_Icc`,
  `Papers.arxiv_1409_5888.conformable_taylorRemainder_steffensen`.
- `Papers.arxiv_1409_5888.conformable_hermite_hadamard_Icc`,
  `Papers.arxiv_1409_5888.conformable_hermite_hadamard`.
- `Papers.arxiv_1409_5888.conformable_taylorRemainder_bounds_Icc`,
  `Papers.arxiv_1409_5888.conformable_taylorRemainder_bounds`.
- `Papers.arxiv_1409_5888.conformable_integral_bounds_Icc`,
  `Papers.arxiv_1409_5888.conformable_integral_bounds`.
- `Papers.arxiv_1409_5888.conformable_hermite_hadamard_witness`,
  `Papers.arxiv_1409_5888.conformable_taylorRemainder_steffensen_witness`,
  `Papers.arxiv_1409_5888.conformable_integral_bounds_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1409.5888v1`, Section 4,
lines 344–450):
- Steffensen remainder bounds (`\label{t9}`, lines 352–374):
  `Papers.arxiv_1409_5888.conformable_taylorRemainder_steffensen_Icc` and
  `Papers.arxiv_1409_5888.conformable_taylorRemainder_steffensen`.
- Hermite–Hadamard Inequality I (`\label{c10}`, lines 382–387):
  `Papers.arxiv_1409_5888.conformable_hermite_hadamard_Icc` and
  `Papers.arxiv_1409_5888.conformable_hermite_hadamard`.
- Two-sided remainder bounds under derivative bounds (`\label{t12}`, `\eqref{t12result}`,
  lines 393–428): `Papers.arxiv_1409_5888.conformable_taylorRemainder_bounds_Icc` and
  `Papers.arxiv_1409_5888.conformable_taylorRemainder_bounds`.
- First-order integral bounds (`\label{t13}`, `\eqref{t13result}`, lines 434–449):
  `Papers.arxiv_1409_5888.conformable_integral_bounds_Icc` and
  `Papers.arxiv_1409_5888.conformable_integral_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Interval Topology

namespace Papers.arxiv_1409_5888

/-! ### Private Calculus and Kernel Helpers -/

section Helpers

private lemma hasConformableDerivAt_of_conformableDiffOrderOn_Icc {α a b : ℝ} {k n : ℕ}
    {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α n f (Icc a b))
    (hk : k < n) {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasConformableDerivAt α (iteratedConformableDerivWithin α k f (Icc a b))
      (iteratedConformableDerivWithin α (k + 1) f (Icc a b) τ) τ := by
  have hτ_pos : 0 < τ := ha.trans_lt hτ.1
  have hτ_mem : τ ∈ Icc a b := Ioo_subset_Icc_self hτ
  obtain ⟨d, hd⟩ := hf k hk τ hτ_mem
  rw [iteratedConformableDerivWithin_succ_left,
    hd.conformableDerivWithin_of_pos hτ_pos (uniqueDiffOn_Icc hab τ hτ_mem)]
  exact (hasConformableDerivAt_iff_hasDerivAt hτ_pos).mpr
    ((hd.hasDerivWithinAt hτ_pos).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))

private lemma alphaFractionalIntegrable_iterated_of_bound {α a b C : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    (hC : ∀ t ∈ Ioo a b,
      |iteratedConformableDerivWithin α (n + 1) f (Icc a b) t| ≤ C) :
    AlphaFractionalIntegrable α (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) a b := by
  have hae_b : ∀ᵐ s ∂volume, s ≠ b := ae_iff.mpr <| by
    simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using measure_singleton b
  have hae_oo : ∀ᵐ s ∂volume.restrict (Ι a b), s ∈ Ioo a b := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae_b]
      with s hs hnb
    rw [uIoc_of_le hab.le] at hs
    exact ⟨hs.1, lt_of_le_of_ne hs.2 hnb⟩
  have hae_deriv :
      deriv (iteratedConformableDerivWithin α n f (Icc a b)) =ᵐ[volume.restrict (Ι a b)]
        fun s ↦ iteratedConformableDerivWithin α (n + 1) f (Icc a b) s * s ^ (α - 1) :=
    hae_oo.mono fun s hs ↦
      (((hasConformableDerivAt_of_conformableDiffOrderOn_Icc ha hab hf (Nat.lt_succ_self n)
        hs).hasDerivAt (ha.trans_lt hs.1)).deriv).trans (mul_comm _ _)
  have hrpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume a b := by
    have h1 := ContinuousOn.alphaFractionalIntegrable (a := a) (b := b) (f := fun _ ↦ (1 : ℝ))
      hα continuousOn_const
    rw [alphaFractionalIntegrable_iff] at h1
    simpa only [one_mul] using h1
  rw [alphaFractionalIntegrable_iff]
  refine (hrpow.norm.const_mul C).mono_fun'
    ((aestronglyMeasurable_deriv _ _).congr hae_deriv) ?_
  exact hae_oo.mono fun s hs ↦ by
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le (hC s hs)) (norm_nonneg _)

private lemma conformableIntegral_iteratedConformableDerivWithin_Icc {α a b x y : ℝ} {n : ℕ}
    {f : ℝ → ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hf_int :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    conformableIntegral α (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) x y =
      iteratedConformableDerivWithin α n f (Icc a b) y -
        iteratedConformableDerivWithin α n f (Icc a b) x := by
  have hn_cont : ContinuousOn (iteratedConformableDerivWithin α n f (Icc a b)) (Icc a b) :=
    hf.continuousOn_Icc ha hab (Nat.lt_succ_self n) fun h0 _ ↦ hf0 (le_antisymm h0.1 ha)
  exact conformableIntegral_eq_sub_of_hasConformableDerivAt hα (ha.trans hx.1) (ha.trans hy.1)
    (hn_cont.mono (uIcc_subset_Icc hx hy))
    (fun τ hτ ↦ hasConformableDerivAt_of_conformableDiffOrderOn_Icc ha hab hf
      (Nat.lt_succ_self n) ⟨(le_min hx.1 hy.1).trans_lt hτ.1, hτ.2.trans_le (max_le hx.2 hy.2)⟩)
    (hf_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hab.le ▸ hx) (uIcc_of_le hab.le ▸ hy)))

private lemma iteratedConformableDerivWithin_succ_nonpos_of_antitoneOn {α a b : ℝ} {n : ℕ}
    {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    (hmono : MonotoneOn (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) (Icc a b))
    (hanti : AntitoneOn (iteratedConformableDerivWithin α n f (Icc a b)) (Icc a b)) :
    ∀ t ∈ Icc a b, iteratedConformableDerivWithin α (n + 1) f (Icc a b) t ≤ 0 := by
  have hIoo : ∀ t ∈ Ioo a b, iteratedConformableDerivWithin α (n + 1) f (Icc a b) t ≤ 0 := by
    intro t ht
    have ht_pos : 0 < t := ha.trans_lt ht.1
    have hd := (hasConformableDerivAt_of_conformableDiffOrderOn_Icc ha hab hf
      (Nat.lt_succ_self n) ht).hasDerivAt ht_pos
    have htend : Tendsto (slope (iteratedConformableDerivWithin α n f (Icc a b)) t)
        (𝓝[Ioi t] t) (𝓝 (t ^ (α - 1) *
          iteratedConformableDerivWithin α (n + 1) f (Icc a b) t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono t fun _ hx ↦ ne_of_gt hx)
    have hle : t ^ (α - 1) * iteratedConformableDerivWithin α (n + 1) f (Icc a b) t ≤ 0 :=
      le_of_tendsto htend <| eventually_of_mem (Ioo_mem_nhdsGT ht.2) fun y hy ↦ by
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hanti (Ioo_subset_Icc_self ht)
            ⟨ht.1.le.trans hy.1.le, hy.2.le⟩ hy.1.le))
          (sub_nonneg.mpr hy.1.le)
    exact nonpos_of_mul_nonpos_right hle (rpow_pos_of_pos ht_pos _)
  have hc : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  intro t ht
  rcases le_or_gt t ((a + b) / 2) with htc | hct
  · exact (hmono ht (Ioo_subset_Icc_self hc) htc).trans (hIoo _ hc)
  · have hat : a < t := hc.1.trans hct
    have ht_pos : 0 < t := ha.trans_lt hat
    obtain ⟨d, hd⟩ := hf n (Nat.lt_succ_self n) t ht
    rw [iteratedConformableDerivWithin_succ_left,
      hd.conformableDerivWithin_of_pos ht_pos (uniqueDiffOn_Icc hab t ht)]
    have hnhds : 𝓝[Ioo a t] t = 𝓝[Iio t] t :=
      Ioi_inter_Iio (a := a) (b := t) ▸
        nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hat) : Ioi a ∈ 𝓝[Iio t] t)
    have hne : (𝓝[Ioo a t] t).NeBot := by rw [hnhds]; infer_instance
    have htend : Tendsto (slope (iteratedConformableDerivWithin α n f (Icc a b)) t)
        (𝓝[Ioo a t] t) (𝓝 (t ^ (α - 1) * d)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt ht_pos)).mono_left
        (nhdsWithin_mono t fun x hx ↦ ⟨⟨hx.1.le, hx.2.le.trans ht.2⟩, hx.2.ne⟩)
    have hle : t ^ (α - 1) * d ≤ 0 :=
      le_of_tendsto htend <| eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
        rw [slope_def_field]
        exact div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hanti ⟨hx.1.le, hx.2.le.trans ht.2⟩ ht hx.2.le))
          (sub_nonpos.mpr hx.2.le)
    exact nonpos_of_mul_nonpos_right hle (rpow_pos_of_pos ht_pos _)

private lemma steffensenLength_sub_rpow_pow {α a b : ℝ} (n : ℕ) (hα : 0 < α) (ha : 0 ≤ a)
    (hab : a < b) :
    steffensenLength α a b (fun t ↦ ((b ^ α - t ^ α) / (b ^ α - a ^ α)) ^ (n + 1)) =
      (b - a) / ((n : ℝ) + 2) := by
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα)
  rw [steffensenLength_apply,
    show (fun t : ℝ ↦ ((b ^ α - t ^ α) / (b ^ α - a ^ α)) ^ (n + 1)) =
      fun t ↦ (1 / (b ^ α - a ^ α) ^ (n + 1)) * (b ^ α - t ^ α) ^ (n + 1) by
        ext t; rw [div_pow]; ring,
    conformableIntegral_const_mul,
    conformableIntegral_sub_rpow_pow (b ^ α) (n + 1) hα ha (ha.trans hab.le), sub_self,
    zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero, pow_succ]
  push_cast
  field_simp [hα.ne', hden.ne', pow_ne_zero (n + 1) hden.ne', (by positivity : (n : ℝ) + 2 ≠ 0)]
  ring

private lemma conformableIntegral_sub_rpow_pow_div_factorial {α b x y : ℝ} (n : ℕ) (hα : 0 < α)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    conformableIntegral α
      (fun t ↦ (1 / (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1)) x y =
      (1 / (Nat.factorial (n + 2) : ℝ)) *
        (((b ^ α - x ^ α) / α) ^ (n + 2) - ((b ^ α - y ^ α) / α) ^ (n + 2)) := by
  rw [show (fun t : ℝ ↦ (1 / (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1)) =
      fun t ↦ (1 / ((Nat.factorial (n + 1) : ℝ) * α ^ (n + 1))) * (b ^ α - t ^ α) ^ (n + 1) by
        ext t; rw [div_pow]; ring,
    conformableIntegral_const_mul, conformableIntegral_sub_rpow_pow (b ^ α) (n + 1) hα hx hy,
    div_pow, div_pow, Nat.factorial_succ (n + 1)]
  push_cast
  field_simp [hα.ne', pow_ne_zero (n + 1) hα.ne',
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)) : (Nat.factorial (n + 1) : ℝ) ≠ 0),
    (by positivity : (n : ℝ) + 2 ≠ 0)]
  ring

private lemma integral_conformableTaylorRemainderWithin_Icc_eq {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDiffOrderOn α (n + 1) f (Ici 0)) :
    conformableIntegral α
        (fun s ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a s) a b =
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α (n : ℤ) f a s) a b := by
  refine conformableIntegral_congr fun s _ ↦ ?_
  simp only [conformableTaylorRemainderWithin_ofNat, conformableTaylorRemainder_ofNat]
  refine congrArg (f s - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj_le : j ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans (Nat.le_succ n)
  rw [iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf hj_le (left_mem_Icc.mpr hab.le)]

private lemma conformableIntegral_sub_const_Icc {α a b : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    conformableIntegral α (fun s ↦ f s - f a) a b =
      conformableIntegral α f a b - f a * ((b ^ α - a ^ α) / α) := by
  have hf_int : AlphaFractionalIntegrable α f a b :=
    ContinuousOn.alphaFractionalIntegrable hα (by rwa [uIcc_of_le hab.le])
  have hc_int : AlphaFractionalIntegrable α (fun _ ↦ f a) a b :=
    ContinuousOn.alphaFractionalIntegrable hα continuousOn_const
  rw [show (fun s ↦ f s - f a) = f - fun _ ↦ f a from rfl,
    conformableIntegral_sub hf_int hc_int,
    show (fun _ : ℝ ↦ f a) = fun _ ↦ f a * (1 : ℝ) by ext; ring,
    conformableIntegral_const_mul, conformableIntegral_const_one hα]

end Helpers

/-! ### Theorem 4.1 and Corollary 4.2 (Hermite–Hadamard Inequality I) -/

section SteffensenTaylor

/-- **Conformable Steffensen Taylor-remainder bounds on `[a, b]`**: for `0 < α ≤ 1`,
`0 ≤ a < b`, `n : ℕ`, and `f` of conformable differentiability order `n + 1` on `Icc a b`
(with `ContinuousWithinAt f (Icc a b) 0` if `a = 0`) such that
`iteratedConformableDerivWithin α (n + 1) f (Icc a b)` is monotone and
`iteratedConformableDerivWithin α n f (Icc a b)` is antitone on `Icc a b`, with
`ℓ = (b - a) / (n + 2)`,
`D_α^n f(a + ℓ) - D_α^n f(a) ≤ (n + 1)! (α / (b^α - a^α))^{n+1} ∫_a^b R_{n, f}(a, s) d_α s ≤`
`D_α^n f(b) - D_α^n f(b - ℓ)`. -/
theorem conformable_taylorRemainder_steffensen_Icc {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hmono : MonotoneOn (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) (Icc a b))
    (hanti : AntitoneOn (iteratedConformableDerivWithin α n f (Icc a b)) (Icc a b)) :
    let ℓ := (b - a) / ((n : ℝ) + 2)
    iteratedConformableDerivWithin α n f (Icc a b) (a + ℓ) -
        iteratedConformableDerivWithin α n f (Icc a b) a ≤
      (Nat.factorial (n + 1) : ℝ) * (α / (b ^ α - a ^ α)) ^ (n + 1) *
        conformableIntegral α
          (fun s ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a s) a b ∧
    (Nat.factorial (n + 1) : ℝ) * (α / (b ^ α - a ^ α)) ^ (n + 1) *
        conformableIntegral α
          (fun s ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a s) a b ≤
      iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) (b - ℓ) := by
  intro ℓ
  have hnonpos := iteratedConformableDerivWithin_succ_nonpos_of_antitoneOn ha hab hf hmono hanti
  let F : ℝ → ℝ := fun t ↦ -iteratedConformableDerivWithin α (n + 1) f (Icc a b) t
  let g : ℝ → ℝ := fun t ↦ ((b ^ α - t ^ α) / (b ^ α - a ^ α)) ^ (n + 1)
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα0)
  have hF_nonneg : ∀ t ∈ Icc a b, 0 ≤ F t := fun t ht ↦ neg_nonneg.mpr (hnonpos t ht)
  have hg_cont : Continuous g :=
    (((continuous_const.sub (continuous_rpow_const hα0.le)).div_const (b ^ α - a ^ α)).pow (n + 1))
  have hg_int : AlphaFractionalIntegrable α g a b :=
    ContinuousOn.alphaFractionalIntegrable hα0 hg_cont.continuousOn
  have hg_mem : ∀ t ∈ Icc a b, g t ∈ Icc 0 1 := by
    intro t ht
    have h1 : 0 ≤ (b ^ α - t ^ α) / (b ^ α - a ^ α) :=
      div_nonneg (sub_nonneg.mpr (rpow_le_rpow (ha.trans ht.1) ht.2 hα0.le)) hden.le
    have h2 : (b ^ α - t ^ α) / (b ^ α - a ^ α) ≤ 1 :=
      (div_le_one hden).mpr (sub_le_sub_left (rpow_le_rpow ha ht.1 hα0.le) _)
    exact ⟨pow_nonneg h1 _, pow_le_one₀ h1 h2⟩
  have hlen : steffensenLength α a b g = ℓ := steffensenLength_sub_rpow_pow n hα0 ha hab
  have hℓ_mem : ℓ ∈ Icc 0 (b - a) := hlen ▸ steffensenLength_mem_Icc hα0 ha hab hg_int hg_mem
  have hsteff := fractional_steffensen hα0 hα1 ha hab hF_nonneg hmono.neg hg_int hg_mem
  rw [hlen] at hsteff
  have hf_int :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) a b :=
    MonotoneOn.alphaFractionalIntegrable hα0 (uIcc_of_le hab.le ▸ hmono)
  have hleft : conformableIntegral α F (b - ℓ) b =
      iteratedConformableDerivWithin α n f (Icc a b) (b - ℓ) -
        iteratedConformableDerivWithin α n f (Icc a b) b := by
    change conformableIntegral α
      (-iteratedConformableDerivWithin α (n + 1) f (Icc a b)) (b - ℓ) b = _
    rw [conformableIntegral_neg, conformableIntegral_iteratedConformableDerivWithin_Icc hα0 ha hab
      hf hf0 hf_int ⟨by linarith [hℓ_mem.2], by linarith [hℓ_mem.1]⟩ (right_mem_Icc.mpr hab.le)]
    ring
  have hright : conformableIntegral α F a (a + ℓ) =
      iteratedConformableDerivWithin α n f (Icc a b) a -
        iteratedConformableDerivWithin α n f (Icc a b) (a + ℓ) := by
    change conformableIntegral α
      (-iteratedConformableDerivWithin α (n + 1) f (Icc a b)) a (a + ℓ) = _
    rw [conformableIntegral_neg, conformableIntegral_iteratedConformableDerivWithin_Icc hα0 ha hab
      hf hf0 hf_int (left_mem_Icc.mpr hab.le) ⟨by linarith [hℓ_mem.1], by linarith [hℓ_mem.2]⟩]
    ring
  have hmid : conformableIntegral α (fun t ↦ F t * g t) a b =
      -((Nat.factorial (n + 1) : ℝ) * (α / (b ^ α - a ^ α)) ^ (n + 1) *
        conformableIntegral α
          (fun s ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a s) a b) := by
    have hfac : (Nat.factorial (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    have hαn : α ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hα0.ne'
    have hdenn : (b ^ α - a ^ α) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hden.ne'
    have hcongr : conformableIntegral α (fun t ↦ F t * g t) a b =
        conformableIntegral α
          (fun s ↦ (-((Nat.factorial (n + 1) : ℝ) * (α / (b ^ α - a ^ α)) ^ (n + 1))) *
            ((iteratedConformableDerivWithin α (n + 1) f (Icc a b) s /
              (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - s ^ α) / α) ^ (n + 1))) a b := by
      refine conformableIntegral_congr fun s _ ↦ ?_
      dsimp only [F, g]; rw [div_pow, div_pow, div_pow]; field_simp [hfac, hαn, hdenn]
    rw [hcongr, conformableIntegral_const_mul,
      integral_conformableTaylorRemainderWithin_Icc_right hα0 ha hab
        (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1) hf hf0 hf_int]
    ring
  rw [hleft, hright, hmid] at hsteff
  exact ⟨by linarith [hsteff.2], by linarith [hsteff.1]⟩

/-- **Global conformable Steffensen Taylor-remainder bounds on `[0, ∞)`**: for `0 < α ≤ 1`,
`0 ≤ a < b`, `n : ℕ`, and `f` of conformable differentiability order `n + 1` on `Ici 0` with
`ContinuousWithinAt f (Ici 0) 0`, `MonotoneOn (iteratedConformableDeriv α (n + 1) f) (Ici 0)`,
and `AntitoneOn (iteratedConformableDeriv α n f) (Ici 0)`, with `ℓ = (b - a) / (n + 2)`,
`D_α^n f(a + ℓ) - D_α^n f(a) ≤ (n + 1)! (α / (b^α - a^α))^{n+1} ∫_a^b R_{n, f}(a, s) d_α s ≤`
`D_α^n f(b) - D_α^n f(b - ℓ)`. -/
theorem conformable_taylorRemainder_steffensen {α a b : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 ≤ a) (hab : a < b)
    (hf : ConformableDiffOrderOn α (n + 1) f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hmono : MonotoneOn (iteratedConformableDeriv α (n + 1) f) (Ici 0))
    (hanti : AntitoneOn (iteratedConformableDeriv α n f) (Ici 0)) :
    let ℓ := (b - a) / ((n : ℝ) + 2)
    iteratedConformableDeriv α n f (a + ℓ) - iteratedConformableDeriv α n f a ≤
      (Nat.factorial (n + 1) : ℝ) * (α / (b ^ α - a ^ α)) ^ (n + 1) *
        conformableIntegral α (fun s ↦ conformableTaylorRemainder α (n : ℤ) f a s) a b ∧
    (Nat.factorial (n + 1) : ℝ) * (α / (b ^ α - a ^ α)) ^ (n + 1) *
        conformableIntegral α (fun s ↦ conformableTaylorRemainder α (n : ℤ) f a s) a b ≤
      iteratedConformableDeriv α n f b - iteratedConformableDeriv α n f (b - ℓ) := by
  intro ℓ
  have heq_n := iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf (Nat.le_succ n)
  have heq_n1 := iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf le_rfl
  have hthm := conformable_taylorRemainder_steffensen_Icc hα0 hα1 ha hab
    (hf.mono_Icc_Ici ha hab) (fun _ ↦ hf0.mono fun _ hx ↦ ha.trans hx.1)
    (fun x hx y hy hxy ↦ by
      rw [heq_n1 hx, heq_n1 hy]; exact hmono (ha.trans hx.1) (ha.trans hy.1) hxy)
    (fun x hx y hy hxy ↦ by
      rw [heq_n hx, heq_n hy]; exact hanti (ha.trans hx.1) (ha.trans hy.1) hxy)
  dsimp only at hthm
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hℓ0 : 0 ≤ ℓ := div_nonneg (sub_nonneg.mpr hab.le) hn2.le
  have hℓ_le : ℓ ≤ b - a :=
    div_le_self (sub_nonneg.mpr hab.le) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
  rw [heq_n ⟨by linarith, by linarith⟩, heq_n (left_mem_Icc.mpr hab.le),
    heq_n (right_mem_Icc.mpr hab.le), heq_n ⟨by linarith, by linarith⟩,
    integral_conformableTaylorRemainderWithin_Icc_eq ha hab hf] at hthm
  exact hthm

/-- **Conformable Hermite–Hadamard inequality (first form) on `[a, b]`**: for `0 < α ≤ 1`,
`0 ≤ a < b`, and `f` conformably differentiable of order `α` on `Icc a b` (with
`ContinuousWithinAt f (Icc a b) 0` if `a = 0`) such that `conformableDerivWithin α f (Icc a b)`
is monotone and `f` is antitone on `Icc a b`,
`f ((a + b) / 2) ≤ (α / (b^α - a^α)) ∫_a^b f(s) d_α s ≤ f(b) + f(a) - f ((a + b) / 2)`. -/
theorem conformable_hermite_hadamard_Icc {α a b : ℝ} {f : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hmono : MonotoneOn (conformableDerivWithin α f (Icc a b)) (Icc a b))
    (hanti : AntitoneOn f (Icc a b)) :
    f ((a + b) / 2) ≤ (α / (b ^ α - a ^ α)) * conformableIntegral α f a b ∧
      (α / (b ^ α - a ^ α)) * conformableIntegral α f a b ≤ f b + f a - f ((a + b) / 2) := by
  have hord : ConformableDiffOrderOn α (0 + 1) f (Icc a b) := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hf
  have hthm := conformable_taylorRemainder_steffensen_Icc (n := 0) hα0 hα1 ha hab hord hf0
    (by simpa only [Nat.zero_add, iteratedConformableDerivWithin_one] using hmono)
    (by simpa only [iteratedConformableDerivWithin_zero] using hanti)
  dsimp only at hthm
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul, Nat.cast_zero,
    zero_add, iteratedConformableDerivWithin_zero, conformableTaylorRemainderWithin_zero] at hthm
  have hf_cont : ContinuousOn f (Icc a b) :=
    hord.continuousOn_Icc ha hab Nat.zero_lt_one fun h0 _ ↦ hf0 (le_antisymm h0.1 ha)
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα0)
  have hprod : (α / (b ^ α - a ^ α)) * conformableIntegral α (fun s ↦ f s - f a) a b =
      (α / (b ^ α - a ^ α)) * conformableIntegral α f a b - f a := by
    rw [conformableIntegral_sub_const_Icc hα0 hab hf_cont]; field_simp [hα0.ne', hden.ne']
  rw [hprod, show a + (b - a) / 2 = (a + b) / 2 by ring,
    show b - (b - a) / 2 = (a + b) / 2 by ring] at hthm
  exact ⟨by linarith [hthm.1], by linarith [hthm.2]⟩

/-- **Global conformable Hermite–Hadamard inequality (first form) on `[0, ∞)`**: for `0 < α ≤ 1`,
`0 ≤ a < b`, and `f` conformably differentiable of order `α` on `Ici 0` with
`ContinuousWithinAt f (Ici 0) 0`, `MonotoneOn (conformableDeriv α f) (Ici 0)`, and
`AntitoneOn f (Ici 0)`,
`f ((a + b) / 2) ≤ (α / (b^α - a^α)) ∫_a^b f(s) d_α s ≤ f(b) + f(a) - f ((a + b) / 2)`. -/
theorem conformable_hermite_hadamard {α a b : ℝ} {f : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) (hf : ConformableDifferentiableOn α f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hmono : MonotoneOn (conformableDeriv α f) (Ici 0))
    (hanti : AntitoneOn f (Ici 0)) :
    f ((a + b) / 2) ≤ (α / (b ^ α - a ^ α)) * conformableIntegral α f a b ∧
      (α / (b ^ α - a ^ α)) * conformableIntegral α f a b ≤ f b + f a - f ((a + b) / 2) := by
  have hord : ConformableDiffOrderOn α 1 f (Ici 0) := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hf
  have heq1 := iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hord le_rfl
  simp only [iteratedConformableDerivWithin_one, iteratedConformableDeriv_one] at heq1
  exact conformable_hermite_hadamard_Icc hα0 hα1 ha hab
    (hord.mono_Icc_Ici ha hab 0 Nat.zero_lt_one)
    (fun _ ↦ hf0.mono fun _ hx ↦ ha.trans hx.1)
    (fun x hx y hy hxy ↦ by
      rw [heq1 hx, heq1 hy]; exact hmono (ha.trans hx.1) (ha.trans hy.1) hxy)
    (hanti.mono fun _ hx ↦ ha.trans hx.1)

end SteffensenTaylor

/-! ### Theorem 4.3 and Corollary 4.4 (Bounds under Derivative Enclosures) -/

section DerivativeBounds

/-- **Two-sided Steffensen Taylor-remainder bounds under derivative enclosures on `[a, b]`**:
for `0 < α ≤ 1`, `0 ≤ a < b`, `n : ℕ`, `m < M`, and `f` of conformable differentiability order
`n + 1` on `Icc a b` (with `ContinuousWithinAt f (Icc a b) 0` if `a = 0`) satisfying
`m ≤ iteratedConformableDerivWithin α (n + 1) f (Icc a b) t ≤ M` for all `t ∈ Icc a b`, with
`ℓ = (α (b - a) / ((b^α - a^α)(M - m))) (D_α^n f(b) - D_α^n f(a) - m (b^α - a^α) / α)`,
`∫_a^b R_{n, f}(a, t) d_α t` lies between the lower and upper Steffensen enclosure bounds. -/
theorem conformable_taylorRemainder_bounds_Icc {α a b m M : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 ≤ a) (hab : a < b) (hmM : m < M)
    (hf : ConformableDiffOrderOn α (n + 1) f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hbds : ∀ t ∈ Icc a b,
      m ≤ iteratedConformableDerivWithin α (n + 1) f (Icc a b) t ∧
        iteratedConformableDerivWithin α (n + 1) f (Icc a b) t ≤ M) :
    let ℓ := (α * (b - a) / ((b ^ α - a ^ α) * (M - m))) *
      (iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) a - m * ((b ^ α - a ^ α) / α))
    (m / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) +
        ((M - m) / (Nat.factorial (n + 2) : ℝ)) *
          ((b ^ α - (b - ℓ) ^ α) / α) ^ (n + 2) ≤
      conformableIntegral α
        (fun s ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a s) a b ∧
    conformableIntegral α
        (fun s ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a s) a b ≤
      (M / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) +
        ((m - M) / (Nat.factorial (n + 2) : ℝ)) *
          ((b ^ α - (a + ℓ) ^ α) / α) ^ (n + 2) := by
  intro ℓ
  have hf_int :
      AlphaFractionalIntegrable α (iteratedConformableDerivWithin α (n + 1) f (Icc a b)) a b :=
    alphaFractionalIntegrable_iterated_of_bound hα0 ha hab hf (C := max |m| |M|) fun t ht ↦
      abs_le.mpr
        ⟨by linarith [neg_abs_le m, le_max_left |m| |M|, (hbds t (Ioo_subset_Icc_self ht)).1],
         by linarith [le_abs_self M, le_max_right |m| |M|, (hbds t (Ioo_subset_Icc_self ht)).2]⟩
  have hden : 0 < b ^ α - a ^ α := sub_pos.mpr (rpow_lt_rpow ha hab hα0)
  have hMm : 0 < M - m := sub_pos.mpr hmM
  let F : ℝ → ℝ := fun t ↦
    (1 / (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1)
  let G : ℝ → ℝ := fun t ↦
    (1 / (M - m)) * (iteratedConformableDerivWithin α (n + 1) f (Icc a b) t - m)
  have hF_nonneg : ∀ t ∈ Icc a b, 0 ≤ F t := fun t ht ↦
    mul_nonneg (by positivity) (pow_nonneg
      (div_nonneg (sub_nonneg.mpr (rpow_le_rpow (ha.trans ht.1) ht.2 hα0.le)) hα0.le) _)
  have hF_anti : AntitoneOn F (Icc a b) := by
    intro x hx y hy hxy; dsimp only [F]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (sub_nonneg.mpr (rpow_le_rpow (ha.trans hy.1) hy.2 hα0.le)) hα0.le)
      (div_le_div_of_nonneg_right
        (sub_le_sub_left (rpow_le_rpow (ha.trans hx.1) hxy hα0.le) _) hα0.le) _)
      (by positivity)
  have hG_int : AlphaFractionalIntegrable α G a b :=
    (hf_int.sub (ContinuousOn.alphaFractionalIntegrable hα0 continuousOn_const)).const_mul _
  have hG_mem : ∀ t ∈ Icc a b, G t ∈ Icc 0 1 := fun t ht ↦
    ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (hbds t ht).1), by
      dsimp only [G]; rw [one_div_mul_eq_div, div_le_one hMm]; linarith [(hbds t ht).2]⟩
  have hG_int_val : conformableIntegral α G a b =
      (1 / (M - m)) * (iteratedConformableDerivWithin α n f (Icc a b) b -
        iteratedConformableDerivWithin α n f (Icc a b) a - m * ((b ^ α - a ^ α) / α)) := by
    change conformableIntegral α (fun t ↦
      (1 / (M - m)) * (iteratedConformableDerivWithin α (n + 1) f (Icc a b) t - m)) a b = _
    rw [conformableIntegral_const_mul,
      show (fun t ↦ iteratedConformableDerivWithin α (n + 1) f (Icc a b) t - m) =
        iteratedConformableDerivWithin α (n + 1) f (Icc a b) - fun _ ↦ m from rfl,
      conformableIntegral_sub hf_int
        (ContinuousOn.alphaFractionalIntegrable hα0 continuousOn_const),
      conformableIntegral_iteratedConformableDerivWithin_Icc hα0 ha hab hf hf0 hf_int
        (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le),
      show (fun _ : ℝ ↦ m) = fun _ ↦ m * (1 : ℝ) by ext; ring,
      conformableIntegral_const_mul, conformableIntegral_const_one hα0]
  have hlen : steffensenLength α a b G = ℓ := by
    rw [steffensenLength_apply, hG_int_val]; dsimp only [ℓ]; field_simp [hden.ne', hMm.ne']
  have hℓ_mem : ℓ ∈ Icc 0 (b - a) := hlen ▸ steffensenLength_mem_Icc hα0 ha hab hG_int hG_mem
  have hsteff := fractional_steffensen hα0 hα1 ha hab hF_nonneg hF_anti hG_int hG_mem
  rw [hlen] at hsteff
  have hleft : conformableIntegral α F (b - ℓ) b =
      (1 / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - (b - ℓ) ^ α) / α) ^ (n + 2) := by
    rw [conformableIntegral_sub_rpow_pow_div_factorial n hα0 (by linarith [hℓ_mem.2])
      (ha.trans hab.le), sub_self, zero_div, zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero]
  have hright : conformableIntegral α F a (a + ℓ) =
      (1 / (Nat.factorial (n + 2) : ℝ)) *
        (((b ^ α - a ^ α) / α) ^ (n + 2) - ((b ^ α - (a + ℓ) ^ α) / α) ^ (n + 2)) :=
    conformableIntegral_sub_rpow_pow_div_factorial n hα0 ha (by linarith [hℓ_mem.1])
  have hF_cont : Continuous F :=
    continuous_const.mul
      ((((continuous_const.sub (continuous_rpow_const hα0.le)).div_const α).pow (n + 1)))
  have hF_int : AlphaFractionalIntegrable α F a b :=
    ContinuousOn.alphaFractionalIntegrable hα0 hF_cont.continuousOn
  have hterm_int : AlphaFractionalIntegrable α
      (fun t ↦ (iteratedConformableDerivWithin α (n + 1) f (Icc a b) t /
        (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1)) a b := by
    have heq : (fun t ↦ (iteratedConformableDerivWithin α (n + 1) f (Icc a b) t /
          (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1)) =
        iteratedConformableDerivWithin α (n + 1) f (Icc a b) * F := by
      ext t; dsimp only [Pi.mul_apply, F]; ring
    rw [heq]; exact hf_int.mul_continuousOn hF_cont.continuousOn
  have hmid : conformableIntegral α (fun t ↦ F t * G t) a b =
      (1 / (M - m)) * conformableIntegral α
        (fun s ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a s) a b -
      (m / ((M - m) * (Nat.factorial (n + 2) : ℝ))) * ((b ^ α - a ^ α) / α) ^ (n + 2) := by
    have hsplit : (fun t ↦ F t * G t) =
        (fun t ↦ (1 / (M - m)) * ((iteratedConformableDerivWithin α (n + 1) f (Icc a b) t /
          (Nat.factorial (n + 1) : ℝ)) * ((b ^ α - t ^ α) / α) ^ (n + 1))) -
        fun t ↦ (m / (M - m)) * F t := by
      ext t; dsimp only [Pi.sub_apply, F, G]; ring
    rw [hsplit, conformableIntegral_sub (hterm_int.const_mul _) (hF_int.const_mul _),
      conformableIntegral_const_mul, conformableIntegral_const_mul,
      integral_conformableTaylorRemainderWithin_Icc_right hα0 ha hab
        (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1) hf hf0 hf_int,
      conformableIntegral_sub_rpow_pow_div_factorial n hα0 ha (ha.trans hab.le), sub_self,
      zero_div, zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero]
    field_simp [hMm.ne']
  rw [hleft, hright, hmid] at hsteff
  have hlow := mul_le_mul_of_nonneg_left hsteff.1 hMm.le
  have hup := mul_le_mul_of_nonneg_left hsteff.2 hMm.le
  have hmid_mul : (M - m) * ((1 / (M - m)) * conformableIntegral α
        (fun s ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a s) a b -
      (m / ((M - m) * (Nat.factorial (n + 2) : ℝ))) * ((b ^ α - a ^ α) / α) ^ (n + 2)) =
      conformableIntegral α
        (fun s ↦ conformableTaylorRemainderWithin α (n : ℤ) f (Icc a b) a s) a b -
      (m / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) := by
    field_simp [hMm.ne']
  rw [show (M - m) * ((1 / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - (b - ℓ) ^ α) / α) ^ (n + 2)) =
      ((M - m) / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - (b - ℓ) ^ α) / α) ^ (n + 2) by ring,
    hmid_mul] at hlow
  rw [hmid_mul, show (M - m) * ((1 / (Nat.factorial (n + 2) : ℝ)) *
      (((b ^ α - a ^ α) / α) ^ (n + 2) - ((b ^ α - (a + ℓ) ^ α) / α) ^ (n + 2))) =
      ((M - m) / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) +
        ((m - M) / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - (a + ℓ) ^ α) / α) ^ (n + 2)
      by ring] at hup
  exact ⟨by linarith [hlow], by
    have : (M / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) =
        (m / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) +
          ((M - m) / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) := by ring
    linarith [hup]⟩

/-- **Global two-sided Steffensen Taylor-remainder bounds under derivative enclosures**:
for `0 < α ≤ 1`, `0 ≤ a < b`, `n : ℕ`, `m < M`, and `f` of conformable differentiability order
`n + 1` on `Ici 0` with `ContinuousWithinAt f (Ici 0) 0` satisfying
`m ≤ iteratedConformableDeriv α (n + 1) f t ≤ M` for all `t ∈ Icc a b`, with
`ℓ = (α (b - a) / ((b^α - a^α)(M - m))) (D_α^n f(b) - D_α^n f(a) - m (b^α - a^α) / α)`,
`∫_a^b R_{n, f}(a, s) d_α s` lies between the lower and upper Steffensen enclosure bounds. -/
theorem conformable_taylorRemainder_bounds {α a b m M : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 ≤ a) (hab : a < b) (hmM : m < M)
    (hf : ConformableDiffOrderOn α (n + 1) f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hbds : ∀ t ∈ Icc a b,
      m ≤ iteratedConformableDeriv α (n + 1) f t ∧
        iteratedConformableDeriv α (n + 1) f t ≤ M) :
    let ℓ := (α * (b - a) / ((b ^ α - a ^ α) * (M - m))) *
      (iteratedConformableDeriv α n f b - iteratedConformableDeriv α n f a -
        m * ((b ^ α - a ^ α) / α))
    (m / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) +
        ((M - m) / (Nat.factorial (n + 2) : ℝ)) *
          ((b ^ α - (b - ℓ) ^ α) / α) ^ (n + 2) ≤
      conformableIntegral α (fun s ↦ conformableTaylorRemainder α (n : ℤ) f a s) a b ∧
    conformableIntegral α (fun s ↦ conformableTaylorRemainder α (n : ℤ) f a s) a b ≤
      (M / (Nat.factorial (n + 2) : ℝ)) * ((b ^ α - a ^ α) / α) ^ (n + 2) +
        ((m - M) / (Nat.factorial (n + 2) : ℝ)) *
          ((b ^ α - (a + ℓ) ^ α) / α) ^ (n + 2) := by
  intro ℓ
  have heq_n := iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf (Nat.le_succ n)
  have heq_n1 := iteratedConformableDerivWithin_Icc_eqOn_Icc ha hab hf le_rfl
  have hthm := conformable_taylorRemainder_bounds_Icc hα0 hα1 ha hab hmM
    (hf.mono_Icc_Ici ha hab) (fun _ ↦ hf0.mono fun _ hx ↦ ha.trans hx.1)
    (fun t ht ↦ by rw [heq_n1 ht]; exact hbds t ht)
  dsimp only at hthm
  rw [heq_n (right_mem_Icc.mpr hab.le), heq_n (left_mem_Icc.mpr hab.le),
    integral_conformableTaylorRemainderWithin_Icc_eq ha hab hf] at hthm
  exact hthm

/-- **First-order Steffensen integral bounds under derivative enclosures on `[a, b]`**: for
`0 < α ≤ 1`, `0 ≤ a < b`, `m < M`, and `f` conformably differentiable of order `α` on `Icc a b`
(with `ContinuousWithinAt f (Icc a b) 0` if `a = 0`) satisfying
`m ≤ conformableDerivWithin α f (Icc a b) t ≤ M` for all `t ∈ Icc a b`, with
`ℓ = (α (b - a) / ((b^α - a^α)(M - m))) (f(b) - f(a) - m (b^α - a^α) / α)`,
`∫_a^b f(t) d_α t - f(a)(b^α - a^α) / α` satisfies the two-sided Steffensen enclosure bounds. -/
theorem conformable_integral_bounds_Icc {α a b m M : ℝ} {f : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) (hmM : m < M) (hf : ConformableDifferentiableOn α f (Icc a b))
    (hf0 : a = 0 → ContinuousWithinAt f (Icc a b) 0)
    (hbds : ∀ t ∈ Icc a b,
      m ≤ conformableDerivWithin α f (Icc a b) t ∧ conformableDerivWithin α f (Icc a b) t ≤ M) :
    let ℓ := (α * (b - a) / ((b ^ α - a ^ α) * (M - m))) *
      (f b - f a - m * ((b ^ α - a ^ α) / α))
    (m / 2) * ((b ^ α - a ^ α) / α) ^ 2 +
        ((M - m) / 2) * ((b ^ α - (b - ℓ) ^ α) / α) ^ 2 ≤
      conformableIntegral α f a b - f a * ((b ^ α - a ^ α) / α) ∧
    conformableIntegral α f a b - f a * ((b ^ α - a ^ α) / α) ≤
      (M / 2) * ((b ^ α - a ^ α) / α) ^ 2 +
        ((m - M) / 2) * ((b ^ α - (a + ℓ) ^ α) / α) ^ 2 := by
  intro ℓ
  have hord : ConformableDiffOrderOn α (0 + 1) f (Icc a b) := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hf
  have hthm := conformable_taylorRemainder_bounds_Icc (n := 0) hα0 hα1 ha hab hmM hord hf0
    (by simpa only [Nat.zero_add, iteratedConformableDerivWithin_one] using hbds)
  simp only [Nat.zero_add, Nat.factorial_two, Nat.cast_ofNat, Nat.cast_zero,
    iteratedConformableDerivWithin_zero, conformableTaylorRemainderWithin_zero,
    conformableIntegral_sub_const_Icc (f := f) hα0 hab
      (hord.continuousOn_Icc ha hab Nat.zero_lt_one fun h0 _ ↦ hf0 (le_antisymm h0.1 ha))] at hthm
  exact hthm

/-- **Global first-order Steffensen integral bounds under derivative enclosures on `[0, ∞)`**:
for `0 < α ≤ 1`, `0 ≤ a < b`, `m < M`, and `f` conformably differentiable of order `α` on `Ici 0`
with `ContinuousWithinAt f (Ici 0) 0` satisfying `m ≤ conformableDeriv α f t ≤ M` for all
`t ∈ Icc a b`, with `ℓ = (α (b - a) / ((b^α - a^α)(M - m))) (f(b) - f(a) - m (b^α - a^α) / α)`,
`∫_a^b f(t) d_α t - f(a)(b^α - a^α) / α` satisfies the two-sided Steffensen enclosure bounds. -/
theorem conformable_integral_bounds {α a b m M : ℝ} {f : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hab : a < b) (hmM : m < M) (hf : ConformableDifferentiableOn α f (Ici 0))
    (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hbds : ∀ t ∈ Icc a b, m ≤ conformableDeriv α f t ∧ conformableDeriv α f t ≤ M) :
    let ℓ := (α * (b - a) / ((b ^ α - a ^ α) * (M - m))) *
      (f b - f a - m * ((b ^ α - a ^ α) / α))
    (m / 2) * ((b ^ α - a ^ α) / α) ^ 2 +
        ((M - m) / 2) * ((b ^ α - (b - ℓ) ^ α) / α) ^ 2 ≤
      conformableIntegral α f a b - f a * ((b ^ α - a ^ α) / α) ∧
    conformableIntegral α f a b - f a * ((b ^ α - a ^ α) / α) ≤
      (M / 2) * ((b ^ α - a ^ α) / α) ^ 2 +
        ((m - M) / 2) * ((b ^ α - (a + ℓ) ^ α) / α) ^ 2 := by
  intro ℓ
  have hord : ConformableDiffOrderOn α 1 f (Ici 0) := fun k hk ↦ by
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hf
  have hthm := conformable_taylorRemainder_bounds (n := 0) hα0 hα1 ha hab hmM hord hf0
    (by simpa only [Nat.zero_add, iteratedConformableDeriv_one] using hbds)
  simp only [Nat.zero_add, Nat.factorial_two, Nat.cast_ofNat, Nat.cast_zero,
    iteratedConformableDeriv_zero, conformableTaylorRemainder_zero,
    conformableIntegral_sub_const_Icc (f := f) hα0 hab
      ((hord.continuousOn_Ici Nat.zero_lt_one fun _ ↦ hf0).mono fun _ hx ↦ ha.trans hx.1)]
    at hthm
  exact hthm

end DerivativeBounds

/-! ### Intended-Domain Witnesses -/

section Witnesses

private lemma conformableTime_half_mem_Icc_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    conformableTime (1 / 2) t ∈ Icc (0 : ℝ) 2 :=
  ⟨conformableTime_nonneg (by norm_num) ht.1,
    ((strictMonoOn_conformableTime (by norm_num)).monotoneOn ht.1 zero_le_one ht.2).trans_eq
      (by rw [conformableTime_def, Real.one_rpow]; norm_num)⟩

private lemma conformableDeriv_comp_conformableTime_half {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {t : ℝ} (ht : 0 ≤ t) :
    conformableDeriv (1 / 2) (g ∘ conformableTime (1 / 2)) t =
      deriv g (conformableTime (1 / 2) t) := by
  have hcomp := iteratedConformableDeriv_comp_conformableTime (n := 1)
    (by norm_num : (0 : ℝ) < 1 / 2) hg.contDiffOn 1 le_rfl t ht
  rwa [iteratedConformableDeriv_one, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    hg.contDiffAt (conformableTime_nonneg (by norm_num) ht), iteratedDeriv_one] at hcomp

private lemma witness_sq_sub_props :
    ConformableDiffOrderOn (1 / 2) 1 (fun t ↦ (2 - conformableTime (1 / 2) t) ^ 2) (Icc 0 1) ∧
    ContinuousWithinAt (fun t ↦ (2 - conformableTime (1 / 2) t) ^ 2) (Icc 0 1) 0 ∧
    MonotoneOn
      (conformableDerivWithin (1 / 2) (fun t ↦ (2 - conformableTime (1 / 2) t) ^ 2) (Icc 0 1))
      (Icc 0 1) ∧
    AntitoneOn (fun t ↦ (2 - conformableTime (1 / 2) t) ^ 2) (Icc 0 1) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let g : ℝ → ℝ := fun u ↦ (2 - u) ^ 2
  have hg : ContDiff ℝ 1 g := (contDiff_const.sub contDiff_id).pow 2
  have hord_ici := conformableDiffOrderOn_comp_conformableTime hα hg.contDiffOn
  have heq1 : EqOn (conformableDerivWithin (1 / 2) (g ∘ conformableTime (1 / 2)) (Icc 0 1))
      (conformableDeriv (1 / 2) (g ∘ conformableTime (1 / 2))) (Icc 0 1) :=
    iteratedConformableDerivWithin_Icc_eqOn_Icc le_rfl zero_lt_one hord_ici le_rfl
  have hg' : deriv g = fun u ↦ 2 * u - 4 := by
    ext u
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 - z) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (2 : ℝ)
    convert (h1.pow 2).deriv using 1; ring
  refine ⟨hord_ici.mono_Icc_Ici le_rfl zero_lt_one,
    (hg.continuous.comp (continuous_conformableTime hα.le)).continuousAt.continuousWithinAt,
    fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · change conformableDerivWithin (1 / 2) (g ∘ conformableTime (1 / 2)) (Icc 0 1) x ≤
      conformableDerivWithin (1 / 2) (g ∘ conformableTime (1 / 2)) (Icc 0 1) y
    rw [heq1 hx, heq1 hy, conformableDeriv_comp_conformableTime_half hg hx.1,
      conformableDeriv_comp_conformableTime_half hg hy.1, hg']
    linarith [(strictMonoOn_conformableTime hα).monotoneOn hx.1 hy.1 hxy]
  · have hux := conformableTime_half_mem_Icc_of_mem_Icc hx
    have huy := conformableTime_half_mem_Icc_of_mem_Icc hy
    have hu_le := (strictMonoOn_conformableTime hα).monotoneOn hx.1 hy.1 hxy
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (by linarith [huy.2]), abs_of_nonneg (by linarith [hux.2])]; linarith)
/-- Non-constant witness (`α = 1 / 2`, `[0, 1]`, `f(t) = (2 - φ_{1/2}(t))^2`) for
`conformable_hermite_hadamard_Icc`. -/
theorem conformable_hermite_hadamard_witness :
    let f : ℝ → ℝ := fun t ↦ (2 - conformableTime (1 / 2) t) ^ 2
    f ((0 + 1) / 2) ≤
        ((1 / 2 : ℝ) / ((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ))) *
          conformableIntegral (1 / 2) f 0 1 ∧
      ((1 / 2 : ℝ) / ((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ))) *
          conformableIntegral (1 / 2) f 0 1 ≤
        f 1 + f 0 - f ((0 + 1) / 2) := by
  obtain ⟨hord, hcont0, hmono, hanti⟩ := witness_sq_sub_props
  exact conformable_hermite_hadamard_Icc (by norm_num) (by norm_num) le_rfl zero_lt_one
    (hord 0 Nat.zero_lt_one) (fun _ ↦ hcont0) hmono hanti

/-- Non-constant witness (`α = 1 / 2`, `[0, 1]`, `n = 0`, `f(t) = (2 - φ_{1/2}(t))^2`) for
`conformable_taylorRemainder_steffensen_Icc`. -/
theorem conformable_taylorRemainder_steffensen_witness :
    let f : ℝ → ℝ := fun t ↦ (2 - conformableTime (1 / 2) t) ^ 2
    iteratedConformableDerivWithin (1 / 2) 0 f (Icc 0 1) (0 + (1 - 0) / 2) -
        iteratedConformableDerivWithin (1 / 2) 0 f (Icc 0 1) 0 ≤
      (Nat.factorial 1 : ℝ) * ((1 / 2 : ℝ) / ((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ))) ^ 1 *
        conformableIntegral (1 / 2)
          (fun s ↦ conformableTaylorRemainderWithin (1 / 2) 0 f (Icc 0 1) 0 s) 0 1 ∧
    (Nat.factorial 1 : ℝ) * ((1 / 2 : ℝ) / ((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ))) ^ 1 *
        conformableIntegral (1 / 2)
          (fun s ↦ conformableTaylorRemainderWithin (1 / 2) 0 f (Icc 0 1) 0 s) 0 1 ≤
      iteratedConformableDerivWithin (1 / 2) 0 f (Icc 0 1) 1 -
        iteratedConformableDerivWithin (1 / 2) 0 f (Icc 0 1) (1 - (1 - 0) / 2) := by
  obtain ⟨hord, hcont0, hmono, hanti⟩ := witness_sq_sub_props
  simpa only [Nat.zero_add, Nat.cast_zero, zero_add] using
    conformable_taylorRemainder_steffensen_Icc (n := 0) (by norm_num) (by norm_num) le_rfl
      zero_lt_one hord (fun _ ↦ hcont0)
      (by simpa only [Nat.zero_add, iteratedConformableDerivWithin_one] using hmono)
      (by simpa only [iteratedConformableDerivWithin_zero] using hanti)

/-- Non-constant witness (`α = 1 / 2`, `[0, 1]`, `f(t) = (φ_{1/2}(t))^2`, `m = 0`, `M = 4`)
for `conformable_integral_bounds_Icc`. -/
theorem conformable_integral_bounds_witness :
    let f : ℝ → ℝ := fun t ↦ (conformableTime (1 / 2) t) ^ 2
    (0 / 2 : ℝ) * (((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2 +
        ((4 - 0) / 2 : ℝ) *
          (((1 : ℝ) ^ (1 / 2 : ℝ) - (1 - 1 / 2 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2 ≤
      conformableIntegral (1 / 2) f 0 1 -
        f 0 * (((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ∧
    conformableIntegral (1 / 2) f 0 1 -
        f 0 * (((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ≤
      (4 / 2 : ℝ) * (((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2 +
        ((0 - 4) / 2 : ℝ) *
          (((1 : ℝ) ^ (1 / 2 : ℝ) - (0 + 1 / 2 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ 2 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  have hg : ContDiff ℝ 1 g := contDiff_id.pow 2
  have hord_ici := conformableDiffOrderOn_comp_conformableTime hα hg.contDiffOn
  have heq1 : EqOn (conformableDerivWithin (1 / 2) (g ∘ conformableTime (1 / 2)) (Icc 0 1))
      (conformableDeriv (1 / 2) (g ∘ conformableTime (1 / 2))) (Icc 0 1) :=
    iteratedConformableDerivWithin_Icc_eqOn_Icc le_rfl zero_lt_one hord_ici le_rfl
  have hg' : deriv g = fun u ↦ 2 * u := by ext u; simp [g]
  have hthm := conformable_integral_bounds_Icc (f := g ∘ conformableTime (1 / 2)) hα (by norm_num)
    le_rfl zero_lt_one (by norm_num : (0 : ℝ) < 4)
    (hord_ici.mono_Icc_Ici le_rfl zero_lt_one 0 Nat.zero_lt_one)
    (fun _ ↦
      (hg.continuous.comp (continuous_conformableTime hα.le)).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      rw [heq1 ht, conformableDeriv_comp_conformableTime_half hg ht.1, hg']
      have hmem := conformableTime_half_mem_Icc_of_mem_Icc ht
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  dsimp only [g, Function.comp_apply] at hthm ⊢
  rwa [show ((1 / 2 : ℝ) * (1 - 0) / (((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)) * (4 - 0))) *
      (((conformableTime (1 / 2) 1) ^ 2) - ((conformableTime (1 / 2) 0) ^ 2) -
        0 * (((1 : ℝ) ^ (1 / 2 : ℝ) - (0 : ℝ) ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ))) = 1 / 2 by
      rw [conformableTime_def, conformableTime_def, Real.one_rpow, Real.zero_rpow hα.ne']
      norm_num] at hthm

end Witnesses

end Papers.arxiv_1409_5888
