module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Baeder, Howard S. Cohl, Hans
   Volkmer, "Generalizations of generating functions for higher continuous hypergeometric
   orthogonal polynomials in the Askey scheme", arXiv:1405.1918,
   https://arxiv.org/abs/1405.1918. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczekExt
public import Papers.arxiv_1405_1918.Defs
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.MeasureTheory.Integral.OrthogonalSeries
import Papers.arxiv_1405_1918.ContinuousHahnGenFun
import Papers.arxiv_1405_1918.ContinuousHahnOrth
import Papers.arxiv_1405_1918.MeixnerPollaczek
import Papers.arxiv_1405_1918.WilsonOrth
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Section 6 Definite Integrals (`arXiv:1405.1918`)

Formalizes all ten definite integral corollaries in Section 6 of Baeder–Cohl–Volkmer
(`arXiv:1405.1918v2`, Corollaries 6.1–6.10) using the weighted-$L^2$
orthogonality extraction infrastructure from `PaperLib.MeasureTheory.Integral.OrthogonalSeries`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1405.1918».integral_wilson_one`, `Papers.«arxiv-1405.1918».integral_wilson_two`:
  Wilson definite integrals (Corollaries 6.1, 6.2).
* `Papers.«arxiv-1405.1918».integral_cdh_one`, `Papers.«arxiv-1405.1918».integral_cdh_two`,
  `Papers.«arxiv-1405.1918».integral_cdh_three`: continuous dual Hahn definite integrals
  (Corollaries 6.3, 6.4, 6.5).
* `Papers.«arxiv-1405.1918».integral_ch_one`, `Papers.«arxiv-1405.1918».integral_ch_two`:
  continuous Hahn definite integrals (Corollaries 6.6, 6.7).
* `Papers.«arxiv-1405.1918».integral_mp_one`, `Papers.«arxiv-1405.1918».integral_mp_two`,
  `Papers.«arxiv-1405.1918».integral_mp_three`: Meixner–Pollaczek definite integrals
  (Corollaries 6.8, 6.9, 6.10).

## Source correspondence

* `higher.tex` (`arXiv:1405.1918v2`), Section 6 (L1233–1522):
  * Corollary 6.1 (Eq. (6.2), L1233–1249): `integral_wilson_one`.
  * Corollary 6.2 (Eq. (6.4), L1292–1307): `integral_wilson_two`.
  * Corollary 6.3 (L1326–1336): `integral_cdh_one`.
  * Corollary 6.4 (L1347–1357): `integral_cdh_two`.
  * Corollary 6.5 (L1366–1377): `integral_cdh_three`.
  * Corollary 6.6 (L1398–1423): `integral_ch_one`.
  * Corollary 6.7 (L1433–1450): `integral_ch_two`.
  * Corollary 6.8 (L1470–1482): `integral_mp_one`.
  * Corollary 6.9 (L1492–1502): `integral_mp_two`.
  * Corollary 6.10 (L1509–1517): `integral_mp_three`.

## Formalization notes

See `Papers/arxiv-1405.1918/DefiniteIntegralsErrata.lean` and `Papers/arxiv-1405.1918/README.md` for
the repaired non-pole guards, missing `ρ^k` and `2π` factors, extraneous `k!`, conjugate-pair
partition clarification, and `-d` vs `c - d` upper-parameter correction.
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Measurability and Pochhammer–Gamma Helper Lemmas -/

private lemma continuousAt_gamma_add_I_mul' {w : ℂ} (hw : 0 < w.re) (x : ℝ) :
    ContinuousAt (fun t : ℝ ↦ Complex.Gamma (w + Complex.I * (t : ℂ))) x :=
  (Complex.analyticAt_Gamma fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp (by fun_prop)

private lemma continuousAt_gamma_two_I_mul' {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ Complex.Gamma (2 * Complex.I * (t : ℂ))) x :=
  (Complex.analyticAt_Gamma fun m hm ↦ by
    have him : 2 * x = 0 := by simpa using congrArg Complex.im hm
    exact hx (by linarith)).continuousAt.comp (by fun_prop)

private lemma measurable_ofReal_wilsonRawWeight {a b c h : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hh : 0 < h.re) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (wilsonRawWeight a b c h x)) := by
  refine ENNReal.measurable_ofReal.comp
    (ContinuousOn.measurable_of_countable_compl (s := ({(0 : ℝ)}ᶜ)) (fun x hx ↦ ?_) (by simp))
  have hx0 : x ≠ 0 := by simpa using hx
  have h2ne : Complex.Gamma (2 * Complex.I * (x : ℂ)) ≠ 0 := by
    rw [show 2 * Complex.I * (x : ℂ) = 0 + ((2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero two_ne_zero hx0)
  rw [wilsonRawWeight_def]
  exact (((((continuousAt_gamma_add_I_mul' ha x).mul
    (continuousAt_gamma_add_I_mul' hb x)).mul
    (continuousAt_gamma_add_I_mul' hc x)).mul
    (continuousAt_gamma_add_I_mul' hh x)).div
    (continuousAt_gamma_two_I_mul' hx0) h2ne).norm.pow 2 |>.continuousWithinAt

private lemma measurable_ofReal_cdhRawWeight {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (cdhRawWeight a b c x)) := by
  refine ENNReal.measurable_ofReal.comp
    (ContinuousOn.measurable_of_countable_compl (s := ({(0 : ℝ)}ᶜ)) (fun x hx ↦ ?_) (by simp))
  have hx0 : x ≠ 0 := by simpa using hx
  have h2ne : Complex.Gamma (2 * Complex.I * (x : ℂ)) ≠ 0 := by
    rw [show 2 * Complex.I * (x : ℂ) = 0 + ((2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero two_ne_zero hx0)
  rw [cdhRawWeight_def]
  exact ((((continuousAt_gamma_add_I_mul' ha x).mul
    (continuousAt_gamma_add_I_mul' hb x)).mul
    (continuousAt_gamma_add_I_mul' hc x)).div
    (continuousAt_gamma_two_I_mul' hx0) h2ne).norm.pow 2 |>.continuousWithinAt

private lemma measurable_ofReal_chRawWeight {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (chRawWeight a c x)) := by
  refine ENNReal.measurable_ofReal.comp (continuous_iff_continuousAt.mpr fun x ↦ ?_).measurable
  rw [chRawWeight_def]
  exact ((continuousAt_gamma_add_I_mul' ha x).mul
    (continuousAt_gamma_add_I_mul' hc x)).norm.pow 2

private lemma measurable_ofReal_meixnerPollaczekWeight {lam : ℝ} (hlam : 0 < lam) (ψ : ℝ) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x)) :=
  ENNReal.measurable_ofReal.comp (continuous_meixnerPollaczekWeight hlam ψ).measurable

private lemma integral_withDensity_wilsonRawWeight_eq {a b c h : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hh : 0 < h.re) (F p : ℝ → ℂ) :
    ∫ x, F x * p x ∂((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c h x))) =
      ∫ x in Set.Ioi (0 : ℝ), F x * p x * (wilsonRawWeight a b c h x : ℂ) := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_wilsonRawWeight ha hb hc hh)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by rw [wilsonRawWeight_apply]; positivity), Complex.real_smul]; ring

private lemma integral_withDensity_cdhRawWeight_eq {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (F p : ℝ → ℂ) :
    ∫ x, F x * p x ∂((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (cdhRawWeight a b c x))) =
      ∫ x in Set.Ioi (0 : ℝ), F x * p x * (cdhRawWeight a b c x : ℂ) := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_cdhRawWeight ha hb hc)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by rw [cdhRawWeight_apply]; positivity), Complex.real_smul]; ring

private lemma integral_withDensity_chRawWeight_eq {a c : ℂ}
    (ha : 0 < a.re) (hc : 0 < c.re) (F p : ℝ → ℂ) :
    ∫ x : ℝ, F x * p x ∂(volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (chRawWeight a c x)) =
      ∫ x : ℝ, F x * p x * (chRawWeight a c x : ℂ) := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_chRawWeight ha hc)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by rw [chRawWeight_apply]; positivity), Complex.real_smul]; ring

private lemma gamma_add_nat_of_re_pos' {u : ℂ} (hu : 0 < u.re) (k : ℕ) :
    Complex.Gamma ((k : ℂ) + u) = Complex.Gamma u * (ascPochhammer ℂ k).eval u := by
  rw [add_comm (k : ℂ) u]
  exact Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer fun m _ h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma ascPochhammer_shift_sub_one_ne_zero' {u : ℂ} (hu : 0 < u.re) (k : ℕ) :
    (ascPochhammer ℂ k).eval ((k : ℂ) + u - 1) ≠ 0 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · refine Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos ?_ k
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

private lemma add_conj_of_im_eq' {z w : ℂ} (h : z.im = w.im) :
    z + starRingEnd ℂ w = (z.re : ℂ) + (w.re : ℂ) := by
  apply Complex.ext <;> simp [h]

private lemma add_conj_eq' (z : ℂ) : z + starRingEnd ℂ z = 2 * (z.re : ℂ) := by
  apply Complex.ext <;> simp; ring

private lemma real_Gamma_add_nat_cast (lam : ℝ) (hlam : 0 < lam) (k : ℕ) :
    ((Real.Gamma ((k : ℝ) + 2 * lam) : ℝ) : ℂ) =
      (Real.Gamma (2 * lam) : ℂ) * (ascPochhammer ℂ k).eval (2 * (lam : ℂ)) := by
  have hg : ∀ n : ℕ, Real.Gamma ((n : ℝ) + 2 * lam) =
      Real.Gamma (2 * lam) * (ascPochhammer ℝ n).eval (2 * lam) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one,
        show (n : ℝ) + 1 + 2 * lam = ((n : ℝ) + 2 * lam) + 1 by ring,
        Real.Gamma_add_one (by positivity : 0 < (n : ℝ) + 2 * lam).ne', ih,
        ascPochhammer_succ_eval, show (n : ℝ) + 2 * lam = 2 * lam + (n : ℝ) by ring]
      ring
  have hp : ∀ n : ℕ, (((ascPochhammer ℝ n).eval (2 * lam) : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval (2 * (lam : ℂ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
      push_cast; rfl
  rw [hg k, Complex.ofReal_mul, hp k]

/-! ### 2. Wilson Definite Integrals (Corollaries 6.1, 6.2) -/

private lemma integral_wilson_coeff_extract {a b c h : ℂ}
    (hconj : IsConjPairMultiset {a, b, c, h}) {F : ℝ → ℂ} {d_c : ℕ → ℂ} {s : ℕ → ℝ}
    (hs_nn : ∀ k, 0 ≤ s k)
    (hs_bd : ∀ k, ∫ x : ℝ, ‖(wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2)‖ ^ 2
        ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c h x))) ≤ (s k) ^ 2)
    (hd_sum : Summable fun k ↦ ‖d_c k‖ * s k)
    (hpt : ∀ x : ℝ,
      HasSum (fun n : ℕ ↦ d_c n * (wilsonPolyC a b c h n).eval ((x : ℂ) ^ 2)) (F x))
    (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), F x * (wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2) *
        (wilsonRawWeight a b c h x : ℂ) =
      d_c k * ((2 * Real.pi : ℂ) * (k ! : ℂ) *
        (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) *
        Complex.Gamma ((k : ℂ) + a + b) * Complex.Gamma ((k : ℂ) + a + c) *
        Complex.Gamma ((k : ℂ) + a + h) * Complex.Gamma ((k : ℂ) + b + c) *
        Complex.Gamma ((k : ℂ) + b + h) * Complex.Gamma ((k : ℂ) + c + h) /
        Complex.Gamma (2 * (k : ℂ) + a + b + c + h)) := by
  have hre := ((isConjPairMultiset_iff _).mp hconj).1
  have ha := hre a (by simp); have hb := hre b (by simp)
  have hc := hre c (by simp); have hh := hre h (by simp)
  let μ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c h x))
  let p : ℕ → ℝ → ℂ := fun n x ↦ (wilsonPolyC a b c h n).eval ((x : ℂ) ^ 2)
  have hextr := MeasureTheory.integral_mul_eq_of_orthogonal (μ := μ)
    (fun n ↦ memLp_wilsonPolyC_wilsonRawWeight ha hb hc hh n) hs_nn hs_bd hd_sum
    (Eventually.of_forall hpt) k fun n hn ↦ by
      simp only [μ, integral_withDensity_wilsonPolyC_mul hconj n k, hn, ↓reduceIte]
  rw [← integral_withDensity_wilsonRawWeight_eq ha hb hc hh F (p k), hextr]
  simp only [μ, integral_withDensity_wilsonPolyC_mul hconj k k, ↓reduceIte]

private lemma wilson_int_alg_one
    {skd skh ack bdk pk HG rk pi2 Gab Gac Gah Gbc Gbh Gch G2k : ℂ}
    (hskh : skh ≠ 0) (hG2k : G2k ≠ 0) (hack : ack ≠ 0) (hbdk : bdk ≠ 0) (hpk : pk ≠ 0) :
    skd / (skh * ack * bdk * pk) * HG * rk *
        (pi2 * pk * skh * Gab * (Gac * ack) * Gah * Gbc * Gbh * Gch / G2k) =
      pi2 * Gac * Gab * Gah * Gbc * Gch * Gbh * skd / (bdk * G2k) * HG * rk := by
  field_simp [hskh, hG2k, hack, hbdk, hpk]

private lemma wilson_int_alg_two
    {skd sd skh abk ack adk pk HG rk pi2 Gab Gac Gah Gbc Gbh Gch G2k : ℂ}
    (hskh : skh ≠ 0) (hG2k : G2k ≠ 0) (habk : abk ≠ 0) (hack : ack ≠ 0)
    (hadk : adk ≠ 0) (hpk : pk ≠ 0) :
    skd * sd / (skh * abk * ack * adk * pk) * HG * rk *
        (pi2 * pk * skh * (Gab * abk) * (Gac * ack) * Gah * Gbc * Gbh * Gch / G2k) =
      pi2 * Gab * Gac * Gah * Gbc * Gbh * Gch * skd * sd / (G2k * adk) * HG * rk := by
  field_simp [hskh, hG2k, habk, hack, hadk, hpk]

/-- **First Wilson definite integral (Corollary 6.1, Eq. (6.2),
`higher.tex:1233–1249`)**: holds for `‖ρ‖ < 1`, conjugate-pair parameter multisets
`{a, b, c, d}` and `{a, b, c, h}` in the open right half-plane, and the non-pole condition
`a + b + c + d ≠ 1`. -/
theorem integral_wilson_one {ρ : ℂ} (hρ : ‖ρ‖ < 1) {a b c d h : ℂ}
    (hconj₁ : IsConjPairMultiset {a, b, c, d}) (hconj₂ : IsConjPairMultiset {a, b, c, h})
    (hne : a + b + c + d ≠ 1) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        ordinaryHypergeometric (a + Complex.I * (x : ℂ)) (c + Complex.I * (x : ℂ))
            (a + c) ρ *
          ordinaryHypergeometric (b - Complex.I * (x : ℂ)) (d - Complex.I * (x : ℂ))
            (b + d) ρ *
          (wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2) *
          ((‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
              Complex.Gamma (c + Complex.I * (x : ℂ)) *
              Complex.Gamma (h + Complex.I * (x : ℂ)) /
              Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * Complex.Gamma (a + c) * Complex.Gamma ((k : ℂ) + a + b) *
          Complex.Gamma ((k : ℂ) + a + h) * Complex.Gamma ((k : ℂ) + b + c) *
          Complex.Gamma ((k : ℂ) + c + h) * Complex.Gamma ((k : ℂ) + b + h) *
          (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) /
          ((ascPochhammer ℂ k).eval (b + d) * Complex.Gamma (2 * (k : ℂ) + a + b + c + h)) *
        Hypergeometric.generalized
          ![d - h, 2 * (k : ℂ) + a + b + c + d - 1, (k : ℂ) + a + b, (k : ℂ) + b + c]
          ![(k : ℂ) + a + b + c + d - 1, 2 * (k : ℂ) + a + b + c + h, (k : ℂ) + b + d] ρ *
        ρ ^ k := by
  have hre₁ := ((isConjPairMultiset_iff _).mp hconj₁).1
  have hre₂ := ((isConjPairMultiset_iff _).mp hconj₂).1
  have ha := hre₂ a (by simp); have hb := hre₂ b (by simp)
  have hc := hre₂ c (by simp); have hd := hre₁ d (by simp); have hh := hre₂ h (by simp)
  have hac : 0 < (a + c).re := by simp; linarith
  have hbd : 0 < (b + d).re := by simp; linarith
  have hsh : 0 < (a + b + c + h).re := by simp; linarith
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_wilson_genFun_one_l2 hρ hconj₂ hd hne
  have hextr := integral_wilson_coeff_extract hconj₂ hs_nn hs_bd hd_sum
    (fun x ↦ hasSum_wilson_genFun_one hρ (x : ℂ) ha hb hc hd hh hne) k
  rw [show ∫ x in Set.Ioi (0 : ℝ), _ = _ from by
    simpa only [wilsonRawWeight_apply] using hextr]
  have hGac : Complex.Gamma ((k : ℂ) + a + c) =
      Complex.Gamma (a + c) * (ascPochhammer ℂ k).eval (a + c) := by
    rw [add_assoc (k : ℂ) a c]; exact gamma_add_nat_of_re_pos' hac k
  have hsh_ne : (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) ≠ 0 := by
    rw [show (k : ℂ) + a + b + c + h - 1 = (k : ℂ) + (a + b + c + h) - 1 by ring]
    exact ascPochhammer_shift_sub_one_ne_zero' hsh k
  have hG2k : Complex.Gamma (2 * (k : ℂ) + a + b + c + h) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hac_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac k
  have hbd_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hbd k
  have hkf_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hGac]
  exact wilson_int_alg_one hsh_ne hG2k hac_ne hbd_ne hkf_ne

/-- **Second Wilson definite integral (Corollary 6.2, Eq. (6.4),
`higher.tex:1292–1307`)**: holds for `‖ρ‖ < 1` and conjugate-pair parameter multisets
`{a, b, c, d}` and `{a, b, c, h}` in the open right half-plane. -/
theorem integral_wilson_two {ρ : ℂ} (hρ : ‖ρ‖ < 1) {a b c d h : ℂ}
    (hconj₁ : IsConjPairMultiset {a, b, c, d}) (hconj₂ : IsConjPairMultiset {a, b, c, h})
    (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (1 - ρ) ^ (1 - a - b - c - d) *
          Hypergeometric.generalizedSlit
            ![(a + b + c + d - 1) / 2, (a + b + c + d) / 2,
              a + Complex.I * (x : ℂ), a - Complex.I * (x : ℂ)]
            ![a + b, a + c, a + d] (-4 * ρ / (1 - ρ) ^ 2) *
          (wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2) * (wilsonRawWeight a b c h x : ℂ) =
      (2 * Real.pi : ℂ) * Complex.Gamma (a + b) * Complex.Gamma (a + c) *
          Complex.Gamma ((k : ℂ) + a + h) * Complex.Gamma ((k : ℂ) + b + c) *
          Complex.Gamma ((k : ℂ) + b + h) * Complex.Gamma ((k : ℂ) + c + h) *
          (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + d - 1) *
          (ascPochhammer ℂ k).eval (a + b + c + d - 1) /
          (Complex.Gamma (2 * (k : ℂ) + a + b + c + h) * (ascPochhammer ℂ k).eval (a + d)) *
        Hypergeometric.generalized
          ![2 * (k : ℂ) + a + b + c + d - 1, d - h, (k : ℂ) + b + c]
          ![2 * (k : ℂ) + a + b + c + h, a + d + (k : ℂ)] ρ *
        ρ ^ k := by
  have hre₁ := ((isConjPairMultiset_iff _).mp hconj₁).1
  have hre₂ := ((isConjPairMultiset_iff _).mp hconj₂).1
  have ha := hre₂ a (by simp); have hb := hre₂ b (by simp)
  have hc := hre₂ c (by simp); have hd := hre₁ d (by simp); have hh := hre₂ h (by simp)
  have hab : 0 < (a + b).re := by simp; linarith
  have hac : 0 < (a + c).re := by simp; linarith
  have had : 0 < (a + d).re := by simp; linarith
  have hsh : 0 < (a + b + c + h).re := by simp; linarith
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_wilson_genFun_two_l2 hρ hconj₂ hd
  rw [integral_wilson_coeff_extract hconj₂ hs_nn hs_bd hd_sum
    (fun x ↦ hasSum_wilson_genFun_two hρ (x : ℂ) ha hb hc hd hh) k]
  have hGab : Complex.Gamma ((k : ℂ) + a + b) =
      Complex.Gamma (a + b) * (ascPochhammer ℂ k).eval (a + b) := by
    rw [add_assoc (k : ℂ) a b]; exact gamma_add_nat_of_re_pos' hab k
  have hGac : Complex.Gamma ((k : ℂ) + a + c) =
      Complex.Gamma (a + c) * (ascPochhammer ℂ k).eval (a + c) := by
    rw [add_assoc (k : ℂ) a c]; exact gamma_add_nat_of_re_pos' hac k
  have hsh_ne : (ascPochhammer ℂ k).eval ((k : ℂ) + a + b + c + h - 1) ≠ 0 := by
    rw [show (k : ℂ) + a + b + c + h - 1 = (k : ℂ) + (a + b + c + h) - 1 by ring]
    exact ascPochhammer_shift_sub_one_ne_zero' hsh k
  have hG2k : Complex.Gamma (2 * (k : ℂ) + a + b + c + h) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hab_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab k
  have hac_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac k
  have had_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos had k
  have hkf_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hGab, hGac]
  exact wilson_int_alg_two hsh_ne hG2k hab_ne hac_ne had_ne hkf_ne

/-! ### 3. Continuous Dual Hahn Definite Integrals (Corollaries 6.3–6.5) -/

private lemma integral_cdh_coeff_extract {a b c : ℂ}
    (hconj : IsConjPairMultiset {a, b, c}) {F : ℝ → ℂ} {d_c : ℕ → ℂ} {s : ℕ → ℝ}
    (hs_nn : ∀ k, 0 ≤ s k)
    (hs_bd : ∀ k, ∫ x : ℝ, ‖(continuousDualHahnPoly a b c k).eval ((x : ℂ) ^ 2)‖ ^ 2
        ∂((volume.restrict (Set.Ioi 0)).withDensity
          (fun x ↦ ENNReal.ofReal (cdhRawWeight a b c x))) ≤ (s k) ^ 2)
    (hd_sum : Summable fun k ↦ ‖d_c k‖ * s k)
    (hpt : ∀ x : ℝ,
      HasSum (fun n : ℕ ↦ d_c n * (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)) (F x))
    (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), F x * (continuousDualHahnPoly a b c k).eval ((x : ℂ) ^ 2) *
        (cdhRawWeight a b c x : ℂ) =
      d_c k * ((2 * Real.pi : ℂ) * (k ! : ℂ) * Complex.Gamma ((k : ℂ) + a + b) *
        Complex.Gamma ((k : ℂ) + a + c) * Complex.Gamma ((k : ℂ) + b + c)) := by
  have hre := ((isConjPairMultiset_iff _).mp hconj).1
  have ha := hre a (by simp); have hb := hre b (by simp); have hc := hre c (by simp)
  let μ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (cdhRawWeight a b c x))
  let p : ℕ → ℝ → ℂ := fun n x ↦ (continuousDualHahnPoly a b c n).eval ((x : ℂ) ^ 2)
  have hextr := MeasureTheory.integral_mul_eq_of_orthogonal (μ := μ)
    (fun n ↦ memLp_cdhPoly_cdhRawWeight ha hb hc n) hs_nn hs_bd hd_sum
    (Eventually.of_forall hpt) k fun n hn ↦ by
      simp only [μ, integral_withDensity_cdhPoly_mul hconj n k, hn, ↓reduceIte]
  rw [← integral_withDensity_cdhRawWeight_eq ha hb hc F (p k), hextr]
  simp only [μ, integral_withDensity_cdhPoly_mul hconj k k, ↓reduceIte]

/-- **First continuous dual Hahn definite integral (Corollary 6.3, `higher.tex:1326–1336`)**:
with restored `ρ ^ k`, cancelled `k!` (`k!` in `(9.3.2)` cancels `k!` in Eq. (3.7)), and the
exact conjugate-pair hypothesis on `{a, d, f}` together with `0 < (a + b).re`. -/
theorem integral_cdh_one {ρ : ℂ} (hρ : ‖ρ‖ < 1) {a b d f : ℂ}
    (hab : 0 < (a + b).re) (hadf : IsConjPairMultiset {a, d, f}) (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (1 - ρ) ^ (-d + Complex.I * (x : ℂ)) *
          ordinaryHypergeometric (a + Complex.I * (x : ℂ)) (b + Complex.I * (x : ℂ))
            (a + b) ρ *
          (continuousDualHahnPoly a d f k).eval ((x : ℂ) ^ 2) *
          ((‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (d + Complex.I * (x : ℂ)) *
              Complex.Gamma (f + Complex.I * (x : ℂ)) /
              Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * Complex.Gamma ((k : ℂ) + a + d) * Complex.Gamma ((k : ℂ) + a + f) *
          Complex.Gamma ((k : ℂ) + d + f) / (ascPochhammer ℂ k).eval (a + b) *
        ordinaryHypergeometric (b - f) ((k : ℂ) + a + d) ((k : ℂ) + a + b) ρ * ρ ^ k := by
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_cdh_genFun_one_l2 hρ hab hadf
  have hextr := integral_cdh_coeff_extract hadf hs_nn hs_bd hd_sum
    (fun x ↦ (hasSum_cdh_genFun_one hρ (x : ℂ) hab d f).congr_fun fun n ↦ by ring) k
  rw [show ∫ x in Set.Ioi (0 : ℝ), _ = _ from by simpa only [cdhRawWeight_apply] using hextr]
  have hab_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab k
  have hkf_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hab_ne, hkf_ne]

/-- **Second continuous dual Hahn definite integral (Corollary 6.4, `higher.tex:1347–1357`)**:
with the restored `2π` prefactor from `(9.3.2)`. -/
theorem integral_cdh_two (ρ : ℂ) {a b c d : ℂ}
    (hab : 0 < (a + b).re) (hac : 0 < (a + c).re) (habd : IsConjPairMultiset {a, b, d})
    (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp ρ *
          Hypergeometric.generalized ![a + Complex.I * (x : ℂ), a - Complex.I * (x : ℂ)]
            ![a + b, a + c] (-ρ) *
          (continuousDualHahnPoly a b d k).eval ((x : ℂ) ^ 2) *
          ((‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
              Complex.Gamma (d + Complex.I * (x : ℂ)) /
              Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * Complex.Gamma (a + b) * Complex.Gamma ((k : ℂ) + a + d) *
          Complex.Gamma ((k : ℂ) + b + d) / (ascPochhammer ℂ k).eval (a + c) *
        Complex.kummerM (c - d) ((k : ℂ) + a + c) ρ * ρ ^ k := by
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_cdh_genFun_two_l2 ρ hab hac habd
  have hextr := integral_cdh_coeff_extract habd hs_nn hs_bd hd_sum
    (fun x ↦ (hasSum_cdh_genFun_two ρ (x : ℂ) hab hac d).congr_fun fun n ↦ by ring) k
  rw [show ∫ x in Set.Ioi (0 : ℝ), _ = _ from by simpa only [cdhRawWeight_apply] using hextr]
  have hGab : Complex.Gamma ((k : ℂ) + a + b) =
      Complex.Gamma (a + b) * (ascPochhammer ℂ k).eval (a + b) := by
    rw [add_assoc (k : ℂ) a b]; exact gamma_add_nat_of_re_pos' hab k
  have hab_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab k
  have hac_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac k
  have hkf_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hGab]; field_simp [hab_ne, hac_ne, hkf_ne]

/-- **Third continuous dual Hahn definite integral (Corollary 6.5, `higher.tex:1366–1377`)**:
with restored `2π` prefactor and upper parameter `c - d`. -/
theorem integral_cdh_three {ρ : ℂ} (hρ : ‖ρ‖ < 1) (γ : ℂ) {a b c d : ℂ}
    (hab : 0 < (a + b).re) (hac : 0 < (a + c).re) (habd : IsConjPairMultiset {a, b, d})
    (k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
        (1 - ρ) ^ (-γ) *
          Hypergeometric.generalizedSlit ![γ, a + Complex.I * (x : ℂ), a - Complex.I * (x : ℂ)]
            ![a + b, a + c] (ρ / (ρ - 1)) *
          (continuousDualHahnPoly a b d k).eval ((x : ℂ) ^ 2) *
          ((‖Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (b + Complex.I * (x : ℂ)) *
              Complex.Gamma (d + Complex.I * (x : ℂ)) /
              Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * (ascPochhammer ℂ k).eval γ * Complex.Gamma (a + b) *
          Complex.Gamma ((k : ℂ) + a + d) * Complex.Gamma ((k : ℂ) + b + d) /
          (ascPochhammer ℂ k).eval (a + c) *
        ordinaryHypergeometric (c - d) (γ + (k : ℂ)) ((k : ℂ) + a + c) ρ * ρ ^ k := by
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_cdh_genFun_three_l2 hρ γ hab hac habd
  have hextr := integral_cdh_coeff_extract habd hs_nn hs_bd hd_sum
    (fun x ↦ hasSum_cdh_genFun_three hρ (x : ℂ) γ hab hac d) k
  rw [show ∫ x in Set.Ioi (0 : ℝ), _ = _ from by simpa only [cdhRawWeight_apply] using hextr]
  have hGab : Complex.Gamma ((k : ℂ) + a + b) =
      Complex.Gamma (a + b) * (ascPochhammer ℂ k).eval (a + b) := by
    rw [add_assoc (k : ℂ) a b]; exact gamma_add_nat_of_re_pos' hab k
  have hab_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab k
  have hac_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac k
  have hkf_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hGab]; field_simp [hab_ne, hac_ne, hkf_ne]

/-! ### 4. Continuous Hahn Definite Integrals (Corollaries 6.6, 6.7) -/

private lemma ch_gamma_two_mul_denom {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re)
    (hac_im : a.im = c.im) (hne : a.re + c.re ≠ 1 / 2) (k : ℕ) :
    let u := a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1
    Complex.Gamma (2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c) =
        Complex.Gamma u * (4 : ℂ) ^ k * (ascPochhammer ℂ k).eval (u / 2) *
          (ascPochhammer ℂ k).eval (a + starRingEnd ℂ c) *
          (2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) ∧
      Complex.Gamma u ≠ 0 ∧
      (ascPochhammer ℂ k).eval (u / 2) ≠ 0 ∧
      2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1 ≠ 0 := by
  intro u
  have hu_eq : u = 2 * ((a.re : ℂ) + (c.re : ℂ)) - 1 := by
    dsimp [u]; linear_combination add_conj_eq' a + add_conj_eq' c
  have hu_ne : ∀ m : ℕ, u + (m : ℂ) ≠ 0 := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [hu_eq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_re, Complex.one_re,
      Complex.natCast_re, Complex.zero_re] at hre
    cases m with
    | zero => exact hne (by norm_num at hre; linarith)
    | succ r => push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hG2k : Complex.Gamma (2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c) =
      Complex.Gamma u * (ascPochhammer ℂ (2 * k)).eval u *
        (2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) := by
    have h1 := Hypergeometric.Gamma_add_natCast_eq_Gamma_mul_ascPochhammer (u := u) (n := 2 * k + 1)
      fun m _ ↦ hu_ne m
    rw [show u + ((2 * k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c
        by dsimp [u]; push_cast; ring,
      ascPochhammer_succ_eval, show u + ((2 * k : ℕ) : ℂ) =
        2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1 by
        dsimp [u]; push_cast; ring] at h1
    rw [h1]; ring
  have hu1_eq : (u + 1) / 2 = a + starRingEnd ℂ c := by
    rw [hu_eq, add_conj_of_im_eq' hac_im]; ring
  rw [Hypergeometric.ascPochhammer_two_mul_eq, hu1_eq] at hG2k
  refine ⟨by rw [hG2k]; ring, Complex.Gamma_ne_zero fun m hm ↦ hu_ne m (by linear_combination hm),
    Hypergeometric.ascPochhammer_eval_ne_zero fun m _ hm ↦ hu_ne (2 * m) ?_, ?_⟩
  · push_cast; linear_combination 2 * hm
  · simpa only [show u + ((2 * k : ℕ) : ℂ) =
      2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1 by dsimp [u]; push_cast; ring]
      using hu_ne (2 * k)

private lemma integral_ch_coeff_extract {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re)
    {F : ℝ → ℂ} {d_c : ℕ → ℂ} {s : ℕ → ℝ} (hs_nn : ∀ k, 0 ≤ s k)
    (hs_bd : ∀ k, ∫ x : ℝ,
        ‖(Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
          (x : ℂ)‖ ^ 2
        ∂(volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (chRawWeight a c x)) ≤ (s k) ^ 2)
    (hd_sum : Summable fun k ↦ ‖d_c k‖ * s k)
    (hpt : ∀ x : ℝ, HasSum (fun n : ℕ ↦ d_c n *
        (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) n).eval
          (x : ℂ)) (F x))
    (k : ℕ) :
    ∫ x : ℝ, F x * (chRawWeight a c x : ℂ) *
        (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval (x : ℂ) =
      d_c k * ((2 * Real.pi : ℂ) *
        (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
        Complex.Gamma ((k : ℂ) + a + starRingEnd ℂ a) *
        Complex.Gamma ((k : ℂ) + a + starRingEnd ℂ c) *
        Complex.Gamma ((k : ℂ) + c + starRingEnd ℂ a) *
        Complex.Gamma ((k : ℂ) + c + starRingEnd ℂ c) /
        ((k ! : ℂ) *
          Complex.Gamma (2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c))) := by
  let μ := volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (chRawWeight a c x)
  let p : ℕ → ℝ → ℂ := fun n x ↦
    (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) n).eval (x : ℂ)
  have hextr := MeasureTheory.integral_mul_eq_of_orthogonal (μ := μ)
    (fun n ↦ memLp_chPoly_chRawWeight ha hc n) hs_nn hs_bd hd_sum
    (Eventually.of_forall hpt) k fun n hn ↦ by
      simp only [μ, integral_withDensity_chPoly_mul ha hc n k, hn, ↓reduceIte]
  rw [show ∫ x : ℝ, F x * (chRawWeight a c x : ℂ) * p k x =
      ∫ x : ℝ, F x * p k x * (chRawWeight a c x : ℂ) from by
        refine integral_congr_ae (Eventually.of_forall fun _ ↦ by ring),
    ← integral_withDensity_chRawWeight_eq ha hc F (p k), hextr]
  simp only [μ, integral_withDensity_chPoly_mul ha hc k k, ↓reduceIte]

private lemma ch_int_alg_one
    {skab aak bbk skac rk HG pi2 Gaa Gac Gcc ack cck pk Gu c4k u2k n2k : ℂ}
    (haak : aak ≠ 0) (hbbk : bbk ≠ 0) (hskac : skac ≠ 0) (hack : ack ≠ 0)
    (hpk : pk ≠ 0) (hGu : Gu ≠ 0) (hc4k : c4k ≠ 0) (hu2k : u2k ≠ 0) (hn2k : n2k ≠ 0) :
    skab / (aak * bbk * skac) * rk * HG *
        (pi2 * skac * Gaa * aak * Gac * ack * Gac * ack * Gcc * cck /
          (pk * Gu * c4k * u2k * ack * n2k)) =
      pi2 * Gaa * Gac ^ 2 * Gcc * skab * ack * cck * (rk / c4k) /
        (pk * n2k * Gu * bbk * u2k) * HG := by
  field_simp [haak, hbbk, hskac, hack, hpk, hGu, hc4k, hu2k, hn2k]

private lemma ch_int_alg_two
    {sab skab aak abrk skac F21 mIrk pi2 Gaa Gac Gcc ack cck pk Gu c4k uk2 n2k : ℂ}
    (haak : aak ≠ 0) (habrk : abrk ≠ 0) (hskac : skac ≠ 0) (hack : ack ≠ 0)
    (hpk : pk ≠ 0) (hGu : Gu ≠ 0) (hc4k : c4k ≠ 0) (huk2 : uk2 ≠ 0) (hn2k : n2k ≠ 0) :
    sab * skab / (aak * abrk * skac) * F21 * mIrk *
        (pi2 * skac * (Gaa * aak) * (Gac * ack) * (Gac * ack) * (Gcc * cck) /
          (pk * (Gu * c4k * uk2 * ack * n2k))) =
      pi2 * mIrk * Gaa * Gcc * Gac ^ 2 * sab * skab * ack * cck /
        (c4k * pk * n2k * Gu * uk2 * abrk) * F21 := by
  field_simp [haak, habrk, hskac, hack, hpk, hGu, hc4k, huk2, hn2k]

/-- **First continuous Hahn definite integral (Corollary 6.6, `higher.tex:1398–1423`)**:
guarded by `a.re + b.re ≠ 1 / 2` (for the $k = 0$ ${}_4F_5$ lower parameter) and
`a.re + c.re ≠ 1 / 2` (non-pole of $\Gamma(2\mathrm{Re} a + 2\mathrm{Re} c - 1)$). -/
theorem integral_ch_one (ρ : ℂ) {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re)
    (hab : a.im = b.im) (hbc : b.im = c.im)
    (hne_ab : a.re + b.re ≠ 1 / 2) (hne_ac : a.re + c.re ≠ 1 / 2) (k : ℕ) :
    ∫ x : ℝ,
        Complex.kummerM (a + Complex.I * (x : ℂ)) (a + starRingEnd ℂ a) (-Complex.I * ρ) *
          Complex.kummerM (starRingEnd ℂ b - Complex.I * (x : ℂ)) (b + starRingEnd ℂ b)
            (Complex.I * ρ) *
          Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (c + Complex.I * (x : ℂ)) *
          Complex.Gamma (starRingEnd ℂ a - Complex.I * (x : ℂ)) *
          Complex.Gamma (starRingEnd ℂ c - Complex.I * (x : ℂ)) *
          (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
            (x : ℂ) =
      (2 * Real.pi : ℂ) * Complex.Gamma (a + starRingEnd ℂ a) *
          Complex.Gamma (a + starRingEnd ℂ c) ^ 2 * Complex.Gamma (c + starRingEnd ℂ c) *
          (ascPochhammer ℂ k).eval
            ((k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
          (ascPochhammer ℂ k).eval (a + starRingEnd ℂ c) *
          (ascPochhammer ℂ k).eval (c + starRingEnd ℂ c) * (ρ / 4) ^ k /
          ((k ! : ℂ) * (2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
            Complex.Gamma (a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
            (ascPochhammer ℂ k).eval (b + starRingEnd ℂ b) *
            (ascPochhammer ℂ k).eval ((a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) / 2)) *
        Hypergeometric.generalized
          ![((a.re : ℂ) + (b.re : ℂ) + (k : ℂ)) / 2,
            ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) + 1) / 2,
            (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2, (b.re : ℂ) - (c.re : ℂ)]
          ![(a.re : ℂ) + (b.re : ℂ) + ((k : ℂ) - 1) / 2,
            (a.re : ℂ) + (b.re : ℂ) + (k : ℂ) / 2, (b.re : ℂ) + (k : ℂ) / 2,
            (b.re : ℂ) + ((k : ℂ) + 1) / 2, (a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2]
          (-(ρ ^ 2) / 4) := by
  have haa : 0 < (a + starRingEnd ℂ a).re := by simp; linarith
  have hbb : 0 < (b + starRingEnd ℂ b).re := by simp; linarith
  have hcc : 0 < (c + starRingEnd ℂ c).re := by simp; linarith
  have hac_c : 0 < (a + starRingEnd ℂ c).re := by simp; linarith
  have hS_ac : 0 < (a + starRingEnd ℂ a + c + starRingEnd ℂ c).re := by simp; linarith
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_ch_genFun_one_l2 ρ ha hb hc hne_ab
  have hextr := integral_ch_coeff_extract ha hc hs_nn hs_bd hd_sum
    (fun x ↦ hasSum_ch_genFun_one ρ x ha hb hc hab hbc hne_ab) k
  rw [show ∫ x : ℝ, _ = _ from by
    simpa only [chRawWeight_eq_gamma_prod, mul_assoc] using hextr]
  have hac_eq : c + starRingEnd ℂ a = a + starRingEnd ℂ c := by
    rw [add_conj_of_im_eq' (hab.trans hbc), add_conj_of_im_eq' (hab.trans hbc).symm, add_comm]
  have hGaa : Complex.Gamma ((k : ℂ) + a + starRingEnd ℂ a) =
      Complex.Gamma (a + starRingEnd ℂ a) * (ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) := by
    rw [add_assoc (k : ℂ) a _]; exact gamma_add_nat_of_re_pos' haa k
  have hGcc : Complex.Gamma ((k : ℂ) + c + starRingEnd ℂ c) =
      Complex.Gamma (c + starRingEnd ℂ c) * (ascPochhammer ℂ k).eval (c + starRingEnd ℂ c) := by
    rw [add_assoc (k : ℂ) c _]; exact gamma_add_nat_of_re_pos' hcc k
  have hGac : Complex.Gamma ((k : ℂ) + a + starRingEnd ℂ c) =
      Complex.Gamma (a + starRingEnd ℂ c) * (ascPochhammer ℂ k).eval (a + starRingEnd ℂ c) := by
    rw [add_assoc (k : ℂ) a _]; exact gamma_add_nat_of_re_pos' hac_c k
  have hGca : Complex.Gamma ((k : ℂ) + c + starRingEnd ℂ a) =
      Complex.Gamma (a + starRingEnd ℂ c) * (ascPochhammer ℂ k).eval (a + starRingEnd ℂ c) := by
    rw [add_assoc (k : ℂ) c _, hac_eq]; exact gamma_add_nat_of_re_pos' hac_c k
  obtain ⟨hG2k, hGu_ne, hu2_ne, h2k_ne⟩ := ch_gamma_two_mul_denom ha hc (hab.trans hbc) hne_ac k
  have hSac_ne : (ascPochhammer ℂ k).eval
      ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) ≠ 0 := by
    rw [show (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1 =
      (k : ℂ) + (a + starRingEnd ℂ a + c + starRingEnd ℂ c) - 1 by ring]
    exact ascPochhammer_shift_sub_one_ne_zero' hS_ac k
  have haa_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos haa k
  have hbb_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hbb k
  have hac_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac_c k
  have hkf_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h4k_ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hGaa, hGcc, hGac, hGca, hG2k, div_pow]
  simp only [← mul_assoc]
  exact ch_int_alg_one haa_ne hbb_ne hSac_ne hac_ne hkf_ne hGu_ne h4k_ne hu2_ne h2k_ne

/-- **Second continuous Hahn definite integral (Corollary 6.7, `higher.tex:1433–1450`)**:
guarded by `a.re + c.re ≠ 1 / 2` (non-pole of $\Gamma(2\mathrm{Re} a + 2\mathrm{Re} c - 1)$
and non-zero denominator factor `(Re a + Re c - 1/2)_k`). -/
theorem integral_ch_two {ρ : ℂ} (hρ : ‖ρ‖ < 1) {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hab : a.im = b.im) (hbc : b.im = c.im)
    (hne_ac : a.re + c.re ≠ 1 / 2) (k : ℕ) :
    ∫ x : ℝ,
        (1 - ρ) ^ (1 - (a + starRingEnd ℂ a) - (b + starRingEnd ℂ b)) *
          Hypergeometric.generalizedSlit
            ![(a.re : ℂ) + (b.re : ℂ) - 1 / 2, (a.re : ℂ) + (b.re : ℂ),
              a + Complex.I * (x : ℂ)]
            ![a + starRingEnd ℂ a, a + starRingEnd ℂ b] (-4 * ρ / (1 - ρ) ^ 2) *
          ((‖Complex.Gamma (a + Complex.I * (x : ℂ)) *
              Complex.Gamma (c + Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) *
          (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
            (x : ℂ) =
      (2 * Real.pi : ℂ) * (-Complex.I * ρ) ^ k * Complex.Gamma (a + starRingEnd ℂ a) *
          Complex.Gamma (c + starRingEnd ℂ c) * Complex.Gamma (a + starRingEnd ℂ c) ^ 2 *
          (ascPochhammer ℂ k).eval (a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
          (ascPochhammer ℂ k).eval
            ((k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
          (ascPochhammer ℂ k).eval (a + starRingEnd ℂ c) *
          (ascPochhammer ℂ k).eval (c + starRingEnd ℂ c) /
          ((4 : ℂ) ^ k * (k ! : ℂ) *
            (2 * (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
            Complex.Gamma (a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) *
            (ascPochhammer ℂ k).eval ((a.re : ℂ) + (c.re : ℂ) - 1 / 2) *
            (ascPochhammer ℂ k).eval ((a.re : ℂ) + (b.re : ℂ))) *
        ordinaryHypergeometric ((a.re : ℂ) + (b.re : ℂ) + (k : ℂ) - 1 / 2)
          ((b.re : ℂ) - (c.re : ℂ)) ((a.re : ℂ) + (c.re : ℂ) + (k : ℂ) + 1 / 2) (ρ ^ 2) := by
  have haa : 0 < (a + starRingEnd ℂ a).re := by simp; linarith
  have hab_r : 0 < ((a.re : ℂ) + (b.re : ℂ)).re := by simp; linarith
  have hcc : 0 < (c + starRingEnd ℂ c).re := by simp; linarith
  have hac_c : 0 < (a + starRingEnd ℂ c).re := by simp; linarith
  have hS_ac : 0 < (a + starRingEnd ℂ a + c + starRingEnd ℂ c).re := by simp; linarith
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_ch_genFun_two_l2 hρ ha hb hc
  have hextr := integral_ch_coeff_extract ha hc hs_nn hs_bd hd_sum
    (fun x ↦ hasSum_ch_genFun_two hρ x ha hb hc hab hbc) k
  rw [show ∫ x : ℝ, _ = _ from by simpa only [chRawWeight_apply] using hextr]
  have hac_eq : c + starRingEnd ℂ a = a + starRingEnd ℂ c := by
    rw [add_conj_of_im_eq' (hab.trans hbc), add_conj_of_im_eq' (hab.trans hbc).symm, add_comm]
  have hGaa : Complex.Gamma ((k : ℂ) + a + starRingEnd ℂ a) =
      Complex.Gamma (a + starRingEnd ℂ a) * (ascPochhammer ℂ k).eval (a + starRingEnd ℂ a) := by
    rw [add_assoc (k : ℂ) a _]; exact gamma_add_nat_of_re_pos' haa k
  have hGcc : Complex.Gamma ((k : ℂ) + c + starRingEnd ℂ c) =
      Complex.Gamma (c + starRingEnd ℂ c) * (ascPochhammer ℂ k).eval (c + starRingEnd ℂ c) := by
    rw [add_assoc (k : ℂ) c _]; exact gamma_add_nat_of_re_pos' hcc k
  have hGac : Complex.Gamma ((k : ℂ) + a + starRingEnd ℂ c) =
      Complex.Gamma (a + starRingEnd ℂ c) * (ascPochhammer ℂ k).eval (a + starRingEnd ℂ c) := by
    rw [add_assoc (k : ℂ) a _]; exact gamma_add_nat_of_re_pos' hac_c k
  have hGca : Complex.Gamma ((k : ℂ) + c + starRingEnd ℂ a) =
      Complex.Gamma (a + starRingEnd ℂ c) * (ascPochhammer ℂ k).eval (a + starRingEnd ℂ c) := by
    rw [add_assoc (k : ℂ) c _, hac_eq]; exact gamma_add_nat_of_re_pos' hac_c k
  obtain ⟨hG2k, hGu_ne, hu2_ne, h2k_ne⟩ := ch_gamma_two_mul_denom ha hc (hab.trans hbc) hne_ac k
  have hu2_eq : (a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) / 2 =
      (a.re : ℂ) + (c.re : ℂ) - 1 / 2 := by
    linear_combination (add_conj_eq' a + add_conj_eq' c) / 2
  rw [hu2_eq] at hG2k hu2_ne
  have hsp_ab : (ascPochhammer ℂ (2 * k)).eval (a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) =
      (ascPochhammer ℂ k).eval (a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) *
      (ascPochhammer ℂ k).eval ((k : ℂ) + a + starRingEnd ℂ a + b + starRingEnd ℂ b - 1) := by
    rw [show 2 * k = k + k by omega, Hypergeometric.ascPochhammer_eval_add]
    congr 2; ring
  have hSac_eq : a + starRingEnd ℂ a + c + starRingEnd ℂ c + (k : ℂ) - 1 =
      (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1 := by ring
  have hSac_ne : (ascPochhammer ℂ k).eval
      ((k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1) ≠ 0 := by
    rw [show (k : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c - 1 =
      (k : ℂ) + (a + starRingEnd ℂ a + c + starRingEnd ℂ c) - 1 by ring]
    exact ascPochhammer_shift_sub_one_ne_zero' hS_ac k
  have haa_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos haa k
  have hab_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hab_r k
  have hac_ne := Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hac_c k
  have hkf_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h4k_ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hsp_ab, hSac_eq, hGaa, hGcc, hGac, hGca, hG2k]
  exact ch_int_alg_two haa_ne hab_ne hSac_ne hac_ne hkf_ne hGu_ne h4k_ne hu2_ne h2k_ne

/-! ### 5. Meixner–Pollaczek Definite Integrals (Corollaries 6.8–6.10) -/

private lemma integral_mp_coeff_extract {lam ψ : ℝ} (hlam : 0 < lam)
    (hψ : ψ ∈ Set.Ioo 0 Real.pi) {F : ℝ → ℂ} {d_c : ℕ → ℂ} {s : ℕ → ℝ} (hs_nn : ∀ k, 0 ≤ s k)
    (hs_bd : ∀ k, ∫ x : ℝ,
        ‖(Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ)‖ ^ 2
        ∂(volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x)) ≤
        (s k) ^ 2)
    (hd_sum : Summable fun k ↦ ‖d_c k‖ * s k)
    (hpt : ∀ x : ℝ, HasSum (fun n : ℕ ↦ d_c n *
        (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ)) (F x))
    (k : ℕ) :
    ∫ x : ℝ, F x * (meixnerPollaczekWeight lam ψ x : ℂ) *
        (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) =
      d_c k * ((2 * Real.pi * Real.Gamma ((k : ℝ) + 2 * lam) /
        ((2 * Real.sin ψ) ^ (2 * lam) * (k ! : ℝ)) : ℝ) : ℂ) := by
  let μ := volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (meixnerPollaczekWeight lam ψ x)
  have horth (m n : ℕ) :
      ∫ x : ℝ,
          (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) m).eval (x : ℂ) *
            (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ) ∂μ =
        if m = n then ((2 * Real.pi * Real.Gamma ((n : ℝ) + 2 * lam) /
          ((2 * Real.sin ψ) ^ (2 * lam) * (n ! : ℝ)) : ℝ) : ℂ) else 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_ofReal_meixnerPollaczekWeight hlam ψ)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq :
        (fun x : ℝ ↦ (ENNReal.ofReal (meixnerPollaczekWeight lam ψ x)).toReal •
          ((Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) m).eval (x : ℂ) *
            (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ))) =
        fun x : ℝ ↦
          (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) m).eval (x : ℂ) *
            (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) n).eval (x : ℂ) *
            (meixnerPollaczekWeight lam ψ x : ℂ) := by
      ext x
      rw [ENNReal.toReal_ofReal (meixnerPollaczekWeight_nonneg lam ψ x), Complex.real_smul]; ring
    rw [heq]; exact integral_meixnerPollaczekPoly_mul hlam hψ m n
  have hextr := MeasureTheory.integral_mul_eq_of_orthogonal (μ := μ)
    (fun n ↦ memLp_mpPoly_meixnerPollaczekWeight hlam hψ n) hs_nn hs_bd hd_sum
    (Eventually.of_forall hpt) k fun n hn ↦ by simp only [horth n k, hn, ↓reduceIte]
  have hL :
      ∫ x : ℝ, F x *
          (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) ∂μ =
        ∫ x : ℝ, F x * (meixnerPollaczekWeight lam ψ x : ℂ) *
          (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_ofReal_meixnerPollaczekWeight hlam ψ)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (meixnerPollaczekWeight_nonneg lam ψ x), Complex.real_smul]; ring
  rw [← hL, hextr]; simp only [horth k k, ↓reduceIte]

/-- **First Meixner–Pollaczek definite integral (Corollary 6.8, `higher.tex:1470–1482`)**. -/
theorem integral_mp_one {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) (k : ℕ) :
    ∫ x : ℝ,
        (1 - Complex.exp (Complex.I * (phi : ℂ)) * ρ) ^ (-(lam : ℂ) + Complex.I * (x : ℂ)) *
          (1 - Complex.exp (-Complex.I * (phi : ℂ)) * ρ) ^
            (-(lam : ℂ) - Complex.I * (x : ℂ)) *
          ((Real.exp ((2 * ψ - Real.pi) * x) *
            ‖Complex.Gamma ((lam : ℂ) + Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) *
          (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) =
      (1 - ρ * ((Real.sin (ψ - phi) / Real.sin ψ : ℝ) : ℂ)) ^ (-2 * (lam : ℂ)) *
        ((2 * Real.pi * Real.Gamma ((k : ℝ) + 2 * lam) /
          ((2 * Real.sin ψ) ^ (2 * lam) * (k ! : ℝ)) : ℝ) : ℂ) *
        mpTildeRho phi ψ ρ ^ k := by
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_mp_genFun_one_l2 hlam hφ hψ hρ
  have hextr := integral_mp_coeff_extract hlam hψ hs_nn hs_bd hd_sum
    (fun x ↦ (hasSum_mp_genFun_one hlam hφ hψ x hρ).congr_fun fun n ↦ by ring) k
  rw [show ∫ x : ℝ, _ = _ from by simpa only [meixnerPollaczekWeight_apply] using hextr]; ring

/-- **Second Meixner–Pollaczek definite integral (Corollary 6.9, `higher.tex:1492–1502`)**. -/
theorem integral_mp_two {lam phi ψ : ℝ} (hlam : 0 < lam)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) (ρ : ℂ) (k : ℕ) :
    ∫ x : ℝ,
        Complex.exp ρ *
          Complex.kummerM ((lam : ℂ) + Complex.I * (x : ℂ)) (2 * (lam : ℂ))
            ((Complex.exp (-2 * Complex.I * (phi : ℂ)) - 1) * ρ) *
          ((Real.exp ((2 * ψ - Real.pi) * x) *
            ‖Complex.Gamma ((lam : ℂ) + Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) *
          (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) =
      Complex.exp (ρ * Complex.exp (-Complex.I * (phi : ℂ)) * (Real.sin (ψ - phi) : ℂ) /
          (Real.sin ψ : ℂ)) *
        ((Real.sin phi : ℂ) / (Real.sin ψ : ℂ)) ^ k *
        (((2 * Real.pi * Real.Gamma (2 * lam) : ℝ) : ℂ) * ρ ^ k /
          (Complex.exp (Complex.I * (k : ℂ) * (phi : ℂ)) *
            (((2 * Real.sin ψ) ^ (2 * lam) * (k ! : ℝ) : ℝ) : ℂ))) := by
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_mp_genFun_two_l2 phi hlam hψ ρ
  have hextr := integral_mp_coeff_extract hlam hψ hs_nn hs_bd hd_sum
    (fun x ↦ (hasSum_mp_genFun_two hlam hφ hψ x ρ).congr_fun fun n ↦ by ring) k
  rw [show ∫ x : ℝ, _ = _ from by simpa only [meixnerPollaczekWeight_apply] using hextr]
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo hψ
  have h2lam_ne : (ascPochhammer ℂ k).eval (2 * (lam : ℂ)) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by simp [hlam]) k
  have hden_ne : (((2 * Real.sin ψ) ^ (2 * lam) * (k ! : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr k.factorial_ne_zero))
  have hexp_ne := Complex.exp_ne_zero (Complex.I * (k : ℂ) * (phi : ℂ))
  have hsin_ne : (Real.sin ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsψ.ne'
  rw [Complex.ofReal_div, Complex.ofReal_mul, real_Gamma_add_nat_cast lam hlam k, div_pow]
  field_simp [h2lam_ne, hden_ne, hexp_ne, pow_ne_zero k hsin_ne]; push_cast; ring

/-- **Third Meixner–Pollaczek definite integral (Corollary 6.10, `higher.tex:1509–1517`)**. -/
theorem integral_mp_three {lam phi ψ : ℝ} (hlam : 0 < lam) (γ : ℂ)
    (hφ : phi ∈ Set.Ioo 0 Real.pi) (hψ : ψ ∈ Set.Ioo 0 Real.pi) {ρ : ℂ}
    (hρ : MpRadiusCond phi ψ ρ) (k : ℕ) :
    ∫ x : ℝ,
        (1 - ρ) ^ (-γ) *
          Hypergeometric.generalizedSlit ![γ, (lam : ℂ) + Complex.I * (x : ℂ)]
            ![2 * (lam : ℂ)] ((1 - Complex.exp (-2 * Complex.I * (phi : ℂ))) * ρ / (ρ - 1)) *
          ((Real.exp ((2 * ψ - Real.pi) * x) *
            ‖Complex.Gamma ((lam : ℂ) + Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) *
          (Polynomial.meixnerPollaczekPoly (lam : ℂ) (ψ : ℂ) k).eval (x : ℂ) =
      (1 - ρ * (Real.sin (ψ - phi) : ℂ) /
          (Complex.exp (Complex.I * (phi : ℂ)) * (Real.sin ψ : ℂ))) ^ (-γ - (k : ℂ)) *
        ((Real.sin phi : ℂ) / (Real.sin ψ : ℂ)) ^ k *
        ((ascPochhammer ℂ k).eval γ * ((Real.Gamma (2 * lam) * (2 * Real.pi) : ℝ) : ℂ) * ρ ^ k /
          (Complex.exp (Complex.I * (k : ℂ) * (phi : ℂ)) *
            (((2 * Real.sin ψ) ^ (2 * lam) * (k ! : ℝ) : ℝ) : ℂ))) := by
  obtain ⟨s, hs_nn, hs_bd, hd_sum⟩ := summable_mp_genFun_three_l2 hlam γ hφ hψ hρ
  let q : ℂ := ρ * (Real.sin (ψ - phi) : ℂ) /
    (Complex.exp (Complex.I * (phi : ℂ)) * (Real.sin ψ : ℂ))
  have hextr := integral_mp_coeff_extract hlam hψ hs_nn hs_bd hd_sum
    (fun x ↦ (hasSum_mp_genFun_three hlam γ hφ hψ x hρ).congr_fun fun n ↦ by ring) k
  rw [show ∫ x : ℝ, _ = _ from by simpa only [meixnerPollaczekWeight_apply] using hextr]
  have hsψ : 0 < Real.sin ψ := Real.sin_pos_of_mem_Ioo hψ
  have h1q : 1 - q ≠ 0 := one_sub_mpShift_ne_zero hφ hψ hρ
  have h2lam_ne : (ascPochhammer ℂ k).eval (2 * (lam : ℂ)) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos (by simp [hlam]) k
  have hden_ne : (((2 * Real.sin ψ) ^ (2 * lam) * (k ! : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr k.factorial_ne_zero))
  have hexp_ne := Complex.exp_ne_zero (Complex.I * (k : ℂ) * (phi : ℂ))
  have hsin_ne : (Real.sin ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsψ.ne'
  rw [Complex.ofReal_div, Complex.ofReal_mul, real_Gamma_add_nat_cast lam hlam k, div_pow,
    show -γ - (k : ℂ) = -γ + -(k : ℂ) by ring, Complex.cpow_add _ _ h1q]
  dsimp only [q]
  field_simp [h2lam_ne, hden_ne, hexp_ne, pow_ne_zero k hsin_ne]; push_cast; ring

end Papers.arxiv_1405_1918

end
