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

public import Papers.arxiv_1405_1918.Defs
public import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Racah
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.MeasureTheory.Integral.OrthogonalSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_1405_1918.ContinuousDualHahnGenFun
import Papers.arxiv_1405_1918.ContinuousDualHahnOrth
import Papers.arxiv_1405_1918.ContinuousHahn
import Papers.arxiv_1405_1918.ContinuousHahnGenFun
import Papers.arxiv_1405_1918.ContinuousHahnOrth
import Papers.arxiv_1405_1918.DefiniteIntegrals
import Papers.arxiv_1405_1918.Wilson
import Papers.arxiv_1405_1918.WilsonOrth
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Section 6 Definite Integral Counterexamples (`arXiv:1405.1918`)

Formalizes concrete counterexamples to every unguarded or misprinted definite integral statement in
Section 6 of Baeder–Cohl–Volkmer (`arXiv:1405.1918v2`, Corollaries 6.1–6.7)
under standard Lean axioms, verifying that every hypothesis added or formula repaired in
`Papers/arxiv-1405.1918/DefiniteIntegrals.lean` is necessary.

## Main declarations

* `Papers.«arxiv-1405.1918».not_integral_wilson_one_sum_eq_one`: necessity of `a + b + c + d ≠ 1`
  in Corollary 6.1 (`higher.tex:1233–1249`).
* `Papers.«arxiv-1405.1918».not_integral_cdh_one_missing_rho_pow`,
  `Papers.«arxiv-1405.1918».not_integral_cdh_one_extra_factorial`,
  `Papers.«arxiv-1405.1918».not_integral_cdh_one_not_conj_adf`: missing $\rho^k$ factor,
  extraneous $k!$ denominator, and parameter-partition requirement on $\{a, d, f\}$ in
  Corollary 6.3 (`higher.tex:1326–1336`).
* `Papers.«arxiv-1405.1918».not_integral_cdh_two_missing_two_pi`: missing $2\pi$ prefactor in
  Corollary 6.4 (`higher.tex:1347–1357`).
* `Papers.«arxiv-1405.1918».not_integral_cdh_three_literal`,
  `Papers.«arxiv-1405.1918».not_integral_cdh_three_neg_d_with_two_pi`: missing $2\pi$ prefactor
  and $-d$ vs $c - d$ upper parameter in Corollary 6.5 (`higher.tex:1366–1377`).
* `Papers.«arxiv-1405.1918».not_integral_ch_one_re_ab_eq_half`,
  `Papers.«arxiv-1405.1918».not_integral_ch_one_re_ac_eq_half`,
  `Papers.«arxiv-1405.1918».not_integral_ch_two_re_ac_eq_half`: necessity of
  `a.re + b.re ≠ 1 / 2` and `a.re + c.re ≠ 1 / 2` in Corollaries 6.6 and 6.7
  (`higher.tex:1398–1450`).
-/

public section

noncomputable section

namespace Papers.arxiv_1405_1918

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

/-! ### 1. Shared Measurability, Hypergeometric, and Series Helper Lemmas -/

private lemma isConjPairMultiset_pos_real_three {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsConjPairMultiset ({(a : ℂ), (b : ℂ), (c : ℂ)} : Multiset ℂ) := by
  simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] using
    isConjPairMultiset_of_real_pos (s := {a, b, c}) (by simp [ha, hb, hc])

private lemma isConjPairMultiset_pos_real_four {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    IsConjPairMultiset ({(a : ℂ), (b : ℂ), (c : ℂ), (d : ℂ)} : Multiset ℂ) := by
  simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] using
    isConjPairMultiset_of_real_pos (s := {a, b, c, d}) (by simp [ha, hb, hc, hd])

private lemma ordinaryHypergeometric_zero_left (b c z : ℂ) :
    ordinaryHypergeometric 0 b c z = 1 := by
  rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    Hypergeometric.generalized_eq_one_of_upper_zero _ z (i₀ := 0) rfl]

private lemma generalizedSlit_zero_right {q : ℕ} (a : Fin (q + 1) → ℂ) {b : Fin q → ℂ}
    (hb : ∀ j : Fin q, ∀ n : ℕ, b j + (n : ℂ) ≠ 0) :
    Hypergeometric.generalizedSlit a b 0 = 1 := by
  rw [Hypergeometric.generalizedSlit_eq_generalized a hb (by norm_num : ‖(0 : ℂ)‖ < 1),
    Hypergeometric.generalized_zero]

private lemma continuousAt_gamma_add_I_mul_err {w : ℂ} (hw : 0 < w.re) (x : ℝ) :
    ContinuousAt (fun t : ℝ ↦ Complex.Gamma (w + Complex.I * (t : ℂ))) x :=
  (Complex.analyticAt_Gamma fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp (by fun_prop)

private lemma measurable_ofReal_wilsonRawWeight' {a b c h : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hh : 0 < h.re) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (wilsonRawWeight a b c h x)) := by
  refine ENNReal.measurable_ofReal.comp
    (ContinuousOn.measurable_of_countable_compl (s := ({(0 : ℝ)}ᶜ)) (fun x hx ↦ ?_) (by simp))
  have hx0 : x ≠ 0 := by simpa using hx
  have h2c : ContinuousAt (fun t : ℝ ↦ Complex.Gamma (2 * Complex.I * (t : ℂ))) x :=
    (Complex.analyticAt_Gamma fun m hm ↦ by
      have him : 2 * x = 0 := by simpa using congrArg Complex.im hm
      exact hx0 (by linarith)).continuousAt.comp (by fun_prop)
  have h2ne : Complex.Gamma (2 * Complex.I * (x : ℂ)) ≠ 0 := by
    rw [show 2 * Complex.I * (x : ℂ) = 0 + ((2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero two_ne_zero hx0)
  rw [wilsonRawWeight_def]
  exact (((((continuousAt_gamma_add_I_mul_err ha x).mul
    (continuousAt_gamma_add_I_mul_err hb x)).mul
    (continuousAt_gamma_add_I_mul_err hc x)).mul
    (continuousAt_gamma_add_I_mul_err hh x)).div h2c h2ne).norm.pow 2 |>.continuousWithinAt

private lemma measurable_ofReal_chRawWeight' {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (chRawWeight a c x)) := by
  refine ENNReal.measurable_ofReal.comp (continuous_iff_continuousAt.mpr fun x ↦ ?_).measurable
  rw [chRawWeight_def]
  exact ((continuousAt_gamma_add_I_mul_err ha x).mul
    (continuousAt_gamma_add_I_mul_err hc x)).norm.pow 2

private lemma hasSum_of_shift_one {u v w : ℕ → ℂ} {S : ℂ} (hw : HasSum w S)
    (hu : Summable u) (hv : Summable v) (h0 : w 0 = u 0)
    (hsucc : ∀ m : ℕ, w (m + 1) = u (m + 1) + v m) :
    HasSum (fun k : ℕ ↦ u k + v k) S := by
  have hu_eq : HasSum u ((∑' k : ℕ, u k - u 0) + ∑ i ∈ Finset.range 1, u i) := by
    rw [Finset.sum_range_one, sub_add_cancel]; exact hu.hasSum
  have hw_eq : HasSum w ((S - u 0) + ∑ i ∈ Finset.range 1, w i) := by
    rw [Finset.sum_range_one, h0, sub_add_cancel]; exact hw
  have htail := ((hasSum_nat_add_iff 1).mpr hu_eq).add hv.hasSum
  have hw_tail : HasSum (fun m : ℕ ↦ u (m + 1) + v m) (S - u 0) :=
    ((hasSum_nat_add_iff 1).mpr hw_eq).congr_fun fun m ↦ (hsucc m).symm
  have heq : S - u 0 = (∑' k : ℕ, u k - u 0) + ∑' k : ℕ, v k := hw_tail.unique htail
  have hsum : S = ∑' k : ℕ, u k + ∑' k : ℕ, v k := by linear_combination heq
  rw [hsum]
  exact hu.hasSum.add hv.hasSum

private lemma hasSum_of_shift_two {u v w : ℕ → ℂ} {S : ℂ} (hw : HasSum w S)
    (hu : Summable u) (hv : Summable v) (h0 : w 0 = u 0) (h1 : w 1 = u 1)
    (hsucc : ∀ m : ℕ, w (m + 2) = u (m + 2) + v m) :
    HasSum (fun k : ℕ ↦ u k + v k) S := by
  have hu_eq : HasSum u ((∑' k : ℕ, u k - (u 0 + u 1)) + ∑ i ∈ Finset.range 2, u i) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, sub_add_cancel]; exact hu.hasSum
  have hw_eq : HasSum w ((S - (u 0 + u 1)) + ∑ i ∈ Finset.range 2, w i) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, sub_add_cancel]; exact hw
  have htail := ((hasSum_nat_add_iff 2).mpr hu_eq).add hv.hasSum
  have hw_tail : HasSum (fun m : ℕ ↦ u (m + 2) + v m) (S - (u 0 + u 1)) :=
    ((hasSum_nat_add_iff 2).mpr hw_eq).congr_fun fun m ↦ (hsucc m).symm
  have heq : S - (u 0 + u 1) = (∑' k : ℕ, u k - (u 0 + u 1)) + ∑' k : ℕ, v k :=
    hw_tail.unique htail
  have hsum : S = ∑' k : ℕ, u k + ∑' k : ℕ, v k := by linear_combination heq
  rw [hsum]
  exact hu.hasSum.add hv.hasSum

/-! ### 2. Wilson Integral Counterexample (Corollary 6.1) -/

private lemma wilson_errata_summable_shift {a b c d h ρ : ℂ} (hρ : ‖ρ‖ < 1)
    {C₁ Ca σa K₀ τ : ℝ} (hC₁ : 0 < C₁) (hCa : 0 < Ca) (hσa : 0 < σa) (hK₀ : 0 < K₀)
    (hc_le : ∀ n : ℕ, ‖ρ ^ n / ((ascPochhammer ℂ n).eval (a + c) *
      (ascPochhammer ℂ n).eval (b + d) * (n ! : ℂ))‖ ≤
        C₁ * (1 + (n : ℝ)) ^ 2 / (n ! : ℝ) ^ 3 * ‖ρ‖ ^ n)
    (hcoeff_le : ∀ n k : ℕ, k ≤ n →
      ‖wilsonConnCoeff a b c d h n k‖ ≤ Ca * (1 + (n : ℝ)) ^ σa * ((n ! : ℝ) / (k ! : ℝ)) ^ 3)
    {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hg_le : ∀ k, g k ≤ K₀ * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ τ)
    (j : ℕ) (hj : j ≤ 1) :
    Summable (fun k : ℕ ↦ ‖(ρ ^ (k + j) / ((ascPochhammer ℂ (k + j)).eval (a + c) *
      (ascPochhammer ℂ (k + j)).eval (b + d) * ((k + j)! : ℂ))) *
      wilsonConnCoeff a b c d h (k + j) k‖ * g k) := by
  let c_w : ℕ → ℂ := fun n ↦
    ρ ^ n / ((ascPochhammer ℂ n).eval (a + c) * (ascPochhammer ℂ n).eval (b + d) * (n ! : ℂ))
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hg_nn k)) (fun k ↦ ?_)
    ((Hypergeometric.summable_one_add_nat_rpow_mul_pow (2 + σa + τ) hρ).mul_left
      (C₁ * Ca * K₀ * 2 ^ (2 + σa) * ‖ρ‖ ^ j))
  have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_pos.ne'
  have hkjf : ((k + j : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + j).factorial_pos.ne'
  have hjr : (j : ℝ) ≤ 1 := by exact_mod_cast hj
  have h1k_le : 1 + ((k + j : ℕ) : ℝ) ≤ 2 * (1 + (k : ℝ)) := by push_cast; linarith
  have hp1 : (1 + ((k + j : ℕ) : ℝ)) ^ 2 ≤ 2 ^ 2 * (1 + (k : ℝ)) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) h1k_le 2).trans_eq (by ring)
  have hp2 : (1 + ((k + j : ℕ) : ℝ)) ^ σa ≤ 2 ^ σa * (1 + (k : ℝ)) ^ σa :=
    (Real.rpow_le_rpow (by positivity) h1k_le hσa.le).trans_eq
      (Real.mul_rpow two_pos.le h1k.le)
  have h2_eq : (2 : ℝ) ^ 2 * 2 ^ σa = 2 ^ (2 + σa) := by
    rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_add two_pos]; norm_num
  rw [norm_mul]
  calc _ ≤ (C₁ * (1 + ((k + j : ℕ) : ℝ)) ^ 2 / ((k + j : ℕ)! : ℝ) ^ 3 * ‖ρ‖ ^ (k + j)) *
          (Ca * (1 + ((k + j : ℕ) : ℝ)) ^ σa * (((k + j : ℕ)! : ℝ) / (k ! : ℝ)) ^ 3) *
          (K₀ * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ τ) := by
        gcongr
        · exact hg_nn k
        · exact hc_le (k + j)
        · exact hcoeff_le (k + j) k (Nat.le_add_right k j)
        · exact hg_le k
    _ ≤ (C₁ * (2 ^ 2 * (1 + (k : ℝ)) ^ 2) / ((k + j : ℕ)! : ℝ) ^ 3 * ‖ρ‖ ^ (k + j)) *
          (Ca * (2 ^ σa * (1 + (k : ℝ)) ^ σa) * (((k + j : ℕ)! : ℝ) / (k ! : ℝ)) ^ 3) *
          (K₀ * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ τ) := by gcongr
    _ = (C₁ * Ca * K₀ * 2 ^ (2 + σa) * ‖ρ‖ ^ j) *
          (((1 + (k : ℝ)) ^ (2 : ℝ) * (1 + (k : ℝ)) ^ σa * (1 + (k : ℝ)) ^ τ) * ‖ρ‖ ^ k) := by
        rw [← h2_eq, pow_add, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hkf, hkjf]
    _ = _ := by rw [← Real.rpow_add h1k, ← Real.rpow_add h1k]

private lemma wilson_errata_pt_and_l2 :
    let a : ℂ := 1 / 4; let b : ℂ := 1 / 4; let c : ℂ := 1 / 4; let d : ℂ := 1 / 4
    let h : ℂ := 5 / 4; let ρ : ℂ := 1 / 2
    let c_w : ℕ → ℂ := fun n ↦
      ρ ^ n / ((ascPochhammer ℂ n).eval (a + c) * (ascPochhammer ℂ n).eval (b + d) * (n ! : ℂ))
    let col : ℕ → ℂ := fun k ↦
      c_w k * wilsonConnCoeff a b c d h k k + c_w (k + 1) * wilsonConnCoeff a b c d h (k + 1) k
    (∀ x : ℝ, HasSum (fun k : ℕ ↦ col k * (wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2))
      (ordinaryHypergeometric (a + Complex.I * (x : ℂ)) (c + Complex.I * (x : ℂ)) (a + c) ρ *
        ordinaryHypergeometric (b - Complex.I * (x : ℂ)) (d - Complex.I * (x : ℂ)) (b + d) ρ)) ∧
      (∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
        (∀ k : ℕ, ∫ x : ℝ, ‖(wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2)‖ ^ 2
          ∂((volume.restrict (Set.Ioi 0)).withDensity
            (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c h x))) ≤ (s k) ^ 2) ∧
        Summable (fun k : ℕ ↦ ‖col k‖ * s k)) := by
  intro a b c d h ρ c_w col
  have hρ : ‖ρ‖ < 1 := by norm_num [ρ]
  have hms2 : IsConjPairMultiset {a, b, c, h} := by
    simpa [a, b, c, h] using isConjPairMultiset_pos_real_four (a := 1 / 4) (b := 1 / 4)
      (c := 1 / 4) (d := 5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hac : 0 < (a + c).re := by simp [a, c]
  have hbd : 0 < (b + d).re := by simp [b, d]
  have hbh : 0 < (b + h).re := by simp [b, h]; norm_num
  have hsh : 0 < (a + b + c + h).re := by simp [a, b, c, h]; norm_num
  have hconn_zero : ∀ n k : ℕ, k + 1 < n → wilsonConnCoeff a b c d h n k = 0 := fun n k hnk ↦ by
    have h1 : 1 < n - k := by omega
    have hpoch : (ascPochhammer ℂ (n - k)).eval (d - h) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]
      exact ⟨1, h1, by dsimp [d, h]; norm_num⟩
    simp [wilsonConnCoeff_apply, hpoch]
  let Kac := max 1 ((a + c).re⁻¹); let Kbd := max 1 ((b + d).re⁻¹)
  let C₁ : ℝ := Kac * Kbd
  have hC₁ : 0 < C₁ := by positivity
  have hc_le (n : ℕ) : ‖c_w n‖ ≤ C₁ * (1 + (n : ℝ)) ^ 2 / (n ! : ℝ) ^ 3 * ‖ρ‖ ^ n := by
    have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have h1 := Hypergeometric.inv_norm_ascPochhammer_le hac n
    have h2 := Hypergeometric.inv_norm_ascPochhammer_le hbd n
    simp only [c_w, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_inv]
    calc _ ≤ ‖ρ‖ ^ n * ((Kac * (1 + (n : ℝ)) / (n ! : ℝ)) * (Kbd * (1 + (n : ℝ)) / (n ! : ℝ)) *
            (n ! : ℝ)⁻¹) := by gcongr
      _ = _ := by dsimp only [C₁]; field_simp [hnf.ne']
  obtain ⟨Ca, σa, hCa, hσa, hcoeff_le⟩ := norm_wilsonConnCoeff_le (d := d) hsh
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hrow : HasSum (fun n : ℕ ↦ c_w n * (wilsonPolyC a b c d n).eval ((x : ℂ) ^ 2))
        (ordinaryHypergeometric (a + Complex.I * (x : ℂ)) (c + Complex.I * (x : ℂ)) (a + c) ρ *
          ordinaryHypergeometric (b - Complex.I * (x : ℂ)) (d - Complex.I * (x : ℂ))
            (b + d) ρ) := by
      refine (hasSum_wilsonPolyC_genFun_two a b c d (x : ℂ) hρ
        (fun n h0 ↦ by have hr := congrArg Complex.re h0; simp [a, c] at hr
                       linarith [Nat.cast_nonneg (α := ℝ) n])
        (fun n h0 ↦ by have hr := congrArg Complex.re h0; simp [b, d] at hr
                       linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun fun n ↦ ?_
      dsimp only [c_w]; ring
    obtain ⟨KW, σW, hKW, _, hW_le⟩ := exists_wilsonPolyC_bound (x : ℂ) hac hbh
    let u : ℕ → ℂ := fun k ↦
      c_w k * wilsonConnCoeff a b c d h k k * (wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2)
    let v : ℕ → ℂ := fun k ↦
      c_w (k + 1) * wilsonConnCoeff a b c d h (k + 1) k *
        (wilsonPolyC a b c h k).eval ((x : ℂ) ^ 2)
    have hu_sum : Summable u := by
      refine Summable.of_norm ?_
      simpa only [u, c_w, norm_mul, add_zero] using wilson_errata_summable_shift hρ hC₁ hCa hσa hKW
        hc_le hcoeff_le (fun _ ↦ norm_nonneg _) hW_le 0 (by omega)
    have hv_sum : Summable v := by
      refine Summable.of_norm ?_
      simpa only [v, c_w, norm_mul] using wilson_errata_summable_shift hρ hC₁ hCa hσa hKW
        hc_le hcoeff_le (fun _ ↦ norm_nonneg _) hW_le 1 le_rfl
    have h0_eq : c_w 0 * (wilsonPolyC a b c d 0).eval ((x : ℂ) ^ 2) = u 0 := by
      rw [wilsonPolyC_connect_one a b c d h (x : ℂ) 0 (by simp)]
      simp [u]
    have hsucc_eq (m : ℕ) :
        c_w (m + 1) * (wilsonPolyC a b c d (m + 1)).eval ((x : ℂ) ^ 2) = u (m + 1) + v m := by
      rw [wilsonPolyC_connect_one a b c d h (x : ℂ) (m + 1)
        (Hypergeometric.ascPochhammer_eval_ne_zero_of_re_pos hsh (2 * (m + 1)))]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
        rw [hconn_zero (m + 1) k (by have := Finset.mem_range.mp hk; omega), zero_mul], zero_add]
      dsimp only [u, v]; ring
    exact (hasSum_of_shift_one hrow hu_sum hv_sum h0_eq hsucc_eq).congr_fun fun k ↦ by
      dsimp only [u, v, col]; ring
  · obtain ⟨K, σ, hK, _, hbd_l2⟩ := exists_wilson_l2_bound hms2
    let s : ℕ → ℝ := fun k ↦ K * (k ! : ℝ) ^ 3 * (1 + (k : ℝ)) ^ σ
    refine ⟨s, fun _ ↦ by positivity, hbd_l2, ?_⟩
    have hs1 := wilson_errata_summable_shift (τ := σ) (g := s) hρ hC₁ hCa hσa hK hc_le hcoeff_le
      (fun _ ↦ by positivity) (fun _ ↦ le_rfl) 0 (by omega)
    have hs2 := wilson_errata_summable_shift (τ := σ) (g := s) hρ hC₁ hCa hσa hK hc_le hcoeff_le
      (fun _ ↦ by positivity) (fun _ ↦ le_rfl) 1 le_rfl
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans_eq (add_mul _ _ _))
      (hs1.add hs2)

/-- Counterexample showing that `a + b + c + d ≠ 1` cannot be omitted from Corollary 6.1
(`higher.tex:1233–1249`): at `a = b = c = d = 1 / 4`, `h = 5 / 4`, `k = 0`, `ρ = 1 / 2`, all
standing hypotheses hold and `a + b + c + d = 1`, yet the integral evaluates to `(7 / 8) * M`
whereas the literal formula gives `M ≠ 0`. -/
theorem not_integral_wilson_one_sum_eq_one :
    ‖(1 / 2 : ℂ)‖ < 1 ∧
      IsConjPairMultiset ({(1 / 4 : ℂ), 1 / 4, 1 / 4, 1 / 4} : Multiset ℂ) ∧
      IsConjPairMultiset ({(1 / 4 : ℂ), 1 / 4, 1 / 4, 5 / 4} : Multiset ℂ) ∧
      (1 / 4 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 = 1 ∧
      ∫ x in Set.Ioi (0 : ℝ),
          ordinaryHypergeometric ((1 / 4 : ℂ) + Complex.I * (x : ℂ))
              ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) ((1 / 4 : ℂ) + 1 / 4) (1 / 2 : ℂ) *
            ordinaryHypergeometric ((1 / 4 : ℂ) - Complex.I * (x : ℂ))
              ((1 / 4 : ℂ) - Complex.I * (x : ℂ)) ((1 / 4 : ℂ) + 1 / 4) (1 / 2 : ℂ) *
            (wilsonPolyC (1 / 4) (1 / 4) (1 / 4) (5 / 4) 0).eval ((x : ℂ) ^ 2) *
            ((‖Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((5 / 4 : ℂ) + Complex.I * (x : ℂ)) /
                  Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) ≠
        (2 * Real.pi : ℂ) * Complex.Gamma ((1 / 4 : ℂ) + 1 / 4) *
            Complex.Gamma ((0 : ℂ) + 1 / 4 + 1 / 4) *
            Complex.Gamma ((0 : ℂ) + 1 / 4 + 5 / 4) *
            Complex.Gamma ((0 : ℂ) + 1 / 4 + 1 / 4) *
            Complex.Gamma ((0 : ℂ) + 1 / 4 + 5 / 4) *
            Complex.Gamma ((0 : ℂ) + 1 / 4 + 5 / 4) *
            (ascPochhammer ℂ 0).eval ((0 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 - 1) /
            ((ascPochhammer ℂ 0).eval ((1 / 4 : ℂ) + 1 / 4) *
              Complex.Gamma (2 * (0 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 5 / 4)) *
          Hypergeometric.generalized
            ![(1 / 4 : ℂ) - 5 / 4, 2 * (0 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 - 1,
              (0 : ℂ) + 1 / 4 + 1 / 4, (0 : ℂ) + 1 / 4 + 1 / 4]
            ![(0 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 - 1,
              2 * (0 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 5 / 4, (0 : ℂ) + 1 / 4 + 1 / 4]
            (1 / 2 : ℂ) *
          (1 / 2 : ℂ) ^ 0 := by
  have hms1 : IsConjPairMultiset ({(1 / 4 : ℂ), 1 / 4, 1 / 4, 1 / 4} : Multiset ℂ) := by
    simpa using isConjPairMultiset_pos_real_four (a := 1 / 4) (b := 1 / 4) (c := 1 / 4)
      (d := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hms2 : IsConjPairMultiset ({(1 / 4 : ℂ), 1 / 4, 1 / 4, 5 / 4} : Multiset ℂ) := by
    simpa using isConjPairMultiset_pos_real_four (a := 1 / 4) (b := 1 / 4) (c := 1 / 4)
      (d := 5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, hms1, hms2, by norm_num, ?_⟩
  obtain ⟨hpt, s, hs_nn, hbd_l2, hd_sum⟩ := wilson_errata_pt_and_l2
  dsimp only at hpt hbd_l2 hd_sum
  let a : ℂ := 1 / 4; let b : ℂ := 1 / 4; let c : ℂ := 1 / 4; let d : ℂ := 1 / 4
  let h : ℂ := 5 / 4; let ρ : ℂ := 1 / 2
  have ha : 0 < a.re := by norm_num [a]
  have hb : 0 < b.re := by norm_num [b]
  have hc : 0 < c.re := by norm_num [c]
  have hh : 0 < h.re := by norm_num [h]
  have hms2' : IsConjPairMultiset {a, b, c, h} := hms2
  let μ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (wilsonRawWeight a b c h x))
  have hextr := MeasureTheory.integral_mul_eq_of_orthogonal (μ := μ)
    (fun n ↦ memLp_wilsonPolyC_wilsonRawWeight ha hb hc hh n) hs_nn hbd_l2
    hd_sum (Eventually.of_forall hpt) 0 fun n hn ↦ by
      simp only [μ, integral_withDensity_wilsonPolyC_mul hms2' n 0, hn, ↓reduceIte]
  have hw_int : ∫ x in Set.Ioi (0 : ℝ),
      ordinaryHypergeometric (a + Complex.I * (x : ℂ)) (c + Complex.I * (x : ℂ)) (a + c) ρ *
        ordinaryHypergeometric (b - Complex.I * (x : ℂ)) (d - Complex.I * (x : ℂ)) (b + d) ρ *
        (wilsonPolyC a b c h 0).eval ((x : ℂ) ^ 2) * (wilsonRawWeight a b c h x : ℂ) =
      ∫ x, (ordinaryHypergeometric (a + Complex.I * (x : ℂ)) (c + Complex.I * (x : ℂ))
          (a + c) ρ *
          ordinaryHypergeometric (b - Complex.I * (x : ℂ)) (d - Complex.I * (x : ℂ))
            (b + d) ρ) *
        (wilsonPolyC a b c h 0).eval ((x : ℂ) ^ 2) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_ofReal_wilsonRawWeight' ha hb hc hh)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by rw [wilsonRawWeight_apply]; positivity), Complex.real_smul]; ring
  rw [show ∫ x in Set.Ioi (0 : ℝ), _ = _ from by
      simpa only [wilsonRawWeight_apply] using hw_int.trans hextr]
  dsimp only [μ]; rw [integral_withDensity_wilsonPolyC_mul hms2' 0 0]; simp only [↓reduceIte]
  have hcol0 : ((ρ ^ 0 / ((ascPochhammer ℂ 0).eval (a + c) * (ascPochhammer ℂ 0).eval (b + d) *
        (0 ! : ℂ))) * wilsonConnCoeff a b c d h 0 0 +
      (ρ ^ 1 / ((ascPochhammer ℂ 1).eval (a + c) * (ascPochhammer ℂ 1).eval (b + d) * (1 ! : ℂ))) *
        wilsonConnCoeff a b c d h 1 0) = 7 / 8 := by
    dsimp only [wilsonConnCoeff_apply, a, b, c, d, h, ρ]; simp; norm_num
  have h43 : Hypergeometric.generalized
      ![(1 / 4 : ℂ) - 5 / 4, 2 * (0 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 - 1,
        (0 : ℂ) + 1 / 4 + 1 / 4, (0 : ℂ) + 1 / 4 + 1 / 4]
      ![(0 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 - 1,
        2 * (0 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 + 5 / 4, (0 : ℂ) + 1 / 4 + 1 / 4]
      (1 / 2 : ℂ) = 1 :=
    Hypergeometric.generalized_eq_one_of_upper_zero _ (1 / 2 : ℂ) (i₀ := 1) (by simp; norm_num)
  have hM_ne : (2 * Real.pi : ℂ) * Complex.Gamma (1 / 2) * Complex.Gamma (1 / 2) *
      Complex.Gamma (3 / 2) * Complex.Gamma (1 / 2) * Complex.Gamma (3 / 2) *
      Complex.Gamma (3 / 2) ≠ 0 := by
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2pi
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
  rw [h43]
  dsimp only [a, b, c, h]
  simp only [Nat.cast_zero, zero_add, mul_zero, ascPochhammer_zero, eval_one, pow_zero, one_mul,
    mul_one]
  norm_num [hcol0]
  intro heq
  have hdiff : ((7 / 8 : ℂ) - 1) * ((2 * Real.pi : ℂ) * Complex.Gamma (1 / 2) *
      Complex.Gamma (1 / 2) * Complex.Gamma (3 / 2) * Complex.Gamma (1 / 2) *
      Complex.Gamma (3 / 2) * Complex.Gamma (3 / 2)) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hdiff with hc0 | hm0
  · norm_num at hc0
  · exact hM_ne hm0

/-! ### 3. Continuous Dual Hahn Integral Counterexamples (Corollaries 6.3–6.5) -/

/-- Counterexample to the missing $\rho^k$ factor on the RHS of Corollary 6.3
(`higher.tex:1326–1336`): at `a = b = d = f = 1`, `k = 1`, `ρ = 0`, the integral vanishes (`0`)
whereas the literal RHS evaluates to `8π`. -/
theorem not_integral_cdh_one_missing_rho_pow :
    ‖(0 : ℂ)‖ < 1 ∧ 0 < ((1 : ℂ) + 1).re ∧
      IsConjPairMultiset ({(1 : ℂ), (1 : ℂ), (1 : ℂ)} : Multiset ℂ) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          (1 - (0 : ℂ)) ^ (-(1 : ℂ) + Complex.I * (x : ℂ)) *
            ordinaryHypergeometric ((1 : ℂ) + Complex.I * (x : ℂ))
              ((1 : ℂ) + Complex.I * (x : ℂ)) ((1 : ℂ) + 1) (0 : ℂ) *
            (continuousDualHahnPoly 1 1 1 1).eval ((x : ℂ) ^ 2) *
            ((‖Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) /
                  Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) ≠
        (2 * Real.pi : ℂ) * Complex.Gamma ((1 : ℂ) + 1 + 1) *
            Complex.Gamma ((1 : ℂ) + 1 + 1) * Complex.Gamma ((1 : ℂ) + 1 + 1) /
            ((ascPochhammer ℂ 1).eval ((1 : ℂ) + 1) * (1 ! : ℂ)) *
          ordinaryHypergeometric ((1 : ℂ) - 1) ((1 : ℂ) + 1 + 1) ((1 : ℂ) + 1 + 1) (0 : ℂ) := by
  have hms := isConjPairMultiset_pos_real_three zero_lt_one zero_lt_one zero_lt_one
  simp only [Multiset.insert_eq_cons, Complex.ofReal_one] at hms
  refine ⟨by norm_num, by norm_num, hms, ?_⟩
  rw [integral_cdh_one (by norm_num : ‖(0 : ℂ)‖ < 1) (by norm_num : 0 < ((1 : ℂ) + 1).re) hms 1]
  rw [ordinaryHypergeometric_zero,
    show Complex.Gamma ((1 : ℂ) + 1 + 1) = 2 by
      rw [show (1 : ℂ) + 1 + 1 = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
      norm_num]
  simp only [Nat.cast_one, pow_one, mul_zero, ascPochhammer_one, eval_X, Nat.factorial_one,
    mul_one]
  norm_num [Real.pi_ne_zero]

/-- Counterexample to the extraneous `k!` denominator on the RHS of Corollary 6.3
(`higher.tex:1333`): at `a = b = d = f = 1`, `k = 2`, `ρ = 1 / 2`, the true integral is `18π`
whereas retaining `k!` alongside `ρ^k` gives `9π`. -/
theorem not_integral_cdh_one_extra_factorial :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ 0 < ((1 : ℂ) + 1).re ∧
      IsConjPairMultiset ({(1 : ℂ), (1 : ℂ), (1 : ℂ)} : Multiset ℂ) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          (1 - (1 / 2 : ℂ)) ^ (-(1 : ℂ) + Complex.I * (x : ℂ)) *
            ordinaryHypergeometric ((1 : ℂ) + Complex.I * (x : ℂ))
              ((1 : ℂ) + Complex.I * (x : ℂ)) ((1 : ℂ) + 1) (1 / 2 : ℂ) *
            (continuousDualHahnPoly 1 1 1 2).eval ((x : ℂ) ^ 2) *
            ((‖Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) /
                  Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) ≠
        (2 * Real.pi : ℂ) * Complex.Gamma ((2 : ℂ) + 1 + 1) *
            Complex.Gamma ((2 : ℂ) + 1 + 1) * Complex.Gamma ((2 : ℂ) + 1 + 1) /
            ((ascPochhammer ℂ 2).eval ((1 : ℂ) + 1) * (2 ! : ℂ)) *
          ordinaryHypergeometric ((1 : ℂ) - 1) ((2 : ℂ) + 1 + 1) ((2 : ℂ) + 1 + 1) (1 / 2 : ℂ) *
          (1 / 2 : ℂ) ^ 2 := by
  have hms := isConjPairMultiset_pos_real_three zero_lt_one zero_lt_one zero_lt_one
  simp only [Multiset.insert_eq_cons, Complex.ofReal_one] at hms
  refine ⟨by norm_num, by norm_num, hms, ?_⟩
  rw [integral_cdh_one (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) (by norm_num : 0 < ((1 : ℂ) + 1).re) hms
    2]
  have hG4 : Complex.Gamma (4 : ℂ) = 6 := by
    rw [show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num
  have h22 : (ascPochhammer ℂ 2).eval ((1 : ℂ) + 1) = 6 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num
  rw [show ((2 : ℕ) : ℂ) + 1 + 1 = 4 by norm_num, show (2 : ℂ) + 1 + 1 = 4 by norm_num,
    show (1 : ℂ) - 1 = 0 by norm_num, ordinaryHypergeometric_zero_left, hG4, h22]
  intro h
  simp only [Nat.factorial_two, Nat.cast_ofNat] at h
  have h' : ((9 : ℝ) * Real.pi : ℂ) = 0 := by push_cast; linear_combination h
  rw [← Complex.ofReal_mul] at h'
  exact mul_ne_zero (by norm_num) Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h')

/-- Counterexample showing that Corollary 6.3 (`higher.tex:1327–1328`) requires `{a, d, f}`
itself to be conjugate-pair invariant (`IsConjPairMultiset {a, d, f}`): at `a = c = f = 1`,
`b = 1 + I`, `d = 1 - I`, `k = 1`, `ρ = 0`, all five parameters have positive real part and form
a single conjugate pair `{1 + I, 1 - I}`, yet the integral has negative imaginary part while the
RHS is `0`. -/
theorem not_integral_cdh_one_not_conj_adf :
    ‖(0 : ℂ)‖ < 1 ∧ 0 < ((1 : ℂ) + (1 + Complex.I)).re ∧
      IsConjPairMultiset
        ({(1 : ℂ), 1 + Complex.I, (1 : ℂ), 1 - Complex.I, (1 : ℂ)} : Multiset ℂ) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          (1 - (0 : ℂ)) ^ (-(1 - Complex.I) + Complex.I * (x : ℂ)) *
            ordinaryHypergeometric ((1 : ℂ) + Complex.I * (x : ℂ))
              ((1 + Complex.I) + Complex.I * (x : ℂ)) ((1 : ℂ) + (1 + Complex.I)) (0 : ℂ) *
            (continuousDualHahnPoly 1 (1 - Complex.I) 1 1).eval ((x : ℂ) ^ 2) *
            ((‖Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 - Complex.I) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) /
                  Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) ≠
        (2 * Real.pi : ℂ) * Complex.Gamma ((1 : ℂ) + 1 + (1 - Complex.I)) *
            Complex.Gamma ((1 : ℂ) + 1 + 1) * Complex.Gamma ((1 : ℂ) + (1 - Complex.I) + 1) /
            (ascPochhammer ℂ 1).eval ((1 : ℂ) + (1 + Complex.I)) *
          ordinaryHypergeometric ((1 + Complex.I) - 1) ((1 : ℂ) + 1 + (1 - Complex.I))
            ((1 : ℂ) + 1 + (1 + Complex.I)) (0 : ℂ) *
          (0 : ℂ) ^ 1 := by
  have hms : IsConjPairMultiset
      ({(1 : ℂ), 1 + Complex.I, (1 : ℂ), 1 - Complex.I, (1 : ℂ)} : Multiset ℂ) := by
    rw [isConjPairMultiset_iff]
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · have hc1 : starRingEnd ℂ (1 + Complex.I) = 1 - Complex.I := by
        simp [map_add, Complex.conj_I, sub_eq_add_neg]
      have hc2 : starRingEnd ℂ (1 - Complex.I) = 1 + Complex.I := by
        simp [map_sub, Complex.conj_I, sub_neg_eq_add]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, map_one,
        hc1, hc2]
      rw [Multiset.cons_swap (1 - Complex.I) (1 : ℂ),
        Multiset.cons_swap (1 + Complex.I) (1 : ℂ),
        Multiset.cons_swap (1 - Complex.I) (1 + Complex.I),
        Multiset.cons_swap (1 : ℂ) (1 + Complex.I)]
  refine ⟨by norm_num, by simp, hms, ?_⟩
  rw [pow_one, mul_zero]
  have hs1 (x : ℝ) :
      (continuousDualHahnPoly 1 (1 - Complex.I) 1 1).eval ((x : ℂ) ^ 2) =
        (((3 - x ^ 2 : ℝ) : ℂ)) - 2 * Complex.I := by
    rw [eval_continuousDualHahnPoly_sq_eq_sum_pochhammer, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
      Nat.sub_zero, Nat.sub_self, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
      one_mul, mul_one]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  let g : ℝ → ℂ := fun x ↦
    (continuousDualHahnPoly 1 (1 - Complex.I) 1 1).eval ((x : ℂ) ^ 2) *
      (cdhRawWeight 1 (1 - Complex.I) 1 x : ℂ)
  have hg_eq :
      (fun x : ℝ ↦
        (1 - (0 : ℂ)) ^ (-(1 - Complex.I) + Complex.I * (x : ℂ)) *
          ordinaryHypergeometric ((1 : ℂ) + Complex.I * (x : ℂ))
            ((1 + Complex.I) + Complex.I * (x : ℂ)) ((1 : ℂ) + (1 + Complex.I)) (0 : ℂ) *
          (continuousDualHahnPoly 1 (1 - Complex.I) 1 1).eval ((x : ℂ) ^ 2) *
          ((‖Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                Complex.Gamma ((1 - Complex.I) + Complex.I * (x : ℂ)) *
                Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) /
                Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ)) = g := by
    ext x
    simp only [sub_zero, Complex.one_cpow, ordinaryHypergeometric_zero, one_mul,
      ← cdhRawWeight_apply, g]
  have hi0 : IntegrableOn (fun x : ℝ ↦ cdhRawWeight 1 (1 - Complex.I) 1 x) (Set.Ioi 0) volume :=
    integrableOn_Ioi_cdhRawWeight (by norm_num) (by norm_num) (by norm_num)
  have hi2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * cdhRawWeight 1 (1 - Complex.I) 1 x)
      (Set.Ioi 0) volume :=
    integrableOn_Ioi_pow_mul_cdhRawWeight (by norm_num) (by norm_num) (by norm_num) 2
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
    have hpoly_int : IntegrableOn
        (fun x : ℝ ↦ (3 - x ^ 2) * cdhRawWeight 1 (1 - Complex.I) 1 x) (Set.Ioi 0) volume :=
      IntegrableOn.congr_fun ((hi0.const_mul 3).sub hi2)
        (fun x _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have him_int : IntegrableOn
        (fun x : ℝ ↦ -2 * cdhRawWeight 1 (1 - Complex.I) 1 x) (Set.Ioi 0) volume :=
      hi0.const_mul (-2)
    have hc1 := hpoly_int.ofReal (𝕜 := ℂ)
    have hc2 := (him_int.ofReal (𝕜 := ℂ)).smul Complex.I
    exact IntegrableOn.congr_fun (hc1.add hc2) (fun x _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g, hs1 x,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul]
      push_cast; ring) measurableSet_Ioi
  have hw_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < cdhRawWeight 1 (1 - Complex.I) 1 x := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hx)
    rw [cdhRawWeight_apply]
    refine pow_pos (norm_pos_iff.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero
      (Complex.Gamma_ne_zero_of_re_pos (by simp))
      (Complex.Gamma_ne_zero_of_re_pos (by simp)))
      (Complex.Gamma_ne_zero_of_re_pos (by simp))) ?_)) 2
    rw [show 2 * Complex.I * (x : ℂ) = 0 + ((2 * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.Gamma_add_mul_I_ne_zero (mul_ne_zero two_ne_zero hx0)
  have hint_pos : 0 < ∫ x in Set.Ioi (0 : ℝ), cdhRawWeight 1 (1 - Complex.I) 1 x := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x _ ↦ by
        rw [cdhRawWeight_apply]; positivity)) hi0]
    refine lt_of_lt_of_le (by simp : (0 : ENNReal) < volume (Set.Ioi (0 : ℝ))) ?_
    exact measure_mono fun x hx ↦ ⟨Function.mem_support.mpr (hw_pos x hx).ne', hx⟩
  have him_neg : (∫ x in Set.Ioi (0 : ℝ), g x).im < 0 := by
    have hcomm := (Complex.imCLM.integral_comp_comm hg_int).symm
    change (∫ x in Set.Ioi (0 : ℝ), g x).im =
        ∫ x in Set.Ioi (0 : ℝ), (g x).im at hcomm
    rw [hcomm, show (fun x : ℝ ↦ (g x).im) =
        fun x : ℝ ↦ -2 * cdhRawWeight 1 (1 - Complex.I) 1 x by
      ext x
      simp only [g, hs1 x, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring]
    rw [MeasureTheory.integral_const_mul]
    linarith
  rw [hg_eq]
  intro heq
  rw [heq, Complex.zero_im] at him_neg
  exact lt_irrefl 0 him_neg

/-- Counterexample to the missing $2\pi$ prefactor in Corollary 6.4 (`higher.tex:1347–1357`):
at `a = b = c = d = 1`, `k = 0`, `ρ = 0`, the integral equals `2π` whereas the literal RHS is
`1`. -/
theorem not_integral_cdh_two_missing_two_pi :
    0 < ((1 : ℂ) + 1).re ∧ 0 < ((1 : ℂ) + 1).re ∧
      IsConjPairMultiset ({(1 : ℂ), (1 : ℂ), (1 : ℂ)} : Multiset ℂ) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          Complex.exp (0 : ℂ) *
            Hypergeometric.generalized
              ![(1 : ℂ) + Complex.I * (x : ℂ), (1 : ℂ) - Complex.I * (x : ℂ)]
              ![(1 : ℂ) + 1, (1 : ℂ) + 1] (-(0 : ℂ)) *
            (continuousDualHahnPoly 1 1 1 0).eval ((x : ℂ) ^ 2) *
            ((‖Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) /
                  Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) ≠
        Complex.Gamma ((1 : ℂ) + 1) * Complex.Gamma ((0 : ℂ) + 1 + 1) *
            Complex.Gamma ((0 : ℂ) + 1 + 1) / (ascPochhammer ℂ 0).eval ((1 : ℂ) + 1) *
          Complex.kummerM ((1 : ℂ) - 1) ((0 : ℂ) + 1 + 1) (0 : ℂ) * (0 : ℂ) ^ 0 := by
  have hms := isConjPairMultiset_pos_real_three zero_lt_one zero_lt_one zero_lt_one
  simp only [Multiset.insert_eq_cons, Complex.ofReal_one] at hms
  refine ⟨by norm_num, by norm_num, hms, ?_⟩
  rw [integral_cdh_two (0 : ℂ) (by norm_num : 0 < ((1 : ℂ) + 1).re)
    (by norm_num : 0 < ((1 : ℂ) + 1).re) hms 0]
  simp only [Nat.cast_zero, zero_add, ascPochhammer_zero, eval_one, pow_zero, mul_one,
    div_one, Complex.kummerM_zero_right]
  rw [show Complex.Gamma ((1 : ℂ) + 1) = 1 by
    rw [show (1 : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; norm_num]
  intro h
  simp only [mul_one] at h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, mul_zero, sub_zero] at hre
  linarith [Real.pi_gt_three]

/-- Counterexample to the literal RHS of Corollary 6.5 (`higher.tex:1366–1377`), missing both
the $2\pi$ prefactor and having `-d` instead of `c - d`: at `a = b = c = d = γ = 1`, `k = 0`,
`ρ = 1 / 2`, the true integral is `2π` whereas the literal RHS is `3 / 4`. -/
theorem not_integral_cdh_three_literal :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ 0 < ((1 : ℂ) + 1).re ∧ 0 < ((1 : ℂ) + 1).re ∧
      IsConjPairMultiset ({(1 : ℂ), (1 : ℂ), (1 : ℂ)} : Multiset ℂ) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          (1 - (1 / 2 : ℂ)) ^ (-(1 : ℂ)) *
            Hypergeometric.generalizedSlit
              ![(1 : ℂ), (1 : ℂ) + Complex.I * (x : ℂ), (1 : ℂ) - Complex.I * (x : ℂ)]
              ![(1 : ℂ) + 1, (1 : ℂ) + 1] ((1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1)) *
            (continuousDualHahnPoly 1 1 1 0).eval ((x : ℂ) ^ 2) *
            ((‖Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) /
                  Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) ≠
        (ascPochhammer ℂ 0).eval (1 : ℂ) * Complex.Gamma ((1 : ℂ) + 1) *
            Complex.Gamma ((0 : ℂ) + 1 + 1) * Complex.Gamma ((0 : ℂ) + 1 + 1) /
            (ascPochhammer ℂ 0).eval ((1 : ℂ) + 1) *
          ordinaryHypergeometric (-(1 : ℂ)) ((1 : ℂ) + (0 : ℂ)) ((0 : ℂ) + 1 + 1) (1 / 2 : ℂ) *
          (1 / 2 : ℂ) ^ 0 := by
  have hms := isConjPairMultiset_pos_real_three zero_lt_one zero_lt_one zero_lt_one
  simp only [Multiset.insert_eq_cons, Complex.ofReal_one] at hms
  refine ⟨by norm_num, by norm_num, by norm_num, hms, ?_⟩
  rw [integral_cdh_three (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) (1 : ℂ)
    (by norm_num : 0 < ((1 : ℂ) + 1).re) (by norm_num : 0 < ((1 : ℂ) + 1).re) hms 0]
  simp only [Nat.cast_zero, ascPochhammer_zero, eval_one, pow_zero, mul_one, one_mul, div_one]
  have hhg1 : ordinaryHypergeometric ((1 : ℂ) - 1) ((1 : ℂ) + (0 : ℂ)) ((0 : ℂ) + 1 + 1)
      (1 / 2 : ℂ) = 1 := by
    rw [sub_self]; exact ordinaryHypergeometric_zero_left _ _ _
  have hhg2 : ordinaryHypergeometric (-(1 : ℂ)) ((1 : ℂ) + (0 : ℂ)) ((0 : ℂ) + 1 + 1)
      (1 / 2 : ℂ) = 3 / 4 := by
    rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
      ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 0)
        (ha := by simp),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
      Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_one, eval_X,
      Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    norm_num
  rw [hhg1, hhg2,
    show Complex.Gamma ((1 : ℂ) + 1) = 1 by simpa using Complex.Gamma_nat_eq_factorial 1,
    show Complex.Gamma ((0 : ℂ) + 1 + 1) = 1 by simpa using Complex.Gamma_nat_eq_factorial 1]
  intro h
  have h' : ((2 * Real.pi - 3 / 4 : ℝ) : ℂ) = 0 := by push_cast; linear_combination h
  linarith [Real.pi_gt_three, Complex.ofReal_eq_zero.mp h']

/-- Counterexample isolating the `-d` vs `c - d` upper-parameter discrepancy in Corollary 6.5
(`higher.tex:1374–1375`) even after restoring `2π`: at `a = b = c = d = γ = 1`, `k = 0`,
`ρ = 1 / 2`, the true integral is `2π` whereas `₂F₁(-1, 1; 2; 1/2) = 3 / 4` gives `3π / 2`. -/
theorem not_integral_cdh_three_neg_d_with_two_pi :
    ‖(1 / 2 : ℂ)‖ < 1 ∧ 0 < ((1 : ℂ) + 1).re ∧ 0 < ((1 : ℂ) + 1).re ∧
      IsConjPairMultiset ({(1 : ℂ), (1 : ℂ), (1 : ℂ)} : Multiset ℂ) ∧
      ∫ x in Set.Ioi (0 : ℝ),
          (1 - (1 / 2 : ℂ)) ^ (-(1 : ℂ)) *
            Hypergeometric.generalizedSlit
              ![(1 : ℂ), (1 : ℂ) + Complex.I * (x : ℂ), (1 : ℂ) - Complex.I * (x : ℂ)]
              ![(1 : ℂ) + 1, (1 : ℂ) + 1] ((1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1)) *
            (continuousDualHahnPoly 1 1 1 0).eval ((x : ℂ) ^ 2) *
            ((‖Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 : ℂ) + Complex.I * (x : ℂ)) /
                  Complex.Gamma (2 * Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) ≠
        (2 * Real.pi : ℂ) * (ascPochhammer ℂ 0).eval (1 : ℂ) * Complex.Gamma ((1 : ℂ) + 1) *
            Complex.Gamma ((0 : ℂ) + 1 + 1) * Complex.Gamma ((0 : ℂ) + 1 + 1) /
            (ascPochhammer ℂ 0).eval ((1 : ℂ) + 1) *
          ordinaryHypergeometric (-(1 : ℂ)) ((1 : ℂ) + (0 : ℂ)) ((0 : ℂ) + 1 + 1) (1 / 2 : ℂ) *
          (1 / 2 : ℂ) ^ 0 := by
  have hms := isConjPairMultiset_pos_real_three zero_lt_one zero_lt_one zero_lt_one
  simp only [Multiset.insert_eq_cons, Complex.ofReal_one] at hms
  refine ⟨by norm_num, by norm_num, by norm_num, hms, ?_⟩
  rw [integral_cdh_three (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) (1 : ℂ)
    (by norm_num : 0 < ((1 : ℂ) + 1).re) (by norm_num : 0 < ((1 : ℂ) + 1).re) hms 0]
  simp only [Nat.cast_zero, ascPochhammer_zero, eval_one, pow_zero, mul_one, div_one]
  have hhg1 : ordinaryHypergeometric ((1 : ℂ) - 1) ((1 : ℂ) + (0 : ℂ)) ((0 : ℂ) + 1 + 1)
      (1 / 2 : ℂ) = 1 := by
    rw [sub_self]; exact ordinaryHypergeometric_zero_left _ _ _
  have hhg2 : ordinaryHypergeometric (-(1 : ℂ)) ((1 : ℂ) + (0 : ℂ)) ((0 : ℂ) + 1 + 1)
      (1 / 2 : ℂ) = 3 / 4 := by
    rw [← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
      ← Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 0)
        (ha := by simp),
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
      Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_one, eval_X,
      Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    norm_num
  rw [hhg1, hhg2,
    show Complex.Gamma ((1 : ℂ) + 1) = 1 by simpa using Complex.Gamma_nat_eq_factorial 1,
    show Complex.Gamma ((0 : ℂ) + 1 + 1) = 1 by simpa using Complex.Gamma_nat_eq_factorial 1]
  intro h
  have h' : ((1 / 2 : ℝ) * Real.pi : ℂ) = 0 := by push_cast; linear_combination h
  rw [← Complex.ofReal_mul] at h'
  exact mul_ne_zero (by norm_num) Real.pi_ne_zero (Complex.ofReal_eq_zero.mp h')

/-! ### 4. Continuous Hahn Integral Counterexamples (Corollaries 6.6, 6.7) -/

private lemma ch_errata_summable_shift {a b c : ℂ}
    {C₁ K₂ σ₂ K₀ τ : ℝ} (hC₁ : 0 < C₁) (hK₂ : 0 < K₂) (hσ₂ : 0 < σ₂) (hK₀ : 0 < K₀)
    (hc_le : ∀ n : ℕ, ‖((ascPochhammer ℂ n).eval (a + starRingEnd ℂ a) *
      (ascPochhammer ℂ n).eval (b + starRingEnd ℂ b))⁻¹‖ ≤
        C₁ * (1 + (n : ℝ)) ^ 2 / (n ! : ℝ) ^ 2)
    (hcoeff_le : ∀ n k : ℕ, k ≤ n →
      ‖chConnCoeff a b c n k‖ ≤
        K₂ * (1 + (n : ℝ)) ^ σ₂ * ((n ! : ℝ) * (k ! : ℝ) * (4 : ℝ) ^ k / ((2 * k)! : ℝ)))
    {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hg_le : ∀ k, g k ≤ K₀ * (k ! : ℝ) * (1 + (k : ℝ)) ^ τ)
    (j : ℕ) (hj : j ≤ 2) :
    Summable (fun k : ℕ ↦ ‖((ascPochhammer ℂ (k + j)).eval (a + starRingEnd ℂ a) *
      (ascPochhammer ℂ (k + j)).eval (b + starRingEnd ℂ b))⁻¹ *
      chConnCoeff a b c (k + j) k‖ * g k) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hg_nn k)) (fun k ↦ ?_)
    ((Hypergeometric.summable_one_add_nat_rpow_mul_div_factorial (3 + σ₂ + τ)
      (by positivity : (0 : ℝ) ≤ 1)).mul_left (2 * C₁ * K₂ * K₀ * 3 ^ (2 + σ₂)))
  have h1k : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_pos.ne'
  have hkjf : ((k + j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + j).factorial_pos.ne'
  have h2kf : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k).factorial_pos.ne'
  have hinv_fac : (((k + j)! : ℝ))⁻¹ ≤ (k ! : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k j))
  have hjr : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  have h1k_le : 1 + ((k + j : ℕ) : ℝ) ≤ 3 * (1 + (k : ℝ)) := by push_cast; linarith
  have hp1 : (1 + ((k + j : ℕ) : ℝ)) ^ 2 ≤ 3 ^ 2 * (1 + (k : ℝ)) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) h1k_le 2).trans_eq (by ring)
  have hp2 : (1 + ((k + j : ℕ) : ℝ)) ^ σ₂ ≤ 3 ^ σ₂ * (1 + (k : ℝ)) ^ σ₂ :=
    (Real.rpow_le_rpow (by positivity) h1k_le hσ₂.le).trans_eq
      (Real.mul_rpow (by norm_num) h1k.le)
  have h3_eq : (3 : ℝ) ^ 2 * 3 ^ σ₂ = 3 ^ (2 + σ₂) := by
    rw [← Real.rpow_natCast (3 : ℝ) 2, ← Real.rpow_add (by norm_num)]; norm_num
  have hcb := Hypergeometric.centralBinom_div_four_pow_le k
  rw [norm_mul, one_pow, mul_one]
  calc _ ≤ (C₁ * (1 + ((k + j : ℕ) : ℝ)) ^ 2 / ((k + j : ℕ)! : ℝ) ^ 2) *
          (K₂ * (1 + ((k + j : ℕ) : ℝ)) ^ σ₂ *
            (((k + j : ℕ)! : ℝ) * (k ! : ℝ) * (4 : ℝ) ^ k / ((2 * k)! : ℝ))) *
          (K₀ * (k ! : ℝ) * (1 + (k : ℝ)) ^ τ) := by
        gcongr
        · exact hg_nn k
        · exact hc_le (k + j)
        · exact hcoeff_le (k + j) k (Nat.le_add_right k j)
        · exact hg_le k
    _ ≤ (C₁ * (3 ^ 2 * (1 + (k : ℝ)) ^ 2) / ((k + j : ℕ)! : ℝ) ^ 2) *
          (K₂ * (3 ^ σ₂ * (1 + (k : ℝ)) ^ σ₂) *
            (((k + j : ℕ)! : ℝ) * (k ! : ℝ) * (4 : ℝ) ^ k / ((2 * k)! : ℝ))) *
          (K₀ * (k ! : ℝ) * (1 + (k : ℝ)) ^ τ) := by gcongr
    _ = (C₁ * K₂ * K₀ * 3 ^ (2 + σ₂)) * ((4 : ℝ) ^ k * (k ! : ℝ) ^ 2 / ((2 * k)! : ℝ)) *
          ((1 + (k : ℝ)) ^ 2 * (1 + (k : ℝ)) ^ σ₂ * (1 + (k : ℝ)) ^ τ * (((k + j)! : ℝ))⁻¹) := by
        rw [← h3_eq]; field_simp [hkf, hkjf, h2kf]
    _ ≤ (C₁ * K₂ * K₀ * 3 ^ (2 + σ₂)) * (2 * (1 + (k : ℝ))) *
          ((1 + (k : ℝ)) ^ 2 * (1 + (k : ℝ)) ^ σ₂ * (1 + (k : ℝ)) ^ τ * (k ! : ℝ)⁻¹) := by gcongr
    _ = (2 * C₁ * K₂ * K₀ * 3 ^ (2 + σ₂)) *
          (((1 + (k : ℝ)) ^ (1 : ℝ) * (1 + (k : ℝ)) ^ (2 : ℝ) * (1 + (k : ℝ)) ^ σ₂ *
            (1 + (k : ℝ)) ^ τ) * (1 : ℝ) ^ k / (k ! : ℝ)) := by
        rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simp only [one_pow, mul_one]; ring
    _ = _ := by
        rw [← Real.rpow_add h1k, ← Real.rpow_add h1k, ← Real.rpow_add h1k,
          show (1 : ℝ) + 2 + σ₂ + τ = 3 + σ₂ + τ by ring]
        simp only [one_pow, mul_one]

private lemma ch_errata_pt_and_l2 :
    let a : ℂ := 1 / 4; let b : ℂ := 1 / 4; let c : ℂ := 5 / 4
    let c_ch : ℕ → ℂ := fun n ↦
      ((ascPochhammer ℂ n).eval (a + starRingEnd ℂ a) *
        (ascPochhammer ℂ n).eval (b + starRingEnd ℂ b))⁻¹
    let col : ℕ → ℂ := fun k ↦
      c_ch k * chConnCoeff a b c k k + c_ch (k + 2) * chConnCoeff a b c (k + 2) k
    (∀ x : ℝ, HasSum (fun k : ℕ ↦
        col k * (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
          (x : ℂ))
        (Complex.kummerM (a + Complex.I * (x : ℂ)) (a + starRingEnd ℂ a) (-Complex.I * (1 : ℂ)) *
          Complex.kummerM (starRingEnd ℂ b - Complex.I * (x : ℂ)) (b + starRingEnd ℂ b)
            (Complex.I * (1 : ℂ)))) ∧
      (∃ s : ℕ → ℝ, (∀ k : ℕ, 0 ≤ s k) ∧
        (∀ k : ℕ, ∫ x : ℝ,
            ‖(Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval
              (x : ℂ)‖ ^ 2
            ∂(volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (chRawWeight a c x)) ≤ (s k) ^ 2) ∧
        Summable (fun k : ℕ ↦ ‖col k‖ * s k)) := by
  intro a b c c_ch col
  have ha : 0 < a.re := by norm_num [a]
  have hb : 0 < b.re := by norm_num [b]
  have hc : 0 < c.re := by norm_num [c]
  have haa : 0 < (a + starRingEnd ℂ a).re := by simp [a]
  have hbb : 0 < (b + starRingEnd ℂ b).re := by simp [b]
  have hconn_zero : ∀ n k : ℕ, k ≠ n → k + 2 ≠ n → chConnCoeff a b c n k = 0 :=
    fun n k hne0 hne2 ↦ by
    rw [chConnCoeff_def]
    split_ifs with hk
    · rcases lt_or_eq_of_le hk.1 with hlt | rfl
      · obtain ⟨p, hp⟩ := hk.2
        rcases le_or_gt p 1 with hp1 | hp1
        · interval_cases p <;> omega
        · have hpoch : (ascPochhammer ℂ ((n - k) / 2)).eval (b - c) = 0 := by
            rw [ascPochhammer_eval_eq_zero_iff]
            exact ⟨1, by omega, by dsimp [b, c]; norm_num⟩
          simp [hpoch]
      · exact (hne0 rfl).elim
    · rfl
  let Kaa := max 1 ((a + starRingEnd ℂ a).re⁻¹)
  let Kbb := max 1 ((b + starRingEnd ℂ b).re⁻¹)
  let C₁ : ℝ := Kaa * Kbb
  have hC₁ : 0 < C₁ := by positivity
  have hc_le (n : ℕ) : ‖c_ch n‖ ≤ C₁ * (1 + (n : ℝ)) ^ 2 / (n ! : ℝ) ^ 2 := by
    have hnf : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have h1 := Hypergeometric.inv_norm_ascPochhammer_le haa n
    have h2 := Hypergeometric.inv_norm_ascPochhammer_le hbb n
    simp only [c_ch, norm_inv, norm_mul, mul_inv]
    calc _ ≤ (Kaa * (1 + (n : ℝ)) / (n ! : ℝ)) * (Kbb * (1 + (n : ℝ)) / (n ! : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by dsimp only [C₁]; field_simp [hnf.ne']
  obtain ⟨K₂, σ₂, hK₂, hσ₂, hcoeff_le⟩ := norm_chConnCoeff_le ha hb hc
  refine ⟨fun x ↦ ?_, ?_⟩
  · have hrow : HasSum (fun n : ℕ ↦
        c_ch n * (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a)
          (starRingEnd ℂ b) n).eval (x : ℂ))
        (Complex.kummerM (a + Complex.I * (x : ℂ)) (a + starRingEnd ℂ a) (-Complex.I * 1) *
          Complex.kummerM (starRingEnd ℂ b - Complex.I * (x : ℂ)) (b + starRingEnd ℂ b)
            (Complex.I * 1)) := by
      refine (hasSum_chPoly_genFun_one a b (x : ℂ) 1
        (fun n h0 ↦ by have hr := congrArg Complex.re h0; simp [a] at hr
                       linarith [Nat.cast_nonneg (α := ℝ) n])
        (fun n h0 ↦ by have hr := congrArg Complex.re h0; simp [b] at hr
                       linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun fun n ↦ ?_
      dsimp only [c_ch]; ring
    obtain ⟨σ_p, _, hp_le⟩ := exists_chPoly_bound a c x
    let u : ℕ → ℂ := fun k ↦ c_ch k * chConnCoeff a b c k k *
      (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval (x : ℂ)
    let v : ℕ → ℂ := fun k ↦ c_ch (k + 2) * chConnCoeff a b c (k + 2) k *
      (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) k).eval (x : ℂ)
    have hu_sum : Summable u := by
      refine Summable.of_norm ?_
      simpa only [u, c_ch, norm_mul, add_zero] using ch_errata_summable_shift hC₁ hK₂ hσ₂ one_pos
        hc_le hcoeff_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hp_le k).trans_eq (by ring)) 0
        (by omega)
    have hv_sum : Summable v := by
      refine Summable.of_norm ?_
      simpa only [v, c_ch, norm_mul] using ch_errata_summable_shift hC₁ hK₂ hσ₂ one_pos hc_le
        hcoeff_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hp_le k).trans_eq (by ring)) 2 le_rfl
    have hbc_im : b.im = c.im := by norm_num [b, c]
    have h0_eq : c_ch 0 * (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a)
        (starRingEnd ℂ b) 0).eval (x : ℂ) = u 0 := by
      rw [ch_connect a b c (x : ℂ) 0 ha hb hc rfl hbc_im]; simp [u]
    have h1_eq : c_ch 1 * (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a)
        (starRingEnd ℂ b) 1).eval (x : ℂ) = u 1 := by
      rw [ch_connect a b c (x : ℂ) 1 ha hb hc rfl hbc_im, Finset.sum_range_succ,
        Finset.sum_range_one, hconn_zero 1 0 (by omega) (by omega), zero_mul, zero_add]
      dsimp only [u]; ring
    have hsucc_eq (m : ℕ) :
        c_ch (m + 2) * (Polynomial.continuousHahnPoly a b (starRingEnd ℂ a)
          (starRingEnd ℂ b) (m + 2)).eval (x : ℂ) = u (m + 2) + v m := by
      rw [ch_connect a b c (x : ℂ) (m + 2) ha hb hc rfl hbc_im, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hconn_zero (m + 2) k (by have := Finset.mem_range.mp hk; omega)
            (by have := Finset.mem_range.mp hk; omega), zero_mul],
        zero_add, hconn_zero (m + 2) (m + 1) (by omega) (by omega), zero_mul, add_zero]
      dsimp only [u, v]; ring
    exact (hasSum_of_shift_two hrow hu_sum hv_sum h0_eq h1_eq hsucc_eq).congr_fun fun k ↦ by
      dsimp only [u, v, col]; ring
  · obtain ⟨K, σ, hK, _, hbd_l2⟩ := exists_ch_l2_bound ha hc
    let s : ℕ → ℝ := fun k ↦ K * (k ! : ℝ) * (1 + (k : ℝ)) ^ σ
    refine ⟨s, fun _ ↦ by positivity, hbd_l2, ?_⟩
    have hs1 := ch_errata_summable_shift (τ := σ) (g := s) hC₁ hK₂ hσ₂ hK hc_le hcoeff_le
      (fun _ ↦ by positivity) (fun _ ↦ le_rfl) 0 (by omega)
    have hs2 := ch_errata_summable_shift (τ := σ) (g := s) hC₁ hK₂ hσ₂ hK hc_le hcoeff_le
      (fun _ ↦ by positivity) (fun _ ↦ le_rfl) 2 le_rfl
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans_eq (add_mul _ _ _))
      (hs1.add hs2)

/-- Counterexample showing that `a.re + b.re ≠ 1 / 2` cannot be omitted from Corollary 6.6
(`higher.tex:1398–1423`): at `a = b = 1 / 4`, `c = 5 / 4`, `k = 0`, `ρ = 1`, all standing
hypotheses hold and `a.re + b.re = 1 / 2` (with `a.re + c.re = 3 / 2 ≠ 1 / 2`), yet the
integral equals `(5 / 4) * M` whereas the literal formula gives `M ≠ 0`. -/
theorem not_integral_ch_one_re_ab_eq_half :
    0 < (1 / 4 : ℂ).re ∧ 0 < (1 / 4 : ℂ).re ∧ 0 < (5 / 4 : ℂ).re ∧
      (1 / 4 : ℂ).im = (1 / 4 : ℂ).im ∧ (1 / 4 : ℂ).im = (5 / 4 : ℂ).im ∧
      (1 / 4 : ℂ).re + (1 / 4 : ℂ).re = 1 / 2 ∧ (1 / 4 : ℂ).re + (5 / 4 : ℂ).re ≠ 1 / 2 ∧
      ∫ x : ℝ,
          Complex.kummerM ((1 / 4 : ℂ) + Complex.I * (x : ℂ))
              ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) (-Complex.I * (1 : ℂ)) *
            Complex.kummerM (starRingEnd ℂ (1 / 4 : ℂ) - Complex.I * (x : ℂ))
              ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) (Complex.I * (1 : ℂ)) *
            Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
            Complex.Gamma ((5 / 4 : ℂ) + Complex.I * (x : ℂ)) *
            Complex.Gamma (starRingEnd ℂ (1 / 4 : ℂ) - Complex.I * (x : ℂ)) *
            Complex.Gamma (starRingEnd ℂ (5 / 4 : ℂ) - Complex.I * (x : ℂ)) *
            (Polynomial.continuousHahnPoly (1 / 4) (5 / 4)
              (starRingEnd ℂ (1 / 4)) (starRingEnd ℂ (5 / 4)) 0).eval (x : ℂ) ≠
        (2 * Real.pi : ℂ) * Complex.Gamma ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
            Complex.Gamma ((1 / 4 : ℂ) + starRingEnd ℂ (5 / 4 : ℂ)) ^ 2 *
            Complex.Gamma ((5 / 4 : ℂ) + starRingEnd ℂ (5 / 4 : ℂ)) *
            (ascPochhammer ℂ 0).eval
              ((0 : ℂ) + 1 / 4 + starRingEnd ℂ (1 / 4 : ℂ) + 1 / 4 +
                starRingEnd ℂ (1 / 4 : ℂ) - 1) *
            (ascPochhammer ℂ 0).eval ((1 / 4 : ℂ) + starRingEnd ℂ (5 / 4 : ℂ)) *
            (ascPochhammer ℂ 0).eval ((5 / 4 : ℂ) + starRingEnd ℂ (5 / 4 : ℂ)) *
            ((1 : ℂ) / 4) ^ 0 /
            ((0 ! : ℂ) *
              (2 * (0 : ℂ) + 1 / 4 + starRingEnd ℂ (1 / 4 : ℂ) + 5 / 4 +
                starRingEnd ℂ (5 / 4 : ℂ) - 1) *
              Complex.Gamma
                ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) + 5 / 4 +
                  starRingEnd ℂ (5 / 4 : ℂ) - 1) *
              (ascPochhammer ℂ 0).eval ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
              (ascPochhammer ℂ 0).eval
                (((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) + 5 / 4 +
                  starRingEnd ℂ (5 / 4 : ℂ) - 1) / 2)) *
          Hypergeometric.generalized
            ![((1 / 4 : ℂ).re + (1 / 4 : ℂ).re + (0 : ℂ)) / 2,
              ((1 / 4 : ℂ).re + (1 / 4 : ℂ).re + (0 : ℂ) + 1) / 2,
              ((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + (0 : ℂ) - 1 / 2,
              ((1 / 4 : ℂ).re : ℂ) - ((5 / 4 : ℂ).re : ℂ)]
            ![((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + ((0 : ℂ) - 1) / 2,
              ((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + (0 : ℂ) / 2,
              ((1 / 4 : ℂ).re : ℂ) + (0 : ℂ) / 2,
              ((1 / 4 : ℂ).re : ℂ) + ((0 : ℂ) + 1) / 2,
              ((1 / 4 : ℂ).re : ℂ) + ((5 / 4 : ℂ).re : ℂ) + (0 : ℂ) + 1 / 2]
            (-((1 : ℂ) ^ 2) / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, rfl, by simp, by norm_num, by norm_num, ?_⟩
  obtain ⟨hpt, s, hs_nn, hbd_l2, hd_sum⟩ := ch_errata_pt_and_l2
  dsimp only at hpt hbd_l2 hd_sum
  let a : ℂ := 1 / 4; let b : ℂ := 1 / 4; let c : ℂ := 5 / 4
  have ha : 0 < a.re := by norm_num [a]
  have hc : 0 < c.re := by norm_num [c]
  let μ := volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (chRawWeight a c x)
  have hextr := MeasureTheory.integral_mul_eq_of_orthogonal (μ := μ)
    (fun n ↦ memLp_chPoly_chRawWeight ha hc n) hs_nn hbd_l2 hd_sum
    (Eventually.of_forall hpt) 0 fun n hn ↦ by
      simp only [μ, integral_withDensity_chPoly_mul ha hc n 0, hn, ↓reduceIte]
  have hw_int : ∫ x : ℝ,
      Complex.kummerM (a + Complex.I * (x : ℂ)) (a + starRingEnd ℂ a) (-Complex.I * 1) *
        Complex.kummerM (starRingEnd ℂ b - Complex.I * (x : ℂ)) (b + starRingEnd ℂ b)
          (Complex.I * 1) *
        Complex.Gamma (a + Complex.I * (x : ℂ)) * Complex.Gamma (c + Complex.I * (x : ℂ)) *
        Complex.Gamma (starRingEnd ℂ a - Complex.I * (x : ℂ)) *
        Complex.Gamma (starRingEnd ℂ c - Complex.I * (x : ℂ)) *
        (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) 0).eval
          (x : ℂ) =
      ∫ x : ℝ,
        (Complex.kummerM (a + Complex.I * (x : ℂ)) (a + starRingEnd ℂ a) (-Complex.I * 1) *
          Complex.kummerM (starRingEnd ℂ b - Complex.I * (x : ℂ)) (b + starRingEnd ℂ b)
            (Complex.I * 1)) *
        (Polynomial.continuousHahnPoly a c (starRingEnd ℂ a) (starRingEnd ℂ c) 0).eval
          (x : ℂ) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_chRawWeight' ha hc)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by rw [chRawWeight_apply]; positivity), Complex.real_smul,
      chRawWeight_eq_gamma_prod a c]
    ring
  rw [show ∫ x : ℝ, _ = _ from hw_int.trans hextr]
  dsimp only [μ]; rw [integral_withDensity_chPoly_mul ha hc 0 0]; simp only [↓reduceIte]
  have hc14 : starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hc54 : starRingEnd ℂ (5 / 4 : ℂ) = 5 / 4 := by
    rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hcol0 : chConnCoeff (1 / 4) (1 / 4) (5 / 4) 0 0 +
      ((ascPochhammer ℂ 2).eval (1 / 2 : ℂ))⁻¹ * ((ascPochhammer ℂ 2).eval (1 / 2 : ℂ))⁻¹ *
        chConnCoeff (1 / 4) (1 / 4) (5 / 4) 2 0 = 5 / 4 := by
    have h2 : (ascPochhammer ℂ 2).eval (1 / 2 : ℂ) = 3 / 4 := by
      rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]; norm_num
    have hc00 : chConnCoeff (1 / 4) (1 / 4) (5 / 4) 0 0 =
        chConnCoeff (1 / 4) (1 / 4) (5 / 4) (0 + 2 * 0) 0 := rfl
    have hc20 : chConnCoeff (1 / 4) (1 / 4) (5 / 4) 2 0 =
        chConnCoeff (1 / 4) (1 / 4) (5 / 4) (0 + 2 * 1) 0 := rfl
    rw [hc00, chConnCoeff_add_two_mul, hc20, chConnCoeff_add_two_mul, hc14, hc54]
    simp only [Nat.cast_zero, zero_add, add_zero, mul_zero, ascPochhammer_zero, eval_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_zero]
    rw [show (1 / 4 : ℂ) + 1 / 4 = 1 / 2 by norm_num, h2]
    norm_num
  have h45 : Hypergeometric.generalized
      ![((1 / 4 : ℂ).re + (1 / 4 : ℂ).re + (0 : ℂ)) / 2,
        ((1 / 4 : ℂ).re + (1 / 4 : ℂ).re + (0 : ℂ) + 1) / 2,
        ((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + (0 : ℂ) - 1 / 2,
        ((1 / 4 : ℂ).re : ℂ) - ((5 / 4 : ℂ).re : ℂ)]
      ![((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + ((0 : ℂ) - 1) / 2,
        ((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + (0 : ℂ) / 2,
        ((1 / 4 : ℂ).re : ℂ) + (0 : ℂ) / 2,
        ((1 / 4 : ℂ).re : ℂ) + ((0 : ℂ) + 1) / 2,
        ((1 / 4 : ℂ).re : ℂ) + ((5 / 4 : ℂ).re : ℂ) + (0 : ℂ) + 1 / 2]
      (-((1 : ℂ) ^ 2) / 4) = 1 :=
    Hypergeometric.generalized_eq_one_of_upper_zero _ (-((1 : ℂ) ^ 2) / 4) (i₀ := 2)
      (by simp; norm_num)
  have hG3 :
      Complex.Gamma (2 * ((0 : ℕ) : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c) = 2 := by
    rw [show 2 * ((0 : ℕ) : ℂ) + a + starRingEnd ℂ a + c + starRingEnd ℂ c = ((2 : ℕ) : ℂ) + 1 by
      dsimp only [a, c]; rw [hc14, hc54]; norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  have hG2 : Complex.Gamma ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) + 5 / 4 +
      starRingEnd ℂ (5 / 4 : ℂ) - 1) = 1 := by
    rw [hc14, hc54,
      show (1 / 4 : ℂ) + 1 / 4 + 5 / 4 + 5 / 4 - 1 = ((1 : ℕ) : ℂ) + 1 by norm_num,
      Complex.Gamma_nat_eq_factorial]
    norm_num
  have hM_ne : (2 * Real.pi : ℂ) * Complex.Gamma (1 / 2) * Complex.Gamma (3 / 2) *
      Complex.Gamma (3 / 2) * Complex.Gamma (5 / 2) ≠ 0 := by
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2pi
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
      (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
  rw [hG3, h45, hG2]
  dsimp only [a, c]; rw [hc14, hc54]
  simp only [Nat.cast_zero, zero_add, mul_zero, ascPochhammer_zero, eval_one, pow_zero,
    Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
  norm_num; rw [hcol0]
  intro heq
  have hdiff : ((5 / 4 : ℂ) - 1) * ((2 * Real.pi : ℂ) * Complex.Gamma (1 / 2) *
      Complex.Gamma (3 / 2) * Complex.Gamma (3 / 2) * Complex.Gamma (5 / 2)) = 0 := by
    linear_combination 2 * heq
  rcases mul_eq_zero.mp hdiff with hc0 | hm0
  · norm_num at hc0
  · exact hM_ne hm0

/-- Counterexample showing that `a.re + c.re ≠ 1 / 2` cannot be omitted from Corollary 6.6
(`higher.tex:1412–1413`): at `a = 1 / 4`, `b = 1`, `c = 1 / 4`, `k = 0`, `ρ = 0`, all standing
hypotheses and `a.re + b.re ≠ 1 / 2` hold, yet the integral is positive (`2π Γ(1/2)^4`) while
the Koekoek denominator contains `Γ(0)`. -/
theorem not_integral_ch_one_re_ac_eq_half :
    0 < (1 / 4 : ℂ).re ∧ 0 < (1 : ℂ).re ∧ 0 < (1 / 4 : ℂ).re ∧
      (1 / 4 : ℂ).im = (1 : ℂ).im ∧ (1 : ℂ).im = (1 / 4 : ℂ).im ∧
      (1 / 4 : ℂ).re + (1 : ℂ).re ≠ 1 / 2 ∧ (1 / 4 : ℂ).re + (1 / 4 : ℂ).re = 1 / 2 ∧
      ∫ x : ℝ,
          Complex.kummerM ((1 / 4 : ℂ) + Complex.I * (x : ℂ))
              ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) (-Complex.I * (0 : ℂ)) *
            Complex.kummerM (starRingEnd ℂ (1 : ℂ) - Complex.I * (x : ℂ))
              ((1 : ℂ) + starRingEnd ℂ (1 : ℂ)) (Complex.I * (0 : ℂ)) *
            Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
            Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
            Complex.Gamma (starRingEnd ℂ (1 / 4 : ℂ) - Complex.I * (x : ℂ)) *
            Complex.Gamma (starRingEnd ℂ (1 / 4 : ℂ) - Complex.I * (x : ℂ)) *
            (Polynomial.continuousHahnPoly (1 / 4) (1 / 4)
              (starRingEnd ℂ (1 / 4)) (starRingEnd ℂ (1 / 4)) 0).eval (x : ℂ) ≠
        (2 * Real.pi : ℂ) * Complex.Gamma ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
            Complex.Gamma ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) ^ 2 *
            Complex.Gamma ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
            (ascPochhammer ℂ 0).eval
              ((0 : ℂ) + 1 / 4 + starRingEnd ℂ (1 / 4 : ℂ) + 1 +
                starRingEnd ℂ (1 : ℂ) - 1) *
            (ascPochhammer ℂ 0).eval ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
            (ascPochhammer ℂ 0).eval ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
            ((0 : ℂ) / 4) ^ 0 /
            ((0 ! : ℂ) *
              (2 * (0 : ℂ) + 1 / 4 + starRingEnd ℂ (1 / 4 : ℂ) + 1 / 4 +
                starRingEnd ℂ (1 / 4 : ℂ) - 1) *
              Complex.Gamma
                ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) + 1 / 4 +
                  starRingEnd ℂ (1 / 4 : ℂ) - 1) *
              (ascPochhammer ℂ 0).eval ((1 : ℂ) + starRingEnd ℂ (1 : ℂ)) *
              (ascPochhammer ℂ 0).eval
                (((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) + 1 / 4 +
                  starRingEnd ℂ (1 / 4 : ℂ) - 1) / 2)) *
          Hypergeometric.generalized
            ![((1 / 4 : ℂ).re + (1 : ℂ).re + (0 : ℂ)) / 2,
              ((1 / 4 : ℂ).re + (1 : ℂ).re + (0 : ℂ) + 1) / 2,
              ((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ) + (0 : ℂ) - 1 / 2,
              ((1 : ℂ).re : ℂ) - ((1 / 4 : ℂ).re : ℂ)]
            ![((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ) + ((0 : ℂ) - 1) / 2,
              ((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ) + (0 : ℂ) / 2,
              ((1 : ℂ).re : ℂ) + (0 : ℂ) / 2,
              ((1 : ℂ).re : ℂ) + ((0 : ℂ) + 1) / 2,
              ((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) + (0 : ℂ) + 1 / 2]
            (-((0 : ℂ) ^ 2) / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by simp, by simp, by norm_num, by norm_num, ?_⟩
  have hc14 : starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hint : ∫ x : ℝ,
      Complex.kummerM ((1 / 4 : ℂ) + Complex.I * (x : ℂ))
          ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) (-Complex.I * (0 : ℂ)) *
        Complex.kummerM (starRingEnd ℂ (1 : ℂ) - Complex.I * (x : ℂ))
          ((1 : ℂ) + starRingEnd ℂ (1 : ℂ)) (Complex.I * (0 : ℂ)) *
        Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
        Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
        Complex.Gamma (starRingEnd ℂ (1 / 4 : ℂ) - Complex.I * (x : ℂ)) *
        Complex.Gamma (starRingEnd ℂ (1 / 4 : ℂ) - Complex.I * (x : ℂ)) *
        (Polynomial.continuousHahnPoly (1 / 4) (1 / 4)
          (starRingEnd ℂ (1 / 4)) (starRingEnd ℂ (1 / 4)) 0).eval (x : ℂ) =
      (2 * Real.pi : ℂ) * Complex.Gamma (1 / 2) ^ 4 := by
    have hsq := integral_chPoly_sq (a := (1 / 4 : ℂ)) (b := (1 / 4 : ℂ))
      (by norm_num) (by norm_num) 0
    simp only [Nat.cast_zero, zero_add, mul_zero, ascPochhammer_zero, eval_one, one_mul,
      Nat.factorial_zero, Nat.cast_one, hc14,
      show (1 / 4 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 = 1 by norm_num, Complex.Gamma_one, div_one]
      at hsq
    rw [show (fun x : ℝ ↦ _ * _) = fun x : ℝ ↦
        (Polynomial.continuousHahnPoly (1 / 4) (1 / 4) (starRingEnd ℂ (1 / 4))
          (starRingEnd ℂ (1 / 4)) 0).eval (x : ℂ) *
        (Polynomial.continuousHahnPoly (1 / 4) (1 / 4) (starRingEnd ℂ (1 / 4))
          (starRingEnd ℂ (1 / 4)) 0).eval (x : ℂ) *
        (chRawWeight (1 / 4) (1 / 4) x : ℂ) by
      ext x
      simp only [mul_zero, Complex.kummerM_zero_right, one_mul, continuousHahnPoly_zero,
        eval_one, mul_one, chRawWeight_eq_gamma_prod], hc14, hsq]
    norm_num; ring
  rw [hint, hc14]
  simp only [mul_zero, zero_add,
    show (1 / 4 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 - 1 = 0 by norm_num, Complex.Gamma_zero, div_zero,
    zero_mul, ne_eq]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero h2pi (pow_ne_zero 4 (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))

/-- Counterexample showing that `a.re + c.re ≠ 1 / 2` cannot be omitted from Corollary 6.7
(`higher.tex:1433–1450`): at `a = 1 / 4`, `b = 1`, `c = 1 / 4`, `k = 0`, `ρ = 0`, all standing
hypotheses hold, yet the integral is positive (`2π Γ(1/2)^4`) while the Koekoek denominator
contains `Γ(0)`. -/
theorem not_integral_ch_two_re_ac_eq_half :
    ‖(0 : ℂ)‖ < 1 ∧ 0 < (1 / 4 : ℂ).re ∧ 0 < (1 : ℂ).re ∧ 0 < (1 / 4 : ℂ).re ∧
      (1 / 4 : ℂ).im = (1 : ℂ).im ∧ (1 : ℂ).im = (1 / 4 : ℂ).im ∧
      (1 / 4 : ℂ).re + (1 / 4 : ℂ).re = 1 / 2 ∧
      ∫ x : ℝ,
          (1 - (0 : ℂ)) ^ (1 - ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) -
              ((1 : ℂ) + starRingEnd ℂ (1 : ℂ))) *
            Hypergeometric.generalizedSlit
              ![((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ) - 1 / 2,
                ((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ), (1 / 4 : ℂ) + Complex.I * (x : ℂ)]
              ![(1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ), (1 / 4 : ℂ) + starRingEnd ℂ (1 : ℂ)]
              (-4 * (0 : ℂ) / (1 - (0 : ℂ)) ^ 2) *
            ((‖Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
                  Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) *
            (Polynomial.continuousHahnPoly (1 / 4) (1 / 4)
              (starRingEnd ℂ (1 / 4)) (starRingEnd ℂ (1 / 4)) 0).eval (x : ℂ) ≠
        (2 * Real.pi : ℂ) * (-Complex.I * (0 : ℂ)) ^ 0 *
            Complex.Gamma ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
            Complex.Gamma ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
            Complex.Gamma ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) ^ 2 *
            (ascPochhammer ℂ 0).eval
              ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) + 1 + starRingEnd ℂ (1 : ℂ) - 1) *
            (ascPochhammer ℂ 0).eval
              ((0 : ℂ) + 1 / 4 + starRingEnd ℂ (1 / 4 : ℂ) + 1 + starRingEnd ℂ (1 : ℂ) - 1) *
            (ascPochhammer ℂ 0).eval ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) *
            (ascPochhammer ℂ 0).eval ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) /
            ((4 : ℂ) ^ 0 * (0 ! : ℂ) *
              (2 * (0 : ℂ) + 1 / 4 + starRingEnd ℂ (1 / 4 : ℂ) + 1 / 4 +
                starRingEnd ℂ (1 / 4 : ℂ) - 1) *
              Complex.Gamma
                ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ) + 1 / 4 +
                  starRingEnd ℂ (1 / 4 : ℂ) - 1) *
              (ascPochhammer ℂ 0).eval (((1 / 4 : ℂ).re : ℂ) + ((1 / 4 : ℂ).re : ℂ) - 1 / 2) *
              (ascPochhammer ℂ 0).eval (((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ))) *
          ordinaryHypergeometric ((1 / 4 : ℂ).re + (1 : ℂ).re + (0 : ℂ) - 1 / 2)
            ((1 : ℂ).re - (1 / 4 : ℂ).re)
            ((1 / 4 : ℂ).re + (1 / 4 : ℂ).re + (0 : ℂ) + 1 / 2) ((0 : ℂ) ^ 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp, by simp, by norm_num, ?_⟩
  have hc14 : starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hbnr : ∀ j : Fin 2, ∀ n : ℕ,
      (![(1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ), (1 / 4 : ℂ) + starRingEnd ℂ (1 : ℂ)] j) +
        (n : ℂ) ≠ 0 := fun j n h0 ↦ by
    have hre := congrArg Complex.re h0
    fin_cases j <;> simp at hre <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have hslit0 (x : ℝ) : Hypergeometric.generalizedSlit
      ![((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ) - 1 / 2,
        ((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ), (1 / 4 : ℂ) + Complex.I * (x : ℂ)]
      ![(1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ), (1 / 4 : ℂ) + starRingEnd ℂ (1 : ℂ)]
      (-4 * (0 : ℂ) / (1 - (0 : ℂ)) ^ 2) = 1 := by
    rw [mul_zero, zero_div]
    exact generalizedSlit_zero_right _ hbnr
  have hint : ∫ x : ℝ,
      (1 - (0 : ℂ)) ^ (1 - ((1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ)) -
          ((1 : ℂ) + starRingEnd ℂ (1 : ℂ))) *
        Hypergeometric.generalizedSlit
          ![((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ) - 1 / 2,
            ((1 / 4 : ℂ).re : ℂ) + ((1 : ℂ).re : ℂ), (1 / 4 : ℂ) + Complex.I * (x : ℂ)]
          ![(1 / 4 : ℂ) + starRingEnd ℂ (1 / 4 : ℂ), (1 / 4 : ℂ) + starRingEnd ℂ (1 : ℂ)]
          (-4 * (0 : ℂ) / (1 - (0 : ℂ)) ^ 2) *
        ((‖Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ)) *
              Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) *
        (Polynomial.continuousHahnPoly (1 / 4) (1 / 4)
          (starRingEnd ℂ (1 / 4)) (starRingEnd ℂ (1 / 4)) 0).eval (x : ℂ) =
      (2 * Real.pi : ℂ) * Complex.Gamma (1 / 2) ^ 4 := by
    have hsq := integral_chPoly_sq (a := (1 / 4 : ℂ)) (b := (1 / 4 : ℂ))
      (by norm_num) (by norm_num) 0
    simp only [Nat.cast_zero, zero_add, mul_zero, ascPochhammer_zero, eval_one, one_mul,
      Nat.factorial_zero, Nat.cast_one, hc14,
      show (1 / 4 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 = 1 by norm_num, Complex.Gamma_one, div_one]
      at hsq
    rw [show (fun x : ℝ ↦ _ * _) = fun x : ℝ ↦
        (Polynomial.continuousHahnPoly (1 / 4) (1 / 4) (starRingEnd ℂ (1 / 4))
          (starRingEnd ℂ (1 / 4)) 0).eval (x : ℂ) *
        (Polynomial.continuousHahnPoly (1 / 4) (1 / 4) (starRingEnd ℂ (1 / 4))
          (starRingEnd ℂ (1 / 4)) 0).eval (x : ℂ) *
        (chRawWeight (1 / 4) (1 / 4) x : ℂ) by
      ext x
      rw [hslit0 x]
      simp only [sub_zero, Complex.one_cpow, one_mul, ← chRawWeight_apply,
        continuousHahnPoly_zero, eval_one, mul_one], hc14, hsq]
    norm_num; ring
  rw [hint, hc14]
  simp only [mul_zero, zero_add,
    show (1 / 4 : ℂ) + 1 / 4 + 1 / 4 + 1 / 4 - 1 = 0 by norm_num, Complex.Gamma_zero, div_zero,
    zero_mul, ne_eq]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero h2pi (pow_ne_zero 4 (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))

end Papers.arxiv_1405_1918

end
