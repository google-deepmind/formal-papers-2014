module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Mutual information of
   Contingency Tables and Related Inequalities", arXiv:1402.0092 (v1),
   https://arxiv.org/abs/1402.0092. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_1402_0092.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Waiting-Time Signed Log-Likelihood Inequalities

Formalization of Section 5 and the corresponding Appendix proofs of Peter Harremoës,
"Mutual information of Contingency Tables and Related Inequalities" (`arXiv:1402.0092v1`, 2014),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `hasDerivAt_negativeBinomialWeightReal_mean`, `hasDerivAt_negativeBinomialMeasure_real_Iic_mean`:
  mean-value differentiation formulas for the negative binomial point probabilities and lower tail
  CDF (Lemma 7).
- `Phi_negBinSignedLogLik_lt`, `Phi_negBinSignedLogLik_le`: Gaussian signed log-likelihood lower
  bound for the negative binomial distribution `nb(p, l)` with `l ≥ 1` (Theorem 8).
- `Phi_gammaSignedLogLik_lt`, `Phi_gammaSignedLogLik_le`: Gaussian signed log-likelihood lower
  bound for the Gamma distribution `Γ(a, r)` (Corollary 9).
- `inverseGaussianPDFReal_eq_phi_mul`, `hasDerivAt_inverseGaussianSignedLogLik`,
  `phi_mul_deriv_inverseGaussianSignedLogLik_div`, `Phi_inverseGaussianSignedLogLik_lt`,
  `Phi_inverseGaussianSignedLogLik_le`: exact saddle-point density identity and Gaussian signed
  log-likelihood lower bound for the inverse Gaussian distribution `IG(μ, λ)` (Theorem 10).

## Source correspondence

- Section 5 & Appendix (`mutualarXiv.tex`, lines 551–558 & 948–966): Lemma 7.
- Section 5 & Appendix (`mutualarXiv.tex`, lines 559–566 & 970–1046): Theorem 8.
- Section 5 (`mutualarXiv.tex`, lines 575–581): Corollary 9.
- Section 5 & Appendix (`mutualarXiv.tex`, lines 584–596 & 1048–1095): Theorem 10.
-/

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter
namespace Papers.arxiv_1402_0092
public section
/-! ### General One-Dimensional Calculus Helpers -/

private lemma hasDerivAt_sqrt_of_pos {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun t ↦ Real.sqrt (f t)) (f' / (2 * Real.sqrt (f x))) x := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2))
      ((1 / 2 : ℝ) * (f x) ^ ((1 : ℝ) / 2 - 1)) (f x) :=
    Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hpos.ne')
  rw [show (fun t ↦ Real.sqrt (f t)) = fun t ↦ (f t) ^ ((1 : ℝ) / 2) by
    ext t; exact Real.sqrt_eq_rpow (f t)]
  refine (hrpow.comp x hf).congr_deriv ?_
  have hmul : (f x) ^ ((1 : ℝ) / 2 - 1) * Real.sqrt (f x) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]; norm_num
  calc (1 / 2 : ℝ) * (f x) ^ ((1 : ℝ) / 2 - 1) * f'
      = ((f x) ^ ((1 : ℝ) / 2 - 1) * Real.sqrt (f x)) * (f' / (2 * Real.sqrt (f x))) := by
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
    _ = f' / (2 * Real.sqrt (f x)) := by rw [hmul, one_mul]
private lemma cube_neg_of_neg {x : ℝ} (hx : x < 0) : x ^ 3 < 0 := by
  rw [show x ^ 3 = x ^ 2 * x by ring]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx.ne) hx
private lemma tendsto_sqrt_zero_of_tendsto_zero {f : ℝ → ℝ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x ↦ Real.sqrt (f x)) l (𝓝 0) :=
  Real.sqrt_zero ▸ ((Real.continuous_sqrt.tendsto 0).comp hf).congr'
    (Eventually.of_forall fun _ ↦ rfl)
private lemma tendsto_neg_sqrt_zero_of_tendsto_zero {f : ℝ → ℝ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x ↦ -Real.sqrt (f x)) l (𝓝 0) :=
  (neg_zero : -(0 : ℝ) = 0) ▸ (tendsto_sqrt_zero_of_tendsto_zero hf).neg
private lemma strictMonoOn_of_hasDerivAt_pos {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hcont : ContinuousOn f s) (hderiv : ∀ x ∈ interior s, ∃ f', HasDerivAt f f' x ∧ 0 < f') :
    StrictMonoOn f s :=
  strictMonoOn_of_deriv_pos hs hcont
    fun x hx ↦ by rcases hderiv x hx with ⟨_, hf', hp⟩; rwa [hf'.deriv]
private lemma strictAntiOn_of_hasDerivAt_neg {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hcont : ContinuousOn f s) (hderiv : ∀ x ∈ interior s, ∃ f', HasDerivAt f f' x ∧ f' < 0) :
    StrictAntiOn f s :=
  strictAntiOn_of_deriv_neg hs hcont
    fun x hx ↦ by rcases hderiv x hx with ⟨_, hf', hn⟩; rwa [hf'.deriv]
private lemma strictMonoOn_Ioc_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (h1 : StrictMonoOn f (Ioc a b)) (h2 : StrictMonoOn f (Icc b c)) :
    StrictMonoOn f (Ioc a c) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · push Not at hyb
      exact lt_of_le_of_lt (h1.monotoneOn ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb)
        (h2 ⟨le_rfl, hbc.le⟩ ⟨hyb.le, hy.2⟩ hyb)
  · push Not at hxb; exact h2 ⟨hxb.le, hx.2⟩ ⟨(hxb.trans hxy).le, hy.2⟩ hxy
private lemma strictAntiOn_Ici_split {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h1 : StrictAntiOn f (Icc a b)) (h2 : StrictAntiOn f (Ici b)) :
    StrictAntiOn f (Ici a) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact h1 ⟨hx, hxb⟩ ⟨hy, hyb⟩ hxy
    · push Not at hyb
      exact lt_of_lt_of_le (h2 le_rfl hyb.le hyb)
        (h1.antitoneOn ⟨hx, hxb⟩ ⟨hab.le, le_rfl⟩ hxb)
  · push Not at hxb; exact h2 hxb.le (hxb.trans hxy).le hxy
private lemma pos_of_strictMonoOn_Ioc_tendsto_zero {f : ℝ → ℝ} {u₀ c₀ : ℝ}
    (hmono : StrictMonoOn f (Ioc 0 u₀)) (htend : Tendsto f (𝓝[>] 0) (𝓝 c₀)) (hc₀ : 0 ≤ c₀) :
    ∀ u ∈ Ioc 0 u₀, 0 < f u := by
  intro u hu; rw [mem_Ioc] at hu; by_contra hle; push Not at hle
  have hu2 : u / 2 ∈ Ioc 0 u₀ := ⟨half_pos hu.1, by linarith [hu.2]⟩
  have hlt0 : f (u / 2) < c₀ :=
    lt_of_lt_of_le (lt_of_lt_of_le (hmono hu2 hu (by linarith [hu.1])) hle) hc₀
  have hio : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < u / 2 :=
    (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)) (Iio_mem_nhds (half_pos hu.1))
  rcases ((htend.eventually (Ioi_mem_nhds hlt0)).and (hio.and self_mem_nhdsWithin)).exists with
    ⟨t, hft, htu2, ht0⟩
  linarith [hft, hmono ⟨ht0, le_trans htu2.le hu2.2⟩ hu2 htu2, hlt0]
private lemma pos_of_strictAntiOn_Ici_tendsto_atTop {f : ℝ → ℝ} {u₀ c₁ : ℝ}
    (hanti : StrictAntiOn f (Ici u₀)) (htend : Tendsto f atTop (𝓝 c₁)) (hc₁ : 0 ≤ c₁) :
    ∀ u ∈ Ici u₀, 0 < f u := by
  intro u hu; by_contra hle; push Not at hle
  have hu1 : u + 1 ∈ Ici u₀ := by rw [mem_Ici] at hu ⊢; linarith
  have hlt1 : f (u + 1) < c₁ :=
    lt_of_lt_of_le (lt_of_lt_of_le (hanti hu hu1 (by linarith)) hle) hc₁
  rcases ((htend.eventually (Ioi_mem_nhds hlt1)).and (eventually_gt_atTop (u + 1))).exists with
    ⟨t, hft, hut⟩
  linarith [hft, hanti hu1 (le_trans hu1 hut.le) hut, hlt1]
private lemma pos_of_unimodal_Ioi {f : ℝ → ℝ} {u_star u_exc c₀ c₁ : ℝ}
    (hu_star : 0 < u_star) (hcont : ContinuousOn f (Ioi 0))
    (hpos : ∀ u ∈ Ioo 0 u_star, u ≠ u_exc → ∃ f', HasDerivAt f f' u ∧ 0 < f')
    (hneg : ∀ u ∈ Ioi u_star, u ≠ u_exc → ∃ f', HasDerivAt f f' u ∧ f' < 0)
    (htend0 : Tendsto f (𝓝[>] 0) (𝓝 c₀)) (hc₀ : 0 ≤ c₀)
    (htendTop : Tendsto f atTop (𝓝 c₁)) (hc₁ : 0 ≤ c₁) :
    ∀ u ∈ Ioi 0, 0 < f u := by
  have hmono : StrictMonoOn f (Ioc 0 u_star) := by
    by_cases hexc : 0 < u_exc ∧ u_exc < u_star
    · exact strictMonoOn_Ioc_split hexc.1 hexc.2
        (strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 u_exc) (hcont.mono fun x hx ↦ hx.1)
          fun x hx ↦ by rw [interior_Ioc] at hx; exact hpos x ⟨hx.1, hx.2.trans hexc.2⟩ hx.2.ne)
        (strictMonoOn_of_hasDerivAt_pos (convex_Icc u_exc u_star)
          (hcont.mono fun x hx ↦ hexc.1.trans_le hx.1)
          fun x hx ↦ by rw [interior_Icc] at hx; exact hpos x ⟨hexc.1.trans hx.1, hx.2⟩ hx.1.ne')
    · exact strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 u_star) (hcont.mono fun x hx ↦ hx.1)
        fun x hx ↦ by
          rw [interior_Ioc] at hx; exact hpos x hx fun hxeq ↦ hexc ⟨hxeq ▸ hx.1, hxeq ▸ hx.2⟩
  have hanti : StrictAntiOn f (Ici u_star) := by
    by_cases hexc : u_star < u_exc
    · exact strictAntiOn_Ici_split hexc
        (strictAntiOn_of_hasDerivAt_neg (convex_Icc u_star u_exc)
          (hcont.mono fun x hx ↦ hu_star.trans_le hx.1)
          fun x hx ↦ by rw [interior_Icc] at hx; exact hneg x hx.1 hx.2.ne)
        (strictAntiOn_of_hasDerivAt_neg (convex_Ici u_exc)
          (hcont.mono fun x hx ↦ (hu_star.trans hexc).trans_le hx)
          fun x hx ↦ by rw [interior_Ici] at hx; exact hneg x (hexc.trans hx) hx.ne')
    · exact strictAntiOn_of_hasDerivAt_neg (convex_Ici u_star)
        (hcont.mono fun x hx ↦ hu_star.trans_le hx)
        fun x hx ↦ by rw [interior_Ici] at hx; exact hneg x hx fun hxeq ↦ hexc (hxeq ▸ hx)
  intro u hu; by_cases hus : u ≤ u_star
  · exact pos_of_strictMonoOn_Ioc_tendsto_zero hmono htend0 hc₀ u ⟨hu, hus⟩
  · push Not at hus; exact pos_of_strictAntiOn_Ici_tendsto_atTop hanti htendTop hc₁ u hus.le
private lemma tendsto_ratio_sq_of_hasDerivAt_twice {D D' : ℝ → ℝ} {x₀ r c : ℝ}
    (hr : 0 < r) (hD0 : D x₀ = 0) (hD'0 : D' x₀ = 0)
    (hD : ∀ x ∈ Metric.ball x₀ r, HasDerivAt D (D' x) x) (hD' : HasDerivAt D' c x₀) :
    Tendsto (fun x ↦ 2 * D x / (x - x₀) ^ 2) (𝓝[≠] x₀) (𝓝 c) := by
  have hlim : Tendsto (fun x ↦ D' x / (x - x₀)) (𝓝[≠] x₀) (𝓝 c) := by
    convert hD'.tendsto_slope using 1; ext x; simp [slope_def_field, hD'0]
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε; rcases hlim ε hε with ⟨δ, hδ_pos, hδ⟩
  refine ⟨min δ r, lt_min hδ_pos hr, fun x hx_ne hx_dist ↦ ?_⟩
  have hx_δ : dist x x₀ < δ := lt_of_lt_of_le hx_dist (min_le_left _ _)
  have hx_r : dist x x₀ < r := lt_of_lt_of_le hx_dist (min_le_right _ _)
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (s - x₀) ^ 2) (2 * (t - x₀)) t := fun t ↦ by
    convert ((hasDerivAt_id' t).sub_const x₀).pow 2 using 1; ring
  have hmvt : ∀ {u v : ℝ}, u < v → dist u x₀ < r → dist v x₀ < r →
      dist u x₀ ≤ dist x x₀ → dist v x₀ ≤ dist x x₀ → (u = x₀ ∨ v = x₀) →
      (∀ ξ ∈ Ioo u v, ξ ≠ x₀ →
        ((v - x₀) ^ 2 - (u - x₀) ^ 2) * D' ξ = (D v - D u) * (2 * (ξ - x₀)) →
        2 * D x / (x - x₀) ^ 2 = D' ξ / (ξ - x₀)) →
      dist (2 * D x / (x - x₀) ^ 2) c < ε := by
    intro u v huv hu hv hu_δ hv_δ hu0 heq
    have hsub : Icc u v ⊆ Metric.ball x₀ r := fun t ht ↦ by
      simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at hu hv ⊢
      exact ⟨by linarith [hu.1, ht.1], by linarith [hv.2, ht.2]⟩
    rcases exists_ratio_hasDerivAt_eq_ratio_slope D D' huv
      (fun t ht ↦ (hD t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hD t (hsub (Ioo_subset_Icc_self ht)))
      (fun t ↦ (t - x₀) ^ 2) (fun t ↦ 2 * (t - x₀))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_deriv t)
      with ⟨ξ, hξ, hratio⟩
    have hξ_ne : ξ ≠ x₀ := by rcases hu0 with rfl | rfl <;> linarith [hξ.1, hξ.2]
    have hξ_dist : dist ξ x₀ < δ := by
      refine lt_of_le_of_lt ?_ hx_δ
      rw [Real.dist_eq, abs_le] at hu_δ hv_δ ⊢
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [heq ξ hξ hξ_ne hratio]; exact hδ hξ_ne hξ_dist
  have hxx0 : dist x₀ x₀ < r := by simpa using hr
  have hxx0_le : dist x₀ x₀ ≤ dist x x₀ := by simp [dist_nonneg]
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · exact hmvt hlt hx_r hxx0 le_rfl hxx0_le (Or.inr rfl) fun ξ _ hξ_ne hratio ↦ by
      rw [div_eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hx_ne)) (sub_ne_zero.mpr hξ_ne)]
      rw [hD0] at hratio; linear_combination hratio
  · exact hmvt hgt hxx0 hx_r hxx0_le le_rfl (Or.inl rfl) fun ξ _ hξ_ne hratio ↦ by
      rw [div_eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hx_ne)) (sub_ne_zero.mpr hξ_ne)]
      rw [hD0] at hratio; linear_combination -hratio
private lemma tendsto_sqrt_ratio_of_hasDerivAt_twice {D D' : ℝ → ℝ} {x₀ r c : ℝ}
    (hr : 0 < r) (hD0 : D x₀ = 0) (hD'0 : D' x₀ = 0)
    (hD : ∀ x ∈ Metric.ball x₀ r, HasDerivAt D (D' x) x) (hD' : HasDerivAt D' c x₀)
    (hc : 0 < c) :
    Tendsto (fun x ↦ (x - x₀) / (if x < x₀ then -Real.sqrt (2 * D x) else Real.sqrt (2 * D x)))
      (𝓝[≠] x₀) (𝓝 (Real.sqrt c⁻¹)) := by
  have hsq := tendsto_ratio_sq_of_hasDerivAt_twice hr hD0 hD'0 hD hD'
  refine ((Real.continuous_sqrt.tendsto _).comp (hsq.inv₀ hc.ne')).congr' ?_
  filter_upwards [hsq.eventually (Ioi_mem_nhds hc), self_mem_nhdsWithin] with x hpos hx_ne
  rw [mem_compl_singleton_iff] at hx_ne
  have hdiff_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx_ne
  have hD_pos : 0 < 2 * D x := by
    have := mul_pos hpos (sq_pos_of_ne_zero hdiff_ne)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hdiff_ne)] at this
  dsimp only [Function.comp_apply]; rw [inv_div, Real.sqrt_div (sq_nonneg _)]
  split_ifs with hlt
  · rw [Real.sqrt_sq_eq_abs, abs_of_neg (sub_neg.mpr hlt)]; ring
  · push Not at hlt; rw [Real.sqrt_sq (sub_pos.mpr (lt_of_le_of_ne hlt hx_ne.symm)).le]
private lemma exists_root_of_strictAntiOn_Ioi {R : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn R (Ioi 0)) (hanti : StrictAntiOn R (Ioi 0))
    (htend0 : Tendsto R (𝓝[>] 0) atTop) (htendTop : Tendsto R atTop (𝓝 0)) (hC : 0 < C) :
    ∃ u_star > 0, (∀ u ∈ Ioo 0 u_star, C < R u) ∧ (∀ u ∈ Ioi u_star, R u < C) := by
  rcases ((htend0.eventually (eventually_gt_atTop C)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    with ⟨a, haC, ha_mem⟩
  rcases ((htendTop.eventually (Iio_mem_nhds hC)).and (eventually_gt_atTop (a + 1))).exists
    with ⟨b, hbC, hba⟩
  rcases intermediate_value_Icc' (by linarith : a ≤ b)
    (hcont.mono fun x hx ↦ ha_mem.1.trans_le hx.1) ⟨hbC.le, haC.le⟩ with ⟨u_star, hus, hus_eq⟩
  exact ⟨u_star, ha_mem.1.trans_le hus.1,
    fun u hu ↦ hus_eq ▸ hanti hu.1 (ha_mem.1.trans_le hus.1) hu.2,
    fun u hu ↦ hus_eq ▸ hanti (ha_mem.1.trans_le hus.1) (ha_mem.1.trans_le (hus.1.trans hu.le)) hu⟩
private lemma exists_root_of_strictMonoOn_Ioi {S : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn S (Ioi 0)) (hmono : StrictMonoOn S (Ioi 0))
    (htend0 : Tendsto S (𝓝[>] 0) (𝓝 0)) (htendTop : Tendsto S atTop atTop) (hC : 0 < C) :
    ∃ u_star > 0, (∀ u ∈ Ioo 0 u_star, S u < C) ∧ (∀ u ∈ Ioi u_star, C < S u) := by
  rcases ((htend0.eventually (Iio_mem_nhds hC)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    with ⟨a, haC, ha_mem⟩
  rcases ((htendTop.eventually (eventually_gt_atTop C)).and (eventually_gt_atTop (a + 1))).exists
    with ⟨b, hbC, hba⟩
  rcases intermediate_value_Icc (by linarith : a ≤ b)
    (hcont.mono fun x hx ↦ ha_mem.1.trans_le hx.1) ⟨haC.le, hbC.le⟩ with ⟨u_star, hus, hus_eq⟩
  exact ⟨u_star, ha_mem.1.trans_le hus.1,
    fun u hu ↦ hus_eq ▸ hmono hu.1 (ha_mem.1.trans_le hus.1) hu.2,
    fun u hu ↦ hus_eq ▸ hmono (ha_mem.1.trans_le hus.1) (ha_mem.1.trans_le (hus.1.trans hu.le)) hu⟩
private lemma sum_range_succ_sub_prev (w : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (if j = 0 then -w 0 else w (j - 1) - w j) = -w k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp; ring
private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {l : Filter ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | insert a s ha ih =>
    have hsum := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [add_zero] at hsum
    exact hsum.congr' (Eventually.of_forall fun x ↦ (Finset.sum_insert ha).symm)
private lemma tendsto_div_add_nhdsGT_zero {l : ℝ} (hl : 0 < l) :
    Tendsto (fun m : ℝ ↦ l / (l + m)) (𝓝[>] 0) (𝓝 1) := by
  have hden : Tendsto (fun m : ℝ ↦ l + m) (𝓝[>] 0) (𝓝 l) := by
    simpa using (tendsto_const_nhds (x := l)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  convert (tendsto_const_nhds (x := l)).div hden hl.ne' using 2; exact (div_self hl.ne').symm
private lemma tendsto_div_add_atTop {l : ℝ} : Tendsto (fun m : ℝ ↦ l / (l + m)) atTop (𝓝 0) :=
  Tendsto.div_atTop tendsto_const_nhds
    (tendsto_atTop_add_const_left atTop l (tendsto_id (x := atTop)))
private lemma tendsto_rpow_div_add_nhdsGT_zero {l : ℝ} (hl : 0 < l) :
    Tendsto (fun m : ℝ ↦ (l / (l + m)) ^ l) (𝓝[>] 0) (𝓝 1) :=
  Real.one_rpow l ▸ ((Real.continuousAt_rpow_const 1 l (Or.inl one_ne_zero)).tendsto.comp
    (tendsto_div_add_nhdsGT_zero hl))
private lemma tendsto_rpow_div_add_atTop {l : ℝ} (hl : 0 < l) :
    Tendsto (fun m : ℝ ↦ (l / (l + m)) ^ l) atTop (𝓝 0) :=
  Real.zero_rpow hl.ne' ▸
    (Real.continuous_rpow_const hl.le).continuousAt.tendsto.comp (tendsto_div_add_atTop (l := l))
private lemma measureReal_Iic_negBin_eq_sum {l p : ℝ} (hl : 0 ≤ l) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (k : ℕ) :
    (TauCeti.Probability.negativeBinomialMeasure l p).real (Iic k) =
      ∑ j ∈ Finset.range (k + 1), TauCeti.Probability.negativeBinomialWeightReal l p j := by
  have := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hl hp0 hp1
  rw [show (Iic k : Set ℕ) = ⋃ j ∈ Finset.range (k + 1), ({j} : Set ℕ) by ext j; simp,
    measureReal_biUnion_finset (fun _ _ _ _ h ↦ by simp [h]) (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun j _ ↦
    TauCeti.Probability.negativeBinomialMeasure_real_singleton hl hp0 hp1 j
private lemma tendsto_of_bounds_sqrt_zero {g D : ℝ → ℝ} {x₀ : ℝ}
    (hD0 : Tendsto (fun t ↦ 2 * D t) (𝓝[≠] x₀) (𝓝 0))
    (hb : ∀ᶠ t in 𝓝[≠] x₀, -Real.sqrt (2 * D t) ≤ g t ∧ g t ≤ Real.sqrt (2 * D t)) :
    Tendsto g (𝓝[≠] x₀) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_neg_sqrt_zero_of_tendsto_zero hD0)
    (tendsto_sqrt_zero_of_tendsto_zero hD0) (hb.mono fun _ h ↦ h.1) (hb.mono fun _ h ↦ h.2)

/-! ### Lemma 7: Mean-Value Derivatives for the Negative Binomial Distribution -/

/-- Derivative of the negative binomial point probability `Pr(W_1 = k)` with respect to the mean
`μ = l * (1 - p) / p`, where `p(m) = l / (l + m)` (`arXiv:1402.0092v1`, Lemma 7). -/
theorem hasDerivAt_negativeBinomialWeightReal_mean {l μ : ℝ} (hl : 0 < l) (hμ : 0 < μ) (k : ℕ) :
    HasDerivAt (fun m ↦ TauCeti.Probability.negativeBinomialWeightReal l (l / (l + m)) k)
      (if k = 0 then -TauCeti.Probability.negativeBinomialWeightReal (l + 1) (l / (l + μ)) 0
      else TauCeti.Probability.negativeBinomialWeightReal (l + 1) (l / (l + μ)) (k - 1) -
        TauCeti.Probability.negativeBinomialWeightReal (l + 1) (l / (l + μ)) k) μ := by
  have hlμ_pos : 0 < l + μ := add_pos hl hμ; have hp_pos : 0 < l / (l + μ) := div_pos hl hlμ_pos
  have hp_deriv : HasDerivAt (fun m ↦ l / (l + m)) (-l / (l + μ) ^ 2) μ := by
    simpa [div_eq_mul_inv] using (((hasDerivAt_id' μ).const_add l).inv hlμ_pos.ne').const_mul l
  have hrpow_deriv : HasDerivAt (fun m ↦ (l / (l + m)) ^ l)
      ((-l / (l + μ) ^ 2) * l * (l / (l + μ)) ^ (l - 1)) μ :=
    hp_deriv.rpow_const (Or.inl hp_pos.ne')
  rw [show (fun m ↦ TauCeti.Probability.negativeBinomialWeightReal l (l / (l + m)) k) =
    fun m ↦ (Real.Gamma ((k : ℝ) + l) / ((k.factorial : ℝ) * Real.Gamma l)) *
      (l / (l + m)) ^ l * (1 - l / (l + m)) ^ k by
    ext m; exact TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hl.ne' k]
  set p := l / (l + μ); have hp_eq : l / (l + μ) = p := rfl
  cases k with
  | zero =>
    simp only [↓reduceIte, pow_zero, mul_one, CharP.cast_eq_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, one_mul, div_self (Real.Gamma_pos_of_pos hl).ne']
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma (by linarith)]
    simp only [CharP.cast_eq_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
      div_self (Real.Gamma_pos_of_pos (by linarith : 0 < l + 1)).ne', pow_zero, mul_one]
    refine hrpow_deriv.congr_deriv ?_
    have hrp : p ^ (l - 1) * p ^ (2 : ℝ) = p ^ (l + 1) := by rw [← Real.rpow_add hp_pos]; ring_nf
    rw [Real.rpow_eq_pow, show (-l / (l + μ) ^ 2) * l * p ^ (l - 1) =
      -(p ^ (l - 1) * (l / (l + μ)) ^ 2) by field_simp [hlμ_pos.ne'],
      hp_eq, ← Real.rpow_two, hrp]
  | succ k =>
    set c := Real.Gamma (((k + 1 : ℕ) : ℝ) + l) / (((k + 1).factorial : ℝ) * Real.Gamma l)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hq_deriv : HasDerivAt (fun m ↦ (1 - l / (l + m)) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 - p) ^ k * -(-l / (l + μ) ^ 2)) μ :=
      (hp_deriv.const_sub 1).pow (k + 1)
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma (by linarith),
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma (by linarith)]
    refine ((hrpow_deriv.const_mul c).mul hq_deriv).congr_deriv ?_
    have hGl : Real.Gamma (l + 1) = l * Real.Gamma l := Real.Gamma_add_one hl.ne'
    have hGkl : Real.Gamma (((k + 1 : ℕ) : ℝ) + (l + 1)) =
        (((k + 1 : ℕ) : ℝ) + l) * Real.Gamma (((k + 1 : ℕ) : ℝ) + l) := by
      rw [show ((k + 1 : ℕ) : ℝ) + (l + 1) = (((k + 1 : ℕ) : ℝ) + l) + 1 by ring,
        Real.Gamma_add_one (by positivity)]
    have hGl_ne := (Real.Gamma_pos_of_pos hl).ne'
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfact : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hc1 : Real.Gamma ((k : ℝ) + (l + 1)) / ((k.factorial : ℝ) * Real.Gamma (l + 1)) =
        c * ((k + 1 : ℕ) : ℝ) / l := by
      dsimp [c]; rw [show (k : ℝ) + (l + 1) = ((k + 1 : ℕ) : ℝ) + l by push_cast; ring, hGl, hfact]
      field_simp [hl.ne', hGl_ne, hkf_ne, hk1_ne]
    have hc2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + (l + 1)) /
        (((k + 1).factorial : ℝ) * Real.Gamma (l + 1)) = c + c * ((k + 1 : ℕ) : ℝ) / l := by
      dsimp [c]; rw [hGkl, hGl, hfact]; field_simp [hl.ne', hGl_ne, hkf_ne, hk1_ne]; push_cast; ring
    have hrp1 : p ^ (l + 1) = p ^ l * p := by rw [Real.rpow_add hp_pos, Real.rpow_one]
    have hp2 : l ^ 2 / (l + μ) ^ 2 = p * p := by dsimp [p]; field_simp [hlμ_pos.ne']
    have hrp_sub : p ^ (l - 1) * p = p ^ l := by
      have h1 : p ^ (l - 1) * p ^ (1 : ℝ) = p ^ l := by rw [← Real.rpow_add hp_pos]; ring_nf
      rwa [Real.rpow_one] at h1
    rw [Real.rpow_eq_pow, hc1, hc2, hp_eq,
      show c * ((-l / (l + μ) ^ 2) * l * p ^ (l - 1)) * (1 - p) ^ (k + 1) =
        c * l * (p ^ (l - 1) * (-l / (l + μ) ^ 2)) * (1 - p) ^ (k + 1) by ring,
      show c * p ^ l * (((k + 1 : ℕ) : ℝ) * (1 - p) ^ k * -(-l / (l + μ) ^ 2)) =
        -(c * ((k + 1 : ℕ) : ℝ)) * (p ^ l * (-l / (l + μ) ^ 2)) * (1 - p) ^ k by ring,
      show p ^ (l - 1) * (-l / (l + μ) ^ 2) = -(p ^ l * p / l) by
        rw [show p ^ (l - 1) * (-l / (l + μ) ^ 2) =
          -((p ^ (l - 1) * (l ^ 2 / (l + μ) ^ 2)) / l) by field_simp [hl.ne'], hp2, ← mul_assoc,
          hrp_sub],
      show p ^ l * (-l / (l + μ) ^ 2) = -(p ^ (l + 1) * p / l) by
        rw [show p ^ l * (-l / (l + μ) ^ 2) =
          -((p ^ l * (l ^ 2 / (l + μ) ^ 2)) / l) by field_simp [hl.ne'], hp2, ← mul_assoc, ← hrp1],
      hrp1, pow_succ (1 - p) k]
    field_simp [hl.ne']; push_cast; ring

/-- Derivative of the negative binomial lower tail `Pr(W_1 ≤ k)` with respect to the mean
`μ = l * (1 - p) / p` (`arXiv:1402.0092v1`, Appendix, proof of Lemma 7). -/
theorem hasDerivAt_negativeBinomialMeasure_real_Iic_mean {l μ : ℝ} (hl : 0 < l) (hμ : 0 < μ)
    (k : ℕ) :
    HasDerivAt (fun m ↦ (TauCeti.Probability.negativeBinomialMeasure l (l / (l + m))).real (Iic k))
      (-TauCeti.Probability.negativeBinomialWeightReal (l + 1) (l / (l + μ)) k) μ := by
  have hev : (fun m ↦ (TauCeti.Probability.negativeBinomialMeasure l (l / (l + m))).real (Iic k))
      =ᶠ[𝓝 μ]
      fun m ↦ ∑ j ∈ Finset.range (k + 1),
        TauCeti.Probability.negativeBinomialWeightReal l (l / (l + m)) j := by
    filter_upwards [eventually_gt_nhds hμ] with m hm
    exact measureReal_Iic_negBin_eq_sum hl.le (div_pos hl (add_pos hl hm))
      ((div_le_one (add_pos hl hm)).mpr (by linarith)) k
  exact ((HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun j _ ↦
    hasDerivAt_negativeBinomialWeightReal_mean hl hμ j).congr_of_eventuallyEq hev).congr_deriv
    (sum_range_succ_sub_prev _ k)

/-! ### Theorem 8: Negative Binomial Distribution -/

private noncomputable def nbKLReal (l : ℝ) (k : ℕ) (p₀ : ℝ) : ℝ :=
  let n : ℝ := (k : ℝ) + l; let pHat : ℝ := l / n
  n * (pHat * Real.log (pHat / p₀) + (1 - pHat) * Real.log ((1 - pHat) / (1 - p₀)))
private noncomputable def nbSignedG (l : ℝ) (k : ℕ) (p₀ : ℝ) : ℝ :=
  let n : ℝ := (k : ℝ) + l; let pHat : ℝ := l / n
  if p₀ < pHat then -Real.sqrt (2 * nbKLReal l k p₀) else Real.sqrt (2 * nbKLReal l k p₀)
private lemma negBinSignedLogLik_eq_nbSignedG {l μ : ℝ} (hl : 0 < l) (hμ : 0 < μ) (k : ℕ) :
    negBinSignedLogLik l (l / (l + μ)) k = nbSignedG l k (l / (l + μ)) := by
  dsimp only [negBinSignedLogLik_def, nbSignedG, nbKLReal]
  have hlμ : 0 < l + μ := add_pos hl hμ; have hn : 0 < (k : ℝ) + l := by positivity
  have hmean : l * (1 - l / (l + μ)) / (l / (l + μ)) = μ := by
    field_simp [hl.ne', hlμ.ne']; ring
  have hlt_iff : (k : ℝ) < μ ↔ l / (l + μ) < l / ((k : ℝ) + l) := by
    rw [div_lt_div_iff₀ hlμ hn]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hmean, show l / (l / ((k : ℝ) + l)) = (k : ℝ) + l by field_simp [hl.ne', hn.ne']]
  by_cases hk : (k : ℝ) < μ
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (hlt_iff.mp hk)).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hk (hlt_iff.mpr h)).elim]
private lemma nbKLReal_self {l : ℝ} (hl : 0 < l) (k : ℕ) :
    nbKLReal l k (l / ((k : ℝ) + l)) = 0 := by
  have hn : (k : ℝ) + l ≠ 0 := by positivity
  dsimp [nbKLReal]; by_cases hk : k = 0
  · subst hk; simp [div_self hl.ne']
  · have h1pHat : 1 - l / ((k : ℝ) + l) ≠ 0 := by
      rw [show 1 - l / ((k : ℝ) + l) = (k : ℝ) / ((k : ℝ) + l) by field_simp [hn]; ring]
      exact div_ne_zero (Nat.cast_ne_zero.mpr hk) hn
    rw [div_self (div_ne_zero hl.ne' hn), div_self h1pHat, Real.log_one]; ring
private lemma hasDerivAt_nbKLReal {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) {p₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    HasDerivAt (nbKLReal l k)
      (((k : ℝ) + l) * (p₀ - l / ((k : ℝ) + l)) / (p₀ * (1 - p₀))) p₀ := by
  have hn : 0 < (k : ℝ) + l := by positivity
  set pHat := l / ((k : ℝ) + l)
  have hpHat : 0 < pHat := div_pos hl hn
  have h1pHat : 0 < 1 - pHat := by
    rw [sub_pos, div_lt_one hn]; have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; linarith
  have h1p0 : 0 < 1 - p₀ := sub_pos.mpr hp1
  have hd1 : HasDerivAt (fun x ↦ Real.log (pHat / x)) (-p₀⁻¹) p₀ := by
    refine (((hasDerivAt_inv hp0.ne').const_mul pHat).log
      (mul_ne_zero hpHat.ne' (inv_ne_zero hp0.ne'))).congr_deriv ?_
    field_simp [hpHat.ne', hp0.ne']
  have hd2 : HasDerivAt (fun x ↦ Real.log ((1 - pHat) / (1 - x))) ((1 - p₀)⁻¹) p₀ := by
    refine ((((hasDerivAt_id' p₀).const_sub 1).inv h1p0.ne').const_mul (1 - pHat) |>.log
      (mul_ne_zero h1pHat.ne' (inv_ne_zero h1p0.ne'))).congr_deriv ?_
    simp only [Pi.inv_apply, mul_div_mul_left _ _ h1pHat.ne']; field_simp [h1p0.ne']
  refine (((hd1.const_mul pHat).add (hd2.const_mul (1 - pHat))).const_mul
    ((k : ℝ) + l)).congr_deriv ?_
  field_simp [hn.ne', hp0.ne', h1p0.ne']; ring
private lemma nbKLReal_pos {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) {p₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hne : p₀ ≠ l / ((k : ℝ) + l)) :
    0 < nbKLReal l k p₀ := by
  have hn : 0 < (k : ℝ) + l := by positivity
  set pHat := l / ((k : ℝ) + l)
  have hpHat0 : 0 < pHat := div_pos hl hn
  have hpHat1 : pHat < 1 :=
    (div_lt_one hn).mpr (by have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; linarith)
  have hcont : ContinuousOn (nbKLReal l k) (Ioo 0 1) :=
    fun x hx ↦ (hasDerivAt_nbKLReal hl hk hx.1 hx.2).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn (nbKLReal l k) (Ioc 0 pHat) :=
      strictAntiOn_of_hasDerivAt_neg (convex_Ioc 0 pHat)
        (hcont.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt (a := x) (b := pHat) (c := 1) hx.2 hpHat1⟩)
        fun x hx ↦ by
          rw [interior_Ioc] at hx
          exact ⟨_, hasDerivAt_nbKLReal hl hk hx.1 (hx.2.trans hpHat1),
            div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn (sub_neg.mpr hx.2))
              (mul_pos hx.1 (sub_pos.mpr (hx.2.trans hpHat1)))⟩
    have h := hanti ⟨hp0, hlt.le⟩ ⟨hpHat0, le_rfl⟩ hlt; rwa [nbKLReal_self hl k] at h
  · have hmono : StrictMonoOn (nbKLReal l k) (Ico pHat 1) :=
      strictMonoOn_of_deriv_pos (convex_Ico pHat 1)
        (hcont.mono fun x hx ↦ ⟨hpHat0.trans_le hx.1, hx.2⟩) fun x hx ↦ by
          rw [interior_Ico] at hx
          rw [(hasDerivAt_nbKLReal hl hk (hpHat0.trans hx.1) hx.2).deriv]
          exact div_pos (mul_pos hn (sub_pos.mpr hx.1))
            (mul_pos (hpHat0.trans hx.1) (sub_pos.mpr hx.2))
    have h := hmono ⟨le_rfl, hpHat1⟩ ⟨hgt.le, hp1⟩ hgt; rwa [nbKLReal_self hl k] at h
private lemma nbSignedG_sq {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) {p₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) : (nbSignedG l k p₀) ^ 2 = 2 * nbKLReal l k p₀ := by
  have hnonneg : 0 ≤ 2 * nbKLReal l k p₀ := by
    by_cases hne : p₀ = l / ((k : ℝ) + l)
    · subst hne; rw [nbKLReal_self hl k]; norm_num
    · exact mul_nonneg (by norm_num) (nbKLReal_pos hl hk hp0 hp1 hne).le
  dsimp [nbSignedG]; split_ifs
  · rw [neg_sq, Real.sq_sqrt hnonneg]
  · exact Real.sq_sqrt hnonneg
private lemma nbSignedG_ne_zero {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) {p₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hne : p₀ ≠ l / ((k : ℝ) + l)) : nbSignedG l k p₀ ≠ 0 := by
  intro h0; have hsq := nbSignedG_sq hl hk hp0 hp1; rw [h0, sq, zero_mul] at hsq
  linarith [nbKLReal_pos hl hk hp0 hp1 hne]
private lemma hasDerivAt_nbSignedG {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) {p₀ : ℝ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hne : p₀ ≠ l / ((k : ℝ) + l)) :
    HasDerivAt (nbSignedG l k)
      (((k : ℝ) + l) * (p₀ - l / ((k : ℝ) + l)) /
        (p₀ * (1 - p₀) * nbSignedG l k p₀)) p₀ := by
  have hD_pos : 0 < 2 * nbKLReal l k p₀ := mul_pos (by norm_num) (nbKLReal_pos hl hk hp0 hp1 hne)
  have hsqrt_deriv :=
    hasDerivAt_sqrt_of_pos ((hasDerivAt_nbKLReal hl hk hp0 hp1).const_mul 2) hD_pos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hsqrt_deriv.neg.congr_of_eventuallyEq (by
      filter_upwards [eventually_lt_nhds hlt] with x hx
      dsimp only [nbSignedG]; exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim) |>.congr_deriv ?_
    dsimp only [nbSignedG]; rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne', (Real.sqrt_pos.mpr hD_pos).ne']
  · refine hsqrt_deriv.congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds hgt] with x hx
      dsimp only [nbSignedG]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx.le h).elim)
      |>.congr_deriv ?_
    dsimp only [nbSignedG]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim]
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne', (Real.sqrt_pos.mpr hD_pos).ne']
private noncomputable def nbQ (l : ℝ) (k : ℕ) (p₀ : ℝ) : ℝ :=
  let n : ℝ := (k : ℝ) + l; let pHat : ℝ := l / n
  if p₀ = pHat then Real.sqrt (l / (n * (k : ℝ)))
  else (p₀ - pHat) / ((1 - p₀) * nbSignedG l k p₀)
private lemma tendsto_nbQ_nhdsNE_pHat {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (nbQ l k) (𝓝[≠] (l / ((k : ℝ) + l)))
      (𝓝 (Real.sqrt (l / (((k : ℝ) + l) * (k : ℝ))))) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn : 0 < (k : ℝ) + l := by positivity
  set n := (k : ℝ) + l; set pHat := l / n
  have hpHat0 : 0 < pHat := div_pos hl hn
  have hpHat1 : pHat < 1 := (div_lt_one hn).mpr (by linarith)
  set r := min pHat (1 - pHat); have hr : 0 < r := lt_min hpHat0 (sub_pos.mpr hpHat1)
  have hball : Metric.ball pHat r ⊆ Ioo 0 1 := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    exact ⟨by linarith [min_le_left pHat (1 - pHat)], by linarith [min_le_right pHat (1 - pHat)]⟩
  have hden_ne : pHat * (1 - pHat) ≠ 0 := (mul_pos hpHat0 (sub_pos.mpr hpHat1)).ne'
  have hD'' : HasDerivAt (fun x ↦ n * (x - pHat) / (x * (1 - x)))
      (n / (pHat * (1 - pHat))) pHat := by
    have hnum : HasDerivAt (fun x ↦ n * (x - pHat)) n pHat := by
      simpa using ((hasDerivAt_id' pHat).sub_const pHat).const_mul n
    have hden : HasDerivAt (fun x ↦ x * (1 - x)) (1 * (1 - pHat) + pHat * (-1)) pHat :=
      (hasDerivAt_id' pHat).mul ((hasDerivAt_id' pHat).const_sub 1)
    refine (hnum.div hden hden_ne).congr_deriv ?_
    simp only [sub_self, mul_zero, zero_mul, sub_zero]; field_simp [hden_ne]
  have hratio := tendsto_sqrt_ratio_of_hasDerivAt_twice hr (nbKLReal_self hl k) (by simp)
    (fun x hx ↦ hasDerivAt_nbKLReal hl hk (hball hx).1 (hball hx).2) hD''
    (div_pos hn (mul_pos hpHat0 (sub_pos.mpr hpHat1)))
  have hinv_tend : Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (𝓝[≠] pHat) (𝓝 (1 - pHat)⁻¹) := by
    have h2 : Tendsto (fun x : ℝ ↦ x) (𝓝[≠] pHat) (𝓝 pHat) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (a := pHat) (s := {pHat}ᶜ))
    exact (by convert (tendsto_const_nhds (x := (1 : ℝ))).sub h2 using 1 :
      Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[≠] pHat) (𝓝 (1 - pHat))).inv₀ (sub_pos.mpr hpHat1).ne'
  have hval : (1 - pHat)⁻¹ * Real.sqrt ((n / (pHat * (1 - pHat)))⁻¹) =
      Real.sqrt (l / (n * (k : ℝ))) := by
    have h1pHat_eq : 1 - pHat = (k : ℝ) / n := by dsimp [pHat, n]; field_simp [hn.ne']; ring
    rw [← Real.sqrt_sq (inv_nonneg.mpr (sub_pos.mpr hpHat1).le), ← Real.sqrt_mul (sq_nonneg _) _]
    congr 1; rw [h1pHat_eq]; dsimp [pHat]; field_simp [hn.ne', hk_pos.ne', hl.ne']
  have hdiv_tend := hinv_tend.mul hratio; rw [hval] at hdiv_tend; refine hdiv_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx; rw [mem_compl_singleton_iff] at hx
  have hq : nbQ l k x = (x - pHat) / ((1 - x) * nbSignedG l k x) := by
    dsimp only [nbQ]; exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim
  rw [hq]; unfold nbSignedG; dsimp only [pHat, n]
  rw [add_comm (k : ℝ) l]; field_simp [hx, (sub_pos.mpr hpHat1).ne', hn.ne']
private lemma continuousOn_nbQ {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (nbQ l k) (Ioo 0 1) := by
  have hn : 0 < (k : ℝ) + l := by positivity
  set pHat := l / ((k : ℝ) + l)
  intro p₀ hp₀; suffices ContinuousAt (nbQ l k) p₀ from this.continuousWithinAt
  by_cases hne : p₀ = pHat
  · subst hne; rw [continuousAt_iff_punctured_nhds]
    dsimp only [nbQ]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact tendsto_nbQ_nhdsNE_pHat hl hk
  · refine ((continuousAt_id.sub (continuousAt_const (y := pHat))).div
      (((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id).mul
        (hasDerivAt_nbSignedG hl hk hp₀.1 hp₀.2 hne).continuousAt)
      (mul_ne_zero (sub_pos.mpr hp₀.2).ne'
        (nbSignedG_ne_zero hl hk hp₀.1 hp₀.2 hne))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hne] with x hx
    dsimp only [nbQ]; exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim
private lemma strictMonoOn_nbQ {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (nbQ l k) (Ioo 0 1) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn : 0 < (k : ℝ) + l := by positivity
  set n := (k : ℝ) + l; set pHat := l / n
  have hpHat0 : 0 < pHat := div_pos hl hn
  have hpHat1 : pHat < 1 := (div_lt_one hn).mpr (by linarith)
  have hnpHat : pHat * n = l := by dsimp [pHat]; field_simp [hn.ne']
  set B : ℝ → ℝ := fun p₀ ↦ (2 * nbKLReal l k p₀ / n) * (1 - pHat) - (p₀ - pHat) ^ 2 / p₀
  have hB_self : B pHat = 0 := by dsimp [B]; rw [nbKLReal_self hl k]; ring
  have hB_deriv : ∀ p₀ ∈ Ioo 0 1,
      HasDerivAt B ((p₀ - pHat) ^ 2 * (1 + p₀) / (p₀ ^ 2 * (1 - p₀))) p₀ := by
    intro p₀ hp₀
    have hd1 := (((hasDerivAt_nbKLReal hl hk hp₀.1 hp₀.2).const_mul 2).div_const n).mul_const
      (1 - pHat)
    have hd2 : HasDerivAt (fun x ↦ (x - pHat) ^ 2 / x)
        ((2 * (p₀ - pHat) * p₀ - (p₀ - pHat) ^ 2 * 1) / p₀ ^ 2) p₀ :=
      (((hasDerivAt_id' p₀).sub_const pHat).pow 2 |>.congr_deriv (by ring)).div
        (hasDerivAt_id' p₀) hp₀.1.ne'
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hn.ne', hp₀.1.ne', (sub_pos.mpr hp₀.2).ne']
    rw [show (k : ℝ) = n - l by dsimp [n]; ring, ← hnpHat]; ring
  have hB_cont : ContinuousOn B (Ioo 0 1) :=
    fun x hx ↦ (hB_deriv x hx).continuousAt.continuousWithinAt
  have hB_neg : ∀ p₀ ∈ Ioo 0 pHat, B p₀ < 0 := fun p₀ hp₀ ↦ by
    have h := strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 pHat)
      (hB_cont.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt (a := x) (b := pHat) (c := 1) hx.2 hpHat1⟩)
      (fun x hx ↦ by
        rw [interior_Ioc] at hx
        exact ⟨_, hB_deriv x ⟨hx.1, hx.2.trans hpHat1⟩,
          div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)) (by linarith [hx.1]))
            (mul_pos (sq_pos_of_ne_zero hx.1.ne') (sub_pos.mpr (hx.2.trans hpHat1)))⟩)
      ⟨hp₀.1, hp₀.2.le⟩ ⟨hpHat0, le_rfl⟩ hp₀.2
    rwa [hB_self] at h
  have hB_pos : ∀ p₀ ∈ Ioo pHat 1, 0 < B p₀ := fun p₀ hp₀ ↦ by
    have h := strictMonoOn_of_deriv_pos (convex_Ico pHat 1)
      (hB_cont.mono fun x hx ↦ ⟨hpHat0.trans_le hx.1, hx.2⟩) (fun x hx ↦ by
        rw [interior_Ico] at hx; rw [(hB_deriv x ⟨hpHat0.trans hx.1, hx.2⟩).deriv]
        exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.1.ne'))
            (by linarith [hpHat0.trans hx.1]))
          (mul_pos (sq_pos_of_ne_zero (hpHat0.trans hx.1).ne') (sub_pos.mpr hx.2)))
      ⟨le_rfl, hpHat1⟩ ⟨hp₀.1.le, hp₀.2⟩ hp₀.1
    rwa [hB_self] at h
  have hQ_deriv : ∀ p₀ ∈ Ioo 0 1, p₀ ≠ pHat →
      HasDerivAt (nbQ l k) (n / ((1 - p₀) ^ 2 * (nbSignedG l k p₀) ^ 3) * B p₀) p₀ := by
    intro p₀ hp₀ hne
    have hG_ne := nbSignedG_ne_zero hl hk hp₀.1 hp₀.2 hne
    have h1p0 : 1 - p₀ ≠ 0 := (sub_pos.mpr hp₀.2).ne'
    refine (((hasDerivAt_id' p₀).sub_const pHat).div
      (((hasDerivAt_id' p₀).const_sub 1).mul (hasDerivAt_nbSignedG hl hk hp₀.1 hp₀.2 hne))
      (mul_ne_zero h1p0 hG_ne)).congr_of_eventuallyEq (by
        filter_upwards [eventually_ne_nhds hne] with x hx
        dsimp only [nbQ]; exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim) |>.congr_deriv ?_
    dsimp [B]; field_simp [h1p0, hG_ne, hp₀.1.ne', hn.ne']
    rw [show p₀ * ((k : ℝ) + l) - l = (p₀ - pHat) * n by
      change p₀ * n - l = _; rw [sub_mul, hnpHat], nbSignedG_sq hl hk hp₀.1 hp₀.2]; ring
  have hcont_Q := continuousOn_nbQ hl hk
  have hmono_left := strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 pHat)
    (hcont_Q.mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt (a := x) (b := pHat) (c := 1) hx.2 hpHat1⟩)
    fun x hx ↦ by
      rw [interior_Ioc] at hx; refine ⟨_, hQ_deriv x ⟨hx.1, hx.2.trans hpHat1⟩ hx.2.ne, ?_⟩
      have hG_neg : nbSignedG l k x < 0 := by
        dsimp only [nbSignedG]; rw [ite_eq_left_iff.mpr fun h ↦ (h hx.2).elim]
        exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num)
          (nbKLReal_pos hl hk hx.1 (hx.2.trans hpHat1) hx.2.ne)))
      exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hn
        (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_pos.mpr (hx.2.trans hpHat1)).ne')
          (cube_neg_of_neg hG_neg))) (hB_neg x hx)
  have hmono_right := strictMonoOn_of_deriv_pos (convex_Ico pHat 1)
    (hcont_Q.mono fun x hx ↦ ⟨hpHat0.trans_le hx.1, hx.2⟩) fun x hx ↦ by
      rw [interior_Ico] at hx; rw [(hQ_deriv x ⟨hpHat0.trans hx.1, hx.2⟩ hx.1.ne').deriv]
      have hG_pos : 0 < nbSignedG l k x := by
        dsimp only [nbSignedG]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx.1.le h).elim]
        exact Real.sqrt_pos.mpr (mul_pos (by norm_num)
          (nbKLReal_pos hl hk (hpHat0.trans hx.1) hx.2 hx.1.ne'))
      exact mul_pos (div_pos hn (mul_pos (sq_pos_of_ne_zero (sub_pos.mpr hx.2).ne')
        (pow_pos hG_pos 3))) (hB_pos x hx)
  intro x hx y hy hxy
  by_cases hxp : x ≤ pHat
  · by_cases hyp : y ≤ pHat
    · exact hmono_left ⟨hx.1, hxp⟩ ⟨hy.1, hyp⟩ hxy
    · push Not at hyp
      exact lt_of_le_of_lt (hmono_left.monotoneOn ⟨hx.1, hxp⟩ ⟨hpHat0, le_rfl⟩ hxp)
        (hmono_right ⟨le_rfl, hpHat1⟩ ⟨hyp.le, hy.2⟩ hyp)
  · push Not at hxp; exact hmono_right ⟨hxp.le, hx.2⟩ ⟨(hxp.trans hxy).le, hy.2⟩ hxy
private lemma tendsto_nbQ_nhdsGT_zero {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (nbQ l k) (𝓝[>] 0) (𝓝 0) := by
  have hn : 0 < (k : ℝ) + l := by positivity
  set n := (k : ℝ) + l; set pHat := l / n
  have hpHat0 : 0 < pHat := div_pos hl hn
  have hpHat1 : pHat < 1 :=
    (div_lt_one hn).mpr (by have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; linarith)
  have h1pHat : 0 < 1 - pHat := sub_pos.mpr hpHat1
  have hid0 : Tendsto (fun p₀ : ℝ ↦ p₀) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  have h1sub_nhds : Tendsto (fun p₀ : ℝ ↦ 1 - p₀) (𝓝[>] 0) (𝓝 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub hid0 using 1; norm_num
  have hlog1 : Tendsto (fun p₀ ↦ pHat * Real.log (pHat / p₀)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hpHat0
      (Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop hpHat0 tendsto_inv_nhdsGT_zero))
  have hlog2 : Tendsto (fun p₀ ↦ (1 - pHat) * Real.log ((1 - pHat) / (1 - p₀)))
      (𝓝[>] 0) (𝓝 ((1 - pHat) * Real.log (1 - pHat))) := by
    have h1 : Tendsto (fun p₀ : ℝ ↦ (1 - pHat) / (1 - p₀)) (𝓝[>] 0) (𝓝 (1 - pHat)) := by
      convert (tendsto_const_nhds (x := 1 - pHat)).div h1sub_nhds one_ne_zero using 2
      exact (div_one _).symm
    exact ((Real.continuousAt_log h1pHat.ne').tendsto.comp h1).const_mul (1 - pHat)
  have hG_bot : Tendsto (nbSignedG l k) (𝓝[>] 0) atBot :=
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (Tendsto.const_mul_atTop hn (hlog1.atTop_add hlog2))))).congr' (by
          filter_upwards [Ioo_mem_nhdsGT hpHat0] with p₀ hp₀
          dsimp only [nbSignedG]; exact (ite_eq_left_iff.mpr fun h ↦ (h hp₀.2).elim).symm)
  have hnum : Tendsto (fun p₀ : ℝ ↦ p₀ - pHat) (𝓝[>] 0) (𝓝 (-pHat)) := by
    convert hid0.sub (tendsto_const_nhds (x := pHat)) using 1; ring_nf
  refine (hnum.div_atBot (h1sub_nhds.pos_mul_atBot zero_lt_one hG_bot)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hpHat0] with p₀ hp₀
  dsimp only [nbQ]; exact (ite_eq_right_iff.mpr fun h ↦ (hp₀.2.ne h).elim).symm
private lemma tendsto_nbQ_nhdsLT_one {l : ℝ} (hl : 0 < l) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (nbQ l k) (𝓝[<] 1) atTop := by
  have hn : 0 < (k : ℝ) + l := by positivity
  set n := (k : ℝ) + l; set pHat := l / n
  have hpHat0 : 0 < pHat := div_pos hl hn
  have hpHat1 : pHat < 1 :=
    (div_lt_one hn).mpr (by have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; linarith)
  have h1pHat : 0 < 1 - pHat := sub_pos.mpr hpHat1
  have hid1 : Tendsto (fun p₀ : ℝ ↦ p₀) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))
  have h1sub_nhds : Tendsto (fun p₀ : ℝ ↦ 1 - p₀) (𝓝[<] 1) (𝓝 0) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub hid1 using 1; ring_nf
  have h1sub : Tendsto (fun p₀ : ℝ ↦ 1 - p₀) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h1sub_nhds, by
      filter_upwards [self_mem_nhdsWithin] with p₀ hp₀; rw [mem_Iio] at hp₀; rw [mem_Ioi]; linarith⟩
  have hsq_tend : Tendsto (fun p₀ ↦ (1 - p₀) ^ 2 * (2 * nbKLReal l k p₀)) (𝓝[<] 1) (𝓝 0) := by
    have ht1 : Tendsto (fun p₀ : ℝ ↦ (1 - p₀) ^ 2 * (pHat * Real.log (pHat / p₀)))
        (𝓝[<] 1) (𝓝 0) := by
      have hdiv : Tendsto (fun p₀ : ℝ ↦ pHat / p₀) (𝓝[<] 1) (𝓝 pHat) := by
        convert (tendsto_const_nhds (x := pHat)).div hid1 one_ne_zero using 2
        exact (div_one _).symm
      simpa using (h1sub_nhds.pow 2).mul
        (((Real.continuousAt_log hpHat0.ne').tendsto.comp hdiv).const_mul pHat)
    have ht2 : Tendsto (fun p₀ : ℝ ↦ (1 - p₀) ^ 2 *
        ((1 - pHat) * Real.log ((1 - pHat) / (1 - p₀)))) (𝓝[<] 1) (𝓝 0) := by
      have hnegLog : Tendsto (fun u : ℝ ↦ -u * Real.log u) (𝓝[>] 0) (𝓝 0) :=
        ((by simpa using Real.continuous_negMulLog.tendsto 0 : Tendsto Real.negMulLog (𝓝 0) (𝓝 0)
          ).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).congr' (by
            filter_upwards with u; simp [Real.negMulLog])
      have ha : Tendsto (fun p₀ : ℝ ↦ (1 - pHat) * (1 - p₀) *
          (-(1 - p₀) * Real.log (1 - p₀))) (𝓝[<] 1) (𝓝 0) := by
        have hm := (h1sub_nhds.const_mul (1 - pHat)).mul (hnegLog.comp h1sub)
        rwa [mul_zero] at hm
      have hb : Tendsto (fun p₀ : ℝ ↦ (1 - pHat) * Real.log (1 - pHat) * (1 - p₀) ^ 2)
          (𝓝[<] 1) (𝓝 0) := by
        simpa using (h1sub_nhds.pow 2).const_mul ((1 - pHat) * Real.log (1 - pHat))
      have hab := ha.add hb; rw [add_zero] at hab; refine hab.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin.mono fun p₀ hp₀ ↦
        sub_pos.mpr (mem_Iio.mp hp₀)] with p₀ hp₀
      rw [Real.log_div h1pHat.ne' hp₀.ne']; ring
    have hsum := (ht1.add ht2).const_mul (2 * n); rw [add_zero, mul_zero] at hsum
    refine hsum.congr' ?_; filter_upwards with p₀; dsimp [nbKLReal]; ring
  have hden_tend : Tendsto (fun p₀ ↦ (1 - p₀) * nbSignedG l k p₀) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine (tendsto_sqrt_zero_of_tendsto_zero hsq_tend).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hpHat1] with p₀ hp₀
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hp₀.2])]
      dsimp [nbSignedG]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hp₀.1.le h).elim]
    · filter_upwards [Ioo_mem_nhdsLT hpHat1] with p₀ hp₀
      have hG : 0 < nbSignedG l k p₀ := by
        dsimp only [nbSignedG]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hp₀.1.le h).elim]
        exact Real.sqrt_pos.mpr (mul_pos (by norm_num)
          (nbKLReal_pos hl hk (hpHat0.trans hp₀.1) hp₀.2 hp₀.1.ne'))
      exact mul_pos (by linarith [hp₀.2]) hG
  have hnum_tend : Tendsto (fun p₀ : ℝ ↦ p₀ - pHat) (𝓝[<] 1) (𝓝 (1 - pHat)) := by
    convert hid1.sub (tendsto_const_nhds (x := pHat)) using 1
  have hquot : Tendsto (fun p₀ ↦ (p₀ - pHat) / ((1 - p₀) * nbSignedG l k p₀))
      (𝓝[<] 1) atTop := by
    simpa [div_eq_mul_inv] using hnum_tend.pos_mul_atTop h1pHat
      (tendsto_inv_nhdsGT_zero.comp hden_tend)
  refine hquot.congr' ?_; filter_upwards [Ioo_mem_nhdsLT hpHat1] with p₀ hp₀
  dsimp only [nbQ]; exact (ite_eq_right_iff.mpr fun h ↦ (hp₀.1.ne' h).elim).symm
private lemma Phi_negBinSignedLogLik_zero_lt {l μ : ℝ} (hl : 1 ≤ l) (hμ : 0 < μ) :
    Phi (negBinSignedLogLik l (l / (l + μ)) 0) <
      (TauCeti.Probability.negativeBinomialMeasure l (l / (l + μ))).real (Iic 0) := by
  have hl_pos : 0 < l := by linarith
  set f : ℝ → ℝ := fun m ↦
    (TauCeti.Probability.negativeBinomialMeasure l (l / (l + m))).real (Iic 0) -
      Phi (negBinSignedLogLik l (l / (l + m)) 0)
  have hf_eq : ∀ m > 0, f m = (l / (l + m)) ^ l -
      Phi (-Real.sqrt (2 * l * Real.log (1 + m / l))) := by
    intro m hm; dsimp [f]
    have hp0 : 0 < l / (l + m) := div_pos hl_pos (add_pos hl_pos hm)
    have hp1 : l / (l + m) ≤ 1 := (div_le_one (add_pos hl_pos hm)).mpr (by linarith)
    rw [show (Iic (0 : ℕ) : Set ℕ) = {0} by ext j; simp,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton hl_pos.le hp0 hp1 0,
      TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hl_pos.ne' 0]
    simp only [CharP.cast_eq_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
      div_self (Real.Gamma_pos_of_pos hl_pos).ne', pow_zero, mul_one]
    congr 2; rw [negBinSignedLogLik_eq_nbSignedG hl_pos hm 0]; dsimp [nbSignedG, nbKLReal]
    have hlt : l / (l + m) < l / ((0 : ℕ) + l) := by
      simpa using div_lt_div_of_pos_left hl_pos hl_pos (by linarith)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]; congr 2
    simp only [CharP.cast_eq_zero, zero_add, div_self hl_pos.ne', sub_self, zero_mul, add_zero,
      one_div, one_mul, inv_div]
    rw [← show (l + m) / l = 1 + m / l by field_simp [hl_pos.ne']]; ring
  set R : ℝ → ℝ := fun m ↦ (Real.sqrt (2 * l * Real.log (1 + m / l)))⁻¹
  have hlog_pos : ∀ m > 0, 0 < Real.log (1 + m / l) := fun m hm ↦
    Real.log_pos (by have : 0 < m / l := div_pos hm hl_pos; linarith)
  have hR_cont : ContinuousOn R (Ioi 0) := fun m hm ↦ by
    have h1 : ContinuousAt (fun t : ℝ ↦ 1 + t / l) m :=
      continuousAt_const.add (continuousAt_id.div_const l)
    have h2 : ContinuousAt (fun t : ℝ ↦ 2 * l * Real.log (1 + t / l)) m :=
      ((Real.continuousAt_log (by linarith [div_pos hm hl_pos])).comp h1).const_mul (2 * l)
    exact ((Real.continuous_sqrt.continuousAt.comp h2).inv₀
      (Real.sqrt_pos.mpr (mul_pos (by positivity) (hlog_pos m hm))).ne').continuousWithinAt
  have hR_anti : StrictAntiOn R (Ioi 0) := fun x hx y hy hxy ↦
    inv_strictAnti₀ (Real.sqrt_pos.mpr (mul_pos (by positivity) (hlog_pos x hx)))
      (Real.sqrt_lt_sqrt (mul_nonneg (by positivity) (hlog_pos x hx).le)
        (mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith [div_pos hx hl_pos])
          (by linarith [div_lt_div_of_pos_right hxy hl_pos])) (by positivity)))
  have h1_tend : Tendsto (fun m : ℝ ↦ 1 + m / l) (𝓝[>] 0) (𝓝 1) := by
    have hdiv : Tendsto (fun m : ℝ ↦ m / l) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).div_const l
    convert (tendsto_const_nhds (x := (1 : ℝ))).add hdiv using 1; ring_nf
  have hlog0 : Tendsto (fun m : ℝ ↦ 2 * l * Real.log (1 + m / l)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1_tend).const_mul (2 * l)
  have hlog_top : Tendsto (fun m : ℝ ↦ 2 * l * Real.log (1 + m / l)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_div_const hl_pos)))
  have hR_tend0 : Tendsto R (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_sqrt_zero_of_tendsto_zero hlog0, by
        filter_upwards [self_mem_nhdsWithin] with m hm
        exact Real.sqrt_pos.mpr (mul_pos (by positivity) (hlog_pos m hm))⟩)
  have hR_tendTop : Tendsto R atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlog_top)
  rcases exists_root_of_strictAntiOn_Ioi hR_cont hR_anti hR_tend0 hR_tendTop
    (Real.sqrt_pos.mpr tau_pos) with ⟨u_star, hu_star, hR_gt, hR_lt⟩
  have hf_deriv : ∀ m > 0, HasDerivAt f
      (phi (-Real.sqrt (2 * l * Real.log (1 + m / l))) * (l / (l + m)) *
        (R m - Real.sqrt tau)) m := by
    intro m hm
    have hlm_pos : 0 < l + m := add_pos hl_pos hm
    have hp_pos : 0 < l / (l + m) := div_pos hl_pos hlm_pos
    have hd1 : HasDerivAt (fun t ↦ (l / (l + t)) ^ l)
        (-((l / (l + m)) ^ l * (l / (l + m)))) m := by
      have hp_d : HasDerivAt (fun t ↦ l / (l + t)) (-l / (l + m) ^ 2) m := by
        simpa [div_eq_mul_inv] using
          (((hasDerivAt_id' m).const_add l).inv hlm_pos.ne').const_mul l
      refine (hp_d.rpow_const (Or.inl hp_pos.ne')).congr_deriv ?_
      have hrp : (l / (l + m)) ^ (l - 1) * (l / (l + m)) ^ (2 : ℝ) =
          (l / (l + m)) ^ l * (l / (l + m)) := by
        rw [← Real.rpow_add hp_pos, show l - 1 + 2 = l + 1 by ring,
          Real.rpow_add hp_pos, Real.rpow_one]
      rw [show (-l / (l + m) ^ 2) * l * (l / (l + m)) ^ (l - 1) =
        -((l / (l + m)) ^ (l - 1) * (l / (l + m)) ^ (2 : ℝ)) by
        rw [Real.rpow_two, div_pow]; ring, hrp]
    have hD_pos : 0 < 2 * l * Real.log (1 + m / l) := mul_pos (by positivity) (hlog_pos m hm)
    have hD_d : HasDerivAt (fun t ↦ 2 * l * Real.log (1 + t / l)) (2 * (l / (l + m))) m := by
      refine (((((hasDerivAt_id' m).div_const l).const_add 1).log
        (by linarith [div_pos hm hl_pos])).const_mul (2 * l)).congr_deriv ?_
      field_simp [hl_pos.ne', hlm_pos.ne']
    refine (hd1.sub ((hasDerivAt_Phi _).comp m
      (hasDerivAt_sqrt_of_pos hD_d hD_pos).neg)).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hm] with t ht using hf_eq t ht) |>.congr_deriv ?_
    have hphi_eq : phi (-Real.sqrt (2 * l * Real.log (1 + m / l))) * Real.sqrt tau =
        (l / (l + m)) ^ l := by
      rw [phi_def, neg_sq, Real.sq_sqrt hD_pos.le,
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr tau_pos).ne',
        show -(2 * l * Real.log (1 + m / l)) / 2 = l * Real.log (l / (l + m)) by
          rw [show 1 + m / l = (l + m) / l by field_simp [hl_pos.ne'],
            ← neg_neg (Real.log ((l + m) / l)), ← Real.log_inv, inv_div]; ring,
        mul_comm l, Real.exp_mul, Real.exp_log hp_pos]
    dsimp [R]; rw [← hphi_eq]; field_simp [(Real.sqrt_pos.mpr hD_pos).ne']; ring
  have hf_tend0 : Tendsto f (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hsub : Tendsto (fun m : ℝ ↦ (l / (l + m)) ^ l -
        Phi (-Real.sqrt (2 * l * Real.log (1 + m / l)))) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      convert (tendsto_rpow_div_add_nhdsGT_zero hl_pos).sub
        (Phi_zero ▸ (hasDerivAt_Phi 0).continuousAt.tendsto.comp
          (tendsto_neg_sqrt_zero_of_tendsto_zero hlog0)) using 2
      · dsimp only [Function.comp_apply]
      · norm_num
    exact hsub.congr' (by filter_upwards [self_mem_nhdsWithin] with m hm using (hf_eq m hm).symm)
  have hf_tendTop : Tendsto f atTop (𝓝 0) := by
    have hsub := (tendsto_rpow_div_add_atTop hl_pos).sub
      ((ProbabilityTheory.tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp
        (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp hlog_top)))
    rw [sub_zero] at hsub
    exact hsub.congr' (by filter_upwards [eventually_gt_atTop 0] with m hm using (hf_eq m hm).symm)
  have hpos_all := pos_of_unimodal_Ioi (u_exc := -1) hu_star
    (fun m hm ↦ (hf_deriv m hm).continuousAt.continuousWithinAt)
    (fun m hm _ ↦ ⟨_, hf_deriv m hm.1, mul_pos (mul_pos (phi_pos _)
      (div_pos hl_pos (add_pos hl_pos hm.1))) (sub_pos.mpr (hR_gt m hm))⟩)
    (fun m hm _ ↦ ⟨_, hf_deriv m (hu_star.trans hm), mul_neg_of_pos_of_neg
      (mul_pos (phi_pos _) (div_pos hl_pos (add_pos hl_pos (hu_star.trans hm))))
      (sub_neg.mpr (hR_lt m hm))⟩)
    hf_tend0 (by norm_num) hf_tendTop le_rfl
  exact sub_pos.mp (hpos_all μ hμ)
private lemma Phi_negBinSignedLogLik_succ_lt {l μ : ℝ} (hl : 1 ≤ l) (hμ : 0 < μ) {k : ℕ}
    (hk : 1 ≤ k) :
    Phi (negBinSignedLogLik l (l / (l + μ)) k) <
      (TauCeti.Probability.negativeBinomialMeasure l (l / (l + μ))).real (Iic k) := by
  have hl_pos : 0 < l := by linarith
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn : 0 < (k : ℝ) + l := by positivity
  set n := (k : ℝ) + l; set pHat := l / n
  have hpHat0 : 0 < pHat := div_pos hl_pos hn
  have hpHat1 : pHat < 1 := (div_lt_one hn).mpr (by linarith)
  have h1pHat0 : 0 < 1 - pHat := sub_pos.mpr hpHat1
  set f : ℝ → ℝ := fun m ↦
    (TauCeti.Probability.negativeBinomialMeasure l (l / (l + m))).real (Iic k) -
      Phi (negBinSignedLogLik l (l / (l + m)) k)
  set R : ℝ → ℝ := fun m ↦ nbQ l k (l / (l + m)) / pHat
  have hp_map : ∀ m > 0, l / (l + m) ∈ Ioo (0 : ℝ) 1 := fun m hm ↦
    ⟨div_pos hl_pos (add_pos hl_pos hm), (div_lt_one (add_pos hl_pos hm)).mpr (by linarith)⟩
  have hp_anti : StrictAntiOn (fun m : ℝ ↦ l / (l + m)) (Ioi 0) := fun x hx y hy hxy ↦
    div_lt_div_of_pos_left hl_pos (add_pos hl_pos hx) (by linarith)
  have hp_cont : ContinuousOn (fun m : ℝ ↦ l / (l + m)) (Ioi 0) := fun m hm ↦
    (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (add_pos hl_pos hm).ne').continuousWithinAt
  have hp_tend0 : Tendsto (fun m : ℝ ↦ l / (l + m)) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_div_add_nhdsGT_zero hl_pos, by
      filter_upwards [self_mem_nhdsWithin] with m hm; exact (hp_map m hm).2⟩
  have hp_tendTop : Tendsto (fun m : ℝ ↦ l / (l + m)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_div_add_atTop, by
      filter_upwards [eventually_gt_atTop 0] with m hm; exact (hp_map m hm).1⟩
  have hR_cont : ContinuousOn R (Ioi 0) :=
    ((continuousOn_nbQ hl_pos hk).comp hp_cont hp_map).div_const pHat
  have hR_anti : StrictAntiOn R (Ioi 0) := fun x hx y hy hxy ↦
    div_lt_div_of_pos_right
      ((strictMonoOn_nbQ hl_pos hk) (hp_map y hy) (hp_map x hx) (hp_anti hx hy hxy)) hpHat0
  have hR_tend0 : Tendsto R (𝓝[>] 0) atTop :=
    ((tendsto_nbQ_nhdsLT_one hl_pos hk).comp hp_tend0).atTop_div_const hpHat0
  have hR_tendTop : Tendsto R atTop (𝓝 0) := by
    simpa using ((tendsto_nbQ_nhdsGT_zero hl_pos hk).comp hp_tendTop).div_const pHat
  set cGamma := Real.Gamma ((k : ℝ) + (l + 1)) / ((k.factorial : ℝ) * Real.Gamma (l + 1))
  set E₀ := Real.exp (l * Real.log pHat + (k : ℝ) * Real.log (1 - pHat))
  set C := cGamma * E₀ * Real.sqrt tau
  have hC_pos : 0 < C := mul_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Real.Gamma_pos_of_pos (by linarith))))
    (Real.exp_pos _)) (Real.sqrt_pos.mpr tau_pos)
  rcases exists_root_of_strictAntiOn_Ioi hR_cont hR_anti hR_tend0 hR_tendTop hC_pos with
    ⟨u_star, hu_star, hR_gt, hR_lt⟩
  have hnpHat : n * pHat = l := by dsimp [pHat]; field_simp [hn.ne']
  have hn1pHat : n * (1 - pHat) = (k : ℝ) := by dsimp [pHat, n]; field_simp [hn.ne']; ring
  have hf_deriv : ∀ m > 0, m ≠ (k : ℝ) →
      HasDerivAt f (phi (nbSignedG l k (l / (l + m))) * (l / (l + m)) * (R m - C)) m := by
    intro m hm hmk
    have hlm_pos : 0 < l + m := add_pos hl_pos hm
    have hp0 : 0 < l / (l + m) := (hp_map m hm).1; have hp1 : l / (l + m) < 1 := (hp_map m hm).2
    have hne_p : l / (l + m) ≠ pHat := by
      intro heq; dsimp [pHat, n] at heq; rw [div_eq_div_iff hlm_pos.ne' hn.ne'] at heq
      apply hmk; nlinarith
    have hp_d : HasDerivAt (fun t ↦ l / (l + t)) (-l / (l + m) ^ 2) m := by
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_id' m).const_add l).inv hlm_pos.ne').const_mul l
    refine ((hasDerivAt_negativeBinomialMeasure_real_Iic_mean hl_pos hm k).sub
      ((hasDerivAt_Phi _).comp m ((hasDerivAt_nbSignedG hl_pos hk hp0 hp1 hne_p).comp m
        hp_d))).congr_of_eventuallyEq (by
          filter_upwards [eventually_gt_nhds hm] with t ht
          dsimp [f]; rw [negBinSignedLogLik_eq_nbSignedG hl_pos ht k]) |>.congr_deriv ?_
    set p₀ := l / (l + m); have h1p0 : 0 < 1 - p₀ := sub_pos.mpr hp1
    have hG_ne := nbSignedG_ne_zero hl_pos hk hp0 hp1 hne_p
    have hw_eq : TauCeti.Probability.negativeBinomialWeightReal (l + 1) p₀ k =
        C * phi (nbSignedG l k p₀) * p₀ := by
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma (by linarith), phi_def,
        nbSignedG_sq hl_pos hk hp0 hp1]
      change cGamma * p₀ ^ (l + 1) * (1 - p₀) ^ k = _
      rw [Real.rpow_add hp0, Real.rpow_one]
      have hpow_exp : p₀ ^ l * (1 - p₀) ^ k =
          E₀ * Real.exp (-(2 * nbKLReal l k p₀) / 2) := by
        rw [← Real.rpow_natCast (1 - p₀) k, Real.rpow_def_of_pos hp0,
          Real.rpow_def_of_pos h1p0, ← Real.exp_add]
        dsimp [E₀, nbKLReal]; rw [← Real.exp_add]; congr 1
        rw [Real.log_div hpHat0.ne' hp0.ne', Real.log_div h1pHat0.ne' h1p0.ne',
          show l * Real.log pHat + (k : ℝ) * Real.log (1 - pHat) +
            -(2 * (n * (pHat * (Real.log pHat - Real.log p₀) +
              (1 - pHat) * (Real.log (1 - pHat) - Real.log (1 - p₀))))) / 2 =
            l * Real.log pHat + (k : ℝ) * Real.log (1 - pHat) -
              (n * pHat * (Real.log pHat - Real.log p₀) +
                n * (1 - pHat) * (Real.log (1 - pHat) - Real.log (1 - p₀))) by ring,
          hnpHat, hn1pHat]; ring
      calc cGamma * (p₀ ^ l * p₀) * (1 - p₀) ^ k
          = cGamma * (E₀ * Real.exp (-(2 * nbKLReal l k p₀) / 2)) * p₀ := by
              rw [← hpow_exp]; ring
        _ = C * (Real.exp (-(2 * nbKLReal l k p₀) / 2) / Real.sqrt tau) * p₀ := by
              dsimp [C]; field_simp [(Real.sqrt_pos.mpr tau_pos).ne']
    have hR_eq : R m = (p₀ - pHat) / (pHat * (1 - p₀) * nbSignedG l k p₀) := by
      dsimp only [R, nbQ]; rw [ite_eq_right_iff.mpr fun h ↦ (hne_p h).elim]
      change (p₀ - pHat) / ((1 - p₀) * nbSignedG l k p₀) / pHat = _
      rw [div_div, mul_comm ((1 - p₀) * nbSignedG l k p₀) pHat, mul_assoc pHat]
    have hderiv_phi : (n * (p₀ - pHat) / (p₀ * (1 - p₀) * nbSignedG l k p₀)) *
        (-l / (l + m) ^ 2) = -p₀ * R m := by
      rw [hR_eq, show -l / (l + m) ^ 2 = -(p₀ ^ 2 / l) by
        dsimp [p₀]; field_simp [hl_pos.ne', hlm_pos.ne']]
      field_simp [hp0.ne', h1p0.ne', hG_ne, hl_pos.ne', hpHat0.ne']; rw [hnpHat]
    dsimp only [Function.comp_apply]
    change -(TauCeti.Probability.negativeBinomialWeightReal (l + 1) p₀ k) - _ = _
    rw [hw_eq, hderiv_phi]; ring
  have hf_cont : ContinuousOn f (Ioi 0) := by
    intro m hm; suffices ContinuousAt f m from this.continuousWithinAt
    by_cases hmk : m = (k : ℝ)
    · subst hmk; rw [continuousAt_iff_punctured_nhds]
      have hp_k : l / (l + (k : ℝ)) = pHat := by dsimp [pHat, n]; ring
      have hG_lim : Tendsto (fun t ↦ negBinSignedLogLik l (l / (l + t)) k)
          (𝓝[≠] (k : ℝ)) (𝓝 0) := by
        have hp_at : Tendsto (fun t ↦ l / (l + t)) (𝓝 (k : ℝ)) (𝓝 pHat) := by
          rw [← hp_k]; exact ((hp_cont (k : ℝ) hk_pos).continuousAt (Ioi_mem_nhds hk_pos)).tendsto
        refine tendsto_of_bounds_sqrt_zero (by
          have h1 := ((hasDerivAt_nbKLReal hl_pos hk hpHat0 hpHat1).continuousAt.tendsto.comp
            hp_at).const_mul 2
          rw [show 2 * nbKLReal l k pHat = 0 by
            dsimp [pHat, n]; rw [nbKLReal_self hl_pos k]; ring] at h1
          exact h1.mono_left (nhdsWithin_le_nhds (a := (k : ℝ)) (s := {(k : ℝ)}ᶜ))) ?_
        filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hk_pos)] with t ht
        rw [negBinSignedLogLik_eq_nbSignedG hl_pos ht k]; dsimp [nbSignedG]
        split_ifs <;>
          exact ⟨by linarith [Real.sqrt_nonneg (2 * nbKLReal l k (l / (l + t)))],
            by linarith [Real.sqrt_nonneg (2 * nbKLReal l k (l / (l + t)))]⟩
      rw [show f (k : ℝ) =
        (TauCeti.Probability.negativeBinomialMeasure l (l / (l + (k : ℝ)))).real (Iic k) -
          Phi 0 by
        dsimp [f]; congr 2; rw [negBinSignedLogLik_eq_nbSignedG hl_pos hk_pos k]; dsimp [nbSignedG]
        rw [hp_k, ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim), nbKLReal_self hl_pos k]
        simp]
      exact ((hasDerivAt_negativeBinomialMeasure_real_Iic_mean hl_pos hk_pos k
        ).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (k : ℝ)) (s := {(k : ℝ)}ᶜ))).sub
        ((hasDerivAt_Phi 0).continuousAt.tendsto.comp hG_lim)
    · exact (hf_deriv m hm hmk).continuousAt
  have hKL_decompose : ∀ m > 0, nbKLReal l k (l / (l + m)) =
      l * Real.log (pHat / (l / (l + m))) +
        (k : ℝ) * Real.log ((1 - pHat) / (1 - l / (l + m))) := fun m _ ↦ by
    dsimp [nbKLReal]; rw [show n * (pHat * Real.log (pHat / (l / (l + m))) +
        (1 - pHat) * Real.log ((1 - pHat) / (1 - l / (l + m)))) =
      n * pHat * Real.log (pHat / (l / (l + m))) +
        n * (1 - pHat) * Real.log ((1 - pHat) / (1 - l / (l + m))) by ring, hnpHat, hn1pHat]
  have hf_tend0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hcdf1 : Tendsto
        (fun m ↦ (TauCeti.Probability.negativeBinomialMeasure l (l / (l + m))).real (Iic k))
        (𝓝[>] 0) (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_rpow_div_add_nhdsGT_zero hl_pos) tendsto_const_nhds
        (by filter_upwards [self_mem_nhdsWithin] with m hm
            have hp0 := (hp_map m hm).1; have hp1 := (hp_map m hm).2.le
            have := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
              hl_pos.le hp0 hp1
            rw [show (l / (l + m)) ^ l =
                TauCeti.Probability.negativeBinomialWeightReal l (l / (l + m)) 0 by
                rw [TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hl_pos.ne' 0]
                simp [div_self (Real.Gamma_pos_of_pos hl_pos).ne'],
              ← TauCeti.Probability.negativeBinomialMeasure_real_singleton hl_pos.le hp0 hp1 0]
            exact measureReal_mono (singleton_subset_iff.mpr (Nat.zero_le k)))
        (by filter_upwards [self_mem_nhdsWithin] with m hm
            have := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
              hl_pos.le (hp_map m hm).1 (hp_map m hm).2.le
            simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top _ _)
              (measure_mono (μ := TauCeti.Probability.negativeBinomialMeasure l (l / (l + m)))
                (subset_univ (Iic k))))
    have hphi1 : Tendsto (fun m ↦ Phi (negBinSignedLogLik l (l / (l + m)) k)) (𝓝[>] 0) (𝓝 1) := by
      have hKL_top : Tendsto (fun m ↦ nbKLReal l k (l / (l + m))) (𝓝[>] 0) atTop := by
        have hd : Tendsto (fun m : ℝ ↦ pHat / (l / (l + m))) (𝓝[>] 0) (𝓝 pHat) := by
          convert (tendsto_const_nhds (x := pHat)).div
            (tendsto_div_add_nhdsGT_zero hl_pos) one_ne_zero using 2; exact (div_one _).symm
        have h1sub : Tendsto (fun m : ℝ ↦ 1 - l / (l + m)) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by
            convert (tendsto_const_nhds (x := (1 : ℝ))).sub
              (tendsto_div_add_nhdsGT_zero hl_pos) using 1; ring_nf,
            by filter_upwards [self_mem_nhdsWithin] with m hm; exact sub_pos.mpr (hp_map m hm).2⟩
        have h2 : Tendsto (fun m : ℝ ↦ (k : ℝ) * Real.log ((1 - pHat) / (1 - l / (l + m))))
            (𝓝[>] 0) atTop := by
          simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hk_pos
            (Real.tendsto_log_atTop.comp
              (Tendsto.const_mul_atTop h1pHat0 (tendsto_inv_nhdsGT_zero.comp h1sub)))
        refine ((((Real.continuousAt_log hpHat0.ne').tendsto.comp hd).const_mul l).add_atTop
          h2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with m hm using (hKL_decompose m hm).symm
      refine (ProbabilityTheory.tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp
        ((Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          hKL_top)).congr' (by
            filter_upwards [Ioo_mem_nhdsGT hk_pos] with m hm
            rw [negBinSignedLogLik_eq_nbSignedG hl_pos hm.1 k]
            have hp_gt : pHat < l / (l + m) :=
              div_lt_div_of_pos_left hl_pos (add_pos hl_pos hm.1) (by linarith [hm.2])
            dsimp only [nbSignedG]
            exact (ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hp_gt.le h).elim).symm))
    simpa using hcdf1.sub hphi1
  have hf_tendTop : Tendsto f atTop (𝓝 0) := by
    have hsub_top : Tendsto (fun m : ℝ ↦ 1 - l / (l + m)) atTop (𝓝 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_div_add_atTop (l := l)) using 1
      ring_nf
    have hcdf0 : Tendsto
        (fun m ↦ (TauCeti.Probability.negativeBinomialMeasure l (l / (l + m))).real (Iic k))
        atTop (𝓝 0) :=
      (tendsto_finset_sum_zero (f := fun j m ↦
          TauCeti.Probability.negativeBinomialWeightReal l (l / (l + m)) j)
        (Finset.range (k + 1)) fun j _ ↦ by
          rw [show (fun m : ℝ ↦ TauCeti.Probability.negativeBinomialWeightReal l (l / (l + m)) j) =
            fun m : ℝ ↦ (Real.Gamma ((j : ℝ) + l) / ((j.factorial : ℝ) * Real.Gamma l)) *
              (l / (l + m)) ^ l * (1 - l / (l + m)) ^ j by
            ext m; exact TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hl_pos.ne' j]
          simpa using ((tendsto_rpow_div_add_atTop hl_pos).const_mul _).mul (hsub_top.pow j)).congr'
          (by filter_upwards [eventually_gt_atTop 0] with m hm
              exact (measureReal_Iic_negBin_eq_sum hl_pos.le
                (hp_map m hm).1 (hp_map m hm).2.le k).symm)
    have hphi0 : Tendsto (fun m ↦ Phi (negBinSignedLogLik l (l / (l + m)) k)) atTop (𝓝 0) := by
      have hKL_top : Tendsto (fun m ↦ nbKLReal l k (l / (l + m))) atTop atTop := by
        have h1 : Tendsto (fun m : ℝ ↦ l * Real.log (pHat / (l / (l + m)))) atTop atTop := by
          simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hl_pos
            (Real.tendsto_log_atTop.comp
              (Tendsto.const_mul_atTop hpHat0 (tendsto_inv_nhdsGT_zero.comp hp_tendTop)))
        have hd : Tendsto (fun m : ℝ ↦ (1 - pHat) / (1 - l / (l + m))) atTop (𝓝 (1 - pHat)) := by
          convert (tendsto_const_nhds (x := 1 - pHat)).div hsub_top one_ne_zero using 2
          exact (div_one _).symm
        refine (h1.atTop_add
          (((Real.continuousAt_log h1pHat0.ne').tendsto.comp hd).const_mul (k : ℝ))).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with m hm using (hKL_decompose m hm).symm
      refine (ProbabilityTheory.tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp
        ((tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hKL_top))).congr' (by
            filter_upwards [eventually_gt_atTop (k : ℝ)] with m hm
            rw [negBinSignedLogLik_eq_nbSignedG hl_pos (hk_pos.trans hm) k]
            have hp_lt : l / (l + m) < pHat := div_lt_div_of_pos_left hl_pos hn (by linarith)
            dsimp only [nbSignedG]; exact (ite_eq_left_iff.mpr fun h ↦ (h hp_lt).elim).symm))
    simpa using hcdf0.sub hphi0
  have hpos_all := pos_of_unimodal_Ioi (u_exc := (k : ℝ)) hu_star hf_cont
    (fun m hm hmk ↦ ⟨_, hf_deriv m hm.1 hmk, mul_pos (mul_pos (phi_pos _)
      (div_pos hl_pos (add_pos hl_pos hm.1))) (sub_pos.mpr (hR_gt m hm))⟩)
    (fun m hm hmk ↦ ⟨_, hf_deriv m (hu_star.trans hm) hmk, mul_neg_of_pos_of_neg
      (mul_pos (phi_pos _) (div_pos hl_pos (add_pos hl_pos (hu_star.trans hm))))
      (sub_neg.mpr (hR_lt m hm))⟩)
    hf_tend0 le_rfl hf_tendTop le_rfl
  exact sub_pos.mp (hpos_all μ hμ)

/-- Strict Gaussian signed log-likelihood inequality `Φ(G_{nb(p, l)}(k)) < Pr(W ≤ k)` for
`W ~ nb(p, l)` with `1 ≤ l` and `0 < p < 1` (`arXiv:1402.0092v1`, Theorem 8). -/
theorem Phi_negBinSignedLogLik_lt {l p : ℝ} (hl : 1 ≤ l) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    Phi (negBinSignedLogLik l p k) <
      (TauCeti.Probability.negativeBinomialMeasure l p).real (Iic k) := by
  have hl_pos : 0 < l := by linarith
  set μ := l * (1 - p) / p
  have hμ : 0 < μ := div_pos (mul_pos hl_pos (sub_pos.mpr hp1)) hp0
  have hp_eq : l / (l + μ) = p := by dsimp [μ]; field_simp [hl_pos.ne', hp0.ne']; ring
  rw [← hp_eq]
  cases k with
  | zero => exact Phi_negBinSignedLogLik_zero_lt hl hμ
  | succ k => exact Phi_negBinSignedLogLik_succ_lt hl hμ (Nat.succ_pos k)

/-- Non-strict Gaussian signed log-likelihood inequality `Φ(G_{nb(p, l)}(k)) ≤ Pr(W ≤ k)` for
`W ~ nb(p, l)` with `1 ≤ l` and `0 < p < 1` (`arXiv:1402.0092v1`, Theorem 8). -/
theorem Phi_negBinSignedLogLik_le {l p : ℝ} (hl : 1 ≤ l) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    Phi (negBinSignedLogLik l p k) ≤
      (TauCeti.Probability.negativeBinomialMeasure l p).real (Iic k) :=
  (Phi_negBinSignedLogLik_lt hl hp0 hp1 k).le

/-! ### Corollary 9: Gamma Distribution -/

private noncomputable def gammaD (a y : ℝ) : ℝ := y - a - a * Real.log (y / a)
private noncomputable def gammaG (a y : ℝ) : ℝ :=
  if y < a then -Real.sqrt (2 * gammaD a y) else Real.sqrt (2 * gammaD a y)
private lemma gammaD_self {a : ℝ} (ha : 0 < a) : gammaD a a = 0 := by
  dsimp [gammaD]; rw [div_self ha.ne', Real.log_one]; ring
private lemma hasDerivAt_gammaD {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    HasDerivAt (gammaD a) ((y - a) / y) y := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.log (t / a)) y⁻¹ y :=
    (((hasDerivAt_id' y).div_const a).log (div_pos hy ha).ne').congr_deriv
      (by field_simp [ha.ne', hy.ne'])
  exact (((hasDerivAt_id' y).sub_const a).sub (hd.const_mul a)).congr_deriv
    (by field_simp [hy.ne'])
private lemma gammaD_pos {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (hya : y ≠ a) : 0 < gammaD a y := by
  have hcont : ContinuousOn (gammaD a) (Ioi 0) :=
    fun t ht ↦ (hasDerivAt_gammaD ha ht).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hya with hlt | hgt
  · have h := strictAntiOn_of_hasDerivAt_neg (convex_Ioc 0 a) (hcont.mono fun t ht ↦ ht.1)
      (fun t ht ↦ by rw [interior_Ioc] at ht; exact ⟨_, hasDerivAt_gammaD ha ht.1,
        div_neg_of_neg_of_pos (sub_neg.mpr ht.2) ht.1⟩)
      ⟨hy, hlt.le⟩ ⟨ha, le_rfl⟩ hlt
    rwa [gammaD_self ha] at h
  · have h := strictMonoOn_of_hasDerivAt_pos (convex_Ici a) (hcont.mono fun t ht ↦ ha.trans_le ht)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact ⟨_, hasDerivAt_gammaD ha (ha.trans ht),
        div_pos (sub_pos.mpr ht) (ha.trans ht)⟩)
      le_rfl hgt.le hgt
    rwa [gammaD_self ha] at h
private lemma tendsto_gammaD_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (gammaD a) (𝓝[>] 0) atTop := by
  have hid0 : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  have hlog : Tendsto (fun y : ℝ ↦ Real.log (y / a)) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hid0.div_const a,
      by filter_upwards [self_mem_nhdsWithin] with y hy; exact div_pos hy ha⟩)
  convert (hid0.sub (tendsto_const_nhds (x := a))).add_atTop
    (tendsto_neg_atBot_atTop.comp (Tendsto.const_mul_atBot ha hlog)) using 1
  ext y; dsimp [gammaD]; ring
private lemma tendsto_gammaD_atTop {a : ℝ} (ha : 0 < a) : Tendsto (gammaD a) atTop atTop := by
  have h1 : Tendsto (fun u : ℝ ↦ 1 - 1 / u - Real.log u / u) atTop (𝓝 1) := by
    simpa [one_div] using (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).sub
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
  refine (Tendsto.const_mul_atTop ha (Tendsto.comp (Tendsto.atTop_mul_pos zero_lt_one
    (tendsto_id : Tendsto id atTop atTop) h1) (tendsto_id.atTop_div_const ha))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hya : y / a ≠ 0 := (div_pos hy ha).ne'; dsimp [gammaD]; field_simp [ha.ne', hya]
private lemma gammaG_sq {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    (gammaG a y) ^ 2 = 2 * gammaD a y := by
  have hnonneg : 0 ≤ 2 * gammaD a y := by
    by_cases hya : y = a
    · subst hya; rw [gammaD_self ha]; norm_num
    · exact mul_nonneg (by norm_num) (gammaD_pos ha hy hya).le
  dsimp [gammaG]; split_ifs
  · rw [neg_sq, Real.sq_sqrt hnonneg]
  · exact Real.sq_sqrt hnonneg
private lemma gammaG_ne_zero {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (hya : y ≠ a) :
    gammaG a y ≠ 0 := by
  intro h0; have hsq := gammaG_sq ha hy; rw [h0, sq, zero_mul] at hsq
  linarith [gammaD_pos ha hy hya]
private lemma hasDerivAt_gammaG {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (hya : y ≠ a) :
    HasDerivAt (gammaG a) ((y - a) / (y * gammaG a y)) y := by
  have hD_pos : 0 < 2 * gammaD a y := mul_pos (by norm_num) (gammaD_pos ha hy hya)
  have hsqrt_d := hasDerivAt_sqrt_of_pos ((hasDerivAt_gammaD ha hy).const_mul 2) hD_pos
  rcases lt_or_gt_of_ne hya with hlt | hgt
  · refine (hsqrt_d.neg.congr_of_eventuallyEq (by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      dsimp only [gammaG]; exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim)).congr_deriv ?_
    dsimp only [gammaG]; rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
    field_simp [hy.ne', (Real.sqrt_pos.mpr hD_pos).ne']
  · refine (hsqrt_d.congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      dsimp only [gammaG]
      exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht.le h).elim)).congr_deriv ?_
    dsimp only [gammaG]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim]
    field_simp [hy.ne', (Real.sqrt_pos.mpr hD_pos).ne']
private noncomputable def gammaS (a y : ℝ) : ℝ :=
  if y = a then Real.sqrt a else (y - a) / gammaG a y
private lemma tendsto_gammaS_nhdsNE_a {a : ℝ} (ha : 0 < a) :
    Tendsto (gammaS a) (𝓝[≠] a) (𝓝 (Real.sqrt a)) := by
  have hball : Metric.ball a a ⊆ Ioi 0 := fun t ht ↦ by
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt, mem_Ioi] at ht ⊢; linarith [ht.1]
  have hD'' : HasDerivAt (fun t : ℝ ↦ (t - a) / t) a⁻¹ a :=
    (((hasDerivAt_id' a).sub_const a).div (hasDerivAt_id' a) ha.ne').congr_deriv
      (by simp only [sub_self, one_mul, zero_mul, sub_zero]; field_simp [ha.ne'])
  have hratio := tendsto_sqrt_ratio_of_hasDerivAt_twice ha (gammaD_self ha) (by simp)
    (fun t ht ↦ hasDerivAt_gammaD ha (hball ht)) hD'' (inv_pos.mpr ha)
  rw [inv_inv] at hratio; refine hratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht; rw [mem_compl_singleton_iff] at ht
  dsimp [gammaS, gammaG]; rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
private lemma continuousOn_gammaS {a : ℝ} (ha : 0 < a) : ContinuousOn (gammaS a) (Ioi 0) := by
  intro y hy; suffices ContinuousAt (gammaS a) y from this.continuousWithinAt
  by_cases hya : y = a
  · subst hya; rw [continuousAt_iff_punctured_nhds]
    dsimp only [gammaS]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact tendsto_gammaS_nhdsNE_a hy
  · refine ((continuousAt_id.sub (continuousAt_const (y := a))).div
      (hasDerivAt_gammaG ha hy hya).continuousAt
      (gammaG_ne_zero ha hy hya)).congr_of_eventuallyEq (by
        filter_upwards [eventually_ne_nhds hya] with t ht
        dsimp only [gammaS]; exact ite_eq_right_iff.mpr fun h ↦ (ht h).elim)
private lemma strictMonoOn_gammaS {a : ℝ} (ha : 0 < a) : StrictMonoOn (gammaS a) (Ioi 0) := by
  set H : ℝ → ℝ := fun y ↦ 2 * y * gammaD a y - (y - a) ^ 2
  have hH_self : H a = 0 := by dsimp [H]; rw [gammaD_self ha]; ring
  have hH_deriv : ∀ y > 0, HasDerivAt H (2 * gammaD a y) y := fun y hy ↦ by
    have hd2 : HasDerivAt (fun t ↦ (t - a) ^ 2) (2 * (y - a)) y := by
      convert ((hasDerivAt_id' y).sub_const a).pow 2 using 1; ring
    refine ((((hasDerivAt_id' y).const_mul 2).mul (hasDerivAt_gammaD ha hy)).sub hd2).congr_deriv ?_
    field_simp [hy.ne']; ring
  have hH_cont : ContinuousOn H (Ioi 0) :=
    fun y hy ↦ (hH_deriv y hy).continuousAt.continuousWithinAt
  have hH_neg : ∀ y ∈ Ioo 0 a, H y < 0 := fun y hy ↦ by
    have h := strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 a) (hH_cont.mono fun t ht ↦ ht.1)
      (fun t ht ↦ by rw [interior_Ioc] at ht; exact ⟨_, hH_deriv t ht.1,
        mul_pos (by norm_num) (gammaD_pos ha ht.1 ht.2.ne)⟩)
      ⟨hy.1, hy.2.le⟩ ⟨ha, le_rfl⟩ hy.2
    rwa [hH_self] at h
  have hH_pos : ∀ y ∈ Ioi a, 0 < H y := fun y hy ↦ by
    have h := strictMonoOn_of_hasDerivAt_pos (convex_Ici a) (hH_cont.mono fun t ht ↦ ha.trans_le ht)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact ⟨_, hH_deriv t (ha.trans ht),
        mul_pos (by norm_num) (gammaD_pos ha (ha.trans ht) ht.ne')⟩)
      le_rfl hy.le hy
    rwa [hH_self] at h
  have hS_deriv : ∀ y > 0, y ≠ a → HasDerivAt (gammaS a) (H y / (y * (gammaG a y) ^ 3)) y := by
    intro y hy hya; have hG_ne := gammaG_ne_zero ha hy hya
    refine (((hasDerivAt_id' y).sub_const a).div (hasDerivAt_gammaG ha hy hya)
      hG_ne).congr_of_eventuallyEq (by
        filter_upwards [eventually_ne_nhds hya] with t ht
        dsimp only [gammaS]; exact ite_eq_right_iff.mpr fun h ↦ (ht h).elim) |>.congr_deriv ?_
    dsimp [H]; field_simp [hy.ne', hG_ne]; rw [gammaG_sq ha hy]; ring
  have hS_cont := continuousOn_gammaS ha
  have hmono_left : StrictMonoOn (gammaS a) (Ioc 0 a) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 a) (hS_cont.mono fun t ht ↦ ht.1) fun t ht ↦ by
      rw [interior_Ioc] at ht
      have hG_neg : gammaG a t < 0 := by
        dsimp only [gammaG]; rw [ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim]
        exact neg_lt_zero.mpr (Real.sqrt_pos.mpr
          (mul_pos (by norm_num) (gammaD_pos ha ht.1 ht.2.ne)))
      exact ⟨_, hS_deriv t ht.1 ht.2.ne, div_pos_of_neg_of_neg (hH_neg t ht)
        (mul_neg_of_pos_of_neg ht.1 (cube_neg_of_neg hG_neg))⟩
  have hmono_right : StrictMonoOn (gammaS a) (Ici a) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Ici a) (hS_cont.mono fun t ht ↦ ha.trans_le ht)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        have hG_pos : 0 < gammaG a t := by
          dsimp only [gammaG]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht.le h).elim]
          exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (gammaD_pos ha (ha.trans ht) ht.ne'))
        exact ⟨_, hS_deriv t (ha.trans ht) ht.ne',
          div_pos (hH_pos t ht) (mul_pos (ha.trans ht) (pow_pos hG_pos 3))⟩
  intro x hx y hy hxy
  by_cases hxa : x ≤ a
  · by_cases hya : y ≤ a
    · exact hmono_left ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy
    · push Not at hya
      exact (hmono_left.monotoneOn ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa).trans_lt
        (hmono_right le_rfl hya.le hya)
  · push Not at hxa; exact hmono_right hxa.le (hxa.trans hxy).le hxy
private lemma tendsto_gammaG_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (gammaG a) (𝓝[>] 0) atBot :=
  (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_gammaD_nhdsGT_zero ha)))).congr'
    (by filter_upwards [Ioo_mem_nhdsGT ha] with y hy
        dsimp only [gammaG]; exact (ite_eq_left_iff.mpr fun h ↦ (h hy.2).elim).symm)
private lemma tendsto_gammaS_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (gammaS a) (𝓝[>] 0) (𝓝 0) := by
  have hnum : Tendsto (fun y : ℝ ↦ y - a) (𝓝[>] 0) (𝓝 (-a)) := by
    convert (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).sub
      (tendsto_const_nhds (x := a)) using 1 <;> [ext; congr 1] <;> simp
  refine (hnum.div_atBot (tendsto_gammaG_nhdsGT_zero ha)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with y hy
  dsimp only [gammaS]; exact (ite_eq_right_iff.mpr fun h ↦ (hy.2.ne h).elim).symm
private lemma tendsto_gammaS_atTop {a : ℝ} (ha : 0 < a) : Tendsto (gammaS a) atTop atTop := by
  have hratio_sq : Tendsto (fun y : ℝ ↦ (y - a) ^ 2 / (2 * gammaD a y)) atTop atTop := by
    have hlim : Tendsto (fun u : ℝ ↦ (u - 1) ^ 2 / (2 * u * (u - 1 - Real.log u)))
        atTop (𝓝 (1 / 2)) := by
      have hnum : Tendsto (fun u : ℝ ↦ (1 - 1 / u) ^ 2) atTop (𝓝 1) := by
        simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).pow 2
      have hden : Tendsto (fun u : ℝ ↦ 2 * (1 - 1 / u - Real.log u / u)) atTop (𝓝 2) := by
        simpa [one_div] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_inv_atTop_zero).sub Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul 2
      refine (by convert hnum.div hden two_ne_zero using 2 :
        Tendsto (fun u : ℝ ↦ (1 - 1 / u) ^ 2 / (2 * (1 - 1 / u - Real.log u / u)))
          atTop (𝓝 (1 / 2))).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with u hu; field_simp [hu.ne']
    refine (Tendsto.const_mul_atTop ha (Tendsto.comp (Tendsto.atTop_mul_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (tendsto_id : Tendsto id atTop atTop) hlim)
      (tendsto_id.atTop_div_const ha))).congr' ?_
    filter_upwards [eventually_gt_atTop a] with y hy
    have hD_ne : gammaD a y ≠ 0 := (gammaD_pos ha (ha.trans hy) hy.ne').ne'
    dsimp [gammaD] at hD_ne ⊢; field_simp [ha.ne', (ha.trans hy).ne', hD_ne]
  refine (Real.tendsto_sqrt_atTop.comp hratio_sq).congr' ?_
  filter_upwards [eventually_gt_atTop a] with y hy
  rw [Function.comp_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (sub_pos.mpr hy).le]
  dsimp [gammaS, gammaG]; rw [ite_eq_right_iff.mpr fun h ↦ (hy.ne' h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.le h).elim]

/-- Strict Gaussian signed log-likelihood inequality `Φ(G_Γ(x)) < Pr(W ≤ x)` for `W ~ Γ(a, r)`
with `a > 0`, `r > 0`, and `x > 0` (`arXiv:1402.0092v1`, Corollary 9). -/
theorem Phi_gammaSignedLogLik_lt {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    Phi (gammaSignedLogLik a r x) < (ProbabilityTheory.gammaMeasure a r).real (Iic x) := by
  rw [TauCeti.Probability.measureReal_Iic_gammaMeasure ha hr x]
  set f : ℝ → ℝ := fun y ↦ TauCeti.regularizedGamma a y - Phi (gammaG a y)
  have hG_eq : gammaSignedLogLik a r x = gammaG a (r * x) := by
    rw [gammaSignedLogLik_def]; dsimp [gammaG, gammaD]
    have hlt : x < a / r ↔ r * x < a := by rw [lt_div_iff₀ hr]; ring_nf
    rw [show a * (r * x / a - 1 - Real.log (r * x / a)) =
      r * x - a - a * Real.log (r * x / a) by field_simp [ha.ne']]
    by_cases hxr : x < a / r
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxr).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (hlt.mp hxr)).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxr h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hxr (hlt.mpr h)).elim]
  rw [hG_eq]; set Ka := Real.exp a / (a ^ a * Real.sqrt tau)
  have hKa_pos : 0 < Ka := div_pos (Real.exp_pos a)
    (mul_pos (Real.rpow_pos_of_pos ha a) (Real.sqrt_pos.mpr tau_pos))
  rcases exists_root_of_strictMonoOn_Ioi (continuousOn_gammaS ha) (strictMonoOn_gammaS ha)
    (tendsto_gammaS_nhdsGT_zero ha) (tendsto_gammaS_atTop ha)
    (inv_pos.mpr (mul_pos (Real.Gamma_pos_of_pos ha) hKa_pos)) with
    ⟨y_star, hy_star, hS_lt, hS_gt⟩
  have hf_deriv : ∀ y > 0, y ≠ a →
      HasDerivAt f (y ^ (a - 1) * Real.exp (-y) * ((Real.Gamma a)⁻¹ - Ka * gammaS a y)) y := by
    intro y hy hya
    refine ((TauCeti.hasDerivAt_regularizedGamma ha hy).sub
      ((hasDerivAt_Phi _).comp y (hasDerivAt_gammaG ha hy hya))).congr_deriv ?_
    have hphi_eq : phi (gammaG a y) = Ka * (y ^ (a - 1) * y) * Real.exp (-y) := by
      rw [phi_def, gammaG_sq ha hy,
        show -(2 * gammaD a y) / 2 = -y + a + a * Real.log (y / a) by dsimp [gammaD]; ring,
        Real.exp_add, Real.exp_add, mul_comm a (Real.log (y / a)), Real.exp_mul,
        Real.exp_log (div_pos hy ha), Real.div_rpow hy.le ha.le,
        show y ^ a = y ^ (a - 1) * y by
          have h1 : y ^ (a - 1) * y ^ (1 : ℝ) = y ^ a := by rw [← Real.rpow_add hy]; ring_nf
          rw [Real.rpow_one] at h1; exact h1.symm]
      dsimp [Ka]; field_simp [(Real.rpow_pos_of_pos ha a).ne', (Real.sqrt_pos.mpr tau_pos).ne']
    have hS_eq : gammaS a y = (y - a) / gammaG a y := by
      dsimp only [gammaS]; exact ite_eq_right_iff.mpr fun h ↦ (hya h).elim
    rw [hphi_eq, hS_eq]; field_simp [hy.ne', (gammaG_ne_zero ha hy hya)]
  have hf_cont : ContinuousOn f (Ioi 0) := by
    intro y hy; suffices ContinuousAt f y from this.continuousWithinAt
    by_cases hya : y = a
    · subst hya; rw [continuousAt_iff_punctured_nhds]
      have hG_cont : ContinuousAt (gammaG y) y := by
        rw [continuousAt_iff_punctured_nhds]
        have ha_val : gammaG y y = 0 := by
          dsimp only [gammaG]
          rw [ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim), gammaD_self hy]; simp
        rw [ha_val]
        refine tendsto_of_bounds_sqrt_zero (by
          simpa [gammaD_self hy] using ((hasDerivAt_gammaD hy hy).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (a := y) (s := {y}ᶜ))).const_mul 2) ?_
        filter_upwards with t; dsimp [gammaG]
        split_ifs <;> exact ⟨by linarith [Real.sqrt_nonneg (2 * gammaD y t)],
          by linarith [Real.sqrt_nonneg (2 * gammaD y t)]⟩
      exact ((TauCeti.continuous_regularizedGamma y).continuousAt.sub
        ((hasDerivAt_Phi _).continuousAt.comp hG_cont)).tendsto.mono_left
        (nhdsWithin_le_nhds (a := y) (s := {y}ᶜ))
    · exact (hf_deriv y hy hya).continuousAt
  have hf_tend0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (TauCeti.regularizedGamma a) (𝓝[>] 0) (𝓝 0) := by
      simpa [TauCeti.regularizedGamma_eq_zero_of_nonpos_right a le_rfl] using
        ((TauCeti.continuous_regularizedGamma a).tendsto 0).mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    simpa only [f, sub_zero, Phi_def, Function.comp_apply] using h1.sub
      ((ProbabilityTheory.tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp
        (tendsto_gammaG_nhdsGT_zero ha))
  have hf_tendTop : Tendsto f atTop (𝓝 0) := by
    have hG_top : Tendsto (gammaG a) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_gammaD_atTop ha))).congr' (by
          filter_upwards [eventually_gt_atTop a] with y hy
          dsimp only [gammaG]; exact (ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.le h).elim).symm)
    simpa only [f, sub_self, Phi_def, Function.comp_apply] using
      (TauCeti.tendsto_regularizedGamma_atTop ha).sub
        ((ProbabilityTheory.tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp hG_top)
  have hpos_all := pos_of_unimodal_Ioi (u_exc := a) hy_star hf_cont
    (fun y hy hya ↦ ⟨_, hf_deriv y hy.1 hya, mul_pos
      (mul_pos (Real.rpow_pos_of_pos hy.1 _) (Real.exp_pos _)) (sub_pos.mpr (by
        have h1 := hS_lt y hy; rw [mul_inv, mul_comm] at h1
        exact (lt_div_iff₀' hKa_pos).mp (by simpa [div_eq_inv_mul] using h1)))⟩)
    (fun y hy hya ↦ ⟨_, hf_deriv y (hy_star.trans hy) hya, mul_neg_of_pos_of_neg
      (mul_pos (Real.rpow_pos_of_pos (hy_star.trans hy) _) (Real.exp_pos _)) (sub_neg.mpr (by
        have h1 := hS_gt y hy; rw [mul_inv, mul_comm] at h1
        exact (div_lt_iff₀' hKa_pos).mp (by simpa [div_eq_inv_mul] using h1)))⟩)
    hf_tend0 le_rfl hf_tendTop le_rfl
  exact sub_pos.mp (hpos_all (r * x) (mul_pos hr hx))

/-- Non-strict Gaussian signed log-likelihood inequality `Φ(G_Γ(x)) ≤ Pr(W ≤ x)` for `W ~ Γ(a, r)`
with `a > 0`, `r > 0`, and `x > 0` (`arXiv:1402.0092v1`, Corollary 9). -/
theorem Phi_gammaSignedLogLik_le {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    Phi (gammaSignedLogLik a r x) ≤ (ProbabilityTheory.gammaMeasure a r).real (Iic x) :=
  (Phi_gammaSignedLogLik_lt ha hr hx).le

/-! ### Theorem 10: Inverse Gaussian Distribution -/

/-- Exact saddle-point representation of the inverse Gaussian density
`f(x) = ϕ(g(x)) * √(λ / x³)` (`arXiv:1402.0092v1`, Appendix, proof of Theorem 10). -/
theorem inverseGaussianPDFReal_eq_phi_mul {μ lam x : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    TauCeti.Probability.inverseGaussianPDFReal μ lam x =
      phi (inverseGaussianSignedLogLik μ lam x) * Real.sqrt (lam / x ^ 3) := by
  rw [TauCeti.Probability.inverseGaussianPDFReal_of_pos hμ hlam hx, phi_def, tau_def,
    inverseGaussianSignedLogLik_def, show -(Real.sqrt lam * (x - μ) / (Real.sqrt x * μ)) ^ 2 / 2 =
      -(lam * (x - μ) ^ 2) / (2 * μ ^ 2 * x) by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hlam.le, Real.sq_sqrt hx.le]
      field_simp [hμ.ne', hx.ne'], show Real.sqrt (lam / (2 * Real.pi * x ^ 3)) =
      Real.sqrt (lam / x ^ 3) / Real.sqrt (2 * Real.pi) by
      rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp [hx.ne']]
  ring

/-- Derivative of the inverse Gaussian signed log-likelihood `g(x) = √λ (x - μ) / (√x μ)`
for `x > 0` (`arXiv:1402.0092v1`, Appendix, proof of Theorem 10). -/
theorem hasDerivAt_inverseGaussianSignedLogLik {μ lam x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    HasDerivAt (inverseGaussianSignedLogLik μ lam)
      (Real.sqrt lam * (x + μ) / (2 * x ^ ((3 : ℝ) / 2) * μ)) x := by
  rw [show inverseGaussianSignedLogLik μ lam = fun t ↦ Real.sqrt lam * (t - μ) / (Real.sqrt t * μ)
    by ext t; exact inverseGaussianSignedLogLik_def μ lam t]
  refine ((by simpa using ((hasDerivAt_id' x).sub_const μ).const_mul (Real.sqrt lam) :
      HasDerivAt (fun t ↦ Real.sqrt lam * (t - μ)) (Real.sqrt lam) x).div
    ((hasDerivAt_sqrt_of_pos (hasDerivAt_id' x) hx).mul_const μ)
    (mul_ne_zero (Real.sqrt_pos.mpr hx).ne' hμ.ne')).congr_deriv ?_
  rw [show x ^ ((3 : ℝ) / 2) = x * Real.sqrt x by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
      Real.sqrt_eq_rpow]]
  field_simp [(Real.sqrt_pos.mpr hx).ne', hμ.ne']; rw [Real.sq_sqrt hx.le]; ring

/-- Exact likelihood-ratio density quotient `(ϕ(g(x)) * g'(x)) / f(x) = (x + μ) / (2 * μ)` for the
inverse Gaussian distribution (`arXiv:1402.0092v1`, Appendix, proof of Theorem 10). -/
theorem phi_mul_deriv_inverseGaussianSignedLogLik_div {μ lam x : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    (phi (inverseGaussianSignedLogLik μ lam x) *
      (Real.sqrt lam * (x + μ) / (2 * x ^ ((3 : ℝ) / 2) * μ))) /
      TauCeti.Probability.inverseGaussianPDFReal μ lam x = (x + μ) / (2 * μ) := by
  rw [inverseGaussianPDFReal_eq_phi_mul hμ hlam hx,
    show Real.sqrt (lam / x ^ 3) = Real.sqrt lam / x ^ ((3 : ℝ) / 2) by
      rw [Real.sqrt_div hlam.le, Real.sqrt_eq_rpow]; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]; norm_num]
  field_simp [(phi_pos _).ne', (Real.sqrt_pos.mpr hlam).ne',
    (Real.rpow_pos_of_pos hx _).ne', hμ.ne']

/-- Strict Gaussian signed log-likelihood inequality `Φ(G_{IG(μ, λ)}(x)) < Pr(W ≤ x)` for
`W ~ IG(μ, λ)` and `x > 0` (`arXiv:1402.0092v1`, Theorem 10). -/
theorem Phi_inverseGaussianSignedLogLik_lt {μ lam x : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    Phi (inverseGaussianSignedLogLik μ lam x) <
      (TauCeti.Probability.inverseGaussianMeasure μ lam).real (Iic x) := by
  have := TauCeti.Probability.isProbabilityMeasure_inverseGaussianMeasure hμ hlam
  rw [← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.cdf_inverseGaussianMeasure_of_pos hμ hlam hx, ← Phi_def, ← Phi_def,
    show Real.sqrt (lam / x) * (x / μ - 1) = inverseGaussianSignedLogLik μ lam x by
      rw [inverseGaussianSignedLogLik_def, Real.sqrt_div hlam.le]
      field_simp [hμ.ne', (Real.sqrt_pos.mpr hx).ne']]
  linarith [mul_pos (Real.exp_pos (2 * lam / μ)) (Phi_pos (-(Real.sqrt (lam / x) * (x / μ + 1))))]

/-- Non-strict Gaussian signed log-likelihood inequality `Φ(G_{IG(μ, λ)}(x)) ≤ Pr(W ≤ x)` for
`W ~ IG(μ, λ)` and `x > 0` (`arXiv:1402.0092v1`, Theorem 10). -/
theorem Phi_inverseGaussianSignedLogLik_le {μ lam x : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    Phi (inverseGaussianSignedLogLik μ lam x) ≤
      (TauCeti.Probability.inverseGaussianMeasure μ lam).real (Iic x) :=
  (Phi_inverseGaussianSignedLogLik_lt hμ hlam hx).le
end
end Papers.arxiv_1402_0092
