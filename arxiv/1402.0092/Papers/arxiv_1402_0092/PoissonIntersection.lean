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
public import «Papers».arxiv_1402_0092.WaitingTimes

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Strict Gaussian Signed Log-Likelihood Intersection Property for Poisson Distributions

Formalizes the strict Poisson intersection inequality (`arXiv:1402.0092v1`, Theorem 5 and
Corollary 12): for every `r > 0` and every `k ∈ ℕ`,
`Pr(Pois(r) < k) < Φ(G_{Pois(r)}(k)) < Pr(Pois(r) ≤ k)`.

## Main declarations

- `poisson_intersection_property`: strict lower and upper Gaussian signed log-likelihood
  intersection bounds for `ProbabilityTheory.poissonMeasure r`.
- `poisson_intersection_property_le`: non-strict form of the Poisson intersection inequality.

## Source correspondence

- Section 4 (`mutualarXiv.tex`, lines 521–528, Theorem 5, Poisson case) and Section 5
  (`mutualarXiv.tex`, lines 645–647, Corollary 12): `poisson_intersection_property`.
-/

open scoped ENNReal NNReal Nat
open MeasureTheory ProbabilityTheory Filter Topology Real Set

namespace Papers.arxiv_1402_0092

public section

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
          rw [interior_Ioc] at hx
          exact hpos x hx fun heq ↦ hexc ⟨heq ▸ hx.1, heq ▸ hx.2⟩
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
        (hcont.mono fun x hx ↦ hu_star.trans_le hx) fun x hx ↦ by
          rw [interior_Ici] at hx
          exact hneg x hx fun heq ↦ hexc (heq ▸ hx)
  intro u hu
  by_cases hle : u ≤ u_star
  · exact pos_of_strictMonoOn_Ioc_tendsto_zero hmono htend0 hc₀ u ⟨hu, hle⟩
  · push Not at hle; exact pos_of_strictAntiOn_Ici_tendsto_atTop hanti htendTop hc₁ u hle.le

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

private lemma poissonMeasure_real_Iio_eq_sum {r : ℝ≥0} (k : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real (Set.Iio k) =
      ∑ j ∈ Finset.range k, Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
  have hset : (Set.Iio k : Set ℕ) = (Finset.range k : Set ℕ) := by
    ext j; simp
  rw [hset, measureReal_def, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def, ProbabilityTheory.poissonMeasure_real_singleton]

private lemma poissonMeasure_real_Iio_succ_eq_one_sub_regularizedGamma
    {r : ℝ≥0} (hr : 0 < r) (m : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real (Set.Iio (m + 1)) =
      1 - TauCeti.regularizedGamma ((m + 1 : ℕ) : ℝ) (r : ℝ) := by
  have hreg := TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero m) hr.le
  rw [Nat.succ_eq_add_one] at hreg
  have h1 : 1 - TauCeti.regularizedGamma ((m + 1 : ℕ) : ℝ) (r : ℝ) =
      Real.exp (-(r : ℝ)) * ∑ j ∈ Finset.range (m + 1), (r : ℝ) ^ j / (j.factorial : ℝ) := by
    have h1' : 1 - TauCeti.regularizedGamma ((m + 1 : ℕ) : ℝ) (r : ℝ) =
        1 - (1 - Real.exp (-(r : ℝ)) *
          ∑ j ∈ Finset.range (m + 1), (r : ℝ) ^ j / (j.factorial : ℝ)) :=
      congrArg (fun x ↦ 1 - x) hreg
    exact h1'.trans (sub_sub_cancel _ _)
  rw [h1, poissonMeasure_real_Iio_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma poissonMeasure_real_Iic_eq_one_sub_regularizedGamma
    {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real (Set.Iic k) =
      1 - TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) (r : ℝ) := by
  have h1 := poissonMeasure_real_Iio_succ_eq_one_sub_regularizedGamma hr k
  have hset : (Set.Iio (k + 1) : Set ℕ) = Set.Iic k := by
    ext j; simp
  rwa [hset] at h1

private lemma gammaSignedLogLik_one_eq_neg_poissonSignedLogLik {r : ℝ} (hr : 0 < r) (m : ℕ) :
    gammaSignedLogLik ((m + 1 : ℕ) : ℝ) 1 r = -poissonSignedLogLik r (m + 1) := by
  set a : ℝ := ((m + 1 : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hD : a * (1 * r / a - 1 - Real.log (1 * r / a)) =
      a * Real.log (a / r) - a + r := by
    rw [one_mul, Real.log_div hr.ne' ha.ne', Real.log_div ha.ne' hr.ne']
    field_simp [ha.ne']
    ring
  rw [gammaSignedLogLik_def, poissonSignedLogLik_def]
  dsimp only
  change (if r < a / 1 then
      -Real.sqrt (2 * (a * (1 * r / a - 1 - Real.log (1 * r / a))))
    else Real.sqrt (2 * (a * (1 * r / a - 1 - Real.log (1 * r / a))))) =
    -(if a < r then
      -Real.sqrt (2 * (a * Real.log (a / r) - a + r))
    else Real.sqrt (2 * (a * Real.log (a / r) - a + r)))
  rw [div_one, hD]
  rcases lt_trichotomy r a with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hlt.le h).elim]
  · rw [div_self ha.ne', Real.log_one]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hgt.le h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hgt).elim, neg_neg]

private lemma poisson_Iio_lt_Phi {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real (Set.Iio k) <
      Phi (poissonSignedLogLik (r : ℝ) k) := by
  cases k with
  | zero =>
    have hemp : (Set.Iio (0 : ℕ) : Set ℕ) = ∅ := by ext j; simp
    rw [hemp, measureReal_empty]
    exact Phi_pos _
  | succ m =>
    have ha : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hgamma := Phi_gammaSignedLogLik_lt ha zero_lt_one (NNReal.coe_pos.mpr hr)
    rw [TauCeti.Probability.measureReal_Iic_gammaMeasure ha zero_lt_one (r : ℝ)] at hgamma
    rw [one_mul, gammaSignedLogLik_one_eq_neg_poissonSignedLogLik (NNReal.coe_pos.mpr hr) m,
      Phi_neg] at hgamma
    rw [poissonMeasure_real_Iio_succ_eq_one_sub_regularizedGamma hr m]
    linarith

/-! ### Upper Bound `Φ(G_{Pois(r)}(k)) < Pr(Pois(r) ≤ k)` via 1D Unimodality -/

private noncomputable def poisD (k : ℕ) (y : ℝ) : ℝ :=
  (k : ℝ) * Real.log ((k : ℝ) / y) - (k : ℝ) + y

private noncomputable def poisG (k : ℕ) (y : ℝ) : ℝ :=
  if (k : ℝ) < y then -Real.sqrt (2 * poisD k y) else Real.sqrt (2 * poisD k y)

private noncomputable def poisQ (k : ℕ) (y : ℝ) : ℝ :=
  if y = (k : ℝ) then (Real.sqrt (k : ℝ))⁻¹ else ((k : ℝ) - y) / (y * poisG k y)

private lemma poisD_pos {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) (hyk : y ≠ (k : ℝ)) :
    0 < poisD k y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hu_pos : 0 < y / (k : ℝ) := div_pos hy hk_pos
  have hu_ne : y / (k : ℝ) ≠ 1 := by
    intro h; exact hyk ((div_eq_one_iff_eq hk_pos.ne').mp h)
  have hlog := Real.log_lt_sub_one_of_pos hu_pos hu_ne
  have heq : poisD k y = (k : ℝ) * (y / (k : ℝ) - 1 - Real.log (y / (k : ℝ))) := by
    dsimp [poisD]
    rw [Real.log_div hy.ne' hk_pos.ne', Real.log_div hk_pos.ne' hy.ne']
    field_simp [hk_pos.ne']
    ring
  rw [heq]
  exact mul_pos hk_pos (by linarith)

private lemma poisG_sq {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    (poisG k y) ^ 2 = 2 * poisD k y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hyk : y = (k : ℝ)
  · subst hyk; dsimp [poisG, poisD]; rw [div_self hk_pos.ne', Real.log_one]; simp
  · have hnn : 0 ≤ 2 * poisD k y := mul_nonneg (by norm_num) (poisD_pos hk hy hyk).le
    dsimp [poisG]; split_ifs
    · rw [neg_sq, Real.sq_sqrt hnn]
    · exact Real.sq_sqrt hnn

private lemma poisG_ne_zero {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) (hyk : y ≠ (k : ℝ)) :
    poisG k y ≠ 0 := by
  have hpos := Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) (poisD_pos hk hy hyk))
  dsimp [poisG]; split_ifs <;> linarith

private lemma hasDerivAt_poisD {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (poisD k) ((y - (k : ℝ)) / y) y := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log ((k : ℝ) / t)) (-y⁻¹) y :=
    (((hasDerivAt_const y (k : ℝ)).div (hasDerivAt_id' y) hy.ne').log
      (div_pos hk_pos hy).ne').congr_deriv (by
        dsimp only [Pi.div_apply]
        simp only [zero_mul, zero_sub]
        field_simp [hk_pos.ne', hy.ne'])
  have hd := ((hd_log.const_mul (k : ℝ)).sub_const (k : ℝ)).add (hasDerivAt_id' y)
  refine hd.congr_deriv ?_
  field_simp [hy.ne']
  ring

private lemma hasDerivAt_poisG {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) (hyk : y ≠ (k : ℝ)) :
    HasDerivAt (poisG k) ((y - (k : ℝ)) / (y * poisG k y)) y := by
  have hD_pos := poisD_pos hk hy hyk
  have h2D : HasDerivAt (fun t : ℝ ↦ 2 * poisD k t) (2 * ((y - (k : ℝ)) / y)) y :=
    (hasDerivAt_poisD hk hy).const_mul 2
  have hd := hasDerivAt_sqrt_of_pos h2D (mul_pos (by norm_num) hD_pos)
  by_cases hky : (k : ℝ) < y
  · have hev : poisG k =ᶠ[𝓝 y] fun t ↦ -Real.sqrt (2 * poisD k t) := by
      filter_upwards [eventually_gt_nhds hky] with t ht
      dsimp [poisG]; exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim
    refine (hd.neg.congr_of_eventuallyEq hev).congr_deriv ?_
    have hG : poisG k y = -Real.sqrt (2 * poisD k y) := by
      dsimp [poisG]; exact ite_eq_left_iff.mpr fun h ↦ (h hky).elim
    rw [hG]
    field_simp [hy.ne', (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hD_pos)).ne']
  · have hlt : y < (k : ℝ) := lt_of_le_of_ne (not_lt.mp hky) hyk
    have hev : poisG k =ᶠ[𝓝 y] fun t ↦ Real.sqrt (2 * poisD k t) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      dsimp [poisG]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht.le h).elim
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hG : poisG k y = Real.sqrt (2 * poisD k y) := by
      dsimp [poisG]; exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hlt.le h).elim
    rw [hG]
    field_simp [hy.ne', (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hD_pos)).ne']

private lemma phi_poisG_eq {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    phi (poisG k y) =
      (y ^ k * Real.exp (-y)) * (Real.exp (k : ℝ) / ((k : ℝ) ^ k * Real.sqrt tau)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [phi_def, poisG_sq hk hy]
  dsimp [poisD]
  have hlog : Real.log ((k : ℝ) / y) = Real.log (k : ℝ) - Real.log y :=
    Real.log_div hk_pos.ne' hy.ne'
  have hexp_arg : -(2 * ((k : ℝ) * Real.log ((k : ℝ) / y) - (k : ℝ) + y)) / 2 =
      (k : ℝ) * Real.log y - y + ((k : ℝ) - (k : ℝ) * Real.log (k : ℝ)) := by
    rw [hlog]; ring
  rw [hexp_arg, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_nat_mul,
    Real.exp_nat_mul, Real.exp_log hy, Real.exp_log hk_pos, Real.exp_neg]
  field_simp [(Real.sqrt_pos.mpr tau_pos).ne', (pow_pos hk_pos k).ne']

private lemma continuousOn_poisQ {k : ℕ} (hk : 1 ≤ k) : ContinuousOn (poisQ k) (Ioi 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcont_ne : ContinuousOn (poisQ k) (Ioi 0 \ {(k : ℝ)}) := by
    have hG_cont : ContinuousOn (poisG k) (Ioi 0 \ {(k : ℝ)}) := fun y hy ↦
      (hasDerivAt_poisG hk hy.1 hy.2).continuousAt.continuousWithinAt
    have h1 : ContinuousOn (fun y : ℝ ↦ ((k : ℝ) - y) / (y * poisG k y)) (Ioi 0 \ {(k : ℝ)}) :=
      (continuousOn_const.sub continuousOn_id).div
        (continuousOn_id.mul hG_cont) fun y hy ↦ mul_ne_zero hy.1.ne' (poisG_ne_zero hk hy.1 hy.2)
    exact h1.congr fun y hy ↦ by
      dsimp [poisQ]; exact ite_eq_right_iff.mpr fun h ↦ (hy.2 h).elim
  have hlim_at_k : Tendsto (poisQ k) (𝓝[≠] (k : ℝ)) (𝓝 ((Real.sqrt (k : ℝ))⁻¹)) := by
    have hball : Metric.ball (k : ℝ) (k : ℝ) ⊆ Ioi 0 := fun t ht ↦ by
      simp only [Metric.mem_ball, Real.dist_eq, abs_lt, mem_Ioi] at ht ⊢; linarith [ht.1]
    have hD0 : poisD k (k : ℝ) = 0 := by
      dsimp [poisD]; rw [div_self hk_pos.ne', Real.log_one]; ring
    have hD'' : HasDerivAt (fun t : ℝ ↦ (t - (k : ℝ)) / t) ((k : ℝ)⁻¹) (k : ℝ) :=
      (((hasDerivAt_id' (k : ℝ)).sub_const (k : ℝ)).div (hasDerivAt_id' (k : ℝ))
        hk_pos.ne').congr_deriv (by
          simp only [sub_self, one_mul, zero_mul, sub_zero]; field_simp [hk_pos.ne'])
    have hratio := tendsto_sqrt_ratio_of_hasDerivAt_twice hk_pos hD0 (by simp)
      (fun t ht ↦ hasDerivAt_poisD hk (hball ht)) hD'' (inv_pos.mpr hk_pos)
    rw [inv_inv] at hratio
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] (k : ℝ)) (𝓝 (k : ℝ)) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (a := (k : ℝ)) (s := {(k : ℝ)}ᶜ))
    have hdiv := hratio.div hid hk_pos.ne'
    have hval : Real.sqrt (k : ℝ) / (k : ℝ) = (Real.sqrt (k : ℝ))⁻¹ := by
      calc Real.sqrt (k : ℝ) / (k : ℝ)
        _ = Real.sqrt (k : ℝ) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
          rw [Real.mul_self_sqrt hk_pos.le]
        _ = (Real.sqrt (k : ℝ))⁻¹ := by
          rw [div_mul_cancel_left₀ (Real.sqrt_pos.mpr hk_pos).ne']
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hk_pos), self_mem_nhdsWithin] with y hy hyk
    rw [mem_compl_singleton_iff] at hyk
    dsimp [poisQ, poisG]
    rw [ite_eq_right_iff.mpr fun h ↦ (hyk h).elim]
    rcases lt_or_gt_of_ne hyk with hlt | hgt
    · have hnot : ¬ (k : ℝ) < y := not_lt.mpr hlt.le
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
      field_simp [hy.ne',
        (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) (poisD_pos hk hy hyk))).ne']
      ring
    · have hnot : ¬ y < (k : ℝ) := not_lt.mpr hgt.le
      rw [ite_eq_left_iff.mpr fun h ↦ (h hgt).elim, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      field_simp [hy.ne',
        (Real.sqrt_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) (poisD_pos hk hy hyk))).ne']
      ring
  intro y hy
  by_cases hyk : y = (k : ℝ)
  · subst hyk
    rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hk_pos),
      continuousAt_iff_punctured_nhds]
    dsimp [poisQ]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact hlim_at_k
  · exact (hcont_ne y ⟨hy, hyk⟩).mono_left
      (nhdsWithin_le_of_mem
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (eventually_ne_nhds hyk))))

private lemma strictAntiOn_poisQ {k : ℕ} (hk : 1 ≤ k) : StrictAntiOn (poisQ k) (Ioi 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hQ_deriv : ∀ y > 0, y ≠ (k : ℝ) →
      HasDerivAt (poisQ k)
        (((y - (k : ℝ)) ^ 2 - (k : ℝ) * (poisG k y) ^ 2) / (y ^ 2 * (poisG k y) ^ 3)) y := by
    intro y hy hyk
    have hG_ne := poisG_ne_zero hk hy hyk
    have hd := ((hasDerivAt_const y (k : ℝ)).sub (hasDerivAt_id' y)).div
      ((hasDerivAt_id' y).mul (hasDerivAt_poisG hk hy hyk))
      (mul_ne_zero hy.ne' hG_ne)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_ne_nhds hyk] with t ht
      dsimp [poisQ]; exact ite_eq_right_iff.mpr fun h ↦ (ht h).elim
    · dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
      field_simp [hy.ne', hG_ne]; ring
  have hnum_sign : ∀ y > 0, y ≠ (k : ℝ) →
      (y < (k : ℝ) → (y - (k : ℝ)) ^ 2 - (k : ℝ) * (poisG k y) ^ 2 < 0) ∧
      ((k : ℝ) < y → 0 < (y - (k : ℝ)) ^ 2 - (k : ℝ) * (poisG k y) ^ 2) := by
    intro y hy hyk
    rw [poisG_sq hk hy]
    set g : ℝ → ℝ := fun t : ℝ ↦ (t - (k : ℝ)) ^ 2 - 2 * (k : ℝ) * poisD k t
    have hg_self : g (k : ℝ) = 0 := by
      dsimp [g, poisD]; rw [div_self hk_pos.ne', Real.log_one]; ring
    have hg_deriv : ∀ t > 0, HasDerivAt g (2 * (t - (k : ℝ)) ^ 2 / t) t := by
      intro t ht
      have hd := (((hasDerivAt_id' t).sub_const (k : ℝ)).pow 2).sub
        ((hasDerivAt_poisD hk ht).const_mul (2 * (k : ℝ)))
      refine hd.congr_deriv ?_
      field_simp [ht.ne']; ring
    have hg_left : StrictMonoOn g (Ioc 0 (k : ℝ)) :=
      strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 (k : ℝ))
        (fun t ht ↦ (hg_deriv t ht.1).continuousAt.continuousWithinAt) fun t ht ↦ by
          rw [interior_Ioc] at ht
          exact ⟨_, hg_deriv t ht.1,
            div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne))) ht.1⟩
    have hg_right : StrictMonoOn g (Ici (k : ℝ)) :=
      strictMonoOn_of_hasDerivAt_pos (convex_Ici (k : ℝ))
        (fun t ht ↦ (hg_deriv t (hk_pos.trans_le ht)).continuousAt.continuousWithinAt) fun t ht ↦ by
          rw [interior_Ici] at ht
          exact ⟨_, hg_deriv t (hk_pos.trans ht),
            div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne')))
              (hk_pos.trans ht)⟩
    exact ⟨fun hlt ↦ by
        have h := hg_left ⟨hy, hlt.le⟩ ⟨hk_pos, le_rfl⟩ hlt
        dsimp only [g] at h hg_self; linarith,
      fun hgt ↦ by
        have h := hg_right le_rfl hgt.le hgt
        dsimp only [g] at h hg_self; linarith⟩
  have hcont := continuousOn_poisQ hk
  have hanti_left : StrictAntiOn (poisQ k) (Ioc 0 (k : ℝ)) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Ioc 0 (k : ℝ)) (hcont.mono fun t ht ↦ ht.1) fun t ht ↦ by
      rw [interior_Ioc] at ht
      have hG_pos : 0 < poisG k t := by
        dsimp [poisG]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht.2.le h).elim]
        exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (poisD_pos hk ht.1 ht.2.ne))
      exact ⟨_, hQ_deriv t ht.1 ht.2.ne,
        div_neg_of_neg_of_pos ((hnum_sign t ht.1 ht.2.ne).1 ht.2)
          (mul_pos (pow_pos ht.1 2) (pow_pos hG_pos 3))⟩
  have hanti_right : StrictAntiOn (poisQ k) (Ici (k : ℝ)) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Ici (k : ℝ))
      (hcont.mono fun t ht ↦ hk_pos.trans_le ht) fun t ht ↦ by
        rw [interior_Ici] at ht
        have hG_neg : poisG k t < 0 := by
          dsimp [poisG]; rw [ite_eq_left_iff.mpr fun h ↦ (h (mem_Ioi.mp ht)).elim]
          exact neg_lt_zero.mpr (Real.sqrt_pos.mpr
            (mul_pos (by norm_num) (poisD_pos hk (hk_pos.trans ht) ht.ne')))
        have hG_cube_neg : (poisG k t) ^ 3 < 0 := by
          rw [show (poisG k t) ^ 3 = (poisG k t) ^ 2 * poisG k t by ring]
          exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hG_neg.ne) hG_neg
        exact ⟨_, hQ_deriv t (hk_pos.trans ht) ht.ne',
          div_neg_of_pos_of_neg ((hnum_sign t (hk_pos.trans ht) ht.ne').2 ht)
            (mul_neg_of_pos_of_neg (pow_pos (hk_pos.trans ht) 2) hG_cube_neg)⟩
  intro x hx y hy hxy
  by_cases hxk : x ≤ (k : ℝ)
  · by_cases hyk : y ≤ (k : ℝ)
    · exact hanti_left ⟨hx, hxk⟩ ⟨hy, hyk⟩ hxy
    · push Not at hyk
      exact (hanti_right (a := (k : ℝ)) (b := y) le_rfl hyk.le hyk).trans_le
        (hanti_left.antitoneOn ⟨hx, hxk⟩ ⟨hk_pos, le_rfl⟩ hxk)
  · push Not at hxk
    exact hanti_right (a := x) (b := y) hxk.le (hxk.trans hxy).le hxy

private lemma tendsto_poisG_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (poisG k) (𝓝[>] 0) atTop := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdiv_top : Tendsto (fun y : ℝ ↦ (k : ℝ) / y) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hk_pos tendsto_inv_nhdsGT_zero
  have hD_top : Tendsto (fun y : ℝ ↦ (k : ℝ) * Real.log ((k : ℝ) / y) - (k : ℝ) + y)
      (𝓝[>] 0) atTop :=
    ((Tendsto.const_mul_atTop hk_pos (Real.tendsto_log_atTop.comp hdiv_top)).atTop_add
      (tendsto_const_nhds (x := -(k : ℝ)))).atTop_add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  refine (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    hD_top)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hk_pos] with y hy
  dsimp [poisG]
  exact (ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.2.le h).elim).symm

private lemma tendsto_poisG_atTop {k : ℕ} (hk : 1 ≤ k) : Tendsto (poisG k) atTop atBot := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hD_top : Tendsto (poisD k) atTop atTop := by
    have h1 : Tendsto (fun y : ℝ ↦ y * (1 - (k : ℝ) / y + (k : ℝ) * (Real.log ((k : ℝ) / y) / y)))
        atTop atTop := by
      have hlog_div : Tendsto (fun y : ℝ ↦ Real.log ((k : ℝ) / y) / y) atTop (𝓝 0) := by
        have hrew : ∀ᶠ y : ℝ in atTop,
            Real.log ((k : ℝ) / y) / y = Real.log (k : ℝ) / y - Real.log y / y := by
          filter_upwards [eventually_gt_atTop 0] with y hy
          rw [Real.log_div hk_pos.ne' hy.ne', sub_div]
        refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
        simpa using ((tendsto_const_nhds (x := Real.log (k : ℝ))).div_atTop
          tendsto_id).sub Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have hfac : Tendsto (fun y : ℝ ↦ 1 - (k : ℝ) / y + (k : ℝ) * (Real.log ((k : ℝ) / y) / y))
          atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_id)).add
          (hlog_div.const_mul (k : ℝ))
      exact Tendsto.atTop_mul_pos zero_lt_one tendsto_id hfac
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    dsimp [poisD]
    field_simp [hy.ne']
    ring
  refine (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hD_top))).congr' ?_
  filter_upwards [eventually_gt_atTop (k : ℝ)] with y hy
  dsimp [poisG]
  exact (ite_eq_left_iff.mpr fun h ↦ (h hy).elim).symm

private lemma tendsto_poisQ_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (poisQ k) (𝓝[>] 0) atTop := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hprod : Tendsto (fun y : ℝ ↦ y * poisG k y) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsq : Tendsto (fun y : ℝ ↦ (y * poisG k y) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ ↦
            2 * (k : ℝ) * (y ^ 2 * Real.log (k : ℝ) - y * (y * Real.log y)) -
              2 * (k : ℝ) * y ^ 2 + 2 * y ^ 3) (𝓝[>] 0) (𝓝 0) := by
          have hy_cont : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
          have hylog : Tendsto (fun y : ℝ ↦ y * Real.log y) (𝓝[>] 0) (𝓝 0) := by
            simpa using Real.continuous_mul_log.continuousAt.tendsto.mono_left
              (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
          simpa using (((hy_cont.pow 2).mul_const (Real.log (k : ℝ))).sub
            (hy_cont.mul hylog)).const_mul (2 * (k : ℝ)) |>.sub
            ((hy_cont.pow 2).const_mul (2 * (k : ℝ))) |>.add
            ((hy_cont.pow 3).const_mul 2)
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [mem_Ioi] at hy
        rw [mul_pow, poisG_sq hk hy]
        dsimp [poisD]
        rw [Real.log_div hk_pos.ne' hy.ne']
        ring
      have hpos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 ≤ y * poisG k y := by
        filter_upwards [Ioo_mem_nhdsGT hk_pos] with y hy
        dsimp [poisG]
        rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.2.le h).elim]
        exact mul_nonneg hy.1.le (Real.sqrt_nonneg _)
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr' ?_
      filter_upwards [hpos] with y hy
      rw [Function.comp_apply, Real.sqrt_sq hy]
    · filter_upwards [Ioo_mem_nhdsGT hk_pos] with y hy
      rw [mem_Ioi]
      dsimp [poisG]
      rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hy.2.le h).elim]
      exact mul_pos hy.1 (Real.sqrt_pos.mpr
        (mul_pos (by norm_num) (poisD_pos hk hy.1 hy.2.ne)))
  have hnum : Tendsto (fun y : ℝ ↦ (k : ℝ) - y) (𝓝[>] 0) (𝓝 (k : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (k : ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  refine (Tendsto.pos_mul_atTop hk_pos hnum (tendsto_inv_nhdsGT_zero.comp hprod)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hk_pos] with y hy
  dsimp [poisQ]
  rw [ite_eq_right_iff.mpr fun h ↦ (hy.2.ne h).elim]
  ring

private lemma tendsto_poisQ_atTop {k : ℕ} (hk : 1 ≤ k) : Tendsto (poisQ k) atTop (𝓝 0) := by
  have hnum : Tendsto (fun y : ℝ ↦ (k : ℝ) / y - 1) atTop (𝓝 (-1)) := by
    simpa using ((tendsto_const_nhds (x := (k : ℝ))).div_atTop tendsto_id).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  refine (hnum.div_atBot (tendsto_poisG_atTop hk)).congr' ?_
  filter_upwards [eventually_gt_atTop (k : ℝ)] with y hy
  dsimp [poisQ]
  rw [ite_eq_right_iff.mpr fun h ↦ (hy.ne' h).elim]
  have hy_pos : 0 < y := (Nat.cast_pos.mpr hk).trans hy
  field_simp [hy_pos.ne']

private lemma poisson_Phi_lt_Iic {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    Phi (poissonSignedLogLik (r : ℝ) k) <
      (ProbabilityTheory.poissonMeasure r).real (Set.Iic k) := by
  cases k with
  | zero =>
    have hset : (Set.Iic (0 : ℕ) : Set ℕ) = {0} := by
      ext j; simp
    rw [hset, ProbabilityTheory.poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, poissonSignedLogLik_def]
    dsimp only
    rw [Nat.cast_zero, zero_div, Real.log_zero, zero_mul, sub_zero, zero_add]
    have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
    rw [ite_eq_left_iff.mpr fun h ↦ (h hr_pos).elim]
    have hle := Phi_neg_le_half_exp (Real.sqrt_nonneg (2 * (r : ℝ)))
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (r : ℝ)),
      show -(2 * (r : ℝ)) / 2 = -(r : ℝ) by ring] at hle
    have hhalf : (1 / 2 : ℝ) * Real.exp (-(r : ℝ)) < Real.exp (-(r : ℝ)) := by
      nlinarith [Real.exp_pos (-(r : ℝ))]
    exact hle.trans_lt hhalf
  | succ m =>
    set k := m + 1
    have hk : 1 ≤ k := Nat.succ_pos m
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    set f : ℝ → ℝ := fun y ↦
      (1 - TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) y) - Phi (poisG k y)
    have hf_lim0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have hreg0 : Tendsto (TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have hc := (TauCeti.continuous_regularizedGamma ((k + 1 : ℕ) : ℝ)).tendsto 0
        rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl] at hc
        exact hc.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
      have hPhi0 : Tendsto (fun y : ℝ ↦ Phi (poisG k y)) (𝓝[>] 0) (𝓝 1) := by
        have h1 : Tendsto (fun u : ℝ ↦ 1 - Phi (-u)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun u : ℝ ↦ Phi (-u)) atTop (𝓝 0) := by
            have hexp0 : Tendsto (fun u : ℝ ↦ Real.exp (-(u ^ 2) / 2)) atTop (𝓝 0) := by
              refine Real.tendsto_exp_atBot.comp ?_
              exact Filter.tendsto_atTop_atBot.mpr fun b ↦ ⟨max 1 (-2 * b), fun u hu ↦ by
                have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
                have hub : -2 * b ≤ u := (le_max_right _ _).trans hu
                nlinarith⟩
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
              (by simpa using hexp0.const_mul (1 / 2 : ℝ))
              (Eventually.of_forall fun u ↦ (Phi_pos _).le)
              ((eventually_ge_atTop (0 : ℝ)).mono fun u hu ↦ Phi_neg_le_half_exp hu)
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        have h2 := h1.comp (tendsto_poisG_nhdsGT_zero hk)
        refine h2.congr' (Eventually.of_forall fun y ↦ ?_)
        rw [Function.comp_apply, Phi_neg]; ring
      simpa [f] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hreg0).sub hPhi0
    have hf_limTop : Tendsto f atTop (𝓝 0) := by
      have hregTop : Tendsto (TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) :=
        TauCeti.tendsto_regularizedGamma_atTop (by positivity)
      have hPhiTop : Tendsto (fun y : ℝ ↦ Phi (poisG k y)) atTop (𝓝 0) := by
        refine squeeze_zero' (g := fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(poisG k y) ^ 2 / 2))
          (Eventually.of_forall fun _ ↦ (Phi_pos _).le) ?_ ?_
        · filter_upwards [eventually_gt_atTop (k : ℝ)] with y hy
          have hneg : poisG k y ≤ 0 := by
            dsimp [poisG]; rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
            exact neg_nonpos.mpr (Real.sqrt_nonneg _)
          have hle := Phi_neg_le_half_exp (neg_nonneg.mpr hneg)
          rw [neg_neg, neg_sq] at hle
          exact hle
        · have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-(poisG k y) ^ 2 / 2)) atTop (𝓝 0) := by
            refine Real.tendsto_exp_atBot.comp ?_
            exact Filter.tendsto_atBot.mpr fun b ↦
              ((tendsto_poisG_atTop hk).eventually_lt_atBot (-max 1 (-2 * b))).mono fun y hy ↦ by
                have hy1 : poisG k y < -1 := lt_of_lt_of_le hy (neg_le_neg (le_max_left _ _))
                have hyb : poisG k y < 2 * b := by
                  linarith [le_max_right (1 : ℝ) (-2 * b)]
                have hsq : -(poisG k y) < (poisG k y) ^ 2 := by nlinarith
                linarith
          simpa using hexp0.const_mul (1 / 2 : ℝ)
      simpa [f] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hregTop).sub hPhiTop
    set Ck : ℝ := Real.exp (k : ℝ) / ((k : ℝ) ^ k * Real.sqrt tau)
    have hCk_pos : 0 < Ck := div_pos (Real.exp_pos _)
      (mul_pos (pow_pos hk_pos k) (Real.sqrt_pos.mpr tau_pos))
    have hfac_pos : 0 < ((k.factorial : ℝ))⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
    have hf_deriv : ∀ y > 0, y ≠ (k : ℝ) →
        HasDerivAt f ((y ^ k * Real.exp (-y)) * (Ck * poisQ k y - ((k.factorial : ℝ))⁻¹)) y := by
      intro y hy hyk
      have hreg :=
        TauCeti.hasDerivAt_regularizedGamma (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hy
      have hG := hasDerivAt_poisG hk hy hyk
      have hPhi := (hasDerivAt_Phi (poisG k y)).comp y hG
      have hd := ((hasDerivAt_const y (1 : ℝ)).sub hreg).sub hPhi
      refine hd.congr_deriv ?_
      have hgam : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k.factorial : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
      have hpow : y ^ (((k + 1 : ℕ) : ℝ) - 1) = y ^ k := by
        push_cast; rw [add_sub_cancel_right, Real.rpow_natCast]
      rw [hgam, hpow, phi_poisG_eq hk hy]
      dsimp [poisQ, Ck]
      rw [ite_eq_right_iff.mpr fun h ↦ (hyk h).elim]
      field_simp [hy.ne', (poisG_ne_zero hk hy hyk),
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      ring
    have hf_cont : ContinuousOn f (Ioi 0) := by
      have hG_cont : ContinuousOn (poisG k) (Ioi 0) := by
        intro y hy
        by_cases hyk : y = (k : ℝ)
        · subst hyk
          rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hk_pos),
            continuousAt_iff_punctured_nhds]
          have hG0 : poisG k (k : ℝ) = 0 := by
            dsimp [poisG, poisD]; rw [div_self hk_pos.ne', Real.log_one]; simp
          rw [hG0]
          have hsq0 : Tendsto (fun t : ℝ ↦ (poisG k t) ^ 2) (𝓝[≠] (k : ℝ)) (𝓝 0) := by
            have hD0 : Tendsto (poisD k) (𝓝[≠] (k : ℝ)) (𝓝 0) := by
              have hc : ContinuousAt (poisD k) (k : ℝ) :=
                (hasDerivAt_poisD hk hk_pos).continuousAt
              have hDk : poisD k (k : ℝ) = 0 := by
                dsimp [poisD]; rw [div_self hk_pos.ne', Real.log_one]; ring
              rw [← hDk]; exact hc.tendsto.mono_left
                (nhdsWithin_le_nhds (a := (k : ℝ)) (s := {(k : ℝ)}ᶜ))
            simpa using (hD0.const_mul 2).congr' (by
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hk_pos)] with t ht
              exact (poisG_sq hk ht).symm)
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
          rw [Real.sqrt_zero] at hsqrt
          refine hsqrt.congr' (Eventually.of_forall fun t ↦ ?_)
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
        · exact (hasDerivAt_poisG hk hy hyk).continuousAt.continuousWithinAt
      have hPhi_cont : Continuous Phi :=
        continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_Phi t).continuousAt
      exact ((continuous_const.sub
        (TauCeti.continuous_regularizedGamma _)).continuousOn).sub
        (hPhi_cont.comp_continuousOn hG_cont)
    have hexists_cross : ∃ y₀ > 0, poisQ k y₀ = ((k.factorial : ℝ))⁻¹ / Ck := by
      set target := ((k.factorial : ℝ))⁻¹ / Ck
      have ht_pos : 0 < target := div_pos hfac_pos hCk_pos
      obtain ⟨y₁, hy₁_gt, hy₁⟩ := (((tendsto_poisQ_nhdsGT_zero hk).eventually
        (eventually_gt_atTop target)).and (Ioo_mem_nhdsGT hk_pos)).exists
      obtain ⟨y₂, hy₂_lt, hy₂_gt_y₁⟩ := (((tendsto_poisQ_atTop hk).eventually
        (eventually_lt_nhds ht_pos)).and (eventually_gt_atTop y₁)).exists
      obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := intermediate_value_Icc' hy₂_gt_y₁.le
        ((continuousOn_poisQ hk).mono fun t ht ↦ hy₁.1.trans_le ht.1)
        ⟨hy₂_lt.le, hy₁_gt.le⟩
      exact ⟨y₀, hy₁.1.trans_le hy₀_mem.1, hy₀_eq⟩
    obtain ⟨y₀, hy₀_pos, hy₀_eq⟩ := hexists_cross
    have hanti_Q := strictAntiOn_poisQ hk
    have hf_pos_all := pos_of_unimodal_Ioi (u_exc := (k : ℝ)) hy₀_pos hf_cont
      (fun y hy hyk ↦ by
        have hQ_gt : ((k.factorial : ℝ))⁻¹ < Ck * poisQ k y := by
          have := hanti_Q hy.1 hy₀_pos hy.2
          rw [hy₀_eq] at this
          exact (div_lt_iff₀' hCk_pos).mp this
        exact ⟨_, hf_deriv y hy.1 hyk,
          mul_pos (mul_pos (pow_pos hy.1 k) (Real.exp_pos _)) (sub_pos.mpr hQ_gt)⟩)
      (fun y hy hyk ↦ by
        have hy_pos : 0 < y := hy₀_pos.trans hy
        have hQ_lt : Ck * poisQ k y < ((k.factorial : ℝ))⁻¹ := by
          have := hanti_Q hy₀_pos hy_pos hy
          rw [hy₀_eq] at this
          exact (lt_div_iff₀' hCk_pos).mp this
        exact ⟨_, hf_deriv y hy_pos hyk,
          mul_neg_of_pos_of_neg (mul_pos (pow_pos hy_pos k) (Real.exp_pos _))
            (sub_neg.mpr hQ_lt)⟩)
      hf_lim0 le_rfl hf_limTop le_rfl
    have hfr := hf_pos_all (r : ℝ) (NNReal.coe_pos.mpr hr)
    have hG_eq : poissonSignedLogLik (r : ℝ) k = poisG k (r : ℝ) := by
      rw [poissonSignedLogLik_def]; rfl
    rw [poissonMeasure_real_Iic_eq_one_sub_regularizedGamma hr k, hG_eq]
    dsimp [f] at hfr
    linarith

/-- **Corollary 12 & Theorem 5 (Poisson case)** (`arXiv:1402.0092v1`, lines 521–528 & 645–647):
for every `r > 0` and `k ∈ ℕ`,
`Pr(Pois(r) < k) < Φ(G_{Pois(r)}(k)) < Pr(Pois(r) ≤ k)`. -/
theorem poisson_intersection_property {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real (Set.Iio k) <
      Phi (poissonSignedLogLik (r : ℝ) k) ∧
    Phi (poissonSignedLogLik (r : ℝ) k) <
      (ProbabilityTheory.poissonMeasure r).real (Set.Iic k) :=
  ⟨poisson_Iio_lt_Phi hr k, poisson_Phi_lt_Iic hr k⟩

/-- Non-strict form of the Poisson intersection inequality (`arXiv:1402.0092v1`, Corollary 12). -/
theorem poisson_intersection_property_le {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real (Set.Iio k) ≤
      Phi (poissonSignedLogLik (r : ℝ) k) ∧
    Phi (poissonSignedLogLik (r : ℝ) k) ≤
      (ProbabilityTheory.poissonMeasure r).real (Set.Iic k) :=
  ⟨(poisson_intersection_property hr k).1.le, (poisson_intersection_property hr k).2.le⟩

end

end Papers.arxiv_1402_0092
