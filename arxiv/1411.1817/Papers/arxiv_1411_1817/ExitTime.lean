module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanial Burch, Marta D'Elia, R. B.
   Lehoucq, "The exit-time problem for a Markov jump process", arXiv:1411.1817 (v1),
   https://arxiv.org/abs/1411.1817, DOI: https://doi.org/10.1140/epjst/e2014-02331-7. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1411_1817.ExitTime.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mass Dissipation, Probability Conservation, Exit-Time Moments, and Continuum Witness

This module completes the formalization of Section 8 (the exit-time problem) of Nathanial Burch,
Marta D'Elia, and R. B. Lehoucq, *The exit-time problem for a Markov jump process*
(`arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under standard Lean axioms,
building on and re-exporting `Papers.arxiv_1411_1817.ExitTime.Basic`.

## Main declarations

* **Mass dissipation, probability conservation, and flux identity**:
  `integral_confinedMasterOp_domain_eq_neg_flux`,
  `hasDerivAt_integral_exitDensity_eq_neg_flux`, `deriv_integral_exitDensity_nonpos`,
  `deriv_integral_exitDensity_neg`, `one_sub_integral_exitDensity_eq_flux`,
  `integral_exitDensity_empty_eq_one`, `absorbedMass`, and
  `integral_exitDensity_add_absorbedMass_eq_one`.
* **Layer-cake moments, mean exit time, and moment PDE hierarchy**:
  `lintegral_rpow_eq_lintegral_ofReal_mul_meas_lt`, `exitMoment`, `meanExitTime`,
  `totalMeanExitTime`, `IsBackwardExitSurvivalSolution`,
  `backwardMasterOp_exitMoment_one_eq_neg_one`, `backwardMasterOp_exitMoment_succ_eq`,
  `integral_mul_exitDensity_eq_integral_backward`, and
  `integral_init_mul_exitMoment_one_eq_totalMeanExitTime`.
* **Closed-form continuum witness and formalization note counterexamples**:
  `benchKernel`, `benchInitDensity`, `benchExitDensity`, `benchMoment`,
  `benchExitDensity_isSolution`, `benchExitDensity_identities`,
  `not_deriv_integral_exitDensity_lt_zero_empty`, and `not_exitCDF_eq_paper_display_swapped`.

## Source correspondence

* Section 8, lines 458–476 (mass dissipation, conservation, and exit CDF):
  `hasDerivAt_integral_exitDensity_eq_neg_flux`, `one_sub_integral_exitDensity_eq_flux`,
  `absorbedMass`, `integral_exitDensity_add_absorbedMass_eq_one`.
* Section 8, Eq. (18) and lines 478–490 (mean exit time and moments):
  `lintegral_rpow_eq_lintegral_ofReal_mul_meas_lt`, `exitMoment`, `meanExitTime`,
  `totalMeanExitTime`, `backwardMasterOp_exitMoment_one_eq_neg_one`,
  `backwardMasterOp_exitMoment_succ_eq`, `integral_init_mul_exitMoment_one_eq_totalMeanExitTime`.

## Formalization notes

* Section 8 of `rblehou-bcmg14-paper.tex` (`arXiv:1411.1817v1`),
  line 462: the displayed time derivative of the remaining mass asserts strict negativity
  `< 0` unconditionally, which fails when $\Omega_d = \emptyset$ (a special case explicitly
  included at line 437), where the remaining mass is constant and its derivative is `0`. See
  `not_deriv_integral_exitDensity_lt_zero_empty`.
* Section 8, line 473: the time-integrated flux formula writes
  $\int_0^t \int_\Omega \int_{\Omega_d} u(y, s) \gamma(y, z)\,dy\,dz\,ds$ with the inner
  differential `dy` over $\Omega_d$ and outer `dz` over $\Omega$, evaluating $u(y, s) = 0$ on
  $\Omega_d$ and making the right-hand side identically `0`. The corrected differential order is
  `dz\,dy\,ds` (equivalently `u(y, s)\gamma(y, z)` integrated over $y \in \Omega$ and
  $z \in \Omega_d$), proved in `one_sub_integral_exitDensity_eq_flux` and refuted for the printed
  order in `not_exitCDF_eq_paper_display_swapped`.
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory _root_.Set
open _root_.TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Part 4: Mass dissipation, probability conservation, and exit CDF flux identity -/

section MassDissipationAndConservation

variable {E : Type*}

/-- Integrating the exit-problem operator over $\Omega$ eliminates self-interaction on $\Omega$
and yields the negative boundary exit flux into $\Omega_d$ whenever $u = 0$ on $\Omega_d$. -/
theorem integral_confinedMasterOp_domain_eq_neg_flux [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {Ω Ω_d : Set E} (hΩ_d : MeasurableSet Ω_d)
    (hdisj : Disjoint Ω Ω_d) {γ : E → E → ℝ} {u : E → ℝ} (hu_d : ∀ y ∈ Ω_d, u y = 0)
    (hint_ΩΩ : IntegrableOn (Function.uncurry fun x y ↦ u y * γ y x - u x * γ x y)
      (Ω ×ˢ Ω) (μ.prod μ))
    (hint_Ωd : IntegrableOn (Function.uncurry fun x y ↦ u x * γ x y) (Ω ×ˢ Ω_d) (μ.prod μ)) :
    ∫ x in Ω, confinedMasterOp μ (Ω ∪ Ω_d) γ u x ∂μ =
      -∫ x in Ω, ∫ y in Ω_d, u x * γ x y ∂μ ∂μ := by
  have hΩΩ' : Integrable (Function.uncurry fun x y ↦ u y * γ y x - u x * γ x y)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
    have h := hint_ΩΩ
    rwa [IntegrableOn, ← Measure.prod_restrict] at h
  have hΩd' : Integrable (Function.uncurry fun x y ↦ -(u x * γ x y))
      ((μ.restrict Ω).prod (μ.restrict Ω_d)) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_Ωd
    exact hint_Ωd.neg
  have hae : ∀ᵐ x ∂μ.restrict Ω,
      confinedMasterOp μ (Ω ∪ Ω_d) γ u x =
        confinedMasterOp μ Ω γ u x + ∫ y in Ω_d, -(u x * γ x y) ∂μ := by
    filter_upwards [hΩΩ'.prod_right_ae, hΩd'.prod_right_ae] with x hxΩ hxΩd
    dsimp only [Function.uncurry] at hxΩ hxΩd
    have hxΩd' : IntegrableOn (fun y ↦ u y * γ y x - u x * γ x y) Ω_d μ := by
      refine hxΩd.congr (ae_restrict_of_forall_mem hΩ_d fun y hy ↦ ?_)
      simp [hu_d y hy]
    rw [confinedMasterOp_apply, setIntegral_union hdisj hΩ_d hxΩ hxΩd', confinedMasterOp_apply]
    congr 1
    refine setIntegral_congr_fun hΩ_d fun y hy ↦ ?_
    simp [hu_d y hy]
  have h1 : Integrable (fun x ↦ confinedMasterOp μ Ω γ u x) (μ.restrict Ω) := by
    simpa only [Function.uncurry, confinedMasterOp_apply] using hΩΩ'.integral_prod_left
  have h2 : Integrable (fun x ↦ ∫ y in Ω_d, -(u x * γ x y) ∂μ) (μ.restrict Ω) := by
    simpa only [Function.uncurry] using hΩd'.integral_prod_left
  rw [integral_congr_ae hae, integral_add h1 h2, integral_confinedMasterOp_eq_zero hint_ΩΩ,
    zero_add]
  simp_rw [integral_neg]

private lemma aeStronglyMeasurable_confinedMasterOp_domain [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {Ω Ω_d : Set E} (hΩ_d : MeasurableSet Ω_d) (hdisj : Disjoint Ω Ω_d)
    {γ : E → E → ℝ} {u : E → ℝ} (hu_d : ∀ y ∈ Ω_d, u y = 0)
    (hint_ΩΩ : IntegrableOn (Function.uncurry fun x y ↦ u y * γ y x - u x * γ x y)
      (Ω ×ˢ Ω) (μ.prod μ))
    (hint_Ωd : IntegrableOn (Function.uncurry fun x y ↦ u x * γ x y) (Ω ×ˢ Ω_d) (μ.prod μ)) :
    AEStronglyMeasurable (fun x ↦ confinedMasterOp μ (Ω ∪ Ω_d) γ u x) (μ.restrict Ω) := by
  have hΩΩ' : Integrable (Function.uncurry fun x y ↦ u y * γ y x - u x * γ x y)
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at hint_ΩΩ
  have hΩd' : Integrable (Function.uncurry fun x y ↦ -(u x * γ x y))
      ((μ.restrict Ω).prod (μ.restrict Ω_d)) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_Ωd; exact hint_Ωd.neg
  have h1 : Integrable (fun x ↦ confinedMasterOp μ Ω γ u x) (μ.restrict Ω) := by
    simpa only [Function.uncurry, confinedMasterOp_apply] using hΩΩ'.integral_prod_left
  have h2 : Integrable (fun x ↦ ∫ y in Ω_d, -(u x * γ x y) ∂μ) (μ.restrict Ω) := by
    simpa only [Function.uncurry] using hΩd'.integral_prod_left
  refine (h1.add h2).aestronglyMeasurable.congr ?_
  filter_upwards [hΩΩ'.prod_right_ae, hΩd'.prod_right_ae] with x hxΩ hxΩd
  dsimp only [Function.uncurry, Pi.add_apply] at hxΩ hxΩd ⊢
  have hxΩd' : IntegrableOn (fun y ↦ u y * γ y x - u x * γ x y) Ω_d μ :=
    hxΩd.congr (ae_restrict_of_forall_mem hΩ_d fun y hy ↦ by simp [hu_d y hy])
  rw [eq_comm, confinedMasterOp_apply, setIntegral_union hdisj hΩ_d hxΩ hxΩd',
    ← confinedMasterOp_apply]
  congr 1
  refine setIntegral_congr_fun hΩ_d fun y hy ↦ ?_
  simp [hu_d y hy]

private lemma hasDerivAt_integral_exitDensity_on_Ioo [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {Ω Ω_d : Set E} (hΩ : MeasurableSet Ω) (hΩ_d : MeasurableSet Ω_d)
    (hdisj : Disjoint Ω Ω_d) {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {a b s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Ioo a b)
    (hu_int : ∀ r ∈ Ioo a b, IntegrableOn (fun x ↦ u x r) Ω μ)
    {bound : E → ℝ} (hbound_int : IntegrableOn bound Ω μ)
    (hbound_le : ∀ r ∈ Ioo a b, ∀ x ∈ Ω,
      |confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y r) x| ≤ bound x)
    (hprod_Ω : IntegrableOn (Function.uncurry fun x y ↦ u y s * γ y x - u x s * γ x y)
      (Ω ×ˢ Ω) (μ.prod μ))
    (hprod_Ωd : IntegrableOn (Function.uncurry fun x y ↦ u x s * γ x y) (Ω ×ˢ Ω_d) (μ.prod μ)) :
    HasDerivAt (fun r ↦ ∫ x in Ω, u x r ∂μ)
      (-∫ x in Ω, ∫ y in Ω_d, u x s * γ x y ∂μ ∂μ) s := by
  let F : ℝ → E → ℝ := fun r x ↦ u x r
  let F' : ℝ → E → ℝ := fun r x ↦ confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y r) x
  have hs_nhd : Ioo a b ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
  have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) (μ.restrict Ω) :=
    Filter.Eventually.mono hs_nhd fun r hr ↦ (hu_int r hr).aestronglyMeasurable
  have hF_int : Integrable (F s) (μ.restrict Ω) := hu_int s hs
  have hs_nonneg : 0 ≤ s := ha.trans hs.1.le
  have hF'_meas : AEStronglyMeasurable (F' s) (μ.restrict Ω) :=
    aeStronglyMeasurable_confinedMasterOp_domain hΩ_d hdisj
      (fun y hy ↦ hu.volume_constraint hs_nonneg hy) hprod_Ω hprod_Ωd
  have h_le : ∀ᵐ x ∂μ.restrict Ω, ∀ r ∈ Ioo a b, ‖F' r x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem hΩ] with x hx r hr
    simpa [Real.norm_eq_abs, F'] using hbound_le r hr x hx
  have h_diff : ∀ᵐ x ∂μ.restrict Ω, ∀ r ∈ Ioo a b, HasDerivAt (F · x) (F' r x) r := by
    filter_upwards [ae_restrict_mem hΩ] with x hx r hr
    exact hu.hasDerivAt_pde (ha.trans hr.1.le) hx
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhd hF_meas hF_int hF'_meas
    h_le hbound_int h_diff).2
  have hflux : ∫ x in Ω, F' s x ∂μ = -∫ x in Ω, ∫ y in Ω_d, u x s * γ x y ∂μ ∂μ :=
    integral_confinedMasterOp_domain_eq_neg_flux hΩ_d hdisj
      (fun y hy ↦ hu.volume_constraint hs_nonneg hy) hprod_Ω hprod_Ωd
  rwa [hflux] at key

/-- **Mass dissipation rate identity**: for any `IsExitDensitySolution` satisfying Leibniz
domination and product integrability on $\Omega \times \Omega$ and $\Omega \times \Omega_d$,
the time derivative of the remaining mass $\int_\Omega u(x, t)\,d\mu(x)$ at any $t > 0$ equals
the negative outward jump flux $-\int_\Omega \int_{\Omega_d} u(x, t)\gamma(x, y)\,d\mu(y)\,
d\mu(x)$. -/
theorem hasDerivAt_integral_exitDensity_eq_neg_flux [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {Ω Ω_d : Set E} (hΩ : MeasurableSet Ω) (hΩ_d : MeasurableSet Ω_d)
    (hdisj : Disjoint Ω Ω_d) {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {t : ℝ} (ht : 0 < t)
    (hu_int : ∀ s ∈ Ioo 0 (t + 1), IntegrableOn (fun x ↦ u x s) Ω μ)
    (hbound : ∃ bound : E → ℝ, IntegrableOn bound Ω μ ∧
      ∀ s ∈ Ioo 0 (t + 1), ∀ x ∈ Ω,
        |confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y s) x| ≤ bound x)
    (hprod_Ω : IntegrableOn (Function.uncurry fun x y ↦ u y t * γ y x - u x t * γ x y)
      (Ω ×ˢ Ω) (μ.prod μ))
    (hprod_Ωd : IntegrableOn (Function.uncurry fun x y ↦ u x t * γ x y)
      (Ω ×ˢ Ω_d) (μ.prod μ)) :
    HasDerivAt (fun s ↦ ∫ x in Ω, u x s ∂μ)
      (-∫ x in Ω, ∫ y in Ω_d, u x t * γ x y ∂μ ∂μ) t := by
  rcases hbound with ⟨bound, hbound_int, hbound_le⟩
  exact hasDerivAt_integral_exitDensity_on_Ioo hΩ hΩ_d hdisj hu le_rfl ⟨ht, lt_add_one t⟩
    hu_int hbound_int hbound_le hprod_Ω hprod_Ωd

/-- Nonpositivity of the remaining-mass time derivative when $u \ge 0$ on $\Omega$ and
$\gamma \ge 0$ on $\Omega \times \Omega_d$. -/
theorem deriv_integral_exitDensity_nonpos [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {Ω Ω_d : Set E} (hΩ : MeasurableSet Ω) (hΩ_d : MeasurableSet Ω_d)
    (hdisj : Disjoint Ω Ω_d) {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {t : ℝ} (ht : 0 < t)
    (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x t) (hγ_nonneg : ∀ x ∈ Ω, ∀ y ∈ Ω_d, 0 ≤ γ x y)
    (hu_int : ∀ s ∈ Ioo 0 (t + 1), IntegrableOn (fun x ↦ u x s) Ω μ)
    (hbound : ∃ bound : E → ℝ, IntegrableOn bound Ω μ ∧
      ∀ s ∈ Ioo 0 (t + 1), ∀ x ∈ Ω,
        |confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y s) x| ≤ bound x)
    (hprod_Ω : IntegrableOn (Function.uncurry fun x y ↦ u y t * γ y x - u x t * γ x y)
      (Ω ×ˢ Ω) (μ.prod μ))
    (hprod_Ωd : IntegrableOn (Function.uncurry fun x y ↦ u x t * γ x y)
      (Ω ×ˢ Ω_d) (μ.prod μ)) :
    deriv (fun s ↦ ∫ x in Ω, u x s ∂μ) t ≤ 0 := by
  have hd := hasDerivAt_integral_exitDensity_eq_neg_flux hΩ hΩ_d hdisj hu ht hu_int hbound
    hprod_Ω hprod_Ωd
  rw [hd.deriv]
  refine neg_nonpos.mpr (setIntegral_nonneg hΩ fun x hx ↦ ?_)
  exact setIntegral_nonneg hΩ_d fun y hy ↦ mul_nonneg (hu_nonneg x hx) (hγ_nonneg x hx y hy)

/-- Strict negativity of the remaining-mass time derivative whenever the boundary exit flux is
strictly positive. -/
theorem deriv_integral_exitDensity_neg [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {Ω Ω_d : Set E} (hΩ : MeasurableSet Ω) (hΩ_d : MeasurableSet Ω_d)
    (hdisj : Disjoint Ω Ω_d) {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {t : ℝ} (ht : 0 < t)
    (hflux_pos : 0 < ∫ x in Ω, ∫ y in Ω_d, u x t * γ x y ∂μ ∂μ)
    (hu_int : ∀ s ∈ Ioo 0 (t + 1), IntegrableOn (fun x ↦ u x s) Ω μ)
    (hbound : ∃ bound : E → ℝ, IntegrableOn bound Ω μ ∧
      ∀ s ∈ Ioo 0 (t + 1), ∀ x ∈ Ω,
        |confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y s) x| ≤ bound x)
    (hprod_Ω : IntegrableOn (Function.uncurry fun x y ↦ u y t * γ y x - u x t * γ x y)
      (Ω ×ˢ Ω) (μ.prod μ))
    (hprod_Ωd : IntegrableOn (Function.uncurry fun x y ↦ u x t * γ x y)
      (Ω ×ˢ Ω_d) (μ.prod μ)) :
    deriv (fun s ↦ ∫ x in Ω, u x s ∂μ) t < 0 := by
  have hd := hasDerivAt_integral_exitDensity_eq_neg_flux hΩ hΩ_d hdisj hu ht hu_int hbound
    hprod_Ω hprod_Ωd
  rw [hd.deriv]
  linarith

/-- **Integral exit-time CDF flux identity**: for every $t \ge 0$,
$1 - \int_\Omega u(x, t)\,d\mu(x) = \int_0^t \int_\Omega \int_{\Omega_d} u(x, s)\gamma(x, y)\,
d\mu(y)\,d\mu(x)\,ds$. -/
theorem one_sub_integral_exitDensity_eq_flux [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {Ω Ω_d : Set E} (hΩ : MeasurableSet Ω) (hΩ_d : MeasurableSet Ω_d) (hdisj : Disjoint Ω Ω_d)
    {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {t : ℝ} (ht : 0 ≤ t)
    (hu_int : ∀ s ∈ Icc 0 t, IntegrableOn (fun x ↦ u x s) Ω μ)
    (hbound : ∃ bound : E → ℝ, IntegrableOn bound Ω μ ∧
      ∀ s ∈ Icc 0 t, ∀ x ∈ Ω,
        |confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y s) x| ≤ bound x)
    (hprod_Ω : ∀ s ∈ Icc 0 t,
      IntegrableOn (Function.uncurry fun x y ↦ u y s * γ y x - u x s * γ x y)
        (Ω ×ˢ Ω) (μ.prod μ))
    (hprod_Ωd : ∀ s ∈ Icc 0 t,
      IntegrableOn (Function.uncurry fun x y ↦ u x s * γ x y) (Ω ×ˢ Ω_d) (μ.prod μ)) :
    1 - ∫ x in Ω, u x t ∂μ = ∫ s in (0 : ℝ)..t, ∫ x in Ω, ∫ y in Ω_d, u x s * γ x y ∂μ ∂μ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : ∫ x in Ω, u x 0 ∂μ = 1 := by
      rw [setIntegral_congr_fun hΩ (fun x hx ↦ hu.init_eq hx), hu.integral_init]
    simp [h0]
  · rcases hbound with ⟨bound, hbound_int, hbound_le⟩
    let M : ℝ → ℝ := fun s ↦ ∫ x in Ω, u x s ∂μ
    let flux : ℝ → ℝ := fun s ↦ ∫ x in Ω, ∫ y in Ω_d, u x s * γ x y ∂μ ∂μ
    have hM0 : M 0 = 1 := by
      dsimp only [M]
      rw [setIntegral_congr_fun hΩ (fun x hx ↦ hu.init_eq hx), hu.integral_init]
    have h_deriv_Ioo : ∀ s ∈ Ioo 0 t, HasDerivAt M (-flux s) s := fun s hs ↦
      hasDerivAt_integral_exitDensity_on_Ioo hΩ hΩ_d hdisj hu le_rfl hs
        (fun r hr ↦ hu_int r ⟨hr.1.le, hr.2.le⟩) hbound_int
        (fun r hr x hx ↦ hbound_le r ⟨hr.1.le, hr.2.le⟩ x hx)
        (hprod_Ω s ⟨hs.1.le, hs.2.le⟩) (hprod_Ωd s ⟨hs.1.le, hs.2.le⟩)
    have h_dom : ∃ dom : E → ℝ, IntegrableOn dom Ω μ ∧
        ∀ s ∈ Icc 0 t, ∀ x ∈ Ω, ‖u x s‖ ≤ dom x := by
      refine ⟨fun x ↦ ‖u x 0‖ + t * bound x,
        (hu_int 0 ⟨le_rfl, ht_pos.le⟩).norm.add (hbound_int.const_mul t),
        fun s hs x hx ↦ ?_⟩
      have h_mvt : ‖u x s - u x 0‖ ≤ bound x * |s - 0| :=
        (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r (hr : r ∈ Icc 0 t) ↦ (hu.hasDerivAt_pde hr.1 hx).hasDerivWithinAt)
          (fun r hr ↦ by simpa [Real.norm_eq_abs] using hbound_le r hr x hx)
          ⟨le_rfl, ht_pos.le⟩ hs
      rw [sub_zero, abs_of_nonneg hs.1] at h_mvt
      have h_bound_nonneg : 0 ≤ bound x :=
        (abs_nonneg _).trans (hbound_le 0 ⟨le_rfl, ht_pos.le⟩ x hx)
      calc ‖u x s‖ = ‖(u x s - u x 0) + u x 0‖ := by ring_nf
        _ ≤ ‖u x s - u x 0‖ + ‖u x 0‖ := norm_add_le _ _
        _ ≤ bound x * s + ‖u x 0‖ := add_le_add h_mvt le_rfl
        _ ≤ bound x * t + ‖u x 0‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hs.2 h_bound_nonneg) le_rfl
        _ = ‖u x 0‖ + t * bound x := by ring
    rcases h_dom with ⟨dom, hdom_int, hdom_le⟩
    have hM_cont : ContinuousOn M (Icc 0 t) := by
      intro s hs
      refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hu_int r hr).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with r hr
        filter_upwards [ae_restrict_mem hΩ] with x hx
        exact hdom_le r hr x hx
      · filter_upwards [ae_restrict_mem hΩ] with x hx
        exact ((hu.hasDerivAt_pde hs.1 hx).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hflux_int : IntervalIntegrable (fun s ↦ -flux s) volume 0 t := by
      have h_ae : (fun s ↦ -flux s) =ᵐ[volume.restrict (Ioc 0 t)] deriv M := by
        refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
        have hae_ne : ∀ᵐ s : ℝ ∂volume, s ≠ t := ae_iff.mpr (by simp)
        filter_upwards [hae_ne] with s hst hs_mem
        have hs_ioo : s ∈ Ioo 0 t := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hst⟩
        exact (h_deriv_Ioo s hs_ioo).deriv.symm
      have hmeas : AEStronglyMeasurable (fun s ↦ -flux s) (volume.restrict (Ioc 0 t)) :=
        (measurable_deriv M).aestronglyMeasurable.congr h_ae.symm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le]
      refine (integrableOn_const (C := ∫ x in Ω, bound x ∂μ) measure_Ioc_lt_top.ne).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h1 : -flux s = ∫ x in Ω, confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y s) x ∂μ :=
        (integral_confinedMasterOp_domain_eq_neg_flux hΩ_d hdisj
          (fun y hy ↦ hu.volume_constraint hs.1.le hy) (hprod_Ω s ⟨hs.1.le, hs.2⟩)
          (hprod_Ωd s ⟨hs.1.le, hs.2⟩)).symm
      rw [h1]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ hbound_int ?_)
      · exact ae_of_all _ fun _ ↦ norm_nonneg _
      · filter_upwards [ae_restrict_mem hΩ] with x hx
        simpa [Real.norm_eq_abs] using hbound_le s ⟨hs.1.le, hs.2⟩ x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hM_cont
      h_deriv_Ioo hflux_int
    simp_rw [intervalIntegral.integral_neg] at hftc
    dsimp only [M, flux] at hftc hM0
    linarith

/-- Homogeneous Neumann ($\Omega_d = \emptyset$) mass conservation:
$\int_\Omega u(x, t)\,d\mu(x) = 1$ for all $t \ge 0$. -/
theorem integral_exitDensity_empty_eq_one [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {Ω : Set E} (hΩ : MeasurableSet Ω) {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω ∅ γ u₀ u) {t : ℝ} (ht : 0 ≤ t)
    (hu_int : ∀ s ∈ Icc 0 t, IntegrableOn (fun x ↦ u x s) Ω μ)
    (hbound : ∃ bound : E → ℝ, IntegrableOn bound Ω μ ∧
      ∀ s ∈ Icc 0 t, ∀ x ∈ Ω, |confinedMasterOp μ Ω γ (fun y ↦ u y s) x| ≤ bound x)
    (hprod_Ω : ∀ s ∈ Icc 0 t,
      IntegrableOn (Function.uncurry fun x y ↦ u y s * γ y x - u x s * γ x y)
        (Ω ×ˢ Ω) (μ.prod μ)) :
    ∫ x in Ω, u x t ∂μ = 1 := by
  have hsub := one_sub_integral_exitDensity_eq_flux hΩ MeasurableSet.empty
    (by simp : Disjoint Ω ∅) hu ht hu_int (by simpa using hbound) hprod_Ω
    (fun s _ ↦ by simp [IntegrableOn])
  simp only [Measure.restrict_empty, integral_zero_measure, integral_zero,
    intervalIntegral.integral_zero] at hsub
  linarith

/-- Cumulative absorbed probability density at $z \in \Omega_d$ up to time $t$:
$\int_0^t \int_\Omega u(y, s)\gamma(y, z)\,d\mu(y)\,ds$. -/
def absorbedMass [MeasurableSpace E] (μ : Measure E) (Ω : Set E) (γ : E → E → ℝ)
    (u : E → ℝ → ℝ) (z : E) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ y in Ω, u y s * γ y z ∂μ

/-- Unfolding equality for `absorbedMass`. -/
theorem absorbedMass_def [MeasurableSpace E] (μ : Measure E) (Ω : Set E) (γ : E → E → ℝ)
    (u : E → ℝ → ℝ) (z : E) (t : ℝ) :
    absorbedMass μ Ω γ u z t = ∫ s in (0 : ℝ)..t, ∫ y in Ω, u y s * γ y z ∂μ := by rfl

/-- Evaluation formula for `absorbedMass`. -/
@[simp, grind =]
theorem absorbedMass_apply [MeasurableSpace E] (μ : Measure E) (Ω : Set E) (γ : E → E → ℝ)
    (u : E → ℝ → ℝ) (z : E) (t : ℝ) :
    absorbedMass μ Ω γ u z t = ∫ s in (0 : ℝ)..t, ∫ y in Ω, u y s * γ y z ∂μ := by rfl

/-- **Total probability conservation on $\Omega \cup \Omega_d$**: the surviving mass in $\Omega$
plus the cumulative absorbed mass on $\Omega_d$ equals $1$ at every $t \ge 0$. -/
theorem integral_exitDensity_add_absorbedMass_eq_one [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {Ω Ω_d : Set E} (hΩ : MeasurableSet Ω) (hΩ_d : MeasurableSet Ω_d)
    (hdisj : Disjoint Ω Ω_d) {γ : E → E → ℝ} {u₀ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u) {t : ℝ} (ht : 0 ≤ t)
    (hu_int : ∀ s ∈ Icc 0 t, IntegrableOn (fun x ↦ u x s) Ω μ)
    (hbound : ∃ bound : E → ℝ, IntegrableOn bound Ω μ ∧
      ∀ s ∈ Icc 0 t, ∀ x ∈ Ω,
        |confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y s) x| ≤ bound x)
    (hprod_Ω : ∀ s ∈ Icc 0 t,
      IntegrableOn (Function.uncurry fun x y ↦ u y s * γ y x - u x s * γ x y)
        (Ω ×ˢ Ω) (μ.prod μ))
    (hprod_Ωd : ∀ s ∈ Icc 0 t,
      IntegrableOn (Function.uncurry fun x y ↦ u x s * γ x y) (Ω ×ˢ Ω_d) (μ.prod μ))
    (hjoint : IntegrableOn (fun q : ℝ × E × E ↦ u q.2.1 q.1 * γ q.2.1 q.2.2)
      ((Ioc 0 t) ×ˢ (Ω ×ˢ Ω_d)) (volume.prod (μ.prod μ))) :
    ∫ x in Ω, u x t ∂μ + ∫ z in Ω_d, absorbedMass μ Ω γ u z t ∂μ = 1 := by
  have hcdf := one_sub_integral_exitDensity_eq_flux hΩ hΩ_d hdisj hu ht hu_int hbound
    hprod_Ω hprod_Ωd
  have h_ae_s : ∀ s ∈ Icc 0 t,
      (∫ x in Ω, ∫ z in Ω_d, u x s * γ x z ∂μ ∂μ) =
        ∫ z in Ω_d, ∫ x in Ω, u x s * γ x z ∂μ ∂μ := by
    intro s hs
    have hprod_s : Integrable (Function.uncurry fun x z ↦ u x s * γ x z)
        ((μ.restrict Ω).prod (μ.restrict Ω_d)) := by
      have h := hprod_Ωd s hs
      rwa [IntegrableOn, ← Measure.prod_restrict] at h
    exact integral_integral_swap hprod_s
  have h_fub :
      (∫ s in (0 : ℝ)..t, ∫ x in Ω, ∫ z in Ω_d, u x s * γ x z ∂μ ∂μ) =
        ∫ z in Ω_d, absorbedMass μ Ω γ u z t ∂μ := by
    rw [intervalIntegral.integral_of_le ht]
    have h_eq1 :
        (∫ s in Ioc 0 t, ∫ x in Ω, ∫ z in Ω_d, u x s * γ x z ∂μ ∂μ) =
          ∫ s in Ioc 0 t, ∫ z in Ω_d, ∫ x in Ω, u x s * γ x z ∂μ ∂μ :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ h_ae_s s ⟨hs.1.le, hs.2⟩
    rw [h_eq1]
    have hjoint' : Integrable (Function.uncurry fun s (p : E × E) ↦ u p.1 s * γ p.1 p.2)
        ((volume.restrict (Ioc 0 t)).prod ((μ.restrict Ω).prod (μ.restrict Ω_d))) := by
      rw [IntegrableOn, ← Measure.prod_restrict, ← Measure.prod_restrict] at hjoint
      exact hjoint
    have h_swap_xz : Integrable
        (Function.uncurry fun s z ↦ ∫ x in Ω, u x s * γ x z ∂μ)
        ((volume.restrict (Ioc 0 t)).prod (μ.restrict Ω_d)) := by
      have h1 : Integrable (Function.uncurry fun (p : ℝ × E) x ↦ u x p.1 * γ x p.2)
          (((volume.restrict (Ioc 0 t)).prod (μ.restrict Ω_d)).prod (μ.restrict Ω)) := by
        let e : (ℝ × E) × E ≃ᵐ ℝ × E × E :=
          { toFun := fun q ↦ (q.1.1, q.2, q.1.2)
            invFun := fun q ↦ ((q.1, q.2.2), q.2.1)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            measurable_toFun := measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
            measurable_invFun := (measurable_fst.prodMk measurable_snd.snd).prodMk
              measurable_snd.fst }
        have hmp : MeasurePreserving e
            (((volume.restrict (Ioc 0 t)).prod (μ.restrict Ω_d)).prod (μ.restrict Ω))
            ((volume.restrict (Ioc 0 t)).prod ((μ.restrict Ω).prod (μ.restrict Ω_d))) := by
          have h1 := _root_.MeasureTheory.measurePreserving_prodAssoc (volume.restrict (Ioc 0 t))
            (μ.restrict Ω_d) (μ.restrict Ω)
          have h2 := (MeasurePreserving.id (volume.restrict (Ioc 0 t))).prod
            (Measure.measurePreserving_swap (μ := μ.restrict Ω_d) (ν := μ.restrict Ω))
          exact h2.comp h1
        exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hjoint'
      change Integrable (fun q : ℝ × E ↦ ∫ x in Ω, u x q.1 * γ x q.2 ∂μ)
        ((volume.restrict (Ioc 0 t)).prod (μ.restrict Ω_d))
      exact h1.integral_prod_left
    rw [integral_integral_swap h_swap_xz]
    refine setIntegral_congr_fun hΩ_d fun z _ ↦ ?_
    rw [absorbedMass_apply, intervalIntegral.integral_of_le ht]
  linarith

/-- Counterexample for the strict negativity claim on the remaining-mass time derivative:
on $\Omega = (0, 1)$ with $\Omega_d = \emptyset$ (the homogeneous Neumann specialization),
$\gamma(x, y) = \mathbf{1}_{|x - y| < 1}$, and $u(x, t) = \mathbf{1}_{(0, 1)}(x)$, all standing
hypotheses and `IsExitDensitySolution` hold, yet the remaining mass is identically $1$ so its
time derivative and the negative boundary flux both equal $0$, refuting strict inequality `< 0`.
-/
theorem not_deriv_integral_exitDensity_lt_zero_empty :
    let Ω : Set ℝ := Ioo 0 1
    let Ω_d : Set ℝ := ∅
    let γ : ℝ → ℝ → ℝ := fun x y ↦ if |x - y| < 1 then 1 else 0
    let u₀ : ℝ → ℝ := Ω.indicator 1
    let u : ℝ → ℝ → ℝ := fun x _ ↦ Ω.indicator 1 x
    IsExitDensitySolution volume Ω Ω_d γ u₀ u ∧
    IsFiniteRangeKernel γ 1 ∧
    (∀ x y, 0 ≤ γ x y ∧ γ x y = γ y x) ∧
    (∀ x t, 0 ≤ u x t) ∧
    ∀ t : ℝ,
      deriv (fun s ↦ ∫ x in Ω, u x s ∂volume) t = 0 ∧
      ¬ deriv (fun s ↦ ∫ x in Ω, u x s ∂volume) t < 0 ∧
      ¬ (-∫ x in Ω, ∫ y in Ω_d, u x t * γ x y ∂volume ∂volume < 0) := by
  dsimp only
  let Ω : Set ℝ := Ioo 0 1
  let γ : ℝ → ℝ → ℝ := fun x y ↦ if |x - y| < 1 then 1 else 0
  let u₀ : ℝ → ℝ := Ω.indicator 1
  let u : ℝ → ℝ → ℝ := fun x _ ↦ Ω.indicator 1 x
  have h_u0_int : ∫ x in Ω, u₀ x ∂volume = 1 := by
    have hcongr : ∫ x in Ω, u₀ x ∂volume = ∫ _ in Ω, (1 : ℝ) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp [u₀, hx]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo]
    norm_num
  have hγ_fr : IsFiniteRangeKernel γ 1 := isFiniteRangeKernel_iff.mpr ⟨one_pos, fun x y hd ↦ by
    dsimp only [γ]
    rw [Real.dist_eq] at hd
    exact ite_eq_right (not_lt.mpr hd)⟩
  have hγ_props : ∀ x y, 0 ≤ γ x y ∧ γ x y = γ y x := fun x y ↦ by
    dsimp only [γ]
    refine ⟨by split_ifs <;> norm_num, ?_⟩
    rw [abs_sub_comm]
  have hu_sol : IsExitDensitySolution volume Ω ∅ γ u₀ u := by
    rw [isExitDensitySolution_empty_iff]
    refine ⟨fun x hx ↦ by simp [u₀, hx], h_u0_int, fun t _ x hx ↦ ?_, fun x _ ↦ rfl⟩
    have hop : confinedMasterOp volume Ω γ (fun y ↦ u y t) x = 0 := by
      rw [confinedMasterOp_apply]
      have hcongr : ∫ y in Ω, (u y t * γ y x - u x t * γ x y) ∂volume =
          ∫ _ in Ω, (0 : ℝ) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        simp [u, hy, hx, (hγ_props y x).2]
      rw [hcongr, integral_zero]
    rw [hop]
    exact hasDerivAt_const t (u x 0)
  refine ⟨hu_sol, hγ_fr, hγ_props, fun x _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    fun t ↦ ?_⟩
  have hderiv0 : deriv (fun s ↦ ∫ x in Ω, u x s ∂volume) t = 0 := by
    rw [show (fun s ↦ ∫ x in Ω, u x s ∂volume) = fun _ ↦ ∫ x in Ω, u₀ x ∂volume from rfl]
    exact deriv_const t _
  refine ⟨hderiv0, by rw [hderiv0]; norm_num, ?_⟩
  simp

end MassDissipationAndConservation

/-! ### Part 5: Layer-cake moments, mean exit time, and moment PDE hierarchy -/

section MeanExitTimeAndMoments

variable {E : Type*}

/-- **Layer-cake moment identity**: for any nonnegative extended random variable
$T : \Omega_{\mathrm{prob}} \to [0, \infty]$ on an $s$-finite (in particular probability)
measure space $P$ and any real exponent $p > 0$,
$\int T(\omega)^p\,dP(\omega) = \int_0^\infty p t^{p - 1} P(T > t)\,dt$. -/
theorem lintegral_rpow_eq_lintegral_ofReal_mul_meas_lt {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [SFinite P] {T : Ω_prob → ℝ≥0∞}
    (hT : AEMeasurable T P) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, (T ω) ^ p ∂P =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) * P {ω | ENNReal.ofReal t < T ω} := by
  let T' : Ω_prob → ℝ≥0∞ := hT.mk T
  have hT'_meas : Measurable T' := hT.measurable_mk
  have hT_eq : T =ᵐ[P] T' := hT.ae_eq_mk
  have hLHS : ∫⁻ ω, (T ω) ^ p ∂P = ∫⁻ ω, (T' ω) ^ p ∂P :=
    lintegral_congr_ae (hT_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hRHS :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * P {ω | ENNReal.ofReal t < T ω}) =
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (p * t ^ (p - 1)) * P {ω | ENNReal.ofReal t < T' ω} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    congr 1
    refine measure_congr ?_
    filter_upwards [hT_eq] with ω hω
    simp [hω]
  rw [hLHS, hRHS]
  have h_pt : ∀ ω, (T' ω) ^ p =
      ∫⁻ t in Ioi (0 : ℝ),
        {s : ℝ | ENNReal.ofReal s < T' ω}.indicator
          (fun s ↦ ENNReal.ofReal (p * s ^ (p - 1))) t := by
    intro ω
    rcases eq_or_ne (T' ω) ⊤ with htop | hne
    · rw [htop, ENNReal.top_rpow_of_pos hp]
      have hind : (fun t : ℝ ↦ {s : ℝ | ENNReal.ofReal s < ⊤}.indicator
          (fun s ↦ ENNReal.ofReal (p * s ^ (p - 1))) t) =
          fun s ↦ ENNReal.ofReal (p * s ^ (p - 1)) := by
        ext s; simp [ENNReal.ofReal_lt_top]
      rw [hind]
      refine (top_unique ?_).symm
      have h_iSup : (⨆ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ p)) = ⊤ := by
        rw [iSup_eq_top]
        intro b hb
        cases b with
        | top => exact absurd rfl hb.ne
        | coe b =>
          have hb_lt : ∃ n : ℕ, (b : ℝ) < (n : ℝ) ^ p := by
            have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p) atTop atTop :=
              (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
            exact (tendsto_atTop.mp htend ((b : ℝ) + 1)).exists.imp fun n hn ↦ by linarith
          rcases hb_lt with ⟨n, hn⟩
          refine ⟨n, ?_⟩
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt b.coe_nonneg hn)).mpr hn
      rw [← h_iSup]
      refine iSup_le fun n ↦ ?_
      have hle : ∫⁻ t in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) ≤
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) :=
        lintegral_mono_set Ioc_subset_Ioi_self
      refine hle.trans_eq' ?_
      have hint_n : IntervalIntegrable (fun t : ℝ ↦ p * t ^ (p - 1)) volume 0 (n : ℝ) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p
      have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (n : ℝ)), 0 ≤ p * t ^ (p - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n.1 hnn,
        ← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith : p - 1 + 1 ≠ 0), sub_zero,
        show (p - 1 + 1 : ℝ) = p by ring, mul_div_cancel₀ _ hp.ne']
    · set a : ℝ := (T' ω).toReal
      have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
      have hr_eq : T' ω = ENNReal.ofReal a := (ENNReal.ofReal_toReal hne).symm
      rcases ha_nn.eq_or_lt with ha0 | ha_pos
      · have h0 : T' ω = 0 := by rw [hr_eq, ← ha0, ENNReal.ofReal_zero]
        rw [h0, ENNReal.zero_rpow_of_pos hp]
        have hind : ∀ t ∈ Ioi (0 : ℝ),
            {s : ℝ | ENNReal.ofReal s < (0 : ℝ≥0∞)}.indicator
              (fun s ↦ ENNReal.ofReal (p * s ^ (p - 1))) t = 0 := by
          intro t _
          simp
        rw [setLIntegral_congr_fun measurableSet_Ioi hind, lintegral_zero]
      · rw [hr_eq, ENNReal.ofReal_rpow_of_pos ha_pos]
        have hind : ∀ t ∈ Ioi (0 : ℝ),
            {s : ℝ | ENNReal.ofReal s < ENNReal.ofReal a}.indicator
              (fun s ↦ ENNReal.ofReal (p * s ^ (p - 1))) t =
              (Ioo (0 : ℝ) a).indicator (fun s ↦ ENNReal.ofReal (p * s ^ (p - 1))) t := by
          intro t (ht_pos : 0 < t)
          by_cases hta : t < a <;> simp [ENNReal.ofReal_lt_ofReal_iff ha_pos, ht_pos, hta]
        rw [setLIntegral_congr_fun measurableSet_Ioi hind,
          ← lintegral_indicator measurableSet_Ioi, Set.indicator_indicator,
          inter_eq_self_of_subset_right Ioo_subset_Ioi_self,
          lintegral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc]
        have hint_a : IntervalIntegrable (fun t : ℝ ↦ p * t ^ (p - 1)) volume 0 a :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p
        have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) a), 0 ≤ p * t ^ (p - 1) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg hp.le (Real.rpow_nonneg ht.1.le _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_a.1 hnn,
          ← intervalIntegral.integral_of_le ha_pos.le,
          intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          Real.zero_rpow (by linarith : p - 1 + 1 ≠ 0), sub_zero,
          show (p - 1 + 1 : ℝ) = p by ring, mul_div_cancel₀ _ hp.ne']
  simp_rw [h_pt]
  let G : Ω_prob → ℝ → ℝ≥0∞ := fun ω t ↦
    {s : ℝ | ENNReal.ofReal s < T' ω}.indicator (fun s ↦ ENNReal.ofReal (p * s ^ (p - 1))) t
  have hG_meas : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {q : Ω_prob × ℝ | ENNReal.ofReal q.2 < T' q.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hT'_meas.comp measurable_fst)
    have hfun : (Function.uncurry G) =
        {q : Ω_prob × ℝ | ENNReal.ofReal q.2 < T' q.1}.indicator
          (fun q ↦ ENNReal.ofReal (p * q.2 ^ (p - 1))) := by
      ext ⟨ω, t⟩
      simp [G, Set.indicator]
    rw [hfun]
    exact (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_snd.pow_const _))).indicator hset
  rw [lintegral_lintegral_swap hG_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hslice : (fun ω ↦ G ω t) =
      {ω | ENNReal.ofReal t < T' ω}.indicator (fun _ ↦ ENNReal.ofReal (p * t ^ (p - 1))) := by
    ext ω
    by_cases hω : ENNReal.ofReal t < T' ω <;> simp [G, hω]
  have hω_meas : MeasurableSet {ω | ENNReal.ofReal t < T' ω} :=
    measurableSet_lt measurable_const hT'_meas
  rw [hslice, lintegral_indicator hω_meas, lintegral_const, Measure.restrict_apply .univ,
    Set.univ_inter]

/-- Layer-cake moment identity for `1 ≤ p`. -/
theorem lintegral_rpow_eq_lintegral_ofReal_mul_meas_lt_of_one_le {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [SFinite P] {T : Ω_prob → ℝ≥0∞}
    (hT : AEMeasurable T P) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, (T ω) ^ p ∂P =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) * P {ω | ENNReal.ofReal t < T ω} :=
  lintegral_rpow_eq_lintegral_ofReal_mul_meas_lt hT (zero_lt_one.trans_le hp)

/-- Layer-cake moment identity for natural-number moments $k \ge 1$. -/
theorem lintegral_pow_eq_lintegral_ofReal_mul_meas_lt {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [SFinite P] {T : Ω_prob → ℝ≥0∞}
    (hT : AEMeasurable T P) {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ ω, (T ω) ^ k ∂P =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) * P {ω | ENNReal.ofReal t < T ω} := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := lintegral_rpow_eq_lintegral_ofReal_mul_meas_lt hT hk_pos
  simp_rw [ENNReal.rpow_natCast] at h
  refine h.trans (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
  have hpow : t ^ ((k : ℝ) - 1) = t ^ (k - 1) := by
    rw [← Real.rpow_natCast t (k - 1), Nat.cast_sub hk, Nat.cast_one]
  rw [hpow]

/-- First-moment layer-cake formula ($k = 1$):
$\int T(\omega)\,dP(\omega) = \int_0^\infty P(T > t)\,dt$. -/
theorem lintegral_eq_lintegral_meas_lt_ennreal {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [SFinite P] {T : Ω_prob → ℝ≥0∞}
    (hT : AEMeasurable T P) :
    ∫⁻ ω, T ω ∂P = ∫⁻ t in Ioi (0 : ℝ), P {ω | ENNReal.ofReal t < T ω} := by
  have h := lintegral_pow_eq_lintegral_ofReal_mul_meas_lt hT le_rfl
  simpa using h

/-- The $k$-th exit-time moment from survival function $p(x, t)$:
$w_k(x) = \int_0^\infty k t^{k - 1} p(x, t)\,dt$. -/
def exitMoment (p : E → ℝ → ℝ) (k : ℕ) (x : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (k : ℝ) * t ^ (k - 1) * p x t

/-- Unfolding equality for `exitMoment`. -/
theorem exitMoment_def (p : E → ℝ → ℝ) (k : ℕ) (x : E) :
    exitMoment p k x = ∫ t in Ioi (0 : ℝ), (k : ℝ) * t ^ (k - 1) * p x t := by rfl

/-- Evaluation formula for `exitMoment`. -/
@[grind =]
theorem exitMoment_apply (p : E → ℝ → ℝ) (k : ℕ) (x : E) :
    exitMoment p k x = ∫ t in Ioi (0 : ℝ), (k : ℝ) * t ^ (k - 1) * p x t := by rfl

/-- Zero-th exit moment evaluates to $0$ by definition. -/
@[simp, grind =]
theorem exitMoment_zero (p : E → ℝ → ℝ) (x : E) : exitMoment p 0 x = 0 := by
  simp [exitMoment_apply]

/-- First exit moment equals $\int_0^\infty p(x, t)\,dt$. -/
@[simp, grind =]
theorem exitMoment_one (p : E → ℝ → ℝ) (x : E) :
    exitMoment p 1 x = ∫ t in Ioi (0 : ℝ), p x t := by
  simp [exitMoment_apply]

/-- Pointwise mean exit time $\int_0^\infty p(x, t)\,dt$. -/
def meanExitTime (p : E → ℝ → ℝ) (x : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), p x t

/-- Unfolding equality for `meanExitTime`. -/
theorem meanExitTime_def (p : E → ℝ → ℝ) (x : E) :
    meanExitTime p x = ∫ t in Ioi (0 : ℝ), p x t := by rfl

/-- Evaluation formula for `meanExitTime`. -/
@[simp, grind =]
theorem meanExitTime_apply (p : E → ℝ → ℝ) (x : E) :
    meanExitTime p x = ∫ t in Ioi (0 : ℝ), p x t := by rfl

/-- Identification `meanExitTime p x = exitMoment p 1 x`. -/
theorem meanExitTime_eq_exitMoment_one (p : E → ℝ → ℝ) (x : E) :
    meanExitTime p x = exitMoment p 1 x :=
  (exitMoment_one p x).symm

/-- Total mean exit time associated with a forward exit density $u$:
$\langle T_x \rangle = \int_0^\infty \int_\Omega u(x, t)\,d\mu(x)\,dt$. -/
def totalMeanExitTime [MeasurableSpace E] (μ : Measure E) (Ω : Set E) (u : E → ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), ∫ x in Ω, u x t ∂μ

/-- Unfolding equality for `totalMeanExitTime`. -/
theorem totalMeanExitTime_def [MeasurableSpace E] (μ : Measure E) (Ω : Set E) (u : E → ℝ → ℝ) :
    totalMeanExitTime μ Ω u = ∫ t in Ioi (0 : ℝ), ∫ x in Ω, u x t ∂μ := by rfl

/-- Evaluation formula for `totalMeanExitTime`. -/
@[simp, grind =]
theorem totalMeanExitTime_apply [MeasurableSpace E] (μ : Measure E) (Ω : Set E) (u : E → ℝ → ℝ) :
    totalMeanExitTime μ Ω u = ∫ t in Ioi (0 : ℝ), ∫ x in Ω, u x t ∂μ := by rfl

/-- Backward Kolmogorov exit-survival PDE problem on $\Omega \cup \Omega_d$:
$p_t(x, t) = (\mathcal{A}_{\Omega \cup \Omega_d} p(\cdot, t))(x)$ on $\Omega$ for $t \ge 0$,
$p(x, t) = 0$ on $\Omega_d$ for $t \ge 0$, and $p(x, 0) = 1$ on $\Omega$. -/
def IsBackwardExitSurvivalSolution [MeasurableSpace E] (μ : Measure E) (Ω Ω_d : Set E)
    (γ : E → E → ℝ) (p : E → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x ∈ Ω,
    HasDerivAt (fun s ↦ p x s) (backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y t) x) t) ∧
  (∀ t ≥ 0, ∀ x ∈ Ω_d, p x t = 0) ∧
  (∀ x ∈ Ω, p x 0 = 1)

/-- Unfolding equality for `IsBackwardExitSurvivalSolution`. -/
theorem isBackwardExitSurvivalSolution_def [MeasurableSpace E] (μ : Measure E) (Ω Ω_d : Set E)
    (γ : E → E → ℝ) (p : E → ℝ → ℝ) :
    IsBackwardExitSurvivalSolution μ Ω Ω_d γ p =
      ((∀ t ≥ 0, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ p x s) (backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y t) x) t) ∧
       (∀ t ≥ 0, ∀ x ∈ Ω_d, p x t = 0) ∧
       (∀ x ∈ Ω, p x 0 = 1)) := by rfl

/-- Characterization equivalence for `IsBackwardExitSurvivalSolution`. -/
@[simp, grind =]
theorem isBackwardExitSurvivalSolution_iff [MeasurableSpace E] (μ : Measure E) (Ω Ω_d : Set E)
    (γ : E → E → ℝ) (p : E → ℝ → ℝ) :
    IsBackwardExitSurvivalSolution μ Ω Ω_d γ p ↔
      (∀ t ≥ 0, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ p x s) (backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y t) x) t) ∧
      (∀ t ≥ 0, ∀ x ∈ Ω_d, p x t = 0) ∧
      (∀ x ∈ Ω, p x 0 = 1) := by rfl

/-- Pointwise backward master evolution of `IsBackwardExitSurvivalSolution` on $\Omega$. -/
theorem IsBackwardExitSurvivalSolution.hasDerivAt_pde [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_d : Set E} {γ : E → E → ℝ} {p : E → ℝ → ℝ}
    (hp : IsBackwardExitSurvivalSolution μ Ω Ω_d γ p) {t : ℝ} (ht : 0 ≤ t) {x : E}
    (hx : x ∈ Ω) :
    HasDerivAt (fun s ↦ p x s) (backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y t) x) t :=
  hp.1 t ht x hx

/-- Absorbing volume constraint $p(x, t) = 0$ on $\Omega_d$ for `IsBackwardExitSurvivalSolution`. -/
theorem IsBackwardExitSurvivalSolution.volume_constraint [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_d : Set E} {γ : E → E → ℝ} {p : E → ℝ → ℝ}
    (hp : IsBackwardExitSurvivalSolution μ Ω Ω_d γ p) {t : ℝ} (ht : 0 ≤ t) {x : E}
    (hx : x ∈ Ω_d) : p x t = 0 :=
  hp.2.1 t ht x hx

/-- Initial survival condition $p(x, 0) = 1$ on $\Omega$ for `IsBackwardExitSurvivalSolution`. -/
theorem IsBackwardExitSurvivalSolution.init_eq [MeasurableSpace E] {μ : Measure E}
    {Ω Ω_d : Set E} {γ : E → E → ℝ} {p : E → ℝ → ℝ}
    (hp : IsBackwardExitSurvivalSolution μ Ω Ω_d γ p) {x : E} (hx : x ∈ Ω) : p x 0 = 1 :=
  hp.2.2 x hx

/-- Volume constraint for exit moments: if $p(x, t) = 0$ on $\Omega_d$ for $t \ge 0$, then
$w_k(x) = 0$ on $\Omega_d$ for every $k$. -/
theorem exitMoment_eq_zero_of_mem_absorp {Ω_d : Set E} {p : E → ℝ → ℝ}
    (hp_d : ∀ t ≥ 0, ∀ x ∈ Ω_d, p x t = 0) (k : ℕ) {x : E} (hx : x ∈ Ω_d) :
    exitMoment p k x = 0 := by
  rw [exitMoment_apply]
  have hcongr : ∫ t in Ioi (0 : ℝ), (k : ℝ) * t ^ (k - 1) * p x t =
      ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [hp_d t ht.le x hx]
  rw [hcongr, integral_zero]

/-- Fubini commutation of `backwardMasterOp` with the exit-moment time integral. -/
theorem backwardMasterOp_exitMoment_eq_integral [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {S : Set E} (hS : MeasurableSet S) {γ : E → E → ℝ} {p : E → ℝ → ℝ} {n : ℕ} {x : E}
    (hp_int : ∀ y ∈ S, IntegrableOn (fun t ↦ (n : ℝ) * t ^ (n - 1) * p y t) (Ioi 0))
    (hpx_int : IntegrableOn (fun t ↦ (n : ℝ) * t ^ (n - 1) * p x t) (Ioi 0))
    (hjoint : IntegrableOn (fun q : E × ℝ ↦
        ((n : ℝ) * q.2 ^ (n - 1) * (p q.1 q.2 - p x q.2)) * γ x q.1)
      (S ×ˢ Ioi (0 : ℝ)) (μ.prod volume)) :
    backwardMasterOp μ S γ (exitMoment p n) x =
      ∫ t in Ioi (0 : ℝ), (n : ℝ) * t ^ (n - 1) * backwardMasterOp μ S γ (fun y ↦ p y t) x := by
  rw [backwardMasterOp_apply]
  have hcongr : ∫ y in S, (exitMoment p n y - exitMoment p n x) * γ x y ∂μ =
      ∫ y in S, (∫ t in Ioi (0 : ℝ),
        ((n : ℝ) * t ^ (n - 1) * (p y t - p x t)) * γ x y ∂volume) ∂μ := by
    refine setIntegral_congr_fun hS fun y hy ↦ ?_
    simp only [exitMoment_apply]
    rw [← integral_sub (hp_int y hy) hpx_int, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  rw [hcongr]
  have hjoint' : Integrable (Function.uncurry fun y t ↦
      ((n : ℝ) * t ^ (n - 1) * (p y t - p x t)) * γ x y)
      ((μ.restrict S).prod (volume.restrict (Ioi 0))) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at hjoint
  rw [integral_integral_swap hjoint']
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [backwardMasterOp_apply, ← integral_const_mul]
  refine setIntegral_congr_fun hS fun y _ ↦ ?_
  ring

/-- **Mean exit-time steady-state nonlocal equation**: if $p$ solves the backward survival PDE,
decays to $0$ as $t \to \infty$, and satisfies the moment Fubini integrability hypotheses, then
`backwardMasterOp μ (Ω ∪ Ω_d) γ (exitMoment p 1) x = -1` on $\Omega$ and `exitMoment p 1 = 0` on
$\Omega_d$. -/
theorem backwardMasterOp_exitMoment_one_eq_neg_one [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {Ω Ω_d : Set E} (hS : MeasurableSet (Ω ∪ Ω_d)) {γ : E → E → ℝ} {p : E → ℝ → ℝ}
    (hp : IsBackwardExitSurvivalSolution μ Ω Ω_d γ p) {x : E} (hx : x ∈ Ω)
    (hp_int : ∀ y ∈ Ω ∪ Ω_d, IntegrableOn (fun t ↦ p y t) (Ioi 0))
    (hpx_int : IntegrableOn (fun t ↦ p x t) (Ioi 0))
    (hjoint : IntegrableOn (fun q : E × ℝ ↦ (p q.1 q.2 - p x q.2) * γ x q.1)
      ((Ω ∪ Ω_d) ×ˢ Ioi (0 : ℝ)) (μ.prod volume))
    (hderiv_int : IntegrableOn (fun t ↦ backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y t) x) (Ioi 0))
    (hlim : Tendsto (fun t ↦ p x t) atTop (𝓝 0)) :
    backwardMasterOp μ (Ω ∪ Ω_d) γ (exitMoment p 1) x = -1 ∧
      ∀ z ∈ Ω_d, exitMoment p 1 z = 0 := by
  refine ⟨?_, fun z hz ↦ exitMoment_eq_zero_of_mem_absorp hp.2.1 1 hz⟩
  have h1 : ∀ y ∈ Ω ∪ Ω_d, IntegrableOn (fun t ↦ ((1 : ℕ) : ℝ) * t ^ (1 - 1) * p y t) (Ioi 0) :=
    fun y hy ↦ by simpa using hp_int y hy
  have h1x : IntegrableOn (fun t ↦ ((1 : ℕ) : ℝ) * t ^ (1 - 1) * p x t) (Ioi 0) := by
    simpa using hpx_int
  have h1j : IntegrableOn (fun q : E × ℝ ↦
      (((1 : ℕ) : ℝ) * q.2 ^ (1 - 1) * (p q.1 q.2 - p x q.2)) * γ x q.1)
      ((Ω ∪ Ω_d) ×ˢ Ioi (0 : ℝ)) (μ.prod volume) := by simpa using hjoint
  rw [backwardMasterOp_exitMoment_eq_integral hS h1 h1x h1j]
  have h_simp : ∫ t in Ioi (0 : ℝ),
      ((1 : ℕ) : ℝ) * t ^ (1 - 1) * backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y t) x =
      ∫ t in Ioi (0 : ℝ), backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y t) x := by
    simp
  rw [h_simp, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : t ∈ Ici 0) ↦ hp.hasDerivAt_pde ht hx) hderiv_int hlim, hp.init_eq hx, zero_sub]

/-- **Higher-moment exit-time PDE hierarchy**: for every $k \ge 1$,
$\mathcal{A}_{\Omega \cup \Omega_d} w_{k+1}(x) = -(k + 1) w_k(x)$ for $x \in \Omega$. -/
theorem backwardMasterOp_exitMoment_succ_eq [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {Ω Ω_d : Set E} (hS : MeasurableSet (Ω ∪ Ω_d)) {γ : E → E → ℝ} {p : E → ℝ → ℝ}
    (hp : IsBackwardExitSurvivalSolution μ Ω Ω_d γ p) {k : ℕ} (hk : 1 ≤ k) {x : E}
    (hx : x ∈ Ω)
    (hp_int : ∀ y ∈ Ω ∪ Ω_d,
      IntegrableOn (fun t ↦ ((k + 1 : ℕ) : ℝ) * t ^ k * p y t) (Ioi 0))
    (hpx_int : IntegrableOn (fun t ↦ ((k + 1 : ℕ) : ℝ) * t ^ k * p x t) (Ioi 0))
    (hjoint : IntegrableOn (fun q : E × ℝ ↦
        (((k + 1 : ℕ) : ℝ) * q.2 ^ k * (p q.1 q.2 - p x q.2)) * γ x q.1)
      ((Ω ∪ Ω_d) ×ˢ Ioi (0 : ℝ)) (μ.prod volume))
    (hderiv_int : IntegrableOn (fun t ↦
      ((k + 1 : ℕ) : ℝ) * t ^ k * backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y t) x) (Ioi 0))
    (hmom_int : IntegrableOn (fun t ↦ (k : ℝ) * t ^ (k - 1) * p x t) (Ioi 0))
    (hlim : Tendsto (fun t ↦ t ^ k * p x t) atTop (𝓝 0)) :
    backwardMasterOp μ (Ω ∪ Ω_d) γ (exitMoment p (k + 1)) x =
      -((k + 1 : ℕ) : ℝ) * exitMoment p k x := by
  have hk_add : (k + 1) - 1 = k := Nat.succ_sub_one k
  have h1 : ∀ y ∈ Ω ∪ Ω_d,
      IntegrableOn (fun t ↦ ((k + 1 : ℕ) : ℝ) * t ^ ((k + 1) - 1) * p y t) (Ioi 0) :=
    hk_add ▸ hp_int
  have h1x : IntegrableOn (fun t ↦ ((k + 1 : ℕ) : ℝ) * t ^ ((k + 1) - 1) * p x t) (Ioi 0) :=
    hk_add ▸ hpx_int
  have h1j : IntegrableOn (fun q : E × ℝ ↦
      (((k + 1 : ℕ) : ℝ) * q.2 ^ ((k + 1) - 1) * (p q.1 q.2 - p x q.2)) * γ x q.1)
      ((Ω ∪ Ω_d) ×ˢ Ioi (0 : ℝ)) (μ.prod volume) := hk_add ▸ hjoint
  rw [backwardMasterOp_exitMoment_eq_integral hS h1 h1x h1j]
  simp only [hk_add]
  let u : ℝ → ℝ := fun t ↦ ((k + 1 : ℕ) : ℝ) * t ^ k
  let u' : ℝ → ℝ := fun t ↦ ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * t ^ (k - 1))
  let v : ℝ → ℝ := fun t ↦ p x t
  let v' : ℝ → ℝ := fun t ↦ backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y t) x
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t := fun t _ ↦
    ((hasDerivAt_pow k t).const_mul ((k + 1 : ℕ) : ℝ))
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt v (v' t) t := fun t ht ↦
    hp.hasDerivAt_pde ht.le hx
  have hu'v : IntegrableOn (u' * v) (Ioi 0) := by
    have heq : (u' * v) = fun t ↦ ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * t ^ (k - 1) * p x t) := by
      ext t; dsimp only [Pi.mul_apply, u', v]; ring
    rw [heq]
    exact hmom_int.const_mul _
  have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hv0 : ContinuousAt v 0 := (hp.hasDerivAt_pde le_rfl hx).continuousAt
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      have hpow0 : Tendsto (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k) (𝓝 0) (𝓝 0) := by
        have hk0 : k ≠ 0 := by omega
        have hc : Continuous (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k) :=
          continuous_const.mul (continuous_pow k)
        simpa [hk0] using hc.tendsto 0
      exact hpow0.mono_left nhdsWithin_le_nhds
    simpa [Pi.mul_def] using hu0.mul (hv0.tendsto.mono_left nhdsWithin_le_nhds)
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    simpa [Pi.mul_def, u, v, mul_assoc] using (tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ))).mul hlim
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hderiv_int hu'v h_zero h_infty
  simp only [u, v, u', v', sub_self, zero_sub] at hibp
  rw [hibp, exitMoment_apply]
  have heq : (∫ t in Ioi (0 : ℝ), ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * t ^ (k - 1)) * p x t) =
      ((k + 1 : ℕ) : ℝ) * ∫ t in Ioi (0 : ℝ), (k : ℝ) * t ^ (k - 1) * p x t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  rw [heq]
  ring

private lemma integrableOn_mul_confinedMasterOp [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {S : Set E} {γ : E → E → ℝ} {u v : E → ℝ}
    (hgain : IntegrableOn (Function.uncurry fun x y ↦ v x * u y * γ y x) (S ×ˢ S) (μ.prod μ))
    (hloss : IntegrableOn (Function.uncurry fun x y ↦ u x * v x * γ x y) (S ×ˢ S) (μ.prod μ)) :
    IntegrableOn (fun x ↦ v x * confinedMasterOp μ S γ u x) S μ := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hgain hloss
  have h1 : Integrable (fun x ↦ ∫ y in S, v x * u y * γ y x ∂μ) (μ.restrict S) := by
    simpa only [Function.uncurry] using hgain.integral_prod_left
  have h2 : Integrable (fun x ↦ ∫ y in S, u x * v x * γ x y ∂μ) (μ.restrict S) := by
    simpa only [Function.uncurry] using hloss.integral_prod_left
  refine (h1.sub h2).congr ?_
  filter_upwards [hgain.prod_right_ae, hloss.prod_right_ae] with x hxg hxl
  dsimp only [Function.uncurry, Pi.sub_apply] at hxg hxl ⊢
  rw [confinedMasterOp_apply, ← integral_const_mul]
  have hc : (fun y ↦ v x * (u y * γ y x - u x * γ x y)) =
      fun y ↦ v x * u y * γ y x - u x * v x * γ x y := funext fun _ ↦ by ring
  rw [hc, integral_sub hxg hxl]

private lemma integrableOn_mul_backwardMasterOp [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {S : Set E} {γ : E → E → ℝ} {u v : E → ℝ}
    (hgain : IntegrableOn (Function.uncurry fun x y ↦ v x * u y * γ y x) (S ×ˢ S) (μ.prod μ))
    (hloss : IntegrableOn (Function.uncurry fun x y ↦ u x * v x * γ x y) (S ×ˢ S) (μ.prod μ)) :
    IntegrableOn (fun x ↦ u x * backwardMasterOp μ S γ v x) S μ := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hgain hloss
  have hgain_swap : Integrable (Function.uncurry fun x y ↦ u x * v y * γ x y)
      ((μ.restrict S).prod (μ.restrict S)) := by
    refine hgain.swap.congr (.of_forall fun q ↦ ?_)
    dsimp only [Function.comp_def, Function.uncurry, Prod.swap]
    ring
  have h1 : Integrable (fun x ↦ ∫ y in S, u x * v y * γ x y ∂μ) (μ.restrict S) := by
    simpa only [Function.uncurry] using hgain_swap.integral_prod_left
  have h2 : Integrable (fun x ↦ ∫ y in S, u x * v x * γ x y ∂μ) (μ.restrict S) := by
    simpa only [Function.uncurry] using hloss.integral_prod_left
  refine (h1.sub h2).congr ?_
  filter_upwards [hgain_swap.prod_right_ae, hloss.prod_right_ae] with x hxg hxl
  dsimp only [Function.uncurry, Pi.sub_apply] at hxg hxl ⊢
  rw [backwardMasterOp_apply, ← integral_const_mul]
  have hc : (fun y ↦ u x * ((v y - v x) * γ x y)) =
      fun y ↦ u x * v y * γ x y - u x * v x * γ x y := funext fun _ ↦ by ring
  rw [hc, integral_sub hxg hxl]

/-- **Forward–backward survival pairing**: if $u$ solves the forward exit density PDE
`IsExitDensitySolution` and $p$ solves the backward survival PDE `IsBackwardExitSurvivalSolution`,
then $\int_\Omega u(x, t)\,d\mu(x) = \int_\Omega u_0(x) p(x, t)\,d\mu(x)$ for every $t \ge 0$. -/
theorem integral_mul_exitDensity_eq_integral_backward [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {Ω Ω_d : Set E} (hΩ : MeasurableSet Ω) (hΩ_d : MeasurableSet Ω_d)
    (hdisj : Disjoint Ω Ω_d) {γ : E → E → ℝ} {u₀ : E → ℝ} {u p : E → ℝ → ℝ}
    (hu : IsExitDensitySolution μ Ω Ω_d γ u₀ u)
    (hp : IsBackwardExitSurvivalSolution μ Ω Ω_d γ p) {t : ℝ} (ht : 0 ≤ t)
    (hup_int : ∀ s ∈ Icc 0 t, IntegrableOn (fun x ↦ u x s * p x (t - s)) Ω μ)
    (hup_bound : ∃ bound : E → ℝ, IntegrableOn bound Ω μ ∧
      ∀ s ∈ Icc 0 t, ∀ x ∈ Ω, |u x s * p x (t - s)| ≤ bound x)
    (hd_bound : ∃ dbound : E → ℝ, IntegrableOn dbound Ω μ ∧
      ∀ s ∈ Ioo 0 t, ∀ x ∈ Ω,
        |p x (t - s) * confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y s) x -
          u x s * backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y (t - s)) x| ≤ dbound x)
    (hgain : ∀ s ∈ Ioo 0 t,
      IntegrableOn (Function.uncurry fun x y ↦ p x (t - s) * u y s * γ y x)
        ((Ω ∪ Ω_d) ×ˢ (Ω ∪ Ω_d)) (μ.prod μ))
    (hloss : ∀ s ∈ Ioo 0 t,
      IntegrableOn (Function.uncurry fun x y ↦ u x s * p x (t - s) * γ x y)
        ((Ω ∪ Ω_d) ×ˢ (Ω ∪ Ω_d)) (μ.prod μ)) :
    ∫ x in Ω, u x t ∂μ = ∫ x in Ω, u₀ x * p x t ∂μ := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    rw [hu.init_eq hx, hp.init_eq hx, mul_one]
  · rcases hup_bound with ⟨bound, hbound_int, hbound_le⟩
    rcases hd_bound with ⟨dbound, hdbound_int, hdbound_le⟩
    let Φ : ℝ → ℝ := fun s ↦ ∫ x in Ω, u x s * p x (t - s) ∂μ
    have hΦ_cont : ContinuousOn Φ (Icc 0 t) := by
      intro s hs
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hup_int r hr).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with r hr
        filter_upwards [ae_restrict_mem hΩ] with x hx
        simpa [Real.norm_eq_abs] using hbound_le r hr x hx
      · filter_upwards [ae_restrict_mem hΩ] with x hx
        have hc1 : ContinuousAt (fun r ↦ u x r) s := (hu.hasDerivAt_pde hs.1 hx).continuousAt
        have hc2 : ContinuousAt (fun r ↦ p x (t - r)) s :=
          ((hp.hasDerivAt_pde (sub_nonneg.mpr hs.2) hx).continuousAt).comp
            (continuousAt_const.sub continuousAt_id)
        exact ((hc1.mul hc2).tendsto).mono_left nhdsWithin_le_nhds
    have hΦ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt Φ 0 s := by
      intro s hs
      let F : ℝ → E → ℝ := fun r x ↦ u x r * p x (t - r)
      let F' : ℝ → E → ℝ := fun r x ↦
        p x (t - r) * confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y r) x -
          u x r * backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y (t - r)) x
      have hs_nhd : Ioo 0 t ∈ 𝓝 s := Ioo_mem_nhds hs.1 hs.2
      have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) (μ.restrict Ω) :=
        Filter.Eventually.mono hs_nhd fun r hr ↦
          (hup_int r ⟨hr.1.le, hr.2.le⟩).aestronglyMeasurable
      have hF_int : Integrable (F s) (μ.restrict Ω) := hup_int s ⟨hs.1.le, hs.2.le⟩
      have h1_int : IntegrableOn
          (fun x ↦ p x (t - s) * confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y s) x)
          (Ω ∪ Ω_d) μ :=
        integrableOn_mul_confinedMasterOp (hgain s hs) (hloss s hs)
      have h2_int : IntegrableOn
          (fun x ↦ u x s * backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y (t - s)) x)
          (Ω ∪ Ω_d) μ :=
        integrableOn_mul_backwardMasterOp (hgain s hs) (hloss s hs)
      have hS_int : IntegrableOn (F' s) (Ω ∪ Ω_d) μ := h1_int.sub h2_int
      have hF'_meas : AEStronglyMeasurable (F' s) (μ.restrict Ω) :=
        hS_int.aestronglyMeasurable.mono_measure (Measure.restrict_mono subset_union_left le_rfl)
      have h_le : ∀ᵐ x ∂μ.restrict Ω, ∀ r ∈ Ioo 0 t, ‖F' r x‖ ≤ dbound x := by
        filter_upwards [ae_restrict_mem hΩ] with x hx r hr
        simpa [Real.norm_eq_abs, F'] using hdbound_le r hr x hx
      have h_diff : ∀ᵐ x ∂μ.restrict Ω, ∀ r ∈ Ioo 0 t, HasDerivAt (F · x) (F' r x) r := by
        filter_upwards [ae_restrict_mem hΩ] with x hx r hr
        have hd1 := hu.hasDerivAt_pde hr.1.le hx
        have hd2 := (hp.hasDerivAt_pde (sub_nonneg.mpr hr.2.le) hx).comp r
          ((hasDerivAt_const r t).sub (hasDerivAt_id r))
        have hmul := hd1.mul hd2
        convert hmul using 1
        · ext u; rfl
        · dsimp only [F', Function.comp_apply]; ring
      have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhd hF_meas hF_int hF'_meas
        h_le hdbound_int h_diff).2
      have hzero : ∫ x in Ω, F' s x ∂μ = 0 := by
        have h_Ωd : ∫ x in Ω_d, F' s x ∂μ = 0 := by
          have h0 : ∫ x in Ω_d, F' s x ∂μ = ∫ _ in Ω_d, (0 : ℝ) ∂μ :=
            setIntegral_congr_fun hΩ_d fun x hx ↦ by
              simp [F', hu.volume_constraint hs.1.le hx,
                hp.volume_constraint (sub_nonneg.mpr hs.2.le) hx]
          rw [h0, integral_zero]
        have hunion : ∫ x in Ω ∪ Ω_d, F' s x ∂μ =
            (∫ x in Ω, F' s x ∂μ) + ∫ x in Ω_d, F' s x ∂μ :=
          setIntegral_union hdisj hΩ_d (hS_int.mono_set subset_union_left)
            (hS_int.mono_set subset_union_right)
        have hdual : ∫ x in Ω ∪ Ω_d, F' s x ∂μ = 0 := by
          rw [show F' s = fun x ↦
              p x (t - s) * confinedMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ u y s) x -
                u x s * backwardMasterOp μ (Ω ∪ Ω_d) γ (fun y ↦ p y (t - s)) x from rfl,
            integral_sub h1_int h2_int,
            integral_mul_confinedMasterOp_eq_integral_mul_backwardMasterOp
              (hgain s hs) (hloss s hs),
            sub_self]
        linarith
      rwa [hzero] at key
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hΦ_cont
      hΦ_deriv .zero
    rw [intervalIntegral.integral_zero] at hftc
    have hΦ_t : Φ t = ∫ x in Ω, u x t ∂μ := by
      refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
      rw [sub_self, hp.init_eq hx, mul_one]
    have hΦ_0 : Φ 0 = ∫ x in Ω, u₀ x * p x t ∂μ := by
      refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
      rw [sub_zero, hu.init_eq hx]
    linarith

/-- **Dual forward-density mean exit-time identity**: if the survival pairing
$\int_\Omega u(x, t)\,d\mu(x) = \int_\Omega u_0(x) p(x, t)\,d\mu(x)$ holds for all $t > 0$
and $(x, t) \mapsto u_0(x) p(x, t)$ is integrable on $\Omega \times (0, \infty)$, then
$\int_\Omega u_0(x) w_1(x)\,d\mu(x) = \langle T_x \rangle$. -/
theorem integral_init_mul_exitMoment_one_eq_totalMeanExitTime [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {Ω : Set E} (hΩ : MeasurableSet Ω) {u₀ : E → ℝ} {u p : E → ℝ → ℝ}
    (hpair : ∀ t > 0, ∫ x in Ω, u x t ∂μ = ∫ x in Ω, u₀ x * p x t ∂μ)
    (hjoint : IntegrableOn (fun q : E × ℝ ↦ u₀ q.1 * p q.1 q.2) (Ω ×ˢ Ioi (0 : ℝ))
      (μ.prod volume)) :
    ∫ x in Ω, u₀ x * exitMoment p 1 x ∂μ = totalMeanExitTime μ Ω u := by
  have hjoint' : Integrable (Function.uncurry fun x t ↦ u₀ x * p x t)
      ((μ.restrict Ω).prod (volume.restrict (Ioi 0))) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at hjoint
  have hLHS : ∫ x in Ω, u₀ x * exitMoment p 1 x ∂μ =
      ∫ x in Ω, (∫ t in Ioi (0 : ℝ), u₀ x * p x t ∂volume) ∂μ := by
    refine setIntegral_congr_fun hΩ fun x _ ↦ ?_
    rw [exitMoment_one, integral_const_mul]
  rw [hLHS, integral_integral_swap hjoint', totalMeanExitTime_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  exact (hpair t ht).symm

end MeanExitTimeAndMoments

/-! ### Part 6: Closed-form continuum witness on $(0, 1)$ and swapped-differential counterexample -/

section ContinuumWitnessAndErratum2

/-- Uniform unit-radius jump kernel $\gamma(x, y) = \mathbf{1}_{|x - y| < 1}$ on `ℝ`. -/
def benchKernel (x y : ℝ) : ℝ :=
  if |x - y| < 1 then 1 else 0

/-- Initial probability density $u_0 = \mathbf{1}_{(0, 1)}$ on `ℝ`. -/
def benchInitDensity (x : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 then 1 else 0

/-- Closed-form exponential exit density $u(x, t) = \mathbf{1}_{(0, 1)}(x) e^{-t}$ on `ℝ`. -/
def benchExitDensity (x t : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 then Real.exp (-t) else 0

/-- Closed-form exit-time moments $w_k(x) = \mathbf{1}_{(0, 1)}(x) k!$. -/
def benchMoment (k : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 then (k.factorial : ℝ) else 0

/-- Pointwise evaluation of `benchKernel`. -/
theorem benchKernel_apply (x y : ℝ) :
    benchKernel x y = if |x - y| < 1 then 1 else 0 := by rfl

/-- Pointwise evaluation of `benchInitDensity`. -/
theorem benchInitDensity_apply (x : ℝ) :
    benchInitDensity x = if x ∈ Ioo (0 : ℝ) 1 then 1 else 0 := by rfl

/-- Pointwise evaluation of `benchExitDensity`. -/
theorem benchExitDensity_apply (x t : ℝ) :
    benchExitDensity x t = if x ∈ Ioo (0 : ℝ) 1 then Real.exp (-t) else 0 := by rfl

/-- Pointwise evaluation of `benchMoment`. -/
theorem benchMoment_apply (k : ℕ) (x : ℝ) :
    benchMoment k x = if x ∈ Ioo (0 : ℝ) 1 then (k.factorial : ℝ) else 0 := by rfl

/-- `benchKernel` is symmetric, nonnegative, and of finite range `1`. -/
theorem isFiniteRangeKernel_benchKernel :
    IsFiniteRangeKernel benchKernel 1 ∧
      ∀ x y, 0 ≤ benchKernel x y ∧ benchKernel x y = benchKernel y x :=
  ⟨isFiniteRangeKernel_iff.mpr ⟨one_pos, fun x y hd ↦ by
    dsimp only [benchKernel]
    rw [Real.dist_eq] at hd
    exact ite_eq_right (not_lt.mpr hd)⟩,
   fun x y ↦ ⟨by dsimp only [benchKernel]; split_ifs <;> norm_num,
     by dsimp only [benchKernel]; rw [abs_sub_comm]⟩⟩

private lemma setIntegral_Ioo_one (a b : ℝ) (hab : a ≤ b) :
    ∫ _ in Ioo a b, (1 : ℝ) ∂volume = b - a := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integrableOn_Ioo_const (S : Set ℝ) (a b c : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (Ioo a b).indicator (fun _ ↦ c) y) S volume :=
  ((continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
    measurableSet_Ioo).integrableOn

private lemma setIntegral_Ioo_indicator_const (S : Set ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hsub : Ioo a b ⊆ S) :
    ∫ y in S, (Ioo a b).indicator (fun _ ↦ c) y ∂volume = c * (b - a) := by
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
    setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  ring

private lemma masterOp_bench_Ioo_const (c : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let Ω : Set ℝ := Ioo 0 1
    let Ω_d : Set ℝ := interactionDomain Ω 1
    let f : ℝ → ℝ := fun y ↦ if y ∈ Ω then c else 0
    confinedMasterOp volume (Ω ∪ Ω_d) benchKernel f x = -c ∧
      backwardMasterOp volume (Ω ∪ Ω_d) benchKernel f x = -c := by
  dsimp only
  have hS : Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1 = Ioo (-1 : ℝ) 2 := by
    have h := union_interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
    norm_num at h
    exact h
  have hf_eq : (fun y : ℝ ↦ (if y ∈ Ioo (0 : ℝ) 1 then c else 0) * benchKernel y x -
      (if x ∈ Ioo (0 : ℝ) 1 then c else 0) * benchKernel x y) =
      fun y ↦ (Ioo (0 : ℝ) 1).indicator (fun _ ↦ c) y -
        (Ioo (x - 1) (x + 1)).indicator (fun _ ↦ c) y := by
    ext y
    have hx_sub : ∀ z ∈ Ioo (0 : ℝ) 1, benchKernel z x = 1 := fun z hz ↦ by
      dsimp only [benchKernel]
      exact ite_eq_left (abs_lt.mpr ⟨by linarith [hz.1, hx.2], by linarith [hz.2, hx.1]⟩)
    have h1 : (if y ∈ Ioo (0 : ℝ) 1 then c else 0) * benchKernel y x =
        (Ioo (0 : ℝ) 1).indicator (fun _ ↦ c) y := by
      by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · simp [hy, hx_sub y hy]
      · simp [hy]
    have h2 : (if x ∈ Ioo (0 : ℝ) 1 then c else 0) * benchKernel x y =
        (Ioo (x - 1) (x + 1)).indicator (fun _ ↦ c) y := by
      have hy_iff : |x - y| < 1 ↔ y ∈ Ioo (x - 1) (x + 1) := by
        rw [abs_lt]
        constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
      by_cases hy : y ∈ Ioo (x - 1) (x + 1)
      · simp [hx, benchKernel, hy_iff.mpr hy, hy]
      · simp [hx, benchKernel, mt hy_iff.mp hy, hy]
    rw [h1, h2]
  have hconf : confinedMasterOp volume (Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1)
      benchKernel (fun y ↦ if y ∈ Ioo (0 : ℝ) 1 then c else 0) x = -c := by
    rw [confinedMasterOp_apply, hS, hf_eq, integral_sub
      (integrableOn_Ioo_const (Ioo (-1) 2) 0 1 c)
      (integrableOn_Ioo_const (Ioo (-1) 2) (x - 1) (x + 1) c)]
    have hi1 := setIntegral_Ioo_indicator_const (Ioo (-1) 2) 0 1 c zero_le_one
      (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hi2 := setIntegral_Ioo_indicator_const (Ioo (-1) 2) (x - 1) (x + 1) c (by linarith)
      (fun y hy ↦ ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
    rw [hi1, hi2]
    ring
  have hback : backwardMasterOp volume (Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1)
      benchKernel (fun y ↦ if y ∈ Ioo (0 : ℝ) 1 then c else 0) x = -c := by
    rw [← confinedMasterOp_eq_backwardMasterOp_of_symm _ _
      (fun a b ↦ (isFiniteRangeKernel_benchKernel.2 a b).2)]
    exact hconf
  exact ⟨hconf, hback⟩

/-- `benchExitDensity` is a genuine `IsExitDensitySolution` and `IsBackwardExitSurvivalSolution`
on $\Omega = (0, 1)$, $\lambda = 1$, $\Omega_d = (-1, 2) \setminus (0, 1)$. -/
theorem benchExitDensity_isSolution :
    let Ω : Set ℝ := Ioo 0 1
    let Ω_d : Set ℝ := interactionDomain Ω 1
    Ω_d = Ioo (-1) 2 \ Ioo 0 1 ∧
    IsExitDensitySolution volume Ω Ω_d benchKernel benchInitDensity benchExitDensity ∧
    IsBackwardExitSurvivalSolution volume Ω Ω_d benchKernel benchExitDensity := by
  dsimp only
  have hΩ_d : interactionDomain (Ioo (0 : ℝ) 1) 1 = Ioo (-1) 2 \ Ioo 0 1 := by
    have h := interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
    norm_num at h
    exact h
  refine ⟨hΩ_d, ?_, ?_⟩
  · rw [isExitDensitySolution_iff]
    refine ⟨fun x hx ↦ by simp [benchInitDensity, hx], ?_, fun t _ x hx ↦ ?_,
      fun t _ x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hcongr : ∫ x in Ioo (0 : ℝ) 1, benchInitDensity x ∂volume =
          ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) ∂volume :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp [benchInitDensity, hx]
      rw [hcongr, setIntegral_Ioo_one 0 1 zero_le_one]
      norm_num
    · have h_eq : (fun s ↦ benchExitDensity x s) = fun s ↦ Real.exp (-s) := by
        ext s; simp [benchExitDensity, hx]
      have h_op := (masterOp_bench_Ioo_const (Real.exp (-t)) hx).1
      have h_eq_f : (fun y ↦ benchExitDensity y t) =
          fun y ↦ if y ∈ Ioo (0 : ℝ) 1 then Real.exp (-t) else 0 := rfl
      rw [h_eq, h_eq_f, h_op]
      simpa using ((hasDerivAt_id t).neg.exp)
    · have hx_not : x ∉ Ioo (0 : ℝ) 1 := (interactionDomain_subset_compl (Ioo 0 1) 1) hx
      simp [benchExitDensity, hx_not]
    · simp [benchExitDensity, benchInitDensity, hx]
  · refine ⟨fun t _ x hx ↦ ?_, fun t _ x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h_eq : (fun s ↦ benchExitDensity x s) = fun s ↦ Real.exp (-s) := by
        ext s; simp [benchExitDensity, hx]
      have h_op := (masterOp_bench_Ioo_const (Real.exp (-t)) hx).2
      have h_eq_f : (fun y ↦ benchExitDensity y t) =
          fun y ↦ if y ∈ Ioo (0 : ℝ) 1 then Real.exp (-t) else 0 := rfl
      rw [h_eq, h_eq_f, h_op]
      simpa using ((hasDerivAt_id t).neg.exp)
    · have hx_not : x ∉ Ioo (0 : ℝ) 1 := (interactionDomain_subset_compl (Ioo 0 1) 1) hx
      simp [benchExitDensity, hx_not]
    · simp [benchExitDensity, hx]

/-- Exact remaining mass, outward flux, moments $w_k$, and mean exit time on the continuum
benchmark witness on $\Omega = (0, 1)$. -/
theorem benchExitDensity_identities :
    let Ω : Set ℝ := Ioo 0 1
    let Ω_d : Set ℝ := interactionDomain Ω 1
    (∀ t : ℝ, ∫ x in Ω, benchExitDensity x t ∂volume = Real.exp (-t)) ∧
    (∀ t : ℝ, ∫ x in Ω, ∫ y in Ω_d, benchExitDensity x t * benchKernel x y ∂volume ∂volume =
      Real.exp (-t)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, exitMoment benchExitDensity k x = benchMoment k x) ∧
    (∀ k : ℕ, ∀ x ∈ Ω,
      backwardMasterOp volume (Ω ∪ Ω_d) benchKernel (benchMoment (k + 1)) x =
        -((k + 1 : ℕ) : ℝ) * benchMoment k x) ∧
    (∀ x ∈ Ω, backwardMasterOp volume (Ω ∪ Ω_d) benchKernel (benchMoment 1) x = -1) ∧
    (totalMeanExitTime volume Ω benchExitDensity = 1 ∧
      ∫ x in Ω, benchInitDensity x * exitMoment benchExitDensity 1 x ∂volume = 1) := by
  dsimp only
  have hΩ_d : interactionDomain (Ioo (0 : ℝ) 1) 1 = Ioo (-1) 2 \ Ioo 0 1 := by
    have h := interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
    norm_num at h
    exact h
  have hmass : ∀ t : ℝ, ∫ x in Ioo (0 : ℝ) 1, benchExitDensity x t ∂volume = Real.exp (-t) := by
    intro t
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, benchExitDensity x t ∂volume =
        ∫ _ in Ioo (0 : ℝ) 1, Real.exp (-t) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by simp [benchExitDensity, hx]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo]
    norm_num
  have hflux : ∀ t : ℝ,
      ∫ x in Ioo (0 : ℝ) 1, ∫ y in interactionDomain (Ioo (0 : ℝ) 1) 1,
        benchExitDensity x t * benchKernel x y ∂volume ∂volume = Real.exp (-t) := by
    intro t
    have h_inner : ∀ x ∈ Ioo (0 : ℝ) 1,
        ∫ y in interactionDomain (Ioo (0 : ℝ) 1) 1,
          benchExitDensity x t * benchKernel x y ∂volume = Real.exp (-t) := by
      intro x hx
      rw [hΩ_d]
      have h_all : ∫ y in Ioo (-1 : ℝ) 2, benchKernel x y ∂volume = 2 := by
        have hcongr : ∫ y in Ioo (-1 : ℝ) 2, benchKernel x y ∂volume =
            ∫ y in Ioo (-1 : ℝ) 2,
              (Ioo (x - 1) (x + 1)).indicator (fun _ ↦ (1 : ℝ)) y ∂volume := by
          refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
          dsimp only [benchKernel]
          have hy_iff : |x - y| < 1 ↔ y ∈ Ioo (x - 1) (x + 1) := by
            rw [abs_lt]
            constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
          by_cases hy : y ∈ Ioo (x - 1) (x + 1)
          · simp [hy_iff.mpr hy, hy]
          · simp [mt hy_iff.mp hy, hy]
        rw [hcongr, setIntegral_Ioo_indicator_const (Ioo (-1) 2) (x - 1) (x + 1) 1 (by linarith)
          (fun y hy ↦ ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)]
        ring
      have h_Ioo : ∫ y in Ioo (0 : ℝ) 1, benchKernel x y ∂volume = 1 := by
        have hcongr : ∫ y in Ioo (0 : ℝ) 1, benchKernel x y ∂volume =
            ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) ∂volume := by
          refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
          dsimp only [benchKernel]
          exact ite_eq_left (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
        rw [hcongr, setIntegral_Ioo_one 0 1 zero_le_one]
        norm_num
      have h_int_Ioo : IntegrableOn (benchKernel x) (Ioo (-1 : ℝ) 2) volume := by
        refine (integrableOn_const (C := (1 : ℝ)) (measure_Ioo_lt_top (μ := volume)).ne).mono'
          ?_ ?_
        · exact (Measurable.ite (measurableSet_lt
            ((measurable_const.sub measurable_id).norm) measurable_const)
            measurable_const measurable_const).aestronglyMeasurable
        · exact ae_of_all _ fun y ↦ by
            dsimp only [benchKernel]
            split_ifs <;> norm_num
      have hunion : Ioo (-1 : ℝ) 2 = Ioo 0 1 ∪ (Ioo (-1 : ℝ) 2 \ Ioo 0 1) := by
        have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := fun y hy ↦
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact (Set.union_sdiff_cancel hsub).symm
      have hsplit : ∫ y in Ioo (-1 : ℝ) 2, benchKernel x y ∂volume =
          (∫ y in Ioo (0 : ℝ) 1, benchKernel x y ∂volume) +
            ∫ y in Ioo (-1 : ℝ) 2 \ Ioo 0 1, benchKernel x y ∂volume := by
        nth_rw 1 [hunion]
        exact setIntegral_union disjoint_sdiff_self_right
          (measurableSet_Ioo.diff measurableSet_Ioo)
          (h_int_Ioo.mono_set fun y hy ↦ by rw [hunion]; exact Or.inl hy)
          (h_int_Ioo.mono_set fun y hy ↦ by rw [hunion]; exact Or.inr hy)
      have hdiff_1 : ∫ y in Ioo (-1 : ℝ) 2 \ Ioo 0 1, benchKernel x y ∂volume = 1 := by linarith
      rw [integral_const_mul,
        show benchExitDensity x t = Real.exp (-t) by simp [benchExitDensity, hx],
        hdiff_1, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioo h_inner, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioo]
    norm_num
  have hmom : ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, exitMoment benchExitDensity k x = benchMoment k x := by
    intro k hk x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [exitMoment_apply, benchMoment, hx, ↓reduceIte]
      have hcongr : ∫ t in Ioi (0 : ℝ), ((m + 1 : ℕ) : ℝ) * t ^ ((m + 1) - 1) *
          benchExitDensity x t =
          ((m + 1 : ℕ) : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ ((m : ℝ)) * Real.exp (-(1 * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [benchExitDensity, hx, ↓reduceIte, one_mul, Nat.succ_sub_one, Real.rpow_natCast]
        ring
      have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := 1)
        (by positivity) one_pos
      simp only [add_sub_cancel_right] at hgam
      rw [hcongr, hgam, one_div_one, Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial,
        Nat.factorial_succ]
      push_cast
      ring
    · simp [exitMoment_apply, benchExitDensity, benchMoment, hx]
  have hhier : ∀ k : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1,
      backwardMasterOp volume (Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1)
        benchKernel (benchMoment (k + 1)) x = -((k + 1 : ℕ) : ℝ) * benchMoment k x := by
    intro k x hx
    have h_op := (masterOp_bench_Ioo_const (((k + 1).factorial : ℕ) : ℝ) hx).2
    have h_eq_f : benchMoment (k + 1) =
        fun y ↦ if y ∈ Ioo (0 : ℝ) 1 then (((k + 1).factorial : ℕ) : ℝ) else 0 := rfl
    rw [h_eq_f, h_op]
    simp only [benchMoment, hx, ↓reduceIte, Nat.factorial_succ]
    push_cast
    ring
  have hmean1 : ∀ x ∈ Ioo (0 : ℝ) 1,
      backwardMasterOp volume (Ioo (0 : ℝ) 1 ∪ interactionDomain (Ioo (0 : ℝ) 1) 1)
        benchKernel (benchMoment 1) x = -1 := by
    intro x hx
    simpa [benchMoment, hx] using hhier 0 x hx
  have htot : totalMeanExitTime volume (Ioo (0 : ℝ) 1) benchExitDensity = 1 := by
    rw [totalMeanExitTime_apply]
    simp_rw [hmass]
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := 1) zero_lt_one one_pos
    simpa using h1
  have hdual :
      ∫ x in Ioo (0 : ℝ) 1, benchInitDensity x * exitMoment benchExitDensity 1 x ∂volume = 1 := by
    have hcongr :
        ∫ x in Ioo (0 : ℝ) 1, benchInitDensity x * exitMoment benchExitDensity 1 x ∂volume =
          ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [hmom 1 le_rfl x]
      simp [benchInitDensity, benchMoment, hx]
    rw [hcongr, setIntegral_Ioo_one 0 1 zero_le_one]
    norm_num
  exact ⟨hmass, hflux, hmom, hhier, hmean1, htot, hdual⟩

/-- Counterexample for the swapped-differential exit-CDF display:
integrating with the inner differential over $\Omega_d$ and the outer differential over $\Omega$
evaluates $u(y, s) = 0$ on $y \in \Omega_d$ and yields $0$ identically. On the continuum witness
at $t = 1$, $1 - \int_\Omega u(y, 1)\,dy = 1 - e^{-1} \ne 0$, refuting equality with the
swapped integral. -/
theorem not_exitCDF_eq_paper_display_swapped :
    let Ω : Set ℝ := Ioo 0 1
    let Ω_d : Set ℝ := interactionDomain Ω 1
    IsExitDensitySolution volume Ω Ω_d benchKernel benchInitDensity benchExitDensity ∧
    1 - ∫ y in Ω, benchExitDensity y 1 ∂volume = 1 - Real.exp (-1) ∧
    ∫ s in (0 : ℝ)..1, ∫ z in Ω, ∫ y in Ω_d,
      benchExitDensity y s * benchKernel y z ∂volume ∂volume = 0 ∧
    1 - ∫ y in Ω, benchExitDensity y 1 ∂volume ≠
      ∫ s in (0 : ℝ)..1, ∫ z in Ω, ∫ y in Ω_d,
        benchExitDensity y s * benchKernel y z ∂volume ∂volume := by
  dsimp only
  have hsol := benchExitDensity_isSolution.2.1
  have hmass1 := benchExitDensity_identities.1 1
  have hswapped : ∫ s in (0 : ℝ)..1, ∫ z in Ioo (0 : ℝ) 1,
      ∫ y in interactionDomain (Ioo (0 : ℝ) 1) 1,
        benchExitDensity y s * benchKernel y z ∂volume ∂volume = 0 := by
    have hinner : ∀ s : ℝ, ∀ z : ℝ,
        ∫ y in interactionDomain (Ioo (0 : ℝ) 1) 1,
          benchExitDensity y s * benchKernel y z ∂volume = 0 := by
      intro s z
      have hΩd_meas : MeasurableSet (interactionDomain (Ioo (0 : ℝ) 1) 1) :=
        measurableSet_interactionDomain measurableSet_Ioo 1
      have hcongr : ∫ y in interactionDomain (Ioo (0 : ℝ) 1) 1,
          benchExitDensity y s * benchKernel y z ∂volume =
          ∫ _ in interactionDomain (Ioo (0 : ℝ) 1) 1, (0 : ℝ) ∂volume := by
        refine setIntegral_congr_fun hΩd_meas fun y hy ↦ ?_
        have hy_not : y ∉ Ioo (0 : ℝ) 1 := (interactionDomain_subset_compl (Ioo 0 1) 1) hy
        simp [benchExitDensity, hy_not]
      rw [hcongr, integral_zero]
    simp_rw [hinner, integral_zero, intervalIntegral.integral_zero]
  refine ⟨hsol, by rw [hmass1], hswapped, ?_⟩
  rw [hmass1, hswapped]
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end ContinuumWitnessAndErratum2

end Papers.arxiv_1411_1817
