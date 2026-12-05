module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu, "Random Attractors of Stochastic
   Lattice Dynamical Systems Driven by Fractional Brownian Motions and its Erratum",
   arXiv:1408.6128 (v1), https://arxiv.org/abs/1408.6128, DOI:
   https://doi.org/10.1142/S0218127413500417. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1408_6128.FractionalOU
public import Papers.arxiv_1408_6128.LatticeRDS

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pullback Absorption for Stochastic Lattice Dynamical Systems (`Section 4`, Part I)

This module formalizes the first part of Section 4 of Gu (2013/2014) (`arXiv:1408.6128v1`,
`fBm_RA12.tex`, lines 535–540 and 583–686):

1. Restriction of the canonical fractional Brownian motion metric dynamical system and generated
   continuous random dynamical system to the `θ_t`-invariant full-measure subspace
   `\bar{\Omega} = subquadraticGrowthSet` (`fBm_RA12.tex`, lines 535–540):
   `SubquadraticOmega`, `wienerShiftSub`, `subquadraticLaw`, `isErgodicMDS_subquadratic`,
   `ldsPhiSub`, `isContinuousRDS_ldsPhiSub`.
2. Pathwise differentiability and exponential forward contraction of the difference of any two SLDS
   trajectories (Eq. (20), lines 589–617): `slds_diff_hasDerivWithinAt`, `slds_diff_exp_decay`,
   `slds_diff_tendsto_zero`.
3. Pathwise differentiability and repaired differential/integral comparison of `u(t) - \bar{u}(t)`
   (Eqs. (21)–(24) repaired to include the omitted `-κ A \bar{u}(s) + g` terms in
   `fracOUResidual`, lines 619–686): `fracOUResidual`, `slds_sub_fracOU_hasDerivWithinAt`,
   `slds_sub_fracOU_bound_repaired`, `absorbingRadiusRepaired`,
   `isPathwiseTemperedPositiveRV_absorbingRadiusSub`,
   `isTemperedPositiveRV_absorbingRadiusRepaired`,
   `pullback_sub_fracOU_bound_repaired`, `isPullbackAbsorbing_closedBall_fracOU`,
   `isPullbackAbsorbing_closedBall_zero`.

## Source correspondence

* Section 3 (`fBm_RA12.tex`, lines 535–540): `SubquadraticOmega`, `isErgodicMDS_subquadratic`,
  `isContinuousRDS_ldsPhiSub`.
* Section 4 (`fBm_RA12.tex`, lines 589–686, Eqs. (20)–(24)):
  `slds_diff_hasDerivWithinAt`, `slds_diff_exp_decay`, `slds_sub_fracOU_bound_repaired`,
  `absorbingRadiusRepaired`, `pullback_sub_fracOU_bound_repaired`,
  `isPullbackAbsorbing_closedBall_fracOU`, `isPullbackAbsorbing_closedBall_zero`.

## Formalization Notes

See `Papers/arxiv-1408.6128/README.md` (`## Formalization Notes`, Note 3 on the omitted
`-κ A \bar{u} + g` terms in Eqs. (21)–(24)).
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero RealInnerProductSpace Papers.arxiv_1408_6128

variable {f : ℤ → ℝ → ℝ}

/-! ### Restricted ergodic MDS and continuous RDS on `\bar{\Omega}` (`fBm_RA12.tex`) -/

section RestrictedMDS

/-- The `θ_t`-invariant full-measure subspace `\bar{\Omega} = subquadraticGrowthSet` equipped with
the trace Borel `σ`-algebra. -/
abbrev SubquadraticOmega : Type := ↥subquadraticGrowthSet

lemma wienerShift_mem_subquadraticGrowthSet (t : ℝ) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) :
    wienerShift t ω ∈ subquadraticGrowthSet := by
  rw [← Set.mem_preimage, wienerShift_preimage_subquadraticGrowthSet]
  exact hω

/-- Wiener shift flow restricted to the invariant subspace `SubquadraticOmega` (`\bar{\Omega}`). -/
noncomputable def wienerShiftSub (t : ℝ) (ω : SubquadraticOmega) : SubquadraticOmega :=
  ⟨wienerShift t ω.1, wienerShift_mem_subquadraticGrowthSet t ω.2⟩

/-- Trace probability measure of `fbmPathLaw` on `SubquadraticOmega` (`\bar{\Omega}`). -/
noncomputable def subquadraticLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    Measure SubquadraticOmega :=
  (fbmPathLaw hH_half hH1 σ).comap Subtype.val

lemma subquadraticLaw_apply {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z)
    {S : Set SubquadraticOmega} (hS : MeasurableSet S) :
    subquadraticLaw hH_half hH1 σ S = fbmPathLaw hH_half hH1 σ (Subtype.val '' S) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hT ↦ measurableSet_subquadraticGrowthSet.subtype_image hT) _ hS

instance instIsProbabilityMeasureSubquadraticLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) : IsProbabilityMeasure (subquadraticLaw hH_half hH1 σ) where
  measure_univ := by
    rw [subquadraticLaw_apply hH_half hH1 σ MeasurableSet.univ, Subtype.coe_image_univ]
    have hprob := instIsProbabilityMeasureFbmPathLaw hH_half hH1 σ
    have hnull := compl_subquadraticGrowthSet_null hH_half hH1 σ
    have hunion := measure_add_measure_compl (μ := fbmPathLaw hH_half hH1 σ)
      measurableSet_subquadraticGrowthSet
    rw [hnull, add_zero, measure_univ] at hunion
    exact hunion

lemma measurePreserving_subtype_val_subquadraticLaw {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) :
    MeasurePreserving Subtype.val (subquadraticLaw hH_half hH1 σ) (fbmPathLaw hH_half hH1 σ) where
  measurable := measurable_subtype_coe
  map_eq := by
    ext E hE
    rw [Measure.map_apply measurable_subtype_coe hE,
      subquadraticLaw_apply hH_half hH1 σ (measurable_subtype_coe hE),
      Subtype.image_preimage_coe]
    have hnull := compl_subquadraticGrowthSet_null hH_half hH1 σ
    have hdiff : E \ (subquadraticGrowthSet ∩ E) ⊆ subquadraticGrowthSetᶜ :=
      fun _ hw h ↦ hw.2 ⟨h, hw.1⟩
    exact measure_eq_measure_of_null_sdiff Set.inter_subset_right (measure_mono_null hdiff hnull)

/-- `(SubquadraticOmega, subquadraticLaw, wienerShiftSub)` is a metric dynamical system. -/
theorem isMetricDynamicalSystem_subquadratic {H : ℝ} (hH_half : 1 / 2 < H) (hH1 : H ≤ 1)
    (σ : L2Z) :
    IsMetricDynamicalSystem (subquadraticLaw hH_half hH1 σ) wienerShiftSub where
  isProbabilityMeasure := instIsProbabilityMeasureSubquadraticLaw hH_half hH1 σ
  measurable_uncurry := by
    refine Measurable.subtype_mk ?_
    exact measurable_wienerShift_uncurry.comp (measurable_fst.prodMk
      (measurable_subtype_coe.comp measurable_snd))
  map_zero ω := Subtype.ext (congr_fun wienerShift_zero ω.1)
  map_add t s ω := Subtype.ext (congr_fun (wienerShift_add t s) ω.1)
  measurePreserving t := by
    have hm : Measurable (wienerShiftSub t) :=
      (measurable_wienerShift t).comp measurable_subtype_coe |>.subtype_mk
    refine ⟨hm, Measure.ext fun S hS ↦ ?_⟩
    rw [Measure.map_apply hm hS, subquadraticLaw_apply hH_half hH1 σ (hm hS),
      subquadraticLaw_apply hH_half hH1 σ hS]
    have himg : Subtype.val '' (wienerShiftSub t ⁻¹' S) =
        subquadraticGrowthSet ∩ wienerShift t ⁻¹' (Subtype.val '' S) := by
      ext w
      constructor
      · rintro ⟨⟨w', hw'⟩, hmem, rfl⟩
        exact ⟨hw', ⟨wienerShiftSub t ⟨w', hw'⟩, hmem, rfl⟩⟩
      · rintro ⟨hw, ⟨⟨y, hy⟩, hyS, hy_eq⟩⟩
        refine ⟨⟨w, hw⟩, ?_, rfl⟩
        have hsub_eq : wienerShiftSub t ⟨w, hw⟩ = ⟨y, hy⟩ := Subtype.ext hy_eq.symm
        rwa [Set.mem_preimage, hsub_eq]
    have hmeas_img : MeasurableSet (Subtype.val '' S) :=
      measurableSet_subquadraticGrowthSet.subtype_image hS
    have hmp := measurePreserving_wienerShift hH_half hH1 σ t
    rw [himg]
    have hnull := compl_subquadraticGrowthSet_null hH_half hH1 σ
    have hdiff : (wienerShift t ⁻¹' (Subtype.val '' S)) \
        (subquadraticGrowthSet ∩ wienerShift t ⁻¹' (Subtype.val '' S)) ⊆
        subquadraticGrowthSetᶜ := fun _ hw h ↦ hw.2 ⟨h, hw.1⟩
    rw [measure_eq_measure_of_null_sdiff Set.inter_subset_right (measure_mono_null hdiff hnull),
      hmp.measure_preimage hmeas_img.nullMeasurableSet]

/-- Ergodicity of the restricted metric dynamical system `(SubquadraticOmega, subquadraticLaw,
wienerShiftSub)` for `1 / 2 < H < 1`. -/
theorem isErgodicMDS_subquadratic {H : ℝ} (hH_half : 1 / 2 < H) (hH_lt : H < 1) (σ : L2Z) :
    IsErgodicMDS (subquadraticLaw hH_half hH_lt.le σ) wienerShiftSub where
  toIsMetricDynamicalSystem := isMetricDynamicalSystem_subquadratic hH_half hH_lt.le σ
  ergodic {t} ht := by
    have hmds := isMetricDynamicalSystem_subquadratic hH_half hH_lt.le σ
    have herg := ergodic_wienerShift hH_half hH_lt σ ht
    refine Ergodic.of_preimage_eq (hmds.measurePreserving t) (fun {S} hS hinv ↦ ?_)
    let E : Set FbmPathSpace := Subtype.val '' S
    have hE_meas : MeasurableSet E := measurableSet_subquadraticGrowthSet.subtype_image hS
    have hE_pre : wienerShift t ⁻¹' E = E := by
      ext w
      constructor
      · rintro ⟨⟨y, hy⟩, hyS, hy_eq⟩
        have hmem_pre : w ∈ wienerShift t ⁻¹' subquadraticGrowthSet := by
          change wienerShift t w ∈ subquadraticGrowthSet
          rw [← hy_eq]
          exact hy
        have hw : w ∈ subquadraticGrowthSet := by
          rw [wienerShift_preimage_subquadraticGrowthSet t] at hmem_pre
          exact hmem_pre
        have hmem_pre' : (⟨w, hw⟩ : SubquadraticOmega) ∈ wienerShiftSub t ⁻¹' S := by
          change wienerShiftSub t ⟨w, hw⟩ ∈ S
          have heq : wienerShiftSub t ⟨w, hw⟩ = ⟨y, hy⟩ := Subtype.ext hy_eq.symm
          rwa [heq]
        rw [hinv] at hmem_pre'
        exact ⟨⟨w, hw⟩, hmem_pre', rfl⟩
      · rintro ⟨⟨w, hw⟩, hwS, rfl⟩
        rw [← hinv] at hwS
        exact ⟨wienerShiftSub t ⟨w, hw⟩, hwS, rfl⟩
    have hE_ae : wienerShift t ⁻¹' E =ᵐ[fbmPathLaw hH_half hH_lt.le σ] E := by
      rw [hE_pre]
    rcases herg.ae_empty_or_univ hE_meas.nullMeasurableSet hE_ae with h0 | h1
    · rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, subquadraticLaw_apply hH_half hH_lt.le σ hS]
      exact Or.inl (ae_eq_empty.mp h0)
    · rw [eventuallyEmptyOrUniv_iff', ae_eq_univ]
      have hprob := instIsProbabilityMeasureSubquadraticLaw hH_half hH_lt.le σ
      have h1' : fbmPathLaw hH_half hH_lt.le σ E = 1 := by
        have := instIsProbabilityMeasureFbmPathLaw hH_half hH_lt.le σ
        rw [measure_congr h1, measure_univ]
      have hsub_one : subquadraticLaw hH_half hH_lt.le σ S = 1 := by
        rwa [subquadraticLaw_apply hH_half hH_lt.le σ hS]
      have hunion := measure_add_measure_compl (μ := subquadraticLaw hH_half hH_lt.le σ) hS
      rw [hsub_one, measure_univ] at hunion
      exact Or.inr ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hunion))

/-- The SLDS semiflow restricted to `SubquadraticOmega` (`\bar{\Omega}`). -/
noncomputable def ldsPhiSub {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z)
    (t : ℝ≥0) (ω : SubquadraticOmega) (u₀ : L2Z) : L2Z :=
  ldsPhi hκ hlam hf g t ω.1 u₀

/-- The restricted semiflow `ldsPhiSub` forms a continuous random dynamical system on `L2Z`
over `wienerShiftSub`. -/
theorem isContinuousRDS_ldsPhiSub {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    IsContinuousRDS wienerShiftSub (ldsPhiSub hκ hlam hf g) where
  measurable_uncurry := by
    have hcrds := proposition_CRDS hκ hlam hf g
    exact hcrds.measurable_uncurry.comp (measurable_fst.prodMk
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  map_zero ω x := ldsPhi_zero hκ hlam hf g ω.1 x
  cocycle s t ω x := ldsPhi_cocycle hκ hlam hf g s t ω.1 x
  continuous_space t ω := (proposition_CRDS hκ hlam hf g).continuous_space t ω.1

end RestrictedMDS

/-! ### Forward pathwise contraction of any two trajectories (Eq. (20), lines 589–617) -/

section ForwardContraction

/-- Pathwise differentiability of the difference `u(t) - w(t)` of any two SLDS solutions:
`(d/dt)(u(t) - w(t)) = -κ A(u(t) - w(t)) - λ(u(t) - w(t)) + (f(u(t)) - f(w(t)))`. -/
theorem slds_diff_hasDerivWithinAt {κ lam L K p : ℝ} (hf : IsDissipativeNonlinearity f L K p)
    (g : L2Z) (ω : FbmPathSpace) {u₀ w₀ : L2Z} {T : ℝ} (hT : 0 ≤ T) {u w : ℝ → L2Z}
    (hu : IsSldsIntegralSolOn κ lam f g ω u₀ T u)
    (hw : IsSldsIntegralSolOn κ lam f g ω w₀ T w) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ u s - w s)
        (-κ • opA (u t - w t) - lam • (u t - w t) + (nemytskii f (u t) - nemytskii f (w t)))
        (Icc 0 T) t := by
  have hvu := (isRodeIntegralSolOn_iff_isRodeDiffSolOn hf g ω u₀ hT _).mp
    ((isSldsIntegralSolOn_iff_isRodeIntegralSolOn κ lam f g ω u₀ T u).mp hu)
  have hvw := (isRodeIntegralSolOn_iff_isRodeDiffSolOn hf g ω w₀ hT _).mp
    ((isSldsIntegralSolOn_iff_isRodeIntegralSolOn κ lam f g ω w₀ T w).mp hw)
  intro t ht
  have hd := (hvu.2.2 t ht).sub (hvw.2.2 t ht)
  have hfun : ((fun s ↦ u s - ω s) - (fun s ↦ w s - ω s)) = fun s ↦ u s - w s :=
    funext fun _ ↦ by dsimp only [Pi.sub_apply]; abel
  have hval : rodeDrift κ lam f g ω t (u t - ω t) - rodeDrift κ lam f g ω t (w t - ω t) =
      -κ • opA (u t - w t) - lam • (u t - w t) + (nemytskii f (u t) - nemytskii f (w t)) := by
    rw [rodeDrift_eq_sldsDrift, rodeDrift_eq_sldsDrift, sub_add_cancel, sub_add_cancel,
      sldsDrift_def, sldsDrift_def, map_sub, smul_sub, smul_sub]
    abel
  rw [hfun, hval] at hd
  exact hd

/-- Exponential forward decay of the difference of any two SLDS solutions on `[0, T]`. -/
theorem slds_diff_exp_decay {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace)
    {u₀ w₀ : L2Z} {T : ℝ} (hT : 0 < T) {u w : ℝ → L2Z}
    (hu : IsSldsIntegralSolOn κ lam f g ω u₀ T u)
    (hw : IsSldsIntegralSolOn κ lam f g ω w₀ T w) :
    ∀ t ∈ Icc 0 T, ‖u t - w t‖ ≤ ‖u₀ - w₀‖ * Real.exp (-lam * t) := by
  have hex_u := (proposition_existence_repaired hκ hlam hf g u₀ ω hT).2.1 u hu
  have hex_w := (proposition_existence_repaired hκ hlam hf g w₀ ω hT).2.1 w hw
  intro t ht
  rw [hex_u t ht, hex_w t ht]
  have hlip := ldsPhi_lipschitz hκ hlam hf g ⟨t, ht.1⟩ ω u₀ w₀
  change ‖sldsSol hκ hlam hf g u₀ ω t - sldsSol hκ hlam hf g w₀ ω t‖ ≤
      Real.exp (-lam * t) * ‖u₀ - w₀‖ at hlip
  exact hlip.trans_eq (mul_comm _ _)

/-- Forward pathwise convergence of all trajectories to each other:
`‖φ(t, ω, u₀) - φ(t, ω, w₀)‖ → 0` as `t → ∞`. -/
theorem slds_diff_tendsto_zero {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace) (u₀ w₀ : L2Z) :
    Tendsto (fun t : ℝ≥0 ↦ ‖ldsPhi hκ hlam hf g t ω u₀ - ldsPhi hκ hlam hf g t ω w₀‖)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ ldsPhi_lipschitz hκ hlam hf g t ω u₀ w₀) ?_
  have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-lam * r) * ‖u₀ - w₀‖) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).mul_const ‖u₀ - w₀‖
  exact hexp.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

end ForwardContraction

/-! ### Repaired `u(t) - \bar{u}(t)` estimate and pullback absorption (Eqs. (21)–(24)) -/

section PullbackAbsorption

/-- The full residual forcing in the pathwise equation for `u(t) - \bar{u}(t)`:
`R(s, ω) = f(\bar{u}(s, ω)) - κ A \bar{u}(s, ω) + g`. -/
noncomputable def fracOUResidual (κ : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (lam : ℝ) (s : ℝ)
    (ω : FbmPathSpace) : L2Z :=
  nemytskii f (fracOU lam s ω) - κ • opA (fracOU lam s ω) + g

lemma fracOUResidual_stationarity {κ lam : ℝ} (hlam : 0 < lam) (f : ℤ → ℝ → ℝ) (g : L2Z)
    {ω : FbmPathSpace} (hω : ω ∈ subquadraticGrowthSet) (s r : ℝ) :
    fracOUResidual κ f g lam s (wienerShift r ω) = fracOUResidual κ f g lam (s + r) ω := by
  simp only [fracOUResidual, fracOU_stationarity hlam hω s r]

lemma continuous_fracOUResidual {κ lam L K p : ℝ} (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) :
    Continuous (fun s : ℝ ↦ fracOUResidual κ f g lam s ω) := by
  have hc := continuous_fracOU hlam hω
  unfold fracOUResidual
  have h1 : Continuous (fun s : ℝ ↦ nemytskii f (fracOU lam s ω)) := hf.continuous.comp hc
  have h2 : Continuous (fun s : ℝ ↦ κ • opA (fracOU lam s ω)) :=
    (opA.continuous.comp hc).const_smul κ
  exact (h1.sub h2).add continuous_const

/-- Exact pathwise derivative of `u(t) - \bar{u}(t)` retaining `fracOUResidual`. -/
theorem slds_sub_fracOU_hasDerivWithinAt {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) (u₀ : L2Z) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ sldsSol hκ hlam hf g u₀ ω s - fracOU lam s ω)
        (-κ • opA (sldsSol hκ hlam hf g u₀ ω t - fracOU lam t ω) -
          lam • (sldsSol hκ hlam hf g u₀ ω t - fracOU lam t ω) +
          (nemytskii f (sldsSol hκ hlam hf g u₀ ω t) - nemytskii f (fracOU lam t ω)) +
          fracOUResidual κ f g lam t ω)
        (Icc 0 T) t := by
  have hv := rodeSol_isRodeDiffSolOn hκ hlam hf g u₀ ω hT
  intro t ht
  have hd_ou := (hasDerivAt_fracOU_sub hlam hω t).hasDerivWithinAt (s := Icc 0 T)
  have hd := (hv.2.2 t ht).sub hd_ou
  have hfun : ((fun s ↦ rodeSol hκ hlam hf g u₀ ω s) - (fun s ↦ fracOU lam s ω - ω s)) =
      fun s ↦ sldsSol hκ hlam hf g u₀ ω s - fracOU lam s ω :=
    funext fun s ↦ by dsimp only [Pi.sub_apply]; rw [sldsSol_def]; abel
  have hval : rodeDrift κ lam f g ω t (rodeSol hκ hlam hf g u₀ ω t) -
      (-lam • fracOU lam t ω) =
      -κ • opA (sldsSol hκ hlam hf g u₀ ω t - fracOU lam t ω) -
        lam • (sldsSol hκ hlam hf g u₀ ω t - fracOU lam t ω) +
        (nemytskii f (sldsSol hκ hlam hf g u₀ ω t) - nemytskii f (fracOU lam t ω)) +
        fracOUResidual κ f g lam t ω := by
    rw [rodeDrift_eq_sldsDrift, ← sldsSol_def, sldsDrift_def]
    unfold fracOUResidual
    rw [map_sub, smul_sub, smul_sub]
    abel_nf
    simp [neg_smul]
  rw [hfun, hval] at hd
  exact hd

/-- Repaired pathwise comparison bound:
`‖φ(t, ω, u₀) - \bar{u}(t, ω)‖ ≤ ‖u₀ - \bar{u}(0, ω)‖ e^{-λ t} +
e^{-λ t} ∫₀ᵗ e^{λ s} ‖fracOUResidual(s, ω)‖ ds`. -/
theorem slds_sub_fracOU_bound_repaired {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) (u₀ : L2Z) (t : ℝ≥0) :
    ‖ldsPhi hκ hlam hf g t ω u₀ - fracOU lam (t : ℝ) ω‖ ≤
      ‖u₀ - fracOU lam 0 ω‖ * Real.exp (-lam * (t : ℝ)) +
        Real.exp (-lam * (t : ℝ)) *
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖ := by
  let T : ℝ := (t : ℝ)
  have hT : 0 ≤ T := t.coe_nonneg
  let d : ℝ → L2Z := fun s ↦ sldsSol hκ hlam hf g u₀ ω s - fracOU lam s ω
  have hd_cont : ContinuousOn d (Icc 0 T) :=
    ((rodeSol_isRodeDiffSolOn hκ hlam hf g u₀ ω hT).2.1.add (map_continuous ω).continuousOn).sub
      (continuous_fracOU hlam hω).continuousOn
  have hd_deriv := slds_sub_fracOU_hasDerivWithinAt hκ hlam hf g hω u₀ hT
  have hr_cont : Continuous (fun s : ℝ ↦ ‖fracOUResidual κ f g lam s ω‖) :=
    continuous_norm.comp (continuous_fracOUResidual hlam hf g hω)
  have heps : ∀ ε : ℝ, 0 < ε →
      ‖d T‖ ≤ (‖d 0‖ + ε) * Real.exp (-lam * T) +
        ε * (1 - Real.exp (-lam * T)) +
        Real.exp (-lam * T) *
          ∫ s in (0 : ℝ)..T, Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖ := by
    intro ε hε
    let q : ℝ → ℝ := fun s ↦ Real.sqrt (‖d s‖ ^ 2 + ε ^ 2)
    let D' : ℝ → L2Z := fun s ↦
      -κ • opA (d s) - lam • (d s) +
        (nemytskii f (sldsSol hκ hlam hf g u₀ ω s) - nemytskii f (fracOU lam s ω)) +
        fracOUResidual κ f g lam s ω
    let q' : ℝ → ℝ := fun s ↦ ⟪d s, D' s⟫ / q s
    have hq_pos : ∀ s, 0 < q s := fun _ ↦ Real.sqrt_pos.mpr (by positivity)
    have hq_cont : ContinuousOn q (Icc 0 T) :=
      Real.continuous_sqrt.comp_continuousOn
        (((continuous_norm.comp_continuousOn hd_cont).pow 2).add continuousOn_const)
    have hq_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt q (q' s) (Icc 0 T) s := by
      intro s hs
      have hsq : HasDerivWithinAt (fun r ↦ ‖d r‖ ^ 2 + ε ^ 2) (2 * ⟪d s, D' s⟫) (Icc 0 T) s :=
        (hasDerivWithinAt_norm_sq (hd_deriv s hs)).add_const (ε ^ 2)
      have hsqrt := (Real.hasDerivAt_sqrt (by positivity : ‖d s‖ ^ 2 + ε ^ 2 ≠ 0))
        |>.comp_hasDerivWithinAt s hsq
      have hq_fun : (fun x ↦ Real.sqrt x) ∘ (fun r ↦ ‖d r‖ ^ 2 + ε ^ 2) = q := rfl
      have hq_val : 1 / (2 * Real.sqrt (‖d s‖ ^ 2 + ε ^ 2)) * (2 * ⟪d s, D' s⟫) = q' s := by
        dsimp [q', q]; field_simp [(hq_pos s).ne']
      rwa [hq_fun, hq_val] at hsqrt
    have hq_ineq : ∀ s ∈ Icc 0 T,
        q' s ≤ -lam * q s + (lam * ε + ‖fracOUResidual κ f g lam s ω‖) := by
      intro s _
      have hdiss : ⟪d s, nemytskii f (sldsSol hκ hlam hf g u₀ ω s) -
          nemytskii f (fracOU lam s ω)⟫ ≤ -L * ‖d s‖ ^ 2 := hf.dissipative _ _
      have hA : 0 ≤ κ * ⟪d s, opA (d s)⟫ :=
        mul_nonneg hκ.le (by rw [real_inner_comm]; exact inner_opA_self_nonneg (d s))
      have hcs : ⟪d s, fracOUResidual κ f g lam s ω⟫ ≤
          ‖d s‖ * ‖fracOUResidual κ f g lam s ω‖ := real_inner_le_norm _ _
      have hpos_L := hf.pos_L
      have hinner_le : ⟪d s, D' s⟫ ≤ -lam * ‖d s‖ ^ 2 +
          q s * ‖fracOUResidual κ f g lam s ω‖ := by
        have hd_le_q : ‖d s‖ ≤ q s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
        have hr_le : ‖d s‖ * ‖fracOUResidual κ f g lam s ω‖ ≤
            q s * ‖fracOUResidual κ f g lam s ω‖ :=
          mul_le_mul_of_nonneg_right hd_le_q (norm_nonneg _)
        dsimp [D']
        rw [inner_add_right, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖d s‖]
      have hq_sq : (q s) ^ 2 = ‖d s‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
      have heps_le_q : ε ≤ q s := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖d s‖])
      rw [div_le_iff₀ (hq_pos s)]
      calc
        ⟪d s, D' s⟫ ≤ -lam * ‖d s‖ ^ 2 + q s * ‖fracOUResidual κ f g lam s ω‖ := hinner_le
        _ = -lam * (q s) ^ 2 + lam * ε ^ 2 + q s * ‖fracOUResidual κ f g lam s ω‖ := by
              rw [hq_sq]; ring
        _ ≤ -lam * (q s) ^ 2 + lam * (ε * q s) + q s * ‖fracOUResidual κ f g lam s ω‖ := by
              have : ε ^ 2 ≤ ε * q s := by nlinarith
              nlinarith
        _ = (-lam * q s + (lam * ε + ‖fracOUResidual κ f g lam s ω‖)) * q s := by ring
    let R_int : ℝ → ℝ := fun s ↦
      ∫ r in (0 : ℝ)..s, Real.exp (lam * r) * (lam * ε + ‖fracOUResidual κ f g lam r ω‖)
    have hint_cont : Continuous (fun r : ℝ ↦
        Real.exp (lam * r) * (lam * ε + ‖fracOUResidual κ f g lam r ω‖)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.add hr_cont)
    have hR_deriv : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt R_int
          (Real.exp (lam * s) * (lam * ε + ‖fracOUResidual κ f g lam s ω‖)) (Icc 0 T) s :=
      fun s _ ↦ (intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable 0 s)
        (hint_cont.stronglyMeasurableAtFilter volume (𝓝 s))
        hint_cont.continuousAt).hasDerivWithinAt
    let ψ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * q s - R_int s
    have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hq_cont).sub
        (intervalIntegral.continuous_primitive
          (fun a b ↦ hint_cont.intervalIntegrable a b) 0).continuousOn
    have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have hexp_at : HasDerivAt (fun r ↦ Real.exp (lam * r)) (Real.exp (lam * s) * lam) s := by
          simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (lam * s)).comp s
            ((hasDerivAt_id' s).const_mul lam)
        have hq_at := (hq_deriv s hs').hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        have hR_at := (hR_deriv s hs').hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        exact ((hexp_at.mul hq_at).sub hR_at).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have hexp_at : HasDerivAt (fun r ↦ Real.exp (lam * r)) (Real.exp (lam * s) * lam) s := by
          simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (lam * s)).comp s
            ((hasDerivAt_id' s).const_mul lam)
        have hq_at := (hq_deriv s hs').hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        have hR_at := (hR_deriv s hs').hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        have hψ_at : HasDerivAt ψ
            ((Real.exp (lam * s) * lam * q s + Real.exp (lam * s) * q' s) -
              Real.exp (lam * s) * (lam * ε + ‖fracOUResidual κ f g lam s ω‖)) s :=
          (hexp_at.mul hq_at).sub hR_at
        rw [hψ_at.deriv]
        nlinarith [hq_ineq s hs', (Real.exp_pos (lam * s)).le]
    have hψ_le := hψ_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    have hψ0 : ψ 0 = q 0 := by simp [ψ, R_int]
    rw [hψ0] at hψ_le
    have hq0_le : q 0 ≤ ‖d 0‖ + ε :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (d 0)]⟩
    have hdT_le : ‖d T‖ ≤ q T := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
    have hR_split : R_int T =
        ε * (Real.exp (lam * T) - 1) +
          ∫ r in (0 : ℝ)..T, Real.exp (lam * r) * ‖fracOUResidual κ f g lam r ω‖ := by
      dsimp [R_int]
      have heq : (fun r : ℝ ↦ Real.exp (lam * r) * (lam * ε + ‖fracOUResidual κ f g lam r ω‖)) =
          fun r : ℝ ↦ (ε * (lam * Real.exp (lam * r))) +
            Real.exp (lam * r) * ‖fracOUResidual κ f g lam r ω‖ := funext fun _ ↦ by ring
      have hc1 : Continuous (fun r : ℝ ↦ ε * (lam * Real.exp (lam * r))) := by fun_prop
      have hc2 : Continuous (fun r : ℝ ↦ Real.exp (lam * r) * ‖fracOUResidual κ f g lam r ω‖) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hr_cont
      rw [heq, intervalIntegral.integral_add (hc1.intervalIntegrable 0 T)
        (hc2.intervalIntegrable 0 T)]
      congr 1
      have hprim : ∀ r ∈ uIcc 0 T,
          HasDerivAt (fun x : ℝ ↦ ε * Real.exp (lam * x)) (ε * (lam * Real.exp (lam * r))) r := by
        intro r _
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x)) (Real.exp (lam * r) * lam) r := by
          simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_exp (lam * r)).comp r
            ((hasDerivAt_id' r).const_mul lam)
        convert h1.const_mul ε using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hc1.intervalIntegrable 0 T)]
      simp; ring
    have hmul : Real.exp (-lam * T) * (Real.exp (lam * T) * q T) = q T := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    have h1 : q T ≤ (q 0 + R_int T) * Real.exp (-lam * T) := by
      have h2 : Real.exp (lam * T) * q T ≤ q 0 + R_int T := by dsimp [ψ] at hψ_le; linarith
      calc
        q T = Real.exp (-lam * T) * (Real.exp (lam * T) * q T) := hmul.symm
        _ ≤ Real.exp (-lam * T) * (q 0 + R_int T) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = (q 0 + R_int T) * Real.exp (-lam * T) := mul_comm _ _
    have hexp_prod : Real.exp (lam * T) * Real.exp (-lam * T) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    calc
      ‖d T‖ ≤ q T := hdT_le
      _ ≤ (q 0 + R_int T) * Real.exp (-lam * T) := h1
      _ ≤ ((‖d 0‖ + ε) + R_int T) * Real.exp (-lam * T) :=
            mul_le_mul_of_nonneg_right (add_le_add hq0_le le_rfl) (Real.exp_pos _).le
      _ = ‖d 0‖ * Real.exp (-lam * T) + ε * Real.exp (-lam * T) +
            ε * (Real.exp (lam * T) * Real.exp (-lam * T) - Real.exp (-lam * T)) +
            Real.exp (-lam * T) *
              ∫ r in (0 : ℝ)..T, Real.exp (lam * r) * ‖fracOUResidual κ f g lam r ω‖ := by
            rw [hR_split]; ring
      _ = (‖d 0‖ + ε) * Real.exp (-lam * T) + ε * (1 - Real.exp (-lam * T)) +
            Real.exp (-lam * T) *
              ∫ r in (0 : ℝ)..T, Real.exp (lam * r) * ‖fracOUResidual κ f g lam r ω‖ := by
            rw [hexp_prod]; ring
  have hd0 : d 0 = u₀ - fracOU lam 0 ω := by simp [d, sldsSol_def, rodeSol_zero]
  have hdT_eq : d T = ldsPhi hκ hlam hf g t ω u₀ - fracOU lam (t : ℝ) ω := by
    dsimp [d, T]; rw [ldsPhi_def]
  rw [← hdT_eq, ← hd0]
  have hz : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim0 : Tendsto (fun n : ℕ ↦
      (‖d 0‖ + (1 : ℝ) / ((n : ℝ) + 1)) * Real.exp (-lam * T) +
        ((1 : ℝ) / ((n : ℝ) + 1)) * (1 - Real.exp (-lam * T)) +
        Real.exp (-lam * T) *
          ∫ s in (0 : ℝ)..T, Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖) atTop
      (𝓝 ((‖d 0‖ + 0) * Real.exp (-lam * T) + 0 * (1 - Real.exp (-lam * T)) +
        Real.exp (-lam * T) *
          ∫ s in (0 : ℝ)..T, Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖)) :=
    (((((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖d 0‖) atTop (𝓝 ‖d 0‖)).add hz).mul_const
      (Real.exp (-lam * T))).add
      (hz.mul_const (1 - Real.exp (-lam * T)))).add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦
      (‖d 0‖ + (1 : ℝ) / ((n : ℝ) + 1)) * Real.exp (-lam * T) +
        ((1 : ℝ) / ((n : ℝ) + 1)) * (1 - Real.exp (-lam * T)) +
        Real.exp (-lam * T) *
          ∫ s in (0 : ℝ)..T, Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖) atTop
      (𝓝 (‖d 0‖ * Real.exp (-lam * T) +
        Real.exp (-lam * T) *
          ∫ s in (0 : ℝ)..T, Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖)) := by
    simpa using hlim0
  exact ge_of_tendsto hlim
    (Eventually.of_forall fun n ↦ heps ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity))

private lemma integrableOn_exp_mul_one_add_abs_rpow_Iic {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) * (1 + |s|) ^ α) (Iic 0) volume := by
  obtain ⟨m, hm⟩ := exists_nat_ge (max 0 α)
  have hα_le : α ≤ (m : ℝ) := le_trans (le_max_right 0 α) hm
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext u; simp
  refine (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp ?_
  rw [hpre, integrableOn_Ici_iff_integrableOn_Ioi]
  have hlim : Tendsto (fun u : ℝ ↦ ((1 + u) ^ m) * Real.exp (-(lam / 2) * u)) atTop (𝓝 0) := by
    have h1u : Tendsto (fun u : ℝ ↦ 1 + u) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (h1u.const_mul_atTop (half_pos hlam))
    have hscale := (hbase.mul_const (Real.exp (lam / 2))).const_mul (1 / (lam / 2) ^ m)
    rw [zero_mul, mul_zero] at hscale
    refine hscale.congr fun u ↦ ?_
    dsimp only [Function.comp_def]
    rw [mul_pow, mul_assoc, mul_comm (Real.exp _), ← mul_assoc, ← Real.exp_add]
    have hexp_eq : lam / 2 + -(lam / 2 * (1 + u)) = -(lam / 2) * u := by ring
    rw [hexp_eq]
    field_simp [pow_ne_zero m (half_pos hlam).ne']
  obtain ⟨U₀, hU₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let M_peak : ℝ := sSup ((fun u : ℝ ↦ (1 + u) ^ m * Real.exp (-(lam / 2) * u)) ''
    Icc 0 (max 0 U₀))
  let C_dom : ℝ := max 1 M_peak
  have hdom : IntegrableOn (fun u : ℝ ↦ C_dom * Real.exp (-(lam / 2) * u)) (Ioi 0) volume :=
    (integrableOn_exp_neg_mul_Ioi_of_pos (half_pos hlam)).const_mul C_dom
  have hcont_fn : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * (-s)) * (1 + |-s|) ^ α) (Ioi 0) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_neg)).continuousOn.mul ?_
    refine ContinuousOn.rpow_const
      ((continuous_const.add (continuous_abs.comp continuous_neg)).continuousOn)
      fun x hx ↦ Or.inl ?_
    have : 0 < x := hx
    positivity
  refine hdom.mono' (hcont_fn.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
  have hu0 : 0 < u := hu
  change ‖Real.exp (lam * -u) * (1 + |-u|) ^ α‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  have habs : |-u| = u := by rw [abs_neg, abs_of_pos hu0]
  rw [habs]
  have hrpow_le : (1 + u) ^ α ≤ (1 + u) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le
  have hpoly_exp_le : (1 + u) ^ m * Real.exp (-(lam / 2) * u) ≤ C_dom := by
    by_cases hu_big : max 0 U₀ ≤ u
    · have hlt := hU₀ u (le_trans (le_max_right 0 U₀) hu_big)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact le_trans hlt.le (le_max_left 1 M_peak)
    · have hmem : u ∈ Icc 0 (max 0 U₀) := ⟨hu0.le, (not_le.mp hu_big).le⟩
      have hbdd : BddAbove ((fun x : ℝ ↦ (1 + x) ^ m * Real.exp (-(lam / 2) * x)) ''
          Icc 0 (max 0 U₀)) :=
        (isCompact_Icc.image (by fun_prop)).bddAbove
      exact le_trans (le_csSup hbdd ⟨u, hmem, rfl⟩) (le_max_right 1 M_peak)
  calc
    Real.exp (lam * -u) * (1 + u) ^ α
        ≤ Real.exp (lam * -u) * (1 + u) ^ m :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
    _ = ((1 + u) ^ m * Real.exp (-(lam / 2) * u)) * Real.exp (-(lam / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add, mul_comm (Real.exp (lam * -u))]; congr 2; ring
    _ ≤ C_dom * Real.exp (-(lam / 2) * u) :=
          mul_le_mul_of_nonneg_right hpoly_exp_le (Real.exp_pos _).le

lemma fracOU_norm_le_growthBoundRV {lam : ℝ} (hlam : 0 < lam) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) (s : ℝ) :
    ‖fracOU lam s ω‖ ≤
      (4 * max 1 ((3 + 4 / lam ^ 2) / 4)) * growthBoundRV ω * (1 + |s|) ^ 2 := by
  let c_ou : ℝ := 4 * max 1 ((3 + 4 / lam ^ 2) / 4)
  have h1 := norm_le_growthBoundRV hω s
  have h2 : ‖∫ r in Iic s, Real.exp (lam * r) • ω r‖ ≤
      growthBoundRV ω * (Real.exp (lam * s) * (2 / lam + 4 / lam ^ 3) * (1 + s ^ 2)) := by
    calc
      ‖∫ r in Iic s, Real.exp (lam * r) • ω r‖
          ≤ ∫ r in Iic s, ‖Real.exp (lam * r) • ω r‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r in Iic s, growthBoundRV ω * (Real.exp (lam * r) * (1 + r ^ 2)) := by
            refine setIntegral_mono_on (integrableOn_exp_smul_fbm hlam hω s).norm
              ((integrableOn_exp_mul_one_add_sq_Iic hlam s).const_mul _)
              measurableSet_Iic fun r _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            calc
              Real.exp (lam * r) * ‖ω r‖
                  ≤ Real.exp (lam * r) * (growthBoundRV ω * (1 + r ^ 2)) :=
                    mul_le_mul_of_nonneg_left (norm_le_growthBoundRV hω r) (Real.exp_pos _).le
              _ = growthBoundRV ω * (Real.exp (lam * r) * (1 + r ^ 2)) := by ring
      _ = growthBoundRV ω * ∫ r in Iic s, Real.exp (lam * r) * (1 + r ^ 2) :=
            integral_const_mul _ _
      _ ≤ growthBoundRV ω * (Real.exp (lam * s) * (2 / lam + 4 / lam ^ 3) * (1 + s ^ 2)) :=
            mul_le_mul_of_nonneg_left (integral_exp_mul_one_add_sq_Iic_le hlam s)
              (growthBoundRV_pos ω).le
  have hexp : (lam * Real.exp (-lam * s)) * (Real.exp (lam * s) * (2 / lam + 4 / lam ^ 3)) =
      2 + 4 / lam ^ 2 := by
    have h0 : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    calc
      (lam * Real.exp (-lam * s)) * (Real.exp (lam * s) * (2 / lam + 4 / lam ^ 3))
          = (Real.exp (-lam * s) * Real.exp (lam * s)) *
              (lam * (2 / lam + 4 / lam ^ 3)) := by ring
      _ = 1 * (2 + 4 / lam ^ 2) := by rw [h0]; field_simp [hlam.ne']
      _ = 2 + 4 / lam ^ 2 := one_mul _
  have h3 : ‖(lam * Real.exp (-lam * s)) • ∫ r in Iic s, Real.exp (lam * r) • ω r‖ ≤
      (2 + 4 / lam ^ 2) * growthBoundRV ω * (1 + s ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (lam * Real.exp (-lam * s)) * ‖∫ r in Iic s, Real.exp (lam * r) • ω r‖
          ≤ (lam * Real.exp (-lam * s)) *
              (growthBoundRV ω *
                (Real.exp (lam * s) * (2 / lam + 4 / lam ^ 3) * (1 + s ^ 2))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 + 4 / lam ^ 2) * growthBoundRV ω * (1 + s ^ 2) := by
            linear_combination growthBoundRV ω * (1 + s ^ 2) * hexp
  have hsq_le : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
  have hc_ge : 3 + 4 / lam ^ 2 ≤ c_ou := by
    dsimp [c_ou]; have := le_max_right (1 : ℝ) ((3 + 4 / lam ^ 2) / 4); linarith
  have hgw_nonneg : 0 ≤ growthBoundRV ω * (1 + s ^ 2) :=
    mul_nonneg (growthBoundRV_pos ω).le (by positivity)
  rw [fracOU_def]
  calc
    ‖ω s - (lam * Real.exp (-lam * s)) • ∫ r in Iic s, Real.exp (lam * r) • ω r‖
        ≤ ‖ω s‖ + ‖(lam * Real.exp (-lam * s)) • ∫ r in Iic s, Real.exp (lam * r) • ω r‖ :=
          norm_sub_le _ _
    _ ≤ growthBoundRV ω * (1 + s ^ 2) + (2 + 4 / lam ^ 2) * growthBoundRV ω * (1 + s ^ 2) :=
          add_le_add h1 h3
    _ = (3 + 4 / lam ^ 2) * (growthBoundRV ω * (1 + s ^ 2)) := by ring
    _ ≤ c_ou * (growthBoundRV ω * (1 + s ^ 2)) :=
          mul_le_mul_of_nonneg_right hc_ge hgw_nonneg
    _ = c_ou * growthBoundRV ω * (1 + s ^ 2) := by ring
    _ ≤ c_ou * growthBoundRV ω * (1 + |s|) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le
            (by dsimp [c_ou]; have := growthBoundRV_pos ω; positivity)

lemma integrableOn_exp_mul_norm_fracOUResidual {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖)
      (Iic 0) volume := by
  let c_ou : ℝ := 4 * max 1 ((3 + 4 / lam ^ 2) / 4)
  have hc_ou_pos : 0 < c_ou := by dsimp [c_ou]; positivity
  have hp_pos : 0 ≤ p := le_trans zero_le_one hf.one_le_p
  let C1 : ℝ := (K + ‖g‖ + K * c_ou ^ p + 4 * κ * c_ou) * (growthBoundRV ω) ^ p
  have hdom : IntegrableOn
      (fun s : ℝ ↦ C1 * (Real.exp (lam * s) * (1 + |s|) ^ (2 * p))) (Iic 0) volume :=
    (integrableOn_exp_mul_one_add_abs_rpow_Iic hlam (2 * p)).const_mul C1
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_norm.comp (continuous_fracOUResidual hlam hf g hω))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hou_s : ‖fracOU lam s ω‖ ≤ c_ou * growthBoundRV ω * (1 + |s|) ^ 2 :=
    fracOU_norm_le_growthBoundRV hlam hω s
  have hr_ge1 := one_le_growthBoundRV ω
  have hr_le_p : growthBoundRV ω ≤ (growthBoundRV ω) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr_ge1 hf.one_le_p
  have hone_le_p : 1 ≤ (growthBoundRV ω) ^ p := le_trans hr_ge1 hr_le_p
  have hrp : ‖fracOU lam s ω‖ ^ p ≤
      c_ou ^ p * (growthBoundRV ω) ^ p * (1 + |s|) ^ (2 * p) := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hou_s hp_pos
    rw [Real.mul_rpow (by have := growthBoundRV_pos ω; positivity) (by positivity),
      Real.mul_rpow hc_ou_pos.le (growthBoundRV_pos ω).le,
      ← Real.rpow_natCast (1 + |s|) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat] at h1
    exact h1
  have hsq_le_2p : (1 + |s|) ^ 2 ≤ (1 + |s|) ^ (2 * p) := by
    rw [← Real.rpow_natCast (1 + |s|) 2, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s]) (by linarith [hf.one_le_p])
  have hone_le_2p : 1 ≤ (1 + |s|) ^ (2 * p) :=
    Real.one_le_rpow (by linarith [abs_nonneg s]) (by positivity)
  have hres_le : ‖fracOUResidual κ f g lam s ω‖ ≤ C1 * (1 + |s|) ^ (2 * p) := by
    have hf_le := hf.norm_nemytskii_le (fracOU lam s ω)
    have hA_le : ‖κ • opA (fracOU lam s ω)‖ ≤
        4 * κ * c_ou * growthBoundRV ω * (1 + |s|) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
      have := norm_opA_le (fracOU lam s ω)
      nlinarith
    calc
      ‖fracOUResidual κ f g lam s ω‖
          ≤ ‖nemytskii f (fracOU lam s ω)‖ + ‖κ • opA (fracOU lam s ω)‖ + ‖g‖ := by
            calc
              _ ≤ ‖nemytskii f (fracOU lam s ω) - κ • opA (fracOU lam s ω)‖ + ‖g‖ :=
                    norm_add_le _ _
              _ ≤ _ := by gcongr; exact norm_sub_le _ _
      _ ≤ K * (1 + c_ou ^ p * (growthBoundRV ω) ^ p * (1 + |s|) ^ (2 * p)) +
            4 * κ * c_ou * growthBoundRV ω * (1 + |s|) ^ 2 + ‖g‖ := by
            have := hf.pos_K; nlinarith
      _ ≤ (K + ‖g‖) * ((growthBoundRV ω) ^ p * (1 + |s|) ^ (2 * p)) +
            (K * c_ou ^ p) * ((growthBoundRV ω) ^ p * (1 + |s|) ^ (2 * p)) +
            (4 * κ * c_ou) * ((growthBoundRV ω) ^ p * (1 + |s|) ^ (2 * p)) := by
            have hKg : 0 ≤ K + ‖g‖ := by have := hf.pos_K; positivity
            have hκc : 0 ≤ 4 * κ * c_ou := by positivity
            have h1p : 1 ≤ (growthBoundRV ω) ^ p * (1 + |s|) ^ (2 * p) :=
              one_le_mul_of_one_le_of_one_le hone_le_p hone_le_2p
            have hr2p : growthBoundRV ω * (1 + |s|) ^ 2 ≤
                (growthBoundRV ω) ^ p * (1 + |s|) ^ (2 * p) :=
              mul_le_mul hr_le_p hsq_le_2p (by positivity) (by positivity)
            nlinarith
      _ = C1 * (1 + |s|) ^ (2 * p) := by dsimp [C1]; ring
  calc
    Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖
        ≤ Real.exp (lam * s) * (C1 * (1 + |s|) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left hres_le (Real.exp_pos _).le
    _ = C1 * (Real.exp (lam * s) * (1 + |s|) ^ (2 * p)) := by ring

/-- Repaired pullback absorbing radius `\varrho(\omega)`. -/
noncomputable def absorbingRadiusRepaired (κ : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (lam : ℝ)
    (ω : FbmPathSpace) : ℝ := by
  classical
  exact if ω ∈ subquadraticGrowthSet then
    1 + ∫ s in Iic 0, Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖
  else 1

lemma absorbingRadiusRepaired_of_mem {κ : ℝ} {f : ℤ → ℝ → ℝ} {g : L2Z} {lam : ℝ}
    {ω : FbmPathSpace} (hω : ω ∈ subquadraticGrowthSet) :
    absorbingRadiusRepaired κ f g lam ω =
      1 + ∫ s in Iic 0, Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖ := by
  classical
  simp [absorbingRadiusRepaired, hω]

lemma one_le_absorbingRadiusRepaired (κ : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (lam : ℝ)
    (ω : FbmPathSpace) :
    1 ≤ absorbingRadiusRepaired κ f g lam ω := by
  classical
  unfold absorbingRadiusRepaired
  split_ifs with hω
  · have hnn : 0 ≤ ∫ s in Iic 0, Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖ :=
      setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity
    linarith
  · exact le_rfl

lemma absorbingRadiusRepaired_pos (κ : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (lam : ℝ)
    (ω : FbmPathSpace) :
    0 < absorbingRadiusRepaired κ f g lam ω :=
  lt_of_lt_of_le zero_lt_one (one_le_absorbingRadiusRepaired κ f g lam ω)

private lemma measurable_setIntegral_Ioc_of_continuous_on_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {S : Set FbmPathSpace} (hS : MeasurableSet S) [DecidablePred (· ∈ S)]
    {a b : ℝ} {G : FbmPathSpace → ℝ → E}
    (hG_meas : ∀ s : ℝ, Measurable (fun ω ↦ G ω s))
    (hG_cont : ∀ ω ∈ S, Continuous (G ω)) :
    Measurable (fun ω : FbmPathSpace ↦ if ω ∈ S then ∫ r in a..b, G ω r else 0) := by
  let G0 : FbmPathSpace → ℝ → E := fun ω s ↦ if ω ∈ S then G ω s else 0
  have hG0_cont : ∀ ω : FbmPathSpace, Continuous (G0 ω) := by
    intro ω
    by_cases hω : ω ∈ S
    · simpa [G0, hω] using hG_cont ω hω
    · simpa [G0, hω] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : E)))
  have hG0_meas : ∀ s : ℝ, Measurable (fun ω ↦ G0 ω s) := fun s ↦
    Measurable.ite hS (hG_meas s) measurable_const
  have hswap : Measurable (fun p : ℝ × FbmPathSpace ↦ G0 p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable hG0_cont hG0_meas
  have hprod : Measurable (fun p : FbmPathSpace × ℝ ↦ G0 p.1 p.2) :=
    hswap.comp measurable_swap
  have h1 : Measurable (fun ω : FbmPathSpace ↦ ∫ r in Ioc a b, G0 ω r) :=
    (hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable
  have h2 : Measurable (fun ω : FbmPathSpace ↦ ∫ r in Ioc b a, G0 ω r) :=
    (hprod.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc b a))).measurable
  have hG0_int : Measurable (fun ω : FbmPathSpace ↦ ∫ r in a..b, G0 ω r) :=
    Measurable.sub h1 h2
  have heq : (fun ω : FbmPathSpace ↦ ∫ r in a..b, G0 ω r) =
      fun ω : FbmPathSpace ↦ if ω ∈ S then ∫ r in a..b, G ω r else 0 := by
    funext ω
    by_cases hω : ω ∈ S <;> simp [G0, hω]
  rwa [← heq]

lemma measurable_fracOU_apply {lam : ℝ} (hlam : 0 < lam) (s : ℝ)
    [DecidablePred (· ∈ subquadraticGrowthSet)] :
    Measurable (fun ω : FbmPathSpace ↦
      if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) := by
  have hF_trunc : ∀ N : ℕ, Measurable (fun ω : FbmPathSpace ↦
      if ω ∈ subquadraticGrowthSet then
        ∫ r in (s - ((N + 1 : ℕ) : ℝ))..s, Real.exp (lam * r) • ω r
      else 0) := fun N ↦
    measurable_setIntegral_Ioc_of_continuous_on_sub measurableSet_subquadraticGrowthSet
      (fun r ↦ (continuous_eval_FbmPathSpace r).measurable.const_smul (Real.exp (lam * r)))
      (fun ω _ ↦
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (map_continuous ω))
  have hF_lim : ∀ ω : FbmPathSpace,
      Tendsto (fun N : ℕ ↦ if ω ∈ subquadraticGrowthSet then
        ∫ r in (s - ((N + 1 : ℕ) : ℝ))..s, Real.exp (lam * r) • ω r else 0) atTop
        (𝓝 (if ω ∈ subquadraticGrowthSet then ∫ r in Iic s, Real.exp (lam * r) • ω r else 0)) := by
    intro ω
    by_cases hω : ω ∈ subquadraticGrowthSet
    · simp only [hω, ↓reduceIte]
      have hint := integrableOn_exp_smul_fbm hlam hω s
      have heq : ∀ N : ℕ, (∫ r in (s - ((N + 1 : ℕ) : ℝ))..s, Real.exp (lam * r) • ω r) =
          ∫ r in Iic s, (Ioc (s - ((N + 1 : ℕ) : ℝ)) s).indicator
            (fun x ↦ Real.exp (lam * x) • ω x) r := fun N ↦ by
        have hle : s - ((N + 1 : ℕ) : ℝ) ≤ s := by
          have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by positivity
          linarith
        rw [intervalIntegral.integral_of_le hle,
          setIntegral_indicator (μ := volume) (s := Iic s)
            (t := Ioc (s - ((N + 1 : ℕ) : ℝ)) s) measurableSet_Ioc,
          Set.inter_eq_self_of_subset_right Ioc_subset_Iic_self]
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun r ↦ ‖Real.exp (lam * r) • ω r‖)
        (fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint.norm
        (fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
        (ae_restrict_of_forall_mem measurableSet_Iic fun r hr ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (s - r)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hmem : r ∈ Ioc (s - ((N + 1 : ℕ) : ℝ)) s := by
        refine ⟨?_, hr⟩
        have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        push_cast; linarith
      rw [Set.indicator_of_mem hmem]
    · simp [hω]
  have hF_meas := measurable_of_tendsto_metrizable' atTop hF_trunc (tendsto_pi_nhds.mpr hF_lim)
  have heq_ou : (fun ω : FbmPathSpace ↦
      if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) =
      fun ω ↦ if ω ∈ subquadraticGrowthSet then
        ω s - (lam * Real.exp (-lam * s)) •
          (if ω ∈ subquadraticGrowthSet then ∫ r in Iic s, Real.exp (lam * r) • ω r else 0)
      else 0 := by
    funext ω
    by_cases hω : ω ∈ subquadraticGrowthSet
    · simp [hω, fracOU_def]
    · simp [hω]
  rw [heq_ou]
  exact Measurable.ite measurableSet_subquadraticGrowthSet
    ((continuous_eval_FbmPathSpace s).measurable.sub
      (hF_meas.const_smul (lam * Real.exp (-lam * s))))
    measurable_const

lemma measurable_absorbingRadiusRepaired {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    Measurable (absorbingRadiusRepaired κ f g lam) := by
  classical
  have hres_meas : ∀ s : ℝ, Measurable (fun ω : FbmPathSpace ↦
      Real.exp (lam * s) *
        (if ω ∈ subquadraticGrowthSet then ‖fracOUResidual κ f g lam s ω‖ else 0)) := by
    intro s
    have hou := measurable_fracOU_apply hlam s
    have hsub : Continuous (fun x : L2Z ↦ nemytskii f x - κ • opA x) :=
      hf.continuous.sub (opA.continuous.const_smul κ)
    have hc : Continuous (fun x : L2Z ↦ ‖nemytskii f x - κ • opA x + g‖) :=
      continuous_norm.comp (hsub.add continuous_const)
    have hcomp_meas : Measurable (fun ω : FbmPathSpace ↦
        ‖nemytskii f (if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) -
          κ • opA (if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) + g‖) :=
      hc.measurable.comp hou
    have hite : Measurable (fun ω : FbmPathSpace ↦
        if ω ∈ subquadraticGrowthSet then
          ‖nemytskii f (if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) -
            κ • opA (if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) + g‖
        else 0) :=
      Measurable.ite measurableSet_subquadraticGrowthSet hcomp_meas measurable_const
    have hm : Measurable (fun ω : FbmPathSpace ↦
        Real.exp (lam * s) *
          if ω ∈ subquadraticGrowthSet then
            ‖nemytskii f (if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) -
              κ • opA (if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) + g‖
          else 0) := hite.const_mul _
    have hite_eq : (fun ω : FbmPathSpace ↦
        Real.exp (lam * s) *
          if ω ∈ subquadraticGrowthSet then
            ‖nemytskii f (if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) -
              κ • opA (if ω ∈ subquadraticGrowthSet then fracOU lam s ω else 0) + g‖
          else 0) =
        fun ω : FbmPathSpace ↦
          Real.exp (lam * s) *
            if ω ∈ subquadraticGrowthSet then ‖fracOUResidual κ f g lam s ω‖ else 0 := by
      funext ω
      by_cases hω : ω ∈ subquadraticGrowthSet <;> simp [hω, fracOUResidual]
    rwa [← hite_eq]
  have hI_trunc : ∀ N : ℕ, Measurable (fun ω : FbmPathSpace ↦
      if ω ∈ subquadraticGrowthSet then
        ∫ s in (-((N + 1 : ℕ) : ℝ))..(0 : ℝ),
          Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖
      else 0) := by
    intro N
    have hm := measurable_setIntegral_Ioc_of_continuous_on_sub measurableSet_subquadraticGrowthSet
      (a := -((N + 1 : ℕ) : ℝ)) (b := 0)
      hres_meas (fun ω hω ↦ by
        have h1 : (fun s : ℝ ↦ Real.exp (lam * s) *
            (if ω ∈ subquadraticGrowthSet then ‖fracOUResidual κ f g lam s ω‖ else 0)) =
            fun s : ℝ ↦ Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖ := by
          funext s; simp [hω]
        rw [h1]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_norm.comp (continuous_fracOUResidual hlam hf g hω)))
    have heq : (fun ω : FbmPathSpace ↦
        if ω ∈ subquadraticGrowthSet then
          ∫ s in (-((N + 1 : ℕ) : ℝ))..(0 : ℝ),
            Real.exp (lam * s) *
              (if ω ∈ subquadraticGrowthSet then ‖fracOUResidual κ f g lam s ω‖ else 0)
        else 0) =
        fun ω : FbmPathSpace ↦
          if ω ∈ subquadraticGrowthSet then
            ∫ s in (-((N + 1 : ℕ) : ℝ))..(0 : ℝ),
              Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖
          else 0 := by
      funext ω
      by_cases hω : ω ∈ subquadraticGrowthSet
      · simp only [hω, ↓reduceIte]
      · simp only [hω, ↓reduceIte]
    rwa [← heq]
  have hI_lim : ∀ ω : FbmPathSpace,
      Tendsto (fun N : ℕ ↦ 1 + if ω ∈ subquadraticGrowthSet then
        ∫ s in (-((N + 1 : ℕ) : ℝ))..(0 : ℝ),
          Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖
        else 0) atTop (𝓝 (absorbingRadiusRepaired κ f g lam ω)) := by
    intro ω
    by_cases hω : ω ∈ subquadraticGrowthSet
    · rw [absorbingRadiusRepaired_of_mem hω]
      refine tendsto_const_nhds.add ?_
      simp only [hω, ↓reduceIte]
      have hint := integrableOn_exp_mul_norm_fracOUResidual hκ hlam hf g hω
      have heq : ∀ N : ℕ,
          (∫ s in (-((N + 1 : ℕ) : ℝ))..(0 : ℝ),
            Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖) =
          ∫ s in Iic 0, (Ioc (-((N + 1 : ℕ) : ℝ)) 0).indicator
            (fun x ↦ Real.exp (lam * x) * ‖fracOUResidual κ f g lam x ω‖) s := fun N ↦ by
        have hle : -((N + 1 : ℕ) : ℝ) ≤ (0 : ℝ) := by
          have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by positivity
          linarith
        rw [intervalIntegral.integral_of_le hle,
          setIntegral_indicator (μ := volume) (s := Iic 0)
            (t := Ioc (-((N + 1 : ℕ) : ℝ)) 0) measurableSet_Ioc,
          Set.inter_eq_self_of_subset_right Ioc_subset_Iic_self]
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω‖)
        (fun _ ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc) hint
        (fun _ ↦ ae_of_all _ fun s ↦ (norm_indicator_le_norm_self _ _).trans
          (by rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]))
        (ae_restrict_of_forall_mem measurableSet_Iic fun s hs ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-s)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hmem : s ∈ Ioc (-((N + 1 : ℕ) : ℝ)) 0 := by
        refine ⟨?_, hs⟩
        have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        push_cast; linarith
      rw [Set.indicator_of_mem hmem]
    · simp [absorbingRadiusRepaired, hω]
  exact measurable_of_tendsto_metrizable' atTop
    (fun N ↦ measurable_const.add (hI_trunc N)) (tendsto_pi_nhds.mpr hI_lim)

lemma isPathwiseTemperedPositiveRV_growthBoundRVSub :
    IsPathwiseTemperedPositiveRV wienerShiftSub
      (fun ω : SubquadraticOmega ↦ growthBoundRV ω.1) where
  measurable := measurable_growthBoundRV.comp measurable_subtype_coe
  pos ω := growthBoundRV_pos ω.1
  tendsto_top ω := by
    let C : ℝ := 8 * growthBoundRV ω.1
    have hC : 0 < C := by have := growthBoundRV_pos ω.1; positivity
    have hr_ge1 := one_le_growthBoundRV ω.1
    have htend_u : Tendsto (fun u : ℝ ↦ Real.log (4 * growthBoundRV ω.1 * (1 + u ^ 2)) / u)
        atTop (𝓝 0) := by
      have hdom : ∀ᶠ u : ℝ in atTop,
          Real.log (4 * growthBoundRV ω.1 * (1 + u ^ 2)) / u ≤
            Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu_pos : 0 < u := by linarith
        have hu_sq : 1 ≤ u ^ 2 := by nlinarith
        have harg : 4 * growthBoundRV ω.1 * (1 + u ^ 2) ≤ C * u ^ 2 := by
          dsimp [C]; have := growthBoundRV_pos ω.1; nlinarith
        have hlog1 := Real.log_le_log (by have := growthBoundRV_pos ω.1; positivity) harg
        rw [Real.log_mul hC.ne' (pow_ne_zero 2 hu_pos.ne'), Real.log_pow, Nat.cast_ofNat] at hlog1
        have hsqrt : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 2 : ℝ))
          rw [Real.log_rpow hu_pos] at h1; linarith
        have hdiv : Real.log u / u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
          rw [div_le_iff₀ hu_pos]
          calc
            Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := hsqrt
            _ = 2 * (u ^ (-(1 / 2 : ℝ)) * u ^ (1 : ℝ)) := by
                  rw [← Real.rpow_add hu_pos]; congr 2; norm_num
            _ = 2 * u ^ (-(1 / 2 : ℝ)) * u := by rw [Real.rpow_one]; ring
        calc
          Real.log (4 * growthBoundRV ω.1 * (1 + u ^ 2)) / u
              ≤ (Real.log C + 2 * Real.log u) / u := div_le_div_of_nonneg_right hlog1 hu_pos.le
          _ = Real.log C / u + 2 * (Real.log u / u) := by ring
          _ ≤ Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ)) := by linarith
      have hzero : Tendsto (fun u : ℝ ↦ Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 4)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ hdom
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg u])) hu.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_u ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [abs_of_pos ht]
      exact div_nonneg (Real.log_nonneg (one_le_growthBoundRV _)) ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [abs_of_pos ht]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (growthBoundRV_pos _) (growthBoundRV_wienerShift_le ω.2 t)) ht.le
  tendsto_bot ω := by
    let C : ℝ := 8 * growthBoundRV ω.1
    have hC : 0 < C := by have := growthBoundRV_pos ω.1; positivity
    have hr_ge1 := one_le_growthBoundRV ω.1
    have htend_u : Tendsto (fun u : ℝ ↦ Real.log (4 * growthBoundRV ω.1 * (1 + u ^ 2)) / u)
        atTop (𝓝 0) := by
      have hdom : ∀ᶠ u : ℝ in atTop,
          Real.log (4 * growthBoundRV ω.1 * (1 + u ^ 2)) / u ≤
            Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu_pos : 0 < u := by linarith
        have hu_sq : 1 ≤ u ^ 2 := by nlinarith
        have harg : 4 * growthBoundRV ω.1 * (1 + u ^ 2) ≤ C * u ^ 2 := by
          dsimp [C]; have := growthBoundRV_pos ω.1; nlinarith
        have hlog1 := Real.log_le_log (by have := growthBoundRV_pos ω.1; positivity) harg
        rw [Real.log_mul hC.ne' (pow_ne_zero 2 hu_pos.ne'), Real.log_pow, Nat.cast_ofNat] at hlog1
        have hsqrt : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 2 : ℝ))
          rw [Real.log_rpow hu_pos] at h1; linarith
        have hdiv : Real.log u / u ≤ 2 * u ^ (-(1 / 2 : ℝ)) := by
          rw [div_le_iff₀ hu_pos]
          calc
            Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := hsqrt
            _ = 2 * (u ^ (-(1 / 2 : ℝ)) * u ^ (1 : ℝ)) := by
                  rw [← Real.rpow_add hu_pos]; congr 2; norm_num
            _ = 2 * u ^ (-(1 / 2 : ℝ)) * u := by rw [Real.rpow_one]; ring
        calc
          Real.log (4 * growthBoundRV ω.1 * (1 + u ^ 2)) / u
              ≤ (Real.log C + 2 * Real.log u) / u := div_le_div_of_nonneg_right hlog1 hu_pos.le
          _ = Real.log C / u + 2 * (Real.log u / u) := by ring
          _ ≤ Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ)) := by linarith
      have hzero : Tendsto (fun u : ℝ ↦ Real.log C / u + 4 * u ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 4)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ hdom
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg u])) hu.le
    have htend_abs := htend_u.comp tendsto_abs_atBot_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_abs ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      exact div_nonneg (Real.log_nonneg (one_le_growthBoundRV _)) (abs_pos.mpr ht.ne).le
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      refine div_le_div_of_nonneg_right
        (Real.log_le_log (growthBoundRV_pos _) ?_) (abs_pos.mpr ht.ne).le
      calc
        growthBoundRV (wienerShift t ω.1) ≤ 4 * growthBoundRV ω.1 * (1 + t ^ 2) :=
          growthBoundRV_wienerShift_le ω.2 t
        _ = 4 * growthBoundRV ω.1 * (1 + |t| ^ 2) := by rw [sq_abs]

lemma isPathwiseTemperedPositiveRV_absorbingRadiusSub {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    IsPathwiseTemperedPositiveRV wienerShiftSub
      (fun ω : SubquadraticOmega ↦ absorbingRadiusRepaired κ f g lam ω.1) := by
  let c_ou : ℝ := 4 * max 1 ((3 + 4 / lam ^ 2) / 4)
  have hc_ou_pos : 0 < c_ou := by dsimp [c_ou]; positivity
  let I_poly : ℝ := ∫ s in Iic (0 : ℝ), Real.exp (lam * s) * (1 + |s|) ^ (2 * p)
  have hI_poly_nonneg : 0 ≤ I_poly :=
    setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity
  let C_tot : ℝ := 1 + (K + ‖g‖ + K * c_ou ^ p + 4 * κ * c_ou) * I_poly
  have hC_tot_pos : 0 < C_tot := by have := hf.pos_K; dsimp [C_tot]; positivity
  have hrad_le : ∀ ω : SubquadraticOmega,
      absorbingRadiusRepaired κ f g lam ω.1 ≤ C_tot * (growthBoundRV ω.1) ^ p := by
    intro ω
    rw [absorbingRadiusRepaired_of_mem ω.2]
    have hr_ge1 := one_le_growthBoundRV ω.1
    have hp_ge1 := hf.one_le_p
    have hp_pos : 0 ≤ p := le_trans zero_le_one hp_ge1
    have hr_le_p : growthBoundRV ω.1 ≤ (growthBoundRV ω.1) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr_ge1 hp_ge1
    have hone_le_p : 1 ≤ (growthBoundRV ω.1) ^ p := le_trans hr_ge1 hr_le_p
    have hint_le : (∫ s in Iic 0, Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω.1‖) ≤
        ((K + ‖g‖ + K * c_ou ^ p + 4 * κ * c_ou) * (growthBoundRV ω.1) ^ p) * I_poly := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_exp_mul_norm_fracOUResidual hκ hlam hf g ω.2)
        ((integrableOn_exp_mul_one_add_abs_rpow_Iic hlam (2 * p)).const_mul _)
        measurableSet_Iic fun s _ ↦ ?_
      have hou_s : ‖fracOU lam s ω.1‖ ≤ c_ou * growthBoundRV ω.1 * (1 + |s|) ^ 2 :=
        fracOU_norm_le_growthBoundRV hlam ω.2 s
      have hrp : ‖fracOU lam s ω.1‖ ^ p ≤
          c_ou ^ p * (growthBoundRV ω.1) ^ p * (1 + |s|) ^ (2 * p) := by
        have h1 := Real.rpow_le_rpow (norm_nonneg _) hou_s hp_pos
        rw [Real.mul_rpow (by have := growthBoundRV_pos ω.1; positivity) (by positivity),
          Real.mul_rpow hc_ou_pos.le (growthBoundRV_pos ω.1).le,
          ← Real.rpow_natCast (1 + |s|) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat] at h1
        exact h1
      have hsq_le_2p : (1 + |s|) ^ 2 ≤ (1 + |s|) ^ (2 * p) := by
        rw [← Real.rpow_natCast (1 + |s|) 2, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s]) (by linarith)
      have hone_le_2p : 1 ≤ (1 + |s|) ^ (2 * p) :=
        Real.one_le_rpow (by linarith [abs_nonneg s]) (by positivity)
      have hres_le : ‖fracOUResidual κ f g lam s ω.1‖ ≤
          ((K + ‖g‖ + K * c_ou ^ p + 4 * κ * c_ou) * (growthBoundRV ω.1) ^ p) *
            (1 + |s|) ^ (2 * p) := by
        have hf_le := hf.norm_nemytskii_le (fracOU lam s ω.1)
        have hA_le : ‖κ • opA (fracOU lam s ω.1)‖ ≤
            4 * κ * c_ou * growthBoundRV ω.1 * (1 + |s|) ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hκ.le]
          have := norm_opA_le (fracOU lam s ω.1); nlinarith
        calc
          ‖fracOUResidual κ f g lam s ω.1‖
              ≤ ‖nemytskii f (fracOU lam s ω.1)‖ + ‖κ • opA (fracOU lam s ω.1)‖ + ‖g‖ := by
                calc
                  _ ≤ ‖nemytskii f (fracOU lam s ω.1) - κ • opA (fracOU lam s ω.1)‖ + ‖g‖ :=
                        norm_add_le _ _
                  _ ≤ _ := by gcongr; exact norm_sub_le _ _
          _ ≤ K * (1 + c_ou ^ p * (growthBoundRV ω.1) ^ p * (1 + |s|) ^ (2 * p)) +
                4 * κ * c_ou * growthBoundRV ω.1 * (1 + |s|) ^ 2 + ‖g‖ := by
                have := hf.pos_K; nlinarith
          _ ≤ (K + ‖g‖) * ((growthBoundRV ω.1) ^ p * (1 + |s|) ^ (2 * p)) +
                (K * c_ou ^ p) * ((growthBoundRV ω.1) ^ p * (1 + |s|) ^ (2 * p)) +
                (4 * κ * c_ou) * ((growthBoundRV ω.1) ^ p * (1 + |s|) ^ (2 * p)) := by
                have hKg : 0 ≤ K + ‖g‖ := by have := hf.pos_K; positivity
                have hκc : 0 ≤ 4 * κ * c_ou := by positivity
                have h1p := one_le_mul_of_one_le_of_one_le hone_le_p hone_le_2p
                have hr2p := mul_le_mul hr_le_p hsq_le_2p (by positivity) (by positivity)
                nlinarith
          _ = ((K + ‖g‖ + K * c_ou ^ p + 4 * κ * c_ou) * (growthBoundRV ω.1) ^ p) *
                (1 + |s|) ^ (2 * p) := by ring
      calc
        Real.exp (lam * s) * ‖fracOUResidual κ f g lam s ω.1‖
            ≤ Real.exp (lam * s) *
                (((K + ‖g‖ + K * c_ou ^ p + 4 * κ * c_ou) * (growthBoundRV ω.1) ^ p) *
                  (1 + |s|) ^ (2 * p)) :=
              mul_le_mul_of_nonneg_left hres_le (Real.exp_pos _).le
        _ = ((K + ‖g‖ + K * c_ou ^ p + 4 * κ * c_ou) * (growthBoundRV ω.1) ^ p) *
              (Real.exp (lam * s) * (1 + |s|) ^ (2 * p)) := by ring
    dsimp [C_tot]; nlinarith
  have hbase := isPathwiseTemperedPositiveRV_growthBoundRVSub
  refine
    { measurable := (measurable_absorbingRadiusRepaired hκ hlam hf g).comp measurable_subtype_coe
      pos := fun ω ↦ absorbingRadiusRepaired_pos κ f g lam ω.1
      tendsto_top := fun ω ↦ ?_
      tendsto_bot := fun ω ↦ ?_ }
  · have hupper : Tendsto
        (fun t : ℝ ↦ Real.log C_tot / |t| +
          p * (Real.log (growthBoundRV (wienerShiftSub t ω).1) / |t|)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop).add
        ((hbase.tendsto_top ω).const_mul p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (Real.log_nonneg (one_le_absorbingRadiusRepaired _ _ _ _ _))
        (abs_pos.mpr ht.ne').le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hlog := Real.log_le_log (absorbingRadiusRepaired_pos _ _ _ _ _)
        (hrad_le (wienerShiftSub t ω))
      rw [Real.log_mul hC_tot_pos.ne' (Real.rpow_pos_of_pos (growthBoundRV_pos _) p).ne',
        Real.log_rpow (growthBoundRV_pos _)] at hlog
      calc
        Real.log (absorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1) / |t|
            ≤ (Real.log C_tot + p * Real.log (growthBoundRV (wienerShiftSub t ω).1)) / |t| :=
              div_le_div_of_nonneg_right hlog (abs_pos.mpr ht.ne').le
        _ = Real.log C_tot / |t| +
              p * (Real.log (growthBoundRV (wienerShiftSub t ω).1) / |t|) := by ring
  · have hupper : Tendsto
        (fun t : ℝ ↦ Real.log C_tot / |t| +
          p * (Real.log (growthBoundRV (wienerShiftSub t ω).1) / |t|)) atBot (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_abs_atBot_atTop).add
        ((hbase.tendsto_bot ω).const_mul p)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      exact div_nonneg (Real.log_nonneg (one_le_absorbingRadiusRepaired _ _ _ _ _))
        (abs_pos.mpr ht.ne).le
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      have hlog := Real.log_le_log (absorbingRadiusRepaired_pos _ _ _ _ _)
        (hrad_le (wienerShiftSub t ω))
      rw [Real.log_mul hC_tot_pos.ne' (Real.rpow_pos_of_pos (growthBoundRV_pos _) p).ne',
        Real.log_rpow (growthBoundRV_pos _)] at hlog
      calc
        Real.log (absorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1) / |t|
            ≤ (Real.log C_tot + p * Real.log (growthBoundRV (wienerShiftSub t ω).1)) / |t| :=
              div_le_div_of_nonneg_right hlog (abs_pos.mpr ht.ne).le
        _ = Real.log C_tot / |t| +
              p * (Real.log (growthBoundRV (wienerShiftSub t ω).1) / |t|) := by ring

/-- `absorbingRadiusRepaired` is a tempered positive random variable on
`(FbmPathSpace, ℱ, ℙ, θ)`. -/
theorem isTemperedPositiveRV_absorbingRadiusRepaired {κ lam L K p H : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z)
    (hH_half : 1 / 2 < H) (hH1 : H ≤ 1) (σ : L2Z) :
    IsTemperedPositiveRV wienerShift (fbmPathLaw hH_half hH1 σ)
      (absorbingRadiusRepaired κ f g lam) where
  measurable := measurable_absorbingRadiusRepaired hκ hlam hf g
  pos := absorbingRadiusRepaired_pos κ f g lam
  tendsto_top := by
    have hp := isPathwiseTemperedPositiveRV_absorbingRadiusSub hκ hlam hf g
    have hae : ∀ᵐ ω ∂(fbmPathLaw hH_half hH1 σ), ω ∈ subquadraticGrowthSet := by
      rw [ae_iff]; exact compl_subquadraticGrowthSet_null hH_half hH1 σ
    filter_upwards [hae] with ω hω
    exact hp.tendsto_top ⟨ω, hω⟩
  tendsto_bot := by
    have hp := isPathwiseTemperedPositiveRV_absorbingRadiusSub hκ hlam hf g
    have hae : ∀ᵐ ω ∂(fbmPathLaw hH_half hH1 σ), ω ∈ subquadraticGrowthSet := by
      rw [ae_iff]; exact compl_subquadraticGrowthSet_null hH_half hH1 σ
    filter_upwards [hae] with ω hω
    exact hp.tendsto_bot ⟨ω, hω⟩

/-- Repaired pullback comparison bound against the fractional Ornstein–Uhlenbeck process. -/
theorem pullback_sub_fracOU_bound_repaired {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) (x : L2Z) (t : ℝ≥0) :
    ‖ldsPhi hκ hlam hf g t (wienerShift (-(t : ℝ)) ω) x - fracOU lam 0 ω‖ ≤
      ‖x - fracOU lam (-(t : ℝ)) ω‖ * Real.exp (-lam * (t : ℝ)) +
        ∫ τ in (-(t : ℝ))..(0 : ℝ), Real.exp (lam * τ) * ‖fracOUResidual κ f g lam τ ω‖ := by
  have hω_shift := wienerShift_mem_subquadraticGrowthSet (-(t : ℝ)) hω
  have hb := slds_sub_fracOU_bound_repaired hκ hlam hf g hω_shift x t
  have hstat_t : fracOU lam (t : ℝ) (wienerShift (-(t : ℝ)) ω) = fracOU lam 0 ω := by
    rw [fracOU_stationarity hlam hω (t : ℝ) (-(t : ℝ)), add_neg_cancel]
  have hstat_0 : fracOU lam 0 (wienerShift (-(t : ℝ)) ω) = fracOU lam (-(t : ℝ)) ω := by
    rw [fracOU_stationarity hlam hω 0 (-(t : ℝ)), zero_add]
  rw [hstat_t, hstat_0] at hb
  have hint_eq : Real.exp (-lam * (t : ℝ)) *
      (∫ s in (0 : ℝ)..(t : ℝ),
        Real.exp (lam * s) * ‖fracOUResidual κ f g lam s (wienerShift (-(t : ℝ)) ω)‖) =
      ∫ τ in (-(t : ℝ))..(0 : ℝ), Real.exp (lam * τ) * ‖fracOUResidual κ f g lam τ ω‖ := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : (fun s : ℝ ↦ Real.exp (-lam * (t : ℝ)) *
        (Real.exp (lam * s) * ‖fracOUResidual κ f g lam s (wienerShift (-(t : ℝ)) ω)‖)) =
        fun s : ℝ ↦ Real.exp (lam * (s + -(t : ℝ))) *
          ‖fracOUResidual κ f g lam (s + -(t : ℝ)) ω‖ := by
      funext s
      rw [fracOUResidual_stationarity (κ := κ) (f := f) (g := g) hlam hω s (-(t : ℝ)),
        ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hcongr]
    simpa [sub_eq_add_neg] using intervalIntegral.integral_comp_add_right
      (fun τ : ℝ ↦ Real.exp (lam * τ) * ‖fracOUResidual κ f g lam τ ω‖) (-(t : ℝ)) (a := 0)
      (b := (t : ℝ))
  rwa [hint_eq] at hb

lemma tendsto_exp_neg_mul_norm_fracOU_neg {lam : ℝ} (hlam : 0 < lam) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) :
    Tendsto (fun t : ℝ ↦ ‖fracOU lam (-t) ω‖ * Real.exp (-lam * t)) atTop (𝓝 0) := by
  let c := (4 * max 1 ((3 + 4 / lam ^ 2) / 4)) * growthBoundRV ω
  have hc_pos : 0 < c := by dsimp [c]; have := growthBoundRV_pos ω; positivity
  have hpoly_exp : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-lam * t)) atTop (𝓝 0) := by
    intro k
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hlam)
    have hscale := hbase.const_mul (1 / lam ^ k)
    rw [mul_zero] at hscale
    refine hscale.congr fun t ↦ ?_
    dsimp only [Function.comp_def, id_eq]
    rw [mul_pow, neg_mul]
    field_simp [pow_ne_zero k hlam.ne']
  have hdom_lim : Tendsto (fun t : ℝ ↦
      c * (t ^ 0 * Real.exp (-lam * t)) +
        2 * c * (t ^ 1 * Real.exp (-lam * t)) +
        c * (t ^ 2 * Real.exp (-lam * t))) atTop (𝓝 0) := by
    simpa using (((hpoly_exp 0).const_mul c).add
      ((hpoly_exp 1).const_mul (2 * c))).add ((hpoly_exp 2).const_mul c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_lim
    (.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hou : ‖fracOU lam (-t) ω‖ ≤ c * (1 + |-t|) ^ 2 := fracOU_norm_le_growthBoundRV hlam hω (-t)
  rw [abs_neg, abs_of_nonneg ht] at hou
  calc
    ‖fracOU lam (-t) ω‖ * Real.exp (-lam * t)
        ≤ (c * (1 + t) ^ 2) * Real.exp (-lam * t) :=
          mul_le_mul_of_nonneg_right hou (Real.exp_pos _).le
    _ = c * (t ^ 0 * Real.exp (-lam * t)) +
          2 * c * (t ^ 1 * Real.exp (-lam * t)) +
          c * (t ^ 2 * Real.exp (-lam * t)) := by ring

/-- Pullback absorption into the closed ball centered at `\bar{u}(0, ω)` of radius
`absorbingRadiusRepaired` on `SubquadraticOmega`. -/
theorem isPullbackAbsorbing_closedBall_fracOU {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    IsPullbackAbsorbing wienerShiftSub (ldsPhiSub hκ hlam hf g)
      (pathwiseTemperedUniverse wienerShiftSub)
      (fun ω : SubquadraticOmega ↦
        Metric.closedBall (fracOU lam 0 ω.1) (absorbingRadiusRepaired κ f g lam ω.1)) := by
  rintro D ⟨_, r, hr, hD_sub⟩ ω
  have hr_lim := hr.tendsto_neg_mul_exp hlam ω
  have hou_lim := tendsto_exp_neg_mul_norm_fracOU_neg hlam ω.2
  have hsum_lim : Tendsto
      (fun t : ℝ ↦ (r (wienerShiftSub (-t) ω) + ‖fracOU lam (-t) ω.1‖) * Real.exp (-lam * t))
      atTop (𝓝 0) := by
    simpa [add_mul] using hr_lim.add hou_lim
  obtain ⟨T_r, hT_r⟩ := eventually_atTop.mp (hsum_lim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨⟨max 0 T_r, le_max_left _ _⟩, fun t ht ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  have ht_ge : T_r ≤ (t : ℝ) := le_trans (le_max_right 0 T_r) ht
  have hlt1 : (r (wienerShiftSub (-(t : ℝ)) ω) + ‖fracOU lam (-(t : ℝ)) ω.1‖) *
      Real.exp (-lam * (t : ℝ)) < 1 := hT_r (t : ℝ) ht_ge
  have hx_norm : ‖x‖ ≤ r (wienerShiftSub (-(t : ℝ)) ω) := by
    simpa [mem_closedBall, dist_zero_right] using hD_sub (wienerShiftSub (-(t : ℝ)) ω) hx
  have hpb := pullback_sub_fracOU_bound_repaired hκ hlam hf g ω.2 x t
  have hint_le :
      (∫ τ in (-(t : ℝ))..(0 : ℝ), Real.exp (lam * τ) * ‖fracOUResidual κ f g lam τ ω.1‖) ≤
        ∫ τ in Iic 0, Real.exp (lam * τ) * ‖fracOUResidual κ f g lam τ ω.1‖ := by
    rw [intervalIntegral.integral_of_le (by linarith [t.coe_nonneg])]
    exact setIntegral_mono_set (integrableOn_exp_mul_norm_fracOUResidual hκ hlam hf g ω.2)
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      Ioc_subset_Iic_self.eventuallySubset
  have hx_sub : ‖x - fracOU lam (-(t : ℝ)) ω.1‖ * Real.exp (-lam * (t : ℝ)) ≤ 1 := by
    calc
      ‖x - fracOU lam (-(t : ℝ)) ω.1‖ * Real.exp (-lam * (t : ℝ))
          ≤ (‖x‖ + ‖fracOU lam (-(t : ℝ)) ω.1‖) * Real.exp (-lam * (t : ℝ)) :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le
      _ ≤ (r (wienerShiftSub (-(t : ℝ)) ω) + ‖fracOU lam (-(t : ℝ)) ω.1‖) *
            Real.exp (-lam * (t : ℝ)) :=
            mul_le_mul_of_nonneg_right (add_le_add hx_norm le_rfl) (Real.exp_pos _).le
      _ ≤ 1 := hlt1.le
  rw [absorbingRadiusRepaired_of_mem ω.2]
  change ‖ldsPhi hκ hlam hf g t (wienerShift (-(t : ℝ)) ω.1) x - fracOU lam 0 ω.1‖ ≤ _
  linarith

/-- Pullback absorption into the origin-centered closed ball of radius
`‖\bar{u}(0, ω)‖ + absorbingRadiusRepaired(ω)` on `SubquadraticOmega`. -/
theorem isPullbackAbsorbing_closedBall_zero {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    IsPullbackAbsorbing wienerShiftSub (ldsPhiSub hκ hlam hf g)
      (pathwiseTemperedUniverse wienerShiftSub)
      (fun ω : SubquadraticOmega ↦
        Metric.closedBall (0 : L2Z)
          (‖fracOU lam 0 ω.1‖ + absorbingRadiusRepaired κ f g lam ω.1)) := by
  intro D hD ω
  obtain ⟨T, hT⟩ := isPullbackAbsorbing_closedBall_fracOU hκ hlam hf g D hD ω
  refine ⟨T, fun t ht y hy ↦ ?_⟩
  have hy' := hT t ht hy
  rw [mem_closedBall, dist_eq_norm] at hy'
  rw [mem_closedBall, dist_zero_right]
  calc
    ‖y‖ = ‖(y - fracOU lam 0 ω.1) + fracOU lam 0 ω.1‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - fracOU lam 0 ω.1‖ + ‖fracOU lam 0 ω.1‖ := norm_add_le _ _
    _ ≤ ‖fracOU lam 0 ω.1‖ + absorbingRadiusRepaired κ f g lam ω.1 := by linarith

end PullbackAbsorption

end Papers.arxiv_1408_6128
