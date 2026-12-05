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

public import Papers.arxiv_1408_6128.PullbackAbsorption

/-!
# Singleton Random Attractor and Random Equilibrium (`Section 4`, Part II; `Erratum`)

This module formalizes the second part of Section 4 of Gu (2013/2014) together with the singleton
random attractor and unique tempered random equilibrium theorem of the IJBC Erratum
(`arXiv:1408.6128v1`, `fBm_RA12.tex` lines 687–703 and `Erratum__IJBC.tex` lines 110–137):

1. Pathwise temperedness of the total pullback radius
   `totalAbsorbingRadiusRepaired(ω) = ‖\bar{u}(0, ω)‖ + absorbingRadiusRepaired(ω)` on
   `SubquadraticOmega` (`isPathwiseTemperedPositiveRV_totalAbsorbingRadiusSub`).
2. Cauchy convergence of the pullback sequence `φ(n, θ_{-n} ω, 0)` and continuous-time pullback
   family `φ(t, θ_{-t} ω, 0)` to a measurable random equilibrium
   `pullbackLimitEquilibriumSub : SubquadraticOmega → L2Z` (extended measurably to
   `pullbackLimitEquilibrium : FbmPathSpace → L2Z`), satisfying
   `‖ũ₀(ω) - \bar{u}(0, ω)‖ ≤ absorbingRadiusRepaired(ω)` (`Erratum__IJBC.tex`, lines 110–137).
3. Singleton random attractor `A(ω) = {ũ₀(ω)}` in `pathwiseTemperedUniverse wienerShiftSub`,
   uniqueness of both the random attractor in `𝒟`
   (`theorem_main_singleton_randomAttractor`) and the tempered random equilibrium
   (`unique_tempered_randomEquilibriumSub`), forward exponential attraction
   (`tendsto_forward_pullbackLimitEquilibriumSub`), `ℙ`-a.e. random equilibrium and pullback
   attraction on the full canonical path space `FbmPathSpace`, and joint non-vacuity on the cubic
   dissipative lattice nonlinearity `cubicDissipativeNonlinearity`
   (`nonvacuous_cubic_singleton_randomAttractor`).

## Source correspondence

* `fBm_RA12.tex`, Section 4 (Theorem 2, lines 687–703) and `Erratum__IJBC.tex` (lines 110–137):
  `pullbackLimitEquilibriumSub`, `pullbackLimitEquilibrium`, `tendsto_real_pullback_zero`,
  `isRandomEquilibrium_pullbackLimitEquilibriumSub`, `tendsto_pullback_pullbackLimitEquilibriumSub`,
  `tendsto_forward_pullbackLimitEquilibriumSub`, `unique_tempered_randomEquilibriumSub`,
  `theorem_main_singleton_randomAttractor`.
* Joint intended-domain witness: `nonvacuous_cubic_singleton_randomAttractor`.
-/

@[expose] public section

namespace Papers.arxiv_1408_6128

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology ContinuousMapZero RealInnerProductSpace Papers.arxiv_1408_6128

variable {f : ℤ → ℝ → ℝ}

section SingletonAttractor

/-- Total origin-centered pullback absorbing radius
`R_tot(ω) = ‖\bar{u}(0, ω)‖ + absorbingRadiusRepaired(ω)`. -/
noncomputable def totalAbsorbingRadiusRepaired (κ : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (lam : ℝ)
    (ω : FbmPathSpace) : ℝ := by
  classical
  exact (if ω ∈ subquadraticGrowthSet then ‖fracOU lam 0 ω‖ else 0) +
    absorbingRadiusRepaired κ f g lam ω

lemma totalAbsorbingRadiusRepaired_of_mem {κ : ℝ} {f : ℤ → ℝ → ℝ} {g : L2Z} {lam : ℝ}
    {ω : FbmPathSpace} (hω : ω ∈ subquadraticGrowthSet) :
    totalAbsorbingRadiusRepaired κ f g lam ω =
      ‖fracOU lam 0 ω‖ + absorbingRadiusRepaired κ f g lam ω := by
  classical
  simp [totalAbsorbingRadiusRepaired, hω]

lemma one_le_totalAbsorbingRadiusRepaired (κ : ℝ) (f : ℤ → ℝ → ℝ) (g : L2Z) (lam : ℝ)
    (ω : FbmPathSpace) :
    1 ≤ totalAbsorbingRadiusRepaired κ f g lam ω := by
  classical
  unfold totalAbsorbingRadiusRepaired
  have h1 := one_le_absorbingRadiusRepaired κ f g lam ω
  have h0 : 0 ≤ if ω ∈ subquadraticGrowthSet then ‖fracOU lam 0 ω‖ else 0 := by
    split_ifs <;> positivity
  linarith

lemma measurable_totalAbsorbingRadiusRepaired {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    Measurable (totalAbsorbingRadiusRepaired κ f g lam) := by
  classical
  have hou : Measurable (fun ω : FbmPathSpace ↦
      if ω ∈ subquadraticGrowthSet then ‖fracOU lam 0 ω‖ else 0) := by
    have hm := continuous_norm.measurable.comp (measurable_fracOU_apply hlam 0)
    have hite : Measurable (fun ω : FbmPathSpace ↦
        if ω ∈ subquadraticGrowthSet then
          ‖if ω ∈ subquadraticGrowthSet then fracOU lam 0 ω else 0‖
        else 0) :=
      Measurable.ite measurableSet_subquadraticGrowthSet hm measurable_const
    have heq : (fun ω : FbmPathSpace ↦
        if ω ∈ subquadraticGrowthSet then
          ‖if ω ∈ subquadraticGrowthSet then fracOU lam 0 ω else 0‖
        else 0) =
        fun ω : FbmPathSpace ↦
          if ω ∈ subquadraticGrowthSet then ‖fracOU lam 0 ω‖ else 0 := by
      funext ω
      by_cases hω : ω ∈ subquadraticGrowthSet <;> simp [hω]
    rwa [← heq]
  exact hou.add (measurable_absorbingRadiusRepaired hκ hlam hf g)

/-- `totalAbsorbingRadiusRepaired` is pathwise tempered on `SubquadraticOmega`. -/
lemma isPathwiseTemperedPositiveRV_totalAbsorbingRadiusSub {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    IsPathwiseTemperedPositiveRV wienerShiftSub
      (fun ω : SubquadraticOmega ↦ totalAbsorbingRadiusRepaired κ f g lam ω.1) := by
  let c_ou : ℝ := 4 * max 1 ((3 + 4 / lam ^ 2) / 4)
  have hc_ou_pos : 0 < c_ou := by dsimp [c_ou]; positivity
  have hbase_g := isPathwiseTemperedPositiveRV_growthBoundRVSub
  have hbase_a := isPathwiseTemperedPositiveRV_absorbingRadiusSub hκ hlam hf g
  have hbound : ∀ w : SubquadraticOmega,
      totalAbsorbingRadiusRepaired κ f g lam w.1 ≤
        (c_ou + 1) * growthBoundRV w.1 * absorbingRadiusRepaired κ f g lam w.1 := by
    intro w
    rw [totalAbsorbingRadiusRepaired_of_mem w.2]
    have hou : ‖fracOU lam 0 w.1‖ ≤ c_ou * growthBoundRV w.1 := by
      simpa using fracOU_norm_le_growthBoundRV hlam w.2 0
    have hg1 := one_le_growthBoundRV w.1
    have ha1 := one_le_absorbingRadiusRepaired κ f g lam w.1
    have hmul : 1 ≤ growthBoundRV w.1 := hg1
    have hc1 : c_ou * growthBoundRV w.1 ≤
        c_ou * growthBoundRV w.1 * absorbingRadiusRepaired κ f g lam w.1 :=
      le_mul_of_one_le_right (by positivity) ha1
    have h1a : absorbingRadiusRepaired κ f g lam w.1 ≤
        1 * growthBoundRV w.1 * absorbingRadiusRepaired κ f g lam w.1 := by
      rw [one_mul]
      exact le_mul_of_one_le_left (by linarith) hg1
    linarith
  refine
    { measurable :=
        (measurable_totalAbsorbingRadiusRepaired hκ hlam hf g).comp measurable_subtype_coe
      pos := fun ω ↦ lt_of_lt_of_le zero_lt_one
        (one_le_totalAbsorbingRadiusRepaired κ f g lam ω.1)
      tendsto_top := fun ω ↦ ?_
      tendsto_bot := fun ω ↦ ?_ }
  · have hupper : Tendsto (fun t : ℝ ↦
        Real.log (c_ou + 1) / |t| +
          Real.log (growthBoundRV (wienerShiftSub t ω).1) / |t| +
          Real.log (absorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1) / |t|)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop).add
        (hbase_g.tendsto_top ω)).add (hbase_a.tendsto_top ω)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (Real.log_nonneg (one_le_totalAbsorbingRadiusRepaired _ _ _ _ _))
        (abs_pos.mpr ht.ne').le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hpos_tot : 0 < totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1 :=
        lt_of_lt_of_le zero_lt_one (one_le_totalAbsorbingRadiusRepaired _ _ _ _ _)
      have hlog := Real.log_le_log hpos_tot (hbound (wienerShiftSub t ω))
      have hpos1 : 0 < (c_ou + 1) * growthBoundRV (wienerShiftSub t ω).1 := by
        have := growthBoundRV_pos (wienerShiftSub t ω).1; positivity
      rw [Real.log_mul hpos1.ne' (absorbingRadiusRepaired_pos _ _ _ _ _).ne',
        Real.log_mul (by positivity) (growthBoundRV_pos _).ne'] at hlog
      calc
        Real.log (totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1) / |t|
            ≤ (Real.log (c_ou + 1) + Real.log (growthBoundRV (wienerShiftSub t ω).1) +
                Real.log (absorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1)) / |t| :=
              div_le_div_of_nonneg_right hlog (abs_pos.mpr ht.ne').le
        _ = Real.log (c_ou + 1) / |t| +
              Real.log (growthBoundRV (wienerShiftSub t ω).1) / |t| +
              Real.log (absorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1) / |t| := by ring
  · have hupper : Tendsto (fun t : ℝ ↦
        Real.log (c_ou + 1) / |t| +
          Real.log (growthBoundRV (wienerShiftSub t ω).1) / |t| +
          Real.log (absorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1) / |t|)
        atBot (𝓝 0) := by
      simpa using ((tendsto_const_nhds.div_atTop tendsto_abs_atBot_atTop).add
        (hbase_g.tendsto_bot ω)).add (hbase_a.tendsto_bot ω)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      exact div_nonneg (Real.log_nonneg (one_le_totalAbsorbingRadiusRepaired _ _ _ _ _))
        (abs_pos.mpr ht.ne).le
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      have hpos_tot : 0 < totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1 :=
        lt_of_lt_of_le zero_lt_one (one_le_totalAbsorbingRadiusRepaired _ _ _ _ _)
      have hlog := Real.log_le_log hpos_tot (hbound (wienerShiftSub t ω))
      have hpos1 : 0 < (c_ou + 1) * growthBoundRV (wienerShiftSub t ω).1 := by
        have := growthBoundRV_pos (wienerShiftSub t ω).1; positivity
      rw [Real.log_mul hpos1.ne' (absorbingRadiusRepaired_pos _ _ _ _ _).ne',
        Real.log_mul (by positivity) (growthBoundRV_pos _).ne'] at hlog
      calc
        Real.log (totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1) / |t|
            ≤ (Real.log (c_ou + 1) + Real.log (growthBoundRV (wienerShiftSub t ω).1) +
                Real.log (absorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1)) / |t| :=
              div_le_div_of_nonneg_right hlog (abs_pos.mpr ht.ne).le
        _ = Real.log (c_ou + 1) / |t| +
              Real.log (growthBoundRV (wienerShiftSub t ω).1) / |t| +
              Real.log (absorbingRadiusRepaired κ f g lam (wienerShiftSub t ω).1) / |t| := by ring

/-- Explicit norm bound on any pullback trajectory starting at `0`: for all `w : SubquadraticOmega`
and `r : ℝ≥0`,
`‖φ(r, θ_{-r} w, 0)‖ ≤ totalAbsorbingRadiusRepaired(w) + ‖\bar{u}(-r, w)‖ e^{-λ r}`. -/
private lemma norm_pullback_zero_le {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (w : SubquadraticOmega) (r : ℝ≥0) :
    ‖ldsPhiSub hκ hlam hf g r (wienerShiftSub (-(r : ℝ)) w) 0‖ ≤
      totalAbsorbingRadiusRepaired κ f g lam w.1 +
        ‖fracOU lam (-(r : ℝ)) w.1‖ * Real.exp (-lam * (r : ℝ)) := by
  have hpb := pullback_sub_fracOU_bound_repaired hκ hlam hf g w.2 0 r
  rw [zero_sub, norm_neg] at hpb
  have hint_le :
      (∫ τ in (-(r : ℝ))..(0 : ℝ), Real.exp (lam * τ) * ‖fracOUResidual κ f g lam τ w.1‖) ≤
        ∫ τ in Iic 0, Real.exp (lam * τ) * ‖fracOUResidual κ f g lam τ w.1‖ := by
    rw [intervalIntegral.integral_of_le (by linarith [r.coe_nonneg])]
    exact setIntegral_mono_set (integrableOn_exp_mul_norm_fracOUResidual hκ hlam hf g w.2)
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      Ioc_subset_Iic_self.eventuallySubset
  have hrad := absorbingRadiusRepaired_of_mem (κ := κ) (f := f) (g := g) (lam := lam) w.2
  rw [totalAbsorbingRadiusRepaired_of_mem w.2]
  let y := ldsPhiSub hκ hlam hf g r (wienerShiftSub (-(r : ℝ)) w) 0
  have htri : ‖y‖ ≤ ‖y - fracOU lam 0 w.1‖ + ‖fracOU lam 0 w.1‖ := by
    simpa [sub_add_cancel] using norm_add_le (y - fracOU lam 0 w.1) (fracOU lam 0 w.1)
  change ‖y - fracOU lam 0 w.1‖ ≤ _ at hpb
  linarith

private lemma wienerShift_wienerShift (a b : ℝ) (ω : FbmPathSpace) :
    wienerShift a (wienerShift b ω) = wienerShift (a + b) ω :=
  (congr_fun (wienerShift_add a b) ω).symm

/-- Two-time pullback contraction estimate for initial state `0`: whenever `s ≤ t`,
`‖φ(t, θ_{-t} ω, 0) - φ(s, θ_{-s} ω, 0)‖ ≤ R_tot(θ_{-s} ω) e^{-λ s} + ‖\bar{u}(-t, ω)‖ e^{-λ t}`. -/
private lemma norm_pullback_zero_sub_le {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : SubquadraticOmega)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ‖ldsPhiSub hκ hlam hf g t (wienerShiftSub (-(t : ℝ)) ω) 0 -
        ldsPhiSub hκ hlam hf g s (wienerShiftSub (-(s : ℝ)) ω) 0‖ ≤
      totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub (-(s : ℝ)) ω).1 *
          Real.exp (-lam * (s : ℝ)) +
        ‖fracOU lam (-(t : ℝ)) ω.1‖ * Real.exp (-lam * (t : ℝ)) := by
  let r : ℝ≥0 := t - s
  have hrs : r + s = t := tsub_add_cancel_of_le hst
  have hrs' : s + r = t := add_comm r s ▸ hrs
  have hrs_real : (r : ℝ) + (s : ℝ) = (t : ℝ) := by exact_mod_cast hrs
  have hshift2 : wienerShift (-(r : ℝ)) (wienerShift (-(s : ℝ)) ω.1) =
      wienerShift (-(t : ℝ)) ω.1 := by
    rw [wienerShift_wienerShift]
    congr 1
    linarith
  have h1 : wienerShift (r : ℝ) (wienerShift (-(t : ℝ)) ω.1) =
      wienerShift (-(s : ℝ)) ω.1 := by
    rw [wienerShift_wienerShift]
    congr 1
    linarith
  have hcoc : ldsPhi hκ hlam hf g t (wienerShift (-(t : ℝ)) ω.1) 0 =
      ldsPhi hκ hlam hf g s (wienerShift (-(s : ℝ)) ω.1)
        (ldsPhi hκ hlam hf g r (wienerShift (-(r : ℝ)) (wienerShift (-(s : ℝ)) ω.1)) 0) := by
    have hcoc0 := ldsPhi_cocycle hκ hlam hf g r s (wienerShift (-(t : ℝ)) ω.1) 0
    rw [hrs', h1] at hcoc0
    rw [hcoc0, hshift2]
  have hlip := ldsPhi_lipschitz hκ hlam hf g s (wienerShift (-(s : ℝ)) ω.1)
    (ldsPhi hκ hlam hf g r (wienerShift (-(r : ℝ)) (wienerShift (-(s : ℝ)) ω.1)) 0) 0
  rw [sub_zero] at hlip
  have hstep1 :
      ‖ldsPhiSub hκ hlam hf g t (wienerShiftSub (-(t : ℝ)) ω) 0 -
          ldsPhiSub hκ hlam hf g s (wienerShiftSub (-(s : ℝ)) ω) 0‖ ≤
        Real.exp (-lam * (s : ℝ)) *
          ‖ldsPhiSub hκ hlam hf g r
              (wienerShiftSub (-(r : ℝ)) (wienerShiftSub (-(s : ℝ)) ω)) 0‖ := by
    change ‖ldsPhi hκ hlam hf g t (wienerShift (-(t : ℝ)) ω.1) 0 -
        ldsPhi hκ hlam hf g s (wienerShift (-(s : ℝ)) ω.1) 0‖ ≤ _
    rw [hcoc]
    exact hlip
  have hstep2 := norm_pullback_zero_le hκ hlam hf g (wienerShiftSub (-(s : ℝ)) ω) r
  have hou_eq : fracOU lam (-(r : ℝ)) (wienerShiftSub (-(s : ℝ)) ω).1 =
      fracOU lam (-(t : ℝ)) ω.1 := by
    change fracOU lam (-(r : ℝ)) (wienerShift (-(s : ℝ)) ω.1) = _
    rw [fracOU_stationarity hlam ω.2 (-(r : ℝ)) (-(s : ℝ))]
    congr 1
    linarith
  rw [hou_eq] at hstep2
  have hexp_mul : Real.exp (-lam * (s : ℝ)) * Real.exp (-lam * (r : ℝ)) =
      Real.exp (-lam * (t : ℝ)) := by
    rw [← Real.exp_add, show -lam * (s : ℝ) + -lam * (r : ℝ) = -lam * ((r : ℝ) + (s : ℝ)) by ring,
      hrs_real]
  calc
    ‖ldsPhiSub hκ hlam hf g t (wienerShiftSub (-(t : ℝ)) ω) 0 -
        ldsPhiSub hκ hlam hf g s (wienerShiftSub (-(s : ℝ)) ω) 0‖
        ≤ Real.exp (-lam * (s : ℝ)) *
            (totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub (-(s : ℝ)) ω).1 +
              ‖fracOU lam (-(t : ℝ)) ω.1‖ * Real.exp (-lam * (r : ℝ))) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le)
    _ = totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub (-(s : ℝ)) ω).1 *
            Real.exp (-lam * (s : ℝ)) +
          ‖fracOU lam (-(t : ℝ)) ω.1‖ *
            (Real.exp (-lam * (s : ℝ)) * Real.exp (-lam * (r : ℝ))) := by ring
    _ = totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub (-(s : ℝ)) ω).1 *
            Real.exp (-lam * (s : ℝ)) +
          ‖fracOU lam (-(t : ℝ)) ω.1‖ * Real.exp (-lam * (t : ℝ)) := by rw [hexp_mul]

/-- The discrete pullback sequence `n ↦ φ(n, θ_{-n} ω, 0)` is Cauchy in `L2Z` for every
`ω : SubquadraticOmega`. -/
lemma cauchySeq_nat_pullback_zero {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : SubquadraticOmega) :
    CauchySeq (fun n : ℕ ↦ ldsPhiSub hκ hlam hf g (n : ℝ≥0) (wienerShiftSub (-(n : ℝ)) ω) 0) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hR_lim :=
    ((isPathwiseTemperedPositiveRV_totalAbsorbingRadiusSub hκ hlam hf g).tendsto_neg_mul_exp
      hlam ω).comp tendsto_natCast_atTop_atTop
  have hou_lim := (tendsto_exp_neg_mul_norm_fracOU_neg hlam ω.2).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hR_lim.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hou_lim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hle_case : ∀ {a b : ℕ}, max N₁ N₂ ≤ a → a ≤ b →
      dist (ldsPhiSub hκ hlam hf g (b : ℝ≥0) (wienerShiftSub (-(b : ℝ)) ω) 0)
        (ldsPhiSub hκ hlam hf g (a : ℝ≥0) (wienerShiftSub (-(a : ℝ)) ω) 0) < ε := by
    intro a b ha hab
    rw [dist_eq_norm]
    have hsub := norm_pullback_zero_sub_le hκ hlam hf g ω (Nat.cast_le.mpr hab : (a : ℝ≥0) ≤ b)
    simp only [NNReal.coe_natCast] at hsub
    have ha1 := hN₁ a (le_trans (le_max_left _ _) ha)
    have hb2 := hN₂ b (le_trans (le_max_right _ _) (le_trans ha hab))
    dsimp only [Function.comp_def] at ha1 hb2
    linarith
  rcases le_total m n with hmn | hnm
  · rw [dist_comm]
    exact hle_case hm hmn
  · exact hle_case hn hnm

/-- Unique tempered random equilibrium `ũ₀(ω) = lim_{n → ∞} φ(n, θ_{-n} ω, 0)` on
`SubquadraticOmega`. -/
noncomputable def pullbackLimitEquilibriumSub {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : SubquadraticOmega) : L2Z :=
  (cauchySeq_tendsto_of_complete (cauchySeq_nat_pullback_zero hκ hlam hf g ω)).choose

/-- Extension of `pullbackLimitEquilibriumSub` to the full canonical path space `FbmPathSpace`
(equal to `0` on the `ℙ`-null complement of `subquadraticGrowthSet`). -/
noncomputable def pullbackLimitEquilibrium {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : FbmPathSpace) : L2Z := by
  classical
  exact if hω : ω ∈ subquadraticGrowthSet then
    pullbackLimitEquilibriumSub hκ hlam hf g ⟨ω, hω⟩
  else 0

lemma pullbackLimitEquilibrium_of_mem {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) {ω : FbmPathSpace}
    (hω : ω ∈ subquadraticGrowthSet) :
    pullbackLimitEquilibrium hκ hlam hf g ω =
      pullbackLimitEquilibriumSub hκ hlam hf g ⟨ω, hω⟩ := by
  classical
  simp [pullbackLimitEquilibrium, hω]

/-- Discrete-time pullback convergence `φ(n, θ_{-n} ω, 0) → ũ₀(ω)` as `n → ∞` in `ℕ`. -/
theorem tendsto_nat_pullback_zero {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : SubquadraticOmega) :
    Tendsto (fun n : ℕ ↦ ldsPhiSub hκ hlam hf g (n : ℝ≥0) (wienerShiftSub (-(n : ℝ)) ω) 0)
      atTop (𝓝 (pullbackLimitEquilibriumSub hκ hlam hf g ω)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_nat_pullback_zero hκ hlam hf g ω)).choose_spec

/-- Continuous-time pullback convergence `φ(t, θ_{-t} ω, 0) → ũ₀(ω)` as `t → ∞` in `ℝ≥0`. -/
theorem tendsto_real_pullback_zero {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) (ω : SubquadraticOmega) :
    Tendsto (fun t : ℝ≥0 ↦ ldsPhiSub hκ hlam hf g t (wienerShiftSub (-(t : ℝ)) ω) 0)
      atTop (𝓝 (pullbackLimitEquilibriumSub hκ hlam hf g ω)) := by
  have hnat := tendsto_nat_pullback_zero hκ hlam hf g ω
  have hfloor_lim : Tendsto
      (fun t : ℝ≥0 ↦ ldsPhiSub hκ hlam hf g (⌊(t : ℝ)⌋₊ : ℝ≥0)
        (wienerShiftSub (-(⌊(t : ℝ)⌋₊ : ℝ)) ω) 0)
      atTop (𝓝 (pullbackLimitEquilibriumSub hκ hlam hf g ω)) :=
    hnat.comp (tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  have hdiff_zero : Tendsto
      (fun t : ℝ≥0 ↦
        ldsPhiSub hκ hlam hf g t (wienerShiftSub (-(t : ℝ)) ω) 0 -
          ldsPhiSub hκ hlam hf g (⌊(t : ℝ)⌋₊ : ℝ≥0)
            (wienerShiftSub (-(⌊(t : ℝ)⌋₊ : ℝ)) ω) 0) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hR_lim : Tendsto (fun t : ℝ≥0 ↦
        totalAbsorbingRadiusRepaired κ f g lam
            (wienerShiftSub (-(⌊(t : ℝ)⌋₊ : ℝ)) ω).1 *
          Real.exp (-lam * (⌊(t : ℝ)⌋₊ : ℝ))) atTop (𝓝 0) :=
      (((isPathwiseTemperedPositiveRV_totalAbsorbingRadiusSub hκ hlam hf g).tendsto_neg_mul_exp
        hlam ω).comp tendsto_natCast_atTop_atTop).comp
        (tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id))
    have hou_lim : Tendsto (fun t : ℝ≥0 ↦
        ‖fracOU lam (-(t : ℝ)) ω.1‖ * Real.exp (-lam * (t : ℝ))) atTop (𝓝 0) :=
      (tendsto_exp_neg_mul_norm_fracOU_neg hlam ω.2).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have hsum_lim : Tendsto (fun t : ℝ≥0 ↦
        totalAbsorbingRadiusRepaired κ f g lam
            (wienerShiftSub (-(⌊(t : ℝ)⌋₊ : ℝ)) ω).1 *
          Real.exp (-lam * (⌊(t : ℝ)⌋₊ : ℝ)) +
        ‖fracOU lam (-(t : ℝ)) ω.1‖ * Real.exp (-lam * (t : ℝ))) atTop (𝓝 0) := by
      simpa using hR_lim.add hou_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum_lim
    have hfl_le : (⌊(t : ℝ)⌋₊ : ℝ≥0) ≤ t := by
      exact_mod_cast Nat.floor_le t.coe_nonneg
    simpa only [NNReal.coe_natCast] using norm_pullback_zero_sub_le hκ hlam hf g ω hfl_le
  simpa using hdiff_zero.add hfloor_lim

/-- `pullbackLimitEquilibriumSub` is trace-Borel measurable on `SubquadraticOmega`. -/
theorem measurable_pullbackLimitEquilibriumSub {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    Measurable (pullbackLimitEquilibriumSub hκ hlam hf g) := by
  have hcrds := isContinuousRDS_ldsPhiSub hκ hlam hf g
  have hm_n : ∀ n : ℕ,
      Measurable (fun ω : SubquadraticOmega ↦
        ldsPhiSub hκ hlam hf g (n : ℝ≥0) (wienerShiftSub (-(n : ℝ)) ω) 0) := fun n ↦ by
    have hshift : Measurable (wienerShiftSub (-(n : ℝ))) :=
      ((measurable_wienerShift (-(n : ℝ))).comp measurable_subtype_coe).subtype_mk
    exact hcrds.measurable_uncurry.comp
      (measurable_const.prodMk (hshift.prodMk measurable_const))
  exact measurable_of_tendsto_metrizable' atTop hm_n
    (tendsto_pi_nhds.mpr (tendsto_nat_pullback_zero hκ hlam hf g))

/-- `pullbackLimitEquilibrium` is Borel measurable on `FbmPathSpace`. -/
theorem measurable_pullbackLimitEquilibrium {κ lam L K p : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    Measurable (pullbackLimitEquilibrium hκ hlam hf g) := by
  classical
  have hm_n : ∀ n : ℕ, Measurable (fun ω : FbmPathSpace ↦
      if ω ∈ subquadraticGrowthSet then
        ldsPhi hκ hlam hf g (n : ℝ≥0) (wienerShift (-(n : ℝ)) ω) 0
      else 0) := fun n ↦ by
    have hcrds := proposition_CRDS hκ hlam hf g
    exact Measurable.ite measurableSet_subquadraticGrowthSet
      (hcrds.measurable_uncurry.comp (measurable_const.prodMk
        ((measurable_wienerShift (-(n : ℝ))).prodMk measurable_const)))
      measurable_const
  have hlim : ∀ ω : FbmPathSpace,
      Tendsto (fun n : ℕ ↦ if ω ∈ subquadraticGrowthSet then
        ldsPhi hκ hlam hf g (n : ℝ≥0) (wienerShift (-(n : ℝ)) ω) 0 else 0)
        atTop (𝓝 (pullbackLimitEquilibrium hκ hlam hf g ω)) := by
    intro ω
    by_cases hω : ω ∈ subquadraticGrowthSet
    · simp only [hω, ↓reduceIte, pullbackLimitEquilibrium_of_mem hκ hlam hf g hω]
      exact tendsto_nat_pullback_zero hκ hlam hf g ⟨ω, hω⟩
    · simp [pullbackLimitEquilibrium, hω]
  exact measurable_of_tendsto_metrizable' atTop hm_n (tendsto_pi_nhds.mpr hlim)

/-- `pullbackLimitEquilibriumSub` is a random equilibrium of `(wienerShiftSub, ldsPhiSub)`:
`φ(t, ω, ũ₀(ω)) = ũ₀(θ_t ω)` for all `t ≥ 0` and `ω ∈ SubquadraticOmega`. -/
theorem isRandomEquilibrium_pullbackLimitEquilibriumSub {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    IsRandomEquilibrium wienerShiftSub (ldsPhiSub hκ hlam hf g)
      (pullbackLimitEquilibriumSub hκ hlam hf g) := by
  refine ⟨measurable_pullbackLimitEquilibriumSub hκ hlam hf g, fun t ω ↦ ?_⟩
  have hcrds := isContinuousRDS_ldsPhiSub hκ hlam hf g
  have hlim1 : Tendsto
      (fun s : ℝ≥0 ↦ ldsPhiSub hκ hlam hf g t ω
        (ldsPhiSub hκ hlam hf g s (wienerShiftSub (-(s : ℝ)) ω) 0))
      atTop (𝓝 (ldsPhiSub hκ hlam hf g t ω
        (pullbackLimitEquilibriumSub hκ hlam hf g ω))) :=
    (hcrds.continuous_space t ω).continuousAt.tendsto.comp
      (tendsto_real_pullback_zero hκ hlam hf g ω)
  have hcoc : ∀ s : ℝ≥0,
      ldsPhiSub hκ hlam hf g t ω
        (ldsPhiSub hκ hlam hf g s (wienerShiftSub (-(s : ℝ)) ω) 0) =
      ldsPhiSub hκ hlam hf g (s + t)
        (wienerShiftSub (-((s + t : ℝ≥0) : ℝ)) (wienerShiftSub (t : ℝ) ω)) 0 := fun s ↦ by
    change ldsPhi hκ hlam hf g t ω.1 (ldsPhi hκ hlam hf g s (wienerShift (-(s : ℝ)) ω.1) 0) =
      ldsPhi hκ hlam hf g (s + t)
        (wienerShift (-((s + t : ℝ≥0) : ℝ)) (wienerShift (t : ℝ) ω.1)) 0
    have hsh1 : wienerShift (-(s : ℝ)) ω.1 =
        wienerShift (-((s + t : ℝ≥0) : ℝ)) (wienerShift (t : ℝ) ω.1) := by
      rw [wienerShift_wienerShift]
      congr 1; push_cast; ring
    have hsh2 : wienerShift (s : ℝ) (wienerShift (-(s : ℝ)) ω.1) = ω.1 := by
      rw [wienerShift_wienerShift, add_neg_cancel, wienerShift_zero]
      rfl
    have hcoc0 := ldsPhi_cocycle hκ hlam hf g s t (wienerShift (-(s : ℝ)) ω.1) 0
    rw [hsh2, ← add_comm s t] at hcoc0
    calc
      ldsPhi hκ hlam hf g t ω.1 (ldsPhi hκ hlam hf g s (wienerShift (-(s : ℝ)) ω.1) 0)
          = ldsPhi hκ hlam hf g (s + t) (wienerShift (-(s : ℝ)) ω.1) 0 := hcoc0.symm
      _ = ldsPhi hκ hlam hf g (s + t)
            (wienerShift (-((s + t : ℝ≥0) : ℝ)) (wienerShift (t : ℝ) ω.1)) 0 := by
          rw [hsh1]
  have hlim2 : Tendsto
      (fun s : ℝ≥0 ↦ ldsPhiSub hκ hlam hf g (s + t)
        (wienerShiftSub (-((s + t : ℝ≥0) : ℝ)) (wienerShiftSub (t : ℝ) ω)) 0)
      atTop (𝓝 (pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (t : ℝ) ω))) :=
    (tendsto_real_pullback_zero hκ hlam hf g (wienerShiftSub (t : ℝ) ω)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ le_trans ha le_self_add⟩)
  simp_rw [hcoc] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- `ũ₀(ω)` lies in the closed absorbing ball
`closedBall (\bar{u}(0, ω)) (absorbingRadiusRepaired ω)` for every `ω ∈ SubquadraticOmega`. -/
theorem mem_closedBall_pullbackLimitEquilibriumSub {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z)
    (ω : SubquadraticOmega) :
    pullbackLimitEquilibriumSub hκ hlam hf g ω ∈
      Metric.closedBall (fracOU lam 0 ω.1) (absorbingRadiusRepaired κ f g lam ω.1) := by
  have hD0 : (fun _ : SubquadraticOmega ↦ ({(0 : L2Z)} : Set L2Z)) ∈
      pathwiseTemperedUniverse wienerShiftSub := by
    refine ⟨fun _ ↦ singleton_nonempty _, fun _ ↦ 1,
      { measurable := measurable_const
        pos := fun _ ↦ zero_lt_one
        tendsto_top := fun _ ↦ by simp
        tendsto_bot := fun _ ↦ by simp }, fun _ x hx ↦ ?_⟩
    rw [mem_singleton_iff.mp hx]
    simp
  obtain ⟨T, hT⟩ := isPullbackAbsorbing_closedBall_fracOU hκ hlam hf g _ hD0 ω
  refine isClosed_closedBall.mem_of_tendsto (tendsto_real_pullback_zero hκ hlam hf g ω) ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  exact hT t ht ⟨0, mem_singleton 0, rfl⟩

lemma norm_pullbackLimitEquilibriumSub_le {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z)
    (ω : SubquadraticOmega) :
    ‖pullbackLimitEquilibriumSub hκ hlam hf g ω‖ ≤
      totalAbsorbingRadiusRepaired κ f g lam ω.1 := by
  have hmem := mem_closedBall_pullbackLimitEquilibriumSub hκ hlam hf g ω
  rw [mem_closedBall, dist_eq_norm] at hmem
  rw [totalAbsorbingRadiusRepaired_of_mem ω.2]
  let y := pullbackLimitEquilibriumSub hκ hlam hf g ω
  have htri : ‖y‖ ≤ ‖y - fracOU lam 0 ω.1‖ + ‖fracOU lam 0 ω.1‖ := by
    simpa [sub_add_cancel] using norm_add_le (y - fracOU lam 0 ω.1) (fracOU lam 0 ω.1)
  linarith

/-- The singleton family `ω ↦ {ũ₀(ω)}` belongs to `pathwiseTemperedUniverse wienerShiftSub`. -/
theorem mem_pathwiseTemperedUniverse_singleton_pullbackLimit {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    (fun ω : SubquadraticOmega ↦ ({pullbackLimitEquilibriumSub hκ hlam hf g ω} : Set L2Z)) ∈
      pathwiseTemperedUniverse wienerShiftSub := by
  refine ⟨fun _ ↦ singleton_nonempty _,
    fun ω ↦ totalAbsorbingRadiusRepaired κ f g lam ω.1,
    isPathwiseTemperedPositiveRV_totalAbsorbingRadiusSub hκ hlam hf g,
    fun ω x hx ↦ ?_⟩
  rw [mem_singleton_iff.mp hx, mem_closedBall, dist_zero_right]
  exact norm_pullbackLimitEquilibriumSub_le hκ hlam hf g ω

/-- Pullback attraction of every pathwise tempered family `D ∈ 𝒟` to the singleton `{ũ₀(ω)}`. -/
theorem tendsto_pullback_pullbackLimitEquilibriumSub {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    IsPullbackAttracting wienerShiftSub (ldsPhiSub hκ hlam hf g)
      (pathwiseTemperedUniverse wienerShiftSub)
      (fun ω : SubquadraticOmega ↦ ({pullbackLimitEquilibriumSub hκ hlam hf g ω} : Set L2Z)) := by
  rintro D ⟨_, r, hr, hD_sub⟩ ω
  have hreq := isRandomEquilibrium_pullbackLimitEquilibriumSub hκ hlam hf g
  have hR_tot := isPathwiseTemperedPositiveRV_totalAbsorbingRadiusSub hκ hlam hf g
  have hbound_zero : Tendsto (fun t : ℝ≥0 ↦
      (r (wienerShiftSub (-(t : ℝ)) ω) +
        totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub (-(t : ℝ)) ω).1) *
      Real.exp (-lam * (t : ℝ))) atTop (𝓝 0) := by
    have h1 := (hr.tendsto_neg_mul_exp hlam ω).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have h2 := (hR_tot.tendsto_neg_mul_exp hlam ω).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    simpa [Function.comp_def, add_mul] using h1.add h2
  have hofReal_zero : Tendsto (fun t : ℝ≥0 ↦ ENNReal.ofReal
      ((r (wienerShiftSub (-(t : ℝ)) ω) +
        totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub (-(t : ℝ)) ω).1) *
      Real.exp (-lam * (t : ℝ)))) atTop (𝓝 0) := by
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hbound_zero
    simpa [Function.comp_def] using hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal_zero
    (fun _ ↦ zero_le) fun t ↦ ?_
  rw [Metric.hausdorffESemidist_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.infEDist_singleton, edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have heq_u : pullbackLimitEquilibriumSub hκ hlam hf g ω =
      ldsPhiSub hκ hlam hf g t (wienerShiftSub (-(t : ℝ)) ω)
        (pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ω)) := by
    have h := hreq.2 t (wienerShiftSub (-(t : ℝ)) ω)
    have hsh : wienerShiftSub (t : ℝ) (wienerShiftSub (-(t : ℝ)) ω) = ω := by
      apply Subtype.ext
      change wienerShift (t : ℝ) (wienerShift (-(t : ℝ)) ω.1) = ω.1
      rw [wienerShift_wienerShift, add_neg_cancel, wienerShift_zero]
      rfl
    rw [hsh] at h
    exact h.symm
  rw [heq_u]
  have hlip := ldsPhi_lipschitz hκ hlam hf g t (wienerShift (-(t : ℝ)) ω.1) x
    (pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ω))
  have hx_norm : ‖x‖ ≤ r (wienerShiftSub (-(t : ℝ)) ω) := by
    simpa [mem_closedBall, dist_zero_right] using hD_sub (wienerShiftSub (-(t : ℝ)) ω) hx
  have hu_norm := norm_pullbackLimitEquilibriumSub_le hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ω)
  calc
    ‖ldsPhiSub hκ hlam hf g t (wienerShiftSub (-(t : ℝ)) ω) x -
        ldsPhiSub hκ hlam hf g t (wienerShiftSub (-(t : ℝ)) ω)
          (pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ω))‖
        ≤ Real.exp (-lam * (t : ℝ)) *
            ‖x - pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ω)‖ := hlip
    _ ≤ Real.exp (-lam * (t : ℝ)) *
          (‖x‖ + ‖pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ω)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
    _ ≤ (r (wienerShiftSub (-(t : ℝ)) ω) +
          totalAbsorbingRadiusRepaired κ f g lam (wienerShiftSub (-(t : ℝ)) ω).1) *
          Real.exp (-lam * (t : ℝ)) := by
        have := (Real.exp_pos (-lam * (t : ℝ))).le
        nlinarith

/-- Forward exponential convergence of every trajectory `φ(t, ω, u₀)` toward the moving random
equilibrium `ũ₀(θ_t ω)`. -/
theorem tendsto_forward_pullbackLimitEquilibriumSub {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z)
    (ω : SubquadraticOmega) (u₀ : L2Z) :
    Tendsto (fun t : ℝ≥0 ↦
      ‖ldsPhiSub hκ hlam hf g t ω u₀ -
        pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (t : ℝ) ω)‖)
      atTop (𝓝 0) := by
  have hreq := isRandomEquilibrium_pullbackLimitEquilibriumSub hκ hlam hf g
  have hexp : Tendsto (fun t : ℝ≥0 ↦
      Real.exp (-lam * (t : ℝ)) * ‖u₀ - pullbackLimitEquilibriumSub hκ hlam hf g ω‖)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-lam * (t : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).comp
          (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    simpa using h1.mul_const ‖u₀ - pullbackLimitEquilibriumSub hκ hlam hf g ω‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hexp
  rw [← hreq.2 t ω]
  exact ldsPhi_lipschitz hκ hlam hf g t ω.1 u₀ (pullbackLimitEquilibriumSub hκ hlam hf g ω)

/-- Uniqueness of tempered random equilibria: any random equilibrium `v` whose norm is bounded by a
pathwise tempered positive random variable coincides with `pullbackLimitEquilibriumSub`. -/
theorem unique_tempered_randomEquilibriumSub {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z)
    {v : SubquadraticOmega → L2Z}
    (hv_eq : IsRandomEquilibrium wienerShiftSub (ldsPhiSub hκ hlam hf g) v)
    {r : SubquadraticOmega → ℝ} (hr : IsPathwiseTemperedPositiveRV wienerShiftSub r)
    (hv_le : ∀ ω, ‖v ω‖ ≤ r ω) :
    v = pullbackLimitEquilibriumSub hκ hlam hf g := by
  funext ω
  have hD : (fun w : SubquadraticOmega ↦ ({v w} : Set L2Z)) ∈
      pathwiseTemperedUniverse wienerShiftSub := by
    refine ⟨fun _ ↦ singleton_nonempty _, r, hr, fun w x hx ↦ ?_⟩
    rw [mem_singleton_iff.mp hx, mem_closedBall, dist_zero_right]
    exact hv_le w
  have hatt := (tendsto_pullback_pullbackLimitEquilibriumSub hκ hlam hf g).tendsto_hausdorffSemidist
    _ hD ω
  have himg : ∀ t : ℝ≥0,
      ldsPhiSub hκ hlam hf g t (wienerShiftSub (-(t : ℝ)) ω) ''
        ({v (wienerShiftSub (-(t : ℝ)) ω)} : Set L2Z) = {v ω} := fun t ↦ by
    rw [Set.image_singleton, hv_eq.2 t (wienerShiftSub (-(t : ℝ)) ω)]
    have hsh : wienerShiftSub (t : ℝ) (wienerShiftSub (-(t : ℝ)) ω) = ω := by
      apply Subtype.ext
      change wienerShift (t : ℝ) (wienerShift (-(t : ℝ)) ω.1) = ω.1
      rw [wienerShift_wienerShift, add_neg_cancel, wienerShift_zero]
      rfl
    rw [hsh]
  simp_rw [himg] at hatt
  have hzero : Metric.hausdorffSemidist ({v ω} : Set L2Z)
      ({pullbackLimitEquilibriumSub hκ hlam hf g ω} : Set L2Z) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hatt
  have hed : Metric.hausdorffESemidist ({v ω} : Set L2Z)
      ({pullbackLimitEquilibriumSub hκ hlam hf g ω} : Set L2Z) = 0 := by
    have hlt_top : Metric.hausdorffESemidist ({v ω} : Set L2Z)
        ({pullbackLimitEquilibriumSub hκ hlam hf g ω} : Set L2Z) < ⊤ := by
      have hle : Metric.hausdorffESemidist ({v ω} : Set L2Z)
          ({pullbackLimitEquilibriumSub hκ hlam hf g ω} : Set L2Z) ≤
          edist (v ω) (pullbackLimitEquilibriumSub hκ hlam hf g ω) := by
        rw [Metric.hausdorffESemidist_le_iff]
        rintro _ rfl
        rw [Metric.infEDist_singleton]
      exact lt_of_le_of_lt hle (edist_lt_top (v ω) (pullbackLimitEquilibriumSub hκ hlam hf g ω))
    rw [Metric.hausdorffSemidist_def] at hzero
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hlt_top.ne
  have hsub := Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mp hed
  rw [isClosed_singleton.closure_eq, singleton_subset_iff, mem_singleton_iff] at hsub
  exact hsub

/-- `ω ↦ {pullbackLimitEquilibrium ω}` is a random compact set on `FbmPathSpace`. -/
theorem isRandomCompactSet_singleton_pullbackLimitEquilibrium {κ lam L K p : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z) :
    IsRandomCompactSet
      (fun ω : FbmPathSpace ↦ ({pullbackLimitEquilibrium hκ hlam hf g ω} : Set L2Z)) :=
  IsRandomCompactSet.of_singleton (measurable_pullbackLimitEquilibrium hκ hlam hf g)

/-- **Main Singleton Random Attractor Theorem**:
For every coupling `κ > 0`, linear damping `lam > 0`, dissipative lattice nonlinearity
`IsDissipativeNonlinearity f L K p`, forcing `g ∈ ℓ²`, Hurst parameter `H ∈ (1/2, 1)`, and noise
weights `σ ∈ ℓ²`:
1. `(subquadraticLaw, wienerShiftSub)` is an ergodic metric dynamical system and `ldsPhiSub` is a
   continuous random dynamical system on `L2Z`.
2. `A(ω) = {pullbackLimitEquilibriumSub ω}` is a random compact set, belongs to
   `pathwiseTemperedUniverse wienerShiftSub`, and is the **unique** random attractor of `ldsPhiSub`
   in `pathwiseTemperedUniverse wienerShiftSub`.
3. `pullbackLimitEquilibriumSub` is a random equilibrium of `ldsPhiSub` (proved unique among
   pathwise tempered equilibria in `unique_tempered_randomEquilibriumSub`, and forward attracting
   in `tendsto_forward_pullbackLimitEquilibriumSub`).
4. On the full canonical path space `(FbmPathSpace, ℱ, fbmPathLaw, wienerShift)`, the measurable
   map `pullbackLimitEquilibrium` satisfies the random equilibrium identity and pullback
   attraction of every tempered set in
   `temperedUniverse wienerShift (fbmPathLaw hH_half hH_lt.le σ)` `ℙ`-almost surely. -/
theorem theorem_main_singleton_randomAttractor {κ lam L K p H : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p) (g : L2Z)
    (hH_half : 1 / 2 < H) (hH_lt : H < 1) (σ : L2Z) :
    let 𝒟 := pathwiseTemperedUniverse (E := L2Z) wienerShiftSub
    let uSub := pullbackLimitEquilibriumSub hκ hlam hf g
    let ASub : SubquadraticOmega → Set L2Z := fun ω ↦ {uSub ω}
    let P := fbmPathLaw hH_half hH_lt.le σ
    let uFull := pullbackLimitEquilibrium hκ hlam hf g
    IsErgodicMDS (subquadraticLaw hH_half hH_lt.le σ) wienerShiftSub ∧
      IsContinuousRDS wienerShiftSub (ldsPhiSub hκ hlam hf g) ∧
      IsRandomCompactSet ASub ∧
      IsRandomAttractor wienerShiftSub (ldsPhiSub hκ hlam hf g) 𝒟 ASub ∧
      ASub ∈ 𝒟 ∧
      (∀ A' ∈ 𝒟, IsRandomAttractor wienerShiftSub (ldsPhiSub hκ hlam hf g) 𝒟 A' → A' = ASub) ∧
      IsRandomEquilibrium wienerShiftSub (ldsPhiSub hκ hlam hf g) uSub ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, ldsPhi hκ hlam hf g t ω (uFull ω) = uFull (wienerShift (t : ℝ) ω)) ∧
      (∀ D ∈ temperedUniverse (E := L2Z) wienerShift P, ∀ᵐ ω ∂P,
        Tendsto (fun t : ℝ≥0 ↦
          Metric.hausdorffSemidist
            (ldsPhi hκ hlam hf g t (wienerShift (-(t : ℝ)) ω) ''
              D (wienerShift (-(t : ℝ)) ω))
            ({uFull ω} : Set L2Z)) atTop (𝓝 0)) := by
  intro 𝒟 uSub ASub P uFull
  have herg := isErgodicMDS_subquadratic hH_half hH_lt σ
  have hcrds := isContinuousRDS_ldsPhiSub hκ hlam hf g
  have hreq := isRandomEquilibrium_pullbackLimitEquilibriumSub hκ hlam hf g
  have hrc : IsRandomCompactSet ASub := IsRandomCompactSet.of_singleton hreq.1
  have hphi_inv : IsPhiInvariant wienerShiftSub (ldsPhiSub hκ hlam hf g) ASub :=
    (isPhiInvariant_singleton_iff_randomEquilibrium hreq.1).mpr hreq
  have hatt : IsPullbackAttracting wienerShiftSub (ldsPhiSub hκ hlam hf g) 𝒟 ASub :=
    tendsto_pullback_pullbackLimitEquilibriumSub hκ hlam hf g
  have hRA : IsRandomAttractor wienerShiftSub (ldsPhiSub hκ hlam hf g) 𝒟 ASub :=
    ⟨fun _ ↦ ⟨singleton_nonempty _, isClosed_singleton.measurableSet, isCompact_singleton⟩,
      hphi_inv, hatt⟩
  have hmem : ASub ∈ 𝒟 := mem_pathwiseTemperedUniverse_singleton_pullbackLimit hκ hlam hf g
  have huniq : ∀ A' ∈ 𝒟,
      IsRandomAttractor wienerShiftSub (ldsPhiSub hκ hlam hf g) 𝒟 A' → A' = ASub :=
    fun A' hA'_in hA' ↦ unique_randomAttractor herg.toIsMetricDynamicalSystem hA'_in hmem hA' hRA
  have hae_sub : ∀ᵐ ω ∂P, ω ∈ subquadraticGrowthSet := by
    rw [ae_iff]; exact compl_subquadraticGrowthSet_null hH_half hH_lt.le σ
  refine ⟨herg, hcrds, hrc, hRA, hmem, huniq, hreq, fun t ↦ ?_, fun D hD ↦ ?_⟩
  · filter_upwards [hae_sub] with ω hω
    have hω_t := wienerShift_mem_subquadraticGrowthSet (t : ℝ) hω
    dsimp [uFull, uSub]
    rw [pullbackLimitEquilibrium_of_mem hκ hlam hf g hω,
      pullbackLimitEquilibrium_of_mem hκ hlam hf g hω_t]
    exact hreq.2 t ⟨ω, hω⟩
  · rcases hD with ⟨_, r, hr, hD_sub⟩
    have hr_bot := hr.tendsto_bot
    have hR_tot := isPathwiseTemperedPositiveRV_totalAbsorbingRadiusSub hκ hlam hf g
    filter_upwards [hae_sub, hr_bot] with ω hω hr_ω
    dsimp [uFull, uSub]
    rw [pullbackLimitEquilibrium_of_mem hκ hlam hf g hω]
    have hr_exp : Tendsto (fun t : ℝ ↦ r (wienerShift (-t) ω) * Real.exp (-lam * t))
        atTop (𝓝 0) := by
      have hcomp : Tendsto (fun t : ℝ ↦ Real.log (r (wienerShift (-t) ω)) / |-t|)
          atTop (𝓝 0) := hr_ω.comp tendsto_neg_atTop_atBot
      have hev : ∀ᶠ t : ℝ in atTop,
          r (wienerShift (-t) ω) * Real.exp (-lam * t) ≤ Real.exp (-(lam / 2) * t) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          hcomp.eventually (Ioo_mem_nhds (by linarith : -(lam / 2) < 0)
            (by linarith : (0 : ℝ) < lam / 2))] with t ht ht_mem
        have habs : |-t| = t := by rw [abs_neg, abs_of_pos ht]
        rw [habs] at ht_mem
        have hlog_le : Real.log (r (wienerShift (-t) ω)) ≤ (lam / 2) * t :=
          (div_le_iff₀ ht).mp ht_mem.2.le
        have hr_le : r (wienerShift (-t) ω) ≤ Real.exp ((lam / 2) * t) := by
          rw [← Real.exp_log (hr.pos _)]; exact Real.exp_le_exp.mpr hlog_le
        calc
          r (wienerShift (-t) ω) * Real.exp (-lam * t)
              ≤ Real.exp ((lam / 2) * t) * Real.exp (-lam * t) :=
                mul_le_mul_of_nonneg_right hr_le (Real.exp_pos _).le
          _ = Real.exp (-(lam / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (.of_forall fun _ ↦ mul_nonneg (hr.pos _).le (Real.exp_pos _).le) hev
      exact Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hlam)))
    have hsum_zero : Tendsto (fun t : ℝ≥0 ↦
        (r (wienerShift (-(t : ℝ)) ω) +
          totalAbsorbingRadiusRepaired κ f g lam (wienerShift (-(t : ℝ)) ω)) *
        Real.exp (-lam * (t : ℝ))) atTop (𝓝 0) := by
      have h1 := hr_exp.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
      have h2 : Tendsto (fun t : ℝ≥0 ↦
          totalAbsorbingRadiusRepaired κ f g lam (wienerShift (-(t : ℝ)) ω) *
            Real.exp (-lam * (t : ℝ))) atTop (𝓝 0) :=
        (hR_tot.tendsto_neg_mul_exp hlam ⟨ω, hω⟩).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
      simpa [Function.comp_def, add_mul] using h1.add h2
    have hofReal_zero : Tendsto (fun t : ℝ≥0 ↦ ENNReal.ofReal
        ((r (wienerShift (-(t : ℝ)) ω) +
          totalAbsorbingRadiusRepaired κ f g lam (wienerShift (-(t : ℝ)) ω)) *
        Real.exp (-lam * (t : ℝ)))) atTop (𝓝 0) := by
      have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum_zero
      simpa [Function.comp_def] using hc
    have hed_zero : Tendsto (fun t : ℝ≥0 ↦
        Metric.hausdorffESemidist
          (ldsPhi hκ hlam hf g t (wienerShift (-(t : ℝ)) ω) ''
            D (wienerShift (-(t : ℝ)) ω))
          ({pullbackLimitEquilibriumSub hκ hlam hf g ⟨ω, hω⟩} : Set L2Z)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal_zero
        (fun _ ↦ zero_le) fun t ↦ ?_
      rw [Metric.hausdorffESemidist_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.infEDist_singleton, edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      let ωSub : SubquadraticOmega := ⟨ω, hω⟩
      have heq_u : pullbackLimitEquilibriumSub hκ hlam hf g ωSub =
          ldsPhi hκ hlam hf g t (wienerShift (-(t : ℝ)) ω)
            (pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ωSub)) := by
        have h := hreq.2 t (wienerShiftSub (-(t : ℝ)) ωSub)
        have hsh : wienerShiftSub (t : ℝ) (wienerShiftSub (-(t : ℝ)) ωSub) = ωSub := by
          apply Subtype.ext
          change wienerShift (t : ℝ) (wienerShift (-(t : ℝ)) ω) = ω
          rw [wienerShift_wienerShift, add_neg_cancel, wienerShift_zero]
          rfl
        rw [hsh] at h
        exact h.symm
      rw [heq_u]
      have hlip := ldsPhi_lipschitz hκ hlam hf g t (wienerShift (-(t : ℝ)) ω) x
        (pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ωSub))
      have hx_norm : ‖x‖ ≤ r (wienerShift (-(t : ℝ)) ω) := by
        simpa [mem_closedBall, dist_zero_right] using hD_sub (wienerShift (-(t : ℝ)) ω) hx
      have hu_norm : ‖pullbackLimitEquilibriumSub hκ hlam hf g
          (wienerShiftSub (-(t : ℝ)) ωSub)‖ ≤
          totalAbsorbingRadiusRepaired κ f g lam (wienerShift (-(t : ℝ)) ω) :=
        norm_pullbackLimitEquilibriumSub_le hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ωSub)
      calc
        ‖ldsPhi hκ hlam hf g t (wienerShift (-(t : ℝ)) ω) x -
            ldsPhi hκ hlam hf g t (wienerShift (-(t : ℝ)) ω)
              (pullbackLimitEquilibriumSub hκ hlam hf g (wienerShiftSub (-(t : ℝ)) ωSub))‖
            ≤ Real.exp (-lam * (t : ℝ)) *
                ‖x - pullbackLimitEquilibriumSub hκ hlam hf g
                  (wienerShiftSub (-(t : ℝ)) ωSub)‖ := hlip
        _ ≤ Real.exp (-lam * (t : ℝ)) *
              (‖x‖ + ‖pullbackLimitEquilibriumSub hκ hlam hf g
                (wienerShiftSub (-(t : ℝ)) ωSub)‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
        _ ≤ Real.exp (-lam * (t : ℝ)) *
              (r (wienerShift (-(t : ℝ)) ω) +
                totalAbsorbingRadiusRepaired κ f g lam (wienerShift (-(t : ℝ)) ω)) := by
            gcongr
        _ = (r (wienerShift (-(t : ℝ)) ω) +
              totalAbsorbingRadiusRepaired κ f g lam (wienerShift (-(t : ℝ)) ω)) *
              Real.exp (-lam * (t : ℝ)) := mul_comm _ _
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hed_zero
    simpa [Function.comp_def, Metric.hausdorffSemidist_def] using h

/-- Joint intended-domain non-vacuity witness: concrete cubic dissipative lattice nonlinearity
`f_i(s) = -s - s³` (`cubicDissipativeNonlinearity`, `p = 3 > 1`), coupling `κ = 1`,
damping `lam = 1`, Hurst parameter `H = 3/4 ∈ (1/2, 1)`, non-zero forcing `g = basisVec 1`, and
non-zero noise weight `σ = basisVec 0` simultaneously inhabit all hypotheses of
`theorem_main_singleton_randomAttractor`. -/
theorem nonvacuous_cubic_singleton_randomAttractor :
    ∃ (κ lam L K p H : ℝ) (f : ℤ → ℝ → ℝ) (g σ : L2Z),
      0 < κ ∧ 0 < lam ∧ 1 < p ∧ g ≠ 0 ∧ σ ≠ 0 ∧
      1 / 2 < H ∧ H < 1 ∧
      ∃ (hκ : 0 < κ) (hlam : 0 < lam) (hf : IsDissipativeNonlinearity f L K p)
        (hH_half : 1 / 2 < H) (hH_lt : H < 1),
        IsErgodicMDS (subquadraticLaw hH_half hH_lt.le σ) wienerShiftSub ∧
        IsRandomAttractor wienerShiftSub (ldsPhiSub hκ hlam hf g)
          (pathwiseTemperedUniverse (E := L2Z) wienerShiftSub)
          (fun ω ↦ {pullbackLimitEquilibriumSub hκ hlam hf g ω}) := by
  refine ⟨1, 1, 1, 6, 3, 3 / 4, cubicDissipativeNonlinearity, basisVec 1, basisVec 0,
    zero_lt_one, zero_lt_one, by norm_num, ?_, ?_, by norm_num, by norm_num,
    zero_lt_one, zero_lt_one, isDissipativeNonlinearity_cubic, by norm_num, by norm_num, ?_⟩
  · intro h
    have hnorm : ‖basisVec 1‖ = 0 := by rw [h, norm_zero]
    rw [norm_basisVec] at hnorm
    exact one_ne_zero hnorm
  · intro h
    have hnorm : ‖basisVec 0‖ = 0 := by rw [h, norm_zero]
    rw [norm_basisVec] at hnorm
    exact one_ne_zero hnorm
  · have hmain := theorem_main_singleton_randomAttractor
      (κ := 1) (lam := 1) (f := cubicDissipativeNonlinearity) (L := 1) (K := 6) (p := 3)
      (H := 3 / 4) zero_lt_one zero_lt_one isDissipativeNonlinearity_cubic
      (basisVec 1) (by norm_num) (by norm_num) (basisVec 0)
    exact ⟨hmain.1, hmain.2.2.2.1⟩

end SingletonAttractor

end Papers.arxiv_1408_6128
