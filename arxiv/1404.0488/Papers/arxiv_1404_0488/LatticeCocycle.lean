module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anhui Gu and Yangrong Li, "Sufficient
   Criteria for Existence of Pullback Attractors for Stochastic Lattice Dynamical Systems with
   Deterministic Non-autonomous Terms", arXiv:1404.0488 (v1), https://arxiv.org/abs/1404.0488.
   Original paper copyright (c) 2014 Anhui Gu and Yangrong Li, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_0488.AbstractAttractor
public import Papers.arxiv_1404_0488.MildSolution

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Borel Measurability, Cocycle Generation, and Ornstein–Uhlenbeck Conjugation for SLDS

Formalizes the measurability, two-parametric continuous cocycle generation, and Ornstein–Uhlenbeck
conjugation assertions of Proposition 5.1 (Eqs. `(5.8)`–`(5.9)`) in Section 5.2 of Gu and Li
(`arXiv:1404.0488v1`) on `lp (fun _ : ℤ ↦ ℝ) 2`.

## Main declarations

- **Borel measurability**: `measurable_mildSol_omega`, `measurable_mildSol_cocycle_args`.
- **Two-parametric cocycle & OU conjugation**: `sldsCocycle`, `sldsCocycle_def`,
  `sldsCocycle_apply`, `isContinuousCocycle_sldsCocycle`, `sldsOrigSol`, `sldsOrigSol_def`,
  `sldsOrigSol_initial`, `exp_neg_ouVar_smul_sldsOrigSol_eq_mildSol`,
  `exp_neg_ouVar_smul_sldsOrigSol_eq_sldsCocycle`.
- **Combined Section 5.2 summary proposition**: `proposition_mild_solution_and_cocycle`.

## Source correspondence

- **Section 5.2**: Proposition 5.1 (`measurable_mildSol_omega`, `sldsCocycle`,
  `isContinuousCocycle_sldsCocycle`, `sldsOrigSol`, `exp_neg_ouVar_smul_sldsOrigSol_eq_sldsCocycle`,
  `proposition_mild_solution_and_cocycle`).
- **Formalization note (Initial condition in cocycle conjugation)**: along $\theta_{-\tau}\omega$,
  evaluating at $\tau$ gives $\theta_\tau(\theta_{-\tau}\omega)=\omega$, so
  $v_\tau = e^{-z(\omega)}u_\tau$ (not $e^{-z(\theta_\tau\omega)}u_\tau$, which applies along
  $\omega$); both are formalized (`exp_neg_ouVar_smul_sldsOrigSol_eq_mildSol`,
  `exp_neg_ouVar_smul_sldsOrigSol_eq_sldsCocycle`).
-/

public section

open Filter MeasureTheory Set Topology PaperLib
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1404_0488

private noncomputable abbrev ouShift
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) : ℝ :=
  ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω)

private lemma continuous_ouShift (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    Continuous (ouShift ω) := ProbabilityTheory.continuous_ergodicOuVar_shift ω

/-! ### 1. Borel Measurability in `ω` via Picard Iteration -/

section BorelCoeffHelpers

private noncomputable def borCoeff {c₀ cMax : ℝ} {c : ℤ → ℝ → ℝ}
    (hc : IsBoundedLatticeCoeff c₀ cMax c) (i : ℤ) (s : ℝ) : ℝ :=
  max c₀ (min cMax ((hc.locallyIntegrable i).aestronglyMeasurable.mk (c i) s))

private lemma borCoeff_helper_bounds {c₀ cMax : ℝ} {c : ℤ → ℝ → ℝ}
    (hc : IsBoundedLatticeCoeff c₀ cMax c) (i : ℤ) (s : ℝ) :
    Measurable (borCoeff hc i) ∧ |borCoeff hc i s| ≤ cMax :=
  ⟨measurable_const.max (measurable_const.min
    (hc.locallyIntegrable i).aestronglyMeasurable.stronglyMeasurable_mk.measurable), by
    dsimp [borCoeff]
    exact abs_le.mpr ⟨by linarith [hc.pos, hc.le, le_max_left c₀ (min cMax
      ((hc.locallyIntegrable i).aestronglyMeasurable.mk (c i) s))],
      max_le hc.le (min_le_left _ _)⟩⟩

private lemma measurable_borCoeff {c₀ cMax : ℝ} {c : ℤ → ℝ → ℝ}
    (hc : IsBoundedLatticeCoeff c₀ cMax c) (i : ℤ) : Measurable (borCoeff hc i) :=
  (borCoeff_helper_bounds hc i 0).1

private lemma abs_borCoeff_le {c₀ cMax : ℝ} {c : ℤ → ℝ → ℝ}
    (hc : IsBoundedLatticeCoeff c₀ cMax c) (i : ℤ) (s : ℝ) : |borCoeff hc i s| ≤ cMax :=
  (borCoeff_helper_bounds hc i s).2

private lemma ae_borCoeff_eq {c₀ cMax : ℝ} {c : ℤ → ℝ → ℝ}
    (hc : IsBoundedLatticeCoeff c₀ cMax c) (i : ℤ) : ∀ᵐ s ∂volume, borCoeff hc i s = c i s := by
  filter_upwards [(hc.locallyIntegrable i).aestronglyMeasurable.ae_eq_mk] with s hs
  rw [borCoeff, ← hs, min_eq_right (hc.le_upper i s), max_eq_right (hc.lower_le i s)]

private lemma siteMul_congr_coeff_local {M : ℝ} (hM : 0 ≤ M) {d₁ d₂ : ℤ → ℝ}
    (hd₁ : ∀ i, |d₁ i| ≤ M) (hd₂ : ∀ i, |d₂ i| ≤ M) (h : ∀ i, d₁ i = d₂ i)
    (u : lp (fun _ : ℤ ↦ ℝ) 2) : siteMul d₁ hM hd₁ u = siteMul d₂ hM hd₂ u := by
  ext i; simp [siteMul_apply, h i]

private lemma measurable_siteMul_comp
    {M : ℝ} (hM : 0 ≤ M) {c : ℤ → ℝ → ℝ} (hc_meas : ∀ i, Measurable (c i))
    (hc_bd : ∀ i s, |c i s| ≤ M)
    {u : ℝ × ProbabilityTheory.ErgodicTemperedWienerPath → lp (fun _ : ℤ ↦ ℝ) 2}
    (hu : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      Measurable u) :
    let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    Measurable (fun p : ℝ × ProbabilityTheory.ErgodicTemperedWienerPath ↦
      siteMul (fun i ↦ c i p.1) hM (fun i ↦ hc_bd i p.1) (u p)) := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have hIcc : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun s ↦ by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
      · exact ⟨s.sup' hs Int.natAbs, fun N hN i hi ↦ Finset.mem_Icc.mpr <| by
          have h1 : i.natAbs ≤ N := (Finset.le_sup' Int.natAbs hi).trans hN; omega⟩
  refine measurable_of_tendsto_metrizable (f := fun N p ↦ ∑ i ∈ Finset.Icc (-(N : ℤ)) N,
      lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 i (c i p.1 * u p i))
    (fun N ↦ Finset.measurable_sum _ fun i _ ↦ (lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2
      i).continuous.measurable.comp (((hc_meas i).comp measurable_fst).mul
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 i).continuous.measurable.comp hu)))
    (tendsto_pi_nhds.mpr fun p ↦ ((lp.hasSum_single (E := fun _ : ℤ ↦ ℝ) (p := 2)
      (by norm_num) (siteMul (fun i ↦ c i p.1) hM (fun i ↦ hc_bd i p.1) (u p))).comp hIcc).congr
      fun N ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp [siteMul_apply, lp.singleContinuousLinearMap_apply])

end BorelCoeffHelpers

section Measurability

variable {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
  (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
  {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
  {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
  (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))

private noncomputable def sldsDriftTruncBor (R : ℝ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
    (v : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  let z := ouShift ω s;
  -siteMul (fun i ↦ borCoeff hν i s) hν.max_pos.le (fun i ↦ abs_borCoeff_le hν i s)
      (discreteLaplacian v) -
    siteMul (fun i ↦ borCoeff hlam i s) hlam.max_pos.le (fun i ↦ abs_borCoeff_le hlam i s) v -
    Real.exp (-z) • nemytskiiLp f hf s (Real.exp z • radialBallClamp R v) +
    Real.exp (-z) • g s + z • v

private lemma ae_sldsDriftTruncBor_eq (R : ℝ) : ∀ᵐ s ∂volume, ∀ ω v,
    sldsDriftTruncBor hν hlam hf g R ω s v = sldsDriftTrunc hν hlam hf g R ω s v := by
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_borCoeff_eq hν i,
    ae_all_iff.mpr fun i ↦ ae_borCoeff_eq hlam i] with s hνs hls ω v
  rw [sldsDriftTruncBor, sldsDriftTrunc_def]
  rw [siteMul_congr_coeff_local hν.max_pos.le _ _ hνs _,
    siteMul_congr_coeff_local hlam.max_pos.le _ _ hls _]

private lemma isCaratheodoryLipschitzOn_sldsDriftTruncBor {R a b : ℝ} (hR : 0 < R)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (sldsDriftTruncBor hν hlam hf g R ω) a b
      (kLip νMax lamMax ζ R ω) := by
  have hCar := isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g hR ω hab
  have hae := ae_sldsDriftTruncBor_eq hν hlam hf g R
  refine ⟨hab, hCar.integrableOn_bound, hCar.ae_nonneg,
    fun x ↦ (hCar.aestronglyMeasurable x).congr
      (by filter_upwards [ae_restrict_of_ae hae] with s hs; exact (hs ω x).symm),
    hCar.integrableOn_zero.congr
      (by filter_upwards [ae_restrict_of_ae hae] with s hs; exact (hs ω 0).symm), ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hCar.ae_lipschitz, hae] with
    s hsl hsb hs_mem u w
  rw [hsb ω u, hsb ω w]; exact hsl hs_mem u w

private lemma measurable_sldsDriftTruncBor_comp
    {R : ℝ} (hR : 0 < R)
    {u : ℝ × ProbabilityTheory.ErgodicTemperedWienerPath → lp (fun _ : ℤ ↦ ℝ) 2}
    (hu : let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
      Measurable u) :
    let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    Measurable (fun p : ℝ × ProbabilityTheory.ErgodicTemperedWienerPath ↦
      sldsDriftTruncBor hν hlam hf g R p.2 p.1 (u p)) := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have hz : Measurable (fun p : ℝ × ProbabilityTheory.ErgodicTemperedWienerPath ↦
      ouShift p.2 p.1) := ProbabilityTheory.measurable_ergodicOuVar.comp
    ProbabilityTheory.measurable_ergodicTemperedWienerShift_uncurry
  have hnu := (measurable_siteMul_comp hν.max_pos.le (measurable_borCoeff hν)
    (abs_borCoeff_le hν) (discreteLaplacian.continuous.measurable.comp hu)).neg
  have hlam_m := measurable_siteMul_comp hlam.max_pos.le (measurable_borCoeff hlam)
    (abs_borCoeff_le hlam) hu
  have hnl : Measurable (fun p : ℝ × ProbabilityTheory.ErgodicTemperedWienerPath ↦
      Real.exp (-ouShift p.2 p.1) •
        nemytskiiLp f hf p.1 (Real.exp (ouShift p.2 p.1) • radialBallClamp R (u p))) :=
    hz.neg.exp.smul ((continuous_nemytskiiLp_uncurry hf).measurable.comp
      (measurable_fst.prodMk (hz.exp.smul ((continuous_radialBallClamp hR).measurable.comp hu))))
  exact (((hnu.sub hlam_m).sub hnl).add
    (hz.neg.exp.smul (g.continuous.measurable.comp measurable_fst))).add (hz.smul hu)

private noncomputable def picardBor (R τ b : ℝ) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    ℕ → ℝ × ProbabilityTheory.ErgodicTemperedWienerPath → lp (fun _ : ℤ ↦ ℝ) 2
  | 0, _ => v_τ
  | m + 1, (s, ω) => v_τ + ∫ r in Set.Ioc τ b, Set.indicator (Set.Ioc τ (min s b))
      (fun r ↦ sldsDriftTruncBor hν hlam hf g R ω r (picardBor R τ b v_τ m (r, ω))) r

private lemma picardBor_eqOn_Icc (R τ b : ℝ) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (m : ℕ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    Set.EqOn (fun s ↦ picardBor hν hlam hf g R τ b v_τ (m + 1) (s, ω)) (fun s ↦ v_τ + ∫ r in τ..s,
      sldsDriftTruncBor hν hlam hf g R ω r (picardBor hν hlam hf g R τ b v_τ m (r, ω)))
      (Set.Icc τ b) := fun s hs ↦ by
  dsimp [picardBor]; rw [min_eq_left hs.2, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hs.2),
    ← intervalIntegral.integral_of_le hs.1]

private lemma continuousOn_picardBor {R τ b : ℝ} (hR : 0 < R) (hτb : τ ≤ b)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (m : ℕ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    ContinuousOn (fun s ↦ picardBor hν hlam hf g R τ b v_τ m (s, ω)) (Set.Icc τ b) := by
  have hCarB := isCaratheodoryLipschitzOn_sldsDriftTruncBor hν hlam hf g hR ω hτb
  induction m with
  | zero => exact continuousOn_const
  | succ m ih =>
    have hc := (intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hτb]; exact hCarB.integrableOn_comp ih)).const_add v_τ
    rw [uIcc_of_le hτb] at hc; exact hc.congr (picardBor_eqOn_Icc hν hlam hf g R τ b v_τ m ω)

private lemma measurable_picardBor
    {R τ b : ℝ} (hR : 0 < R) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (m : ℕ) :
    let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    Measurable (picardBor hν hlam hf g R τ b v_τ m) := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    let S := {p : ℝ × (ℝ × ProbabilityTheory.ErgodicTemperedWienerPath) |
      τ < p.1 ∧ p.1 ≤ min p.2.1 b}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst ((measurable_fst.comp measurable_snd).min measurable_const))
    have hG : StronglyMeasurable (Set.indicator S (fun p ↦ sldsDriftTruncBor hν hlam hf g R p.2.2
        p.1 (picardBor hν hlam hf g R τ b v_τ m (p.1, p.2.2)))) :=
      ((measurable_sldsDriftTruncBor_comp hν hlam hf g hR ih).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).stronglyMeasurable.indicator
          hS
    have heq : picardBor hν hlam hf g R τ b v_τ (m + 1) = fun q ↦ v_τ + ∫ r in Set.Ioc τ b,
        Set.indicator S (fun p ↦ sldsDriftTruncBor hν hlam hf g R p.2.2 p.1
          (picardBor hν hlam hf g R τ b v_τ m (p.1, p.2.2))) (r, q) := by
      ext ⟨s, ω⟩ i; simp [picardBor, S, Set.indicator]
    rw [heq]; exact measurable_const.add
      (hG.integral_prod_left' (μ := volume.restrict (Set.Ioc τ b))).measurable

private lemma tendsto_picardBor_forwardSol {R τ b : ℝ} (hR : 0 < R) (hτb : τ ≤ b)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    Tendsto (fun m : ℕ ↦ picardBor hν hlam hf g R τ b v_τ m (b, ω)) atTop
      (𝓝 ((isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g hR ω hτb).forwardSol v_τ b)) := by
  have hCar := isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g hR ω hτb
  have hCarB := isCaratheodoryLipschitzOn_sldsDriftTruncBor hν hlam hf g hR ω hτb
  let x := hCar.forwardSol v_τ; have hx_cont := hCar.continuousOn_forwardSol v_τ
  have hae := ae_sldsDriftTruncBor_eq hν hlam hf g R
  have hpic_cont (m : ℕ) := continuousOn_picardBor hν hlam hf g hR hτb v_τ m ω
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hpic_cont 0).sub hx_cont)
  let K : ℝ → ℝ := fun r ↦ ∫ u in τ..r, kLip νMax lamMax ζ R ω u
  have hk_cont := continuous_kLip hf νMax lamMax hR ω
  have hK_deriv (r : ℝ) : HasDerivAt K (kLip νMax lamMax ζ R ω r) r :=
    intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable τ r)
      (hk_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hk_cont.continuousAt
  have hK_cont : Continuous K := continuous_iff_continuousAt.mpr fun r ↦ (hK_deriv r).continuousAt
  have hind : ∀ (m : ℕ), ∀ s ∈ Set.Icc τ b, ‖picardBor hν hlam hf g R τ b v_τ m (s, ω) - x s‖ ≤
      M₀ * (K s) ^ m / (Nat.factorial m : ℝ) := by
    intro m; induction m with
    | zero => intro s hs; simpa using hM₀ s hs
    | succ m ih =>
      intro s hs
      have hp_eq := picardBor_eqOn_Icc hν hlam hf g R τ b v_τ m ω hs; dsimp only at hp_eq
      have hx_eq : x s = v_τ + ∫ r in τ..s, sldsDriftTrunc hν hlam hf g R ω r (x r) := by
        simpa only [hCar.forwardSol_initial] using hCar.forwardSol_eq_add_intervalIntegral v_τ s hs
      have hp_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((hCarB.integrableOn_comp (hpic_cont m)).mono_set (Set.Icc_subset_Icc_right hs.2))
      have hx_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((hCar.integrableOn_comp hx_cont).mono_set (Set.Icc_subset_Icc_right hs.2))
      have hdiff_eq : picardBor hν hlam hf g R τ b v_τ (m + 1) (s, ω) - x s =
          ∫ r in τ..s, (sldsDriftTruncBor hν hlam hf g R ω r (picardBor hν hlam hf g R τ b v_τ m
            (r, ω)) - sldsDriftTrunc hν hlam hf g R ω r (x r)) := by
        rw [hp_eq, hx_eq, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hp_int hx_int]
      have h_ae_bd : ∀ᵐ r, r ∈ Set.Ioc τ s → ‖sldsDriftTruncBor hν hlam hf g R ω r
          (picardBor hν hlam hf g R τ b v_τ m (r, ω)) - sldsDriftTrunc hν hlam hf g R ω r (x r)‖ ≤
          kLip νMax lamMax ζ R ω r * (M₀ * (K r) ^ m / (Nat.factorial m : ℝ)) := by
        filter_upwards [hae] with r hr_ae hr_Ioc; rw [hr_ae ω _]
        exact (norm_sldsDriftTrunc_sub_le hν hlam hf g hR ω r _ _).trans
          (mul_le_mul_of_nonneg_left (ih r ⟨hr_Ioc.1.le, hr_Ioc.2.trans hs.2⟩)
            (kLip_nonneg hν hlam hf hR ω r))
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hs.1 h_ae_bd
        ((hk_cont.mul ((continuous_const.mul (hK_cont.pow m)).div_const _)).intervalIntegrable τ s)
      have h_ftc : (∫ r in τ..s, kLip νMax lamMax ζ R ω r *
          (M₀ * (K r) ^ m / (Nat.factorial m : ℝ))) =
          M₀ * (K s) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
        rw [show (fun r ↦ kLip νMax lamMax ζ R ω r * (M₀ * (K r) ^ m / (Nat.factorial m : ℝ))) =
            fun r ↦ (M₀ / (Nat.factorial m : ℝ)) * (kLip νMax lamMax ζ R ω r * (K r) ^ m) by
              ext r; ring, intervalIntegral.integral_const_mul]
        have hprim : ∀ r ∈ Set.uIcc τ s, HasDerivAt (fun u ↦ (K u) ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
            (kLip νMax lamMax ζ R ω r * (K r) ^ m) r := fun r _ ↦
          (((hK_deriv r).pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ)).congr_deriv (by
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            push_cast; field_simp [hm1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim ((hk_cont.mul
            (hK_cont.pow m)).intervalIntegrable τ s), show K τ = 0 from
            intervalIntegral.integral_same, zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero,
          Nat.factorial_succ]
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        push_cast; field_simp [hm1, hfac]
      exact hdiff_eq ▸ hnorm_le.trans_eq h_ftc
  have hlim : Tendsto (fun m : ℕ ↦ M₀ * ((K b) ^ m / (Nat.factorial m : ℝ))) atTop (𝓝 (M₀ * 0)) :=
    tendsto_const_nhds.mul (Real.summable_pow_div_factorial (K b)).tendsto_atTop_zero
  rw [mul_zero] at hlim; rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ (hind m b ⟨hτb, le_rfl⟩).trans_eq (by ring))
    hlim

/-- Borel measurability of `ω ↦ mildSol hν hlam hf τ ω v_τ g t` on `ErgodicTemperedWienerPath`. -/
theorem measurable_mildSol_omega
    (τ : ℝ) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℝ) :
    let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    Measurable (fun ω ↦ mildSol hν hlam hf τ ω v_τ g t) := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  rcases le_or_gt τ t with hτt | htτ
  · refine measurable_of_tendsto_metrizable (f := fun n : ℕ ↦ fun ω ↦
        (isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g
          (by positivity : (0 : ℝ) < (n : ℝ) + 1) ω hτt).forwardSol v_τ t)
      (fun n ↦ measurable_of_tendsto_metrizable (fun m ↦ (measurable_picardBor hν hlam hf g
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) v_τ m).comp (measurable_const.prodMk measurable_id))
        (tendsto_pi_nhds.mpr (tendsto_picardBor_forwardSol hν hlam hf g
          (by positivity : (0 : ℝ) < (n : ℝ) + 1) hτt v_τ)))
      (tendsto_pi_nhds.mpr fun ω ↦ tendsto_atTop_of_eventually_const
        (i₀ := ⌈aprioriRadius νMax β ω τ t ‖v_τ‖ ‖g‖⌉₊) fun n hn ↦ ?_)
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hCar := isCaratheodoryLipschitzOn_sldsDriftTrunc hν hlam hf g hR ω hτt
    have hsol := isMildSolutionOn_mildSol hν hlam hf g ω τ t v_τ
    exact (hCar.eqOn_forwardSol_of_eq_add_intervalIntegral hsol.1
      (eq_add_intervalIntegral_sldsDriftTrunc hν hlam hf g hR ω hsol fun s hs ↦
        (norm_mildSol_le_aprioriRadius hν hlam hf g ω hτt v_τ hs).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast hn.trans (Nat.le_succ n))))
      ⟨hτt, le_rfl⟩).symm
  · have heq : (fun ω ↦ mildSol hν hlam hf τ ω v_τ g t) = fun _ ↦ v_τ := by
      ext ω i; rw [mildSol_of_lt hν hlam hf g τ ω v_τ htτ]
    rw [heq]; exact measurable_const

end Measurability

/-! ### 2. Cocycle Generation and Inverse OU Transformation -/

section CocycleAndProposition

variable {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
  (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
  {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
  {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
  (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))

/-- Random dynamical system cocycle
`Φ(t, τ, ω, v_τ) = v(t + τ, τ; θ_{-τ} ω, v_τ, g)` generated by the mild solution `mildSol`. -/
@[expose] noncomputable def sldsCocycle (t : ℝ≥0) (τ : ℝ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  mildSol hν hlam hf τ (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) v_τ g ((t : ℝ) + τ)

/-- Definitional expansion of `Papers.arxiv_1404_0488.sldsCocycle`. -/
theorem sldsCocycle_def (t : ℝ≥0) (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) : sldsCocycle hν hlam hf g t τ ω v_τ =
      mildSol hν hlam hf τ (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) v_τ g
        ((t : ℝ) + τ) := rfl

/-- Evaluation alias for `Papers.arxiv_1404_0488.sldsCocycle`. -/
@[simp, grind =]
theorem sldsCocycle_apply (t : ℝ≥0) (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) : sldsCocycle hν hlam hf g t τ ω v_τ =
      mildSol hν hlam hf τ (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) v_τ g
        ((t : ℝ) + τ) := rfl

/-- Joint Borel measurability of `(t, ω, v_τ) ↦ sldsCocycle ... t τ ω v_τ`. -/
theorem measurable_mildSol_cocycle_args (τ : ℝ) :
    let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    Measurable (fun p : ℝ≥0 × ProbabilityTheory.ErgodicTemperedWienerPath ×
      lp (fun _ : ℤ ↦ ℝ) 2 ↦ sldsCocycle hν hlam hf g p.1 τ p.2.1 p.2.2) := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  have : BorelSpace (lp (fun _ : ℤ ↦ ℝ) 2) := ⟨rfl⟩
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  exact (measurable_uncurry_of_continuous_of_measurable
    (u := fun (q : ℝ≥0 × lp (fun _ : ℤ ↦ ℝ) 2) ω ↦ sldsCocycle hν hlam hf g q.1 τ ω q.2)
    (fun ω ↦ continuous_mildSol_time_init hν hlam hf τ
      (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) g)
    fun q ↦ (measurable_mildSol_omega hν hlam hf g τ q.2 ((q.1 : ℝ) + τ)).comp
      (ProbabilityTheory.measurable_ergodicTemperedWienerShift (-τ))).comp
    ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd))

/-- The mild solution map `sldsCocycle` forms a two-parametric continuous cocycle on `ℓ²(ℤ, ℝ)`
over the deterministic shift flow `detShift` and the ergodic Wiener shift
`ProbabilityTheory.ergodicTemperedWienerShift`. -/
theorem isContinuousCocycle_sldsCocycle :
    (let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    Dynamics.IsContinuousCocycle detShift ProbabilityTheory.ergodicTemperedWienerShift
      (sldsCocycle hν hlam hf g)) := by
  let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
  refine ⟨measurable_mildSol_cocycle_args hν hlam hf g, fun τ ω v_τ ↦ ?_,
    fun t s τ ω v_τ ↦ ?_, fun t τ ω ↦ ?_⟩
  · simp [sldsCocycle_apply]
  · let τ' : ℝ := detShift (s : ℝ) τ
    let ω' := ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω
    let v₁ := sldsCocycle hν hlam hf g s τ ω v_τ
    have hτ'_eq : τ' = (s : ℝ) + τ := add_comm τ (s : ℝ)
    have hτ_le_τ' : τ ≤ τ' := by rw [hτ'_eq]; linarith [s.coe_nonneg]
    have hω_shift : ProbabilityTheory.ergodicTemperedWienerShift (-τ')
        (ProbabilityTheory.ergodicTemperedWienerShift (s : ℝ) ω) = ω' := by
      dsimp [ω']; rw [← ProbabilityTheory.ergodicTemperedWienerShift_add]; congr 1
      rw [hτ'_eq]; ring
    let w : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 := mildSol hν hlam hf τ ω' v_τ g
    let b : ℝ := (t : ℝ) + τ'
    have hτ'_le_b : τ' ≤ b := by dsimp [b]; linarith [t.coe_nonneg]
    have hsol_w : IsMildSolutionOn hν hlam hf g ω' τ' b v₁ w := by
      have hw_global := isGlobalMildSolution_mildSol hν hlam hf g ω' τ v_τ
      have hw_int := integrableOn_sldsDrift_of_continuousOn hν hlam hf g ω'
        (hw_global.1.mono (Set.Icc_subset_Ici_self : Set.Icc τ b ⊆ Set.Ici τ))
      refine ⟨hw_global.1.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hτ_le_τ')),
        fun r hr ↦ ?_⟩
      dsimp [w]; rw [hw_global.2 r (hτ_le_τ'.trans hr.1)]
      change _ = v₁ + ∫ q in τ'..r, sldsDrift hν hlam hf g ω' q (w q)
      rw [show v₁ = v_τ + ∫ q in τ..τ', sldsDrift hν hlam hf g ω' q (w q) by
          dsimp [v₁, sldsCocycle, w, ω']; rw [← hτ'_eq]; exact hw_global.2 τ' hτ_le_τ',
        add_assoc, intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ_le_τ').mpr
            (hw_int.mono_set (Set.Icc_subset_Icc_right hτ'_le_b)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            (hw_int.mono_set (Set.Icc_subset_Icc hτ_le_τ' hr.2)))]
    have heq := eqOn_mildSol_of_isMildSolutionOn hν hlam hf g hsol_w ⟨hτ'_le_b, le_rfl⟩
    change w (((t + s : ℝ≥0) : ℝ) + τ) = mildSol hν hlam hf τ'
      (ProbabilityTheory.ergodicTemperedWienerShift (-τ')
        (ProbabilityTheory.ergodicTemperedWienerShift (s : ℝ) ω)) v₁ g ((t : ℝ) + τ')
    rw [show ((t + s : ℝ≥0) : ℝ) + τ = b by simp [b, hτ'_eq]; ring, hω_shift]; exact heq
  · exact continuous_mildSol_init hν hlam hf τ
      (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) g ((t : ℝ) + τ)

/-- Inverse Ornstein–Uhlenbeck state trajectory `u(t, τ; ω, u_τ, g) = exp(z(θ_t ω)) • v(t)`
corresponding to initial data `u_τ` at time `τ` (with `v_τ = exp(-z(θ_τ ω)) • u_τ`). -/
@[expose] noncomputable def sldsOrigSol (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (u_τ : lp (fun _ : ℤ ↦ ℝ) 2) (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (t : ℝ) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  Real.exp (ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift t ω)) •
    mildSol hν hlam hf τ ω (Real.exp (-ProbabilityTheory.ergodicOuVar
      (ProbabilityTheory.ergodicTemperedWienerShift τ ω)) • u_τ) g t

/-- Definitional expansion of `Papers.arxiv_1404_0488.sldsOrigSol`. -/
theorem sldsOrigSol_def (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (u_τ : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℝ) : sldsOrigSol hν hlam hf τ ω u_τ g t =
      Real.exp (ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift t ω)) •
        mildSol hν hlam hf τ ω (Real.exp (-ProbabilityTheory.ergodicOuVar
          (ProbabilityTheory.ergodicTemperedWienerShift τ ω)) • u_τ) g t := rfl

/-- Initial condition `sldsOrigSol ... τ ω u_τ g τ = u_τ`. -/
@[simp, grind =]
theorem sldsOrigSol_initial (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
    (u_τ : lp (fun _ : ℤ ↦ ℝ) 2) : sldsOrigSol hν hlam hf τ ω u_τ g τ = u_τ := by
  rw [sldsOrigSol_def, mildSol_initial, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_smul]

/-- Ornstein–Uhlenbeck conjugation relating `sldsOrigSol` and `mildSol`. -/
theorem exp_neg_ouVar_smul_sldsOrigSol_eq_mildSol (τ : ℝ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (u_τ : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℝ) :
    Real.exp (-ProbabilityTheory.ergodicOuVar
        (ProbabilityTheory.ergodicTemperedWienerShift t ω)) •
        sldsOrigSol hν hlam hf τ ω u_τ g t = mildSol hν hlam hf τ ω (Real.exp
        (-ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift τ ω)) •
        u_τ) g t := by
  rw [sldsOrigSol_def, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- Ornstein–Uhlenbeck cocycle conjugation along the shifted path `θ_{-τ} ω`:
`Φ(t, τ, ω, exp(-z(ω)) • u_τ) = exp(-z(θ_t ω)) • u(t + τ, τ; θ_{-τ} ω, u_τ, g)`. -/
theorem exp_neg_ouVar_smul_sldsOrigSol_eq_sldsCocycle (t : ℝ≥0) (τ : ℝ)
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (u_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    Real.exp (-ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift
      (t : ℝ) ω)) • sldsOrigSol hν hlam hf τ (ProbabilityTheory.ergodicTemperedWienerShift
      (-τ) ω) u_τ g ((t : ℝ) + τ) = sldsCocycle hν hlam hf g t τ ω (Real.exp
      (-ProbabilityTheory.ergodicOuVar ω) • u_τ) := by
  rw [sldsOrigSol_def, show ProbabilityTheory.ergodicTemperedWienerShift ((t : ℝ) + τ)
      (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) =
      ProbabilityTheory.ergodicTemperedWienerShift (t : ℝ) ω by
      rw [← ProbabilityTheory.ergodicTemperedWienerShift_add, show -τ + ((t : ℝ) + τ) = t by ring],
    show ProbabilityTheory.ergodicTemperedWienerShift τ
      (ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω) = ω by
      rw [← ProbabilityTheory.ergodicTemperedWienerShift_add, neg_add_cancel,
        ProbabilityTheory.ergodicTemperedWienerShift_zero],
    smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, sldsCocycle_def]

/-- **Proposition 5.1** (`Noncompact_DCDS_arXiv_.tex:L901-921`): global existence, uniqueness,
continuous dependence, Borel measurability, continuous cocycle generation, and Ornstein–Uhlenbeck
conjugation for the transformed stochastic lattice system under the standing lattice, dissipation,
and bounded-forcing assumptions. -/
theorem proposition_mild_solution_and_cocycle :
    (let _ : MeasurableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := borel (lp (fun _ : ℤ ↦ ℝ) 2)
    (∀ (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2),
      IsGlobalMildSolution hν hlam hf g ω τ v_τ (mildSol hν hlam hf τ ω v_τ g) ∧
        mildSol hν hlam hf τ ω v_τ g τ = v_τ ∧ (∀ {T : ℝ}, 0 < T → IsCoordMildSolutionOn hν hlam
          hf g ω τ (τ + T) v_τ (mildSol hν hlam hf τ ω v_τ g) ∧ ∀ v', IsCoordMildSolutionOn hν
          hlam hf g ω τ (τ + T) v_τ v' → Set.EqOn v' (mildSol hν hlam hf τ ω v_τ g) (Set.Icc τ
          (τ + T))) ∧ (∀ v', IsGlobalMildSolution hν hlam hf g ω τ v_τ v' →
          Set.EqOn v' (mildSol hν hlam hf τ ω v_τ g) (Set.Ici τ))) ∧
      (∀ (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (t : ℝ), Continuous (fun p :
        lp (fun _ : ℤ ↦ ℝ) 2 × BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2) ↦
        mildSol hν hlam hf τ ω p.1 p.2 t)) ∧
      (∀ (τ : ℝ) (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℝ), Measurable (fun ω ↦
        mildSol hν hlam hf τ ω v_τ g t)) ∧ Dynamics.IsContinuousCocycle detShift
        ProbabilityTheory.ergodicTemperedWienerShift (sldsCocycle hν hlam hf g) ∧
      (∀ (t : ℝ≥0) (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath)
        (u_τ : lp (fun _ : ℤ ↦ ℝ) 2), sldsCocycle hν hlam hf g t τ ω
          (Real.exp (-ProbabilityTheory.ergodicOuVar ω) • u_τ) = Real.exp
          (-ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift
            (t : ℝ) ω)) • sldsOrigSol hν hlam hf τ (ProbabilityTheory.ergodicTemperedWienerShift
            (-τ) ω) u_τ g ((t : ℝ) + τ))) :=
  ⟨fun τ ω v_τ ↦ ⟨isGlobalMildSolution_mildSol hν hlam hf g ω τ v_τ, mildSol_initial hν hlam hf
      g τ ω v_τ, fun {T} _ ↦ ⟨isCoordMildSolutionOn_mildSol hν hlam hf g ω τ (τ + T) v_τ,
      fun _ hv' ↦ eqOn_mildSol_of_isMildSolutionOn hν hlam hf g
        ((isCoordMildSolutionOn_iff_isMildSolutionOn hν hlam hf g ω τ (τ + T) v_τ _).mp hv')⟩,
      fun _ hv' ↦ eqOn_mildSol_of_isGlobalMildSolution hν hlam hf g hv'⟩,
    fun τ ω t ↦ continuous_mildSol_init_forcing hν hlam hf τ ω t, fun τ v_τ t ↦
      measurable_mildSol_omega hν hlam hf g τ v_τ t, isContinuousCocycle_sldsCocycle hν hlam hf g,
    fun t τ ω u_τ ↦ (exp_neg_ouVar_smul_sldsOrigSol_eq_sldsCocycle hν hlam hf g t τ ω u_τ).symm⟩

end CocycleAndProposition

end Papers.arxiv_1404_0488
