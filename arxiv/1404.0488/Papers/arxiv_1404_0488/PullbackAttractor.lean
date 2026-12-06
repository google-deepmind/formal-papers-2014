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

public import Papers.arxiv_1404_0488.MildSolution
public import Papers.arxiv_1404_0488.LatticeCocycle
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pullback Absorbing Set for Non-Autonomous SLDS in $\ell^2(\mathbb{Z})$

Formalizes Section 5.3 (`Existence of a Pullback Absorbing Set`, Lemma 5.2, Eqs. `(5.24)`–`(5.25)`)
of Gu and Li (`arXiv:1404.0488v1`), constructing the closed Borel-measurable tempered ball family
$\mathcal{K}(\tau, \omega) = \overline{B_{\ell^2}(0, R(\omega))}$ both under the source margin
$\tilde{\lambda} = \lambda_0 - \beta - 2 / \sqrt{\pi} > 0$ and sharply for all
$\lambda_0 > 0, \beta \ge 0$ (`lemma_pullback_absorbing_set_sharp`), as well as the
sitewise-diffusivity counterpart under $\lambda_0 - 8\nu^0 - \beta - 2 / \sqrt{\pi} > 0$.

## Main declarations

- **Absorbing ball & measurability**: `absorbingRadiusSq`, `absorbingRadius`, `absorbingSet`,
  `absorbingRadius_def`, `absorbingSet_apply`, `one_le_absorbingRadiusSq`, `absorbingRadius_pos`,
  `measurable_absorbingRadius`, `isNullMeasurableRandomSet_absorbingSet`,
  `tendsto_exp_neg_mul_absorbingRadius_sq`, `absorbingSet_mem_temperedUniverse`.
- **Integrating-factor Grönwall estimate & absorption lemmas**:
  `integrating_factor_gronwall_bound`, `two_mul_inner_sldsDrift_le_uniform_sharp`,
  `two_mul_inner_sldsDrift_le_uniform`, `lemma_pullback_absorbing_set`,
  `lemma_pullback_absorbing_set_sharp`, `lemma_pullback_absorbing_set_sitewise`.

## Source correspondence

- **Section 5.3 (Lemma 5.2, Eqs. `(5.24)`–`(5.25)`)**: `absorbingRadiusSq`, `absorbingRadius`,
  `absorbingSet`, `lemma_pullback_absorbing_set`, `lemma_pullback_absorbing_set_sharp`.
- **Formalization note**: Equations `(5.4)`, `(5.9)`, and `(5.11)` treat $\nu(t)$ as spatially
  uniform ($\nu_i(t) = \nu(t)$), yielding $\langle \nu(t)Av, v\rangle \ge 0$. Combining the
  $(\mathbf{A2})$ coercivity bound $x f_i(x, t) \ge -\alpha_i^2(t)$ with the Cesàro limit
  $\lim_{t \to -\infty} \frac{1}{t}\int_0^t z(\theta_s\omega)\,ds = 0$ yields pullback absorption
  for `absorbingSet lam₀ lam₀ α g` for all $\lambda_0 > 0$ and $\beta \ge 0$
  (`lemma_pullback_absorbing_set_sharp`), while `lemma_pullback_absorbing_set` retains Lemma 5.2's
  explicit `absorbingSet lam₀ (lam₀ - β) α g` under $\lambda_0 - \beta - 2/\sqrt{\pi} > 0$. For
  general site-dependent diffusivity $\nu_i(t) \in [\nu_0, \nu^0]$,
  `lemma_pullback_absorbing_set_sitewise` establishes absorption under
  $\lambda_0 - 8\nu^0 - \beta - 2 / \sqrt{\pi} > 0$.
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

private lemma summable_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) : Summable fun i : ℤ ↦ (u i) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.2

private lemma norm_sq_eq_tsum_sq_of_lp (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖u‖ ^ 2 = ∑' i : ℤ, (u i) ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u

private lemma abs_apply_le_norm (u : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) : |u i| ≤ ‖u‖ :=
  lp.norm_apply_le_norm (by norm_num) u i

/-! ### 1. Pullback Absorbing Set (Section 5.3) -/

section AbsorbingSet

/-- Squared absorbing radius `R²(ω)` in Eq. `(5.24)` with effective damping rate `lamEff > 0`. -/
@[expose] noncomputable def absorbingRadiusSq (lam₀ lamEff : ℝ)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) : ℝ :=
  1 + (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) *
    ∫ s in Set.Iic (0 : ℝ),
      Real.exp (lamEff * s -
        2 * ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω) +
        2 * ∫ r in s..0,
          ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift r ω))

/-- Pullback absorbing ball radius `R(ω) = √(R²(ω))`. -/
@[expose] noncomputable def absorbingRadius (lam₀ lamEff : ℝ)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) : ℝ :=
  Real.sqrt (absorbingRadiusSq lam₀ lamEff α g ω)

/-- Closed ball family `𝒦(τ, ω) = Metric.closedBall 0 (R(ω))` in Eq. `(5.25)`. -/
@[expose] noncomputable def absorbingSet (lam₀ lamEff : ℝ)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (_τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    Set (lp (fun _ : ℤ ↦ ℝ) 2) :=
  Metric.closedBall 0 (absorbingRadius lam₀ lamEff α g ω)

theorem absorbingRadius_def (lam₀ lamEff : ℝ)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    absorbingRadius lam₀ lamEff α g ω =
      Real.sqrt (1 + (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) *
        ∫ s in Set.Iic (0 : ℝ),
          Real.exp (lamEff * s -
            2 * ProbabilityTheory.ergodicOuVar
              (ProbabilityTheory.ergodicTemperedWienerShift s ω) +
            2 * ∫ r in s..0,
              ProbabilityTheory.ergodicOuVar
                (ProbabilityTheory.ergodicTemperedWienerShift r ω))) := rfl

@[simp, grind =]
theorem absorbingSet_apply (lam₀ lamEff : ℝ)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    absorbingSet lam₀ lamEff α g τ ω =
      Metric.closedBall 0 (absorbingRadius lam₀ lamEff α g ω) := rfl

theorem one_le_absorbingRadiusSq {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (lamEff : ℝ)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    1 ≤ absorbingRadiusSq lam₀ lamEff α g ω := by
  have hc : 0 ≤ 2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀ := by positivity
  have hint : 0 ≤ ∫ s in Set.Iic (0 : ℝ),
      Real.exp (lamEff * s -
        2 * ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift s ω) +
        2 * ∫ r in s..0,
          ProbabilityTheory.ergodicOuVar (ProbabilityTheory.ergodicTemperedWienerShift r ω)) :=
    setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le
  change 1 ≤ 1 + (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * _
  linarith [mul_nonneg hc hint]

theorem absorbingRadius_pos {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (lamEff : ℝ)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) :
    0 < absorbingRadius lam₀ lamEff α g ω :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_absorbingRadiusSq hlam₀ lamEff α g ω))

private lemma ouShift_langevin_exponent (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) :
    -2 * ouShift ω s + 2 * ∫ r in s..0, ouShift ω r =
      -2 * ProbabilityTheory.ergodicOuVar ω - 2 * ω s := by
  have hlang := ProbabilityTheory.ergodicOuVar_shift_sub_add_integral s ω
  have hsym : (∫ r in s..0, ouShift ω r) = -(∫ r in (0 : ℝ)..s, ouShift ω r) :=
    intervalIntegral.integral_symm 0 s
  dsimp [ouShift] at hlang hsym ⊢
  linarith

private lemma continuous_trunc_exp_path {lamEff : ℝ} (hlam : 0 < lamEff) (n : ℕ) :
    Continuous (fun f : C(ℝ, ℝ) ↦ ∫ s in (-(n : ℝ))..0, Real.exp (lamEff * s - 2 * f s)) := by
  rw [continuous_iff_continuousAt]; intro f₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := SupSet.sSup ((fun s : ℝ ↦ |f₀ s|) '' Set.Icc (-(n : ℝ)) 0) + 1
  have hM_ge : ∀ s ∈ Set.Icc (-(n : ℝ)) 0, |f₀ s| + 1 ≤ M := fun s hs ↦
    add_le_add_left (le_csSup (isCompact_Icc.bddAbove_image
      (map_continuous f₀).abs.continuousOn) (mem_image_of_mem (fun x ↦ |f₀ x|) hs)) 1
  have hM_pos : 0 < M := by
    have h0 := hM_ge 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg n), le_rfl⟩
    linarith [abs_nonneg (f₀ 0)]
  let B : ℝ := lamEff * (n : ℝ) + 2 * M
  have hB_pos : 0 < B := by positivity
  let C : ℝ := 2 * Real.exp B * ((n : ℝ) + 1)
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min (1 / 2) (ε / C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hC_pos)
  have hU : TendstoUniformlyOn (fun (f : C(ℝ, ℝ)) (x : ℝ) ↦ f x) f₀ (𝓝 f₀)
      (Set.Icc (-(n : ℝ)) 0) :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp tendsto_id)
      (Set.Icc (-(n : ℝ)) 0) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hδ] with f hf
  have hc_f : Continuous (fun s : ℝ ↦ Real.exp (lamEff * s - 2 * f s)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (map_continuous f)))
  have hc_f₀ : Continuous (fun s : ℝ ↦ Real.exp (lamEff * s - 2 * f₀ s)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (map_continuous f₀)))
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hc_f.intervalIntegrable _ _)
    (hc_f₀.intervalIntegrable _ _)]
  have hnorm : ‖∫ s in (-(n : ℝ))..0,
      (Real.exp (lamEff * s - 2 * f s) - Real.exp (lamEff * s - 2 * f₀ s))‖ ≤
      (2 * Real.exp B * δ) * |0 - (-(n : ℝ))| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le (by linarith : -(n : ℝ) ≤ 0)] at hs
    have hs_mem : s ∈ Set.Icc (-(n : ℝ)) 0 := Set.Ioc_subset_Icc_self hs
    have hdist : |f s - f₀ s| < δ := by
      simpa only [Real.dist_eq, abs_sub_comm] using hf s hs_mem
    have h_abs_f : |f s| ≤ M := by
      have htri : |f s| ≤ |f s - f₀ s| + |f₀ s| := by
        simpa only [sub_add_cancel] using abs_add_le (f s - f₀ s) (f₀ s)
      linarith [hM_ge s hs_mem, hdist.trans_le (min_le_left _ _)]
    have h_abs_f₀ : |f₀ s| ≤ M := by linarith [hM_ge s hs_mem]
    have hls_lo : -(lamEff * (n : ℝ)) ≤ lamEff * s := by nlinarith [hs_mem.1]
    have hls_hi : lamEff * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.le hs_mem.2
    have ha_mem : lamEff * s - 2 * f s ∈ Set.Icc (-B) B := Set.mem_Icc.mpr
      ⟨by dsimp [B]; linarith [(abs_le.mp h_abs_f).2],
       by dsimp [B]; linarith [(abs_le.mp h_abs_f).1]⟩
    have hb_mem : lamEff * s - 2 * f₀ s ∈ Set.Icc (-B) B := Set.mem_Icc.mpr
      ⟨by dsimp [B]; linarith [(abs_le.mp h_abs_f₀).2],
       by dsimp [B]; linarith [(abs_le.mp h_abs_f₀).1]⟩
    have hlip : |Real.exp (lamEff * s - 2 * f s) - Real.exp (lamEff * s - 2 * f₀ s)| ≤
        Real.exp B * |(lamEff * s - 2 * f s) - (lamEff * s - 2 * f₀ s)| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc (-B) B).norm_image_sub_le_of_norm_deriv_le
          (fun x _ ↦ (Real.hasDerivAt_exp x).differentiableAt)
          (fun x hx ↦ by
            rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos x)]
            exact Real.exp_le_exp.mpr hx.2)
          hb_mem ha_mem
    rw [Real.norm_eq_abs]; refine hlip.trans ?_
    have hsub_eq : |(lamEff * s - 2 * f s) - (lamEff * s - 2 * f₀ s)| = 2 * |f s - f₀ s| := by
      rw [show (lamEff * s - 2 * f s) - (lamEff * s - 2 * f₀ s) = -2 * (f s - f₀ s) by ring,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hsub_eq]; nlinarith [Real.exp_pos B]
  have hlen : |0 - (-(n : ℝ))| = (n : ℝ) := by
    rw [sub_neg_eq_add, zero_add, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [Real.norm_eq_abs, hlen] at hnorm
  have hlt : (2 * Real.exp B * δ) * (n : ℝ) < ε := calc
    (2 * Real.exp B * δ) * (n : ℝ) < C * δ := by
      dsimp [C]; nlinarith [Real.exp_pos B]
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  exact hnorm.trans_lt hlt

private lemma measurable_ou_tail_integral {lamEff : ℝ} (hlam : 0 < lamEff) :
    Measurable (fun ω : ProbabilityTheory.ErgodicTemperedWienerPath ↦
      ∫ s in Set.Iic (0 : ℝ),
        Real.exp (lamEff * s -
          2 * ProbabilityTheory.ergodicOuVar
            (ProbabilityTheory.ergodicTemperedWienerShift s ω) +
          2 * ∫ r in s..0,
            ProbabilityTheory.ergodicOuVar
              (ProbabilityTheory.ergodicTemperedWienerShift r ω))) := by
  have h_eq : (fun ω : ProbabilityTheory.ErgodicTemperedWienerPath ↦
      ∫ s in Set.Iic (0 : ℝ),
        Real.exp (lamEff * s -
          2 * ProbabilityTheory.ergodicOuVar
            (ProbabilityTheory.ergodicTemperedWienerShift s ω) +
          2 * ∫ r in s..0,
            ProbabilityTheory.ergodicOuVar
              (ProbabilityTheory.ergodicTemperedWienerShift r ω))) =
      fun ω ↦ Real.exp (-2 * ProbabilityTheory.ergodicOuVar ω) *
        ∫ s in Set.Iic (0 : ℝ), Real.exp (lamEff * s - 2 * ω s) := by
    ext ω
    have hfun : (fun s : ℝ ↦
        Real.exp (lamEff * s - 2 * ouShift ω s + 2 * ∫ r in s..0, ouShift ω r)) =
        fun s : ℝ ↦ Real.exp (-2 * ProbabilityTheory.ergodicOuVar ω) *
          Real.exp (lamEff * s - 2 * ω s) := by
      ext s
      rw [show lamEff * s - 2 * ouShift ω s + 2 * ∫ r in s..0, ouShift ω r =
          -2 * ProbabilityTheory.ergodicOuVar ω + (lamEff * s - 2 * ω s) by
        linarith [ouShift_langevin_exponent ω s], Real.exp_add]
    change ∫ s in Set.Iic (0 : ℝ),
      Real.exp (lamEff * s - 2 * ouShift ω s + 2 * ∫ r in s..0, ouShift ω r) = _
    rw [hfun, integral_const_mul]
  rw [h_eq]
  refine (Real.measurable_exp.comp
    (measurable_const.mul ProbabilityTheory.measurable_ergodicOuVar)).mul ?_
  let F : ℕ → ProbabilityTheory.ErgodicTemperedWienerPath → ℝ := fun n ω ↦
    ∫ s in (-(n : ℝ))..0, Real.exp (lamEff * s - 2 * ω s)
  have hF_meas (n : ℕ) : Measurable (F n) :=
    ((continuous_trunc_exp_path hlam n).comp
      (ProbabilityTheory.TwoSidedWienerPath.continuous_toContinuousMap.comp
        (continuous_induced_dom.comp
          ProbabilityTheory.ErgodicTemperedWienerPath.continuous_val))).measurable
  refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hint_full : IntegrableOn (fun s : ℝ ↦
      Real.exp (lamEff * s - 2 * ouShift ω s + 2 * ∫ r in s..0, ouShift ω r))
      (Set.Iic (0 : ℝ)) volume := by
    simpa only [sub_eq_add_neg, neg_mul] using
      ProbabilityTheory.integrableOn_exp_add_ergodicOuVar_Iic ω hlam (-2) 2 0
  have hint_path : IntegrableOn (fun s : ℝ ↦ Real.exp (lamEff * s - 2 * ω s))
      (Set.Iic (0 : ℝ)) volume := by
    have hconst : IntegrableOn (fun s : ℝ ↦ Real.exp (2 * ProbabilityTheory.ergodicOuVar ω) *
        Real.exp (lamEff * s - 2 * ouShift ω s + 2 * ∫ r in s..0, ouShift ω r))
        (Set.Iic (0 : ℝ)) volume := hint_full.const_mul _
    refine hconst.congr_fun (fun s _ ↦ ?_) measurableSet_Iic
    dsimp only; rw [← Real.exp_add]; congr 1; linarith [ouShift_langevin_exponent ω s]
  have h_lim := MeasureTheory.intervalIntegral_tendsto_integral_Iic hint_path
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) (b := (0 : ℝ))
  exact h_lim

/-- Borel measurability of `absorbingRadius` on `ErgodicTemperedWienerPath`. -/
theorem measurable_absorbingRadius {lam₀ lamEff : ℝ} (hlam : 0 < lamEff)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) :
    Measurable (absorbingRadius lam₀ lamEff α g) := by
  change Measurable fun ω ↦ Real.sqrt (1 + (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * _)
  exact (measurable_const.add (measurable_const.mul (measurable_ou_tail_integral hlam))).sqrt

private lemma infDist_closedBall_zero_lp {R : ℝ} (hR : 0 ≤ R) (x : lp (fun _ : ℤ ↦ ℝ) 2) :
    Metric.infDist x (Metric.closedBall 0 R) = max (‖x‖ - R) 0 := by
  have hne : (Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR⟩
  refine le_antisymm ?_ ?_
  · rcases le_or_gt ‖x‖ R with hxR | hRx
    · have hmem : x ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) R := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hxR
      rw [Metric.infDist_zero_of_mem hmem, max_eq_right (by linarith)]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hRx
      let y : lp (fun _ : ℤ ↦ ℝ) 2 := (R / ‖x‖) • x
      have hy_mem : y ∈ Metric.closedBall (0 : lp (fun _ : ℤ ↦ ℝ) 2) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR hx_pos.le), div_mul_cancel₀ R hx_pos.ne']
      refine (Metric.infDist_le_dist_of_mem hy_mem).trans ?_
      rw [dist_eq_norm, show x - y = (1 - R / ‖x‖) • x by dsimp [y]; rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hx_pos).mpr hRx.le)),
        sub_mul, one_mul, div_mul_cancel₀ R hx_pos.ne']
      exact le_max_left _ _
  · refine max_le ?_ Metric.infDist_nonneg
    refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le x y]

/-- `absorbingSet` is a Borel-measurable (hence `P`-null-measurable) closed nonempty random set. -/
theorem isNullMeasurableRandomSet_absorbingSet {lam₀ lamEff : ℝ} (hlam₀ : 0 < lam₀)
    (hlam : 0 < lamEff) (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) :
    Dynamics.IsNullMeasurableRandomSet ProbabilityTheory.ergodicTemperedWienerMeasure
      (absorbingSet lam₀ lamEff α g) := by
  refine ⟨fun τ ω ↦ ⟨Metric.isClosed_closedBall,
      ⟨0, Metric.mem_closedBall_self (absorbingRadius_pos hlam₀ lamEff α g ω).le⟩⟩,
    fun x τ ↦ ?_⟩
  have hdist_eq : (fun ω : ProbabilityTheory.ErgodicTemperedWienerPath ↦
      Metric.infDist x (absorbingSet lam₀ lamEff α g τ ω)) =
      fun ω ↦ max (‖x‖ - absorbingRadius lam₀ lamEff α g ω) 0 := by
    ext ω
    rw [absorbingSet_apply,
      infDist_closedBall_zero_lp (absorbingRadius_pos hlam₀ lamEff α g ω).le x]
  rw [hdist_eq]
  exact ((measurable_const.sub (measurable_absorbingRadius hlam α g)).max
    measurable_const).nullMeasurable

/-- Subexponential backward growth `exp (-γ * t) * R(θ_{-t} ω)² → 0` as `t → +∞`. -/
theorem tendsto_exp_neg_mul_absorbingRadius_sq {lam₀ lamEff : ℝ} (hlam : 0 < lamEff)
    (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ ↦
      Real.exp (-γ * t) * absorbingRadiusSq lam₀ lamEff α g
        (ProbabilityTheory.ergodicTemperedWienerShift (-t) ω)) atTop (𝓝 0) := by
  have h_eq : (fun t : ℝ ↦
      Real.exp (-γ * t) * absorbingRadiusSq lam₀ lamEff α g
        (ProbabilityTheory.ergodicTemperedWienerShift (-t) ω)) =
      fun t : ℝ ↦ Real.exp (-γ * t) + (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) *
        (Real.exp (-γ * t) * ∫ s in Set.Iic (0 : ℝ),
          Real.exp (lamEff * s +
            -2 * ProbabilityTheory.ergodicOuVar
              (ProbabilityTheory.ergodicTemperedWienerShift (s - t) ω) +
            2 * ∫ r in s..0,
              ProbabilityTheory.ergodicOuVar
                (ProbabilityTheory.ergodicTemperedWienerShift (r - t) ω))) := by
    ext t
    have hshift_eq : (∫ s in Set.Iic (0 : ℝ),
        Real.exp (lamEff * s -
          2 * ProbabilityTheory.ergodicOuVar
            (ProbabilityTheory.ergodicTemperedWienerShift s
              (ProbabilityTheory.ergodicTemperedWienerShift (-t) ω)) +
          2 * ∫ r in s..0,
            ProbabilityTheory.ergodicOuVar
              (ProbabilityTheory.ergodicTemperedWienerShift r
                (ProbabilityTheory.ergodicTemperedWienerShift (-t) ω)))) =
        ∫ s in Set.Iic (0 : ℝ),
          Real.exp (lamEff * s +
            -2 * ProbabilityTheory.ergodicOuVar
              (ProbabilityTheory.ergodicTemperedWienerShift (s - t) ω) +
            2 * ∫ r in s..0,
              ProbabilityTheory.ergodicOuVar
                (ProbabilityTheory.ergodicTemperedWienerShift (r - t) ω)) := by
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      have h1 : ProbabilityTheory.ergodicTemperedWienerShift s
          (ProbabilityTheory.ergodicTemperedWienerShift (-t) ω) =
          ProbabilityTheory.ergodicTemperedWienerShift (s - t) ω := by
        rw [← ProbabilityTheory.ergodicTemperedWienerShift_add]; congr 1; ring
      have h2 : (∫ r in s..0,
          ProbabilityTheory.ergodicOuVar
            (ProbabilityTheory.ergodicTemperedWienerShift r
              (ProbabilityTheory.ergodicTemperedWienerShift (-t) ω))) =
          ∫ r in s..0,
            ProbabilityTheory.ergodicOuVar
              (ProbabilityTheory.ergodicTemperedWienerShift (r - t) ω) := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [← ProbabilityTheory.ergodicTemperedWienerShift_add]; congr 2; ring
      rw [h1, h2]; congr 1; ring
    change Real.exp (-γ * t) * (1 + (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * _) = _
    rw [hshift_eq]; ring
  rw [h_eq]
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
  have h2 := (ProbabilityTheory.tendsto_exp_neg_mul_integral_exp_ergodicOuVar_atTop
    ω hγ hlam (-2) 2).const_mul (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀)
  simpa only [zero_add, mul_zero] using h1.add h2

/-- `absorbingSet` belongs to the tempered attraction universe `𝒟(ℓ²)`. -/
theorem absorbingSet_mem_temperedUniverse {lam₀ lamEff : ℝ} (hlam₀ : 0 < lam₀)
    (hlam : 0 < lamEff) (α g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) :
    absorbingSet lam₀ lamEff α g ∈
      Dynamics.temperedUniverse detShift ProbabilityTheory.ergodicTemperedWienerShift := by
  refine Dynamics.closedBall_mem_temperedUniverse_of_tendsto
    (fun _ ω ↦ (absorbingRadius_pos hlam₀ lamEff α g ω).le) fun γ hγ _ ω ↦ ?_
  refine (tendsto_exp_neg_mul_absorbingRadius_sq (lam₀ := lam₀) hlam α g ω hγ).congr fun s ↦ ?_
  change _ = Real.exp (-γ * s) * (Real.sqrt _) ^ 2
  rw [Real.sq_sqrt (zero_le_one.trans (one_le_absorbingRadiusSq hlam₀ lamEff α g _))]

private noncomputable def integratingFactor (b c : ℝ) (z : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (c * (s - b) + 2 * ∫ r in s..b, z r)

private lemma hasDerivAt_integratingFactor {a b c : ℝ} {z : ℝ → ℝ} (hz : Continuous z) (s : ℝ) :
    HasDerivAt (integratingFactor b c z) ((c - 2 * z s) * integratingFactor b c z s) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ c * (u - b)) c s := by
    simpa using ((hasDerivAt_id s).sub_const b).const_mul c
  have h_fn : (fun u : ℝ ↦ 2 * ∫ r in u..b, z r) =
      fun u : ℝ ↦ 2 * ((∫ r in a..b, z r) - ∫ r in a..u, z r) := by
    ext u; congr 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hz.intervalIntegrable a u) (hz.intervalIntegrable u b), add_sub_cancel_left]
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * ∫ r in u..b, z r) (-2 * z s) s := by
    rw [h_fn]
    have hd := intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable a s)
      (hz.stronglyMeasurableAtFilter volume (𝓝 s)) hz.continuousAt
    exact ((hd.const_sub (∫ r in a..b, z r)).const_mul 2).congr_deriv (by ring)
  have hsum : HasDerivAt (fun u : ℝ ↦ c * (u - b) + 2 * ∫ r in u..b, z r) (c - 2 * z s) s :=
    (h1.fun_add h2).congr_deriv (by ring)
  exact (hsum.exp).congr_deriv (by dsimp [integratingFactor]; ring)

private lemma mul_add_deriv_le {c z y dy h E : ℝ} (hE : 0 ≤ E) (hdy : dy ≤ (-c + 2 * z) * y + h) :
    (c - 2 * z) * E * y + E * dy ≤ E * h := by
  nlinarith

private lemma integratingFactor_ac {a b c : ℝ} {z : ℝ → ℝ} (hz : Continuous z) :
    _root_.AbsolutelyContinuousOnInterval (integratingFactor b c z) a b := by
  have hE_deriv (s : ℝ) : HasDerivAt (integratingFactor b c z)
      ((c - 2 * z s) * integratingFactor b c z s) s :=
    hasDerivAt_integratingFactor (a := a) hz s
  have hE_cont : Continuous (integratingFactor b c z) :=
    Differentiable.continuous fun s ↦ (hE_deriv s).differentiableAt
  have hderiv_cont : Continuous (fun s ↦ (c - 2 * z s) * integratingFactor b c z s) := by fun_prop
  exact (hE_cont.continuousOn).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    Set.countable_empty (fun s _ ↦ hE_deriv s) (hderiv_cont.intervalIntegrable a b)

private lemma integratingFactor_mul_ac_and_ae {a b c : ℝ} (hab : a ≤ b)
    {z y h : ℝ → ℝ} (hz : Continuous z) (hy_ac : AbsolutelyContinuousOnInterval y a b)
    (hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc a b), deriv y s ≤ (-c + 2 * z s) * y s + h s) :
    _root_.AbsolutelyContinuousOnInterval (fun s ↦ integratingFactor b c z s * y s) a b ∧
      ∀ᵐ s ∂volume.restrict (Set.Icc a b),
        deriv (fun u ↦ integratingFactor b c z u * y u) s ≤ integratingFactor b c z s * h s := by
  have hprod_ac :
      _root_.AbsolutelyContinuousOnInterval (fun s ↦ integratingFactor b c z s * y s) a b :=
    (_root_.AbsolutelyContinuousOnInterval.prodMk (integratingFactor_ac (a := a) hz)
      hy_ac).comp_of_contDiffAt (φ := fun p : ℝ × ℝ ↦ p.1 * p.2) fun _ _ ↦
      contDiff_mul.contDiffAt
  refine ⟨hprod_ac, ?_⟩
  have hy_diff := _root_.BoundedVariationOn.ae_differentiableAt_of_mem_uIcc
    (_root_.AbsolutelyContinuousOnInterval.boundedVariationOn hy_ac)
  rw [ae_restrict_iff' measurableSet_Icc] at hderiv ⊢
  filter_upwards [hderiv, hy_diff] with s hs_der hs_diff hs_Icc
  have hs_uIcc : s ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
  have hy_has : HasDerivAt y (deriv y s) s := (hs_diff hs_uIcc).hasDerivAt
  have hmul_has : HasDerivAt (fun u ↦ integratingFactor b c z u * y u)
      ((c - 2 * z s) * integratingFactor b c z s * y s +
        integratingFactor b c z s * deriv y s) s :=
    (hasDerivAt_integratingFactor (a := a) hz s).mul hy_has
  rw [hmul_has.deriv]
  exact mul_add_deriv_le (Real.exp_pos _).le (hs_der hs_Icc)

/-- Integrating-factor Grönwall inequality for an absolutely continuous function `y` on `[a, b]`
satisfying `y'(s) ≤ (-c + 2 z(s)) y(s) + h(s)` almost everywhere. -/
theorem integrating_factor_gronwall_bound {a b c : ℝ} (hab : a ≤ b)
    {z y h : ℝ → ℝ} (hz : Continuous z) (hy_ac : AbsolutelyContinuousOnInterval y a b)
    (hh_int : IntervalIntegrable h volume a b)
    (hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc a b), deriv y s ≤ (-c + 2 * z s) * y s + h s) :
    y b ≤ Real.exp (-c * (b - a) + 2 * ∫ r in a..b, z r) * y a +
      ∫ s in a..b, Real.exp (-c * (b - s) + 2 * ∫ r in s..b, z r) * h s := by
  obtain ⟨hprod_ac, hprod_ae⟩ := integratingFactor_mul_ac_and_ae hab hz hy_ac hderiv
  have hE_cont : Continuous (integratingFactor b c z) :=
    Differentiable.continuous fun s ↦ (hasDerivAt_integratingFactor (a := a) hz s).differentiableAt
  have hftc : integratingFactor b c z b * y b - integratingFactor b c z a * y a =
      ∫ s in a..b, deriv (fun u ↦ integratingFactor b c z u * y u) s :=
    (_root_.AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hprod_ac).symm
  have hint_le : (∫ s in a..b, deriv (fun u ↦ integratingFactor b c z u * y u) s) ≤
      ∫ s in a..b, integratingFactor b c z s * h s :=
    intervalIntegral.integral_mono_ae_restrict hab
      (_root_.AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hprod_ac)
      (hh_int.continuousOn_mul hE_cont.continuousOn) hprod_ae
  have hEb : integratingFactor b c z b = 1 := by simp [integratingFactor]
  have hEa : integratingFactor b c z a = Real.exp (-c * (b - a) + 2 * ∫ r in a..b, z r) := by
    dsimp [integratingFactor]; congr 1; ring
  have hint_eq : (∫ s in a..b, integratingFactor b c z s * h s) =
      ∫ s in a..b, Real.exp (-c * (b - s) + 2 * ∫ r in s..b, z r) * h s :=
    intervalIntegral.integral_congr fun s _ ↦ by
      dsimp [integratingFactor]; congr 1; congr 1; ring
  rw [hEb, one_mul, hEa] at hftc
  calc y b = Real.exp (-c * (b - a) + 2 * ∫ r in a..b, z r) * y a +
          ∫ s in a..b, deriv (fun u ↦ integratingFactor b c z u * y u) s :=
        eq_add_of_sub_eq' hftc
    _ ≤ Real.exp (-c * (b - a) + 2 * ∫ r in a..b, z r) * y a +
          ∫ s in a..b, Real.exp (-c * (b - s) + 2 * ∫ r in s..b, z r) * h s :=
        add_le_add_right (hint_le.trans_eq hint_eq) _

/-- Sharp quadratic drift dissipation bound under spatially uniform diffusivity `ν i t = ν j t`
with full linear damping rate `lam₀` (without subtracting `β`). -/
theorem two_mul_inner_sldsDrift_le_uniform_sharp
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    2 * ⟪u, sldsDrift hν hlam hf g ω s u⟫_ℝ ≤
      (-lam₀ + 2 * ProbabilityTheory.ergodicOuVar
        (ProbabilityTheory.ergodicTemperedWienerShift s ω)) * ‖u‖ ^ 2 +
        (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) *
          Real.exp (-2 * ProbabilityTheory.ergodicOuVar
            (ProbabilityTheory.ergodicTemperedWienerShift s ω)) := by
  let z := ouShift ω s
  let t₁ := siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian u)
  let t₂ := siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) u
  let t₃ := nemytskiiLp f hf s (Real.exp z • u)
  have hinner_eq : ⟪u, sldsDrift hν hlam hf g ω s u⟫_ℝ =
      -⟪u, t₁⟫_ℝ - ⟪u, t₂⟫_ℝ - Real.exp (-z) * ⟪u, t₃⟫_ℝ +
        Real.exp (-z) * ⟪u, g s⟫_ℝ + z * ⟪u, u⟫_ℝ := by
    change ⟪u, -t₁ - t₂ - Real.exp (-z) • t₃ + Real.exp (-z) • g s + z • u⟫_ℝ = _
    simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right]
  have h1 : 0 ≤ ⟪u, t₁⟫_ℝ := by
    have ht1_eq : t₁ = ν 0 s • discreteLaplacian u := by
      ext i; simp [t₁, siteMul_apply, hν_unif i 0 s]
    rw [ht1_eq, real_inner_comm]
    exact inner_smul_discreteLaplacian_self_nonneg (hν.pos.le.trans (hν.lower_le 0 s)) u
  have h2 : lam₀ * ‖u‖ ^ 2 ≤ ⟪u, t₂⟫_ℝ := by
    rw [lp.inner_eq_tsum, norm_sq_eq_tsum_sq_of_lp u, ← tsum_mul_left]
    refine ((summable_sq_of_lp u).mul_left lam₀).tsum_le_tsum (fun i ↦ ?_)
      (lp.summable_inner u t₂)
    rw [RCLike.inner_apply, conj_trivial]; simp only [t₂, siteMul_apply]
    nlinarith [hlam.lower_le i s, sq_nonneg (u i)]
  have h3 : -(Real.exp (-z) * ⟪u, t₃⟫_ℝ) ≤ Real.exp (-2 * z) * ‖α‖ ^ 2 := by
    have hcoe := neg_norm_sq_alpha_le_inner_nemytskiiLp hf s (Real.exp z • u)
    have hinner_z : ⟪t₃, Real.exp z • u⟫_ℝ = Real.exp z * ⟪u, t₃⟫_ℝ := by
      rw [real_inner_comm, inner_smul_left]; simp
    have h_alpha : ‖α s‖ ^ 2 ≤ ‖α‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm α s) 2
    have hmul := mul_le_mul_of_nonneg_left (show -(Real.exp z * ⟪u, t₃⟫_ℝ) ≤ ‖α‖ ^ 2 by
      linarith [hcoe, hinner_z, h_alpha]) (Real.exp_pos (-2 * z)).le
    have hexp_id : Real.exp (-2 * z) * (Real.exp z * ⟪u, t₃⟫_ℝ) =
        Real.exp (-z) * ⟪u, t₃⟫_ℝ := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  have h4 : 2 * (Real.exp (-z) * ⟪u, g s⟫_ℝ) ≤
      lam₀ * ‖u‖ ^ 2 + (‖g‖ ^ 2 / lam₀) * Real.exp (-2 * z) := by
    have hin := (le_abs_self _).trans ((abs_real_inner_le_norm u (g s)).trans
      (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm g s) (norm_nonneg u)))
    have hexp2 : (Real.exp (-z)) ^ 2 = Real.exp (-2 * z) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hsq : 2 * lam₀ * (‖u‖ * (Real.exp (-z) * ‖g‖)) ≤
        lam₀ ^ 2 * ‖u‖ ^ 2 + ‖g‖ ^ 2 * Real.exp (-2 * z) := by
      nlinarith [sq_nonneg (lam₀ * ‖u‖ - Real.exp (-z) * ‖g‖), hexp2]
    have h1' : 2 * (‖u‖ * (Real.exp (-z) * ‖g‖)) ≤
        lam₀ * ‖u‖ ^ 2 + (‖g‖ ^ 2 / lam₀) * Real.exp (-2 * z) := by
      rw [show lam₀ * ‖u‖ ^ 2 + (‖g‖ ^ 2 / lam₀) * Real.exp (-2 * z) =
          (lam₀ ^ 2 * ‖u‖ ^ 2 + ‖g‖ ^ 2 * Real.exp (-2 * z)) / lam₀ by
        field_simp [hlam.pos.ne']]
      exact (le_div_iff₀ hlam.pos).mpr (by linarith)
    have h2' : Real.exp (-z) * ⟪u, g s⟫_ℝ ≤ ‖u‖ * (Real.exp (-z) * ‖g‖) :=
      (mul_le_mul_of_nonneg_left hin (Real.exp_pos (-z)).le).trans_eq (by ring)
    linarith
  have h5 : z * ⟪u, u⟫_ℝ = z * ‖u‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  rw [hinner_eq]; dsimp [z] at h1 h2 h3 h4 h5 ⊢
  linarith

/-- Quadratic drift dissipation bound under spatially uniform diffusivity `ν i t = ν j t`. -/
theorem two_mul_inner_sldsDrift_le_uniform
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    2 * ⟪u, sldsDrift hν hlam hf g ω s u⟫_ℝ ≤
      (-(lam₀ - β) + 2 * ProbabilityTheory.ergodicOuVar
        (ProbabilityTheory.ergodicTemperedWienerShift s ω)) * ‖u‖ ^ 2 +
        (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) *
          Real.exp (-2 * ProbabilityTheory.ergodicOuVar
            (ProbabilityTheory.ergodicTemperedWienerShift s ω)) := by
  have hsharp := two_mul_inner_sldsDrift_le_uniform_sharp hν hν_unif hlam hf g ω s u
  have hbeta : -(lam₀ - β) * ‖u‖ ^ 2 ≥ -lam₀ * ‖u‖ ^ 2 := by
    nlinarith [hf.beta_nonneg, sq_nonneg ‖u‖]
  linarith

private lemma two_mul_inner_sldsDrift_le_sitewise
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ) (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    2 * ⟪u, sldsDrift hν hlam hf g ω s u⟫_ℝ ≤
      (-(lam₀ - 8 * νMax - β) + 2 * ouShift ω s) * ‖u‖ ^ 2 +
        (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * Real.exp (-2 * ouShift ω s) := by
  let z := ouShift ω s
  let t₁ := siteMul (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s) (discreteLaplacian u)
  let t₂ := siteMul (fun i ↦ lam i s) hlam.max_pos.le (fun i ↦ hlam.abs_le i s) u
  let t₃ := nemytskiiLp f hf s (Real.exp z • u)
  have hinner_eq : ⟪u, sldsDrift hν hlam hf g ω s u⟫_ℝ =
      -⟪u, t₁⟫_ℝ - ⟪u, t₂⟫_ℝ - Real.exp (-z) * ⟪u, t₃⟫_ℝ +
        Real.exp (-z) * ⟪u, g s⟫_ℝ + z * ⟪u, u⟫_ℝ := by
    change ⟪u, -t₁ - t₂ - Real.exp (-z) • t₃ + Real.exp (-z) • g s + z • u⟫_ℝ = _
    simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right]
  have h1 : -⟪u, t₁⟫_ℝ ≤ 4 * νMax * ‖u‖ ^ 2 := by
    have ha := (neg_le_abs ⟪u, t₁⟫_ℝ).trans (abs_real_inner_le_norm u t₁)
    have hlap := (discreteLaplacian.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right norm_discreteLaplacian_le (norm_nonneg u))
    have h1' := norm_siteMul_apply_le (fun i ↦ ν i s) hν.max_pos.le (fun i ↦ hν.abs_le i s)
      (discreteLaplacian u)
    have hb : ‖t₁‖ ≤ 4 * νMax * ‖u‖ := by nlinarith [hν.max_pos, hlap, h1']
    exact ha.trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg u)).trans_eq (by ring))
  have h2 : lam₀ * ‖u‖ ^ 2 ≤ ⟪u, t₂⟫_ℝ := by
    rw [lp.inner_eq_tsum, norm_sq_eq_tsum_sq_of_lp u, ← tsum_mul_left]
    refine ((summable_sq_of_lp u).mul_left lam₀).tsum_le_tsum (fun i ↦ ?_)
      (lp.summable_inner u t₂)
    rw [RCLike.inner_apply, conj_trivial]; simp only [t₂, siteMul_apply]
    nlinarith [hlam.lower_le i s, sq_nonneg (u i)]
  have h3 : -(Real.exp (-z) * ⟪u, t₃⟫_ℝ) ≤ Real.exp (-2 * z) * ‖α‖ ^ 2 := by
    have hcoe := neg_norm_sq_alpha_le_inner_nemytskiiLp hf s (Real.exp z • u)
    have hinner_z : ⟪t₃, Real.exp z • u⟫_ℝ = Real.exp z * ⟪u, t₃⟫_ℝ := by
      rw [real_inner_comm, inner_smul_left]; simp
    have h_alpha : ‖α s‖ ^ 2 ≤ ‖α‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm α s) 2
    have hmul := mul_le_mul_of_nonneg_left (show -(Real.exp z * ⟪u, t₃⟫_ℝ) ≤ ‖α‖ ^ 2 by
      linarith [hcoe, hinner_z, h_alpha]) (Real.exp_pos (-2 * z)).le
    have hexp_id : Real.exp (-2 * z) * (Real.exp z * ⟪u, t₃⟫_ℝ) =
        Real.exp (-z) * ⟪u, t₃⟫_ℝ := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  have h4 : 2 * (Real.exp (-z) * ⟪u, g s⟫_ℝ) ≤
      lam₀ * ‖u‖ ^ 2 + (‖g‖ ^ 2 / lam₀) * Real.exp (-2 * z) := by
    have hin := (le_abs_self _).trans ((abs_real_inner_le_norm u (g s)).trans
      (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm g s) (norm_nonneg u)))
    have hexp2 : (Real.exp (-z)) ^ 2 = Real.exp (-2 * z) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hsq : 2 * lam₀ * (‖u‖ * (Real.exp (-z) * ‖g‖)) ≤
        lam₀ ^ 2 * ‖u‖ ^ 2 + ‖g‖ ^ 2 * Real.exp (-2 * z) := by
      nlinarith [sq_nonneg (lam₀ * ‖u‖ - Real.exp (-z) * ‖g‖), hexp2]
    have h1' : 2 * (‖u‖ * (Real.exp (-z) * ‖g‖)) ≤
        lam₀ * ‖u‖ ^ 2 + (‖g‖ ^ 2 / lam₀) * Real.exp (-2 * z) := by
      rw [show lam₀ * ‖u‖ ^ 2 + (‖g‖ ^ 2 / lam₀) * Real.exp (-2 * z) =
          (lam₀ ^ 2 * ‖u‖ ^ 2 + ‖g‖ ^ 2 * Real.exp (-2 * z)) / lam₀ by
        field_simp [hlam.pos.ne']]
      exact (le_div_iff₀ hlam.pos).mpr (by linarith)
    have h2' : Real.exp (-z) * ⟪u, g s⟫_ℝ ≤ ‖u‖ * (Real.exp (-z) * ‖g‖) :=
      (mul_le_mul_of_nonneg_left hin (Real.exp_pos (-z)).le).trans_eq (by ring)
    linarith
  have h5 : z * ⟪u, u⟫_ℝ = z * ‖u‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
  have hbeta : -(lam₀ - 8 * νMax - β) * ‖u‖ ^ 2 ≥ -(lam₀ - 8 * νMax) * ‖u‖ ^ 2 := by
    nlinarith [hf.beta_nonneg, sq_nonneg ‖u‖]
  rw [hinner_eq]; dsimp [z] at h1 h2 h3 h4 h5 ⊢
  linarith

private lemma norm_mildSol_sq_pullback_le
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    {lamEff : ℝ} (hlamEff : 0 < lamEff)
    (hdrift : ∀ (ω' : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
      (u : lp (fun _ : ℤ ↦ ℝ) 2), 2 * ⟪u, sldsDrift hν hlam hf g ω' s u⟫_ℝ ≤
        (-lamEff + 2 * ouShift ω' s) * ‖u‖ ^ 2 +
          (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * Real.exp (-2 * ouShift ω' s))
    (τ : ℝ) (ω : ProbabilityTheory.ErgodicTemperedWienerPath) (t : ℝ≥0)
    (v_τ : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖sldsCocycle hν hlam hf g t (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) v_τ‖ ^ 2 ≤
      Real.exp (-lamEff * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) * ‖v_τ‖ ^ 2 +
        (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) *
          ∫ s in Set.Iic (0 : ℝ),
            Real.exp (lamEff * s - 2 * ouShift ω s + 2 * ∫ r in s..0, ouShift ω r) := by
  let a : ℝ := τ - (t : ℝ)
  have hab : a ≤ τ := sub_le_self τ t.coe_nonneg
  let ω' := ProbabilityTheory.ergodicTemperedWienerShift (-τ) ω
  have hshift_eq : ProbabilityTheory.ergodicTemperedWienerShift (-detShift (-(t : ℝ)) τ)
      (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) = ω' := by
    dsimp [ω']; rw [← ProbabilityTheory.ergodicTemperedWienerShift_add]; congr 1; ring
  have hcoc_eq : sldsCocycle hν hlam hf g t (detShift (-(t : ℝ)) τ)
      (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) v_τ =
      mildSol hν hlam hf a ω' v_τ g τ := by
    rw [sldsCocycle_def, hshift_eq, detShift_apply]
    congr 1; ring
  rw [hcoc_eq]
  let v : ℝ → lp (fun _ : ℤ ↦ ℝ) 2 := mildSol hν hlam hf a ω' v_τ g
  have hy_ac : _root_.AbsolutelyContinuousOnInterval (fun s ↦ ‖v s‖ ^ 2) a τ :=
    _root_.AbsolutelyContinuousOnInterval.comp_of_contDiffAt
      (absolutelyContinuousOnInterval_mildSol hν hlam hf g ω' hab v_τ)
      (φ := fun x : lp (fun _ : ℤ ↦ ℝ) 2 ↦ ‖x‖ ^ 2) fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt
  let C : ℝ := 2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀
  have hC_nn : 0 ≤ C := by have := hlam.pos; positivity
  have hh_int : IntervalIntegrable (fun s : ℝ ↦ C * Real.exp (-2 * ouShift ω' s)) volume a τ :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_ouShift ω')))).intervalIntegrable a τ
  have hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc a τ),
      deriv (fun u ↦ ‖v u‖ ^ 2) s ≤ (-lamEff + 2 * ouShift ω' s) * ‖v s‖ ^ 2 +
        C * Real.exp (-2 * ouShift ω' s) := by
    filter_upwards [ae_hasDerivAt_mildSol hν hlam hf g ω' hab v_τ] with s hs
    rw [hs.norm_sq.deriv]
    exact hdrift ω' s (v s)
  have hgron := integrating_factor_gronwall_bound hab (continuous_ouShift ω') hy_ac hh_int hderiv
  have hva : ‖v a‖ ^ 2 = ‖v_τ‖ ^ 2 := by dsimp [v]; rw [mildSol_initial]
  have hτ_sub_a : τ - a = (t : ℝ) := by dsimp [a]; ring
  have hou_shift (q : ℝ) : ouShift ω' q = ouShift ω (q - τ) := by
    dsimp [ouShift, ω']; rw [← ProbabilityTheory.ergodicTemperedWienerShift_add, neg_add_eq_sub]
  have hint_a_τ : (∫ r in a..τ, ouShift ω' r) = ∫ r in (-(t : ℝ))..0, ouShift ω r := by
    have hcongr : (∫ r in a..τ, ouShift ω' r) = ∫ r in a..τ, ouShift ω (r - τ) :=
      intervalIntegral.integral_congr fun r _ ↦ hou_shift r
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun r ↦ ouShift ω r) τ]
    congr 1 <;> [dsimp [a]; skip] <;> ring
  have hint_s_τ (s : ℝ) : (∫ r in s..τ, ouShift ω' r) = ∫ r in (s - τ)..0, ouShift ω r := by
    have hcongr : (∫ r in s..τ, ouShift ω' r) = ∫ r in s..τ, ouShift ω (r - τ) :=
      intervalIntegral.integral_congr fun r _ ↦ hou_shift r
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun r ↦ ouShift ω r) τ]
    congr 1; ring
  have h_fin_int : (∫ s in a..τ,
      Real.exp (-lamEff * (τ - s) + 2 * ∫ r in s..τ, ouShift ω' r) *
        (C * Real.exp (-2 * ouShift ω' s))) =
      C * ∫ u in (-(t : ℝ))..0,
        Real.exp (lamEff * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) := by
    have h1 : (∫ s in a..τ,
        Real.exp (-lamEff * (τ - s) + 2 * ∫ r in s..τ, ouShift ω' r) *
          (C * Real.exp (-2 * ouShift ω' s))) =
        C * ∫ s in a..τ,
          Real.exp (lamEff * (s - τ) - 2 * ouShift ω (s - τ) +
            2 * ∫ r in (s - τ)..0, ouShift ω r) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hou_shift s, hint_s_τ s]
      calc Real.exp (-lamEff * (τ - s) + 2 * ∫ r in s - τ..0, ouShift ω r) *
            (C * Real.exp (-2 * ouShift ω (s - τ)))
        _ = C * (Real.exp (-lamEff * (τ - s) + 2 * ∫ r in s - τ..0, ouShift ω r) *
              Real.exp (-2 * ouShift ω (s - τ))) := by ring
        _ = C * Real.exp (lamEff * (s - τ) - 2 * ouShift ω (s - τ) +
              2 * ∫ r in s - τ..0, ouShift ω r) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [h1, intervalIntegral.integral_comp_sub_right
      (fun u ↦ Real.exp (lamEff * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r)) τ]
    congr 2 <;> [dsimp [a]; skip] <;> ring
  have h_tail_le : (∫ u in (-(t : ℝ))..0,
      Real.exp (lamEff * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r)) ≤
      ∫ u in Set.Iic (0 : ℝ),
        Real.exp (lamEff * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) := by
    rw [intervalIntegral.integral_of_le (neg_nonpos.mpr t.coe_nonneg)]
    have hint_full : IntegrableOn (fun u : ℝ ↦
        Real.exp (lamEff * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r))
        (Set.Iic (0 : ℝ)) volume := by
      simpa only [sub_eq_add_neg, neg_mul] using
        ProbabilityTheory.integrableOn_exp_add_ergodicOuVar_Iic ω hlamEff (-2) 2 0
    exact setIntegral_mono_set hint_full
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hu ↦ hu.2)
  rw [hva, hτ_sub_a, hint_a_τ, h_fin_int] at hgron
  have hmul_le : C * ∫ u in (-(t : ℝ))..0,
      Real.exp (lamEff * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) ≤
      (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * ∫ u in Set.Iic (0 : ℝ),
        Real.exp (lamEff * u - 2 * ouShift ω u + 2 * ∫ r in u..0, ouShift ω r) :=
    mul_le_mul_of_nonneg_left h_tail_le hC_nn
  linarith

private lemma exists_time_absorbing_of_bound
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    {lamEff : ℝ} (hlamEff : 0 < lamEff)
    (hdrift : ∀ (ω' : ProbabilityTheory.ErgodicTemperedWienerPath) (s : ℝ)
      (u : lp (fun _ : ℤ ↦ ℝ) 2), 2 * ⟪u, sldsDrift hν hlam hf g ω' s u⟫_ℝ ≤
        (-lamEff + 2 * ouShift ω' s) * ‖u‖ ^ 2 +
          (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * Real.exp (-2 * ouShift ω' s)) :
    Dynamics.IsPullbackAbsorbing detShift ProbabilityTheory.ergodicTemperedWienerShift
      (sldsCocycle hν hlam hf g)
      (Dynamics.temperedUniverse detShift ProbabilityTheory.ergodicTemperedWienerShift)
      (absorbingSet lam₀ lamEff α g) := by
  refine ⟨absorbingSet_mem_temperedUniverse hlam.pos hlamEff α g, fun τ ω B hB ↦ ?_⟩
  have hcesaro := ProbabilityTheory.tendsto_integral_ergodicOuVar_div_atBot ω
  have hcesaro_pos : Tendsto (fun t : ℝ ↦ (∫ r in (0 : ℝ)..(-t), ouShift ω r) / (-t))
      atTop (𝓝 0) :=
    hcesaro.comp (tendsto_neg_atTop_atBot.comp tendsto_id)
  have hev_ces := eventually_atTop.mp (Metric.tendsto_nhds.mp hcesaro_pos (lamEff / 4)
    (by positivity))
  obtain ⟨T₁, hT₁⟩ := hev_ces
  have hB_temp := (Dynamics.mem_temperedUniverse_iff.mp hB).2.2 (lamEff / 2)
    (by positivity) τ ω
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hB_temp (1 / 2) (by norm_num))
  let T₀ : ℝ := max 1 (max T₁ T₂)
  refine ⟨⟨T₀, zero_le_one.trans (le_max_left 1 _)⟩,
    Subtype.mk_lt_mk.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)),
    fun t ht _ ⟨v_τ, hv_τ, h_eq⟩ ↦ ?_⟩
  rw [← h_eq, absorbingSet_apply, Metric.mem_closedBall, dist_zero_right]
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := (le_max_left 1 _).trans ht
  have ht_geT1 : T₁ ≤ (t : ℝ) := ((le_max_left T₁ T₂).trans (le_max_right 1 _)).trans ht
  have ht_geT2 : T₂ ≤ (t : ℝ) := ((le_max_right T₁ T₂).trans (le_max_right 1 _)).trans ht
  have hces_bd : 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r ≤ (lamEff / 2) * (t : ℝ) := by
    have hd := hT₁ (t : ℝ) ht_geT1
    rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (t : ℝ)),
      div_lt_iff₀ (by linarith)] at hd
    have hsym : (∫ r in (-(t : ℝ))..0, ouShift ω r) = -(∫ r in (0 : ℝ)..(-(t : ℝ)), ouShift ω r) :=
      intervalIntegral.integral_symm 0 (-(t : ℝ))
    have habs_le := le_abs_self (∫ r in (0 : ℝ)..(-(t : ℝ)), ouShift ω r)
    have hneg_le := neg_le_abs (∫ r in (0 : ℝ)..(-(t : ℝ)), ouShift ω r)
    dsimp [ouShift] at hd hsym habs_le hneg_le ⊢
    linarith
  have hv_norm : ‖v_τ‖ ^ 2 ≤
      Dynamics.familyNorm B (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (Dynamics.norm_le_familyNorm (Dynamics.isBounded_of_mem_temperedUniverse hB _ _) hv_τ) 2
  have hB_bd : Real.exp (-(lamEff / 2) * (t : ℝ)) *
      Dynamics.familyNorm B (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) ^ 2 ≤ 1 := by
    have hd := hT₂ (t : ℝ) ht_geT2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    linarith
  have hexp_le : Real.exp (-lamEff * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) ≤
      Real.exp (-(lamEff / 2) * (t : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hterm1 : Real.exp (-lamEff * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) *
      ‖v_τ‖ ^ 2 ≤ 1 := by
    calc Real.exp (-lamEff * (t : ℝ) + 2 * ∫ r in (-(t : ℝ))..0, ouShift ω r) * ‖v_τ‖ ^ 2
      _ ≤ Real.exp (-(lamEff / 2) * (t : ℝ)) *
            Dynamics.familyNorm B (detShift (-(t : ℝ)) τ)
              (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) ^ 2 :=
          mul_le_mul hexp_le hv_norm (sq_nonneg _) (Real.exp_pos _).le
      _ ≤ 1 := hB_bd
  have hsq_le := norm_mildSol_sq_pullback_le hν hlam hf g hlamEff hdrift τ ω t v_τ
  have h_rad_sq : ‖sldsCocycle hν hlam hf g t (detShift (-(t : ℝ)) τ)
      (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) v_τ‖ ^ 2 ≤
      absorbingRadiusSq lam₀ lamEff α g ω := by
    change _ ≤ 1 + (2 * ‖α‖ ^ 2 + ‖g‖ ^ 2 / lam₀) * _
    linarith
  have h_pos := one_le_absorbingRadiusSq hlam.pos lamEff α g ω
  calc ‖sldsCocycle hν hlam hf g t (detShift (-(t : ℝ)) τ)
        (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) v_τ‖
    _ = Real.sqrt (‖sldsCocycle hν hlam hf g t (detShift (-(t : ℝ)) τ)
          (ProbabilityTheory.ergodicTemperedWienerShift (-(t : ℝ)) ω) v_τ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (absorbingRadiusSq lam₀ lamEff α g ω) := Real.sqrt_le_sqrt h_rad_sq

/-- **Lemma 5.2** (`Noncompact_DCDS_arXiv_.tex:L1137-1148`): under $(\mathbf{A1})$–$(\mathbf{A4})$,
spatially uniform diffusivity $\nu_i(t) = \nu(t)$, and
$\tilde{\lambda} = \lambda_0 - \beta - 2 / \sqrt{\pi} > 0$, `absorbingSet lam₀ (lam₀ - β) α g` is
a closed measurable $\mathcal{D}(\ell^2)$-pullback absorbing set for `sldsCocycle`. -/
theorem lemma_pullback_absorbing_set
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (hmargin : 0 < lam₀ - β - 2 / Real.sqrt Real.pi) :
    Dynamics.IsPullbackAbsorbing detShift ProbabilityTheory.ergodicTemperedWienerShift
      (sldsCocycle hν hlam hf g)
      (Dynamics.temperedUniverse detShift ProbabilityTheory.ergodicTemperedWienerShift)
      (absorbingSet lam₀ (lam₀ - β) α g) := by
  have hpi : 0 < 2 / Real.sqrt Real.pi := by positivity
  exact exists_time_absorbing_of_bound hν hlam hf g (by linarith)
    (two_mul_inner_sldsDrift_le_uniform hν hν_unif hlam hf g)

/-- Sharp pullback absorption without the $\lambda_0 - \beta - 2 / \sqrt{\pi} > 0$ margin: under
$(\mathbf{A1})$–$(\mathbf{A4})$ and spatially uniform diffusivity $\nu_i(t) = \nu(t)$,
`absorbingSet lam₀ lam₀ α g` is a closed measurable $\mathcal{D}(\ell^2)$-pullback absorbing set
for `sldsCocycle` for every $\lambda_0 > 0$ and $\beta \ge 0$. -/
theorem lemma_pullback_absorbing_set_sharp
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hν_unif : ∀ i j t, ν i t = ν j t)
    (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)) :
    Dynamics.IsPullbackAbsorbing detShift ProbabilityTheory.ergodicTemperedWienerShift
      (sldsCocycle hν hlam hf g)
      (Dynamics.temperedUniverse detShift ProbabilityTheory.ergodicTemperedWienerShift)
      (absorbingSet lam₀ lam₀ α g) :=
  exists_time_absorbing_of_bound hν hlam hf g hlam.pos
    (two_mul_inner_sldsDrift_le_uniform_sharp hν hν_unif hlam hf g)

/-- Site-dependent diffusivity pullback absorption under
`λ₀ - 8 * νMax - β - 2 / √π > 0`. -/
theorem lemma_pullback_absorbing_set_sitewise
    {ν₀ νMax lam₀ lamMax : ℝ} {ν lam : ℤ → ℝ → ℝ}
    (hν : IsBoundedLatticeCoeff ν₀ νMax ν) (hlam : IsBoundedLatticeCoeff lam₀ lamMax lam)
    {α : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2)} {β : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f : ℤ → ℝ → ℝ → ℝ} (hf : IsDissipativeLatticeNonlinearity α β ζ f)
    (g : BoundedContinuousFunction ℝ (lp (fun _ : ℤ ↦ ℝ) 2))
    (hmargin : 0 < lam₀ - 8 * νMax - β - 2 / Real.sqrt Real.pi) :
    Dynamics.IsPullbackAbsorbing detShift ProbabilityTheory.ergodicTemperedWienerShift
      (sldsCocycle hν hlam hf g)
      (Dynamics.temperedUniverse detShift ProbabilityTheory.ergodicTemperedWienerShift)
      (absorbingSet lam₀ (lam₀ - 8 * νMax - β) α g) := by
  have hpi : 0 < 2 / Real.sqrt Real.pi := by positivity
  exact exists_time_absorbing_of_bound hν hlam hf g (by linarith)
    (two_mul_inner_sldsDrift_le_sitewise hν hlam hf g)

end AbsorbingSet

end Papers.arxiv_1404_0488

