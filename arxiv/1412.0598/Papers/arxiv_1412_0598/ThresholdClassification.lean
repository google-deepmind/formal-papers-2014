module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saidakhmat N. Lakaev, Maslina Darus, Said
   T. Dustov, "Threshold phenomenon for a family of the Generalized Generalized Friedrichs
   models with the perturbation of rank one", arXiv:1412.0598 (v1),
   https://arxiv.org/abs/1412.0598v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1412_0598.ThresholdOmega

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Classification of Threshold Regularity, Resonances, and Eigenvalues

This module proves the local Morse asymptotics Eqs. (2.14)–(2.15),
the $L^1(\mathbb{T}^3)$ and $L^2(\mathbb{T}^3)$ membership of `thresholdStateProfile`, the full
kernel classification of $(H_\mu(p) - M(p)) f = 0$ in $L^1(\mathbb{T}^3)$, Lemma 2.5,
Lemma 2.6, Corollary 2.7, and Remark 1.4,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.formFactor_morse_taylor_asymptotic`,
  `Papers.arxiv_1412_0598.formFactor_morse_taylor_expansion`: first-order Morse Taylor bound
  and explicit expansion Eq. (2.15) of $\varphi(\psi(r\nu, p))$ near $r = 0$.
* `Papers.arxiv_1412_0598.lintegral_morseBall_inv_norm_pow_four_eq_sphereAvg`,
  `Papers.arxiv_1412_0598.lintegral_morseBall_inv_norm_pow_four_eq_top`,
  `Papers.arxiv_1412_0598.lintegral_morseBall_inv_norm_pow_four_lt_top`: polar-coordinate
  identity Eq. (2.14) and sharp divergence/finiteness dichotomy at $\mathbf{q}_0(p)$.
* `Papers.arxiv_1412_0598.thresholdStateProfile_memLp_one_of_max`,
  `Papers.arxiv_1412_0598.thresholdStateProfile_memLp_two_iff_of_max`: $L^1$ and $L^2$
  membership of `thresholdStateProfile`.
* `Papers.arxiv_1412_0598.threshold_solution_L1_ae_eq_profile_of_max`,
  `Papers.arxiv_1412_0598.thresholdStateProfile_solves_L1_of_max`: kernel characterization in
  $L^1(\mathbb{T}^3)$.
* `Papers.arxiv_1412_0598.lemma_lresonance_of_max`, `Papers.arxiv_1412_0598.lemma_lresonance`,
  `Papers.arxiv_1412_0598.lemma_leigenvalue_of_max`, `Papers.arxiv_1412_0598.lemma_leigenvalue`,
  `Papers.arxiv_1412_0598.corollary_trivial_of_max`, `Papers.arxiv_1412_0598.corollary_trivial`,
  `Papers.arxiv_1412_0598.isL2RegularThreshold_iff_of_max`,
  `Papers.arxiv_1412_0598.regularThresholdSet_eq_Ioi_sdiff_of_max`,
  `Papers.arxiv_1412_0598.isOpen_regularThresholdSet_of_max`: threshold classification and
  openness of the regular coupling set.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 1 (Remark 1.4, lines 442–447) and Section 2
  (Lemmas 2.5–2.6, Corollary 2.7, Eqs. (2.12), (2.14)–(2.15), (2.17),
  lines 702–807).

## Formalization notes

Definition 1.2 and Corollary 2.7 in `LDD_JMAA.tex` state regularity
in $L^2(\mathbb{T}^3)$ rather than $L^1(\mathbb{T}^3)$ (for $\varphi(\mathbf{q}_0(p)) \neq 0$ at
$\mu = \mu(p)$, $M(p)$ is an $L^1 \setminus L^2$ resonance so $H_\mu(p)f = M(p)f$ still has only
the trivial solution in $L^2$). Both the sharp $L^1$ theorem (`corollary_trivial_of_max`) and the
literal $L^2$ equivalence (`isL2RegularThreshold_iff_of_max`) are proved here.
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal InnerProductSpace

/-! ### Private measure, Morse-Taylor, and polar helpers -/

private theorem measure_singleton_torus3' (q : Torus3) : (volume : Measure Torus3) {q} = 0 := by
  obtain ⟨v, rfl⟩ := torusCoverE_surjective q
  have hsub : ({v} : Set E3) ⊆ Metric.ball v Real.pi :=
    Set.singleton_subset_iff.mpr (Metric.mem_ball_self Real.pi_pos)
  have heq : ∫⁻ _ in torusCoverE '' ({v} : Set E3), (1 : ℝ≥0∞) ∂volume =
      ∫⁻ _ in ({v} : Set E3), (1 : ℝ≥0∞) ∂volume :=
    setLIntegral_image_torusCoverE le_rfl hsub (fun _ ↦ 1)
  simpa [MeasureTheory.NullSingletonClass.measure_singleton v] using heq

private theorem ae_ne_torus3 (q₀ : Torus3) : ∀ᵐ q : Torus3 ∂volume, q ≠ q₀ := by
  rw [ae_iff]
  simp only [not_not, Set.ofPred_eq_eq_singleton]
  exact measure_singleton_torus3' q₀

private theorem clm_comp_apply_sphere_eq_sum {B : E3 →L[ℝ] ℝ} {A : E3 →L[ℝ] E3} (ν : E3) :
    B (A ν) =
      ∑ i : Fin 3,
        B (euclidToFin3.symm (Pi.single i 1)) *
          ∑ j : Fin 3, (A (euclidToFin3.symm (Pi.single j 1)) i) * ν j := by
  have hbasis : ∀ x : E3, x = ∑ i : Fin 3, x i • euclidToFin3.symm (Pi.single i 1) := by
    intro x
    apply euclidToFin3.injective
    rw [map_sum]
    ext k
    simp [Pi.single_apply]
  have hA : A ν = ∑ j : Fin 3, ν j • A (euclidToFin3.symm (Pi.single j 1)) := by
    conv_lhs => rw [hbasis ν]
    simp [map_sum, map_smul]
  have hB : B (A ν) = ∑ i : Fin 3, (A ν) i * B (euclidToFin3.symm (Pi.single i 1)) := by
    conv_lhs => rw [hbasis (A ν)]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hB]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hAi : (A ν) i = ∑ j : Fin 3, ν j * (A (euclidToFin3.symm (Pi.single j 1))) i := by
    conv_lhs => rw [hA]
    rw [← euclidToFin3_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, euclidToFin3_apply]
  rw [hAi, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem contDiffOn_comp_morseChart {φ : Torus3 → ℝ}
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ) {u : E3} {γ : ℝ} {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ)) :
    ContDiffOn ℝ 2 (fun y : E3 ↦ φ (torusCoverE (ψLift (u, y)))) (Metric.ball 0 γ) := by
  intro y hy
  have hψ_at : AnalyticAt ℝ (fun y' ↦ ψLift (u, y')) y := hψ_an y hy
  have hφ_at : AnalyticAt ℝ (φ ∘ torusCoverE) (ψLift (u, y)) :=
    contMDiffAt_comp_torusCoverE_iff.mpr (hφ (torusCoverE (ψLift (u, y))))
  exact ((hφ_at.comp_of_eq hψ_at rfl).contDiffAt (n := 2)).contDiffWithinAt

private theorem taylor_order_one_ball {f : E3 → ℝ} {γ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball 0 γ)) {y : E3} (hy : y ∈ Metric.ball (0 : E3) γ) :
    f y = f 0 + fderiv ℝ f 0 y +
      ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ f) (t • y) y y := by
  have hmem_seg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t • y ∈ Metric.ball (0 : E3) γ := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    have hyn : ‖y‖ < γ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    nlinarith [ht.1, ht.2, norm_nonneg y]
  have hf_at : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ 2 f (t • y) := fun t ht ↦
    (hf (t • y) (hmem_seg t ht)).contDiffAt (Metric.isOpen_ball.mem_nhds (hmem_seg t ht))
  let F : ℝ → ℝ := fun t ↦ f (t • y) + (1 - t) * fderiv ℝ f (t • y) y
  let F' : ℝ → ℝ := fun t ↦ (1 - t) * fderiv ℝ (fderiv ℝ f) (t • y) y y
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have hcd := hf_at t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    have hf1 : HasFDerivAt f (fderiv ℝ f (t • y)) (t • y) :=
      (hcd.differentiableAt (by decide)).hasFDerivAt
    have hd1 : HasDerivAt (fun s : ℝ ↦ f (s • y)) (fderiv ℝ f (t • y) y) t :=
      hf1.comp_hasDerivAt t h1
    have hcd_fd : ContDiffAt ℝ 1 (fderiv ℝ f) (t • y) := hcd.fderiv_right (by norm_num)
    have hf2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (t • y)) (t • y) :=
      (hcd_fd.differentiableAt one_ne_zero).hasFDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (s • y) y)
        (fderiv ℝ (fderiv ℝ f) (t • y) y y) t := by
      have hc := (hf2.comp_hasDerivAt t h1).clm_apply (hasDerivAt_const t y)
      simpa only [Function.comp_apply, map_zero, add_zero] using hc
    have h1t : HasDerivAt (fun s : ℝ ↦ (1 - s : ℝ)) (-1) t :=
      (hasDerivAt_id t).const_sub 1
    have hprod := h1t.mul hd2
    convert hd1.add hprod using 1
    dsimp only [F']
    ring
  have hF'_cont : ContinuousOn F' (Set.Icc 0 1) := by
    have hdd : ContinuousOn (fun x : E3 ↦ fderiv ℝ (fderiv ℝ f) x) (Metric.ball 0 γ) := by
      intro x hx
      have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
        ((hf x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right
          (m := 1) (by norm_num)
      have hcd0 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ f)) x :=
        hcd1.fderiv_right (m := 0) (by norm_num)
      exact hcd0.continuousAt.continuousWithinAt
    have hmap : ContinuousOn (fun t : ℝ ↦ t • y) (Set.Icc 0 1) :=
      (continuous_id.smul continuous_const).continuousOn
    have hcomp := (hdd.comp hmap fun t ht ↦ hmem_seg t (by
      rw [Set.uIcc_of_le zero_le_one]; exact ht)).clm_apply (continuousOn_const (c := y))
    exact (continuousOn_const.sub continuousOn_id).mul
      (hcomp.clm_apply (continuousOn_const (c := y)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hF'_cont.intervalIntegrable_of_Icc zero_le_one)
  dsimp only [F, F'] at hint
  simp only [one_smul, zero_smul, sub_self, zero_mul, add_zero, sub_zero, one_mul] at hint
  linarith

private theorem lintegral_Ioo_const_div_sq_eq_top {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    (∫⁻ r in Set.Ioo 0 ε, ENNReal.ofReal (c / r ^ 2)) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  lift b to NNReal using hb.ne_top
  let B : ℝ := (b : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  let a : ℝ := min (ε / 2) (c / (B + c / ε))
  have ha_pos : 0 < a := lt_min (half_pos hε) (div_pos hc (by positivity))
  have ha_lt_ε : a < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have ha_le_inv : B ≤ c * (a⁻¹ - ε⁻¹) := by
    have ha_le : a ≤ c / (B + c / ε) := min_le_right _ _
    have hden_pos : 0 < B + c / ε := by positivity
    have h1 : B + c / ε ≤ c / a := (le_div_iff₀ ha_pos).mpr (by
      calc (B + c / ε) * a ≤ (B + c / ε) * (c / (B + c / ε)) :=
            mul_le_mul_of_nonneg_left ha_le hden_pos.le
        _ = c := mul_div_cancel₀ c hden_pos.ne')
    calc B = (B + c / ε) - c / ε := by ring
      _ ≤ c / a - c / ε := sub_le_sub_right h1 _
      _ = c * (a⁻¹ - ε⁻¹) := by ring
  have hsub : Set.Ioo a ε ⊆ Set.Ioo 0 ε := fun r hr ↦ ⟨ha_pos.trans hr.1, hr.2⟩
  have hcont : ContinuousOn (fun r : ℝ ↦ c / r ^ 2) (Set.Icc a ε) :=
    continuousOn_const.div (continuous_pow 2).continuousOn fun r hr ↦
      pow_ne_zero 2 (ha_pos.trans_le hr.1).ne'
  have hint_eq : (∫ r in a..ε, c / r ^ 2) = c * (a⁻¹ - ε⁻¹) := by
    have hder : ∀ r ∈ Set.uIcc a ε, HasDerivAt (fun t : ℝ ↦ -c / t) (c / r ^ 2) r := by
      intro r hr
      rw [Set.uIcc_of_le ha_lt_ε.le] at hr
      have hr0 : r ≠ 0 := (ha_pos.trans_le hr.1).ne'
      have h1 : HasDerivAt (fun t : ℝ ↦ (-c) * t⁻¹) ((-c) * (-(r ^ 2)⁻¹)) r :=
        (hasDerivAt_inv hr0).const_mul (-c)
      convert h1 using 1
      · ext t; ring
      · ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont.intervalIntegrable_of_Icc ha_lt_ε.le)
    rw [hint]
    ring
  have hlin_eq : ENNReal.ofReal (c * (a⁻¹ - ε⁻¹)) =
      ∫⁻ r in Set.Ioo a ε, ENNReal.ofReal (c / r ^ 2) := by
    rw [← hint_eq, intervalIntegral.integral_of_le ha_lt_ε.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (ae_of_all _ fun r ↦ div_nonneg hc.le (sq_nonneg r))
  calc (b : ℝ≥0∞) = ENNReal.ofReal (b : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith)
    _ ≤ ENNReal.ofReal (c * (a⁻¹ - ε⁻¹)) := ENNReal.ofReal_le_ofReal ha_le_inv
    _ = ∫⁻ r in Set.Ioo a ε, ENNReal.ofReal (c / r ^ 2) := hlin_eq
    _ ≤ ∫⁻ r in Set.Ioo 0 ε, ENNReal.ofReal (c / r ^ 2) := MeasureTheory.lintegral_mono_set hsub

private theorem isInvertible_of_det_pos {L : E3 →L[ℝ] E3} (hdet : 0 < L.toLinearMap.det) :
    L.IsInvertible := by
  have hunit : IsUnit L.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
  obtain ⟨u, hu⟩ := hunit
  have hbij : Function.Bijective L.toLinearMap := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(u⁻¹ : (E3 →ₗ[ℝ] E3)ˣ).val y, ?_⟩⟩
    · have h1 : ((u⁻¹ : (E3 →ₗ[ℝ] E3)ˣ).val) (L.toLinearMap x) =
          ((u⁻¹ : (E3 →ₗ[ℝ] E3)ˣ).val) (L.toLinearMap y) := congrArg _ hxy
      rw [← hu] at h1
      change ((u⁻¹ * u : (E3 →ₗ[ℝ] E3)ˣ).val) x = ((u⁻¹ * u : (E3 →ₗ[ℝ] E3)ˣ).val) y at h1
      simpa using h1
    · rw [← hu]
      change ((u * u⁻¹ : (E3 →ₗ[ℝ] E3)ˣ).val) y = y
      simp
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

/-! ### Morse Taylor (Eq. (2.15)) and polar integral (Eq. (2.14)) -/

/-- First-order Morse Taylor bound: along a local real-analytic Morse chart `ψLift (u, ·)` on
`Metric.ball 0 γ` with `torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u)`,
$|\varphi(\mathrm{torusCoverE}(\psi_{\mathrm{Lift}}(u, y))) - \varphi(\mathbf{q}_0(p))| \le B\|y\|$
for a positive constant $B > 0$ and all $y \in B(0, \gamma)$. -/
theorem formFactor_morse_taylor_asymptotic {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ) {u : E3} {γ : ℝ} (hγ : 0 < γ)
    {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ))
    (hψ_0 : torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u)) :
    ∃ B > 0, ∀ y ∈ Metric.ball (0 : E3) γ,
      |φ (torusCoverE (ψLift (u, y))) - φ (canonicalMaxPoint w (torusCoverE u))| ≤ B * ‖y‖ := by
  let f : E3 → ℝ := fun y ↦ φ (torusCoverE (ψLift (u, y)))
  have hf_cd : ContDiffOn ℝ 2 f (Metric.ball 0 γ) := contDiffOn_comp_morseChart hφ hψ_an
  have hf_diff : ∀ y ∈ Metric.closedBall (0 : E3) (γ / 2), DifferentiableAt ℝ f y := by
    intro y hy
    have hyb : y ∈ Metric.ball (0 : E3) γ :=
      Metric.closedBall_subset_ball (half_lt_self hγ) hy
    exact (hf_cd y hyb).contDiffAt (Metric.isOpen_ball.mem_nhds hyb) |>.differentiableAt
      (by decide)
  have hf_cont_fd : ContinuousOn (fderiv ℝ f) (Metric.closedBall (0 : E3) (γ / 2)) := by
    intro y hy
    have hyb : y ∈ Metric.ball (0 : E3) γ :=
      Metric.closedBall_subset_ball (half_lt_self hγ) hy
    have hcd := (hf_cd y hyb).contDiffAt (Metric.isOpen_ball.mem_nhds hyb)
    exact (hcd.fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : E3) (γ / 2)).exists_bound_of_continuousOn
    hf_cont_fd.norm
  obtain ⟨Cφ, hCφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let B : ℝ := max (max B₁ (4 * Cφ / γ)) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨B, hB_pos, fun y hy ↦ ?_⟩
  rw [← hψ_0]
  change |f y - f 0| ≤ B * ‖y‖
  by_cases hy_half : ‖y‖ ≤ γ / 2
  · have hy_cb : y ∈ Metric.closedBall (0 : E3) (γ / 2) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy_half
    have h0_cb : (0 : E3) ∈ Metric.closedBall (0 : E3) (γ / 2) :=
      Metric.mem_closedBall_self (by positivity)
    have hmv := (convex_closedBall (0 : E3) (γ / 2)).norm_image_sub_le_of_norm_fderiv_le
      hf_diff (fun x hx ↦ by simpa [Real.norm_eq_abs] using hB₁ x hx) h0_cb hy_cb
    rw [sub_zero, Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg y))
  · have hy_gt : γ / 2 < ‖y‖ := lt_of_not_ge hy_half
    have hCφ_nn : 0 ≤ Cφ := (abs_nonneg (φ 0)).trans (hCφ 0 (Set.mem_univ _))
    have hdiff_bd : |f y - f 0| ≤ 2 * Cφ := by
      calc |f y - f 0| ≤ |f y| + |f 0| := abs_sub _ _
        _ ≤ Cφ + Cφ := add_le_add (hCφ _ (Set.mem_univ _)) (hCφ _ (Set.mem_univ _))
        _ = 2 * Cφ := by ring
    have h4C : 2 * Cφ ≤ (4 * Cφ / γ) * ‖y‖ := by
      calc 2 * Cφ = (4 * Cφ / γ) * (γ / 2) := by field_simp [hγ.ne']; ring
        _ ≤ (4 * Cφ / γ) * ‖y‖ := mul_le_mul_of_nonneg_left hy_gt.le (by positivity)
    exact hdiff_bd.trans (h4C.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg y)))

/-- Explicit first-order Morse Taylor expansion Eq. (2.15) (label: `asymptotics2`) around
$r = 0$ in radial coordinates $y = r\nu$. -/
theorem formFactor_morse_taylor_expansion {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ) {u : E3} {γ : ℝ} (hγ : 0 < γ)
    {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ))
    (hψ_0 : torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u)) :
    ∃ g : ℝ × Metric.sphere (0 : E3) 1 → ℝ,
      ContinuousOn g (Metric.ball (0 : ℝ) γ ×ˢ Set.univ) ∧
      (∀ ν : Metric.sphere (0 : E3) 1, ContinuousOn (fun r ↦ g (r, ν)) (Metric.ball 0 γ)) ∧
      ∀ r ∈ Metric.ball (0 : ℝ) γ, ∀ ν : Metric.sphere (0 : E3) 1,
        φ (torusCoverE (ψLift (u, r • ν.1))) =
          φ (canonicalMaxPoint w (torusCoverE u)) +
          (∑ i : Fin 3,
            (fderiv ℝ (φ ∘ torusCoverE) (ψLift (u, 0))) (euclidToFin3.symm (Pi.single i 1)) *
              ∑ j : Fin 3,
                ((fderiv ℝ (fun y' ↦ ψLift (u, y')) 0)
                  (euclidToFin3.symm (Pi.single j 1)) i) * ν.1 j) * r +
          g (r, ν) * r ^ 2 := by
  let f : E3 → ℝ := fun y ↦ φ (torusCoverE (ψLift (u, y)))
  have hf_cd : ContDiffOn ℝ 2 f (Metric.ball 0 γ) := contDiffOn_comp_morseChart hφ hψ_an
  let g : ℝ × Metric.sphere (0 : E3) 1 → ℝ := fun p ↦
    ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ f) ((t * p.1) • p.2.1) p.2.1 p.2.1
  have hdd : ContinuousOn (fun x : E3 ↦ fderiv ℝ (fderiv ℝ f) x) (Metric.ball 0 γ) := by
    intro x hx
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      ((hf_cd x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
    have hcd0 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ f)) x := hcd1.fderiv_right (m := 0) (by norm_num)
    exact hcd0.continuousAt.continuousWithinAt
  let K : (ℝ × Metric.sphere (0 : E3) 1) → ℝ → ℝ := fun p t ↦
    (1 - t) * fderiv ℝ (fderiv ℝ f) ((t * p.1) • p.2.1) p.2.1 p.2.1
  have hK_cont : ContinuousOn (fun q : (ℝ × Metric.sphere (0 : E3) 1) × ℝ ↦ K q.1 q.2)
      ((Metric.ball (0 : ℝ) γ ×ˢ Set.univ) ×ˢ Set.Icc 0 1) := by
    have harg_cont : Continuous (fun q : (ℝ × Metric.sphere (0 : E3) 1) × ℝ ↦
        (q.2 * q.1.1) • q.1.2.1) :=
      (continuous_snd.mul (continuous_fst.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    have harg_mem : ∀ q ∈ (Metric.ball (0 : ℝ) γ ×ˢ (Set.univ : Set (Metric.sphere (0 : E3) 1)))
        ×ˢ Set.Icc (0 : ℝ) 1, (q.2 * q.1.1) • q.1.2.1 ∈ Metric.ball (0 : E3) γ := by
      rintro ⟨⟨r, ν⟩, t⟩ ⟨⟨hr, _⟩, ht⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ht.1, norm_eq_of_mem_sphere ν, mul_one]
      calc t * |r| ≤ 1 * |r| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg r)
        _ = |r| := one_mul _
        _ < γ := hr
    have hbil_cont := (hdd.comp harg_cont.continuousOn harg_mem).clm_apply
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousOn
    have hval_cont := hbil_cont.clm_apply
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousOn
    exact (continuousOn_const.sub continuousOn_snd).mul hval_cont
  have hg_cont : ContinuousOn g (Metric.ball (0 : ℝ) γ ×ˢ Set.univ) := by
    intro p₀ hp₀
    have hr₀ : |p₀.1| < γ := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hp₀.1
    let ρ : ℝ := (|p₀.1| + γ) / 2
    have hρ_lt : ρ < γ := by dsimp [ρ]; linarith
    let S : Set (ℝ × Metric.sphere (0 : E3) 1) := Metric.closedBall 0 ρ ×ˢ Set.univ
    have hS_comp : IsCompact S := (isCompact_closedBall 0 ρ).prod isCompact_univ
    have hS_sub : S ⊆ Metric.ball (0 : ℝ) γ ×ˢ Set.univ := fun p hp ↦
      ⟨Metric.closedBall_subset_ball hρ_lt hp.1, Set.mem_univ _⟩
    obtain ⟨M_K, hM_K⟩ := (hS_comp.prod isCompact_Icc).exists_bound_of_continuousOn
      (hK_cont.mono (Set.prod_mono hS_sub Subset.rfl))
    have hK_on : ContinuousOn (fun p ↦ ∫ t in Set.Ioc (0 : ℝ) 1, K p t) S := by
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M_K)
        (fun p hp ↦ ?_) (fun p hp ↦ ?_) (integrableOn_const (by simp)) ?_
      · exact ((hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hS_sub hp, ht⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hM_K (p, t) ⟨hp, Set.Ioc_subset_Icc_self ht⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun p hp ↦ ⟨hS_sub hp, Set.Ioc_subset_Icc_self ht⟩
    have hg_eq_S : Set.EqOn g (fun p ↦ ∫ t in Set.Ioc (0 : ℝ) 1, K p t) S := fun p _ ↦ by
      dsimp only [g, K]
      rw [intervalIntegral.integral_of_le zero_le_one]
    have hp₀_int : p₀ ∈ interior S := by
      rw [interior_prod_eq, interior_univ, Set.mem_prod]
      refine ⟨?_, Set.mem_univ _⟩
      rw [mem_interior_iff_mem_nhds]
      exact Metric.closedBall_mem_nhds_of_mem (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; dsimp [ρ]; linarith)
    exact ((hK_on.congr hg_eq_S).continuousAt (mem_interior_iff_mem_nhds.mp hp₀_int)
      |>.continuousWithinAt)
  have hderiv0 : fderiv ℝ f 0 =
      (fderiv ℝ (φ ∘ torusCoverE) (ψLift (u, 0))).comp (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0) := by
    have hψ_at : DifferentiableAt ℝ (fun y' ↦ ψLift (u, y')) 0 :=
      (hψ_an 0 (Metric.mem_ball_self hγ)).differentiableAt
    have hφ_at : DifferentiableAt ℝ (φ ∘ torusCoverE) (ψLift (u, 0)) :=
      (contMDiffAt_comp_torusCoverE_iff.mpr (hφ (torusCoverE (ψLift (u, 0))))).differentiableAt
    exact (hφ_at.hasFDerivAt.comp 0 hψ_at.hasFDerivAt).fderiv
  refine ⟨g, hg_cont, fun ν ↦ hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun r hr ↦ ⟨hr, Set.mem_univ ν⟩, fun r hr ν ↦ ?_⟩
  have hy_mem : r • ν.1 ∈ Metric.ball (0 : E3) γ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere ν, mul_one]
    simpa [Metric.mem_ball, dist_zero_right] using hr
  have htay := taylor_order_one_ball hf_cd hy_mem
  have hlin : fderiv ℝ f 0 (r • ν.1) =
      (∑ i : Fin 3,
        (fderiv ℝ (φ ∘ torusCoverE) (ψLift (u, 0))) (euclidToFin3.symm (Pi.single i 1)) *
          ∑ j : Fin 3,
            ((fderiv ℝ (fun y' ↦ ψLift (u, y')) 0)
              (euclidToFin3.symm (Pi.single j 1)) i) * ν.1 j) * r := by
    rw [map_smul, smul_eq_mul, hderiv0, ContinuousLinearMap.comp_apply,
      clm_comp_apply_sphere_eq_sum ν.1, mul_comm]
  have hquad : (∫ t in (0 : ℝ)..1,
      (1 - t) * fderiv ℝ (fderiv ℝ f) (t • (r • ν.1)) (r • ν.1) (r • ν.1)) = g (r, ν) * r ^ 2 := by
    have hterm : ∀ t : ℝ,
        (1 - t) * fderiv ℝ (fderiv ℝ f) (t • (r • ν.1)) (r • ν.1) (r • ν.1) =
          r ^ 2 * ((1 - t) * fderiv ℝ (fderiv ℝ f) ((t * r) • ν.1) ν.1 ν.1) := fun t ↦ by
      simp only [smul_smul, map_smul, smul_apply, smul_eq_mul]
      ring
    simp_rw [hterm, intervalIntegral.integral_const_mul]
    dsimp only [g]
    ring
  rw [← hψ_0]
  change f (r • ν.1) = f 0 + _ + g (r, ν) * r ^ 2
  rw [htay, hlin, hquad]

private theorem enorm_div_real_sq (a b : ℝ) :
    ‖a / b‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2 / b ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, div_pow]

/-- Polar-coordinate representation Eq. (2.14) (label: `asymptotics1`) of the local $L^2$-norm
of $\varphi(s) / (M(p) - w(p, s))$ on a Morse ball
$U = \mathrm{torusCoverE}(\psi_{\mathrm{Lift}}(u, B(0, \gamma)))$. -/
theorem lintegral_morseBall_inv_norm_pow_four_eq_sphereAvg {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} (hφ : Continuous φ) {u : E3} {γ : ℝ}
    {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ))
    (hψ_pi : (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ ⊆ Metric.ball (ψLift (u, 0)) Real.pi)
    (hψ_inj : Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ))
    (hψ_norm : ∀ y ∈ Metric.ball (0 : E3) γ,
      w (torusCoverE u, torusCoverE (ψLift (u, y))) =
        spectralMax w (torusCoverE u) - ‖y‖ ^ 2)
    (hψ_det : ∀ y ∈ Metric.ball (0 : E3) γ,
      0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det) :
    ∫⁻ s in torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ),
        ‖φ s / (spectralMax w (torusCoverE u) - w (torusCoverE u, s))‖ₑ ^ 2 ∂volume =
      ∫⁻ r in Set.Ioo 0 γ, ENNReal.ofReal (sphereAvg φ ψLift u r / r ^ 2) := by
  classical
  let p := torusCoverE u
  let M_p := spectralMax w p
  let ψu : E3 → E3 := fun y ↦ ψLift (u, y)
  let dens : E3 → ℝ := fun y ↦
    (φ (torusCoverE (ψu y))) ^ 2 * (fderiv ℝ ψu y).toLinearMap.det
  let H : E3 → ℝ≥0∞ := (Metric.ball (0 : E3) γ).indicator fun y ↦
    ENNReal.ofReal (dens y / ‖y‖ ^ 4)
  have hψu_cont : ContinuousOn ψu (Metric.ball 0 γ) := hψ_an.continuousOn
  have hfd_meas : Measurable (fun y : E3 ↦ (fderiv ℝ ψu y).toLinearMap.det) :=
    ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ ψu)
  have hψu_meas : Measurable (fun y : E3 ↦
      if y ∈ Metric.ball (0 : E3) γ then ψu y else 0) :=
    ContinuousOn.measurable_piecewise hψu_cont continuousOn_const Metric.isOpen_ball.measurableSet
  have hH_eq : H = (Metric.ball (0 : E3) γ).indicator fun y ↦
      ENNReal.ofReal (((φ (torusCoverE (if y ∈ Metric.ball (0 : E3) γ then ψu y else 0))) ^ 2 *
        (fderiv ℝ ψu y).toLinearMap.det) / ‖y‖ ^ 4) := by
    ext y
    dsimp only [H]
    by_cases hy : y ∈ Metric.ball (0 : E3) γ
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      simp only [hy, ↓reduceIte, dens]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  have hH_meas : Measurable H := by
    rw [hH_eq]
    refine Measurable.indicator (Measurable.ennreal_ofReal ?_) Metric.isOpen_ball.measurableSet
    have h1 : Measurable fun y ↦
        (φ (torusCoverE (if y ∈ Metric.ball (0 : E3) γ then ψu y else 0))) ^ 2 :=
      ((hφ.pow 2).comp continuous_torusCoverE).measurable.comp hψu_meas
    exact (h1.mul hfd_meas).div (continuous_norm.pow 4).measurable
  have hleft :
      ∫⁻ s in torusCoverE '' (ψu '' Metric.ball 0 γ),
          ‖φ s / (M_p - w (p, s))‖ₑ ^ 2 ∂volume =
        ∫⁻ y : E3, H y ∂volume := by
    rw [setLIntegral_image_torusCoverE le_rfl hψ_pi
        (fun s ↦ ‖φ s / (M_p - w (p, s))‖ₑ ^ 2),
      MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        Metric.isOpen_ball.measurableSet
        (fun y hy ↦ (hψ_an y hy).differentiableAt.hasFDerivAt.hasFDerivWithinAt) hψ_inj
        (fun x ↦ ‖φ (torusCoverE x) / (M_p - w (p, torusCoverE x))‖ₑ ^ 2)]
    dsimp only [H]
    rw [MeasureTheory.lintegral_indicator Metric.isOpen_ball.measurableSet]
    refine MeasureTheory.setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
    have hdet_pos := hψ_det y hy
    rw [ContinuousLinearMap.det, abs_of_pos hdet_pos,
      enorm_div_real_sq, hψ_norm y hy, show M_p - (M_p - ‖y‖ ^ 2) = ‖y‖ ^ 2 by ring,
      ← pow_mul, show 2 * 2 = 4 by rfl, ← ENNReal.ofReal_mul hdet_pos.le]
    refine congrArg ENNReal.ofReal ?_
    dsimp only [dens]
    ring
  rw [hleft, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hH_meas]
  let F : Metric.sphere (0 : E3) 1 → ℝ → ℝ≥0∞ := fun ν r ↦
    ENNReal.ofReal (r ^ (Module.finrank ℝ E3 - 1)) * H (r • ν.1)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm1 : Measurable fun p : Metric.sphere (0 : E3) 1 × ℝ ↦
        ENNReal.ofReal (p.2 ^ (Module.finrank ℝ E3 - 1)) :=
      (continuous_snd.pow _).measurable.ennreal_ofReal
    have hm2 : Measurable fun p : Metric.sphere (0 : E3) 1 × ℝ ↦ H (p.2 • p.1.1) :=
      hH_meas.comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable
    exact hm1.mul hm2
  rw [MeasureTheory.lintegral_lintegral_swap hF_meas.aemeasurable]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫⁻ ν : Metric.sphere (0 : E3) 1, F ν r ∂(volume : Measure E3).toSphere) =
        (Set.Ioo 0 γ).indicator
          (fun r ↦ ENNReal.ofReal (sphereAvg φ ψLift u r / r ^ 2)) r := by
    intro r hr
    have hr_pos : 0 < r := hr
    by_cases hr_lt : r < γ
    · have hr_mem : r ∈ Set.Ioo 0 γ := ⟨hr_pos, hr_lt⟩
      rw [Set.indicator_of_mem hr_mem]
      have hmem_ball : ∀ ν : Metric.sphere (0 : E3) 1, r • ν.1 ∈ Metric.ball (0 : E3) γ := by
        intro ν
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
          norm_eq_of_mem_sphere ν, mul_one]
        exact hr_lt
      have hsph_eq : ∀ ν : Metric.sphere (0 : E3) 1,
          F ν r = ENNReal.ofReal (dens (r • ν.1) / r ^ 2) := fun ν ↦ by
        have hnorm4 : ‖r • ν.1‖ ^ 4 = r ^ 4 := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere ν, mul_one]
        dsimp only [F, H]
        rw [finrank_euclideanSpace_fin, show 3 - 1 = 2 by rfl,
          Set.indicator_of_mem (hmem_ball ν), hnorm4, ← ENNReal.ofReal_mul (sq_nonneg r)]
        refine congrArg ENNReal.ofReal ?_
        field_simp [hr_pos.ne']
      have hψ_comp : Continuous (fun ν : Metric.sphere (0 : E3) 1 ↦ ψu (r • ν.1)) :=
        hψu_cont.comp_continuous (Continuous.const_smul continuous_subtype_val r) hmem_ball
      have hfd_comp : Continuous (fun ν : Metric.sphere (0 : E3) 1 ↦ fderiv ℝ ψu (r • ν.1)) :=
        hψ_an.fderiv.continuousOn.comp_continuous
          (Continuous.const_smul continuous_subtype_val r) hmem_ball
      have hcont_ν : Continuous (fun ν : Metric.sphere (0 : E3) 1 ↦ dens (r • ν.1) / r ^ 2) :=
        ((((hφ.comp continuous_torusCoverE).comp hψ_comp).pow 2).mul
          (ContinuousLinearMap.continuous_det.comp hfd_comp)).div_const (r ^ 2)
      have hnn_ν : ∀ ν : Metric.sphere (0 : E3) 1, 0 ≤ dens (r • ν.1) / r ^ 2 := fun ν ↦
        div_nonneg (mul_nonneg (sq_nonneg _) (hψ_det (r • ν.1) (hmem_ball ν)).le) (sq_nonneg r)
      have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (μ := (volume : Measure E3).toSphere)
        (integrableOn_univ.mp (hcont_ν.continuousOn.integrableOn_compact isCompact_univ))
        (ae_of_all _ hnn_ν)
      rw [MeasureTheory.lintegral_congr hsph_eq, ← hof]
      refine congrArg ENNReal.ofReal ?_
      rw [sphereAvg_def]
      change ∫ ν : Metric.sphere (0 : E3) 1, dens (r • ν.1) * (r ^ 2)⁻¹
          ∂(volume : Measure E3).toSphere =
        (∫ ν : Metric.sphere (0 : E3) 1, dens (r • ν.1) ∂(volume : Measure E3).toSphere) / r ^ 2
      rw [integral_mul_const, div_eq_mul_inv]
    · have hnot : r ∉ Set.Ioo 0 γ := fun h ↦ hr_lt h.2
      rw [Set.indicator_of_notMem hnot]
      have hzero : ∀ ν : Metric.sphere (0 : E3) 1, F ν r = 0 := fun ν ↦ by
        have hnmem : r • ν.1 ∉ Metric.ball (0 : E3) γ := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
            norm_eq_of_mem_sphere ν, mul_one]
          exact hr_lt
        dsimp only [F, H]
        rw [Set.indicator_of_notMem hnmem, mul_zero]
      rw [MeasureTheory.lintegral_congr hzero, lintegral_zero]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner,
    MeasureTheory.lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset Set.Ioo_subset_Ioi_self]

/-- Divergence in Eq. (2.14) (label: `asymptotics1`): if $\varphi(\mathbf{q}_0(p)) \neq 0$, then
the local $L^2$-norm integral of $\varphi(s)/(M(p)-w(p,s))$ over the Morse ball $U$ equals
$\top$. -/
theorem lintegral_morseBall_inv_norm_pow_four_eq_top {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ) {u : E3} {γ : ℝ}
    (hγ : 0 < γ) {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ))
    (hψ_0 : torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u))
    (hψ_pi : (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ ⊆ Metric.ball (ψLift (u, 0)) Real.pi)
    (hψ_inj : Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ))
    (hψ_norm : ∀ y ∈ Metric.ball (0 : E3) γ,
      w (torusCoverE u, torusCoverE (ψLift (u, y))) =
        spectralMax w (torusCoverE u) - ‖y‖ ^ 2)
    (hψ_det : ∀ y ∈ Metric.ball (0 : E3) γ,
      0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det)
    (hφ_ne : φ (canonicalMaxPoint w (torusCoverE u)) ≠ 0) :
    ∫⁻ s in torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ),
        ‖φ s / (spectralMax w (torusCoverE u) - w (torusCoverE u, s))‖ₑ ^ 2 ∂volume = ⊤ := by
  rw [lintegral_morseBall_inv_norm_pow_four_eq_sphereAvg hφ.continuous hψ_an hψ_pi hψ_inj
    hψ_norm hψ_det]
  let dens : E3 → ℝ := fun y ↦
    (φ (torusCoverE (ψLift (u, y)))) ^ 2 *
      (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det
  have hdens_cont : ContinuousOn dens (Metric.closedBall 0 (γ / 2)) := by
    have hsub : Metric.closedBall (0 : E3) (γ / 2) ⊆ Metric.ball (0 : E3) γ :=
      Metric.closedBall_subset_ball (half_lt_self hγ)
    exact ((((hφ.continuous.pow 2).comp continuous_torusCoverE).continuousOn.comp
      (hψ_an.continuousOn.mono hsub) (Set.mapsTo_univ _ _))).mul
      (ContinuousLinearMap.continuous_det.continuousOn.comp
        (hψ_an.fderiv.continuousOn.mono hsub) (Set.mapsTo_univ _ _))
  have hsph_eq : sphereAvg φ ψLift u = fun r ↦
      ∫ ν : Metric.sphere (0 : E3) 1, dens (r • ν.1) ∂(volume : Measure E3).toSphere :=
    funext fun r ↦ sphereAvg_def φ ψLift u r
  have hsph_cont : ContinuousOn (sphereAvg φ ψLift u) (Set.Icc 0 (γ / 2)) := by
    rw [hsph_eq]
    exact hdens_cont.integral_toSphere_smul (μ := (volume : Measure E3))
  have hsph0 : sphereAvg φ ψLift u 0 =
      (4 * Real.pi) * (φ (canonicalMaxPoint w (torusCoverE u))) ^ 2 *
        (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det := by
    rw [sphereAvg_def]
    have hconst : ∀ ν : Metric.sphere (0 : E3) 1,
        (φ (torusCoverE (ψLift (u, (0 : ℝ) • ν.1)))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) ((0 : ℝ) • ν.1)).toLinearMap.det =
        (φ (canonicalMaxPoint w (torusCoverE u))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det := fun ν ↦ by
      rw [zero_smul, hψ_0]
    simp_rw [hconst, integral_const, smul_eq_mul, toSphere_real_univ_E3]
    ring
  have hsph0_pos : 0 < sphereAvg φ ψLift u 0 := by
    rw [hsph0]
    exact mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hφ_ne))
      (hψ_det 0 (Metric.mem_ball_self hγ))
  let c : ℝ := sphereAvg φ ψLift u 0 / 2
  have hc_pos : 0 < c := half_pos hsph0_pos
  have hlim := (hsph_cont 0 ⟨le_rfl, (half_pos hγ).le⟩).tendsto
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (Ici_mem_nhds (half_lt_self hsph0_pos)))
  let ε : ℝ := min δ (γ / 2)
  have hε_pos : 0 < ε := lt_min hδ_pos (half_pos hγ)
  have hε_le : ε ≤ γ := (min_le_right _ _).trans (half_lt_self hγ).le
  rw [eq_top_iff, ← lintegral_Ioo_const_div_sq_eq_top hc_pos hε_pos]
  refine (MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_).trans
    (MeasureTheory.lintegral_mono_set (Set.Ioo_subset_Ioo_right hε_le))
  have hr_mem : r ∈ Metric.ball (0 : ℝ) δ ∩ Set.Icc 0 (γ / 2) :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1] using
        hr.2.trans_le (min_le_left _ _),
      ⟨hr.1.le, (hr.2.trans_le (min_le_right _ _)).le⟩⟩
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hδ_sub hr_mem) (sq_nonneg r))

/-- Finiteness in Eq. (2.14) (label: `asymptotics1`): if $\varphi(\mathbf{q}_0(p)) = 0$, then
the local $L^2$-norm integral of $\varphi(s)/(M(p)-w(p,s))$ over the Morse ball $U$ is finite
(`< ⊤`). -/
theorem lintegral_morseBall_inv_norm_pow_four_lt_top {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} (hφ : ContMDiff torusModel 𝓘(ℝ) ω φ) {u : E3} {γ : ℝ}
    (hγ : 0 < γ) {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ))
    (hψ_0 : torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u))
    (hψ_pi : (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ ⊆ Metric.ball (ψLift (u, 0)) Real.pi)
    (hψ_inj : Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ))
    (hψ_norm : ∀ y ∈ Metric.ball (0 : E3) γ,
      w (torusCoverE u, torusCoverE (ψLift (u, y))) =
        spectralMax w (torusCoverE u) - ‖y‖ ^ 2)
    (hψ_det : ∀ y ∈ Metric.ball (0 : E3) γ,
      0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det)
    (hφ_zero : φ (canonicalMaxPoint w (torusCoverE u)) = 0) :
    ∫⁻ s in torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ),
        ‖φ s / (spectralMax w (torusCoverE u) - w (torusCoverE u, s))‖ₑ ^ 2 ∂volume < ⊤ := by
  let p := torusCoverE u
  let M_p := spectralMax w p
  let ψu : E3 → E3 := fun y ↦ ψLift (u, y)
  let U : Set Torus3 := torusCoverE '' (ψu '' Metric.ball 0 γ)
  let U₁ : Set Torus3 := torusCoverE '' (ψu '' Metric.ball 0 (γ / 2))
  let F_s : Torus3 → ℝ≥0∞ := fun s ↦ ‖φ s / (M_p - w (p, s))‖ₑ ^ 2
  have hU₁_open : IsOpen U₁ := by
    have hψ_open1 : IsOpen (ψu '' Metric.ball 0 (γ / 2)) :=
      isOpen_image_of_analytic Metric.isOpen_ball
        (hψ_an.mono (Metric.ball_subset_ball (half_lt_self hγ).le))
        fun y hy ↦ isInvertible_of_det_pos
          (hψ_det y (Metric.ball_subset_ball (half_lt_self hγ).le hy))
    exact isOpen_image_torusCoverE hψ_open1
  have hU_split : (∫⁻ s in U, F_s s ∂volume) ≤
      (∫⁻ s in U₁, F_s s ∂volume) + (∫⁻ s in U \ U₁, F_s s ∂volume) := by
    have hsub : U ⊆ U₁ ∪ (U \ U₁) := fun s hs ↦ by
      by_cases h1 : s ∈ U₁
      · exact Or.inl h1
      · exact Or.inr ⟨hs, h1⟩
    exact (MeasureTheory.lintegral_mono_set hsub).trans (MeasureTheory.lintegral_union_le _ _ _)
  have hpart1 : (∫⁻ s in U₁, F_s s ∂volume) < ⊤ := by
    have hψ₁_pi : ψu '' Metric.ball 0 (γ / 2) ⊆ Metric.ball (ψLift (u, 0)) Real.pi :=
      (Set.image_mono (Metric.ball_subset_ball (half_lt_self hγ).le)).trans hψ_pi
    have hψ₁_inj : Set.InjOn ψu (Metric.ball 0 (γ / 2)) :=
      hψ_inj.mono (Metric.ball_subset_ball (half_lt_self hγ).le)
    obtain ⟨B, hB_pos, hB⟩ := formFactor_morse_taylor_asymptotic hφ hγ hψ_an hψ_0
    have hdet_cont : ContinuousOn (fun y : E3 ↦ (fderiv ℝ ψu y).toLinearMap.det)
        (Metric.closedBall 0 (γ / 2)) :=
      ContinuousLinearMap.continuous_det.continuousOn.comp
        (hψ_an.fderiv.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hγ)))
        (Set.mapsTo_univ _ _)
    obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall (0 : E3) (γ / 2)).exists_bound_of_continuousOn
      hdet_cont
    let D : ℝ := max D₀ 0
    rw [setLIntegral_image_torusCoverE le_rfl hψ₁_pi F_s,
      MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        Metric.isOpen_ball.measurableSet
        (fun y hy ↦ (hψ_an y (Metric.ball_subset_ball (half_lt_self hγ).le hy)).differentiableAt
          |>.hasFDerivAt.hasFDerivWithinAt) hψ₁_inj (fun x ↦ F_s (torusCoverE x))]
    refine (MeasureTheory.setLIntegral_mono' Metric.isOpen_ball.measurableSet
        fun y hy ↦ ?_).trans_lt (lintegral_ball_inv_norm_sq_lt_top (γ / 2) (D * B ^ 2))
    have hy_full : y ∈ Metric.ball (0 : E3) γ := Metric.ball_subset_ball (half_lt_self hγ).le hy
    have hdet_pos := hψ_det y hy_full
    have hdet_le : (fderiv ℝ ψu y).toLinearMap.det ≤ D :=
      (le_abs_self _).trans ((hD₀ y (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _))
    have hφ_bd : |φ (torusCoverE (ψu y))| ≤ B * ‖y‖ := by
      simpa [hφ_zero] using hB y hy_full
    have hφ_sq : (φ (torusCoverE (ψu y))) ^ 2 ≤ B ^ 2 * ‖y‖ ^ 2 := by
      rw [← sq_abs (φ (torusCoverE (ψu y)))]
      calc |φ (torusCoverE (ψu y))| ^ 2 ≤ (B * ‖y‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hφ_bd 2
        _ = B ^ 2 * ‖y‖ ^ 2 := by ring
    dsimp only [F_s]
    rw [ContinuousLinearMap.det, abs_of_pos hdet_pos, enorm_div_real_sq, hψ_norm y hy_full,
      show M_p - (M_p - ‖y‖ ^ 2) = ‖y‖ ^ 2 by ring, ← ENNReal.ofReal_mul hdet_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hyn : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
      calc (fderiv ℝ ψu y).toLinearMap.det * ((φ (torusCoverE (ψu y))) ^ 2 / (‖y‖ ^ 2) ^ 2)
          ≤ D * ((B ^ 2 * ‖y‖ ^ 2) / (‖y‖ ^ 2) ^ 2) :=
            mul_le_mul hdet_le (div_le_div_of_nonneg_right hφ_sq (sq_nonneg _))
              (div_nonneg (sq_nonneg _) (sq_nonneg _)) (le_max_right _ _)
        _ = (D * B ^ 2) / ‖y‖ ^ 2 := by field_simp [hyn.ne']
  have hpart2 : (∫⁻ s in U \ U₁, F_s s ∂volume) < ⊤ := by
    obtain ⟨Cφ, hCφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hU_meas : MeasurableSet (U \ U₁) := by
      have hψ_open : IsOpen (ψu '' Metric.ball 0 γ) :=
        isOpen_image_of_analytic Metric.isOpen_ball hψ_an fun y hy ↦
          isInvertible_of_det_pos (hψ_det y hy)
      exact (isOpen_image_torusCoverE hψ_open).measurableSet.diff hU₁_open.measurableSet
    refine (MeasureTheory.setLIntegral_mono' hU_meas
        (g := fun _ ↦ ENNReal.ofReal (Cφ ^ 2 / ((γ / 2) ^ 2) ^ 2)) fun s hs ↦ ?_).trans_lt ?_
    · rcases hs.1 with ⟨x, ⟨y, hy_γ, rfl⟩, rfl⟩
      have hy_not : y ∉ Metric.ball (0 : E3) (γ / 2) := fun hy1 ↦
        hs.2 ⟨ψu y, ⟨y, hy1, rfl⟩, rfl⟩
      have hy_ge : γ / 2 ≤ ‖y‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hy_not
      have hw_eq : M_p - w (p, torusCoverE (ψu y)) = ‖y‖ ^ 2 := by
        rw [hψ_norm y hy_γ]; ring
      have hden_ge : (γ / 2) ^ 2 ≤ M_p - w (p, torusCoverE (ψu y)) := by
        rw [hw_eq]
        exact pow_le_pow_left₀ (half_pos hγ).le hy_ge 2
      dsimp only [F_s]
      rw [enorm_div_real_sq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hφ_sq : (φ (torusCoverE (ψu y))) ^ 2 ≤ Cφ ^ 2 := by
        rw [← sq_abs (φ (torusCoverE (ψu y)))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCφ _ (Set.mem_univ _)) 2
      exact div_le_div₀ (sq_nonneg Cφ) hφ_sq (pow_pos (sq_pos_of_pos (half_pos hγ)) 2)
        (pow_le_pow_left₀ (sq_nonneg (γ / 2)) hden_ge 2)
    · rw [MeasureTheory.setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top volume _)
  exact hU_split.trans_lt (ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩)

/-! ### $L^1(\mathbb{T}^3)$ and $L^2(\mathbb{T}^3)$ membership of `thresholdStateProfile` -/

private lemma continuous_form_and_slice {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) (p : Torus3) :
    Continuous φ ∧ Continuous (dispersionSlice w p) ∧ Continuous (fun s : Torus3 ↦ w (p, s)) := by
  obtain ⟨hφ_an, -, hw_an, -, -⟩ := hypothesis1_iff.mp hH
  have hw_p : Continuous (fun s : Torus3 ↦ w (p, s)) :=
    hw_an.continuous.comp (continuous_const.prodMk continuous_id)
  exact ⟨hφ_an.continuous, by simpa [dispersionSlice_def] using hw_p, hw_p⟩

private theorem spectralMax_eq_and_lt_of_max {w : Torus3 × Torus3 → ℝ} {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) :
    spectralMax w p = w (p, canonicalMaxPoint w p) ∧
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < spectralMax w p) ∧
      (∀ q : Torus3, w (p, q) ≤ spectralMax w p) := by
  have hle : ∀ q : Torus3, w (p, q) ≤ w (p, canonicalMaxPoint w p) := fun q ↦ by
    by_cases h : q = canonicalMaxPoint w p
    · rw [h]
    · exact (hmax_p q h).le
  have hM : spectralMax w p = w (p, canonicalMaxPoint w p) := spectralMax_eq_of_max hle
  exact ⟨hM, fun q hq ↦ hM ▸ hmax_p q hq, fun q ↦ hM ▸ hle q⟩

private lemma exists_local_morse_chart_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    ∃ (uBase : E3) (γ : ℝ) (ψLift : E3 × E3 → E3),
      torusCoverE uBase = p ∧ 0 < γ ∧
      AnalyticOnNhd ℝ (fun y ↦ ψLift (uBase, y)) (Metric.ball 0 γ) ∧
      torusCoverE (ψLift (uBase, 0)) = canonicalMaxPoint w p ∧
      Set.InjOn (fun y ↦ ψLift (uBase, y)) (Metric.ball 0 γ) ∧
      (fun y ↦ ψLift (uBase, y)) '' Metric.ball 0 γ ⊆ Metric.ball (ψLift (uBase, 0)) Real.pi ∧
      IsOpen ((fun y ↦ ψLift (uBase, y)) '' Metric.ball 0 γ) ∧
      (∀ y ∈ Metric.ball 0 γ, w (p, torusCoverE (ψLift (uBase, y))) = spectralMax w p - ‖y‖ ^ 2) ∧
      (∀ y ∈ Metric.ball 0 γ, (fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y).IsInvertible ∧
        0 < (fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y).toLinearMap.det) ∧
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < spectralMax w p) := by
  obtain ⟨uBase, rfl⟩ := torusCoverE_surjective p
  obtain ⟨r₀, hr₀_pos, γ, hγ_pos, _, _, _, _, _, _, ψLift, _, _, _, _, hψ_an_prod, _, _, _,
      hloc, _⟩ :=
    exists_pizzetti_resolvent_data hH (δ := dist (torusCoverE uBase) p₀ + 1)
      (Metric.mem_ball.mpr (lt_add_one _)) hmax_p hhess_p
  obtain ⟨hψ_0, hψ_inj, hψ_pi, hψ_open, hψ_norm, hψ_diff, hlt, _⟩ :=
    hloc uBase (Metric.mem_ball_self hr₀_pos)
  refine ⟨uBase, γ, ψLift, rfl, hγ_pos, ?_, hψ_0, hψ_inj, hψ_pi, hψ_open, hψ_norm, hψ_diff, hlt⟩
  exact fun y hy ↦ (hψ_an_prod (uBase, y) ⟨Metric.mem_ball_self hr₀_pos, hy⟩).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl

private theorem integrable_inv_spectralMax_sub_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    Integrable (fun s : Torus3 ↦ (spectralMax w p - w (p, s))⁻¹) volume := by
  obtain ⟨-, -, hw_p⟩ := continuous_form_and_slice hH p
  let f : Torus3 → ℝ := fun s ↦ (spectralMax w p - w (p, s))⁻¹
  have haesm : AEStronglyMeasurable f volume :=
    (continuous_const.sub hw_p).measurable.inv.aestronglyMeasurable
  obtain ⟨uBase, γ, ψLift, rfl, hγ_pos, hψ_an, hψ_0, hψ_inj, hψ_pi, _, hψ_norm, hψ_diff, hlt⟩ :=
    exists_local_morse_chart_of_max hH hmax_p hhess_p
  let ψu : E3 → E3 := fun y ↦ ψLift (uBase, y)
  have hsub_half : Metric.ball (0 : E3) (γ / 2) ⊆ Metric.ball 0 γ :=
    Metric.ball_subset_ball (half_lt_self hγ_pos).le
  let U₁ : Set Torus3 := torusCoverE '' (ψu '' Metric.ball 0 (γ / 2))
  have hU₁_open : IsOpen U₁ := isOpen_image_torusCoverE (isOpen_image_of_analytic
    Metric.isOpen_ball (hψ_an.mono hsub_half) fun y hy ↦ (hψ_diff y (hsub_half hy)).1)
  have hpart1 : (∫⁻ s in U₁, ‖f s‖ₑ ∂volume) < ⊤ := by
    have hdet_cont : ContinuousOn (fun y : E3 ↦ (fderiv ℝ ψu y).toLinearMap.det)
        (Metric.closedBall 0 (γ / 2)) :=
      ContinuousLinearMap.continuous_det.continuousOn.comp
        (hψ_an.fderiv.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hγ_pos)))
        (Set.mapsTo_univ _ _)
    obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall (0 : E3) (γ / 2)).exists_bound_of_continuousOn
      hdet_cont
    let D : ℝ := max D₀ 0
    rw [setLIntegral_image_torusCoverE le_rfl ((Set.image_mono hsub_half).trans hψ_pi)
        (fun s ↦ ‖f s‖ₑ),
      MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        Metric.isOpen_ball.measurableSet
        (fun y hy ↦ (hψ_an y (hsub_half hy)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
        (hψ_inj.mono hsub_half) (fun x ↦ ‖f (torusCoverE x)‖ₑ)]
    refine (MeasureTheory.setLIntegral_mono' Metric.isOpen_ball.measurableSet
        fun y hy ↦ ?_).trans_lt (lintegral_ball_inv_norm_sq_lt_top (γ / 2) D)
    have hy_full := hsub_half hy
    have hdet_pos := (hψ_diff y hy_full).2
    have hdet_le : (fderiv ℝ ψu y).toLinearMap.det ≤ D :=
      (le_abs_self _).trans ((hD₀ y (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _))
    have hden_eq : f (torusCoverE (ψu y)) = (‖y‖ ^ 2)⁻¹ := by
      dsimp only [f]; rw [hψ_norm y hy_full, sub_sub_cancel]
    rw [ContinuousLinearMap.det, abs_of_pos hdet_pos, hden_eq, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), ← ENNReal.ofReal_mul hdet_pos.le,
      ← div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hdet_le (sq_nonneg _))
  have hpart2 : (∫⁻ s in U₁ᶜ, ‖f s‖ₑ ∂volume) < ⊤ := by
    have hq₀_U₁ : canonicalMaxPoint w (torusCoverE uBase) ∈ U₁ :=
      ⟨ψu 0, ⟨0, Metric.mem_ball_self (half_pos hγ_pos), rfl⟩, hψ_0⟩
    have hcont_c : ContinuousOn f U₁ᶜ := (continuous_const.sub hw_p).continuousOn.inv₀
      fun s hs ↦ sub_ne_zero.mpr (hlt s fun hsq ↦ hs (hsq ▸ hq₀_U₁)).ne'
    exact hasFiniteIntegral_iff_eNorm.mp
      (hcont_c.integrableOn_compact hU₁_open.isClosed_compl.isCompact).hasFiniteIntegral
  refine ⟨haesm, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [← MeasureTheory.lintegral_add_compl (fun s ↦ ‖f s‖ₑ) hU₁_open.measurableSet]
  exact ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩

/-- Integrability (`Integrable`) of `thresholdStateProfile φ w p C` on $\mathbb{T}^3$ whenever
$w_p$ has a unique non-degenerate global maximum at $\mathbf{q}_0(p)$. -/
theorem integrable_thresholdStateProfile_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (C : ℂ) :
    Integrable (thresholdStateProfile φ w p C) volume := by
  obtain ⟨hφ_cont, -, hw_p⟩ := continuous_form_and_slice hH p
  obtain ⟨_, _, hle⟩ := spectralMax_eq_and_lt_of_max hmax_p
  obtain ⟨C_φ, hC_φ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_cont.continuousOn
  have haesm : AEStronglyMeasurable (thresholdStateProfile φ w p C) volume := by
    rw [thresholdStateProfile_def]
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp hφ_cont)).measurable.div
      (continuous_const.sub (Complex.continuous_ofReal.comp hw_p)).measurable).aestronglyMeasurable
  refine ((integrable_inv_spectralMax_sub_of_max hH hmax_p hhess_p).const_mul
    (‖C‖ * |couplingThreshold φ w p| * max C_φ 0)).mono' haesm
      (Filter.Eventually.of_forall fun s ↦ ?_)
  have hnn : 0 ≤ spectralMax w p - w (p, s) := sub_nonneg.mpr (hle s)
  rw [thresholdStateProfile_apply, ← Complex.ofReal_sub, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hnn, div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hC_φ s (Set.mem_univ s)).trans (le_max_left _ _))
      (by positivity)) (inv_nonneg.mpr hnn)

/-- `thresholdStateProfile φ w p C` always belongs to $L^1(\mathbb{T}^3)$ when $w_p$ has a
unique non-degenerate global maximum at $\mathbf{q}_0(p)$. -/
theorem thresholdStateProfile_memLp_one_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (C : ℂ) :
    MemLp (thresholdStateProfile φ w p C) 1 volume :=
  memLp_one_iff_integrable.mpr (integrable_thresholdStateProfile_of_max hH hmax_p hhess_p C)

private theorem lintegral_profile_quot_sq_eq_top_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (hφ_ne : φ (canonicalMaxPoint w p) ≠ 0) :
    ∫⁻ s : Torus3, ‖φ s / (spectralMax w p - w (p, s))‖ₑ ^ 2 ∂volume = ⊤ := by
  obtain ⟨hφ_an, -, -, -, -⟩ := hypothesis1_iff.mp hH
  obtain ⟨uBase, γ, ψLift, rfl, hγ_pos, hψ_an, hψ_0, hψ_inj, hψ_pi, _, hψ_norm, hψ_diff, _⟩ :=
    exists_local_morse_chart_of_max hH hmax_p hhess_p
  rw [eq_top_iff, ← lintegral_morseBall_inv_norm_pow_four_eq_top hφ_an hγ_pos hψ_an hψ_0 hψ_pi
    hψ_inj hψ_norm (fun y hy ↦ (hψ_diff y hy).2) hφ_ne]
  exact MeasureTheory.setLIntegral_le_lintegral _ _

private theorem lintegral_profile_quot_sq_lt_top_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (hφ_zero : φ (canonicalMaxPoint w p) = 0) :
    ∫⁻ s : Torus3, ‖φ s / (spectralMax w p - w (p, s))‖ₑ ^ 2 ∂volume < ⊤ := by
  obtain ⟨hφ_an, -, -, -, -⟩ := hypothesis1_iff.mp hH
  obtain ⟨-, -, hw_p⟩ := continuous_form_and_slice hH p
  obtain ⟨uBase, γ, ψLift, rfl, hγ_pos, hψ_an, hψ_0, hψ_inj, hψ_pi, hψ_open,
      hψ_norm, hψ_diff, hlt⟩ := exists_local_morse_chart_of_max hH hmax_p hhess_p
  let U : Set Torus3 := torusCoverE '' ((fun y ↦ ψLift (uBase, y)) '' Metric.ball 0 γ)
  have hU_open : IsOpen U := isOpen_image_torusCoverE hψ_open
  let F_s : Torus3 → ℝ≥0∞ := fun s ↦
    ‖φ s / (spectralMax w (torusCoverE uBase) - w (torusCoverE uBase, s))‖ₑ ^ 2
  have hpart1 : (∫⁻ s in U, F_s s ∂volume) < ⊤ :=
    lintegral_morseBall_inv_norm_pow_four_lt_top hφ_an hγ_pos hψ_an hψ_0 hψ_pi hψ_inj hψ_norm
      (fun y hy ↦ (hψ_diff y hy).2) hφ_zero
  have hpart2 : (∫⁻ s in Uᶜ, F_s s ∂volume) < ⊤ := by
    have hq₀_U : canonicalMaxPoint w (torusCoverE uBase) ∈ U :=
      ⟨ψLift (uBase, 0), ⟨0, Metric.mem_ball_self hγ_pos, rfl⟩, hψ_0⟩
    have hcont_c : ContinuousOn (fun s ↦ φ s / (spectralMax w (torusCoverE uBase) -
        w (torusCoverE uBase, s))) Uᶜ :=
      hφ_an.continuous.continuousOn.div (continuous_const.sub hw_p).continuousOn
        fun s hs ↦ sub_ne_zero.mpr (hlt s fun hsq ↦ hs (hsq ▸ hq₀_U)).ne'
    obtain ⟨K, hK⟩ := hU_open.isClosed_compl.isCompact.exists_bound_of_continuousOn hcont_c
    refine (MeasureTheory.setLIntegral_mono' hU_open.isClosed_compl.measurableSet
        (g := fun _ ↦ ENNReal.ofReal ((max K 0) ^ 2)) fun s hs ↦ ?_).trans_lt ?_
    · dsimp only [F_s]
      rw [enorm_div_real_sq, ← div_pow]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs (φ s / (spectralMax w (torusCoverE uBase) - w (torusCoverE uBase, s)))]
      have hbd : |φ s / (spectralMax w (torusCoverE uBase) - w (torusCoverE uBase, s))| ≤ K := by
        simpa only [Real.norm_eq_abs] using hK s hs
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd.trans (le_max_left _ _)) 2
    · rw [MeasureTheory.setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top volume _)
  rw [← MeasureTheory.lintegral_add_compl F_s hU_open.measurableSet]
  exact ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩

/-- Sharp $L^2(\mathbb{T}^3)$ membership criterion for `thresholdStateProfile`:
the profile lies in $L^2(\mathbb{T}^3)$ iff `C = 0` or `φ (canonicalMaxPoint w p) = 0`. -/
theorem thresholdStateProfile_memLp_two_iff_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (C : ℂ) :
    MemLp (thresholdStateProfile φ w p C) 2 volume ↔
      C = 0 ∨ φ (canonicalMaxPoint w p) = 0 := by
  have haesm : AEStronglyMeasurable (thresholdStateProfile φ w p C) volume :=
    (integrable_thresholdStateProfile_of_max hH hmax_p hhess_p C).aestronglyMeasurable
  have hmem_iff : MemLp (thresholdStateProfile φ w p C) 2 volume ↔
      ∫⁻ s : Torus3, ‖thresholdStateProfile φ w p C s‖ₑ ^ 2 ∂volume < ⊤ := by
    simpa [MemLp, ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (μ := (volume : Measure Torus3))
        (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) haesm
  let c : ℝ≥0∞ := ‖C * (couplingThreshold φ w p : ℂ)‖ₑ ^ 2
  have hc_ne_top : c ≠ ⊤ := ENNReal.pow_ne_top eNorm_ne_top
  have hnorm_eq : ∀ s : Torus3,
      ‖thresholdStateProfile φ w p C s‖ₑ ^ 2 =
        c * ‖φ s / (spectralMax w p - w (p, s))‖ₑ ^ 2 := fun s ↦ by
    rw [thresholdStateProfile_apply,
      show (C * (couplingThreshold φ w p : ℂ) * (φ s : ℂ)) /
          ((spectralMax w p : ℂ) - (w (p, s) : ℂ)) =
        (C * (couplingThreshold φ w p : ℂ)) *
          (((φ s / (spectralMax w p - w (p, s)) : ℝ) : ℂ)) by push_cast; ring,
      eNorm_mul, mul_pow, eNorm_eq_nnNorm (x := ((_ : ℝ) : ℂ)), Complex.nnNorm_real,
      ← eNorm_eq_nnNorm]
  have hint_eq : ∫⁻ s : Torus3, ‖thresholdStateProfile φ w p C s‖ₑ ^ 2 ∂volume =
      c * ∫⁻ s : Torus3, ‖φ s / (spectralMax w p - w (p, s))‖ₑ ^ 2 ∂volume := by
    simp_rw [hnorm_eq]; exact MeasureTheory.lintegral_const_mul' c _ hc_ne_top
  rw [hmem_iff, hint_eq]
  by_cases hC0 : C = 0
  · simp [c, hC0]
  · have hμ_pos := couplingThreshold_pos_of_max hH hmax_p hhess_p
    have hc_ne0 : c ≠ 0 :=
      pow_ne_zero 2 (eNorm_ne_zero.mpr (mul_ne_zero hC0 (Complex.ofReal_ne_zero.mpr hμ_pos.ne')))
    by_cases hφ0 : φ (canonicalMaxPoint w p) = 0
    · simp [hC0, hφ0, ENNReal.mul_lt_top hc_ne_top.lt_top
        (lintegral_profile_quot_sq_lt_top_of_max hH hmax_p hhess_p hφ0)]
    · rw [lintegral_profile_quot_sq_eq_top_of_max hH hmax_p hhess_p hφ0, ENNReal.mul_top hc_ne0]
      simp [hC0, hφ0]

/-- For nonzero normalizing constant $C \neq 0$, `thresholdStateProfile φ w p C ∈ L²(Torus3)`
if and only if $\varphi(\mathbf{q}_0(p)) = 0$. -/
theorem thresholdStateProfile_memLp_two_iff_ne_zero_of_max {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {C : ℂ} (hC : C ≠ 0) :
    MemLp (thresholdStateProfile φ w p C) 2 volume ↔ φ (canonicalMaxPoint w p) = 0 := by
  rw [thresholdStateProfile_memLp_two_iff_of_max hH hmax_p hhess_p C]; simp [hC]

/-! ### Kernel characterization in $L^1(\mathbb{T}^3)$ -/

/-- The threshold Fredholm determinant $\Delta(\mu, p; M(p)) = 1 - \mu \Omega(p)$ vanishes if
and only if $\mu = \mu(p)$. -/
theorem thresholdFredholmDet_eq_zero_iff_eq_couplingThreshold_of_max {φ : Torus3 → ℝ}
    {w : Torus3 × Torus3 → ℝ} {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) :
    thresholdFredholmDet φ w μ p = 0 ↔ μ = couplingThreshold φ w p := by
  have hΩ_pos := thresholdOmega_pos_of_max hH hmax_p hhess_p
  rw [thresholdFredholmDet_def, couplingThreshold_def, sub_eq_zero]
  constructor <;> intro h
  · calc μ = (1 : ℝ) * (thresholdOmega φ w p)⁻¹ := by
          rw [h, mul_assoc, mul_inv_cancel₀ hΩ_pos.ne', mul_one]
      _ = _ := one_mul _
  · rw [h, inv_mul_cancel₀ hΩ_pos.ne']

/-- Any nonzero $L^1(\mathbb{T}^3)$ solution of $(H_\mu^{(1)}(p) - M(p)) f = 0$ is a.e. equal
to `thresholdStateProfile φ w p C` with $C = \int \varphi(t) f(t) dt \neq 0$, and forces
$\Delta(\mu, p; M(p)) = 0$ and $\mu = \mu(p)$. -/
theorem threshold_solution_L1_ae_eq_profile_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {μ : ℝ} {f : TorusL1}
    (hf : friedrichsActionL1 φ w μ p f = (spectralMax w p : ℂ) • f) (hf_ne : f ≠ 0) :
    let C : ℂ := ∫ t : Torus3, (φ t : ℂ) * f t
    C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
      thresholdFredholmDet φ w μ p = 0 ∧ μ = couplingThreshold φ w p := by
  obtain ⟨hφ_cont, hw_p, _⟩ := continuous_form_and_slice hH p
  obtain ⟨_, hlt, _⟩ := spectralMax_eq_and_lt_of_max hmax_p
  let C : ℂ := ∫ t : Torus3, (φ t : ℂ) * f t
  have hae_eq : (f : Torus3 → ℂ) =ᵐ[volume] fun q ↦
      (C * (μ : ℂ) * (φ q : ℂ)) / ((spectralMax w p : ℂ) - (w (p, q) : ℂ)) := by
    filter_upwards [friedrichsActionL1_ae_of_continuous hφ_cont hw_p μ f,
      Lp.coeFn_smul (spectralMax w p : ℂ) f, ae_ne_torus3 (canonicalMaxPoint w p)]
      with q hact hsmul hq
    have hden_ne : (spectralMax w p : ℂ) - (w (p, q) : ℂ) ≠ 0 := by
      rw [sub_ne_zero, ne_eq, Complex.ofReal_inj]; exact (hlt q hq).ne'
    have hact_eq : (w (p, q) : ℂ) * f q + (μ : ℂ) * (φ q : ℂ) * C =
        (spectralMax w p : ℂ) * f q := by
      rw [hf, hsmul, Pi.smul_apply, smul_eq_mul] at hact; exact hact.symm
    exact eq_div_of_mul_eq hden_ne (by linear_combination -hact_eq)
  have hC_ne : C ≠ 0 := fun hC0 ↦ hf_ne <| Lp.ext <| by
    filter_upwards [hae_eq, Lp.coeFn_zero ℂ 1 (volume : Measure Torus3)] with q hq h0
    rw [h0]; simp [hq, hC0]
  have hC_eq : C = C * ((μ * thresholdOmega φ w p : ℝ) : ℂ) := by
    have hcongr : (fun t : Torus3 ↦ (φ t : ℂ) * f t) =ᵐ[volume]
        fun t ↦ (C * (μ : ℂ)) * (((φ t) ^ 2 / (spectralMax w p - w (p, t)) : ℝ) : ℂ) := by
      filter_upwards [hae_eq] with t ht; rw [ht]; push_cast; ring
    have h_om : (∫ t : Torus3, ((φ t ^ 2 / (spectralMax w p - w (p, t)) : ℝ) : ℂ)) =
        (thresholdOmega φ w p : ℂ) := by
      rw [thresholdOmega_def]; exact integral_ofReal (𝕜 := ℂ)
    calc C = ∫ t : Torus3, (C * (μ : ℂ)) *
          (((φ t) ^ 2 / (spectralMax w p - w (p, t)) : ℝ) : ℂ) := integral_congr_ae hcongr
      _ = C * ((μ * thresholdOmega φ w p : ℝ) : ℂ) := by
          rw [integral_const_mul, h_om]; push_cast; ring
  have hmul0 : C * ((thresholdFredholmDet φ w μ p : ℝ) : ℂ) = 0 := by
    rw [thresholdFredholmDet_def]; push_cast; rw [mul_sub, mul_one, sub_eq_zero]
    simpa [mul_assoc] using hC_eq
  have hdet0 : thresholdFredholmDet φ w μ p = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hC_ne)
  have hμ_eq : μ = couplingThreshold φ w p :=
    (thresholdFredholmDet_eq_zero_iff_eq_couplingThreshold_of_max hH hmax_p hhess_p μ).mp hdet0
  refine ⟨hC_ne, ?_, hdet0, hμ_eq⟩
  filter_upwards [hae_eq] with q hq
  rw [hq, thresholdStateProfile_apply, ← hμ_eq]

/-- At $\mu = \mu(p)$, the $L^1(\mathbb{T}^3)$ function representing `thresholdStateProfile φ w p C`
solves $H_\mu^{(1)}(p) f = M(p) f$ with $\int \varphi(t) f(t) dt = C$, is nonzero iff $C \neq 0$,
and lies in $L^2(\mathbb{T}^3)$ iff $C = 0$ or $\varphi(\mathbf{q}_0(p)) = 0$. -/
theorem thresholdStateProfile_solves_L1_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (C : ℂ) :
    let hmem : MemLp (thresholdStateProfile φ w p C) 1 volume :=
      thresholdStateProfile_memLp_one_of_max hH hmax_p hhess_p C
    let f : TorusL1 := hmem.toLp (thresholdStateProfile φ w p C)
    friedrichsActionL1 φ w (couplingThreshold φ w p) p f = (spectralMax w p : ℂ) • f ∧
      (f ≠ 0 ↔ C ≠ 0) ∧
      (MemLp f 2 volume ↔ C = 0 ∨ φ (canonicalMaxPoint w p) = 0) ∧
      (∫ t : Torus3, (φ t : ℂ) * f t) = C := by
  obtain ⟨hφ_cont, hw_p, _⟩ := continuous_form_and_slice hH p
  obtain ⟨_, hlt, _⟩ := spectralMax_eq_and_lt_of_max hmax_p
  have hΩ_pos := thresholdOmega_pos_of_max hH hmax_p hhess_p
  let hmem := thresholdStateProfile_memLp_one_of_max hH hmax_p hhess_p C
  let f : TorusL1 := hmem.toLp (thresholdStateProfile φ w p C)
  have hPhi : ∫ t : Torus3, (φ t : ℂ) * f t = C := by
    have hcongr : (fun t : Torus3 ↦ (φ t : ℂ) * f t) =ᵐ[volume]
        fun t ↦ (C * (couplingThreshold φ w p : ℂ)) *
          (((φ t) ^ 2 / (spectralMax w p - w (p, t)) : ℝ) : ℂ) := by
      filter_upwards [hmem.coeFn_toLp] with t ht
      rw [ht, thresholdStateProfile_apply]; push_cast; ring
    have h_om : (∫ t : Torus3, ((φ t ^ 2 / (spectralMax w p - w (p, t)) : ℝ) : ℂ)) =
        (thresholdOmega φ w p : ℂ) := by
      rw [thresholdOmega_def]; exact integral_ofReal (𝕜 := ℂ)
    rw [integral_congr_ae hcongr, integral_const_mul, h_om, mul_assoc, ← Complex.ofReal_mul,
      couplingThreshold_def, inv_mul_cancel₀ hΩ_pos.ne', Complex.ofReal_one, mul_one]
  have heq : friedrichsActionL1 φ w (couplingThreshold φ w p) p f = (spectralMax w p : ℂ) • f := by
    apply Lp.ext
    filter_upwards [friedrichsActionL1_ae_of_continuous hφ_cont hw_p (couplingThreshold φ w p) f,
      Lp.coeFn_smul (spectralMax w p : ℂ) f, hmem.coeFn_toLp,
      ae_ne_torus3 (canonicalMaxPoint w p)] with q hact hsmul hfq hq
    have hden_ne : (spectralMax w p : ℂ) - (w (p, q) : ℂ) ≠ 0 := by
      rw [sub_ne_zero, ne_eq, Complex.ofReal_inj]; exact (hlt q hq).ne'
    rw [hact, hPhi, hsmul, Pi.smul_apply, smul_eq_mul, hfq, thresholdStateProfile_apply]
    field_simp [hden_ne]; ring
  have hne_iff : f ≠ 0 ↔ C ≠ 0 := by
    refine ⟨fun hf0 hC0 ↦ hf0 (Lp.ext ?_), fun hC0 hf0 ↦ hC0 ?_⟩
    · filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero ℂ 1 (volume : Measure Torus3)] with q hfq h0
      dsimp only [f]
      rw [hfq, h0, thresholdStateProfile_apply, hC0]; simp
    · rw [← hPhi]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [show (f : Torus3 → ℂ) =ᵐ[volume] 0 by
        rw [hf0]; exact Lp.coeFn_zero ℂ 1 (volume : Measure Torus3)] with t ht0
      simp [ht0]
  have hl2_iff : MemLp f 2 volume ↔ C = 0 ∨ φ (canonicalMaxPoint w p) = 0 := by
    rw [memLp_congr_ae hmem.coeFn_toLp,
      thresholdStateProfile_memLp_two_iff_of_max hH hmax_p hhess_p C]
  exact ⟨heq, hne_iff, hl2_iff, hPhi⟩

/-! ### Threshold resonances (Lemma 2.5) & eigenvalues (Lemma 2.6) -/

/-- Characterization of any resonance state $f \in L^1(\mathbb{T}^3) \setminus L^2(\mathbb{T}^3)$
of $H_\mu(p)$ at $z = M(p)$ (Eq. (2.12), label: `ressolution`). -/
theorem isResonanceState_ae_eq_profile_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {μ : ℝ} {f : TorusL1} (hres : IsResonanceState φ w μ p f) :
    let C : ℂ := ∫ t : Torus3, (φ t : ℂ) * f t
    C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
      φ (canonicalMaxPoint w p) ≠ 0 ∧ thresholdFredholmDet φ w μ p = 0 ∧
      μ = couplingThreshold φ w p := by
  rw [isResonanceState_iff] at hres
  obtain ⟨hf_ne, hnot_l2, hf_eq⟩ := hres
  obtain ⟨hC_ne, hae, hdet, hμ_eq⟩ :=
    threshold_solution_L1_ae_eq_profile_of_max hH hmax_p hhess_p hf_eq hf_ne
  have hφ_ne : φ (canonicalMaxPoint w p) ≠ 0 := fun hφ0 ↦ hnot_l2 <| by
    rw [memLp_congr_ae hae,
      thresholdStateProfile_memLp_two_iff_ne_zero_of_max hH hmax_p hhess_p hC_ne]
    exact hφ0
  exact ⟨hC_ne, hae, hφ_ne, hdet, hμ_eq⟩

/-- Full equivalence characterizing when $f \in L^1(\mathbb{T}^3)$ is a resonance state of
$H_\mu(p)$ at $M(p)$ (Eq. (2.12), label: `ressolution`). -/
theorem isResonanceState_iff_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) (f : TorusL1) :
    IsResonanceState φ w μ p f ↔
      ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
        φ (canonicalMaxPoint w p) ≠ 0 ∧ μ = couplingThreshold φ w p := by
  constructor
  · intro hres
    obtain ⟨hC_ne, hae, hφ_ne, _, hμ_eq⟩ :=
      isResonanceState_ae_eq_profile_of_max hH hmax_p hhess_p hres
    exact ⟨_, hC_ne, hae, hφ_ne, hμ_eq⟩
  · rintro ⟨C, hC_ne, hae, hφ_ne, rfl⟩
    obtain ⟨heq, hne_iff, hl2_iff, _⟩ :=
      thresholdStateProfile_solves_L1_of_max hH hmax_p hhess_p C
    let hmem := thresholdStateProfile_memLp_one_of_max hH hmax_p hhess_p C
    rw [Lp.ext (hae.trans hmem.coeFn_toLp.symm), isResonanceState_iff]
    refine ⟨hne_iff.mpr hC_ne, fun hl2 ↦ ?_, heq⟩
    rcases hl2_iff.mp hl2 with rfl | hφ0 <;> exact (by contradiction)

/-- **Lemma 2.5** (label: `lresonance`) at any local non-degenerate global maximum
`p : Torus3`. -/
theorem lemma_lresonance_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) :
    List.TFAE
      [IsEnergyResonance φ w μ p,
        φ (canonicalMaxPoint w p) ≠ 0 ∧ thresholdFredholmDet φ w μ p = 0,
        φ (canonicalMaxPoint w p) ≠ 0 ∧ μ = couplingThreshold φ w p] := by
  tfae_have 1 → 2 := fun hres ↦ by
    obtain ⟨f, hf⟩ := isEnergyResonance_iff.mp hres
    obtain ⟨_, _, hφ_ne, hdet, _⟩ := isResonanceState_ae_eq_profile_of_max hH hmax_p hhess_p hf
    exact ⟨hφ_ne, hdet⟩
  tfae_have 2 → 3 := fun ⟨hφ_ne, hdet⟩ ↦
    ⟨hφ_ne, (thresholdFredholmDet_eq_zero_iff_eq_couplingThreshold_of_max
      hH hmax_p hhess_p μ).mp hdet⟩
  tfae_have 3 → 1 := fun ⟨hφ_ne, hμ⟩ ↦ by
    let hmem := thresholdStateProfile_memLp_one_of_max hH hmax_p hhess_p (1 : ℂ)
    exact isEnergyResonance_iff.mpr ⟨hmem.toLp _,
      (isResonanceState_iff_of_max hH hmax_p hhess_p μ _).mpr
        ⟨1, one_ne_zero, hmem.coeFn_toLp, hφ_ne, hμ⟩⟩
  tfae_finish

/-- **Lemma 2.5** (label: `lresonance`) on any branch neighborhood `Metric.ball p₀ δ`. -/
theorem lemma_lresonance_of_branch {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {δ : ℝ}
    (hbranch : ∀ p ∈ Metric.ball p₀ δ,
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
      (∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
        TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)) :
    ∀ p ∈ Metric.ball p₀ δ, ∀ μ : ℝ,
      List.TFAE
        [IsEnergyResonance φ w μ p,
          φ (canonicalMaxPoint w p) ≠ 0 ∧ thresholdFredholmDet φ w μ p = 0,
          φ (canonicalMaxPoint w p) ≠ 0 ∧ μ = couplingThreshold φ w p] ∧
      (∀ f : TorusL1, IsResonanceState φ w μ p f ↔
        ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
          φ (canonicalMaxPoint w p) ≠ 0 ∧ μ = couplingThreshold φ w p) :=
  fun p hp μ ↦ ⟨lemma_lresonance_of_max hH (hbranch p hp).1 (hbranch p hp).2 μ,
    isResonanceState_iff_of_max hH (hbranch p hp).1 (hbranch p hp).2 μ⟩

/-- **Lemma 2.5** (label: `lresonance`) combined with Lemma 2.1:
there exists $\delta > 0$ such that on $U_\delta(p_0)$, the threshold resonance equivalences and
resonance profile Eq. (2.12) (label: `ressolution`) hold. -/
theorem lemma_lresonance {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) :
    ∃ δ > 0, canonicalMaxPoint w p₀ = q₀ ∧
      ∀ p ∈ Metric.ball p₀ δ, ∀ μ : ℝ,
        List.TFAE
          [IsEnergyResonance φ w μ p,
            φ (canonicalMaxPoint w p) ≠ 0 ∧ thresholdFredholmDet φ w μ p = 0,
            φ (canonicalMaxPoint w p) ≠ 0 ∧ μ = couplingThreshold φ w p] ∧
        (∀ f : TorusL1, IsResonanceState φ w μ p f ↔
          ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
            φ (canonicalMaxPoint w p) ≠ 0 ∧ μ = couplingThreshold φ w p) := by
  obtain ⟨δ, hδ_pos, hq₀, _, _, hbranch⟩ := exists_nondegenerate_max_branch hH
  exact ⟨δ, hδ_pos, hq₀,
    lemma_lresonance_of_branch hH fun p hp ↦ ⟨(hbranch p hp).2.1, (hbranch p hp).2.2.2⟩⟩

/-- Characterization of any threshold eigenvector $f \in L^2(\mathbb{T}^3)$ of $H_\mu(p)$ at
$z = M(p)$ (Eq. (2.17) label: `eigsolution`, Eq. (1.2) label: `kkk`). -/
theorem isThresholdEigenvector_ae_eq_profile_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    {μ : ℝ} {f : TorusL2}
    (hf : Module.End.HasEigenvector
      (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ) f) :
    let C : ℂ := ∫ t : Torus3, (φ t : ℂ) * f t
    C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
      φ (canonicalMaxPoint w p) = 0 ∧ thresholdFredholmDet φ w μ p = 0 ∧
      μ = couplingThreshold φ w p := by
  obtain ⟨hφ_cont, hw_p, _⟩ := continuous_form_and_slice hH p
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hf
  obtain ⟨hf_eq, hf_ne⟩ := hf
  change friedrichsOperator φ w μ p f = (spectralMax w p : ℂ) • f at hf_eq
  have hf1_eq : friedrichsActionL1 φ w μ p (torusL2ToL1 f) =
      (spectralMax w p : ℂ) • torusL2ToL1 f := by
    rw [← torusL2ToL1_friedrichsOperator_of_continuous hφ_cont hw_p μ f, hf_eq, map_smul]
  have hf1_ne : torusL2ToL1 f ≠ 0 := fun h0 ↦
    hf_ne (torusL2ToL1_injective (h0.trans (map_zero torusL2ToL1).symm))
  obtain ⟨hC_ne1, hae1, hdet, hμ_eq⟩ :=
    threshold_solution_L1_ae_eq_profile_of_max hH hmax_p hhess_p hf1_eq hf1_ne
  have hint_eq : (∫ t : Torus3, (φ t : ℂ) * (torusL2ToL1 f) t) =
      ∫ t : Torus3, (φ t : ℂ) * f t :=
    integral_congr_ae (by filter_upwards [torusL2ToL1_coeFn f] with t ht; rw [ht])
  have hae : (f : Torus3 → ℂ) =ᵐ[volume]
      thresholdStateProfile φ w p (∫ t : Torus3, (φ t : ℂ) * f t) :=
    (torusL2ToL1_coeFn f).symm.trans (hint_eq ▸ hae1)
  have hC_ne : (∫ t : Torus3, (φ t : ℂ) * f t) ≠ 0 := hint_eq ▸ hC_ne1
  have hφ0 : φ (canonicalMaxPoint w p) = 0 := by
    rw [← thresholdStateProfile_memLp_two_iff_ne_zero_of_max hH hmax_p hhess_p hC_ne,
      ← memLp_congr_ae hae]
    exact Lp.memLp f
  exact ⟨hC_ne, hae, hφ0, hdet, hμ_eq⟩

/-- Full equivalence characterizing threshold eigenvectors $f \in L^2(\mathbb{T}^3)$ of $H_\mu(p)$
at $z = M(p)$ (Eq. (2.17) label: `eigsolution`, Eq. (1.2) label: `kkk`). -/
theorem isThresholdEigenvector_iff_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) (f : TorusL2) :
    Module.End.HasEigenvector
        (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ) f ↔
      ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
        φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p := by
  constructor
  · intro hf
    obtain ⟨hC_ne, hae, hφ0, _, hμ_eq⟩ :=
      isThresholdEigenvector_ae_eq_profile_of_max hH hmax_p hhess_p hf
    exact ⟨_, hC_ne, hae, hφ0, hμ_eq⟩
  · rintro ⟨C, hC_ne, hae, _, rfl⟩
    obtain ⟨hφ_cont, hw_p, _⟩ := continuous_form_and_slice hH p
    obtain ⟨heq1, hne1_iff, _, _⟩ := thresholdStateProfile_solves_L1_of_max hH hmax_p hhess_p C
    let hmem1 := thresholdStateProfile_memLp_one_of_max hH hmax_p hhess_p C
    have hl1_eq : torusL2ToL1 f = hmem1.toLp (thresholdStateProfile φ w p C) :=
      Lp.ext ((torusL2ToL1_coeFn f).trans (hae.trans hmem1.coeFn_toLp.symm))
    have hf_ne : f ≠ 0 := fun hf0 ↦ (hne1_iff.mpr hC_ne) (by rw [← hl1_eq, hf0, map_zero])
    have hf_eq : friedrichsOperator φ w (couplingThreshold φ w p) p f =
        (spectralMax w p : ℂ) • f := torusL2ToL1_injective <| by
      rw [torusL2ToL1_friedrichsOperator_of_continuous hφ_cont hw_p, map_smul, hl1_eq, heq1]
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨hf_eq, hf_ne⟩

/-- **Lemma 2.6** (label: `leigenvalue`) at a local non-degenerate max `p : Torus3`. -/
theorem lemma_leigenvalue_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) :
    List.TFAE
      [Module.End.HasEigenvalue
          (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ),
        φ (canonicalMaxPoint w p) = 0 ∧ thresholdFredholmDet φ w μ p = 0,
        φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p] := by
  tfae_have 1 → 2 := fun heig ↦ by
    obtain ⟨f, hf⟩ := heig.exists_hasEigenvector
    obtain ⟨_, _, hφ0, hdet, _⟩ := isThresholdEigenvector_ae_eq_profile_of_max hH hmax_p hhess_p hf
    exact ⟨hφ0, hdet⟩
  tfae_have 2 → 3 := fun ⟨hφ0, hdet⟩ ↦
    ⟨hφ0, (thresholdFredholmDet_eq_zero_iff_eq_couplingThreshold_of_max
      hH hmax_p hhess_p μ).mp hdet⟩
  tfae_have 3 → 1 := by
    rintro ⟨hφ0, hμ⟩
    have hmem2 : MemLp (thresholdStateProfile φ w p (1 : ℂ)) 2 volume :=
      (thresholdStateProfile_memLp_two_iff_ne_zero_of_max hH hmax_p hhess_p one_ne_zero).mpr hφ0
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    have hf := (isThresholdEigenvector_iff_of_max hH hmax_p hhess_p μ (hmem2.toLp _)).mpr
      ⟨1, one_ne_zero, hmem2.coeFn_toLp, hφ0, hμ⟩
    rw [Module.End.hasEigenvector_iff] at hf
    exact ⟨_, hf.1, hf.2⟩
  tfae_finish

/-- **Lemma 2.6** (label: `leigenvalue`) on any branch neighborhood `Metric.ball p₀ δ`. -/
theorem lemma_leigenvalue_of_branch {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {δ : ℝ}
    (hbranch : ∀ p ∈ Metric.ball p₀ δ,
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
      (∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
        TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)) :
    ∀ p ∈ Metric.ball p₀ δ, ∀ μ : ℝ,
      List.TFAE
        [Module.End.HasEigenvalue
            (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ),
          φ (canonicalMaxPoint w p) = 0 ∧ thresholdFredholmDet φ w μ p = 0,
          φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p] ∧
      (∀ f : TorusL2, Module.End.HasEigenvector
          (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ) f ↔
        ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
          φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p) :=
  fun p hp μ ↦ ⟨lemma_leigenvalue_of_max hH (hbranch p hp).1 (hbranch p hp).2 μ,
    isThresholdEigenvector_iff_of_max hH (hbranch p hp).1 (hbranch p hp).2 μ⟩

/-- **Lemma 2.6** (label: `leigenvalue`) combined with Lemma 2.1:
there exists $\delta > 0$ such that on $U_\delta(p_0)$, the threshold eigenvalue equivalences and
eigenvector profile Eq. (2.17) (label: `eigsolution`) hold. -/
theorem lemma_leigenvalue {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) :
    ∃ δ > 0, canonicalMaxPoint w p₀ = q₀ ∧
      ∀ p ∈ Metric.ball p₀ δ, ∀ μ : ℝ,
        List.TFAE
          [Module.End.HasEigenvalue
              (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ),
            φ (canonicalMaxPoint w p) = 0 ∧ thresholdFredholmDet φ w μ p = 0,
            φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p] ∧
        (∀ f : TorusL2, Module.End.HasEigenvector
            (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ) f ↔
          ∃ C : ℂ, C ≠ 0 ∧ (f : Torus3 → ℂ) =ᵐ[volume] thresholdStateProfile φ w p C ∧
            φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p) := by
  obtain ⟨δ, hδ_pos, hq₀, _, _, hbranch⟩ := exists_nondegenerate_max_branch hH
  exact ⟨δ, hδ_pos, hq₀,
    lemma_leigenvalue_of_branch hH fun p hp ↦ ⟨(hbranch p hp).2.1, (hbranch p hp).2.2.2⟩⟩

/-! ### Threshold regularity (Corollary 2.7 and Remark 1.4) -/

/-- **Corollary 2.7** (label: `trivial`) in $L^1(\mathbb{T}^3)$ at a local non-degenerate global
maximum `p : Torus3`: $M(p)$ is a regular threshold point (`IsRegularThreshold φ w μ p`) if and
only if $\mu \neq \mu(p)$. -/
theorem corollary_trivial_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) :
    IsRegularThreshold φ w μ p ↔ μ ≠ couplingThreshold φ w p := by
  rw [isRegularThreshold_iff]
  refine ⟨fun hreg hμ_eq ↦ ?_, fun hne f hf ↦ by_contra fun hf_ne ↦
    hne (threshold_solution_L1_ae_eq_profile_of_max hH hmax_p hhess_p hf hf_ne).2.2.2⟩
  obtain ⟨heq, hne_iff, _, _⟩ := thresholdStateProfile_solves_L1_of_max hH hmax_p hhess_p (1 : ℂ)
  rw [← hμ_eq] at heq
  exact (hne_iff.mpr one_ne_zero) (hreg _ heq)

/-- Literal $L^2(\mathbb{T}^3)$ threshold regularity from **Definition 1.2** (label: `defregular`):
$H_\mu(p) f = M(p) f$ has only the trivial $L^2$ solution iff $\mu \neq \mu(p)$ or
$\varphi(\mathbf{q}_0(p)) \neq 0$ (where at $\mu = \mu(p)$ it is an $L^1 \setminus L^2$
resonance). -/
theorem isL2RegularThreshold_iff_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)
    (μ : ℝ) :
    IsL2RegularThreshold φ w μ p ↔
      (μ ≠ couplingThreshold φ w p ∨ φ (canonicalMaxPoint w p) ≠ 0) := by
  have hneg : IsL2RegularThreshold φ w μ p ↔
      ¬ Module.End.HasEigenvalue
        (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ) := by
    rw [isL2RegularThreshold_iff, Module.End.hasEigenvalue_iff, not_not, Submodule.eq_bot_iff]
    refine forall_congr' fun f ↦ ?_
    rw [Module.End.mem_eigenspace_iff]
    rfl
  have hiff : Module.End.HasEigenvalue
        (friedrichsOperator φ w μ p : Module.End ℂ TorusL2) (spectralMax w p : ℂ) ↔
      (φ (canonicalMaxPoint w p) = 0 ∧ μ = couplingThreshold φ w p) :=
    (lemma_leigenvalue_of_max hH hmax_p hhess_p μ).out 1 3
  rw [hneg, hiff, not_and_or, or_comm]

/-- **Remark 1.4**: the set $\mathbb{G} = \{\mu > 0 \mid M(p)\text{ is regular for }H_\mu(p)\}$
equals $(0, +\infty) \setminus \{\mu(p)\}$. -/
theorem regularThresholdSet_eq_Ioi_sdiff_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    {μ : ℝ | 0 < μ ∧ IsRegularThreshold φ w μ p} =
      Set.Ioi 0 \ {couplingThreshold φ w p} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff,
    corollary_trivial_of_max hH hmax_p hhess_p μ]

/-- **Remark 1.4**: the regular coupling set $\mathbb{G} \subset (0, +\infty)$ is open in
$\mathbb{R}$. -/
theorem isOpen_regularThresholdSet_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    IsOpen {μ : ℝ | 0 < μ ∧ IsRegularThreshold φ w μ p} := by
  rw [regularThresholdSet_eq_Ioi_sdiff_of_max hH hmax_p hhess_p]
  exact isOpen_Ioi.sdiff isClosed_singleton

/-- **Corollary 2.7** (label: `trivial`) and Remark 1.4 on any branch neighborhood
`Metric.ball p₀ δ`. -/
theorem corollary_trivial_of_branch {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {δ : ℝ}
    (hbranch : ∀ p ∈ Metric.ball p₀ δ,
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
      (∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
        TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)) :
    ∀ p ∈ Metric.ball p₀ δ,
      (∀ μ : ℝ, IsRegularThreshold φ w μ p ↔ μ ≠ couplingThreshold φ w p) ∧
      (∀ μ : ℝ, IsL2RegularThreshold φ w μ p ↔
        (μ ≠ couplingThreshold φ w p ∨ φ (canonicalMaxPoint w p) ≠ 0)) ∧
      {μ : ℝ | 0 < μ ∧ IsRegularThreshold φ w μ p} =
        Set.Ioi 0 \ {couplingThreshold φ w p} ∧
      IsOpen {μ : ℝ | 0 < μ ∧ IsRegularThreshold φ w μ p} :=
  fun p hp ↦
    ⟨corollary_trivial_of_max hH (hbranch p hp).1 (hbranch p hp).2,
      isL2RegularThreshold_iff_of_max hH (hbranch p hp).1 (hbranch p hp).2,
      regularThresholdSet_eq_Ioi_sdiff_of_max hH (hbranch p hp).1 (hbranch p hp).2,
      isOpen_regularThresholdSet_of_max hH (hbranch p hp).1 (hbranch p hp).2⟩

/-- **Corollary 2.7** (label: `trivial`) and Remark 1.4 combined with Lemma 2.1:
on $U_\delta(p_0)$, threshold regularity holds iff $\mu \neq \mu(p)$,
and $\mathbb{G} = (0, +\infty) \setminus \{\mu(p)\}$ is open. -/
theorem corollary_trivial {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) :
    ∃ δ > 0, canonicalMaxPoint w p₀ = q₀ ∧
      ∀ p ∈ Metric.ball p₀ δ,
        (∀ μ : ℝ, IsRegularThreshold φ w μ p ↔ μ ≠ couplingThreshold φ w p) ∧
        (∀ μ : ℝ, IsL2RegularThreshold φ w μ p ↔
          (μ ≠ couplingThreshold φ w p ∨ φ (canonicalMaxPoint w p) ≠ 0)) ∧
        {μ : ℝ | 0 < μ ∧ IsRegularThreshold φ w μ p} =
          Set.Ioi 0 \ {couplingThreshold φ w p} ∧
        IsOpen {μ : ℝ | 0 < μ ∧ IsRegularThreshold φ w μ p} := by
  obtain ⟨δ, hδ_pos, hq₀, _, _, hbranch⟩ := exists_nondegenerate_max_branch hH
  exact ⟨δ, hδ_pos, hq₀,
    corollary_trivial_of_branch hH fun p hp ↦ ⟨(hbranch p hp).2.1, (hbranch p hp).2.2.2⟩⟩

end Papers.arxiv_1412_0598

end
