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

public import Papers.arxiv_1412_0598.OuterResolvents
public import Papers.arxiv_1412_0598.SphereAverage

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Pizzetti Expansion and Analyticity of the Threshold Integral

This module combines the real-analytic spherical Pizzetti expansion (`SphereAverage`) with the
fixed-boundary outer resolvent (`OuterResolvents`) to establish the threshold integral
decomposition Eqs. (2.10)–(2.11), the right-hand limit
$\lim_{z \to M(p)^+} \Omega(p; z) = \Omega(p)$, and Lemma 2.4 (existence,
positivity, and real-analyticity of $\Omega(p)$ and $\mu(p)$ on $U_\delta(p_0)$), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.exists_pizzetti_resolvent_data`: joint local Morse chart, outer
  resolvent $\Omega_2$, exponentially bounded analytic Pizzetti coefficients $\tau_n$, convergent
  series Eqs. (2.9)–(2.10), and jointly real-analytic regular sum $F_{\mathrm{reg}}$.
* `Papers.arxiv_1412_0598.integrable_thresholdOmega_of_max`,
  `Papers.arxiv_1412_0598.thresholdOmega_pos_of_max`,
  `Papers.arxiv_1412_0598.couplingThreshold_pos_of_max`,
  `Papers.arxiv_1412_0598.tendsto_omegaReal_spectralMax_right_of_max`: existence, positivity,
  and threshold limit of $\Omega(p; z)$ as $z \to M(p)^+$.
* `Papers.arxiv_1412_0598.contMDiffAt_thresholdOmega_of_max`,
  `Papers.arxiv_1412_0598.contMDiffAt_couplingThreshold_of_max`,
  `Papers.arxiv_1412_0598.lemma_integral_of_branch`,
  `Papers.arxiv_1412_0598.lemma_integral`: Lemma 2.4, existence, positivity, and
  real-analyticity of $\Omega(p)$ and $\mu(p)$ on $U_\delta(p_0)$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 1 (coupling constant threshold $\mu(p) > 0$,
  lines 420–426) and Section 2, Lemma 2.4 (lines 621–700, Eqs. (2.6),
  (2.10), (2.11)).

## Formalization notes

Eq. (2.10) and Lemma 2.8 (`LDD_JMAA.tex` lines 684, 820) write
$\tau_0(p) = \varphi^2(\mathbf{q}_0(p)) J(\mathbf{q}_0(p))$ without the surface area factor
$\mathrm{Area}(S^2) = 4\pi$ from Eq. (2.9); here $\tau_0(p)$ carries the exact factor $4\pi$
and Jacobian $\det D_y\psi(0, p)$ at $y = 0$.
See `Papers/arxiv_1412_0598/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace

/-! ### Private dominated convergence threshold identity on the Morse ball -/

private theorem threshold_ball_integral_eq {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    (hφ : Continuous φ) (hw : Continuous w) {uBase u : E3} {r₀ r_m γ_m γ₁ R ρ_z M_τ : ℝ}
    (hγ₁_pos : 0 < γ₁) (hγ₁_R : γ₁ < R) (hγ₁_m : γ₁ < γ_m)
    (hr₀_rm : r₀ ≤ r_m) (hu : u ∈ Metric.ball uBase r₀) {ψLift : E3 × E3 → E3}
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (hψ_pi : (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁ ⊆ Metric.ball (ψLift (u, 0)) Real.pi)
    (hψ_inj : Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ₁))
    (hψ_open : IsOpen ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁))
    (hψ_norm : ∀ y ∈ Metric.ball 0 γ₁,
      w (torusCoverE u, torusCoverE (ψLift (u, y))) = spectralMax w (torusCoverE u) - ‖y‖ ^ 2)
    (hψ_diff : ∀ y ∈ Metric.ball 0 γ₁,
      HasFDerivAt (fun y' ↦ ψLift (u, y')) (fderiv ℝ (fun y' ↦ ψLift (u, y')) y) y ∧
      0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det)
    {τ : ℕ → ℝ} (hτ_bd : ∀ n : ℕ, |τ n| ≤ M_τ * R⁻¹ ^ (2 * n))
    (hM_mem : spectralMax w (torusCoverE u) ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z)
    {Ω₂ : E3 × ℝ → ℝ}
    (hΩ₂_compl : ∀ z ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z,
      spectralMax w (torusCoverE u) ≤ z →
      IntegrableOn (fun s : Torus3 ↦ (φ s) ^ 2 / (z - w (torusCoverE u, s)))
        (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁))ᶜ volume ∧
      Ω₂ (u, z) = ∫ s in (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁))ᶜ,
        (φ s) ^ 2 / (z - w (torusCoverE u, s)))
    (homega_split : ∀ z ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z,
      spectralMax w (torusCoverE u) < z →
      omegaReal φ w (torusCoverE u) z =
        (∫ y in Metric.ball (0 : E3) γ₁,
          ((φ (torusCoverE (ψLift (u, y)))) ^ 2 *
            (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det) /
            (‖y‖ ^ 2 + (z - spectralMax w (torusCoverE u)))) + Ω₂ (u, z))
    (homega_ser : ∀ z ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z,
      spectralMax w (torusCoverE u) < z →
      omegaReal φ w (torusCoverE u) z =
        (∑' n : ℕ, τ n * radialIntegral γ₁ (n + 1) (spectralMax w (torusCoverE u) - z)) +
          Ω₂ (u, z)) :
    Integrable
      (fun s : Torus3 ↦ (φ s) ^ 2 / (spectralMax w (torusCoverE u) - w (torusCoverE u, s)))
      volume ∧
    thresholdOmega φ w (torusCoverE u) =
      (∑' n : ℕ, τ n * (γ₁ ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ))) +
        Ω₂ (u, spectralMax w (torusCoverE u)) := by
  let M_u := spectralMax w (torusCoverE u)
  let W₁ : Set E3 := (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁
  let g : Torus3 → ℝ := fun s ↦ (φ s) ^ 2 / (M_u - w (torusCoverE u, s))
  let density : E3 → ℝ := fun y ↦
    (φ (torusCoverE (ψLift (u, y)))) ^ 2 * (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det
  have hu_m : u ∈ Metric.ball uBase r_m := Metric.ball_subset_ball hr₀_rm hu
  obtain ⟨hg_compl_int, hg_compl_eq⟩ := hΩ₂_compl M_u hM_mem le_rfl
  have hdens_cont : ContinuousOn density (Metric.closedBall 0 γ₁) := by
    have hsub : Metric.closedBall (0 : E3) γ₁ ⊆ Metric.ball (0 : E3) γ_m :=
      Metric.closedBall_subset_ball hγ₁_m
    have hψu_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ_m) := fun y hy ↦
      (hψ_an (u, y) ⟨hu_m, hy⟩).comp_of_eq ((analyticAt_const (v := u)).prod analyticAt_id) rfl
    have hφ_c : ContinuousOn (fun y : E3 ↦ (φ (torusCoverE (ψLift (u, y)))) ^ 2)
        (Metric.closedBall 0 γ₁) :=
      ((hφ.pow 2).comp continuous_torusCoverE).continuousOn.comp
        (hψu_an.continuousOn.mono hsub) (Set.mapsTo_univ _ _)
    have hfd_c : ContinuousOn (fun y : E3 ↦ (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det)
        (Metric.closedBall 0 γ₁) :=
      ContinuousLinearMap.continuous_det.continuousOn.comp
        (hψu_an.fderiv.continuousOn.mono hsub) (Set.mapsTo_univ _ _)
    exact hφ_c.mul hfd_c
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : E3) γ₁).exists_bound_of_continuousOn hdens_cont
  let B := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB_bd : ∀ y ∈ Metric.ball (0 : E3) γ₁, density y ≤ B := fun y hy ↦
    (le_abs_self _).trans ((hB₀ y (Metric.ball_subset_closedBall hy)).trans (le_max_left _ _))
  have hdens_nn : ∀ y ∈ Metric.ball (0 : E3) γ₁, 0 ≤ density y := fun y hy ↦
    mul_nonneg (sq_nonneg _) (hψ_diff y hy).2.le
  have hg_ball_int : IntegrableOn g (torusCoverE '' W₁) volume := by
    have hg_meas : Measurable g :=
      ((hφ.pow 2).measurable).div
        ((continuous_const.sub (hw.comp (continuous_const.prodMk continuous_id))).measurable)
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      setLIntegral_image_torusCoverE le_rfl hψ_pi (fun s ↦ ‖g s‖ₑ),
      MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        Metric.isOpen_ball.measurableSet (fun y hy ↦ (hψ_diff y hy).1.hasFDerivWithinAt)
        hψ_inj (fun x ↦ ‖g (torusCoverE x)‖ₑ)]
    refine (MeasureTheory.setLIntegral_mono' Metric.isOpen_ball.measurableSet
      fun y hy ↦ ?_).trans_lt (lintegral_ball_inv_norm_sq_lt_top γ₁ B)
    have hdet_pos := (hψ_diff y hy).2
    have hval : |g (torusCoverE (ψLift (u, y)))| =
        (φ (torusCoverE (ψLift (u, y)))) ^ 2 / ‖y‖ ^ 2 := by
      dsimp only [g, M_u]
      rw [hψ_norm y hy, show spectralMax w (torusCoverE u) -
          (spectralMax w (torusCoverE u) - ‖y‖ ^ 2) = ‖y‖ ^ 2 by ring,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [Real.eNorm_eq_ofReal_abs, ContinuousLinearMap.det, abs_of_pos hdet_pos, hval,
      ← ENNReal.ofReal_mul hdet_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det *
          ((φ (torusCoverE (ψLift (u, y)))) ^ 2 / ‖y‖ ^ 2)
        = density y / ‖y‖ ^ 2 := by dsimp only [density]; ring
      _ ≤ B / ‖y‖ ^ 2 := div_le_div_of_nonneg_right (hB_bd y hy) (sq_nonneg _)
  have hg_all_int : Integrable g volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (torusCoverE '' W₁)]
    exact hg_ball_int.union hg_compl_int
  have hbound_int : IntegrableOn (fun y : E3 ↦ B / ‖y‖ ^ 2) (Metric.ball 0 γ₁) volume := by
    refine ⟨?_, (lintegral_ball_inv_norm_sq_lt_top γ₁ B).trans_eq' ?_⟩
    · have hae : (Metric.ball (0 : E3) γ₁ \ {0}) =ᵐ[volume] Metric.ball (0 : E3) γ₁ :=
        MeasureTheory.sdiff_ae_eq_self.mpr
          (measure_mono_null Set.inter_subset_right
            (MeasureTheory.NullSingletonClass.measure_singleton (0 : E3)))
      rw [← Measure.restrict_congr_set hae]
      refine ContinuousOn.aestronglyMeasurable ?_
        (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
      exact continuousOn_const.div (continuous_norm.pow 2).continuousOn
        fun y hy ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (by simpa using hy.2))
    · refine MeasureTheory.setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg hB_nn (sq_nonneg _))]
  have hlim_lhs : Tendsto
      (fun z : ℝ ↦ ∫ y in Metric.ball (0 : E3) γ₁, density y / (‖y‖ ^ 2 + (z - M_u)))
      (𝓝[>] M_u) (𝓝 (∫ y in Metric.ball (0 : E3) γ₁, density y / ‖y‖ ^ 2)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ B / ‖y‖ ^ 2) ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_gt : M_u < z := hz
      exact ((hdens_cont.div ((continuous_norm.pow 2).continuousOn.add continuousOn_const)
        (fun y _ ↦ by dsimp; nlinarith [sq_nonneg ‖y‖])).mono
        Metric.ball_subset_closedBall).aestronglyMeasurable Metric.isOpen_ball.measurableSet
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_gt : M_u < z := hz
      have hae0 :
          ∀ᵐ y : E3 ∂(volume.restrict (Metric.ball 0 γ₁)), y ∈ Metric.ball 0 γ₁ ∧ y ≠ 0 := by
        rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
        have hne0 : ∀ᵐ y : E3 ∂volume, y ≠ (0 : E3) := by
          rw [ae_iff]; simp [MeasureTheory.NullSingletonClass.measure_singleton]
        filter_upwards [hne0] with y hy0 hymem
        exact ⟨hymem, hy0⟩
      filter_upwards [hae0] with y ⟨hy_ball, hy0⟩
      have hden_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hdens_nn y hy_ball) (by linarith))]
      exact div_le_div₀ hB_nn (hB_bd y hy_ball) hden_pos (by linarith)
    · have hne0 : ∀ᵐ y : E3 ∂(volume.restrict (Metric.ball 0 γ₁)), y ≠ (0 : E3) := by
        rw [ae_iff]; simp [MeasureTheory.NullSingletonClass.measure_singleton]
      filter_upwards [hne0] with y hy0
      have hden0 : ‖y‖ ^ 2 + (M_u - M_u) ≠ 0 := by
        simpa using pow_ne_zero 2 (norm_pos_iff.mpr hy0).ne'
      have hcont : ContinuousAt (fun z : ℝ ↦ density y / (‖y‖ ^ 2 + (z - M_u))) M_u :=
        continuousAt_const.div
          (continuousAt_const.add (continuousAt_id.sub continuousAt_const)) hden0
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto
      (fun z : ℝ ↦ ∑' n : ℕ, τ n * radialIntegral γ₁ (n + 1) (M_u - z))
      (𝓝[>] M_u) (𝓝 (∑' n : ℕ, τ n * (γ₁ ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)))) := by
    have hR_pos : 0 < R := hγ₁_pos.trans hγ₁_R
    let ρ_ratio : ℝ := (γ₁ / R) ^ 2
    have hρ_lt : ρ_ratio < 1 := by
      have hlt : γ₁ / R < 1 := (div_lt_one hR_pos).mpr hγ₁_R
      have hnn : 0 ≤ γ₁ / R := div_nonneg hγ₁_pos.le hR_pos.le
      dsimp [ρ_ratio]; nlinarith
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (sq_nonneg _) hρ_lt).mul_left (M_τ * γ₁))
      (fun n ↦ ?_) ?_
    · have hsub_lt : Tendsto (fun z : ℝ ↦ M_u - z) (𝓝[>] M_u) (𝓝[<] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : ContinuousAt (fun z : ℝ ↦ M_u - z) M_u :=
            continuousAt_const.sub continuousAt_id
          simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi M_u))
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact sub_neg.mpr hz
      exact tendsto_const_nhds.mul ((tendsto_radialIntegral_zero_left hγ₁_pos
        (Nat.le_add_left 1 n)).comp hsub_lt)
    · filter_upwards [self_mem_nhdsWithin] with z hz n
      have hζ_neg : M_u - z < 0 := sub_neg.mpr hz
      have hri_bd : ‖radialIntegral γ₁ (n + 1) (M_u - z)‖ ≤ γ₁ ^ (2 * n) * γ₁ := by
        rw [radialIntegral_eq_setIntegral_Ioo hγ₁_pos.le, Real.norm_eq_abs, abs_of_nonneg]
        · have hmono : ∫ r in Set.Ioo 0 γ₁, r ^ (2 * (n + 1)) / (r ^ 2 - (M_u - z)) ≤
              ∫ _r in Set.Ioo 0 γ₁, γ₁ ^ (2 * n) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo
              fun r hr ↦ ?_
            · exact ((continuous_pow _).div ((continuous_pow 2).sub continuous_const)
                fun r ↦ by dsimp; nlinarith [sq_nonneg r]).continuousOn.integrableOn_Icc.mono_set
                Set.Ioo_subset_Icc_self
            · have hr2_le : r ^ 2 / (r ^ 2 - (M_u - z)) ≤ 1 :=
                (div_le_one (by nlinarith [sq_nonneg r])).mpr (by linarith)
              have hr2_nn : 0 ≤ r ^ 2 / (r ^ 2 - (M_u - z)) :=
                div_nonneg (sq_nonneg r) (by nlinarith [sq_nonneg r])
              rw [show r ^ (2 * (n + 1)) / (r ^ 2 - (M_u - z)) =
                  r ^ (2 * n) * (r ^ 2 / (r ^ 2 - (M_u - z))) by
                rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring]
              calc r ^ (2 * n) * (r ^ 2 / (r ^ 2 - (M_u - z)))
                  ≤ γ₁ ^ (2 * n) * 1 :=
                    mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2.le _) hr2_le hr2_nn (by positivity)
                _ = γ₁ ^ (2 * n) := mul_one _
          simpa [Real.volume_real_Ioo_of_le hγ₁_pos.le, mul_comm] using hmono
        · exact setIntegral_nonneg measurableSet_Ioo fun r hr ↦
            div_nonneg (pow_nonneg hr.1.le _) (by nlinarith [sq_nonneg r])
      rw [norm_mul, Real.norm_eq_abs]
      calc |τ n| * ‖radialIntegral γ₁ (n + 1) (M_u - z)‖
          ≤ (M_τ * R⁻¹ ^ (2 * n)) * (γ₁ ^ (2 * n) * γ₁) :=
            mul_le_mul (hτ_bd n) hri_bd (norm_nonneg _) ((abs_nonneg _).trans (hτ_bd n))
        _ = (M_τ * γ₁) * ρ_ratio ^ n := by
            dsimp [ρ_ratio]
            rw [← pow_mul, div_pow, div_eq_mul_inv, inv_pow]
            ring
  have hev_eq :
      (fun z : ℝ ↦ ∫ y in Metric.ball (0 : E3) γ₁, density y / (‖y‖ ^ 2 + (z - M_u))) =ᶠ[𝓝[>] M_u]
        (fun z : ℝ ↦ ∑' n : ℕ, τ n * radialIntegral γ₁ (n + 1) (M_u - z)) := by
    have hball_z : Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z ∈ 𝓝 M_u :=
      Metric.isOpen_ball.mem_nhds hM_mem
    filter_upwards [nhdsWithin_le_nhds hball_z, self_mem_nhdsWithin] with z hz_ball hz_gt
    have h1 := homega_split z hz_ball hz_gt
    have h2 := homega_ser z hz_ball hz_gt
    change omegaReal φ w (torusCoverE u) z =
      (∫ y in Metric.ball (0 : E3) γ₁, density y / (‖y‖ ^ 2 + (z - M_u))) + Ω₂ (u, z) at h1
    linarith
  have hint_ball_eq :
      ∫ y in Metric.ball (0 : E3) γ₁, density y / ‖y‖ ^ 2 =
        ∑' n : ℕ, τ n * (γ₁ ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)) :=
    tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs
  have hsplit_eq : ∫ s in torusCoverE '' W₁, g s ∂volume =
      ∫ y in Metric.ball (0 : E3) γ₁, density y / ‖y‖ ^ 2 := by
    rw [setIntegral_torusCoverE_morseBall hψ_pi hψ_inj hψ_diff g]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
    dsimp only [g, density, M_u]
    rw [hψ_norm y hy]
    ring_nf
  refine ⟨hg_all_int, ?_⟩
  rw [thresholdOmega_def,
    ← integral_add_compl (isOpen_image_torusCoverE hψ_open).measurableSet hg_all_int,
    hsplit_eq, hint_ball_eq, ← hg_compl_eq]

/-! ### Main Pizzetti and regular-part bundle around any local nondegenerate max -/

/-- Local Pizzetti series (Eq. (2.10), label: `x`), fixed-boundary outer resolvent
(Eq. (2.6), label: `Omega`), and joint real-analytic regular sum around a point `uBase : E3`
covering a local non-degenerate global maximum of $w$. -/
theorem exists_pizzetti_resolvent_data {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {δ : ℝ} {uBase : E3}
    (hp_mem : torusCoverE uBase ∈ Metric.ball p₀ δ)
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w (torusCoverE uBase) →
      w (torusCoverE uBase, q) < w (torusCoverE uBase, canonicalMaxPoint w (torusCoverE uBase)))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w (torusCoverE uBase)), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w (torusCoverE uBase))
        (canonicalMaxPoint w (torusCoverE uBase)) v v < 0) :
    ∃ r₀ > 0, ∃ γ > 0, ∃ R > γ, ∃ ρ_z > 0, ∃ M_τ > 0,
      ∃ (ψLift : E3 × E3 → E3) (Ω₂ : E3 × ℝ → ℝ) (τ : ℕ → E3 → ℝ) (F_reg : E3 × ℝ → ℝ),
      torusCoverE '' Metric.ball uBase r₀ ⊆ Metric.ball p₀ δ ∧
      AnalyticOnNhd ℝ ψLift (Metric.ball uBase r₀ ×ˢ Metric.ball 0 γ) ∧
      AnalyticOnNhd ℝ Ω₂
        (Metric.ball uBase r₀ ×ˢ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z) ∧
      AnalyticOnNhd ℝ F_reg (Metric.ball uBase r₀ ×ˢ Metric.ball 0 (γ ^ 2 / 2)) ∧
      (∀ n : ℕ, AnalyticOnNhd ℝ (τ n) (Metric.ball uBase r₀)) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w (torusCoverE u) ∧
        Set.InjOn (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ) ∧
        (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ ⊆ Metric.ball (ψLift (u, 0)) Real.pi ∧
        IsOpen ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ) ∧
        (∀ y ∈ Metric.ball 0 γ,
          w (torusCoverE u, torusCoverE (ψLift (u, y))) =
            spectralMax w (torusCoverE u) - ‖y‖ ^ 2) ∧
        (∀ y ∈ Metric.ball 0 γ,
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).IsInvertible ∧
          0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det) ∧
        (∀ q : Torus3, q ≠ canonicalMaxPoint w (torusCoverE u) →
          w (torusCoverE u, q) < spectralMax w (torusCoverE u)) ∧
        spectralMax w (torusCoverE u) ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z) ∧
      (∀ u ∈ Metric.ball uBase r₀, ∀ n : ℕ, |τ n u| ≤ M_τ * R⁻¹ ^ (2 * n)) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        τ 0 u = (4 * Real.pi) * (φ (canonicalMaxPoint w (torusCoverE u))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        TendstoUniformlyOn (fun N r ↦ ∑ n ∈ Finset.range N, τ n u * r ^ (2 * n))
          (sphereAvg φ ψLift u) atTop (Set.Icc 0 γ) ∧
        ∀ r ∈ Set.Icc (-γ) γ, HasSum (fun n ↦ τ n u * r ^ (2 * n)) (sphereAvg φ ψLift u r)) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        ∀ ζ ∈ Metric.ball (0 : ℝ) (γ ^ 2 / 2),
        Summable (fun n ↦ τ n u * radialRegularPart γ (n + 1) ζ) ∧
        F_reg (u, ζ) = ∑' n : ℕ, τ n u * radialRegularPart γ (n + 1) ζ) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        F_reg (u, 0) = ∑' n : ℕ, τ n u * (γ ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ))) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        ∀ z ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z,
        spectralMax w (torusCoverE u) ≤ z →
        IntegrableOn (fun s : Torus3 ↦ (φ s) ^ 2 / (z - w (torusCoverE u, s)))
          (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ))ᶜ volume ∧
        Ω₂ (u, z) =
          ∫ s in (torusCoverE '' ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ))ᶜ,
            (φ s) ^ 2 / (z - w (torusCoverE u, s))) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        ∀ z ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z,
        spectralMax w (torusCoverE u) < z →
        Summable (fun n ↦ τ n u * radialIntegral γ (n + 1) (spectralMax w (torusCoverE u) - z)) ∧
        omegaReal φ w (torusCoverE u) z =
          (∑' n : ℕ, τ n u * radialIntegral γ (n + 1) (spectralMax w (torusCoverE u) - z)) +
            Ω₂ (u, z)) ∧
      (∀ u ∈ Metric.ball uBase r₀,
        Integrable
          (fun s : Torus3 ↦ (φ s) ^ 2 / (spectralMax w (torusCoverE u) - w (torusCoverE u, s)))
          volume ∧
        thresholdOmega φ w (torusCoverE u) =
          F_reg (u, 0) + Ω₂ (u, spectralMax w (torusCoverE u))) := by
  have hH_orig := hH
  rw [hypothesis1_iff] at hH
  obtain ⟨hφ_an, -, hw_an, -, -⟩ := hH
  obtain ⟨r_m, hr_m_pos, γ_m, hγ_m_pos, ψLift, hcov_sub, hψ_an, hψ_chart⟩ :=
    exists_parametric_analytic_morse_chart hH_orig hp_mem hmax_p hhess_p
  obtain ⟨r_b, hr_b_pos, qLift, -, hq_spec⟩ :=
    exists_local_max_branch_lift hH_orig hmax_p hhess_p
  let r_mr : ℝ := min r_m r_b
  have hr_mr_pos : 0 < r_mr := lt_min hr_m_pos hr_b_pos
  have hmax_strict_u : ∀ u ∈ Metric.ball uBase r_mr,
      ∀ q : Torus3, q ≠ canonicalMaxPoint w (torusCoverE u) →
        w (torusCoverE u, q) < spectralMax w (torusCoverE u) := by
    intro u hu q hq
    obtain ⟨hq_eq, hq_lt, -, -⟩ := hq_spec u (Metric.ball_subset_ball (min_le_right _ _) hu)
    have hM_eq : spectralMax w (torusCoverE u) = w (torusCoverE u, torusCoverE (qLift u)) :=
      spectralMax_eq_of_max fun s ↦ by
        by_cases hs : s = torusCoverE (qLift u)
        · rw [hs]
        · exact (hq_lt s hs).le
    rw [hM_eq]
    exact hq_lt q (by rwa [hq_eq])
  obtain ⟨r_c, hr_c_pos, γ₁, hγ₁_pos, R, hγ₁_R, M_τ, hM_τ_pos, τ, F_reg,
      hr_c_le, hγ₁_m, hF_reg_an, hτ_an, hτ_bd, hτ0, hseries_sph, hF_reg_series, hF_reg_zero⟩ :=
    exists_pizzetti_series_data hφ_an hr_mr_pos hγ_m_pos
      (hψ_an.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) Subset.rfl))
      fun u hu ↦ (hψ_chart u (Metric.ball_subset_ball (min_le_left _ _) hu)).1
  obtain ⟨r_out, hr_out_pos, ρ_z, hρ_z_pos, Ω₂, hr_out_mr, hΩ₂_an, hM_mem, hΩ₂_compl, hΩ₂_split⟩ :=
    exists_analytic_outer_resolvent hφ_an hw_an hr_mr_pos hγ₁_pos hγ₁_m
      (hψ_an.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) Subset.rfl))
      fun u hu ↦ by
        let h := hψ_chart u (Metric.ball_subset_ball (min_le_left _ _) hu)
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
          hmax_strict_u u hu⟩
  let r₀ : ℝ := min r_out r_c
  have hr₀_pos : 0 < r₀ := lt_min hr_out_pos hr_c_pos
  have hr₀_out : r₀ ≤ r_out := min_le_left _ _
  have hr₀_rc : r₀ ≤ r_c := min_le_right _ _
  have hr₀_mr : r₀ ≤ r_mr := hr₀_out.trans hr_out_mr
  have hr₀_rm : r₀ ≤ r_m := hr₀_mr.trans (min_le_left _ _)
  let ρ_ratio : ℝ := (γ₁ / R) ^ 2
  have hρ_ratio_nn : 0 ≤ ρ_ratio := sq_nonneg _
  have hρ_ratio_lt : ρ_ratio < 1 := by
    have hlt : γ₁ / R < 1 := (div_lt_one (hγ₁_pos.trans hγ₁_R)).mpr hγ₁_R
    have hnn : 0 ≤ γ₁ / R := div_nonneg hγ₁_pos.le (hγ₁_pos.trans hγ₁_R).le
    dsimp [ρ_ratio]; nlinarith
  have homega_series : ∀ u ∈ Metric.ball uBase r₀,
      ∀ z ∈ Metric.ball (spectralMax w (torusCoverE uBase)) ρ_z,
      spectralMax w (torusCoverE u) < z →
      Summable (fun n ↦ τ n u * radialIntegral γ₁ (n + 1) (spectralMax w (torusCoverE u) - z)) ∧
      omegaReal φ w (torusCoverE u) z =
        (∑' n : ℕ, τ n u * radialIntegral γ₁ (n + 1) (spectralMax w (torusCoverE u) - z)) +
          Ω₂ (u, z) := by
    intro u hu z hz hzM
    have hu_out : u ∈ Metric.ball uBase r_out := Metric.ball_subset_ball hr₀_out hu
    have hu_rc : u ∈ Metric.ball uBase r_c := Metric.ball_subset_ball hr₀_rc hu
    have hu_m : u ∈ Metric.ball uBase r_m := Metric.ball_subset_ball hr₀_rm hu
    rw [hΩ₂_split u hu_out z hz hzM]
    let ζ : ℝ := spectralMax w (torusCoverE u) - z
    have hζ_neg : ζ < 0 := sub_neg.mpr hzM
    have hψ_cont : ContinuousOn (fun y : E3 ↦
        (φ (torusCoverE (ψLift (u, y)))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det /
          (‖y‖ ^ 2 - ζ)) (Metric.closedBall 0 γ₁) := by
      have hsub : Metric.closedBall (0 : E3) γ₁ ⊆ Metric.ball (0 : E3) γ_m :=
        Metric.closedBall_subset_ball hγ₁_m
      refine ContinuousOn.div ?_ (ContinuousOn.sub (continuous_norm.pow 2).continuousOn
        continuousOn_const) fun y _ ↦ by dsimp; nlinarith [sq_nonneg ‖y‖]
      have hψu_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ_m) := fun y hy ↦
        (hψ_an (u, y) ⟨hu_m, hy⟩).comp_of_eq ((analyticAt_const (v := u)).prod analyticAt_id) rfl
      have hφ_c : ContinuousOn (fun y : E3 ↦ (φ (torusCoverE (ψLift (u, y)))) ^ 2)
          (Metric.closedBall 0 γ₁) :=
        ((hφ_an.continuous.comp continuous_torusCoverE).pow 2).continuousOn.comp
          (hψu_an.continuousOn.mono hsub) (Set.mapsTo_univ _ _)
      have hfd_c : ContinuousOn
          (fun y : E3 ↦ (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det)
          (Metric.closedBall 0 γ₁) :=
        ContinuousLinearMap.continuous_det.continuousOn.comp
          (hψu_an.fderiv.continuousOn.mono hsub) (Set.mapsTo_univ _ _)
      exact hφ_c.mul hfd_c
    have hint_ball : IntegrableOn (fun y : E3 ↦
        (φ (torusCoverE (ψLift (u, y)))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det /
          (‖y‖ ^ 2 - ζ)) (Metric.ball 0 γ₁) volume :=
      (hψ_cont.integrableOn_compact (isCompact_closedBall 0 γ₁)).mono_set
        Metric.ball_subset_closedBall
    have hball_eq : (∫ y in Metric.ball (0 : E3) γ₁,
        (φ (torusCoverE (ψLift (u, y)))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det /
          (‖y‖ ^ 2 + (z - spectralMax w (torusCoverE u)))) =
        ∫ r in Set.Ioo 0 γ₁, sphereAvg φ ψLift u r * (r ^ 2 / (r ^ 2 - ζ)) := by
      have harg_eq : (fun y : E3 ↦ (φ (torusCoverE (ψLift (u, y)))) ^ 2 *
          (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det /
          (‖y‖ ^ 2 + (z - spectralMax w (torusCoverE u)))) =
          fun y : E3 ↦ (φ (torusCoverE (ψLift (u, y)))) ^ 2 *
            (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det / (‖y‖ ^ 2 - ζ) := by
        ext y; simp [ζ, sub_eq_add_neg]
      rw [harg_eq, TauCeti.setIntegral_ball_zero_eq_integral_Ioo (μ := (volume : Measure E3))
        hint_ball]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [finrank_euclideanSpace_fin, show 3 - 1 = 2 by rfl, smul_eq_mul]
      have hnorm_eq : ∀ ν : Metric.sphere (0 : E3) 1, ‖r • ν.1‖ ^ 2 - ζ = r ^ 2 - ζ := fun ν ↦ by
        rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere ν, mul_one]
      have hsph_eq : (∫ ν : Metric.sphere (0 : E3) 1,
          (φ (torusCoverE (ψLift (u, r • ν.1)))) ^ 2 *
            (fderiv ℝ (fun y' ↦ ψLift (u, y')) (r • ν.1)).toLinearMap.det /
            (‖r • ν.1‖ ^ 2 - ζ) ∂(volume : Measure E3).toSphere) =
          sphereAvg φ ψLift u r / (r ^ 2 - ζ) := by
        simp_rw [hnorm_eq, div_eq_mul_inv, integral_mul_const, ← div_eq_mul_inv, ← sphereAvg_def]
      rw [hsph_eq]
      ring
    let F_term : ℕ → ℝ → ℝ := fun n r ↦ τ n u * (r ^ (2 * (n + 1)) / (r ^ 2 - ζ))
    have hF_int : ∀ n : ℕ, Integrable (F_term n) (volume.restrict (Set.Ioo 0 γ₁)) := fun n ↦
      ((continuous_const.mul ((continuous_pow _).div ((continuous_pow 2).sub continuous_const)
        fun r ↦ by dsimp; nlinarith [sq_nonneg r])).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self)
    have hF_bd : ∀ n : ℕ, ∀ r ∈ Set.Ioo 0 γ₁, ‖F_term n r‖ ≤ M_τ * ρ_ratio ^ n := fun n r hr ↦ by
      have hr2_le : r ^ 2 / (r ^ 2 - ζ) ≤ 1 :=
        (div_le_one (by nlinarith [sq_nonneg r])).mpr (by linarith)
      have hr2_nn : 0 ≤ r ^ 2 / (r ^ 2 - ζ) := div_nonneg (sq_nonneg r) (by nlinarith [sq_nonneg r])
      have hexp : r ^ (2 * (n + 1)) / (r ^ 2 - ζ) = r ^ (2 * n) * (r ^ 2 / (r ^ 2 - ζ)) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
      rw [Real.norm_eq_abs, abs_mul, hexp, abs_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) hr2_nn)]
      calc |τ n u| * (r ^ (2 * n) * (r ^ 2 / (r ^ 2 - ζ)))
          ≤ (M_τ * R⁻¹ ^ (2 * n)) * (γ₁ ^ (2 * n) * 1) :=
            mul_le_mul (hτ_bd u hu_rc n)
              (mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2.le _) hr2_le hr2_nn (by positivity))
              (mul_nonneg (pow_nonneg hr.1.le _) hr2_nn) ((abs_nonneg _).trans (hτ_bd u hu_rc n))
        _ = M_τ * ρ_ratio ^ n := by
            dsimp [ρ_ratio]
            rw [mul_one, ← pow_mul, div_pow, div_eq_mul_inv, inv_pow]
            ring
    have hF_sum : Summable fun n : ℕ ↦ ∫ r in Set.Ioo 0 γ₁, ‖F_term n r‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one hρ_ratio_nn hρ_ratio_lt).mul_left (M_τ * γ₁))
      have hle := setIntegral_mono_on (hF_int n).norm (integrableOn_const (by simp))
        measurableSet_Ioo fun r hr ↦ hF_bd n r hr
      simpa [Real.volume_real_Ioo_of_le hγ₁_pos.le, mul_assoc, mul_comm, mul_left_comm] using hle
    have hterm_val : ∀ n : ℕ, ∫ r in Set.Ioo 0 γ₁, F_term n r =
        τ n u * radialIntegral γ₁ (n + 1) ζ := fun n ↦ by
      dsimp only [F_term]
      rw [MeasureTheory.integral_const_mul, ← radialIntegral_eq_setIntegral_Ioo hγ₁_pos.le]
    have hsumm_ri : Summable fun n ↦ τ n u * radialIntegral γ₁ (n + 1) ζ := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hρ_ratio_nn hρ_ratio_lt).mul_left (M_τ * γ₁)) fun n ↦ ?_
      rw [← hterm_val n]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle := setIntegral_mono_on (hF_int n).norm (integrableOn_const (by simp))
        measurableSet_Ioo fun r hr ↦ hF_bd n r hr
      simpa [Real.volume_real_Ioo_of_le hγ₁_pos.le, mul_assoc, mul_comm, mul_left_comm] using hle
    have hcongr_rhs : (∫ r in Set.Ioo 0 γ₁, ∑' n : ℕ, F_term n r) =
        ∫ r in Set.Ioo 0 γ₁, sphereAvg φ ψLift u r * (r ^ 2 / (r ^ 2 - ζ)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hhas := (hseries_sph u hu_rc).2 r ⟨by linarith [hr.1, hγ₁_pos], hr.2.le⟩
      have heq_f : (fun n ↦ F_term n r) =
          fun n ↦ (τ n u * r ^ (2 * n)) * (r ^ 2 / (r ^ 2 - ζ)) := by
        ext n; dsimp only [F_term]; rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
      rw [heq_f, (hhas.mul_right (r ^ 2 / (r ^ 2 - ζ))).tsum_eq]
    refine ⟨hsumm_ri, ?_⟩
    rw [hball_eq, ← hcongr_rhs,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    simp_rw [hterm_val]
    rfl
  have hthreshold : ∀ u ∈ Metric.ball uBase r₀,
      Integrable
        (fun s : Torus3 ↦ (φ s) ^ 2 / (spectralMax w (torusCoverE u) - w (torusCoverE u, s)))
        volume ∧
      thresholdOmega φ w (torusCoverE u) =
        F_reg (u, 0) + Ω₂ (u, spectralMax w (torusCoverE u)) := by
    intro u hu
    have hu_out : u ∈ Metric.ball uBase r_out := Metric.ball_subset_ball hr₀_out hu
    have hu_rc : u ∈ Metric.ball uBase r_c := Metric.ball_subset_ball hr₀_rc hu
    have hu_m : u ∈ Metric.ball uBase r_m := Metric.ball_subset_ball hr₀_rm hu
    have hψ_open : IsOpen ((fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁) := by
      have hψu_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ_m) := fun y hy ↦
        (hψ_an (u, y) ⟨hu_m, hy⟩).comp_of_eq ((analyticAt_const (v := u)).prod analyticAt_id) rfl
      exact isOpen_image_of_analytic Metric.isOpen_ball
        (hψu_an.mono (Metric.ball_subset_ball hγ₁_m.le))
        fun y hy ↦ ((hψ_chart u hu_m).2.2.2.2.2.2.2 y (Metric.ball_subset_ball hγ₁_m.le hy)).1
    have hψ_diff : ∀ y ∈ Metric.ball (0 : E3) γ₁,
        HasFDerivAt (fun y' ↦ ψLift (u, y')) (fderiv ℝ (fun y' ↦ ψLift (u, y')) y) y ∧
          0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) y).toLinearMap.det := fun y hy ↦ by
      have hy_m : y ∈ Metric.ball (0 : E3) γ_m := Metric.ball_subset_ball hγ₁_m.le hy
      have hψu_an : AnalyticAt ℝ (fun y' ↦ ψLift (u, y')) y :=
        (hψ_an (u, y) ⟨hu_m, hy_m⟩).comp_of_eq ((analyticAt_const (v := u)).prod analyticAt_id) rfl
      exact ⟨hψu_an.differentiableAt.hasFDerivAt, ((hψ_chart u hu_m).2.2.2.2.2.2.2 y hy_m).2⟩
    have hres := threshold_ball_integral_eq hφ_an.continuous hw_an.continuous hγ₁_pos hγ₁_R hγ₁_m
      hr₀_rm hu hψ_an ((Set.image_mono (Metric.ball_subset_ball hγ₁_m.le)).trans
        (hψ_chart u hu_m).2.2.1)
      ((hψ_chart u hu_m).2.1.mono (Metric.ball_subset_ball hγ₁_m.le)) hψ_open
      (fun y hy ↦ (hψ_chart u hu_m).2.2.2.2.2.2.1 y (Metric.ball_subset_ball hγ₁_m.le hy))
      hψ_diff (hτ_bd u hu_rc) (hM_mem u hu_out) (hΩ₂_compl u hu_out)
      (hΩ₂_split u hu_out) (fun z hz hzM ↦ (homega_series u hu z hz hzM).2)
    rw [← hF_reg_zero u hu_rc] at hres
    exact hres
  refine ⟨r₀, hr₀_pos, γ₁, hγ₁_pos, R, hγ₁_R, ρ_z, hρ_z_pos, M_τ, hM_τ_pos,
    ψLift, Ω₂, τ, F_reg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, homega_series, hthreshold⟩
  · exact (Set.image_mono (Metric.ball_subset_ball hr₀_rm)).trans hcov_sub
  · exact hψ_an.mono (Set.prod_mono (Metric.ball_subset_ball hr₀_rm)
      (Metric.ball_subset_ball hγ₁_m.le))
  · exact hΩ₂_an.mono (Set.prod_mono (Metric.ball_subset_ball hr₀_out) Subset.rfl)
  · exact hF_reg_an.mono (Set.prod_mono (Metric.ball_subset_ball hr₀_rc) Subset.rfl)
  · exact fun n ↦ (hτ_an n).mono (Metric.ball_subset_ball hr₀_rc)
  · intro u hu
    have hu_m : u ∈ Metric.ball uBase r_m := Metric.ball_subset_ball hr₀_rm hu
    have hu_mr : u ∈ Metric.ball uBase r_mr := Metric.ball_subset_ball hr₀_mr hu
    have hu_out : u ∈ Metric.ball uBase r_out := Metric.ball_subset_ball hr₀_out hu
    let h := hψ_chart u hu_m
    refine ⟨h.1, h.2.1.mono (Metric.ball_subset_ball hγ₁_m.le),
      (Set.image_mono (Metric.ball_subset_ball hγ₁_m.le)).trans h.2.2.1, ?_,
      fun y hy ↦ h.2.2.2.2.2.2.1 y (Metric.ball_subset_ball hγ₁_m.le hy),
      fun y hy ↦ h.2.2.2.2.2.2.2 y (Metric.ball_subset_ball hγ₁_m.le hy),
      hmax_strict_u u hu_mr, hM_mem u hu_out⟩
    have hψu_an : AnalyticOnNhd ℝ (fun y ↦ ψLift (u, y)) (Metric.ball 0 γ_m) := fun y hy ↦
      (hψ_an (u, y) ⟨hu_m, hy⟩).comp_of_eq ((analyticAt_const (v := u)).prod analyticAt_id) rfl
    exact isOpen_image_of_analytic Metric.isOpen_ball
      (hψu_an.mono (Metric.ball_subset_ball hγ₁_m.le))
      fun y hy ↦ (h.2.2.2.2.2.2.2 y (Metric.ball_subset_ball hγ₁_m.le hy)).1
  · exact fun u hu ↦ hτ_bd u (Metric.ball_subset_ball hr₀_rc hu)
  · exact fun u hu ↦ hτ0 u (Metric.ball_subset_ball hr₀_rc hu)
  · exact fun u hu ↦ hseries_sph u (Metric.ball_subset_ball hr₀_rc hu)
  · exact fun u hu ↦ hF_reg_series u (Metric.ball_subset_ball hr₀_rc hu)
  · exact fun u hu ↦ hF_reg_zero u (Metric.ball_subset_ball hr₀_rc hu)
  · exact fun u hu ↦ hΩ₂_compl u (Metric.ball_subset_ball hr₀_out hu)

/-! ### Existence, positivity, right-hand limit, and analyticity (Lemma 2.4) -/

private theorem measure_singleton_torus3 (q : Torus3) : (volume : Measure Torus3) {q} = 0 := by
  obtain ⟨v, rfl⟩ := torusCoverE_surjective q
  have hsub : ({v} : Set E3) ⊆ Metric.ball v Real.pi :=
    Set.singleton_subset_iff.mpr (Metric.mem_ball_self Real.pi_pos)
  have heq : ∫⁻ _ in torusCoverE '' ({v} : Set E3), (1 : ℝ≥0∞) ∂volume =
      ∫⁻ _ in ({v} : Set E3), (1 : ℝ≥0∞) ∂volume :=
    setLIntegral_image_torusCoverE le_rfl hsub (fun _ ↦ 1)
  simpa [MeasureTheory.NullSingletonClass.measure_singleton v] using heq

/-- Existence (integrability) of the threshold integral $\Omega(p) = \Omega(p, M(p))$ at any point
`p : Torus3` where $w_p(\cdot)$ has a unique non-degenerate global maximum. -/
theorem integrable_thresholdOmega_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    Integrable (fun s : Torus3 ↦ (φ s) ^ 2 / (spectralMax w p - w (p, s))) volume := by
  obtain ⟨uBase, rfl⟩ := torusCoverE_surjective p
  obtain ⟨r₀, hr₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hthr⟩ :=
    exists_pizzetti_resolvent_data hH (δ := dist (torusCoverE uBase) p₀ + 1)
      (Metric.mem_ball.mpr (lt_add_one _)) hmax_p hhess_p
  exact (hthr uBase (Metric.mem_ball_self hr₀)).1

/-- Strict positivity $\Omega(p) > 0$ at any point `p : Torus3` where $w_p(\cdot)$ has a unique
non-degenerate global maximum. -/
theorem thresholdOmega_pos_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    0 < thresholdOmega φ w p := by
  have hint := integrable_thresholdOmega_of_max hH hmax_p hhess_p
  rw [hypothesis1_iff] at hH
  obtain ⟨hφ_an, ⟨q₁, hq₁⟩, hw_an, -, -⟩ := hH
  let qMax := canonicalMaxPoint w p
  have hM_eq : spectralMax w p = w (p, qMax) :=
    spectralMax_eq_of_max fun q ↦ by
      by_cases h : q = qMax
      · rw [h]
      · exact (hmax_p q h).le
  let g : Torus3 → ℝ := fun s ↦ (φ s) ^ 2 / (spectralMax w p - w (p, s))
  have hnn : ∀ s : Torus3, 0 ≤ g s := fun s ↦ by
    dsimp only [g]
    refine div_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
    by_cases h : s = qMax
    · rw [h, hM_eq]
    · exact (hmax_p s h).le.trans_eq hM_eq.symm
  let V : Set Torus3 := {s : Torus3 | φ s ≠ 0} \ {qMax}
  have hV_open : IsOpen V :=
    (isOpen_ne_fun hφ_an.continuous continuous_const).sdiff isClosed_singleton
  have hV_ne : V.Nonempty := by
    by_contra hV_empty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hV_empty
    have hV0 : (volume : Measure Torus3) {s : Torus3 | φ s ≠ 0} = 0 :=
      measure_mono_null hV_empty (measure_singleton_torus3 qMax)
    have hpos := measure_pos_of_isOpen_nonempty
      (isOpen_ne_fun hφ_an.continuous continuous_const) ⟨q₁, hq₁⟩
    exact hpos.ne' hV0
  obtain ⟨s₀, hs₀⟩ := hV_ne
  have hs₀_pos : 0 < g s₀ := by
    refine div_pos (sq_pos_of_ne_zero hs₀.1) ?_
    rw [sub_pos, hM_eq]
    exact hmax_p s₀ (by simpa using hs₀.2)
  let U : Set Torus3 := V ∩ g ⁻¹' Set.Ioi (g s₀ / 2)
  have hU_open : IsOpen U := by
    refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
    have hs_cont : ContinuousAt g s := by
      have hden : spectralMax w p - w (p, s) ≠ 0 := by
        rw [sub_ne_zero, hM_eq]
        exact (hmax_p s (by simpa using hs.1.2)).ne'
      exact ((hφ_an.continuous.pow 2).continuousAt).div
        (continuousAt_const.sub (hw_an.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousAt) hden
    obtain ⟨W, hW_sub, hW_open, hsW⟩ := mem_nhds_iff.mp (hs_cont.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hs.2))
    exact ⟨V ∩ W, fun x hx ↦ ⟨hx.1, hW_sub hx.2⟩, hV_open.inter hW_open, ⟨hs.1, hsW⟩⟩
  have hU_pos : 0 < (volume : Measure Torus3).real U :=
    ENNReal.toReal_pos (measure_pos_of_isOpen_nonempty hU_open
      ⟨s₀, ⟨hs₀, half_lt_self hs₀_pos⟩⟩).ne' (measure_ne_top volume U)
  have h1 : (g s₀ / 2) * (volume : Measure Torus3).real U ≤ ∫ s in U, g s := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on integrableOn_const hint.integrableOn hU_open.measurableSet
      fun _ hs ↦ le_of_lt hs.2
  have h2 : ∫ s in U, g s ≤ thresholdOmega φ w p := by
    rw [thresholdOmega_def]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)
  exact lt_of_lt_of_le (mul_pos (half_pos hs₀_pos) hU_pos) (h1.trans h2)

/-- Strict positivity $\mu(p) = \Omega(p)^{-1} > 0$ of the coupling constant threshold
(`LDD_JMAA.tex` lines 420–426). -/
theorem couplingThreshold_pos_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    0 < couplingThreshold φ w p := by
  rw [couplingThreshold_def]
  exact inv_pos.mpr (thresholdOmega_pos_of_max hH hmax_p hhess_p)

/-- Right-hand threshold limit $\lim_{z \to M(p)^+} \Omega(p; z) = \Omega(p)$
(Eq. (2.11), label: `Omega_1`). -/
theorem tendsto_omegaReal_spectralMax_right_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    Tendsto (omegaReal φ w p) (𝓝[>] (spectralMax w p)) (𝓝 (thresholdOmega φ w p)) := by
  obtain ⟨uBase, rfl⟩ := torusCoverE_surjective p
  obtain ⟨r₀, hr₀_pos, γ, hγ_pos, R, hγ_R, ρ_z, hρ_z_pos, M_τ, _, ψLift, Ω₂, τ, F_reg,
    _, _, hΩ₂_an, _, _, _, hτ_bd, _, _, _, hF_reg_zero, _, homega_series, hthreshold⟩ :=
    exists_pizzetti_resolvent_data hH (δ := dist (torusCoverE uBase) p₀ + 1)
      (Metric.mem_ball.mpr (lt_add_one _)) hmax_p hhess_p
  have hu : uBase ∈ Metric.ball uBase r₀ := Metric.mem_ball_self hr₀_pos
  let M_p := spectralMax w (torusCoverE uBase)
  have h1 : Tendsto (fun z : ℝ ↦ ∑' n : ℕ, τ n uBase * radialIntegral γ (n + 1) (M_p - z))
      (𝓝[>] M_p) (𝓝 (F_reg (uBase, 0))) := by
    rw [hF_reg_zero uBase hu]
    have hR_pos : 0 < R := hγ_pos.trans hγ_R
    let ρ_ratio : ℝ := (γ / R) ^ 2
    have hρ_lt : ρ_ratio < 1 := by
      have hlt : γ / R < 1 := (div_lt_one hR_pos).mpr hγ_R
      have hnn : 0 ≤ γ / R := div_nonneg hγ_pos.le hR_pos.le
      dsimp [ρ_ratio]; nlinarith
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (sq_nonneg _) hρ_lt).mul_left (M_τ * γ))
      (fun n ↦ ?_) ?_
    · have hsub_lt : Tendsto (fun z : ℝ ↦ M_p - z) (𝓝[>] M_p) (𝓝[<] 0) := by
        have hcont : ContinuousAt (fun z : ℝ ↦ M_p - z) M_p :=
          continuousAt_const.sub continuousAt_id
        exact tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi M_p)),
            by filter_upwards [self_mem_nhdsWithin] with z hz; exact sub_neg.mpr hz⟩
      exact tendsto_const_nhds.mul ((tendsto_radialIntegral_zero_left hγ_pos
        (Nat.le_add_left 1 n)).comp hsub_lt)
    · filter_upwards [self_mem_nhdsWithin] with z hz n
      have hζ_neg : M_p - z < 0 := sub_neg.mpr hz
      have hri_bd : ‖radialIntegral γ (n + 1) (M_p - z)‖ ≤ γ ^ (2 * n) * γ := by
        rw [radialIntegral_eq_setIntegral_Ioo hγ_pos.le, Real.norm_eq_abs, abs_of_nonneg]
        · have hmono : ∫ r in Set.Ioo 0 γ, r ^ (2 * (n + 1)) / (r ^ 2 - (M_p - z)) ≤
              ∫ _r in Set.Ioo 0 γ, γ ^ (2 * n) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo
              fun r hr ↦ ?_
            · exact ((continuous_pow _).div ((continuous_pow 2).sub continuous_const)
                fun r ↦ by dsimp; nlinarith [sq_nonneg r]).continuousOn.integrableOn_Icc.mono_set
                Set.Ioo_subset_Icc_self
            · have hr2_le : r ^ 2 / (r ^ 2 - (M_p - z)) ≤ 1 :=
                (div_le_one (by nlinarith [sq_nonneg r])).mpr (by linarith)
              have hr2_nn : 0 ≤ r ^ 2 / (r ^ 2 - (M_p - z)) :=
                div_nonneg (sq_nonneg r) (by nlinarith [sq_nonneg r])
              rw [show r ^ (2 * (n + 1)) / (r ^ 2 - (M_p - z)) =
                  r ^ (2 * n) * (r ^ 2 / (r ^ 2 - (M_p - z))) by
                rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring]
              calc r ^ (2 * n) * (r ^ 2 / (r ^ 2 - (M_p - z)))
                  ≤ γ ^ (2 * n) * 1 :=
                    mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2.le _) hr2_le hr2_nn (by positivity)
                _ = γ ^ (2 * n) := mul_one _
          simpa [Real.volume_real_Ioo_of_le hγ_pos.le, mul_comm] using hmono
        · exact setIntegral_nonneg measurableSet_Ioo fun r hr ↦
            div_nonneg (pow_nonneg hr.1.le _) (by nlinarith [sq_nonneg r])
      rw [norm_mul, Real.norm_eq_abs]
      calc |τ n uBase| * ‖radialIntegral γ (n + 1) (M_p - z)‖
          ≤ (M_τ * R⁻¹ ^ (2 * n)) * (γ ^ (2 * n) * γ) :=
            mul_le_mul (hτ_bd uBase hu n) hri_bd (norm_nonneg _)
              ((abs_nonneg _).trans (hτ_bd uBase hu n))
        _ = (M_τ * γ) * ρ_ratio ^ n := by
            dsimp [ρ_ratio]
            rw [← pow_mul, div_pow, div_eq_mul_inv, inv_pow]
            ring
  have h2 : Tendsto (fun z : ℝ ↦ Ω₂ (uBase, z)) (𝓝[>] M_p) (𝓝 (Ω₂ (uBase, M_p))) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ Ω₂ (uBase, z)) M_p :=
      ((hΩ₂_an (uBase, M_p) ⟨hu, Metric.mem_ball_self hρ_z_pos⟩).comp
        (analyticAt_const.prod analyticAt_id)).continuousAt
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : omegaReal φ w (torusCoverE uBase) =ᶠ[𝓝[>] M_p]
      fun z : ℝ ↦ (∑' n : ℕ, τ n uBase * radialIntegral γ (n + 1) (M_p - z)) + Ω₂ (uBase, z) := by
    filter_upwards
      [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_z_pos)),
        self_mem_nhdsWithin] with z hz hz_gt
    exact (homega_series uBase hu z hz hz_gt).2
  rw [(hthreshold uBase hu).2]
  exact (h1.add h2).congr' hev.symm

/-- Local real-analyticity of $\Omega(p)$ at any `p : Torus3` where $w_p(\cdot)$ has a unique
non-degenerate global maximum (**Lemma 2.4**, label: `integral`). -/
theorem contMDiffAt_thresholdOmega_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    ContMDiffAt torusModel 𝓘(ℝ) ω (thresholdOmega φ w) p := by
  obtain ⟨uBase, rfl⟩ := torusCoverE_surjective p
  have hH_orig := hH
  rw [hypothesis1_iff] at hH
  obtain ⟨-, -, hw_an, -, -⟩ := hH
  obtain ⟨r_b, hr_b_pos, qLift, hq_an, hq_spec⟩ :=
    exists_local_max_branch_lift hH_orig hmax_p hhess_p
  obtain ⟨r₀, hr₀_pos, γ, hγ_pos, _, _, ρ_z, hρ_z_pos, _, _, _, Ω₂, _, F_reg,
    _, _, hΩ₂_an, hF_reg_an, _, _, _, _, _, _, _, _, _, hthreshold⟩ :=
    exists_pizzetti_resolvent_data hH_orig (δ := dist (torusCoverE uBase) p₀ + 1)
      (Metric.mem_ball.mpr (lt_add_one _)) hmax_p hhess_p
  have hw_cd := contDiff_prod_torusCoverE_comp hw_an
  have hM_an : AnalyticAt ℝ (fun u : E3 ↦ spectralMax w (torusCoverE u)) uBase := by
    have hcomp_an : AnalyticAt ℝ (fun u : E3 ↦ w (torusCoverE u, torusCoverE (qLift u))) uBase :=
      (hw_cd.contDiffAt (n := ω)).analyticAt.comp_of_eq
        (analyticAt_id.prod (hq_an uBase (Metric.mem_ball_self hr_b_pos))) rfl
    refine hcomp_an.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_b_pos)] with u hu
    obtain ⟨_, hq_lt, -, -⟩ := hq_spec u hu
    exact (spectralMax_eq_of_max fun s ↦ by
      by_cases hs : s = torusCoverE (qLift u)
      · rw [hs]
      · exact (hq_lt s hs).le).symm
  have hF_an : AnalyticAt ℝ (fun u : E3 ↦ F_reg (u, 0)) uBase :=
    (hF_reg_an (uBase, 0) ⟨Metric.mem_ball_self hr₀_pos,
      Metric.mem_ball_self (by positivity)⟩).comp_of_eq
      (analyticAt_id.prod (analyticAt_const (v := (0 : ℝ)))) rfl
  have hΩ₂_u_an : AnalyticAt ℝ (fun u : E3 ↦ Ω₂ (u, spectralMax w (torusCoverE u))) uBase :=
    (hΩ₂_an (uBase, spectralMax w (torusCoverE uBase))
      ⟨Metric.mem_ball_self hr₀_pos, Metric.mem_ball_self hρ_z_pos⟩).comp_of_eq
      (analyticAt_id.prod hM_an) rfl
  refine contMDiffAt_comp_torusCoverE_iff.mp ?_
  refine (hF_an.add hΩ₂_u_an).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)] with u hu
  exact (hthreshold u hu).2.symm

/-- Local real-analyticity of $\mu(p) = \Omega(p)^{-1}$ at any `p : Torus3` where $w_p(\cdot)$ has
a unique non-degenerate global maximum. -/
theorem contMDiffAt_couplingThreshold_of_max {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {p : Torus3}
    (hmax_p : ∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p))
    (hhess_p : ∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0) :
    ContMDiffAt torusModel 𝓘(ℝ) ω (couplingThreshold φ w) p := by
  obtain ⟨u, rfl⟩ := torusCoverE_surjective p
  have hpos := thresholdOmega_pos_of_max hH hmax_p hhess_p
  have hcm := contMDiffAt_thresholdOmega_of_max hH hmax_p hhess_p
  have hfun : couplingThreshold φ w = fun q ↦ (thresholdOmega φ w q)⁻¹ :=
    funext (couplingThreshold_def φ w)
  rw [hfun]
  exact contMDiffAt_comp_torusCoverE_iff.mp
    ((contMDiffAt_comp_torusCoverE_iff.mpr hcm).inv hpos.ne')

/-- **Lemma 2.4** (label: `integral`) on any Lemma 2.1 branch neighborhood $U_\delta(p_0)$:
if $U_\delta(p_0)$ carries the unique non-degenerate maximum branch $\mathbf{q}_0(p)$ of Lemma 2.1,
then on all of $U_\delta(p_0)$ the threshold integral $\Omega(p)$ exists, is strictly positive,
equals $\lim_{z \to M(p)^+} \Omega(p; z)$, and both $\Omega$ and $\mu$ are real-analytic on
$U_\delta(p_0)$. -/
theorem lemma_integral_of_branch {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) {δ : ℝ}
    (hbranch : ∀ p ∈ Metric.ball p₀ δ,
      (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
      (∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
        TauCeti.criticalHessian torusModel (dispersionSlice w p) (canonicalMaxPoint w p) v v < 0)) :
    ContMDiffOn torusModel 𝓘(ℝ) ω (thresholdOmega φ w) (Metric.ball p₀ δ) ∧
    ContMDiffOn torusModel 𝓘(ℝ) ω (couplingThreshold φ w) (Metric.ball p₀ δ) ∧
    ∀ p ∈ Metric.ball p₀ δ,
      Integrable (fun s : Torus3 ↦ (φ s) ^ 2 / (spectralMax w p - w (p, s))) volume ∧
      0 < thresholdOmega φ w p ∧
      0 < couplingThreshold φ w p ∧
      Tendsto (omegaReal φ w p) (𝓝[>] (spectralMax w p)) (𝓝 (thresholdOmega φ w p)) := by
  refine ⟨fun p hp ↦ (contMDiffAt_thresholdOmega_of_max hH (hbranch p hp).1
      (hbranch p hp).2).contMDiffWithinAt,
    fun p hp ↦ (contMDiffAt_couplingThreshold_of_max hH (hbranch p hp).1
      (hbranch p hp).2).contMDiffWithinAt,
    fun p hp ↦ ⟨integrable_thresholdOmega_of_max hH (hbranch p hp).1 (hbranch p hp).2,
      thresholdOmega_pos_of_max hH (hbranch p hp).1 (hbranch p hp).2,
      couplingThreshold_pos_of_max hH (hbranch p hp).1 (hbranch p hp).2,
      tendsto_omegaReal_spectralMax_right_of_max hH (hbranch p hp).1 (hbranch p hp).2⟩⟩

/-- **Lemma 2.4** (label: `integral`) combined with Lemma 2.1:
under `Hypothesis1 φ w p₀ q₀`, there exists $\delta > 0$ such that on $U_\delta(p_0)$,
$\mathbf{q}_0(p)$ is the unique non-degenerate maximum, $\Omega(p)$ exists, is positive,
equals $\lim_{z \to M(p)^+} \Omega(p; z)$, and $\Omega$ and $\mu$ are real-analytic. -/
theorem lemma_integral {φ : Torus3 → ℝ} {w : Torus3 × Torus3 → ℝ}
    {p₀ q₀ : Torus3} (hH : Hypothesis1 φ w p₀ q₀) :
    ∃ δ > 0,
      canonicalMaxPoint w p₀ = q₀ ∧
      ContMDiffOn torusModel torusModel ω (canonicalMaxPoint w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (spectralMax w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (thresholdOmega φ w) (Metric.ball p₀ δ) ∧
      ContMDiffOn torusModel 𝓘(ℝ) ω (couplingThreshold φ w) (Metric.ball p₀ δ) ∧
      ∀ p ∈ Metric.ball p₀ δ,
        spectralMax w p = w (p, canonicalMaxPoint w p) ∧
        (∀ q : Torus3, q ≠ canonicalMaxPoint w p → w (p, q) < w (p, canonicalMaxPoint w p)) ∧
        TauCeti.IsManifoldNondegenerateCriticalPoint torusModel
          (dispersionSlice w p) (canonicalMaxPoint w p) ∧
        (∀ v : TangentSpace torusModel (canonicalMaxPoint w p), v ≠ 0 →
          TauCeti.criticalHessian torusModel (dispersionSlice w p)
            (canonicalMaxPoint w p) v v < 0) ∧
        Integrable (fun s : Torus3 ↦ (φ s) ^ 2 / (spectralMax w p - w (p, s))) volume ∧
        0 < thresholdOmega φ w p ∧
        0 < couplingThreshold φ w p ∧
        Tendsto (omegaReal φ w p) (𝓝[>] (spectralMax w p)) (𝓝 (thresholdOmega φ w p)) := by
  obtain ⟨δ, hδ_pos, hq₀, hq_cm, hM_cm, hbranch⟩ := exists_nondegenerate_max_branch hH
  obtain ⟨hΩ_cm, hμ_cm, hprop⟩ :=
    lemma_integral_of_branch hH fun p hp ↦ ⟨(hbranch p hp).2.1, (hbranch p hp).2.2.2⟩
  refine ⟨δ, hδ_pos, hq₀, hq_cm, hM_cm, hΩ_cm, hμ_cm, fun p hp ↦ ?_⟩
  obtain ⟨hM_eq, hmax, hnd, hhess⟩ := hbranch p hp
  obtain ⟨hint, hΩ_pos, hμ_pos, hlim⟩ := hprop p hp
  exact ⟨hM_eq, hmax, hnd, hhess, hint, hΩ_pos, hμ_pos, hlim⟩

end Papers.arxiv_1412_0598

end
