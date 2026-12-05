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

public import Papers.arxiv_1412_0598.MainTheorem
public import Papers.arxiv_1412_0598.ModelWitnesses

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Concrete Non-Vacuity Witnesses and Statement Discrepancy Counterexamples

This module provides concrete intended-domain instantiations of `main_theorem` and
`remark_regular_point` in both threshold regimes ($\varphi(\mathbf{q}_0(0)) \neq 0$ energy
resonance and $\varphi(\mathbf{q}_0(0)) = 0$ threshold eigenvalue), together with explicit
counterexamples under standard Lean axioms for all six statement discrepancies identified in
`arXiv:1412.0598v1` (`LDD_JMAA.tex`).

## Main declarations

* `Papers.arxiv_1412_0598.constFormFactor_trigDispersion_nonvacuity`,
  `Papers.arxiv_1412_0598.sinFormFactor_trigDispersion_nonvacuity`: joint non-vacuity checks
  for `main_theorem` and `remark_regular_point` in the resonance and threshold-eigenvalue regimes.
* `Papers.arxiv_1412_0598.erratum_defregular_corollary_trivial`: refutes the literal $L^2$
  regularity equivalence of Definition 1.2 and Corollary 2.7 at
  $\mu = \mu(0)$ in the $\varphi(\mathbf{q}_0(0)) \neq 0$ regime.
* `Papers.arxiv_1412_0598.erratum_tau0_missing_four_pi`: witnesses the $4\pi = \mathrm{Area}(S^2)$
  factor and Jacobian determinant $\det D_y\psi(0, 0)$ omitted in Eq. (2.10) and Lemma 2.8.
* `Papers.arxiv_1412_0598.erratum_asymptotics1_integral_overload`: witnesses divergence (`= ⊤`)
  of the $\|y\|^{-4}$ $L^2$-norm integral in Eq. (2.14) versus finiteness of the
  threshold resolvent integral $\Omega_1(0)$ from Eq. (2.10).
* `Papers.arxiv_1412_0598.erratum_eigenvalue_not_antitone`: refutes the decreasing-in-$\mu$
  remark on lines 876–879 of the proof of Theorem 1.6(i).
* `Papers.arxiv_1412_0598.coupledDispersion`,
  `Papers.arxiv_1412_0598.hypothesis1_constFormFactor_coupledDispersion`,
  `Papers.arxiv_1412_0598.erratum_main_theorem_i_domain_restriction`: proves that for any
  neighborhood $U_\delta(0)$, there exist $\mu > \mu(0)$ and $p_1 \in U_\delta(0)$ with
  $\mu < \mu(p_1)$ where $H_\mu(p_1)$ has no eigenvalue in $[M(p_1), +\infty)$, demonstrating that
  $p$-analyticity in Theorem 1.6(i) requires restricting to
  $\{p \in U_\delta(p_0) \mid \mu(p) < \mu\}$ (or shrinking $\delta$ depending on $\mu$).
* `Papers.arxiv_1412_0598.erratum_main_theorem_ii_endpoint`: refutes omission of the endpoint
  $\mu = \mu(p)$ in Theorem 1.6(ii) for the half-open interval $(M(p), +\infty)$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 1 (Definition 1.2, lines 428–432;
  Theorem 1.6(i)–(ii), lines 475–490) and Section 2 (Eq. (2.10), line 684;
  Eq. (2.14), lines 734–740; Corollary 2.7, lines 804–807; Lemma 2.8, line 820;
  Theorem 1.6 proof, lines 876–879).

## Formalization notes

All six formalization notes documented in `Papers/arxiv_1412_0598/README.md`
(`## Formalization Notes`) are formally witnessed in this file under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal InnerProductSpace

/-! ### Joint non-vacuity checks for `main_theorem` and `remark_regular_point` -/

/-- Joint non-vacuity witness for `main_theorem` and `remark_regular_point` in the
energy-resonance regime (`constFormFactor`, `trigDispersion`): `Hypothesis1` holds at `(0, 0)`,
$M(0) = 0$, $\mu(0) > 0$, $M(0)$ is an energy resonance (and not an $L^2$ eigenvalue) at
$\mu = \mu(0)$, the unique eigenvalue above $M(0)$ exists for $\mu = \mu(0) + 1$, and the
eigenvalue count above $M(0)$ satisfies `remark_regular_point` on a neighborhood of `0`. -/
theorem constFormFactor_trigDispersion_nonvacuity :
    Hypothesis1 constFormFactor trigDispersion 0 0 ∧
      canonicalMaxPoint trigDispersion 0 = 0 ∧
      spectralMax trigDispersion 0 = 0 ∧
      0 < thresholdOmega constFormFactor trigDispersion 0 ∧
      0 < couplingThreshold constFormFactor trigDispersion 0 ∧
      IsEnergyResonance constFormFactor trigDispersion
        (couplingThreshold constFormFactor trigDispersion 0) 0 ∧
      ¬ Module.End.HasEigenvalue
          (friedrichsOperator constFormFactor trigDispersion
            (couplingThreshold constFormFactor trigDispersion 0) 0 : Module.End ℂ TorusL2)
          (spectralMax trigDispersion 0 : ℂ) ∧
      (∃! E : ℝ, spectralMax trigDispersion 0 < E ∧
        Module.End.HasEigenvalue
          (friedrichsOperator constFormFactor trigDispersion
            (couplingThreshold constFormFactor trigDispersion 0 + 1) 0 : Module.End ℂ TorusL2)
          (E : ℂ)) ∧
      (∃ δ > 0, canonicalMaxPoint trigDispersion 0 = 0 ∧
        ∀ p ∈ Metric.ball (0 : Torus3) δ,
          let G : Set ℝ :=
            {μ : ℝ | 0 < μ ∧ IsRegularThreshold constFormFactor trigDispersion μ p}
          let eigCount : ℝ → ℕ∞ := fun μ ↦
            {E : ℝ | spectralMax trigDispersion p < E ∧
              Module.End.HasEigenvalue
                (friedrichsOperator constFormFactor trigDispersion μ p : Module.End ℂ TorusL2)
                (E : ℂ)}.encard
          (∀ μ ∈ G, μ < couplingThreshold constFormFactor trigDispersion p → eigCount μ = 0) ∧
            (∀ μ ∈ G, couplingThreshold constFormFactor trigDispersion p < μ → eigCount μ = 1) ∧
            ∀ μ₀ ∈ G, ∃ ε > 0, ∀ μ ∈ Metric.ball μ₀ ε,
              μ ∈ G ∧ eigCount μ = eigCount μ₀) := by
  have hH := hypothesis1_constFormFactor_trigDispersion
  obtain ⟨δ, hδ, _, _, _, _, _, hpt, _, _⟩ := main_theorem hH
  obtain ⟨hΩ, hμ, hex, _, _, _, _, _, _, _, _, hres, _, heig, _⟩ :=
    hpt 0 (Metric.mem_ball_self hδ)
  let μ₀ : ℝ := couplingThreshold constFormFactor trigDispersion 0
  have hne : constFormFactor (canonicalMaxPoint trigDispersion 0) ≠ 0 :=
    constFormFactor_canonicalMaxPoint_ne_zero
  refine ⟨hH, canonicalMaxPoint_trigDispersion_zero, spectralMax_trigDispersion_zero,
    hΩ, hμ, ?_, ?_, ?_, remark_regular_point hH⟩
  · exact (hres μ₀).mpr ⟨rfl, hne⟩
  · intro heig0
    exact hne ((heig μ₀).mp heig0).2
  · exact (hex (μ₀ + 1)).mpr (lt_add_one μ₀)

/-- Joint non-vacuity witness for `main_theorem` in the threshold-eigenvalue regime
(`sinFormFactor`, `trigDispersion`): `Hypothesis1` holds at `(0, 0)`, $M(0) = 0$, $\mu(0) > 0$,
and at $\mu = \mu(0)$, $M(0) = 0$ is an $L^2(\mathbb{T}^3)$ eigenvalue (and not an energy
resonance). -/
theorem sinFormFactor_trigDispersion_nonvacuity :
    Hypothesis1 sinFormFactor trigDispersion 0 0 ∧
      canonicalMaxPoint trigDispersion 0 = 0 ∧
      spectralMax trigDispersion 0 = 0 ∧
      0 < thresholdOmega sinFormFactor trigDispersion 0 ∧
      0 < couplingThreshold sinFormFactor trigDispersion 0 ∧
      Module.End.HasEigenvalue
        (friedrichsOperator sinFormFactor trigDispersion
          (couplingThreshold sinFormFactor trigDispersion 0) 0 : Module.End ℂ TorusL2)
        (spectralMax trigDispersion 0 : ℂ) ∧
      ¬ IsEnergyResonance sinFormFactor trigDispersion
          (couplingThreshold sinFormFactor trigDispersion 0) 0 := by
  have hH := hypothesis1_sinFormFactor_trigDispersion
  obtain ⟨δ, hδ, _, _, _, _, _, hpt, _, _⟩ := main_theorem hH
  obtain ⟨hΩ, hμ, _, _, _, _, _, _, _, _, _, hres, _, heig, _⟩ :=
    hpt 0 (Metric.mem_ball_self hδ)
  let μ₀ : ℝ := couplingThreshold sinFormFactor trigDispersion 0
  have heq0 : sinFormFactor (canonicalMaxPoint trigDispersion 0) = 0 :=
    sinFormFactor_canonicalMaxPoint_eq_zero
  refine ⟨hH, canonicalMaxPoint_base hH, spectralMax_trigDispersion_zero,
    hΩ, hμ, ?_, ?_⟩
  · exact (heig μ₀).mpr ⟨rfl, heq0⟩
  · intro hres0
    exact ((hres μ₀).mp hres0).2 heq0

/-! ### Statement discrepancies 1–4 and 6 on trigonometric models -/

/-- **Discrepancy 1 (Definition 1.2 lines 428–432, Corollary 2.7 lines 804–807)**:
at `p = 0` and $\mu = \mu(0)$ in the $\varphi(\mathbf{q}_0(0)) \neq 0$ regime, the equation
$H_\mu(0)f = M(0)f$ has only the trivial $L^2(\mathbb{T}^3)$ solution (`IsL2RegularThreshold`)
even though $\mu = \mu(0)$, refuting the literal $L^2$ equivalence
`IsL2RegularThreshold φ w μ p ↔ μ ≠ μ(p)`. The sharp equivalence holds for the $L^1(\mathbb{T}^3)$
regularity predicate `IsRegularThreshold`. -/
theorem erratum_defregular_corollary_trivial :
    let φ := constFormFactor
    let w := trigDispersion
    let μ₀ := couplingThreshold φ w 0
    Hypothesis1 φ w 0 0 ∧
      0 < μ₀ ∧
      IsL2RegularThreshold φ w μ₀ 0 ∧
      ¬ IsRegularThreshold φ w μ₀ 0 := by
  intro φ w μ₀
  have hH := hypothesis1_constFormFactor_trigDispersion
  obtain ⟨δ, hδ, _, _, _, _, _, hprop⟩ := lemma_integral hH
  obtain ⟨_, hmax_0, _, hhess_0, _, _, hμ₀_pos, _⟩ := hprop 0 (Metric.mem_ball_self hδ)
  have hl2 : IsL2RegularThreshold φ w μ₀ 0 :=
    (isL2RegularThreshold_iff_of_max hH hmax_0 hhess_0 μ₀).mpr
      (Or.inr constFormFactor_canonicalMaxPoint_ne_zero)
  have hl1 : ¬ IsRegularThreshold φ w μ₀ 0 := by
    rw [corollary_trivial_of_max hH hmax_0 hhess_0 μ₀]
    exact not_not.mpr rfl
  exact ⟨hH, hμ₀_pos, hl2, hl1⟩

/-- **Discrepancy 2 (Eq. (2.10) line 684, Lemma 2.8 line 820)**:
for `(constFormFactor, trigDispersion)` at `p = 0`, the true leading Pizzetti coefficient
$\tau_0(0)$ in Eq. (2.9) and Eq. (2.19) carries the unit-sphere area factor
$\mathrm{Area}(S^2) = 4\pi$ together with $\det D_y\psi(0, 0) > 0$, hence differs strictly from
the paper's omitted-factor formula $\varphi^2(\mathbf{q}_0(0))\det D_y\psi(0, 0)$. -/
theorem erratum_tau0_missing_four_pi :
    let φ := constFormFactor
    let w := trigDispersion
    ∃ (u : E3) (γ : ℝ) (ψLift : E3 × E3 → E3) (τ₀ : ℝ),
      Hypothesis1 φ w 0 0 ∧
      0 < γ ∧ torusCoverE u = 0 ∧
      torusCoverE (ψLift (u, 0)) = canonicalMaxPoint w 0 ∧
      (∀ y ∈ Metric.ball (0 : E3) γ,
        w (0, torusCoverE (ψLift (u, y))) = spectralMax w 0 - ‖y‖ ^ 2) ∧
      0 < (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
      τ₀ = sphereAvg φ ψLift u 0 ∧
      τ₀ = 4 * Real.pi * (φ (canonicalMaxPoint w 0)) ^ 2 *
        (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det ∧
      τ₀ ≠ (φ (canonicalMaxPoint w 0)) ^ 2 *
        (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det := by
  intro φ w
  have hH := hypothesis1_constFormFactor_trigDispersion
  obtain ⟨δ, hδ, _, _, _, _, _, hprop⟩ := lemma_integral hH
  obtain ⟨_, hmax_0, _, hhess_0, _, _, _, _⟩ := hprop 0 (Metric.mem_ball_self hδ)
  obtain ⟨_, _, τ₀, _, u, γ, ψLift, τ, _, hγ, hu, hψ0, hquad, hdet0, hτ_zero, hτ₀_eq,
    -, -, -, hsph, _⟩ := puiseux_representation_of_max hH hmax_0 hhess_0
  have hsph0 : τ₀ = sphereAvg φ ψLift u 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-γ) γ := ⟨neg_nonpos.mpr hγ.le, hγ.le⟩
    have hts := (hsph 0 h0).tsum_eq
    have hsing : (∑' n : ℕ, τ n * (0 : ℝ) ^ (2 * n)) = τ 0 * (0 : ℝ) ^ (2 * 0) :=
      tsum_eq_single 0 fun n hn ↦ by
        have hmul : 2 * n ≠ 0 := by omega
        simp [zero_pow hmul]
    rw [hsing] at hts
    simpa [hτ_zero] using hts
  have hne : τ₀ ≠ (φ (canonicalMaxPoint w 0)) ^ 2 *
      (fderiv ℝ (fun y' ↦ ψLift (u, y')) 0).toLinearMap.det := by
    rw [hτ₀_eq]
    dsimp only [φ]
    rw [constFormFactor_apply, one_pow, mul_one]
    have hpi : (1 : ℝ) < 4 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  exact ⟨u, γ, ψLift, τ₀, hH, hγ, hu, hψ0, hquad, hdet0, hsph0, hτ₀_eq, hne⟩

/-- **Discrepancy 3 (Lemma 2.5, Eq. (2.14), lines 734–740)**:
for `(constFormFactor, trigDispersion)` at `p = 0`, the $\|y\|^{-4}$ $L^2$-norm integral written
as $\Omega_1(0)$ in Eq. (2.14) diverges (`= ⊤`) both on the Morse ball $U$ and in
polar coordinates, whereas the threshold resolvent inner integral $\Omega_1(0)$ from Eq. (2.10)
is finite (`< ⊤`), demonstrating that the two integrals cannot coincide. -/
theorem erratum_asymptotics1_integral_overload :
    let φ := constFormFactor
    let w := trigDispersion
    ∃ (γ : ℝ) (ψLift : E3 × E3 → E3),
      0 < γ ∧
      let U : Set Torus3 := torusCoverE '' ((fun y ↦ ψLift (0, y)) '' Metric.ball 0 γ)
      (∫⁻ s in U, ‖φ s / (spectralMax w 0 - w (0, s))‖ₑ ^ 2 ∂volume = ⊤) ∧
      (∫⁻ r in Set.Ioo 0 γ, ENNReal.ofReal (sphereAvg φ ψLift 0 r / r ^ 2) = ⊤) ∧
      (∫⁻ s in U, ‖(φ s) ^ 2 / (spectralMax w 0 - w (0, s))‖ₑ ∂volume < ⊤) := by
  intro φ w
  have hH := hypothesis1_constFormFactor_trigDispersion
  obtain ⟨hφ_an, -, -, -, -⟩ := hypothesis1_iff.mp hH
  obtain ⟨δ, hδ, _, _, _, _, _, hprop⟩ := lemma_integral hH
  obtain ⟨_, hmax_0, _, hhess_0, _, _, _, _⟩ := hprop 0 (Metric.mem_ball_self hδ)
  have hmem0 : torusCoverE (0 : E3) ∈ Metric.ball (0 : Torus3) δ := by
    rw [torusCoverE_zero]
    exact Metric.mem_ball_self hδ
  have hmax_c : ∀ q : Torus3, q ≠ canonicalMaxPoint w (torusCoverE 0) →
      w (torusCoverE 0, q) < w (torusCoverE 0, canonicalMaxPoint w (torusCoverE 0)) := by
    rw [torusCoverE_zero]
    exact hmax_0
  have hhess_c : ∀ v : TangentSpace torusModel (canonicalMaxPoint w (torusCoverE 0)), v ≠ 0 →
      TauCeti.criticalHessian torusModel (dispersionSlice w (torusCoverE 0))
        (canonicalMaxPoint w (torusCoverE 0)) v v < 0 := by
    rw [torusCoverE_zero]
    exact hhess_0
  obtain ⟨r₀, hr₀, γ, hγ, _, _, _, _, _, _, ψLift, _, _, _,
      _, hψ_an_prod, _, _, _, hloc, _, _, _, _, _, _, _, hthresh⟩ :=
    exists_pizzetti_resolvent_data hH hmem0 hmax_c hhess_c
  obtain ⟨hψ0, hψ_inj, hψ_pi, _, hψ_norm, hψ_diff, -, -⟩ :=
    hloc 0 (Metric.mem_ball_self hr₀)
  have hψ_an0 : AnalyticOnNhd ℝ (fun y ↦ ψLift (0, y)) (Metric.ball 0 γ) := fun y hy ↦
    (hψ_an_prod (0, y) ⟨Metric.mem_ball_self hr₀, hy⟩).comp_of_eq
      ((analyticAt_const (v := (0 : E3))).prod analyticAt_id) rfl
  have hφ_ne : φ (canonicalMaxPoint w (torusCoverE 0)) ≠ 0 := by
    rw [torusCoverE_zero]
    exact constFormFactor_canonicalMaxPoint_ne_zero
  have htop_U := lintegral_morseBall_inv_norm_pow_four_eq_top hφ_an hγ hψ_an0 hψ0 hψ_pi
    hψ_inj hψ_norm (fun y hy ↦ (hψ_diff y hy).2) hφ_ne
  have hsph_eq := lintegral_morseBall_inv_norm_pow_four_eq_sphereAvg hφ_an.continuous
    hψ_an0 hψ_pi hψ_inj hψ_norm (fun y hy ↦ (hψ_diff y hy).2)
  rw [torusCoverE_zero] at htop_U hsph_eq
  have hint : Integrable (fun s : Torus3 ↦ (φ s) ^ 2 / (spectralMax w 0 - w (0, s))) volume := by
    have h0 := (hthresh 0 (Metric.mem_ball_self hr₀)).1
    rw [torusCoverE_zero] at h0
    exact h0
  have hfin_U :
      ∫⁻ s in torusCoverE '' ((fun y ↦ ψLift (0, y)) '' Metric.ball 0 γ),
        ‖(φ s) ^ 2 / (spectralMax w 0 - w (0, s))‖ₑ ∂volume < ⊤ :=
    hint.integrableOn.2
  exact ⟨γ, ψLift, hγ, htop_U, hsph_eq.symm.trans htop_U, hfin_U⟩

/-- **Discrepancy 4 (Theorem 1.6(i) proof, lines 876–879)**:
lines 876–879 of `LDD_JMAA.tex` assert that $\mu \mapsto E(\mu, p)$ decreases monotonically on
$(\mu(p), +\infty)$, contradicting item (i) (`strictMonoOn_upperEigenvalue_coupling_of_max`). On
`(constFormFactor, trigDispersion)` at `p = 0`, `μ₀ + 1 < μ₀ + 2` gives strictly increasing
eigenvalues `E(μ₀ + 1, 0) < E(μ₀ + 2, 0)`. -/
theorem erratum_eigenvalue_not_antitone :
    let φ := constFormFactor
    let w := trigDispersion
    let μ₀ := couplingThreshold φ w 0
    μ₀ < μ₀ + 1 ∧
      μ₀ + 1 < μ₀ + 2 ∧
      upperEigenvalue φ w (μ₀ + 1) 0 < upperEigenvalue φ w (μ₀ + 2) 0 ∧
      ¬ AntitoneOn (fun μ ↦ upperEigenvalue φ w μ 0) (Set.Ioi μ₀) := by
  intro φ w μ₀
  have hH := hypothesis1_constFormFactor_trigDispersion
  obtain ⟨δ, hδ, _, _, _, _, _, hprop⟩ := lemma_integral hH
  obtain ⟨_, hmax_0, _, hhess_0, _, _, _, _⟩ := hprop 0 (Metric.mem_ball_self hδ)
  have hmono := strictMonoOn_upperEigenvalue_coupling_of_max hH hmax_0 hhess_0
  have h1 : μ₀ < μ₀ + 1 := lt_add_one μ₀
  have h2 : μ₀ < μ₀ + 2 := by linarith
  have h12 : μ₀ + 1 < μ₀ + 2 := by linarith
  have hlt : upperEigenvalue φ w (μ₀ + 1) 0 < upperEigenvalue φ w (μ₀ + 2) 0 :=
    hmono h1 h2 h12
  refine ⟨h1, h12, hlt, fun hanti ↦ ?_⟩
  exact not_le_of_gt hlt (hanti h1 h2 h12.le)

/-- **Discrepancy 6 (Theorem 1.6(ii), lines 488–490)**:
Theorem 1.6(ii) states that $H_\mu(p)$ has no eigenvalue in $(M(p), +\infty)$
if and only if $0 < \mu < \mu(p)$, omitting the threshold endpoint $\mu = \mu(p)$. Both for
`constFormFactor` ($\varphi(\mathbf{q}_0(0)) \neq 0$) and for `sinFormFactor`
($\varphi(\mathbf{q}_0(0)) = 0$), at $\mu = \mu(0) > 0$ there is still no eigenvalue in the open
interval $(M(0), +\infty)$. -/
theorem erratum_main_theorem_ii_endpoint :
    (let μ₁ := couplingThreshold constFormFactor trigDispersion 0;
      0 < μ₁ ∧
      ¬ (∃ E : ℝ, spectralMax trigDispersion 0 < E ∧
          Module.End.HasEigenvalue
            (friedrichsOperator constFormFactor trigDispersion μ₁ 0 : Module.End ℂ TorusL2)
            (E : ℂ)) ∧
      ¬ (0 < μ₁ ∧ μ₁ < μ₁)) ∧
    (let μ₂ := couplingThreshold sinFormFactor trigDispersion 0;
      0 < μ₂ ∧
      ¬ (∃ E : ℝ, spectralMax trigDispersion 0 < E ∧
          Module.End.HasEigenvalue
            (friedrichsOperator sinFormFactor trigDispersion μ₂ 0 : Module.End ℂ TorusL2)
            (E : ℂ)) ∧
      ¬ (0 < μ₂ ∧ μ₂ < μ₂)) := by
  refine ⟨?_, ?_⟩
  · intro μ₁
    have hH := hypothesis1_constFormFactor_trigDispersion
    obtain ⟨δ, hδ, _, _, _, _, _, hprop⟩ := lemma_integral hH
    obtain ⟨_, hmax_0, _, hhess_0, _, _, hpos, _⟩ := hprop 0 (Metric.mem_ball_self hδ)
    have hno := (no_eigenvalue_gt_spectralMax_iff_of_max hH hmax_0 hhess_0 μ₁).mpr le_rfl
    exact ⟨hpos, hno, fun h ↦ lt_irrefl _ h.2⟩
  · intro μ₂
    have hH := hypothesis1_sinFormFactor_trigDispersion
    obtain ⟨δ, hδ, _, _, _, _, _, hprop⟩ := lemma_integral hH
    obtain ⟨_, hmax_0, _, hhess_0, _, _, hpos, _⟩ := hprop 0 (Metric.mem_ball_self hδ)
    have hno := (no_eigenvalue_gt_spectralMax_iff_of_max hH hmax_0 hhess_0 μ₂).mpr le_rfl
    exact ⟨hpos, hno, fun h ↦ lt_irrefl _ h.2⟩

/-! ### Discrepancy 5: Coupled trigonometric dispersion and Theorem 1.6(i) domain -/

/-- A coupled real-analytic trigonometric dispersion on $\mathbb{T}^3 \times \mathbb{T}^3$:
$w(p, q) = -\sum_{i=1}^3 (1 - \cos p_i) - \bigl(1 + \tfrac{1}{4}(1 - \cos p_0)\bigr)
\sum_{i=1}^3 (1 - \cos q_i)$, satisfying `Hypothesis1` at `(0, 0)` while having coupling
threshold $\mu(p) = \bigl(1 + \tfrac{1}{4}(1 - \cos p_0)\bigr)\mu(0) > \mu(0)$ for $p_0 \neq 0$.
-/
def coupledDispersion (pq : Torus3 × Torus3) : ℝ :=
  -(∑ i : Fin 3, (1 - circleCos (pq.1 i))) -
    (1 + (1 / 4 : ℝ) * (1 - circleCos (pq.1 0))) *
      (∑ i : Fin 3, (1 - circleCos (pq.2 i)))

theorem coupledDispersion_def :
    coupledDispersion = fun pq : Torus3 × Torus3 ↦
      -(∑ i : Fin 3, (1 - circleCos (pq.1 i))) -
        (1 + (1 / 4 : ℝ) * (1 - circleCos (pq.1 0))) *
          (∑ i : Fin 3, (1 - circleCos (pq.2 i))) := by
  rfl

@[simp]
theorem coupledDispersion_apply (pq : Torus3 × Torus3) :
    coupledDispersion pq =
      -(∑ i : Fin 3, (1 - circleCos (pq.1 i))) -
        (1 + (1 / 4 : ℝ) * (1 - circleCos (pq.1 0))) *
          (∑ i : Fin 3, (1 - circleCos (pq.2 i))) := by
  rfl

private def coupledCosSum (q : Torus3) : ℝ :=
  ∑ i : Fin 3, (1 - circleCos (q i))

private def coupledWeight (p : Torus3) : ℝ :=
  1 + (1 / 4 : ℝ) * (1 - circleCos (p 0))

private theorem one_le_coupledWeight (p : Torus3) : 1 ≤ coupledWeight p := by
  dsimp only [coupledWeight]
  linarith [circleCos_le_one (p 0)]

private theorem coupledWeight_pos (p : Torus3) : 0 < coupledWeight p :=
  lt_of_lt_of_le zero_lt_one (one_le_coupledWeight p)

private theorem coupledWeight_zero : coupledWeight 0 = 1 := by
  simp [coupledWeight]

private theorem coupledDispersion_zero : coupledDispersion (0, 0) = 0 := by
  simp [coupledDispersion]

private theorem coupledDispersion_le_zero (pq : Torus3 × Torus3) :
    coupledDispersion pq ≤ 0 := by
  rw [coupledDispersion_apply]
  have h1 : ∀ i : Fin 3, 0 ≤ 1 - circleCos (pq.1 i) :=
    fun i ↦ sub_nonneg.mpr (circleCos_le_one (pq.1 i))
  have h2 : ∀ i : Fin 3, 0 ≤ 1 - circleCos (pq.2 i) :=
    fun i ↦ sub_nonneg.mpr (circleCos_le_one (pq.2 i))
  have hs1 : 0 ≤ ∑ i : Fin 3, (1 - circleCos (pq.1 i)) := Finset.sum_nonneg fun i _ ↦ h1 i
  have hs2 : 0 ≤ ∑ i : Fin 3, (1 - circleCos (pq.2 i)) := Finset.sum_nonneg fun i _ ↦ h2 i
  have hw : 0 ≤ 1 + (1 / 4 : ℝ) * (1 - circleCos (pq.1 0)) := by linarith [h1 0]
  nlinarith

private theorem coupledDispersion_lt_at_zero {pq : Torus3 × Torus3} (hpq : pq ≠ (0, 0)) :
    coupledDispersion pq < coupledDispersion (0, 0) := by
  rw [coupledDispersion_zero, coupledDispersion_apply]
  have hnonneg : ∀ θ : AddCircle (2 * Real.pi), 0 ≤ 1 - circleCos θ :=
    fun θ ↦ sub_nonneg.mpr (circleCos_le_one θ)
  have hpos_of_ne : ∀ q : Torus3, q ≠ 0 → 0 < ∑ i : Fin 3, (1 - circleCos (q i)) := by
    intro q hq
    have hne : ∃ i : Fin 3, q i ≠ 0 := by
      by_contra h
      push Not at h
      exact hq (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.sum_pos' (fun i _ ↦ hnonneg (q i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hlt : circleCos (q i₀) < 1 :=
      lt_of_le_of_ne (circleCos_le_one (q i₀)) fun heq ↦ hi₀ (circleCos_eq_one_iff.mp heq)
    linarith
  have hs2 : 0 ≤ ∑ i : Fin 3, (1 - circleCos (pq.2 i)) :=
    Finset.sum_nonneg fun i _ ↦ hnonneg (pq.2 i)
  have hw : 1 ≤ 1 + (1 / 4 : ℝ) * (1 - circleCos (pq.1 0)) := by linarith [hnonneg (pq.1 0)]
  by_cases h1 : pq.1 = 0
  · have h2 : pq.2 ≠ 0 := fun h2 ↦ hpq (Prod.ext h1 h2)
    have hpos2 := hpos_of_ne pq.2 h2
    simp only [h1, Pi.zero_apply, circleCos_zero, sub_self, Finset.sum_const_zero, neg_zero,
      mul_zero, add_zero, one_mul, zero_sub]
    linarith
  · have hpos1 := hpos_of_ne pq.1 h1
    nlinarith

private theorem contMDiff_coupledCosSum : ContMDiff torusModel 𝓘(ℝ) ω coupledCosSum := by
  intro q
  obtain ⟨u, rfl⟩ := torusCoverE_surjective q
  rw [← contMDiffAt_comp_torusCoverE_iff]
  have heq : coupledCosSum ∘ torusCoverE = ∑ i : Fin 3, fun x : E3 ↦ (1 - Real.cos (x i)) := by
    ext x
    simp [coupledCosSum]
  rw [heq]
  refine Finset.analyticAt_sum Finset.univ fun i _ ↦ ?_
  exact analyticAt_const.sub (Real.analyticAt_cos.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).analyticAt u))

private theorem contMDiff_coupledWeight : ContMDiff torusModel 𝓘(ℝ) ω coupledWeight := by
  intro p
  obtain ⟨u, rfl⟩ := torusCoverE_surjective p
  rw [← contMDiffAt_comp_torusCoverE_iff]
  have heq : coupledWeight ∘ torusCoverE =
      fun x : E3 ↦ 1 + (1 / 4 : ℝ) * (1 - Real.cos (x 0)) := by
    ext x
    simp [coupledWeight]
  rw [heq]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.sub
    (Real.analyticAt_cos.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).analyticAt u))))

private theorem contMDiff_coupledDispersion :
    ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω coupledDispersion := by
  intro pq
  have h1 : ContMDiffAt (torusModel.prod torusModel) 𝓘(ℝ) ω
      (fun x : Torus3 × Torus3 ↦ coupledCosSum x.1) pq :=
    (contMDiff_coupledCosSum.comp contMDiff_fst) pq
  have h2 : ContMDiffAt (torusModel.prod torusModel) 𝓘(ℝ) ω
      (fun x : Torus3 × Torus3 ↦ coupledWeight x.1) pq :=
    (contMDiff_coupledWeight.comp contMDiff_fst) pq
  have h3 : ContMDiffAt (torusModel.prod torusModel) 𝓘(ℝ) ω
      (fun x : Torus3 × Torus3 ↦ coupledCosSum x.2) pq :=
    (contMDiff_coupledCosSum.comp contMDiff_snd) pq
  have hmul_pt : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ω (fun z : ℝ × ℝ ↦ z.1 * z.2)
      (coupledWeight pq.1, coupledCosSum pq.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt
  have hres := h1.neg.sub (hmul_pt.comp pq (h2.prodMk h3))
  refine hres.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [coupledDispersion, coupledCosSum, coupledWeight]

private def cLift (uv : E3 × E3) : ℝ :=
  coupledDispersion (torusCoverE uv.1, torusCoverE uv.2)

private def cFst (i : Fin 3) : (E3 × E3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ E3 E3)

private def cSnd (i : Fin 3) : (E3 × E3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ E3 E3)

private theorem cFst_apply (i : Fin 3) (uv : E3 × E3) : cFst i uv = uv.1 i := rfl

private theorem cSnd_apply (i : Fin 3) (uv : E3 × E3) : cSnd i uv = uv.2 i := rfl

private def cLiftGrad (uv : E3 × E3) : (E3 × E3) →L[ℝ] ℝ :=
  (∑ i : Fin 3, (-Real.sin (cFst i uv)) • cFst i) -
    ((1 + (1 / 4 : ℝ) * (1 - Real.cos (cFst 0 uv))) •
        (∑ i : Fin 3, Real.sin (cSnd i uv) • cSnd i) +
      (∑ i : Fin 3, (1 - Real.cos (cSnd i uv))) •
        (((1 / 4 : ℝ) * Real.sin (cFst 0 uv)) • cFst 0))

private theorem hasFDerivAt_cLift (uv : E3 × E3) :
    HasFDerivAt cLift (cLiftGrad uv) uv := by
  let A : E3 × E3 → ℝ := fun x ↦ -(∑ i : Fin 3, (1 - Real.cos (cFst i x)))
  let c : E3 × E3 → ℝ := fun x ↦ 1 + (1 / 4 : ℝ) * (1 - Real.cos (cFst 0 x))
  let B : E3 × E3 → ℝ := fun x ↦ ∑ i : Fin 3, (1 - Real.cos (cSnd i x))
  have heq : cLift = fun x ↦ A x - c x * B x := by
    ext x
    simp only [cLift, coupledDispersion_apply, torusCoverE_apply, circleCos_coe, A, c, B,
      cFst_apply, cSnd_apply]
  have hA : HasFDerivAt A (∑ i : Fin 3, (-Real.sin (cFst i uv)) • cFst i) uv := by
    have hsum : HasFDerivAt (fun x : E3 × E3 ↦ ∑ i : Fin 3, (1 - Real.cos (cFst i x)))
        (∑ i : Fin 3, Real.sin (cFst i uv) • cFst i) uv := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hcos := (Real.hasDerivAt_cos (cFst i uv)).comp_hasFDerivAt uv (cFst i).hasFDerivAt
      refine ((hasFDerivAt_const (1 : ℝ) uv).sub hcos).congr_fderiv ?_
      simp
    refine hsum.neg.congr_fderiv ?_
    simp [Finset.sum_neg_distrib]
  have hc : HasFDerivAt c (((1 / 4 : ℝ) * Real.sin (cFst 0 uv)) • cFst 0) uv := by
    have hcos : HasFDerivAt (fun x ↦ Real.cos (cFst 0 x))
        ((-Real.sin (cFst 0 uv)) • cFst 0) uv :=
      (Real.hasDerivAt_cos (cFst 0 uv)).comp_hasFDerivAt uv (cFst 0).hasFDerivAt
    have h1 := ((hasFDerivAt_const (1 : ℝ) uv).sub hcos).const_mul (1 / 4 : ℝ)
    have h2 := (hasFDerivAt_const (1 : ℝ) uv).add h1
    refine h2.congr_fderiv ?_
    simp [smul_smul]
  have hB : HasFDerivAt B (∑ i : Fin 3, Real.sin (cSnd i uv) • cSnd i) uv := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hcos : HasFDerivAt (fun x ↦ Real.cos (cSnd i x))
        ((-Real.sin (cSnd i uv)) • cSnd i) uv :=
      (Real.hasDerivAt_cos (cSnd i uv)).comp_hasFDerivAt uv (cSnd i).hasFDerivAt
    have h1 := (hasFDerivAt_const (1 : ℝ) uv).sub hcos
    refine h1.congr_fderiv ?_
    simp
  rw [heq]
  exact hA.sub (hc.mul hB)

private theorem fderiv_cLift_eq : fderiv ℝ cLift = cLiftGrad :=
  funext fun uv ↦ (hasFDerivAt_cLift uv).fderiv

private theorem hasFDerivAt_sin_smul (a : ℝ) (L : (E3 × E3) →L[ℝ] ℝ) :
    HasFDerivAt (fun uv : E3 × E3 ↦ (a * Real.sin (L uv)) • L)
      ((a • L).smulRight L) (0, 0) := by
  have hsin : HasFDerivAt (fun uv : E3 × E3 ↦ a * Real.sin (L uv)) (a • L) (0, 0) := by
    have h0 := (Real.hasDerivAt_sin (L (0, 0))).comp_hasFDerivAt (0, 0) L.hasFDerivAt
    have hL0 : L (0, 0) = 0 := L.map_zero
    rw [hL0, Real.cos_zero, one_smul] at h0
    exact h0.const_mul a
  exact hsin.smul_const L

private def cLiftHessZero : (E3 × E3) →L[ℝ] (E3 × E3) →L[ℝ] ℝ :=
  (∑ i : Fin 3, (-cFst i).smulRight (cFst i)) +
    (∑ i : Fin 3, (-cSnd i).smulRight (cSnd i))

private theorem hasFDerivAt_cLiftGrad_zero :
    HasFDerivAt cLiftGrad cLiftHessZero (0, 0) := by
  have hA : HasFDerivAt
      (fun uv : E3 × E3 ↦ ∑ i : Fin 3, (-Real.sin (cFst i uv)) • cFst i)
      (∑ i : Fin 3, (-cFst i).smulRight (cFst i)) (0, 0) := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h := hasFDerivAt_sin_smul (-1) (cFst i)
    simpa [neg_one_smul] using h
  let c : E3 × E3 → ℝ := fun uv ↦ 1 + (1 / 4 : ℝ) * (1 - Real.cos (cFst 0 uv))
  let dB : E3 × E3 → (E3 × E3 →L[ℝ] ℝ) := fun uv ↦ ∑ i : Fin 3, Real.sin (cSnd i uv) • cSnd i
  let B : E3 × E3 → ℝ := fun uv ↦ ∑ i : Fin 3, (1 - Real.cos (cSnd i uv))
  let dc : E3 × E3 → (E3 × E3 →L[ℝ] ℝ) := fun uv ↦ ((1 / 4 : ℝ) * Real.sin (cFst 0 uv)) • cFst 0
  have hc0_val : c (0, 0) = 1 := by simp [c, cFst_apply]
  have hdB0_val : dB (0, 0) = 0 := by simp [dB, cSnd_apply]
  have hB0_val : B (0, 0) = 0 := by simp [B, cSnd_apply]
  have hdc0_val : dc (0, 0) = 0 := by simp [dc, cFst_apply]
  have hc_at : HasFDerivAt c (0 : (E3 × E3) →L[ℝ] ℝ) (0, 0) := by
    have hcos : HasFDerivAt (fun x ↦ Real.cos (cFst 0 x))
        ((-Real.sin (cFst 0 (0, 0))) • cFst 0) (0, 0) :=
      (Real.hasDerivAt_cos (cFst 0 (0, 0))).comp_hasFDerivAt (0, 0) (cFst 0).hasFDerivAt
    have h1 := ((hasFDerivAt_const (1 : ℝ) ((0, 0) : E3 × E3)).sub hcos).const_mul (1 / 4 : ℝ)
    have h2 := (hasFDerivAt_const (1 : ℝ) ((0, 0) : E3 × E3)).add h1
    refine h2.congr_fderiv ?_
    simp [cFst_apply]
  have hdB_at : HasFDerivAt dB (∑ i : Fin 3, (cSnd i).smulRight (cSnd i)) (0, 0) := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have h := hasFDerivAt_sin_smul (1 : ℝ) (cSnd i)
    simpa [one_mul, one_smul] using h
  have hB_at : HasFDerivAt B (0 : (E3 × E3) →L[ℝ] ℝ) (0, 0) := by
    have h : HasFDerivAt B (∑ i : Fin 3, Real.sin (cSnd i (0, 0)) • cSnd i) (0, 0) := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hcos : HasFDerivAt (fun x ↦ Real.cos (cSnd i x))
          ((-Real.sin (cSnd i (0, 0))) • cSnd i) (0, 0) :=
        (Real.hasDerivAt_cos (cSnd i (0, 0))).comp_hasFDerivAt (0, 0) (cSnd i).hasFDerivAt
      have h1 := (hasFDerivAt_const (1 : ℝ) ((0, 0) : E3 × E3)).sub hcos
      refine h1.congr_fderiv ?_
      simp
    refine h.congr_fderiv ?_
    simp [cSnd_apply]
  have hdc_at : HasFDerivAt dc (((1 / 4 : ℝ) • cFst 0).smulRight (cFst 0)) (0, 0) :=
    hasFDerivAt_sin_smul (1 / 4) (cFst 0)
  have hprod1 : HasFDerivAt (fun uv ↦ c uv • dB uv)
      (∑ i : Fin 3, (cSnd i).smulRight (cSnd i)) (0, 0) := by
    have h := hc_at.smul hdB_at
    refine h.congr_fderiv ?_
    simp [hc0_val, hdB0_val]
  have hprod2 : HasFDerivAt (fun uv ↦ B uv • dc uv)
      (0 : (E3 × E3) →L[ℝ] (E3 × E3) →L[ℝ] ℝ) (0, 0) := by
    have h := hB_at.smul hdc_at
    refine h.congr_fderiv ?_
    simp [hB0_val, hdc0_val]
  have hres := hA.sub (hprod1.add hprod2)
  refine hres.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp [cLiftHessZero]
  ring

private theorem cLiftHessZero_apply_self (v : E3 × E3) :
    ((-1 : ℝ) • cLiftHessZero) v v = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  simp only [cLiftHessZero, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, cFst_apply, cSnd_apply,
    neg_smul, one_smul]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [smul_eq_mul, Finset.sum_neg_distrib, neg_add_rev, neg_neg]
  have h1 : ∑ i : Fin 3, v.1.ofLp i ^ 2 = ∑ i : Fin 3, v.1 i * v.1 i :=
    Finset.sum_congr rfl fun i _ ↦ sq (v.1 i)
  have h2 : ∑ i : Fin 3, v.2.ofLp i ^ 2 = ∑ i : Fin 3, v.2 i * v.2 i :=
    Finset.sum_congr rfl fun i _ ↦ sq (v.2 i)
  rw [h1, h2]
  ring

private theorem isManifoldNondegenerateCriticalPoint_coupledDispersion :
    TauCeti.IsManifoldNondegenerateCriticalPoint
      (torusModel.prod torusModel) coupledDispersion (0, 0) := by
  have hcov : ((0 : Torus3), (0 : Torus3)) = (torusCoverE 0, torusCoverE 0) := by
    rw [torusCoverE_zero]
  rw [hcov, isManifoldNondegenerateCriticalPoint_prod_torusModel_iff]
  change TauCeti.IsNondegenerateCriticalPoint cLift (0, 0)
  have hcd : ContDiff ℝ 2 cLift :=
    (contDiff_prod_torusCoverE_comp contMDiff_coupledDispersion).of_le (by simp)
  have hloc : IsLocalMax cLift (0, 0) :=
    Filter.Eventually.of_forall fun uv ↦ by
      simpa [cLift, coupledDispersion_zero] using
        coupledDispersion_le_zero (torusCoverE uv.1, torusCoverE uv.2)
  refine ⟨hcd.contDiffAt, hloc.fderiv_eq_zero, ?_⟩
  rw [fderiv_cLift_eq, hasFDerivAt_cLiftGrad_zero.fderiv,
    ← ContinuousLinearMap.isInvertible_smul_iff (c := (-1 : ℝ)) (by norm_num)]
  refine ContinuousLinearMap.isInvertible_of_pos fun v hv ↦ ?_
  rw [cLiftHessZero_apply_self]
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext h1 h2)
    have hpos2 : 0 < ‖v.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
    linarith [sq_nonneg ‖v.1‖]
  · have hpos1 : 0 < ‖v.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
    linarith [sq_nonneg ‖v.2‖]

/-- The pair `(constFormFactor, coupledDispersion)` satisfies `Hypothesis1` at `(0, 0)`. -/
theorem hypothesis1_constFormFactor_coupledDispersion :
    Hypothesis1 constFormFactor coupledDispersion 0 0 := by
  rw [hypothesis1_iff]
  exact ⟨contMDiff_constFormFactor, ⟨0, by simp⟩, contMDiff_coupledDispersion,
    fun _ hpq ↦ coupledDispersion_lt_at_zero hpq,
    isManifoldNondegenerateCriticalPoint_coupledDispersion⟩

private theorem couplingThreshold_coupledDispersion_eq (p : Torus3) :
    couplingThreshold constFormFactor coupledDispersion p =
      coupledWeight p * couplingThreshold constFormFactor trigDispersion 0 := by
  have hmax : ∀ q : Torus3, coupledDispersion (p, q) ≤ coupledDispersion (p, 0) := fun q ↦ by
    rw [coupledDispersion_apply, coupledDispersion_apply]
    simp only [Pi.zero_apply, circleCos_zero, sub_self, Finset.sum_const_zero, mul_zero,
      sub_zero]
    have hnn : 0 ≤ ∑ i : Fin 3, (1 - circleCos (q i)) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (circleCos_le_one (q i))
    have hw : 0 ≤ 1 + (1 / 4 : ℝ) * (1 - circleCos (p 0)) := (coupledWeight_pos p).le
    linarith [mul_nonneg hw hnn]
  have hM : spectralMax coupledDispersion p = coupledDispersion (p, 0) :=
    spectralMax_eq_of_max hmax
  have hdiff : ∀ s : Torus3,
      spectralMax coupledDispersion p - coupledDispersion (p, s) =
        coupledWeight p * (spectralMax trigDispersion 0 - trigDispersion (0, s)) := fun s ↦ by
    rw [hM, spectralMax_trigDispersion_zero]
    simp only [coupledDispersion_apply, trigDispersion_apply, coupledWeight, Pi.zero_apply,
      circleCos_zero, sub_self, Finset.sum_const_zero, mul_zero, sub_zero, neg_zero]
    ring
  have hω : thresholdOmega constFormFactor coupledDispersion p =
      (coupledWeight p)⁻¹ * thresholdOmega constFormFactor trigDispersion 0 := by
    rw [thresholdOmega_def, thresholdOmega_def]
    have hfun : (fun s : Torus3 ↦ (constFormFactor s) ^ 2 /
          (spectralMax coupledDispersion p - coupledDispersion (p, s))) =
        fun s : Torus3 ↦ (coupledWeight p)⁻¹ *
          ((constFormFactor s) ^ 2 / (spectralMax trigDispersion 0 - trigDispersion (0, s))) := by
      ext s
      rw [hdiff s]
      field_simp [(coupledWeight_pos p).ne']
    rw [hfun, integral_const_mul]
  rw [couplingThreshold_def, couplingThreshold_def, hω, mul_inv, inv_inv]

/-- **Discrepancy 5 (Theorem 1.6(i), lines 475–486)**:
Theorem 1.6(i) asserts that $E(\mu, \cdot)$ and $p \mapsto
\Psi(\mu; p, \cdot, E(\mu, p))$ are real-analytic on all of $U_\delta(p_0)$ without restricting to
the $\mu$-dependent open locus $\{p \in U_\delta(p_0) \mid \mu(p) < \mu\}$ (or shrinking $\delta$
as a function of $\mu$). For `(constFormFactor, coupledDispersion)` satisfying `Hypothesis1` at
`(0, 0)`, every ball `Metric.ball 0 δ` contains a point $p_1$ with $\mu(0) < \mu < \mu(p_1)$ such
that $H_\mu(0)$ has a unique eigenvalue above $M(0)$ whereas $H_\mu(p_1)$ has no eigenvalue in
$[M(p_1), +\infty)$. -/
theorem erratum_main_theorem_i_domain_restriction :
    let φ := constFormFactor;
    let w := coupledDispersion;
    Hypothesis1 φ w 0 0 ∧
      0 < couplingThreshold φ w 0 ∧
      ∀ δ > 0, ∃ p₁ ∈ Metric.ball (0 : Torus3) δ, ∃ μ : ℝ,
        couplingThreshold φ w 0 < μ ∧
        0 < μ ∧
        μ < couplingThreshold φ w p₁ ∧
        (∃! E : ℝ, spectralMax w 0 < E ∧
          Module.End.HasEigenvalue
            (friedrichsOperator φ w μ 0 : Module.End ℂ TorusL2) (E : ℂ)) ∧
        (¬ ∃ E : ℝ, spectralMax w p₁ ≤ E ∧
          Module.End.HasEigenvalue
            (friedrichsOperator φ w μ p₁ : Module.End ℂ TorusL2) (E : ℂ)) := by
  intro φ w
  have hH := hypothesis1_constFormFactor_coupledDispersion
  have hHt := hypothesis1_constFormFactor_trigDispersion
  obtain ⟨δ₀, hδ₀, _, _, _, _, _, hprop₀⟩ := lemma_integral hH
  obtain ⟨δt, hδt, _, _, _, _, _, hpropt⟩ := lemma_integral hHt
  have hμt_pos : 0 < couplingThreshold φ trigDispersion 0 :=
    (hpropt 0 (Metric.mem_ball_self hδt)).2.2.2.2.2.2.1
  have hμ0_pos : 0 < couplingThreshold φ w 0 :=
    (hprop₀ 0 (Metric.mem_ball_self hδ₀)).2.2.2.2.2.2.1
  refine ⟨hH, hμ0_pos, fun δ hδ ↦ ?_⟩
  let t : ℝ := min (min δ δ₀ / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos (lt_min hδ hδ₀)) zero_lt_one
  have ht_le_one : t ≤ 1 := min_le_right _ _
  have ht_lt_min : t < min δ δ₀ := by
    have h1 : t ≤ min δ δ₀ / 2 := min_le_left _ _
    linarith [lt_min hδ hδ₀]
  let u₁ : E3 := euclidToFin3.symm (Pi.single 0 t)
  let p₁ : Torus3 := torusCoverE u₁
  have hu₁_norm : ‖u₁‖ = t := by
    have hsq : ‖u₁‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum : ∑ i : Fin 3, (u₁.ofLp i) ^ 2 =
          ∑ i : Fin 3, (if i = (0 : Fin 3) then t ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : u₁.ofLp i = Pi.single (M := fun _ : Fin 3 ↦ ℝ) 0 t i :=
          euclidToFin3_symm_apply _ i
        rw [hi, Pi.single_apply]
        split_ifs <;> simp
      rw [hsum, Finset.sum_ite_eq']
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp hsq
  have hdist : dist p₁ 0 ≤ t := by
    have h1 : dist p₁ 0 ≤ dist u₁ 0 := by
      simpa [p₁, torusCoverE_zero] using dist_torusCoverE_le u₁ 0
    simpa [dist_zero_right, hu₁_norm] using h1
  have hp₁_δ : p₁ ∈ Metric.ball (0 : Torus3) δ :=
    Metric.mem_ball.mpr (hdist.trans_lt (ht_lt_min.trans_le (min_le_left _ _)))
  have hp₁_δ₀ : p₁ ∈ Metric.ball (0 : Torus3) δ₀ :=
    Metric.mem_ball.mpr (hdist.trans_lt (ht_lt_min.trans_le (min_le_right _ _)))
  have hcos_lt : Real.cos t < 1 := by
    have ht_pi : t ≤ Real.pi := ht_le_one.trans (by linarith [Real.two_le_pi])
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht_pos.le, ht_pi⟩ ht_pos
    simpa [Real.cos_zero] using h
  have hp₁_0 : circleCos (p₁ 0) = Real.cos t := by
    dsimp [p₁, u₁]
    rw [torusCoverE_apply, euclidToFin3_symm_apply, Pi.single_eq_same, circleCos_coe]
  have hwt_gt : 1 < coupledWeight p₁ := by
    dsimp only [coupledWeight]
    rw [hp₁_0]
    linarith
  have hμ_0_eq : couplingThreshold φ w 0 = couplingThreshold φ trigDispersion 0 := by
    rw [couplingThreshold_coupledDispersion_eq 0, coupledWeight_zero, one_mul]
  have hμ_lt_p₁ : couplingThreshold φ w 0 < couplingThreshold φ w p₁ := by
    rw [couplingThreshold_coupledDispersion_eq p₁, hμ_0_eq]
    exact lt_mul_of_one_lt_left hμt_pos hwt_gt
  let μ : ℝ := (couplingThreshold φ w 0 + couplingThreshold φ w p₁) / 2
  have hμ_gt0 : couplingThreshold φ w 0 < μ := by dsimp [μ]; linarith
  have hμ_pos : 0 < μ := hμ0_pos.trans hμ_gt0
  have hμ_lt1 : μ < couplingThreshold φ w p₁ := by dsimp [μ]; linarith
  obtain ⟨_, hmax_0, _, hhess_0, _, _, _, _⟩ := hprop₀ 0 (Metric.mem_ball_self hδ₀)
  obtain ⟨_, hmax_1, _, hhess_1, _, _, _, _⟩ := hprop₀ p₁ hp₁_δ₀
  exact ⟨p₁, hp₁_δ, μ, hμ_gt0, hμ_pos, hμ_lt1,
    (existsUnique_eigenvalue_gt_spectralMax_iff_of_max hH hmax_0 hhess_0 μ).mpr hμ_gt0,
    no_eigenvalue_ge_spectralMax_of_lt_of_max hH hmax_1 hhess_1 hμ_lt1⟩

end Papers.arxiv_1412_0598

end
