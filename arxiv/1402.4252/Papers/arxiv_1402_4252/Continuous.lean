module

/- Source paper attribution (adapted work):
   Adapted from: José A. Carrillo, Alina Chertock, Yanghong Huang,
   "A Finite-Volume Method for Nonlinear Nonlocal Equations with a Gradient Flow Structure",
   arXiv:1402.4252v2, https://arxiv.org/abs/1402.4252, DOI 10.4208/cicp.160214.010814a.
   Copyright (c) 2014 José A. Carrillo, Alina Chertock, Yanghong Huang (retained under CC BY 3.0),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties (see
   Sections 5-6 of the license). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Continuous Gradient-Flow Structure of Nonlinear Nonlocal Equations

Formalization of the continuous free energy, chemical potential, entropy dissipation, mass
conservation, gradient-flow dissipation identity, and steady-state characterization from
Section 1 of Carrillo–Chertock–Huang (`arXiv:1402.4252v2`).

## Main declarations

- `Papers.arxiv_1402_4252.nonlocalFreeEnergy`,
  `Papers.arxiv_1402_4252.nonlocalFreeEnergy_def`: internal, confinement-potential, and
  pairwise interaction free energy functional $E(\rho)$.
- `Papers.arxiv_1402_4252.nonlocalConvolution`,
  `Papers.arxiv_1402_4252.nonlocalConvolution_def`: nonlocal spatial convolution
  $(W * \rho)(x) = \int W(x - y)\,\rho(y)\,dy$.
- `Papers.arxiv_1402_4252.chemicalPotential`,
  `Papers.arxiv_1402_4252.chemicalPotential_def`: variational chemical potential
  $\xi = H'(\rho) + V + W * \rho$.
- `Papers.arxiv_1402_4252.entropyDissipation`,
  `Papers.arxiv_1402_4252.entropyDissipation_def`,
  `Papers.arxiv_1402_4252.entropyDissipation_nonneg`,
  `Papers.arxiv_1402_4252.norm_fderiv_sq_eq_sum_partial_sq`: entropy dissipation
  functional $I(\rho) = \int \rho\,|\nabla\xi|^2\,dx$, its nonnegativity for $\rho \ge 0$, and
  the Euclidean norm-squared coordinate identity.
- `Papers.arxiv_1402_4252.hasDerivAt_integral_eq_zero_of_contDiff_flux`,
  `Papers.arxiv_1402_4252.hasDerivAt_integral_eq_zero_of_gradientFlow`: continuous mass
  conservation $\frac{d}{dt}\int \rho\,dx = 0$ along compactly supported classical solutions.
- `Papers.arxiv_1402_4252.hasDerivAt_nonlocalFreeEnergy_of_contDiff_flux`,
  `Papers.arxiv_1402_4252.hasDerivAt_nonlocalFreeEnergy_eq_neg_entropyDissipation`,
  `Papers.arxiv_1402_4252.deriv_nonlocalFreeEnergy_nonpos`: continuous free energy
  dissipation identity $\frac{d}{dt} E(\rho) = -I(\rho) \le 0$.
- `Papers.arxiv_1402_4252.entropyDissipation_eq_zero_of_locally_const`,
  `Papers.arxiv_1402_4252.entropyDissipation_eq_zero_iff_locally_const`: steady-state
  characterization $\xi = C$ locally on $\mathrm{supp}\,\rho$ vs. $I(\rho) = 0$.
- `Papers.arxiv_1402_4252.travelingBump_hasDerivAt_nonlocalFreeEnergy`,
  `Papers.arxiv_1402_4252.stationaryBump_entropyDissipation_eq_zero`: explicit
  non-vacuity witnesses on `EuclideanSpace ℝ (Fin 1)` (time-evolving traveling bump and
  stationary compactly supported state).

## Source correspondence

- `arxiv_preprint.tex`, Section 1 (lines 83–147):
  - Equation (1.1): continuity / gradient-flow PDE and mass conservation.
  - Equation (1.2): `nonlocalFreeEnergy`.
  - Equation (1.3): `entropyDissipation`,
    `hasDerivAt_nonlocalFreeEnergy_eq_neg_entropyDissipation`, `deriv_nonlocalFreeEnergy_nonpos`.
  - Equation (1.4): `nonlocalConvolution`, `chemicalPotential`.
  - Equation (1.5): `entropyDissipation_eq_zero_of_locally_const`,
    `entropyDissipation_eq_zero_iff_locally_const`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Papers.arxiv_1402_4252

section Definitions

variable {d : ℕ}

/-- The nonlocal free energy functional
$$E(\rho) = \int H(\rho)\,dx + \int V\,\rho\,dx
  + \frac{1}{2} \iint W(x - y)\,\rho(x)\,\rho(y)\,dy\,dx$$
on `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def nonlocalFreeEnergy (H : ℝ → ℝ)
    (V W : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ :=
  (∫ x, H (ρ x)) + (∫ x, V x * ρ x) +
    (1 / 2 : ℝ) * ∫ x, ∫ y, W (x - y) * ρ x * ρ y

/-- Definitional unfolding of `nonlocalFreeEnergy`. -/
theorem nonlocalFreeEnergy_def (H : ℝ → ℝ)
    (V W ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    nonlocalFreeEnergy H V W ρ =
      (∫ x, H (ρ x)) + (∫ x, V x * ρ x) +
        (1 / 2 : ℝ) * ∫ x, ∫ y, W (x - y) * ρ x * ρ y :=
  rfl

/-- Spatial convolution $(W * \rho)(x) = \int W(x - y)\,\rho(y)\,dy$ on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def nonlocalConvolution
    (W ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∫ y, W (x - y) * ρ y

/-- Definitional unfolding of `nonlocalConvolution`. -/
theorem nonlocalConvolution_def
    (W ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    nonlocalConvolution W ρ x = ∫ y, W (x - y) * ρ y :=
  rfl

@[simp]
theorem nonlocalConvolution_zero_left
    (ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    nonlocalConvolution (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) ρ x = 0 := by
  simp [nonlocalConvolution]

@[simp]
theorem nonlocalConvolution_zero_right
    (W : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    nonlocalConvolution W (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x = 0 := by
  simp [nonlocalConvolution]

/-- Variational chemical potential $\xi(x) = H'(\rho(x)) + V(x) + (W * \rho)(x)$ associated with
`nonlocalFreeEnergy`. -/
noncomputable def chemicalPotential (H' : ℝ → ℝ)
    (V W ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  H' (ρ x) + V x + nonlocalConvolution W ρ x

/-- Definitional unfolding of `chemicalPotential`. -/
theorem chemicalPotential_def (H' : ℝ → ℝ)
    (V W ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    chemicalPotential H' V W ρ x =
      H' (ρ x) + V x + nonlocalConvolution W ρ x :=
  rfl

/-- Entropy dissipation functional $I(\rho) = \int \rho(x)\,\|\nabla \xi(x)\|^2\,dx$ for a
density `ρ` and chemical potential `ξ`. -/
noncomputable def entropyDissipation
    (ρ ξ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ :=
  ∫ x, ρ x * ‖fderiv ℝ ξ x‖ ^ 2

/-- Definitional unfolding of `entropyDissipation`. -/
theorem entropyDissipation_def
    (ρ ξ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    entropyDissipation ρ ξ = ∫ x, ρ x * ‖fderiv ℝ ξ x‖ ^ 2 :=
  rfl

/-- When the density `ρ` is everywhere nonnegative, `entropyDissipation ρ ξ` is nonnegative. -/
theorem entropyDissipation_nonneg
    {ρ ξ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hρ : ∀ x, 0 ≤ ρ x) :
    0 ≤ entropyDissipation ρ ξ := by
  rw [entropyDissipation_def]
  exact integral_nonneg fun x ↦ mul_nonneg (hρ x) (sq_nonneg _)

/-- On `EuclideanSpace ℝ (Fin (d + 1))`, the squared operator norm of the Fréchet derivative of a
scalar function equals the sum of squares of its standard coordinate partial derivatives. -/
theorem norm_fderiv_sq_eq_sum_partial_sq
    (ξ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖fderiv ℝ ξ x‖ ^ 2 =
      ∑ i : Fin (d + 1), (fderiv ℝ ξ x (EuclideanSpace.single i 1)) ^ 2 := by
  simpa [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).norm_dual (fderiv ℝ ξ x)

end Definitions

section DivergenceHelpers

variable {d : ℕ}

/-- Divergence theorem on `EuclideanSpace ℝ (Fin (d + 1))` for a compactly supported `C¹` vector
field written in standard coordinate components, obtained via the volume-preserving equivalence
with `Fin (d + 1) → ℝ`. -/
private lemma integral_sum_fderiv_single_eq_zero
    {G : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hG : ∀ i, ContDiff ℝ 1 (G i)) (hGc : ∀ i, HasCompactSupport (G i)) :
    (∫ x : EuclideanSpace ℝ (Fin (d + 1)),
      ∑ i : Fin (d + 1), fderiv ℝ (G i) x (EuclideanSpace.single i 1)) = 0 := by
  let e := EuclideanSpace.equiv (Fin (d + 1)) ℝ
  let F : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun z i ↦ G i (e.symm z)
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i ↦ (hG i).comp e.symm.contDiff
  have hK : IsCompact (e '' ⋃ i : Fin (d + 1), tsupport (G i)) :=
    (isCompact_iUnion fun i ↦ hGc i).image e.continuous
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact hK fun z hz ↦ ?_
    have hz' : ∃ i, G i (e.symm z) ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    rcases hz' with ⟨i, hi⟩
    exact ⟨e.symm z, mem_iUnion.mpr ⟨i, subset_tsupport _ hi⟩, e.apply_symm_apply z⟩
  have hFz := (MeasureTheory.integral_divergence_eq_zero hF hFc).2
  have hderiv : ∀ z i, fderiv ℝ F z (Pi.single i 1) i =
      fderiv ℝ (G i) (e.symm z) (EuclideanSpace.single i 1) := by
    intro z i
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ)
      i).hasFDerivAt.comp z (hF.differentiable one_ne_zero z).hasFDerivAt
    have hGi := ((hG i).differentiable one_ne_zero (e.symm z)).hasFDerivAt.comp z
      e.symm.hasFDerivAt
    simpa [ContinuousLinearMap.proj_apply, e] using DFunLike.congr_fun (hcomp.unique hGi)
      (Pi.single i 1)
  have hsum : ∀ z : Fin (d + 1) → ℝ,
      (∑ i : Fin (d + 1), fderiv ℝ F z (Pi.single i 1) i) =
        ∑ i : Fin (d + 1), fderiv ℝ (G i) (WithLp.toLp 2 z) (EuclideanSpace.single i 1) :=
    fun z ↦ Finset.sum_congr rfl fun i _ ↦ hderiv z i
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (d + 1))
  rw [← hmp.integral_comp' (g := fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
    ∑ i : Fin (d + 1), fderiv ℝ (G i) x (EuclideanSpace.single i 1))]
  simpa only [MeasurableEquiv.coe_toLp, ← hsum] using hFz

/-- Differentiation under the Bochner integral on `EuclideanSpace ℝ (Fin (d + 1))` for functions
vanishing outside a fixed compact set `K` with jointly continuous time derivatives on
`closedBall t₀ δ ×ˢ K`. -/
private lemma hasDerivAt_integral_of_compactSupport_continuousOn
    {t₀ δ t₁ : ℝ} (ht₁ : t₁ ∈ Metric.ball t₀ δ)
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    {F F' : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hF_cont : ∀ τ ∈ Metric.closedBall t₀ δ, Continuous (F τ))
    (hF_supp : ∀ τ ∈ Metric.closedBall t₀ δ, ∀ x ∉ K, F τ x = 0)
    (hF'_cont : ContinuousOn (Function.uncurry F') (Metric.closedBall t₀ δ ×ˢ K))
    (hF'_supp : ∀ τ ∈ Metric.ball t₀ δ, ∀ x ∉ K, F' τ x = 0)
    (hF_deriv : ∀ τ ∈ Metric.ball t₀ δ, ∀ x, HasDerivAt (F · x) (F' τ x) τ) :
    Integrable (F' t₁) ∧ HasDerivAt (fun τ ↦ ∫ x, F τ x) (∫ x, F' t₁ x) t₁ := by
  have ht₁_cb : t₁ ∈ Metric.closedBall t₀ δ := Metric.ball_subset_closedBall ht₁
  have hF_meas : ∀ᶠ τ in 𝓝 t₁, AEStronglyMeasurable (F τ) volume := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ht₁] with τ hτ
    exact (hF_cont τ (Metric.ball_subset_closedBall hτ)).aestronglyMeasurable
  have hF_int : Integrable (F t₁) volume :=
    (hF_cont t₁ ht₁_cb).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
        by_contra fun hn ↦ hx (hF_supp t₁ ht₁_cb x hn))
  have hF'_slice : ContinuousOn (F' t₁) K :=
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht₁_cb, hx⟩
  have hF'_meas : AEStronglyMeasurable (F' t₁) volume := by
    have hK_meas : AEStronglyMeasurable (K.indicator (F' t₁)) volume :=
      (aestronglyMeasurable_indicator_iff hK.measurableSet).2
        (hF'_slice.aestronglyMeasurable hK.measurableSet)
    have hind : K.indicator (F' t₁) = F' t₁ := by
      ext x; by_cases hx : x ∈ K <;> simp [hx, hF'_supp t₁ ht₁ x]
    rwa [hind] at hK_meas
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ δ).prod hK).exists_bound_of_continuousOn hF'_cont
  let bound : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := K.indicator (fun _ ↦ max C 0)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_ne_top)
  have hbound_le : ∀ᵐ x ∂volume, ∀ τ ∈ Metric.ball t₀ δ, ‖F' τ x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x τ hτ ↦ ?_
    by_cases hx : x ∈ K
    · simp only [bound, Set.indicator_of_mem hx]
      exact (hC (τ, x) ⟨Metric.ball_subset_closedBall hτ, hx⟩).trans (le_max_left _ _)
    · simp only [bound, Set.indicator_of_notMem hx, hF'_supp τ hτ x hx, norm_zero, le_refl]
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds ht₁)
    hF_meas hF_int hF'_meas hbound_le hbound_int
    (Filter.Eventually.of_forall fun x τ hτ ↦ hF_deriv τ hτ x)

/-- Time partial derivative $\partial_t \rho(\tau, x)$ computed via the joint Fréchet derivative. -/
private noncomputable def timeDeriv (ρ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  fderiv ℝ (Function.uncurry ρ) (τ, x) (1, 0)

/-- Extract a closed time ball `closedBall t₀ δ ⊆ s` and joint continuity/derivative properties
for `ρ` and its time derivative `timeDeriv ρ`. -/
private lemma exists_timeDeriv_setup
    {ρ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {t₀ : ℝ}
    {s : Set ℝ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hs : s ∈ 𝓝 t₀) (hsupp : ∀ τ ∈ s, Function.support (ρ τ) ⊆ K)
    (hρ_t : ContDiffOn ℝ 1 (Function.uncurry ρ) (s ×ˢ Set.univ)) :
    ∃ δ > 0, Metric.closedBall t₀ δ ⊆ s ∧
      ContinuousOn (Function.uncurry ρ) (Metric.closedBall t₀ δ ×ˢ Set.univ) ∧
      ContinuousOn (Function.uncurry (timeDeriv ρ)) (Metric.closedBall t₀ δ ×ˢ Set.univ) ∧
      (∀ τ ∈ Metric.closedBall t₀ δ, Continuous (ρ τ)) ∧
      (∀ τ ∈ Metric.closedBall t₀ δ, Continuous (timeDeriv ρ τ)) ∧
      (∀ τ ∈ Metric.closedBall t₀ δ, ∀ x ∉ K, timeDeriv ρ τ x = 0) ∧
      (∀ τ ∈ Metric.ball t₀ δ, ∀ x, HasDerivAt (fun σ ↦ ρ σ x) (timeDeriv ρ τ x) τ) := by
  rcases Metric.mem_nhds_iff.1 hs with ⟨r, hr, hrs⟩
  have hcb_ball : Metric.closedBall t₀ (r / 2) ⊆ Metric.ball t₀ r :=
    Metric.closedBall_subset_ball (half_lt_self hr)
  have hcb_s : Metric.closedBall t₀ (r / 2) ⊆ s := hcb_ball.trans hrs
  have hopen_ball :
      IsOpen (Metric.ball t₀ r ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hρ_cd_ball : ContDiffOn ℝ 1 (Function.uncurry ρ) (Metric.ball t₀ r ×ˢ Set.univ) :=
    hρ_t.mono (Set.prod_mono_left hrs)
  have hρ_cont_joint :
      ContinuousOn (Function.uncurry ρ) (Metric.closedBall t₀ (r / 2) ×ˢ Set.univ) :=
    hρ_t.continuousOn.mono (Set.prod_mono_left hcb_s)
  have hdt_cont_joint : ContinuousOn (Function.uncurry (timeDeriv ρ))
      (Metric.closedBall t₀ (r / 2) ×ˢ Set.univ) := by
    have hfw := hρ_cd_ball.continuousOn_fderivWithin hopen_ball.uniqueDiffOn (by simp)
    have hfderiv_cont :
        ContinuousOn (fderiv ℝ (Function.uncurry ρ)) (Metric.ball t₀ r ×ˢ Set.univ) :=
      hfw.congr fun p hp ↦ (fderivWithin_of_isOpen hopen_ball hp).symm
    let ev : (ℝ × EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (d + 1))))
    exact (ev.continuous.comp_continuousOn hfderiv_cont).mono (Set.prod_mono_left hcb_ball)
  have hdt_at : ∀ τ ∈ Metric.ball t₀ r, ∀ x,
      HasDerivAt (fun σ ↦ ρ σ x) (timeDeriv ρ τ x) τ := fun τ hτ x ↦
    ((hρ_cd_ball.contDiffAt (hopen_ball.mem_nhds ⟨hτ, trivial⟩)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ x))
  have hdt_supp : ∀ τ ∈ Metric.closedBall t₀ (r / 2), ∀ x ∉ K, timeDeriv ρ τ x = 0 := by
    intro τ hτ x hx
    have hτ_r : τ ∈ Metric.ball t₀ r := hcb_ball hτ
    have hev : (fun σ ↦ ρ σ x) =ᶠ[𝓝 τ] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hτ_r] with σ hσ
      exact Function.notMem_support.mp fun h ↦ hx (hsupp σ (hrs hσ) h)
    exact (hdt_at τ hτ_r x).unique ((hasDerivAt_const τ 0).congr_of_eventuallyEq hev)
  exact ⟨r / 2, half_pos hr, hcb_s, hρ_cont_joint, hdt_cont_joint,
    fun τ hτ ↦ hρ_cont_joint.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hτ, trivial⟩,
    fun τ hτ ↦ hdt_cont_joint.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hτ, trivial⟩,
    hdt_supp, fun τ hτ x ↦ hdt_at τ (Metric.ball_subset_ball (half_lt_self hr).le hτ) x⟩

/-- Derivative of the interaction energy $\frac{1}{2}\iint W(x - y)\rho(x)\rho(y)\,dy\,dx$ at
`t₀`, rewritten via symmetry of `W` as $\int (W * \rho(t_0))(x)\,\partial_t\rho(t_0, x)\,dx$. -/
private lemma hasDerivAt_interactionEnergy
    {W : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρ dtRho : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {t₀ δ : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hδ : 0 < δ) (hK : IsCompact K)
    (hW : Continuous W) (hW_symm : ∀ z, W (-z) = W z)
    (hsupp : ∀ τ ∈ Metric.closedBall t₀ δ, Function.support (ρ τ) ⊆ K)
    (hρ_joint : ContinuousOn (Function.uncurry ρ) (Metric.closedBall t₀ δ ×ˢ Set.univ))
    (hdt_joint : ContinuousOn (Function.uncurry dtRho) (Metric.closedBall t₀ δ ×ˢ Set.univ))
    (hρ_cont : ∀ τ ∈ Metric.closedBall t₀ δ, Continuous (ρ τ))
    (hdt_cont : ∀ τ ∈ Metric.closedBall t₀ δ, Continuous (dtRho τ))
    (hdt_supp : ∀ τ ∈ Metric.closedBall t₀ δ, ∀ x ∉ K, dtRho τ x = 0)
    (hρ_deriv : ∀ τ ∈ Metric.ball t₀ δ, ∀ x, HasDerivAt (fun σ ↦ ρ σ x) (dtRho τ x) τ) :
    Integrable (fun x ↦ nonlocalConvolution W (ρ t₀) x * dtRho t₀ x) ∧
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ x, ∫ y, W (x - y) * ρ τ x * ρ τ y)
      (∫ x, nonlocalConvolution W (ρ t₀) x * dtRho t₀ x) t₀ := by
  let G : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun τ x y ↦ W (x - y) * ρ τ x * ρ τ y
  let G' : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun τ x y ↦ W (x - y) * (dtRho τ x * ρ τ y + ρ τ x * dtRho τ y)
  have hG_inner : ∀ τ ∈ Metric.ball t₀ δ, ∀ x,
      HasDerivAt (fun σ ↦ ∫ y, G σ x y) (∫ y, G' τ x y) τ := by
    intro τ hτ x
    let S := Metric.closedBall t₀ δ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (d + 1))))
    have hW_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ W (x - p.2)) S :=
      (hW.comp (continuous_const.sub continuous_snd)).continuousOn
    have hρx_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ ρ p.1 x) S :=
      hρ_joint.comp (continuous_fst.prodMk continuous_const).continuousOn fun p hp ↦ ⟨hp.1, trivial⟩
    have hdx_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ dtRho p.1 x) S :=
      hdt_joint.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun p hp ↦ ⟨hp.1, trivial⟩
    exact (hasDerivAt_integral_of_compactSupport_continuousOn hτ hK
      (F := fun σ y ↦ G σ x y) (F' := fun σ y ↦ G' σ x y)
      (fun σ hσ ↦ ((hW.comp (continuous_const.sub continuous_id)).mul continuous_const).mul
        (hρ_cont σ hσ))
      (fun σ hσ y hy ↦ by
        have h0 : ρ σ y = 0 := Function.notMem_support.mp fun h ↦ hy (hsupp σ hσ h)
        simp [G, h0])
      ((hW_c.mul ((hdx_c.mul hρ_joint).add (hρx_c.mul hdt_joint))).mono
        (Set.prod_mono_right (subset_univ K)))
      (fun σ hσ y hy ↦ by
        have h0 : ρ σ y = 0 := Function.notMem_support.mp fun h ↦
          hy (hsupp σ (Metric.ball_subset_closedBall hσ) h)
        have h0' : dtRho σ y = 0 := hdt_supp σ (Metric.ball_subset_closedBall hσ) y hy
        simp [G', h0, h0'])
      (fun σ hσ y ↦ by
        simpa [G, G', mul_assoc] using ((hρ_deriv σ hσ x).mul (hρ_deriv σ hσ y)).const_mul
          (W (x - y)))).2
  have hF_cont : ∀ τ ∈ Metric.closedBall t₀ δ, Continuous (fun x ↦ ∫ y, G τ x y) := fun τ hτ ↦ by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support hK
      ((((hW.comp (continuous_fst.sub continuous_snd)).mul ((hρ_cont τ hτ).comp
        continuous_fst)).mul ((hρ_cont τ hτ).comp continuous_snd)).continuousOn)
      fun _ y _ hy ↦ by
        have h0 : ρ τ y = 0 := Function.notMem_support.mp fun h ↦ hy (hsupp τ hτ h)
        simp [G, h0]
  have hF'_cont : ContinuousOn (Function.uncurry fun τ x ↦ ∫ y, G' τ x y)
      (Metric.closedBall t₀ δ ×ˢ K) := by
    let S := Metric.closedBall t₀ δ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (d + 1))))
    have h1 : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ W (q.1.2 - q.2)) (S ×ˢ Set.univ) :=
      (hW.comp (continuous_fst.snd.sub continuous_snd)).continuousOn
    have h2 : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ dtRho q.1.1 q.1.2) (S ×ˢ Set.univ) :=
      hdt_joint.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
    have h3 : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ ρ q.1.1 q.2) (S ×ˢ Set.univ) :=
      hρ_joint.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        fun _ hq ↦ ⟨hq.1.1, trivial⟩
    have h4 : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ ρ q.1.1 q.1.2) (S ×ˢ Set.univ) :=
      hρ_joint.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
    have h5 : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) ×
        EuclideanSpace ℝ (Fin (d + 1)) ↦ dtRho q.1.1 q.2) (S ×ˢ Set.univ) :=
      hdt_joint.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        fun _ hq ↦ ⟨hq.1.1, trivial⟩
    refine (continuousOn_integral_of_compact_support hK (h1.mul ((h2.mul h3).add (h4.mul h5)))
      fun p y hp hy ↦ ?_).mono (Set.prod_mono_right (subset_univ K))
    have h0 : ρ p.1 y = 0 := Function.notMem_support.mp fun h ↦ hy (hsupp p.1 hp.1 h)
    simp [G', h0, hdt_supp p.1 hp.1 y hy]
  have hd_raw := hasDerivAt_integral_of_compactSupport_continuousOn (Metric.mem_ball_self hδ) hK
    (F := fun τ x ↦ ∫ y, G τ x y) (F' := fun τ x ↦ ∫ y, G' τ x y) hF_cont
    (fun τ hτ x hx ↦ by
      have h0 : ρ τ x = 0 := Function.notMem_support.mp fun h ↦ hx (hsupp τ hτ h)
      simp [G, h0])
    hF'_cont
    (fun τ hτ x hx ↦ by
      have h0 : ρ τ x = 0 := Function.notMem_support.mp fun h ↦
        hx (hsupp τ (Metric.ball_subset_closedBall hτ) h)
      have h0' : dtRho τ x = 0 := hdt_supp τ (Metric.ball_subset_closedBall hτ) x hx
      simp [G', h0, h0'])
    hG_inner
  have ht0 : t₀ ∈ Metric.closedBall t₀ δ := Metric.mem_closedBall_self hδ.le
  have hρ0_c : Continuous (ρ t₀) := hρ_cont t₀ ht0
  have hdt0_c : Continuous (dtRho t₀) := hdt_cont t₀ ht0
  have hρ0_supp : HasCompactSupport (ρ t₀) :=
    HasCompactSupport.of_support_subset_isCompact hK (hsupp t₀ ht0)
  have hdt0_supp : HasCompactSupport (dtRho t₀) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hn ↦ hx (hdt_supp t₀ ht0 x hn)
  have hconv_cont : Continuous (nonlocalConvolution W (ρ t₀)) := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support hK
      ((hW.comp (continuous_fst.sub continuous_snd)).mul (hρ0_c.comp continuous_snd)).continuousOn
      fun _ y _ hy ↦ by simp [Function.notMem_support.mp fun h ↦ hy (hsupp t₀ ht0 h)]
  refine ⟨(hconv_cont.mul hdt0_c).integrable_of_hasCompactSupport hdt0_supp.mul_left, ?_⟩
  let A : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun x y ↦ W (x - y) * dtRho t₀ x * ρ t₀ y
  let B : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun x y ↦ W (x - y) * ρ t₀ x * dtRho t₀ y
  have hB_cont : Continuous B.uncurry :=
    ((hW.comp (continuous_fst.sub continuous_snd)).mul
      (hρ0_c.comp continuous_fst)).mul (hdt0_c.comp continuous_snd)
  have hB_supp : HasCompactSupport B.uncurry := by
    refine HasCompactSupport.of_support_subset_isCompact (hK.prod hK) fun p hp ↦ ⟨?_, ?_⟩
    · by_contra hn
      have h0 : ρ t₀ p.1 = 0 := Function.notMem_support.mp fun h ↦ hn (hsupp t₀ ht0 h)
      exact hp (by dsimp only [Function.uncurry, B]; rw [h0]; simp)
    · by_contra hn
      have h0 : dtRho t₀ p.2 = 0 := hdt_supp t₀ ht0 p.2 hn
      exact hp (by dsimp only [Function.uncurry, B]; rw [h0]; simp)
  have hA_int : ∀ x, Integrable (A x) := fun x ↦
    (((hW.comp (continuous_const.sub continuous_id)).mul continuous_const).mul
      hρ0_c).integrable_of_hasCompactSupport hρ0_supp.mul_left
  have hB_int : ∀ x, Integrable (B x) := fun x ↦
    (((hW.comp (continuous_const.sub continuous_id)).mul continuous_const).mul
      hdt0_c).integrable_of_hasCompactSupport hdt0_supp.mul_left
  have hA_out : Integrable (fun x ↦ ∫ y, A x y) := by
    have heq : (fun x ↦ ∫ y, A x y) = fun x ↦ dtRho t₀ x * nonlocalConvolution W (ρ t₀) x := by
      ext x; rw [nonlocalConvolution_def, ← integral_const_mul]
      congr 1 with y; simp only [A]; ring
    rw [heq]
    exact (hdt0_c.mul hconv_cont).integrable_of_hasCompactSupport hdt0_supp.mul_right
  have hB_out : Integrable (fun x ↦ ∫ y, B x y) := by
    have heq : (fun x ↦ ∫ y, B x y) = fun x ↦ ρ t₀ x * ∫ y, W (x - y) * dtRho t₀ y := by
      ext x; rw [← integral_const_mul]; congr 1 with y; simp only [B]; ring
    have hcont : Continuous (fun x ↦ ∫ y, W (x - y) * dtRho t₀ y) := by
      rw [← continuousOn_univ]
      exact continuousOn_integral_of_compact_support hK
        ((hW.comp (continuous_fst.sub continuous_snd)).mul
          (hdt0_c.comp continuous_snd)).continuousOn
        fun _ y _ hy ↦ by simp [hdt_supp t₀ ht0 y hy]
    rw [heq]
    exact (hρ0_c.mul hcont).integrable_of_hasCompactSupport hρ0_supp.mul_right
  have hsplit : (∫ x, ∫ y, G' t₀ x y) = (∫ x, ∫ y, A x y) + ∫ x, ∫ y, B x y := by
    have hinner : ∀ x, (∫ y, G' t₀ x y) = (∫ y, A x y) + ∫ y, B x y := fun x ↦ by
      rw [← integral_add (hA_int x) (hB_int x)]
      congr 1 with y; simp [G', A, B, mul_add, mul_assoc]
    simp_rw [hinner]
    exact integral_add hA_out hB_out
  have hA_eq : (∫ x, ∫ y, A x y) = ∫ x, nonlocalConvolution W (ρ t₀) x * dtRho t₀ x := by
    congr 1 with x
    rw [mul_comm, nonlocalConvolution_def, ← integral_const_mul]
    congr 1 with y; simp only [A]; ring
  have hB_eq : (∫ x, ∫ y, B x y) = ∫ y, nonlocalConvolution W (ρ t₀) y * dtRho t₀ y := by
    rw [integral_integral_swap_of_hasCompactSupport hB_cont hB_supp]
    congr 1 with y
    have hsymm : ∀ x, B x y = (W (y - x) * ρ t₀ x) * dtRho t₀ y := fun x ↦ by
      have hWxy : W (x - y) = W (y - x) := by simpa [neg_sub] using hW_symm (y - x)
      simp [B, hWxy]
    simp_rw [hsymm, integral_mul_const, nonlocalConvolution_def]
  have hval : (1 / 2 : ℝ) * (∫ x, ∫ y, G' t₀ x y) =
      ∫ x, nonlocalConvolution W (ρ t₀) x * dtRho t₀ x := by
    rw [hsplit, hA_eq, hB_eq]; ring
  simpa only [hval] using hd_raw.2.const_mul (1 / 2 : ℝ)

/-- If `H'`, `V`, `W`, and a compactly supported `ρ` are `C²`, then `chemicalPotential H' V W ρ`
is `C²`. -/
private lemma contDiff_chemicalPotential
    {H' : ℝ → ℝ} {V W ρ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hK : IsCompact K)
    (hsupp : Function.support ρ ⊆ K)
    (hH' : ContDiff ℝ 2 H') (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 2 W)
    (hρ : ContDiff ℝ 2 ρ) :
    ContDiff ℝ 2 (chemicalPotential H' V W ρ) := by
  have hconv_eq : nonlocalConvolution W ρ = fun x ↦ ∫ y in K, W (x - y) * ρ y := by
    ext x; rw [nonlocalConvolution_def]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    simp [Function.notMem_support.mp fun h ↦ hy (hsupp h)]
  have hconv_cd : ContDiff ℝ 2 (nonlocalConvolution W ρ) := by
    rw [hconv_eq]
    exact ContDiff.parametric_integral hK Subset.rfl hK.measure_ne_top
      ((hW.comp (contDiff_fst.sub contDiff_snd)).mul (hρ.comp contDiff_snd))
  exact ((hH'.comp hρ).add hV).add hconv_cd

/-- If `ρ` and `ξ` are `C²`, each coordinate flux `y ↦ ρ y * fderiv ℝ ξ y (e_i)` is `C¹`. -/
private lemma contDiff_flux_of_contDiff
    {ρ ξ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hξ : ContDiff ℝ 2 ξ) (i : Fin (d + 1)) :
    ContDiff ℝ 1 (fun y ↦ ρ y * fderiv ℝ ξ y (EuclideanSpace.single i 1)) :=
  (hρ.of_le (by norm_num)).mul ((hξ.fderiv_right (by norm_num)).clm_apply contDiff_const)

end DivergenceHelpers

section ContinuousConservationAndDissipation

variable {d : ℕ}

/-- **Continuous mass conservation** under `C¹` flux regularity: if `ρ` is jointly `C¹` near `t₀`,
supported in a fixed compact set `K`, solves $\rho_t = \nabla \cdot (\rho \nabla \xi_0)$ at `t₀`,
and the coordinate flux `y ↦ ρ t₀ y * fderiv ℝ ξ₀ y (EuclideanSpace.single i 1)` is `C¹` for each
`i`, then the total mass has time derivative `0` at `t₀`. -/
theorem hasDerivAt_integral_eq_zero_of_contDiff_flux
    {ρ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ξ₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {t₀ : ℝ}
    {s : Set ℝ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hs : s ∈ 𝓝 t₀) (hK : IsCompact K)
    (hsupp : ∀ τ ∈ s, Function.support (ρ τ) ⊆ K)
    (hρ_t : ContDiffOn ℝ 1 (Function.uncurry ρ) (s ×ˢ Set.univ))
    (hflux : ∀ i : Fin (d + 1),
      ContDiff ℝ 1 (fun y ↦ ρ t₀ y * fderiv ℝ ξ₀ y (EuclideanSpace.single i 1)))
    (hpde : ∀ x, HasDerivAt (fun τ ↦ ρ τ x)
      (∑ i : Fin (d + 1),
        fderiv ℝ (fun y ↦ ρ t₀ y * fderiv ℝ ξ₀ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) t₀) :
    HasDerivAt (fun τ ↦ ∫ x, ρ τ x) 0 t₀ := by
  obtain ⟨δ, hδ, hcb_s, _, hdt_joint, hρ_cont, _, hdt_supp, hρ_deriv⟩ :=
    exists_timeDeriv_setup hs hsupp hρ_t
  have hint := hasDerivAt_integral_of_compactSupport_continuousOn (Metric.mem_ball_self hδ) hK
    (F := ρ) (F' := timeDeriv ρ) hρ_cont
    (fun τ hτ x hx ↦ Function.notMem_support.mp fun h ↦ hx (hsupp τ (hcb_s hτ) h))
    (hdt_joint.mono (Set.prod_mono_right (subset_univ K)))
    (fun τ hτ x hx ↦ hdt_supp τ (Metric.ball_subset_closedBall hτ) x hx) hρ_deriv
  have hdt_eq : ∀ x, timeDeriv ρ t₀ x =
      ∑ i : Fin (d + 1),
        fderiv ℝ (fun y ↦ ρ t₀ y * fderiv ℝ ξ₀ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) :=
    fun x ↦ (hρ_deriv t₀ (Metric.mem_ball_self hδ) x).unique (hpde x)
  have hsupp0 : HasCompactSupport (ρ t₀) :=
    HasCompactSupport.of_support_subset_isCompact hK (hsupp t₀ (mem_of_mem_nhds hs))
  have hdiv0 : (∫ x, timeDeriv ρ t₀ x) = 0 := by
    simp_rw [hdt_eq]
    exact integral_sum_fderiv_single_eq_zero hflux fun _ ↦ hsupp0.mul_right
  simpa only [hdiv0] using hint.2

/-- **Continuous mass conservation** for Equation (1.1): if `ρ` is jointly `C¹` near `t₀`, `C²` in
`x` at `t₀`, supported in a fixed compact set `K`, and solves Equation (1.1) with `C²` data
`H', V, W`, then total mass is conserved at `t₀`. -/
theorem hasDerivAt_integral_eq_zero_of_gradientFlow
    {H' : ℝ → ℝ} {V W : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {t₀ : ℝ}
    {s : Set ℝ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hH' : ContDiff ℝ 2 H') (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 2 W)
    (hs : s ∈ 𝓝 t₀) (hK : IsCompact K)
    (hsupp : ∀ τ ∈ s, Function.support (ρ τ) ⊆ K)
    (hρ_t : ContDiffOn ℝ 1 (Function.uncurry ρ) (s ×ˢ Set.univ))
    (hρ_x : ContDiff ℝ 2 (ρ t₀))
    (hpde : ∀ x, HasDerivAt (fun τ ↦ ρ τ x)
      (∑ i : Fin (d + 1),
        fderiv ℝ (fun y ↦ ρ t₀ y *
          fderiv ℝ (chemicalPotential H' V W (ρ t₀)) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) t₀) :
    HasDerivAt (fun τ ↦ ∫ x, ρ τ x) 0 t₀ := by
  have hξ : ContDiff ℝ 2 (chemicalPotential H' V W (ρ t₀)) :=
    contDiff_chemicalPotential hK (hsupp t₀ (mem_of_mem_nhds hs)) hH' hV hW hρ_x
  exact hasDerivAt_integral_eq_zero_of_contDiff_flux hs hK hsupp hρ_t
    (contDiff_flux_of_contDiff hρ_x hξ) hpde

/-- **Continuous free energy dissipation identity** (Equation (1.3)) under minimal `C¹` flux and
potential regularity: along any compactly supported classical solution of Equation (1.1) with
`H 0 = 0`, `H' = dH/dr` continuous, `V, W` continuous, `W` symmetric, `ξ(t₀)` in `C¹`, and `C¹`
coordinate flux, $\frac{d}{dt} E(\rho) = -I(\rho)$ at `t₀`. -/
theorem hasDerivAt_nonlocalFreeEnergy_of_contDiff_flux
    {H H' : ℝ → ℝ} {V W : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {t₀ : ℝ}
    {s : Set ℝ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hH0 : H 0 = 0) (hH : ∀ r, HasDerivAt H (H' r) r) (hH' : Continuous H')
    (hV : Continuous V) (hW : Continuous W) (hW_symm : ∀ z, W (-z) = W z)
    (hs : s ∈ 𝓝 t₀) (hK : IsCompact K)
    (hsupp : ∀ τ ∈ s, Function.support (ρ τ) ⊆ K)
    (hρ_t : ContDiffOn ℝ 1 (Function.uncurry ρ) (s ×ˢ Set.univ))
    (hξ : ContDiff ℝ 1 (chemicalPotential H' V W (ρ t₀)))
    (hflux : ∀ i : Fin (d + 1),
      ContDiff ℝ 1 (fun y ↦ ρ t₀ y *
        fderiv ℝ (chemicalPotential H' V W (ρ t₀)) y (EuclideanSpace.single i 1)))
    (hpde : ∀ x, HasDerivAt (fun τ ↦ ρ τ x)
      (∑ i : Fin (d + 1),
        fderiv ℝ (fun y ↦ ρ t₀ y *
          fderiv ℝ (chemicalPotential H' V W (ρ t₀)) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) t₀) :
    HasDerivAt (fun τ ↦ nonlocalFreeEnergy H V W (ρ τ))
      (-entropyDissipation (ρ t₀) (chemicalPotential H' V W (ρ t₀))) t₀ := by
  let ξ₀ := chemicalPotential H' V W (ρ t₀)
  obtain ⟨δ, hδ, hcb_s, hρ_joint, hdt_joint, hρ_cont, hdt_cont, hdt_supp, hρ_deriv⟩ :=
    exists_timeDeriv_setup hs hsupp hρ_t
  have hH_cont : Continuous H := continuous_iff_continuousAt.2 fun r ↦ (hH r).continuousAt
  have hd1 := hasDerivAt_integral_of_compactSupport_continuousOn (Metric.mem_ball_self hδ) hK
    (F := fun τ x ↦ H (ρ τ x)) (F' := fun τ x ↦ H' (ρ τ x) * timeDeriv ρ τ x)
    (fun τ hτ ↦ hH_cont.comp (hρ_cont τ hτ))
    (fun τ hτ x hx ↦ by
      have h0 : ρ τ x = 0 := Function.notMem_support.mp fun h ↦ hx (hsupp τ (hcb_s hτ) h)
      simp [h0, hH0])
    ((hH'.comp_continuousOn hρ_joint).mul hdt_joint |>.mono (Set.prod_mono_right (subset_univ K)))
    (fun τ hτ x hx ↦ by simp [hdt_supp τ (Metric.ball_subset_closedBall hτ) x hx])
    (fun τ hτ x ↦ (hH (ρ τ x)).comp τ (hρ_deriv τ hτ x))
  have hd2 := hasDerivAt_integral_of_compactSupport_continuousOn (Metric.mem_ball_self hδ) hK
    (F := fun τ x ↦ V x * ρ τ x) (F' := fun τ x ↦ V x * timeDeriv ρ τ x)
    (fun τ hτ ↦ hV.mul (hρ_cont τ hτ))
    (fun τ hτ x hx ↦ by
      have h0 : ρ τ x = 0 := Function.notMem_support.mp fun h ↦ hx (hsupp τ (hcb_s hτ) h)
      simp [h0])
    (((hV.comp continuous_snd).continuousOn.mul hdt_joint).mono
      (Set.prod_mono_right (subset_univ K)))
    (fun τ hτ x hx ↦ by simp [hdt_supp τ (Metric.ball_subset_closedBall hτ) x hx])
    (fun τ hτ x ↦ (hρ_deriv τ hτ x).const_mul (V x))
  have hd3 := hasDerivAt_interactionEnergy hδ hK hW hW_symm
    (fun τ hτ ↦ hsupp τ (hcb_s hτ)) hρ_joint hdt_joint hρ_cont hdt_cont hdt_supp hρ_deriv
  have hE_deriv : HasDerivAt (fun τ ↦ nonlocalFreeEnergy H V W (ρ τ))
      (∫ x, ξ₀ x * timeDeriv ρ t₀ x) t₀ := by
    have hsum_int : (∫ x, H' (ρ t₀ x) * timeDeriv ρ t₀ x) + (∫ x, V x * timeDeriv ρ t₀ x) +
        (∫ x, nonlocalConvolution W (ρ t₀) x * timeDeriv ρ t₀ x) =
        ∫ x, ξ₀ x * timeDeriv ρ t₀ x := by
      have h12 : Integrable (fun x ↦
          H' (ρ t₀ x) * timeDeriv ρ t₀ x + V x * timeDeriv ρ t₀ x) := hd1.1.add hd2.1
      have h12_eq : (∫ x, H' (ρ t₀ x) * timeDeriv ρ t₀ x) + (∫ x, V x * timeDeriv ρ t₀ x) =
          ∫ x, H' (ρ t₀ x) * timeDeriv ρ t₀ x + V x * timeDeriv ρ t₀ x :=
        (integral_add hd1.1 hd2.1).symm
      rw [h12_eq, ← integral_add h12 hd3.1]
      congr 1 with x; simp [ξ₀, chemicalPotential_def, add_mul]
    have hsum_d := ((hd1.2.add hd2.2).add hd3.2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    change HasDerivAt (fun τ ↦ nonlocalFreeEnergy H V W (ρ τ)) _ t₀ at hsum_d
    rwa [hsum_int] at hsum_d
  have ht0 : t₀ ∈ Metric.closedBall t₀ δ := Metric.mem_closedBall_self hδ.le
  have hρ0_supp : HasCompactSupport (ρ t₀) :=
    HasCompactSupport.of_support_subset_isCompact hK (hsupp t₀ (hcb_s ht0))
  have hdt0_supp : HasCompactSupport (timeDeriv ρ t₀) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun hn ↦ hx (hdt_supp t₀ ht0 x hn)
  let J : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun i y ↦ ρ t₀ y * fderiv ℝ ξ₀ y (EuclideanSpace.single i 1)
  have hdiv0 : (∫ x, ∑ i : Fin (d + 1),
      fderiv ℝ (fun y ↦ ξ₀ y * J i y) x (EuclideanSpace.single i 1)) = 0 :=
    integral_sum_fderiv_single_eq_zero (fun i ↦ hξ.mul (hflux i))
      fun _ ↦ (hρ0_supp.mul_right).mul_left
  have hprod : ∀ x,
      (∑ i : Fin (d + 1), fderiv ℝ (fun y ↦ ξ₀ y * J i y) x (EuclideanSpace.single i 1)) =
        ρ t₀ x * ‖fderiv ℝ ξ₀ x‖ ^ 2 + ξ₀ x * timeDeriv ρ t₀ x := by
    intro x
    have hdt_eq : timeDeriv ρ t₀ x =
        ∑ i : Fin (d + 1), fderiv ℝ (J i) x (EuclideanSpace.single i 1) :=
      (hρ_deriv t₀ (Metric.mem_ball_self hδ) x).unique (hpde x)
    have hterm : ∀ i : Fin (d + 1),
        fderiv ℝ (fun y ↦ ξ₀ y * J i y) x (EuclideanSpace.single i 1) =
          ρ t₀ x * (fderiv ℝ ξ₀ x (EuclideanSpace.single i 1)) ^ 2 +
            ξ₀ x * fderiv ℝ (J i) x (EuclideanSpace.single i 1) := by
      intro i
      change fderiv ℝ (ξ₀ * J i) x (EuclideanSpace.single i 1) = _
      rw [((hξ.differentiable one_ne_zero x).hasFDerivAt.mul
        ((hflux i).differentiable one_ne_zero x).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, J]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← norm_fderiv_sq_eq_sum_partial_sq ξ₀ x, ← hdt_eq]
  have hint_ed : Integrable (fun x ↦ ρ t₀ x * ‖fderiv ℝ ξ₀ x‖ ^ 2) :=
    ((hρ_cont t₀ ht0).mul (((hξ.continuous_fderiv one_ne_zero).norm).pow
      2)).integrable_of_hasCompactSupport hρ0_supp.mul_right
  have hint_ξdt : Integrable (fun x ↦ ξ₀ x * timeDeriv ρ t₀ x) :=
    (hξ.continuous.mul (hdt_cont t₀ ht0)).integrable_of_hasCompactSupport hdt0_supp.mul_left
  have hibp : (∫ x, ξ₀ x * timeDeriv ρ t₀ x) = -entropyDissipation (ρ t₀) ξ₀ := by
    have hsum_zero :
        (∫ x, ρ t₀ x * ‖fderiv ℝ ξ₀ x‖ ^ 2) + (∫ x, ξ₀ x * timeDeriv ρ t₀ x) = 0 := by
      rw [← integral_add hint_ed hint_ξdt]
      simpa only [hprod] using hdiv0
    rw [entropyDissipation_def]; linarith
  simpa only [hibp] using hE_deriv

/-- **Continuous free energy dissipation identity** (Equation (1.3)): along a compactly supported
classical solution of Equation (1.1) (`ρ` jointly `C¹` near `t₀` and `C²` in space at `t₀`,
`H 0 = 0`, `dH/dr = H'`, symmetric `W`, and `C²` regularity on `H', V, W`),
$\frac{d}{dt} E(\rho) = -I(\rho)$ at `t₀`. -/
theorem hasDerivAt_nonlocalFreeEnergy_eq_neg_entropyDissipation
    {H H' : ℝ → ℝ} {V W : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {t₀ : ℝ}
    {s : Set ℝ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hH0 : H 0 = 0) (hH : ∀ r, HasDerivAt H (H' r) r)
    (hH' : ContDiff ℝ 2 H') (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 2 W)
    (hW_symm : ∀ z, W (-z) = W z)
    (hs : s ∈ 𝓝 t₀) (hK : IsCompact K)
    (hsupp : ∀ τ ∈ s, Function.support (ρ τ) ⊆ K)
    (hρ_t : ContDiffOn ℝ 1 (Function.uncurry ρ) (s ×ˢ Set.univ))
    (hρ_x : ContDiff ℝ 2 (ρ t₀))
    (hpde : ∀ x, HasDerivAt (fun τ ↦ ρ τ x)
      (∑ i : Fin (d + 1),
        fderiv ℝ (fun y ↦ ρ t₀ y *
          fderiv ℝ (chemicalPotential H' V W (ρ t₀)) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) t₀) :
    HasDerivAt (fun τ ↦ nonlocalFreeEnergy H V W (ρ τ))
      (-entropyDissipation (ρ t₀) (chemicalPotential H' V W (ρ t₀))) t₀ := by
  have hξ : ContDiff ℝ 2 (chemicalPotential H' V W (ρ t₀)) :=
    contDiff_chemicalPotential hK (hsupp t₀ (mem_of_mem_nhds hs)) hH' hV hW hρ_x
  exact hasDerivAt_nonlocalFreeEnergy_of_contDiff_flux hH0 hH hH'.continuous hV.continuous
    hW.continuous hW_symm hs hK hsupp hρ_t (hξ.of_le (by norm_num))
    (contDiff_flux_of_contDiff hρ_x hξ) hpde

/-- **Monotonicity of the nonlocal free energy** (Equation (1.3)): under the hypotheses of
`hasDerivAt_nonlocalFreeEnergy_eq_neg_entropyDissipation` together with `0 ≤ ρ t₀`, the time
derivative of the free energy at `t₀` is nonpositive. -/
theorem deriv_nonlocalFreeEnergy_nonpos
    {H H' : ℝ → ℝ} {V W : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {t₀ : ℝ}
    {s : Set ℝ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hH0 : H 0 = 0) (hH : ∀ r, HasDerivAt H (H' r) r)
    (hH' : ContDiff ℝ 2 H') (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 2 W)
    (hW_symm : ∀ z, W (-z) = W z)
    (hs : s ∈ 𝓝 t₀) (hK : IsCompact K)
    (hsupp : ∀ τ ∈ s, Function.support (ρ τ) ⊆ K)
    (hρ_t : ContDiffOn ℝ 1 (Function.uncurry ρ) (s ×ˢ Set.univ))
    (hρ_x : ContDiff ℝ 2 (ρ t₀))
    (hρ_nonneg : ∀ x, 0 ≤ ρ t₀ x)
    (hpde : ∀ x, HasDerivAt (fun τ ↦ ρ τ x)
      (∑ i : Fin (d + 1),
        fderiv ℝ (fun y ↦ ρ t₀ y *
          fderiv ℝ (chemicalPotential H' V W (ρ t₀)) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) t₀) :
    deriv (fun τ ↦ nonlocalFreeEnergy H V W (ρ τ)) t₀ ≤ 0 := by
  have hd := hasDerivAt_nonlocalFreeEnergy_eq_neg_entropyDissipation
    hH0 hH hH' hV hW hW_symm hs hK hsupp hρ_t hρ_x hpde
  rw [hd.deriv, neg_nonpos]
  exact entropyDissipation_nonneg hρ_nonneg

end ContinuousConservationAndDissipation

section SteadyState

variable {d : ℕ}

/-- **Steady-state vanishing of entropy dissipation** (Equation (1.5)): if `ξ` is locally
constant on an open neighborhood of every point in `Function.support ρ`, then the integrand
`ρ x * ‖fderiv ℝ ξ x‖ ^ 2` vanishes everywhere and `entropyDissipation ρ ξ = 0`. -/
theorem entropyDissipation_eq_zero_of_locally_const
    {ρ ξ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hloc : ∀ x ∈ Function.support ρ,
      ∃ U : Set (EuclideanSpace ℝ (Fin (d + 1))), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ξ y = ξ x) :
    (∀ x, ρ x * ‖fderiv ℝ ξ x‖ ^ 2 = 0) ∧ entropyDissipation ρ ξ = 0 := by
  have hpt : ∀ x, ρ x * ‖fderiv ℝ ξ x‖ ^ 2 = 0 := by
    intro x
    by_cases hx : x ∈ Function.support ρ
    · rcases hloc x hx with ⟨U, hUo, hxU, hU⟩
      have hev : ξ =ᶠ[𝓝 x] fun _ ↦ ξ x := Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU) hU
      have hf : fderiv ℝ ξ x = 0 := by rw [hev.fderiv_eq]; simp
      simp [hf]
    · rw [Function.notMem_support.mp hx, zero_mul]
  exact ⟨hpt, by simp [entropyDissipation_def, hpt]⟩

/-- For a nonnegative continuous compactly supported density `ρ` and a `C¹` chemical potential `ξ`,
`entropyDissipation ρ ξ = 0` holds if and only if `ξ` is locally constant on an open neighborhood
of every point of `Function.support ρ`. -/
theorem entropyDissipation_eq_zero_iff_locally_const
    {ρ ξ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hξ : ContDiff ℝ 1 ξ) :
    entropyDissipation ρ ξ = 0 ↔
      ∀ x ∈ Function.support ρ,
        ∃ U : Set (EuclideanSpace ℝ (Fin (d + 1))),
          IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ξ y = ξ x := by
  refine ⟨fun h0 x hx ↦ ?_, fun hloc ↦ (entropyDissipation_eq_zero_of_locally_const hloc).2⟩
  have hcont : Continuous (fun y ↦ ρ y * ‖fderiv ℝ ξ y‖ ^ 2) :=
    hρ_cont.mul (((hξ.continuous_fderiv one_ne_zero).norm).pow 2)
  have hint : Integrable (fun y ↦ ρ y * ‖fderiv ℝ ξ y‖ ^ 2) :=
    hcont.integrable_of_hasCompactSupport hρ_supp.mul_right
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun y ↦ mul_nonneg (hρ_nonneg y) (sq_nonneg _)) hint).mp h0
  have hzero : ∀ y, ρ y * ‖fderiv ℝ ξ y‖ ^ 2 = 0 :=
    congrFun ((hcont.ae_eq_iff_eq (μ := volume) continuous_const).mp hae)
  rcases Metric.isOpen_iff.mp hρ_cont.isOpen_support x hx with ⟨r, hr, hball⟩
  refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun y hy ↦ ?_⟩
  refine (convex_ball x r).is_const_of_fderivWithin_eq_zero
    (hξ.differentiable one_ne_zero).differentiableOn ?_ hy (Metric.mem_ball_self hr)
  intro z hz
  rcases mul_eq_zero.mp (hzero z) with hρz | hnorm
  · exact absurd hρz (hball hz)
  · rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)]

end SteadyState

section NonVacuityWitnesses

/-- **Time-evolving intended-domain non-vacuity witness**: on `EuclideanSpace ℝ (Fin 1)`, for any
smooth bump `ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))`, the traveling density
$\rho(t, x) = \psi(x - t e_0)$ with $H = 0$, $W = 0$, and $V(x) = -x_0$ satisfies every
hypothesis of `hasDerivAt_nonlocalFreeEnergy_eq_neg_entropyDissipation` simultaneously, has
strictly positive entropy dissipation at `t = 0`, strictly negative energy time derivative, and
conserves total mass. -/
theorem travelingBump_hasDerivAt_nonlocalFreeEnergy
    (ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let ρ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ ψ (x - t • e₀)
    let H : ℝ → ℝ := fun _ ↦ 0
    let H' : ℝ → ℝ := fun _ ↦ 0
    let W : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0)
    let ξ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ chemicalPotential H' V W (ρ t)
    (∀ x, 0 ≤ ρ 0 x) ∧
    0 < entropyDissipation (ρ 0) (ξ 0) ∧
    HasDerivAt (fun τ ↦ nonlocalFreeEnergy H V W (ρ τ))
      (-entropyDissipation (ρ 0) (ξ 0)) 0 ∧
    deriv (fun τ ↦ nonlocalFreeEnergy H V W (ρ τ)) 0 < 0 ∧
    HasDerivAt (fun τ ↦ ∫ x, ρ τ x) 0 0 := by
  intro e₀ ρ H H' W V ξ
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hs : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (ψ.rOut + 1)
  have hK : IsCompact K := isCompact_closedBall 0 (ψ.rOut + 1)
  have hsupp : ∀ τ ∈ Metric.ball (0 : ℝ) 1, Function.support (ρ τ) ⊆ K := by
    intro τ hτ x hx
    have hx_ball : x - τ • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ψ.rOut := by
      rwa [← ψ.support_eq]
    have hτ_abs : |τ| < 1 := by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp hτ
    have hnorm : ‖x‖ ≤ ψ.rOut + 1 := by
      calc ‖x‖ = ‖(x - τ • e₀) + τ • e₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - τ • e₀‖ + ‖τ • e₀‖ := norm_add_le _ _
        _ = ‖x - τ • e₀‖ + |τ| * ‖e₀‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ψ.rOut + 1 := by
          rw [he₀_norm, mul_one]
          exact add_le_add (mem_ball_zero_iff.mp hx_ball).le hτ_abs.le
    simpa [K] using hnorm
  have hρ_t : ContDiffOn ℝ 1 (Function.uncurry ρ) (Metric.ball (0 : ℝ) 1 ×ˢ Set.univ) :=
    (contDiff_const.contDiffBump contDiff_const contDiff_const
      (contDiff_snd.sub (contDiff_fst.smul contDiff_const))).contDiffOn
  have hρ_x : ContDiff ℝ 2 (ρ 0) := by
    have h0 : ρ 0 = (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) := by ext x; simp [ρ]
    rw [h0]; exact ψ.contDiff
  have hV_clm : V = ⇑(-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) := rfl
  have hV : ContDiff ℝ 2 V :=
    (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).contDiff.of_le le_top
  have hξ_eq : ξ 0 = V := by ext x; simp [ξ, chemicalPotential_def, H', nonlocalConvolution_def, W]
  have hξ_fderiv : ∀ y, fderiv ℝ (ξ 0) y e₀ = -1 := fun y ↦ by
    have hL : HasFDerivAt V (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) y := by
      rw [hV_clm]; exact (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).hasFDerivAt
    rw [hξ_eq, hL.fderiv]; simp [e₀]
  have hξ_norm : ∀ y, ‖fderiv ℝ (ξ 0) y‖ ^ 2 = 1 := fun y ↦ by
    rw [norm_fderiv_sq_eq_sum_partial_sq, Fin.sum_univ_one]
    change (fderiv ℝ (ξ 0) y e₀) ^ 2 = 1; rw [hξ_fderiv y]; norm_num
  have hpde : ∀ x, HasDerivAt (fun τ ↦ ρ τ x)
      (∑ i : Fin 1,
        fderiv ℝ (fun y ↦ ρ 0 y * fderiv ℝ (ξ 0) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) 0 := by
    intro x
    have hlin : HasDerivAt (fun τ : ℝ ↦ x - τ • e₀) (-e₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_sub x
    have hψ_at : HasFDerivAt (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (fderiv ℝ ψ (x - (0 : ℝ) • e₀))
        (x - (0 : ℝ) • e₀) :=
      ((ψ.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
    have hL' : HasDerivAt (fun τ ↦ ρ τ x) (-fderiv ℝ ψ x e₀) 0 := by
      have hcomp := hψ_at.comp_hasDerivAt (0 : ℝ) hlin
      rwa [zero_smul, sub_zero, map_neg] at hcomp
    have hR : (∑ i : Fin 1,
        fderiv ℝ (fun y ↦ ρ 0 y * fderiv ℝ (ξ 0) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) = -fderiv ℝ ψ x e₀ := by
      rw [Fin.sum_univ_one]
      have hflux_eq : (fun y ↦ ρ 0 y * fderiv ℝ (ξ 0) y e₀) =
          -(ψ : EuclideanSpace ℝ (Fin 1) → ℝ) := by ext y; simp [ρ, hξ_fderiv y]
      change fderiv ℝ (fun y ↦ ρ 0 y * fderiv ℝ (ξ 0) y e₀) x e₀ = -fderiv ℝ ψ x e₀
      rw [hflux_eq, fderiv_neg]; simp
    rwa [hR]
  have hd_free := hasDerivAt_nonlocalFreeEnergy_eq_neg_entropyDissipation
    (H := H) (H' := H') (V := V) (W := W) (ρ := ρ) (t₀ := 0)
    rfl (fun r ↦ hasDerivAt_const r 0) contDiff_const hV contDiff_const (fun _ ↦ rfl)
    hs hK hsupp hρ_t hρ_x hpde
  have hmass := hasDerivAt_integral_eq_zero_of_gradientFlow
    (H' := H') (V := V) (W := W) (ρ := ρ) (t₀ := 0)
    contDiff_const hV contDiff_const hs hK hsupp hρ_t hρ_x hpde
  have hnonneg : ∀ x, 0 ≤ ρ 0 x := fun x ↦ by
    simp only [ρ, zero_smul, sub_zero]; exact ψ.nonneg
  have hed_pos : 0 < entropyDissipation (ρ 0) (ξ 0) := by
    rw [entropyDissipation_def]; simp_rw [hξ_norm, mul_one]
    have h0_supp : HasCompactSupport (ρ 0) :=
      HasCompactSupport.of_support_subset_isCompact hK (hsupp 0 (Metric.mem_ball_self zero_lt_one))
    have h1 : ψ 0 = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)
    exact hρ_x.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) h0_supp
      hnonneg (by simp [ρ, h1])
  refine ⟨hnonneg, hed_pos, hd_free, ?_, hmass⟩
  rw [hd_free.deriv]; linarith

/-- **Stationary intended-domain non-vacuity witness**: on `EuclideanSpace ℝ (Fin 1)`, a smooth
compactly supported density `ρ₀` (`rIn = 1/2, rOut = 1`) paired with a non-constant smooth
confinement potential `V` (`= 1` on `closedBall 0 (3/2)`, `= 0` outside `ball 0 2`) yields a
stationary solution with strictly positive mass, globally non-constant chemical potential `ξ`,
and `entropyDissipation = 0`. -/
theorem stationaryBump_entropyDissipation_eq_zero :
    let ρ₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
    let ρ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ ρ₀ x
    let H : ℝ → ℝ := fun _ ↦ 0
    let H' : ℝ → ℝ := fun _ ↦ 0
    let W : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ φ x
    let ξ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ chemicalPotential H' V W (ρ t)
    0 < ∫ x, ρ 0 x ∧
    ξ 0 0 = 1 ∧
    ξ 0 ((2 : ℝ) • EuclideanSpace.single 0 1) = 0 ∧
    (∀ x ∈ Function.support (ρ 0),
      ∃ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ξ 0 y = ξ 0 x) ∧
    entropyDissipation (ρ 0) (ξ 0) = 0 ∧
    HasDerivAt (fun τ ↦ nonlocalFreeEnergy H V W (ρ τ))
      (-entropyDissipation (ρ 0) (ξ 0)) 0 := by
  intro ρ₀ φ ρ H H' W V ξ
  have hξ_eq : ∀ t, ξ t = V := fun t ↦ by
    ext x; simp [ξ, chemicalPotential_def, H', nonlocalConvolution_def, W]
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    isCompact_closedBall 0 1
  have hsupp : ∀ τ ∈ (Set.univ : Set ℝ), Function.support (ρ τ) ⊆ Metric.closedBall 0 1 :=
    fun _ _ x hx ↦ Metric.ball_subset_closedBall (by simpa [ρ, ρ₀.support_eq] using hx)
  have hmass_pos : 0 < ∫ x, ρ 0 x := by
    have h1 : ρ₀ 0 = 1 := ρ₀.one_of_mem_closedBall (Metric.mem_closedBall_self ρ₀.rIn_pos.le)
    exact ρ₀.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      ρ₀.hasCompactSupport (fun _ ↦ ρ₀.nonneg) (by simp [ρ, h1])
  have hξ0 : ξ 0 0 = 1 := by
    rw [hξ_eq 0]; exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have hξ2 : ξ 0 ((2 : ℝ) • EuclideanSpace.single 0 1) = 0 := by
    rw [hξ_eq 0]; apply φ.zero_of_le_dist
    simp [φ, dist_zero_right, norm_smul, PiLp.norm_single]
  have hloc : ∀ x ∈ Function.support (ρ 0),
      ∃ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ξ 0 y = ξ 0 x := by
    intro x hx
    have hx1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      simpa [ρ, ρ₀.support_eq] using hx
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (3 / 2) :=
      Metric.ball_subset_ball (by norm_num) hx1
    refine ⟨Metric.ball 0 (3 / 2), Metric.isOpen_ball, hx_ball, fun y hy ↦ ?_⟩
    rw [hξ_eq 0]
    simp [V, φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),
      φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx_ball)]
  have hpde : ∀ x, HasDerivAt (fun τ ↦ ρ τ x)
      (∑ i : Fin 1,
        fderiv ℝ (fun y ↦ ρ 0 y * fderiv ℝ (ξ 0) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) 0 := by
    intro x
    have hflux0 : (fun y ↦ ρ 0 y * fderiv ℝ (ξ 0) y (EuclideanSpace.single 0 1)) = 0 := by
      ext y
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (3 / 2)
      · have hev : ξ 0 =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
          rw [hξ_eq 0]; exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
        have hf0 : fderiv ℝ (ξ 0) y = 0 := by rw [hev.fderiv_eq]; simp
        simp [hf0]
      · have hρ0 : ρ 0 y = 0 := Function.notMem_support.mp (by
          simpa [ρ, ρ₀.support_eq] using fun h ↦ hy (Metric.ball_subset_ball (by norm_num) h))
        simp [hρ0]
    have hR : (∑ i : Fin 1,
        fderiv ℝ (fun y ↦ ρ 0 y * fderiv ℝ (ξ 0) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) = 0 := by
      rw [Fin.sum_univ_one, hflux0]; simp
    rw [hR]; exact hasDerivAt_const 0 (ρ₀ x)
  have hd_free := hasDerivAt_nonlocalFreeEnergy_eq_neg_entropyDissipation
    (H := H) (H' := H') (V := V) (W := W) (ρ := ρ) (t₀ := 0)
    rfl (fun r ↦ hasDerivAt_const r 0) contDiff_const φ.contDiff contDiff_const (fun _ ↦ rfl)
    Filter.univ_mem hK hsupp ((ρ₀.contDiff (n := 1)).comp contDiff_snd).contDiffOn
    ρ₀.contDiff hpde
  exact ⟨hmass_pos, hξ0, hξ2, hloc, (entropyDissipation_eq_zero_of_locally_const hloc).2, hd_free⟩

end NonVacuityWitnesses

end Papers.arxiv_1402_4252
