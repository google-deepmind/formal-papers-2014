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

public import Papers.arxiv_1412_0598.ParametricMorseChart

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Smooth Radial Blending Diffeomorphism for Fixed-Boundary Splitting

This module constructs the $C^1$ cubic Hermite radial cutoff and blended coordinate chart used to
decouple the moving Morse chart neighborhood $U(\mathbf{q}_0(p))$ from a fixed outer region on
$\mathbb{T}^3$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.hermiteUnit`, `Papers.arxiv_1412_0598.radialBlend`: the $C^1$ cubic
  Hermite cutoff on $\mathbb{R}$ and radial cutoff on $\mathbb{R}^3$.
* `Papers.arxiv_1412_0598.blendMap`: the blended map equal to $\psi_{\mathrm{Lift}}(u, \cdot)$
  on $B(0, \gamma_1)$ and $\psi_{\mathrm{Lift}}(u_*, \cdot)$ outside $B(0, \gamma_2)$.
* `Papers.arxiv_1412_0598.exists_blend_ball_bijection`: for $u$ near $u_*$, `blendMap` maps
  $B(0, \gamma_3)$ bijectively onto $\psi_{\mathrm{Lift}}(u_*, B(0, \gamma_3))$ with positive
  Jacobian determinant and sends $B(0, \gamma_3) \setminus B(0, \gamma_1)$ onto the difference
  $\psi_{\mathrm{Lift}}(u_*, B(0, \gamma_3)) \setminus \psi_{\mathrm{Lift}}(u, B(0, \gamma_1))$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 2, supporting the outer integral decomposition
  Eq. (2.6) in the proof of Lemma 2.4 (lines 630–644) and Lemma 2.8 (lines 833–840).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace

/-! ### Cubic Hermite radial cutoff -/

/-- Standard $C^1$ cubic Hermite unit step function on $\mathbb{R}$, vanishing for $t \le 0$ and
equal to $1$ for $t \ge 1$. -/
def hermiteUnit (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

theorem hermiteUnit_def (t : ℝ) :
    hermiteUnit t = if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3 := by
  rfl

theorem hermiteUnit_of_nonpos {t : ℝ} (ht : t ≤ 0) : hermiteUnit t = 0 := by
  simp [hermiteUnit_def, ht]

theorem hermiteUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermiteUnit t = 1 := by
  have h0 : ¬ t ≤ 0 := by linarith
  simp [hermiteUnit_def, h0, ht]

theorem hermiteUnit_nonneg (t : ℝ) : 0 ≤ hermiteUnit t := by
  rw [hermiteUnit_def]
  split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · have hpos : 0 < t := lt_of_not_ge h0
    nlinarith [sq_nonneg t]

theorem hermiteUnit_le_one (t : ℝ) : hermiteUnit t ≤ 1 := by
  rw [hermiteUnit_def]
  split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · have hpos : 0 < t := lt_of_not_ge h0
    have hnonneg : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith

private def hermiteUnitDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 6 * t * (1 - t)

private theorem hermiteUnitDeriv_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    hermiteUnitDeriv t = 0 := by
  simp [hermiteUnitDeriv, ht]

private theorem hermiteUnitDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    hermiteUnitDeriv t = 0 := by
  have hnot : ¬ t ≤ 0 := by linarith
  simp [hermiteUnitDeriv, hnot, ht]

private theorem hermiteUnitDeriv_eq_poly_on_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    hermiteUnitDeriv t = 6 * t * (1 - t) := by
  dsimp only [hermiteUnitDeriv]
  rcases ht.1.eq_or_lt with rfl | h0
  · simp
  · rcases ht.2.eq_or_lt with rfl | h1
    · norm_num
    · have hn0 : ¬ t ≤ 0 := not_le_of_gt h0
      have hn1 : ¬ 1 ≤ t := not_le_of_gt h1
      simp [hn0, hn1]

private theorem hermiteUnit_eq_poly_on_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    hermiteUnit t = 3 * t ^ 2 - 2 * t ^ 3 := by
  rw [hermiteUnit_def]
  rcases ht.1.eq_or_lt with rfl | h0
  · simp
  · rcases ht.2.eq_or_lt with rfl | h1
    · norm_num
    · simp [not_le_of_gt h0, not_le_of_gt h1]

private theorem hasDerivAt_hermiteUnit (t : ℝ) :
    HasDerivAt hermiteUnit (hermiteUnitDeriv t) t := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * x * (1 - x)) x :=
    fun x ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (2 * x ^ 1)) x :=
        (hasDerivAt_pow 2 x).const_mul 3
      have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3) (2 * (3 * x ^ 2)) x :=
        (hasDerivAt_pow 3 x).const_mul 2
      convert h2.sub h3 using 1
      ring
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : hermiteUnit =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht0] with s hs
      exact hermiteUnit_of_nonpos hs.le
    rw [hermiteUnitDeriv_of_nonpos ht0.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt hermiteUnit 0 (Set.Iic (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const 0 _ (0 : ℝ)).congr (fun s hs ↦ hermiteUnit_of_nonpos hs)
        (hermiteUnit_of_nonpos le_rfl)
    have hright : HasDerivWithinAt hermiteUnit 0 (Set.Icc (0 : ℝ) 1) 0 := by
      have hp : HasDerivWithinAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 (Set.Icc 0 1) 0 := by
        simpa using (hpoly 0).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
      exact hp.congr (fun s hs ↦ hermiteUnit_eq_poly_on_Icc hs)
        (hermiteUnit_eq_poly_on_Icc ⟨le_rfl, zero_le_one⟩)
    have hright' : HasDerivWithinAt hermiteUnit 0 (Set.Ici (0 : ℝ)) 0 := by
      refine hright.mono_of_mem_nhdsWithin ?_
      refine mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds zero_lt_one)) ?_
      rintro s ⟨hs0, hs1⟩
      exact ⟨hs0, hs1.le⟩
    have hu := hleft.union hright'
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    rwa [hermiteUnitDeriv_of_nonpos le_rfl]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : hermiteUnit =ᶠ[𝓝 t] fun s ↦ 3 * s ^ 2 - 2 * s ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        exact hermiteUnit_eq_poly_on_Icc ⟨hs.1.le, hs.2.le⟩
      rw [hermiteUnitDeriv_eq_poly_on_Icc ⟨ht0.le, ht1.le⟩]
      exact (hpoly t).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt hermiteUnit 0 (Set.Icc (0 : ℝ) 1) 1 := by
        have hp : HasDerivWithinAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 (Set.Icc 0 1) 1 := by
          simpa using (hpoly 1).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
        exact hp.congr (fun s hs ↦ hermiteUnit_eq_poly_on_Icc hs)
          (hermiteUnit_eq_poly_on_Icc ⟨zero_le_one, le_rfl⟩)
      have hleft' : HasDerivWithinAt hermiteUnit 0 (Set.Iic (1 : ℝ)) 1 := by
        refine hleft.mono_of_mem_nhdsWithin ?_
        refine mem_of_superset (inter_mem_nhdsWithin (Set.Iic 1) (Ioi_mem_nhds zero_lt_one)) ?_
        rintro s ⟨hs1, hs0⟩
        exact ⟨hs0.le, hs1⟩
      have hright : HasDerivWithinAt hermiteUnit 0 (Set.Ici (1 : ℝ)) 1 :=
        (hasDerivWithinAt_const 1 _ (1 : ℝ)).congr (fun s hs ↦ hermiteUnit_of_one_le hs)
          (hermiteUnit_of_one_le le_rfl)
      have hu := hleft'.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
      rwa [hermiteUnitDeriv_of_one_le le_rfl]
    · have hev : hermiteUnit =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds ht1] with s hs
        exact hermiteUnit_of_one_le hs.le
      rw [hermiteUnitDeriv_of_one_le ht1.le]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

private theorem continuous_hermiteUnitDeriv : Continuous hermiteUnitDeriv := by
  have h0 : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iic 0) := continuousOn_const
  have h1 : ContinuousOn (fun t : ℝ ↦ 6 * t * (1 - t)) (Set.Icc 0 1) := by fun_prop
  have h2 : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 1) := continuousOn_const
  have h01 : ContinuousOn hermiteUnitDeriv (Set.Iic 0 ∪ Set.Icc 0 1) :=
    ContinuousOn.union_of_isClosed (h0.congr fun _ ht ↦ hermiteUnitDeriv_of_nonpos ht)
      (h1.congr fun _ ht ↦ hermiteUnitDeriv_eq_poly_on_Icc ht)
      isClosed_Iic isClosed_Icc
  have hall : ContinuousOn hermiteUnitDeriv ((Set.Iic 0 ∪ Set.Icc 0 1) ∪ Set.Ici 1) :=
    ContinuousOn.union_of_isClosed h01
      (h2.congr fun _ ht ↦ hermiteUnitDeriv_of_one_le ht)
      (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  rw [show (Set.Iic (0 : ℝ) ∪ Set.Icc 0 1) ∪ Set.Ici 1 = Set.univ by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_or_gt t 0 with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt t 1 with h1 | h1
      · exact Or.inl (Or.inr ⟨h.le, h1⟩)
      · exact Or.inr h1.le] at hall
  exact continuousOn_univ.mp hall

/-- Radial cutoff `radialBlend γ₁ γ₂ y` equal to `1` on `‖y‖ ≤ γ₁` and `0` on `‖y‖ ≥ γ₂`. -/
def radialBlend (γ₁ γ₂ : ℝ) (y : E3) : ℝ :=
  1 - hermiteUnit ((‖y‖ - γ₁) / (γ₂ - γ₁))

theorem radialBlend_def (γ₁ γ₂ : ℝ) (y : E3) :
    radialBlend γ₁ γ₂ y = 1 - hermiteUnit ((‖y‖ - γ₁) / (γ₂ - γ₁)) := by
  rfl

theorem radialBlend_eq_one {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) {y : E3} (hy : ‖y‖ ≤ γ₁) :
    radialBlend γ₁ γ₂ y = 1 := by
  rw [radialBlend_def, hermiteUnit_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_pos.mpr hγ).le), sub_zero]

theorem radialBlend_eq_zero {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) {y : E3} (hy : γ₂ ≤ ‖y‖) :
    radialBlend γ₁ γ₂ y = 0 := by
  rw [radialBlend_def, hermiteUnit_of_one_le
    ((one_le_div (sub_pos.mpr hγ)).mpr (by linarith)), sub_self]

theorem radialBlend_nonneg (γ₁ γ₂ : ℝ) (y : E3) : 0 ≤ radialBlend γ₁ γ₂ y := by
  rw [radialBlend_def]
  linarith [hermiteUnit_le_one ((‖y‖ - γ₁) / (γ₂ - γ₁))]

theorem radialBlend_le_one (γ₁ γ₂ : ℝ) (y : E3) : radialBlend γ₁ γ₂ y ≤ 1 := by
  rw [radialBlend_def]
  linarith [hermiteUnit_nonneg ((‖y‖ - γ₁) / (γ₂ - γ₁))]

/-- Global $C^1$ regularity of `radialBlend γ₁ γ₂` for $0 < \gamma_1 < \gamma_2$. -/
theorem differentiable_and_continuous_fderiv_radialBlend {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁)
    (hγ : γ₁ < γ₂) :
    Differentiable ℝ (radialBlend γ₁ γ₂) ∧
      Continuous (fderiv ℝ (radialBlend γ₁ γ₂)) := by
  let g' : E3 → (E3 →L[ℝ] ℝ) := fun y ↦
    (-(γ₂ - γ₁)⁻¹ * hermiteUnitDeriv ((‖y‖ - γ₁) / (γ₂ - γ₁))) •
      (‖y‖⁻¹ • innerSL ℝ y)
  have hderiv : ∀ y : E3, HasFDerivAt (radialBlend γ₁ γ₂) (g' y) y := fun y ↦ by
    by_cases hy : ‖y‖ < γ₁
    · have hev : radialBlend γ₁ γ₂ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(Metric.isOpen_ball (x := (0 : E3)) (ε := γ₁)).mem_nhds
          (_root_.mem_ball_zero_iff.mpr hy)] with z hz
        exact radialBlend_eq_one hγ (_root_.mem_ball_zero_iff.mp hz).le
      have hg' : g' y = 0 := by
        have hle : (‖y‖ - γ₁) / (γ₂ - γ₁) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (sub_pos.mpr hγ).le
        dsimp only [g']
        rw [hermiteUnitDeriv_of_nonpos hle, mul_zero, zero_smul]
      rw [hg']
      exact (hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hev
    · have hy0 : y ≠ 0 := fun h ↦ hy (by simpa [h] using hγ₁)
      have hnorm : HasFDerivAt (‖·‖ : E3 → ℝ) (‖y‖⁻¹ • innerSL ℝ y) y :=
        TauCeti.hasFDerivAt_norm_of_ne hy0
      have hlin : HasFDerivAt (fun z : E3 ↦ (‖z‖ - γ₁) / (γ₂ - γ₁))
          ((γ₂ - γ₁)⁻¹ • (‖y‖⁻¹ • innerSL ℝ y)) y := by
        simpa only [div_eq_inv_mul, mul_comm] using
          (hnorm.sub_const γ₁).const_mul (γ₂ - γ₁)⁻¹
      have hcomp := (hasDerivAt_hermiteUnit ((‖y‖ - γ₁) / (γ₂ - γ₁))).comp_hasFDerivAt y hlin
      have hsub := (hasFDerivAt_const (1 : ℝ) y).sub hcomp
      rw [zero_sub] at hsub
      rw [show g' y = -(hermiteUnitDeriv ((‖y‖ - γ₁) / (γ₂ - γ₁)) •
          ((γ₂ - γ₁)⁻¹ • (‖y‖⁻¹ • innerSL ℝ y))) by
        dsimp only [g']
        rw [smul_smul, smul_smul, smul_smul, ← neg_smul]
        congr 1
        ring]
      exact hsub
  have hdiff : Differentiable ℝ (radialBlend γ₁ γ₂) := fun y ↦ (hderiv y).differentiableAt
  have hfd_eq : fderiv ℝ (radialBlend γ₁ γ₂) = g' := funext fun y ↦ (hderiv y).fderiv
  have hg'_cont : Continuous g' := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : ‖y‖ < γ₁
    · have hev : g' =ᶠ[𝓝 y] fun _ ↦ (0 : E3 →L[ℝ] ℝ) := by
        filter_upwards [(Metric.isOpen_ball (x := (0 : E3)) (ε := γ₁)).mem_nhds
          (_root_.mem_ball_zero_iff.mpr hy)] with z hz
        have hz_lt : ‖z‖ < γ₁ := _root_.mem_ball_zero_iff.mp hz
        have hle : (‖z‖ - γ₁) / (γ₂ - γ₁) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz_lt.le) (sub_pos.mpr hγ).le
        dsimp only [g']
        rw [hermiteUnitDeriv_of_nonpos hle, mul_zero, zero_smul]
      exact continuousAt_const.congr hev.symm
    · have hy0 : y ≠ 0 := fun h ↦ hy (by simpa [h] using hγ₁)
      have hc1 : ContinuousAt (fun z : E3 ↦
          -(γ₂ - γ₁)⁻¹ * hermiteUnitDeriv ((‖z‖ - γ₁) / (γ₂ - γ₁))) y := by
        refine continuousAt_const.mul (continuous_hermiteUnitDeriv.continuousAt.comp ?_)
        exact (continuous_norm.continuousAt.sub continuousAt_const).div_const _
      have hc2 : ContinuousAt (fun z : E3 ↦ ‖z‖⁻¹ • innerSL ℝ z) y :=
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hy0)).smul
          (innerSL ℝ).continuous.continuousAt
      exact hc1.smul hc2
  rw [hfd_eq]
  exact ⟨hdiff, hg'_cont⟩

/-- The blended chart mapping `y` to `ψLift (u, y)` inside `B(0, γ₁)` and to
`ψLift (uBase, y)` outside `B(0, γ₂)`. -/
def blendMap (ψLift : E3 × E3 → E3) (uBase : E3) (γ₁ γ₂ : ℝ) (u y : E3) : E3 :=
  radialBlend γ₁ γ₂ y • ψLift (u, y) + (1 - radialBlend γ₁ γ₂ y) • ψLift (uBase, y)

theorem blendMap_def (ψLift : E3 × E3 → E3) (uBase : E3) (γ₁ γ₂ : ℝ) (u y : E3) :
    blendMap ψLift uBase γ₁ γ₂ u y =
      radialBlend γ₁ γ₂ y • ψLift (u, y) + (1 - radialBlend γ₁ γ₂ y) • ψLift (uBase, y) := by
  rfl

theorem blendMap_eq_of_norm_le {ψLift : E3 × E3 → E3} {uBase : E3} {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂)
    (u : E3) {y : E3} (hy : ‖y‖ ≤ γ₁) :
    blendMap ψLift uBase γ₁ γ₂ u y = ψLift (u, y) := by
  simp [blendMap_def, radialBlend_eq_one hγ hy]

theorem blendMap_eq_of_le_norm {ψLift : E3 × E3 → E3} {uBase : E3} {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂)
    (u : E3) {y : E3} (hy : γ₂ ≤ ‖y‖) :
    blendMap ψLift uBase γ₁ γ₂ u y = ψLift (uBase, y) := by
  simp [blendMap_def, radialBlend_eq_zero hγ hy]

theorem blendMap_base (ψLift : E3 × E3 → E3) (uBase : E3) (γ₁ γ₂ : ℝ) (y : E3) :
    blendMap ψLift uBase γ₁ γ₂ uBase y = ψLift (uBase, y) := by
  simp only [blendMap_def]
  module

/-- Exact Fréchet derivative formula for `y ↦ blendMap ψLift uBase γ₁ γ₂ u y`. -/
theorem blendMap_hasFDerivAt {ψLift : E3 × E3 → E3} {uBase : E3} {r_m γ_m γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂)
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    {u : E3} (hu : u ∈ Metric.ball uBase r_m) {y : E3} (hy : y ∈ Metric.ball (0 : E3) γ_m) :
    HasFDerivAt (blendMap ψLift uBase γ₁ γ₂ u)
      ((radialBlend γ₁ γ₂ y • fderiv ℝ (fun y' ↦ ψLift (u, y')) y +
        (1 - radialBlend γ₁ γ₂ y) • fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y) +
        (fderiv ℝ (radialBlend γ₁ γ₂) y).smulRight (ψLift (u, y) - ψLift (uBase, y))) y := by
  have hr_m : 0 < r_m := dist_nonneg.trans_lt (Metric.mem_ball.mp hu)
  have hbl := ((differentiable_and_continuous_fderiv_radialBlend hγ₁ hγ₁₂).1 y).hasFDerivAt
  have hψu : HasFDerivAt (fun y' ↦ ψLift (u, y')) (fderiv ℝ (fun y' ↦ ψLift (u, y')) y) y :=
    ((hψ_an (u, y) ⟨hu, hy⟩).comp_of_eq
      ((analyticAt_const (v := u)).prod (analyticAt_id (z := y))) rfl).differentiableAt.hasFDerivAt
  have hψs : HasFDerivAt (fun y' ↦ ψLift (uBase, y'))
      (fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y) y :=
    ((hψ_an (uBase, y) ⟨Metric.mem_ball_self hr_m, hy⟩).comp_of_eq
      ((analyticAt_const (v := uBase)).prod (analyticAt_id (z := y)))
      rfl).differentiableAt.hasFDerivAt
  have h1 := hbl.smul hψu
  have h2 := ((hasFDerivAt_const (1 : ℝ) y).sub hbl).smul hψs
  have hadd := h1.add h2
  have hfn : blendMap ψLift uBase γ₁ γ₂ u =
      (radialBlend γ₁ γ₂ • fun y' ↦ ψLift (u, y')) +
        ((fun _ : E3 ↦ (1 : ℝ)) - radialBlend γ₁ γ₂) • fun y' ↦ ψLift (uBase, y') :=
    rfl
  have hfd_eq :
      ((radialBlend γ₁ γ₂ y • fderiv ℝ (fun y' ↦ ψLift (u, y')) y +
        (1 - radialBlend γ₁ γ₂ y) • fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y) +
        (fderiv ℝ (radialBlend γ₁ γ₂) y).smulRight (ψLift (u, y) - ψLift (uBase, y))) =
      (radialBlend γ₁ γ₂ y • fderiv ℝ (fun y' ↦ ψLift (u, y')) y +
        (fderiv ℝ (radialBlend γ₁ γ₂) y).smulRight (ψLift (u, y))) +
      (((fun _ : E3 ↦ (1 : ℝ)) - radialBlend γ₁ γ₂) y •
        fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y +
        (0 - fderiv ℝ (radialBlend γ₁ γ₂) y).smulRight (ψLift (uBase, y))) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change radialBlend γ₁ γ₂ y • (fderiv ℝ (fun y' ↦ ψLift (u, y')) y v) +
        (1 - radialBlend γ₁ γ₂ y) • (fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y v) +
        (fderiv ℝ (radialBlend γ₁ γ₂) y v) • (ψLift (u, y) - ψLift (uBase, y)) =
      (radialBlend γ₁ γ₂ y • (fderiv ℝ (fun y' ↦ ψLift (u, y')) y v) +
        (fderiv ℝ (radialBlend γ₁ γ₂) y v) • ψLift (u, y)) +
      ((1 - radialBlend γ₁ γ₂ y) • (fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y v) +
        (0 - fderiv ℝ (radialBlend γ₁ γ₂) y v) • ψLift (uBase, y))
    module
  rw [hfn, hfd_eq]
  exact hadd

/-! ### Local inverse of the base chart and fixed-ball bijectivity -/

/-- Openness of the image of an open set under a real-analytic map with everywhere invertible
Fréchet derivative. -/
theorem isOpen_image_of_analytic {f : E3 → E3} {U : Set E3} (hUo : IsOpen U)
    (hf : AnalyticOnNhd ℝ f U) (hinv : ∀ y ∈ U, (fderiv ℝ f y).IsInvertible) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨L, hL⟩ := hinv y hy
  obtain ⟨Θ, hΘ_coe, hy_src, hΘ_sub, -, -⟩ :=
    (hf y hy).exists_openPartialHomeomorph hL.symm (hUo.mem_nhds hy)
  have hΘ_y : Θ y = f y := congrFun hΘ_coe y
  have htgt : Θ.target ∈ 𝓝 (f y) := by
    rw [← hΘ_y]
    exact Θ.open_target.mem_nhds (Θ.map_source hy_src)
  refine mem_of_superset htgt fun z hz ↦ ⟨Θ.symm z, hΘ_sub (Θ.map_target hz), ?_⟩
  simpa [hΘ_coe] using Θ.right_inv hz

private theorem exists_c1_inverse_on_image {f : E3 → E3} {U : Set E3} (hUo : IsOpen U)
    (hf : AnalyticOnNhd ℝ f U) (hinj : Set.InjOn f U)
    (hinv : ∀ y ∈ U, (fderiv ℝ f y).IsInvertible) :
    ∃ g : E3 → E3,
      IsOpen (f '' U) ∧
      (∀ y ∈ U, g (f y) = y) ∧
      (∀ z ∈ f '' U, f (g z) = z) ∧
      DifferentiableOn ℝ g (f '' U) ∧
      ContinuousOn (fderiv ℝ g) (f '' U) ∧
      ∀ y ∈ U, fderiv ℝ g (f y) ∘L fderiv ℝ f y = ContinuousLinearMap.id ℝ E3 := by
  classical
  let g : E3 → E3 := fun z ↦ if hz : z ∈ f '' U then Classical.choose hz else 0
  have hV_open : IsOpen (f '' U) := isOpen_image_of_analytic hUo hf hinv
  have hgf : ∀ y ∈ U, g (f y) = y := fun y hy ↦ by
    have hz : f y ∈ f '' U := ⟨y, hy, rfl⟩
    simp only [g, hz, ↓reduceDIte]
    exact hinj (Classical.choose_spec hz).1 hy (Classical.choose_spec hz).2
  have hfg : ∀ z ∈ f '' U, f (g z) = z := fun z hz ↦ by
    simp only [g, hz, ↓reduceDIte]
    exact (Classical.choose_spec hz).2
  have hdiff_pt : ∀ y ∈ U,
      ∃ Θ : OpenPartialHomeomorph E3 E3,
        f y ∈ Θ.target ∧ Θ.target ⊆ f '' U ∧
        AnalyticAt ℝ Θ.symm (f y) ∧
        Set.EqOn g Θ.symm Θ.target := by
    intro y hy
    obtain ⟨L, hL⟩ := hinv y hy
    obtain ⟨Θ, hΘ_coe, hy_src, hΘ_sub, -, han⟩ :=
      (hf y hy).exists_openPartialHomeomorph hL.symm (hUo.mem_nhds hy)
    have hΘ_y : Θ y = f y := congrFun hΘ_coe y
    have hy_tgt : f y ∈ Θ.target := hΘ_y ▸ Θ.map_source hy_src
    refine ⟨Θ, hy_tgt, ?_, han (f y) hy_tgt, ?_⟩
    · rintro z hz
      exact ⟨Θ.symm z, hΘ_sub (Θ.map_target hz), by simpa [hΘ_coe] using Θ.right_inv hz⟩
    · intro z hz
      have hsymm_U : Θ.symm z ∈ U := hΘ_sub (Θ.map_target hz)
      have hfz : f (Θ.symm z) = z := by simpa [hΘ_coe] using Θ.right_inv hz
      simpa [hfz] using hgf (Θ.symm z) hsymm_U
  have hg_diff : DifferentiableOn ℝ g (f '' U) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Θ, hy_tgt, -, han, heq⟩ := hdiff_pt y hy
    have hnh : Θ.target ∈ 𝓝 (f y) := Θ.open_target.mem_nhds hy_tgt
    exact (han.differentiableAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Θ.target, hnh, heq⟩)).differentiableWithinAt
  have hg_fderiv_cont : ContinuousOn (fderiv ℝ g) (f '' U) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Θ, hy_tgt, -, han, heq⟩ := hdiff_pt y hy
    have hnh : Θ.target ∈ 𝓝 (f y) := Θ.open_target.mem_nhds hy_tgt
    have hfderiv_eq : fderiv ℝ g =ᶠ[𝓝 (f y)] fderiv ℝ Θ.symm :=
      Filter.EventuallyEq.fderiv (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Θ.target, hnh, heq⟩)
    exact (han.fderiv.continuousAt.congr hfderiv_eq.symm).continuousWithinAt
  have hcomp_id : ∀ y ∈ U, fderiv ℝ g (f y) ∘L fderiv ℝ f y = ContinuousLinearMap.id ℝ E3 := by
    intro y hy
    have hd_f : HasFDerivAt f (fderiv ℝ f y) y := (hf y hy).differentiableAt.hasFDerivAt
    have hd_g : HasFDerivAt g (fderiv ℝ g (f y)) (f y) :=
      (hg_diff.differentiableAt (hV_open.mem_nhds ⟨y, hy, rfl⟩)).hasFDerivAt
    have hev : (g ∘ f) =ᶠ[𝓝 y] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hy, hgf⟩
    exact ((hd_g.comp y hd_f).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id y)
  exact ⟨g, hV_open, hgf, hfg, hg_diff, hg_fderiv_cont, hcomp_id⟩

/-- Near $u_*$, `blendMap ψLift uBase γ₁ γ₂ u` maps `B(0, γ₃)` bijectively onto
`ψLift(uBase, ·) '' B(0, γ₃)` with positive Jacobian determinant and sends the annulus
`B(0, γ₃) \ B(0, γ₁)` onto `ψLift(uBase, B(0, γ₃)) \ ψLift(u, B(0, γ₁))`. -/
theorem exists_blend_ball_bijection
    {ψLift : E3 × E3 → E3} {uBase : E3} {r_m γ_m γ₁ γ₂ γ₃ : ℝ}
    (hr_m : 0 < r_m) (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ < γ₂) (hγ₂₃ : γ₂ < γ₃) (hγ₃m : γ₃ < γ_m)
    (hψ_an : AnalyticOnNhd ℝ ψLift (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m))
    (hψ_inj : Set.InjOn (fun y ↦ ψLift (uBase, y)) (Metric.ball 0 γ_m))
    (hψ_det : ∀ y ∈ Metric.ball (0 : E3) γ_m,
      (fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y).IsInvertible ∧
      0 < (fderiv ℝ (fun y' ↦ ψLift (uBase, y')) y).toLinearMap.det) :
    ∃ r₁ > 0, r₁ ≤ r_m ∧
      ∀ u ∈ Metric.ball uBase r₁,
        Set.InjOn (blendMap ψLift uBase γ₁ γ₂ u) (Metric.ball 0 γ₃) ∧
        blendMap ψLift uBase γ₁ γ₂ u '' Metric.ball 0 γ₃ =
          (fun y ↦ ψLift (uBase, y)) '' Metric.ball 0 γ₃ ∧
        blendMap ψLift uBase γ₁ γ₂ u '' (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁) =
          (fun y ↦ ψLift (uBase, y)) '' Metric.ball 0 γ₃ \
            (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁ ∧
        ∀ y ∈ Metric.closedBall (0 : E3) γ₃,
          0 < (fderiv ℝ (blendMap ψLift uBase γ₁ γ₂ u) y).toLinearMap.det := by
  let ψStar : E3 → E3 := fun y ↦ ψLift (uBase, y)
  have hψStar_an : AnalyticOnNhd ℝ ψStar (Metric.ball 0 γ_m) := fun y hy ↦
    (hψ_an (uBase, y) ⟨Metric.mem_ball_self hr_m, hy⟩).comp_of_eq
      ((analyticAt_const (v := uBase)).prod (analyticAt_id (z := y))) rfl
  obtain ⟨ψInv, hV_open, hgf, hfg, hψInv_diff, hψInv_fderiv_cont, hcomp_id⟩ :=
    exists_c1_inverse_on_image Metric.isOpen_ball hψStar_an hψ_inj fun y hy ↦ (hψ_det y hy).1
  have hψ_fderiv_cont : ContinuousOn (fun uy : E3 × E3 ↦ fderiv ℝ (fun y' ↦ ψLift (uy.1, y')) uy.2)
      (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m) := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    have hcd : ContDiffAt ℝ ω (fun uy : E3 × E3 ↦ fderiv ℝ (fun y' ↦ ψLift (uy.1, y')) uy.2)
        (u, y) := by
      refine ContDiffAt.fderiv (n := ω) (f := fun uy : E3 × E3 ↦ fun y' : E3 ↦ ψLift (uy.1, y'))
        ?_ contDiffAt_snd (by simp)
      exact ((hψ_an (u, y) ⟨hu, hy⟩).contDiffAt (n := ω)).comp ((u, y), y)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact hcd.continuousAt.continuousWithinAt
  have hK_comp : IsCompact (Metric.closedBall (0 : E3) γ₃) := isCompact_closedBall 0 γ₃
  have hK_sub : Metric.closedBall (0 : E3) γ₃ ⊆ Metric.ball (0 : E3) γ_m :=
    Metric.closedBall_subset_ball hγ₃m
  have hT_cont : ContinuousOn (fun uy : E3 × E3 ↦ blendMap ψLift uBase γ₁ γ₂ uy.1 uy.2)
      (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m) := by
    have hbl_c : Continuous (fun uy : E3 × E3 ↦ radialBlend γ₁ γ₂ uy.2) :=
      (differentiable_and_continuous_fderiv_radialBlend hγ₁ hγ₁₂).1.continuous.comp continuous_snd
    have hψs_c : ContinuousOn (fun uy : E3 × E3 ↦ ψStar uy.2)
        (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m) :=
      hψStar_an.continuousOn.comp continuous_snd.continuousOn fun uy huy ↦ huy.2
    exact (hbl_c.continuousOn.smul hψ_an.continuousOn).add
      ((continuousOn_const.sub hbl_c.continuousOn).smul hψs_c)
  have hDT_cont : ContinuousOn
      (fun uy : E3 × E3 ↦ fderiv ℝ (blendMap ψLift uBase γ₁ γ₂ uy.1) uy.2)
      (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m) := by
    have hbl_c : Continuous (fun uy : E3 × E3 ↦ radialBlend γ₁ γ₂ uy.2) :=
      (differentiable_and_continuous_fderiv_radialBlend hγ₁ hγ₁₂).1.continuous.comp continuous_snd
    have hdbl_c : Continuous (fun uy : E3 × E3 ↦ fderiv ℝ (radialBlend γ₁ γ₂) uy.2) :=
      (differentiable_and_continuous_fderiv_radialBlend hγ₁ hγ₁₂).2.comp continuous_snd
    have hψs_c : ContinuousOn (fun uy : E3 × E3 ↦ ψStar uy.2)
        (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m) :=
      hψStar_an.continuousOn.comp continuous_snd.continuousOn fun uy huy ↦ huy.2
    have hDψs_c : ContinuousOn (fun uy : E3 × E3 ↦ fderiv ℝ ψStar uy.2)
        (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m) :=
      hψStar_an.fderiv.continuousOn.comp continuous_snd.continuousOn fun uy huy ↦ huy.2
    have heq : Set.EqOn (fun uy : E3 × E3 ↦ fderiv ℝ (blendMap ψLift uBase γ₁ γ₂ uy.1) uy.2)
        (fun uy : E3 × E3 ↦
          (radialBlend γ₁ γ₂ uy.2 • fderiv ℝ (fun y' ↦ ψLift (uy.1, y')) uy.2 +
            (1 - radialBlend γ₁ γ₂ uy.2) • fderiv ℝ ψStar uy.2) +
          (fderiv ℝ (radialBlend γ₁ γ₂) uy.2).smulRight (ψLift (uy.1, uy.2) - ψStar uy.2))
        (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m) :=
      fun uy huy ↦ (blendMap_hasFDerivAt hγ₁ hγ₁₂ hψ_an huy.1 huy.2).fderiv
    refine ContinuousOn.congr ?_ heq
    have hsmulR : Continuous (fun p : (E3 →L[ℝ] ℝ) × E3 ↦ p.1.smulRight p.2) :=
      ((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp continuous_fst).clm_apply
        continuous_snd
    exact ((hbl_c.continuousOn.smul hψ_fderiv_cont).add
      ((continuousOn_const.sub hbl_c.continuousOn).smul hDψs_c)).add
      (hsmulR.continuousOn.comp (hdbl_c.continuousOn.prodMk (hψ_an.continuousOn.sub hψs_c))
        (fun _ _ ↦ Set.mem_univ _))
  let S : Set (E3 × E3) :=
    (Metric.ball uBase r_m ×ˢ Metric.ball 0 γ_m) ∩
    (fun uy : E3 × E3 ↦ blendMap ψLift uBase γ₁ γ₂ uy.1 uy.2) ⁻¹'
      (ψStar '' Metric.ball 0 γ_m)
  have hSo : IsOpen S :=
    ContinuousOn.isOpen_inter_preimage hT_cont (Metric.isOpen_ball.prod Metric.isOpen_ball) hV_open
  let errNorm : E3 × E3 → ℝ := fun uy ↦
    ‖fderiv ℝ ψInv (blendMap ψLift uBase γ₁ γ₂ uy.1 uy.2) ∘L
        fderiv ℝ (blendMap ψLift uBase γ₁ γ₂ uy.1) uy.2 -
      ContinuousLinearMap.id ℝ E3‖
  let gapNorm : E3 × E3 → ℝ := fun uy ↦
    ‖ψInv (blendMap ψLift uBase γ₁ γ₂ uy.1 uy.2) - uy.2‖
  let detFn : E3 × E3 → ℝ := fun uy ↦
    (fderiv ℝ (blendMap ψLift uBase γ₁ γ₂ uy.1) uy.2).toLinearMap.det
  have herr_cont : ContinuousOn errNorm S :=
    ((ContinuousOn.clm_comp
      (hψInv_fderiv_cont.comp (hT_cont.mono Set.inter_subset_left) fun _ h ↦ h.2)
      (hDT_cont.mono Set.inter_subset_left)).sub continuousOn_const).norm
  have hgap_cont : ContinuousOn gapNorm S :=
    ((hψInv_diff.continuousOn.comp (hT_cont.mono Set.inter_subset_left) fun _ h ↦ h.2).sub
      continuous_snd.continuousOn).norm
  have hdet_cont : ContinuousOn detFn S :=
    ContinuousLinearMap.continuous_det.continuousOn.comp (hDT_cont.mono Set.inter_subset_left)
      (fun _ _ ↦ Set.mem_univ _)
  let U : Set (E3 × E3) :=
    (S ∩ errNorm ⁻¹' Set.Iio (1 / 2)) ∩
      ((S ∩ gapNorm ⁻¹' Set.Iio (γ₃ - γ₂)) ∩ (S ∩ detFn ⁻¹' Set.Ioi 0))
  have hUo : IsOpen U :=
    (ContinuousOn.isOpen_inter_preimage herr_cont hSo isOpen_Iio).inter
      ((ContinuousOn.isOpen_inter_preimage hgap_cont hSo isOpen_Iio).inter
        (ContinuousOn.isOpen_inter_preimage hdet_cont hSo isOpen_Ioi))
  have hsubU : ({uBase} ×ˢ Metric.closedBall (0 : E3) γ₃) ⊆ U := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    have hu' : u = uBase := Set.mem_singleton_iff.mp hu
    rw [hu']
    have hy_m : y ∈ Metric.ball (0 : E3) γ_m := hK_sub hy
    have hmemS : (uBase, y) ∈ S := by
      refine ⟨⟨Metric.mem_ball_self hr_m, hy_m⟩, ?_⟩
      rw [Set.mem_preimage, blendMap_base]
      exact ⟨y, hy_m, rfl⟩
    have heq_fderiv : fderiv ℝ (blendMap ψLift uBase γ₁ γ₂ uBase) y = fderiv ℝ ψStar y :=
      Filter.EventuallyEq.fderiv_eq (Filter.Eventually.of_forall (blendMap_base ψLift uBase γ₁ γ₂))
    have herr0 : errNorm (uBase, y) < 1 / 2 := by
      have hcomp0 : fderiv ℝ ψInv (blendMap ψLift uBase γ₁ γ₂ uBase y) ∘L
          fderiv ℝ (blendMap ψLift uBase γ₁ γ₂ uBase) y = ContinuousLinearMap.id ℝ E3 := by
        rw [blendMap_base, heq_fderiv]
        exact hcomp_id y hy_m
      simp only [errNorm, hcomp0, sub_self, norm_zero]
      norm_num
    have hgap0 : gapNorm (uBase, y) < γ₃ - γ₂ := by
      dsimp only [gapNorm]
      rw [blendMap_base, show ψLift (uBase, y) = ψStar y from rfl, hgf y hy_m, sub_self, norm_zero]
      exact sub_pos.mpr hγ₂₃
    have hdet0 : 0 < detFn (uBase, y) := by
      simpa only [detFn, heq_fderiv] using (hψ_det y hy_m).2
    exact ⟨⟨hmemS, herr0⟩, ⟨hmemS, hgap0⟩, ⟨hmemS, hdet0⟩⟩
  obtain ⟨V₁, V₂, hV₁o, -, huV₁, hKV₂, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hK_comp hUo hsubU
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hV₁o.mem_nhds (huV₁ rfl))
  refine ⟨min r₁ r_m, lt_min hr₁_pos hr_m, min_le_right _ _, fun u hu ↦ ?_⟩
  have huV₁' : u ∈ V₁ := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hu)
  have hu_all : ∀ y ∈ Metric.closedBall (0 : E3) γ₃, (u, y) ∈ U :=
    fun y hy ↦ hprod (Set.mk_mem_prod huV₁' (hKV₂ hy))
  have hu_rm : u ∈ Metric.ball uBase r_m :=
    Metric.ball_subset_ball (min_le_right _ _) hu
  let R_u : E3 → E3 := fun y ↦ if ‖y‖ < γ₃ then ψInv (blendMap ψLift uBase γ₁ γ₂ u y) else y
  let H_u : E3 → E3 := fun y ↦ R_u y - y
  have hR_eq_out : ∀ y : E3, γ₂ ≤ ‖y‖ → R_u y = y := fun y hy ↦ by
    dsimp only [R_u]
    split_ifs with hy3
    · have hy_cb : y ∈ Metric.closedBall (0 : E3) γ₃ := by simpa using hy3.le
      rw [blendMap_eq_of_le_norm hγ₁₂ u hy]
      exact hgf y (hK_sub hy_cb)
    · rfl
  have hR_diff : Differentiable ℝ H_u ∧ ∀ y : E3, ‖fderiv ℝ H_u y‖ ≤ 1 / 2 := by
    have hpart : ∀ y : E3, DifferentiableAt ℝ H_u y ∧ ‖fderiv ℝ H_u y‖ ≤ 1 / 2 := fun y ↦ by
      by_cases hy3 : ‖y‖ < γ₃
      · have hy_cb : y ∈ Metric.closedBall (0 : E3) γ₃ := by simpa using hy3.le
        have hy_m : y ∈ Metric.ball (0 : E3) γ_m := hK_sub hy_cb
        obtain ⟨⟨⟨-, huV⟩, herr⟩, -⟩ := hu_all y hy_cb
        have hev : H_u =ᶠ[𝓝 y] fun y' ↦ ψInv (blendMap ψLift uBase γ₁ γ₂ u y') - y' := by
          filter_upwards [(Metric.isOpen_ball (x := (0 : E3)) (ε := γ₃)).mem_nhds
            (_root_.mem_ball_zero_iff.mpr hy3)] with z hz
          have hz3 : ‖z‖ < γ₃ := _root_.mem_ball_zero_iff.mp hz
          simp [H_u, R_u, hz3]
        have hd_T : HasFDerivAt (blendMap ψLift uBase γ₁ γ₂ u)
            (fderiv ℝ (blendMap ψLift uBase γ₁ γ₂ u) y) y :=
          (blendMap_hasFDerivAt hγ₁ hγ₁₂ hψ_an hu_rm hy_m).fderiv ▸
            blendMap_hasFDerivAt hγ₁ hγ₁₂ hψ_an hu_rm hy_m
        have hd_inv : HasFDerivAt ψInv (fderiv ℝ ψInv (blendMap ψLift uBase γ₁ γ₂ u y))
            (blendMap ψLift uBase γ₁ γ₂ u y) :=
          (hψInv_diff.differentiableAt (hV_open.mem_nhds huV)).hasFDerivAt
        have hd_H := ((hd_inv.comp y hd_T).sub (hasFDerivAt_id y)).congr_of_eventuallyEq hev
        refine ⟨hd_H.differentiableAt, ?_⟩
        rw [hd_H.fderiv]
        exact herr.le
      · have hy2 : γ₂ < ‖y‖ := hγ₂₃.trans_le (not_lt.mp hy3)
        have hev : H_u =ᶠ[𝓝 y] fun _ ↦ (0 : E3) := by
          filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds hy2] with z hz
          simp [H_u, hR_eq_out z hz.le]
        have hd_H := (hasFDerivAt_const (𝕜 := ℝ) (0 : E3) y).congr_of_eventuallyEq hev
        refine ⟨hd_H.differentiableAt, ?_⟩
        rw [hd_H.fderiv, norm_zero]
        norm_num
    exact ⟨fun y ↦ (hpart y).1, fun y ↦ (hpart y).2⟩
  have hH_lip : ∀ y₁ y₂ : E3, ‖H_u y₁ - H_u y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := fun y₁ y₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hR_diff.1 x)
      (fun x _ ↦ hR_diff.2 x) (Set.mem_univ y₂) (Set.mem_univ y₁)
  have hR_bij : Function.Bijective R_u := by
    constructor
    · intro y₁ y₂ heq
      have hsub : y₁ - y₂ = -(H_u y₁ - H_u y₂) := by
        dsimp only [H_u] at *; rw [heq]; abel
      have hle : ‖y₁ - y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
        calc ‖y₁ - y₂‖ = ‖H_u y₁ - H_u y₂‖ := by rw [hsub, norm_neg]
          _ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := hH_lip y₁ y₂
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y₁ - y₂)]))
    · intro z
      let G : E3 → E3 := fun y ↦ z - H_u y
      have hcontr : ContractingWith (1 / 2 : ℝ≥0) G :=
        ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [dist_eq_norm, dist_eq_norm, show G x - G y = -(H_u x - H_u y) by dsimp [G]; abel,
            norm_neg]
          simpa using hH_lip x y⟩
      obtain ⟨y, hy_fix, -⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
      refine ⟨y, ?_⟩
      have hfix : z - (R_u y - y) = y := hy_fix
      rw [sub_eq_iff_eq_add.mp hfix, add_sub_cancel]
  have hR_ball : R_u '' Metric.ball 0 γ₃ = Metric.ball 0 γ₃ := by
    ext z
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨y, hy3, rfl⟩
      by_cases hy2 : γ₂ ≤ ‖y‖
      · rwa [hR_eq_out y hy2]
      · have hy_cb : y ∈ Metric.closedBall (0 : E3) γ₃ := by simpa using hy3.le
        have hRu_val : R_u y = y + H_u y := by dsimp [H_u]; abel
        have hH_lt : ‖H_u y‖ < γ₃ - γ₂ := by
          simpa [H_u, R_u, hy3, gapNorm] using (hu_all y hy_cb).2.1.2
        calc ‖R_u y‖ = ‖y + H_u y‖ := by rw [hRu_val]
          _ ≤ ‖y‖ + ‖H_u y‖ := norm_add_le _ _
          _ < γ₂ + (γ₃ - γ₂) := add_lt_add (not_le.mp hy2) hH_lt
          _ = γ₃ := by ring
    · intro hz
      obtain ⟨y, hy_eq⟩ := hR_bij.2 z
      refine ⟨y, ?_, hy_eq⟩
      by_contra hy_nlt
      rw [hR_eq_out y (hγ₂₃.le.trans (not_lt.mp hy_nlt))] at hy_eq
      rw [← hy_eq] at hz
      exact hy_nlt hz
  have hT_eq_ψR : ∀ y ∈ Metric.ball (0 : E3) γ₃,
      blendMap ψLift uBase γ₁ γ₂ u y = ψStar (R_u y) := fun y hy ↦ by
    have hy3 : ‖y‖ < γ₃ := by simpa using hy
    have hy_cb : y ∈ Metric.closedBall (0 : E3) γ₃ := by simpa using hy3.le
    simp only [R_u, hy3, ↓reduceIte]
    exact (hfg _ (hu_all y hy_cb).1.1.2).symm
  have hT_inj : Set.InjOn (blendMap ψLift uBase γ₁ γ₂ u) (Metric.ball 0 γ₃) := by
    intro y₁ hy₁ y₂ hy₂ heq
    rw [hT_eq_ψR y₁ hy₁, hT_eq_ψR y₂ hy₂] at heq
    have hR1 : R_u y₁ ∈ Metric.ball (0 : E3) γ_m :=
      Metric.ball_subset_ball hγ₃m.le (hR_ball ▸ ⟨y₁, hy₁, rfl⟩)
    have hR2 : R_u y₂ ∈ Metric.ball (0 : E3) γ_m :=
      Metric.ball_subset_ball hγ₃m.le (hR_ball ▸ ⟨y₂, hy₂, rfl⟩)
    exact hR_bij.1 (hψ_inj hR1 hR2 heq)
  have hT_img : blendMap ψLift uBase γ₁ γ₂ u '' Metric.ball 0 γ₃ =
      ψStar '' Metric.ball 0 γ₃ := by
    calc blendMap ψLift uBase γ₁ γ₂ u '' Metric.ball 0 γ₃
        = (ψStar ∘ R_u) '' Metric.ball 0 γ₃ :=
          Set.image_congr fun y hy ↦ hT_eq_ψR y hy
      _ = ψStar '' (R_u '' Metric.ball 0 γ₃) := Set.image_comp ψStar R_u _
      _ = ψStar '' Metric.ball 0 γ₃ := by rw [hR_ball]
  have hT_diff : blendMap ψLift uBase γ₁ γ₂ u '' (Metric.ball 0 γ₃ \ Metric.ball 0 γ₁) =
      ψStar '' Metric.ball 0 γ₃ \ (fun y ↦ ψLift (u, y)) '' Metric.ball 0 γ₁ := by
    have hB13 : Metric.ball (0 : E3) γ₁ ⊆ Metric.ball (0 : E3) γ₃ :=
      Metric.ball_subset_ball (hγ₁₂.trans hγ₂₃).le
    rw [Set.InjOn.image_sdiff hT_inj, Set.inter_eq_self_of_subset_right hB13, hT_img]
    congr 1
    exact Set.image_congr fun y hy ↦ blendMap_eq_of_norm_le hγ₁₂ u
      (le_of_lt (by simpa using hy))
  exact ⟨hT_inj, hT_img, hT_diff, fun y hy ↦ (hu_all y hy).2.2.2⟩

end Papers.arxiv_1412_0598

end
