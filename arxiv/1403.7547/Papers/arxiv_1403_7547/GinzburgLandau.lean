module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1403_7547.ScaleInvariance
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Ginzburg–Landau Equation, Symmetries, and Similarity Variables (`arXiv:1403.7547`)

This module formalizes the complex Ginzburg–Landau framework of Sections 1, 2, 3.1, and 5.3 of
Van Tien Nguyen, *"Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time"* (`arXiv:1403.7547`, `Num14.tex`):

1. **Classical Dirichlet solutions and real-imaginary system** (`\eqref{equ:GL}`, Section 1 lines
   60–67, and `\eqref{equ:sysGL1}`, Section 3.1 lines 193–203): exact two-way equivalence between
   the complex equation $u_t = (1 + i\gamma) u_{xx} + (1 + i\delta) |u|^{p - 1} u$ and the
   coupled real-imaginary system for $u = v + i w$.
2. **Parabolic dilation and phase-rotation invariance** (`\eqref{equ:ScaPro}`, lines 80–84, and
   `Remark 1`, lines 164–166): invariance under
   $u_\lambda(\xi, \tau) = \lambda^{\frac{2}{p - 1}} u(\lambda \xi, \lambda^2 \tau)$ and
   $u \mapsto e^{i\theta} u$.
3. **Masmoudi–Zaag complex similarity transformation and blow-up profile** (`\eqref{equ:tranGL}`,
   line 154, and `\eqref{equ:funcfpGL}`, lines 148–163):
   $w_{a, T}(y, s) = (T - t)^{\frac{1 + i\delta}{p - 1}} u(x, t)$ solves
   $$\partial_s w = (1 + i\gamma) \partial_{yy} w - \frac{1}{2} y \partial_y w -
     \frac{1 + i\delta}{p - 1} w + (1 + i\delta) |w|^{p - 1} w.$$

## Main declarations

* `Papers.«arxiv-1403.7547».IsClassicalGinzburgLandauSolution`,
  `Papers.«arxiv-1403.7547».IsClassicalGinzburgLandauRealSystem`: `\eqref{equ:GL}` and
  `\eqref{equ:sysGL1}`.
* `Papers.«arxiv-1403.7547».IsClassicalGinzburgLandauSolution.parabolicRescale`: parabolic scale
  invariance `\eqref{equ:ScaPro}`.
* `Papers.«arxiv-1403.7547».IsClassicalGinzburgLandauSolution.phaseRotate`: phase-rotation
  invariance (`Remark 1`, line 164).
* `Papers.«arxiv-1403.7547».isClassicalGinzburgLandauSolution_iff_realSystem`: exact equivalence
  between `\eqref{equ:GL}` and `\eqref{equ:sysGL1}`.
* `Papers.«arxiv-1403.7547».glSimilarityTransform`,
  `Papers.«arxiv-1403.7547».glSimilarityTransform_pde`,
  `Papers.«arxiv-1403.7547».glProfileCoeff`,
  `Papers.«arxiv-1403.7547».glAsymptoticProfile`: similarity transformation `\eqref{equ:tranGL}`
  and profile `\eqref{equ:funcfpGL}`.

## Source correspondence

* `Num14.tex`:
  * Section 1, `\label{equ:GL}`, `\label{equ:ScaPro}` (lines 60–84).
  * Section 2, `\label{equ:tranGL}`, line 154, `\label{equ:funcfpGL}`, `Remark 1` (lines 147–166).
  * Section 3.1, `\label{equ:sysGL1}` (lines 193–203).

## Formalization notes

None in Sections 1–2 for the complex Ginzburg–Landau equation.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Complex Filter Real Set Topology
open scoped ContDiff

/-! ### 3. Complex Ginzburg–Landau Equation (`\eqref{equ:GL}`, Remark 1, `\eqref{equ:tranGL}`) -/

section GinzburgLandau

/-- Classical Dirichlet initial-boundary value solution of the 1D complex Ginzburg–Landau equation
(`\eqref{equ:GL}`, Section 1 lines 60–67):
$\partial_t u = (1 + i \gamma) \partial_{xx} u + (1 + i \delta) \|u\|^{p - 1} u$ on
$[L_-, L_+] \times [0, T)$. -/
def IsClassicalGinzburgLandauSolution (L_min L_max T p γ δ : ℝ)
    (u₀ : ℝ → ℂ) (u : ℝ → ℝ → ℂ) : Prop :=
  L_min < L_max ∧ 0 < T ∧
    ContinuousOn (Function.uncurry u) (Icc L_min L_max ×ˢ Ico 0 T) ∧
    (∀ x ∈ Icc L_min L_max, u x 0 = u₀ x) ∧
    (∀ t ∈ Ico 0 T, u L_min t = 0 ∧ u L_max t = 0) ∧
    ∀ x ∈ Ioo L_min L_max, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
      deriv (fun s ↦ u x s) t =
        (1 + Complex.I * (γ : ℂ)) * deriv (deriv (fun y ↦ u y t)) x +
          (1 + Complex.I * (δ : ℂ)) * ((‖u x t‖ ^ (p - 1) : ℝ) : ℂ) * u x t

theorem isClassicalGinzburgLandauSolution_def (L_min L_max T p γ δ : ℝ)
    (u₀ : ℝ → ℂ) (u : ℝ → ℝ → ℂ) :
    IsClassicalGinzburgLandauSolution L_min L_max T p γ δ u₀ u =
      (L_min < L_max ∧ 0 < T ∧
        ContinuousOn (Function.uncurry u) (Icc L_min L_max ×ˢ Ico 0 T) ∧
        (∀ x ∈ Icc L_min L_max, u x 0 = u₀ x) ∧
        (∀ t ∈ Ico 0 T, u L_min t = 0 ∧ u L_max t = 0) ∧
        ∀ x ∈ Ioo L_min L_max, ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
          deriv (fun s ↦ u x s) t =
            (1 + Complex.I * (γ : ℂ)) * deriv (deriv (fun y ↦ u y t)) x +
              (1 + Complex.I * (δ : ℂ)) * ((‖u x t‖ ^ (p - 1) : ℝ) : ℂ) * u x t) := rfl

@[simp, grind =]
theorem isClassicalGinzburgLandauSolution_iff {L_min L_max T p γ δ : ℝ}
    {u₀ : ℝ → ℂ} {u : ℝ → ℝ → ℂ} :
    IsClassicalGinzburgLandauSolution L_min L_max T p γ δ u₀ u ↔
      L_min < L_max ∧ 0 < T ∧
        ContinuousOn (Function.uncurry u) (Icc L_min L_max ×ˢ Ico 0 T) ∧
        (∀ x ∈ Icc L_min L_max, u x 0 = u₀ x) ∧
        (∀ t ∈ Ico 0 T, u L_min t = 0 ∧ u L_max t = 0) ∧
        ∀ x ∈ Ioo L_min L_max, ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
          deriv (fun s ↦ u x s) t =
            (1 + Complex.I * (γ : ℂ)) * deriv (deriv (fun y ↦ u y t)) x +
              (1 + Complex.I * (δ : ℂ)) * ((‖u x t‖ ^ (p - 1) : ℝ) : ℂ) * u x t := Iff.rfl

/-- Real-imaginary coupled system (`\eqref{equ:sysGL1}`, Section 3.1 lines 195–202) for
$u = v + i w$ on $[L_-, L_+] \times [0, T)$. -/
def IsClassicalGinzburgLandauRealSystem (L_min L_max T p γ δ : ℝ)
    (v₀ w₀ : ℝ → ℝ) (v w : ℝ → ℝ → ℝ) : Prop :=
  L_min < L_max ∧ 0 < T ∧
    ContinuousOn (Function.uncurry v) (Icc L_min L_max ×ˢ Ico 0 T) ∧
    ContinuousOn (Function.uncurry w) (Icc L_min L_max ×ˢ Ico 0 T) ∧
    (∀ x ∈ Icc L_min L_max, v x 0 = v₀ x ∧ w x 0 = w₀ x) ∧
    (∀ t ∈ Ico 0 T, (v L_min t = 0 ∧ v L_max t = 0) ∧ (w L_min t = 0 ∧ w L_max t = 0)) ∧
    ∀ x ∈ Ioo L_min L_max, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      DifferentiableAt ℝ (fun s ↦ w x s) t ∧
      ContDiffAt ℝ 2 (fun y ↦ v y t) x ∧
      ContDiffAt ℝ 2 (fun y ↦ w y t) x ∧
      deriv (fun s ↦ v x s) t =
        deriv (deriv (fun y ↦ v y t)) x - γ * deriv (deriv (fun y ↦ w y t)) x +
          (v x t ^ 2 + w x t ^ 2) ^ ((p - 1) / 2) * (v x t - δ * w x t) ∧
      deriv (fun s ↦ w x s) t =
        γ * deriv (deriv (fun y ↦ v y t)) x + deriv (deriv (fun y ↦ w y t)) x +
          (v x t ^ 2 + w x t ^ 2) ^ ((p - 1) / 2) * (δ * v x t + w x t)

theorem isClassicalGinzburgLandauRealSystem_def (L_min L_max T p γ δ : ℝ)
    (v₀ w₀ : ℝ → ℝ) (v w : ℝ → ℝ → ℝ) :
    IsClassicalGinzburgLandauRealSystem L_min L_max T p γ δ v₀ w₀ v w =
      (L_min < L_max ∧ 0 < T ∧
        ContinuousOn (Function.uncurry v) (Icc L_min L_max ×ˢ Ico 0 T) ∧
        ContinuousOn (Function.uncurry w) (Icc L_min L_max ×ˢ Ico 0 T) ∧
        (∀ x ∈ Icc L_min L_max, v x 0 = v₀ x ∧ w x 0 = w₀ x) ∧
        (∀ t ∈ Ico 0 T, (v L_min t = 0 ∧ v L_max t = 0) ∧ (w L_min t = 0 ∧ w L_max t = 0)) ∧
        ∀ x ∈ Ioo L_min L_max, ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ (fun s ↦ v x s) t ∧
          DifferentiableAt ℝ (fun s ↦ w x s) t ∧
          ContDiffAt ℝ 2 (fun y ↦ v y t) x ∧
          ContDiffAt ℝ 2 (fun y ↦ w y t) x ∧
          deriv (fun s ↦ v x s) t =
            deriv (deriv (fun y ↦ v y t)) x - γ * deriv (deriv (fun y ↦ w y t)) x +
              (v x t ^ 2 + w x t ^ 2) ^ ((p - 1) / 2) * (v x t - δ * w x t) ∧
          deriv (fun s ↦ w x s) t =
            γ * deriv (deriv (fun y ↦ v y t)) x + deriv (deriv (fun y ↦ w y t)) x +
              (v x t ^ 2 + w x t ^ 2) ^ ((p - 1) / 2) * (δ * v x t + w x t)) := rfl

/-- Complex parabolic dilation
$u_\lambda(\xi, \tau) = \lambda^{2 / (p - 1)} u(\lambda \xi, \lambda^2 \tau)$
(`\eqref{equ:ScaPro}`). -/
def glParabolicRescale (p lam : ℝ) (u : ℝ → ℝ → ℂ) (ξ τ : ℝ) : ℂ :=
  ((lam ^ (2 / (p - 1)) : ℝ) : ℂ) * u (lam * ξ) (lam ^ 2 * τ)

theorem glParabolicRescale_def (p lam : ℝ) (u : ℝ → ℝ → ℂ) :
    glParabolicRescale p lam u =
      fun ξ τ ↦ ((lam ^ (2 / (p - 1)) : ℝ) : ℂ) * u (lam * ξ) (lam ^ 2 * τ) := rfl

@[simp, grind =]
theorem glParabolicRescale_apply (p lam : ℝ) (u : ℝ → ℝ → ℂ) (ξ τ : ℝ) :
    glParabolicRescale p lam u ξ τ =
      ((lam ^ (2 / (p - 1)) : ℝ) : ℂ) * u (lam * ξ) (lam ^ 2 * τ) := rfl

/-- **Scale invariance of `\eqref{equ:GL}` (`\eqref{equ:ScaPro}`, Section 1 lines 80–84)**: if $u$
solves `\eqref{equ:GL}` on $[L_-, L_+] \times [0, T)$ ($p > 1$), then for every $\lambda > 0$,
`glParabolicRescale p lam u` solves `\eqref{equ:GL}` on
$[\lambda^{-1} L_-, \lambda^{-1} L_+] \times [0, \lambda^{-2} T)$. -/
theorem IsClassicalGinzburgLandauSolution.parabolicRescale
    {L_min L_max T p γ δ lam : ℝ} {u₀ : ℝ → ℂ} {u : ℝ → ℝ → ℂ}
    (hu : IsClassicalGinzburgLandauSolution L_min L_max T p γ δ u₀ u)
    (hp : 1 < p) (hlam : 0 < lam) :
    IsClassicalGinzburgLandauSolution (lam⁻¹ * L_min) (lam⁻¹ * L_max) (lam⁻¹ ^ 2 * T) p γ δ
      (fun ξ ↦ ((lam ^ (2 / (p - 1)) : ℝ) : ℂ) * u₀ (lam * ξ))
      (glParabolicRescale p lam u) := by
  obtain ⟨hL, hT, hcont, hinit, hbc, hpde⟩ := hu
  have hlam_inv : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hmap : MapsTo (fun z : ℝ × ℝ ↦ (lam * z.1, lam ^ 2 * z.2))
      (Icc (lam⁻¹ * L_min) (lam⁻¹ * L_max) ×ˢ Ico 0 (lam⁻¹ ^ 2 * T))
      (Icc L_min L_max ×ˢ Ico 0 T) := by
    rintro ⟨ξ, τ⟩ ⟨⟨hξ1, hξ2⟩, ⟨hτ1, hτ2⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨mul_nonneg hlam2.le hτ1, ?_⟩⟩
    · have := mul_le_mul_of_nonneg_left hξ1 hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    · have := mul_le_mul_of_nonneg_left hξ2 hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    · have := mul_lt_mul_of_pos_left hτ2 hlam2
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_mul] at this
  refine ⟨mul_lt_mul_of_pos_left hL hlam_inv, mul_pos (sq_pos_of_pos hlam_inv) hT, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.mul (hcont.comp
      ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd)).continuousOn hmap)
  · intro ξ hξ
    have hξ' : lam * ξ ∈ Icc L_min L_max :=
      (hmap (x := (ξ, 0)) ⟨hξ, ⟨le_rfl, mul_pos (sq_pos_of_pos hlam_inv) hT⟩⟩).1
    simp [glParabolicRescale_apply, hinit (lam * ξ) hξ']
  · intro τ hτ
    have hτ' : lam ^ 2 * τ ∈ Ico 0 T :=
      (hmap (x := (lam⁻¹ * L_min, τ)) ⟨⟨le_rfl, (mul_lt_mul_of_pos_left hL hlam_inv).le⟩, hτ⟩).2
    simp only [glParabolicRescale_apply, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul,
      (hbc _ hτ').1, (hbc _ hτ').2, mul_zero, and_self]
  · intro ξ hξ τ hτ
    have hξ' : lam * ξ ∈ Ioo L_min L_max := by
      refine ⟨?_, ?_⟩
      · have := mul_lt_mul_of_pos_left hξ.1 hlam
        rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
      · have := mul_lt_mul_of_pos_left hξ.2 hlam
        rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    have hτ' : lam ^ 2 * τ ∈ Ioo 0 T := by
      refine ⟨mul_pos hlam2 hτ.1, ?_⟩
      have := mul_lt_mul_of_pos_left hτ.2 hlam2
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_mul] at this
    obtain ⟨hdt, hdx2, heq⟩ := hpde (lam * ξ) hξ' (lam ^ 2 * τ) hτ'
    set c : ℝ := lam ^ (2 / (p - 1))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
    have hdt_res : HasDerivAt (fun s ↦ glParabolicRescale p lam u ξ s)
        ((c : ℂ) * ((lam ^ 2 : ℝ) • deriv (fun s ↦ u (lam * ξ) s) (lam ^ 2 * τ))) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ lam ^ 2 * s) (lam ^ 2) τ := by
        simpa using (hasDerivAt_id τ).const_mul (lam ^ 2)
      exact (hdt.hasDerivAt.scomp τ h1).const_mul (c : ℂ)
    have hdx2_res : ContDiffAt ℝ 2 (fun y ↦ glParabolicRescale p lam u y τ) ξ :=
      contDiffAt_const.mul (hdx2.comp ξ (contDiffAt_const.mul contDiffAt_id))
    have hd1_eq : ∀ z, DifferentiableAt ℝ (fun y ↦ u y (lam ^ 2 * τ)) (lam * z) →
        deriv (fun y ↦ glParabolicRescale p lam u y τ) z =
          ((c * lam : ℝ) : ℂ) * deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * z) := by
      intro z hdz
      have h1 : HasDerivAt (fun y : ℝ ↦ lam * y) lam z := by
        simpa using (hasDerivAt_id z).const_mul lam
      have h2 : HasDerivAt (fun y ↦ glParabolicRescale p lam u y τ)
          ((c : ℂ) * ((lam : ℝ) • deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * z))) z :=
        (hdz.hasDerivAt.scomp z h1).const_mul (c : ℂ)
      rw [h2.deriv, Complex.real_smul]; push_cast; ring
    have hev_diff : ∀ᶠ z in 𝓝 ξ, DifferentiableAt ℝ (fun y ↦ u y (lam ^ 2 * τ)) (lam * z) := by
      have hnhds : ∀ᶠ w in 𝓝 (lam * ξ), DifferentiableAt ℝ (fun y ↦ u y (lam ^ 2 * τ)) w :=
        (hdx2.eventually (by decide)).mono fun w hw ↦ hw.differentiableAt (by decide)
      exact ((continuous_const.mul continuous_id).continuousAt).eventually hnhds
    have hd2_ξ : deriv (deriv (fun y ↦ glParabolicRescale p lam u y τ)) ξ =
        ((c * lam ^ 2 : ℝ) : ℂ) * deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ) := by
      have hcongr : deriv (fun y ↦ glParabolicRescale p lam u y τ) =ᶠ[𝓝 ξ]
          fun z ↦ ((c * lam : ℝ) : ℂ) * deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * z) :=
        hev_diff.mono hd1_eq
      rw [hcongr.deriv_eq]
      have hd_inner : DifferentiableAt ℝ (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ) :=
        (hdx2.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
      have h1 : HasDerivAt (fun z : ℝ ↦ lam * z) lam ξ := by
        simpa using (hasDerivAt_id ξ).const_mul lam
      have h2 : HasDerivAt
          (fun z ↦ ((c * lam : ℝ) : ℂ) * deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * z))
          (((c * lam : ℝ) : ℂ) *
            ((lam : ℝ) • deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ))) ξ :=
        (hd_inner.hasDerivAt.scomp ξ h1).const_mul ((c * lam : ℝ) : ℂ)
      rw [h2.deriv, Complex.real_smul]
      push_cast; ring
    refine ⟨hdt_res.differentiableAt, hdx2_res, ?_⟩
    rw [hdt_res.deriv, Complex.real_smul, hd2_ξ]
    have hc_lam2 : c * lam ^ 2 = c ^ p := by
      dsimp [c]
      rw [← Real.rpow_natCast lam 2, ← Real.rpow_add hlam, ← Real.rpow_mul hlam.le]
      congr 1; push_cast; field_simp [hp1_ne]; ring
    have hnorm_u : ‖glParabolicRescale p lam u ξ τ‖ ^ (p - 1) =
        c ^ (p - 1) * ‖u (lam * ξ) (lam ^ 2 * τ)‖ ^ (p - 1) := by
      simp only [glParabolicRescale_apply, norm_mul, Complex.norm_real]
      change (‖c‖ * ‖u (lam * ξ) (lam ^ 2 * τ)‖) ^ (p - 1) = _
      rw [Real.norm_of_nonneg hc_pos.le]
      exact Real.mul_rpow hc_pos.le (norm_nonneg _)
    have hc_p1 : c ^ (p - 1) * c = c * lam ^ 2 := by
      rw [hc_lam2, ← Real.rpow_add_one hc_pos.ne', sub_add_cancel]
    rw [hnorm_u]
    simp only [glParabolicRescale_apply]
    change (c : ℂ) * (((lam ^ 2 : ℝ) : ℂ) * deriv (fun s ↦ u (lam * ξ) s) (lam ^ 2 * τ)) =
      (1 + Complex.I * (γ : ℂ)) *
        (((c * lam ^ 2 : ℝ) : ℂ) * deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ)) +
      (1 + Complex.I * (δ : ℂ)) *
        (((c ^ (p - 1) * ‖u (lam * ξ) (lam ^ 2 * τ)‖ ^ (p - 1) : ℝ) : ℂ)) *
        ((c : ℂ) * u (lam * ξ) (lam ^ 2 * τ))
    rw [heq]
    have hcast_p1 : ((c ^ (p - 1) : ℝ) : ℂ) * (c : ℂ) = ((c * lam ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hc_p1
    calc
      (c : ℂ) * (((lam ^ 2 : ℝ) : ℂ) *
          ((1 + Complex.I * (γ : ℂ)) * deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ) +
            (1 + Complex.I * (δ : ℂ)) * ((‖u (lam * ξ) (lam ^ 2 * τ)‖ ^ (p - 1) : ℝ) : ℂ) *
              u (lam * ξ) (lam ^ 2 * τ)))
          = (1 + Complex.I * (γ : ℂ)) *
              (((c * lam ^ 2 : ℝ) : ℂ) * deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ)) +
            (1 + Complex.I * (δ : ℂ)) * ((‖u (lam * ξ) (lam ^ 2 * τ)‖ ^ (p - 1) : ℝ) : ℂ) *
              ((c * lam ^ 2 : ℝ) : ℂ) * u (lam * ξ) (lam ^ 2 * τ) := by
            push_cast; ring
      _ = (1 + Complex.I * (γ : ℂ)) *
              (((c * lam ^ 2 : ℝ) : ℂ) * deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ)) +
            (1 + Complex.I * (δ : ℂ)) *
              ((‖u (lam * ξ) (lam ^ 2 * τ)‖ ^ (p - 1) : ℝ) : ℂ) *
              (((c ^ (p - 1) : ℝ) : ℂ) * (c : ℂ)) * u (lam * ξ) (lam ^ 2 * τ) := by
            rw [hcast_p1]
      _ = _ := by push_cast; ring

/-- **Remark 1 (`Section 2`, lines 164–166)**: phase-rotation invariance of `\eqref{equ:GL}` under
$u \mapsto e^{i \theta} u$ for any $\theta \in \mathbb{R}$. -/
theorem IsClassicalGinzburgLandauSolution.phaseRotate
    {L_min L_max T p γ δ : ℝ} (θ : ℝ) {u₀ : ℝ → ℂ} {u : ℝ → ℝ → ℂ}
    (hu : IsClassicalGinzburgLandauSolution L_min L_max T p γ δ u₀ u) :
    IsClassicalGinzburgLandauSolution L_min L_max T p γ δ
      (fun x ↦ Complex.exp (Complex.I * (θ : ℂ)) * u₀ x)
      (fun x t ↦ Complex.exp (Complex.I * (θ : ℂ)) * u x t) := by
  obtain ⟨hL, hT, hcont, hinit, hbc, hpde⟩ := hu
  set c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  refine ⟨hL, hT, continuousOn_const.mul hcont,
    fun x hx ↦ by simp [c, hinit x hx],
    fun t ht ↦ by simp [c, (hbc t ht).1, (hbc t ht).2],
    fun x hx t ht ↦ ?_⟩
  obtain ⟨hdt, hdx2, heq⟩ := hpde x hx t ht
  have hdt' : HasDerivAt (fun s ↦ c * u x s) (c * deriv (fun s ↦ u x s) t) t :=
    hdt.hasDerivAt.const_mul c
  have hdx2' : ContDiffAt ℝ 2 (fun y ↦ c * u y t) x := contDiffAt_const.mul hdx2
  have hd2_eq : deriv (deriv (fun y ↦ c * u y t)) x = c * deriv (deriv (fun y ↦ u y t)) x := by
    have hev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fun y ↦ u y t) z :=
      (hdx2.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt (by decide)
    have hcongr : deriv (fun y ↦ c * u y t) =ᶠ[𝓝 x] fun z ↦ c * deriv (fun y ↦ u y t) z :=
      hev.mono fun z hz ↦ (hz.hasDerivAt.const_mul c).deriv
    rw [hcongr.deriv_eq]
    have hd_in : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x :=
      (hdx2.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
    exact (hd_in.hasDerivAt.const_mul c).deriv
  refine ⟨hdt'.differentiableAt, hdx2', ?_⟩
  rw [hdt'.deriv, hd2_eq, norm_mul, hc_norm, one_mul, heq]
  ring

/-- **Exact equivalence between `\eqref{equ:GL}` and the real-imaginary system
`\eqref{equ:sysGL1}`** (Section 3.1, lines 193–203): $u(x, t) = v(x, t) + i w(x, t)$ is a classical
solution of `\eqref{equ:GL}` with initial datum $u_0 = v_0 + i w_0$ if and only if $(v, w)$ solves
`\eqref{equ:sysGL1}` with initial data $(v_0, w_0)$. -/
theorem isClassicalGinzburgLandauSolution_iff_realSystem
    {L_min L_max T p γ δ : ℝ}
    {v₀ w₀ : ℝ → ℝ} {v w : ℝ → ℝ → ℝ} :
    IsClassicalGinzburgLandauSolution L_min L_max T p γ δ
        (fun x ↦ (v₀ x : ℂ) + Complex.I * (w₀ x : ℂ))
        (fun x t ↦ (v x t : ℂ) + Complex.I * (w x t : ℂ)) ↔
      IsClassicalGinzburgLandauRealSystem L_min L_max T p γ δ v₀ w₀ v w := by
  set u : ℝ → ℝ → ℂ := fun x t ↦ (v x t : ℂ) + Complex.I * (w x t : ℂ)
  have hre_u : ∀ x t, (u x t).re = v x t := fun x t ↦ by simp [u]
  have him_u : ∀ x t, (u x t).im = w x t := fun x t ↦ by simp [u]
  have hnorm_sq : ∀ x t, ‖u x t‖ ^ (p - 1) = (v x t ^ 2 + w x t ^ 2) ^ ((p - 1) / 2) := by
    intro x t
    have hnn : 0 ≤ v x t ^ 2 + w x t ^ 2 := by positivity
    have hn : ‖u x t‖ = √(v x t ^ 2 + w x t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, hre_u, him_u]
      congr 1; ring
    rw [hn, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1; ring
  constructor
  · rintro ⟨hL, hT, hcont, hinit, hbc, hpde⟩
    refine ⟨hL, hT, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Complex.reCLM.continuous.comp_continuousOn hcont).congr fun ⟨x, t⟩ _ ↦
        (hre_u x t).symm
    · exact (Complex.imCLM.continuous.comp_continuousOn hcont).congr fun ⟨x, t⟩ _ ↦
        (him_u x t).symm
    · intro x hx
      have h0 := hinit x hx
      exact ⟨by simpa [u] using congrArg Complex.re h0,
        by simpa [u] using congrArg Complex.im h0⟩
    · intro t ht
      obtain ⟨hmin, hmax⟩ := hbc t ht
      exact ⟨⟨by simpa [u] using congrArg Complex.re hmin,
          by simpa [u] using congrArg Complex.re hmax⟩,
        ⟨by simpa [u] using congrArg Complex.im hmin,
          by simpa [u] using congrArg Complex.im hmax⟩⟩
    · intro x hx t ht
      obtain ⟨hdt, hdx2, heq⟩ := hpde x hx t ht
      have hdt_v : HasDerivAt (fun s ↦ v x s) (Complex.reCLM (deriv (fun s ↦ u x s) t)) t := by
        have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
        exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hre_u x s).symm)
      have hdt_w : HasDerivAt (fun s ↦ w x s) (Complex.imCLM (deriv (fun s ↦ u x s) t)) t := by
        have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
        exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (him_u x s).symm)
      have hdx2_v : ContDiffAt ℝ 2 (fun y ↦ v y t) x := by
        have hcomp := Complex.reCLM.contDiff.contDiffAt.comp x hdx2
        exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hre_u y t).symm)
      have hdx2_w : ContDiffAt ℝ 2 (fun y ↦ w y t) x := by
        have hcomp := Complex.imCLM.contDiff.contDiffAt.comp x hdx2
        exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (him_u y t).symm)
      have hev_u : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fun y ↦ u y t) z :=
        (hdx2.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt (by decide)
      have hd_in : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x :=
        (hdx2.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
      have hd2_v : deriv (deriv (fun y ↦ v y t)) x = (deriv (deriv (fun y ↦ u y t)) x).re := by
        have hcongr : deriv (fun y ↦ v y t) =ᶠ[𝓝 x]
            fun z ↦ Complex.reCLM (deriv (fun y ↦ u y t) z) :=
          hev_u.mono fun z hz ↦ by
            have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hz.hasDerivAt
            exact (hcomp.congr_of_eventuallyEq
              (Eventually.of_forall fun y ↦ (hre_u y t).symm)).deriv
        rw [hcongr.deriv_eq]
        exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_in.hasDerivAt).deriv
      have hd2_w : deriv (deriv (fun y ↦ w y t)) x = (deriv (deriv (fun y ↦ u y t)) x).im := by
        have hcongr : deriv (fun y ↦ w y t) =ᶠ[𝓝 x]
            fun z ↦ Complex.imCLM (deriv (fun y ↦ u y t) z) :=
          hev_u.mono fun z hz ↦ by
            have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt z hz.hasDerivAt
            exact (hcomp.congr_of_eventuallyEq
              (Eventually.of_forall fun y ↦ (him_u y t).symm)).deriv
        rw [hcongr.deriv_eq]
        exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd_in.hasDerivAt).deriv
      refine ⟨hdt_v.differentiableAt, hdt_w.differentiableAt, hdx2_v, hdx2_w, ?_, ?_⟩
      · rw [hdt_v.deriv, Complex.reCLM_apply, heq, hnorm_sq x t, hd2_v, hd2_w]
        simp only [u, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.I_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.I_im, Complex.add_im,
          Complex.mul_im]
        ring
      · rw [hdt_w.deriv, Complex.imCLM_apply, heq, hnorm_sq x t, hd2_v, hd2_w]
        simp only [u, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.I_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.I_im, Complex.add_im,
          Complex.mul_im]
        ring
  · rintro ⟨hL, hT, hcont_v, hcont_w, hinit, hbc, hpde⟩
    refine ⟨hL, hT, ?_, ?_, ?_, ?_⟩
    · exact (Complex.ofRealCLM.continuous.comp_continuousOn hcont_v).add
        (continuousOn_const.mul (Complex.ofRealCLM.continuous.comp_continuousOn hcont_w))
    · intro x hx
      obtain ⟨hv0, hw0⟩ := hinit x hx
      simp [u, hv0, hw0]
    · intro t ht
      obtain ⟨⟨hvmin, hvmax⟩, ⟨hwmin, hwmax⟩⟩ := hbc t ht
      simp [u, hvmin, hvmax, hwmin, hwmax]
    · intro x hx t ht
      obtain ⟨hdt_v, hdt_w, hdx2_v, hdx2_w, heq_v, heq_w⟩ := hpde x hx t ht
      have hofReal_eq : ∀ f : ℝ → ℝ, (fun s ↦ (f s : ℂ)) = Complex.ofRealCLM ∘ f :=
        fun _ ↦ rfl
      have hofReal_deriv : ∀ (f : ℝ → ℝ) (a : ℝ),
          DifferentiableAt ℝ f a →
            HasDerivAt (fun s ↦ (f s : ℂ)) ((deriv f a : ℝ) : ℂ) a := by
        intro f a hf
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a hf.hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hdt_u : HasDerivAt (fun s ↦ u x s)
          (((deriv (fun s ↦ v x s) t : ℝ) : ℂ) +
            Complex.I * ((deriv (fun s ↦ w x s) t : ℝ) : ℂ)) t :=
        ((hofReal_deriv (fun s ↦ v x s) t hdt_v).add
          ((hofReal_deriv (fun s ↦ w x s) t hdt_w).const_mul Complex.I)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
      have hdx2_u : ContDiffAt ℝ 2 (fun y ↦ u y t) x :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x hdx2_v).add
          (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hdx2_w))
      have hev_vw : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fun y ↦ v y t) z ∧
          DifferentiableAt ℝ (fun y ↦ w y t) z :=
        ((hdx2_v.eventually (by decide)).and (hdx2_w.eventually (by decide))).mono
          fun z ⟨hvz, hwz⟩ ↦ ⟨hvz.differentiableAt (by decide), hwz.differentiableAt (by decide)⟩
      have hd_u_eq : ∀ z, DifferentiableAt ℝ (fun y ↦ v y t) z →
          DifferentiableAt ℝ (fun y ↦ w y t) z →
          deriv (fun y ↦ u y t) z =
            ((deriv (fun y ↦ v y t) z : ℝ) : ℂ) +
              Complex.I * ((deriv (fun y ↦ w y t) z : ℝ) : ℂ) := by
        intro z hvz hwz
        exact (((hofReal_deriv (fun y ↦ v y t) z hvz).add
          ((hofReal_deriv (fun y ↦ w y t) z hwz).const_mul Complex.I)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).deriv
      have hd2_u : deriv (deriv (fun y ↦ u y t)) x =
          ((deriv (deriv (fun y ↦ v y t)) x : ℝ) : ℂ) +
            Complex.I * ((deriv (deriv (fun y ↦ w y t)) x : ℝ) : ℂ) := by
        have hcongr : deriv (fun y ↦ u y t) =ᶠ[𝓝 x] fun z ↦
            ((deriv (fun y ↦ v y t) z : ℝ) : ℂ) +
              Complex.I * ((deriv (fun y ↦ w y t) z : ℝ) : ℂ) :=
          hev_vw.mono fun z ⟨hvz, hwz⟩ ↦ hd_u_eq z hvz hwz
        rw [hcongr.deriv_eq]
        have hdv_in : DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x :=
          (hdx2_v.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
        have hdw_in : DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x :=
          (hdx2_w.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
        exact (((hofReal_deriv (deriv (fun y ↦ v y t)) x hdv_in).add
          ((hofReal_deriv (deriv (fun y ↦ w y t)) x hdw_in).const_mul
            Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv
      refine ⟨hdt_u.differentiableAt, hdx2_u, ?_⟩
      rw [hdt_u.deriv, hd2_u, hnorm_sq x t, heq_v, heq_w]
      simp only [u]
      set R : ℝ := (v x t ^ 2 + w x t ^ 2) ^ ((p - 1) / 2)
      set vxx : ℝ := deriv (deriv (fun y ↦ v y t)) x
      set wxx : ℝ := deriv (deriv (fun y ↦ w y t)) x
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (γ * wxx + R * (δ * w x t)) * hI2.symm

/-- Masmoudi–Zaag complex Ginzburg–Landau similarity transformation (`\eqref{equ:tranGL}`,
Section 2 lines 148–151):
$w_{a, T}(y, s) = \exp\!\left(-s \frac{1 + i \delta}{p - 1}\right) u(a + y e^{-s / 2}, T - e^{-s})$,
which equals $(T - t)^{\frac{1 + i \delta}{p - 1}} u(x, t)$ for $s = -\log(T - t)$ and
$y = (x - a) / \sqrt{T - t}$. -/
def glSimilarityTransform (p δ a T : ℝ) (u : ℝ → ℝ → ℂ) (y s : ℝ) : ℂ :=
  Complex.exp (-(s : ℂ) * (1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ)) *
    u (a + y * Real.exp (-s / 2)) (T - Real.exp (-s))

theorem glSimilarityTransform_def (p δ a T : ℝ) (u : ℝ → ℝ → ℂ) :
    glSimilarityTransform p δ a T u =
      fun (y s : ℝ) ↦
        Complex.exp (-(s : ℂ) * (1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ)) *
          u (a + y * Real.exp (-s / 2)) (T - Real.exp (-s)) := rfl

@[simp, grind =]
theorem glSimilarityTransform_apply (p δ a T : ℝ) (u : ℝ → ℝ → ℂ) (y s : ℝ) :
    glSimilarityTransform p δ a T u y s =
      Complex.exp (-(s : ℂ) * (1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ)) *
        u (a + y * Real.exp (-s / 2)) (T - Real.exp (-s)) := rfl

/-- Exact compatibility with `\eqref{equ:tranGL}`: for $t < T$, $s = -\log(T - t)$, and
$y = (x - a) / \sqrt{T - t}$, `glSimilarityTransform p δ a T u y s` equals
$(T - t)^{\frac{1 + i \delta}{p - 1}} u(x, t)$. -/
theorem glSimilarityTransform_eq_of_coords {p δ a T x t : ℝ} (ht : t < T)
    (u : ℝ → ℝ → ℂ) :
    glSimilarityTransform p δ a T u ((x - a) / √(T - t)) (-Real.log (T - t)) =
      ((T - t : ℝ) : ℂ) ^ ((1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ)) * u x t := by
  have hTt : 0 < T - t := sub_pos.mpr ht
  have hsqrt : 0 < √(T - t) := Real.sqrt_pos.mpr hTt
  have hTt_ne : ((T - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTt.ne'
  simp only [glSimilarityTransform_apply, Complex.ofReal_neg, neg_neg, Real.exp_log hTt,
    sub_sub_cancel]
  have hexp_half : Real.exp (Real.log (T - t) / (2 : ℝ)) = √(T - t) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hTt]; congr 1; ring
  rw [hexp_half, div_mul_cancel₀ _ hsqrt.ne', add_sub_cancel, Complex.cpow_def_of_ne_zero hTt_ne,
    ← Complex.ofReal_log hTt.le]
  congr 2; ring

/-- **Complex Ginzburg–Landau similarity PDE (`Section 2`, line 154)**: if $u$ solves
`\eqref{equ:GL}` on $(L_-, L_+) \times (0, T)$ and is Fréchet-differentiable at
$(a + y e^{-s / 2}, T - e^{-s})$, then $w = w_{a, T}$ satisfies
$$\partial_s w = (1 + i \gamma) \partial_{yy} w - \frac{1}{2} y \partial_y w -
  \frac{1 + i \delta}{p - 1} w + (1 + i \delta) \|w\|^{p - 1} w.$$ -/
theorem glSimilarityTransform_pde {L_min L_max T p γ δ a y s : ℝ} {u₀ : ℝ → ℂ}
    {u : ℝ → ℝ → ℂ}
    (hu : IsClassicalGinzburgLandauSolution L_min L_max T p γ δ u₀ u)
    (hp : 1 < p) (hs : -Real.log T < s) (hy : y ∈ similarityDomain L_min L_max a s)
    (hdiff : DifferentiableAt ℝ (Function.uncurry u)
      (a + y * Real.exp (-s / 2), T - Real.exp (-s))) :
    DifferentiableAt ℝ (fun τ ↦ glSimilarityTransform p δ a T u y τ) s ∧
    ContDiffAt ℝ 2 (fun η ↦ glSimilarityTransform p δ a T u η s) y ∧
    deriv (fun τ ↦ glSimilarityTransform p δ a T u y τ) s =
      (1 + Complex.I * (γ : ℂ)) *
          deriv (deriv (fun η ↦ glSimilarityTransform p δ a T u η s)) y -
        ((1 / 2 : ℝ) : ℂ) * (y : ℂ) *
          deriv (fun η ↦ glSimilarityTransform p δ a T u η s) y -
        (1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ) *
          glSimilarityTransform p δ a T u y s +
        (1 + Complex.I * (δ : ℂ)) *
          ((‖glSimilarityTransform p δ a T u y s‖ ^ (p - 1) : ℝ) : ℂ) *
          glSimilarityTransform p δ a T u y s := by
  obtain ⟨_, hT, _, _, _, hpde⟩ := hu
  set x₀ : ℝ := a + y * Real.exp (-s / 2)
  set t₀ : ℝ := T - Real.exp (-s)
  have hx₀ : x₀ ∈ Ioo L_min L_max := hy
  have ht₀ : t₀ ∈ Ioo 0 T := by
    refine ⟨sub_pos.mpr ?_, sub_lt_self T (Real.exp_pos _)⟩
    have : -s < Real.log T := by linarith
    simpa [Real.exp_log hT] using Real.exp_lt_exp.mpr this
  obtain ⟨_, hdx2, heq⟩ := hpde x₀ hx₀ t₀ ht₀
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  set μ : ℂ := (1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ)
  set A : ℂ := Complex.exp (-(s : ℂ) * μ)
  set r : ℝ := Real.exp (-s / 2)
  have hA_eq : glSimilarityTransform p δ a T u =
      fun (η τ : ℝ) ↦ Complex.exp (-(τ : ℂ) * μ) *
        u (a + η * Real.exp (-τ / 2)) (T - Real.exp (-τ)) := by
    ext η τ
    simp only [glSimilarityTransform_apply, μ]
    congr 2; ring
  have hA_norm : ‖A‖ = Real.exp (-s / (p - 1)) := by
    dsimp [A, μ]
    rw [Complex.norm_exp]
    congr 1
    have : (-(s : ℂ) * ((1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ))).re = -s / (p - 1) := by
      have hdiv : (1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ) =
          ((1 / (p - 1) : ℝ) : ℂ) + Complex.I * ((δ / (p - 1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hdiv]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.add_re,
        Complex.I_re, Complex.neg_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        Complex.I_im]
      ring
    exact this
  have hdy2 : ContDiffAt ℝ 2 (fun η ↦ glSimilarityTransform p δ a T u η s) y := by
    rw [hA_eq]
    have haff : ContDiffAt ℝ 2 (fun η : ℝ ↦ a + η * r) y :=
      contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have hcomp : ContDiffAt ℝ 2 ((fun ξ : ℝ ↦ u ξ t₀) ∘ fun η : ℝ ↦ a + η * r) y :=
      hdx2.comp y haff
    exact contDiffAt_const.mul hcomp
  have hdy1_at : ∀ η, DifferentiableAt ℝ (fun ξ ↦ u ξ t₀) (a + η * r) →
      deriv (fun ξ ↦ glSimilarityTransform p δ a T u ξ s) η =
        A * (r : ℂ) * deriv (fun ξ ↦ u ξ t₀) (a + η * r) := by
    intro η hdη
    rw [hA_eq]
    have haff : HasDerivAt (fun ξ : ℝ ↦ a + ξ * r) r η := by
      simpa using ((hasDerivAt_id η).mul_const r).const_add a
    have hcomp : HasDerivAt ((fun ξ ↦ u ξ t₀) ∘ fun ξ ↦ a + ξ * r)
        ((r : ℝ) • deriv (fun ξ ↦ u ξ t₀) (a + η * r)) η :=
      hdη.hasDerivAt.scomp η haff
    have h2 : HasDerivAt (fun ξ ↦ A * u (a + ξ * r) t₀)
        (A * ((r : ℝ) • deriv (fun ξ ↦ u ξ t₀) (a + η * r))) η :=
      hcomp.const_mul A
    rw [h2.deriv, Complex.real_smul]
    ring
  have hdy1 : deriv (fun η ↦ glSimilarityTransform p δ a T u η s) y =
      A * (r : ℂ) * deriv (fun ξ ↦ u ξ t₀) x₀ :=
    hdy1_at y (hdx2.differentiableAt (by decide))
  have hdy2_eq : deriv (deriv (fun η ↦ glSimilarityTransform p δ a T u η s)) y =
      A * ((r ^ 2 : ℝ) : ℂ) * deriv (deriv (fun ξ ↦ u ξ t₀)) x₀ := by
    have hev_u : ∀ᶠ ξ in 𝓝 x₀, DifferentiableAt ℝ (fun z ↦ u z t₀) ξ :=
      (hdx2.eventually (by decide)).mono fun ξ hξ ↦ hξ.differentiableAt (by decide)
    have hev_η : ∀ᶠ η in 𝓝 y, DifferentiableAt ℝ (fun z ↦ u z t₀) (a + η * r) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt).eventually hev_u
    have hcongr : deriv (fun η ↦ glSimilarityTransform p δ a T u η s) =ᶠ[𝓝 y]
        fun η ↦ A * (r : ℂ) * deriv (fun z ↦ u z t₀) (a + η * r) :=
      hev_η.mono hdy1_at
    rw [hcongr.deriv_eq]
    have hd_in : DifferentiableAt ℝ (deriv (fun z ↦ u z t₀)) x₀ :=
      (hdx2.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
    have haff : HasDerivAt (fun η : ℝ ↦ a + η * r) r y := by
      simpa using ((hasDerivAt_id y).mul_const r).const_add a
    have hcomp : HasDerivAt ((deriv (fun z ↦ u z t₀)) ∘ fun η ↦ a + η * r)
        ((r : ℝ) • deriv (deriv (fun z ↦ u z t₀)) x₀) y :=
      hd_in.hasDerivAt.scomp y haff
    have h2 : HasDerivAt (fun η ↦ A * (r : ℂ) * deriv (fun z ↦ u z t₀) (a + η * r))
        (A * (r : ℂ) * ((r : ℝ) • deriv (deriv (fun z ↦ u z t₀)) x₀)) y :=
      hcomp.const_mul (A * (r : ℂ))
    rw [h2.deriv, Complex.real_smul]
    push_cast; ring
  set L := fderiv ℝ (Function.uncurry u) (x₀, t₀)
  have hLx : L (1, 0) = deriv (fun ξ ↦ u ξ t₀) x₀ := by
    have hcurve : HasDerivAt (fun ξ : ℝ ↦ (ξ, t₀)) (1, 0) x₀ :=
      hasDerivAt_id x₀ |>.prodMk (hasDerivAt_const x₀ t₀)
    have hcomp : HasDerivAt (Function.uncurry u ∘ fun ξ ↦ (ξ, t₀)) (L (1, 0)) x₀ :=
      hdiff.hasFDerivAt.comp_hasDerivAt x₀ hcurve
    exact hcomp.deriv.symm
  have hLt : L (0, 1) = deriv (fun τ ↦ u x₀ τ) t₀ := by
    have hcurve : HasDerivAt (fun τ : ℝ ↦ (x₀, τ)) (0, 1) t₀ :=
      hasDerivAt_const t₀ x₀ |>.prodMk (hasDerivAt_id t₀)
    have hcomp : HasDerivAt (Function.uncurry u ∘ fun τ ↦ (x₀, τ)) (L (0, 1)) t₀ :=
      hdiff.hasFDerivAt.comp_hasDerivAt t₀ hcurve
    exact hcomp.deriv.symm
  have hcurve_x : HasDerivAt (fun τ : ℝ ↦ a + y * Real.exp (-τ / 2)) (-(1 / 2) * y * r) s := by
    have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1 : ℝ) s := (hasDerivAt_id s).neg
    have h1 : HasDerivAt (fun τ : ℝ ↦ -τ / 2) (-(1 / 2 : ℝ)) s := by
      simpa [neg_div] using hneg.div_const 2
    exact ((h1.exp.const_mul y).const_add a).congr_deriv (by dsimp [r]; ring)
  have hcurve_t : HasDerivAt (fun τ : ℝ ↦ T - Real.exp (-τ)) (Real.exp (-s)) s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -τ) (-1 : ℝ) s := (hasDerivAt_id s).neg
    exact ((hasDerivAt_const s T).sub h1.exp).congr_deriv (by ring)
  have hu_curve : HasDerivAt
      (fun τ ↦ u (a + y * Real.exp (-τ / 2)) (T - Real.exp (-τ)))
      (((-(1 / 2 : ℝ) * y * r : ℝ) : ℂ) * deriv (fun ξ ↦ u ξ t₀) x₀ +
        ((Real.exp (-s) : ℝ) : ℂ) * deriv (fun τ ↦ u x₀ τ) t₀) s := by
    have hpair : HasDerivAt (fun τ : ℝ ↦ (a + y * Real.exp (-τ / 2), T - Real.exp (-τ)))
        (-(1 / 2 : ℝ) * y * r, Real.exp (-s)) s := hcurve_x.prodMk hcurve_t
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s hpair
    refine hcomp.congr_deriv ?_
    have hdecomp : (-(1 / 2 : ℝ) * y * r, Real.exp (-s)) =
        (-(1 / 2 : ℝ) * y * r) • ((1 : ℝ), (0 : ℝ)) +
          Real.exp (-s) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, hLx, hLt, Complex.real_smul, Complex.real_smul]
  have hA_deriv : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-(τ : ℂ) * μ)) (-μ * A) s := by
    have hneg : HasDerivAt (fun τ : ℝ ↦ -(τ : ℂ)) (-1 : ℂ) s :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).neg
    have h1 : HasDerivAt (fun τ : ℝ ↦ -(τ : ℂ) * μ) (-μ) s := by
      simpa using hneg.mul_const μ
    exact (Complex.hasDerivAt_exp _).scomp s h1 |>.congr_deriv (by simp [A])
  have hw_s : HasDerivAt (fun τ ↦ glSimilarityTransform p δ a T u y τ)
      ((-μ * A) * u x₀ t₀ + A * (((-(1 / 2 : ℝ) * y * r : ℝ) : ℂ) * deriv (fun ξ ↦ u ξ t₀) x₀ +
        ((Real.exp (-s) : ℝ) : ℂ) * deriv (fun τ ↦ u x₀ τ) t₀)) s := by
    rw [hA_eq]
    exact hA_deriv.mul hu_curve
  refine ⟨hw_s.differentiableAt, hdy2, ?_⟩
  have hw_val : glSimilarityTransform p δ a T u y s = A * u x₀ t₀ := by
    simp [glSimilarityTransform_apply, A, μ]
    congr 2; ring
  rw [hw_s.deriv, hdy2_eq, hdy1, hw_val]
  have hr2 : r ^ 2 = Real.exp (-s) := by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hnorm_w : ‖A * u x₀ t₀‖ ^ (p - 1) =
      Real.exp (-s) * ‖u x₀ t₀‖ ^ (p - 1) := by
    rw [norm_mul, hA_norm, Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]
    congr 2; field_simp [hp1_ne]
  rw [hr2, hnorm_w, heq]
  dsimp [μ]
  push_cast
  ring

/-- Masmoudi–Zaag Ginzburg–Landau asymptotic blow-up profile (`\eqref{equ:funcfpGL}`, Section 2
line 162, and `\eqref{equ:proGLf2}`, Section 5.3 line 961):
$\tilde{f}_{\delta, \gamma}(z) = (p - 1 + b(\delta, \gamma) z^2)^{-\frac{1 + i \delta}{p - 1}}$,
where $b(\delta, \gamma) = \frac{(p - 1)^2}{4(p - \delta^2 - \gamma \delta (p + 1))}$. -/
def glProfileCoeff (p δ γ : ℝ) : ℝ :=
  (p - 1) ^ 2 / (4 * (p - δ ^ 2 - γ * δ * (p + 1)))

theorem glProfileCoeff_def (p δ γ : ℝ) :
    glProfileCoeff p δ γ = (p - 1) ^ 2 / (4 * (p - δ ^ 2 - γ * δ * (p + 1))) := rfl

@[simp, grind =]
theorem glProfileCoeff_apply (p δ γ : ℝ) :
    glProfileCoeff p δ γ = (p - 1) ^ 2 / (4 * (p - δ ^ 2 - γ * δ * (p + 1))) := rfl

theorem glProfileCoeff_pos {p δ γ : ℝ} (hp : 1 < p)
    (hreg : 0 < p - δ ^ 2 - γ * δ * (p + 1)) :
    0 < glProfileCoeff p δ γ := by
  rw [glProfileCoeff_apply]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hp)) (by linarith)

/-- Complex Ginzburg–Landau profile $\tilde{f}_{\delta, \gamma}(z)$ (`\eqref{equ:funcfpGL}`). -/
def glAsymptoticProfile (p δ γ z : ℝ) : ℂ :=
  ((p - 1 + glProfileCoeff p δ γ * z ^ 2 : ℝ) : ℂ) ^
    (-(1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ))

theorem glAsymptoticProfile_def (p δ γ z : ℝ) :
    glAsymptoticProfile p δ γ z =
      ((p - 1 + glProfileCoeff p δ γ * z ^ 2 : ℝ) : ℂ) ^
        (-(1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ)) := rfl

@[simp, grind =]
theorem glAsymptoticProfile_apply (p δ γ z : ℝ) :
    glAsymptoticProfile p δ γ z =
      ((p - 1 + glProfileCoeff p δ γ * z ^ 2 : ℝ) : ℂ) ^
        (-(1 + Complex.I * (δ : ℂ)) / ((p - 1 : ℝ) : ℂ)) := rfl

/-- At $\delta = \gamma = 0$, the complex Ginzburg–Landau profile coefficient reduces to the
Berger–Kohn–Velázquez semilinear heat coefficient $\frac{(p - 1)^2}{4 p}$. -/
theorem glProfileCoeff_zero (p : ℝ) :
    glProfileCoeff p 0 0 = (p - 1) ^ 2 / (4 * p) := by
  simp [glProfileCoeff_apply]

end GinzburgLandau


end Papers.arxiv_1403_7547
