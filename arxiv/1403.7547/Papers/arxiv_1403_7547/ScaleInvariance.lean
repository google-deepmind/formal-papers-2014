module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Van Tien Nguyen, "Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time", arXiv:1403.7547 (Phys. D: Nonlinear Phenomena 339, 2016, pp. 49-62, DOI:
10.1016/j.physd.2016.09.002), https://arxiv.org/abs/1403.7547. Original paper copyright (c) 2014
Van Tien Nguyen, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.PDE.SemilinearHeat.GradientBlowupConjecture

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
# Parabolic Scale Invariance, Similarity Variables, and Blow-Up Conjecture (`arXiv:1403.7547`)

This module formalizes the real semilinear heat PDE framework of Sections 1, 2, and 5.2.1 of
Van Tien Nguyen, *"Numerical analysis of the rescaling method for parabolic problems with blow-up
in finite time"* (`arXiv:1403.7547`, `Num14.tex`):

1. **Uniqueness of the scale-critical gradient exponent** ($q = \frac{2p}{p + 1}$, Section 1,
   lines 75, 81–84): we complement `SemilinearHeat.IsClassicalGradientHeatSolution.parabolicRescale`
   by proving that $q = \frac{2p}{p + 1}$ is the *unique* exponent for which
   $\partial_t u = \partial_{xx} u + |u|^{p - 1} u + \beta |\partial_x u|^q$ ($\beta \ne 0$) is
   scale-invariant across all $\lambda > 0$.
2. **Similarity variables for the gradient semilinear heat equation** (`\eqref{equ:simiWU}`,
   `\eqref{equ:equinw}`, `\eqref{equ:selfw}`, Section 2 lines 93–101 and Section 5.2.1 lines
   841–866): for any classical solution $u$ on $(L_-, L_+) \times (0, T)$ and center
   $a \in \mathbb{R}$,
   $$w_{a, T}(y, s) = (T - t)^{\frac{1}{p - 1}} u(x, t) =
     e^{-\frac{s}{p - 1}} u(a + y e^{-s / 2}, T - e^{-s})$$
   satisfies on $D_{a, s} = \{y \in \mathbb{R} \mid a + y e^{-s / 2} \in (L_-, L_+)\}$ for
   $s > -\log T$:
   $$\partial_s w = \partial_{yy} w - \frac{1}{2} y \partial_y w - \frac{w}{p - 1} +
     |w|^{p - 1} w + \beta |\partial_y w|^{\frac{2p}{p + 1}}$$
   (reducing at $\beta = 0$ to `\eqref{equ:equinw}` and at $a = 0$ to `\eqref{equ:selfw}`). We also
   derive the $z = y / \sqrt{s}$ stationary-ansatz PDE `\eqref{equ:Vz}`, re-export the profile
   ODE `\eqref{equ:v0}` (`SemilinearHeat.gradientHeatProfile_ode`), and prove consequences of
   open Conjecture 6 `\eqref{equ:conjFb}`
   (`SemilinearHeat.GradientSemilinearHeatProfileConjecture`).

## Main declarations

* `Papers.«arxiv-1403.7547».criticalGradientExponent_unique`: uniqueness of $q = \frac{2p}{p + 1}$
  under parabolic scaling (`Section 1`, line 75).
* `Papers.«arxiv-1403.7547».similarityDomain`, `Papers.«arxiv-1403.7547».heatSimilarityTransform`,
  `Papers.«arxiv-1403.7547».heatSimilarityTransform_pde`,
  `Papers.«arxiv-1403.7547».heatSimilarityTransform_pde_beta_zero`: similarity-variable
  transformation `\eqref{equ:simiWU}` and PDEs `\eqref{equ:selfw}` and `\eqref{equ:equinw}`.
* `Papers.«arxiv-1403.7547».logSimilarityAnsatz_pde`: exact stationary-ansatz identity
  `\eqref{equ:Vz}`.
* `Papers.«arxiv-1403.7547».gradientBlowupProfileConjectureAt_origin_rate`: origin blow-up rate
  consequence of Conjecture 6 (`\eqref{equ:conjFb}`, lines 944–953).

## Source correspondence

* `Num14.tex`:
  * Section 1, `\label{equ:semiHeatEqu}`, `\label{equ:ScaPro}` (lines 46–84).
  * Section 2, `\label{equ:simiWU}`, `\label{equ:equinw}`, `\label{equ:defFshe}`,
    `\label{equ:defFgra}` (lines 93–145).
  * Section 5.2, `\label{equ:selfw}`, `\label{equ:Vz}`, `\label{equ:v0}`, Conjecture 6
    `\label{equ:conjFb}` (lines 841–953).

## Formalization notes

None in Sections 1–2 (real semilinear heat equation) or Section 5.2.1.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1403_7547

open Filter Real Set Topology
open scoped ContDiff

/-! ### 1. Uniqueness of the Scale-Critical Gradient Exponent $q = \frac{2p}{p + 1}$ -/

section CriticalExponentUniqueness

/-- **Uniqueness of the critical gradient exponent (`Section 1`, line 75)**: for $p > 1$, $q > 0$,
and $\beta \ne 0$, the gradient term $\beta |\partial_\xi u_\lambda|^q$ scales with the same factor
$\lambda^{\frac{2p}{p - 1}}$ as $\partial_\tau u_\lambda - \partial_{\xi\xi} u_\lambda -
|u_\lambda|^{p - 1} u_\lambda$ across all $\lambda > 0$ (even at a single unit-slope jet with
$\lambda = 2$) if and only if $q = \frac{2p}{p + 1}$. -/
theorem criticalGradientExponent_unique {p q β : ℝ} (hp : 1 < p) (hq : 0 < q) (hβ : β ≠ 0) :
    (∀ lam > 0, β * (lam ^ (2 / (p - 1)) * lam) ^ q =
      lam ^ (2 * p / (p - 1)) * β) ↔
      q = SemilinearHeat.criticalGradientExponent p := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  have hp_add_pos : 0 < p + 1 := by linarith
  constructor
  · intro h
    have h2 := h 2 two_pos
    have hpow_eq : ((2 : ℝ) ^ (2 / (p - 1)) * 2) ^ q = (2 : ℝ) ^ (2 * p / (p - 1)) :=
      mul_left_cancel₀ hβ (by linarith)
    have hlhs : ((2 : ℝ) ^ (2 / (p - 1)) * 2) ^ q = (2 : ℝ) ^ (((p + 1) / (p - 1)) * q) := by
      rw [← Real.rpow_add_one two_pos.ne', ← Real.rpow_mul zero_le_two]
      congr 1; field_simp [hp1_ne]; ring
    rw [hlhs] at hpow_eq
    have hexp_eq : (p + 1) / (p - 1) * q = 2 * p / (p - 1) :=
      Real.rpow_right_inj zero_lt_two (by norm_num) |>.mp hpow_eq
    rw [SemilinearHeat.criticalGradientExponent_apply]
    have hmul := congrArg (· * (p - 1)) hexp_eq
    field_simp [hp1_ne, hp_add_pos.ne'] at hmul ⊢
    linarith
  · rintro rfl lam hlam
    rw [SemilinearHeat.criticalGradientExponent_apply,
      ← Real.rpow_add_one hlam.ne', ← Real.rpow_mul hlam.le]
    have hexp : (2 / (p - 1) + 1) * (2 * p / (p + 1)) = 2 * p / (p - 1) := by
      field_simp [hp1_ne, hp_add_pos.ne']; ring
    rw [hexp]; ring

end CriticalExponentUniqueness

/-! ### 2. Similarity Variables (`\eqref{equ:simiWU}`, `\eqref{equ:equinw}`, `\eqref{equ:selfw}`) -/

section RealSimilarityVariables

/-- Rescaled spatial domain $D_{a, s} = \{y \in \mathbb{R} \mid a + y e^{-s / 2} \in (L_-, L_+)\}$
at logarithmic time $s$ around a point $a \in \mathbb{R}$ (`Section 2`, line 97). -/
def similarityDomain (L_min L_max a s : ℝ) : Set ℝ :=
  {y : ℝ | a + y * Real.exp (-s / 2) ∈ Ioo L_min L_max}

theorem similarityDomain_def (L_min L_max a s : ℝ) :
    similarityDomain L_min L_max a s =
      {y : ℝ | a + y * Real.exp (-s / 2) ∈ Ioo L_min L_max} := rfl

@[simp, grind =]
theorem mem_similarityDomain_iff {L_min L_max a s y : ℝ} :
    y ∈ similarityDomain L_min L_max a s ↔
      a + y * Real.exp (-s / 2) ∈ Ioo L_min L_max := Iff.rfl

/-- Giga–Kohn similarity transformation (`\eqref{equ:simiWU}`):
$w_{a, T}(y, s) = e^{-s / (p - 1)} u(a + y e^{-s / 2}, T - e^{-s})$, corresponding to
$t = T - e^{-s}$ ($e^{-s} = T - t$, $s = -\log(T - t)$) and $x = a + y \sqrt{T - t}$. -/
def heatSimilarityTransform (p a T : ℝ) (u : ℝ → ℝ → ℝ) (y s : ℝ) : ℝ :=
  Real.exp (-s / (p - 1)) * u (a + y * Real.exp (-s / 2)) (T - Real.exp (-s))

theorem heatSimilarityTransform_def (p a T : ℝ) (u : ℝ → ℝ → ℝ) :
    heatSimilarityTransform p a T u =
      fun y s ↦ Real.exp (-s / (p - 1)) * u (a + y * Real.exp (-s / 2)) (T - Real.exp (-s)) :=
  rfl

@[simp, grind =]
theorem heatSimilarityTransform_apply (p a T : ℝ) (u : ℝ → ℝ → ℝ) (y s : ℝ) :
    heatSimilarityTransform p a T u y s =
      Real.exp (-s / (p - 1)) * u (a + y * Real.exp (-s / 2)) (T - Real.exp (-s)) := rfl

/-- Exact algebraic compatibility with `\eqref{equ:simiWU}`: when $t < T$, $s = -\log(T - t)$, and
$y = (x - a) / \sqrt{T - t}$, `heatSimilarityTransform p a T u y s` equals
$(T - t)^{1 / (p - 1)} u(x, t)$. -/
theorem heatSimilarityTransform_eq_of_coords {p a T x t : ℝ} (ht : t < T)
    (u : ℝ → ℝ → ℝ) :
    heatSimilarityTransform p a T u ((x - a) / √(T - t)) (-Real.log (T - t)) =
      (T - t) ^ (1 / (p - 1)) * u x t := by
  have hTt : 0 < T - t := sub_pos.mpr ht
  have hsqrt : 0 < √(T - t) := Real.sqrt_pos.mpr hTt
  simp only [heatSimilarityTransform_apply, neg_neg, Real.exp_log hTt, sub_sub_cancel]
  have hexp_half : Real.exp (Real.log (T - t) / 2) = √(T - t) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hTt]
    congr 1; ring
  have hexp_p : Real.exp (Real.log (T - t) / (p - 1)) = (T - t) ^ (1 / (p - 1)) := by
    rw [Real.rpow_def_of_pos hTt]
    congr 1; ring
  rw [hexp_half, hexp_p, div_mul_cancel₀ _ hsqrt.ne', add_sub_cancel]

/-- **Similarity PDE (`\eqref{equ:selfw}`, Section 5.2.1 line 843, and `\eqref{equ:equinw}`,
Section 2 line 99)**: if $u$ is a classical solution of
$\partial_t u = \partial_{xx} u + |u|^{p - 1} u + \beta |\partial_x u|^{2p / (p + 1)}$ on
$(L_-, L_+) \times (0, T)$ and $(x, t) \mapsto u(x, t)$ is Fréchet-differentiable at interior
points, then for every $s > -\log T$ ($T > 0$) and $y \in D_{a, s}$, $w = w_{a, T}$ satisfies
$$\partial_s w(y, s) = \partial_{yy} w(y, s) - \frac{1}{2} y \partial_y w(y, s) -
  \frac{w(y, s)}{p - 1} + |w(y, s)|^{p - 1} w(y, s) +
  \beta |\partial_y w(y, s)|^{\frac{2p}{p + 1}}.$$ -/
theorem heatSimilarityTransform_pde {L_min L_max T p β a y s : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hu : SemilinearHeat.IsClassicalGradientHeatSolution L_min L_max T p
      (SemilinearHeat.criticalGradientExponent p) β u₀ u)
    (hp : 1 < p) (hs : -Real.log T < s) (hy : y ∈ similarityDomain L_min L_max a s)
    (hdiff : DifferentiableAt ℝ (Function.uncurry u)
      (a + y * Real.exp (-s / 2), T - Real.exp (-s))) :
    DifferentiableAt ℝ (fun τ ↦ heatSimilarityTransform p a T u y τ) s ∧
    ContDiffAt ℝ 2 (fun η ↦ heatSimilarityTransform p a T u η s) y ∧
    deriv (fun τ ↦ heatSimilarityTransform p a T u y τ) s =
      deriv (deriv (fun η ↦ heatSimilarityTransform p a T u η s)) y -
        (1 / 2 : ℝ) * y * deriv (fun η ↦ heatSimilarityTransform p a T u η s) y -
        heatSimilarityTransform p a T u y s / (p - 1) +
        |heatSimilarityTransform p a T u y s| ^ (p - 1) *
          heatSimilarityTransform p a T u y s +
        β * |deriv (fun η ↦ heatSimilarityTransform p a T u η s) y| ^
          SemilinearHeat.criticalGradientExponent p := by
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
  have hp_add_pos : 0 < p + 1 := by linarith
  -- Spatial derivatives of w(·, s)
  set α : ℝ := Real.exp (-s / (p - 1))
  set r : ℝ := Real.exp (-s / 2)
  have hα_pos : 0 < α := Real.exp_pos _
  have hr_pos : 0 < r := Real.exp_pos _
  have hdy2 : ContDiffAt ℝ 2 (fun η ↦ heatSimilarityTransform p a T u η s) y := by
    have haff : ContDiffAt ℝ 2 (fun η : ℝ ↦ a + η * r) y :=
      contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have hcomp : ContDiffAt ℝ 2 ((fun ξ : ℝ ↦ u ξ t₀) ∘ fun η : ℝ ↦ a + η * r) y :=
      hdx2.comp y haff
    exact contDiffAt_const.mul hcomp
  have hdy1_at : ∀ η, DifferentiableAt ℝ (fun ξ ↦ u ξ t₀) (a + η * r) →
      deriv (fun ξ ↦ heatSimilarityTransform p a T u ξ s) η =
        α * r * deriv (fun ξ ↦ u ξ t₀) (a + η * r) := by
    intro η hdη
    have haff : HasDerivAt (fun ξ : ℝ ↦ a + ξ * r) r η := by
      simpa using ((hasDerivAt_id η).mul_const r).const_add a
    have hcomp : HasDerivAt ((fun ξ ↦ u ξ t₀) ∘ fun ξ ↦ a + ξ * r)
        (deriv (fun ξ ↦ u ξ t₀) (a + η * r) * r) η :=
      hdη.hasDerivAt.comp η haff
    have h2 : HasDerivAt (fun ξ ↦ α * u (a + ξ * r) t₀)
        (α * (deriv (fun ξ ↦ u ξ t₀) (a + η * r) * r)) η :=
      hcomp.const_mul α
    rw [show (fun ξ ↦ heatSimilarityTransform p a T u ξ s) = fun ξ ↦ α * u (a + ξ * r) t₀ from rfl,
      h2.deriv]
    ring
  have hdy1 : deriv (fun η ↦ heatSimilarityTransform p a T u η s) y =
      α * r * deriv (fun ξ ↦ u ξ t₀) x₀ :=
    hdy1_at y (hdx2.differentiableAt (by decide))
  have hdy2_eq : deriv (deriv (fun η ↦ heatSimilarityTransform p a T u η s)) y =
      α * r ^ 2 * deriv (deriv (fun ξ ↦ u ξ t₀)) x₀ := by
    have hev_u : ∀ᶠ ξ in 𝓝 x₀, DifferentiableAt ℝ (fun z ↦ u z t₀) ξ :=
      (hdx2.eventually (by decide)).mono fun ξ hξ ↦ hξ.differentiableAt (by decide)
    have hev_η : ∀ᶠ η in 𝓝 y, DifferentiableAt ℝ (fun z ↦ u z t₀) (a + η * r) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt).eventually hev_u
    have hcongr : deriv (fun η ↦ heatSimilarityTransform p a T u η s) =ᶠ[𝓝 y]
        fun η ↦ α * r * deriv (fun z ↦ u z t₀) (a + η * r) :=
      hev_η.mono hdy1_at
    rw [hcongr.deriv_eq]
    have hd_in : DifferentiableAt ℝ (deriv (fun z ↦ u z t₀)) x₀ :=
      (hdx2.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
    have haff : HasDerivAt (fun η : ℝ ↦ a + η * r) r y := by
      simpa using ((hasDerivAt_id y).mul_const r).const_add a
    have hcomp : HasDerivAt ((deriv (fun z ↦ u z t₀)) ∘ fun η ↦ a + η * r)
        (deriv (deriv (fun z ↦ u z t₀)) x₀ * r) y :=
      hd_in.hasDerivAt.comp y haff
    have h2 : HasDerivAt (fun η ↦ α * r * deriv (fun z ↦ u z t₀) (a + η * r))
        (α * r * (deriv (deriv (fun z ↦ u z t₀)) x₀ * r)) y :=
      hcomp.const_mul (α * r)
    rw [h2.deriv]; ring
  -- Time / s derivative of w(y, ·) via joint Fréchet differentiability of u at (x₀, t₀)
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
  have hu_curve : HasDerivAt (fun τ ↦ u (a + y * Real.exp (-τ / 2)) (T - Real.exp (-τ)))
      (-(1 / 2 : ℝ) * y * r * deriv (fun ξ ↦ u ξ t₀) x₀ +
        Real.exp (-s) * deriv (fun τ ↦ u x₀ τ) t₀) s := by
    have hpair : HasDerivAt (fun τ : ℝ ↦ (a + y * Real.exp (-τ / 2), T - Real.exp (-τ)))
        (-(1 / 2 : ℝ) * y * r, Real.exp (-s)) s := hcurve_x.prodMk hcurve_t
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s hpair
    refine hcomp.congr_deriv ?_
    have hdecomp : (-(1 / 2 : ℝ) * y * r, Real.exp (-s)) =
        (-(1 / 2 : ℝ) * y * r) • ((1 : ℝ), (0 : ℝ)) +
          Real.exp (-s) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, hLx, hLt, smul_eq_mul, smul_eq_mul]
  have hα_deriv : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ / (p - 1))) (-(α / (p - 1))) s := by
    have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1 : ℝ) s := (hasDerivAt_id s).neg
    have h1 : HasDerivAt (fun τ : ℝ ↦ -τ / (p - 1)) (-(1 / (p - 1))) s := by
      simpa [neg_div] using hneg.div_const (p - 1)
    exact h1.exp.congr_deriv (by dsimp [α]; ring)
  have hw_s : HasDerivAt (fun τ ↦ heatSimilarityTransform p a T u y τ)
      (-(α / (p - 1)) * u x₀ t₀ + α * (-(1 / 2 : ℝ) * y * r * deriv (fun ξ ↦ u ξ t₀) x₀ +
        Real.exp (-s) * deriv (fun τ ↦ u x₀ τ) t₀)) s :=
    hα_deriv.mul hu_curve
  refine ⟨hw_s.differentiableAt, hdy2, ?_⟩
  rw [hw_s.deriv, hdy2_eq, hdy1]
  have hr2 : r ^ 2 = Real.exp (-s) := by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hα_s : α * Real.exp (-s) = Real.exp (-p * s / (p - 1)) := by
    dsimp [α]; rw [← Real.exp_add]; congr 1; field_simp [hp1_ne]; ring
  have hw_p : |heatSimilarityTransform p a T u y s| ^ (p - 1) *
        heatSimilarityTransform p a T u y s =
      Real.exp (-p * s / (p - 1)) * (|u x₀ t₀| ^ (p - 1) * u x₀ t₀) := by
    simp only [heatSimilarityTransform_apply]
    change |α * u x₀ t₀| ^ (p - 1) * (α * u x₀ t₀) = _
    rw [abs_mul, abs_of_pos hα_pos, Real.mul_rpow hα_pos.le (abs_nonneg _)]
    have hα_pow : α ^ (p - 1) * α = Real.exp (-p * s / (p - 1)) := by
      dsimp [α]
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1; field_simp [hp1_ne]; ring
    calc
      α ^ (p - 1) * |u x₀ t₀| ^ (p - 1) * (α * u x₀ t₀)
          = (α ^ (p - 1) * α) * (|u x₀ t₀| ^ (p - 1) * u x₀ t₀) := by ring
      _ = Real.exp (-p * s / (p - 1)) * (|u x₀ t₀| ^ (p - 1) * u x₀ t₀) := by rw [hα_pow]
  have hw_grad : |α * r * deriv (fun ξ ↦ u ξ t₀) x₀| ^
        SemilinearHeat.criticalGradientExponent p =
      Real.exp (-p * s / (p - 1)) *
        |deriv (fun ξ ↦ u ξ t₀) x₀| ^ SemilinearHeat.criticalGradientExponent p := by
    rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_pos hr_pos,
      Real.mul_rpow (mul_pos hα_pos hr_pos).le (abs_nonneg _)]
    congr 1
    dsimp [α, r]
    rw [← Real.exp_add, ← Real.exp_mul]
    congr 1; field_simp [hp1_ne, hp_add_pos.ne']; ring
  rw [hw_p, hw_grad, hr2]
  have hw_val : heatSimilarityTransform p a T u y s = α * u x₀ t₀ := rfl
  rw [hw_val, heq]
  calc
    -(α / (p - 1)) * u x₀ t₀ + α * (-(1 / 2 : ℝ) * y * r * deriv (fun ξ ↦ u ξ t₀) x₀ +
        Real.exp (-s) * (deriv (deriv (fun ξ ↦ u ξ t₀)) x₀ + |u x₀ t₀| ^ (p - 1) * u x₀ t₀ +
          β * |deriv (fun ξ ↦ u ξ t₀) x₀| ^ SemilinearHeat.criticalGradientExponent p))
        = α * Real.exp (-s) * deriv (deriv (fun ξ ↦ u ξ t₀)) x₀ -
            (1 / 2 : ℝ) * y * (α * r * deriv (fun ξ ↦ u ξ t₀) x₀) -
            (α * u x₀ t₀) / (p - 1) +
            (α * Real.exp (-s)) * (|u x₀ t₀| ^ (p - 1) * u x₀ t₀) +
            β * ((α * Real.exp (-s)) *
              |deriv (fun ξ ↦ u ξ t₀) x₀| ^ SemilinearHeat.criticalGradientExponent p) := by ring
    _ = _ := by rw [hα_s]

/-- Specialization of `heatSimilarityTransform_pde` to $\beta = 0$ (`\eqref{equ:equinw}`,
Section 2 line 99). -/
theorem heatSimilarityTransform_pde_beta_zero {L_min L_max T p a y s : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hu : SemilinearHeat.IsClassicalGradientHeatSolution L_min L_max T p
      (SemilinearHeat.criticalGradientExponent p) 0 u₀ u)
    (hp : 1 < p) (hs : -Real.log T < s) (hy : y ∈ similarityDomain L_min L_max a s)
    (hdiff : DifferentiableAt ℝ (Function.uncurry u)
      (a + y * Real.exp (-s / 2), T - Real.exp (-s))) :
    deriv (fun τ ↦ heatSimilarityTransform p a T u y τ) s =
      deriv (deriv (fun η ↦ heatSimilarityTransform p a T u η s)) y -
        (1 / 2 : ℝ) * y * deriv (fun η ↦ heatSimilarityTransform p a T u η s) y -
        heatSimilarityTransform p a T u y s / (p - 1) +
        |heatSimilarityTransform p a T u y s| ^ (p - 1) *
          heatSimilarityTransform p a T u y s := by
  have h := (heatSimilarityTransform_pde hu hp hs hy hdiff).2.2
  simpa using h

/-- **Stationary logarithmic-variable ansatz identity (`\eqref{equ:Vz}`, Section 5.2.1 line 851)**:
for $w(y, s) = v(y / \sqrt{s})$ ($s > 0$, $z = y / \sqrt{s}$), if $v \in C^2(\mathbb{R})$, then
$w$ satisfies `\eqref{equ:selfw}` at $(y, s)$ if and only if $v$ satisfies
$$-\frac{z v'(z)}{2 s} = \frac{1}{s} v''(z) - \frac{z v'(z)}{2} - \frac{v(z)}{p - 1} +
  |v(z)|^{p - 1} v(z) + \frac{\beta}{s^{p / (p + 1)}} |v'(z)|^{\frac{2p}{p + 1}}.$$ -/
theorem logSimilarityAnsatz_pde {p β y s : ℝ} (hp : 1 < p) (hs : 0 < s) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) :
    let w : ℝ → ℝ → ℝ := fun η τ ↦ v (η / √τ)
    let z : ℝ := y / √s
    (deriv (fun τ ↦ w y τ) s =
        deriv (deriv (fun η ↦ w η s)) y - (1 / 2 : ℝ) * y * deriv (fun η ↦ w η s) y -
          w y s / (p - 1) + |w y s| ^ (p - 1) * w y s +
          β * |deriv (fun η ↦ w η s) y| ^ SemilinearHeat.criticalGradientExponent p) ↔
      (-z * deriv v z / (2 * s) =
        1 / s * deriv (deriv v) z - z * deriv v z / 2 - v z / (p - 1) +
          |v z| ^ (p - 1) * v z +
          β / s ^ (p / (p + 1)) * |deriv v z| ^ SemilinearHeat.criticalGradientExponent p) := by
  intro w z
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs
  have hp_add_pos : 0 < p + 1 := by linarith
  have hw_s : HasDerivAt (fun τ ↦ v (y / √τ)) (-z * deriv v z / (2 * s)) s := by
    have h1 : HasDerivAt (√·) (1 / (2 * √s)) s := Real.hasDerivAt_sqrt hs.ne'
    have h2 : HasDerivAt (fun τ : ℝ ↦ y / √τ) ((0 * √s - y * (1 / (2 * √s))) / (√s) ^ 2) s :=
      (hasDerivAt_const s y).div h1 hsqrt_pos.ne'
    have h2' : HasDerivAt (fun τ : ℝ ↦ y / √τ) (-(y * (1 / (2 * √s))) / (√s) ^ 2) s := by
      simpa only [zero_mul, zero_sub] using h2
    have hv_z : HasDerivAt v (deriv v z) z :=
      (hv.differentiable (by decide) z).hasDerivAt
    refine (hv_z.comp s h2').congr_deriv ?_
    dsimp [z]
    rw [Real.sq_sqrt hs.le]
    field_simp [hs.ne', hsqrt_pos.ne']
  have hw_y1_all : ∀ η, deriv (fun ξ ↦ v (ξ / √s)) η = (√s)⁻¹ * deriv v (η / √s) := by
    intro η
    have haff : HasDerivAt (fun ξ : ℝ ↦ ξ / √s) (√s)⁻¹ η := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id η).div_const √s
    have hv_η : HasDerivAt v (deriv v (η / √s)) (η / √s) :=
      (hv.differentiable (by decide) _).hasDerivAt
    have h2 : HasDerivAt (fun ξ ↦ v (ξ / √s)) (deriv v (η / √s) * (√s)⁻¹) η :=
      hv_η.comp η haff
    rw [h2.deriv]; ring
  have hw_y1 : deriv (fun η ↦ w η s) y = (√s)⁻¹ * deriv v z := hw_y1_all y
  have hw_y2 : deriv (deriv (fun η ↦ w η s)) y = 1 / s * deriv (deriv v) z := by
    have hcongr : deriv (fun η ↦ w η s) = fun η ↦ (√s)⁻¹ * deriv v (η / √s) :=
      funext hw_y1_all
    rw [hcongr]
    have hdv_diff : Differentiable ℝ (deriv v) := hv.differentiable_deriv_two
    have haff : HasDerivAt (fun ξ : ℝ ↦ ξ / √s) (√s)⁻¹ y := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const √s
    have hcomp : HasDerivAt (deriv v ∘ fun η : ℝ ↦ η / √s) (deriv (deriv v) z * (√s)⁻¹) y :=
      (hdv_diff z).hasDerivAt.comp y haff
    have h2 : HasDerivAt (fun η ↦ (√s)⁻¹ * deriv v (η / √s))
        ((√s)⁻¹ * (deriv (deriv v) z * (√s)⁻¹)) y :=
      hcomp.const_mul (√s)⁻¹
    rw [h2.deriv]
    have hsq : (√s)⁻¹ * (√s)⁻¹ = 1 / s := by
      rw [← mul_inv, Real.mul_self_sqrt hs.le, one_div]
    dsimp [z]; linear_combination deriv (deriv v) (y / √s) * hsq
  have hy_dw : (1 / 2 : ℝ) * y * ((√s)⁻¹ * deriv v z) = z * deriv v z / 2 := by
    dsimp [z]; ring
  have hgrad : |(√s)⁻¹ * deriv v z| ^ SemilinearHeat.criticalGradientExponent p =
      (s ^ (p / (p + 1)))⁻¹ * |deriv v z| ^ SemilinearHeat.criticalGradientExponent p := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos),
      Real.mul_rpow (inv_nonneg.mpr hsqrt_pos.le) (abs_nonneg _)]
    congr 1
    rw [Real.inv_rpow hsqrt_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
    congr 2
    rw [SemilinearHeat.criticalGradientExponent_apply]
    field_simp [hp_add_pos.ne']
  rw [hw_s.deriv, hw_y2, hw_y1, hy_dw, hgrad]
  have hβ_eq :
      β * ((s ^ (p / (p + 1)))⁻¹ * |deriv v z| ^ SemilinearHeat.criticalGradientExponent p) =
      β / s ^ (p / (p + 1)) * |deriv v z| ^ SemilinearHeat.criticalGradientExponent p := by ring
  rw [hβ_eq]

end RealSimilarityVariables

/-! ### 3. Open Blow-Up Profile Conjecture (`Conjecture 6`, `\label{equ:conjFb}`, lines 944–953) -/

section OpenConjecture

/-- Under Conjecture 6 (`SemilinearHeat.GradientSemilinearHeatProfileConjectureAt p β`,
`\eqref{equ:conjFb}`, lines 944–953) with `1 < p`, the conjectured blow-up solution satisfies the
self-similar origin blow-up rate `\lim_{t → T^-} (T - t)^{1/(p-1)} u(0, t) = (p - 1)^{-1/(p-1)}`
and diverges to `+∞` at `x = 0`. -/
theorem gradientBlowupProfileConjectureAt_origin_rate {p β : ℝ} (hp : 1 < p)
    (hconj : SemilinearHeat.GradientSemilinearHeatProfileConjectureAt p β) :
    ∃ T > 0, ∃ u : ℝ → ℝ → ℝ,
      Tendsto (fun t ↦ (T - t) ^ (1 / (p - 1)) * u 0 t) (𝓝[<] T)
        (𝓝 ((p - 1) ^ (-(1 / (p - 1))))) ∧
      Tendsto (fun t ↦ u 0 t) (𝓝[<] T) atTop := by
  obtain ⟨b, _, _, T, hT, _, u, _, _, hprof⟩ := hconj
  exact ⟨T, hT, u, hprof.tendsto_origin_rate, hprof.tendsto_origin_atTop hp⟩

end OpenConjecture

end Papers.arxiv_1403_7547
