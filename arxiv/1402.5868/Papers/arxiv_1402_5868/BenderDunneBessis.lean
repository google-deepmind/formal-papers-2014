module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos R. Handy, Daniel Vrinceanu, Rahul
   Gupta, "A Moments' Analysis of Quasi-Exactly Solvable Systems: A New Perspective on the
   Sextic Anharmonic and Bender-Dunne Potentials", arXiv:1402.5868v2 (17 Feb 2014),
   https://arxiv.org/abs/1402.5868, DOI: https://doi.org/10.1088/1751-8113/47/29/295203.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Papers.arxiv_1402_5868.BenderDunneHill

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Bender–Dunne Sextic Potential: Bessis Representation & Gamma Moments

This module formalizes the Bessis representation $\Phi(x) = x^\gamma e^{-x^4/4} \Psi(x)$ on
$(0, \infty)$, integration by parts on $(\varepsilon, \infty)$, vanishing of the
$\varepsilon \to 0^+$ boundary term for $\gamma > -\frac{1}{2}$, the three-term Bessis moment
recursion, the reduced $\xi = x^2$ orthogonal polynomial weight `bdWeight s`, its Gamma-function
moment evaluation, and Gram–Schmidt orthogonality.

## Main declarations

* `bd_bessis_ode`, `bd_bessis_ibp_Ioi_eps`, `bd_bessis_boundary_tendsto_zero`,
  `bd_bessis_moment_eq`: Bessis differential equation equivalence, integration by parts, boundary
  vanishing, and three-term moment recursion.
* `bdWeight`, `bdWeight_moment_eq_gamma`, `bdWeight_orthogonal`, `bdWeight_moment_mul_poly_eq`:
  reduced $\xi = x^2$ weight, Gamma moments, Gram–Schmidt orthogonality, and change-of-variables
  moment identity.
* `bdHillPoly_qes_bessis_ode`: Bessis differential equation satisfaction for truncated QES Hill
  polynomials.

## Source correspondence

Section 7, Eqs. (75)--(78) and Gamma-moment / orthogonal-polynomial relations of
`arXiv:1402.5868v2`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_1402_5868

private lemma bd_deriv_eqOn_open {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ U, f y = g y) {x : ℝ} (hx : x ∈ U) :
    deriv f x = deriv g x :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg)
/-! ### 4. Bessis Representation on `(0, ∞)` and Gamma Moments -/

/-- Bessis representation differential equation equivalence on `(0, ∞)` under
`Φ x = x ^ (2 * γ) * Ft x`. -/
theorem bd_bessis_ode {γ m E : ℝ} {Φ Ft : ℝ → ℝ}
    (hΦ : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = x ^ (2 * γ) * Ft x)
    (hFt : ContDiffOn ℝ 2 Ft (Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    x * deriv (deriv Ft) x + 2 * (γ + x ^ 4) * deriv Ft x +
        (2 * γ - m + 3) * x ^ 3 * Ft x + E * x * Ft x = 0 ↔
      x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
        (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x = 0 := by
  have hx2g_pos : 0 < x ^ (2 * γ) := Real.rpow_pos_of_pos hx (2 * γ)
  have hΦ' : deriv Φ x = 2 * γ * x ^ (2 * γ - 1) * Ft x + x ^ (2 * γ) * deriv Ft x := by
    rw [bd_deriv_eqOn_open isOpen_Ioi hΦ hx]
    exact bd_deriv_rpow_mul hFt hx
  have hΦ'' : deriv (deriv Φ) x =
      2 * γ * (2 * γ - 1) * x ^ (2 * γ - 2) * Ft x +
        4 * γ * x ^ (2 * γ - 1) * deriv Ft x + x ^ (2 * γ) * deriv (deriv Ft) x := by
    rw [bd_deriv_eqOn_open isOpen_Ioi (fun _ hy ↦ bd_deriv_eqOn_open isOpen_Ioi hΦ hy) hx]
    have h := bd_deriv_deriv_rpow_mul (α := 2 * γ) hFt hx
    linear_combination h
  have hcomb :
      x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
          (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x =
        x ^ (2 * γ) * (x * deriv (deriv Ft) x + 2 * (γ + x ^ 4) * deriv Ft x +
          (2 * γ - m + 3) * x ^ 3 * Ft x + E * x * Ft x) := by
    rw [hΦ'', hΦ', hΦ x hx, bd_rpow_sub_eq_div hx, bd_rpow_sub_two_eq_div hx]
    field_simp [hx.ne']
    ring
  rw [hcomb, mul_eq_zero, or_iff_right hx2g_pos.ne', eq_comm]

/-- Integration by parts on `[ε, ∞)` (`ε > 0`) for solutions `Φ` of the Bessis differential
equation, indexed by `r : ℕ` (corresponding to `ρ = r - 1 ≥ -1`). -/
theorem bd_bessis_ibp_Ioi_eps {γ m E ε : ℝ} (hε : 0 < ε) {Φ : ℝ → ℝ}
    (hΦ_cd : ContDiffOn ℝ 2 Φ (Set.Ioi (0 : ℝ)))
    (hΦ_decay : ∃ C a : ℝ, 0 < a ∧ ∀ x ∈ Set.Ici (1 : ℝ),
      |Φ x| ≤ C * Real.exp (-a * x) ∧ |deriv Φ x| ≤ C * Real.exp (-a * x))
    (hΦ_ode : ∀ x ∈ Set.Ioi (0 : ℝ),
      x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
        (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x = 0)
    (r : ℕ) :
    -((2 * ε ^ (2 * (r : ℝ) + 3) - 2 * (γ + (r : ℝ)) * ε ^ (2 * (r : ℝ) - 1)) * Φ ε +
      ε ^ (2 * (r : ℝ)) * deriv Φ ε) +
      (∫ x in Set.Ioi ε,
        ((r : ℝ) * (4 * (r : ℝ) - 2 + 4 * γ) * x ^ (2 * (r : ℝ) - 2) +
          E * x ^ (2 * (r : ℝ))) * Φ x) -
      ∫ x in Set.Ioi ε,
        (4 * (r : ℝ) + 2 * γ + m + 3) * x ^ (2 * (r : ℝ) + 2) * Φ x = 0 := by
  obtain ⟨C, a, ha, hdec⟩ := hΦ_decay
  have hΦ1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi (0 : ℝ)) :=
    hΦ_cd.deriv_of_isOpen isOpen_Ioi (by norm_num)
  let c₁ : ℝ := (r : ℝ) * (4 * (r : ℝ) - 2 + 4 * γ)
  let c₂ : ℝ := 4 * (r : ℝ) + 2 * γ + m + 3
  let g : ℝ → ℝ := fun x ↦
    -((2 * x ^ (2 * (r : ℝ) + 3) - 2 * (γ + (r : ℝ)) * x ^ (2 * (r : ℝ) - 1)) * Φ x +
      x ^ (2 * (r : ℝ)) * deriv Φ x)
  let f₁ : ℝ → ℝ := fun x ↦ (c₁ * x ^ (2 * (r : ℝ) - 2) + E * x ^ (2 * (r : ℝ))) * Φ x
  let f₂ : ℝ → ℝ := fun x ↦ c₂ * x ^ (2 * (r : ℝ) + 2) * Φ x
  have hg_deriv : ∀ x ∈ Set.Ici ε, HasDerivAt g (f₁ x - f₂ x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hε hx
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hΦ_diff : DifferentiableAt ℝ Φ x :=
      bd_contDiffOn_two_differentiableAt isOpen_Ioi hΦ_cd hx_pos
    have hΦ'_diff : DifferentiableAt ℝ (deriv Φ) x :=
      (hΦ1.differentiableOn (by decide)).differentiableAt (isOpen_Ioi.mem_nhds hx_pos)
    have hr1 : HasDerivAt (fun z : ℝ ↦ z ^ (2 * (r : ℝ) + 3))
        ((2 * (r : ℝ) + 3) * x ^ (2 * (r : ℝ) + 2)) x := by
      simpa [show 2 * (r : ℝ) + 3 - 1 = 2 * (r : ℝ) + 2 by ring] using
        Real.hasDerivAt_rpow_const (p := 2 * (r : ℝ) + 3) (Or.inl hx_ne)
    have hr2 : HasDerivAt (fun z : ℝ ↦ z ^ (2 * (r : ℝ) - 1))
        ((2 * (r : ℝ) - 1) * x ^ (2 * (r : ℝ) - 2)) x := by
      simpa [show 2 * (r : ℝ) - 1 - 1 = 2 * (r : ℝ) - 2 by ring] using
        Real.hasDerivAt_rpow_const (p := 2 * (r : ℝ) - 1) (Or.inl hx_ne)
    have hr3 : HasDerivAt (fun z : ℝ ↦ z ^ (2 * (r : ℝ)))
        ((2 * (r : ℝ)) * x ^ (2 * (r : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (p := 2 * (r : ℝ)) (Or.inl hx_ne)
    have hcoef : HasDerivAt
        (fun z : ℝ ↦ 2 * z ^ (2 * (r : ℝ) + 3) - 2 * (γ + (r : ℝ)) * z ^ (2 * (r : ℝ) - 1))
        (2 * ((2 * (r : ℝ) + 3) * x ^ (2 * (r : ℝ) + 2)) -
          2 * (γ + (r : ℝ)) * ((2 * (r : ℝ) - 1) * x ^ (2 * (r : ℝ) - 2))) x :=
      (hr1.const_mul 2).sub (hr2.const_mul (2 * (γ + (r : ℝ))))
    have hp : ∀ k : ℝ, x ^ (2 * (r : ℝ) - 1) * x ^ k = x ^ (2 * (r : ℝ) + k - 1) := fun k ↦ by
      rw [← Real.rpow_add hx_pos]; ring_nf
    have hode : x ^ (2 * (r : ℝ)) * deriv (deriv Φ) x +
        (-2 * γ * x ^ (2 * (r : ℝ) - 1) + 2 * x ^ (2 * (r : ℝ) + 3)) * deriv Φ x +
        ((-2 * γ - m + 3) * x ^ (2 * (r : ℝ) + 2) + E * x ^ (2 * (r : ℝ)) +
          2 * γ * x ^ (2 * (r : ℝ) - 2)) * Φ x = 0 := by
      have h1 := congrArg (x ^ (2 * (r : ℝ) - 1) * ·) (hΦ_ode x hx_pos)
      rw [mul_zero] at h1
      have hinv : x ^ (2 * (r : ℝ) - 1) * (2 * γ / x) = 2 * γ * x ^ (2 * (r : ℝ) - 2) := by
        have h := hp (-1)
        rw [Real.rpow_neg_one] at h
        calc x ^ (2 * (r : ℝ) - 1) * (2 * γ / x)
            = 2 * γ * (x ^ (2 * (r : ℝ) - 1) * x⁻¹) := by ring
        _ = 2 * γ * x ^ (2 * (r : ℝ) - 2) := by rw [h]; ring_nf
      calc x ^ (2 * (r : ℝ)) * deriv (deriv Φ) x +
            (-2 * γ * x ^ (2 * (r : ℝ) - 1) + 2 * x ^ (2 * (r : ℝ) + 3)) * deriv Φ x +
            ((-2 * γ - m + 3) * x ^ (2 * (r : ℝ) + 2) + E * x ^ (2 * (r : ℝ)) +
              2 * γ * x ^ (2 * (r : ℝ) - 2)) * Φ x
          = (x ^ (2 * (r : ℝ) - 1) * x ^ (1 : ℝ)) * deriv (deriv Φ) x +
              (-2 * γ * x ^ (2 * (r : ℝ) - 1) + 2 * (x ^ (2 * (r : ℝ) - 1) * x ^ (4 : ℝ))) *
                deriv Φ x +
              ((-2 * γ - m + 3) * (x ^ (2 * (r : ℝ) - 1) * x ^ (3 : ℝ)) +
                E * (x ^ (2 * (r : ℝ) - 1) * x ^ (1 : ℝ)) +
                x ^ (2 * (r : ℝ) - 1) * (2 * γ / x)) * Φ x := by
              rw [hp 1, hp 4, hp 3, hinv]; ring_nf
      _ = x ^ (2 * (r : ℝ) - 1) *
            (x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
              (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x) := by
              norm_num; ring
      _ = 0 := h1
    convert ((hcoef.mul hΦ_diff.hasDerivAt).add (hr3.mul hΦ'_diff.hasDerivAt)).neg using 1
    dsimp [f₁, f₂, c₁, c₂]
    linear_combination hode
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have ht1 := (bd_tendsto_Ici_rpow_mul_atTop_zero ha (fun x hx ↦ (hdec x hx).1)
      (2 * (r : ℝ) + 3)).const_mul 2
    have ht2 := (bd_tendsto_Ici_rpow_mul_atTop_zero ha (fun x hx ↦ (hdec x hx).1)
      (2 * (r : ℝ) - 1)).const_mul (2 * (γ + (r : ℝ)))
    have ht3 := bd_tendsto_Ici_rpow_mul_atTop_zero ha (fun x hx ↦ (hdec x hx).2) (2 * (r : ℝ))
    have hfun : g = fun x : ℝ ↦
        -(2 * (x ^ (2 * (r : ℝ) + 3) * Φ x) -
          2 * (γ + (r : ℝ)) * (x ^ (2 * (r : ℝ) - 1) * Φ x) +
          x ^ (2 * (r : ℝ)) * deriv Φ x) := by
      ext x; simp [g]; ring
    rw [hfun]
    simpa using ((ht1.sub ht2).add ht3).neg
  have hf1_int : IntegrableOn f₁ (Set.Ioi ε) := by
    have hA := (bd_integrableOn_Ioi_eps_rpow_mul hε hΦ_cd.continuousOn ha
      (fun x hx ↦ (hdec x hx).1) (2 * (r : ℝ) - 2)).const_mul c₁
    have hB := (bd_integrableOn_Ioi_eps_rpow_mul hε hΦ_cd.continuousOn ha
      (fun x hx ↦ (hdec x hx).1) (2 * (r : ℝ))).const_mul E
    have hfun : f₁ = fun x : ℝ ↦
        c₁ * (x ^ (2 * (r : ℝ) - 2) * Φ x) + E * (x ^ (2 * (r : ℝ)) * Φ x) := by
      ext x; simp [f₁]; ring
    rw [hfun]
    exact hA.add hB
  have hf2_int : IntegrableOn f₂ (Set.Ioi ε) := by
    have hA := (bd_integrableOn_Ioi_eps_rpow_mul hε hΦ_cd.continuousOn ha
      (fun x hx ↦ (hdec x hx).1) (2 * (r : ℝ) + 2)).const_mul c₂
    have hfun : f₂ = fun x : ℝ ↦ c₂ * (x ^ (2 * (r : ℝ) + 2) * Φ x) := by
      ext x; simp [f₂]; ring
    rw [hfun]
    exact hA
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv (hf1_int.sub hf2_int) hg_top
  rw [integral_sub hf1_int hf2_int, zero_sub] at hint
  have hgoal :
      -((2 * ε ^ (2 * (r : ℝ) + 3) - 2 * (γ + (r : ℝ)) * ε ^ (2 * (r : ℝ) - 1)) * Φ ε +
        ε ^ (2 * (r : ℝ)) * deriv Φ ε) +
      (∫ x in Set.Ioi ε, f₁ x) - ∫ x in Set.Ioi ε, f₂ x = 0 := by
    rw [add_sub_assoc, hint]
    dsimp [g]
    ring
  dsimp [f₁, f₂, c₁, c₂] at hgoal
  rw [← hgoal]

/-- Vanishing of the `ε → 0⁺` boundary term in the Bessis representation for `-1 / 2 < γ`
and all `r : ℕ`. -/
theorem bd_bessis_boundary_tendsto_zero {γ : ℝ} (hγ : -1 / 2 < γ) {Φ Ft : ℝ → ℝ}
    (hΦ : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = x ^ (2 * γ) * Ft x)
    (hFt_cd : ContDiffOn ℝ 2 Ft (Set.Icc (0 : ℝ) 1))
    (hFt_d0 : derivWithin Ft (Set.Icc (0 : ℝ) 1) 0 = 0)
    (r : ℕ) :
    Tendsto
      (fun ε : ℝ ↦
        (2 * ε ^ (2 * (r : ℝ) + 3) - 2 * (γ + (r : ℝ)) * ε ^ (2 * (r : ℝ) - 1)) * Φ ε +
          ε ^ (2 * (r : ℝ)) * deriv Φ ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hFt_ioo : ContDiffOn ℝ 2 Ft (Set.Ioo (0 : ℝ) 1) := hFt_cd.mono Ioo_subset_Icc_self
  have hderiv_ioo : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      deriv Φ ε = 2 * γ * ε ^ (2 * γ - 1) * Ft ε + ε ^ (2 * γ) * deriv Ft ε := by
    intro ε hε
    have heq : Φ =ᶠ[𝓝 ε] fun z : ℝ ↦ z ^ (2 * γ) * Ft z :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hε.1) hΦ
    have hFt_diff : DifferentiableAt ℝ Ft ε :=
      bd_contDiffOn_two_differentiableAt isOpen_Ioo hFt_ioo hε
    have hr : HasDerivAt (fun z : ℝ ↦ z ^ (2 * γ)) (2 * γ * ε ^ (2 * γ - 1)) ε := by
      simpa using Real.hasDerivAt_rpow_const (p := 2 * γ) (Or.inl hε.1.ne')
    exact heq.deriv_eq.trans (hr.mul hFt_diff.hasDerivAt).deriv
  have hsimpl : (fun ε : ℝ ↦
      (2 * ε ^ (2 * (r : ℝ) + 3) - 2 * (γ + (r : ℝ)) * ε ^ (2 * (r : ℝ) - 1)) * Φ ε +
        ε ^ (2 * (r : ℝ)) * deriv Φ ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦
        2 * ε ^ (2 * (r : ℝ) + 2 * γ + 3) * Ft ε -
          2 * (r : ℝ) * ε ^ (2 * (r : ℝ) + 2 * γ - 1) * Ft ε +
          ε ^ (2 * (r : ℝ) + 2 * γ) * deriv Ft ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hε0 : 0 < ε := hε.1
    rw [hΦ ε hε0, hderiv_ioo ε hε]
    have hp : ∀ a b : ℝ, ε ^ a * ε ^ b = ε ^ (a + b) := fun a b ↦ (Real.rpow_add hε0 a b).symm
    calc (2 * ε ^ (2 * (r : ℝ) + 3) - 2 * (γ + (r : ℝ)) * ε ^ (2 * (r : ℝ) - 1)) *
            (ε ^ (2 * γ) * Ft ε) +
          ε ^ (2 * (r : ℝ)) * (2 * γ * ε ^ (2 * γ - 1) * Ft ε + ε ^ (2 * γ) * deriv Ft ε)
        = 2 * (ε ^ (2 * (r : ℝ) + 3) * ε ^ (2 * γ)) * Ft ε -
            2 * (γ + (r : ℝ)) * (ε ^ (2 * (r : ℝ) - 1) * ε ^ (2 * γ)) * Ft ε +
            2 * γ * (ε ^ (2 * (r : ℝ)) * ε ^ (2 * γ - 1)) * Ft ε +
            (ε ^ (2 * (r : ℝ)) * ε ^ (2 * γ)) * deriv Ft ε := by ring
    _ = 2 * ε ^ (2 * (r : ℝ) + 2 * γ + 3) * Ft ε -
          2 * (r : ℝ) * ε ^ (2 * (r : ℝ) + 2 * γ - 1) * Ft ε +
          ε ^ (2 * (r : ℝ) + 2 * γ) * deriv Ft ε := by
        rw [hp, hp, hp, hp]; ring_nf
  rw [tendsto_congr' hsimpl]
  have hFt_c0 : Tendsto Ft (𝓝[>] (0 : ℝ)) (𝓝 (Ft 0)) :=
    (hFt_cd.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  have ht1 : Tendsto (fun ε : ℝ ↦ 2 * ε ^ (2 * (r : ℝ) + 2 * γ + 3) * Ft ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hp := bd_tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 * (r : ℝ) + 2 * γ + 3)
    simpa [mul_assoc] using (hp.mul hFt_c0).const_mul 2
  have ht2 : Tendsto (fun ε : ℝ ↦ 2 * (r : ℝ) * ε ^ (2 * (r : ℝ) + 2 * γ - 1) * Ft ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rcases r with _ | r'
    · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, tendsto_const_nhds]
    · have hp := bd_tendsto_rpow_nhdsGT_zero
        (by push_cast; linarith : 0 < 2 * ((r' + 1 : ℕ) : ℝ) + 2 * γ - 1)
      simpa [mul_assoc] using (hp.mul hFt_c0).const_mul (2 * ((r' + 1 : ℕ) : ℝ))
  have ht3 : Tendsto (fun ε : ℝ ↦ ε ^ (2 * (r : ℝ) + 2 * γ) * deriv Ft ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hFt1 : ContDiffOn ℝ 1 (derivWithin Ft (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
      hFt_cd.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by decide)
    obtain ⟨K, hLip⟩ := hFt1.exists_lipschitzOnWith one_ne_zero
      (convex_Icc (0 : ℝ) 1) isCompact_Icc
    have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ‖ε ^ (2 * (r : ℝ) + 2 * γ) * deriv Ft ε‖ ≤
          (K : ℝ) * ε ^ (2 * (r : ℝ) + 2 * γ + 1) := by
      intro ε hε
      have hε_icc : ε ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hε
      have hderiv_eq : deriv Ft ε = derivWithin Ft (Set.Icc (0 : ℝ) 1) ε :=
        (derivWithin_of_isOpen isOpen_Ioo hε).symm.trans
          (derivWithin_subset Ioo_subset_Icc_self (uniqueDiffWithinAt_Ioo hε)
            (hFt_cd.differentiableOn (by decide) ε hε_icc))
      have hdist : ‖deriv Ft ε‖ ≤ (K : ℝ) * ε := by
        have h := hLip.norm_sub_le hε_icc (left_mem_Icc.mpr zero_le_one)
        rw [← hderiv_eq, hFt_d0, sub_zero, sub_zero, Real.norm_of_nonneg hε.1.le] at h
        exact h
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]
      calc ε ^ (2 * (r : ℝ) + 2 * γ) * ‖deriv Ft ε‖
          ≤ ε ^ (2 * (r : ℝ) + 2 * γ) * ((K : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hdist (Real.rpow_nonneg hε.1.le _)
      _ = (K : ℝ) * (ε ^ (2 * (r : ℝ) + 2 * γ) * ε ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
      _ = (K : ℝ) * ε ^ (2 * (r : ℝ) + 2 * γ + 1) := by
            rw [← Real.rpow_add hε.1]
    have hlim : Tendsto (fun ε : ℝ ↦ (K : ℝ) * ε ^ (2 * (r : ℝ) + 2 * γ + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hp := bd_tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 * (r : ℝ) + 2 * γ + 1)
      simpa using hp.const_mul (K : ℝ)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound))
  simpa using (ht1.sub ht2).add ht3

/-- Integrability of `x ↦ x ^ (2 * k) * Φ x` on `(0, ∞)` for regular decaying Bessis functions. -/
theorem bd_integrableOn_Ioi_bessis_moment {γ : ℝ} (hγ : -1 / 2 < γ) {Φ Ft : ℝ → ℝ}
    (hΦ : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = x ^ (2 * γ) * Ft x)
    (hFt_cont : ContinuousOn Ft (Set.Icc (0 : ℝ) 1))
    (hΦ_cont : ContinuousOn Φ (Set.Ioi (0 : ℝ)))
    {C a : ℝ} (ha : 0 < a) (hdecay : ∀ x ∈ Set.Ici (1 : ℝ), |Φ x| ≤ C * Real.exp (-a * x))
    (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * Φ x) (Set.Ioi (0 : ℝ)) := by
  have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * Φ x) (Set.Ioi (1 : ℝ)) :=
    (bd_integrableOn_Ioi_eps_rpow_mul zero_lt_one hΦ_cont ha hdecay (2 * (k : ℝ))).congr_fun
      (fun x _ ↦ by dsimp only; rw [← Real.rpow_natCast x (2 * k)]; push_cast; rfl)
      measurableSet_Ioi
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hFt_cont
  have hexp_gt : (-1 : ℝ) < (2 * k : ℝ) + 2 * γ := by
    have hk0 : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hk0
    linarith
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ max M 0 * x ^ ((2 * k : ℝ) + 2 * γ))
      (Set.Ioc (0 : ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hexp_gt)).const_mul (max M 0)
  have hmeas_ioc : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (2 * k) * Φ x)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((continuous_pow (2 * k)).continuousOn.mul
      (hΦ_cont.mono fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦ hx.1)).aestronglyMeasurable
      measurableSet_Ioc
  have hint01 : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * Φ x) (Set.Ioc (0 : ℝ) 1) := by
    refine hint_rpow.mono' hmeas_ioc ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    rw [hΦ x hx0, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hx0.le,
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    have hFt_le : |Ft x| ≤ max M 0 := (hM x (Ioc_subset_Icc_self hx)).trans (le_max_left M 0)
    have hpow_eq : x ^ (2 * k) * x ^ (2 * γ) = x ^ ((2 * k : ℝ) + 2 * γ) := by
      rw [← Real.rpow_natCast x (2 * k), ← Real.rpow_add hx0]
      push_cast; rfl
    calc x ^ (2 * k) * (x ^ (2 * γ) * |Ft x|)
        = (x ^ (2 * k) * x ^ (2 * γ)) * |Ft x| := by ring
    _ = x ^ ((2 * k : ℝ) + 2 * γ) * |Ft x| := by rw [hpow_eq]
    _ ≤ x ^ ((2 * (k : ℝ)) + 2 * γ) * max M 0 :=
        mul_le_mul_of_nonneg_left hFt_le (Real.rpow_nonneg hx0.le _)
    _ = max M 0 * x ^ ((2 * k : ℝ) + 2 * γ) := mul_comm _ _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hint01.union hint1

/-- Three-term moment recursion on `(0, ∞)` for solutions `Φ` of the Bessis differential equation
with `-1 / 2 < γ`. -/
theorem bd_bessis_moment_eq {γ m E : ℝ} (hγ : -1 / 2 < γ) {Φ Ft : ℝ → ℝ}
    (hΦ : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = x ^ (2 * γ) * Ft x)
    (hFt_cd : ContDiffOn ℝ 2 Ft (Set.Ici (0 : ℝ)))
    (hFt_d0 : derivWithin Ft (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hΦ_decay : ∃ C a : ℝ, 0 < a ∧ ∀ x ∈ Set.Ici (1 : ℝ),
      |Φ x| ≤ C * Real.exp (-a * x) ∧ |deriv Φ x| ≤ C * Real.exp (-a * x))
    (hΦ_ode : ∀ x ∈ Set.Ioi (0 : ℝ),
      x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
        (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x = 0)
    (ρ : ℕ) :
    let ν : ℕ → ℝ := fun k ↦ ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Φ x
    (4 * (ρ : ℝ) + 2 * γ + m + 3) * ν (ρ + 1) =
      E * ν ρ + (ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ) * ν (ρ - 1) := by
  intro ν
  obtain ⟨C, a, ha, hdec⟩ := hΦ_decay
  have hFt_ioi : ContDiffOn ℝ 2 Ft (Set.Ioi (0 : ℝ)) := hFt_cd.mono Ioi_subset_Ici_self
  have hΦ_cd : ContDiffOn ℝ 2 Φ (Set.Ioi (0 : ℝ)) :=
    ((contDiffOn_fun_id.rpow_const_of_ne fun x hx ↦ (mem_Ioi.mp hx).ne').mul hFt_ioi).congr hΦ
  have hν_int : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * Φ x) (Set.Ioi (0 : ℝ)) :=
    fun k ↦ bd_integrableOn_Ioi_bessis_moment hγ hΦ
      (hFt_cd.continuousOn.mono Icc_subset_Ici_self) hΦ_cd.continuousOn ha
      (fun x hx ↦ (hdec x hx).1) k
  have hν_tend : ∀ k : ℕ,
      Tendsto (fun ε : ℝ ↦ ∫ x in Set.Ioi ε, x ^ (2 * k) * Φ x) (𝓝[>] (0 : ℝ)) (𝓝 (ν k)) :=
    fun k ↦ (hν_int k).continuousWithinAt_Ici_primitive_Ioi.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  let c₁ : ℝ := (ρ : ℝ) * (4 * (ρ : ℝ) - 2 + 4 * γ)
  let c₂ : ℝ := 4 * (ρ : ℝ) + 2 * γ + m + 3
  have h_ibp : ∀ ε ∈ Set.Ioi (0 : ℝ),
      -((2 * ε ^ (2 * (ρ : ℝ) + 3) - 2 * (γ + (ρ : ℝ)) * ε ^ (2 * (ρ : ℝ) - 1)) * Φ ε +
        ε ^ (2 * (ρ : ℝ)) * deriv Φ ε) +
        c₁ * (∫ x in Set.Ioi ε, x ^ (2 * (ρ - 1)) * Φ x) +
        E * (∫ x in Set.Ioi ε, x ^ (2 * ρ) * Φ x) -
        c₂ * (∫ x in Set.Ioi ε, x ^ (2 * (ρ + 1)) * Φ x) = 0 := by
    intro ε hε
    have hibp := bd_bessis_ibp_Ioi_eps hε hΦ_cd ⟨C, a, ha, hdec⟩ hΦ_ode ρ
    have hint1 : IntegrableOn (fun x : ℝ ↦ c₁ * (x ^ (2 * (ρ : ℝ) - 2) * Φ x)) (Set.Ioi ε) :=
      (bd_integrableOn_Ioi_eps_rpow_mul hε hΦ_cd.continuousOn ha
        (fun x hx ↦ (hdec x hx).1) (2 * (ρ : ℝ) - 2)).const_mul c₁
    have hint2 : IntegrableOn (fun x : ℝ ↦ E * (x ^ (2 * (ρ : ℝ)) * Φ x)) (Set.Ioi ε) :=
      (bd_integrableOn_Ioi_eps_rpow_mul hε hΦ_cd.continuousOn ha
        (fun x hx ↦ (hdec x hx).1) (2 * (ρ : ℝ))).const_mul E
    have hsplit1 :
        ∫ x in Set.Ioi ε,
          (c₁ * x ^ (2 * (ρ : ℝ) - 2) + E * x ^ (2 * (ρ : ℝ))) * Φ x =
        c₁ * (∫ x in Set.Ioi ε, x ^ (2 * (ρ - 1)) * Φ x) +
          E * (∫ x in Set.Ioi ε, x ^ (2 * ρ) * Φ x) := by
      have hfun : (fun x : ℝ ↦ (c₁ * x ^ (2 * (ρ : ℝ) - 2) + E * x ^ (2 * (ρ : ℝ))) * Φ x) =
          fun x : ℝ ↦ c₁ * (x ^ (2 * (ρ : ℝ) - 2) * Φ x) + E * (x ^ (2 * (ρ : ℝ)) * Φ x) := by
        ext x; ring
      rw [hfun, integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      congr 1
      · rcases ρ with _ | ρ'
        · simp [c₁]
        · congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          have hexp : ((2 * (ρ' + 1 - 1) : ℕ) : ℝ) = 2 * ((ρ' + 1 : ℕ) : ℝ) - 2 := by
            rw [Nat.add_sub_cancel]; push_cast; ring
          rw [← Real.rpow_natCast x (2 * (ρ' + 1 - 1)), hexp]
      · congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        have hexp : ((2 * ρ : ℕ) : ℝ) = 2 * (ρ : ℝ) := by push_cast; ring
        rw [← Real.rpow_natCast x (2 * ρ), hexp]
    have hsplit2 :
        ∫ x in Set.Ioi ε, c₂ * x ^ (2 * (ρ : ℝ) + 2) * Φ x =
        c₂ * ∫ x in Set.Ioi ε, x ^ (2 * (ρ + 1)) * Φ x := by
      have hfun : (fun x : ℝ ↦ c₂ * x ^ (2 * (ρ : ℝ) + 2) * Φ x) =
          fun x : ℝ ↦ c₂ * (x ^ (2 * (ρ : ℝ) + 2) * Φ x) := by
        ext x; ring
      rw [hfun, integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      have hexp : ((2 * (ρ + 1) : ℕ) : ℝ) = 2 * (ρ : ℝ) + 2 := by push_cast; ring
      rw [← Real.rpow_natCast x (2 * (ρ + 1)), hexp]
    have hibp' :
        -((2 * ε ^ (2 * (ρ : ℝ) + 3) - 2 * (γ + (ρ : ℝ)) * ε ^ (2 * (ρ : ℝ) - 1)) * Φ ε +
          ε ^ (2 * (ρ : ℝ)) * deriv Φ ε) +
        (c₁ * (∫ x in Set.Ioi ε, x ^ (2 * (ρ - 1)) * Φ x) +
          E * (∫ x in Set.Ioi ε, x ^ (2 * ρ) * Φ x)) -
        c₂ * (∫ x in Set.Ioi ε, x ^ (2 * (ρ + 1)) * Φ x) = 0 := by
      rw [← hsplit1, ← hsplit2]
      dsimp [c₁, c₂]
      rw [← hibp]
    linarith
  have hbd := bd_bessis_boundary_tendsto_zero hγ hΦ (hFt_cd.mono Icc_subset_Ici_self) hFt_d0 ρ
  have hlim : Tendsto
      (fun ε : ℝ ↦
        -((2 * ε ^ (2 * (ρ : ℝ) + 3) - 2 * (γ + (ρ : ℝ)) * ε ^ (2 * (ρ : ℝ) - 1)) * Φ ε +
          ε ^ (2 * (ρ : ℝ)) * deriv Φ ε) +
        c₁ * (∫ x in Set.Ioi ε, x ^ (2 * (ρ - 1)) * Φ x) +
        E * (∫ x in Set.Ioi ε, x ^ (2 * ρ) * Φ x) -
        c₂ * (∫ x in Set.Ioi ε, x ^ (2 * (ρ + 1)) * Φ x))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-0 + c₁ * ν (ρ - 1) + E * ν ρ - c₂ * ν (ρ + 1))) :=
    (((hbd.neg.add ((hν_tend (ρ - 1)).const_mul c₁)).add
      ((hν_tend ρ).const_mul E)).sub ((hν_tend (ρ + 1)).const_mul c₂))
  have hlim0 : Tendsto
      (fun ε : ℝ ↦
        -((2 * ε ^ (2 * (ρ : ℝ) + 3) - 2 * (γ + (ρ : ℝ)) * ε ^ (2 * (ρ : ℝ) - 1)) * Φ ε +
          ε ^ (2 * (ρ : ℝ)) * deriv Φ ε) +
        c₁ * (∫ x in Set.Ioi ε, x ^ (2 * (ρ - 1)) * Φ x) +
        E * (∫ x in Set.Ioi ε, x ^ (2 * ρ) * Φ x) -
        c₂ * (∫ x in Set.Ioi ε, x ^ (2 * (ρ + 1)) * Φ x))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun ε hε ↦ (h_ibp ε hε).symm)
  have heq := tendsto_nhds_unique hlim hlim0
  dsimp [c₁, c₂] at heq
  linarith

/-- The reduced `ξ = x ^ 2` orthogonal polynomial weight
`bdWeight s ξ = (ξ ^ (2 * s - 1) / 2) * Real.exp (-(ξ ^ 2 / 2))`. -/
noncomputable def bdWeight (s ξ : ℝ) : ℝ :=
  (ξ ^ (2 * s - 1) / 2) * Real.exp (-(ξ ^ 2 / 2))

/-- Definitional unfolding of `bdWeight`. -/
theorem bdWeight_def (s ξ : ℝ) :
    bdWeight s ξ = (ξ ^ (2 * s - 1) / 2) * Real.exp (-(ξ ^ 2 / 2)) :=
  rfl

/-- Application lemma for `bdWeight`. -/
@[simp, grind =]
theorem bdWeight_apply (s ξ : ℝ) :
    bdWeight s ξ = (ξ ^ (2 * s - 1) / 2) * Real.exp (-(ξ ^ 2 / 2)) :=
  rfl

/-- Gamma-function evaluation of the moments of `bdWeight s` on `(0, ∞)` for `0 < s`. -/
theorem bdWeight_moment_eq_gamma {s : ℝ} (hs : 0 < s) (ρ : ℕ) :
    ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ ρ * bdWeight s ξ =
      (1 / 4 : ℝ) * (2 : ℝ) ^ ((ρ : ℝ) / 2 + s) * Real.Gamma ((ρ : ℝ) / 2 + s) := by
  have hfun : Set.EqOn
      (fun ξ : ℝ ↦ ξ ^ ρ * bdWeight s ξ)
      (fun ξ : ℝ ↦
        (1 / 2 : ℝ) * (ξ ^ ((ρ : ℝ) + 2 * s - 1) * Real.exp (-(1 / 2 : ℝ) * ξ ^ (2 : ℝ))))
      (Set.Ioi (0 : ℝ)) := by
    intro ξ hξ
    dsimp only
    have hexp_eq : -(ξ ^ 2 / 2) = -(1 / 2 : ℝ) * ξ ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    rw [bdWeight_apply, hexp_eq]
    calc ξ ^ ρ * (ξ ^ (2 * s - 1) / 2 * Real.exp (-(1 / 2 : ℝ) * ξ ^ (2 : ℝ)))
        = (1 / 2 : ℝ) * ((ξ ^ (ρ : ℝ) * ξ ^ (2 * s - 1)) *
            Real.exp (-(1 / 2 : ℝ) * ξ ^ (2 : ℝ))) := by
          rw [Real.rpow_natCast]; ring
    _ = (1 / 2 : ℝ) * (ξ ^ ((ρ : ℝ) + 2 * s - 1) * Real.exp (-(1 / 2 : ℝ) * ξ ^ (2 : ℝ))) := by
          rw [← Real.rpow_add hξ, show (ρ : ℝ) + (2 * s - 1) = (ρ : ℝ) + 2 * s - 1 by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]
  have hq : -1 < (ρ : ℝ) + 2 * s - 1 := by
    have hρ : (0 : ℝ) ≤ (ρ : ℝ) := Nat.cast_nonneg ρ
    linarith
  rw [integral_rpow_mul_exp_neg_mul_rpow two_pos hq (by norm_num : (0 : ℝ) < 1 / 2)]
  have harg : ((ρ : ℝ) + 2 * s - 1 + 1) / 2 = (ρ : ℝ) / 2 + s := by ring
  have h2pow : (1 / 2 : ℝ) ^ (-((ρ : ℝ) / 2 + s)) = (2 : ℝ) ^ ((ρ : ℝ) / 2 + s) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
  have harg2 : -((ρ : ℝ) + 2 * s - 1 + 1) / 2 = -((ρ : ℝ) / 2 + s) := by ring
  rw [harg, harg2, h2pow]
  ring

/-- Integrability of `ξ ↦ ξ ^ k * bdWeight s ξ` on `(0, ∞)` for `0 < s`. -/
theorem integrableOn_Ioi_pow_mul_bdWeight {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IntegrableOn (fun ξ : ℝ ↦ ξ ^ k * bdWeight s ξ) (Set.Ioi (0 : ℝ)) := by
  have hq : -1 < (k : ℝ) + 2 * s - 1 := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hint : IntegrableOn
      (fun ξ : ℝ ↦
        (1 / 2 : ℝ) * (ξ ^ ((k : ℝ) + 2 * s - 1) * Real.exp (-(1 / 2 : ℝ) * ξ ^ (2 : ℝ))))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hq two_pos (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (1 / 2)
  refine hint.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi
  dsimp only
  have hexp_eq : -(ξ ^ 2 / 2) = -(1 / 2 : ℝ) * ξ ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
  rw [bdWeight_apply, hexp_eq]
  calc (1 / 2 : ℝ) * (ξ ^ ((k : ℝ) + 2 * s - 1) * Real.exp (-(1 / 2 : ℝ) * ξ ^ (2 : ℝ)))
      = (1 / 2 : ℝ) * ((ξ ^ (k : ℝ) * ξ ^ (2 * s - 1)) *
          Real.exp (-(1 / 2 : ℝ) * ξ ^ (2 : ℝ))) := by
        rw [← Real.rpow_add hξ, show (k : ℝ) + (2 * s - 1) = (k : ℝ) + 2 * s - 1 by ring]
  _ = ξ ^ k * (ξ ^ (2 * s - 1) / 2 * Real.exp (-(1 / 2 : ℝ) * ξ ^ (2 : ℝ))) := by
        rw [Real.rpow_natCast]; ring

/-- Strict positivity of the integral on `(0, ∞)` for a continuous nonnegative function
strictly positive at some point of `(0, ∞)`. -/
theorem bd_integral_Ioi_pos_of_nonneg_of_pos {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)))
    (hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)))
    (hf_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioi (0 : ℝ)) (hx₀_pos : 0 < f x₀) :
    0 < ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hopen : ∀ᶠ z in 𝓝 x₀, 0 < f z ∧ 0 < z :=
    ((hf_cont.continuousAt (isOpen_Ioi.mem_nhds hx₀)).eventually
      (isOpen_Ioi.mem_nhds hx₀_pos)).and (isOpen_Ioi.mem_nhds hx₀)
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ z, |z - x₀| < δ → 0 < f z ∧ 0 < z :=
    Metric.eventually_nhds_iff.mp hopen
  let a₁ : ℝ := x₀ - δ / 2
  let b₁ : ℝ := x₀ + δ / 2
  have ha₁ : a₁ = x₀ - δ / 2 := rfl
  have hb₁ : b₁ = x₀ + δ / 2 := rfl
  have hab₁ : a₁ < b₁ := by linarith
  have hsub₁ : Set.Ioc a₁ b₁ ⊆ Set.Ioi (0 : ℝ) := fun z hz ↦
    (hδ z (abs_sub_lt_iff.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩)).2
  have hint_pos : 0 < ∫ z in Set.Ioc a₁ b₁, f z := by
    rw [← intervalIntegral.integral_of_le hab₁.le]
    have hcont_icc : ContinuousOn f (Set.Icc a₁ b₁) :=
      hf_cont.mono fun z hz ↦
        (hδ z (abs_sub_lt_iff.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩)).2
    have hnonneg_ioc : ∀ z ∈ Set.Ioc a₁ b₁, 0 ≤ f z := fun z hz ↦
      (hδ z (abs_sub_lt_iff.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩)).1.le
    exact intervalIntegral.integral_pos hab₁ hcont_icc hnonneg_ioc
      ⟨x₀, ⟨by linarith, by linarith⟩, hx₀_pos⟩
  have hnonneg : 0 ≤ ∫ z in Set.Ioi (0 : ℝ) \ Set.Ioc a₁ b₁, f z :=
    setIntegral_nonneg (measurableSet_Ioi.diff measurableSet_Ioc) fun z hz ↦ hf_nonneg z hz.1
  have hsdiff := setIntegral_sdiff measurableSet_Ioc hf_int hsub₁
  linarith

/-- Gram–Schmidt orthogonal polynomial system existence for `bdWeight s` on `(0, ∞)` when
`0 < s`. -/
theorem bdWeight_orthogonal {s : ℝ} (hs : 0 < s) :
    IsMonicOrthogonalOn (Set.Ioi (0 : ℝ)) (bdWeight s)
      (gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bdWeight s))
      (gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bdWeight s)) := by
  refine isMonicOrthogonalOn_gramSchmidt (Set.Ioi (0 : ℝ)) (bdWeight s)
    (integrableOn_Ioi_pow_mul_bdWeight hs) ?_
  intro Q hQ
  have hinf : (Set.Ioo (1 : ℝ) 2).Infinite := Set.Ioo_infinite one_lt_two
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_not_root⟩ := (hinf.sdiff Q.roots.toFinset.finite_toSet).nonempty
  have hξ₀_ne : Q.eval ξ₀ ≠ 0 := fun heval ↦
    hξ₀_not_root (by simp [Multiset.mem_toFinset, mem_roots hQ, heval])
  have hw_pos : ∀ ξ ∈ Set.Ioi (0 : ℝ), 0 < bdWeight s ξ := fun ξ hξ ↦ by
    rw [bdWeight_apply]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos hξ _) two_pos) (Real.exp_pos _)
  have hw_cont : ContinuousOn (bdWeight s) (Set.Ioi (0 : ℝ)) :=
    ((continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (mem_Ioi.mp hξ).ne').div_const 2).mul
      (Real.continuous_exp.comp ((continuous_pow 2).div_const (2 : ℝ)).neg).continuousOn
  have hcont : ContinuousOn (fun ξ : ℝ ↦ (Q.eval ξ) ^ 2 * bdWeight s ξ) (Set.Ioi (0 : ℝ)) :=
    (Q.continuous.pow 2).continuousOn.mul hw_cont
  have hint_all : IntegrableOn (fun ξ : ℝ ↦ (Q.eval ξ) ^ 2 * bdWeight s ξ) (Set.Ioi (0 : ℝ)) := by
    have hfun : (fun ξ : ℝ ↦ (Q.eval ξ) ^ 2 * bdWeight s ξ) =
        fun ξ : ℝ ↦ ∑ k ∈ Finset.range ((Q ^ 2).natDegree + 1),
          (Q ^ 2).coeff k * (ξ ^ k * bdWeight s ξ) := by
      ext ξ
      rw [sq, ← eval_mul, ← sq, (Q ^ 2).eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfun]
    exact integrable_finsetSum _ fun k _ ↦
      (integrableOn_Ioi_pow_mul_bdWeight hs k).const_mul ((Q ^ 2).coeff k)
  exact bd_integral_Ioi_pos_of_nonneg_of_pos hint_all hcont
    (fun ξ hξ ↦ mul_nonneg (sq_nonneg _) (hw_pos ξ hξ).le)
    (lt_trans zero_lt_one hξ₀_mem.1)
    (mul_pos (sq_pos_of_ne_zero hξ₀_ne) (hw_pos ξ₀ (lt_trans zero_lt_one hξ₀_mem.1)))

/-- Change-of-variables moment identity relating the reduced `ξ = x ^ 2` orthogonal polynomial
moment `∫ ξ in Set.Ioi 0, ξ ^ i * Q.eval ξ * bdWeight s ξ` to the Bessis moment
`∫ x in Set.Ioi 0, x ^ (2 * i) * (x ^ (2 * (2 * s - 1 / 2)) * exp (-(x ^ 4 / 2)) * Q (x ^ 2))`.
-/
theorem bdWeight_moment_mul_poly_eq {s : ℝ} (Q : ℝ[X]) (i : ℕ) :
    ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ i * Q.eval ξ * bdWeight s ξ =
      ∫ x in Set.Ioi (0 : ℝ),
        x ^ (2 * i) *
          (x ^ (2 * (2 * s - 1 / 2)) * Real.exp (-(x ^ 4 / 2)) * Q.eval (x ^ 2)) := by
  have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext ξ
    refine ⟨?_, fun hξ ↦ ⟨Real.sqrt ξ, Real.sqrt_pos.mpr hξ, Real.sq_sqrt hξ.le⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact sq_pos_of_pos hx
  have hinj : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi (0 : ℝ)) :=
    fun x hx y hy hxy ↦ (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp hxy
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * x) (Set.Ioi (0 : ℝ)) x := fun x _ ↦ by
    convert (hasDerivAt_pow 2 x).hasDerivWithinAt using 1
    ring
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun ξ ↦ ξ ^ i * Q.eval ξ * bdWeight s ξ)
  rw [himg] at hchg
  rw [hchg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hx), bdWeight_apply]
  have hrpow : (x ^ 2) ^ (2 * s - 1) = x ^ (4 * s - 2) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    congr 1; ring
  have hxmul : x * x ^ (4 * s - 2) = x ^ (2 * (2 * s - 1 / 2)) := by
    calc x * x ^ (4 * s - 2)
        = x ^ (1 : ℝ) * x ^ (4 * s - 2) := by rw [Real.rpow_one]
    _ = x ^ (1 + (4 * s - 2)) := (Real.rpow_add hx 1 (4 * s - 2)).symm
    _ = x ^ (2 * (2 * s - 1 / 2)) := by congr 1; ring
  have hexp : -((x ^ 2) ^ 2 / 2) = -(x ^ 4 / 2) := by ring
  rw [hrpow, hexp]
  calc 2 * x * ((x ^ 2) ^ i * Q.eval (x ^ 2) * (x ^ (4 * s - 2) / 2 * Real.exp (-(x ^ 4 / 2))))
      = (x ^ 2) ^ i * ((x * x ^ (4 * s - 2)) * Real.exp (-(x ^ 4 / 2)) * Q.eval (x ^ 2)) := by
        ring
  _ = x ^ (2 * i) * (x ^ (2 * (2 * s - 1 / 2)) * Real.exp (-(x ^ 4 / 2)) * Q.eval (x ^ 2)) := by
        rw [hxmul, ← pow_mul]

/-- When `bdHillCoeff γ m E (n₀ + 1) = 0` under `-1 / 2 < γ` and `4 * n₀ + 2 * γ + m + 3 = 0`,
the truncated Hill polynomial `H = ∑ k ∈ range (n₀ + 1), C (bdHillCoeff γ m E k) * X ^ k`
yields an exact solution `Φ x = x ^ (2 * γ) * exp (-(x ^ 4 / 2)) * H.eval (x ^ 2)` of the
Bessis differential equation on `(0, ∞)`. -/
theorem bdHillPoly_qes_bessis_ode {γ m E : ℝ} (hγ : -1 / 2 < γ) (n₀ : ℕ)
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0)
    (hzero : bdHillCoeff γ m E (n₀ + 1) = 0) :
    let H : ℝ[X] := ∑ k ∈ Finset.range (n₀ + 1), C (bdHillCoeff γ m E k) * X ^ k
    H ≠ 0 ∧ H.natDegree ≤ n₀ ∧
      ∀ x ∈ Set.Ioi (0 : ℝ),
        let Φ : ℝ → ℝ := fun y ↦ y ^ (2 * γ) * Real.exp (-(y ^ 4 / 2)) * H.eval (y ^ 2)
        x * deriv (deriv Φ) x + 2 * (-γ + x ^ 4) * deriv Φ x +
          (-2 * γ - m + 3) * x ^ 3 * Φ x + E * x * Φ x + (2 * γ / x) * Φ x = 0 := by
  intro H
  have hH0 : H.coeff 0 = 1 := by
    have hsum : ∀ m' : ℕ,
        (∑ k ∈ Finset.range (m' + 1), C (bdHillCoeff γ m E k) * X ^ k).coeff 0 = 1 := by
      intro m'
      induction m' with
      | zero => simp
      | succ m' ih =>
        rw [Finset.sum_range_succ, coeff_add, ih, coeff_C_mul_X_pow]
        simp
    exact hsum n₀
  have hH_ne : H ≠ 0 := fun h ↦ by simp [h] at hH0
  have hH_deg : H.natDegree ≤ n₀ := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  refine ⟨hH_ne, hH_deg, fun x hx ↦ ?_⟩
  let c : ℕ → ℝ := bdHillCoeff γ m E
  let g : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range (n₀ + 1), c k * y ^ (2 * k)
  let g₁ : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range (n₀ + 1), c k * ((2 * k : ℕ) : ℝ) * y ^ (2 * k - 1)
  let g₂ : ℝ → ℝ := fun y ↦
    ∑ k ∈ Finset.range (n₀ + 1),
      c k * ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * y ^ (2 * k - 2)
  let Ft : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 4 / 2)) * g y
  have hg_eq : ∀ y : ℝ, H.eval (y ^ 2) = g y := fun y ↦ by
    dsimp only [H, g, c]
    change (evalRingHom (y ^ 2)) (∑ k ∈ Finset.range (n₀ + 1), C (bdHillCoeff γ m E k) * X ^ k) =
      ∑ k ∈ Finset.range (n₀ + 1), bdHillCoeff γ m E k * y ^ (2 * k)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [← pow_mul]
  have hw : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.exp (-(z ^ 4 / 2)))
        (-2 * y ^ 3 * Real.exp (-(y ^ 4 / 2))) y := by
    intro y
    have hp : HasDerivAt (fun z : ℝ ↦ -(z ^ 4 / 2)) (-2 * y ^ 3) y := by
      convert ((hasDerivAt_pow 4 y).div_const 2).neg using 1
      ring
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-(y ^ 4 / 2))).comp y hp
  have hg₁ : ∀ y : ℝ, HasDerivAt g (g₁ y) y := fun y ↦ by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    convert (hasDerivAt_pow (2 * k) y).const_mul (c k) using 1
    ring
  have hg₂ : ∀ y : ℝ, HasDerivAt g₁ (g₂ y) y := fun y ↦ by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hfun : (fun z : ℝ ↦ c k * ((2 * k : ℕ) : ℝ) * z ^ (2 * k - 1)) =
        fun z : ℝ ↦ (c k * ((2 * k : ℕ) : ℝ)) * z ^ (2 * k - 1) := by
      ext z; ring
    rw [hfun]
    convert (hasDerivAt_pow (2 * k - 1) y).const_mul (c k * ((2 * k : ℕ) : ℝ)) using 1
    rw [show 2 * k - 1 - 1 = 2 * k - 2 by rfl]
    ring
  have hFt' : ∀ y : ℝ,
      deriv Ft y = Real.exp (-(y ^ 4 / 2)) * (g₁ y - 2 * y ^ 3 * g y) := fun y ↦ by
    have hd := (hw y).mul (hg₁ y)
    exact hd.deriv.trans (by ring)
  have hFt'' : deriv (deriv Ft) x =
      Real.exp (-(x ^ 4 / 2)) * (g₂ x - 4 * x ^ 3 * g₁ x + (-6 * x ^ 2 + 4 * x ^ 6) * g x) := by
    rw [bd_deriv_eqOn_open isOpen_univ (fun y _ ↦ hFt' y) (mem_univ x)]
    have hp3 : HasDerivAt (fun z : ℝ ↦ 2 * z ^ 3) (6 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul 2 using 1
      ring
    have hd_inner : HasDerivAt (fun z : ℝ ↦ g₁ z - 2 * z ^ 3 * g z)
        (g₂ x - (6 * x ^ 2 * g x + 2 * x ^ 3 * g₁ x)) x :=
      (hg₂ x).sub (hp3.mul (hg₁ x))
    exact ((hw x).mul hd_inner).deriv.trans (by ring)
  have hFt_cd : ContDiffOn ℝ 2 Ft (Set.Ioi (0 : ℝ)) := by
    have h1 : ContDiff ℝ 2 (fun y : ℝ ↦ Real.exp (-(y ^ 4 / 2))) :=
      Real.contDiff_exp.comp (((contDiff_id.pow 4).div_const 2).neg)
    have h2 : ContDiff ℝ 2 g :=
      ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow (2 * k))
    exact (h1.mul h2).contDiffOn
  have hode_equiv := bd_bessis_ode (γ := γ) (m := m) (E := E)
    (Φ := fun y ↦ y ^ (2 * γ) * Real.exp (-(y ^ 4 / 2)) * H.eval (y ^ 2))
    (fun y _ ↦ by rw [hg_eq y, mul_assoc]) hFt_cd hx
  change x * deriv (deriv (fun y ↦ y ^ (2 * γ) * Real.exp (-(y ^ 4 / 2)) * H.eval (y ^ 2))) x +
      2 * (-γ + x ^ 4) * deriv (fun y ↦ y ^ (2 * γ) * Real.exp (-(y ^ 4 / 2)) * H.eval (y ^ 2)) x +
      (-2 * γ - m + 3) * x ^ 3 * (x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * H.eval (x ^ 2)) +
      E * x * (x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * H.eval (x ^ 2)) +
      (2 * γ / x) * (x ^ (2 * γ) * Real.exp (-(x ^ 4 / 2)) * H.eval (x ^ 2)) = 0
  rw [← hode_equiv]
  have hsum_zero :
      x * g₂ x + (2 * γ - 2 * x ^ 4) * g₁ x + (E * x + 4 * (n₀ : ℝ) * x ^ 3) * g x = 0 := by
    have hcomb_sum :
        x * g₂ x + (2 * γ - 2 * x ^ 4) * g₁ x + (E * x + 4 * (n₀ : ℝ) * x ^ 3) * g x =
          (∑ k ∈ Finset.range (n₀ + 1),
            c k * ((k : ℝ) * (4 * (k : ℝ) + 4 * γ - 2)) * x ^ (2 * k - 1)) +
          (∑ k ∈ Finset.range (n₀ + 1), E * c k * x ^ (2 * k + 1)) +
          (∑ k ∈ Finset.range (n₀ + 1),
            c k * (4 * (n₀ : ℝ) - 4 * (k : ℝ)) * x ^ (2 * k + 3)) := by
      simp only [g, g₁, g₂, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases k with _ | j
      · simp; ring
      · have hp1 : x * x ^ (2 * (j + 1) - 2) = x ^ (2 * (j + 1) - 1) := by
          have hexp : 2 * (j + 1) - 1 = (2 * (j + 1) - 2) + 1 := by omega
          rw [hexp, pow_succ']
        have hp2 : x ^ 4 * x ^ (2 * (j + 1) - 1) = x ^ (2 * (j + 1) + 3) := by
          have hexp : 2 * (j + 1) + 3 = 4 + (2 * (j + 1) - 1) := by omega
          rw [hexp, pow_add]
        have hp3 : x * x ^ (2 * (j + 1)) = x ^ (2 * (j + 1) + 1) := by rw [pow_succ']
        have hp4 : x ^ 3 * x ^ (2 * (j + 1)) = x ^ (2 * (j + 1) + 3) := by
          rw [← pow_add, show 3 + 2 * (j + 1) = 2 * (j + 1) + 3 by ring]
        have hcast : ((2 * (j + 1) - 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by
          rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; push_cast; ring
        have ht1 : x * (c (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * ((2 * (j + 1) - 1 : ℕ) : ℝ) *
              x ^ (2 * (j + 1) - 2)) =
            c (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * ((2 * (j + 1) - 1 : ℕ) : ℝ) *
              x ^ (2 * (j + 1) - 1) := by
          rw [← hp1]; ring
        have ht2 : x ^ 4 * (c (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * x ^ (2 * (j + 1) - 1)) =
            c (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * x ^ (2 * (j + 1) + 3) := by
          rw [← hp2]; ring
        have ht3 : x * (c (j + 1) * x ^ (2 * (j + 1))) = c (j + 1) * x ^ (2 * (j + 1) + 1) := by
          rw [← hp3]; ring
        have ht4 : x ^ 3 * (c (j + 1) * x ^ (2 * (j + 1))) =
            c (j + 1) * x ^ (2 * (j + 1) + 3) := by
          rw [← hp4]; ring
        have hstep1 :
            x * (c (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * ((2 * (j + 1) - 1 : ℕ) : ℝ) *
                x ^ (2 * (j + 1) - 2)) +
              (2 * γ - 2 * x ^ 4) *
                (c (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * x ^ (2 * (j + 1) - 1)) +
              (E * x + 4 * (n₀ : ℝ) * x ^ 3) * (c (j + 1) * x ^ (2 * (j + 1))) =
            x * (c (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * ((2 * (j + 1) - 1 : ℕ) : ℝ) *
                x ^ (2 * (j + 1) - 2)) +
              2 * γ * (c (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * x ^ (2 * (j + 1) - 1)) -
              2 * (x ^ 4 * (c (j + 1) * ((2 * (j + 1) : ℕ) : ℝ) * x ^ (2 * (j + 1) - 1))) +
              E * (x * (c (j + 1) * x ^ (2 * (j + 1)))) +
              4 * (n₀ : ℝ) * (x ^ 3 * (c (j + 1) * x ^ (2 * (j + 1)))) := by
          ring
        rw [hstep1, ht1, ht2, ht3, ht4, hcast]
        push_cast
        ring
    rw [hcomb_sum]
    have hS1 : (∑ k ∈ Finset.range (n₀ + 1),
          c k * ((k : ℝ) * (4 * (k : ℝ) + 4 * γ - 2)) * x ^ (2 * k - 1)) =
        ∑ j ∈ Finset.range (n₀ + 1),
          c (j + 1) * (((j + 1 : ℕ) : ℝ) * (4 * γ + 4 * (j : ℝ) + 2)) * x ^ (2 * j + 1) := by
      rw [Finset.sum_range_succ']
      simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
      rw [Finset.sum_range_succ]
      have hlast : c (n₀ + 1) * (((n₀ + 1 : ℕ) : ℝ) * (4 * γ + 4 * (n₀ : ℝ) + 2)) *
          x ^ (2 * n₀ + 1) = 0 := by
        dsimp only [c]
        rw [hzero, zero_mul, zero_mul]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [hexp]
      push_cast
      ring
    have hS3 : (∑ k ∈ Finset.range (n₀ + 1),
          c k * (4 * (n₀ : ℝ) - 4 * (k : ℝ)) * x ^ (2 * k + 3)) =
        ∑ k ∈ Finset.range n₀,
          c k * (4 * (n₀ : ℝ) - 4 * (k : ℝ)) * x ^ (2 * k + 3) := by
      rw [Finset.sum_range_succ]
      have hlast : c n₀ * (4 * (n₀ : ℝ) - 4 * (n₀ : ℝ)) * x ^ (2 * n₀ + 3) = 0 := by ring
      rw [hlast, add_zero]
    rw [hS1, hS3, ← Finset.sum_add_distrib, Finset.sum_range_succ']
    have hj0 : c (0 + 1) * (((0 + 1 : ℕ) : ℝ) * (4 * γ + 4 * ((0 : ℕ) : ℝ) + 2)) *
          x ^ (2 * 0 + 1) + E * c 0 * x ^ (2 * 0 + 1) = 0 := by
      dsimp only [c]
      rw [zero_add, bdHillCoeff_one, bdHillCoeff_zero]
      have h4g : 4 * γ + 2 ≠ 0 := by linarith
      field_simp [h4g]
      ring
    rw [hj0, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < n₀ := Finset.mem_range.mp hk
    have hrec_k : c (k + 2) * (((k + 2 : ℕ) : ℝ) * (4 * γ + 4 * ((k + 1 : ℕ) : ℝ) + 2)) =
        -E * c (k + 1) + (2 * γ + m + 4 * ((k + 1 : ℕ) : ℝ) - 1) * c k := by
      dsimp only [c]
      rw [bdHillCoeff_add_two]
      have hden : ((k + 2 : ℕ) : ℝ) * (4 * γ + 4 * ((k + 1 : ℕ) : ℝ) + 2) ≠ 0 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (k + 1))
        have h2 : (0 : ℝ) < 4 * γ + 4 * ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
        exact (mul_pos h1 h2).ne'
      have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hden' : ((k + 2 : ℕ) : ℝ) * (4 * γ + 4 * ((k : ℝ) + 1) + 2) ≠ 0 := by
        rw [← hk_cast]; exact hden
      rw [hk_cast]
      exact div_mul_cancel₀ _ hden'
    have hexp : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    rw [hexp]
    have hcoef_sum :
        c (k + 2) * (((k + 2 : ℕ) : ℝ) * (4 * γ + 4 * ((k + 1 : ℕ) : ℝ) + 2)) +
          E * c (k + 1) + c k * (4 * (n₀ : ℝ) - 4 * (k : ℝ)) = 0 := by
      rw [hrec_k]
      push_cast
      linear_combination (c k) * hqes
    calc (c (k + 1 + 1) * (((k + 1 + 1 : ℕ) : ℝ) * (4 * γ + 4 * ((k + 1 : ℕ) : ℝ) + 2)) *
            x ^ (2 * k + 3) + E * c (k + 1) * x ^ (2 * k + 3)) +
          c k * (4 * (n₀ : ℝ) - 4 * (k : ℝ)) * x ^ (2 * k + 3)
        = (c (k + 2) * (((k + 2 : ℕ) : ℝ) * (4 * γ + 4 * ((k + 1 : ℕ) : ℝ) + 2)) +
            E * c (k + 1) + c k * (4 * (n₀ : ℝ) - 4 * (k : ℝ))) * x ^ (2 * k + 3) := by
          ring
    _ = 0 := by rw [hcoef_sum, zero_mul]
  rw [hFt'', hFt' x]
  have hm_eq : 2 * γ - m + 3 = 4 * γ + 4 * (n₀ : ℝ) + 6 := by linarith
  calc x * (Real.exp (-(x ^ 4 / 2)) * (g₂ x - 4 * x ^ 3 * g₁ x + (-6 * x ^ 2 + 4 * x ^ 6) * g x)) +
        2 * (γ + x ^ 4) * (Real.exp (-(x ^ 4 / 2)) * (g₁ x - 2 * x ^ 3 * g x)) +
        (2 * γ - m + 3) * x ^ 3 * (Real.exp (-(x ^ 4 / 2)) * g x) +
        E * x * (Real.exp (-(x ^ 4 / 2)) * g x)
      = Real.exp (-(x ^ 4 / 2)) *
          (x * g₂ x + (2 * γ - 2 * x ^ 4) * g₁ x + (E * x + 4 * (n₀ : ℝ) * x ^ 3) * g x) := by
        rw [hm_eq]; ring
  _ = 0 := by rw [hsum_zero, mul_zero]

end Papers.arxiv_1402_5868
end
