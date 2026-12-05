module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Positive Green's
   functions for some fractional-order boundary value problems", arXiv:1411.5616v1,
   https://arxiv.org/abs/1411.5616. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1411_5616.ConformableCalculus
public import PaperLib.Analysis.FractionalCalculus.DirichletGreen

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two Iterated Conformable Fractional Boundary Value Problems

Formalizes the two-iterated conformable fractional boundary value problem
$-D^\beta D^\alpha x(t) = h(t)$ on $[0, 1]$ with separated two-point boundary conditions
$\gamma x(0) - \delta D^\alpha x(0) = 0 = \eta x(1) + \zeta D^\alpha x(1)$, its Green's
function representation and uniqueness characterization, the conjugate ($x(0) = x(1) = 0$) and
right-focal ($x(0) = D^\alpha x(1) = 0$) specializations, the distinction from the
Riemann–Liouville Dirichlet Green's function at sequential order $3/2$, the sharp closed-square and
strict open-square kernel bounds, and the direct solution formula for the associated three-point
boundary value problem $x(0) = 0$, $\delta x(\eta) = x(1)$ under standard Lean axioms.

## Main declarations

* `twoPointDet`, `twoPointGreen`, `IsTwoPointBVPSolution`, `IsTwoPointGreensFunction`:
  determinant $d = \eta\delta + \gamma\zeta + \gamma\eta/\alpha$, symmetric two-point Green's
  kernel $G(t, s)$, closed-interval $[0, 1]$ solution predicate, and Green's function predicate.
* `twoPointGreenOp`, `twoPointGreenOp_eq_split`, `hasConformableDerivIccAt_twoPointGreenOp`,
  `neg_conformableDerivIcc_twoPointGreenOp`, `neg_conformableDeriv_twoPointGreenOp`,
  `isTwoPointBVPSolution_twoPointGreenOp`, `eqOn_zero_of_isTwoPointBVPSolution_zero`,
  `isTwoPointBVPSolution_iff_eqOn_twoPointGreenOp`, `isTwoPointGreensFunction_twoPointGreen`,
  `isTwoPointGreensFunction_iff_eqOn`:
  branch decomposition, sequential conformable differentiation on $[0, 1]$ and $(0, 1)$, solution
  existence/uniqueness, and full Green's kernel characterization.
* `conjugateGreen`, `IsConjugateBVPSolution`, `IsConjugateGreensFunction`,
  `twoPointGreen_conjugate`, `isConjugateGreensFunction_iff_eqOn`:
  specialization to conjugate boundary conditions $x(0) = x(1) = 0$.
* `rightFocalTwoGreen`, `IsRightFocalTwoBVPSolution`, `IsRightFocalTwoGreensFunction`,
  `twoPointGreen_rightFocal`, `isRightFocalTwoGreensFunction_iff_eqOn`:
  specialization to right-focal boundary conditions $x(0) = D^\alpha x(1) = 0$.
* `conjugateGreen_ne_profileGreenKernel_fractionalPowerProfile`:
  explicit separation at $\alpha = 1/2$ and $(t, s) = (1/2, 1/2)$ between the conformable
  conjugate kernel ($\sqrt{2} - 1 < 1/2$) and the Riemann–Liouville Dirichlet Green's kernel of
  order $3/2$ ($1/\sqrt{\pi} > 1/2$).
* `twoPointBoundAux`, `twoPoint_left_denom_pos`, `twoPoint_right_denom_pos`,
  `twoPointGreen_strict_lower_counterexample_Icc`, `not_forall_twoPointGreen_strict_lower_Icc`,
  `twoPointGreen_bounds_Icc`, `twoPointGreen_strict_bounds_Ioo`:
  auxiliary bound factor $g(t)$, denominator positivity, closed-square equality counterexample,
  non-strict bounds on $[0, 1]^2$, and strict lower bounds on $(0, 1)^2$.
* `threePointSolution`, `IsThreePointBVPSolution`,
  `isThreePointBVPSolution_threePointSolution`, `eqOn_zero_of_isThreePointBVPSolution_zero`,
  `isThreePointBVPSolution_iff_eqOn_threePointSolution`:
  direct solution formula, differential equation verification, and uniqueness for the three-point
  conformable boundary value problem.

## Source correspondence

* `main.tex` (`arXiv:1411.5616v1`), Section 2:
  * Eqs. (2.1)–(2.3), Theorem 2.1:
    `twoPointDet`, `twoPointGreen`, `IsTwoPointBVPSolution`, `IsTwoPointGreensFunction`,
    `twoPointGreenOp`, `isTwoPointBVPSolution_twoPointGreenOp`,
    `isTwoPointBVPSolution_iff_eqOn_twoPointGreenOp`, `isTwoPointGreensFunction_twoPointGreen`,
    `isTwoPointGreensFunction_iff_eqOn`.
  * Corollary 2.1, Eqs. (2.4)–(2.5):
    `conjugateGreen`, `twoPointGreen_conjugate`, `isConjugateGreensFunction_conjugateGreen`,
    `isConjugateGreensFunction_iff_eqOn`, `rightFocalTwoGreen`, `twoPointGreen_rightFocal`,
    `isRightFocalTwoGreensFunction_rightFocalTwoGreen`, `isRightFocalTwoGreensFunction_iff_eqOn`.
  * Remark 2.1:
    `conjugateGreen_ne_profileGreenKernel_fractionalPowerProfile`.
  * Theorem 2.2, Eqs. (2.6)–(2.7):
    `twoPointBoundAux`, `twoPoint_left_denom_pos`, `twoPoint_right_denom_pos`,
    `twoPointGreen_strict_lower_counterexample_Icc`, `not_forall_twoPointGreen_strict_lower_Icc`,
    `twoPointGreen_bounds_Icc`, `twoPointGreen_strict_bounds_Ioo`.
  * Remark 2.2:
    `threePointSolution`, `IsThreePointBVPSolution`, `isThreePointBVPSolution_threePointSolution`,
    `isThreePointBVPSolution_iff_eqOn_threePointSolution`.

## Formalization notes

* Theorem 2.2 (Eq. (2.6), `main.tex`) asserts the strict
  lower inequality $g(t) G(s, s) < G(t, s) \le G(s, s)$ for all $t, s \in [0, 1]$. Even when
  every parameter is strictly positive, equality holds at boundary points $s \in \{0, 1\}$ or
  $t \in \{0, 1\}$: for instance, when $\alpha = 1/2$, $\gamma = \delta = \eta = \zeta = 1$
  ($d = 4 > 0$), $t = 1/16 \in [0, 1]$, and $s = 1 \in [0, 1]$, we have
  $g(1/16) G(1, 1) = \frac{1}{2} \cdot \frac{3}{4} = \frac{3}{8} = G(1/16, 1)$
  (`twoPointGreen_strict_lower_counterexample_Icc`,
  `not_forall_twoPointGreen_strict_lower_Icc`). The non-strict bound
  $g(t) G(s, s) \le G(t, s) \le G(s, s)$ holds everywhere on $[0, 1]^2$
  (`twoPointGreen_bounds_Icc`), and the strict lower bound $0 < g(t) G(s, s) < G(t, s) \le G(s, s)$
  holds for all $t, s \in (0, 1)$ under the full parameter assumptions $\alpha \in (0, 1]$,
  $\gamma, \delta, \eta, \zeta \ge 0$, $d > 0$ (`twoPointGreen_strict_bounds_Ioo`).
-/

@[expose] public section

namespace Papers.arxiv_1411_5616

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Two-Point Determinant, Kernel, and BVP Predicates -/

/-- Determinant
$d(\alpha, \gamma, \delta, \eta, \zeta) = \eta\delta + \gamma\zeta + \gamma\eta/\alpha$
for the separated two-point conformable boundary conditions. -/
noncomputable def twoPointDet (α γ δ η ζ : ℝ) : ℝ :=
  η * δ + γ * ζ + γ * η / α

/-- Definitional unfolding formula for `twoPointDet`. -/
theorem twoPointDet_def (α γ δ η ζ : ℝ) :
    twoPointDet α γ δ η ζ = η * δ + γ * ζ + γ * η / α := rfl

/-- Pointwise evaluation formula for `twoPointDet`. -/
@[simp, grind =] theorem twoPointDet_apply (α γ δ η ζ : ℝ) :
    twoPointDet α γ δ η ζ = η * δ + γ * ζ + γ * η / α := rfl

/-- Two-point Green's kernel $G(t, s)$ for the iterated conformable operator $-D^\beta D^\alpha$
with boundary conditions $\gamma x(0) - \delta D^\alpha x(0) = 0 = \eta x(1) + \zeta D^\alpha x(1)$.
-/
noncomputable def twoPointGreen (α γ δ η ζ t s : ℝ) : ℝ :=
  if t ≤ s then
    (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * t ^ α) * (ζ + (η / α) * (1 - s ^ α))
  else
    (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - t ^ α))

/-- Definitional unfolding formula for `twoPointGreen`. -/
theorem twoPointGreen_def (α γ δ η ζ t s : ℝ) :
    twoPointGreen α γ δ η ζ t s =
      if t ≤ s then
        (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * t ^ α) * (ζ + (η / α) * (1 - s ^ α))
      else
        (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - t ^ α)) := rfl

/-- Upper-triangular branch ($t \le s$) of `twoPointGreen`. -/
theorem twoPointGreen_of_le (α γ δ η ζ : ℝ) {t s : ℝ} (hts : t ≤ s) :
    twoPointGreen α γ δ η ζ t s =
      (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * t ^ α) * (ζ + (η / α) * (1 - s ^ α)) := by
  simp [twoPointGreen_def, hts]

/-- Lower-triangular branch ($s \le t$) of `twoPointGreen`, including diagonal agreement at
$t = s$. -/
theorem twoPointGreen_of_ge (α γ δ η ζ : ℝ) {t s : ℝ} (hst : s ≤ t) :
    twoPointGreen α γ δ η ζ t s =
      (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - t ^ α)) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp [twoPointGreen_def]
  · simp [twoPointGreen_def, not_le.mpr hlt]

private theorem twoPointGreen_eq_min_max (α γ δ η ζ t s : ℝ) :
    twoPointGreen α γ δ η ζ t s =
      (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * (min t s) ^ α) *
        (ζ + (η / α) * (1 - (max t s) ^ α)) := by
  rcases le_total t s with hts | hst
  · rw [twoPointGreen_of_le α γ δ η ζ hts, min_eq_left hts, max_eq_right hts]
  · rw [twoPointGreen_of_ge α γ δ η ζ hst, min_eq_right hst, max_eq_left hst]

/-- Symmetry of the two-point Green's kernel: $G(t, s) = G(s, t)$. -/
theorem twoPointGreen_symm (α γ δ η ζ t s : ℝ) :
    twoPointGreen α γ δ η ζ t s = twoPointGreen α γ δ η ζ s t := by
  simp only [twoPointGreen_eq_min_max, min_comm, max_comm]

/-- Diagonal evaluation of `twoPointGreen`. -/
@[simp, grind =] theorem twoPointGreen_diag (α γ δ η ζ s : ℝ) :
    twoPointGreen α γ δ η ζ s s =
      (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * s ^ α) * (ζ + (η / α) * (1 - s ^ α)) :=
  twoPointGreen_of_le α γ δ η ζ le_rfl

/-- Global joint continuity of `twoPointGreen` for `0 < α`. -/
theorem continuous_twoPointGreen {α : ℝ} (hα : 0 < α) (γ δ η ζ : ℝ) :
    Continuous (Function.uncurry (twoPointGreen α γ δ η ζ)) := by
  rw [show Function.uncurry (twoPointGreen α γ δ η ζ) = fun p : ℝ × ℝ ↦
      (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * (min p.1 p.2) ^ α) *
        (ζ + (η / α) * (1 - (max p.1 p.2) ^ α)) from
      funext fun ⟨t, s⟩ ↦ twoPointGreen_eq_min_max α γ δ η ζ t s]
  have hmin := (continuous_fst.min continuous_snd).rpow_const fun _ ↦ Or.inr hα.le
  have hmax := (continuous_fst.max continuous_snd).rpow_const fun _ ↦ Or.inr hα.le
  exact (continuous_const.mul (continuous_const.add (continuous_const.mul hmin))).mul
    (continuous_const.add (continuous_const.mul (continuous_const.sub hmax)))

/-- Joint continuity of `twoPointGreen` on $[0, 1]^2$ for `0 < α`. -/
theorem continuousOn_twoPointGreen {α : ℝ} (hα : 0 < α) (γ δ η ζ : ℝ) :
    ContinuousOn (Function.uncurry (twoPointGreen α γ δ η ζ)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  (continuous_twoPointGreen hα γ δ η ζ).continuousOn

/-- Continuity of the slice $s \mapsto G(t, s)$ on $[0, 1]$ for `0 < α`. -/
theorem continuousOn_twoPointGreen_right {α : ℝ} (hα : 0 < α) (γ δ η ζ t : ℝ) :
    ContinuousOn (twoPointGreen α γ δ η ζ t) (Set.Icc 0 1) :=
  ((continuous_twoPointGreen hα γ δ η ζ).comp (continuous_const.prodMk continuous_id)).continuousOn

/-- Solution predicate for the separated two-point conformable boundary value problem on $[0, 1]$:
$-D^\beta D^\alpha x(t) = h(t)$ on $[0, 1]$ with
$\gamma x(0) - \delta D^\alpha x(0) = 0 = \eta x(1) + \zeta D^\alpha x(1)$. -/
def IsTwoPointBVPSolution (α β γ δ η ζ : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
    ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
    γ * x 0 - δ * conformableDerivIcc α x 0 = 0 ∧
    η * x 1 + ζ * conformableDerivIcc α x 1 = 0

/-- Definitional unfolding of `IsTwoPointBVPSolution`. -/
theorem isTwoPointBVPSolution_def {α β γ δ η ζ : ℝ} {h x : ℝ → ℝ} :
    IsTwoPointBVPSolution α β γ δ η ζ h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
        γ * x 0 - δ * conformableDerivIcc α x 0 = 0 ∧
        η * x 1 + ζ * conformableDerivIcc α x 1 = 0 := Iff.rfl

/-- Equational characterization of `IsTwoPointBVPSolution` for `grind`. -/
@[grind =] theorem isTwoPointBVPSolution_iff {α β γ δ η ζ : ℝ} {h x : ℝ → ℝ} :
    IsTwoPointBVPSolution α β γ δ η ζ h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
        γ * x 0 - δ * conformableDerivIcc α x 0 = 0 ∧
        η * x 1 + ζ * conformableDerivIcc α x 1 = 0 := Iff.rfl

/-- Predicate stating that $K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a Green's function
for the separated two-point conformable boundary value problem on $[0, 1]$: $K$ is jointly
continuous on $[0, 1]^2$ and for every $h$ continuous on $[0, 1]$,
$t \mapsto \int_0^1 K(t, s) h(s) s^{\beta - 1}\,\mathrm{d}s$ solves the boundary value problem. -/
def IsTwoPointGreensFunction (α β γ δ η ζ : ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
      IsTwoPointBVPSolution α β γ δ η ζ h
        (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (β - 1))

/-- Definitional unfolding of `IsTwoPointGreensFunction`. -/
theorem isTwoPointGreensFunction_def {α β γ δ η ζ : ℝ} {K : ℝ → ℝ → ℝ} :
    IsTwoPointGreensFunction α β γ δ η ζ K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
          IsTwoPointBVPSolution α β γ δ η ζ h
            (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (β - 1)) := Iff.rfl

/-! ### 2. Integral Operator, Forward BVP Verification, and Kernel Characterization -/

/-- Weighted integral operator associated with `twoPointGreen`:
$\mathcal{T}h(t) = \int_0^1 G(t, s) h(s) s^{\beta - 1}\,\mathrm{d}s$. -/
noncomputable def twoPointGreenOp (α β γ δ η ζ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, twoPointGreen α γ δ η ζ t s * h s * s ^ (β - 1)

/-- Definitional unfolding of `twoPointGreenOp`. -/
theorem twoPointGreenOp_def (α β γ δ η ζ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    twoPointGreenOp α β γ δ η ζ h t =
      ∫ s in (0 : ℝ)..1, twoPointGreen α γ δ η ζ t s * h s * s ^ (β - 1) := rfl

/-- Pointwise evaluation of `twoPointGreenOp`. -/
@[simp, grind =] theorem twoPointGreenOp_apply (α β γ δ η ζ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    twoPointGreenOp α β γ δ η ζ h t =
      ∫ s in (0 : ℝ)..1, twoPointGreen α γ δ η ζ t s * h s * s ^ (β - 1) := rfl

private theorem hasConformableDerivIccAt_integral_mul_rpow_right_of_mem_Ioc {α ν b t : ℝ}
    {q : ℝ → ℝ} (hν : 0 < ν) (hq : ContinuousOn q (Set.Icc 0 1)) (hb : b ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Ioc 0 1) :
    HasConformableDerivIccAt α (fun u ↦ ∫ s in u..b, q s * s ^ (ν - 1))
      (-(q t * t ^ (ν - α))) t := by
  have hsymm : (fun u ↦ ∫ s in u..b, q s * s ^ (ν - 1)) =
      fun u ↦ -(∫ s in b..u, q s * s ^ (ν - 1)) := funext fun u ↦ intervalIntegral.integral_symm b u
  rw [hsymm]
  exact (hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc hν hq hb ht).neg

private noncomputable def twoPointLeftWeight (α γ δ : ℝ) (s : ℝ) : ℝ :=
  δ + (γ / α) * s ^ α

private noncomputable def twoPointRightWeight (α η ζ : ℝ) (s : ℝ) : ℝ :=
  ζ + (η / α) * (1 - s ^ α)

private theorem continuousOn_twoPointLeftWeight {α : ℝ} (hα : 0 < α) (γ δ : ℝ) :
    ContinuousOn (twoPointLeftWeight α γ δ) (Set.Icc 0 1) :=
  (continuous_const.add (continuous_const.mul
    (continuous_id.rpow_const fun _ ↦ Or.inr hα.le))).continuousOn

private theorem continuousOn_twoPointRightWeight {α : ℝ} (hα : 0 < α) (η ζ : ℝ) :
    ContinuousOn (twoPointRightWeight α η ζ) (Set.Icc 0 1) :=
  (continuous_const.add (continuous_const.mul
    (continuous_const.sub (continuous_id.rpow_const fun _ ↦ Or.inr hα.le)))).continuousOn

private theorem hasConformableDerivIccAt_twoPointLeftWeight {α : ℝ} (hα : 0 < α) (γ δ t : ℝ)
    (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (twoPointLeftWeight α γ δ) γ t := by
  have hr : HasConformableDerivIccAt α (fun u : ℝ ↦ (γ / α) * u ^ α) γ t := by
    have h1 := (hasConformableDerivIccAt_rpow_self α ht).const_mul (γ / α)
    rwa [div_mul_cancel₀ _ hα.ne'] at h1
  have hsum := (hasConformableDerivIccAt_const α δ t).add hr
  rw [zero_add] at hsum
  exact hsum

private theorem hasConformableDerivIccAt_twoPointRightWeight {α : ℝ} (hα : 0 < α) (η ζ t : ℝ)
    (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (twoPointRightWeight α η ζ) (-η) t := by
  have h1 : HasConformableDerivIccAt α (fun u : ℝ ↦ (1 : ℝ) - u ^ α) (-α) t := by
    simpa using (hasConformableDerivIccAt_const α 1 t).sub (hasConformableDerivIccAt_rpow_self α ht)
  have h2 := h1.const_mul (η / α)
  rw [show (η / α) * (-α) = -η by field_simp [hα.ne']] at h2
  have hsum := (hasConformableDerivIccAt_const α ζ t).add h2
  rw [zero_add] at hsum
  exact hsum

/-- Branch decomposition of `twoPointGreenOp α β γ δ η ζ h t` for `t ∈ [0, 1]`. -/
theorem twoPointGreenOp_eq_split {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ δ η ζ : ℝ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    twoPointGreenOp α β γ δ η ζ h t =
      (1 / twoPointDet α γ δ η ζ) * (ζ + (η / α) * (1 - t ^ α)) *
          (∫ s in (0 : ℝ)..t, (δ + (γ / α) * s ^ α) * h s * s ^ (β - 1)) +
        (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
          (∫ s in t..1, (ζ + (η / α) * (1 - s ^ α)) * h s * s ^ (β - 1)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hprod : ContinuousOn (fun s ↦ twoPointGreen α γ δ η ζ t s * h s) (Set.Icc 0 1) :=
    (continuousOn_twoPointGreen_right hα γ δ η ζ t).mul hh
  have hi0t := intervalIntegrable_mul_rpow_sub_one hβ hprod h0 ht
  have hit1 := intervalIntegrable_mul_rpow_sub_one hβ hprod ht h1
  have hleft : ∫ s in (0 : ℝ)..t, twoPointGreen α γ δ η ζ t s * h s * s ^ (β - 1) =
      (1 / twoPointDet α γ δ η ζ) * (ζ + (η / α) * (1 - t ^ α)) *
        ∫ s in (0 : ℝ)..t, (δ + (γ / α) * s ^ α) * h s * s ^ (β - 1) := by
    have hc : ∫ s in (0 : ℝ)..t, twoPointGreen α γ δ η ζ t s * h s * s ^ (β - 1) =
        ∫ s in (0 : ℝ)..t, ((1 / twoPointDet α γ δ η ζ) * (ζ + (η / α) * (1 - t ^ α))) *
            ((δ + (γ / α) * s ^ α) * h s * s ^ (β - 1)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; rw [twoPointGreen_of_ge α γ δ η ζ hs.2]; ring
    rw [hc, intervalIntegral.integral_const_mul]
  have hright : ∫ s in t..1, twoPointGreen α γ δ η ζ t s * h s * s ^ (β - 1) =
      (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
        ∫ s in t..1, (ζ + (η / α) * (1 - s ^ α)) * h s * s ^ (β - 1) := by
    have hc : ∫ s in t..1, twoPointGreen α γ δ η ζ t s * h s * s ^ (β - 1) =
        ∫ s in t..1, ((1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * t ^ α)) *
            ((ζ + (η / α) * (1 - s ^ α)) * h s * s ^ (β - 1)) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.2] at hs; rw [twoPointGreen_of_le α γ δ η ζ hs.1]; ring
    rw [hc, intervalIntegral.integral_const_mul]
  rw [twoPointGreenOp_def, ← intervalIntegral.integral_add_adjacent_intervals hi0t hit1,
    hleft, hright]

/-- Continuity of `twoPointGreenOp α β γ δ η ζ h` on $[0, 1]$ for $0 < \alpha$, $0 < \beta$,
and $h$ continuous on $[0, 1]$. -/
theorem continuousOn_twoPointGreenOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ δ η ζ : ℝ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (twoPointGreenOp α β γ δ η ζ h) (Set.Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hA := continuousOn_integral_mul_rpow_left hβ
    ((continuousOn_twoPointLeftWeight hα γ δ).mul hh) h0
  have hB := continuousOn_integral_mul_rpow_right hβ
    ((continuousOn_twoPointRightWeight hα η ζ).mul hh) h1
  exact (((continuousOn_const.mul (continuousOn_twoPointRightWeight hα η ζ)).mul hA).add
    ((continuousOn_const.mul (continuousOn_twoPointLeftWeight hα γ δ)).mul hB)).congr
      fun t ht ↦ twoPointGreenOp_eq_split hα hβ γ δ η ζ hh ht

private noncomputable def twoPointGreenDerivExpr (α β γ δ η ζ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(η / twoPointDet α γ δ η ζ) *
      (∫ s in (0 : ℝ)..t, (δ + (γ / α) * s ^ α) * h s * s ^ (β - 1)) +
    (γ / twoPointDet α γ δ η ζ) *
      (∫ s in t..1, (ζ + (η / α) * (1 - s ^ α)) * h s * s ^ (β - 1))

private theorem continuousOn_twoPointGreenDerivExpr {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ δ η ζ : ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (twoPointGreenDerivExpr α β γ δ η ζ h) (Set.Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  exact (continuousOn_const.mul (continuousOn_integral_mul_rpow_left hβ
      ((continuousOn_twoPointLeftWeight hα γ δ).mul hh) h0)).add
    (continuousOn_const.mul (continuousOn_integral_mul_rpow_right hβ
      ((continuousOn_twoPointRightWeight hα η ζ).mul hh) h1))

/-- Explicit order-$\alpha$ closed-interval conformable derivative of `twoPointGreenOp` on $[0, 1]$.
-/
theorem hasConformableDerivIccAt_twoPointGreenOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ δ η ζ : ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (twoPointGreenOp α β γ δ η ζ h)
      (-(η / twoPointDet α γ δ η ζ) *
          (∫ s in (0 : ℝ)..t, (δ + (γ / α) * s ^ α) * h s * s ^ (β - 1)) +
        (γ / twoPointDet α γ δ η ζ) *
          (∫ s in t..1, (ζ + (η / α) * (1 - s ^ α)) * h s * s ^ (β - 1))) t := by
  set d := twoPointDet α γ δ η ζ
  let A : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, twoPointLeftWeight α γ δ s * h s * s ^ (β - 1)
  let B : ℝ → ℝ := fun u ↦ ∫ s in u..1, twoPointRightWeight α η ζ s * h s * s ^ (β - 1)
  let F : ℝ → ℝ := fun u ↦
    (1 / d) * twoPointRightWeight α η ζ u * A u + (1 / d) * twoPointLeftWeight α γ δ u * B u
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hql : ContinuousOn (fun s ↦ twoPointLeftWeight α γ δ s * h s) (Set.Icc 0 1) :=
    (continuousOn_twoPointLeftWeight hα γ δ).mul hh
  have hqr : ContinuousOn (fun s ↦ twoPointRightWeight α η ζ s * h s) (Set.Icc 0 1) :=
    (continuousOn_twoPointRightWeight hα η ζ).mul hh
  have hF_Ioc : ∀ u ∈ Set.Ioc 0 1,
      HasConformableDerivIccAt α F (twoPointGreenDerivExpr α β γ δ η ζ h u) u := fun u hu ↦ by
    have hu_Icc : u ∈ Set.Icc 0 1 := Set.Ioc_subset_Icc_self hu
    have hu1 : HasConformableDerivIccAt α (fun v ↦ (1 / d) * twoPointRightWeight α η ζ v)
        (-(η / d)) u := by
      have hm := (hasConformableDerivIccAt_twoPointRightWeight hα η ζ u hu_Icc).const_mul (1 / d)
      rwa [show (1 / d) * (-η) = -(η / d) by ring] at hm
    have hu2 : HasConformableDerivIccAt α (fun v ↦ (1 / d) * twoPointLeftWeight α γ δ v)
        (γ / d) u := by
      have hm := (hasConformableDerivIccAt_twoPointLeftWeight hα γ δ u hu_Icc).const_mul (1 / d)
      rwa [show (1 / d) * γ = γ / d by ring] at hm
    have hA' := hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc (α := α) hβ hql h0 hu
    have hB' := hasConformableDerivIccAt_integral_mul_rpow_right_of_mem_Ioc (α := α) hβ hqr h1 hu
    have hsum := (hu1.mul_of_mem_Ioc hu hA').add (hu2.mul_of_mem_Ioc hu hB')
    have hval : (1 / d * twoPointRightWeight α η ζ u *
          (twoPointLeftWeight α γ δ u * h u * u ^ (β - α)) + A u * -(η / d)) +
        (1 / d * twoPointLeftWeight α γ δ u *
          -(twoPointRightWeight α η ζ u * h u * u ^ (β - α)) + B u * (γ / d)) =
        twoPointGreenDerivExpr α β γ δ η ζ h u := by
      dsimp only [twoPointGreenDerivExpr, A, B, twoPointLeftWeight, twoPointRightWeight]; ring
    rwa [hval] at hsum
  exact (hasConformableDerivIccAt_of_Ioc_continuousOn
    (continuousOn_twoPointGreenDerivExpr hα hβ γ δ η ζ hh) hF_Ioc t ht).congr_of_eqOn
      (fun u hu ↦ (twoPointGreenOp_eq_split hα hβ γ δ η ζ hh hu).symm) ht

/-- Evaluation of `conformableDerivIcc α (twoPointGreenOp α β γ δ η ζ h)` on $[0, 1]$. -/
theorem conformableDerivIcc_twoPointGreenOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (γ δ η ζ : ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc α (twoPointGreenOp α β γ δ η ζ h) t =
      -(η / twoPointDet α γ δ η ζ) *
          (∫ s in (0 : ℝ)..t, (δ + (γ / α) * s ^ α) * h s * s ^ (β - 1)) +
        (γ / twoPointDet α γ δ η ζ) *
          (∫ s in t..1, (ζ + (η / α) * (1 - s ^ α)) * h s * s ^ (β - 1)) :=
  (hasConformableDerivIccAt_twoPointGreenOp hα hβ γ δ η ζ hh ht).conformableDerivIcc ht

/-- Left boundary condition $\gamma x(0) - \delta D^\alpha x(0) = 0$ for `twoPointGreenOp`. -/
theorem twoPointGreenOp_bc_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ δ η ζ : ℝ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    γ * twoPointGreenOp α β γ δ η ζ h 0 -
      δ * conformableDerivIcc α (twoPointGreenOp α β γ δ η ζ h) 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  rw [twoPointGreenOp_eq_split hα hβ γ δ η ζ hh h0,
    conformableDerivIcc_twoPointGreenOp hα hβ γ δ η ζ hh h0]
  simp only [intervalIntegral.integral_same, mul_zero, zero_add, Real.zero_rpow hα.ne',
    sub_zero, add_zero]
  ring

/-- Right boundary condition $\eta x(1) + \zeta D^\alpha x(1) = 0$ for `twoPointGreenOp`. -/
theorem twoPointGreenOp_bc_right {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ δ η ζ : ℝ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    η * twoPointGreenOp α β γ δ η ζ h 1 +
      ζ * conformableDerivIcc α (twoPointGreenOp α β γ δ η ζ h) 1 = 0 := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  rw [twoPointGreenOp_eq_split hα hβ γ δ η ζ hh h1,
    conformableDerivIcc_twoPointGreenOp hα hβ γ δ η ζ hh h1]
  simp only [intervalIntegral.integral_same, mul_zero, add_zero, Real.one_rpow, sub_self]
  ring

/-- Second sequential conformable derivative `HasConformableDerivIccAt β` of
`conformableDerivIcc α (twoPointGreenOp α β γ δ η ζ h)` equals `-h t` on $[0, 1]$ whenever
`twoPointDet α γ δ η ζ ≠ 0`. -/
theorem hasConformableDerivIccAt_conformableDerivIcc_twoPointGreenOp {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {γ δ η ζ : ℝ} (hd : twoPointDet α γ δ η ζ ≠ 0) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt β (conformableDerivIcc α (twoPointGreenOp α β γ δ η ζ h))
      (-h t) t := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hql : ContinuousOn (fun s ↦ twoPointLeftWeight α γ δ s * h s) (Set.Icc 0 1) :=
    (continuousOn_twoPointLeftWeight hα γ δ).mul hh
  have hqr : ContinuousOn (fun s ↦ twoPointRightWeight α η ζ s * h s) (Set.Icc 0 1) :=
    (continuousOn_twoPointRightWeight hα η ζ).mul hh
  have hA := (hasConformableDerivIccAt_integral_mul_rpow_self_left hβ hql h0 ht).const_mul
    (-(η / twoPointDet α γ δ η ζ))
  have hB := (hasConformableDerivIccAt_integral_mul_rpow_self_right hβ hqr h1 ht).const_mul
    (γ / twoPointDet α γ δ η ζ)
  have hsum := hA.add hB
  have hval : -(η / twoPointDet α γ δ η ζ) * (twoPointLeftWeight α γ δ t * h t) +
      (γ / twoPointDet α γ δ η ζ) * -(twoPointRightWeight α η ζ t * h t) = -h t := by
    dsimp only [twoPointLeftWeight, twoPointRightWeight]
    have hd' : twoPointDet α γ δ η ζ = η * δ + γ * ζ + γ * η / α := rfl
    calc -(η / twoPointDet α γ δ η ζ) * ((δ + γ / α * t ^ α) * h t) +
          (γ / twoPointDet α γ δ η ζ) * -((ζ + η / α * (1 - t ^ α)) * h t)
          = -((η * δ + γ * ζ + γ * η / α) / twoPointDet α γ δ η ζ) * h t := by ring
      _ = -h t := by rw [← hd', div_self hd, neg_one_mul]
  rw [hval] at hsum
  exact hsum.congr_of_eqOn
    (fun u hu ↦ (conformableDerivIcc_twoPointGreenOp hα hβ γ δ η ζ hh hu).symm) ht

/-- Differential equation identity
$-D^\beta D^\alpha (\mathcal{T}h)(t) = h(t)$ on $[0, 1]$ using `conformableDerivIcc`. -/
theorem neg_conformableDerivIcc_twoPointGreenOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {γ δ η ζ : ℝ} (hd : twoPointDet α γ δ η ζ ≠ 0) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    -conformableDerivIcc β (conformableDerivIcc α (twoPointGreenOp α β γ δ η ζ h)) t = h t := by
  rw [(hasConformableDerivIccAt_conformableDerivIcc_twoPointGreenOp hα hβ hd hh
    ht).conformableDerivIcc ht, neg_neg]

/-- Differential equation identity on the open interior $(0, 1)$ in terms of `conformableDeriv`. -/
theorem neg_conformableDeriv_twoPointGreenOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {γ δ η ζ : ℝ} (hd : twoPointDet α γ δ η ζ ≠ 0) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    -conformableDeriv β (conformableDeriv α (twoPointGreenOp α β γ δ η ζ h)) t = h t := by
  have hev : conformableDeriv α (twoPointGreenOp α β γ δ η ζ h) =ᶠ[𝓝 t]
      conformableDerivIcc α (twoPointGreenOp α β γ δ η ζ h) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (conformableDerivIcc_eq_conformableDeriv α (twoPointGreenOp α β γ δ η ζ h) hu).symm
  rw [conformableDeriv_congr_of_eventuallyEq hev ht.1,
    ← conformableDerivIcc_eq_conformableDeriv β _ ht]
  exact neg_conformableDerivIcc_twoPointGreenOp hα hβ hd hh (Set.Ioo_subset_Icc_self ht)

/-- Forward boundary value problem theorem: under $\alpha, \beta \in (0, 1]$ and $d > 0$, for
every $h$ continuous on $[0, 1]$, `twoPointGreenOp α β γ δ η ζ h` is a solution of the two-point
conformable boundary value problem. -/
theorem isTwoPointBVPSolution_twoPointGreenOp {α β γ δ η ζ : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hd : 0 < twoPointDet α γ δ η ζ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsTwoPointBVPSolution α β γ δ η ζ h (twoPointGreenOp α β γ δ η ζ h) := by
  refine ⟨continuousOn_twoPointGreenOp hα.1 hβ.1 γ δ η ζ hh,
    fun t ht ↦ (hasConformableDerivIccAt_twoPointGreenOp hα.1 hβ.1 γ δ η ζ hh
      ht).conformableDiffIccAt, ?_,
    fun t ht ↦ hasConformableDerivIccAt_conformableDerivIcc_twoPointGreenOp hα.1 hβ.1 hd.ne' hh ht,
    twoPointGreenOp_bc_left hα.1 hβ.1 γ δ η ζ hh,
    twoPointGreenOp_bc_right hα.1 hβ.1 γ δ η ζ hh⟩
  exact (continuousOn_twoPointGreenDerivExpr hα.1 hβ.1 γ δ η ζ hh).congr fun t ht ↦
    conformableDerivIcc_twoPointGreenOp hα.1 hβ.1 γ δ η ζ hh ht

/-- Homogeneous uniqueness: every solution $x$ of $-D^\beta D^\alpha x = 0$ satisfying the
separated two-point boundary conditions with $d \ne 0$ vanishes identically on $[0, 1]$. -/
theorem eqOn_zero_of_isTwoPointBVPSolution_zero {α β γ δ η ζ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hd : twoPointDet α γ δ η ζ ≠ 0) {x : ℝ → ℝ}
    (hx : IsTwoPointBVPSolution α β γ δ η ζ 0 x) :
    ∀ t ∈ Set.Icc 0 1, x t = 0 := by
  rcases hx with ⟨hx_cont, hx_diff, hx'_cont, hx''_deriv, hbc0, hbc1⟩
  have hx'_Ioo : ∀ t ∈ Set.Ioo 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) 0 t :=
    fun t ht ↦ by simpa using hx''_deriv t (Set.Ioo_subset_Icc_self ht)
  have hx'_eq : ∀ t ∈ Set.Icc 0 1,
      conformableDerivIcc α x t = conformableDerivIcc α x 0 := fun t ht ↦ by
    simpa using eq_add_rpow_div_of_hasConformableDerivIccAt_const hβ hx'_cont hx'_Ioo t ht
  set c₁ := conformableDerivIcc α x 0
  have hx_Ioo : ∀ t ∈ Set.Ioo 0 1, HasConformableDerivIccAt α x c₁ t := fun t ht ↦ by
    have ht_Icc := Set.Ioo_subset_Icc_self ht
    rw [← hx'_eq t ht_Icc]; exact (hx_diff t ht_Icc).hasConformableDerivIccAt
  have hx_eq : ∀ t ∈ Set.Icc 0 1, x t = x 0 + c₁ * (t ^ α / α) :=
    eq_add_rpow_div_of_hasConformableDerivIccAt_const hα hx_cont hx_Ioo
  set c₀ := x 0
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hx1_val : x 1 = c₀ + c₁ / α := by
    rw [hx_eq 1 h1, Real.one_rpow, one_div, div_eq_mul_inv]
  have hx'1_val : conformableDerivIcc α x 1 = c₁ := hx'_eq 1 h1
  have heq2 : η * c₀ + (ζ + η / α) * c₁ = 0 := by
    calc η * c₀ + (ζ + η / α) * c₁ = η * (c₀ + c₁ / α) + ζ * c₁ := by ring
      _ = 0 := by rw [← hx1_val, ← hx'1_val, hbc1]
  have hc0_mul : twoPointDet α γ δ η ζ * c₀ = 0 := by
    calc twoPointDet α γ δ η ζ * c₀
        = (ζ + η / α) * (γ * c₀ - δ * c₁) + δ * (η * c₀ + (ζ + η / α) * c₁) := by
          rw [twoPointDet_def]; ring
      _ = 0 := by rw [hbc0, heq2, mul_zero, mul_zero, add_zero]
  have hc1_mul : twoPointDet α γ δ η ζ * c₁ = 0 := by
    calc twoPointDet α γ δ η ζ * c₁
        = γ * (η * c₀ + (ζ + η / α) * c₁) - η * (γ * c₀ - δ * c₁) := by
          rw [twoPointDet_def]; ring
      _ = 0 := by rw [heq2, hbc0, mul_zero, mul_zero, sub_zero]
  have hc₀ : c₀ = 0 := (mul_eq_zero.mp hc0_mul).resolve_left hd
  have hc₁ : c₁ = 0 := (mul_eq_zero.mp hc1_mul).resolve_left hd
  intro t ht; rw [hx_eq t ht, hc₀, hc₁, zero_mul, zero_add]

private theorem isTwoPointBVPSolution_congr_of_eqOn {α β γ δ η ζ : ℝ} {h x y : ℝ → ℝ}
    (heq : Set.EqOn x y (Set.Icc 0 1)) (hy : IsTwoPointBVPSolution α β γ δ η ζ h y) :
    IsTwoPointBVPSolution α β γ δ η ζ h x := by
  have hd_eq : Set.EqOn (conformableDerivIcc α x) (conformableDerivIcc α y) (Set.Icc 0 1) :=
    fun t ht ↦ conformableDerivIcc_congr_of_eqOn heq ht
  rcases hy with ⟨hy_cont, hy_diff, hy'_cont, hy''_deriv, hbc0, hbc1⟩
  refine ⟨hy_cont.congr fun t ht ↦ heq ht,
    fun t ht ↦ ((hy_diff t ht).hasConformableDerivIccAt.congr_of_eqOn heq.symm
      ht).conformableDiffIccAt,
    hy'_cont.congr fun t ht ↦ hd_eq ht,
    fun t ht ↦ (hy''_deriv t ht).congr_of_eqOn hd_eq.symm ht, ?_, ?_⟩
  · simpa [heq (left_mem_Icc.mpr zero_le_one), hd_eq (left_mem_Icc.mpr zero_le_one)] using hbc0
  · simpa [heq (right_mem_Icc.mpr zero_le_one), hd_eq (right_mem_Icc.mpr zero_le_one)] using hbc1

private theorem isTwoPointBVPSolution_sub {α β γ δ η ζ : ℝ} {h₁ h₂ x₁ x₂ : ℝ → ℝ}
    (hx₁ : IsTwoPointBVPSolution α β γ δ η ζ h₁ x₁)
    (hx₂ : IsTwoPointBVPSolution α β γ δ η ζ h₂ x₂) :
    IsTwoPointBVPSolution α β γ δ η ζ (fun t ↦ h₁ t - h₂ t) (fun t ↦ x₁ t - x₂ t) := by
  rcases hx₁ with ⟨hc₁, hd₁, hcd₁, hdd₁, hb0₁, hb1₁⟩
  rcases hx₂ with ⟨hc₂, hd₂, hcd₂, hdd₂, hb0₂, hb1₂⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hd_sub : Set.EqOn (conformableDerivIcc α (fun t ↦ x₁ t - x₂ t))
      (fun t ↦ conformableDerivIcc α x₁ t - conformableDerivIcc α x₂ t) (Set.Icc 0 1) :=
    fun t ht ↦ conformableDerivIcc_sub ht (hd₁ t ht) (hd₂ t ht)
  refine ⟨hc₁.sub hc₂,
    fun t ht ↦ ((hd₁ t ht).hasConformableDerivIccAt.sub
      (hd₂ t ht).hasConformableDerivIccAt).conformableDiffIccAt,
    (hcd₁.sub hcd₂).congr fun t ht ↦ hd_sub ht, fun t ht ↦ ?_, ?_, ?_⟩
  · have hsub := (hdd₁ t ht).sub (hdd₂ t ht)
    rw [show -h₁ t - -h₂ t = -(h₁ t - h₂ t) by ring] at hsub
    exact hsub.congr_of_eqOn hd_sub.symm ht
  · rw [hd_sub h0]; linear_combination hb0₁ - hb0₂
  · rw [hd_sub h1]; linear_combination hb1₁ - hb1₂

/-- Inhomogeneous solution uniqueness: for $\alpha, \beta \in (0, 1]$, $d > 0$, and $h$
continuous on $[0, 1]$, $x$ solves the two-point conformable boundary value problem if and only if
$x$ agrees on $[0, 1]$ with `twoPointGreenOp α β γ δ η ζ h`. -/
theorem isTwoPointBVPSolution_iff_eqOn_twoPointGreenOp {α β γ δ η ζ : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hd : 0 < twoPointDet α γ δ η ζ)
    {h x : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsTwoPointBVPSolution α β γ δ η ζ h x ↔
      ∀ t ∈ Set.Icc 0 1, x t = twoPointGreenOp α β γ δ η ζ h t := by
  have hop := isTwoPointBVPSolution_twoPointGreenOp hα hβ hd hh
  constructor
  · intro hx t ht
    have hzero : IsTwoPointBVPSolution α β γ δ η ζ 0
        (fun u ↦ x u - twoPointGreenOp α β γ δ η ζ h u) := by
      convert isTwoPointBVPSolution_sub hx hop using 1
      ext; simp
    exact sub_eq_zero.mp (eqOn_zero_of_isTwoPointBVPSolution_zero hα.1 hβ.1 hd.ne' hzero t ht)
  · intro heq
    exact isTwoPointBVPSolution_congr_of_eqOn heq hop

/-- `twoPointGreen α γ δ η ζ` is a Green's function for the separated two-point conformable
boundary value problem whenever $\alpha, \beta \in (0, 1]$ and $d > 0$. -/
theorem isTwoPointGreensFunction_twoPointGreen {α β γ δ η ζ : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hd : 0 < twoPointDet α γ δ η ζ) :
    IsTwoPointGreensFunction α β γ δ η ζ (twoPointGreen α γ δ η ζ) :=
  ⟨continuousOn_twoPointGreen hα.1 γ δ η ζ, fun _ hh ↦
    isTwoPointBVPSolution_twoPointGreenOp hα hβ hd hh⟩

/-- Full characterization of the two-point Green's function on $[0, 1]^2$: for
$\alpha, \beta \in (0, 1]$ and $d > 0$, a kernel $K$ satisfies
`IsTwoPointGreensFunction α β γ δ η ζ K` if and only if $K(t, s) = G(t, s)$ on $[0, 1]^2$. -/
theorem isTwoPointGreensFunction_iff_eqOn {α β γ δ η ζ : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hd : 0 < twoPointDet α γ δ η ζ)
    {K : ℝ → ℝ → ℝ} :
    IsTwoPointGreensFunction α β γ δ η ζ K ↔
      ∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, K t s = twoPointGreen α γ δ η ζ t s := by
  constructor
  · rintro ⟨hK_cont, hK_sol⟩
    have hK_slice : ∀ t ∈ Set.Icc 0 1, ContinuousOn (K t) (Set.Icc 0 1) := fun t ht ↦
      hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
    refine eqOn_of_integral_kernel_eq hβ.1 hK_slice
      (fun t _ ↦ continuousOn_twoPointGreen_right hα.1 γ δ η ζ t) fun h hh t ht ↦ ?_
    exact (isTwoPointBVPSolution_iff_eqOn_twoPointGreenOp hα hβ hd hh).mp (hK_sol h hh) t ht
  · intro heq
    refine ⟨(continuousOn_twoPointGreen hα.1 γ δ η ζ).congr ?_, fun h hh ↦ ?_⟩
    · rintro ⟨t, s⟩ ⟨ht, hs⟩
      exact heq t ht s hs
    · refine (isTwoPointBVPSolution_iff_eqOn_twoPointGreenOp hα hβ hd hh).mpr ?_
      intro t ht
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [heq t ht s hs]

/-! ### 3. Fractional Conjugate and Right-Focal Specializations -/

/-- Green's kernel for the fractional conjugate boundary value problem $x(0) = x(1) = 0$:
$G(t, s) = \frac{1}{\alpha} t^\alpha (1 - s^\alpha)$ for $t \le s$ and
$\frac{1}{\alpha} s^\alpha (1 - t^\alpha)$ for $s \le t$. -/
noncomputable def conjugateGreen (α t s : ℝ) : ℝ :=
  if t ≤ s then (1 / α) * t ^ α * (1 - s ^ α) else (1 / α) * s ^ α * (1 - t ^ α)

/-- Definitional unfolding of `conjugateGreen`. -/
theorem conjugateGreen_def (α t s : ℝ) :
    conjugateGreen α t s =
      if t ≤ s then (1 / α) * t ^ α * (1 - s ^ α) else (1 / α) * s ^ α * (1 - t ^ α) := rfl

/-- Upper-triangular branch ($t \le s$) of `conjugateGreen`. -/
theorem conjugateGreen_of_le (α : ℝ) {t s : ℝ} (hts : t ≤ s) :
    conjugateGreen α t s = (1 / α) * t ^ α * (1 - s ^ α) := by
  simp [conjugateGreen_def, hts]

/-- Lower-triangular branch ($s \le t$) of `conjugateGreen`. -/
theorem conjugateGreen_of_ge (α : ℝ) {t s : ℝ} (hst : s ≤ t) :
    conjugateGreen α t s = (1 / α) * s ^ α * (1 - t ^ α) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp [conjugateGreen_def]
  · simp [conjugateGreen_def, not_le.mpr hlt]

private theorem conjugateGreen_eq_min_max (α t s : ℝ) :
    conjugateGreen α t s = (1 / α) * (min t s) ^ α * (1 - (max t s) ^ α) := by
  rcases le_total t s with hts | hst
  · rw [conjugateGreen_of_le α hts, min_eq_left hts, max_eq_right hts]
  · rw [conjugateGreen_of_ge α hst, min_eq_right hst, max_eq_left hst]

/-- Symmetry of the conjugate Green's kernel. -/
theorem conjugateGreen_symm (α t s : ℝ) : conjugateGreen α t s = conjugateGreen α s t := by
  simp only [conjugateGreen_eq_min_max, min_comm, max_comm]

/-- Specialization identity: `twoPointGreen α 1 0 1 0 t s = conjugateGreen α t s` for `0 < α`. -/
theorem twoPointGreen_conjugate {α : ℝ} (hα : 0 < α) (t s : ℝ) :
    twoPointGreen α 1 0 1 0 t s = conjugateGreen α t s := by
  have hd : twoPointDet α 1 0 1 0 = 1 / α := by simp
  rw [twoPointGreen_eq_min_max, conjugateGreen_eq_min_max, hd, one_div_one_div]
  field_simp [hα.ne']
  ring

/-- Joint continuity of `conjugateGreen α` on $[0, 1]^2$ for `0 < α`. -/
theorem continuousOn_conjugateGreen {α : ℝ} (hα : 0 < α) :
    ContinuousOn (Function.uncurry (conjugateGreen α)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  (continuousOn_twoPointGreen hα 1 0 1 0).congr fun ⟨t, s⟩ _ ↦
    (twoPointGreen_conjugate hα t s).symm

/-- Solution predicate for the conformable conjugate boundary value problem
$-D^\beta D^\alpha x(t) = h(t)$ on $[0, 1]$, $x(0) = x(1) = 0$. -/
def IsConjugateBVPSolution (α β : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
    ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
    x 0 = 0 ∧ x 1 = 0

/-- Definitional unfolding of `IsConjugateBVPSolution`. -/
theorem isConjugateBVPSolution_def {α β : ℝ} {h x : ℝ → ℝ} :
    IsConjugateBVPSolution α β h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
        x 0 = 0 ∧ x 1 = 0 := Iff.rfl

/-- Equational characterization of `IsConjugateBVPSolution` for `grind`. -/
@[grind =] theorem isConjugateBVPSolution_iff {α β : ℝ} {h x : ℝ → ℝ} :
    IsConjugateBVPSolution α β h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
        x 0 = 0 ∧ x 1 = 0 := Iff.rfl

private theorem isConjugateBVPSolution_iff_isTwoPoint {α β : ℝ} {h x : ℝ → ℝ} :
    IsConjugateBVPSolution α β h x ↔ IsTwoPointBVPSolution α β 1 0 1 0 h x := by
  simp [isConjugateBVPSolution_def, isTwoPointBVPSolution_def]

/-- Green's function predicate for the conformable conjugate boundary value problem
$x(0) = x(1) = 0$. -/
def IsConjugateGreensFunction (α β : ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
      IsConjugateBVPSolution α β h (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (β - 1))

/-- Definitional unfolding of `IsConjugateGreensFunction`. -/
theorem isConjugateGreensFunction_def {α β : ℝ} {K : ℝ → ℝ → ℝ} :
    IsConjugateGreensFunction α β K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
          IsConjugateBVPSolution α β h
            (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (β - 1)) := Iff.rfl

private theorem isConjugateGreensFunction_iff_isTwoPoint {α β : ℝ} {K : ℝ → ℝ → ℝ} :
    IsConjugateGreensFunction α β K ↔ IsTwoPointGreensFunction α β 1 0 1 0 K := by
  simp only [isConjugateGreensFunction_def, isTwoPointGreensFunction_def,
    isConjugateBVPSolution_iff_isTwoPoint]

/-- Forward BVP verification for the conjugate Green's integral operator. -/
theorem isConjugateBVPSolution_integral {α β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsConjugateBVPSolution α β h
      (fun t ↦ ∫ s in (0 : ℝ)..1, conjugateGreen α t s * h s * s ^ (β - 1)) := by
  have hd : 0 < twoPointDet α 1 0 1 0 := by simp [hα.1]
  rw [isConjugateBVPSolution_iff_isTwoPoint]
  have hop := isTwoPointBVPSolution_twoPointGreenOp hα hβ hd hh
  refine isTwoPointBVPSolution_congr_of_eqOn (fun t _ ↦ ?_) hop
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [twoPointGreen_conjugate hα.1]

/-- Solution uniqueness for the conjugate boundary value problem on $[0, 1]$. -/
theorem isConjugateBVPSolution_iff_eqOn {α β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) {h x : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsConjugateBVPSolution α β h x ↔
      ∀ t ∈ Set.Icc 0 1, x t = ∫ s in (0 : ℝ)..1, conjugateGreen α t s * h s * s ^ (β - 1) := by
  have hd : 0 < twoPointDet α 1 0 1 0 := by simp [hα.1]
  rw [isConjugateBVPSolution_iff_isTwoPoint,
    isTwoPointBVPSolution_iff_eqOn_twoPointGreenOp hα hβ hd hh]
  simp only [twoPointGreenOp_apply, twoPointGreen_conjugate hα.1]

/-- `conjugateGreen α` is a Green's function for the conformable conjugate boundary value
problem. -/
theorem isConjugateGreensFunction_conjugateGreen {α β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) :
    IsConjugateGreensFunction α β (conjugateGreen α) :=
  ⟨continuousOn_conjugateGreen hα.1, fun _ hh ↦ isConjugateBVPSolution_integral hα hβ hh⟩

/-- Full characterization of the conjugate Green's function on $[0, 1]^2$. -/
theorem isConjugateGreensFunction_iff_eqOn {α β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) {K : ℝ → ℝ → ℝ} :
    IsConjugateGreensFunction α β K ↔
      ∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, K t s = conjugateGreen α t s := by
  have hd : 0 < twoPointDet α 1 0 1 0 := by simp [hα.1]
  rw [isConjugateGreensFunction_iff_isTwoPoint,
    isTwoPointGreensFunction_iff_eqOn hα hβ hd]
  simp only [twoPointGreen_conjugate hα.1]

/-- Green's kernel for the fractional right-focal boundary value problem $x(0) = D^\alpha x(1) = 0$:
$G(t, s) = \frac{1}{\alpha} \min(t, s)^\alpha$. -/
noncomputable def rightFocalTwoGreen (α t s : ℝ) : ℝ :=
  if t ≤ s then (1 / α) * t ^ α else (1 / α) * s ^ α

/-- Definitional unfolding of `rightFocalTwoGreen`. -/
theorem rightFocalTwoGreen_def (α t s : ℝ) :
    rightFocalTwoGreen α t s = if t ≤ s then (1 / α) * t ^ α else (1 / α) * s ^ α := rfl

/-- Upper-triangular branch ($t \le s$) of `rightFocalTwoGreen`. -/
theorem rightFocalTwoGreen_of_le (α : ℝ) {t s : ℝ} (hts : t ≤ s) :
    rightFocalTwoGreen α t s = (1 / α) * t ^ α := by
  simp [rightFocalTwoGreen_def, hts]

/-- Lower-triangular branch ($s \le t$) of `rightFocalTwoGreen`. -/
theorem rightFocalTwoGreen_of_ge (α : ℝ) {t s : ℝ} (hst : s ≤ t) :
    rightFocalTwoGreen α t s = (1 / α) * s ^ α := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp [rightFocalTwoGreen_def]
  · simp [rightFocalTwoGreen_def, not_le.mpr hlt]

private theorem rightFocalTwoGreen_eq_min (α t s : ℝ) :
    rightFocalTwoGreen α t s = (1 / α) * (min t s) ^ α := by
  rcases le_total t s with hts | hst
  · rw [rightFocalTwoGreen_of_le α hts, min_eq_left hts]
  · rw [rightFocalTwoGreen_of_ge α hst, min_eq_right hst]

/-- Symmetry of the right-focal Green's kernel. -/
theorem rightFocalTwoGreen_symm (α t s : ℝ) :
    rightFocalTwoGreen α t s = rightFocalTwoGreen α s t := by
  simp only [rightFocalTwoGreen_eq_min, min_comm]

/-- Specialization identity: `twoPointGreen α 1 0 0 1 t s = rightFocalTwoGreen α t s`. -/
theorem twoPointGreen_rightFocal (α t s : ℝ) :
    twoPointGreen α 1 0 0 1 t s = rightFocalTwoGreen α t s := by
  have hd : twoPointDet α 1 0 0 1 = 1 := by simp
  rw [twoPointGreen_eq_min_max, rightFocalTwoGreen_eq_min, hd]
  ring

/-- Joint continuity of `rightFocalTwoGreen α` on $[0, 1]^2$ for `0 < α`. -/
theorem continuousOn_rightFocalTwoGreen {α : ℝ} (hα : 0 < α) :
    ContinuousOn (Function.uncurry (rightFocalTwoGreen α)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  (continuousOn_twoPointGreen hα 1 0 0 1).congr fun ⟨t, s⟩ _ ↦
    (twoPointGreen_rightFocal α t s).symm

/-- Solution predicate for the conformable right-focal boundary value problem
$-D^\beta D^\alpha x(t) = h(t)$ on $[0, 1]$, $x(0) = D^\alpha x(1) = 0$. -/
def IsRightFocalTwoBVPSolution (α β : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
    ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
    x 0 = 0 ∧ conformableDerivIcc α x 1 = 0

/-- Definitional unfolding of `IsRightFocalTwoBVPSolution`. -/
theorem isRightFocalTwoBVPSolution_def {α β : ℝ} {h x : ℝ → ℝ} :
    IsRightFocalTwoBVPSolution α β h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
        x 0 = 0 ∧ conformableDerivIcc α x 1 = 0 := Iff.rfl

/-- Equational characterization of `IsRightFocalTwoBVPSolution` for `grind`. -/
@[grind =] theorem isRightFocalTwoBVPSolution_iff {α β : ℝ} {h x : ℝ → ℝ} :
    IsRightFocalTwoBVPSolution α β h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
        x 0 = 0 ∧ conformableDerivIcc α x 1 = 0 := Iff.rfl

private theorem isRightFocalTwoBVPSolution_iff_isTwoPoint {α β : ℝ} {h x : ℝ → ℝ} :
    IsRightFocalTwoBVPSolution α β h x ↔ IsTwoPointBVPSolution α β 1 0 0 1 h x := by
  simp [isRightFocalTwoBVPSolution_def, isTwoPointBVPSolution_def]

/-- Green's function predicate for the conformable right-focal boundary value problem
$x(0) = D^\alpha x(1) = 0$. -/
def IsRightFocalTwoGreensFunction (α β : ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
      IsRightFocalTwoBVPSolution α β h
        (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (β - 1))

/-- Definitional unfolding of `IsRightFocalTwoGreensFunction`. -/
theorem isRightFocalTwoGreensFunction_def {α β : ℝ} {K : ℝ → ℝ → ℝ} :
    IsRightFocalTwoGreensFunction α β K ↔
      ContinuousOn (Function.uncurry K) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
          IsRightFocalTwoBVPSolution α β h
            (fun t ↦ ∫ s in (0 : ℝ)..1, K t s * h s * s ^ (β - 1)) := Iff.rfl

private theorem isRightFocalTwoGreensFunction_iff_isTwoPoint {α β : ℝ} {K : ℝ → ℝ → ℝ} :
    IsRightFocalTwoGreensFunction α β K ↔ IsTwoPointGreensFunction α β 1 0 0 1 K := by
  simp only [isRightFocalTwoGreensFunction_def, isTwoPointGreensFunction_def,
    isRightFocalTwoBVPSolution_iff_isTwoPoint]

/-- Forward BVP verification for the right-focal Green's integral operator. -/
theorem isRightFocalTwoBVPSolution_integral {α β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsRightFocalTwoBVPSolution α β h
      (fun t ↦ ∫ s in (0 : ℝ)..1, rightFocalTwoGreen α t s * h s * s ^ (β - 1)) := by
  have hd : 0 < twoPointDet α 1 0 0 1 := by simp
  rw [isRightFocalTwoBVPSolution_iff_isTwoPoint]
  have hop := isTwoPointBVPSolution_twoPointGreenOp hα hβ hd hh
  refine isTwoPointBVPSolution_congr_of_eqOn (fun t _ ↦ ?_) hop
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [twoPointGreen_rightFocal α]

/-- Solution uniqueness for the right-focal boundary value problem on $[0, 1]$. -/
theorem isRightFocalTwoBVPSolution_iff_eqOn {α β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) {h x : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsRightFocalTwoBVPSolution α β h x ↔
      ∀ t ∈ Set.Icc 0 1,
        x t = ∫ s in (0 : ℝ)..1, rightFocalTwoGreen α t s * h s * s ^ (β - 1) := by
  have hd : 0 < twoPointDet α 1 0 0 1 := by simp
  rw [isRightFocalTwoBVPSolution_iff_isTwoPoint,
    isTwoPointBVPSolution_iff_eqOn_twoPointGreenOp hα hβ hd hh]
  simp only [twoPointGreenOp_apply, twoPointGreen_rightFocal α]

/-- `rightFocalTwoGreen α` is a Green's function for the conformable right-focal boundary value
problem. -/
theorem isRightFocalTwoGreensFunction_rightFocalTwoGreen {α β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) :
    IsRightFocalTwoGreensFunction α β (rightFocalTwoGreen α) :=
  ⟨continuousOn_rightFocalTwoGreen hα.1, fun _ hh ↦
    isRightFocalTwoBVPSolution_integral hα hβ hh⟩

/-- Full characterization of the right-focal Green's function on $[0, 1]^2$. -/
theorem isRightFocalTwoGreensFunction_iff_eqOn {α β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) {K : ℝ → ℝ → ℝ} :
    IsRightFocalTwoGreensFunction α β K ↔
      ∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, K t s = rightFocalTwoGreen α t s := by
  have hd : 0 < twoPointDet α 1 0 0 1 := by simp
  rw [isRightFocalTwoGreensFunction_iff_isTwoPoint,
    isTwoPointGreensFunction_iff_eqOn hα hβ hd]
  simp only [twoPointGreen_rightFocal α]

/-! ### 4. Comparison with the Riemann–Liouville Dirichlet Green's Kernel -/

/-- Explicit separation between the conformable conjugate Green's kernel at $\alpha = 1/2$ and the
Riemann–Liouville Dirichlet Green's kernel of sequential order $3/2$ at the midpoint
$(t, s) = (1/2, 1/2) \in [0, 1]^2$: the former equals $\sqrt{2} - 1 < 1/2$ whereas the latter
equals $1/\sqrt{\pi} > 1/2$. -/
theorem conjugateGreen_ne_profileGreenKernel_fractionalPowerProfile :
    conjugateGreen (1 / 2) (1 / 2) (1 / 2) ≠
      ODE.profileGreenKernel (ODE.fractionalPowerProfile (3 / 2)) 0 1 (1 / 2) (1 / 2) := by
  have hlhs_lt : conjugateGreen (1 / 2) (1 / 2) (1 / 2) < 1 / 2 := by
    rw [conjugateGreen_of_le (1 / 2) le_rfl]
    set u : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
    have hu_sq : u ^ 2 = 1 / 2 := by
      dsimp only [u]; rw [← Real.sqrt_eq_rpow]; exact Real.sq_sqrt (by norm_num)
    have h2u_lt : 2 * u < 3 / 2 := by nlinarith [sq_nonneg (2 * u - 3 / 2), hu_sq]
    have hval : 1 / (1 / 2 : ℝ) * u * (1 - u) = 2 * u - 1 := by
      calc 1 / (1 / 2 : ℝ) * u * (1 - u) = 2 * u - 2 * u ^ 2 := by ring
        _ = 2 * u - 1 := by rw [hu_sq]; ring
    rw [hval]; linarith
  have hrhs_gt : 1 / 2 <
      ODE.profileGreenKernel (ODE.fractionalPowerProfile (3 / 2)) 0 1 (1 / 2) (1 / 2) := by
    have hmid := ODE.profileGreenKernel_fractionalPowerProfile_midpoint (a := (0 : ℝ)) (b := 1)
      (α := 3 / 2) zero_le_one (by norm_num)
    simp only [zero_add, sub_zero] at hmid
    rw [hmid]
    have h14 : (1 / 4 : ℝ) ^ (3 / 2 - 1 : ℝ) = 1 / 2 := by
      rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hgam : Real.Gamma (3 / 2) = 1 / 2 * √Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    rw [h14, hgam]
    have hsqrt_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsqrt_lt : √Real.pi < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_four])
    have hrhs_eq : (1 / 2 : ℝ) / (1 / 2 * √Real.pi) = 1 / √Real.pi := by
      field_simp [hsqrt_pos.ne']
    rw [hrhs_eq]
    exact lt_of_eq_of_lt (by norm_num) (one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt)
  exact ne_of_lt (hlhs_lt.trans hrhs_gt)

/-! ### 5. Two-Point Kernel Bounds, Boundary Counterexample, and Sharp Interior Bounds -/

/-- Auxiliary lower-bound factor
$g(t) = \min\left\{\frac{\alpha\delta + \gamma t^\alpha}{\alpha\delta + \gamma},
\frac{\alpha\zeta + \eta(1 - t^\alpha)}{\alpha\zeta + \eta}\right\}$. -/
noncomputable def twoPointBoundAux (α γ δ η ζ t : ℝ) : ℝ :=
  min ((α * δ + γ * t ^ α) / (α * δ + γ)) ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η))

/-- Definitional unfolding of `twoPointBoundAux`. -/
theorem twoPointBoundAux_def (α γ δ η ζ t : ℝ) :
    twoPointBoundAux α γ δ η ζ t =
      min ((α * δ + γ * t ^ α) / (α * δ + γ)) ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η)) := rfl

/-- Pointwise evaluation formula for `twoPointBoundAux`. -/
@[simp, grind =] theorem twoPointBoundAux_apply (α γ δ η ζ t : ℝ) :
    twoPointBoundAux α γ δ η ζ t =
      min ((α * δ + γ * t ^ α) / (α * δ + γ)) ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η)) := rfl

/-- Left denominator positivity: $0 < \alpha\delta + \gamma$ whenever $0 < \alpha$,
$\gamma, \delta \ge 0$, and $d(\alpha, \gamma, \delta, \eta, \zeta) > 0$. -/
theorem twoPoint_left_denom_pos {α γ δ η ζ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hd : 0 < twoPointDet α γ δ η ζ) :
    0 < α * δ + γ := by
  by_contra hle; push Not at hle
  have h1 : α * δ = 0 := by nlinarith [mul_nonneg hα.le hδ]
  have h2 : γ = 0 := by nlinarith [mul_nonneg hα.le hδ]
  simp [h2, (mul_eq_zero.mp h1).resolve_left hα.ne'] at hd

/-- Right denominator positivity: $0 < \alpha\zeta + \eta$ whenever $0 < \alpha$,
$\eta, \zeta \ge 0$, and $d(\alpha, \gamma, \delta, \eta, \zeta) > 0$. -/
theorem twoPoint_right_denom_pos {α γ δ η ζ : ℝ} (hα : 0 < α) (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hd : 0 < twoPointDet α γ δ η ζ) :
    0 < α * ζ + η := by
  by_contra hle; push Not at hle
  have h1 : α * ζ = 0 := by nlinarith [mul_nonneg hα.le hζ]
  have h2 : η = 0 := by nlinarith [mul_nonneg hα.le hζ]
  simp [h2, (mul_eq_zero.mp h1).resolve_left hα.ne'] at hd

/-- Boundary equality counterexample on $[0, 1]^2$ with strictly positive parameters: at
$\alpha = 1/2$, $\gamma = \delta = \eta = \zeta = 1$ ($d = 4 > 0$), $t = 1/16 \in [0, 1]$, and
$s = 1 \in [0, 1]$, both $g(t) G(s, s)$ and $G(t, s)$ equal $3/8$, so strict inequality fails on
$[0, 1]^2$. -/
theorem twoPointGreen_strict_lower_counterexample_Icc :
    twoPointBoundAux (1 / 2) 1 1 1 1 (1 / 16) * twoPointGreen (1 / 2) 1 1 1 1 1 1 =
      twoPointGreen (1 / 2) 1 1 1 1 (1 / 16) 1 := by
  have hdet : twoPointDet (1 / 2) 1 1 1 1 = 4 := by norm_num
  have hrpow16 : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [twoPointBoundAux_def, twoPointGreen_diag, twoPointGreen_of_le (1 / 2) 1 1 1 1 (by norm_num),
    hdet, hrpow16, Real.one_rpow]
  norm_num

/-- Disproof of the universal strict lower inequality on $[0, 1]^2$ even under all parameter
assumptions $\alpha, \beta \in (0, 1]$, $\gamma, \delta, \eta, \zeta \ge 0$, $d > 0$. -/
theorem not_forall_twoPointGreen_strict_lower_Icc :
    ¬ ∀ α β γ δ η ζ : ℝ, α ∈ Set.Ioc 0 1 → β ∈ Set.Ioc 0 1 →
      0 ≤ γ → 0 ≤ δ → 0 ≤ η → 0 ≤ ζ → 0 < twoPointDet α γ δ η ζ →
      ∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1,
        twoPointBoundAux α γ δ η ζ t * twoPointGreen α γ δ η ζ s s <
          twoPointGreen α γ δ η ζ t s := by
  intro hall
  have hlt := hall (1 / 2) (1 / 2) 1 1 1 1 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    zero_le_one zero_le_one zero_le_one zero_le_one (by norm_num) (1 / 16)
    ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩
  linarith [twoPointGreen_strict_lower_counterexample_Icc]

private theorem twoPoint_left_ratio_le {α γ δ u v : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hu0 : 0 ≤ u) (hv1 : v ≤ 1) (hl : 0 < α * δ + γ) :
    (α * δ + γ * u) / (α * δ + γ) * (δ + (γ / α) * v) ≤ δ + (γ / α) * u := by
  have hnum : 0 ≤ α * δ + γ * u := by positivity
  have hden : α * δ + γ * v ≤ α * δ + γ := by nlinarith
  have hmul : (α * δ + γ * u) / (α * δ + γ) * (α * δ + γ * v) ≤ α * δ + γ * u :=
    (mul_le_mul_of_nonneg_left hden (div_nonneg hnum hl.le)).trans_eq (div_mul_cancel₀ _ hl.ne')
  have hdiv := div_le_div_of_nonneg_right hmul hα.le
  rw [mul_div_assoc] at hdiv
  rwa [show δ + (γ / α) * v = (α * δ + γ * v) / α by field_simp [hα.ne'],
    show δ + (γ / α) * u = (α * δ + γ * u) / α by field_simp [hα.ne']]

private theorem twoPoint_left_ratio_lt {α γ δ u v : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hLu : 0 < α * δ + γ * u) (hv1 : v < 1) (hl : 0 < α * δ + γ) :
    (α * δ + γ * u) / (α * δ + γ) * (δ + (γ / α) * v) < δ + (γ / α) * u := by
  have hden : α * δ + γ * v < α * δ + γ := by nlinarith
  have hmul : (α * δ + γ * u) / (α * δ + γ) * (α * δ + γ * v) < α * δ + γ * u :=
    (mul_lt_mul_of_pos_left hden (div_pos hLu hl)).trans_eq (div_mul_cancel₀ _ hl.ne')
  have hdiv := div_lt_div_of_pos_right hmul hα
  rw [mul_div_assoc] at hdiv
  rwa [show δ + (γ / α) * v = (α * δ + γ * v) / α by field_simp [hα.ne'],
    show δ + (γ / α) * u = (α * δ + γ * u) / α by field_simp [hα.ne']]

/-- Sharp closed-square kernel bounds on $[0, 1]^2$:
$g(t) G(s, s) \le G(t, s) \le G(s, s)$ for all $t, s \in [0, 1]$. -/
theorem twoPointGreen_bounds_Icc {α γ δ η ζ t s : ℝ} (hα : α ∈ Set.Ioc 0 1) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hd : 0 < twoPointDet α γ δ η ζ)
    (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    twoPointBoundAux α γ δ η ζ t * twoPointGreen α γ δ η ζ s s ≤
        twoPointGreen α γ δ η ζ t s ∧
      twoPointGreen α γ δ η ζ t s ≤ twoPointGreen α γ δ η ζ s s := by
  have hα_pos : 0 < α := hα.1
  have hl_pos := twoPoint_left_denom_pos hα_pos hγ hδ hd
  have hr_pos := twoPoint_right_denom_pos hα_pos hη hζ hd
  have ht0 : 0 ≤ t ^ α := Real.rpow_nonneg ht.1 α
  have hs0 : 0 ≤ s ^ α := Real.rpow_nonneg hs.1 α
  have hs1 : s ^ α ≤ 1 := Real.rpow_le_one hs.1 hs.2 hα_pos.le
  have h1s0 : 0 ≤ 1 - s ^ α := sub_nonneg.mpr hs1
  have h1t0 : 0 ≤ 1 - t ^ α := sub_nonneg.mpr (Real.rpow_le_one ht.1 ht.2 hα_pos.le)
  have hLs_nn : 0 ≤ δ + (γ / α) * s ^ α := by positivity
  have hRs_nn : 0 ≤ ζ + (η / α) * (1 - s ^ α) := by positivity
  have hGss_nn : 0 ≤ twoPointGreen α γ δ η ζ s s := by rw [twoPointGreen_diag]; positivity
  rcases le_total t s with hts | hst
  · refine ⟨?_, ?_⟩
    · have hratio := twoPoint_left_ratio_le hα_pos hγ hδ ht0 hs1 hl_pos
      calc twoPointBoundAux α γ δ η ζ t * twoPointGreen α γ δ η ζ s s
          ≤ (α * δ + γ * t ^ α) / (α * δ + γ) * twoPointGreen α γ δ η ζ s s :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hGss_nn
        _ = (1 / twoPointDet α γ δ η ζ) *
              ((α * δ + γ * t ^ α) / (α * δ + γ) * (δ + (γ / α) * s ^ α)) *
              (ζ + (η / α) * (1 - s ^ α)) := by rw [twoPointGreen_diag]; ring
        _ ≤ (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
              (ζ + (η / α) * (1 - s ^ α)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio (one_div_nonneg.mpr hd.le)) hRs_nn
        _ = twoPointGreen α γ δ η ζ t s := (twoPointGreen_of_le α γ δ η ζ hts).symm
    · have hL_le : δ + (γ / α) * t ^ α ≤ δ + (γ / α) * s ^ α :=
        add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 hts hα_pos.le)
          (div_nonneg hγ hα_pos.le)) δ
      rw [twoPointGreen_of_le α γ δ η ζ hts, twoPointGreen_diag]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL_le (one_div_nonneg.mpr hd.le)) hRs_nn
  · refine ⟨?_, ?_⟩
    · have hratio := twoPoint_left_ratio_le hα_pos hη hζ h1t0 (by linarith : 1 - s ^ α ≤ 1) hr_pos
      calc twoPointBoundAux α γ δ η ζ t * twoPointGreen α γ δ η ζ s s
          ≤ (α * ζ + η * (1 - t ^ α)) / (α * ζ + η) * twoPointGreen α γ δ η ζ s s :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hGss_nn
        _ = (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
              ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η) * (ζ + (η / α) * (1 - s ^ α))) := by
            rw [twoPointGreen_diag]; ring
        _ ≤ (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
              (ζ + (η / α) * (1 - t ^ α)) :=
            mul_le_mul_of_nonneg_left hratio (mul_nonneg (one_div_nonneg.mpr hd.le) hLs_nn)
        _ = twoPointGreen α γ δ η ζ t s := (twoPointGreen_of_ge α γ δ η ζ hst).symm
    · have hR_le : ζ + (η / α) * (1 - t ^ α) ≤ ζ + (η / α) * (1 - s ^ α) :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (sub_le_sub_left (Real.rpow_le_rpow hs.1 hst hα_pos.le) 1) (div_nonneg hη hα_pos.le)) ζ
      rw [twoPointGreen_of_ge α γ δ η ζ hst, twoPointGreen_diag]
      exact mul_le_mul_of_nonneg_left hR_le (mul_nonneg (one_div_nonneg.mpr hd.le) hLs_nn)

private theorem twoPoint_sum_pos {α a b w : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 < w) (hden : 0 < α * a + b) : 0 < α * a + b * w := by
  rcases eq_or_lt_of_le ha with rfl | _
  · have hb_pos : 0 < b := by simpa using hden
    positivity
  · positivity

/-- Sharp open-square kernel bounds on $(0, 1)^2$: under the exact parameter assumptions
$\alpha \in (0, 1]$, $\gamma, \delta, \eta, \zeta \ge 0$, $d > 0$, every $t, s \in (0, 1)$
satisfies $0 < g(t) G(s, s) < G(t, s) \le G(s, s)$. -/
theorem twoPointGreen_strict_bounds_Ioo {α γ δ η ζ t s : ℝ} (hα : α ∈ Set.Ioc 0 1) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hd : 0 < twoPointDet α γ δ η ζ)
    (ht : t ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1) :
    0 < twoPointBoundAux α γ δ η ζ t * twoPointGreen α γ δ η ζ s s ∧
      twoPointBoundAux α γ δ η ζ t * twoPointGreen α γ δ η ζ s s <
        twoPointGreen α γ δ η ζ t s ∧
      twoPointGreen α γ δ η ζ t s ≤ twoPointGreen α γ δ η ζ s s := by
  have hα_pos : 0 < α := hα.1
  have hupper := (twoPointGreen_bounds_Icc hα hγ hδ hη hζ hd (Set.Ioo_subset_Icc_self ht)
    (Set.Ioo_subset_Icc_self hs)).2
  have hl_pos : 0 < α * δ + γ := twoPoint_left_denom_pos hα_pos hγ hδ hd
  have hr_pos : 0 < α * ζ + η := twoPoint_right_denom_pos hα_pos hη hζ hd
  have ht_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht.1 α
  have ht_lt : t ^ α < 1 := Real.rpow_lt_one ht.1.le ht.2 hα_pos
  have hs_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs.1 α
  have hs_lt : s ^ α < 1 := Real.rpow_lt_one hs.1.le hs.2 hα_pos
  have hLt_pos := twoPoint_sum_pos hα_pos hδ hγ ht_pos hl_pos
  have hLs_pos := twoPoint_sum_pos hα_pos hδ hγ hs_pos hl_pos
  have hRt_pos := twoPoint_sum_pos hα_pos hζ hη (sub_pos.mpr ht_lt) hr_pos
  have hRs_pos := twoPoint_sum_pos hα_pos hζ hη (sub_pos.mpr hs_lt) hr_pos
  have haux_pos : 0 < twoPointBoundAux α γ δ η ζ t :=
    lt_min (div_pos hLt_pos hl_pos) (div_pos hRt_pos hr_pos)
  have hLs_pos' : 0 < δ + (γ / α) * s ^ α := by
    rw [show δ + (γ / α) * s ^ α = (α * δ + γ * s ^ α) / α by field_simp [hα_pos.ne']]
    exact div_pos hLs_pos hα_pos
  have hRs_pos' : 0 < ζ + (η / α) * (1 - s ^ α) := by
    rw [show ζ + (η / α) * (1 - s ^ α) = (α * ζ + η * (1 - s ^ α)) / α by
      field_simp [hα_pos.ne']]
    exact div_pos hRs_pos hα_pos
  have hGss_pos : 0 < twoPointGreen α γ δ η ζ s s := by rw [twoPointGreen_diag]; positivity
  have hstrict : twoPointBoundAux α γ δ η ζ t * twoPointGreen α γ δ η ζ s s <
      twoPointGreen α γ δ η ζ t s := by
    rcases le_total t s with hts | hst
    · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · have hη_pos : 0 < η := by
          by_contra hη0; have : η = 0 := le_antisymm (not_lt.mp hη0) hη; simp [this] at hd
        have hR_lt : (α * ζ + η * (1 - t ^ α)) / (α * ζ + η) < 1 := by
          rw [div_lt_one hr_pos]; nlinarith
        have hG_eq : twoPointGreen α 0 δ η ζ t s = twoPointGreen α 0 δ η ζ s s := by
          rw [twoPointGreen_of_le α 0 δ η ζ hts, twoPointGreen_diag]
          simp only [zero_div, zero_mul, add_zero]
        rw [hG_eq]
        simpa using mul_lt_mul_of_pos_right ((min_le_right _ _).trans_lt hR_lt) hGss_pos
      · have hratio := twoPoint_left_ratio_lt hα_pos hγ_pos hLt_pos hs_lt hl_pos
        calc twoPointBoundAux α γ δ η ζ t * twoPointGreen α γ δ η ζ s s
            ≤ (α * δ + γ * t ^ α) / (α * δ + γ) * twoPointGreen α γ δ η ζ s s :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hGss_pos.le
          _ = (1 / twoPointDet α γ δ η ζ) *
                ((α * δ + γ * t ^ α) / (α * δ + γ) * (δ + (γ / α) * s ^ α)) *
                (ζ + (η / α) * (1 - s ^ α)) := by rw [twoPointGreen_diag]; ring
          _ < (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * t ^ α) *
                (ζ + (η / α) * (1 - s ^ α)) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hratio (one_div_pos.mpr hd)) hRs_pos'
          _ = twoPointGreen α γ δ η ζ t s := (twoPointGreen_of_le α γ δ η ζ hts).symm
    · rcases eq_or_lt_of_le hη with rfl | hη_pos
      · have hγ_pos : 0 < γ := by
          by_contra hγ0; have : γ = 0 := le_antisymm (not_lt.mp hγ0) hγ; simp [this] at hd
        have hL_lt : (α * δ + γ * t ^ α) / (α * δ + γ) < 1 := by
          rw [div_lt_one hl_pos]; nlinarith
        have hG_eq : twoPointGreen α γ δ 0 ζ t s = twoPointGreen α γ δ 0 ζ s s := by
          rw [twoPointGreen_of_ge α γ δ 0 ζ hst, twoPointGreen_diag]
          simp only [zero_div, zero_mul, add_zero]
        rw [hG_eq]
        simpa using mul_lt_mul_of_pos_right ((min_le_left _ _).trans_lt hL_lt) hGss_pos
      · have hratio := twoPoint_left_ratio_lt hα_pos hη_pos hRt_pos (by linarith : 1 - s ^ α < 1)
          hr_pos
        calc twoPointBoundAux α γ δ η ζ t * twoPointGreen α γ δ η ζ s s
            ≤ (α * ζ + η * (1 - t ^ α)) / (α * ζ + η) * twoPointGreen α γ δ η ζ s s :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hGss_pos.le
          _ = (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
                ((α * ζ + η * (1 - t ^ α)) / (α * ζ + η) * (ζ + (η / α) * (1 - s ^ α))) := by
              rw [twoPointGreen_diag]; ring
          _ < (1 / twoPointDet α γ δ η ζ) * (δ + (γ / α) * s ^ α) *
                (ζ + (η / α) * (1 - t ^ α)) :=
              mul_lt_mul_of_pos_left hratio (mul_pos (one_div_pos.mpr hd) hLs_pos')
          _ = twoPointGreen α γ δ η ζ t s := (twoPointGreen_of_ge α γ δ η ζ hst).symm
  exact ⟨mul_pos haux_pos hGss_pos, hstrict, hupper⟩

/-! ### 6. Three-Point Conformable Boundary Value Problem -/

/-- Direct solution formula for the three-point conformable boundary value problem
$-D^\beta D^\alpha x(t) = h(t)$ on $[0, 1]$, $x(0) = 0$, $\delta x(\eta) = x(1)$. -/
noncomputable def threePointSolution (α β δ η : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-1 / α) * (∫ s in (0 : ℝ)..t, (t ^ α - s ^ α) * h s * s ^ (β - 1)) -
    (δ * t ^ α / (α * (1 - δ * η ^ α))) *
      (∫ s in (0 : ℝ)..η, (η ^ α - s ^ α) * h s * s ^ (β - 1)) +
    (t ^ α / (α * (1 - δ * η ^ α))) *
      (∫ s in (0 : ℝ)..1, (1 - s ^ α) * h s * s ^ (β - 1))

/-- Definitional unfolding of `threePointSolution`. -/
theorem threePointSolution_def (α β δ η : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    threePointSolution α β δ η h t =
      (-1 / α) * (∫ s in (0 : ℝ)..t, (t ^ α - s ^ α) * h s * s ^ (β - 1)) -
        (δ * t ^ α / (α * (1 - δ * η ^ α))) *
          (∫ s in (0 : ℝ)..η, (η ^ α - s ^ α) * h s * s ^ (β - 1)) +
        (t ^ α / (α * (1 - δ * η ^ α))) *
          (∫ s in (0 : ℝ)..1, (1 - s ^ α) * h s * s ^ (β - 1)) := rfl

/-- Pointwise evaluation formula for `threePointSolution`. -/
@[simp, grind =] theorem threePointSolution_apply (α β δ η : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    threePointSolution α β δ η h t =
      (-1 / α) * (∫ s in (0 : ℝ)..t, (t ^ α - s ^ α) * h s * s ^ (β - 1)) -
        (δ * t ^ α / (α * (1 - δ * η ^ α))) *
          (∫ s in (0 : ℝ)..η, (η ^ α - s ^ α) * h s * s ^ (β - 1)) +
        (t ^ α / (α * (1 - δ * η ^ α))) *
          (∫ s in (0 : ℝ)..1, (1 - s ^ α) * h s * s ^ (β - 1)) := rfl

/-- Solution predicate for the three-point conformable boundary value problem
$-D^\beta D^\alpha x(t) = h(t)$ on $[0, 1]$, $x(0) = 0$, $\delta x(\eta) = x(1)$. -/
def IsThreePointBVPSolution (α β δ η : ℝ) (h x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
    ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
    x 0 = 0 ∧ δ * x η = x 1

/-- Definitional unfolding of `IsThreePointBVPSolution`. -/
theorem isThreePointBVPSolution_def {α β δ η : ℝ} {h x : ℝ → ℝ} :
    IsThreePointBVPSolution α β δ η h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
        x 0 = 0 ∧ δ * x η = x 1 := Iff.rfl

/-- Equational characterization of `IsThreePointBVPSolution` for `grind`. -/
@[grind =] theorem isThreePointBVPSolution_iff {α β δ η : ℝ} {h x : ℝ → ℝ} :
    IsThreePointBVPSolution α β δ η h x ↔
      ContinuousOn x (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, ConformableDiffIccAt α x t) ∧
        ContinuousOn (conformableDerivIcc α x) (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) (-h t) t) ∧
        x 0 = 0 ∧ δ * x η = x 1 := Iff.rfl

/-- Constant coefficient multiplying $t^\alpha$ in `threePointSolution`. -/
noncomputable def threePointConst (α β δ η : ℝ) (h : ℝ → ℝ) : ℝ :=
  (-δ * (∫ s in (0 : ℝ)..η, (η ^ α - s ^ α) * h s * s ^ (β - 1)) +
      (∫ s in (0 : ℝ)..1, (1 - s ^ α) * h s * s ^ (β - 1))) /
    (α * (1 - δ * η ^ α))

/-- Definitional unfolding of `threePointConst`. -/
theorem threePointConst_def (α β δ η : ℝ) (h : ℝ → ℝ) :
    threePointConst α β δ η h =
      (-δ * (∫ s in (0 : ℝ)..η, (η ^ α - s ^ α) * h s * s ^ (β - 1)) +
          (∫ s in (0 : ℝ)..1, (1 - s ^ α) * h s * s ^ (β - 1))) /
        (α * (1 - δ * η ^ α)) := rfl

private theorem threePointSolution_eq_split {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ η : ℝ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    threePointSolution α β δ η h t =
      (-1 / α) * (t ^ α * (∫ s in (0 : ℝ)..t, h s * s ^ (β - 1)) -
          ∫ s in (0 : ℝ)..t, s ^ α * h s * s ^ (β - 1)) +
        threePointConst α β δ η h * t ^ α := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hq0 : ContinuousOn (fun s ↦ t ^ α * h s) (Set.Icc 0 1) := continuousOn_const.mul hh
  have hq1 : ContinuousOn (fun s ↦ s ^ α * h s) (Set.Icc 0 1) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn.mul hh
  have hi0 := intervalIntegrable_mul_rpow_sub_one hβ hq0 h0 ht
  have hi1 := intervalIntegrable_mul_rpow_sub_one hβ hq1 h0 ht
  have hcongr : ∫ s in (0 : ℝ)..t, (t ^ α - s ^ α) * h s * s ^ (β - 1) =
      ∫ s in (0 : ℝ)..t, (t ^ α * h s * s ^ (β - 1) - s ^ α * h s * s ^ (β - 1)) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hc : ∫ s in (0 : ℝ)..t, t ^ α * h s * s ^ (β - 1) =
      t ^ α * ∫ s in (0 : ℝ)..t, h s * s ^ (β - 1) := by
    rw [intervalIntegral.integral_congr (fun _ _ ↦ by ring :
        EqOn (fun s ↦ t ^ α * h s * s ^ (β - 1)) (fun s ↦ t ^ α * (h s * s ^ (β - 1))) _),
      intervalIntegral.integral_const_mul]
  rw [threePointSolution_def, hcongr, intervalIntegral.integral_sub hi0 hi1, hc]
  dsimp only [threePointConst]; ring

/-- Continuity of `threePointSolution α β δ η h` on $[0, 1]$. -/
theorem continuousOn_threePointSolution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (δ η : ℝ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (threePointSolution α β δ η h) (Set.Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hrpow : ContinuousOn (fun t : ℝ ↦ t ^ α) (Set.Icc 0 1) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn
  have hI0 := continuousOn_integral_mul_rpow_left hβ hh h0
  have hI1 := continuousOn_integral_mul_rpow_left hβ (hrpow.mul hh) h0
  exact ((continuousOn_const.mul ((hrpow.mul hI0).sub hI1)).add
    (continuousOn_const.mul hrpow)).congr fun t ht ↦ threePointSolution_eq_split hα hβ δ η hh ht

/-- Left Dirichlet boundary condition $x(0) = 0$ for `threePointSolution`. -/
@[simp high] theorem threePointSolution_zero {α : ℝ} (hα : 0 < α) (β δ η : ℝ) (h : ℝ → ℝ) :
    threePointSolution α β δ η h 0 = 0 := by
  simp [Real.zero_rpow hα.ne']

/-- Three-point boundary condition $\delta x(\eta) = x(1)$ for `threePointSolution`. -/
theorem threePointSolution_bc_right {α : ℝ} (hα : 0 < α) (β δ η : ℝ)
    (hδ1 : δ * η ^ α < 1) (h : ℝ → ℝ) :
    δ * threePointSolution α β δ η h η = threePointSolution α β δ η h 1 := by
  have hden : 1 - δ * η ^ α ≠ 0 := (sub_pos.mpr hδ1).ne'
  rw [threePointSolution_def, threePointSolution_def, Real.one_rpow]
  field_simp [hα.ne', hden]; ring

/-- Order-$\alpha$ closed-interval conformable derivative of `threePointSolution` on $[0, 1]$. -/
theorem hasConformableDerivIccAt_threePointSolution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (δ η : ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt α (threePointSolution α β δ η h)
      (-(∫ s in (0 : ℝ)..t, h s * s ^ (β - 1)) + α * threePointConst α β δ η h) t := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  let I₀ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, h s * s ^ (β - 1)
  let I₁ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, s ^ α * h s * s ^ (β - 1)
  let F : ℝ → ℝ := fun u ↦ (-1 / α) * (u ^ α * I₀ u - I₁ u) + threePointConst α β δ η h * u ^ α
  let g : ℝ → ℝ := fun u ↦ -I₀ u + α * threePointConst α β δ η h
  have hq1 : ContinuousOn (fun s ↦ s ^ α * h s) (Set.Icc 0 1) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hα.le).continuousOn.mul hh
  have hF_Ioc : ∀ u ∈ Set.Ioc 0 1, HasConformableDerivIccAt α F (g u) u := fun u hu ↦ by
    have hr := hasConformableDerivIccAt_rpow_self α (Set.Ioc_subset_Icc_self hu)
    have hI0' := hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc (α := α) hβ hh h0 hu
    have hI1' := hasConformableDerivIccAt_integral_mul_rpow_left_of_mem_Ioc (α := α) hβ hq1 h0 hu
    have hsub := (((hr.mul_of_mem_Ioc hu hI0').sub hI1').const_mul (-1 / α)).add
      (hr.const_mul (threePointConst α β δ η h))
    have hval : (-1 / α) * (u ^ α * (h u * u ^ (β - α)) + I₀ u * α -
          u ^ α * h u * u ^ (β - α)) + threePointConst α β δ η h * α = g u := by
      dsimp only [g]; field_simp [hα.ne']; ring
    rwa [hval] at hsub
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_integral_mul_rpow_left hβ hh h0).neg.add
      (continuousOn_const (c := α * threePointConst α β δ η h))
  exact (hasConformableDerivIccAt_of_Ioc_continuousOn hg_cont hF_Ioc t ht).congr_of_eqOn
    (fun u hu ↦ (threePointSolution_eq_split hα hβ δ η hh hu).symm) ht

/-- Evaluation of `conformableDerivIcc α (threePointSolution α β δ η h)` on $[0, 1]$. -/
theorem conformableDerivIcc_threePointSolution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (δ η : ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    conformableDerivIcc α (threePointSolution α β δ η h) t =
      -(∫ s in (0 : ℝ)..t, h s * s ^ (β - 1)) + α * threePointConst α β δ η h :=
  (hasConformableDerivIccAt_threePointSolution hα hβ δ η hh ht).conformableDerivIcc ht

/-- Second sequential conformable derivative `HasConformableDerivIccAt β` of
`conformableDerivIcc α (threePointSolution α β δ η h)` equals `-h t` on $[0, 1]$. -/
theorem hasConformableDerivIccAt_conformableDerivIcc_threePointSolution {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (δ η : ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    HasConformableDerivIccAt β (conformableDerivIcc α (threePointSolution α β δ η h))
      (-h t) t := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hI0 := (hasConformableDerivIccAt_integral_mul_rpow_self_left hβ hh h0 ht).neg.add
    (hasConformableDerivIccAt_const β (α * threePointConst α β δ η h) t)
  rw [add_zero] at hI0
  exact hI0.congr_of_eqOn
    (fun u hu ↦ (conformableDerivIcc_threePointSolution hα hβ δ η hh hu).symm) ht

/-- Differential equation identity $-D^\beta D^\alpha x(t) = h(t)$ on $[0, 1]$ for
`threePointSolution`. -/
theorem neg_conformableDerivIcc_threePointSolution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (δ η : ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    -conformableDerivIcc β (conformableDerivIcc α (threePointSolution α β δ η h)) t = h t := by
  rw [(hasConformableDerivIccAt_conformableDerivIcc_threePointSolution hα hβ δ η hh
    ht).conformableDerivIcc ht, neg_neg]

/-- Differential equation identity $-D^\beta D^\alpha x(t) = h(t)$ on $(0, 1)$ in terms of
`conformableDeriv` for `threePointSolution`. -/
theorem neg_conformableDeriv_threePointSolution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (δ η : ℝ) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) :
    -conformableDeriv β (conformableDeriv α (threePointSolution α β δ η h)) t = h t := by
  have hev : conformableDeriv α (threePointSolution α β δ η h) =ᶠ[𝓝 t]
      conformableDerivIcc α (threePointSolution α β δ η h) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (conformableDerivIcc_eq_conformableDeriv α (threePointSolution α β δ η h) hu).symm
  rw [conformableDeriv_congr_of_eventuallyEq hev ht.1,
    ← conformableDerivIcc_eq_conformableDeriv β _ ht]
  exact neg_conformableDerivIcc_threePointSolution hα hβ δ η hh (Set.Ioo_subset_Icc_self ht)

/-- Forward boundary value problem theorem for `threePointSolution` whenever $\alpha, \beta \in
(0, 1]$, $\delta \eta^\alpha < 1$, and $h$ is continuous on $[0, 1]$. -/
theorem isThreePointBVPSolution_threePointSolution {α β δ η : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hβ : β ∈ Set.Ioc 0 1) (hδ1 : δ * η ^ α < 1) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsThreePointBVPSolution α β δ η h (threePointSolution α β δ η h) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨continuousOn_threePointSolution hα.1 hβ.1 δ η hh,
    fun t ht ↦ (hasConformableDerivIccAt_threePointSolution hα.1 hβ.1 δ η hh
      ht).conformableDiffIccAt, ?_,
    fun t ht ↦ hasConformableDerivIccAt_conformableDerivIcc_threePointSolution hα.1 hβ.1 δ η hh ht,
    threePointSolution_zero hα.1 β δ η h, threePointSolution_bc_right hα.1 β δ η hδ1 h⟩
  exact ((continuousOn_integral_mul_rpow_left hβ.1 hh h0).neg.add
    (continuousOn_const (c := α * threePointConst α β δ η h))).congr fun t ht ↦
      conformableDerivIcc_threePointSolution hα.1 hβ.1 δ η hh ht

/-- Homogeneous uniqueness for the three-point conformable boundary value problem on $[0, 1]$. -/
theorem eqOn_zero_of_isThreePointBVPSolution_zero {α β δ η : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hη : η ∈ Set.Ioo 0 1) (hδ1 : δ * η ^ α < 1) {x : ℝ → ℝ}
    (hx : IsThreePointBVPSolution α β δ η 0 x) :
    ∀ t ∈ Set.Icc 0 1, x t = 0 := by
  rcases hx with ⟨hx_cont, hx_diff, hx'_cont, hx''_deriv, hbc0, hbc1⟩
  have hx'_Ioo : ∀ t ∈ Set.Ioo 0 1, HasConformableDerivIccAt β (conformableDerivIcc α x) 0 t :=
    fun t ht ↦ by simpa using hx''_deriv t (Set.Ioo_subset_Icc_self ht)
  have hx'_eq : ∀ t ∈ Set.Icc 0 1,
      conformableDerivIcc α x t = conformableDerivIcc α x 0 := fun t ht ↦ by
    simpa using eq_add_rpow_div_of_hasConformableDerivIccAt_const hβ hx'_cont hx'_Ioo t ht
  set c₁ := conformableDerivIcc α x 0
  have hx_Ioo : ∀ t ∈ Set.Ioo 0 1, HasConformableDerivIccAt α x c₁ t := fun t ht ↦ by
    have ht_Icc := Set.Ioo_subset_Icc_self ht
    rw [← hx'_eq t ht_Icc]; exact (hx_diff t ht_Icc).hasConformableDerivIccAt
  have hx_eq : ∀ t ∈ Set.Icc 0 1, x t = c₁ * (t ^ α / α) := fun t ht ↦ by
    simpa [hbc0] using eq_add_rpow_div_of_hasConformableDerivIccAt_const hα hx_cont hx_Ioo t ht
  have hxη : x η = c₁ * (η ^ α / α) := hx_eq η (Set.Ioo_subset_Icc_self hη)
  have hx1 : x 1 = c₁ / α := by
    rw [hx_eq 1 (right_mem_Icc.mpr zero_le_one), Real.one_rpow, one_div, div_eq_mul_inv]
  have hmul : c₁ * ((1 - δ * η ^ α) / α) = 0 := by
    calc c₁ * ((1 - δ * η ^ α) / α) = c₁ / α - δ * (c₁ * (η ^ α / α)) := by ring
      _ = x 1 - δ * x η := by rw [hx1, hxη]
      _ = 0 := sub_eq_zero.mpr hbc1.symm
  have hc₁ : c₁ = 0 := (mul_eq_zero.mp hmul).resolve_right (div_pos (sub_pos.mpr hδ1) hα).ne'
  intro t ht; rw [hx_eq t ht, hc₁, zero_mul]

/-- Solution uniqueness characterization for the three-point conformable boundary value problem on
$[0, 1]$ for $\alpha, \beta \in (0, 1]$, $\eta \in (0, 1)$, and $\delta \eta^\alpha < 1$. -/
theorem isThreePointBVPSolution_iff_eqOn_threePointSolution {α β δ η : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (hη : η ∈ Set.Ioo 0 1)
    (hδ1 : δ * η ^ α < 1) {h x : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    IsThreePointBVPSolution α β δ η h x ↔
      ∀ t ∈ Set.Icc 0 1, x t = threePointSolution α β δ η h t := by
  have hop := isThreePointBVPSolution_threePointSolution hα hβ hδ1 hh
  constructor
  · intro hx t ht
    rcases hx with ⟨hc₁, hd₁, hcd₁, hdd₁, hb0₁, hb1₁⟩
    rcases hop with ⟨hc₂, hd₂, hcd₂, hdd₂, hb0₂, hb1₂⟩
    have hd_sub : Set.EqOn (conformableDerivIcc α (fun u ↦ x u - threePointSolution α β δ η h u))
        (fun u ↦ conformableDerivIcc α x u -
          conformableDerivIcc α (threePointSolution α β δ η h) u) (Set.Icc 0 1) :=
      fun u hu ↦ conformableDerivIcc_sub hu (hd₁ u hu) (hd₂ u hu)
    have hdiff : IsThreePointBVPSolution α β δ η 0
        (fun u ↦ x u - threePointSolution α β δ η h u) := by
      refine ⟨hc₁.sub hc₂, fun u hu ↦ ((hd₁ u hu).hasConformableDerivIccAt.sub
          (hd₂ u hu).hasConformableDerivIccAt).conformableDiffIccAt,
        (hcd₁.sub hcd₂).congr fun u hu ↦ hd_sub hu, fun u hu ↦ ?_,
        by dsimp only; rw [hb0₁, hb0₂, sub_self], by linear_combination hb1₁ - hb1₂⟩
      have hsub := (hdd₁ u hu).sub (hdd₂ u hu)
      rw [sub_neg_eq_add, neg_add_cancel] at hsub
      simpa only [Pi.zero_apply, neg_zero] using hsub.congr_of_eqOn hd_sub.symm hu
    exact sub_eq_zero.mp (eqOn_zero_of_isThreePointBVPSolution_zero hα.1 hβ.1 hη hδ1 hdiff t ht)
  · intro heq
    have hd_eq : Set.EqOn (conformableDerivIcc α x)
        (conformableDerivIcc α (threePointSolution α β δ η h)) (Set.Icc 0 1) :=
      fun t ht ↦ conformableDerivIcc_congr_of_eqOn heq ht
    rcases hop with ⟨hy_cont, hy_diff, hy'_cont, hy''_deriv, hbc0, hbc1⟩
    refine ⟨hy_cont.congr fun t ht ↦ heq t ht,
      fun t ht ↦ ((hy_diff t ht).hasConformableDerivIccAt.congr_of_eqOn (Set.EqOn.symm heq)
        ht).conformableDiffIccAt,
      hy'_cont.congr fun t ht ↦ hd_eq ht,
      fun t ht ↦ (hy''_deriv t ht).congr_of_eqOn hd_eq.symm ht, ?_, ?_⟩
    · simpa [heq 0 (left_mem_Icc.mpr zero_le_one)] using hbc0
    · simpa [heq η (Set.Ioo_subset_Icc_self hη), heq 1 (right_mem_Icc.mpr zero_le_one)] using hbc1

end Papers.arxiv_1411_5616
