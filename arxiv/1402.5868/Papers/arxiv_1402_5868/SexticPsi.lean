module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos R. Handy, Daniel Vrinceanu, Rahul
   Gupta, "A Moments' Analysis of Quasi-Exactly Solvable Systems: A New Perspective on the
   Sextic Anharmonic and Bender-Dunne Potentials", arXiv:1402.5868v1 (17 Feb 2014),
   https://arxiv.org/abs/1402.5868, DOI: https://doi.org/10.1088/1751-8113/47/29/295203.
   Original paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Quantization
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Sextic Anharmonic Oscillator in the $\Psi$-Representation

Formalization under standard Lean axioms of the $\Psi$-representation moment analysis and
Orthogonal Polynomial Projection Quantization (OPPQ-$\Psi$) for the sextic anharmonic oscillator
potential $V(x) = g x^6 + b x^4 + m x^2$:

1. **Sextic potential, Schrödinger equation, and QES parameter constraint**: definition of the
   sextic anharmonic potential `sexticPotential`, the quasi-exact solvability (QES) parameter
   relation `IsSexticQesParams` and its rational form `isSexticQesParams_iff_div`, and the
   eigenstate predicate `IsSexticEigenstate` together with polynomial-moment integrability
   `integrable_pow_mul` and `integrable_pow_mul_deriv`.
2. **$\Psi$-moment equations and missing-moment kernel**: full-line power moments `fullMoment`,
   the order-six $\Psi$-moment recurrence `sextic_psi_moment_equation`, parity-adapted half-line
   wavefunctions `sexticHalfLinePsi` and moments `parityMoment`, the half-line integral identity
   `parityMoment_eq_halfLine_integral`, the parity moment recurrence
   `sextic_parity_moment_equation`, the recursive missing-moment kernel `sexticPsiMomentKernel`
   ($m_s = 2$), and the missing-moment expansion `sextic_parityMoment_eq_sum_kernel`.
3. **Asymptotic weight, Bessel seed moments, and OPPQ-$\Psi$ QES quantization**: the asymptotic
   reference function `sexticAsymp`, positivity, parity, squaring, polynomial and exponential moment
   integrability `integrable_pow_mul_sexticAsymp` and `exists_integrable_exp_mul_sexticAsymp`, the
   moment recurrence `sexticAsymp_moment_recurrence`, the exact closed-form Bessel seed moments
   `sexticAsymp_moment_zero_besselK` and `sexticAsymp_moment_one_besselI` for
   $(g, b, s) = (1, \sqrt{8}, 4)$, the half-line parity weight `sexticHalfLineWeight` and its
   monic orthogonal polynomial system `sexticHalfLineWeight_orthogonal`, the OPPQ-$\Psi$ projection
   expansion `sextic_psi_orthoProjCoeff_eq`, the exact $3 \times 3$ OPPQ-$\Psi$ quantization theorem
   `sextic_psi_qes_oppq_quantization`, and a concrete QES ground-state witness
   `sextic_psi_qes_ground_state_witness`.

## Main declarations

* `Papers.arxiv_1402_5868.sexticPotential`, `sexticPotential_def`, `sexticPotential_apply`,
  `sexticPotential_neg`: sextic anharmonic potential $g x^6 + b x^4 + m x^2$.
* `Papers.arxiv_1402_5868.IsSexticQesParams`, `isSexticQesParams_def`, `isSexticQesParams_iff`,
  `isSexticQesParams_iff_div`: QES potential parameter constraint.
* `Papers.arxiv_1402_5868.IsSexticEigenstate`, `isSexticEigenstate_def`,
  `isSexticEigenstate_iff`, `integrable_pow_mul`, `integrable_pow_mul_deriv`: decaying $C^2$
  eigenstate predicate and moment integrability.
* `Papers.arxiv_1402_5868.fullMoment`, `fullMoment_def`, `fullMoment_apply`,
  `sextic_psi_moment_equation`: full-line power moments and $\Psi$-moment recurrence.
* `Papers.arxiv_1402_5868.sexticHalfLinePsi`, `sexticHalfLinePsi_def`,
  `sexticHalfLinePsi_apply`, `parityMoment`, `parityMoment_def`, `parityMoment_apply`,
  `parityMoment_eq_halfLine_integral`, `sextic_parity_moment_equation`: parity-reduced half-line
  representation and moment recurrence.
* `Papers.arxiv_1402_5868.sexticPsiMomentKernel`, `sexticPsiMomentKernel_def`,
  `sexticPsiMomentKernel_zero`, `sexticPsiMomentKernel_one`, `sexticPsiMomentKernel_two`,
  `sexticPsiMomentKernel_add_three`, `sextic_parityMoment_eq_sum_kernel`: recursive $m_s = 2$
  missing-moment kernel and expansion.
* `Papers.arxiv_1402_5868.sexticAsymp`, `sexticAsymp_def`, `sexticAsymp_apply`,
  `sexticAsymp_pos`, `sexticAsymp_even`, `sexticAsymp_sq_eq`,
  `integrable_pow_mul_sexticAsymp`, `exists_integrable_exp_mul_sexticAsymp`,
  `sexticAsymp_moment_recurrence`, `sexticAsymp_moment_zero_besselK`,
  `sexticAsymp_moment_one_besselI`: asymptotic reference function, moment recurrence, and
  closed-form Bessel seed moments.
* `Papers.arxiv_1402_5868.sexticHalfLineWeight`, `sexticHalfLineWeight_def`,
  `sexticHalfLineWeight_apply`, `sexticHalfLineWeight_orthogonal`: half-line parity weight and
  Gram--Schmidt monic orthogonal polynomials.
* `Papers.arxiv_1402_5868.sextic_psi_orthoProjCoeff_eq`,
  `Papers.arxiv_1402_5868.sextic_psi_qes_oppq_quantization`,
  `sextic_psi_qes_ground_state_witness`: OPPQ-$\Psi$ projection expansion, exact $3 \times 3$
  OPPQ-$\Psi$ QES determinant vanishing, and concrete ground-state witness.

## Source correspondence

Sections 1.1, 2.1, and 3.2, Eqs. (1)–(6) and (24)–(32) of `arXiv:1402.5868v1`:
* Eq. (1): `sexticPotential`, `IsSexticEigenstate`.
* Eq. (2) (and Eq. (41)): `IsSexticQesParams`, `isSexticQesParams_iff_div`.
* Eq. (3): `fullMoment`, `sextic_psi_moment_equation`.
* Eq. (4): `sexticHalfLinePsi`, `parityMoment`, `parityMoment_eq_halfLine_integral`.
* Eq. (5): `sextic_parity_moment_equation`.
* Eq. (6): `sexticPsiMomentKernel`, `sextic_parityMoment_eq_sum_kernel`.
* Eq. (24): `sexticAsymp`, `sexticAsymp_sq_eq`.
* Eqs. (25)–(30): `sexticHalfLineWeight`, `sexticHalfLineWeight_orthogonal`,
  `sextic_psi_qes_oppq_quantization`.
* Eq. (31): `sextic_psi_orthoProjCoeff_eq`.
* Eq. (32) and Section 3.2 Bessel seed moments: `sexticAsymp_moment_recurrence`,
  `sexticAsymp_moment_zero_besselK`, `sexticAsymp_moment_one_besselI`.
-/

public section

open Finset Filter MeasureTheory Real
open scoped ContDiff Matrix Polynomial Topology

namespace Papers.arxiv_1402_5868

/-! ### Private analytic helpers -/

private lemma pow_mul_exp_neg_le (q : ℕ) {b : ℝ} (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    t ^ q * Real.exp (-b * t) ≤ (q / b : ℝ) ^ q := by
  cases q with
  | zero =>
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_div]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  | succ m =>
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hu_nonneg : 0 ≤ b * t / (m + 1 : ℕ) := by positivity
    have hu_exp : b * t / (m + 1 : ℕ) ≤ Real.exp (b * t / (m + 1 : ℕ)) :=
      le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
    have hpow : (b * t / (m + 1 : ℕ)) ^ (m + 1) ≤ Real.exp (b * t) := by
      calc
        (b * t / (m + 1 : ℕ)) ^ (m + 1)
            ≤ (Real.exp (b * t / (m + 1 : ℕ))) ^ (m + 1) :=
                pow_le_pow_left₀ hu_nonneg hu_exp (m + 1)
        _ = Real.exp ((m + 1 : ℕ) * (b * t / (m + 1 : ℕ))) :=
            (Real.exp_nat_mul _ (m + 1)).symm
        _ = Real.exp (b * t) := by
            rw [mul_div_cancel₀ _ hm_pos.ne']
    have hcoeff_pos : 0 < ((m + 1 : ℕ) / b : ℝ) ^ (m + 1) := by positivity
    calc
      t ^ (m + 1) * Real.exp (-b * t)
          = ((m + 1 : ℕ) / b : ℝ) ^ (m + 1) *
              ((b * t / (m + 1 : ℕ)) ^ (m + 1) * Real.exp (-b * t)) := by
              rw [div_pow, div_pow, mul_pow]
              field_simp [hb.ne', hm_pos.ne']
      _ ≤ ((m + 1 : ℕ) / b : ℝ) ^ (m + 1) * (Real.exp (b * t) * Real.exp (-b * t)) := by
            gcongr
      _ = ((m + 1 : ℕ) / b : ℝ) ^ (m + 1) := by
            rw [← Real.exp_add, show b * t + -b * t = 0 by ring, Real.exp_zero, mul_one]

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) := by
  have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * |x|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_pow_mul_of_exp_decay {f : ℝ → ℝ} {C a : ℝ}
    (hf : Continuous f) (ha : 0 < a)
    (hdecay : ∀ x : ℝ, |f x| ≤ C * Real.exp (-a * |x|)) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * f x) := by
  have hb : 0 < a / 2 := by linarith
  let M : ℝ := max C 0 * (p / (a / 2) : ℝ) ^ p
  refine (integrable_exp_neg_mul_abs hb).const_mul M |>.mono'
    ((continuous_pow p).mul hf).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hC : C ≤ max C 0 := le_max_left C 0
  have h1 : |f x| ≤ max C 0 * Real.exp (-a * |x|) :=
    (hdecay x).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  have h2 : |x| ^ p * Real.exp (-(a / 2) * |x|) ≤ (p / (a / 2) : ℝ) ^ p :=
    pow_mul_exp_neg_le p hb (abs_nonneg x)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |x| ^ p * |f x|
        ≤ |x| ^ p * (max C 0 * Real.exp (-a * |x|)) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg x) p)
    _ = max C 0 * (|x| ^ p * Real.exp (-(a / 2) * |x|)) * Real.exp (-(a / 2) * |x|) := by
          have hexp : Real.exp (-a * |x|) =
              Real.exp (-(a / 2) * |x|) * Real.exp (-(a / 2) * |x|) := by
            rw [← Real.exp_add]
            ring_nf
          rw [hexp]
          ring
    _ ≤ M * Real.exp (-(a / 2) * |x|) := by
          dsimp [M]
          gcongr

/-! ### 1. Sextic Anharmonic Potential, Schrödinger Equation & QES Parameter Constraint -/

/-- The sextic anharmonic oscillator potential `V(x) = g * x ^ 6 + b * x ^ 4 + m * x ^ 2`. -/
@[expose]
def sexticPotential (g b m x : ℝ) : ℝ :=
  g * x ^ 6 + b * x ^ 4 + m * x ^ 2

/-- Definitional unfolding of `sexticPotential`. -/
theorem sexticPotential_def (g b m x : ℝ) :
    sexticPotential g b m x = g * x ^ 6 + b * x ^ 4 + m * x ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `sexticPotential`. -/
@[simp, grind =]
theorem sexticPotential_apply (g b m x : ℝ) :
    sexticPotential g b m x = g * x ^ 6 + b * x ^ 4 + m * x ^ 2 :=
  rfl

/-- Even parity of `sexticPotential` under spatial reflection `x ↦ -x`. -/
theorem sexticPotential_neg (g b m x : ℝ) :
    sexticPotential g b m (-x) = sexticPotential g b m x := by
  simp only [sexticPotential_apply]
  ring

/-- The quasi-exactly solvable (QES) parameter constraint for the sextic anharmonic oscillator
in parity sector `σ_star ∈ {0, 1}` and degree index `n_star : ℕ`:
`g ^ (3 / 2 : ℝ) * (16 * n_star + 12 + 8 * σ_star) + 4 * m * g - b ^ 2 = 0` with `0 < g`. -/
@[expose]
def IsSexticQesParams (g b m : ℝ) (n_star σ_star : ℕ) : Prop :=
  (σ_star = 0 ∨ σ_star = 1) ∧ 0 < g ∧
    g ^ (3 / 2 : ℝ) * (16 * (n_star : ℝ) + 12 + 8 * (σ_star : ℝ)) + 4 * m * g - b ^ 2 = 0

/-- Definitional unfolding of `IsSexticQesParams`. -/
theorem isSexticQesParams_def (g b m : ℝ) (n_star σ_star : ℕ) :
    IsSexticQesParams g b m n_star σ_star =
      ((σ_star = 0 ∨ σ_star = 1) ∧ 0 < g ∧
        g ^ (3 / 2 : ℝ) * (16 * (n_star : ℝ) + 12 + 8 * (σ_star : ℝ)) + 4 * m * g - b ^ 2 = 0) :=
  rfl

/-- Logical characterization of `IsSexticQesParams`. -/
@[simp, grind =]
theorem isSexticQesParams_iff {g b m : ℝ} {n_star σ_star : ℕ} :
    IsSexticQesParams g b m n_star σ_star ↔
      (σ_star = 0 ∨ σ_star = 1) ∧ 0 < g ∧
        g ^ (3 / 2 : ℝ) * (16 * (n_star : ℝ) + 12 + 8 * (σ_star : ℝ)) + 4 * m * g - b ^ 2 = 0 :=
  Iff.rfl

/-- Equivalent rational form of the sextic QES parameter constraint when `0 < g` and
`σ_star ∈ {0, 1}`: `m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * n_star + 3 + 2 * σ_star) = 0`. -/
theorem isSexticQesParams_iff_div {g b m : ℝ} {n_star σ_star : ℕ}
    (hg : 0 < g) (hσ : σ_star = 0 ∨ σ_star = 1) :
    IsSexticQesParams g b m n_star σ_star ↔
      m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (n_star : ℝ) + 3 + 2 * (σ_star : ℝ)) = 0 := by
  have hg_rpow : g ^ (3 / 2 : ℝ) = g * Real.sqrt g := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hg, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h4g : (4 : ℝ) * g ≠ 0 := by positivity
  have hfac :
      g ^ (3 / 2 : ℝ) * (16 * (n_star : ℝ) + 12 + 8 * (σ_star : ℝ)) + 4 * m * g - b ^ 2 =
        (4 * g) *
          (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (n_star : ℝ) + 3 + 2 * (σ_star : ℝ))) := by
    rw [hg_rpow]
    field_simp [h4g]
    ring
  rw [isSexticQesParams_iff]
  refine ⟨fun ⟨_, _, heq⟩ ↦ ?_, fun heq ↦ ⟨hσ, hg, ?_⟩⟩
  · rw [hfac, mul_eq_zero] at heq
    exact heq.resolve_left h4g
  · rw [hfac, heq, mul_zero]

/-- A real wave function `Ψ : ℝ → ℝ` is an eigenstate of the sextic anharmonic oscillator at
energy `E` if `Ψ` is `C^2`, satisfies `-Ψ''(x) + sexticPotential g b m x * Ψ(x) = E * Ψ(x)`
everywhere on `ℝ`, and both `Ψ` and `Ψ'` decay exponentially at infinity. -/
@[expose]
def IsSexticEigenstate (g b m E : ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 Ψ ∧
    (∀ x : ℝ, -deriv (deriv Ψ) x + sexticPotential g b m x * Ψ x = E * Ψ x) ∧
    ∃ C > 0, ∃ a > 0, ∀ x : ℝ,
      |Ψ x| ≤ C * Real.exp (-a * |x|) ∧ |deriv Ψ x| ≤ C * Real.exp (-a * |x|)

/-- Definitional unfolding of `IsSexticEigenstate`. -/
theorem isSexticEigenstate_def (g b m E : ℝ) (Ψ : ℝ → ℝ) :
    IsSexticEigenstate g b m E Ψ =
      (ContDiff ℝ 2 Ψ ∧
        (∀ x : ℝ, -deriv (deriv Ψ) x + sexticPotential g b m x * Ψ x = E * Ψ x) ∧
        ∃ C > 0, ∃ a > 0, ∀ x : ℝ,
          |Ψ x| ≤ C * Real.exp (-a * |x|) ∧ |deriv Ψ x| ≤ C * Real.exp (-a * |x|)) :=
  rfl

/-- Logical characterization of `IsSexticEigenstate`. -/
@[simp, grind =]
theorem isSexticEigenstate_iff {g b m E : ℝ} {Ψ : ℝ → ℝ} :
    IsSexticEigenstate g b m E Ψ ↔
      (ContDiff ℝ 2 Ψ ∧
        (∀ x : ℝ, -deriv (deriv Ψ) x + sexticPotential g b m x * Ψ x = E * Ψ x) ∧
        ∃ C > 0, ∃ a > 0, ∀ x : ℝ,
          |Ψ x| ≤ C * Real.exp (-a * |x|) ∧ |deriv Ψ x| ≤ C * Real.exp (-a * |x|)) :=
  Iff.rfl

/-- Every polynomial moment `x ^ p * Ψ x` of a sextic eigenstate is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsSexticEigenstate g b m E Ψ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * Ψ x) := by
  obtain ⟨hcd, _, _, _, a, ha, hdecay⟩ := hΨ
  exact integrable_pow_mul_of_exp_decay hcd.continuous ha (fun x ↦ (hdecay x).1) p

/-- Every polynomial moment `x ^ p * deriv Ψ x` of the derivative of a sextic eigenstate is
Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_deriv {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsSexticEigenstate g b m E Ψ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * deriv Ψ x) := by
  obtain ⟨hcd, _, _, _, a, ha, hdecay⟩ := hΨ
  have h2 : (2 : ℕ∞ω) = 1 + 1 := by decide
  have hcd_succ : ContDiff ℝ (1 + 1) Ψ := h2 ▸ hcd
  have hderiv_cont : Continuous (deriv Ψ) := (contDiff_succ_iff_deriv.mp hcd_succ).2.2.continuous
  exact integrable_pow_mul_of_exp_decay hderiv_cont ha (fun x ↦ (hdecay x).2) p

/-! ### 2. $\Psi$-Moment Equations & Missing-Moment Representation -/

/-- The `p`-th full-line power moment `∫ x : ℝ, x ^ p * Ψ x` of `Ψ : ℝ → ℝ`. -/
@[expose]
noncomputable def fullMoment (Ψ : ℝ → ℝ) (p : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ p * Ψ x

/-- Definitional unfolding of `fullMoment`. -/
theorem fullMoment_def (Ψ : ℝ → ℝ) (p : ℕ) :
    fullMoment Ψ p = ∫ x : ℝ, x ^ p * Ψ x :=
  rfl

/-- Application formula for `fullMoment`. -/
@[simp, grind =]
theorem fullMoment_apply (Ψ : ℝ → ℝ) (p : ℕ) :
    fullMoment Ψ p = ∫ x : ℝ, x ^ p * Ψ x :=
  rfl

/-- The $\Psi$-moment recurrence relation for a sextic anharmonic eigenstate:
`g * μ(p + 6) = -b * μ(p + 4) - m * μ(p + 2) + E * μ(p) + p * (p - 1) * μ(p - 2)`. -/
theorem sextic_psi_moment_equation {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsSexticEigenstate g b m E Ψ) (p : ℕ) :
    g * fullMoment Ψ (p + 6) =
      -b * fullMoment Ψ (p + 4) - m * fullMoment Ψ (p + 2) + E * fullMoment Ψ p +
        (p : ℝ) * ((p : ℝ) - 1) * fullMoment Ψ (p - 2) := by
  have hcd : ContDiff ℝ 2 Ψ := hΨ.1
  have hsch : ∀ x : ℝ, -deriv (deriv Ψ) x + sexticPotential g b m x * Ψ x = E * Ψ x := hΨ.2.1
  have h2 : (2 : ℕ∞ω) = 1 + 1 := by decide
  have hcd_succ : ContDiff ℝ (1 + 1) Ψ := h2 ▸ hcd
  have hΨ_diff : Differentiable ℝ Ψ := hcd.differentiable (by decide)
  have hΨ'_diff : Differentiable ℝ (deriv Ψ) :=
    (contDiff_succ_iff_deriv.mp hcd_succ).2.2.differentiable (by decide)
  let F : ℝ → ℝ := fun x ↦ x ^ p * deriv Ψ x - (p : ℝ) * (x ^ (p - 1) * Ψ x)
  let F' : ℝ → ℝ := fun x ↦
    g * (x ^ (p + 6) * Ψ x) + b * (x ^ (p + 4) * Ψ x) + m * (x ^ (p + 2) * Ψ x) -
      E * (x ^ p * Ψ x) - (p : ℝ) * ((p : ℝ) - 1) * (x ^ (p - 2) * Ψ x)
  have hF_int : Integrable F :=
    (integrable_pow_mul_deriv hΨ p).sub ((integrable_pow_mul hΨ (p - 1)).const_mul (p : ℝ))
  have hF'_int : Integrable F' := by
    refine (((((integrable_pow_mul hΨ (p + 6)).const_mul g).add
      ((integrable_pow_mul hΨ (p + 4)).const_mul b)).add
      ((integrable_pow_mul hΨ (p + 2)).const_mul m)).sub
      ((integrable_pow_mul hΨ p).const_mul E)).sub
      ((integrable_pow_mul hΨ (p - 2)).const_mul ((p : ℝ) * ((p : ℝ) - 1)))
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ p * deriv Ψ t)
        ((p : ℝ) * x ^ (p - 1) * deriv Ψ x + x ^ p * deriv (deriv Ψ) x) x :=
      (hasDerivAt_pow p x).mul (hΨ'_diff x).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (p : ℝ) * (t ^ (p - 1) * Ψ t))
        ((p : ℝ) * (((p - 1 : ℕ) : ℝ) * x ^ (p - 1 - 1) * Ψ x +
          x ^ (p - 1) * deriv Ψ x)) x :=
      ((hasDerivAt_pow (p - 1) x).mul (hΨ_diff x).hasDerivAt).const_mul (p : ℝ)
    have h2' : HasDerivAt (fun t : ℝ ↦ (p : ℝ) * (t ^ (p - 1) * Ψ t))
        ((p : ℝ) * ((p : ℝ) - 1) * x ^ (p - 2) * Ψ x +
          (p : ℝ) * x ^ (p - 1) * deriv Ψ x) x := by
      convert h2 using 1
      cases p with
      | zero => simp
      | succ k =>
        rw [show k + 1 - 1 = k by rfl, show k - 1 = k - 1 by rfl]
        push_cast
        ring
    have hsch_x : deriv (deriv Ψ) x = (g * x ^ 6 + b * x ^ 4 + m * x ^ 2 - E) * Ψ x := by
      have hx := hsch x
      simp only [sexticPotential_apply] at hx
      linarith
    convert h1.sub h2' using 1
    dsimp only [F']
    rw [hsch_x]
    ring
  have hint0 : ∫ x : ℝ, F' x = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int hF_int
  have hint_expand :
      ∫ x : ℝ, F' x =
        g * fullMoment Ψ (p + 6) + b * fullMoment Ψ (p + 4) + m * fullMoment Ψ (p + 2) -
          E * fullMoment Ψ p - (p : ℝ) * ((p : ℝ) - 1) * fullMoment Ψ (p - 2) := by
    have hA : Integrable (fun x : ℝ ↦
        g * (x ^ (p + 6) * Ψ x) + b * (x ^ (p + 4) * Ψ x) + m * (x ^ (p + 2) * Ψ x) -
          E * (x ^ p * Ψ x)) :=
      ((((integrable_pow_mul hΨ (p + 6)).const_mul g).add
        ((integrable_pow_mul hΨ (p + 4)).const_mul b)).add
        ((integrable_pow_mul hΨ (p + 2)).const_mul m)).sub
        ((integrable_pow_mul hΨ p).const_mul E)
    have hB : Integrable (fun x : ℝ ↦
        g * (x ^ (p + 6) * Ψ x) + b * (x ^ (p + 4) * Ψ x) + m * (x ^ (p + 2) * Ψ x)) :=
      (((integrable_pow_mul hΨ (p + 6)).const_mul g).add
        ((integrable_pow_mul hΨ (p + 4)).const_mul b)).add
        ((integrable_pow_mul hΨ (p + 2)).const_mul m)
    have hC : Integrable (fun x : ℝ ↦
        g * (x ^ (p + 6) * Ψ x) + b * (x ^ (p + 4) * Ψ x)) :=
      ((integrable_pow_mul hΨ (p + 6)).const_mul g).add
        ((integrable_pow_mul hΨ (p + 4)).const_mul b)
    have hF'_eq : F' = fun x : ℝ ↦
        ((g * (x ^ (p + 6) * Ψ x) + b * (x ^ (p + 4) * Ψ x) + m * (x ^ (p + 2) * Ψ x)) -
          E * (x ^ p * Ψ x)) - (p : ℝ) * ((p : ℝ) - 1) * (x ^ (p - 2) * Ψ x) :=
      rfl
    rw [hF'_eq, MeasureTheory.integral_sub hA
          ((integrable_pow_mul hΨ (p - 2)).const_mul ((p : ℝ) * ((p : ℝ) - 1))),
        MeasureTheory.integral_sub hB ((integrable_pow_mul hΨ p).const_mul E),
        MeasureTheory.integral_add hC ((integrable_pow_mul hΨ (p + 2)).const_mul m),
        MeasureTheory.integral_add ((integrable_pow_mul hΨ (p + 6)).const_mul g)
          ((integrable_pow_mul hΨ (p + 4)).const_mul b)]
    simp only [MeasureTheory.integral_const_mul]
    simp only [fullMoment_apply]
  linarith

/-- The parity-reduced half-line wave function
`ψ_σ(ξ) = ξ ^ (((σ : ℝ) - 1) / 2) * Ψ (Real.sqrt ξ)` in the squared coordinate `ξ = x ^ 2`. -/
@[expose]
noncomputable def sexticHalfLinePsi (σ : ℕ) (Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ξ ^ (((σ : ℝ) - 1) / 2) * Ψ (Real.sqrt ξ)

/-- Definitional unfolding of `sexticHalfLinePsi`. -/
theorem sexticHalfLinePsi_def (σ : ℕ) (Ψ : ℝ → ℝ) (ξ : ℝ) :
    sexticHalfLinePsi σ Ψ ξ = ξ ^ (((σ : ℝ) - 1) / 2) * Ψ (Real.sqrt ξ) :=
  rfl

/-- Application formula for `sexticHalfLinePsi`. -/
@[simp, grind =]
theorem sexticHalfLinePsi_apply (σ : ℕ) (Ψ : ℝ → ℝ) (ξ : ℝ) :
    sexticHalfLinePsi σ Ψ ξ = ξ ^ (((σ : ℝ) - 1) / 2) * Ψ (Real.sqrt ξ) :=
  rfl

/-- The parity-sector power moment `u_σ(ρ) = fullMoment Ψ (2 * ρ + σ)` for `σ ∈ {0, 1}`. -/
@[expose]
noncomputable def parityMoment (Ψ : ℝ → ℝ) (σ ρ : ℕ) : ℝ :=
  fullMoment Ψ (2 * ρ + σ)

/-- Definitional unfolding of `parityMoment`. -/
theorem parityMoment_def (Ψ : ℝ → ℝ) (σ ρ : ℕ) :
    parityMoment Ψ σ ρ = fullMoment Ψ (2 * ρ + σ) :=
  rfl

/-- Application formula for `parityMoment`. -/
@[simp, grind =]
theorem parityMoment_apply (Ψ : ℝ → ℝ) (σ ρ : ℕ) :
    parityMoment Ψ σ ρ = fullMoment Ψ (2 * ρ + σ) :=
  rfl

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf_int : Integrable f)
    (hf_even : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hIic_eq : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    have mp : MeasurePreserving Neg.neg (volume : Measure ℝ) (volume : Measure ℝ) :=
      Measure.measurePreserving_neg volume
    have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
    have himg := mp.setIntegral_preimage_emb measurableEmbedding_neg f (Set.Iio (0 : ℝ))
    rw [hpre] at himg
    calc
      ∫ y in Set.Iio (0 : ℝ), f y = ∫ x in Set.Ioi (0 : ℝ), f (-x) := himg.symm
      _ = ∫ x in Set.Ioi (0 : ℝ), f x :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hf_even x
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf_int
  rw [Set.compl_Iic, hIic_eq, ← two_mul] at hsplit
  exact hsplit.symm

/-- Half-line integral representation of parity-sector moments: for an eigenstate `Ψ` of parity
`σ ∈ {0, 1}`, `parityMoment Ψ σ ρ = ∫ ξ in Set.Ioi 0, ξ ^ ρ * sexticHalfLinePsi σ Ψ ξ`. -/
theorem parityMoment_eq_halfLine_integral {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hΨ : IsSexticEigenstate g b m E Ψ) (_hσ : σ = 0 ∨ σ = 1)
    (hparity : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ * Ψ x) (ρ : ℕ) :
    parityMoment Ψ σ ρ =
      ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ ρ * sexticHalfLinePsi σ Ψ ξ := by
  let f : ℝ → ℝ := fun x ↦ x ^ (2 * ρ + σ) * Ψ x
  have hf_int : Integrable f := integrable_pow_mul hΨ (2 * ρ + σ)
  have hf_even : ∀ x : ℝ, f (-x) = f x := by
    intro x
    dsimp [f]
    rw [hparity x, neg_pow]
    have hsign : (-1 : ℝ) ^ (2 * ρ + σ) * (-1 : ℝ) ^ σ = 1 := by
      rw [← pow_add, show 2 * ρ + σ + σ = 2 * (ρ + σ) by ring, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ (2 * ρ + σ) * x ^ (2 * ρ + σ) * ((-1 : ℝ) ^ σ * Ψ x)
          = ((-1 : ℝ) ^ (2 * ρ + σ) * (-1 : ℝ) ^ σ) * (x ^ (2 * ρ + σ) * Ψ x) := by ring
      _ = x ^ (2 * ρ + σ) * Ψ x := by rw [hsign, one_mul]
  have hsplit := integral_even_eq_two_mul_Ioi hf_int hf_even
  have hrpow := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun ξ : ℝ ↦ ξ ^ ρ * sexticHalfLinePsi σ Ψ ξ) zero_lt_two
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ),
          ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
            ((x ^ (2 : ℝ)) ^ ρ * sexticHalfLinePsi σ Ψ (x ^ (2 : ℝ))) =
        ∫ x in Set.Ioi (0 : ℝ), 2 * f x := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hrpow_half : (x ^ (2 : ℝ)) ^ (((σ : ℝ) - 1) / 2) = x ^ ((σ : ℝ) - 1) := by
      rw [← Real.rpow_mul hx_pos.le]
      congr 1
      ring
    have hmul_x : x * x ^ ((σ : ℝ) - 1) = (x ^ σ : ℝ) := by
      calc
        x * x ^ ((σ : ℝ) - 1)
            = x ^ (1 : ℝ) * x ^ ((σ : ℝ) - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + ((σ : ℝ) - 1)) := (Real.rpow_add hx_pos 1 ((σ : ℝ) - 1)).symm
        _ = x ^ (σ : ℝ) := by ring_nf
        _ = (x ^ σ : ℝ) := Real.rpow_natCast x σ
    simp only [smul_eq_mul, sexticHalfLinePsi_apply]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hrpow_half, Real.rpow_two x,
      Real.sqrt_sq hx_pos.le, ← pow_mul]
    calc
      2 * x * (x ^ (2 * ρ) * (x ^ ((σ : ℝ) - 1) * Ψ x))
          = 2 * (x ^ (2 * ρ) * (x * x ^ ((σ : ℝ) - 1)) * Ψ x) := by ring
      _ = 2 * (x ^ (2 * ρ) * x ^ σ * Ψ x) := by rw [hmul_x]
      _ = 2 * f x := by
          dsimp [f]
          rw [pow_add]
  rw [← hrpow, hcongr, MeasureTheory.integral_const_mul, ← hsplit, parityMoment_apply,
    fullMoment_apply]

/-- The parity-sector moment recurrence for `σ ∈ {0, 1}`:
`g * u_σ(ρ + 3) = -b * u_σ(ρ + 2) - m * u_σ(ρ + 1) + E * u_σ(ρ) +`
`2 * ρ * (2 * (ρ + σ) - 1) * u_σ(ρ - 1)`. -/
theorem sextic_parity_moment_equation {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hΨ : IsSexticEigenstate g b m E Ψ) (hσ : σ = 0 ∨ σ = 1) (ρ : ℕ) :
    g * parityMoment Ψ σ (ρ + 3) =
      -b * parityMoment Ψ σ (ρ + 2) - m * parityMoment Ψ σ (ρ + 1) + E * parityMoment Ψ σ ρ +
        2 * (ρ : ℝ) * (2 * ((ρ : ℝ) + (σ : ℝ)) - 1) * parityMoment Ψ σ (ρ - 1) := by
  have hmom := sextic_psi_moment_equation hΨ (2 * ρ + σ)
  have h6 : (2 * ρ + σ) + 6 = 2 * (ρ + 3) + σ := by ring
  have h4 : (2 * ρ + σ) + 4 = 2 * (ρ + 2) + σ := by ring
  have h2 : (2 * ρ + σ) + 2 = 2 * (ρ + 1) + σ := by ring
  rw [h6, h4, h2] at hmom
  simp only [parityMoment_apply]
  have hlast :
      ((2 * ρ + σ : ℕ) : ℝ) * (((2 * ρ + σ : ℕ) : ℝ) - 1) * fullMoment Ψ ((2 * ρ + σ) - 2) =
        2 * (ρ : ℝ) * (2 * ((ρ : ℝ) + (σ : ℝ)) - 1) * fullMoment Ψ (2 * (ρ - 1) + σ) := by
    rcases ρ with _ | k
    · rcases hσ with rfl | rfl <;> simp
    · have hsub : (2 * (k + 1) + σ) - 2 = 2 * ((k + 1) - 1) + σ := by omega
      rw [hsub]
      congr 1
      rcases hσ with rfl | rfl <;>
        · push_cast
          ring
  rw [hlast] at hmom
  exact hmom

/-- The recursive `m_s = 2` missing-moment kernel `M_{E,σ}(ρ, ℓ)` expressing every parity moment
`u_σ(ρ)` as a linear combination of the three seed moments `u_σ(0), u_σ(1), u_σ(2)`. -/
@[expose]
noncomputable def sexticPsiMomentKernel (g b m E : ℝ) (σ : ℕ) : ℕ → ℕ → ℝ
  | 0, ℓ => if ℓ = 0 then 1 else 0
  | 1, ℓ => if ℓ = 1 then 1 else 0
  | 2, ℓ => if ℓ = 2 then 1 else 0
  | ρ + 3, ℓ =>
    (-b * sexticPsiMomentKernel g b m E σ (ρ + 2) ℓ -
      m * sexticPsiMomentKernel g b m E σ (ρ + 1) ℓ +
      E * sexticPsiMomentKernel g b m E σ ρ ℓ +
      2 * (ρ : ℝ) * (2 * ((ρ : ℝ) + (σ : ℝ)) - 1) *
        sexticPsiMomentKernel g b m E σ (ρ - 1) ℓ) / g

/-- Initialization condition `M_{E,σ}(0, ℓ) = δ_{0, ℓ}` for `sexticPsiMomentKernel`. -/
@[simp, grind =]
theorem sexticPsiMomentKernel_zero (g b m E : ℝ) (σ ℓ : ℕ) :
    sexticPsiMomentKernel g b m E σ 0 ℓ = if ℓ = 0 then 1 else 0 := by
  simp only [sexticPsiMomentKernel]

/-- Initialization condition `M_{E,σ}(1, ℓ) = δ_{1, ℓ}` for `sexticPsiMomentKernel`. -/
@[simp, grind =]
theorem sexticPsiMomentKernel_one (g b m E : ℝ) (σ ℓ : ℕ) :
    sexticPsiMomentKernel g b m E σ 1 ℓ = if ℓ = 1 then 1 else 0 := by
  simp only [sexticPsiMomentKernel]

/-- Initialization condition `M_{E,σ}(2, ℓ) = δ_{2, ℓ}` for `sexticPsiMomentKernel`. -/
@[simp, grind =]
theorem sexticPsiMomentKernel_two (g b m E : ℝ) (σ ℓ : ℕ) :
    sexticPsiMomentKernel g b m E σ 2 ℓ = if ℓ = 2 then 1 else 0 := by
  simp only [sexticPsiMomentKernel]

/-- Recursive step `M_{E,σ}(ρ + 3, ℓ)` for `sexticPsiMomentKernel`. -/
@[simp, grind =]
theorem sexticPsiMomentKernel_add_three (g b m E : ℝ) (σ ρ ℓ : ℕ) :
    sexticPsiMomentKernel g b m E σ (ρ + 3) ℓ =
      (-b * sexticPsiMomentKernel g b m E σ (ρ + 2) ℓ -
        m * sexticPsiMomentKernel g b m E σ (ρ + 1) ℓ +
        E * sexticPsiMomentKernel g b m E σ ρ ℓ +
        2 * (ρ : ℝ) * (2 * ((ρ : ℝ) + (σ : ℝ)) - 1) *
          sexticPsiMomentKernel g b m E σ (ρ - 1) ℓ) / g := by
  simp only [sexticPsiMomentKernel]

/-- Definitional unfolding of `sexticPsiMomentKernel`. -/
theorem sexticPsiMomentKernel_def (g b m E : ℝ) (σ ρ ℓ : ℕ) :
    sexticPsiMomentKernel g b m E σ ρ ℓ =
      match ρ with
      | 0 => if ℓ = 0 then 1 else 0
      | 1 => if ℓ = 1 then 1 else 0
      | 2 => if ℓ = 2 then 1 else 0
      | ρ' + 3 =>
        (-b * sexticPsiMomentKernel g b m E σ (ρ' + 2) ℓ -
          m * sexticPsiMomentKernel g b m E σ (ρ' + 1) ℓ +
          E * sexticPsiMomentKernel g b m E σ ρ' ℓ +
          2 * (ρ' : ℝ) * (2 * ((ρ' : ℝ) + (σ : ℝ)) - 1) *
            sexticPsiMomentKernel g b m E σ (ρ' - 1) ℓ) / g := by
  rcases ρ with _ | _ | _ | ρ'
  · exact sexticPsiMomentKernel_zero g b m E σ ℓ
  · exact sexticPsiMomentKernel_one g b m E σ ℓ
  · exact sexticPsiMomentKernel_two g b m E σ ℓ
  · exact sexticPsiMomentKernel_add_three g b m E σ ρ' ℓ

/-- Missing-moment representation of parity moments: for `0 < g`, every parity moment
`parityMoment Ψ σ ρ` is the linear combination
`∑ ℓ ∈ Finset.range 3, sexticPsiMomentKernel g b m E σ ρ ℓ * parityMoment Ψ σ ℓ`. -/
theorem sextic_parityMoment_eq_sum_kernel {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (hσ : σ = 0 ∨ σ = 1) :
    ∀ ρ : ℕ, parityMoment Ψ σ ρ =
      ∑ ℓ ∈ Finset.range 3, sexticPsiMomentKernel g b m E σ ρ ℓ * parityMoment Ψ σ ℓ := by
  intro ρ
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    rcases ρ with _ | _ | _ | ρ'
    · simp
    · simp
    · simp
    · have hrec := sextic_parity_moment_equation hΨ hσ ρ'
      have hu :
          parityMoment Ψ σ (ρ' + 3) =
            (-b * parityMoment Ψ σ (ρ' + 2) - m * parityMoment Ψ σ (ρ' + 1) +
              E * parityMoment Ψ σ ρ' +
              2 * (ρ' : ℝ) * (2 * ((ρ' : ℝ) + (σ : ℝ)) - 1) *
                parityMoment Ψ σ (ρ' - 1)) / g := by
        field_simp [hg.ne']
        linarith
      rw [hu, ih (ρ' + 2) (by omega), ih (ρ' + 1) (by omega), ih ρ' (by omega),
        ih (ρ' - 1) (by omega)]
      simp only [sexticPsiMomentKernel_add_three, Finset.mul_sum]
      rw [add_div, add_div, sub_div]
      simp only [Finset.sum_div]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring

/-! ### 3. Asymptotic Weight, Moment Recurrence & OPPQ-$\Psi$ QES Quantization -/

/-- The sextic asymptotic reference function
`A(s; x) = Real.exp (-(Real.sqrt g / s) * (x ^ 4 + (b / g) * x ^ 2))`. -/
@[expose]
noncomputable def sexticAsymp (g b s x : ℝ) : ℝ :=
  Real.exp (-(Real.sqrt g / s) * (x ^ 4 + (b / g) * x ^ 2))

/-- Definitional unfolding of `sexticAsymp`. -/
theorem sexticAsymp_def (g b s x : ℝ) :
    sexticAsymp g b s x = Real.exp (-(Real.sqrt g / s) * (x ^ 4 + (b / g) * x ^ 2)) :=
  rfl

/-- Application formula for `sexticAsymp`. -/
@[simp, grind =]
theorem sexticAsymp_apply (g b s x : ℝ) :
    sexticAsymp g b s x = Real.exp (-(Real.sqrt g / s) * (x ^ 4 + (b / g) * x ^ 2)) :=
  rfl

/-- Strict positivity of `sexticAsymp g b s x` everywhere on `ℝ`. -/
theorem sexticAsymp_pos (g b s x : ℝ) : 0 < sexticAsymp g b s x :=
  Real.exp_pos _

/-- Even parity of `sexticAsymp g b s` under spatial reflection `x ↦ -x`. -/
theorem sexticAsymp_even (g b s x : ℝ) :
    sexticAsymp g b s (-x) = sexticAsymp g b s x := by
  simp only [sexticAsymp_apply]
  ring_nf

/-- Squaring identity `sexticAsymp g b 4 x ^ 2 = sexticAsymp g b 2 x` connecting the OPPQ-$\Psi$
reference weight (`s = 4`) and the Bessis OPPQ-$\Phi$ weight (`s = 2`). -/
theorem sexticAsymp_sq_eq (g b x : ℝ) :
    sexticAsymp g b 4 x ^ 2 = sexticAsymp g b 2 x := by
  simp only [sexticAsymp_apply, ← Real.exp_nat_mul]
  congr 1
  ring

private lemma sexticAsymp_pointwise_bound {g s : ℝ} (hg : 0 < g) (hs : 0 < s) (b : ℝ) :
    ∃ C > 0, ∃ κ > 0, ∀ x : ℝ, sexticAsymp g b s x ≤ C * Real.exp (-κ * |x|) := by
  let κ : ℝ := 2 * (Real.sqrt g / s)
  have hκ : 0 < κ := by positivity
  let c : ℝ := b / g
  let C : ℝ := Real.exp ((Real.sqrt g / s) * ((c ^ 2 + 3) / 2))
  refine ⟨C, Real.exp_pos _, κ, hκ, fun x ↦ ?_⟩
  have hpoly : 2 * |x| - (c ^ 2 + 3) / 2 ≤ x ^ 4 + c * x ^ 2 := by
    have h1 : 0 ≤ (x ^ 2 + c) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (x ^ 2 - 1) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
    have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  have hexp_le :
      -(Real.sqrt g / s) * (x ^ 4 + c * x ^ 2) ≤
        (Real.sqrt g / s) * ((c ^ 2 + 3) / 2) + -κ * |x| := by
    have hrate : 0 < Real.sqrt g / s := by positivity
    dsimp [κ]
    nlinarith
  calc
    sexticAsymp g b s x
        = Real.exp (-(Real.sqrt g / s) * (x ^ 4 + c * x ^ 2)) := rfl
    _ ≤ Real.exp ((Real.sqrt g / s) * ((c ^ 2 + 3) / 2) + -κ * |x|) :=
          Real.exp_le_exp.mpr hexp_le
    _ = C * Real.exp (-κ * |x|) := Real.exp_add _ _

/-- Every polynomial moment `x ^ p * sexticAsymp g b s x` is Lebesgue integrable on `ℝ` for
`0 < g` and `0 < s`. -/
theorem integrable_pow_mul_sexticAsymp {g s : ℝ} (hg : 0 < g) (hs : 0 < s) (b : ℝ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * sexticAsymp g b s x) := by
  obtain ⟨C, _, κ, hκ, hbound⟩ := sexticAsymp_pointwise_bound hg hs b
  have hcont : Continuous (sexticAsymp g b s) := by
    rw [show sexticAsymp g b s = fun x : ℝ ↦
        Real.exp (-(Real.sqrt g / s) * (x ^ 4 + (b / g) * x ^ 2)) from
      funext (sexticAsymp_apply g b s)]
    continuity
  refine integrable_pow_mul_of_exp_decay (C := C) hcont hκ (fun x ↦ ?_) p
  rw [abs_of_pos (sexticAsymp_pos g b s x)]
  exact hbound x

/-- Exponential moment integrability of `sexticAsymp g b s`: for `0 < g` and `0 < s`, there exists
`a > 0` such that `Real.exp (a * |x|) * sexticAsymp g b s x` is integrable on `ℝ`. -/
theorem exists_integrable_exp_mul_sexticAsymp {g s : ℝ} (hg : 0 < g) (hs : 0 < s) (b : ℝ) :
    ∃ a > 0, Integrable (fun x : ℝ ↦ Real.exp (a * |x|) * sexticAsymp g b s x) := by
  obtain ⟨C, _, κ, hκ, hbound⟩ := sexticAsymp_pointwise_bound hg hs b
  refine ⟨κ / 2, by linarith, ?_⟩
  have hcont : Continuous (fun x : ℝ ↦ Real.exp ((κ / 2) * |x|) * sexticAsymp g b s x) := by
    simp only [sexticAsymp_apply]
    continuity
  refine (integrable_exp_neg_mul_abs (by linarith : 0 < κ / 2)).const_mul C |>.mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpos : 0 ≤ Real.exp ((κ / 2) * |x|) * sexticAsymp g b s x :=
    mul_nonneg (Real.exp_pos _).le (sexticAsymp_pos g b s x).le
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  calc
    Real.exp ((κ / 2) * |x|) * sexticAsymp g b s x
        ≤ Real.exp ((κ / 2) * |x|) * (C * Real.exp (-κ * |x|)) := by
            gcongr
            exact hbound x
    _ = C * (Real.exp ((κ / 2) * |x|) * Real.exp (-κ * |x|)) := by ring
    _ = C * Real.exp (-(κ / 2) * |x|) := by
          rw [← Real.exp_add]
          ring_nf

/-- Even-moment recurrence for `sexticAsymp g b s`: for `0 < g`, `0 < s`, and `ρ : ℕ`,
`m(ρ + 2) = (s * (2 * ρ + 1) / (4 * Real.sqrt g)) * m(ρ) - (b / (2 * g)) * m(ρ + 1)`,
where `m(ρ) = ∫ x : ℝ, x ^ (2 * ρ) * sexticAsymp g b s x`. -/
theorem sexticAsymp_moment_recurrence {g b s : ℝ} (hg : 0 < g) (hs : 0 < s) (ρ : ℕ) :
    (∫ x : ℝ, x ^ (2 * (ρ + 2)) * sexticAsymp g b s x) =
      (s * (2 * (ρ : ℝ) + 1) / (4 * Real.sqrt g)) *
        (∫ x : ℝ, x ^ (2 * ρ) * sexticAsymp g b s x) -
      (b / (2 * g)) * (∫ x : ℝ, x ^ (2 * (ρ + 1)) * sexticAsymp g b s x) := by
  let F : ℝ → ℝ := fun x ↦ x ^ (2 * ρ + 1) * sexticAsymp g b s x
  let c₀ : ℝ := (2 * (ρ : ℝ) + 1)
  let c₁ : ℝ := 2 * b / (s * Real.sqrt g)
  let c₂ : ℝ := 4 * Real.sqrt g / s
  let F' : ℝ → ℝ := fun x ↦
    c₀ * (x ^ (2 * ρ) * sexticAsymp g b s x) -
      c₁ * (x ^ (2 * (ρ + 1)) * sexticAsymp g b s x) -
      c₂ * (x ^ (2 * (ρ + 2)) * sexticAsymp g b s x)
  have hF_int : Integrable F := integrable_pow_mul_sexticAsymp hg hs b (2 * ρ + 1)
  have hF'_int : Integrable F' :=
    (((integrable_pow_mul_sexticAsymp hg hs b (2 * ρ)).const_mul c₀).sub
      ((integrable_pow_mul_sexticAsymp hg hs b (2 * (ρ + 1))).const_mul c₁)).sub
      ((integrable_pow_mul_sexticAsymp hg hs b (2 * (ρ + 2))).const_mul c₂)
  have hsqrt_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hsqrt_sq : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg.le
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * ρ + 1))
        (c₀ * x ^ (2 * ρ)) x := by
      convert hasDerivAt_pow (2 * ρ + 1) x using 1
      simp only [c₀, Nat.add_sub_cancel]
      push_cast
      ring
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ -(Real.sqrt g / s) * (t ^ 4 + (b / g) * t ^ 2))
        (-(Real.sqrt g / s) * (4 * x ^ 3 + (b / g) * (2 * x))) x := by
      have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
        simpa using hasDerivAt_pow 4 x
      have h2 : HasDerivAt (fun t : ℝ ↦ (b / g) * t ^ 2) ((b / g) * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (b / g)
      exact (h4.add h2).const_mul (-(Real.sqrt g / s))
    have hexp : HasDerivAt (sexticAsymp g b s)
        (-(Real.sqrt g / s) * (4 * x ^ 3 + (b / g) * (2 * x)) * sexticAsymp g b s x) x := by
      have hfn : sexticAsymp g b s = fun t : ℝ ↦
          Real.exp (-(Real.sqrt g / s) * (t ^ 4 + (b / g) * t ^ 2)) :=
        funext (sexticAsymp_apply g b s)
      rw [hfn]
      convert hexp_arg.exp using 1
      ring
    have hp1 : x ^ (2 * ρ + 1) * x ^ 3 = x ^ (2 * (ρ + 2)) := by ring
    have hp2 : x ^ (2 * ρ + 1) * x = x ^ (2 * (ρ + 1)) := by ring
    have hbg : (Real.sqrt g / s) * (b / g) = b / (s * Real.sqrt g) := by
      calc
        (Real.sqrt g / s) * (b / g)
            = (Real.sqrt g * b) / (s * (Real.sqrt g * Real.sqrt g)) := by
                rw [hsqrt_sq]
                ring
        _ = b / (s * Real.sqrt g) := by
              field_simp [hsqrt_pos.ne', hs.ne']
    convert hpow.mul hexp using 1
    dsimp only [F', c₀, c₁, c₂]
    calc
      (2 * (ρ : ℝ) + 1) * (x ^ (2 * ρ) * sexticAsymp g b s x) -
          (2 * b / (s * Real.sqrt g)) * (x ^ (2 * (ρ + 1)) * sexticAsymp g b s x) -
          (4 * Real.sqrt g / s) * (x ^ (2 * (ρ + 2)) * sexticAsymp g b s x)
          = (2 * (ρ : ℝ) + 1) * (x ^ (2 * ρ) * sexticAsymp g b s x) -
              2 * ((Real.sqrt g / s) * (b / g)) * ((x ^ (2 * ρ + 1) * x) * sexticAsymp g b s x) -
              4 * (Real.sqrt g / s) * ((x ^ (2 * ρ + 1) * x ^ 3) * sexticAsymp g b s x) := by
            rw [hp1, hp2, hbg]
            ring
      _ = (2 * (ρ : ℝ) + 1) * x ^ (2 * ρ) * sexticAsymp g b s x +
            x ^ (2 * ρ + 1) *
              (-(Real.sqrt g / s) * (4 * x ^ 3 + (b / g) * (2 * x)) * sexticAsymp g b s x) := by
            ring
  have hint0 : ∫ x : ℝ, F' x = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int hF_int
  have hint_expand :
      ∫ x : ℝ, F' x =
        c₀ * (∫ x : ℝ, x ^ (2 * ρ) * sexticAsymp g b s x) -
          c₁ * (∫ x : ℝ, x ^ (2 * (ρ + 1)) * sexticAsymp g b s x) -
          c₂ * (∫ x : ℝ, x ^ (2 * (ρ + 2)) * sexticAsymp g b s x) := by
    have hAB : Integrable (fun x : ℝ ↦
        c₀ * (x ^ (2 * ρ) * sexticAsymp g b s x) -
          c₁ * (x ^ (2 * (ρ + 1)) * sexticAsymp g b s x)) :=
      ((integrable_pow_mul_sexticAsymp hg hs b (2 * ρ)).const_mul c₀).sub
        ((integrable_pow_mul_sexticAsymp hg hs b (2 * (ρ + 1))).const_mul c₁)
    have hF'_eq : F' = fun x : ℝ ↦
        (c₀ * (x ^ (2 * ρ) * sexticAsymp g b s x) -
          c₁ * (x ^ (2 * (ρ + 1)) * sexticAsymp g b s x)) -
          c₂ * (x ^ (2 * (ρ + 2)) * sexticAsymp g b s x) :=
      rfl
    rw [hF'_eq, MeasureTheory.integral_sub hAB
          ((integrable_pow_mul_sexticAsymp hg hs b (2 * (ρ + 2))).const_mul c₂),
        MeasureTheory.integral_sub
          ((integrable_pow_mul_sexticAsymp hg hs b (2 * ρ)).const_mul c₀)
          ((integrable_pow_mul_sexticAsymp hg hs b (2 * (ρ + 1))).const_mul c₁)]
    simp only [MeasureTheory.integral_const_mul]
  rw [hint_expand] at hint0
  have hc2 : c₂ ≠ 0 := by positivity
  have hm2 :
      ∫ x : ℝ, x ^ (2 * (ρ + 2)) * sexticAsymp g b s x =
        (c₀ / c₂) * (∫ x : ℝ, x ^ (2 * ρ) * sexticAsymp g b s x) -
          (c₁ / c₂) * (∫ x : ℝ, x ^ (2 * (ρ + 1)) * sexticAsymp g b s x) := by
    field_simp [hc2]
    linarith
  have hc02 : c₀ / c₂ = s * (2 * (ρ : ℝ) + 1) / (4 * Real.sqrt g) := by
    dsimp [c₀, c₂]
    field_simp [hs.ne', hsqrt_pos.ne']
  have hc12 : c₁ / c₂ = b / (2 * g) := by
    dsimp [c₁, c₂]
    rw [div_div_div_eq, mul_comm (s * Real.sqrt g) (4 * Real.sqrt g)]
    have hden : 4 * Real.sqrt g * (s * Real.sqrt g) = 4 * s * g := by
      calc
        4 * Real.sqrt g * (s * Real.sqrt g)
            = 4 * s * (Real.sqrt g * Real.sqrt g) := by ring
        _ = 4 * s * g := by rw [hsqrt_sq]
    rw [hden]
    field_simp [hs.ne', hg.ne']
    ring
  rw [hm2, hc02, hc12]

private lemma setIntegral_Ioi_sexticAsymp_cosh (h : ℝ → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), h x * sexticAsymp 1 (Real.sqrt 8) 4 x =
      (2 : ℝ) ^ (-5 / 4 : ℝ) * Real.exp (1 / 4) *
        ∫ t in Set.Ioi (0 : ℝ),
          h ((2 : ℝ) ^ (3 / 4 : ℝ) * Real.sinh (t / 4)) * Real.cosh (t / 4) *
            Real.exp (-(1 / 4 : ℝ) * Real.cosh t) := by
  let c : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ)
  have hc_pos : 0 < c := by positivity
  let φ : ℝ → ℝ := fun t ↦ c * Real.sinh (t / 4)
  let φ' : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ (-5 / 4 : ℝ) * Real.cosh (t / 4)
  have hc_div : c * (1 / 4 : ℝ) = (2 : ℝ) ^ (-5 / 4 : ℝ) := by
    dsimp [c]; rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]
    norm_num
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi (0 : ℝ)) t := by
    intro t _
    have hmul := ((Real.hasDerivAt_sinh (t / 4)).comp t
      ((hasDerivAt_id t).div_const (4 : ℝ))).const_mul c
    have hconst : c * (Real.cosh (t / 4) * (1 / 4)) = φ' t := by
      dsimp [φ']; rw [← hc_div]; ring
    exact (hconst ▸ hmul).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun t₁ _ t₂ _ ht ↦ by
    have hdiv : t₁ / 4 = t₂ / 4 := Real.sinh_strictMono.injective (mul_left_cancel₀ hc_pos.ne' ht)
    linarith
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos hc_pos (Real.sinh_pos_iff.mpr (by linarith))
    · intro hx
      refine ⟨4 * Real.arsinh (x / c), ?_, ?_⟩
      · have := Real.arsinh_pos_iff.mpr (div_pos hx hc_pos); linarith
      · rw [show 4 * Real.arsinh (x / c) / 4 = Real.arsinh (x / c) by ring, Real.sinh_arsinh]
        exact mul_div_cancel₀ x hc_pos.ne'
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (fun x ↦ h x * sexticAsymp 1 (Real.sqrt 8) 4 x)
  rw [himg] at hsub
  have hc2 : c ^ 2 = Real.sqrt 8 := by
    rw [Real.sqrt_eq_rpow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two]
    dsimp [c]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
    norm_num
  have hc4 : c ^ 4 = 8 := by
    dsimp [c]; rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two]
    norm_num
  have hcongr :
      ∫ t in Set.Ioi (0 : ℝ), |φ' t| • (h (φ t) * sexticAsymp 1 (Real.sqrt 8) 4 (φ t)) =
        ∫ t in Set.Ioi (0 : ℝ),
          ((2 : ℝ) ^ (-5 / 4 : ℝ) * Real.exp (1 / 4)) *
            (h (φ t) * Real.cosh (t / 4) * Real.exp (-(1 / 4 : ℝ) * Real.cosh t)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hφ'_pos : 0 < φ' t := mul_pos (by positivity) (Real.cosh_pos (t / 4))
    have hcosh_id : φ t ^ 4 + Real.sqrt 8 * φ t ^ 2 = Real.cosh t - 1 := by
      let u : ℝ := t / 4
      have hu1 : Real.sinh u ^ 2 + 1 = Real.cosh u ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq u]
      have h2u : 2 * Real.sinh (2 * u) ^ 2 = Real.cosh t - 1 := by
        have hadd := Real.cosh_add (2 * u) (2 * u)
        have hsub' := Real.cosh_sq_sub_sinh_sq (2 * u)
        rw [show 2 * u + 2 * u = t by dsimp [u]; ring] at hadd
        linarith
      calc
        φ t ^ 4 + Real.sqrt 8 * φ t ^ 2
            = c ^ 4 * Real.sinh u ^ 4 + c ^ 2 * (c ^ 2 * Real.sinh u ^ 2) := by
                have hc2' : Real.sqrt 8 = c ^ 2 := hc2.symm
                dsimp [φ, u]; rw [hc2']; ring
        _ = 8 * Real.sinh u ^ 2 * (Real.sinh u ^ 2 + 1) := by
              rw [show c ^ 2 * (c ^ 2 * Real.sinh u ^ 2) = c ^ 4 * Real.sinh u ^ 2 by ring, hc4]
              ring
        _ = 8 * Real.sinh u ^ 2 * Real.cosh u ^ 2 := by rw [hu1]
        _ = 2 * Real.sinh (2 * u) ^ 2 := by rw [Real.sinh_two_mul u]; ring
        _ = Real.cosh t - 1 := h2u
    have hA : sexticAsymp 1 (Real.sqrt 8) 4 (φ t) =
        Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ) * Real.cosh t) := by
      rw [sexticAsymp_apply, Real.sqrt_one, div_one, hcosh_id,
        show -(1 / 4 : ℝ) * (Real.cosh t - 1) = (1 / 4 : ℝ) + -(1 / 4 : ℝ) * Real.cosh t by ring,
        Real.exp_add]
    rw [smul_eq_mul, abs_of_pos hφ'_pos, hA]
    dsimp [φ']; ring
  rw [hsub, hcongr, MeasureTheory.integral_const_mul]

private lemma exp_quarter_mul_two_neg_quarter :
    Real.exp (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) = (Real.exp 1 / 2) ^ (1 / 4 : ℝ) := by
  have hexp : Real.exp (1 / 4 : ℝ) = (Real.exp 1) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  rw [hexp, Real.rpow_neg zero_le_two, ← div_eq_mul_inv,
    ← Real.div_rpow (Real.exp_pos 1).le zero_le_two]

/-- Closed-form modified Bessel `K` seed moment (`Section 3.2`): for `(g, b, s) = (1, √8, 4)`,
`∫ x : ℝ, sexticAsymp 1 (Real.sqrt 8) 4 x =`
`(Real.exp 1 / 2) ^ (1 / 4 : ℝ) * Real.besselK (1 / 4) (1 / 4)`. -/
theorem sexticAsymp_moment_zero_besselK :
    ∫ x : ℝ, sexticAsymp 1 (Real.sqrt 8) 4 x =
      (Real.exp 1 / 2) ^ (1 / 4 : ℝ) * Real.besselK (1 / 4) (1 / 4) := by
  have hf_int : Integrable (sexticAsymp 1 (Real.sqrt 8) 4) := by
    simpa only [pow_zero, one_mul] using
      integrable_pow_mul_sexticAsymp zero_lt_one (by norm_num : (0 : ℝ) < 4) (Real.sqrt 8) 0
  have heven := integral_even_eq_two_mul_Ioi hf_int (sexticAsymp_even 1 (Real.sqrt 8) 4)
  have hsub := setIntegral_Ioi_sexticAsymp_cosh (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at hsub
  have hint_K :
      ∫ t in Set.Ioi (0 : ℝ), Real.cosh (t / 4) * Real.exp (-(1 / 4 : ℝ) * Real.cosh t) =
        Real.besselK (1 / 4) (1 / 4) := by
    rw [Real.besselK_def]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show (1 / 4 : ℝ) * t = t / 4 by ring, mul_comm]
  have h2 : (2 : ℝ) * (2 : ℝ) ^ (-5 / 4 : ℝ) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      (2 : ℝ) * (2 : ℝ) ^ (-5 / 4 : ℝ)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-5 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((1 : ℝ) + (-5 / 4 : ℝ)) := (Real.rpow_add zero_lt_two _ _).symm
      _ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by norm_num
  rw [heven, hsub, hint_K]
  calc
    2 * ((2 : ℝ) ^ (-5 / 4 : ℝ) * Real.exp (1 / 4) * Real.besselK (1 / 4) (1 / 4))
        = Real.exp (1 / 4) * ((2 : ℝ) * (2 : ℝ) ^ (-5 / 4 : ℝ)) * Real.besselK (1 / 4) (1 / 4) := by
            ring
    _ = (Real.exp 1 / 2) ^ (1 / 4 : ℝ) * Real.besselK (1 / 4) (1 / 4) := by
          rw [h2, exp_quarter_mul_two_neg_quarter]

/-- Closed-form modified Bessel `I` seed moment (`Section 3.2`): for `(g, b, s) = (1, √8, 4)`,
`∫ x : ℝ, x ^ 2 * sexticAsymp 1 (Real.sqrt 8) 4 x = -(Real.pi / 2) * (Real.exp 1 / 2) ^ (1 / 4 : ℝ)`
`* (Real.besselI (-1 / 4) (1 / 4) - 3 * Real.besselI (1 / 4) (1 / 4)`
`+ Real.besselI (3 / 4) (1 / 4) - Real.besselI (5 / 4) (1 / 4))`. -/
theorem sexticAsymp_moment_one_besselI :
    ∫ x : ℝ, x ^ 2 * sexticAsymp 1 (Real.sqrt 8) 4 x =
      -(Real.pi / 2) * (Real.exp 1 / 2) ^ (1 / 4 : ℝ) *
        (Real.besselI (-1 / 4) (1 / 4) - 3 * Real.besselI (1 / 4) (1 / 4) +
          Real.besselI (3 / 4) (1 / 4) - Real.besselI (5 / 4) (1 / 4)) := by
  have hf_int := integrable_pow_mul_sexticAsymp zero_lt_one (by norm_num : (0 : ℝ) < 4)
    (Real.sqrt 8) 2
  have heven := integral_even_eq_two_mul_Ioi hf_int fun x ↦ by rw [neg_sq, sexticAsymp_even]
  have hsub := setIntegral_Ioi_sexticAsymp_cosh (fun x : ℝ ↦ x ^ 2)
  have hc_sq : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul zero_le_two]; norm_num
  have hcongr :
      ∫ t in Set.Ioi (0 : ℝ),
          ((2 : ℝ) ^ (3 / 4 : ℝ) * Real.sinh (t / 4)) ^ 2 * Real.cosh (t / 4) *
            Real.exp (-(1 / 4 : ℝ) * Real.cosh t) =
        ((2 : ℝ) ^ (3 / 2 : ℝ) / 4) *
          ∫ t in Set.Ioi (0 : ℝ),
            (Real.exp (-(1 / 4 : ℝ) * Real.cosh t) * Real.cosh ((3 / 4 : ℝ) * t) -
              Real.exp (-(1 / 4 : ℝ) * Real.cosh t) * Real.cosh ((1 / 4 : ℝ) * t)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have htrig : 4 * Real.sinh (t / 4) ^ 2 * Real.cosh (t / 4) =
        Real.cosh ((3 / 4 : ℝ) * t) - Real.cosh ((1 / 4 : ℝ) * t) := by
      let u : ℝ := t / 4
      rw [show (3 / 4 : ℝ) * t = 2 * u + u by dsimp [u]; ring,
        show (1 / 4 : ℝ) * t = 2 * u - u by dsimp [u]; ring,
        Real.cosh_add, Real.cosh_sub, Real.sinh_two_mul]
      dsimp [u]; ring
    rw [mul_pow, hc_sq]
    calc
      (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sinh (t / 4) ^ 2 * Real.cosh (t / 4) *
            Real.exp (-(1 / 4 : ℝ) * Real.cosh t)
          = ((2 : ℝ) ^ (3 / 2 : ℝ) / 4) * (4 * Real.sinh (t / 4) ^ 2 * Real.cosh (t / 4)) *
              Real.exp (-(1 / 4 : ℝ) * Real.cosh t) := by ring
      _ = ((2 : ℝ) ^ (3 / 2 : ℝ) / 4) *
            (Real.exp (-(1 / 4 : ℝ) * Real.cosh t) * Real.cosh ((3 / 4 : ℝ) * t) -
              Real.exp (-(1 / 4 : ℝ) * Real.cosh t) * Real.cosh ((1 / 4 : ℝ) * t)) := by
            rw [htrig]; ring
  have hdiff :
      ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-(1 / 4 : ℝ) * Real.cosh t) * Real.cosh ((3 / 4 : ℝ) * t) -
            Real.exp (-(1 / 4 : ℝ) * Real.cosh t) * Real.cosh ((1 / 4 : ℝ) * t)) =
        Real.besselK (3 / 4) (1 / 4) - Real.besselK (1 / 4) (1 / 4) := by
    rw [MeasureTheory.integral_sub
        (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (3 / 4) (by norm_num : (0 : ℝ) < 1 / 4))
        (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)),
      ← Real.besselK_def, ← Real.besselK_def]
  have hsin14 : Real.sin (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hsin34 : Real.sin (Real.pi * (3 / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (3 / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hsin_ne : Real.sqrt 2 / 2 ≠ 0 := by positivity
  have hK34 : Real.besselK (3 / 4) (1 / 4) =
      Real.pi / Real.sqrt 2 * (Real.besselI (-3 / 4) (1 / 4) - Real.besselI (3 / 4) (1 / 4)) := by
    rw [Real.besselK_eq_pi_div_two_mul_sin (by rw [hsin34]; exact hsin_ne) (by norm_num),
      hsin34, show 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring, show -(3 / 4 : ℝ) = -3 / 4 by ring]
  have hK14 : Real.besselK (1 / 4) (1 / 4) =
      Real.pi / Real.sqrt 2 * (Real.besselI (-1 / 4) (1 / 4) - Real.besselI (1 / 4) (1 / 4)) := by
    rw [Real.besselK_eq_pi_div_two_mul_sin (by rw [hsin14]; exact hsin_ne) (by norm_num),
      hsin14, show 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring, show -(1 / 4 : ℝ) = -1 / 4 by ring]
  have hIrec := Real.besselI_sub_besselI (1 / 4) (by norm_num : (1 / 4 : ℝ) ≠ 0)
  rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by ring, show (1 / 4 : ℝ) + 1 = 5 / 4 by ring,
    show 2 * (1 / 4 : ℝ) / (1 / 4) = 2 by norm_num] at hIrec
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (-5 / 4 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) / 4) =
      (Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      (2 : ℝ) * (2 : ℝ) ^ (-5 / 4 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) / 4)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-5 / 4 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) *
              (2 : ℝ) ^ (-2 : ℝ) := by
              rw [Real.rpow_one, div_eq_mul_inv ((2 : ℝ) ^ (3 / 2 : ℝ)) 4,
                show (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
              ring
      _ = (2 : ℝ) ^ ((1 : ℝ) + (-5 / 4 : ℝ) + (3 / 2 : ℝ) + (-2 : ℝ)) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
              ← Real.rpow_add zero_lt_two]
      _ = (2 : ℝ) ^ (-(1 / 2 : ℝ) + -(1 / 4 : ℝ)) := by norm_num
      _ = (Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hI_comb :
      Real.pi / Real.sqrt 2 * (Real.besselI (-3 / 4) (1 / 4) - Real.besselI (3 / 4) (1 / 4)) -
          Real.pi / Real.sqrt 2 *
            (Real.besselI (-1 / 4) (1 / 4) - Real.besselI (1 / 4) (1 / 4)) =
        -(Real.pi / Real.sqrt 2) *
          (Real.besselI (-1 / 4) (1 / 4) - 3 * Real.besselI (1 / 4) (1 / 4) +
            Real.besselI (3 / 4) (1 / 4) - Real.besselI (5 / 4) (1 / 4)) := by
    have hI3 : Real.besselI (-3 / 4) (1 / 4) =
        2 * Real.besselI (1 / 4) (1 / 4) + Real.besselI (5 / 4) (1 / 4) := by linarith
    rw [hI3]; ring
  rw [heven, hsub, hcongr, hdiff, hK34, hK14, hI_comb]
  calc
    2 * ((2 : ℝ) ^ (-5 / 4 : ℝ) * Real.exp (1 / 4) *
          (((2 : ℝ) ^ (3 / 2 : ℝ) / 4) *
            (-(Real.pi / Real.sqrt 2) *
              (Real.besselI (-1 / 4) (1 / 4) - 3 * Real.besselI (1 / 4) (1 / 4) +
                Real.besselI (3 / 4) (1 / 4) - Real.besselI (5 / 4) (1 / 4)))))
        = -(Real.pi / Real.sqrt 2) * ((2 : ℝ) * (2 : ℝ) ^ (-5 / 4 : ℝ) *
              ((2 : ℝ) ^ (3 / 2 : ℝ) / 4)) * Real.exp (1 / 4) *
            (Real.besselI (-1 / 4) (1 / 4) - 3 * Real.besselI (1 / 4) (1 / 4) +
              Real.besselI (3 / 4) (1 / 4) - Real.besselI (5 / 4) (1 / 4)) := by ring
    _ = -(Real.pi / (Real.sqrt 2 * Real.sqrt 2)) *
          (Real.exp (1 / 4) * (2 : ℝ) ^ (-(1 / 4 : ℝ))) *
            (Real.besselI (-1 / 4) (1 / 4) - 3 * Real.besselI (1 / 4) (1 / 4) +
              Real.besselI (3 / 4) (1 / 4) - Real.besselI (5 / 4) (1 / 4)) := by
          rw [hpow2]; ring
    _ = -(Real.pi / 2) * (Real.exp 1 / 2) ^ (1 / 4 : ℝ) *
          (Real.besselI (-1 / 4) (1 / 4) - 3 * Real.besselI (1 / 4) (1 / 4) +
            Real.besselI (3 / 4) (1 / 4) - Real.besselI (5 / 4) (1 / 4)) := by
          rw [hsq2, exp_quarter_mul_two_neg_quarter]

/-- The half-line parity weight
`w_σ(ξ) = ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 4 (Real.sqrt ξ)` on `Set.Ioi 0`. -/
@[expose]
noncomputable def sexticHalfLineWeight (g b : ℝ) (σ : ℕ) (ξ : ℝ) : ℝ :=
  ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 4 (Real.sqrt ξ)

/-- Definitional unfolding of `sexticHalfLineWeight`. -/
theorem sexticHalfLineWeight_def (g b : ℝ) (σ : ℕ) (ξ : ℝ) :
    sexticHalfLineWeight g b σ ξ = ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 4 (Real.sqrt ξ) :=
  rfl

/-- Application formula for `sexticHalfLineWeight`. -/
@[simp, grind =]
theorem sexticHalfLineWeight_apply (g b : ℝ) (σ : ℕ) (ξ : ℝ) :
    sexticHalfLineWeight g b σ ξ = ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 4 (Real.sqrt ξ) :=
  rfl

private lemma integrableOn_pow_mul_sexticHalfLineWeight {g b : ℝ} {σ : ℕ}
    (hg : 0 < g) (k : ℕ) :
    IntegrableOn (fun ξ : ℝ ↦ ξ ^ k * sexticHalfLineWeight g b σ ξ) (Set.Ioi (0 : ℝ)) := by
  rw [← MeasureTheory.integrableOn_Ioi_comp_rpow_iff'
    (fun ξ : ℝ ↦ ξ ^ k * sexticHalfLineWeight g b σ ξ) two_ne_zero]
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k + 2 * σ) * sexticAsymp g b 4 x)
      (Set.Ioi (0 : ℝ)) :=
    (integrable_pow_mul_sexticAsymp hg (by norm_num : (0 : ℝ) < 4) b (2 * k + 2 * σ)).integrableOn
  refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  have hrpow_w : (x ^ (2 : ℝ)) ^ ((σ : ℝ) - 1 / 2) = x ^ (2 * (σ : ℝ) - 1) := by
    rw [← Real.rpow_mul hx_pos.le]
    congr 1
    ring
  have hmul_x : x * x ^ (2 * (σ : ℝ) - 1) = (x ^ (2 * σ) : ℝ) := by
    calc
      x * x ^ (2 * (σ : ℝ) - 1)
          = x ^ (1 : ℝ) * x ^ (2 * (σ : ℝ) - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (2 * (σ : ℝ) - 1)) := (Real.rpow_add hx_pos 1 (2 * (σ : ℝ) - 1)).symm
      _ = x ^ ((2 * σ : ℕ) : ℝ) := by
          push_cast
          ring_nf
      _ = (x ^ (2 * σ) : ℝ) := Real.rpow_natCast x (2 * σ)
  simp only [smul_eq_mul, sexticHalfLineWeight_apply]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hrpow_w, Real.rpow_two x,
    Real.sqrt_sq hx_pos.le, ← pow_mul]
  calc
    x ^ (2 * k + 2 * σ) * sexticAsymp g b 4 x
        = x ^ (2 * k) * (x * x ^ (2 * (σ : ℝ) - 1)) * sexticAsymp g b 4 x := by
            rw [pow_add, hmul_x]
    _ = x * (x ^ (2 * k) * (x ^ (2 * (σ : ℝ) - 1) * sexticAsymp g b 4 x)) := by ring

/-- Existence of the monic orthogonal polynomial sequence on `Set.Ioi 0` for the half-line
parity weight `sexticHalfLineWeight g b σ` when `0 < g` and `σ ∈ {0, 1}`. -/
theorem sexticHalfLineWeight_orthogonal {g b : ℝ} {σ : ℕ}
    (hg : 0 < g) (_hσ : σ = 0 ∨ σ = 1) :
    Polynomial.IsMonicOrthogonalOn (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight g b σ)
      (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight g b σ))
      (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight g b σ)) := by
  refine Polynomial.isMonicOrthogonalOn_gramSchmidt (Set.Ioi (0 : ℝ))
    (sexticHalfLineWeight g b σ) (integrableOn_pow_mul_sexticHalfLineWeight hg) fun Q hQ ↦ ?_
  have hint_Q2 :
      IntegrableOn (fun ξ : ℝ ↦ (Q.eval ξ) ^ 2 * sexticHalfLineWeight g b σ ξ)
        (Set.Ioi (0 : ℝ)) := by
    have hfun :
        (fun ξ : ℝ ↦ (Q.eval ξ) ^ 2 * sexticHalfLineWeight g b σ ξ) =
          fun ξ : ℝ ↦ ∑ k ∈ Finset.range ((Q ^ 2).natDegree + 1),
            (Q ^ 2).coeff k * (ξ ^ k * sexticHalfLineWeight g b σ ξ) := by
      ext ξ
      rw [← Polynomial.eval_pow, (Q ^ 2).eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfun]
    exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
      (integrableOn_pow_mul_sexticHalfLineWeight hg k).const_mul _
  have hinf : (Set.Ioo (1 : ℝ) 2).Infinite := Set.Ioo_infinite one_lt_two
  have hdiff : ((Set.Ioo (1 : ℝ) 2) \ (Q.roots.toFinset : Set ℝ)).Nonempty :=
    (hinf.sdiff Q.roots.toFinset.finite_toSet).nonempty
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_not_root⟩ := hdiff
  have hξ₀_ne : Q.eval ξ₀ ≠ 0 := by
    intro heval
    apply hξ₀_not_root
    simp [Multiset.mem_toFinset, Polynomial.mem_roots hQ, heval]
  have hξ₀_pos : 0 < ξ₀ := lt_trans zero_lt_one hξ₀_mem.1
  have hpos_ξ₀ : 0 < (Q.eval ξ₀) ^ 2 * sexticHalfLineWeight g b σ ξ₀ := by
    rw [sexticHalfLineWeight_apply]
    exact mul_pos (sq_pos_of_ne_zero hξ₀_ne)
      (mul_pos (Real.rpow_pos_of_pos hξ₀_pos _) (sexticAsymp_pos g b 4 (Real.sqrt ξ₀)))
  have hcont_Icc :
      ContinuousOn (fun ξ : ℝ ↦ (Q.eval ξ) ^ 2 * sexticHalfLineWeight g b σ ξ)
        (Set.Icc (1 : ℝ) 2) := by
    simp only [sexticHalfLineWeight_apply]
    have h1 : ContinuousOn (fun ξ : ℝ ↦ (Q.eval ξ) ^ 2) (Set.Icc (1 : ℝ) 2) :=
      (Q.continuous.pow 2).continuousOn
    have h2 : ContinuousOn (fun ξ : ℝ ↦ ξ ^ ((σ : ℝ) - 1 / 2)) (Set.Icc (1 : ℝ) 2) :=
      continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (by dsimp; linarith [hξ.1])
    have h3 : ContinuousOn (fun ξ : ℝ ↦ sexticAsymp g b 4 (Real.sqrt ξ)) (Set.Icc (1 : ℝ) 2) :=
      (by continuity : Continuous (fun ξ : ℝ ↦ sexticAsymp g b 4 (Real.sqrt ξ))).continuousOn
    exact h1.mul (h2.mul h3)
  have hnonneg_Ioi :
      ∀ ξ ∈ Set.Ioi (0 : ℝ), 0 ≤ (Q.eval ξ) ^ 2 * sexticHalfLineWeight g b σ ξ := by
    intro ξ hξ
    rw [sexticHalfLineWeight_apply]
    exact mul_nonneg (sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hξ).le _)
        (sexticAsymp_pos g b 4 (Real.sqrt ξ)).le)
  have hint_pos :
      0 < ∫ ξ in (1 : ℝ)..2, (Q.eval ξ) ^ 2 * sexticHalfLineWeight g b σ ξ :=
    intervalIntegral.integral_pos one_lt_two hcont_Icc
      (fun ξ hξ ↦ hnonneg_Ioi ξ (lt_trans zero_lt_one hξ.1))
      ⟨ξ₀, Set.Ioo_subset_Icc_self hξ₀_mem, hpos_ξ₀⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hint_pos
  have hmono :
      ∫ ξ in Set.Ioc (1 : ℝ) 2, (Q.eval ξ) ^ 2 * sexticHalfLineWeight g b σ ξ ≤
        ∫ ξ in Set.Ioi (0 : ℝ), (Q.eval ξ) ^ 2 * sexticHalfLineWeight g b σ ξ :=
    MeasureTheory.setIntegral_mono_set hint_Q2
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hnonneg_Ioi)
      (Filter.Eventually.of_forall fun ξ hξ ↦ lt_trans zero_lt_one hξ.1)
  exact lt_of_lt_of_le hint_pos hmono

private lemma integrableOn_pow_mul_sexticHalfLinePsi {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hΨ : IsSexticEigenstate g b m E Ψ) (i : ℕ) :
    IntegrableOn (fun ξ : ℝ ↦ ξ ^ i * sexticHalfLinePsi σ Ψ ξ) (Set.Ioi (0 : ℝ)) := by
  rw [← MeasureTheory.integrableOn_Ioi_comp_rpow_iff'
    (fun ξ : ℝ ↦ ξ ^ i * sexticHalfLinePsi σ Ψ ξ) two_ne_zero]
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (2 * i + σ) * Ψ x) (Set.Ioi (0 : ℝ)) :=
    (integrable_pow_mul hΨ (2 * i + σ)).integrableOn
  refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  have hrpow_half : (x ^ (2 : ℝ)) ^ (((σ : ℝ) - 1) / 2) = x ^ ((σ : ℝ) - 1) := by
    rw [← Real.rpow_mul hx_pos.le]
    congr 1
    ring
  have hmul_x : x * x ^ ((σ : ℝ) - 1) = (x ^ σ : ℝ) := by
    calc
      x * x ^ ((σ : ℝ) - 1)
          = x ^ (1 : ℝ) * x ^ ((σ : ℝ) - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + ((σ : ℝ) - 1)) := (Real.rpow_add hx_pos 1 ((σ : ℝ) - 1)).symm
      _ = x ^ (σ : ℝ) := by ring_nf
      _ = (x ^ σ : ℝ) := Real.rpow_natCast x σ
  simp only [smul_eq_mul, sexticHalfLinePsi_apply]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hrpow_half, Real.rpow_two x,
    Real.sqrt_sq hx_pos.le, ← pow_mul]
  calc
    x ^ (2 * i + σ) * Ψ x
        = x ^ (2 * i) * (x * x ^ ((σ : ℝ) - 1)) * Ψ x := by rw [pow_add, hmul_x]
    _ = x * (x ^ (2 * i) * (x ^ ((σ : ℝ) - 1) * Ψ x)) := by ring

/-- **OPPQ-$\Psi$ projection coefficient expansion (`Eq. (31)`)**: for any parity-`σ` sextic
eigenstate `Ψ` (`0 < g`, `σ ∈ {0, 1}`), the `j`-th orthogonal projection coefficient with respect to
the `sexticHalfLineWeight g b σ` orthonormal basis satisfies all three representations of `Eq. (31)`
(specifically applied for `j ≤ n_star` to reconstruct QES wavefunctions). -/
theorem sextic_psi_orthoProjCoeff_eq {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    {Ξ : ℕ → ℕ → ℝ} {j : ℕ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (hσ : σ = 0 ∨ σ = 1)
    (hparity : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ * Ψ x)
    (hΞ : ∀ i ≤ j,
      Ξ j i = (Polynomial.orthonormalPoly
        (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight g b σ))
        (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight g b σ))
        j).coeff i) :
    let P := Polynomial.orthonormalPoly
      (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight g b σ))
      (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight g b σ))
    Polynomial.orthoProjCoeff (Set.Ioi (0 : ℝ)) P (sexticHalfLinePsi σ Ψ) j =
        ∫ x : ℝ, x ^ σ * (P j).eval (x ^ 2) * Ψ x ∧
      Polynomial.orthoProjCoeff (Set.Ioi (0 : ℝ)) P (sexticHalfLinePsi σ Ψ) j =
        ∑ i ∈ Finset.range (j + 1), Ξ j i * parityMoment Ψ σ i ∧
      Polynomial.orthoProjCoeff (Set.Ioi (0 : ℝ)) P (sexticHalfLinePsi σ Ψ) j =
        ∑ i ∈ Finset.range (j + 1), Ξ j i *
          ∑ ℓ ∈ Finset.range 3, sexticPsiMomentKernel g b m E σ i ℓ * parityMoment Ψ σ ℓ := by
  intro P
  have hO := (sexticHalfLineWeight_orthogonal (b := b) hg hσ).isOrthonormalOn_orthonormalPoly
  have hdeg : (P j).natDegree ≤ j := (hO.natDegree j).le
  have hsum_deg :
      Polynomial.orthoProjCoeff (Set.Ioi (0 : ℝ)) P (sexticHalfLinePsi σ Ψ) j =
        ∑ i ∈ Finset.range ((P j).natDegree + 1), (P j).coeff i * parityMoment Ψ σ i := by
    rw [Polynomial.orthoProjCoeff_eq_sum_coeff_mul_integral
      (fun i _ ↦ integrableOn_pow_mul_sexticHalfLinePsi hΨ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← parityMoment_eq_halfLine_integral hΨ hσ hparity i]
  have hfull :
      ∫ x : ℝ, x ^ σ * (P j).eval (x ^ 2) * Ψ x =
        ∑ i ∈ Finset.range ((P j).natDegree + 1), (P j).coeff i * parityMoment Ψ σ i := by
    have hfun : (fun x : ℝ ↦ x ^ σ * (P j).eval (x ^ 2) * Ψ x) =
        fun x : ℝ ↦ ∑ i ∈ Finset.range ((P j).natDegree + 1),
          (P j).coeff i * (x ^ (2 * i + σ) * Ψ x) := by
      ext x
      rw [(P j).eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦
      (integrable_pow_mul hΨ (2 * i + σ)).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, parityMoment_apply, fullMoment_apply]
  have h1 :
      Polynomial.orthoProjCoeff (Set.Ioi (0 : ℝ)) P (sexticHalfLinePsi σ Ψ) j =
        ∫ x : ℝ, x ^ σ * (P j).eval (x ^ 2) * Ψ x := hsum_deg.trans hfull.symm
  have h2 :
      Polynomial.orthoProjCoeff (Set.Ioi (0 : ℝ)) P (sexticHalfLinePsi σ Ψ) j =
        ∑ i ∈ Finset.range (j + 1), Ξ j i * parityMoment Ψ σ i := by
    rw [hsum_deg]
    have hsub :
        ∑ i ∈ Finset.range ((P j).natDegree + 1), (P j).coeff i * parityMoment Ψ σ i =
          ∑ i ∈ Finset.range (j + 1), (P j).coeff i * parityMoment Ψ σ i := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun i _ hi_not ↦ ?_
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Finset.mem_range, not_lt] at hi_not; omega), zero_mul]
    rw [hsub]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hΞ i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  have h3 :
      Polynomial.orthoProjCoeff (Set.Ioi (0 : ℝ)) P (sexticHalfLinePsi σ Ψ) j =
        ∑ i ∈ Finset.range (j + 1), Ξ j i *
          ∑ ℓ ∈ Finset.range 3, sexticPsiMomentKernel g b m E σ i ℓ * parityMoment Ψ σ ℓ := by
    rw [h2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sextic_parityMoment_eq_sum_kernel hg hΨ hσ i]
  exact ⟨h1, h2, h3⟩

/-- **Exact OPPQ-$\Psi$ QES quantization theorem**: if `Ψ` is a sextic eigenstate of parity
`σ ∈ {0, 1}` with QES polynomial factor `P_d` (`P_d = 0 ∨ P_d.natDegree ≤ n_star`) and nonzero
seed moments `(u_σ(0), u_σ(1), u_σ(2)) ≠ (0, 0, 0)`, then the `3 × 3` OPPQ determinant
`Polynomial.oppqDet Ξ (sexticPsiMomentKernel g b m E σ) N 2` vanishes for every `N ≥ n_star + 1`.
-/
theorem sextic_psi_qes_oppq_quantization {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ n_star : ℕ}
    {P_d : ℝ[X]} {Ξ : ℕ → ℕ → ℝ}
    (hΨ : IsSexticEigenstate g b m E Ψ) (hg : 0 < g) (hσ : σ = 0 ∨ σ = 1)
    (hQES : ∀ x : ℝ, Ψ x = x ^ σ * P_d.eval (x ^ 2) * sexticAsymp g b 4 x)
    (hdeg : P_d = 0 ∨ P_d.natDegree ≤ n_star)
    (hΞ : ∀ j i, i ≤ j →
      Ξ j i = (Polynomial.orthonormalPoly
        (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight g b σ))
        (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight g b σ))
        j).coeff i)
    (hμ : (parityMoment Ψ σ 0, parityMoment Ψ σ 1, parityMoment Ψ σ 2) ≠ (0, 0, 0)) :
    ∀ N : ℕ, n_star + 1 ≤ N →
      Polynomial.oppqDet Ξ (sexticPsiMomentKernel g b m E σ) N 2 = 0 := by
  have hO := (sexticHalfLineWeight_orthogonal (b := b) hg hσ).isOrthonormalOn_orthonormalPoly
  have hparity : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ * Ψ x := by
    intro x
    rw [hQES (-x), hQES x, neg_pow, neg_sq, sexticAsymp_even]
    ring
  have hhalf_eq :
      ∀ ξ ∈ Set.Ioi (0 : ℝ),
        sexticHalfLinePsi σ Ψ ξ = P_d.eval ξ * sexticHalfLineWeight g b σ ξ := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := Set.mem_Ioi.mp hξ
    rw [sexticHalfLinePsi_apply, hQES (Real.sqrt ξ), Real.sq_sqrt hξ_pos.le,
      sexticHalfLineWeight_apply]
    have hrpow_sqrt : (Real.sqrt ξ) ^ σ = ξ ^ ((σ : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ σ, ← Real.rpow_mul hξ_pos.le]
      congr 1
      ring
    have hrpow_mul : ξ ^ (((σ : ℝ) - 1) / 2) * ξ ^ ((σ : ℝ) / 2) = ξ ^ ((σ : ℝ) - 1 / 2) := by
      rw [← Real.rpow_add hξ_pos]
      congr 1
      ring
    calc
      ξ ^ (((σ : ℝ) - 1) / 2) *
          ((Real.sqrt ξ) ^ σ * P_d.eval ξ * sexticAsymp g b 4 (Real.sqrt ξ))
          = P_d.eval ξ * ((ξ ^ (((σ : ℝ) - 1) / 2) * (Real.sqrt ξ) ^ σ) *
              sexticAsymp g b 4 (Real.sqrt ξ)) := by ring
      _ = P_d.eval ξ * (ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 4 (Real.sqrt ξ)) := by
          rw [hrpow_sqrt, hrpow_mul]
  have hseed : ∃ ℓ ≤ 2, parityMoment Ψ σ ℓ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hμ
    ext
    · exact h_all 0 (by decide)
    · exact h_all 1 (by decide)
    · exact h_all 2 (by decide)
  refine hO.qes_oppqDet_eq_zero_of_le (Ψ := sexticHalfLinePsi σ Ψ) (Q := P_d) (d := n_star)
    (Ξ := Ξ) (M := sexticPsiMomentKernel g b m E σ) (μ₀ := parityMoment Ψ σ) (m_s := 2)
    hhalf_eq hdeg hΞ hseed fun i ↦ ?_
  refine ⟨integrableOn_pow_mul_sexticHalfLinePsi hΨ i, ?_⟩
  rw [← parityMoment_eq_halfLine_integral hΨ hσ hparity i]
  exact sextic_parityMoment_eq_sum_kernel hg hΨ hσ i

/-- Concrete QES ground-state witness: for `(g, b, m) = (1, 0, -3)` and `(n_star, σ) = (0, 0)`,
the even ground state `Ψ(x) = sexticAsymp 1 0 4 x = Real.exp (-x ^ 4 / 4)` satisfies
`IsSexticQesParams 1 0 (-3) 0 0` and `IsSexticEigenstate 1 0 (-3) 0 Ψ`, has nonzero seed moment
vector, and annihilates the `3 × 3` OPPQ-$\Psi$ determinant for all `N ≥ 1`. -/
theorem sextic_psi_qes_ground_state_witness :
    let Ψ : ℝ → ℝ := fun x ↦ sexticAsymp 1 0 4 x
    let Ξ : ℕ → ℕ → ℝ := fun j i ↦
      (Polynomial.orthonormalPoly
        (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight 1 0 0))
        (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight 1 0 0)) j).coeff i
    IsSexticQesParams 1 0 (-3) 0 0 ∧
      IsSexticEigenstate 1 0 (-3) 0 Ψ ∧
      (parityMoment Ψ 0 0, parityMoment Ψ 0 1, parityMoment Ψ 0 2) ≠ (0, 0, 0) ∧
      ∀ N : ℕ, 1 ≤ N → Polynomial.oppqDet Ξ (sexticPsiMomentKernel 1 0 (-3) 0 0) N 2 = 0 := by
  intro Ψ Ξ
  have hqes : IsSexticQesParams 1 0 (-3) 0 0 := by
    rw [isSexticQesParams_iff]
    norm_num
  have hΨ_eq : Ψ = fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 4) := by
    ext x
    simp only [Ψ, sexticAsymp_apply, Real.sqrt_one]
    ring_nf
  have hcd : ContDiff ℝ 2 Ψ := by
    rw [hΨ_eq]
    have hid : ContDiff ℝ 2 (fun x : ℝ ↦ x) := contDiff_id
    exact (contDiff_const.mul (hid.pow 4)).exp
  have hderiv1 : ∀ x : ℝ, deriv Ψ x = -x ^ 3 * Ψ x := by
    intro x
    have harg : HasDerivAt (fun t : ℝ ↦ -(1 / 4 : ℝ) * t ^ 4) (-x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).const_mul (-(1 / 4 : ℝ)) using 1
      ring
    have hd : HasDerivAt Ψ (-x ^ 3 * Ψ x) x := by
      rw [hΨ_eq]
      simpa [mul_comm] using harg.exp
    exact hd.deriv
  have hsch : ∀ x : ℝ, -deriv (deriv Ψ) x + sexticPotential 1 0 (-3) x * Ψ x = 0 * Ψ x := by
    intro x
    have hfun : deriv Ψ = fun t : ℝ ↦ -t ^ 3 * Ψ t := funext hderiv1
    have hΨ'_diff : HasDerivAt (fun t : ℝ ↦ -t ^ 3 * Ψ t)
        ((-3 * x ^ 2) * Ψ x + (-x ^ 3) * (-x ^ 3 * Ψ x)) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ -t ^ 3) (-3 * x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).neg using 1
        ring
      have hψ : HasDerivAt Ψ (-x ^ 3 * Ψ x) x := by
        rw [← hderiv1 x]
        exact (hcd.differentiable (by decide) x).hasDerivAt
      exact hp.mul hψ
    rw [hfun, hΨ'_diff.deriv, sexticPotential_apply]
    ring
  obtain ⟨C, hC, κ, hκ, hbound⟩ :=
    sexticAsymp_pointwise_bound zero_lt_one (by norm_num : (0 : ℝ) < 4) 0
  have hdecay : ∃ C' > 0, ∃ a' > 0, ∀ x : ℝ,
      |Ψ x| ≤ C' * Real.exp (-a' * |x|) ∧ |deriv Ψ x| ≤ C' * Real.exp (-a' * |x|) := by
    have hκ2 : 0 < κ / 2 := by linarith
    let M₃ : ℝ := (3 / (κ / 2) : ℝ) ^ 3
    let C' : ℝ := C * (1 + M₃)
    have hM₃_nonneg : 0 ≤ M₃ := by positivity
    have hC' : 0 < C' := by positivity
    have hCC' : C ≤ C' := by
      dsimp [C']
      nlinarith
    have hCM₃ : C * M₃ ≤ C' := by
      dsimp [C']
      nlinarith
    refine ⟨C', hC', κ / 2, hκ2, fun x ↦ ?_⟩
    have hΨ_pos : 0 < Ψ x := sexticAsymp_pos 1 0 4 x
    have h1 : |Ψ x| ≤ C * Real.exp (-κ * |x|) := by
      rw [abs_of_pos hΨ_pos]
      exact hbound x
    have hexp_le : Real.exp (-κ * |x|) ≤ Real.exp (-(κ / 2) * |x|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x])
    refine ⟨?_, ?_⟩
    · calc
        |Ψ x| ≤ C * Real.exp (-κ * |x|) := h1
        _ ≤ C * Real.exp (-(κ / 2) * |x|) := mul_le_mul_of_nonneg_left hexp_le hC.le
        _ ≤ C' * Real.exp (-(κ / 2) * |x|) :=
            mul_le_mul_of_nonneg_right hCC' (Real.exp_pos _).le
    · rw [hderiv1 x, abs_mul, abs_neg, abs_pow, abs_of_pos hΨ_pos]
      have hpow_le : |x| ^ 3 * Real.exp (-(κ / 2) * |x|) ≤ M₃ :=
        pow_mul_exp_neg_le 3 hκ2 (abs_nonneg x)
      calc
        |x| ^ 3 * Ψ x
            ≤ |x| ^ 3 * (C * Real.exp (-κ * |x|)) :=
                mul_le_mul_of_nonneg_left (hbound x) (pow_nonneg (abs_nonneg x) 3)
        _ = C * (|x| ^ 3 * Real.exp (-(κ / 2) * |x|)) * Real.exp (-(κ / 2) * |x|) := by
              have hexp : Real.exp (-κ * |x|) =
                  Real.exp (-(κ / 2) * |x|) * Real.exp (-(κ / 2) * |x|) := by
                rw [← Real.exp_add]
                ring_nf
              rw [hexp]
              ring
        _ ≤ C * M₃ * Real.exp (-(κ / 2) * |x|) := by
              gcongr
        _ ≤ C' * Real.exp (-(κ / 2) * |x|) :=
              mul_le_mul_of_nonneg_right hCM₃ (Real.exp_pos _).le
  have heig : IsSexticEigenstate 1 0 (-3) 0 Ψ := ⟨hcd, hsch, hdecay⟩
  have hparity : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ 0 * Ψ x := by
    intro x
    simp [Ψ]
    ring_nf
  have hO := sexticHalfLineWeight_orthogonal (b := (0 : ℝ)) zero_lt_one (Or.inl rfl)
  have hnorm0 : 0 < parityMoment Ψ 0 0 := by
    rw [parityMoment_eq_halfLine_integral heig (Or.inl rfl) hparity 0]
    have hpos := hO.normSq_pos 0
    rw [Polynomial.gramSchmidtNormSq_eq, Polynomial.gramSchmidtMonicPoly_zero] at hpos
    refine lt_of_lt_of_eq hpos (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_)
    simp only [Polynomial.eval_one, one_pow, one_mul, pow_zero, sexticHalfLinePsi_apply,
      sexticHalfLineWeight_apply, CharP.cast_eq_zero, Ψ]
    congr 2
    ring
  have hseed : (parityMoment Ψ 0 0, parityMoment Ψ 0 1, parityMoment Ψ 0 2) ≠ (0, 0, 0) := by
    intro h0
    have hfst : parityMoment Ψ 0 0 = 0 := congrArg Prod.fst h0
    linarith
  refine ⟨hqes, heig, hseed, ?_⟩
  exact sextic_psi_qes_oppq_quantization (P_d := (1 : ℝ[X])) (n_star := 0)
    heig zero_lt_one (Or.inl rfl) (fun x ↦ by simp [Ψ])
    (Or.inr (by simp)) (fun _ _ _ ↦ rfl) hseed

end Papers.arxiv_1402_5868

end
