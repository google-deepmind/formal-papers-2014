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

public import PaperLib.Analysis.Calculus.IteratedAntiderivative
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Papers.arxiv_1402_5868.SexticPsi

import Papers.arxiv_1402_5868.OppqGeneral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Bessis Representation and Bender--Dunne Energy Polynomials

Formalization under standard Lean axioms of the $m_s = 0$ Bessis representation,
Bender--Dunne energy polynomials, and non-QES antiderivative parity properties for the sextic
anharmonic oscillator potential $V(x) = g x^6 + b x^4 + m x^2$:

1. **Bessis representation and moment recurrences**: the Bessis wave function `bessisPhi`,
   regularity `bessisPhi_contDiff`, integrability `integrable_pow_mul_bessisPhi` and
   `integrable_pow_mul_deriv_bessisPhi`, ODE `bessisPhi_ode`, full-line moments `bessisMoment`
   and `bessis_nu_moment_equation`, parity moments `bessisParityMoment`, half-line functions
   `bessisHalfLinePhi` and `bessisParityMoment_eq_halfLine_integral`, and parity recurrences
   `bessis_even_moment_equation`, `bessis_odd_moment_equation`, `bessis_parity_moment_equation`.
2. **Bender--Dunne energy polynomials and three-term recurrences**: coefficients `bessisC1`,
   `bessisC0`, `bessisCm1`, uniqueness `bessisC1_eq_zero_iff_of_qes`, polynomials
   `bessisLambdaPoly` and `bessisEnergyPoly`, QES dichotomy `bessisParityMoment_qes_root_of_ne_zero`
   and `bessisParityMoment_vanish_of_zero_seed`, recurrence
   `bessisEnergyPoly_three_term_recurrence`, and monic polynomials `bessisMonicScale`,
   `bessisMonicAlpha`, `bessisMonicBeta`, `bessisMonicGamma`, `bessisMonicPoly`,
   `bessisMonicPoly_three_term_recurrence`, and `bessisMonicGamma_qes_breakdown`.
3. **QES root proofs and non-QES antiderivative parity**: the EMM proof
   `emm_nonvanishing_seed_of_nodes` and OPPQ-QES proof `oppq_nonvanishing_seed_of_qes_form`
   showing all $n_* + 1$ QES states satisfy $P_{\sigma_*}^{(n_* + 1)}(E) = 0$, together with
   `non_qes_bessisPhi_even_antiderivative` and
   `not_exists_odd_antiderivative_of_non_qes_odd_state`.

## Main declarations

* `Papers.arxiv_1402_5868.bessisPhi`, `bessisPhi_def`, `bessisPhi_apply`, `bessisPhi_neg`,
  `bessisPhi_parity`, `bessisPhi_contDiff`, `integrable_pow_mul_bessisPhi`,
  `integrable_pow_mul_deriv_bessisPhi`, `bessisPhi_ode`.
* `Papers.arxiv_1402_5868.bessisMoment`, `bessisMoment_def`, `bessisMoment_apply`,
  `bessis_nu_moment_equation`, `bessisParityMoment`, `bessisParityMoment_def`,
  `bessisParityMoment_apply`, `bessisHalfLinePhi`, `bessisHalfLinePhi_def`,
  `bessisHalfLinePhi_apply`, `bessisParityMoment_eq_halfLine_integral`,
  `bessis_even_moment_equation`, `bessis_odd_moment_equation`, `bessis_parity_moment_equation`.
* `Papers.arxiv_1402_5868.bessisC1`, `bessisC0`, `bessisCm1`, `bessisC1_eq_zero_iff_of_qes`,
  `bessisLambdaPoly`, `bessisEnergyPoly`, `bessisEnergyPoly_natDegree`,
  `bessisParityMoment_eq_eval_lambda`, `bessisParityMoment_qes_root_of_ne_zero`,
  `bessisParityMoment_vanish_of_zero_seed`, `bessisEnergyPoly_three_term_recurrence`.
* `Papers.arxiv_1402_5868.bessisMonicScale`, `bessisMonicAlpha`, `bessisMonicBeta`,
  `bessisMonicGamma`, `bessisMonicPoly`, `bessisMonicPoly_monic`, `bessisMonicPoly_natDegree`,
  `bessisMonicPoly_three_term_recurrence`, `bessisMonicGamma_qes_breakdown`.
* `Papers.arxiv_1402_5868.emm_nonvanishing_seed_of_nodes`,
  `Papers.arxiv_1402_5868.oppq_nonvanishing_seed_of_qes_form`,
  `Papers.arxiv_1402_5868.non_qes_bessisPhi_even_antiderivative`,
  `Papers.arxiv_1402_5868.not_exists_odd_antiderivative_of_non_qes_odd_state`.

## Source correspondence

Sections 4.1, 4.2, and 4.3, Eqs. (33)--(47) of `arXiv:1402.5868v1`:
* Section 4.1, Eq. (33): `bessisPhi`. Eq. (34): `bessisPhi_ode`. Eq. (35): `bessisMoment`,
  `bessis_nu_moment_equation`.
* Section 4.1, Eqs. (36)--(39): `bessisParityMoment`, `bessisHalfLinePhi`,
  `bessisParityMoment_eq_halfLine_integral`, `bessis_even_moment_equation`,
  `bessis_odd_moment_equation`, `bessis_parity_moment_equation`.
* Section 4.1, Eqs. (40)--(43): `bessisLambdaPoly`, `bessisEnergyPoly`,
  `bessisParityMoment_eq_eval_lambda`, `bessisParityMoment_qes_root_of_ne_zero`,
  `bessisParityMoment_vanish_of_zero_seed`.
* Section 4.3, Eqs. (44)--(47): `bessisC1`, `bessisC0`, `bessisCm1`, `bessisC1_eq_zero_iff_of_qes`,
  `bessisEnergyPoly_three_term_recurrence`, `bessisMonicScale`, `bessisMonicAlpha`,
  `bessisMonicBeta`, `bessisMonicGamma`, `bessisMonicPoly`,
  `bessisMonicPoly_three_term_recurrence`, `bessisMonicGamma_qes_breakdown`.
* Section 4.2: `emm_nonvanishing_seed_of_nodes`, `oppq_nonvanishing_seed_of_qes_form`,
  `non_qes_bessisPhi_even_antiderivative`, `not_exists_odd_antiderivative_of_non_qes_odd_state`.

## Formalization notes

In Section 4.2 (`main.tex` lines 610--615), the source text states that for a non-QES state of
parity $\sigma_*$,
$\Phi_{\sigma_*}^{(\mathrm{non\text{-}QES})}(x) = \partial_x^{2n_*+2+\sigma_*} \Upsilon(x)$
where $\Upsilon$ has the same parity as $\Phi_{\sigma_*}^{(\mathrm{non\text{-}QES})}$. When
$\sigma_* = 1$ (odd parity), the differentiation order $2n_* + 3$ is odd and reverses parity:
`non_qes_bessisPhi_even_antiderivative` constructs an even exponentially decaying
$C^{2n_*+2+\sigma_*}$ antiderivative $\Upsilon$, and
`not_exists_odd_antiderivative_of_non_qes_odd_state` proves that no odd $C^{2n_*+3}$
antiderivative can exist for a nontrivial odd eigenstate.
-/

public section

open Finset Filter MeasureTheory Real
open scoped ContDiff Matrix Polynomial Topology

namespace Papers.arxiv_1402_5868

private lemma sexticAsymp_le_const {g s : ℝ} (hg : 0 < g) (hs : 0 < s) (b : ℝ) :
    ∃ C > 0, ∀ x : ℝ, sexticAsymp g b s x ≤ C := by
  let c : ℝ := b / g
  refine ⟨Real.exp ((Real.sqrt g / s) * (c ^ 2 / 4)), Real.exp_pos _, fun x ↦ ?_⟩
  rw [sexticAsymp_apply]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (x ^ 2 + c / 2) ^ 2 := sq_nonneg _
  have hpoly : -(c ^ 2 / 4) ≤ x ^ 4 + c * x ^ 2 := by nlinarith
  have hrate : 0 < Real.sqrt g / s := by positivity
  nlinarith

/-! ### 1. Bessis Representation, Differential Equation & Moment Recurrences -/

/-- The Bessis-transformed wave function `Φ(x) = sexticAsymp g b 4 x * Ψ x`. -/
@[expose]
noncomputable def bessisPhi (g b : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) : ℝ := sexticAsymp g b 4 x * Ψ x

/-- Definitional unfolding of `bessisPhi`. -/
theorem bessisPhi_def (g b : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    bessisPhi g b Ψ x = sexticAsymp g b 4 x * Ψ x := rfl

/-- Application formula for `bessisPhi`. -/
@[simp, grind =]
theorem bessisPhi_apply (g b : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    bessisPhi g b Ψ x = sexticAsymp g b 4 x * Ψ x := rfl

/-- Spatial reflection formula `bessisPhi g b Ψ (-x) = sexticAsymp g b 4 x * Ψ (-x)`. -/
theorem bessisPhi_neg (g b : ℝ) (Ψ : ℝ → ℝ) (x : ℝ) :
    bessisPhi g b Ψ (-x) = sexticAsymp g b 4 x * Ψ (-x) := by
  rw [bessisPhi_apply, sexticAsymp_even]

/-- Parity preservation of `bessisPhi`: if `Ψ (-x) = (-1) ^ σ * Ψ x`, then
`bessisPhi g b Ψ (-x) = (-1) ^ σ * bessisPhi g b Ψ x`. -/
theorem bessisPhi_parity {g b : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hpar : ∀ y : ℝ, Ψ (-y) = (-1 : ℝ) ^ σ * Ψ y) (x : ℝ) :
    bessisPhi g b Ψ (-x) = (-1 : ℝ) ^ σ * bessisPhi g b Ψ x := by
  rw [bessisPhi_neg, hpar x, bessisPhi_apply]; ring

private lemma contDiff_sexticAsymp (g b s : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (sexticAsymp g b s) := by
  have hfn : sexticAsymp g b s =
      fun x : ℝ ↦ Real.exp (-(Real.sqrt g / s) * (x ^ 4 + (b / g) * x ^ 2)) :=
    funext (sexticAsymp_apply g b s)
  rw [hfn]
  exact (contDiff_const.mul ((contDiff_id.pow 4).add (contDiff_const.mul (contDiff_id.pow 2)))).exp

/-- Smoothness preservation: if `Ψ` is `C^n`, then `bessisPhi g b Ψ` is `C^n`. -/
theorem bessisPhi_contDiff (g b : ℝ) {Ψ : ℝ → ℝ} {n : ℕ∞ω} (hΨ : ContDiff ℝ n Ψ) :
    ContDiff ℝ n (bessisPhi g b Ψ) :=
  (contDiff_sexticAsymp g b 4 n).mul hΨ

private lemma hasDerivAt_sexticAsymp (g b s x : ℝ) :
    HasDerivAt (sexticAsymp g b s)
      (-(Real.sqrt g / s) * (4 * x ^ 3 + (b / g) * (2 * x)) * sexticAsymp g b s x) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ -(Real.sqrt g / s) * (t ^ 4 + (b / g) * t ^ 2))
      (-(Real.sqrt g / s) * (4 * x ^ 3 + (b / g) * (2 * x))) x := by
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
    have h2 : HasDerivAt (fun t : ℝ ↦ (b / g) * t ^ 2) ((b / g) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (b / g)
    exact (h4.add h2).const_mul (-(Real.sqrt g / s))
  have hfn : sexticAsymp g b s =
      fun t : ℝ ↦ Real.exp (-(Real.sqrt g / s) * (t ^ 4 + (b / g) * t ^ 2)) :=
    funext (sexticAsymp_apply g b s)
  rw [hfn]; convert harg.exp using 1; ring

private lemma bessisPhi_exp_decay {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) :
    ∃ C > 0, ∃ a > 0, ∀ x : ℝ, |bessisPhi g b Ψ x| ≤ C * Real.exp (-a * |x|) := by
  obtain ⟨_, _, C₀, hC₀, a₀, ha₀, hdec⟩ := hΨ
  obtain ⟨C_A, hC_A_pos, hC_A⟩ := sexticAsymp_le_const hg (by norm_num : (0 : ℝ) < 4) b
  refine ⟨C_A * C₀, mul_pos hC_A_pos hC₀, a₀, ha₀, fun x ↦ ?_⟩
  rw [bessisPhi_apply, abs_mul, abs_of_pos (sexticAsymp_pos g b 4 x), mul_assoc]
  exact mul_le_mul (hC_A x) (hdec x).1 (abs_nonneg _) hC_A_pos.le

/-- Every polynomial moment `x ^ p * bessisPhi g b Ψ x` is Lebesgue integrable on `ℝ` for
`0 < g` and `IsSexticEigenstate g b m E Ψ`. -/
theorem integrable_pow_mul_bessisPhi {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * bessisPhi g b Ψ x) := by
  obtain ⟨C_A, hC_A_pos, hC_A⟩ := sexticAsymp_le_const hg (by norm_num : (0 : ℝ) < 4) b
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ p * bessisPhi g b Ψ x) :=
    ((continuous_pow p).mul (bessisPhi_contDiff g b hΨ.1).continuous).aestronglyMeasurable
  refine ((integrable_pow_mul hΨ p).norm.const_mul C_A).mono' hmeas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, bessisPhi_apply,
    show x ^ p * (sexticAsymp g b 4 x * Ψ x) = sexticAsymp g b 4 x * (x ^ p * Ψ x) by ring,
    abs_mul, abs_of_pos (sexticAsymp_pos g b 4 x), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC_A x) (abs_nonneg _)

/-- Every polynomial moment `x ^ p * deriv (bessisPhi g b Ψ) x` is Lebesgue integrable on `ℝ`
for `0 < g` and `IsSexticEigenstate g b m E Ψ`. -/
theorem integrable_pow_mul_deriv_bessisPhi {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * deriv (bessisPhi g b Ψ) x) := by
  obtain ⟨C_A, hC_A_pos, hC_A⟩ := sexticAsymp_le_const hg (by norm_num : (0 : ℝ) < 4) b
  have h2 : (2 : ℕ∞ω) = 1 + 1 := by decide
  have hcont : Continuous (deriv (bessisPhi g b Ψ)) :=
    (contDiff_succ_iff_deriv.mp (h2 ▸ bessisPhi_contDiff g b hΨ.1)).2.2.continuous
  have hΨ_diff : Differentiable ℝ Ψ := hΨ.1.differentiable (by decide)
  let c₁ : ℝ := |Real.sqrt g * b / (2 * g)|
  let dom : ℝ → ℝ := fun x ↦
    C_A * (Real.sqrt g * ‖x ^ (p + 3) * Ψ x‖ + c₁ * ‖x ^ (p + 1) * Ψ x‖ + ‖x ^ p * deriv Ψ x‖)
  have hdom : Integrable dom :=
    (((integrable_pow_mul hΨ (p + 3)).norm.const_mul (Real.sqrt g)).add
      ((integrable_pow_mul hΨ (p + 1)).norm.const_mul c₁)).add
      (integrable_pow_mul_deriv hΨ p).norm |>.const_mul C_A
  refine hdom.mono' ((continuous_pow p).mul hcont).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hderiv_eq : deriv (bessisPhi g b Ψ) x = sexticAsymp g b 4 x *
      ((-Real.sqrt g * x ^ 3 - (Real.sqrt g * b / (2 * g)) * x) * Ψ x + deriv Ψ x) := by
    have hd := ((hasDerivAt_sexticAsymp g b 4 x).mul (hΨ_diff x).hasDerivAt).deriv
    change deriv (bessisPhi g b Ψ) x = _ at hd
    rw [hd]; ring
  have hexpr : x ^ p * deriv (bessisPhi g b Ψ) x = sexticAsymp g b 4 x *
      ((-Real.sqrt g * (x ^ (p + 3) * Ψ x) - (Real.sqrt g * b / (2 * g)) * (x ^ (p + 1) * Ψ x)) +
        (x ^ p * deriv Ψ x)) := by
    rw [hderiv_eq]; ring
  rw [Real.norm_eq_abs, hexpr, abs_mul, abs_of_pos (sexticAsymp_pos g b 4 x)]
  have htr : |(-Real.sqrt g * (x ^ (p + 3) * Ψ x) -
      (Real.sqrt g * b / (2 * g)) * (x ^ (p + 1) * Ψ x)) + (x ^ p * deriv Ψ x)| ≤
      Real.sqrt g * ‖x ^ (p + 3) * Ψ x‖ + c₁ * ‖x ^ (p + 1) * Ψ x‖ + ‖x ^ p * deriv Ψ x‖ := by
    have ha1 := abs_add_le
      (-Real.sqrt g * (x ^ (p + 3) * Ψ x) - (Real.sqrt g * b / (2 * g)) * (x ^ (p + 1) * Ψ x))
      (x ^ p * deriv Ψ x)
    have ha2 := abs_sub (-Real.sqrt g * (x ^ (p + 3) * Ψ x))
      ((Real.sqrt g * b / (2 * g)) * (x ^ (p + 1) * Ψ x))
    have h1 : |-Real.sqrt g * (x ^ (p + 3) * Ψ x)| = Real.sqrt g * |x ^ (p + 3) * Ψ x| := by
      rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg g)]
    have h2 : |(Real.sqrt g * b / (2 * g)) * (x ^ (p + 1) * Ψ x)| = c₁ * |x ^ (p + 1) * Ψ x| := by
      rw [abs_mul]
    simp only [Real.norm_eq_abs]; linarith
  exact mul_le_mul (hC_A x) htr (abs_nonneg _) hC_A_pos.le

/-- Second-order differential equation satisfied by `Φ = bessisPhi g b Ψ` when `0 < g` and
`IsSexticEigenstate g b m E Ψ`:
`-Φ''(x) - ((b / √g) * x + 2 * √g * x ^ 3) * Φ'(x) +`
`((m - 3 * √g - b ^ 2 / (4 * g)) * x ^ 2 - (E + b / (2 * √g))) * Φ(x) = 0`. -/
theorem bessisPhi_ode {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (x : ℝ) :
    let Φ : ℝ → ℝ := bessisPhi g b Ψ;
    -deriv (deriv Φ) x - ((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) * deriv Φ x +
      ((m - 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 - (E + b / (2 * Real.sqrt g))) * Φ x =
      0 := by
  intro Φ
  have h2 : (2 : ℕ∞ω) = 1 + 1 := by decide
  have hΨ_diff : Differentiable ℝ Ψ := hΨ.1.differentiable (by decide)
  have hΨ'_diff : Differentiable ℝ (deriv Ψ) :=
    (contDiff_succ_iff_deriv.mp (h2 ▸ hΨ.1)).2.2.differentiable (by decide)
  let A : ℝ → ℝ := sexticAsymp g b 4
  let w : ℝ → ℝ := fun y ↦ (b / Real.sqrt g) * y + 2 * Real.sqrt g * y ^ 3
  have hsqrt_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hA_deriv : ∀ y : ℝ, HasDerivAt A (-(1 / 2 : ℝ) * w y * A y) y := fun y ↦ by
    convert hasDerivAt_sexticAsymp g b 4 y using 1
    change -(1 / 2 : ℝ) * w y * sexticAsymp g b 4 y =
      -(Real.sqrt g / 4) * (4 * y ^ 3 + (b / g) * (2 * y)) * sexticAsymp g b 4 y
    dsimp [w]; field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hg.le]; ring
  have hΦ_deriv1 : ∀ y : ℝ,
      HasDerivAt Φ ((-(1 / 2 : ℝ) * w y * Ψ y + deriv Ψ y) * A y) y := fun y ↦ by
    have hAΨ : (fun z ↦ A z * Ψ z) = Φ := rfl
    rw [← hAΨ]; convert (hA_deriv y).fun_mul (hΨ_diff y).hasDerivAt using 1; ring
  have hΦ'_fun : deriv Φ = fun y ↦ (-(1 / 2 : ℝ) * w y * Ψ y + deriv Ψ y) * A y :=
    funext fun y ↦ (hΦ_deriv1 y).deriv
  have hw_deriv : HasDerivAt w (b / Real.sqrt g + 6 * Real.sqrt g * x ^ 2) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (b / Real.sqrt g) * y) (b / Real.sqrt g) x := by
      simpa using (hasDerivAt_id' x).const_mul (b / Real.sqrt g)
    have h2' : HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt g * y ^ 3) (6 * Real.sqrt g * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (2 * Real.sqrt g) using 1; ring
    exact h1.add h2'
  have hfac_deriv : HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * w y * Ψ y + deriv Ψ y)
      (-(1 / 2 : ℝ) * (b / Real.sqrt g + 6 * Real.sqrt g * x ^ 2) * Ψ x -
        (1 / 2 : ℝ) * w x * deriv Ψ x + deriv (deriv Ψ) x) x := by
    convert ((hw_deriv.const_mul (-(1 / 2 : ℝ))).fun_mul (hΨ_diff x).hasDerivAt).add
      (hΨ'_diff x).hasDerivAt using 1; ring
  have hΦ_deriv2 : deriv (deriv Φ) x = (deriv (deriv Ψ) x - w x * deriv Ψ x +
      ((1 / 4 : ℝ) * (w x) ^ 2 - (1 / 2 : ℝ) * (b / Real.sqrt g + 6 * Real.sqrt g * x ^ 2)) *
        Ψ x) * A x := by
    rw [hΦ'_fun, (hfac_deriv.fun_mul (hA_deriv x)).deriv]; ring
  have hsch_x : deriv (deriv Ψ) x = (g * x ^ 6 + b * x ^ 4 + m * x ^ 2 - E) * Ψ x := by
    have hx := hΨ.2.1 x; simp only [sexticPotential_apply] at hx; linarith
  have hw_sq : (1 / 4 : ℝ) * (w x) ^ 2 = (b ^ 2 / (4 * g)) * x ^ 2 + b * x ^ 4 + g * x ^ 6 := by
    dsimp [w]; field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hg.le]; ring
  rw [hΦ_deriv2, (hΦ_deriv1 x).deriv]
  calc
    -((deriv (deriv Ψ) x - w x * deriv Ψ x +
        ((1 / 4 : ℝ) * (w x) ^ 2 - (1 / 2 : ℝ) * (b / Real.sqrt g + 6 * Real.sqrt g * x ^ 2)) *
          Ψ x) * A x) - w x * ((-(1 / 2 : ℝ) * w x * Ψ x + deriv Ψ x) * A x) +
      ((m - 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 - (E + b / (2 * Real.sqrt g))) *
        (A x * Ψ x)
        = (-deriv (deriv Ψ) x +
            ((1 / 4 : ℝ) * (w x) ^ 2 + (1 / 2 : ℝ) * (b / Real.sqrt g + 6 * Real.sqrt g * x ^ 2) +
              (m - 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 -
              (E + b / (2 * Real.sqrt g))) * Ψ x) * A x := by ring
    _ = 0 := by rw [hsch_x, hw_sq]; ring

/-- The `p`-th full-line power moment `ν(p) = ∫ x : ℝ, x ^ p * bessisPhi g b Ψ x`. -/
@[expose]
noncomputable def bessisMoment (g b : ℝ) (Ψ : ℝ → ℝ) (p : ℕ) : ℝ :=
  fullMoment (bessisPhi g b Ψ) p

/-- Definitional unfolding of `bessisMoment`. -/
theorem bessisMoment_def (g b : ℝ) (Ψ : ℝ → ℝ) (p : ℕ) :
    bessisMoment g b Ψ p = fullMoment (bessisPhi g b Ψ) p := rfl

/-- Application formula for `bessisMoment`. -/
@[simp, grind =]
theorem bessisMoment_apply (g b : ℝ) (Ψ : ℝ → ℝ) (p : ℕ) :
    bessisMoment g b Ψ p = fullMoment (bessisPhi g b Ψ) p := rfl

/-- The $m_s = 0$ full-line moment recurrence in the Bessis representation:
`(m + 3 * √g - b ^ 2 / (4 * g) + 2 * √g * p) * ν(p + 2) =`
`(E - (b / √g) * (p + 1 / 2)) * ν(p) + p * (p - 1) * ν(p - 2)`. -/
theorem bessis_nu_moment_equation {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (p : ℕ) :
    (m + 3 * Real.sqrt g - b ^ 2 / (4 * g) + 2 * Real.sqrt g * (p : ℝ)) *
        bessisMoment g b Ψ (p + 2) =
      (E - (b / Real.sqrt g) * ((p : ℝ) + 1 / 2)) * bessisMoment g b Ψ p +
        (p : ℝ) * ((p : ℝ) - 1) * bessisMoment g b Ψ (p - 2) := by
  let Φ : ℝ → ℝ := bessisPhi g b Ψ
  have hcd : ContDiff ℝ 2 Φ := bessisPhi_contDiff g b hΨ.1
  have h2 : (2 : ℕ∞ω) = 1 + 1 := by decide
  have hΦ_diff : Differentiable ℝ Φ := hcd.differentiable (by decide)
  have hΦ'_diff : Differentiable ℝ (deriv Φ) :=
    (contDiff_succ_iff_deriv.mp (h2 ▸ hcd)).2.2.differentiable (by decide)
  let c₂ : ℝ := m + 3 * Real.sqrt g - b ^ 2 / (4 * g) + 2 * Real.sqrt g * (p : ℝ)
  let c₀ : ℝ := E - (b / Real.sqrt g) * ((p : ℝ) + 1 / 2)
  let cm₂ : ℝ := (p : ℝ) * ((p : ℝ) - 1)
  let F : ℝ → ℝ := fun x ↦ x ^ p * deriv Φ x - (p : ℝ) * (x ^ (p - 1) * Φ x) +
    (b / Real.sqrt g) * (x ^ (p + 1) * Φ x) + 2 * Real.sqrt g * (x ^ (p + 3) * Φ x)
  let F' : ℝ → ℝ := fun x ↦
    c₂ * (x ^ (p + 2) * Φ x) - c₀ * (x ^ p * Φ x) - cm₂ * (x ^ (p - 2) * Φ x)
  have hF_int : Integrable F :=
    (((integrable_pow_mul_deriv_bessisPhi hg hΨ p).sub
      ((integrable_pow_mul_bessisPhi hg hΨ (p - 1)).const_mul (p : ℝ))).add
      ((integrable_pow_mul_bessisPhi hg hΨ (p + 1)).const_mul (b / Real.sqrt g))).add
      ((integrable_pow_mul_bessisPhi hg hΨ (p + 3)).const_mul (2 * Real.sqrt g))
  have hF'_int : Integrable F' :=
    (((integrable_pow_mul_bessisPhi hg hΨ (p + 2)).const_mul c₂).sub
      ((integrable_pow_mul_bessisPhi hg hΨ p).const_mul c₀)).sub
      ((integrable_pow_mul_bessisPhi hg hΨ (p - 2)).const_mul cm₂)
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦ by
    have hd1 := (hasDerivAt_pow p x).fun_mul (hΦ'_diff x).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ ↦ (p : ℝ) * (t ^ (p - 1) * Φ t))
        (cm₂ * x ^ (p - 2) * Φ x + (p : ℝ) * x ^ (p - 1) * deriv Φ x) x := by
      cases p with
      | zero =>
        simp only [CharP.cast_eq_zero, zero_tsub, pow_zero, one_mul, zero_mul, add_zero, cm₂]
        exact hasDerivAt_const x (0 : ℝ)
      | succ k =>
        have hd_k := ((hasDerivAt_pow k x).fun_mul (hΦ_diff x).hasDerivAt).const_mul
          ((k + 1 : ℕ) : ℝ)
        dsimp only [cm₂]
        rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega]
        convert hd_k using 1; push_cast; ring
    have hd3 := ((hasDerivAt_pow (p + 1) x).fun_mul (hΦ_diff x).hasDerivAt).const_mul
      (b / Real.sqrt g)
    rw [Nat.add_sub_cancel p 1] at hd3
    have hd4 := ((hasDerivAt_pow (p + 3) x).fun_mul (hΦ_diff x).hasDerivAt).const_mul
      (2 * Real.sqrt g)
    rw [Nat.add_sub_cancel (p + 2) 1] at hd4
    have hode : deriv (deriv Φ) x = -((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) * deriv Φ x +
        ((m - 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 - (E + b / (2 * Real.sqrt g))) * Φ x := by
      have ho := bessisPhi_ode hg hΨ x
      change -deriv (deriv Φ) x -
        ((b / Real.sqrt g) * x + 2 * Real.sqrt g * x ^ 3) * deriv Φ x +
        ((m - 3 * Real.sqrt g - b ^ 2 / (4 * g)) * x ^ 2 - (E + b / (2 * Real.sqrt g))) * Φ x =
        0 at ho
      linarith
    convert ((hd1.sub hd2).add hd3).add hd4 using 1
    dsimp [F', c₂, c₀, cm₂]; rw [hode]; push_cast; ring
  have hint0 : ∫ x : ℝ, (c₂ * (x ^ (p + 2) * Φ x) - c₀ * (x ^ p * Φ x)) -
      cm₂ * (x ^ (p - 2) * Φ x) = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int hF_int
  have hA : Integrable (fun x : ℝ ↦ c₂ * (x ^ (p + 2) * Φ x) - c₀ * (x ^ p * Φ x)) :=
    ((integrable_pow_mul_bessisPhi hg hΨ (p + 2)).const_mul c₂).sub
      ((integrable_pow_mul_bessisPhi hg hΨ p).const_mul c₀)
  rw [MeasureTheory.integral_sub hA ((integrable_pow_mul_bessisPhi hg hΨ (p - 2)).const_mul cm₂),
      MeasureTheory.integral_sub ((integrable_pow_mul_bessisPhi hg hΨ (p + 2)).const_mul c₂)
        ((integrable_pow_mul_bessisPhi hg hΨ p).const_mul c₀)] at hint0
  simp only [MeasureTheory.integral_const_mul] at hint0
  simp only [bessisMoment_apply, fullMoment_apply]
  dsimp only [c₂, c₀, cm₂, Φ] at hint0
  linarith

/-- The parity-sector Bessis moment `v_σ(ρ) = bessisMoment g b Ψ (2 * ρ + σ)` for `σ ∈ {0, 1}`. -/
@[expose]
noncomputable def bessisParityMoment (g b : ℝ) (Ψ : ℝ → ℝ) (σ ρ : ℕ) : ℝ :=
  parityMoment (bessisPhi g b Ψ) σ ρ

/-- Definitional unfolding of `bessisParityMoment`. -/
theorem bessisParityMoment_def (g b : ℝ) (Ψ : ℝ → ℝ) (σ ρ : ℕ) :
    bessisParityMoment g b Ψ σ ρ = parityMoment (bessisPhi g b Ψ) σ ρ := rfl

/-- Application formula for `bessisParityMoment`. -/
@[simp, grind =]
theorem bessisParityMoment_apply (g b : ℝ) (Ψ : ℝ → ℝ) (σ ρ : ℕ) :
    bessisParityMoment g b Ψ σ ρ = parityMoment (bessisPhi g b Ψ) σ ρ := rfl

/-- The parity-reduced half-line Bessis wave function
`φ_σ(ξ) = sexticHalfLinePsi σ (bessisPhi g b Ψ) ξ` in the squared coordinate `ξ = x ^ 2`. -/
@[expose]
noncomputable def bessisHalfLinePhi (g b : ℝ) (σ : ℕ) (Ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  sexticHalfLinePsi σ (bessisPhi g b Ψ) ξ

/-- Definitional unfolding of `bessisHalfLinePhi`. -/
theorem bessisHalfLinePhi_def (g b : ℝ) (σ : ℕ) (Ψ : ℝ → ℝ) (ξ : ℝ) :
    bessisHalfLinePhi g b σ Ψ ξ = sexticHalfLinePsi σ (bessisPhi g b Ψ) ξ := rfl

/-- Application formula for `bessisHalfLinePhi`. -/
@[simp, grind =]
theorem bessisHalfLinePhi_apply (g b : ℝ) (σ : ℕ) (Ψ : ℝ → ℝ) (ξ : ℝ) :
    bessisHalfLinePhi g b σ Ψ ξ = sexticHalfLinePsi σ (bessisPhi g b Ψ) ξ := rfl

private lemma bessisHalfLinePhi_rpow_integrand {g b : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hσ : σ = 0 ∨ σ = 1) (ρ : ℕ) {x : ℝ} (hx : 0 < x) :
    ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
        ((x ^ (2 : ℝ)) ^ ρ * bessisHalfLinePhi g b σ Ψ (x ^ (2 : ℝ))) =
      2 * (x ^ (2 * ρ + σ) * bessisPhi g b Ψ x) := by
  have hrpow_half : (x ^ (2 : ℝ)) ^ (((σ : ℝ) - 1) / 2) = x ^ ((σ : ℝ) - 1) := by
    rw [← Real.rpow_mul hx.le]; congr 1; ring
  have hmul_x : x * x ^ ((σ : ℝ) - 1) = (x ^ σ : ℝ) := by
    rcases hσ with rfl | rfl
    · simp [Real.rpow_neg_one, mul_inv_cancel₀ hx.ne']
    · simp
  simp only [smul_eq_mul, bessisHalfLinePhi_apply, sexticHalfLinePsi_apply]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hrpow_half, Real.rpow_two x,
    Real.sqrt_sq hx.le, ← pow_mul x 2 ρ]
  calc
    2 * x * (x ^ (2 * ρ) * (x ^ ((σ : ℝ) - 1) * bessisPhi g b Ψ x))
        = 2 * (x ^ (2 * ρ) * (x * x ^ ((σ : ℝ) - 1)) * bessisPhi g b Ψ x) := by ring
    _ = 2 * (x ^ (2 * ρ + σ) * bessisPhi g b Ψ x) := by rw [hmul_x, pow_add]

/-- Half-line integral representation of parity-sector Bessis moments: for `0 < g` and an
eigenstate `Ψ` of parity `σ ∈ {0, 1}`,
`bessisParityMoment g b Ψ σ ρ = ∫ ξ in Set.Ioi 0, ξ ^ ρ * bessisHalfLinePhi g b σ Ψ ξ`. -/
theorem bessisParityMoment_eq_halfLine_integral {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (hσ : σ = 0 ∨ σ = 1)
    (hparity : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ * Ψ x) (ρ : ℕ) :
    bessisParityMoment g b Ψ σ ρ =
      ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ ρ * bessisHalfLinePhi g b σ Ψ ξ := by
  let f : ℝ → ℝ := fun x ↦ x ^ (2 * ρ + σ) * bessisPhi g b Ψ x
  have hf_int : Integrable f := integrable_pow_mul_bessisPhi hg hΨ (2 * ρ + σ)
  have hf_even : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
    change (-x) ^ (2 * ρ + σ) * bessisPhi g b Ψ (-x) = x ^ (2 * ρ + σ) * bessisPhi g b Ψ x
    rw [bessisPhi_parity hparity x, neg_pow]
    have hsign : (-1 : ℝ) ^ (2 * ρ + σ) * (-1 : ℝ) ^ σ = 1 := by
      rw [← pow_add, show 2 * ρ + σ + σ = 2 * (ρ + σ) by ring, pow_mul]; norm_num
    calc
      (-1 : ℝ) ^ (2 * ρ + σ) * x ^ (2 * ρ + σ) * ((-1 : ℝ) ^ σ * bessisPhi g b Ψ x)
          = ((-1 : ℝ) ^ (2 * ρ + σ) * (-1 : ℝ) ^ σ) *
              (x ^ (2 * ρ + σ) * bessisPhi g b Ψ x) := by ring
      _ = x ^ (2 * ρ + σ) * bessisPhi g b Ψ x := by rw [hsign, one_mul]
  have hIic_eq : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    have himg := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      measurableEmbedding_neg f (Set.Iio (0 : ℝ))
    rw [show Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) by ext x; simp] at himg
    exact himg.symm.trans
      (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hf_even x)
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf_int
  rw [Set.compl_Iic, hIic_eq, ← two_mul] at hsplit
  have hrpow := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun ξ : ℝ ↦ ξ ^ ρ * bessisHalfLinePhi g b σ Ψ ξ) zero_lt_two
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ),
          ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
            ((x ^ (2 : ℝ)) ^ ρ * bessisHalfLinePhi g b σ Ψ (x ^ (2 : ℝ))) =
        ∫ x in Set.Ioi (0 : ℝ), 2 * f x :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      fun x hx ↦ bessisHalfLinePhi_rpow_integrand hσ ρ hx
  rw [← hrpow, hcongr, MeasureTheory.integral_const_mul, hsplit, bessisParityMoment_apply,
    parityMoment_apply, fullMoment_apply]

/-- Unified parity-sector Bessis moment recurrence for `σ ∈ {0, 1}`:
`(m - b ^ 2 / (4 * g) + √g * (4 * ρ + 3 + 2 * σ)) * v_σ(ρ + 1) =`
`(E - (b / √g) * (2 * ρ + 1 / 2 + σ)) * v_σ(ρ) +`
`2 * ρ * (2 * ρ - 1 + 2 * σ) * v_σ(ρ - 1)`. -/
theorem bessis_parity_moment_equation {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (hσ : σ = 0 ∨ σ = 1) (ρ : ℕ) :
    (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (ρ : ℝ) + 3 + 2 * (σ : ℝ))) *
        bessisParityMoment g b Ψ σ (ρ + 1) =
      (E - (b / Real.sqrt g) * (2 * (ρ : ℝ) + 1 / 2 + (σ : ℝ))) *
          bessisParityMoment g b Ψ σ ρ +
        2 * (ρ : ℝ) * (2 * (ρ : ℝ) - 1 + 2 * (σ : ℝ)) *
          bessisParityMoment g b Ψ σ (ρ - 1) := by
  have hmom := bessis_nu_moment_equation hg hΨ (2 * ρ + σ)
  rw [show (2 * ρ + σ) + 2 = 2 * (ρ + 1) + σ by ring,
    bessisMoment_apply, bessisMoment_apply, bessisMoment_apply] at hmom
  simp only [bessisParityMoment_apply, parityMoment_apply]
  have hlast :
      ((2 * ρ + σ : ℕ) : ℝ) * (((2 * ρ + σ : ℕ) : ℝ) - 1) *
          fullMoment (bessisPhi g b Ψ) ((2 * ρ + σ) - 2) =
        2 * (ρ : ℝ) * (2 * (ρ : ℝ) - 1 + 2 * (σ : ℝ)) *
          fullMoment (bessisPhi g b Ψ) (2 * (ρ - 1) + σ) := by
    rcases ρ with _ | k
    · rcases hσ with rfl | rfl <;> simp
    · rw [show (2 * (k + 1) + σ) - 2 = 2 * ((k + 1) - 1) + σ by omega]
      rcases hσ with rfl | rfl <;> · push_cast; ring
  rw [hlast] at hmom
  convert hmom using 2 <;> · rcases hσ with rfl | rfl <;> · push_cast; ring

/-- Even-parity Bessis moment recurrence (`σ = 0`):
`(m + 3 * √g - b ^ 2 / (4 * g) + 4 * √g * ρ) * v_0(ρ + 1) =`
`(E - (b / √g) * (2 * ρ + 1 / 2)) * v_0(ρ) + 2 * ρ * (2 * ρ - 1) * v_0(ρ - 1)`. -/
theorem bessis_even_moment_equation {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (ρ : ℕ) :
    (m + 3 * Real.sqrt g - b ^ 2 / (4 * g) + 4 * Real.sqrt g * (ρ : ℝ)) *
        bessisParityMoment g b Ψ 0 (ρ + 1) =
      (E - (b / Real.sqrt g) * (2 * (ρ : ℝ) + 1 / 2)) * bessisParityMoment g b Ψ 0 ρ +
        2 * (ρ : ℝ) * (2 * (ρ : ℝ) - 1) * bessisParityMoment g b Ψ 0 (ρ - 1) := by
  convert bessis_parity_moment_equation hg hΨ (Or.inl rfl) ρ using 2 <;>
    · simp only [CharP.cast_eq_zero]; ring

/-- Odd-parity Bessis moment recurrence (`σ = 1`):
`(m + 3 * √g - b ^ 2 / (4 * g) + 2 * √g * (2 * ρ + 1)) * v_1(ρ + 1) =`
`(E - (b / √g) * (2 * ρ + 3 / 2)) * v_1(ρ) + 2 * ρ * (2 * ρ + 1) * v_1(ρ - 1)`. -/
theorem bessis_odd_moment_equation {g b m E : ℝ} {Ψ : ℝ → ℝ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (ρ : ℕ) :
    (m + 3 * Real.sqrt g - b ^ 2 / (4 * g) + 2 * Real.sqrt g * (2 * (ρ : ℝ) + 1)) *
        bessisParityMoment g b Ψ 1 (ρ + 1) =
      (E - (b / Real.sqrt g) * (2 * (ρ : ℝ) + 3 / 2)) * bessisParityMoment g b Ψ 1 ρ +
        2 * (ρ : ℝ) * (2 * (ρ : ℝ) + 1) * bessisParityMoment g b Ψ 1 (ρ - 1) := by
  convert bessis_parity_moment_equation hg hΨ (Or.inr rfl) ρ using 2 <;>
    · simp only [Nat.cast_one]; ring

/-! ### 2. Bender--Dunne Energy Polynomials & Three-Term Recurrences -/

/-- The leading moment-equation coefficient
`C_{σ;1}(m, b, g; k) = m - b ^ 2 / (4 * g) + √g * (4 * k - 1 + 2 * σ)`. -/
@[expose]
noncomputable def bessisC1 (g b m : ℝ) (σ k : ℕ) : ℝ :=
  m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (k : ℝ) - 1 + 2 * (σ : ℝ))

/-- Definitional unfolding of `bessisC1`. -/
theorem bessisC1_def (g b m : ℝ) (σ k : ℕ) :
    bessisC1 g b m σ k = m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (k : ℝ) - 1 + 2 * (σ : ℝ)) := rfl

/-- Application formula for `bessisC1`. -/
@[simp, grind =]
theorem bessisC1_apply (g b m : ℝ) (σ k : ℕ) :
    bessisC1 g b m σ k = m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (k : ℝ) - 1 + 2 * (σ : ℝ)) := rfl

/-- Shifted evaluation `bessisC1 g b m σ (ρ + 1) = m - b ^ 2 / (4 * g) + √g * (4 * ρ + 3 + 2 * σ)`.
-/
theorem bessisC1_succ (g b m : ℝ) (σ ρ : ℕ) :
    bessisC1 g b m σ (ρ + 1) =
      m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (ρ : ℝ) + 3 + 2 * (σ : ℝ)) := by
  rw [bessisC1_apply]; push_cast; ring

/-- Equivalence between `bessisC1 g b m σ_star (n_star + 1) = 0` and `IsSexticQesParams` when
`0 < g` and `σ_star ∈ {0, 1}`. -/
theorem bessisC1_succ_eq_zero_iff {g b m : ℝ} {n_star σ_star : ℕ}
    (hg : 0 < g) (hσ : σ_star = 0 ∨ σ_star = 1) :
    bessisC1 g b m σ_star (n_star + 1) = 0 ↔ IsSexticQesParams g b m n_star σ_star := by
  rw [bessisC1_succ, isSexticQesParams_iff_div hg hσ]

/-- Uniqueness of the vanishing index `(σ, k)` for `bessisC1 g b m σ k = 0` under QES parameters:
if `IsSexticQesParams g b m n_star σ_star` and `σ ∈ {0, 1}`, then
`bessisC1 g b m σ k = 0 ↔ σ = σ_star ∧ k = n_star + 1`. -/
theorem bessisC1_eq_zero_iff_of_qes {g b m : ℝ} {n_star σ_star σ : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) (hσ : σ = 0 ∨ σ = 1) (k : ℕ) :
    bessisC1 g b m σ k = 0 ↔ σ = σ_star ∧ k = n_star + 1 := by
  have hσ_star : σ_star = 0 ∨ σ_star = 1 := hqes.1
  have hqes0 : bessisC1 g b m σ_star (n_star + 1) = 0 :=
    (bessisC1_succ_eq_zero_iff hqes.2.1 hσ_star).mpr hqes
  refine ⟨fun hk ↦ ?_, ?_⟩
  · have hdiff : Real.sqrt g *
        (4 * ((k : ℝ) - ((n_star + 1 : ℕ) : ℝ)) + 2 * ((σ : ℝ) - (σ_star : ℝ))) = 0 := by
      have h1 : bessisC1 g b m σ k - bessisC1 g b m σ_star (n_star + 1) = 0 := by
        rw [hk, hqes0, sub_zero]
      rw [bessisC1_apply, bessisC1_apply] at h1; linear_combination h1
    have hint : (4 : ℤ) * ((k : ℤ) - ((n_star + 1 : ℕ) : ℤ)) +
        2 * ((σ : ℤ) - (σ_star : ℤ)) = 0 := by
      exact_mod_cast (mul_eq_zero.mp hdiff).resolve_left (Real.sqrt_pos.mpr hqes.2.1).ne'
    rcases hσ with rfl | rfl <;> rcases hσ_star with rfl | rfl <;> omega
  · rintro ⟨rfl, rfl⟩; exact hqes0

private lemma bessisC1_ne_zero_of_qes_lt {g b m : ℝ} {n_star σ_star k : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) (hk : k < n_star + 1) :
    bessisC1 g b m σ_star k ≠ 0 := fun h0 ↦ by
  have := (bessisC1_eq_zero_iff_of_qes hqes hqes.1 k).mp h0; omega

/-- The diagonal moment-equation coefficient
`C_{σ;0}(E, b, g; ρ) = E - (b / √g) * (2 * ρ + 1 / 2 + σ)`. -/
@[expose]
noncomputable def bessisC0 (E b g : ℝ) (σ ρ : ℕ) : ℝ :=
  E - (b / Real.sqrt g) * (2 * (ρ : ℝ) + 1 / 2 + (σ : ℝ))

/-- Definitional unfolding of `bessisC0`. -/
theorem bessisC0_def (E b g : ℝ) (σ ρ : ℕ) :
    bessisC0 E b g σ ρ = E - (b / Real.sqrt g) * (2 * (ρ : ℝ) + 1 / 2 + (σ : ℝ)) := rfl

/-- Application formula for `bessisC0`. -/
@[simp, grind =]
theorem bessisC0_apply (E b g : ℝ) (σ ρ : ℕ) :
    bessisC0 E b g σ ρ = E - (b / Real.sqrt g) * (2 * (ρ : ℝ) + 1 / 2 + (σ : ℝ)) := rfl

/-- The subdiagonal moment-equation coefficient
`C_{σ;-1}(ρ) = 2 * ρ * (2 * ρ - 1 + 2 * σ)`. -/
@[expose]
def bessisCm1 (σ ρ : ℕ) : ℝ := 2 * (ρ : ℝ) * (2 * (ρ : ℝ) - 1 + 2 * (σ : ℝ))

/-- Definitional unfolding of `bessisCm1`. -/
theorem bessisCm1_def (σ ρ : ℕ) :
    bessisCm1 σ ρ = 2 * (ρ : ℝ) * (2 * (ρ : ℝ) - 1 + 2 * (σ : ℝ)) := rfl

/-- Application formula for `bessisCm1`. -/
@[simp, grind =]
theorem bessisCm1_apply (σ ρ : ℕ) :
    bessisCm1 σ ρ = 2 * (ρ : ℝ) * (2 * (ρ : ℝ) - 1 + 2 * (σ : ℝ)) := rfl

/-- The energy polynomial `Λ_σ^{(ρ)}(E)` expressing `v_σ(ρ) = Λ_σ^{(ρ)}(E) * v_σ(0)`
whenever `C_{σ;1}(m, b, g; k) ≠ 0` for all `1 ≤ k ≤ ρ`. -/
@[expose]
noncomputable def bessisLambdaPoly (g b m : ℝ) (σ : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 =>
      Polynomial.C ((bessisC1 g b m σ 1)⁻¹) *
        (Polynomial.X - Polynomial.C ((b / Real.sqrt g) * (1 / 2 + (σ : ℝ))))
  | k + 2 =>
      Polynomial.C ((bessisC1 g b m σ (k + 2))⁻¹) *
        ((Polynomial.X -
          Polynomial.C ((b / Real.sqrt g) * (2 * ((k + 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ)))) *
          bessisLambdaPoly g b m σ (k + 1) +
          Polynomial.C (bessisCm1 σ (k + 1)) * bessisLambdaPoly g b m σ k)

/-- Base value `bessisLambdaPoly g b m σ 0 = 1`. -/
@[simp, grind =]
theorem bessisLambdaPoly_zero (g b m : ℝ) (σ : ℕ) :
    bessisLambdaPoly g b m σ 0 = 1 := rfl

/-- Inductive step `bessisLambdaPoly g b m σ (ρ + 1)`. -/
@[simp, grind =]
theorem bessisLambdaPoly_succ (g b m : ℝ) (σ ρ : ℕ) :
    bessisLambdaPoly g b m σ (ρ + 1) =
      Polynomial.C ((bessisC1 g b m σ (ρ + 1))⁻¹) *
        ((Polynomial.X -
          Polynomial.C ((b / Real.sqrt g) * (2 * (ρ : ℝ) + 1 / 2 + (σ : ℝ)))) *
          bessisLambdaPoly g b m σ ρ +
          Polynomial.C (bessisCm1 σ ρ) * bessisLambdaPoly g b m σ (ρ - 1)) := by
  cases ρ with
  | zero => simp [bessisLambdaPoly, bessisCm1_apply]
  | succ k => rfl

/-- Definitional unfolding of `bessisLambdaPoly`. -/
theorem bessisLambdaPoly_def (g b m : ℝ) (σ ρ : ℕ) :
    bessisLambdaPoly g b m σ ρ =
      match ρ with
      | 0 => 1
      | k + 1 =>
          Polynomial.C ((bessisC1 g b m σ (k + 1))⁻¹) *
            ((Polynomial.X -
              Polynomial.C ((b / Real.sqrt g) * (2 * (k : ℝ) + 1 / 2 + (σ : ℝ)))) *
              bessisLambdaPoly g b m σ k +
              Polynomial.C (bessisCm1 σ k) * bessisLambdaPoly g b m σ (k - 1)) := by
  cases ρ with | zero => rfl | succ k => exact bessisLambdaPoly_succ g b m σ k

private lemma bessis_linear_add_tail_natDegree {P Q : ℝ[X]} (a c : ℝ) (k : ℕ)
    (hP_deg : P.natDegree = k) (hP_ne : P ≠ 0)
    (hQ_deg : (k = 0 ∧ c = 0) ∨ Q.natDegree ≤ k - 1) :
    ((Polynomial.X - Polynomial.C a) * P + Polynomial.C c * Q).natDegree = k + 1 := by
  let lin : ℝ[X] := Polynomial.X - Polynomial.C a
  have hprod_deg : (lin * P).natDegree = k + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hP_ne,
      Polynomial.natDegree_X_sub_C, hP_deg, add_comm]
  have htail_lt : (Polynomial.C c * Q).natDegree < (lin * P).natDegree := by
    rw [hprod_deg]
    rcases hQ_deg with ⟨rfl, rfl⟩ | hle
    · simp
    · exact (Polynomial.natDegree_C_mul_le c Q).trans_lt (by omega)
  change (lin * P + Polynomial.C c * Q).natDegree = k + 1
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt htail_lt, hprod_deg]

private lemma bessisLambdaPoly_natDegree_aux (g b m : ℝ) (σ : ℕ) :
    ∀ ρ : ℕ, (∀ k < ρ, bessisC1 g b m σ (k + 1) ≠ 0) →
      (bessisLambdaPoly g b m σ ρ).natDegree = ρ ∧
        (bessisLambdaPoly g b m σ ρ).leadingCoeff ≠ 0 := by
  intro ρ
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    intro hC1
    rcases ρ with _ | k
    · simp
    · have hk_ne : bessisC1 g b m σ (k + 1) ≠ 0 := hC1 k (Nat.lt_succ_self k)
      obtain ⟨hdeg_k, hlc_k⟩ := ih k (Nat.lt_succ_self k) fun j hj ↦ hC1 j (Nat.lt_succ_of_lt hj)
      have hQ_deg : (k = 0 ∧ bessisCm1 σ k = 0) ∨
          (bessisLambdaPoly g b m σ (k - 1)).natDegree ≤ k - 1 := by
        rcases k with _ | m'
        · exact Or.inl ⟨rfl, by simp [bessisCm1_apply]⟩
        · exact Or.inr (ih m' (by omega) fun j hj ↦ hC1 j (by omega)).1.le
      have hsum_deg := bessis_linear_add_tail_natDegree
        ((b / Real.sqrt g) * (2 * (k : ℝ) + 1 / 2 + (σ : ℝ))) (bessisCm1 σ k) k
        hdeg_k (Polynomial.leadingCoeff_ne_zero.mp hlc_k) hQ_deg
      have hsum_ne :
          (Polynomial.X -
            Polynomial.C ((b / Real.sqrt g) * (2 * (k : ℝ) + 1 / 2 + (σ : ℝ)))) *
            bessisLambdaPoly g b m σ k +
            Polynomial.C (bessisCm1 σ k) * bessisLambdaPoly g b m σ (k - 1) ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hsum_deg; omega
      have hinv_ne : (bessisC1 g b m σ (k + 1))⁻¹ ≠ 0 := inv_ne_zero hk_ne
      rw [bessisLambdaPoly_succ]
      exact ⟨by rw [Polynomial.natDegree_C_mul hinv_ne, hsum_deg],
        by rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
           exact mul_ne_zero hinv_ne (Polynomial.leadingCoeff_ne_zero.mpr hsum_ne)⟩

/-- Degree of `bessisLambdaPoly g b m σ ρ`: `(bessisLambdaPoly g b m σ ρ).natDegree = ρ`
whenever `bessisC1 g b m σ (k + 1) ≠ 0` for all `k < ρ`. -/
theorem bessisLambdaPoly_natDegree {g b m : ℝ} {σ ρ : ℕ}
    (hC1 : ∀ k < ρ, bessisC1 g b m σ (k + 1) ≠ 0) :
    (bessisLambdaPoly g b m σ ρ).natDegree = ρ :=
  (bessisLambdaPoly_natDegree_aux g b m σ ρ hC1).1

/-- The Bender--Dunne QES energy polynomial `P_σ^{(n)}(E)` of degree `n`:
`P_σ^{(0)}(E) = C_{σ;1}(m, b, g; 0)` and
`P_σ^{(n+1)}(E) = (E - (b / √g) * (2 * n + 1 / 2 + σ)) * Λ_σ^{(n)}(E) +`
`2 * n * (2 * n - 1 + 2 * σ) * Λ_σ^{(n-1)}(E)`. -/
@[expose]
noncomputable def bessisEnergyPoly (g b m : ℝ) (σ : ℕ) : ℕ → ℝ[X]
  | 0 => Polynomial.C (bessisC1 g b m σ 0)
  | n + 1 =>
      (Polynomial.X -
        Polynomial.C ((b / Real.sqrt g) * (2 * (n : ℝ) + 1 / 2 + (σ : ℝ)))) *
        bessisLambdaPoly g b m σ n +
        Polynomial.C (bessisCm1 σ n) * bessisLambdaPoly g b m σ (n - 1)

/-- Base value `bessisEnergyPoly g b m σ 0 = Polynomial.C (bessisC1 g b m σ 0)`. -/
@[simp, grind =]
theorem bessisEnergyPoly_zero (g b m : ℝ) (σ : ℕ) :
    bessisEnergyPoly g b m σ 0 = Polynomial.C (bessisC1 g b m σ 0) := rfl

/-- Step formula `bessisEnergyPoly g b m σ (n + 1)`. -/
@[simp, grind =]
theorem bessisEnergyPoly_succ (g b m : ℝ) (σ n : ℕ) :
    bessisEnergyPoly g b m σ (n + 1) =
      (Polynomial.X -
        Polynomial.C ((b / Real.sqrt g) * (2 * (n : ℝ) + 1 / 2 + (σ : ℝ)))) *
        bessisLambdaPoly g b m σ n +
        Polynomial.C (bessisCm1 σ n) * bessisLambdaPoly g b m σ (n - 1) := rfl

/-- Definitional unfolding of `bessisEnergyPoly`. -/
theorem bessisEnergyPoly_def (g b m : ℝ) (σ n : ℕ) :
    bessisEnergyPoly g b m σ n =
      match n with
      | 0 => Polynomial.C (bessisC1 g b m σ 0)
      | k + 1 =>
          (Polynomial.X -
            Polynomial.C ((b / Real.sqrt g) * (2 * (k : ℝ) + 1 / 2 + (σ : ℝ)))) *
            bessisLambdaPoly g b m σ k +
            Polynomial.C (bessisCm1 σ k) * bessisLambdaPoly g b m σ (k - 1) := by cases n <;> rfl

/-- Relation
`bessisEnergyPoly g b m σ n = Polynomial.C (bessisC1 g b m σ n) * bessisLambdaPoly g b m σ n`
for `n = 0` or whenever `bessisC1 g b m σ n ≠ 0`. -/
theorem bessisEnergyPoly_eq_bessisC1_mul_lambda {g b m : ℝ} {σ n : ℕ}
    (hC1 : n = 0 ∨ bessisC1 g b m σ n ≠ 0) :
    bessisEnergyPoly g b m σ n =
      Polynomial.C (bessisC1 g b m σ n) * bessisLambdaPoly g b m σ n := by
  cases n with
  | zero => rw [bessisEnergyPoly_zero, bessisLambdaPoly_zero, mul_one]
  | succ k =>
    have hne : bessisC1 g b m σ (k + 1) ≠ 0 := hC1.resolve_left (Nat.succ_ne_zero k)
    rw [bessisLambdaPoly_succ, ← bessisEnergyPoly_succ, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hne, map_one, one_mul]

/-- Exact degree `(bessisEnergyPoly g b m σ n).natDegree = n` when
`bessisC1 g b m σ k ≠ 0` for all `1 ≤ k < n`. -/
theorem bessisEnergyPoly_natDegree {g b m : ℝ} {σ n : ℕ}
    (hC1 : ∀ k, 1 ≤ k → k < n → bessisC1 g b m σ k ≠ 0) :
    (bessisEnergyPoly g b m σ n).natDegree = n := by
  cases n with
  | zero => rw [bessisEnergyPoly_zero, Polynomial.natDegree_C]
  | succ k =>
    have hlt : ∀ j < k, bessisC1 g b m σ (j + 1) ≠ 0 :=
      fun j hj ↦ hC1 (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
    obtain ⟨hdeg_k, hlc_k⟩ := bessisLambdaPoly_natDegree_aux g b m σ k hlt
    have hQ_deg : (k = 0 ∧ bessisCm1 σ k = 0) ∨
        (bessisLambdaPoly g b m σ (k - 1)).natDegree ≤ k - 1 := by
      rcases k with _ | m'
      · exact Or.inl ⟨rfl, by simp [bessisCm1_apply]⟩
      · exact Or.inr (bessisLambdaPoly_natDegree fun j hj ↦ hlt j (by omega)).le
    rw [bessisEnergyPoly_succ]
    exact bessis_linear_add_tail_natDegree
      ((b / Real.sqrt g) * (2 * (k : ℝ) + 1 / 2 + (σ : ℝ))) (bessisCm1 σ k) k
      hdeg_k (Polynomial.leadingCoeff_ne_zero.mp hlc_k) hQ_deg

/-- Polynomial proportionality `v_σ(ρ) = Λ_σ^{(ρ)}(E) * v_σ(0)` whenever
`bessisC1 g b m σ (k + 1) ≠ 0` for all `k < ρ`. -/
theorem bessisParityMoment_eq_eval_lambda {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ ρ : ℕ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (hσ : σ = 0 ∨ σ = 1)
    (hC1 : ∀ k < ρ, bessisC1 g b m σ (k + 1) ≠ 0) :
    bessisParityMoment g b Ψ σ ρ =
      (bessisLambdaPoly g b m σ ρ).eval E * bessisParityMoment g b Ψ σ 0 := by
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    rcases ρ with _ | k
    · simp
    · have hk_ne : bessisC1 g b m σ (k + 1) ≠ 0 := hC1 k (Nat.lt_succ_self k)
      have hk_eq := ih k (Nat.lt_succ_self k) fun j hj ↦ hC1 j (Nat.lt_succ_of_lt hj)
      have hk1_eq := ih (k - 1) (by omega) fun j hj ↦ hC1 j (by omega)
      have hrec := bessis_parity_moment_equation hg hΨ hσ k
      rw [← bessisC1_succ g b m σ k, hk_eq, hk1_eq] at hrec
      rw [bessisLambdaPoly_succ]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_X, bessisCm1_apply]
      have hmul := congrArg ((bessisC1 g b m σ (k + 1))⁻¹ * ·) hrec
      rw [← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul] at hmul
      linear_combination hmul

/-- Under QES parameters `IsSexticQesParams g b m n_star σ_star`, any eigenstate `Ψ` with
nonvanishing zeroth parity moment `bessisParityMoment g b Ψ σ_star 0 ≠ 0` has energy `E` equal
to a root of `(bessisEnergyPoly g b m σ_star (n_star + 1)).eval E = 0`. -/
theorem bessisParityMoment_qes_root_of_ne_zero {g b m E : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hΨ : IsSexticEigenstate g b m E Ψ)
    (hseed : bessisParityMoment g b Ψ σ_star 0 ≠ 0) :
    (bessisEnergyPoly g b m σ_star (n_star + 1)).eval E = 0 := by
  have h1 : bessisParityMoment g b Ψ σ_star n_star =
      (bessisLambdaPoly g b m σ_star n_star).eval E * bessisParityMoment g b Ψ σ_star 0 :=
    bessisParityMoment_eq_eval_lambda hqes.2.1 hΨ hqes.1 fun k hk ↦
      bessisC1_ne_zero_of_qes_lt hqes (Nat.succ_lt_succ hk)
  have h2 : bessisParityMoment g b Ψ σ_star (n_star - 1) =
      (bessisLambdaPoly g b m σ_star (n_star - 1)).eval E * bessisParityMoment g b Ψ σ_star 0 :=
    bessisParityMoment_eq_eval_lambda hqes.2.1 hΨ hqes.1 fun k hk ↦
      bessisC1_ne_zero_of_qes_lt hqes (by omega)
  have hrec := bessis_parity_moment_equation hqes.2.1 hΨ hqes.1 n_star
  rw [(isSexticQesParams_iff_div hqes.2.1 hqes.1).mp hqes, zero_mul, h1, h2] at hrec
  have hprod : (bessisEnergyPoly g b m σ_star (n_star + 1)).eval E *
      bessisParityMoment g b Ψ σ_star 0 = 0 := by
    rw [bessisEnergyPoly_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, bessisCm1_apply]
    linear_combination -hrec
  exact (mul_eq_zero.mp hprod).resolve_right hseed

/-- Under QES parameters `IsSexticQesParams g b m n_star σ_star`, if the zeroth parity moment
`bessisParityMoment g b Ψ σ_star 0` vanishes, then all parity moments
`bessisParityMoment g b Ψ σ_star ρ` for `ρ ≤ n_star` vanish. -/
theorem bessisParityMoment_vanish_of_zero_seed {g b m E : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hΨ : IsSexticEigenstate g b m E Ψ)
    (hzero : bessisParityMoment g b Ψ σ_star 0 = 0) :
    ∀ ρ ≤ n_star, bessisParityMoment g b Ψ σ_star ρ = 0 := fun ρ hρ ↦ by
  rw [bessisParityMoment_eq_eval_lambda hqes.2.1 hΨ hqes.1
    fun k hk ↦ bessisC1_ne_zero_of_qes_lt hqes (by omega), hzero, mul_zero]

/-- Three-term recurrence relation for the non-monic Bender--Dunne energy polynomials
`bessisEnergyPoly g b m σ`:
`P_σ^{(ρ + 1)}(E) =`
`C_{σ;1}(m, b, g; ρ)⁻¹ * (E - (b / √g) * (2 * ρ + 1 / 2 + σ)) * P_σ^{(ρ)}(E) +`
`(C_{σ;-1}(ρ) / C_{σ;1}(m, b, g; ρ - 1)) * P_σ^{(ρ - 1)}(E)`. -/
theorem bessisEnergyPoly_three_term_recurrence {g b m : ℝ} {σ ρ : ℕ}
    (hC1_ρ : bessisC1 g b m σ ρ ≠ 0)
    (hC1_prev : bessisC1 g b m σ (ρ - 1) ≠ 0) :
    bessisEnergyPoly g b m σ (ρ + 1) =
      Polynomial.C ((bessisC1 g b m σ ρ)⁻¹) *
        (Polynomial.X -
          Polynomial.C ((b / Real.sqrt g) * (2 * (ρ : ℝ) + 1 / 2 + (σ : ℝ)))) *
        bessisEnergyPoly g b m σ ρ +
      Polynomial.C (bessisCm1 σ ρ / bessisC1 g b m σ (ρ - 1)) *
        bessisEnergyPoly g b m σ (ρ - 1) := by
  have hlam1 : Polynomial.C ((bessisC1 g b m σ ρ)⁻¹) * bessisEnergyPoly g b m σ ρ =
      bessisLambdaPoly g b m σ ρ := by
    rw [bessisEnergyPoly_eq_bessisC1_mul_lambda (Or.inr hC1_ρ), ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hC1_ρ, map_one, one_mul]
  have hlam2 : Polynomial.C (bessisCm1 σ ρ / bessisC1 g b m σ (ρ - 1)) *
      bessisEnergyPoly g b m σ (ρ - 1) =
        Polynomial.C (bessisCm1 σ ρ) * bessisLambdaPoly g b m σ (ρ - 1) := by
    rw [bessisEnergyPoly_eq_bessisC1_mul_lambda (Or.inr hC1_prev), ← mul_assoc, ← map_mul,
      div_mul_cancel₀ _ hC1_prev]
  rw [bessisEnergyPoly_succ, ← hlam1, ← hlam2]; ring

/-- Scaling sequence `f_ρ` transforming `bessisEnergyPoly g b m σ ρ` into monic polynomials:
`f_0 = (bessisC1 g b m σ 0)⁻¹` and `f_{ρ + 1} = bessisC1 g b m σ ρ * f_ρ`. -/
@[expose]
noncomputable def bessisMonicScale (g b m : ℝ) (σ : ℕ) : ℕ → ℝ
  | 0 => (bessisC1 g b m σ 0)⁻¹
  | ρ + 1 => bessisC1 g b m σ ρ * bessisMonicScale g b m σ ρ

/-- Base value `bessisMonicScale g b m σ 0 = (bessisC1 g b m σ 0)⁻¹`. -/
@[simp, grind =]
theorem bessisMonicScale_zero (g b m : ℝ) (σ : ℕ) :
    bessisMonicScale g b m σ 0 = (bessisC1 g b m σ 0)⁻¹ := rfl

/-- Inductive step
`bessisMonicScale g b m σ (ρ + 1) = bessisC1 g b m σ ρ * bessisMonicScale g b m σ ρ`. -/
@[simp, grind =]
theorem bessisMonicScale_succ (g b m : ℝ) (σ ρ : ℕ) :
    bessisMonicScale g b m σ (ρ + 1) = bessisC1 g b m σ ρ * bessisMonicScale g b m σ ρ := rfl

/-- Definitional unfolding of `bessisMonicScale`. -/
theorem bessisMonicScale_def (g b m : ℝ) (σ ρ : ℕ) :
    bessisMonicScale g b m σ ρ =
      match ρ with
      | 0 => (bessisC1 g b m σ 0)⁻¹
      | k + 1 => bessisC1 g b m σ k * bessisMonicScale g b m σ k := by cases ρ <;> rfl

private lemma bessisMonicScale_ne_zero {g b m : ℝ} {σ : ℕ} :
    ∀ ρ : ℕ, bessisC1 g b m σ 0 ≠ 0 → (∀ j < ρ, bessisC1 g b m σ j ≠ 0) →
      bessisMonicScale g b m σ ρ ≠ 0
  | 0, h0, _ => inv_ne_zero h0
  | k + 1, h0, hlt =>
    mul_ne_zero (hlt k (Nat.lt_succ_self k))
      (bessisMonicScale_ne_zero k h0 fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj))

/-- Diagonal monic recurrence coefficient
`α̃_{ρ + 1} = (b / √g) * (2 * ρ + 1 / 2 + σ)` (with `bessisMonicAlpha b g σ 0 = 0`). -/
@[expose]
noncomputable def bessisMonicAlpha (b g : ℝ) (σ k : ℕ) : ℝ :=
  if k = 0 then 0 else (b / Real.sqrt g) * (2 * ((k - 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ))

/-- Base value `bessisMonicAlpha b g σ 0 = 0`. -/
@[simp, grind =]
theorem bessisMonicAlpha_zero (b g : ℝ) (σ : ℕ) : bessisMonicAlpha b g σ 0 = 0 := rfl

/-- Step value `bessisMonicAlpha b g σ (ρ + 1) = (b / √g) * (2 * ρ + 1 / 2 + σ)`. -/
@[simp, grind =]
theorem bessisMonicAlpha_succ (b g : ℝ) (σ ρ : ℕ) :
    bessisMonicAlpha b g σ (ρ + 1) =
      (b / Real.sqrt g) * (2 * (ρ : ℝ) + 1 / 2 + (σ : ℝ)) := by simp [bessisMonicAlpha]

/-- Definitional unfolding of `bessisMonicAlpha`. -/
theorem bessisMonicAlpha_def (b g : ℝ) (σ k : ℕ) :
    bessisMonicAlpha b g σ k =
      if k = 0 then 0 else (b / Real.sqrt g) * (2 * ((k - 1 : ℕ) : ℝ) + 1 / 2 + (σ : ℝ)) := rfl

/-- Consecutive scale ratio `β_ρ = f_{ρ + 1} / f_ρ` for the monic Bender--Dunne polynomials. -/
@[expose]
noncomputable def bessisMonicBeta (g b m : ℝ) (σ ρ : ℕ) : ℝ :=
  bessisMonicScale g b m σ (ρ + 1) / bessisMonicScale g b m σ ρ

/-- Definitional unfolding of `bessisMonicBeta`. -/
theorem bessisMonicBeta_def (g b m : ℝ) (σ ρ : ℕ) :
    bessisMonicBeta g b m σ ρ =
      bessisMonicScale g b m σ (ρ + 1) / bessisMonicScale g b m σ ρ := rfl

/-- Application formula for `bessisMonicBeta`. -/
@[simp, grind =]
theorem bessisMonicBeta_apply (g b m : ℝ) (σ ρ : ℕ) :
    bessisMonicBeta g b m σ ρ =
      bessisMonicScale g b m σ (ρ + 1) / bessisMonicScale g b m σ ρ := rfl

/-- Identification `bessisMonicBeta g b m σ ρ = bessisC1 g b m σ ρ` whenever
`bessisC1 g b m σ 0 ≠ 0` and `bessisC1 g b m σ j ≠ 0` for all `j < ρ`. -/
theorem bessisMonicBeta_eq_bessisC1 {g b m : ℝ} {σ ρ : ℕ}
    (h0 : bessisC1 g b m σ 0 ≠ 0) (hC1 : ∀ j < ρ, bessisC1 g b m σ j ≠ 0) :
    bessisMonicBeta g b m σ ρ = bessisC1 g b m σ ρ := by
  rw [bessisMonicBeta_apply, bessisMonicScale_succ,
    mul_div_cancel_right₀ _ (bessisMonicScale_ne_zero ρ h0 hC1)]

/-- Off-diagonal monic recurrence coefficient
`γ̃_ρ = -2 * ρ * (2 * ρ - 1 + 2 * σ) * β_ρ`. -/
@[expose]
noncomputable def bessisMonicGamma (g b m : ℝ) (σ ρ : ℕ) : ℝ :=
  -bessisCm1 σ ρ * bessisMonicBeta g b m σ ρ

/-- Definitional unfolding of `bessisMonicGamma`. -/
theorem bessisMonicGamma_def (g b m : ℝ) (σ ρ : ℕ) :
    bessisMonicGamma g b m σ ρ = -bessisCm1 σ ρ * bessisMonicBeta g b m σ ρ := rfl

/-- Application formula for `bessisMonicGamma`. -/
@[simp, grind =]
theorem bessisMonicGamma_apply (g b m : ℝ) (σ ρ : ℕ) :
    bessisMonicGamma g b m σ ρ = -bessisCm1 σ ρ * bessisMonicBeta g b m σ ρ := rfl

/-- The monic Bender--Dunne polynomial `P̃_σ^{(ρ)}(E) = f_ρ * P_σ^{(ρ)}(E)`. -/
@[expose]
noncomputable def bessisMonicPoly (g b m : ℝ) (σ ρ : ℕ) : ℝ[X] :=
  Polynomial.C (bessisMonicScale g b m σ ρ) * bessisEnergyPoly g b m σ ρ

/-- Definitional unfolding of `bessisMonicPoly`. -/
theorem bessisMonicPoly_def (g b m : ℝ) (σ ρ : ℕ) :
    bessisMonicPoly g b m σ ρ =
      Polynomial.C (bessisMonicScale g b m σ ρ) * bessisEnergyPoly g b m σ ρ := rfl

/-- Application formula for `bessisMonicPoly`. -/
@[simp, grind =]
theorem bessisMonicPoly_apply (g b m : ℝ) (σ ρ : ℕ) :
    bessisMonicPoly g b m σ ρ =
      Polynomial.C (bessisMonicScale g b m σ ρ) * bessisEnergyPoly g b m σ ρ := rfl

private lemma bessisMonicScale_mul_lambda {g b m : ℝ} {σ : ℕ}
    (h0 : bessisC1 g b m σ 0 ≠ 0) :
    ∀ k : ℕ, (∀ j ≤ k, bessisC1 g b m σ j ≠ 0) →
      Polynomial.C (bessisMonicScale g b m σ (k + 1)) * bessisLambdaPoly g b m σ k =
        bessisMonicPoly g b m σ k
  | 0, _ => by
    rw [bessisMonicScale_succ, bessisMonicScale_zero, mul_inv_cancel₀ h0, map_one, one_mul,
      bessisLambdaPoly_zero, bessisMonicPoly_apply, bessisMonicScale_zero, bessisEnergyPoly_zero,
      ← map_mul, inv_mul_cancel₀ h0, map_one]
  | m' + 1, hle => by
    rw [bessisMonicPoly_apply,
      bessisEnergyPoly_eq_bessisC1_mul_lambda (Or.inr (hle (m' + 1) le_rfl)),
      ← mul_assoc, ← map_mul, mul_comm (bessisMonicScale g b m σ (m' + 1)), ← bessisMonicScale_succ]

/-- Monic three-term recurrence relation:
`P̃_σ^{(ρ + 1)}(E) = (E - α̃_{ρ + 1}) * P̃_σ^{(ρ)}(E) - γ̃_ρ * P̃_σ^{(ρ - 1)}(E)`
whenever `bessisC1 g b m σ j ≠ 0` for all `j ≤ ρ`. -/
theorem bessisMonicPoly_three_term_recurrence {g b m : ℝ} {σ ρ : ℕ}
    (hC1 : ∀ j ≤ ρ, bessisC1 g b m σ j ≠ 0) :
    bessisMonicPoly g b m σ (ρ + 1) =
      (Polynomial.X - Polynomial.C (bessisMonicAlpha b g σ (ρ + 1))) *
          bessisMonicPoly g b m σ ρ -
        Polynomial.C (bessisMonicGamma g b m σ ρ) *
          bessisMonicPoly g b m σ (ρ - 1) := by
  have h0 : bessisC1 g b m σ 0 ≠ 0 := hC1 0 (Nat.zero_le ρ)
  have h1 := bessisMonicScale_mul_lambda h0 ρ hC1
  have h2 : Polynomial.C (bessisMonicScale g b m σ (ρ + 1)) *
      (Polynomial.C (bessisCm1 σ ρ) * bessisLambdaPoly g b m σ (ρ - 1)) =
        -Polynomial.C (bessisMonicGamma g b m σ ρ) * bessisMonicPoly g b m σ (ρ - 1) := by
    rcases ρ with _ | k
    · simp [bessisCm1_apply, bessisMonicGamma_apply]
    · have hlam_k := bessisMonicScale_mul_lambda h0 k fun j hj ↦ hC1 j (Nat.le_succ_of_le hj)
      have hbeta := bessisMonicBeta_eq_bessisC1 h0 fun j hj ↦ hC1 j hj.le
      rw [Nat.add_sub_cancel, bessisMonicGamma_apply, hbeta, bessisMonicScale_succ, ← hlam_k]
      simp only [map_mul, map_neg]; ring
  rw [bessisMonicPoly_apply, bessisEnergyPoly_succ, mul_add, ← mul_assoc,
    mul_comm (Polynomial.C (bessisMonicScale g b m σ (ρ + 1))), mul_assoc, h1, h2,
    bessisMonicAlpha_succ]
  ring

private lemma bessisMonicPoly_monic_and_natDegree {g b m : ℝ} {σ : ℕ}
    (h0 : bessisC1 g b m σ 0 ≠ 0) :
    ∀ ρ : ℕ, (∀ j < ρ, bessisC1 g b m σ j ≠ 0) →
      (bessisMonicPoly g b m σ ρ).Monic ∧ (bessisMonicPoly g b m σ ρ).natDegree = ρ := by
  intro ρ
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    intro hlt
    rcases ρ with _ | k
    · have h1 : bessisMonicPoly g b m σ 0 = 1 := by
        rw [bessisMonicPoly_apply, bessisMonicScale_zero, bessisEnergyPoly_zero, ← map_mul,
          inv_mul_cancel₀ h0, map_one]
      rw [h1]; exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    · have hle : ∀ j ≤ k, bessisC1 g b m σ j ≠ 0 := fun j hj ↦ hlt j (Nat.lt_succ_of_le hj)
      obtain ⟨hmon_k, hdeg_k⟩ := ih k (Nat.lt_succ_self k) fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj)
      let lin : ℝ[X] := Polynomial.X - Polynomial.C (bessisMonicAlpha b g σ (k + 1))
      have hprod_mon : (lin * bessisMonicPoly g b m σ k).Monic :=
        (Polynomial.monic_X_sub_C _).mul hmon_k
      have hprod_deg : (lin * bessisMonicPoly g b m σ k).natDegree = k + 1 := by
        rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hmon_k.ne_zero,
          Polynomial.natDegree_X_sub_C, hdeg_k, add_comm]
      let tail : ℝ[X] :=
        Polynomial.C (bessisMonicGamma g b m σ k) * bessisMonicPoly g b m σ (k - 1)
      have htail_lt : tail.natDegree < (lin * bessisMonicPoly g b m σ k).natDegree := by
        rw [hprod_deg]
        rcases k with _ | m'
        · simp [tail]
        · have hdeg_m : (bessisMonicPoly g b m σ (m' + 1 - 1)).natDegree = m' :=
            (ih m' (by omega) fun j hj ↦ hlt j (by omega)).2
          exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega)
      rw [bessisMonicPoly_three_term_recurrence hle]
      change (lin * bessisMonicPoly g b m σ k - tail).Monic ∧
        (lin * bessisMonicPoly g b m σ k - tail).natDegree = k + 1
      exact ⟨hprod_mon.sub_of_left (Polynomial.degree_lt_degree htail_lt),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt htail_lt, hprod_deg]⟩

/-- Monicity of `bessisMonicPoly g b m σ ρ` when `bessisC1 g b m σ 0 ≠ 0` and
`bessisC1 g b m σ j ≠ 0` for all `j < ρ`. -/
theorem bessisMonicPoly_monic {g b m : ℝ} {σ ρ : ℕ}
    (h0 : bessisC1 g b m σ 0 ≠ 0) (hC1 : ∀ j < ρ, bessisC1 g b m σ j ≠ 0) :
    (bessisMonicPoly g b m σ ρ).Monic :=
  (bessisMonicPoly_monic_and_natDegree h0 ρ hC1).1

/-- Degree `(bessisMonicPoly g b m σ ρ).natDegree = ρ` when `bessisC1 g b m σ 0 ≠ 0` and
`bessisC1 g b m σ j ≠ 0` for all `j < ρ`. -/
theorem bessisMonicPoly_natDegree {g b m : ℝ} {σ ρ : ℕ}
    (h0 : bessisC1 g b m σ 0 ≠ 0) (hC1 : ∀ j < ρ, bessisC1 g b m σ j ≠ 0) :
    (bessisMonicPoly g b m σ ρ).natDegree = ρ :=
  (bessisMonicPoly_monic_and_natDegree h0 ρ hC1).2

/-- Bender--Dunne recurrence breakdown under QES parameters:
under `IsSexticQesParams g b m n_star σ_star`, the off-diagonal coefficient
`bessisMonicGamma g b m σ_star (n_star + 1)` vanishes identically. -/
theorem bessisMonicGamma_qes_breakdown {g b m : ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) :
    bessisMonicGamma g b m σ_star (n_star + 1) = 0 := by
  have h0 : bessisC1 g b m σ_star 0 ≠ 0 := bessisC1_ne_zero_of_qes_lt hqes (Nat.succ_pos n_star)
  have hlt : ∀ j < n_star + 1, bessisC1 g b m σ_star j ≠ 0 :=
    fun j hj ↦ bessisC1_ne_zero_of_qes_lt hqes hj
  have hC1_zero : bessisC1 g b m σ_star (n_star + 1) = 0 :=
    (bessisC1_succ_eq_zero_iff hqes.2.1 hqes.1).mpr hqes
  rw [bessisMonicGamma_apply, bessisMonicBeta_eq_bessisC1 h0 hlt, hC1_zero, mul_zero]

/-! ### 3. Nonvanishing Moment Seeds & Parity Obstruction for Non-QES States -/

private lemma integrableOn_Ioi_pow_mul_bessisHalfLinePhi {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (hσ : σ = 0 ∨ σ = 1) (ρ : ℕ) :
    IntegrableOn (fun ξ : ℝ ↦ ξ ^ ρ * bessisHalfLinePhi g b σ Ψ ξ) (Set.Ioi 0) := by
  have himg : (· ^ (2 : ℝ)) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext ξ; rw [Set.mem_image]
    refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ Real.rpow_pos_of_pos hx 2, fun hξ ↦
      ⟨ξ ^ ((1 : ℝ) / 2), Real.rpow_pos_of_pos hξ _,
        by rw [← Real.rpow_mul (Set.mem_Ioi.mp hξ).le]; norm_num⟩⟩
  rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp hx).ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn two_ne_zero).mono fun _ hx ↦ (Set.mem_Ioi.mp hx).le)]
  refine ((integrable_pow_mul_bessisPhi hg hΨ (2 * ρ + σ)).const_mul 2).integrableOn.congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  rw [abs_of_pos (by positivity : 0 < (2 : ℝ) * x ^ ((2 : ℝ) - 1))]
  exact (bessisHalfLinePhi_rpow_integrand hσ ρ hx_pos).symm

private lemma poly_mul_eq_finsetSum (R : ℝ[X]) (g : ℝ → ℝ) :
    (fun x ↦ R.eval x * g x) =
      fun x ↦ ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * (x ^ i * g x) := by
  ext x; rw [R.eval_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integrableOn_poly_mul_of_moments {s : Set ℝ}
    (R : ℝ[X]) (g : ℝ → ℝ) (hg_int : ∀ i ≤ R.natDegree, IntegrableOn (fun x ↦ x ^ i * g x) s) :
    IntegrableOn (fun x ↦ R.eval x * g x) s := by
  rw [poly_mul_eq_finsetSum]
  exact MeasureTheory.integrable_finsetSum (Finset.range (R.natDegree + 1)) fun i hi ↦
    (hg_int i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_mul (R.coeff i)

private lemma setIntegral_poly_mul_eq_zero {s : Set ℝ}
    (R : ℝ[X]) (g : ℝ → ℝ)
    (hg_int : ∀ i ≤ R.natDegree, IntegrableOn (fun x ↦ x ^ i * g x) s)
    (hg_zero : ∀ i ≤ R.natDegree, ∫ x in s, x ^ i * g x = 0) :
    ∫ x in s, R.eval x * g x = 0 := by
  rw [poly_mul_eq_finsetSum, MeasureTheory.integral_finsetSum _ fun i hi ↦
    (hg_int i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_mul (R.coeff i)]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    hg_zero i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), mul_zero]

private lemma setIntegral_pos_of_continuousOn_of_isOpen {s : Set ℝ} {f : ℝ → ℝ}
    (hs : IsOpen s) (hf_cont : ContinuousOn f s) (hf_nn : ∀ x ∈ s, 0 ≤ f x)
    (hf_int : IntegrableOn f s) {x₀ : ℝ} (hx₀ : x₀ ∈ s) (hfx₀ : 0 < f x₀) :
    0 < ∫ x in s, f x := by
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousOn_iff.mp hf_cont x₀ hx₀ (f x₀ / 2) (by linarith)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let a : ℝ := x₀ - δ / 2
  let b : ℝ := x₀ + δ / 2
  have hIcc_sub : Set.Icc a b ⊆ s := fun x hx ↦ hsub₁ <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_lt]
    have h1 : δ ≤ δ₁ := min_le_left δ₁ δ₂
    dsimp [a, b] at hx; constructor <;> linarith [hx.1, hx.2]
  have hIcc_le : ∀ x ∈ Set.Icc a b, f x₀ / 2 ≤ f x := fun x hx ↦ by
    have habs := hcont₂ x (hIcc_sub hx) <| by
      rw [Real.dist_eq, abs_lt]
      have h2 : δ ≤ δ₂ := min_le_right δ₁ δ₂
      dsimp [a, b] at hx; constructor <;> linarith [hx.1, hx.2]
    rw [Real.dist_eq, abs_lt] at habs; linarith
  have h1 : (b - a) * (f x₀ / 2) ≤ ∫ x in Set.Icc a b, f x := by
    have hconst : ∫ _ in Set.Icc a b, (f x₀ / 2 : ℝ) = (b - a) * (f x₀ / 2) := by
      rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by dsimp [a, b]; linarith), smul_eq_mul]
    rw [← hconst]
    exact MeasureTheory.setIntegral_mono_on (integrableOn_const (C := f x₀ / 2) (hs := by simp))
      (hf_int.mono_set hIcc_sub) measurableSet_Icc hIcc_le
  have h2 : ∫ x in Set.Icc a b, f x ≤ ∫ x in s, f x :=
    MeasureTheory.integral_mono_measure (MeasureTheory.Measure.restrict_mono hIcc_sub le_rfl)
      (MeasureTheory.ae_restrict_of_forall_mem hs.measurableSet hf_nn) hf_int
  have hpos : 0 < (b - a) * (f x₀ / 2) := mul_pos (by dsimp [a, b]; linarith) (by linarith)
  linarith

private lemma exists_Ioo_ne_zero_of_continuous {f : ℝ → ℝ}
    (hf : Continuous f) {x₁ : ℝ} (hx₁_pos : 0 < x₁) (hx₁ : f x₁ ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ y ∈ Set.Ioo a b, f y ≠ 0 := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp hf x₁ |f x₁| (abs_pos.mpr hx₁)
  let a : ℝ := max (x₁ / 2) (x₁ - δ / 2)
  have ha1 : x₁ / 2 ≤ a := le_max_left _ _
  have ha2 : x₁ - δ / 2 ≤ a := le_max_right _ _
  refine ⟨a, x₁ + δ / 2, lt_of_lt_of_le (by linarith) ha1, max_lt (by linarith) (by linarith),
    fun y hy hfy ↦ ?_⟩
  have habs := @hcont y
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, ha2])
  rw [hfy, Real.dist_eq, zero_sub, abs_neg] at habs; exact lt_irrefl _ habs

private lemma exists_mem_Ioo_not_root {u v : ℝ} (huv : u < v) (R : ℝ[X]) (hR : R ≠ 0) :
    ∃ z ∈ Set.Ioo u v, R.eval z ≠ 0 := by
  obtain ⟨z, hz1, hz2⟩ := ((Set.Ioo_infinite huv).sdiff R.roots.toFinset.finite_toSet).nonempty
  exact ⟨z, hz1, fun h ↦
    hz2 (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr h)))⟩

private lemma bessisMoment_vanish_lt_of_parity {g b m E : ℝ} {Ψ : ℝ → ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) (hΨ : IsSexticEigenstate g b m E Ψ)
    (hpar : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ_star * Ψ x)
    (hzero : bessisParityMoment g b Ψ σ_star 0 = 0) :
    ∀ p < 2 * n_star + 2 + σ_star, bessisMoment g b Ψ p = 0 := by
  have hpar_van := bessisParityMoment_vanish_of_zero_seed hqes hΨ hzero
  intro p hp
  rcases eq_or_ne (p % 2) σ_star with hsame | hdiff
  · have hp_eq : p = 2 * (p / 2) + σ_star := (Nat.div_add_mod p 2).symm.trans (by rw [hsame])
    have hdiv_le : p / 2 ≤ n_star := by rcases hqes.1 with h0 | h1 <;> omega
    rw [bessisMoment_apply, hp_eq, ← parityMoment_apply, ← bessisParityMoment_apply]
    exact hpar_van (p / 2) hdiv_le
  · have hsym : bessisMoment g b Ψ p = ∫ x : ℝ, (-x) ^ p * bessisPhi g b Ψ (-x) :=
      (MeasureTheory.integral_neg_eq_self (fun x : ℝ ↦ x ^ p * bessisPhi g b Ψ x) volume).symm
    obtain ⟨q, hq⟩ : ∃ q, p + σ_star = 2 * q + 1 :=
      ⟨(p + σ_star) / 2, by rcases hqes.1 with h0 | h1 <;> omega⟩
    have hneg1 : (-1 : ℝ) ^ (p + σ_star) = -1 := by
      rw [hq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hfun : (fun x : ℝ ↦ (-x) ^ p * bessisPhi g b Ψ (-x)) =
        fun x : ℝ ↦ -(x ^ p * bessisPhi g b Ψ x) := by
      ext x; rw [neg_pow, bessisPhi_parity hpar x]
      calc
        (-1 : ℝ) ^ p * x ^ p * ((-1 : ℝ) ^ σ_star * bessisPhi g b Ψ x)
            = (-1 : ℝ) ^ (p + σ_star) * (x ^ p * bessisPhi g b Ψ x) := by rw [pow_add]; ring
        _ = -(x ^ p * bessisPhi g b Ψ x) := by rw [hneg1]; ring
    rw [hfun, MeasureTheory.integral_neg] at hsym
    change bessisMoment g b Ψ p = -bessisMoment g b Ψ p at hsym; linarith

/-- Nonvanishing zeroth moment seed and QES energy quantization via the EMM-Moment Equation
(node-polynomial positivity on `(0, ∞)`): for `j ≤ n_star`, if `Ψ` is nontrivial (`∃ x, Ψ x ≠ 0`)
with parity `σ_star` and `Q(ξ) = ∏ i ∈ Finset.range j, (ξ - r i)` satisfies
`0 ≤ Q(ξ) * bessisHalfLinePhi g b σ_star Ψ ξ` on `Set.Ioi 0`, then
`bessisParityMoment g b Ψ σ_star 0 ≠ 0` and
`(bessisEnergyPoly g b m σ_star (n_star + 1)).eval E = 0`. -/
theorem emm_nonvanishing_seed_of_nodes {g b m E : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star j : ℕ} (r : ℕ → ℝ)
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hΨ : IsSexticEigenstate g b m E Ψ)
    (hpar : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ_star * Ψ x)
    (hne : ∃ x : ℝ, Ψ x ≠ 0)
    (hj : j ≤ n_star)
    (hnonneg : ∀ ξ ∈ Set.Ioi (0 : ℝ),
      0 ≤ (∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (r i))).eval ξ *
        bessisHalfLinePhi g b σ_star Ψ ξ) :
    bessisParityMoment g b Ψ σ_star 0 ≠ 0 ∧
      (bessisEnergyPoly g b m σ_star (n_star + 1)).eval E = 0 := by
  have hg : 0 < g := hqes.2.1
  have hσ : σ_star = 0 ∨ σ_star = 1 := hqes.1
  have hseed : bessisParityMoment g b Ψ σ_star 0 ≠ 0 := by
    intro hzero
    have hvan := bessisParityMoment_vanish_of_zero_seed hqes hΨ hzero
    let Q : ℝ[X] := ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (r i))
    have hQ_ne : Q ≠ 0 :=
      (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (r i)).ne_zero
    have hQ_deg : Q.natDegree ≤ j :=
      (Polynomial.natDegree_prod_le (Finset.range j) fun i ↦
        Polynomial.X - Polynomial.C (r i)).trans (by simp)
    let h_fun : ℝ → ℝ := fun ξ ↦ Q.eval ξ * bessisHalfLinePhi g b σ_star Ψ ξ
    have h_int : IntegrableOn h_fun (Set.Ioi 0) :=
      integrableOn_poly_mul_of_moments Q _ fun i _ ↦
        integrableOn_Ioi_pow_mul_bessisHalfLinePhi hg hΨ hσ i
    have h_int_zero : ∫ ξ in Set.Ioi (0 : ℝ), h_fun ξ = 0 :=
      setIntegral_poly_mul_eq_zero Q _
        (fun i _ ↦ integrableOn_Ioi_pow_mul_bessisHalfLinePhi hg hΨ hσ i)
        fun i hi ↦ by
          rw [← bessisParityMoment_eq_halfLine_integral hg hΨ hσ hpar i, hvan i (by omega)]
    have hx_pos : ∃ x₁ > 0, Ψ x₁ ≠ 0 := by
      obtain ⟨x₀, hx₀⟩ := hne
      rcases lt_trichotomy x₀ 0 with hx_neg | rfl | hx_pos
      · exact ⟨-x₀, neg_pos.mpr hx_neg, fun h ↦ hx₀ (by simpa [hpar x₀] using h)⟩
      · rcases hσ with h0 | h1
        · obtain ⟨δ, hδ, hcont⟩ :=
            Metric.continuous_iff.mp hΨ.1.continuous 0 |Ψ 0| (abs_pos.mpr hx₀)
          refine ⟨δ / 2, by linarith, fun h ↦ ?_⟩
          have habs := @hcont (δ / 2)
            (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
          rw [h, Real.dist_eq, zero_sub, abs_neg] at habs; exact lt_irrefl _ habs
        · have h0 := hpar 0; rw [neg_zero, h1, pow_one] at h0; exact absurd (by linarith) hx₀
      · exact ⟨x₀, hx_pos, hx₀⟩
    obtain ⟨x₁, hx₁_pos, hx₁⟩ := hx_pos
    obtain ⟨a, b', ha_pos, hab, hIoo_ne⟩ :=
      exists_Ioo_ne_zero_of_continuous hΨ.1.continuous hx₁_pos hx₁
    obtain ⟨ξ₀, hξ₀_Ioo, hQ_ne0⟩ := exists_mem_Ioo_not_root (by nlinarith : a ^ 2 < b' ^ 2) Q hQ_ne
    have hξ₀_pos : ξ₀ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by nlinarith [hξ₀_Ioo.1])
    have hx₀_Ioo : Real.sqrt ξ₀ ∈ Set.Ioo a b' :=
      ⟨by rw [← Real.sqrt_sq ha_pos.le]; exact Real.sqrt_lt_sqrt (by positivity) hξ₀_Ioo.1,
       by rw [← Real.sqrt_sq (by linarith : 0 ≤ b')]
          exact Real.sqrt_lt_sqrt (Set.mem_Ioi.mp hξ₀_pos).le hξ₀_Ioo.2⟩
    have hΦ_ne0 : bessisHalfLinePhi g b σ_star Ψ ξ₀ ≠ 0 := by
      rw [bessisHalfLinePhi_apply, sexticHalfLinePsi_apply, bessisPhi_apply]
      exact mul_ne_zero (Real.rpow_pos_of_pos hξ₀_pos _).ne'
        (mul_ne_zero (sexticAsymp_pos g b 4 _).ne' (hIoo_ne _ hx₀_Ioo))
    have h_cont : ContinuousOn h_fun (Set.Ioi 0) :=
      Q.continuous.continuousOn.mul
        ((continuousOn_id.rpow_const fun ξ hξ ↦ Or.inl (Set.mem_Ioi.mp hξ).ne').mul
          ((bessisPhi_contDiff g b hΨ.1).continuous.comp Real.continuous_sqrt).continuousOn)
    have h_int_pos := setIntegral_pos_of_continuousOn_of_isOpen isOpen_Ioi h_cont hnonneg h_int
      hξ₀_pos (lt_of_le_of_ne (hnonneg ξ₀ hξ₀_pos) (Ne.symm (mul_ne_zero hQ_ne0 hΦ_ne0)))
    linarith
  exact ⟨hseed, bessisParityMoment_qes_root_of_ne_zero hqes hΨ hseed⟩

/-- Nonvanishing zeroth moment seed and QES energy quantization via orthonormal polynomials
(OPPQ-QES proof): for a nontrivial sextic eigenstate of the QES form
`Ψ(x) = x ^ σ_star * P_d(x ^ 2) * sexticAsymp g b 4 x` with `P_d.natDegree ≤ n_star`,
`bessisParityMoment g b Ψ σ_star 0 ≠ 0` and
`(bessisEnergyPoly g b m σ_star (n_star + 1)).eval E = 0`. -/
theorem oppq_nonvanishing_seed_of_qes_form {g b m E : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star : ℕ} {P_d : ℝ[X]}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hΨ : IsSexticEigenstate g b m E Ψ)
    (hne : ∃ x : ℝ, Ψ x ≠ 0)
    (hdeg : P_d.natDegree ≤ n_star)
    (hform : ∀ x : ℝ, Ψ x = x ^ σ_star * P_d.eval (x ^ 2) * sexticAsymp g b 4 x) :
    bessisParityMoment g b Ψ σ_star 0 ≠ 0 ∧
      (bessisEnergyPoly g b m σ_star (n_star + 1)).eval E = 0 := by
  have hg : 0 < g := hqes.2.1
  have hpar : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ_star * Ψ x := fun x ↦ by
    rw [hform (-x), hform x, neg_pow, neg_sq, sexticAsymp_even]; ring
  have hseed : bessisParityMoment g b Ψ σ_star 0 ≠ 0 := by
    intro hzero
    have hmom_lt := bessisMoment_vanish_lt_of_parity hqes hΨ hpar hzero
    let w : ℝ → ℝ := fun x ↦ x ^ (2 * σ_star) * sexticAsymp g b 2 x
    have hInt : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ k * w x) Set.univ := fun k ↦ by
      rw [integrableOn_univ]
      exact MeasureTheory.Integrable.congr
        (integrable_pow_mul_sexticAsymp hg two_pos b (k + 2 * σ_star))
        (Filter.Eventually.of_forall fun x ↦ by dsimp [w]; rw [pow_add]; ring)
    have hPos : ∀ R : ℝ[X], R ≠ 0 → 0 < ∫ x in Set.univ, (R.eval x) ^ 2 * w x := fun R hR ↦ by
      have hintR : IntegrableOn (fun x : ℝ ↦ (R.eval x) ^ 2 * w x) Set.univ := by
        simpa only [← Polynomial.eval_pow] using
          integrableOn_poly_mul_of_moments (R ^ 2) w fun k _ ↦ hInt k
      obtain ⟨x₀, hx₀_Ioo, hRx₀⟩ := exists_mem_Ioo_not_root one_lt_two R hR
      have hpos₀ : 0 < (R.eval x₀) ^ 2 * w x₀ :=
        mul_pos (sq_pos_of_ne_zero hRx₀)
          (mul_pos (pow_pos (by linarith [hx₀_Ioo.1]) _) (sexticAsymp_pos g b 2 x₀))
      have hnn : ∀ x ∈ Set.univ, 0 ≤ (R.eval x) ^ 2 * w x := fun x _ ↦
        mul_nonneg (sq_nonneg _)
          (mul_nonneg ((even_two_mul σ_star).pow_nonneg x) (sexticAsymp_pos g b 2 x).le)
      have hcont : ContinuousOn (fun x : ℝ ↦ (R.eval x) ^ 2 * w x) Set.univ :=
        ((R.continuous.pow 2).mul ((continuous_pow (2 * σ_star)).mul
          (contDiff_sexticAsymp g b 2 0).continuous)).continuousOn
      exact setIntegral_pos_of_continuousOn_of_isOpen isOpen_univ hcont hnn hintR
        (Set.mem_univ x₀) hpos₀
    have hO :=
      oppqPoly_orthonormal (Polynomial.isMonicOrthogonalOn_gramSchmidt Set.univ w hInt hPos)
    let PhiTilde : ℝ → ℝ := fun x ↦ x ^ σ_star * bessisPhi g b Ψ x
    let Q : ℝ[X] := P_d.comp (Polynomial.X ^ 2)
    have hPhiTilde_eq : ∀ x : ℝ, PhiTilde x = Q.eval x * w x := fun x ↦ by
      change x ^ σ_star * bessisPhi g b Ψ x =
        (P_d.comp (Polynomial.X ^ 2)).eval x * (x ^ (2 * σ_star) * sexticAsymp g b 2 x)
      rw [bessisPhi_apply, hform x, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
      have hsq : sexticAsymp g b 4 x * sexticAsymp g b 4 x = sexticAsymp g b 2 x := by
        rw [← sq, sexticAsymp_sq_eq]
      calc
        x ^ σ_star * (sexticAsymp g b 4 x * (x ^ σ_star * P_d.eval (x ^ 2) * sexticAsymp g b 4 x))
            = P_d.eval (x ^ 2) * (x ^ (2 * σ_star) *
                (sexticAsymp g b 4 x * sexticAsymp g b 4 x)) := by rw [two_mul, pow_add]; ring
        _ = P_d.eval (x ^ 2) * (x ^ (2 * σ_star) * sexticAsymp g b 2 x) := by rw [hsq]
    have hPhiTilde_int : ∀ j : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ j * PhiTilde x) Set.univ :=
      fun j ↦ by
        rw [integrableOn_univ]
        exact MeasureTheory.Integrable.congr (integrable_pow_mul_bessisPhi hg hΨ (j + σ_star))
          (Filter.Eventually.of_forall fun x ↦ by dsimp [PhiTilde]; rw [pow_add]; ring)
    have hQ_deg : Q.natDegree ≤ 2 * n_star :=
      (Polynomial.natDegree_comp_le.trans
        (Nat.mul_le_mul hdeg (Polynomial.natDegree_X_pow_le 2))).trans (Nat.mul_comm _ _).le
    have hPhiTilde_mom : ∀ j : ℕ, ∫ x : ℝ, x ^ j * PhiTilde x = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        rcases le_or_gt j (2 * n_star) with hj | hj
        · rw [show (fun x : ℝ ↦ x ^ j * PhiTilde x) =
              fun x ↦ x ^ (j + σ_star) * bessisPhi g b Ψ x from by
            ext x; dsimp [PhiTilde]; rw [pow_add]; ring]
          exact hmom_lt (j + σ_star) (by omega)
        · have hPhiTilde_m : MeasureTheory.AEStronglyMeasurable PhiTilde
              (MeasureTheory.volume.restrict Set.univ) := by
            have h0 := (hPhiTilde_int 0).aestronglyMeasurable
            simpa using h0
          have hrec := qes_moment_recurrence hO hPhiTilde_m
            (fun x _ ↦ hPhiTilde_eq x) (Or.inr hQ_deg) j (by omega)
          simp only [MeasureTheory.Measure.restrict_univ] at hrec
          rw [hrec, Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), mul_zero],
            mul_zero]
    have hQ_zero : Q = 0 := by
      by_contra hQ_ne
      have hpos := hPos Q hQ_ne
      have hsq_eq : (fun x : ℝ ↦ (Q.eval x) ^ 2 * w x) = fun x : ℝ ↦ Q.eval x * PhiTilde x := by
        ext x; rw [sq, mul_assoc, hPhiTilde_eq x]
      have hzero_int : ∫ x in Set.univ, Q.eval x * PhiTilde x = 0 :=
        setIntegral_poly_mul_eq_zero Q PhiTilde (fun j _ ↦ hPhiTilde_int j)
          fun j _ ↦ by rw [MeasureTheory.Measure.restrict_univ]; exact hPhiTilde_mom j
      rw [hsq_eq, hzero_int] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨x, hx⟩ := hne
    have hQx : Q.eval x = 0 := by rw [hQ_zero, Polynomial.eval_zero]
    dsimp [Q] at hQx; rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] at hQx
    exact hx (by rw [hform x, hQx, mul_zero, zero_mul])
  exact ⟨hseed, bessisParityMoment_qes_root_of_ne_zero hqes hΨ hseed⟩

/-- Vanishing moments and existence of an even, exponentially decaying `C^{2 * n_star + 2 + σ_star}`
iterated antiderivative of `bessisPhi g b Ψ` for any non-QES eigenstate (`P_σ^{(n_star+1)}(E) ≠ 0`).
-/
theorem non_qes_bessisPhi_even_antiderivative {g b m E : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hΨ : IsSexticEigenstate g b m E Ψ)
    (hpar : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ_star * Ψ x)
    (hnonqes : (bessisEnergyPoly g b m σ_star (n_star + 1)).eval E ≠ 0) :
    (∀ ρ ≤ n_star, bessisParityMoment g b Ψ σ_star ρ = 0) ∧
      (∀ p < 2 * n_star + 2 + σ_star, bessisMoment g b Ψ p = 0) ∧
      ∃ Υ : ℝ → ℝ, (∀ x : ℝ, Υ (-x) = Υ x) ∧
        ContDiff ℝ (2 * n_star + 2 + σ_star) Υ ∧
        (∃ C > 0, ∃ a > 0, ∀ x : ℝ, |Υ x| ≤ C * Real.exp (-a * |x|)) ∧
        iteratedDeriv (2 * n_star + 2 + σ_star) Υ = bessisPhi g b Ψ := by
  have hseed0 : bessisParityMoment g b Ψ σ_star 0 = 0 := by
    by_contra hne; exact hnonqes (bessisParityMoment_qes_root_of_ne_zero hqes hΨ hne)
  have hpar_van := bessisParityMoment_vanish_of_zero_seed hqes hΨ hseed0
  have hmom_lt := bessisMoment_vanish_lt_of_parity hqes hΨ hpar hseed0
  obtain ⟨Υ, hΥ_even, hΥ_cd, hΥ_dec, hΥ_deriv⟩ :=
    MeasureTheory.exists_even_iteratedDeriv_eq_of_vanishing_moments
      (bessisPhi_contDiff g b hΨ.1).continuous (bessisPhi_exp_decay hqes.2.1 hΨ)
      hqes.1 (bessisPhi_parity hpar) fun ρ hρ ↦ by
        rw [← fullMoment_apply, ← parityMoment_apply, ← bessisParityMoment_apply]
        exact hpar_van ρ hρ
  exact ⟨hpar_van, hmom_lt, Υ, hΥ_even, hΥ_cd, hΥ_dec, funext hΥ_deriv⟩

/-- Parity obstruction for odd-parity states (`σ_star = 1`): if `Ψ` is nontrivial (`∃ x, Ψ x ≠ 0`)
and odd (`Ψ (-x) = -Ψ x`), then for any `n_star : ℕ`, no odd `C^{2 * n_star + 3}` function `Υ`
satisfies `iteratedDeriv (2 * n_star + 3) Υ = bessisPhi g b Ψ`.
-/
theorem not_exists_odd_antiderivative_of_non_qes_odd_state {g b : ℝ} {Ψ : ℝ → ℝ}
    (n_star : ℕ)
    (hpar : ∀ x : ℝ, Ψ (-x) = -Ψ x)
    (hne : ∃ x : ℝ, Ψ x ≠ 0) :
    ¬ ∃ Υ : ℝ → ℝ, (∀ x : ℝ, Υ (-x) = -Υ x) ∧
      ContDiff ℝ (2 * n_star + 3) Υ ∧
      ∀ x : ℝ, iteratedDeriv (2 * n_star + 3) Υ x = bessisPhi g b Ψ x := by
  rintro ⟨Υ, hΥ_odd, hΥ_cd, hΥ_deriv⟩
  have hpar1 : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ 1 * Ψ x := fun x ↦ by simp [hpar x]
  have hΥ_odd1 : ∀ x : ℝ, Υ (-x) = (-1 : ℝ) ^ 1 * Υ x := fun x ↦ by simp [hΥ_odd x]
  have hzero := MeasureTheory.eq_zero_of_iteratedDeriv_eq_of_odd_order_parity
    (bessisPhi_parity hpar1) hΥ_odd1 hΥ_cd hΥ_deriv rfl
  obtain ⟨x, hx⟩ := hne
  have hΦx : bessisPhi g b Ψ x = 0 := hzero x
  rw [bessisPhi_apply] at hΦx
  exact hx ((mul_eq_zero.mp hΦx).resolve_left (sexticAsymp_pos g b 4 x).ne')

end Papers.arxiv_1402_5868

end
