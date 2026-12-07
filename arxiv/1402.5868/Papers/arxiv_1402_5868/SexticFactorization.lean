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
public import Papers.arxiv_1402_5868.SexticPsi
public import Papers.arxiv_1402_5868.SexticBessis
public import Papers.arxiv_1402_5868.SexticConfig

import Papers.arxiv_1402_5868.OppqGeneral

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# OPPQ-$\Phi$ Quantization and Exact $2 \times 2$ Determinant Factorization

This module formalizes under standard Lean axioms the Orthogonal Polynomial Projection
Quantization (OPPQ-$\Phi$) analysis in the Bessis representation $\Phi(x) = \mathcal{A}(x)\Psi(x)$
for both non-QES and quasi-exactly solvable (QES) eigenstates of the sextic anharmonic oscillator
$V(x) = g x^6 + b x^4 + m x^2$:

1. **Bessis half-line weight, orthonormal basis, and Approach-I / non-QES relations**:
   the squared-asymptotic half-line parity weight `bessisPhiWeight`, its monic orthogonal
   polynomial system `bessisPhiWeight_orthogonal`, orthonormal expansion coefficients
   `bessisOrthonormalCoeff`, the $m_s = 0$ non-QES and opposite-parity moment relation
   `bessis_non_qes_moment_eq` and `bessis_opposite_parity_moment_eq`, and the Approach-I QES
   projection vanishing `bessis_approach_one_projection_vanishes` and higher-moment recursion
   `bessis_approach_one_moment_recurrence`.
2. **Two-column ($m_s = 1$) tail polynomials and moment-reduction matrix**:
   the tail multiplier sequences `bessisTailPolyA`
   ($\mathcal{N}_{E,\sigma_*}(n_* + 1 + k, n_* + 1)$) and `bessisTailPolyB`
   ($\mathcal{N}_{E,\sigma_*}(n_* + 1 + k, n_*)$), the $2$-column polynomial moment matrix
   `bessisMomentPolyMatrix`, the exact moment reduction identity
   `bessisMomentPolyMatrix_moment_eq`, and the same-parity non-QES reduction
   `bessis_same_parity_non_qes_moment_eq`.
3. **Distinct real roots and exact $2 \times 2$ OPPQ determinant factorization**:
   positivity `bessisMonicGamma_pos_of_qes` of the off-diagonal monic recurrence coefficients,
   Sturm interlacing showing `bessisEnergyPoly g b m σ_star (n_star + 1)` has degree $n_* + 1$,
   nonzero leading coefficient, and $n_* + 1$ strictly increasing real roots
   `bessisEnergyPoly_distinct_roots`, root equivalence
   `bessisEnergyPoly_eval_eq_zero_iff_configSeriesPoly`, annihilation of the $2 \times 2$ OPPQ
   determinant at every QES root (`sextic_two_by_two_det_eval_eq_zero_of_root` and
   `sextic_two_by_two_det_eval_eq_zero_of_config_root`), and exact polynomial-ring divisibility
   and quotient factorization (`sextic_two_by_two_factorization` and
   `sextic_two_by_two_factorization_eq_mul`) for all $N \ge n_* + 1$.

## Main declarations

* `Papers.arxiv_1402_5868.bessisPhiWeight`, `bessisPhiWeight_def`, `bessisPhiWeight_apply`,
  `bessisPhiWeight_orthogonal`: Bessis half-line parity weight and Gram--Schmidt orthogonal
  polynomials on $(0, \infty)$.
* `Papers.arxiv_1402_5868.bessisOrthonormalCoeff`, `bessisOrthonormalCoeff_def`,
  `bessisOrthonormalCoeff_apply`: orthonormal polynomial coefficients in the squared coordinate
  $\xi = x^2$.
* `Papers.arxiv_1402_5868.bessis_non_qes_moment_eq`,
  `Papers.arxiv_1402_5868.bessis_opposite_parity_moment_eq`,
  `Papers.arxiv_1402_5868.bessis_approach_one_projection_vanishes`,
  `Papers.arxiv_1402_5868.bessis_approach_one_moment_recurrence`: non-QES $m_s = 0$ moment
  relation and Approach-I QES projection vanishing and higher-moment recursion.
* `Papers.arxiv_1402_5868.bessisTailPolyA`, `bessisTailPolyA_zero`, `bessisTailPolyA_one`,
  `bessisTailPolyA_add_two`, `bessisTailPolyA_def`, `Papers.arxiv_1402_5868.bessisTailPolyB`,
  `bessisTailPolyB_zero`, `bessisTailPolyB_one`, `bessisTailPolyB_add_two`,
  `bessisTailPolyB_def`: tail-moment multiplier polynomials for $\rho \ge n_* + 1$.
* `Papers.arxiv_1402_5868.bessisMomentPolyMatrix`, `bessisMomentPolyMatrix_def`,
  `bessisMomentPolyMatrix_apply`, `Papers.arxiv_1402_5868.bessisMomentPolyMatrix_moment_eq`,
  `Papers.arxiv_1402_5868.bessis_same_parity_non_qes_moment_eq`: two-column polynomial moment
  reduction matrix and moment identities for QES and same-parity non-QES states.
* `Papers.arxiv_1402_5868.bessisMonicGamma_pos_of_qes`,
  `Papers.arxiv_1402_5868.bessisEnergyPoly_distinct_roots`,
  `Papers.arxiv_1402_5868.bessisEnergyPoly_eval_eq_zero_iff_configSeriesPoly`,
  `Papers.arxiv_1402_5868.sextic_two_by_two_det_eval_eq_zero_of_root`,
  `Papers.arxiv_1402_5868.sextic_two_by_two_det_eval_eq_zero_of_config_root`,
  `Papers.arxiv_1402_5868.sextic_two_by_two_factorization`,
  `Papers.arxiv_1402_5868.sextic_two_by_two_factorization_eq_mul`: distinct real QES roots and
  exact polynomial factorization of the $2 \times 2$ OPPQ determinant.

## Source correspondence

Section 5 and Section 5.1, Eqs. (48)--(63) (with Section 4.1 Eq. (38), Section 4.2 Table 7,
Section 4.3 Eq. (44), and Section 5 Table 8) of `arXiv:1402.5868v1`:

* Eqs. (48)--(51): `bessisPhiWeight`, `bessisPhiWeight_orthogonal`, `bessisOrthonormalCoeff`.
* Eq. (52): `bessis_non_qes_moment_eq`, `bessis_opposite_parity_moment_eq`,
  `bessis_same_parity_non_qes_moment_eq`.
* Eq. (53): `bessis_approach_one_projection_vanishes`, `bessis_approach_one_moment_recurrence`.
* Eqs. (54)--(61): `bessisTailPolyA`, `bessisTailPolyB`, `bessisMomentPolyMatrix`,
  `bessisMomentPolyMatrix_moment_eq`.
* Eqs. (62)--(63): `bessisEnergyPoly_distinct_roots`, `sextic_two_by_two_det_eval_eq_zero_of_root`,
  `sextic_two_by_two_factorization`, `sextic_two_by_two_factorization_eq_mul`.

## Formalization notes

In Section 5.1, Eq. (54) of `arXiv:1402.5868v1` (`main.tex` line 848) writes
$C_1(\rho + 1) = m - b^2 / (4g) + \sqrt{g}(4\rho + 3 + \sigma_*)$, omitting the factor of $2$ in
$2\sigma_*$ present in Section 4.1 Eq. (38) and Section 4.3 Eq. (44). This formalization uses the
exact Eq. (38)/(44) coefficient
`bessisC1 g b m σ_star (ρ + 1) = m - b^2 / (4 * g) + Real.sqrt g * (4 * ρ + 3 + 2 * σ_star)`.
In Section 5, Eq. (52) (`main.tex` line 817) also writes $\Xi_{N;i}^{(N)}$ in place of
$\Xi_{\sigma;i}^{(N)}$; our OPPQ identities use the parity-indexed basis coefficients.
-/

public section

open Finset Filter MeasureTheory Polynomial Real
open scoped Matrix Topology

namespace Papers.arxiv_1402_5868

/-! ### 1. Bessis Half-Line Weight, Orthonormal Basis & Approach-I / Non-QES Relations -/

/-- The Bessis half-line weight
`W_σ(ξ) = ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 2 (Real.sqrt ξ)` in the squared coordinate
`ξ = x ^ 2`. -/
@[expose]
noncomputable def bessisPhiWeight (g b : ℝ) (σ : ℕ) (ξ : ℝ) : ℝ :=
  ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 2 (Real.sqrt ξ)

/-- Definitional unfolding of `bessisPhiWeight`. -/
theorem bessisPhiWeight_def (g b : ℝ) (σ : ℕ) (ξ : ℝ) :
    bessisPhiWeight g b σ ξ = ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 2 (Real.sqrt ξ) :=
  rfl

/-- Application formula for `bessisPhiWeight`. -/
@[simp, grind =]
theorem bessisPhiWeight_apply (g b : ℝ) (σ : ℕ) (ξ : ℝ) :
    bessisPhiWeight g b σ ξ = ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 2 (Real.sqrt ξ) :=
  rfl

private lemma sexticAsymp_two_eq_four {g : ℝ} (hg : 0 < g) (b x : ℝ) :
    sexticAsymp g b 2 x = sexticAsymp (4 * g) (4 * b) 4 x := by
  simp only [sexticAsymp_apply]
  have hsqrt : Real.sqrt (4 * g) = 2 * Real.sqrt g := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hbg : (4 * b) / (4 * g) = b / g := by
    field_simp [hg.ne']
  rw [hsqrt, hbg]
  ring_nf

private lemma bessisPhiWeight_eq_sexticHalfLineWeight {g : ℝ} (hg : 0 < g) (b : ℝ) (σ : ℕ) :
    bessisPhiWeight g b σ = sexticHalfLineWeight (4 * g) (4 * b) σ := by
  ext ξ
  rw [bessisPhiWeight_apply, sexticHalfLineWeight_apply, sexticAsymp_two_eq_four hg]

/-- Existence of the monic orthogonal polynomial sequence on `Set.Ioi 0` for the Bessis half-line
weight `bessisPhiWeight g b σ` when `0 < g` and `σ ∈ {0, 1}`. -/
theorem bessisPhiWeight_orthogonal {g b : ℝ} {σ : ℕ}
    (hg : 0 < g) (hσ : σ = 0 ∨ σ = 1) :
    Polynomial.IsMonicOrthogonalOn (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ)
      (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ))
      (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ)) := by
  rw [bessisPhiWeight_eq_sexticHalfLineWeight hg b σ]
  exact sexticHalfLineWeight_orthogonal (by positivity : 0 < 4 * g) hσ

/-- Coefficient `Ξ_{σ;i}^{(j)}` of `ξ ^ i` in the `j`-th orthonormal polynomial for the Bessis
half-line weight `bessisPhiWeight g b σ` on `Set.Ioi 0`. -/
@[expose]
noncomputable def bessisOrthonormalCoeff (g b : ℝ) (σ j i : ℕ) : ℝ :=
  (Polynomial.orthonormalPoly
    (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ))
    (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ)) j).coeff i

/-- Definitional unfolding of `bessisOrthonormalCoeff`. -/
theorem bessisOrthonormalCoeff_def (g b : ℝ) (σ j i : ℕ) :
    bessisOrthonormalCoeff g b σ j i =
      (Polynomial.orthonormalPoly
        (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ))
        (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ)) j).coeff i :=
  rfl

/-- Application formula for `bessisOrthonormalCoeff`. -/
@[simp, grind =]
theorem bessisOrthonormalCoeff_apply (g b : ℝ) (σ j i : ℕ) :
    bessisOrthonormalCoeff g b σ j i =
      (Polynomial.orthonormalPoly
        (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ))
        (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ)) j).coeff i :=
  rfl

/-- Non-QES Bessis moment relation: whenever `bessisC1 g b m σ (k + 1) ≠ 0` for all `k < ρ`
(covering both non-QES potentials and states of opposite parity `σ ≠ σ_star` under
`IsSexticQesParams g b m n_star σ_star`), every parity moment `bessisParityMoment g b Ψ σ ρ` is
proportional to `bessisParityMoment g b Ψ σ 0` via `(bessisLambdaPoly g b m σ ρ).eval E`. -/
theorem bessis_non_qes_moment_eq {g b m E : ℝ} {Ψ : ℝ → ℝ} {σ ρ : ℕ}
    (hg : 0 < g) (hΨ : IsSexticEigenstate g b m E Ψ) (hσ : σ = 0 ∨ σ = 1)
    (hC1 : ∀ k < ρ, bessisC1 g b m σ (k + 1) ≠ 0) :
    bessisParityMoment g b Ψ σ ρ =
      (bessisLambdaPoly g b m σ ρ).eval E * bessisParityMoment g b Ψ σ 0 :=
  bessisParityMoment_eq_eval_lambda hg hΨ hσ hC1

/-- Opposite-parity specialization: under `IsSexticQesParams g b m n_star σ_star`, any eigenstate
of opposite parity `σ ∈ {0, 1}` (`σ ≠ σ_star`) satisfies
`bessisParityMoment g b Ψ σ ρ = (bessisLambdaPoly g b m σ ρ).eval E * bessisParityMoment g b Ψ σ 0`
for every `ρ : ℕ`. -/
theorem bessis_opposite_parity_moment_eq {g b m E : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star σ : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hΨ : IsSexticEigenstate g b m E Ψ)
    (hσ : σ = 0 ∨ σ = 1) (hne : σ ≠ σ_star) (ρ : ℕ) :
    bessisParityMoment g b Ψ σ ρ =
      (bessisLambdaPoly g b m σ ρ).eval E * bessisParityMoment g b Ψ σ 0 :=
  bessis_non_qes_moment_eq hqes.2.1 hΨ hσ fun k _ hk ↦
    hne ((bessisC1_eq_zero_iff_of_qes hqes hσ (k + 1)).mp hk).1

private lemma bessisHalfLinePhi_eq_mul_weight {g b : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    {P_d : ℝ[X]}
    (hform : ∀ x : ℝ, Ψ x = x ^ σ * P_d.eval (x ^ 2) * sexticAsymp g b 4 x) :
    ∀ ξ ∈ Set.Ioi (0 : ℝ),
      bessisHalfLinePhi g b σ Ψ ξ = P_d.eval ξ * bessisPhiWeight g b σ ξ := by
  intro ξ hξ
  have hξ_pos : 0 < ξ := Set.mem_Ioi.mp hξ
  rw [bessisHalfLinePhi_apply, sexticHalfLinePsi_apply, bessisPhi_apply,
    hform (Real.sqrt ξ), Real.sq_sqrt hξ_pos.le, bessisPhiWeight_apply]
  have hrpow_sqrt : (Real.sqrt ξ) ^ σ = ξ ^ ((σ : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ σ, ← Real.rpow_mul hξ_pos.le]
    congr 1
    ring
  have hrpow_mul : ξ ^ (((σ : ℝ) - 1) / 2) * ξ ^ ((σ : ℝ) / 2) = ξ ^ ((σ : ℝ) - 1 / 2) := by
    rw [← Real.rpow_add hξ_pos]
    congr 1
    ring
  have hsq : sexticAsymp g b 4 (Real.sqrt ξ) * sexticAsymp g b 4 (Real.sqrt ξ) =
      sexticAsymp g b 2 (Real.sqrt ξ) := by
    rw [← sq, sexticAsymp_sq_eq]
  calc
    ξ ^ (((σ : ℝ) - 1) / 2) *
        (sexticAsymp g b 4 (Real.sqrt ξ) *
          ((Real.sqrt ξ) ^ σ * P_d.eval ξ * sexticAsymp g b 4 (Real.sqrt ξ)))
        = P_d.eval ξ * ((ξ ^ (((σ : ℝ) - 1) / 2) * (Real.sqrt ξ) ^ σ) *
            (sexticAsymp g b 4 (Real.sqrt ξ) * sexticAsymp g b 4 (Real.sqrt ξ))) := by
          ring
    _ = P_d.eval ξ * (ξ ^ ((σ : ℝ) - 1 / 2) * sexticAsymp g b 2 (Real.sqrt ξ)) := by
          rw [hrpow_sqrt, hrpow_mul, hsq]

private lemma bessisHalfLinePhi_rpow_integrand_fact {g b : ℝ} {Ψ : ℝ → ℝ} {σ : ℕ}
    (hσ : σ = 0 ∨ σ = 1) (ρ : ℕ) {x : ℝ} (hx : 0 < x) :
    ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
        ((x ^ (2 : ℝ)) ^ ρ * bessisHalfLinePhi g b σ Ψ (x ^ (2 : ℝ))) =
      2 * (x ^ (2 * ρ + σ) * bessisPhi g b Ψ x) := by
  have hrpow_half : (x ^ (2 : ℝ)) ^ (((σ : ℝ) - 1) / 2) = x ^ ((σ : ℝ) - 1) := by
    rw [← Real.rpow_mul hx.le]
    congr 1
    ring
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

private lemma bessisParityMoment_eq_halfLine_integral_of_qes_form {g b : ℝ} {Ψ : ℝ → ℝ}
    {σ : ℕ} {P_d : ℝ[X]}
    (hg : 0 < g) (hσ : σ = 0 ∨ σ = 1)
    (hform : ∀ x : ℝ, Ψ x = x ^ σ * P_d.eval (x ^ 2) * sexticAsymp g b 4 x) (ρ : ℕ) :
    bessisParityMoment g b Ψ σ ρ =
        ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ ρ * bessisHalfLinePhi g b σ Ψ ξ ∧
      IntegrableOn (fun ξ : ℝ ↦ ξ ^ ρ * bessisHalfLinePhi g b σ Ψ ξ) (Set.Ioi (0 : ℝ)) := by
  have hPhi_int : ∀ p : ℕ, Integrable (fun x : ℝ ↦ x ^ p * bessisPhi g b Ψ x) := by
    intro p
    have hfun : (fun x : ℝ ↦ x ^ p * bessisPhi g b Ψ x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (P_d.natDegree + 1),
          P_d.coeff k * (x ^ (p + σ + 2 * k) * sexticAsymp g b 2 x) := by
      ext x
      rw [bessisPhi_apply, hform x, P_d.eval_eq_sum_range]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : sexticAsymp g b 4 x * sexticAsymp g b 4 x = sexticAsymp g b 2 x := by
        rw [← sq, sexticAsymp_sq_eq]
      rw [← pow_mul]
      calc
        x ^ p * (sexticAsymp g b 4 x * (x ^ σ * (P_d.coeff k * x ^ (2 * k)) *
            sexticAsymp g b 4 x))
            = P_d.coeff k * ((x ^ p * x ^ σ * x ^ (2 * k)) *
                (sexticAsymp g b 4 x * sexticAsymp g b 4 x)) := by
              ring
        _ = P_d.coeff k * (x ^ (p + σ + 2 * k) * sexticAsymp g b 2 x) := by
              rw [hsq, ← pow_add, ← pow_add]
    rw [hfun]
    exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
      (integrable_pow_mul_sexticAsymp hg two_pos b (p + σ + 2 * k)).const_mul _
  have hparity : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ σ * Ψ x := fun x ↦ by
    rw [hform (-x), hform x, neg_pow, neg_sq, sexticAsymp_even]
    ring
  let f : ℝ → ℝ := fun x ↦ x ^ (2 * ρ + σ) * bessisPhi g b Ψ x
  have hf_int : Integrable f := hPhi_int (2 * ρ + σ)
  have hf_even : ∀ x : ℝ, f (-x) = f x := fun x ↦ by
    change (-x) ^ (2 * ρ + σ) * bessisPhi g b Ψ (-x) = x ^ (2 * ρ + σ) * bessisPhi g b Ψ x
    rw [bessisPhi_parity hparity x, neg_pow]
    have hsign : (-1 : ℝ) ^ (2 * ρ + σ) * (-1 : ℝ) ^ σ = 1 := by
      rw [← pow_add, show 2 * ρ + σ + σ = 2 * (ρ + σ) by ring, pow_mul]
      norm_num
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
      fun x hx ↦ bessisHalfLinePhi_rpow_integrand_fact hσ ρ hx
  refine ⟨?_, ?_⟩
  · rw [← hrpow, hcongr, MeasureTheory.integral_const_mul, hsplit, bessisParityMoment_apply,
      parityMoment_apply, fullMoment_apply]
  · have himg : (· ^ (2 : ℝ)) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext ξ
      rw [Set.mem_image]
      refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ Real.rpow_pos_of_pos hx 2, fun hξ ↦
        ⟨ξ ^ ((1 : ℝ) / 2), Real.rpow_pos_of_pos hξ _,
          by rw [← Real.rpow_mul (Set.mem_Ioi.mp hξ).le]; norm_num⟩⟩
    rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp hx).ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn two_ne_zero).mono fun _ hx ↦ (Set.mem_Ioi.mp hx).le)]
    refine (hf_int.const_mul 2).integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    rw [abs_of_pos (by positivity : 0 < (2 : ℝ) * x ^ ((2 : ℝ) - 1))]
    exact (bessisHalfLinePhi_rpow_integrand_fact hσ ρ hx_pos).symm

/-- Approach I QES projection vanishing: for a QES wave function
`Ψ x = x ^ σ_star * P_d.eval (x ^ 2) * sexticAsymp g b 4 x` (`P_d = 0 ∨ P_d.natDegree ≤ n_star`),
all orthogonal projections of `bessisHalfLinePhi g b σ_star Ψ` onto the orthonormal polynomials of
`bessisPhiWeight g b σ_star` of order `n_star + q` (`q ≥ 1`) vanish identically. -/
theorem bessis_approach_one_projection_vanishes {g b : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star : ℕ} {P_d : ℝ[X]}
    (hg : 0 < g) (hσ : σ_star = 0 ∨ σ_star = 1)
    (hform : ∀ x : ℝ, Ψ x = x ^ σ_star * P_d.eval (x ^ 2) * sexticAsymp g b 4 x)
    (hdeg : P_d = 0 ∨ P_d.natDegree ≤ n_star) :
    ∀ q : ℕ, 1 ≤ q →
      Polynomial.orthoProjCoeff (Set.Ioi (0 : ℝ))
        (Polynomial.orthonormalPoly
          (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ_star))
          (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ_star)))
        (bessisHalfLinePhi g b σ_star Ψ) (n_star + q) = 0 := by
  intro q hq
  have hO := (bessisPhiWeight_orthogonal (b := b) hg hσ).isOrthonormalOn_orthonormalPoly
  exact qes_projection_vanishes hO (bessisHalfLinePhi_eq_mul_weight hform) hdeg
    (n_star + q) (by omega)

/-- Approach I QES higher-moment recursion: for a QES wave function
`Ψ x = x ^ σ_star * P_d.eval (x ^ 2) * sexticAsymp g b 4 x` (`P_d = 0 ∨ P_d.natDegree ≤ n_star`),
every higher parity moment `bessisParityMoment g b Ψ σ_star (n_star + q)` (`q ≥ 1`) is
determined recursively by the lower-order moments via the orthonormal polynomial coefficients
`bessisOrthonormalCoeff g b σ_star`. -/
theorem bessis_approach_one_moment_recurrence {g b : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star : ℕ} {P_d : ℝ[X]}
    (hg : 0 < g) (hσ : σ_star = 0 ∨ σ_star = 1)
    (hform : ∀ x : ℝ, Ψ x = x ^ σ_star * P_d.eval (x ^ 2) * sexticAsymp g b 4 x)
    (hdeg : P_d = 0 ∨ P_d.natDegree ≤ n_star) :
    ∀ q : ℕ, 1 ≤ q →
      bessisParityMoment g b Ψ σ_star (n_star + q) =
        -(bessisOrthonormalCoeff g b σ_star (n_star + q) (n_star + q))⁻¹ *
          ∑ i ∈ Finset.range (n_star + q),
            bessisOrthonormalCoeff g b σ_star (n_star + q) i *
              bessisParityMoment g b Ψ σ_star i := by
  intro q hq
  have hO := (bessisPhiWeight_orthogonal (b := b) hg hσ).isOrthonormalOn_orthonormalPoly
  have hΦm : MeasureTheory.AEStronglyMeasurable (bessisHalfLinePhi g b σ_star Ψ)
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h0 :=
      (bessisParityMoment_eq_halfLine_integral_of_qes_form hg hσ hform 0).2.aestronglyMeasurable
    simpa only [pow_zero, one_mul] using h0
  have hrec := qes_moment_recurrence hO hΦm (bessisHalfLinePhi_eq_mul_weight hform) hdeg
    (n_star + q) (by omega)
  have hmom : ∀ k : ℕ,
      ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ k * bessisHalfLinePhi g b σ_star Ψ ξ =
        bessisParityMoment g b Ψ σ_star k :=
    fun k ↦ (bessisParityMoment_eq_halfLine_integral_of_qes_form hg hσ hform k).1.symm
  rw [hmom (n_star + q)] at hrec
  rw [hrec]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hmom i, bessisOrthonormalCoeff_apply]

/-! ### 2. Two-Column (`m_s = 1`) Tail Polynomials & Moment-Reduction Matrix -/

/-- First tail-moment multiplier sequence `N_{E,σ_*}(n_* + 1 + k, n_* + 1)` expressing the
`v_{σ_*}(n_* + 1)` component of `v_{σ_*}(n_* + 1 + k)` for `k : ℕ`. -/
@[expose]
noncomputable def bessisTailPolyA (g b m : ℝ) (n_star σ_star : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 =>
      Polynomial.C ((bessisC1 g b m σ_star (n_star + 2))⁻¹) *
        (Polynomial.X -
          Polynomial.C ((b / Real.sqrt g) *
            (2 * ((n_star + 1 : ℕ) : ℝ) + 1 / 2 + (σ_star : ℝ))))
  | k + 2 =>
      Polynomial.C ((bessisC1 g b m σ_star (n_star + k + 3))⁻¹) *
        ((Polynomial.X -
            Polynomial.C ((b / Real.sqrt g) *
              (2 * ((n_star + k + 2 : ℕ) : ℝ) + 1 / 2 + (σ_star : ℝ)))) *
          bessisTailPolyA g b m n_star σ_star (k + 1) +
          Polynomial.C (bessisCm1 σ_star (n_star + k + 2)) *
            bessisTailPolyA g b m n_star σ_star k)

/-- Zero-index value `bessisTailPolyA g b m n_star σ_star 0 = 1`. -/
@[simp, grind =]
theorem bessisTailPolyA_zero (g b m : ℝ) (n_star σ_star : ℕ) :
    bessisTailPolyA g b m n_star σ_star 0 = 1 :=
  rfl

/-- First-index value `bessisTailPolyA g b m n_star σ_star 1`. -/
@[simp, grind =]
theorem bessisTailPolyA_one (g b m : ℝ) (n_star σ_star : ℕ) :
    bessisTailPolyA g b m n_star σ_star 1 =
      Polynomial.C ((bessisC1 g b m σ_star (n_star + 2))⁻¹) *
        (Polynomial.X -
          Polynomial.C ((b / Real.sqrt g) *
            (2 * ((n_star + 1 : ℕ) : ℝ) + 1 / 2 + (σ_star : ℝ)))) :=
  rfl

/-- Recurrence relation for `bessisTailPolyA` at index `k + 2`. -/
@[simp, grind =]
theorem bessisTailPolyA_add_two (g b m : ℝ) (n_star σ_star k : ℕ) :
    bessisTailPolyA g b m n_star σ_star (k + 2) =
      Polynomial.C ((bessisC1 g b m σ_star (n_star + k + 3))⁻¹) *
        ((Polynomial.X -
            Polynomial.C ((b / Real.sqrt g) *
              (2 * ((n_star + k + 2 : ℕ) : ℝ) + 1 / 2 + (σ_star : ℝ)))) *
          bessisTailPolyA g b m n_star σ_star (k + 1) +
          Polynomial.C (bessisCm1 σ_star (n_star + k + 2)) *
            bessisTailPolyA g b m n_star σ_star k) :=
  rfl

/-- Definitional unfolding of `bessisTailPolyA`. -/
theorem bessisTailPolyA_def (g b m : ℝ) (n_star σ_star k : ℕ) :
    bessisTailPolyA g b m n_star σ_star k =
      match k with
      | 0 => 1
      | 1 =>
          Polynomial.C ((bessisC1 g b m σ_star (n_star + 2))⁻¹) *
            (Polynomial.X -
              Polynomial.C ((b / Real.sqrt g) *
                (2 * ((n_star + 1 : ℕ) : ℝ) + 1 / 2 + (σ_star : ℝ))))
      | j + 2 =>
          Polynomial.C ((bessisC1 g b m σ_star (n_star + j + 3))⁻¹) *
            ((Polynomial.X -
                Polynomial.C ((b / Real.sqrt g) *
                  (2 * ((n_star + j + 2 : ℕ) : ℝ) + 1 / 2 + (σ_star : ℝ)))) *
              bessisTailPolyA g b m n_star σ_star (j + 1) +
              Polynomial.C (bessisCm1 σ_star (n_star + j + 2)) *
                bessisTailPolyA g b m n_star σ_star j) := by
  rcases k with _ | _ | j <;> rfl

/-- Second tail-moment multiplier sequence `N_{E,σ_*}(n_* + 1 + k, n_*)` expressing the
`v_{σ_*}(n_*)` component of `v_{σ_*}(n_* + 1 + k)` for `k : ℕ`. -/
@[expose]
noncomputable def bessisTailPolyB (g b m : ℝ) (n_star σ_star : ℕ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 =>
      Polynomial.C
        (bessisCm1 σ_star (n_star + 1) / bessisC1 g b m σ_star (n_star + 2))
  | k + 2 =>
      Polynomial.C ((bessisC1 g b m σ_star (n_star + k + 3))⁻¹) *
        ((Polynomial.X -
            Polynomial.C ((b / Real.sqrt g) *
              (2 * ((n_star + k + 2 : ℕ) : ℝ) + 1 / 2 + (σ_star : ℝ)))) *
          bessisTailPolyB g b m n_star σ_star (k + 1) +
          Polynomial.C (bessisCm1 σ_star (n_star + k + 2)) *
            bessisTailPolyB g b m n_star σ_star k)

/-- Zero-index value `bessisTailPolyB g b m n_star σ_star 0 = 0`. -/
@[simp, grind =]
theorem bessisTailPolyB_zero (g b m : ℝ) (n_star σ_star : ℕ) :
    bessisTailPolyB g b m n_star σ_star 0 = 0 :=
  rfl

/-- First-index value `bessisTailPolyB g b m n_star σ_star 1`. -/
@[simp, grind =]
theorem bessisTailPolyB_one (g b m : ℝ) (n_star σ_star : ℕ) :
    bessisTailPolyB g b m n_star σ_star 1 =
      Polynomial.C
        (bessisCm1 σ_star (n_star + 1) / bessisC1 g b m σ_star (n_star + 2)) :=
  rfl

/-- Recurrence relation for `bessisTailPolyB` at index `k + 2`. -/
@[simp, grind =]
theorem bessisTailPolyB_add_two (g b m : ℝ) (n_star σ_star k : ℕ) :
    bessisTailPolyB g b m n_star σ_star (k + 2) =
      Polynomial.C ((bessisC1 g b m σ_star (n_star + k + 3))⁻¹) *
        ((Polynomial.X -
            Polynomial.C ((b / Real.sqrt g) *
              (2 * ((n_star + k + 2 : ℕ) : ℝ) + 1 / 2 + (σ_star : ℝ)))) *
          bessisTailPolyB g b m n_star σ_star (k + 1) +
          Polynomial.C (bessisCm1 σ_star (n_star + k + 2)) *
            bessisTailPolyB g b m n_star σ_star k) :=
  rfl

/-- Definitional unfolding of `bessisTailPolyB`. -/
theorem bessisTailPolyB_def (g b m : ℝ) (n_star σ_star k : ℕ) :
    bessisTailPolyB g b m n_star σ_star k =
      match k with
      | 0 => 0
      | 1 =>
          Polynomial.C
            (bessisCm1 σ_star (n_star + 1) / bessisC1 g b m σ_star (n_star + 2))
      | j + 2 =>
          Polynomial.C ((bessisC1 g b m σ_star (n_star + j + 3))⁻¹) *
            ((Polynomial.X -
                Polynomial.C ((b / Real.sqrt g) *
                  (2 * ((n_star + j + 2 : ℕ) : ℝ) + 1 / 2 + (σ_star : ℝ)))) *
              bessisTailPolyB g b m n_star σ_star (j + 1) +
              Polynomial.C (bessisCm1 σ_star (n_star + j + 2)) *
                bessisTailPolyB g b m n_star σ_star j) := by
  rcases k with _ | _ | j <;> rfl

/-- Two-column polynomial moment-reduction matrix `M_{E,σ_*}(i, ℓ)` expressing every
parity moment `v_{σ_*}(i)` as `M_{E,σ_*}(i, 0) * v_{σ_*}(0) +
M_{E,σ_*}(i, n_* + 1) * v_{σ_*}(n_* + 1)` under `IsSexticQesParams g b m n_star σ_star`. -/
@[expose]
noncomputable def bessisMomentPolyMatrix (g b m : ℝ) (n_star σ_star i : ℕ)
    (ℓ : Fin 2) : ℝ[X] :=
  if i ≤ n_star then
    if ℓ = 0 then bessisLambdaPoly g b m σ_star i else 0
  else
    if ℓ = 0 then
      bessisTailPolyB g b m n_star σ_star (i - (n_star + 1)) *
        bessisLambdaPoly g b m σ_star n_star
    else
      bessisTailPolyA g b m n_star σ_star (i - (n_star + 1))

/-- Definitional unfolding of `bessisMomentPolyMatrix`. -/
theorem bessisMomentPolyMatrix_def (g b m : ℝ) (n_star σ_star i : ℕ) (ℓ : Fin 2) :
    bessisMomentPolyMatrix g b m n_star σ_star i ℓ =
      if i ≤ n_star then
        if ℓ = 0 then bessisLambdaPoly g b m σ_star i else 0
      else
        if ℓ = 0 then
          bessisTailPolyB g b m n_star σ_star (i - (n_star + 1)) *
            bessisLambdaPoly g b m σ_star n_star
        else
          bessisTailPolyA g b m n_star σ_star (i - (n_star + 1)) :=
  rfl

/-- Application formula for `bessisMomentPolyMatrix`. -/
@[simp, grind =]
theorem bessisMomentPolyMatrix_apply (g b m : ℝ) (n_star σ_star i : ℕ) (ℓ : Fin 2) :
    bessisMomentPolyMatrix g b m n_star σ_star i ℓ =
      if i ≤ n_star then
        if ℓ = 0 then bessisLambdaPoly g b m σ_star i else 0
      else
        if ℓ = 0 then
          bessisTailPolyB g b m n_star σ_star (i - (n_star + 1)) *
            bessisLambdaPoly g b m σ_star n_star
        else
          bessisTailPolyA g b m n_star σ_star (i - (n_star + 1)) :=
  rfl

private lemma bessisC1_ne_zero_of_ne_qes {g b m : ℝ} {n_star σ_star k : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) (hk : k ≠ n_star + 1) :
    bessisC1 g b m σ_star k ≠ 0 := fun h0 ↦
  hk ((bessisC1_eq_zero_iff_of_qes hqes hqes.1 k).mp h0).2

private lemma bessisTailPoly_moment_eq {g b m E : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hΨ : IsSexticEigenstate g b m E Ψ) :
    ∀ k : ℕ,
      bessisParityMoment g b Ψ σ_star (n_star + 1 + k) =
        (bessisTailPolyB g b m n_star σ_star k).eval E *
            bessisParityMoment g b Ψ σ_star n_star +
          (bessisTailPolyA g b m n_star σ_star k).eval E *
            bessisParityMoment g b Ψ σ_star (n_star + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | j
    · simp
    · have hrec := bessis_parity_moment_equation hqes.2.1 hΨ hqes.1 (n_star + 1)
      have hne : bessisC1 g b m σ_star (n_star + 2) ≠ 0 :=
        bessisC1_ne_zero_of_ne_qes hqes (by omega)
      rw [← bessisC1_succ g b m σ_star (n_star + 1),
        show n_star + 1 + 1 = n_star + 2 by ring] at hrec
      rw [show n_star + 1 + 1 = n_star + 2 by ring, bessisTailPolyB_one, bessisTailPolyA_one]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        bessisCm1_apply]
      have hmul := congrArg ((bessisC1 g b m σ_star (n_star + 2))⁻¹ * ·) hrec
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, Nat.add_sub_cancel] at hmul
      linear_combination hmul
    · have hrec := bessis_parity_moment_equation hqes.2.1 hΨ hqes.1 (n_star + j + 2)
      have hne : bessisC1 g b m σ_star (n_star + j + 3) ≠ 0 :=
        bessisC1_ne_zero_of_ne_qes hqes (by omega)
      have ih1 := ih (j + 1) (by omega)
      have ih0 := ih j (by omega)
      rw [show n_star + 1 + (j + 1) = n_star + j + 2 by omega] at ih1
      rw [show n_star + 1 + j = n_star + j + 1 by omega] at ih0
      rw [← bessisC1_succ g b m σ_star (n_star + j + 2),
        show n_star + j + 2 + 1 = n_star + j + 3 by omega,
        show n_star + j + 2 - 1 = n_star + j + 1 by omega, ih1, ih0] at hrec
      rw [show n_star + 1 + (j + 2) = n_star + j + 3 by omega,
        bessisTailPolyB_add_two, bessisTailPolyA_add_two]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_X, bessisCm1_apply]
      have hmul := congrArg ((bessisC1 g b m σ_star (n_star + j + 3))⁻¹ * ·) hrec
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hmul
      linear_combination hmul

/-- Two-column polynomial moment reduction: under `IsSexticQesParams g b m n_star σ_star`, every
parity moment `bessisParityMoment g b Ψ σ_star i` of an eigenstate `Ψ` is expressed linearly in
terms of the two seed moments `bessisParityMoment g b Ψ σ_star 0` and
`bessisParityMoment g b Ψ σ_star (n_star + 1)` via `bessisMomentPolyMatrix`. -/
theorem bessisMomentPolyMatrix_moment_eq {g b m E : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hΨ : IsSexticEigenstate g b m E Ψ) :
    ∀ i : ℕ,
      bessisParityMoment g b Ψ σ_star i =
        (bessisMomentPolyMatrix g b m n_star σ_star i 0).eval E *
            bessisParityMoment g b Ψ σ_star 0 +
          (bessisMomentPolyMatrix g b m n_star σ_star i 1).eval E *
            bessisParityMoment g b Ψ σ_star (n_star + 1) := by
  intro i
  by_cases hi : i ≤ n_star
  · simp only [bessisMomentPolyMatrix_apply, hi, ↓reduceIte, one_ne_zero,
      Polynomial.eval_zero, zero_mul, add_zero]
    exact bessisParityMoment_eq_eval_lambda hqes.2.1 hΨ hqes.1
      fun k hk ↦ bessisC1_ne_zero_of_ne_qes hqes (by omega)
  · have hi_gt : n_star + 1 ≤ i := by omega
    have hi_eq : n_star + 1 + (i - (n_star + 1)) = i := Nat.add_sub_cancel' hi_gt
    simp only [bessisMomentPolyMatrix_apply, hi, ↓reduceIte, one_ne_zero, Polynomial.eval_mul]
    have htail := bessisTailPoly_moment_eq hqes hΨ (i - (n_star + 1))
    have hn_star : bessisParityMoment g b Ψ σ_star n_star =
        (bessisLambdaPoly g b m σ_star n_star).eval E * bessisParityMoment g b Ψ σ_star 0 :=
      bessisParityMoment_eq_eval_lambda hqes.2.1 hΨ hqes.1
        fun k hk ↦ bessisC1_ne_zero_of_ne_qes hqes (by omega)
    rw [hi_eq, hn_star] at htail
    linear_combination htail

/-- Same-parity non-QES moment reduction: under `IsSexticQesParams g b m n_star σ_star`, any
eigenstate `Ψ` whose energy `E` is not a root of `bessisEnergyPoly g b m σ_star (n_star + 1)`
satisfies `bessisParityMoment g b Ψ σ_star i = 0` for all `i ≤ n_star` and
`bessisParityMoment g b Ψ σ_star i = (bessisMomentPolyMatrix g b m n_star σ_star i 1).eval E *
bessisParityMoment g b Ψ σ_star (n_star + 1)` for all `i : ℕ`. -/
theorem bessis_same_parity_non_qes_moment_eq {g b m E : ℝ} {Ψ : ℝ → ℝ}
    {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hΨ : IsSexticEigenstate g b m E Ψ)
    (hnonqes : (bessisEnergyPoly g b m σ_star (n_star + 1)).eval E ≠ 0) :
    (∀ i ≤ n_star, bessisParityMoment g b Ψ σ_star i = 0) ∧
      ∀ i : ℕ,
        bessisParityMoment g b Ψ σ_star i =
          (bessisMomentPolyMatrix g b m n_star σ_star i 1).eval E *
            bessisParityMoment g b Ψ σ_star (n_star + 1) := by
  have hseed0 : bessisParityMoment g b Ψ σ_star 0 = 0 := by
    by_contra hne
    exact hnonqes (bessisParityMoment_qes_root_of_ne_zero hqes hΨ hne)
  refine ⟨bessisParityMoment_vanish_of_zero_seed hqes hΨ hseed0, fun i ↦ ?_⟩
  have hmom := bessisMomentPolyMatrix_moment_eq hqes hΨ i
  rw [hseed0, mul_zero, zero_add] at hmom
  exact hmom

/-! ### 3. Distinct Real Roots & Exact `2 × 2` OPPQ Determinant Factorization -/

/-- Strict positivity of the off-diagonal monic recurrence coefficients
`bessisMonicGamma g b m σ_star k` for all `1 ≤ k ≤ n_star` under
`IsSexticQesParams g b m n_star σ_star`. -/
theorem bessisMonicGamma_pos_of_qes {g b m : ℝ} {n_star σ_star k : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) (hk1 : 1 ≤ k) (hk2 : k ≤ n_star) :
    0 < bessisMonicGamma g b m σ_star k := by
  have hg : 0 < g := hqes.2.1
  have hσ : σ_star = 0 ∨ σ_star = 1 := hqes.1
  have h0 : bessisC1 g b m σ_star 0 ≠ 0 := bessisC1_ne_zero_of_ne_qes hqes (by omega)
  have hlt : ∀ j < k, bessisC1 g b m σ_star j ≠ 0 :=
    fun j hj ↦ bessisC1_ne_zero_of_ne_qes hqes (by omega)
  rw [bessisMonicGamma_apply, bessisMonicBeta_eq_bessisC1 h0 hlt]
  have hqes_div := (isSexticQesParams_iff_div hg hσ).mp hqes
  have hC1_neg : bessisC1 g b m σ_star k =
      -4 * Real.sqrt g * ((n_star + 1 - k : ℕ) : ℝ) := by
    rw [bessisC1_apply, Nat.cast_sub (by omega : k ≤ n_star + 1)]
    push_cast
    linarith
  have hCm1_pos : 0 < bessisCm1 σ_star k := by
    rw [bessisCm1_apply]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have h1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hσ0 : (0 : ℝ) ≤ (σ_star : ℝ) := Nat.cast_nonneg σ_star
    nlinarith
  have hsub_pos : (0 : ℝ) < ((n_star + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  rw [hC1_neg]
  have hprod : -bessisCm1 σ_star k * (-4 * Real.sqrt g * ((n_star + 1 - k : ℕ) : ℝ)) =
      bessisCm1 σ_star k * (4 * Real.sqrt g * ((n_star + 1 - k : ℕ) : ℝ)) := by
    ring
  rw [hprod]
  positivity

private noncomputable def shiftedMonicThreeTerm (α β : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (α 0)
  | k + 2 =>
      (Polynomial.X - Polynomial.C (α (k + 1))) * shiftedMonicThreeTerm α β (k + 1) -
        Polynomial.C (β k) * shiftedMonicThreeTerm α β k

@[simp]
private lemma shiftedMonicThreeTerm_zero (α β : ℕ → ℝ) :
    shiftedMonicThreeTerm α β 0 = 1 :=
  rfl

@[simp]
private lemma shiftedMonicThreeTerm_one (α β : ℕ → ℝ) :
    shiftedMonicThreeTerm α β 1 = Polynomial.X - Polynomial.C (α 0) :=
  rfl

@[simp]
private lemma shiftedMonicThreeTerm_add_two (α β : ℕ → ℝ) (k : ℕ) :
    shiftedMonicThreeTerm α β (k + 2) =
      (Polynomial.X - Polynomial.C (α (k + 1))) * shiftedMonicThreeTerm α β (k + 1) -
        Polynomial.C (β k) * shiftedMonicThreeTerm α β k :=
  rfl

private lemma shiftedMonicThreeTerm_monic_natDegree (α β : ℕ → ℝ) (m : ℕ) :
    (shiftedMonicThreeTerm α β m).Monic ∧ (shiftedMonicThreeTerm α β m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    · exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _⟩
    · obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨_, hd0⟩ := ih k (by omega)
      let lin : ℝ[X] := Polynomial.X - Polynomial.C (α (k + 1))
      have hxm : (lin * shiftedMonicThreeTerm α β (k + 1)).Monic :=
        (Polynomial.monic_X_sub_C _).mul hm1
      have hxd : (lin * shiftedMonicThreeTerm α β (k + 1)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hm1.ne_zero,
          Polynomial.natDegree_X_sub_C, hd1, add_comm]
      have hcd : (Polynomial.C (β k) * shiftedMonicThreeTerm α β k).natDegree <
          (lin * shiftedMonicThreeTerm α β (k + 1)).natDegree := by
        rw [hxd]
        exact (Polynomial.natDegree_C_mul_le (β k) _).trans_lt (by omega)
      rw [shiftedMonicThreeTerm_add_two]
      exact ⟨hxm.sub_of_left (Polynomial.degree_lt_degree hcd),
        (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hcd).trans hxd⟩

private lemma exists_root_Ioo_of_mul_neg_fact {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hneg : f a * f b < 0) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with ha | ha
  · have hb : 0 < f b := by nlinarith
    exact intermediate_value_Ioo hab.le hf.continuousOn ⟨ha, hb⟩
  · have hb : f b < 0 := by nlinarith
    exact intermediate_value_Ioo' hab.le hf.continuousOn ⟨hb, ha⟩

private lemma monic_pos_for_large_x_fact {P : ℝ[X]} (hP : P.Monic) (hd : 1 ≤ P.natDegree) :
    ∃ M : ℝ, ∀ x : ℝ, M ≤ x → 1 ≤ P.eval x := by
  set d := P.natDegree
  let S : ℝ := ∑ k ∈ Finset.range d, |P.coeff k|
  refine ⟨max 1 (S + 1), fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxS : S + 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have heval : P.eval x = x ^ d + ∑ k ∈ Finset.range d, P.coeff k * x ^ k := by
    rw [P.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul, add_comm]
  have hbound : |∑ k ∈ Finset.range d, P.coeff k * x ^ k| ≤ S * x ^ (d - 1) := by
    calc |∑ k ∈ Finset.range d, P.coeff k * x ^ k|
        ≤ ∑ k ∈ Finset.range d, |P.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range d, |P.coeff k| * x ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_pow, abs_of_nonneg hx0]
    _ ≤ ∑ k ∈ Finset.range d, |P.coeff k| * x ^ (d - 1) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hx1 (Nat.le_pred_of_lt (Finset.mem_range.mp hk))) (abs_nonneg _)
    _ = S * x ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hpow_ge : 1 ≤ x ^ (d - 1) := one_le_pow₀ hx1
  have hxd : x ^ d = x * x ^ (d - 1) := by
    have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [hd_eq, pow_succ']
  have hle : ∑ k ∈ Finset.range d, P.coeff k * x ^ k ≥ -(S * x ^ (d - 1)) := by
    linarith [neg_abs_le (∑ k ∈ Finset.range d, P.coeff k * x ^ k)]
  have hS_le : S * x ^ (d - 1) ≤ (x - 1) * x ^ (d - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private lemma monic_neg_bound_fact {Q : ℝ[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) :
    ∃ M : ℝ, ∀ x : ℝ, M ≤ x → 1 ≤ (-1 : ℝ) ^ Q.natDegree * Q.eval (-x) := by
  set d := Q.natDegree
  let P_neg : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ d) * Q.comp (-Polynomial.X)
  have hnx_deg : (-Polynomial.X : ℝ[X]).natDegree = 1 := by simp
  have hnx_lc : (-Polynomial.X : ℝ[X]).leadingCoeff = -1 := by simp
  have hcomp_deg : (Q.comp (-Polynomial.X)).natDegree = d := by
    rw [Polynomial.natDegree_comp, hnx_deg, mul_one]
  have hcomp_lc : (Q.comp (-Polynomial.X)).leadingCoeff = (-1 : ℝ) ^ d := by
    rw [Polynomial.leadingCoeff_comp (by rw [hnx_deg]; exact one_ne_zero), hnx_lc,
      hQ.leadingCoeff, one_mul]
  have hc_ne : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  have hP_deg : P_neg.natDegree = d := by
    rw [Polynomial.natDegree_C_mul hc_ne, hcomp_deg]
  have hP_monic : P_neg.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc]
    rcases neg_one_pow_eq_or ℝ d with h | h <;> rw [h] <;> norm_num
  obtain ⟨M, hM⟩ := monic_pos_for_large_x_fact hP_monic (by rw [hP_deg]; exact hd)
  refine ⟨M, fun x hx ↦ ?_⟩
  have h := hM x hx
  simpa [P_neg] using h

private lemma prod_X_sub_C_dvd_of_roots_fact {P : ℝ[X]} {n : ℕ} {r : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_root : ∀ i : Fin n, P.eval (r i) = 0) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) ∣ P := by
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_)
    (fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr (hr_root i))
  refine ⟨-Polynomial.C ((r i - r j)⁻¹), Polynomial.C ((r i - r j)⁻¹), ?_⟩
  dsimp only
  calc (-Polynomial.C ((r i - r j)⁻¹)) * (Polynomial.X - Polynomial.C (r i)) +
        Polynomial.C ((r i - r j)⁻¹) * (Polynomial.X - Polynomial.C (r j))
      = Polynomial.C ((r i - r j)⁻¹) * (Polynomial.C (r i) - Polynomial.C (r j)) := by ring
  _ = Polynomial.C ((r i - r j)⁻¹ * (r i - r j)) := by rw [← Polynomial.C_sub, ← Polynomial.C_mul]
  _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr (hr_mono.injective.ne hij)), Polynomial.C_1]

private lemma monic_eq_prod_of_roots_fact {Q : ℝ[X]} (hQ_monic : Q.Monic) {n : ℕ}
    (hQ_deg : Q.natDegree = n) {r : Fin n → ℝ}
    (hr_mono : StrictMono r) (hr_root : ∀ i : Fin n, Q.eval (r i) = 0) :
    Q = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
  let P_prod : ℝ[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
  have hP_monic : P_prod.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (r i)
  have hP_deg : P_prod.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (r i)]
    simp
  obtain ⟨D, hD⟩ := prod_X_sub_C_dvd_of_roots_fact hr_mono hr_root
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  rw [hD] at hQ_ne
  have hD_ne : D ≠ 0 := right_ne_zero_of_mul hQ_ne
  have hD_deg : D.natDegree = 0 := by
    have h := hQ_deg
    rw [hD, Polynomial.natDegree_mul hP_monic.ne_zero hD_ne, hP_deg] at h
    omega
  have hD_monic : D.Monic := by
    have h := hQ_monic
    rw [hD, Polynomial.Monic, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at h
    exact h
  rw [hD, Polynomial.eq_one_of_monic_natDegree_zero hD_monic hD_deg, mul_one]

private lemma shiftedMonicThreeTerm_roots_aux (α β : ℕ → ℝ) (n : ℕ) (hβ : ∀ k < n, 0 < β k) :
    ∀ m : ℕ, m ≤ n + 1 →
      ∃ r : Fin m → ℝ, StrictMono r ∧
        (∀ i : Fin m, (shiftedMonicThreeTerm α β m).eval (r i) = 0) ∧
        (1 ≤ m → ∀ i : Fin m,
          0 < (-1 : ℝ) ^ (m - 1 - i.1) * (shiftedMonicThreeTerm α β (m - 1)).eval (r i)) := by
  have hneg_pow : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ (-1) (k + 1), pow_succ (-1) k]
      linear_combination ih
  intro m hm
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun h ↦ by omega⟩
  | succ m ih =>
    rcases m with _ | m
    · refine ⟨fun _ ↦ α 0, fun i j hij ↦ by omega, fun i ↦ by simp, fun _ i ↦ ?_⟩
      simp
    · obtain ⟨r, hr_mono, hr_root, hr_sign⟩ := ih (by omega)
      set Q₀ := shiftedMonicThreeTerm α β m
      set Q₁ := shiftedMonicThreeTerm α β (m + 1)
      set Q₂ := shiftedMonicThreeTerm α β (m + 2)
      obtain ⟨hQ₁_monic, hQ₁_deg⟩ := shiftedMonicThreeTerm_monic_natDegree α β (m + 1)
      obtain ⟨hQ₂_monic, hQ₂_deg⟩ := shiftedMonicThreeTerm_monic_natDegree α β (m + 2)
      have hβm : 0 < β m := hβ m (by omega)
      have hQ₂_sign : ∀ i : Fin (m + 1),
          0 < (-1 : ℝ) ^ (m + 1 - i.1) * Q₂.eval (r i) := by
        intro i
        have hrec : Q₂.eval (r i) = (r i - α (m + 1)) * Q₁.eval (r i) - β m * Q₀.eval (r i) := by
          simp [Q₂, Q₁, Q₀]
        rw [hrec, hr_root i, mul_zero, zero_sub]
        have hexp : m + 1 - i.1 = (m - i.1) + 1 := by omega
        rw [hexp, pow_succ]
        have hi_sign := hr_sign (by omega) i
        have hmul : (-1 : ℝ) ^ (m - i.1) * (-1) * -(β m * Q₀.eval (r i)) =
            β m * ((-1 : ℝ) ^ (m - i.1) * Q₀.eval (r i)) := by
          ring
        rw [hmul]
        exact mul_pos hβm hi_sign
      obtain ⟨M₁, hM₁⟩ := monic_pos_for_large_x_fact hQ₂_monic (by rw [hQ₂_deg]; omega)
      obtain ⟨M₂, hM₂⟩ := monic_neg_bound_fact hQ₂_monic (by rw [hQ₂_deg]; omega)
      let r0 := r ⟨0, Nat.succ_pos m⟩
      let rm := r ⟨m, Nat.lt_succ_self m⟩
      let B : ℝ := max (max M₁ M₂) (max (|r0| + 1) (|rm| + 1))
      have hB_pos : 0 < Q₂.eval B :=
        lt_of_lt_of_le zero_lt_one (hM₁ B ((le_max_left _ _).trans (le_max_left _ _)))
      have hB_neg : 0 < (-1 : ℝ) ^ (m + 2) * Q₂.eval (-B) := by
        rw [← hQ₂_deg]
        exact lt_of_lt_of_le zero_lt_one (hM₂ B ((le_max_right _ _).trans (le_max_left _ _)))
      have hBr0 : -B < r0 := by
        have h1 : |r0| + 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
        linarith [abs_nonneg r0, neg_abs_le r0]
      have hrmB : rm < B := by
        have h1 : |rm| + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
        linarith [le_abs_self rm]
      have h0_exists : ∃ x ∈ Set.Ioo (-B) r0, Q₂.eval x = 0 := by
        refine exists_root_Ioo_of_mul_neg_fact Q₂.continuous hBr0 ?_
        have h1 := hQ₂_sign ⟨0, Nat.succ_pos m⟩
        have hprod : 0 < ((-1 : ℝ) ^ (m + 2) * Q₂.eval (-B)) *
            ((-1 : ℝ) ^ (m + 1) * Q₂.eval r0) := mul_pos hB_neg h1
        have hmul : ((-1 : ℝ) ^ (m + 2) * Q₂.eval (-B)) * ((-1 : ℝ) ^ (m + 1) * Q₂.eval r0) =
            (((-1 : ℝ) ^ (m + 2)) * ((-1 : ℝ) ^ (m + 1))) * (Q₂.eval (-B) * Q₂.eval r0) := by
          ring
        rw [hmul, hneg_pow (m + 1)] at hprod
        linarith
      have hmid_exists : ∀ k : Fin m,
          ∃ x ∈ Set.Ioo (r ⟨k.1, by omega⟩) (r ⟨k.1 + 1, by omega⟩), Q₂.eval x = 0 := by
        intro k
        refine exists_root_Ioo_of_mul_neg_fact Q₂.continuous (hr_mono (by simp)) ?_
        have h1 := hQ₂_sign ⟨k.1, by omega⟩
        have h2 := hQ₂_sign ⟨k.1 + 1, by omega⟩
        have hprod : 0 < ((-1 : ℝ) ^ (m + 1 - k.1) * Q₂.eval (r ⟨k.1, by omega⟩)) *
            ((-1 : ℝ) ^ (m + 1 - (k.1 + 1)) * Q₂.eval (r ⟨k.1 + 1, by omega⟩)) :=
          mul_pos h1 h2
        have hexp : m + 1 - k.1 = (m + 1 - (k.1 + 1)) + 1 := by omega
        have hmul : ((-1 : ℝ) ^ (m + 1 - k.1) * Q₂.eval (r ⟨k.1, by omega⟩)) *
            ((-1 : ℝ) ^ (m + 1 - (k.1 + 1)) * Q₂.eval (r ⟨k.1 + 1, by omega⟩)) =
            (((-1 : ℝ) ^ (m + 1 - k.1)) * ((-1 : ℝ) ^ (m + 1 - (k.1 + 1)))) *
              (Q₂.eval (r ⟨k.1, by omega⟩) * Q₂.eval (r ⟨k.1 + 1, by omega⟩)) := by
          ring
        rw [hmul, hexp, hneg_pow (m + 1 - (k.1 + 1))] at hprod
        linarith
      have hlast_exists : ∃ x ∈ Set.Ioo rm B, Q₂.eval x = 0 := by
        refine exists_root_Ioo_of_mul_neg_fact Q₂.continuous hrmB ?_
        have h1 := hQ₂_sign ⟨m, Nat.lt_succ_self m⟩
        rw [show m + 1 - (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).1 = 1 by simp, pow_one] at h1
        nlinarith
      let s : Fin (m + 2) → ℝ := fun j ↦
        if h0j : j.1 = 0 then Classical.choose h0_exists
        else if hmj : j.1 = m + 1 then Classical.choose hlast_exists
        else Classical.choose (hmid_exists ⟨j.1 - 1, by omega⟩)
      have hs_root : ∀ j : Fin (m + 2), Q₂.eval (s j) = 0 := by
        intro j
        dsimp only [s]
        split_ifs with h0j hmj
        · exact (Classical.choose_spec h0_exists).2
        · exact (Classical.choose_spec hlast_exists).2
        · exact (Classical.choose_spec (hmid_exists ⟨j.1 - 1, by omega⟩)).2
      have hs0 : s ⟨0, Nat.succ_pos (m + 1)⟩ = Classical.choose h0_exists := by
        dsimp only [s]
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
      have hsm : s ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = Classical.choose hlast_exists := by
        dsimp only [s]
        rw [dite_eq_right_of_eq_false (eq_false (by simp)),
          dite_eq_left_of_eq_true (eq_true rfl)]
      have hsk : ∀ k : Fin m, s ⟨k.1 + 1, by omega⟩ = Classical.choose (hmid_exists k) := by
        intro k
        dsimp only [s]
        rw [dite_eq_right_of_eq_false (eq_false (by simp)),
          dite_eq_right_of_eq_false (eq_false (by simp; omega))]
      have hs_upper : ∀ j : Fin (m + 1), s ⟨j.1, by omega⟩ < r j := by
        intro j
        rcases j with ⟨_ | k, hk⟩
        · rw [hs0]
          exact (Classical.choose_spec h0_exists).1.2
        · rw [hsk ⟨k, by omega⟩]
          exact (Classical.choose_spec (hmid_exists ⟨k, by omega⟩)).1.2
      have hs_lower : ∀ j : Fin (m + 1), r j < s ⟨j.1 + 1, by omega⟩ := by
        intro j
        rcases eq_or_lt_of_le (show j.1 ≤ m by omega) with hjm | hjm
        · have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm
          subst hj_eq
          rw [hsm]
          exact (Classical.choose_spec hlast_exists).1.1
        · rw [hsk ⟨j.1, hjm⟩]
          exact (Classical.choose_spec (hmid_exists ⟨j.1, hjm⟩)).1.1
      have hs_mono : StrictMono s := by
        intro a b hab
        have ha_le : a.1 ≤ m := by omega
        have hb_ge : 1 ≤ b.1 := by omega
        calc s a = s ⟨a.1, by omega⟩ := rfl
        _ < r ⟨a.1, by omega⟩ := hs_upper ⟨a.1, by omega⟩
        _ ≤ r ⟨b.1 - 1, by omega⟩ := hr_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        _ < s ⟨(b.1 - 1) + 1, by omega⟩ := hs_lower ⟨b.1 - 1, by omega⟩
        _ = s b := by congr 1; ext; simp; omega
      have hQ₁_prod : Q₁ = ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (r i)) :=
        monic_eq_prod_of_roots_fact hQ₁_monic hQ₁_deg hr_mono hr_root
      refine ⟨s, hs_mono, hs_root, fun _ j ↦ ?_⟩
      rw [show m + 1 + 1 - 1 - j.1 = m + 1 - j.1 by omega, show m + 1 + 1 - 1 = m + 1 by rfl]
      change 0 < (-1 : ℝ) ^ (m + 1 - j.1) * Q₁.eval (s j)
      rw [hQ₁_prod, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hprod_eq : (-1 : ℝ) ^ (m + 1 - j.1) * (∏ i : Fin (m + 1), (s j - r i)) =
          ∏ i : Fin (m + 1), if i.1 < j.1 then s j - r i else r i - s j := by
        have hsplit : (∏ i : Fin (m + 1), if i.1 < j.1 then s j - r i else r i - s j) =
            ∏ i : Fin (m + 1), (if i.1 < j.1 then (1 : ℝ) else -1) * (s j - r i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [hsplit, Finset.prod_mul_distrib]
        congr 1
        have hcard : (Finset.univ.filter fun i : Fin (m + 1) ↦ j.1 ≤ i.1).card =
            m + 1 - j.1 := by
          have hsub : (Finset.univ.filter fun i : Fin (m + 1) ↦ j.1 ≤ i.1) =
              (Finset.Ico j.1 (m + 1)).attachFin (fun x hx ↦ (Finset.mem_Ico.mp hx).2) := by
            ext ⟨x, hx⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_attachFin, Finset.mem_Ico, hx, and_true]
          rw [hsub, Finset.card_attachFin, Nat.card_Ico]
        simp [Finset.prod_ite, hcard]
      rw [hprod_eq]
      refine Finset.prod_pos fun i _ ↦ ?_
      split_ifs with hij
      · have h1 : r i ≤ r ⟨j.1 - 1, by omega⟩ :=
          hr_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        have h2 : r ⟨j.1 - 1, by omega⟩ < s ⟨(j.1 - 1) + 1, by omega⟩ :=
          hs_lower ⟨j.1 - 1, by omega⟩
        have h3 : s ⟨(j.1 - 1) + 1, by omega⟩ = s j := by congr 1; ext; simp; omega
        linarith
      · have h1 : s j = s ⟨j.1, by omega⟩ := rfl
        have h2 : s ⟨j.1, by omega⟩ < r ⟨j.1, by omega⟩ := hs_upper ⟨j.1, by omega⟩
        have h3 : r ⟨j.1, by omega⟩ ≤ r i :=
          hr_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith

private lemma bessisMonicScale_ne_zero_of_qes {g b m : ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) :
    ∀ ρ : ℕ, ρ ≤ n_star + 1 → bessisMonicScale g b m σ_star ρ ≠ 0 := by
  intro ρ hρ
  induction ρ with
  | zero =>
    rw [bessisMonicScale_zero]
    exact inv_ne_zero (bessisC1_ne_zero_of_ne_qes hqes (by omega))
  | succ k ih =>
    rw [bessisMonicScale_succ]
    exact mul_ne_zero (bessisC1_ne_zero_of_ne_qes hqes (by omega)) (ih (by omega))

private lemma bessisMonicPoly_eq_shiftedMonicThreeTerm {g b m : ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) :
    ∀ ρ : ℕ, ρ ≤ n_star + 1 →
      bessisMonicPoly g b m σ_star ρ =
        shiftedMonicThreeTerm
          (fun k ↦ bessisMonicAlpha b g σ_star (k + 1))
          (fun k ↦ bessisMonicGamma g b m σ_star (k + 1)) ρ := by
  intro ρ hρ
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    rcases ρ with _ | _ | k
    · have h0 : bessisC1 g b m σ_star 0 ≠ 0 := bessisC1_ne_zero_of_ne_qes hqes (by omega)
      rw [bessisMonicPoly_apply, bessisMonicScale_zero, bessisEnergyPoly_zero, ← map_mul,
        inv_mul_cancel₀ h0, map_one, shiftedMonicThreeTerm_zero]
    · have hrec := bessisMonicPoly_three_term_recurrence (g := g) (b := b) (m := m)
        (σ := σ_star) (ρ := 0) fun j hj ↦ bessisC1_ne_zero_of_ne_qes hqes (by omega)
      have h0 : bessisMonicPoly g b m σ_star 0 = 1 := by
        simpa using ih 0 (by omega) (by omega)
      have hgam0 : bessisMonicGamma g b m σ_star 0 = 0 := by
        simp [bessisMonicGamma_apply, bessisCm1_apply]
      rw [h0, hgam0, map_zero, zero_mul, sub_zero, mul_one] at hrec
      rw [hrec, shiftedMonicThreeTerm_one]
    · have hrec := bessisMonicPoly_three_term_recurrence (g := g) (b := b) (m := m)
        (σ := σ_star) (ρ := k + 1) fun j hj ↦ bessisC1_ne_zero_of_ne_qes hqes (by omega)
      rw [Nat.add_sub_cancel] at hrec
      rw [hrec, shiftedMonicThreeTerm_add_two, ih (k + 1) (by omega) (by omega),
        ih k (by omega) (by omega)]

/-- Distinct real QES roots: under `IsSexticQesParams g b m n_star σ_star`, the Bender--Dunne QES
energy polynomial `bessisEnergyPoly g b m σ_star (n_star + 1)` has degree `n_star + 1`, nonzero
leading coefficient, and `n_star + 1` strictly increasing real roots `r : Fin (n_star + 1) → ℝ`.
-/
theorem bessisEnergyPoly_distinct_roots {g b m : ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) :
    (bessisEnergyPoly g b m σ_star (n_star + 1)).natDegree = n_star + 1 ∧
      (bessisEnergyPoly g b m σ_star (n_star + 1)).leadingCoeff ≠ 0 ∧
      ∃ r : Fin (n_star + 1) → ℝ, StrictMono r ∧
        ∀ i : Fin (n_star + 1),
          (bessisEnergyPoly g b m σ_star (n_star + 1)).eval (r i) = 0 := by
  let α : ℕ → ℝ := fun k ↦ bessisMonicAlpha b g σ_star (k + 1)
  let β : ℕ → ℝ := fun k ↦ bessisMonicGamma g b m σ_star (k + 1)
  have hβ : ∀ k < n_star, 0 < β k :=
    fun k hk ↦ bessisMonicGamma_pos_of_qes hqes (Nat.succ_pos k) hk
  obtain ⟨hm_mon, hm_deg⟩ := shiftedMonicThreeTerm_monic_natDegree α β (n_star + 1)
  have hrel : bessisMonicPoly g b m σ_star (n_star + 1) =
      shiftedMonicThreeTerm α β (n_star + 1) :=
    bessisMonicPoly_eq_shiftedMonicThreeTerm hqes (n_star + 1) le_rfl
  have hscale_ne : bessisMonicScale g b m σ_star (n_star + 1) ≠ 0 :=
    bessisMonicScale_ne_zero_of_qes hqes (n_star + 1) le_rfl
  have hinv_ne : (bessisMonicScale g b m σ_star (n_star + 1))⁻¹ ≠ 0 := inv_ne_zero hscale_ne
  have hpoly_eq : bessisEnergyPoly g b m σ_star (n_star + 1) =
      Polynomial.C ((bessisMonicScale g b m σ_star (n_star + 1))⁻¹) *
        shiftedMonicThreeTerm α β (n_star + 1) := by
    rw [← hrel, bessisMonicPoly_apply, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hscale_ne, map_one, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hpoly_eq, Polynomial.natDegree_C_mul hinv_ne, hm_deg]
  · rw [hpoly_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hm_mon.leadingCoeff, mul_one]
    exact hinv_ne
  · obtain ⟨r, hr_mono, hr_root, _⟩ := shiftedMonicThreeTerm_roots_aux α β n_star hβ
      (n_star + 1) le_rfl
    refine ⟨r, hr_mono, fun i ↦ ?_⟩
    rw [hpoly_eq, Polynomial.eval_mul, hr_root i, mul_zero]

/-- Exact root equivalence between `bessisEnergyPoly g b m σ_star (n_star + 1)` and
`configSeriesPoly g b m σ_star (n_star + 1)` under `IsSexticQesParams g b m n_star σ_star`. -/
theorem bessisEnergyPoly_eval_eq_zero_iff_configSeriesPoly {g b m : ℝ}
    {n_star σ_star : ℕ} (hqes : IsSexticQesParams g b m n_star σ_star) (E : ℝ) :
    (bessisEnergyPoly g b m σ_star (n_star + 1)).eval E = 0 ↔
      (configSeriesPoly g b m σ_star (n_star + 1)).eval E = 0 := by
  refine bessis_config_root_iff hqes (bessisLambdaPoly g b m σ_star)
    (bessisEnergyPoly g b m σ_star (n_star + 1))
    (bessisLambdaPoly_zero g b m σ_star) ?_ ?_ ?_
  · intro hn
    have hne : bessisC1 g b m σ_star 1 ≠ 0 := bessisC1_ne_zero_of_ne_qes hqes (by omega)
    have hinv : (m - b ^ 2 / (4 * g) + Real.sqrt g * (3 + 2 * (σ_star : ℝ))) *
        (bessisC1 g b m σ_star 1)⁻¹ = 1 := by
      have h1 : bessisC1 g b m σ_star 1 =
          m - b ^ 2 / (4 * g) + Real.sqrt g * (3 + 2 * (σ_star : ℝ)) := by
        rw [bessisC1_apply]
        push_cast
        ring
      rw [← h1]
      exact mul_inv_cancel₀ hne
    rw [bessisLambdaPoly_succ, bessisLambdaPoly_zero, bessisCm1_apply]
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, map_zero, add_zero, zero_add]
    rw [← mul_assoc, ← map_mul, hinv, map_one, one_mul]
  · intro k hk1 hkn
    have hne : bessisC1 g b m σ_star (k + 1) ≠ 0 := bessisC1_ne_zero_of_ne_qes hqes (by omega)
    have hinv : (m - b ^ 2 / (4 * g) + Real.sqrt g * (4 * (k : ℝ) + 3 + 2 * (σ_star : ℝ))) *
        (bessisC1 g b m σ_star (k + 1))⁻¹ = 1 := by
      rw [← bessisC1_succ]
      exact mul_inv_cancel₀ hne
    rw [bessisLambdaPoly_succ, bessisCm1_apply, ← mul_assoc, ← map_mul, hinv, map_one, one_mul]
  · rw [bessisEnergyPoly_succ, bessisCm1_apply]
    rcases eq_or_ne n_star 0 with rfl | hn
    · simp
    · simp [hn]

/-- Every root `E` of `configSeriesPoly g b m σ_star (n_star + 1)` annihilates the `2 × 2` OPPQ
determinant `Polynomial.oppqTwoByTwoDet (bessisOrthonormalCoeff g b σ_star)
(bessisMomentPolyMatrix g b m n_star σ_star) N` for all `N ≥ n_star + 1`. -/
theorem sextic_two_by_two_det_eval_eq_zero_of_config_root {g b m E : ℝ}
    {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hroot : (configSeriesPoly g b m σ_star (n_star + 1)).eval E = 0) :
    ∀ N : ℕ, n_star + 1 ≤ N →
      (Polynomial.oppqTwoByTwoDet
        (bessisOrthonormalCoeff g b σ_star)
        (bessisMomentPolyMatrix g b m n_star σ_star) N).eval E = 0 := by
  intro N hN
  have hg : 0 < g := hqes.2.1
  have hσ : σ_star = 0 ∨ σ_star = 1 := hqes.1
  obtain ⟨hΨ, _, hΨ_ne, hpar⟩ :=
    isSexticEigenstate_of_configSeriesPoly_root hg hσ hqes hroot
  let Q : ℝ[X] := ∑ i ∈ Finset.range (n_star + 1),
    Polynomial.C ((configSeriesPoly g b m σ_star i).eval E) * Polynomial.X ^ i
  let Ψ : ℝ → ℝ := fun x ↦ x ^ σ_star * Q.eval (x ^ 2) * sexticAsymp g b 4 x
  have hQ_deg : Q.natDegree ≤ n_star :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hne : ∃ x : ℝ, Ψ x ≠ 0 := Function.ne_iff.mp hΨ_ne
  obtain ⟨hseed, _⟩ :=
    oppq_nonvanishing_seed_of_qes_form hqes hΨ hne hQ_deg (fun _ ↦ rfl)
  let P_orth := Polynomial.orthonormalPoly
    (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ_star))
    (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (bessisPhiWeight g b σ_star))
  have hO := (bessisPhiWeight_orthogonal (b := b) hg hσ).isOrthonormalOn_orthonormalPoly
  let Ξ := bessisOrthonormalCoeff g b σ_star
  let M := bessisMomentPolyMatrix g b m n_star σ_star
  let v₀ : ℝ := bessisParityMoment g b Ψ σ_star 0
  let v₁ : ℝ := bessisParityMoment g b Ψ σ_star (n_star + 1)
  have hrow_zero : ∀ j : ℕ, n_star + 1 ≤ j →
      (∑ i ∈ Finset.range (j + 1), Polynomial.C (Ξ j i) * M i 0).eval E * v₀ +
        (∑ i ∈ Finset.range (j + 1), Polynomial.C (Ξ j i) * M i 1).eval E * v₁ = 0 := by
    intro j hj
    have horth := bessis_approach_one_projection_vanishes (b := b) (P_d := Q) hg hσ
      (fun _ ↦ rfl) (Or.inr hQ_deg) (j - n_star) (by omega)
    rw [show n_star + (j - n_star) = j by omega] at horth
    have hInt_j : ∀ i ≤ (P_orth j).natDegree,
        IntegrableOn (fun ξ : ℝ ↦ ξ ^ i * bessisHalfLinePhi g b σ_star Ψ ξ)
          (Set.Ioi (0 : ℝ)) :=
      fun i _ ↦ (bessisParityMoment_eq_halfLine_integral_of_qes_form hg hσ
        (fun _ ↦ rfl) i).2
    have hexp := Polynomial.orthoProjCoeff_eq_sum_coeff_mul_integral hInt_j
    rw [horth, hO.natDegree j] at hexp
    have hsum_v : ∑ i ∈ Finset.range (j + 1), Ξ j i * bessisParityMoment g b Ψ σ_star i = 0 := by
      trans ∑ i ∈ Finset.range (j + 1),
          (P_orth j).coeff i * ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ i * bessisHalfLinePhi g b σ_star Ψ ξ
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Ξ, P_orth]
        rw [bessisOrthonormalCoeff_apply,
          ← bessisParityMoment_eq_halfLine_integral hg hΨ hσ hpar i]
      · exact hexp.symm
    have hlin : ∑ i ∈ Finset.range (j + 1), Ξ j i * bessisParityMoment g b Ψ σ_star i =
        (∑ i ∈ Finset.range (j + 1), Polynomial.C (Ξ j i) * M i 0).eval E * v₀ +
          (∑ i ∈ Finset.range (j + 1), Polynomial.C (Ξ j i) * M i 1).eval E * v₁ := by
      simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul, Finset.sum_mul]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [bessisMomentPolyMatrix_moment_eq hqes hΨ i]
      ring
    linarith
  have hr0 := hrow_zero N hN
  have hr1 := hrow_zero (N + 1) (Nat.le_succ_of_le hN)
  rw [Polynomial.oppqTwoByTwoDet_eq]
  simp only [Polynomial.oppqTwoByTwoMatrix_apply, Fin.val_zero, Fin.val_one, add_zero,
    Polynomial.eval_sub, Polynomial.eval_mul]
  set a₀₀ := (∑ i ∈ Finset.range (N + 1), Polynomial.C (Ξ N i) * M i 0).eval E
  set a₀₁ := (∑ i ∈ Finset.range (N + 1), Polynomial.C (Ξ N i) * M i 1).eval E
  set a₁₀ := (∑ i ∈ Finset.range (N + 1 + 1), Polynomial.C (Ξ (N + 1) i) * M i 0).eval E
  set a₁₁ := (∑ i ∈ Finset.range (N + 1 + 1), Polynomial.C (Ξ (N + 1) i) * M i 1).eval E
  have hprod_det : (a₀₀ * a₁₁ - a₀₁ * a₁₀) * v₀ = 0 := by
    calc (a₀₀ * a₁₁ - a₀₁ * a₁₀) * v₀
        = (a₀₀ * v₀ + a₀₁ * v₁) * a₁₁ - a₀₁ * (a₁₀ * v₀ + a₁₁ * v₁) := by ring
    _ = 0 * a₁₁ - a₀₁ * 0 := by rw [hr0, hr1]
    _ = 0 := by ring
  exact (mul_eq_zero.mp hprod_det).resolve_right hseed

/-- Every root `E` of `bessisEnergyPoly g b m σ_star (n_star + 1)` annihilates the `2 × 2` OPPQ
determinant `Polynomial.oppqTwoByTwoDet (bessisOrthonormalCoeff g b σ_star)
(bessisMomentPolyMatrix g b m n_star σ_star) N` for all `N ≥ n_star + 1`. -/
theorem sextic_two_by_two_det_eval_eq_zero_of_root {g b m E : ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star)
    (hroot : (bessisEnergyPoly g b m σ_star (n_star + 1)).eval E = 0) :
    ∀ N : ℕ, n_star + 1 ≤ N →
      (Polynomial.oppqTwoByTwoDet
        (bessisOrthonormalCoeff g b σ_star)
        (bessisMomentPolyMatrix g b m n_star σ_star) N).eval E = 0 :=
  sextic_two_by_two_det_eval_eq_zero_of_config_root hqes
    ((bessisEnergyPoly_eval_eq_zero_iff_configSeriesPoly hqes E).mp hroot)

/-- **Exact `2 × 2` OPPQ determinant factorization**: for every
`IsSexticQesParams g b m n_star σ_star` and every `N ≥ n_star + 1`, the Bender--Dunne QES energy
polynomial `bessisEnergyPoly g b m σ_star (n_star + 1)` divides the `2 × 2` OPPQ determinant
`Polynomial.oppqTwoByTwoDet (bessisOrthonormalCoeff g b σ_star)
(bessisMomentPolyMatrix g b m n_star σ_star) N` in `ℝ[X]`. -/
theorem sextic_two_by_two_factorization {g b m : ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) :
    ∀ N : ℕ, n_star + 1 ≤ N →
      bessisEnergyPoly g b m σ_star (n_star + 1) ∣
        Polynomial.oppqTwoByTwoDet
          (bessisOrthonormalCoeff g b σ_star)
          (bessisMomentPolyMatrix g b m n_star σ_star) N := by
  intro N hN
  obtain ⟨hdeg, hlc, r, hr_mono, hr_root⟩ := bessisEnergyPoly_distinct_roots hqes
  set P_QES := bessisEnergyPoly g b m σ_star (n_star + 1)
  set D := Polynomial.oppqTwoByTwoDet
    (bessisOrthonormalCoeff g b σ_star) (bessisMomentPolyMatrix g b m n_star σ_star) N
  let P_prod : ℝ[X] := ∏ k : Fin (n_star + 1), (Polynomial.X - Polynomial.C (r k))
  have hP_monic : P_prod.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (r k)
  have hP_deg : P_prod.natDegree = n_star + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (r k)]
    simp
  obtain ⟨Q_rem, hQ_rem⟩ := prod_X_sub_C_dvd_of_roots_fact hr_mono hr_root
  have hQES_ne : P_QES ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlc
  have hQES_ne' : P_prod * Q_rem ≠ 0 := hQ_rem ▸ hQES_ne
  have hQ_rem_ne : Q_rem ≠ 0 := right_ne_zero_of_mul hQES_ne'
  have hQ_rem_deg : Q_rem.natDegree = 0 := by
    have h := hdeg
    rw [hQ_rem, Polynomial.natDegree_mul hP_monic.ne_zero hQ_rem_ne, hP_deg] at h
    omega
  set c : ℝ := Q_rem.coeff 0
  have hQ_rem_eq : Q_rem = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hQ_rem_deg
  have hQES_prod : P_QES = Polynomial.C c * P_prod := by
    rw [hQ_rem, hQ_rem_eq, mul_comm]
  have hc_ne : c ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hQES_prod
    exact hQES_ne hQES_prod
  obtain ⟨Q_D, hQ_D⟩ := prod_X_sub_C_dvd_of_roots_fact hr_mono fun k ↦
    sextic_two_by_two_det_eval_eq_zero_of_root hqes (hr_root k) N hN
  refine ⟨Polynomial.C c⁻¹ * Q_D, ?_⟩
  change D = P_QES * (Polynomial.C c⁻¹ * Q_D)
  rw [hQES_prod]
  dsimp only [D]
  rw [hQ_D]
  calc P_prod * Q_D
      = (Polynomial.C c * Polynomial.C c⁻¹) * (P_prod * Q_D) := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, Polynomial.C_1, one_mul]
  _ = (Polynomial.C c * P_prod) * (Polynomial.C c⁻¹ * Q_D) := by
        ring

/-- Explicit polynomial quotient factorization of the `2 × 2` OPPQ determinant for the sextic
anharmonic oscillator: under `IsSexticQesParams g b m n_star σ_star`, for all `N ≥ n_star + 1`,
`oppqTwoByTwoDet Ξ M N = bessisEnergyPoly g b m σ_star (n_star + 1) *
oppqTwoByTwoQuot (bessisEnergyPoly g b m σ_star (n_star + 1)) Ξ M N`. -/
theorem sextic_two_by_two_factorization_eq_mul {g b m : ℝ} {n_star σ_star : ℕ}
    (hqes : IsSexticQesParams g b m n_star σ_star) :
    ∀ N : ℕ, n_star + 1 ≤ N →
      Polynomial.oppqTwoByTwoDet
          (bessisOrthonormalCoeff g b σ_star)
          (bessisMomentPolyMatrix g b m n_star σ_star) N =
        bessisEnergyPoly g b m σ_star (n_star + 1) *
          Polynomial.oppqTwoByTwoQuot
            (bessisEnergyPoly g b m σ_star (n_star + 1))
            (bessisOrthonormalCoeff g b σ_star)
            (bessisMomentPolyMatrix g b m n_star σ_star) N := by
  intro N hN
  have hdvd := sextic_two_by_two_factorization hqes N hN
  rw [Polynomial.oppqTwoByTwoQuot_def]
  have hne : bessisEnergyPoly g b m σ_star (n_star + 1) ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (bessisEnergyPoly_distinct_roots hqes).2.1
  exact (EuclideanDomain.mul_div_cancel' hne hdvd).symm

end Papers.arxiv_1402_5868

end
