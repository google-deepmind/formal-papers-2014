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
public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.MomentProjection.Quantization
public import Papers.arxiv_1402_5868.SexticPsi
public import Papers.arxiv_1402_5868.SexticBessis
public import Papers.arxiv_1402_5868.SexticConfig
public import Papers.arxiv_1402_5868.SexticFactorization
public import Papers.arxiv_1402_5868.BenderDunne

import Papers.arxiv_1402_5868.OppqGeneral

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Concrete QES Eigenstate Witnesses and Section 4.2 Parity Counterexample

This module formalizes concrete non-degenerate quasi-exactly solvable (QES) excited-state
witnesses and the Section 4.2 odd-parity antiderivative counterexample for `arXiv:1402.5868v1` under
standard Lean axioms:

1. **Even excited sextic QES eigenstate (`n_star = 1, σ_star = 0`)**: `sexticEvenExcitedPsi` for
   $V(x) = x^6 - 7x^2$ at energy $E = 2\sqrt{2}$, verifying `IsSexticQesParams`, energy polynomial
   roots, `IsSexticEigenstate`, even parity, nodal sign change on $(0, \infty)$, nonvanishing
   Bessis zeroth moment, $3 \times 3$ OPPQ-$\Psi$ determinant vanishing, and $2 \times 2$
   OPPQ-$\Phi$ determinant vanishing for all $N \ge 2$.
2. **Odd excited sextic QES eigenstate with nonzero quartic term (`n_star = 1, σ_star = 1`)**:
   `sexticOddExcitedPsi` for $V(x) = x^6 + x^4 - \frac{35}{4}x^2$ at energy $E = -\frac{5}{2}$
   (together with the companion QES root $E = \frac{15}{2}$), verifying `IsSexticQesParams`,
   `IsSexticEigenstate`, odd parity, nonvanishing Bessis zeroth moment, $3 \times 3$ OPPQ-$\Psi$
   determinant vanishing, and $2 \times 2$ OPPQ-$\Phi$ determinant vanishing for all $N \ge 2$.
3. **Bender–Dunne sextic QES excited eigenstate (`s = 1, n₀ = 1, γ = 3 / 2`)**: `bdExcitedPsi`
   for $b = \frac{3}{4}$, $m = -10$ at energy $E = 4\sqrt{2}$, verifying coupling parameters, Hill
   series truncation $c_k(E) = 0$ for $k \ge 2$, `bdEnergyPoly` vanishing, $2 \times 2$ OPPQ
   determinant vanishing for all $N \ge 2$, and the Schrödinger equation on $(0, \infty)$.
4. **Section 4.2 odd-parity antiderivative counterexample (`n_star = 0, σ_star = 1`)**: both the
   explicit Gaussian–Hermite odd zero-moment counterexample
   $\Phi(x) = (-8x^3 + 12x)e^{-x^2}$ with even $C^3$ antiderivative $\Upsilon(x) = e^{-x^2}$ and
   nonexistence of any odd $C^3$ antiderivative, and the sextic non-QES odd-sector instantiation at
   $(g, b, m) = (1, 0, -5)$ for nontrivial odd eigenstates at energy $E \neq 0$.
5. **Table 7 and Eq. (79) QES higher-moment vanishing counterexamples (`n_star = 2, E = 0`)**:
   explicit QES eigenstates (`table7_sextic_qes_moment_vanishes_counterexample` at
   $(g, b, m) = (1, 0, -11), \sigma_* = 0$ and `eq79_bd_qes_moment_vanishes_counterexample` at
   $s = 1, \gamma = \frac{3}{2}, b = \frac{3}{4}, n_0 = 2, m = -14$) having nonzero zeroth moment
   but vanishing first moment ($v_0(1) = 0$ and $\nu(1) = 0$), refuting the universal claim
   $v_{\sigma_*}(\rho) \neq 0$ / $\nu_{\mathrm{QES}}(\rho) \neq 0$ for all $0 \le \rho \le n_*$.

## Main declarations

* `Papers.arxiv_1402_5868.sexticEvenExcitedPsi`, `sexticEvenExcitedPsi_def`,
  `sexticEvenExcitedPsi_apply`, `Papers.arxiv_1402_5868.sextic_even_excited_qes_witness`:
  non-degenerate even excited QES witness for $V(x) = x^6 - 7x^2$.
* `Papers.arxiv_1402_5868.sexticOddExcitedPsi`, `sexticOddExcitedPsi_def`,
  `sexticOddExcitedPsi_apply`, `Papers.arxiv_1402_5868.sextic_odd_excited_qes_witness`:
  non-degenerate odd excited QES witness for $V(x) = x^6 + x^4 - \frac{35}{4}x^2$.
* `Papers.arxiv_1402_5868.bdExcitedPsi`, `bdExcitedPsi_def`, `bdExcitedPsi_apply`,
  `Papers.arxiv_1402_5868.bender_dunne_excited_qes_witness`: non-degenerate Bender–Dunne
  sextic QES excited witness.
* `Papers.arxiv_1402_5868.section_four_two_odd_parity_counterexample`: Section 4.2 odd-parity
  antiderivative counterexample and sextic non-QES odd-sector witness.
* `Papers.arxiv_1402_5868.table7_sextic_qes_moment_vanishes_counterexample`,
  `Papers.arxiv_1402_5868.eq79_bd_qes_moment_vanishes_counterexample`: counterexamples to Table 7
  (`main.tex` line 691) and Eq. (79) (`main.tex` line 1113) showing QES moments at
  $1 \le \rho \le n_*$ can vanish when $E = 0$.

## Source correspondence

Sections 1.1, 3.2, 4.1, 4.2, 5.1, 6, and 7 of `arXiv:1402.5868v1`:
* Even and odd sextic QES excited witnesses: Sections 1.1, 3.2, 4.1, 4.2, 5.1, and 6
  (`sexticEvenExcitedPsi`, `sextic_even_excited_qes_witness`, `sexticOddExcitedPsi`,
  `sextic_odd_excited_qes_witness`).
* Bender–Dunne sextic excited witness: Section 7 (`bdExcitedPsi`,
  `bender_dunne_excited_qes_witness`).
* Section 4.2 odd-parity antiderivative counterexample: Section 4.2 (`main.tex` lines 610–615,
  `section_four_two_odd_parity_counterexample`).
* Table 7 and Eq. (79) higher-moment vanishing counterexamples: Section 4.2 Table 7 (`main.tex`
  line 691, `table7_sextic_qes_moment_vanishes_counterexample`) and Section 7 Eq. (79) (`main.tex`
  line 1113, `eq79_bd_qes_moment_vanishes_counterexample`).

## Formalization notes

`section_four_two_odd_parity_counterexample` formalizes both the closed-form Gaussian–Hermite
counterexample and the sextic non-QES odd-sector counterexample showing that for $\sigma_* = 1$,
the differentiation order $2n_* + 3$ reverses parity, so the $C^{2n_*+3}$ antiderivative
$\Upsilon$ is even and no odd $C^{2n_*+3}$ antiderivative can exist.
`table7_sextic_qes_moment_vanishes_counterexample` and `eq79_bd_qes_moment_vanishes_counterexample`
verify that while $v_{\sigma_*}(0) \neq 0$ and $\nu_{\mathrm{QES}}(0) \neq 0$ hold for every QES
state, higher moments at $1 \le \rho \le n_*$ can vanish (e.g., $\rho = 1$ at $E = 0$).
-/

public section

open Finset Filter MeasureTheory Polynomial Real
open scoped ContDiff Topology

namespace Papers.arxiv_1402_5868

/-! ### Private analytic helpers -/

private lemma integral_pos_of_continuous_nonneg {f : ℝ → ℝ}
    (hf_int : Integrable f) (hf_cont : Continuous f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) {x₀ : ℝ} (hx₀ : 0 < f x₀) :
    0 < ∫ x : ℝ, f x := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hf_cont x₀ (f x₀ / 2) (by linarith)
  have hIcc_le : ∀ x ∈ Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), f x₀ / 2 ≤ f x := fun x hx ↦ by
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have habs := hδ x hdist
    rw [Real.dist_eq, abs_lt] at habs
    linarith
  have h1 : δ * (f x₀ / 2) ≤ ∫ x in Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), f x := by
    have hconst : ∫ _ in Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), (f x₀ / 2 : ℝ) =
        δ * (f x₀ / 2) := by
      rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    rw [← hconst]
    exact MeasureTheory.setIntegral_mono_on
      (integrableOn_const (C := f x₀ / 2) (hs := by simp))
      hf_int.integrableOn measurableSet_Icc hIcc_le
  have h2 : ∫ x in Set.Icc (x₀ - δ / 2) (x₀ + δ / 2), f x ≤ ∫ x : ℝ, f x :=
    MeasureTheory.setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  have hpos : 0 < δ * (f x₀ / 2) := mul_pos hδ_pos (by linarith)
  linarith

private lemma integrable_pow_mul_exp_neg_sq (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p * Real.exp (-x ^ 2)) := by
  let C : ℝ := 1 + (2 : ℝ) ^ p * (p.factorial : ℝ)
  have hdom : Integrable (fun x : ℝ ↦ C * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ p * Real.exp (-x ^ 2)) :=
    ((continuous_pow p).mul (Real.continuous_exp.comp (continuous_pow 2).neg)).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have ht_nonneg : 0 ≤ x ^ 2 / 2 := by positivity
  have hsum_le := Real.sum_le_exp_of_nonneg ht_nonneg (p + 1)
  have hterm_le : (x ^ 2 / 2) ^ p / (p.factorial : ℝ) ≤ Real.exp (x ^ 2 / 2) :=
    (Finset.single_le_sum (fun k _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self p))).trans hsum_le
  have hfact_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have hpow2 : (x ^ 2 / 2) ^ p * Real.exp (-(x ^ 2 / 2)) ≤ (p.factorial : ℝ) := by
    have hmul : (x ^ 2 / 2) ^ p ≤ (p.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
      rw [mul_comm]
      exact (div_le_iff₀ hfact_pos).mp hterm_le
    calc
      (x ^ 2 / 2) ^ p * Real.exp (-(x ^ 2 / 2))
          ≤ ((p.factorial : ℝ) * Real.exp (x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (p.factorial : ℝ) * (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) := by ring
      _ = (p.factorial : ℝ) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h2p : x ^ (2 * p) * Real.exp (-(x ^ 2 / 2)) ≤ (2 : ℝ) ^ p * (p.factorial : ℝ) := by
    have heq : x ^ (2 * p) = (2 : ℝ) ^ p * (x ^ 2 / 2) ^ p := by
      rw [div_pow, ← pow_mul]
      field_simp
    rw [heq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow2 (by positivity)
  have habs_le : |x| ^ p ≤ 1 + x ^ (2 * p) := by
    have hnn : 0 ≤ x ^ (2 * p) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg x) p
    rcases le_total |x| 1 with hx1 | hx1
    · exact (pow_le_one₀ (abs_nonneg x) hx1).trans (le_add_of_nonneg_right hnn)
    · have hp : |x| ^ p ≤ |x| ^ (2 * p) := pow_le_pow_right₀ hx1 (by omega)
      have hsq : |x| ^ (2 * p) = x ^ (2 * p) := by
        rw [pow_mul, pow_mul, sq_abs]
      linarith
  have hexp_eq : Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc
    |x| ^ p * Real.exp (-x ^ 2)
        ≤ (1 + x ^ (2 * p)) * Real.exp (-x ^ 2) :=
            mul_le_mul_of_nonneg_right habs_le (Real.exp_pos _).le
    _ = Real.exp (-x ^ 2) + x ^ (2 * p) * Real.exp (-x ^ 2) := by ring
    _ ≤ 1 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) +
          ((2 : ℝ) ^ p * (p.factorial : ℝ)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          refine add_le_add ?_ ?_
          · rw [one_mul]
            exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
          · rw [hexp_eq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right h2p (Real.exp_pos _).le
    _ = C * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          dsimp [C]
          ring

private lemma integral_eq_zero_of_odd {f : ℝ → ℝ} (hf : ∀ x : ℝ, f (-x) = -f x) :
    ∫ x : ℝ, f x = 0 := by
  have hsym : ∫ x : ℝ, f x = ∫ x : ℝ, f (-x) :=
    (MeasureTheory.integral_neg_eq_self f MeasureTheory.volume).symm
  simp_rw [hf, MeasureTheory.integral_neg] at hsym
  linarith

/-! ### 1. Even Excited Sextic QES Eigenstate Witness (`n_star = 1, σ_star = 0`) -/

/-- Even excited QES eigenstate for `V(x) = x^6 - 7x^2` at energy `E = 2 * √2`:
`Ψ(x) = (1 - √2 * x ^ 2) * sexticAsymp 1 0 4 x`. -/
@[expose]
noncomputable def sexticEvenExcitedPsi (x : ℝ) : ℝ :=
  (1 - Real.sqrt 2 * x ^ 2) * sexticAsymp 1 0 4 x

/-- Definitional unfolding of `sexticEvenExcitedPsi`. -/
theorem sexticEvenExcitedPsi_def (x : ℝ) :
    sexticEvenExcitedPsi x = (1 - Real.sqrt 2 * x ^ 2) * sexticAsymp 1 0 4 x :=
  rfl

/-- Pointwise evaluation formula for `sexticEvenExcitedPsi`. -/
@[simp, grind =]
theorem sexticEvenExcitedPsi_apply (x : ℝ) :
    sexticEvenExcitedPsi x = (1 - Real.sqrt 2 * x ^ 2) * sexticAsymp 1 0 4 x :=
  rfl

/-- Non-degenerate even excited QES witness (`n_star = 1, σ_star = 0`) for
`V(x) = x^6 - 7x^2` at energy `E = 2 * √2`:
verifies QES parameters, energy-polynomial root vanishing, `IsSexticEigenstate`, even parity,
nodal sign change on `(0, ∞)` (`sexticEvenExcitedPsi 0 > 0` and `sexticEvenExcitedPsi 1 < 0`),
nonvanishing Bessis zeroth moment, `3 × 3` OPPQ-$\Psi$ determinant vanishing, and `2 × 2`
OPPQ-$\Phi$ determinant vanishing for all `N ≥ 2`. -/
theorem sextic_even_excited_qes_witness :
    let Ξ : ℕ → ℕ → ℝ := fun j i ↦
      (Polynomial.orthonormalPoly
        (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight 1 0 0))
        (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight 1 0 0))
        j).coeff i
    IsSexticQesParams 1 0 (-7) 1 0 ∧
      (configSeriesPoly 1 0 (-7) 0 2).eval (2 * Real.sqrt 2) = 0 ∧
      (bessisEnergyPoly 1 0 (-7) 0 2).eval (2 * Real.sqrt 2) = 0 ∧
      IsSexticEigenstate 1 0 (-7) (2 * Real.sqrt 2) sexticEvenExcitedPsi ∧
      sexticEvenExcitedPsi ≠ 0 ∧
      (∀ x : ℝ, sexticEvenExcitedPsi (-x) = sexticEvenExcitedPsi x) ∧
      0 < sexticEvenExcitedPsi 0 ∧
      sexticEvenExcitedPsi 1 < 0 ∧
      bessisParityMoment 1 0 sexticEvenExcitedPsi 0 0 ≠ 0 ∧
      (∀ N : ℕ, 2 ≤ N →
        Polynomial.oppqDet Ξ (sexticPsiMomentKernel 1 0 (-7) (2 * Real.sqrt 2) 0) N 2 = 0) ∧
      (∀ N : ℕ, 2 ≤ N →
        (Polynomial.oppqTwoByTwoDet
          (bessisOrthonormalCoeff 1 0 0)
          (bessisMomentPolyMatrix 1 0 (-7) 1 0) N).eval (2 * Real.sqrt 2) = 0) := by
  intro Ξ
  have hqes : IsSexticQesParams 1 0 (-7) 1 0 := by
    rw [isSexticQesParams_iff]
    norm_num
  have hcfg1 : (configSeriesPoly 1 0 (-7) 0 1).eval (2 * Real.sqrt 2) = -Real.sqrt 2 := by
    rw [configSeriesPoly_one]
    simp only [eval_mul, eval_C, eval_sub, eval_X, CharP.cast_eq_zero, Real.sqrt_one]
    ring
  have hcfg2 : (configSeriesPoly 1 0 (-7) 0 2).eval (2 * Real.sqrt 2) = 0 := by
    rw [configSeriesPoly_add_two, eval_mul, eval_C, eval_add, eval_mul, eval_sub, eval_C,
      eval_X, eval_mul, eval_C, configSeriesPoly_zero, eval_one, hcfg1]
    simp only [CharP.cast_eq_zero, Real.sqrt_one]
    push_cast
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      (1 / (2 * 2 * (2 * 1 + 1 + 2 * 0))) *
          ((0 / 1 * (2 * 1 + 1 / 2 + 0) - 2 * Real.sqrt 2) * -Real.sqrt 2 +
            (-7 - 0 ^ 2 / (4 * 1) + 1 * (4 * 0 + 3 + 2 * 0)) * 1)
          = (1 / 12 : ℝ) * (2 * Real.sqrt 2 ^ 2 - 4) := by ring
      _ = 0 := by rw [hsq]; norm_num
  have hbessis2 : (bessisEnergyPoly 1 0 (-7) 0 2).eval (2 * Real.sqrt 2) = 0 :=
    (bessisEnergyPoly_eval_eq_zero_iff_configSeriesPoly hqes (2 * Real.sqrt 2)).mpr hcfg2
  obtain ⟨heig_raw, _, hne_raw, hpar_raw⟩ :=
    isSexticEigenstate_of_configSeriesPoly_root zero_lt_one (Or.inl rfl) hqes hcfg2
  let Q : ℝ[X] := ∑ i ∈ Finset.range 2,
    Polynomial.C ((configSeriesPoly 1 0 (-7) 0 i).eval (2 * Real.sqrt 2)) * Polynomial.X ^ i
  have hQ_eval : ∀ y : ℝ, Q.eval y = 1 - Real.sqrt 2 * y := fun y ↦ by
    dsimp [Q]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, configSeriesPoly_zero, eval_one,
      hcfg1]
    ring
  have hpsi_eq : (fun x : ℝ ↦ x ^ 0 * Q.eval (x ^ 2) * sexticAsymp 1 0 4 x) =
      sexticEvenExcitedPsi := by
    ext x
    rw [hQ_eval (x ^ 2), sexticEvenExcitedPsi_apply]
    ring
  rw [hpsi_eq] at heig_raw hne_raw hpar_raw
  have hpar : ∀ x : ℝ, sexticEvenExcitedPsi (-x) = sexticEvenExcitedPsi x := fun x ↦ by
    simpa using hpar_raw x
  have h0_pos : 0 < sexticEvenExcitedPsi 0 := by
    rw [sexticEvenExcitedPsi_apply]
    have h1 : (1 - Real.sqrt 2 * (0 : ℝ) ^ 2) = 1 := by ring
    rw [h1, one_mul]
    exact sexticAsymp_pos 1 0 4 0
  have h1_neg : sexticEvenExcitedPsi 1 < 0 := by
    rw [sexticEvenExcitedPsi_apply]
    have hsqrt2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hfac : 1 - Real.sqrt 2 * (1 : ℝ) ^ 2 < 0 := by linarith
    exact mul_neg_of_neg_of_pos hfac (sexticAsymp_pos 1 0 4 1)
  let P_d : ℝ[X] := 1 - Polynomial.C (Real.sqrt 2) * Polynomial.X
  have hP_d_deg : P_d.natDegree ≤ 1 :=
    (natDegree_sub_le 1 (Polynomial.C (Real.sqrt 2) * Polynomial.X)).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hform : ∀ x : ℝ,
      sexticEvenExcitedPsi x = x ^ 0 * P_d.eval (x ^ 2) * sexticAsymp 1 0 4 x := fun x ↦ by
    rw [sexticEvenExcitedPsi_apply]
    simp only [P_d, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    ring
  obtain ⟨hbessis_seed, _⟩ :=
    oppq_nonvanishing_seed_of_qes_form hqes heig_raw ⟨0, h0_pos.ne'⟩ hP_d_deg hform
  have hseed_ne : (parityMoment sexticEvenExcitedPsi 0 0,
      parityMoment sexticEvenExcitedPsi 0 1,
      parityMoment sexticEvenExcitedPsi 0 2) ≠ (0, 0, 0) := by
    intro h0
    have hu0 : parityMoment sexticEvenExcitedPsi 0 0 = 0 := congrArg Prod.fst h0
    have hu1 : parityMoment sexticEvenExcitedPsi 0 1 = 0 := congrArg (fun p ↦ p.2.1) h0
    rw [parityMoment_apply, fullMoment_apply] at hu0 hu1
    have hint0 : Integrable (fun x : ℝ ↦ x ^ (2 * 0 + 0) * sexticEvenExcitedPsi x) :=
      integrable_pow_mul heig_raw 0
    have hint1 : Integrable (fun x : ℝ ↦ x ^ (2 * 1 + 0) * sexticEvenExcitedPsi x) :=
      integrable_pow_mul heig_raw 2
    have hA0 : Integrable (fun x : ℝ ↦ x ^ (2 * 0) * sexticAsymp 1 0 4 x) :=
      integrable_pow_mul_sexticAsymp zero_lt_one (by norm_num : (0 : ℝ) < 4) 0 0
    have hA2 : Integrable (fun x : ℝ ↦ x ^ (2 * (0 + 2)) * sexticAsymp 1 0 4 x) :=
      integrable_pow_mul_sexticAsymp zero_lt_one (by norm_num : (0 : ℝ) < 4) 0 4
    have hfun : (fun x : ℝ ↦ x ^ (2 * 0 + 0) * sexticEvenExcitedPsi x +
          Real.sqrt 2 * (x ^ (2 * 1 + 0) * sexticEvenExcitedPsi x)) =
        fun x : ℝ ↦ x ^ (2 * 0) * sexticAsymp 1 0 4 x -
          2 * (x ^ (2 * (0 + 2)) * sexticAsymp 1 0 4 x) := by
      ext x
      rw [sexticEvenExcitedPsi_apply]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        x ^ (2 * 0 + 0) * ((1 - Real.sqrt 2 * x ^ 2) * sexticAsymp 1 0 4 x) +
            Real.sqrt 2 * (x ^ (2 * 1 + 0) * ((1 - Real.sqrt 2 * x ^ 2) * sexticAsymp 1 0 4 x))
            = (1 - Real.sqrt 2 ^ 2 * x ^ 4) * sexticAsymp 1 0 4 x := by ring
        _ = (1 - 2 * x ^ 4) * sexticAsymp 1 0 4 x := by rw [hsq]
        _ = x ^ (2 * 0) * sexticAsymp 1 0 4 x -
              2 * (x ^ (2 * (0 + 2)) * sexticAsymp 1 0 4 x) := by ring
    have hint_eq := congrArg (integral volume) hfun
    rw [integral_add hint0 (hint1.const_mul (Real.sqrt 2)), integral_const_mul,
      integral_sub hA0 (hA2.const_mul 2), integral_const_mul, hu0, hu1] at hint_eq
    have hrec := sexticAsymp_moment_recurrence (g := 1) (b := 0) (s := 4)
      zero_lt_one (by norm_num : (0 : ℝ) < 4) 0
    have hrec' : ∫ x : ℝ, x ^ (2 * (0 + 2)) * sexticAsymp 1 0 4 x =
        ∫ x : ℝ, x ^ (2 * 0) * sexticAsymp 1 0 4 x := by
      rw [hrec]
      simp only [CharP.cast_eq_zero, mul_zero, zero_add, mul_one, Real.sqrt_one, zero_div]
      norm_num
    rw [hrec'] at hint_eq
    simp only [mul_zero, pow_zero, one_mul] at hA0 hint_eq
    have hzero_int : ∫ x : ℝ, sexticAsymp 1 0 4 x = 0 := by linarith
    have hcontA : Continuous (sexticAsymp 1 0 4) := by
      rw [show sexticAsymp 1 0 4 = fun x : ℝ ↦
          Real.exp (-(Real.sqrt 1 / 4) * (x ^ 4 + (0 / 1) * x ^ 2)) from
        funext (sexticAsymp_apply 1 0 4)]
      continuity
    have hpos_int : 0 < ∫ x : ℝ, sexticAsymp 1 0 4 x :=
      integral_pos_of_continuous_nonneg
        hA0 hcontA (fun x ↦ (sexticAsymp_pos 1 0 4 x).le)
        (sexticAsymp_pos 1 0 4 0)
    linarith
  have hoppq3 : ∀ N : ℕ, 2 ≤ N →
      Polynomial.oppqDet Ξ (sexticPsiMomentKernel 1 0 (-7) (2 * Real.sqrt 2) 0) N 2 = 0 :=
    sextic_psi_qes_oppq_quantization heig_raw zero_lt_one (Or.inl rfl) hform
      (Or.inr hP_d_deg) (fun _ _ _ ↦ rfl) hseed_ne
  have hoppq2 : ∀ N : ℕ, 2 ≤ N →
      (Polynomial.oppqTwoByTwoDet
        (bessisOrthonormalCoeff 1 0 0)
        (bessisMomentPolyMatrix 1 0 (-7) 1 0) N).eval (2 * Real.sqrt 2) = 0 :=
    sextic_two_by_two_det_eval_eq_zero_of_config_root hqes hcfg2
  exact ⟨hqes, hcfg2, hbessis2, heig_raw, hne_raw, hpar, h0_pos, h1_neg, hbessis_seed,
    hoppq3, hoppq2⟩

/-! ### 2. Odd Excited Sextic QES Eigenstate Witness (`n_star = 1, σ_star = 1`) -/

/-- Odd excited QES eigenstate for `V(x) = x^6 + x^4 - (35 / 4) * x^2` at energy `E = -5 / 2`:
`Ψ(x) = x * (1 + (2 / 3) * x ^ 2) * sexticAsymp 1 1 4 x`. -/
@[expose]
noncomputable def sexticOddExcitedPsi (x : ℝ) : ℝ :=
  x * (1 + (2 / 3 : ℝ) * x ^ 2) * sexticAsymp 1 1 4 x

/-- Definitional unfolding of `sexticOddExcitedPsi`. -/
theorem sexticOddExcitedPsi_def (x : ℝ) :
    sexticOddExcitedPsi x = x * (1 + (2 / 3 : ℝ) * x ^ 2) * sexticAsymp 1 1 4 x :=
  rfl

/-- Pointwise evaluation formula for `sexticOddExcitedPsi`. -/
@[simp, grind =]
theorem sexticOddExcitedPsi_apply (x : ℝ) :
    sexticOddExcitedPsi x = x * (1 + (2 / 3 : ℝ) * x ^ 2) * sexticAsymp 1 1 4 x :=
  rfl

/-- Non-degenerate odd excited QES witness (`n_star = 1, σ_star = 1`) with nonzero quartic term
for `V(x) = x^6 + x^4 - (35 / 4) * x^2` at energy `E = -5 / 2` (and companion QES root `15 / 2`):
verifies QES parameters, energy polynomial roots, `IsSexticEigenstate`, odd parity, nonvanishing
Bessis zeroth moment, `3 × 3` OPPQ-$\Psi$ determinant vanishing, and `2 × 2` OPPQ-$\Phi$
determinant vanishing for all `N ≥ 2`. -/
theorem sextic_odd_excited_qes_witness :
    let Ξ : ℕ → ℕ → ℝ := fun j i ↦
      (Polynomial.orthonormalPoly
        (Polynomial.gramSchmidtMonicPoly (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight 1 1 1))
        (Polynomial.gramSchmidtNormSq (Set.Ioi (0 : ℝ)) (sexticHalfLineWeight 1 1 1))
        j).coeff i
    IsSexticQesParams 1 1 (-35 / 4) 1 1 ∧
      (configSeriesPoly 1 1 (-35 / 4) 1 2).eval (-5 / 2) = 0 ∧
      (configSeriesPoly 1 1 (-35 / 4) 1 2).eval (15 / 2) = 0 ∧
      (bessisEnergyPoly 1 1 (-35 / 4) 1 2).eval (-5 / 2) = 0 ∧
      IsSexticEigenstate 1 1 (-35 / 4) (-5 / 2) sexticOddExcitedPsi ∧
      sexticOddExcitedPsi ≠ 0 ∧
      (∀ x : ℝ, sexticOddExcitedPsi (-x) = -sexticOddExcitedPsi x) ∧
      bessisParityMoment 1 1 sexticOddExcitedPsi 1 0 ≠ 0 ∧
      (∀ N : ℕ, 2 ≤ N →
        Polynomial.oppqDet Ξ (sexticPsiMomentKernel 1 1 (-35 / 4) (-5 / 2) 1) N 2 = 0) ∧
      (∀ N : ℕ, 2 ≤ N →
        (Polynomial.oppqTwoByTwoDet
          (bessisOrthonormalCoeff 1 1 1)
          (bessisMomentPolyMatrix 1 1 (-35 / 4) 1 1) N).eval (-5 / 2) = 0) := by
  intro Ξ
  have hqes : IsSexticQesParams 1 1 (-35 / 4) 1 1 := by
    rw [isSexticQesParams_iff]
    norm_num
  have hcfg1_val : ∀ E : ℝ,
      (configSeriesPoly 1 1 (-35 / 4) 1 1).eval E = (1 / 6 : ℝ) * (3 / 2 - E) := fun E ↦ by
    rw [configSeriesPoly_one]
    simp only [eval_mul, eval_C, eval_sub, eval_X, Nat.cast_one, Real.sqrt_one]
    ring
  have hcfg2_val : ∀ E : ℝ,
      (configSeriesPoly 1 1 (-35 / 4) 1 2).eval E =
        (1 / 20 : ℝ) * ((7 / 2 - E) * ((1 / 6 : ℝ) * (3 / 2 - E)) - 4) := fun E ↦ by
    rw [configSeriesPoly_add_two, eval_mul, eval_C, eval_add, eval_mul, eval_sub, eval_C,
      eval_X, eval_mul, eval_C, configSeriesPoly_zero, eval_one, hcfg1_val E]
    simp only [CharP.cast_eq_zero, Nat.cast_one, Real.sqrt_one]
    push_cast
    ring
  have hcfg2_E1 : (configSeriesPoly 1 1 (-35 / 4) 1 2).eval (-5 / 2) = 0 := by
    rw [hcfg2_val]
    norm_num
  have hcfg2_E2 : (configSeriesPoly 1 1 (-35 / 4) 1 2).eval (15 / 2) = 0 := by
    rw [hcfg2_val]
    norm_num
  have hbessis2 : (bessisEnergyPoly 1 1 (-35 / 4) 1 2).eval (-5 / 2) = 0 :=
    (bessisEnergyPoly_eval_eq_zero_iff_configSeriesPoly hqes (-5 / 2)).mpr hcfg2_E1
  obtain ⟨heig_raw, _, hne_raw, hpar_raw⟩ :=
    isSexticEigenstate_of_configSeriesPoly_root zero_lt_one (Or.inr rfl) hqes hcfg2_E1
  let Q : ℝ[X] := ∑ i ∈ Finset.range 2,
    Polynomial.C ((configSeriesPoly 1 1 (-35 / 4) 1 i).eval (-5 / 2)) * Polynomial.X ^ i
  have hQ_eval : ∀ y : ℝ, Q.eval y = 1 + (2 / 3 : ℝ) * y := fun y ↦ by
    dsimp [Q]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, configSeriesPoly_zero, eval_one,
      hcfg1_val (-5 / 2)]
    norm_num
  have hpsi_eq : (fun x : ℝ ↦ x ^ 1 * Q.eval (x ^ 2) * sexticAsymp 1 1 4 x) =
      sexticOddExcitedPsi := by
    ext x
    rw [hQ_eval (x ^ 2), sexticOddExcitedPsi_apply]
    ring
  rw [hpsi_eq] at heig_raw hne_raw hpar_raw
  have hpar : ∀ x : ℝ, sexticOddExcitedPsi (-x) = -sexticOddExcitedPsi x := fun x ↦ by
    simpa using hpar_raw x
  let P_d : ℝ[X] := 1 + Polynomial.C (2 / 3 : ℝ) * Polynomial.X
  have hP_d_deg : P_d.natDegree ≤ 1 :=
    (natDegree_add_le 1 (Polynomial.C (2 / 3 : ℝ) * Polynomial.X)).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hform : ∀ x : ℝ,
      sexticOddExcitedPsi x = x ^ 1 * P_d.eval (x ^ 2) * sexticAsymp 1 1 4 x := fun x ↦ by
    rw [sexticOddExcitedPsi_apply]
    simp only [P_d, eval_add, eval_one, eval_mul, eval_C, eval_X]
    ring
  obtain ⟨hbessis_seed, _⟩ := oppq_nonvanishing_seed_of_qes_form hqes heig_raw
    (Function.ne_iff.mp hne_raw) hP_d_deg hform
  have hmom0_pos : 0 < parityMoment sexticOddExcitedPsi 1 0 := by
    rw [parityMoment_apply, fullMoment_apply]
    have hint : Integrable (fun x : ℝ ↦ x ^ (2 * 0 + 1) * sexticOddExcitedPsi x) :=
      integrable_pow_mul heig_raw 1
    have hcont : Continuous (fun x : ℝ ↦ x ^ (2 * 0 + 1) * sexticOddExcitedPsi x) :=
      (continuous_pow 1).mul heig_raw.1.continuous
    have hnn : ∀ x : ℝ, 0 ≤ x ^ (2 * 0 + 1) * sexticOddExcitedPsi x := fun x ↦ by
      rw [sexticOddExcitedPsi_apply]
      have heq : x ^ (2 * 0 + 1) * (x * (1 + (2 / 3 : ℝ) * x ^ 2) * sexticAsymp 1 1 4 x) =
          x ^ 2 * (1 + (2 / 3 : ℝ) * x ^ 2) * sexticAsymp 1 1 4 x := by ring
      rw [heq]
      exact mul_nonneg (mul_nonneg (sq_nonneg x) (by positivity))
        (sexticAsymp_pos 1 1 4 x).le
    have hx1 : 0 < (1 : ℝ) ^ (2 * 0 + 1) * sexticOddExcitedPsi 1 := by
      rw [sexticOddExcitedPsi_apply]
      have hposA : 0 < sexticAsymp 1 1 4 1 := sexticAsymp_pos 1 1 4 1
      nlinarith
    exact integral_pos_of_continuous_nonneg hint hcont hnn hx1
  have hseed_ne : (parityMoment sexticOddExcitedPsi 1 0,
      parityMoment sexticOddExcitedPsi 1 1,
      parityMoment sexticOddExcitedPsi 1 2) ≠ (0, 0, 0) := fun h0 ↦
    hmom0_pos.ne' (congrArg Prod.fst h0)
  have hoppq3 : ∀ N : ℕ, 2 ≤ N →
      Polynomial.oppqDet Ξ (sexticPsiMomentKernel 1 1 (-35 / 4) (-5 / 2) 1) N 2 = 0 :=
    sextic_psi_qes_oppq_quantization heig_raw zero_lt_one (Or.inr rfl) hform
      (Or.inr hP_d_deg) (fun _ _ _ ↦ rfl) hseed_ne
  have hoppq2 : ∀ N : ℕ, 2 ≤ N →
      (Polynomial.oppqTwoByTwoDet
        (bessisOrthonormalCoeff 1 1 1)
        (bessisMomentPolyMatrix 1 1 (-35 / 4) 1 1) N).eval (-5 / 2) = 0 :=
    sextic_two_by_two_det_eval_eq_zero_of_config_root hqes hcfg2_E1
  exact ⟨hqes, hcfg2_E1, hcfg2_E2, hbessis2, heig_raw, hne_raw, hpar, hbessis_seed,
    hoppq3, hoppq2⟩

/-! ### 3. Bender–Dunne Sextic Potential QES Witness (`s = 1, n₀ = 1, γ = 3 / 2`) -/

/-- Excited QES eigenstate on `(0, ∞)` for the Bender–Dunne sextic potential with
`s = 1, n₀ = 1, γ = 3 / 2, b = 3 / 4, m = -10` at energy `E = 4 * √2`. -/
@[expose]
noncomputable def bdExcitedPsi (x : ℝ) : ℝ :=
  x ^ (3 / 2 : ℝ) * (1 - (Real.sqrt 2 / 2) * x ^ 2) * Real.exp (-(x ^ 4 / 4))

/-- Definitional unfolding of `bdExcitedPsi`. -/
theorem bdExcitedPsi_def (x : ℝ) :
    bdExcitedPsi x =
      x ^ (3 / 2 : ℝ) * (1 - (Real.sqrt 2 / 2) * x ^ 2) * Real.exp (-(x ^ 4 / 4)) :=
  rfl

/-- Pointwise evaluation formula for `bdExcitedPsi`. -/
@[simp, grind =]
theorem bdExcitedPsi_apply (x : ℝ) :
    bdExcitedPsi x =
      x ^ (3 / 2 : ℝ) * (1 - (Real.sqrt 2 / 2) * x ^ 2) * Real.exp (-(x ^ 4 / 4)) :=
  rfl

/-- Non-degenerate Bender–Dunne sextic potential QES witness
(`s = 1, n₀ = 1, γ = 3 / 2, b = 3 / 4, m = -10, E = 4 * √2`):
verifies coupling parameters, QES constraint, Hill series truncation for all `k ≥ 2`,
`bdEnergyPoly` vanishing, `2 × 2` OPPQ determinant vanishing for all `N ≥ 2`, and the
Schrödinger equation on `Set.Ioi 0`. -/
theorem bender_dunne_excited_qes_witness :
    bdCouplingB 1 = 3 / 4 ∧
      bdIndicialGamma 1 = 3 / 2 ∧
      -1 / 2 < bdIndicialGamma 1 ∧
      bdCouplingM 1 2 = -10 ∧
      4 * (1 : ℝ) + 2 * bdIndicialGamma 1 + bdCouplingM 1 2 + 3 = 0 ∧
      bdHillCoeff (3 / 2) (-10) (4 * Real.sqrt 2) 2 = 0 ∧
      (∀ k : ℕ, 2 ≤ k → bdHillCoeff (3 / 2) (-10) (4 * Real.sqrt 2) k = 0) ∧
      (bdEnergyPoly (3 / 2) 1).eval (4 * Real.sqrt 2) = 0 ∧
      (∀ N : ℕ, 2 ≤ N →
        (Polynomial.oppqTwoByTwoDet
          (bdOrthonormalCoeff 1) (bdMomentPolyMatrix (3 / 2) 1) N).eval
          (4 * Real.sqrt 2) = 0) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ),
        -deriv (deriv bdExcitedPsi) x + bdPotential (3 / 4) (-10) x * bdExcitedPsi x =
          (4 * Real.sqrt 2) * bdExcitedPsi x) := by
  have hb : bdCouplingB 1 = 3 / 4 := by
    rw [bdCouplingB_apply]
    norm_num
  have hγ : bdIndicialGamma 1 = 3 / 2 := by
    rw [bdIndicialGamma_apply]
    norm_num
  have hγ_gt : -1 / 2 < bdIndicialGamma 1 := by
    rw [hγ]
    norm_num
  have hm : bdCouplingM 1 2 = -10 := by
    rw [bdCouplingM_apply]
    norm_num
  have hqes : 4 * (1 : ℝ) + 2 * bdIndicialGamma 1 + bdCouplingM 1 2 + 3 = 0 := by
    rw [hγ, hm]
    norm_num
  have hqes_num : 4 * ((1 : ℕ) : ℝ) + 2 * (3 / 2 : ℝ) + (-10 : ℝ) + 3 = 0 := by norm_num
  have hhill1 : bdHillCoeff (3 / 2) (-10) (4 * Real.sqrt 2) 1 = -(Real.sqrt 2 / 2) := by
    rw [bdHillCoeff_one]
    ring
  have hhill2 : bdHillCoeff (3 / 2) (-10) (4 * Real.sqrt 2) 2 = 0 := by
    rw [bdHillCoeff_add_two, bdHillCoeff_zero, hhill1]
    simp only [CharP.cast_eq_zero]
    push_cast
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      (-(4 * Real.sqrt 2) * -(Real.sqrt 2 / 2) +
          (2 * (3 / 2 : ℝ) + -10 + 4 * (0 + 1) - 1) * 1) /
          (2 * (4 * (3 / 2 : ℝ) + 4 * (0 + 1) + 2))
          = (2 * Real.sqrt 2 ^ 2 - 4) / 24 := by ring
      _ = 0 := by rw [hsq]; norm_num
  have hhill_trunc : ∀ k : ℕ, 2 ≤ k → bdHillCoeff (3 / 2) (-10) (4 * Real.sqrt 2) k = 0 :=
    bdHillCoeff_truncate (n₀ := 1) (by norm_num : (-1 / 2 : ℝ) < 3 / 2) hqes_num hhill2
  have henergy : (bdEnergyPoly (3 / 2) 1).eval (4 * Real.sqrt 2) = 0 :=
    (bdEnergyPoly_eval_eq_zero_iff (n₀ := 1) (by norm_num : (-1 / 2 : ℝ) < 3 / 2)
      hqes_num (4 * Real.sqrt 2)).mpr hhill2
  have hoppq2 : ∀ N : ℕ, 2 ≤ N →
      (Polynomial.oppqTwoByTwoDet
        (bdOrthonormalCoeff 1) (bdMomentPolyMatrix (3 / 2) 1) N).eval (4 * Real.sqrt 2) = 0 := by
    intro N hN
    have hdvd := bd_two_by_two_factorization zero_lt_one 1 N hN
    rw [show 2 * (1 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at hdvd
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd henergy
  have hode : ∀ x ∈ Set.Ioi (0 : ℝ),
      -deriv (deriv bdExcitedPsi) x + bdPotential (3 / 4) (-10) x * bdExcitedPsi x =
        (4 * Real.sqrt 2) * bdExcitedPsi x := by
    obtain ⟨_, _, hΦ_ode⟩ := bdHillPoly_qes_bessis_ode (n₀ := 1)
      (by norm_num : (-1 / 2 : ℝ) < 3 / 2) hqes_num hhill2
    let H : ℝ[X] := ∑ k ∈ Finset.range 2,
      Polynomial.C (bdHillCoeff (3 / 2) (-10) (4 * Real.sqrt 2) k) * Polynomial.X ^ k
    have hH_eval : ∀ y : ℝ, H.eval (y ^ 2) = 1 - (Real.sqrt 2 / 2) * y ^ 2 := fun y ↦ by
      dsimp [H]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, bdHillCoeff_zero, hhill1]
      ring
    let Ft : ℝ → ℝ := fun y ↦ Real.exp (-(y ^ 4 / 2)) * H.eval (y ^ 2)
    let F : ℝ → ℝ := fun y ↦ Real.exp (y ^ 4 / 4) * Ft y
    let Φ : ℝ → ℝ := fun y ↦ y ^ (2 * (3 / 2 : ℝ)) * Real.exp (-(y ^ 4 / 2)) * H.eval (y ^ 2)
    have hFt_cd : ContDiffOn ℝ 2 Ft (Set.Ioi (0 : ℝ)) := by
      have hfn : Ft = fun y : ℝ ↦
          Real.exp (-(y ^ 4 / 2)) * (1 - (Real.sqrt 2 / 2) * y ^ 2) :=
        funext fun y ↦ by dsimp [Ft]; rw [hH_eval y]
      rw [hfn]
      exact (Real.contDiff_exp.comp (((contDiff_id.pow 4).div_const 2).neg)).mul
        (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))) |>.contDiffOn
    have hF_cd : ContDiffOn ℝ 2 F (Set.Ioi (0 : ℝ)) :=
      (Real.contDiff_exp.comp ((contDiff_id.pow 4).div_const 4)).contDiffOn.mul hFt_cd
    intro x hx
    have hΦ_eq : ∀ y ∈ Set.Ioi (0 : ℝ), Φ y = y ^ (2 * (3 / 2 : ℝ)) * Ft y := fun y _ ↦ by
      dsimp only [Φ, Ft]
      ring
    have hPsi_eq : ∀ y ∈ Set.Ioi (0 : ℝ), bdExcitedPsi y = y ^ (3 / 2 : ℝ) * F y := fun y _ ↦ by
      dsimp only [F, Ft]
      rw [bdExcitedPsi_apply, hH_eval y]
      have hexp : Real.exp (y ^ 4 / 4) * Real.exp (-(y ^ 4 / 2)) = Real.exp (-(y ^ 4 / 4)) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        y ^ (3 / 2 : ℝ) * (1 - (Real.sqrt 2 / 2) * y ^ 2) * Real.exp (-(y ^ 4 / 4))
            = y ^ (3 / 2 : ℝ) * (1 - (Real.sqrt 2 / 2) * y ^ 2) *
                (Real.exp (y ^ 4 / 4) * Real.exp (-(y ^ 4 / 2))) := by rw [hexp]
        _ = y ^ (3 / 2 : ℝ) * (Real.exp (y ^ 4 / 4) *
              (Real.exp (-(y ^ 4 / 2)) * (1 - (Real.sqrt 2 / 2) * y ^ 2))) := by ring
    have h1 := (bd_bessis_ode hΦ_eq hFt_cd hx).mpr (hΦ_ode x hx)
    have h2 := (bd_enhanced_ode (fun y _ ↦ rfl) hFt_cd hx).mpr h1
    have h2' : -deriv (deriv F) x - (2 * (3 / 2 : ℝ) / x) * deriv F x +
        ((-10 : ℝ) * x ^ 2 + x ^ 6) * F x = (4 * Real.sqrt 2) * F x := by
      linarith
    exact (bd_stripped_ode hPsi_eq hF_cd (by norm_num : (3 / 4 : ℝ) = (3 / 2) * (3 / 2 - 1))
      hx).mpr h2'
  exact ⟨hb, hγ, hγ_gt, hm, hqes, hhill2, hhill_trunc, henergy, hoppq2, hode⟩

/-! ### 4. Section 4.2 Odd-Parity Antiderivative Counterexample (`n_star = 0, σ_star = 1`) -/

/-- Section 4.2 odd-parity antiderivative counterexample and repaired witness
(`n_star = 0, σ_star = 1`):
1. For the explicit closed-form odd Gaussian–Hermite zero-moment function
   `Φ(x) = (-8 * x ^ 3 + 12 * x) * Real.exp (-x ^ 2)`, all moments of order `≤ 2` vanish, the
   explicit even `C^3` function `Υ(x) = Real.exp (-x ^ 2)` satisfies `iteratedDeriv 3 Υ = Φ`, and
   no odd `C^3` function `Υ₁` can satisfy `iteratedDeriv 3 Υ₁ = Φ`.
2. In the sextic odd parity sector (`σ_star = 1`, `n_star = 0`) at `(g, b, m) = (1, 0, -5)`,
   `IsSexticQesParams 1 0 (-5) 0 1` holds and `bessisEnergyPoly 1 0 (-5) 1 1 = Polynomial.X`, so
   for any nontrivial odd eigenstate `Ψ` at energy `E ≠ 0`, `bessisMoment 1 0 Ψ p = 0` for all
   `p < 3`, there exists an even exponentially decaying `C^3` antiderivative `Υ₂` with
   `iteratedDeriv 3 Υ₂ = bessisPhi 1 0 Ψ`, and no odd `C^3` antiderivative `Υ₂` can exist. -/
theorem section_four_two_odd_parity_counterexample :
    let Φ : ℝ → ℝ := fun x ↦ (-8 * x ^ 3 + 12 * x) * Real.exp (-x ^ 2)
    let Υ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
    (ContDiff ℝ 3 Φ ∧
      (∀ x : ℝ, Φ (-x) = -Φ x) ∧
      (∀ p ≤ 2, ∫ x : ℝ, x ^ p * Φ x = 0) ∧
      (∀ x : ℝ, Υ (-x) = Υ x) ∧
      ContDiff ℝ 3 Υ ∧
      (∀ x : ℝ, iteratedDeriv 3 Υ x = Φ x) ∧
      ¬ ∃ Υ₁ : ℝ → ℝ, (∀ x : ℝ, Υ₁ (-x) = -Υ₁ x) ∧
        ContDiff ℝ 3 Υ₁ ∧ ∀ x : ℝ, iteratedDeriv 3 Υ₁ x = Φ x) ∧
    (IsSexticQesParams 1 0 (-5) 0 1 ∧
      bessisEnergyPoly 1 0 (-5) 1 1 = Polynomial.X ∧
      ∀ {E : ℝ} {Ψ : ℝ → ℝ},
        E ≠ 0 →
        IsSexticEigenstate 1 0 (-5) E Ψ →
        (∀ x : ℝ, Ψ (-x) = -Ψ x) →
        (∃ x : ℝ, Ψ x ≠ 0) →
        (∀ p < 3, bessisMoment 1 0 Ψ p = 0) ∧
          (∃ Υ₂ : ℝ → ℝ, (∀ x : ℝ, Υ₂ (-x) = Υ₂ x) ∧
            ContDiff ℝ 3 Υ₂ ∧
            (∃ C > 0, ∃ a > 0, ∀ x : ℝ, |Υ₂ x| ≤ C * Real.exp (-a * |x|)) ∧
            iteratedDeriv 3 Υ₂ = bessisPhi 1 0 Ψ) ∧
          ¬ ∃ Υ₂ : ℝ → ℝ, (∀ x : ℝ, Υ₂ (-x) = -Υ₂ x) ∧
            ContDiff ℝ 3 Υ₂ ∧ ∀ x : ℝ, iteratedDeriv 3 Υ₂ x = bessisPhi 1 0 Ψ x) := by
  intro Φ Υ
  have hΦ_cd : ContDiff ℝ 3 Φ := by
    dsimp [Φ]
    fun_prop
  have hΦ_odd : ∀ x : ℝ, Φ (-x) = -Φ x := fun x ↦ by
    dsimp [Φ]
    ring_nf
  have hΥ_even : ∀ x : ℝ, Υ (-x) = Υ x := fun x ↦ by
    dsimp [Υ]
    ring_nf
  have hΥ_cd : ContDiff ℝ 3 Υ := by
    dsimp [Υ]
    fun_prop
  have hexp_deriv : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2)) ((-2 * y) * Real.exp (-y ^ 2)) y := fun y ↦ by
    have hsq : HasDerivAt (fun z : ℝ ↦ -z ^ 2) (-2 * y) y := by
      convert ((hasDerivAt_id' y).pow 2).neg using 1
      ring
    convert hsq.exp using 1
    ring
  have hΥ_deriv3 : ∀ x : ℝ, iteratedDeriv 3 Υ x = Φ x := by
    have h1 : deriv Υ = fun y : ℝ ↦ (-2 * y) * Real.exp (-y ^ 2) :=
      funext fun y ↦ (hexp_deriv y).deriv
    have h2 : deriv (fun y : ℝ ↦ (-2 * y) * Real.exp (-y ^ 2)) =
        fun y : ℝ ↦ (4 * y ^ 2 - 2) * Real.exp (-y ^ 2) := by
      ext y
      have hd : HasDerivAt (fun z : ℝ ↦ (-2 * z) * Real.exp (-z ^ 2))
          ((4 * y ^ 2 - 2) * Real.exp (-y ^ 2)) y := by
        convert ((hasDerivAt_id' y).const_mul (-2)).mul (hexp_deriv y) using 1
        ring
      exact hd.deriv
    have h3 : deriv (fun y : ℝ ↦ (4 * y ^ 2 - 2) * Real.exp (-y ^ 2)) = Φ := by
      ext y
      have hd : HasDerivAt (fun z : ℝ ↦ (4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) (Φ y) y := by
        convert ((((hasDerivAt_id' y).pow 2).const_mul 4).sub_const 2).mul (hexp_deriv y) using 1
        dsimp [Φ]
        ring
      exact hd.deriv
    intro x
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [h1, h2, h3]
  have hmom0 : ∫ x : ℝ, x ^ 0 * Φ x = 0 := integral_eq_zero_of_odd fun x ↦ by
    rw [hΦ_odd x]
    ring
  have hmom2 : ∫ x : ℝ, x ^ 2 * Φ x = 0 := integral_eq_zero_of_odd fun x ↦ by
    rw [hΦ_odd x]
    ring
  have hmom1 : ∫ x : ℝ, x ^ 1 * Φ x = 0 := by
    let G : ℝ → ℝ := fun x ↦ 4 * x ^ 3 * Real.exp (-x ^ 2)
    have hG_deriv : ∀ x : ℝ, HasDerivAt G (x ^ 1 * Φ x) x := fun x ↦ by
      have hpow : HasDerivAt (fun z : ℝ ↦ 4 * z ^ 3) (12 * x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).const_mul 4 using 1
        ring
      convert hpow.mul (hexp_deriv x) using 1
      dsimp [Φ]
      ring
    have hG_int : Integrable G := by
      have hfun : G = fun x : ℝ ↦ 4 * (x ^ 3 * Real.exp (-x ^ 2)) := funext fun x ↦ by
        dsimp [G]
        ring
      rw [hfun]
      exact (integrable_pow_mul_exp_neg_sq 3).const_mul 4
    have hF_int : Integrable (fun x : ℝ ↦ x ^ 1 * Φ x) := by
      have hfun : (fun x : ℝ ↦ x ^ 1 * Φ x) =
          fun x : ℝ ↦ (-8 : ℝ) * (x ^ 4 * Real.exp (-x ^ 2)) +
            12 * (x ^ 2 * Real.exp (-x ^ 2)) := funext fun x ↦ by
        dsimp [Φ]
        ring
      rw [hfun]
      exact ((integrable_pow_mul_exp_neg_sq 4).const_mul (-8)).add
        ((integrable_pow_mul_exp_neg_sq 2).const_mul 12)
    exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hG_deriv hF_int hG_int
  have hmom : ∀ p ≤ 2, ∫ x : ℝ, x ^ p * Φ x = 0 := by
    intro p hp
    rcases p with _ | _ | _ | p
    · exact hmom0
    · exact hmom1
    · exact hmom2
    · omega
  have hno_odd : ¬ ∃ Υ₁ : ℝ → ℝ, (∀ x : ℝ, Υ₁ (-x) = -Υ₁ x) ∧
      ContDiff ℝ 3 Υ₁ ∧ ∀ x : ℝ, iteratedDeriv 3 Υ₁ x = Φ x :=
    MeasureTheory.not_exists_odd_antideriv_odd_hermite_witness
  have hqes : IsSexticQesParams 1 0 (-5) 0 1 := by
    rw [isSexticQesParams_iff]
    norm_num
  have henergy : bessisEnergyPoly 1 0 (-5) 1 1 = Polynomial.X := by
    rw [bessisEnergyPoly_succ, bessisLambdaPoly_zero, bessisCm1_apply]
    simp
  refine ⟨⟨hΦ_cd, hΦ_odd, hmom, hΥ_even, hΥ_cd, hΥ_deriv3, hno_odd⟩,
    hqes, henergy, fun {E} {Ψ} hE hΨ hpar hne ↦ ?_⟩
  have hpar' : ∀ x : ℝ, Ψ (-x) = (-1 : ℝ) ^ 1 * Ψ x := fun x ↦ by
    simp [hpar x]
  have hnonqes : (bessisEnergyPoly 1 0 (-5) 1 (0 + 1)).eval E ≠ 0 := by
    rw [show (0 + 1 : ℕ) = 1 by rfl, henergy, Polynomial.eval_X]
    exact hE
  obtain ⟨_, hmom_lt, Υ₂, hΥ₂_even, hΥ₂_cd, hΥ₂_dec, hΥ₂_deriv⟩ :=
    non_qes_bessisPhi_even_antiderivative hqes hΨ hpar' hnonqes
  exact ⟨hmom_lt, ⟨Υ₂, hΥ₂_even, hΥ₂_cd, hΥ₂_dec, hΥ₂_deriv⟩,
    not_exists_odd_antiderivative_of_non_qes_odd_state (g := 1) (b := 0) 0 hpar hne⟩

/-! ### 5. Table 7 and Eq. (79) QES Higher-Moment Vanishing Counterexamples (`n_star = 2`) -/

/-- Counterexample to Table 7 (`main.tex` line 691): for the sextic anharmonic oscillator
`(g, b, m) = (1, 0, -11)` and `(n_star, σ_star) = (2, 0)` at QES eigenvalue `E = 0`, the QES
eigenstate `Ψ(x) = (1 - (2 / 3) * x ^ 4) * sexticAsymp 1 0 4 x` has nonzero zeroth Bessis
moment `v₀(0) ≠ 0`, yet `v₀(1) = 0`, refuting `{v_{σ_*}(ρ) ≠ 0 | ρ ≤ n_*}`. -/
theorem table7_sextic_qes_moment_vanishes_counterexample :
    let Ψ : ℝ → ℝ := fun x ↦ (1 - (2 / 3 : ℝ) * x ^ 4) * sexticAsymp 1 0 4 x
    IsSexticQesParams 1 0 (-11) 2 0 ∧
      (bessisEnergyPoly 1 0 (-11) 0 3).eval 0 = 0 ∧
      IsSexticEigenstate 1 0 (-11) 0 Ψ ∧
      (∀ x : ℝ, Ψ (-x) = Ψ x) ∧
      bessisParityMoment 1 0 Ψ 0 0 ≠ 0 ∧
      bessisParityMoment 1 0 Ψ 0 1 = 0 := by
  intro Ψ
  have hqes : IsSexticQesParams 1 0 (-11) 2 0 := by
    rw [isSexticQesParams_iff]
    refine ⟨Or.inl rfl, one_pos, ?_⟩
    norm_num
  have hc0 : (configSeriesPoly 1 0 (-11) 0 0).eval 0 = 1 := by
    simp only [configSeriesPoly_zero, eval_one]
  have hc1 : (configSeriesPoly 1 0 (-11) 0 1).eval 0 = 0 := by
    simp only [configSeriesPoly_one, eval_mul, eval_C, eval_sub, eval_X,
      CharP.cast_eq_zero, Real.sqrt_one]
    norm_num
  have hc2 : (configSeriesPoly 1 0 (-11) 0 2).eval 0 = -(2 / 3 : ℝ) := by
    rw [configSeriesPoly_add_two]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, hc0, hc1,
      CharP.cast_eq_zero, Real.sqrt_one]
    norm_num
  have hcfg_root : (configSeriesPoly 1 0 (-11) 0 3).eval 0 = 0 := by
    rw [configSeriesPoly_add_two]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, hc1, hc2,
      CharP.cast_eq_zero, Real.sqrt_one]
    norm_num
  have hbd_root : (bessisEnergyPoly 1 0 (-11) 0 3).eval 0 = 0 :=
    (bessisEnergyPoly_eval_eq_zero_iff_configSeriesPoly hqes 0).2 hcfg_root
  have hcons := isSexticEigenstate_of_configSeriesPoly_root one_pos (Or.inl rfl) hqes hcfg_root
  have hQ_eq : (∑ i ∈ Finset.range 3,
      C ((configSeriesPoly 1 0 (-11) 0 i).eval 0) * X ^ i) =
      1 - C (2 / 3 : ℝ) * X ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hc0, hc1, hc2]
    simp only [map_one, pow_zero, mul_one, map_zero, zero_mul, add_zero, map_neg]
    ring
  have hΨ_eq : (fun x : ℝ ↦ x ^ 0 *
      (∑ i ∈ Finset.range 3,
        C ((configSeriesPoly 1 0 (-11) 0 i).eval 0) * X ^ i).eval (x ^ 2) *
      sexticAsymp 1 0 4 x) = Ψ := by
    ext x
    rw [hQ_eq]
    simp only [Ψ, pow_zero, one_mul, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hEig : IsSexticEigenstate 1 0 (-11) 0 Ψ := by
    rw [← hΨ_eq]
    exact hcons.1
  have hne : ∃ x : ℝ, Ψ x ≠ 0 := ⟨0, by simp [Ψ, sexticAsymp_apply]⟩
  have hform : ∀ x : ℝ, Ψ x = x ^ 0 * (1 - C (2 / 3 : ℝ) * X ^ 2).eval (x ^ 2) *
      sexticAsymp 1 0 4 x := by
    intro x
    simp only [Ψ, pow_zero, one_mul, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have hdeg : (1 - C (2 / 3 : ℝ) * X ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hseed : bessisParityMoment 1 0 Ψ 0 0 ≠ 0 :=
    (oppq_nonvanishing_seed_of_qes_form hqes hEig hne hdeg hform).1
  have hmom1 : bessisParityMoment 1 0 Ψ 0 1 = 0 := by
    have hrec := bessis_even_moment_equation one_pos hEig 0
    rw [Real.sqrt_one] at hrec
    have h8 : (-8 : ℝ) * bessisParityMoment 1 0 Ψ 0 1 = 0 := by
      calc (-8 : ℝ) * bessisParityMoment 1 0 Ψ 0 1
          = (-11 + 3 * 1 - 0 ^ 2 / (4 * 1) + 4 * 1 * ((0 : ℕ) : ℝ)) *
              bessisParityMoment 1 0 Ψ 0 1 := by norm_num
      _ = (0 - 0 / 1 * (2 * ((0 : ℕ) : ℝ) + 1 / 2)) * bessisParityMoment 1 0 Ψ 0 0 +
            2 * ((0 : ℕ) : ℝ) * (2 * ((0 : ℕ) : ℝ) - 1) *
              bessisParityMoment 1 0 Ψ 0 (0 - 1) := hrec
      _ = 0 := by simp
    linarith
  refine ⟨hqes, hbd_root, hEig, ?_, hseed, hmom1⟩
  intro x
  simp only [Ψ, sexticAsymp_even]
  ring

/-- Counterexample to Eq. (79) (`main.tex` line 1113): for the Bender–Dunne sextic potential
with `s = 1`, `γ = 3 / 2`, `b = 3 / 4`, `n₀ = 2`, `J = 3`, `m = -14` at QES eigenvalue `E = 0`,
the Bessis transform `Φ(x) = x ^ 3 * exp (-(x ^ 4 / 2)) * (1 - (1 / 3) * x ^ 4)` solves the
Bessis ODE on `(0, ∞)` and satisfies `ν(0) = 1 / 6 ≠ 0`, yet `ν(1) = 0`, refuting
`ν_QES(ρ) ≠ 0` for all `0 ≤ ρ ≤ n₀`. -/
theorem eq79_bd_qes_moment_vanishes_counterexample :
    let Φ : ℝ → ℝ :=
      fun x ↦ x ^ (2 * (3 / 2 : ℝ)) * Real.exp (-(x ^ 4 / 2)) * (1 - (1 / 3 : ℝ) * x ^ 4)
    bdCouplingB 1 = 3 / 4 ∧
      bdIndicialGamma 1 = 3 / 2 ∧
      4 * (2 : ℝ) + 2 * bdIndicialGamma 1 + bdCouplingM 1 3 + 3 = 0 ∧
      bdHillCoeff (3 / 2) (-14) 0 3 = 0 ∧
      (bdEnergyPoly (3 / 2) 2).eval 0 = 0 ∧
      (∀ x ∈ Set.Ioi (0 : ℝ),
        x * deriv (deriv Φ) x + 2 * (-(3 / 2 : ℝ) + x ^ 4) * deriv Φ x +
          (-2 * (3 / 2 : ℝ) - (-14 : ℝ) + 3) * x ^ 3 * Φ x + 0 * x * Φ x +
          (2 * (3 / 2 : ℝ) / x) * Φ x = 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * 0) * Φ x) = 1 / 6 ∧
      (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * 1) * Φ x) = 0 := by
  intro Φ
  have hb : bdCouplingB 1 = 3 / 4 := by rw [bdCouplingB_apply]; norm_num
  have hγ : bdIndicialGamma 1 = 3 / 2 := by rw [bdIndicialGamma_apply]; norm_num
  have hqes : 4 * ((2 : ℕ) : ℝ) + 2 * (3 / 2 : ℝ) + (-14 : ℝ) + 3 = 0 := by norm_num
  have hc0 : bdHillCoeff (3 / 2) (-14) 0 0 = 1 := rfl
  have hc1 : bdHillCoeff (3 / 2) (-14) 0 1 = 0 := by
    simp only [bdHillCoeff_one, neg_zero, zero_div]
  have hc2 : bdHillCoeff (3 / 2) (-14) 0 2 = -(1 / 3 : ℝ) := by
    rw [bdHillCoeff_add_two, hc0, hc1]
    norm_num
  have hhill : bdHillCoeff (3 / 2) (-14) 0 3 = 0 := by
    rw [bdHillCoeff_add_two, hc1, hc2]
    norm_num
  have hbd : (bdEnergyPoly (3 / 2) 2).eval 0 = 0 :=
    (bdEnergyPoly_eval_eq_zero_iff (by norm_num : (-1 / 2 : ℝ) < 3 / 2) 2 hqes 0).2 hhill
  have hode_raw := bdHillPoly_qes_bessis_ode (by norm_num : (-1 / 2 : ℝ) < 3 / 2) 2 hqes hhill
  have hH_eq : (∑ k ∈ Finset.range (2 + 1), C (bdHillCoeff (3 / 2) (-14) 0 k) * X ^ k) =
      1 - C (1 / 3 : ℝ) * X ^ 2 := by
    rw [show (2 + 1 : ℕ) = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [hc0, hc1, hc2]
    simp only [map_one, pow_zero, mul_one, map_zero, zero_mul, add_zero, map_neg]
    ring
  have hΦ_eq : (fun y : ℝ ↦ y ^ (2 * (3 / 2 : ℝ)) * Real.exp (-(y ^ 4 / 2)) *
      (∑ k ∈ Finset.range (2 + 1),
        C (bdHillCoeff (3 / 2) (-14) 0 k) * X ^ k).eval (y ^ 2)) = Φ := by
    ext y
    rw [hH_eq]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, Φ]
    ring
  have hΦ_pt : ∀ y : ℝ, y ^ (2 * (3 / 2 : ℝ)) * Real.exp (-(y ^ 4 / 2)) *
      (∑ k ∈ Finset.range (2 + 1),
        C (bdHillCoeff (3 / 2) (-14) 0 k) * X ^ k).eval (y ^ 2) = Φ y :=
    fun y ↦ congrFun hΦ_eq y
  have hode : ∀ x ∈ Set.Ioi (0 : ℝ),
      x * deriv (deriv Φ) x + 2 * (-(3 / 2 : ℝ) + x ^ 4) * deriv Φ x +
        (-2 * (3 / 2 : ℝ) - (-14 : ℝ) + 3) * x ^ 3 * Φ x + 0 * x * Φ x +
        (2 * (3 / 2 : ℝ) / x) * Φ x = 0 := by
    intro x hx
    have h := hode_raw.2.2 x hx
    dsimp only at h
    rw [hΦ_eq, hΦ_pt x] at h
    exact h
  have hν0 : (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * 0) * Φ x) = 1 / 6 := by
    have hcov := bdWeight_moment_mul_poly_eq (s := 1) (1 - C (1 / 3 : ℝ) * X ^ 2) 0
    have hcov' : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * 0) * Φ x =
        ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 0 * (1 - C (1 / 3 : ℝ) * X ^ 2).eval ξ * bdWeight 1 ξ := by
      rw [hcov]
      congr 1
      ext x
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, Φ]
      have h3 : (2 : ℝ) * (2 * 1 - 1 / 2) = 2 * (3 / 2 : ℝ) := by norm_num
      rw [h3]
      ring
    rw [hcov']
    have hsplit : (fun ξ : ℝ ↦ ξ ^ 0 * (1 - C (1 / 3 : ℝ) * X ^ 2).eval ξ * bdWeight 1 ξ) =
        (fun ξ : ℝ ↦ ξ ^ 0 * bdWeight 1 ξ - (1 / 3 : ℝ) * (ξ ^ 2 * bdWeight 1 ξ)) := by
      ext ξ
      simp only [pow_zero, one_mul, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [hsplit, integral_sub (integrableOn_Ioi_pow_mul_bdWeight one_pos 0)
      ((integrableOn_Ioi_pow_mul_bdWeight one_pos 2).const_mul _), integral_const_mul,
      bdWeight_moment_eq_gamma one_pos 0, bdWeight_moment_eq_gamma one_pos 2]
    norm_num [Real.Gamma_one, Real.Gamma_two]
  have hν1 : (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * 1) * Φ x) = 0 := by
    have hcov := bdWeight_moment_mul_poly_eq (s := 1) (1 - C (1 / 3 : ℝ) * X ^ 2) 1
    have hcov' : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * 1) * Φ x =
        ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 1 * (1 - C (1 / 3 : ℝ) * X ^ 2).eval ξ * bdWeight 1 ξ := by
      rw [hcov]
      congr 1
      ext x
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, Φ]
      have h3 : (2 : ℝ) * (2 * 1 - 1 / 2) = 2 * (3 / 2 : ℝ) := by norm_num
      rw [h3]
      ring
    rw [hcov']
    have hsplit : (fun ξ : ℝ ↦ ξ ^ 1 * (1 - C (1 / 3 : ℝ) * X ^ 2).eval ξ * bdWeight 1 ξ) =
        (fun ξ : ℝ ↦ ξ ^ 1 * bdWeight 1 ξ - (1 / 3 : ℝ) * (ξ ^ 3 * bdWeight 1 ξ)) := by
      ext ξ
      simp only [pow_one, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [hsplit, integral_sub (integrableOn_Ioi_pow_mul_bdWeight one_pos 1)
      ((integrableOn_Ioi_pow_mul_bdWeight one_pos 3).const_mul _), integral_const_mul,
      bdWeight_moment_eq_gamma one_pos 1, bdWeight_moment_eq_gamma one_pos 3]
    push_cast
    have hG : Real.Gamma (3 / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2 + 1) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) := by
      have : ((3 : ℝ) / 2 + 1) = ((1 : ℝ) / 2 + 1) + 1 := by ring
      rw [this, Real.rpow_add_one (by norm_num)]
      ring
    have h05 : (1 : ℝ) / 2 + 1 = 3 / 2 := by norm_num
    rw [h2, hG, h05]
    ring
  refine ⟨hb, hγ, ?_, hhill, hbd, hode, hν0, hν1⟩
  rw [bdIndicialGamma_apply, bdCouplingM_apply]
  norm_num

end Papers.arxiv_1402_5868

end
