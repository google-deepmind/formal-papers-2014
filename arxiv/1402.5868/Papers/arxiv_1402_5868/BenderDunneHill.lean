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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Bender–Dunne Sextic Potential: Hamiltonian, Hill Series & Stripped Equations

This module formalizes the quasi-exactly solvable (QES) and orthogonal polynomial projection
quantization (OPPQ) analysis of the Bender–Dunne sextic potential
$V_{\mathrm{BD}}(x) = b x^{-2} + m x^2 + x^6$ on $(0, \infty)$.

## Main declarations

* `bdCouplingB`, `bdCouplingM`, `bdIndicialGamma`, `bdPotential`: coupling parameters
  $b = \frac{1}{4}(4s - 1)(4s - 3)$, $m = -(4s + 4J - 2)$, indicial exponent
  $\gamma = 2s - \frac{1}{2}$, and potential $V_{\mathrm{BD}}(x) = b x^{-2} + m x^2 + x^6$.
* `bdIndicialGamma_sq_sub`, `bdIndicialGamma_gt_neg_half`, `bd_qes_param_iff`: indicial equation
  $\gamma^2 - \gamma - b = 0$, square-integrability threshold $s > 0 \iff \gamma > -\frac{1}{2}$,
  and the QES parameter constraint $4n_* + 2\gamma + m + 3 = 0 \iff J = n_* + 1$.
* `bdHillCoeff`, `bdHillPoly`, `bdHillCoeff_truncate`: three-term configuration-space Hill
  power-series recurrence, its energy-polynomial lift, and exact series truncation when
  $c_{n_* + 1}(E) = 0$.
* `bd_stripped_ode`, `bd_stripped_moment_eq`: indicial-stripped ($m_s = 3$) differential equation
  and four-step moment recursion.
* `bd_enhanced_ode`, `bd_enhanced_moment_eq`: exponentially-enhanced ($m_s = 1$) differential
  equation and moment recursion.
* `monicThreeTerm`, `monicThreeTerm_monic_natDegree`, `monicThreeTerm_distinct_roots`,
  `bdHillPoly_distinct_roots`: Sturm-interlacing simple real-root theorem for general monic
  three-term orthogonal polynomial recurrences and for the degree-$(n_0 + 1)$ Hill truncation
  polynomial `bdHillPoly γ m (n₀ + 1)`.

## Source correspondence

Section 7, Eqs. (67)--(74) of `arXiv:1402.5868v1` (Handy, Vrinceanu, Gupta, 2014):
* Eqs. (67)--(68): `bdCouplingB`, `bdCouplingM`, `bdIndicialGamma`, `bdPotential`,
  `bdIndicialGamma_sq_sub`, `bdIndicialGamma_gt_neg_half`.
* Eqs. (69)--(70): `bdHillCoeff`, `bdHillPoly`, `bd_qes_param_iff`, `bdHillCoeff_truncate`,
  `bdHillPoly_distinct_roots`.
* Eqs. (71)--(72): `bd_stripped_ode`, `bd_stripped_moment_eq`.
* Eqs. (73)--(74): `bd_enhanced_ode`, `bd_enhanced_moment_eq`.

## Formalization notes

In Section 7, Eq. (69) of `arXiv:1402.5868v1` (`main.tex` line 1016), the numerator of
$c_{i+1}(E)$ prints lowercase $-e\,c_i(E)$ instead of $-E\,c_i(E)$; `bdHillCoeff` and
`bdHillPoly` use the exact energy variable $E$.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_1402_5868

/-! ### 1. Bender–Dunne Hamiltonian, Indicial Exponent & QES Constraint -/

/-- The centrifugal coupling parameter `b = (4 * s - 1) * (4 * s - 3) / 4`. -/
@[expose]
noncomputable def bdCouplingB (s : ℝ) : ℝ :=
  (4 * s - 1) * (4 * s - 3) / 4

/-- Definitional unfolding of `bdCouplingB`. -/
theorem bdCouplingB_def (s : ℝ) :
    bdCouplingB s = (4 * s - 1) * (4 * s - 3) / 4 :=
  rfl

/-- Application lemma for `bdCouplingB`. -/
@[simp, grind =]
theorem bdCouplingB_apply (s : ℝ) :
    bdCouplingB s = (4 * s - 1) * (4 * s - 3) / 4 :=
  rfl

/-- The quadratic coupling parameter `m = -(4 * s + 4 * J - 2)`. -/
@[expose]
def bdCouplingM (s J : ℝ) : ℝ :=
  -(4 * s + 4 * J - 2)

/-- Definitional unfolding of `bdCouplingM`. -/
theorem bdCouplingM_def (s J : ℝ) :
    bdCouplingM s J = -(4 * s + 4 * J - 2) :=
  rfl

/-- Application lemma for `bdCouplingM`. -/
@[simp, grind =]
theorem bdCouplingM_apply (s J : ℝ) :
    bdCouplingM s J = -(4 * s + 4 * J - 2) :=
  rfl

/-- The indicial exponent `γ = 2 * s - 1 / 2`. -/
@[expose]
noncomputable def bdIndicialGamma (s : ℝ) : ℝ :=
  2 * s - 1 / 2

/-- Definitional unfolding of `bdIndicialGamma`. -/
theorem bdIndicialGamma_def (s : ℝ) :
    bdIndicialGamma s = 2 * s - 1 / 2 :=
  rfl

/-- Application lemma for `bdIndicialGamma`. -/
@[simp, grind =]
theorem bdIndicialGamma_apply (s : ℝ) :
    bdIndicialGamma s = 2 * s - 1 / 2 :=
  rfl

/-- The Bender–Dunne sextic potential `V_BD(x) = b / x^2 + m * x^2 + x^6`. -/
@[expose]
noncomputable def bdPotential (b m x : ℝ) : ℝ :=
  b / x ^ 2 + m * x ^ 2 + x ^ 6

/-- Definitional unfolding of `bdPotential`. -/
theorem bdPotential_def (b m x : ℝ) :
    bdPotential b m x = b / x ^ 2 + m * x ^ 2 + x ^ 6 :=
  rfl

/-- Application lemma for `bdPotential`. -/
@[simp, grind =]
theorem bdPotential_apply (b m x : ℝ) :
    bdPotential b m x = b / x ^ 2 + m * x ^ 2 + x ^ 6 :=
  rfl

/-- The indicial exponent `γ = bdIndicialGamma s` satisfies the indicial equation
`γ ^ 2 - γ - bdCouplingB s = 0`. -/
theorem bdIndicialGamma_sq_sub (s : ℝ) :
    (bdIndicialGamma s) ^ 2 - bdIndicialGamma s - bdCouplingB s = 0 := by
  simp only [bdIndicialGamma_apply, bdCouplingB_apply]
  ring

/-- Square-integrability threshold near the origin: `0 < s ↔ -1 / 2 < bdIndicialGamma s`. -/
theorem bdIndicialGamma_gt_neg_half (s : ℝ) :
    0 < s ↔ -1 / 2 < bdIndicialGamma s := by
  simp only [bdIndicialGamma_apply]
  constructor <;> intro h <;> linarith

/-- Equivalence of the QES parameter constraint `4 * n₀ + 2 * γ + m + 3 = 0` with
`J = n₀ + 1`. -/
theorem bd_qes_param_iff (s J : ℝ) (n₀ : ℕ) :
    4 * (n₀ : ℝ) + 2 * bdIndicialGamma s + bdCouplingM s J + 3 = 0 ↔ J = (n₀ : ℝ) + 1 := by
  simp only [bdIndicialGamma_apply, bdCouplingM_apply]
  constructor <;> intro h <;> linarith

/-! ### 2. Hill Representation Power Series & Truncation -/

/-- The `i`-th configuration-space Hill power-series coefficient `c_i(E)`. -/
@[expose]
noncomputable def bdHillCoeff (γ m E : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -E / (4 * γ + 2)
  | i + 2 =>
      (-E * bdHillCoeff γ m E (i + 1) +
        (2 * γ + m + 4 * (i + 1) - 1) * bdHillCoeff γ m E i) /
      (((i + 2 : ℕ) : ℝ) * (4 * γ + 4 * (i + 1) + 2))

/-- Definitional unfolding of `bdHillCoeff`. -/
theorem bdHillCoeff_def (γ m E : ℝ) (i : ℕ) :
    bdHillCoeff γ m E i =
      match i with
      | 0 => 1
      | 1 => -E / (4 * γ + 2)
      | j + 2 =>
          (-E * bdHillCoeff γ m E (j + 1) +
            (2 * γ + m + 4 * (j + 1) - 1) * bdHillCoeff γ m E j) /
          (((j + 2 : ℕ) : ℝ) * (4 * γ + 4 * (j + 1) + 2)) := by
  cases i with
  | zero => rfl
  | succ j => cases j <;> rfl

/-- Zero-index value `bdHillCoeff γ m E 0 = 1`. -/
@[simp, grind =]
theorem bdHillCoeff_zero (γ m E : ℝ) :
    bdHillCoeff γ m E 0 = 1 :=
  rfl

/-- First-index value `bdHillCoeff γ m E 1 = -E / (4 * γ + 2)`. -/
@[simp, grind =]
theorem bdHillCoeff_one (γ m E : ℝ) :
    bdHillCoeff γ m E 1 = -E / (4 * γ + 2) :=
  rfl

/-- Recurrence relation for `bdHillCoeff` at index `i + 2`. -/
@[simp, grind =]
theorem bdHillCoeff_add_two (γ m E : ℝ) (i : ℕ) :
    bdHillCoeff γ m E (i + 2) =
      (-E * bdHillCoeff γ m E (i + 1) +
        (2 * γ + m + 4 * (i + 1) - 1) * bdHillCoeff γ m E i) /
      (((i + 2 : ℕ) : ℝ) * (4 * γ + 4 * (i + 1) + 2)) :=
  rfl

/-- The `i`-th Hill coefficient viewed as a polynomial in the energy variable `E`. -/
@[expose]
noncomputable def bdHillPoly (γ m : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C ((4 * γ + 2)⁻¹) * (-X)
  | i + 2 =>
      C ((((i + 2 : ℕ) : ℝ) * (4 * γ + 4 * (i + 1) + 2))⁻¹) *
        (-X * bdHillPoly γ m (i + 1) +
          C (2 * γ + m + 4 * (i + 1) - 1) * bdHillPoly γ m i)

/-- Definitional unfolding of `bdHillPoly`. -/
theorem bdHillPoly_def (γ m : ℝ) (i : ℕ) :
    bdHillPoly γ m i =
      match i with
      | 0 => 1
      | 1 => C ((4 * γ + 2)⁻¹) * (-X)
      | j + 2 =>
          C ((((j + 2 : ℕ) : ℝ) * (4 * γ + 4 * (j + 1) + 2))⁻¹) *
            (-X * bdHillPoly γ m (j + 1) +
              C (2 * γ + m + 4 * (j + 1) - 1) * bdHillPoly γ m j) := by
  cases i with
  | zero => rfl
  | succ j => cases j <;> rfl

/-- Zero-index value `bdHillPoly γ m 0 = 1`. -/
@[simp, grind =]
theorem bdHillPoly_zero (γ m : ℝ) :
    bdHillPoly γ m 0 = 1 :=
  rfl

/-- First-index value `bdHillPoly γ m 1 = C ((4 * γ + 2)⁻¹) * (-X)`. -/
@[simp, grind =]
theorem bdHillPoly_one (γ m : ℝ) :
    bdHillPoly γ m 1 = C ((4 * γ + 2)⁻¹) * (-X) :=
  rfl

/-- Recurrence relation for `bdHillPoly` at index `i + 2`. -/
@[simp, grind =]
theorem bdHillPoly_add_two (γ m : ℝ) (i : ℕ) :
    bdHillPoly γ m (i + 2) =
      C ((((i + 2 : ℕ) : ℝ) * (4 * γ + 4 * (i + 1) + 2))⁻¹) *
        (-X * bdHillPoly γ m (i + 1) +
          C (2 * γ + m + 4 * (i + 1) - 1) * bdHillPoly γ m i) :=
  rfl

/-- Evaluating `bdHillPoly γ m i` at `E` yields `bdHillCoeff γ m E i`. -/
@[simp, grind =]
theorem bdHillPoly_eval (γ m E : ℝ) (i : ℕ) :
    (bdHillPoly γ m i).eval E = bdHillCoeff γ m E i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | _ | j
    · simp
    · simp [div_eq_inv_mul]
    · rw [bdHillPoly_add_two, bdHillCoeff_add_two]
      simp only [eval_mul, eval_C, eval_add, eval_neg, eval_X]
      rw [ih (j + 1) (by omega), ih j (by omega), div_eq_inv_mul]

/-- Exact truncation of the Hill series: under `-1 / 2 < γ` and the QES constraint
`4 * n₀ + 2 * γ + m + 3 = 0`, vanishing of `bdHillCoeff γ m E (n₀ + 1)` implies vanishing of
`bdHillCoeff γ m E k` for all `k ≥ n₀ + 1`. -/
theorem bdHillCoeff_truncate {γ m E : ℝ} {n₀ : ℕ} (_hγ : -1 / 2 < γ)
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0)
    (hzero : bdHillCoeff γ m E (n₀ + 1) = 0) :
    ∀ k : ℕ, n₀ + 1 ≤ k → bdHillCoeff γ m E k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact hzero
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [bdHillCoeff_add_two]
      have hj1 : bdHillCoeff γ m E (j + 1) = 0 := ih (j + 1) (by omega) (by omega)
      rw [hj1, mul_zero, zero_add]
      rcases eq_or_lt_of_le (show n₀ ≤ j by omega) with rfl | hj_gt
      · have hcoeff : 2 * γ + m + 4 * ((n₀ : ℝ) + 1) - 1 = 0 := by linarith
        rw [hcoeff, zero_mul, zero_div]
      · have hj0 : bdHillCoeff γ m E j = 0 := ih j (by omega) (by omega)
        rw [hj0, mul_zero, zero_div]

/-! ### 3. Indicial-Stripped and Exponentially-Enhanced Representations -/

private lemma bd_deriv_eqOn_open {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ U, f y = g y) {x : ℝ} (hx : x ∈ U) :
    deriv f x = deriv g x :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg)

private lemma bd_deriv_deriv_eqOn_open {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : ∀ y ∈ U, f y = g y) {x : ℝ} (hx : x ∈ U) :
    deriv (deriv f) x = deriv (deriv g) x :=
  bd_deriv_eqOn_open hU (fun _ hy ↦ bd_deriv_eqOn_open hU hfg hy) hx

/-- Differentiability at interior points for `C^2` functions on an open set. -/
theorem bd_contDiffOn_two_differentiableAt {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : ℝ} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hx)

private lemma bd_contDiffOn_two_deriv_differentiableAt {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : ℝ} (hx : x ∈ U) : DifferentiableAt ℝ (deriv f) x := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by decide)
  exact (hf1.differentiableOn (by decide)).differentiableAt (hU.mem_nhds hx)

/-- Auxiliary calculus/integrability lemma `bd_deriv_rpow_mul`. -/
theorem bd_deriv_rpow_mul {α : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ioi (0 : ℝ))) {x : ℝ} (hx : 0 < x) :
    deriv (fun z : ℝ ↦ z ^ α * g z) x =
      α * x ^ (α - 1) * g x + x ^ α * deriv g x := by
  have hdiff : DifferentiableAt ℝ g x := bd_contDiffOn_two_differentiableAt isOpen_Ioi hg hx
  have hr : HasDerivAt (fun z : ℝ ↦ z ^ α) (α * x ^ (α - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne'))
  exact (hr.mul hdiff.hasDerivAt).deriv

/-- Auxiliary calculus/integrability lemma `bd_deriv_deriv_rpow_mul`. -/
theorem bd_deriv_deriv_rpow_mul {α : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ioi (0 : ℝ))) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun z : ℝ ↦ z ^ α * g z)) x =
      α * (α - 1) * x ^ (α - 2) * g x +
        2 * α * x ^ (α - 1) * deriv g x + x ^ α * deriv (deriv g) x := by
  rw [bd_deriv_eqOn_open isOpen_Ioi (fun y hy ↦ bd_deriv_rpow_mul hg hy) hx]
  have hg_diff : DifferentiableAt ℝ g x := bd_contDiffOn_two_differentiableAt isOpen_Ioi hg hx
  have hg'_diff : DifferentiableAt ℝ (deriv g) x :=
    bd_contDiffOn_two_deriv_differentiableAt isOpen_Ioi hg hx
  have hr1 : HasDerivAt (fun y : ℝ ↦ y ^ (α - 1)) ((α - 1) * x ^ (α - 2)) x := by
    simpa [show α - 1 - 1 = α - 2 by ring] using
      (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne'))
  have hr0 : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne'))
  have hd := (hr1.const_mul α).mul hg_diff.hasDerivAt |>.add (hr0.mul hg'_diff.hasDerivAt)
  exact hd.deriv.trans (by ring)

/-- Auxiliary calculus/integrability lemma `bd_rpow_sub_eq_div`. -/
theorem bd_rpow_sub_eq_div {x α : ℝ} (hx : 0 < x) :
    x ^ (α - 1) = x ^ α / x := by
  have h : x ^ α = x ^ (α - 1) * x := by
    calc x ^ α = x ^ ((α - 1) + 1) := by ring_nf
    _ = x ^ (α - 1) * x ^ (1 : ℝ) := Real.rpow_add hx (α - 1) 1
    _ = x ^ (α - 1) * x := by rw [Real.rpow_one]
  exact eq_div_of_mul_eq hx.ne' h.symm

/-- Auxiliary calculus/integrability lemma `bd_rpow_sub_two_eq_div`. -/
theorem bd_rpow_sub_two_eq_div {x α : ℝ} (hx : 0 < x) :
    x ^ (α - 2) = x ^ α / x ^ 2 := by
  have h : x ^ α = x ^ (α - 2) * x ^ 2 := by
    calc x ^ α = x ^ ((α - 2) + 2) := by ring_nf
    _ = x ^ (α - 2) * x ^ (2 : ℝ) := Real.rpow_add hx (α - 2) 2
    _ = x ^ (α - 2) * x ^ 2 := by rw [Real.rpow_two]
  exact eq_div_of_mul_eq (pow_ne_zero 2 hx.ne') h.symm

/-- Indicial-stripped ($m_s = 3$) differential equation equivalence on `(0, ∞)`: under
`Ψ x = x ^ γ * F x` and `b = γ * (γ - 1)`, the Bender–Dunne Schrödinger equation reduces to the
stripped equation for `F`. -/
theorem bd_stripped_ode {γ m E b : ℝ} {Ψ F : ℝ → ℝ}
    (hΨ : ∀ x ∈ Set.Ioi (0 : ℝ), Ψ x = x ^ γ * F x)
    (hF : ContDiffOn ℝ 2 F (Set.Ioi (0 : ℝ)))
    (hb : b = γ * (γ - 1)) {x : ℝ} (hx : 0 < x) :
    -deriv (deriv Ψ) x + bdPotential b m x * Ψ x = E * Ψ x ↔
      -deriv (deriv F) x - (2 * γ / x) * deriv F x + (m * x ^ 2 + x ^ 6) * F x = E * F x := by
  have hxg_pos : 0 < x ^ γ := Real.rpow_pos_of_pos hx γ
  have hΨ'' : deriv (deriv Ψ) x =
      γ * (γ - 1) * x ^ (γ - 2) * F x +
        2 * γ * x ^ (γ - 1) * deriv F x + x ^ γ * deriv (deriv F) x := by
    rw [bd_deriv_deriv_eqOn_open isOpen_Ioi hΨ hx]
    exact bd_deriv_deriv_rpow_mul hF hx
  have hcomb : -deriv (deriv Ψ) x + bdPotential b m x * Ψ x - E * Ψ x =
      x ^ γ * (-deriv (deriv F) x - (2 * γ / x) * deriv F x +
        (m * x ^ 2 + x ^ 6) * F x - E * F x) := by
    rw [hΨ'', hΨ x hx, hb, bdPotential_apply, bd_rpow_sub_eq_div hx, bd_rpow_sub_two_eq_div hx]
    field_simp [hx.ne']
    ring
  rw [← sub_eq_zero, hcomb, mul_eq_zero, or_iff_right hxg_pos.ne', sub_eq_zero]

/-- Auxiliary calculus/integrability lemma `bd_pow_mul_exp_neg_le_const`. -/
theorem bd_pow_mul_exp_neg_le_const (q : ℕ) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    x ^ q * Real.exp (-a * x) ≤ (q / a : ℝ) ^ q := by
  cases q with
  | zero =>
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, zero_div]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  | succ m =>
    have hm : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have h1 : a * x / (m + 1 : ℕ) ≤ Real.exp (a * x / (m + 1 : ℕ)) :=
      le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
    have h2 : (a * x / (m + 1 : ℕ)) ^ (m + 1) ≤ Real.exp (a * x) := by
      calc (a * x / (m + 1 : ℕ)) ^ (m + 1)
          ≤ (Real.exp (a * x / (m + 1 : ℕ))) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) h1 (m + 1)
      _ = Real.exp ((m + 1 : ℕ) * (a * x / (m + 1 : ℕ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (a * x) := by rw [mul_div_cancel₀ _ hm.ne']
    calc x ^ (m + 1) * Real.exp (-a * x)
        = ((m + 1 : ℕ) / a : ℝ) ^ (m + 1) *
            ((a * x / (m + 1 : ℕ)) ^ (m + 1) * Real.exp (-a * x)) := by
          rw [div_pow, div_pow, mul_pow]
          field_simp [ha.ne', hm.ne']
    _ ≤ ((m + 1 : ℕ) / a : ℝ) ^ (m + 1) * (Real.exp (a * x) * Real.exp (-a * x)) := by
          gcongr
    _ = ((m + 1 : ℕ) / a : ℝ) ^ (m + 1) := by
          rw [← Real.exp_add, show a * x + -a * x = 0 by ring, Real.exp_zero, mul_one]

/-- Auxiliary calculus/integrability lemma `bd_rpow_mul_exp_neg_bound`. -/
theorem bd_rpow_mul_exp_neg_bound {C a : ℝ} (ha : 0 < a) (q : ℝ) :
    ∃ M : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ y : ℝ, |y| ≤ C * Real.exp (-a * x) →
      |x ^ q * y| ≤ M * Real.exp (-(a / 2) * x) := by
  let k : ℕ := Nat.ceil (max q 0)
  have ha2 : 0 < a / 2 := by linarith
  refine ⟨max C 0 * (k / (a / 2) : ℝ) ^ k, fun x hx1 y hy ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hxq : x ^ q ≤ x ^ k := by
    calc x ^ q ≤ x ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 ((le_max_left q 0).trans (Nat.le_ceil _))
    _ = x ^ k := Real.rpow_natCast x k
  have h1 : |y| ≤ max C 0 * Real.exp (-a * x) :=
    hy.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  have h2 : x ^ k * Real.exp (-(a / 2) * x) ≤ (k / (a / 2) : ℝ) ^ k :=
    bd_pow_mul_exp_neg_le_const k ha2 hx0
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0 q)]
  calc x ^ q * |y|
      ≤ x ^ k * (max C 0 * Real.exp (-a * x)) :=
        mul_le_mul hxq h1 (abs_nonneg _) (pow_nonneg hx0 k)
  _ = max C 0 * (x ^ k * Real.exp (-(a / 2) * x)) * Real.exp (-(a / 2) * x) := by
        have hexp : Real.exp (-a * x) = Real.exp (-(a / 2) * x) * Real.exp (-(a / 2) * x) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp]; ring
  _ ≤ max C 0 * (k / (a / 2) : ℝ) ^ k * Real.exp (-(a / 2) * x) := by gcongr

/-- Auxiliary calculus/integrability lemma `bd_tendsto_rpow_nhdsGT_zero`. -/
theorem bd_tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  rwa [Real.zero_rpow hp.ne'] at h

/-- Auxiliary calculus/integrability lemma `bd_tendsto_Ici_rpow_mul_atTop_zero`. -/
theorem bd_tendsto_Ici_rpow_mul_atTop_zero {Φ : ℝ → ℝ}
    {C a : ℝ} (ha : 0 < a) (hdecay : ∀ x ∈ Set.Ici (1 : ℝ), |Φ x| ≤ C * Real.exp (-a * x))
    (q : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ q * Φ x) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := bd_rpow_mul_exp_neg_bound ha q (C := C)
  have hlim : Tendsto (fun x : ℝ ↦ M * Real.exp (-(a / 2) * x)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ -(a / 2) * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul M
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx1
  simpa [Real.norm_eq_abs] using hM x hx1 (Φ x) (hdecay x hx1)

private lemma tendsto_Ici_pow_mul_atTop_zero {Φ : ℝ → ℝ}
    {C a : ℝ} (ha : 0 < a) (hdecay : ∀ x ∈ Set.Ici (1 : ℝ), |Φ x| ≤ C * Real.exp (-a * x))
    (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * Φ x) atTop (𝓝 0) :=
  (bd_tendsto_Ici_rpow_mul_atTop_zero ha hdecay (k : ℝ)).congr fun x ↦ by
    rw [Real.rpow_natCast]

/-- Auxiliary calculus/integrability lemma `bd_integrableOn_Ioi_eps_rpow_mul`. -/
theorem bd_integrableOn_Ioi_eps_rpow_mul {ε : ℝ} (hε : 0 < ε) {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Ioi (0 : ℝ)))
    {C a : ℝ} (ha : 0 < a) (hdecay : ∀ x ∈ Set.Ici (1 : ℝ), |Φ x| ≤ C * Real.exp (-a * x))
    (q : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ q * Φ x) (Set.Ioi ε) := by
  obtain ⟨M, hM⟩ := bd_rpow_mul_exp_neg_bound ha q (C := C)
  have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ q * Φ x) (Set.Ioi (1 : ℝ)) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ q * Φ x)
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (by linarith [mem_Ioi.mp hx] : x ≠ 0)).mul
        (hΦ_cont.mono (Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable measurableSet_Ioi
    refine ((integrableOn_exp_mul_Ioi (a := -(a / 2)) (by linarith) 1).const_mul M).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa [Real.norm_eq_abs] using hM x (le_of_lt hx) (Φ x) (hdecay x (le_of_lt hx))
  rcases le_or_gt 1 ε with h1ε | hε1
  · exact hint1.mono_set (Ioi_subset_Ioi h1ε)
  · have hcont_ioc : ContinuousOn (fun x : ℝ ↦ x ^ q * Φ x) (Set.Icc ε 1) :=
      (continuousOn_id.rpow_const fun x (hx : x ∈ Set.Icc ε 1) ↦
        Or.inl (lt_of_lt_of_le hε hx.1).ne').mul
        (hΦ_cont.mono fun x (hx : x ∈ Set.Icc ε 1) ↦ lt_of_lt_of_le hε hx.1)
    rw [← Ioc_union_Ioi_eq_Ioi hε1.le]
    exact (hcont_ioc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hint1

private lemma integrableOn_Ioi_pow_mul_of_exp_decay {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)))
    {C a : ℝ} (ha : 0 < a) (hdecay : ∀ x ∈ Set.Ioi (0 : ℝ), |f x| ≤ C * Real.exp (-a * x))
    (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * f x) (Set.Ioi (0 : ℝ)) := by
  have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ k * f x) (Set.Ioi (1 : ℝ)) :=
    (bd_integrableOn_Ioi_eps_rpow_mul zero_lt_one hf_cont ha
      (fun x hx ↦ hdecay x (lt_of_lt_of_le zero_lt_one hx)) (k : ℝ)).congr_fun
      (fun x _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
  have hmeas01 : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k * f x)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((continuous_pow k).continuousOn.mul
      (hf_cont.mono fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦ hx.1)).aestronglyMeasurable
      measurableSet_Ioc
  have hint01 : IntegrableOn (fun x : ℝ ↦ x ^ k * f x) (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_const (C := max C 0) (hs := measure_Ioc_lt_top.ne)).mono' hmeas01 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1.le]
    have hxpow : x ^ k ≤ 1 := pow_le_one₀ hx.1.le hx.2
    have hexp : Real.exp (-a * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
    have hfx : |f x| ≤ max C 0 :=
      (hdecay x hx.1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
      |>.trans (mul_le_of_le_one_right (le_max_right C 0) hexp)
    calc x ^ k * |f x| ≤ 1 * max C 0 := mul_le_mul hxpow hfx (abs_nonneg _) zero_le_one
    _ = max C 0 := one_mul _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hint01.union hint1

private lemma tendsto_pow_succ_mul_deriv_nhdsGT {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici (0 : ℝ))) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (k + 1) * deriv f x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hf'_c0 : ContinuousWithinAt (derivWithin f (Set.Ici (0 : ℝ))) (Set.Ici (0 : ℝ)) 0 :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by decide)) 0 self_mem_Ici
  have heq : deriv f =ᶠ[𝓝[>] (0 : ℝ)] derivWithin f (Set.Ici (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (derivWithin_of_isOpen isOpen_Ioi hx).symm.trans
      (derivWithin_subset Ioi_subset_Ici_self (isOpen_Ioi.uniqueDiffWithinAt hx)
        (hf.differentiableOn (by decide) x (Ioi_subset_Ici_self hx)))
  have hd : Tendsto (deriv f) (𝓝[>] (0 : ℝ)) (𝓝 (derivWithin f (Set.Ici (0 : ℝ)) 0)) :=
    (hf'_c0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr' heq.symm
  have hp : Tendsto (fun x : ℝ ↦ x ^ (k + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_pow (k + 1)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simpa using hp.mul hd

private lemma tendsto_pow_succ_mul_nhdsGT {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici (0 : ℝ))) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (k + 1) * f x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    (hf.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hp : Tendsto (fun x : ℝ ↦ x ^ (k + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_pow (k + 1)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simpa using hp.mul hc

/-- Four-step moment recursion for regular exponentially decaying solutions `F` of the
indicial-stripped equation on `(0, ∞)`. -/
theorem bd_stripped_moment_eq {γ m E : ℝ} {F : ℝ → ℝ}
    (hF_cd : ContDiffOn ℝ 2 F (Set.Ici (0 : ℝ)))
    (hF_decay : ∃ C a : ℝ, 0 < a ∧ ∀ x ∈ Set.Ioi (0 : ℝ),
      |F x| ≤ C * Real.exp (-a * x) ∧ |deriv F x| ≤ C * Real.exp (-a * x))
    (hF_ode : ∀ x ∈ Set.Ioi (0 : ℝ),
      -deriv (deriv F) x - (2 * γ / x) * deriv F x + (m * x ^ 2 + x ^ 6) * F x = E * F x)
    (ρ : ℕ) :
    let u : ℕ → ℝ := fun k ↦ ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * F x
    u (ρ + 4) = -m * u (ρ + 2) + E * u (ρ + 1) +
      2 * ((ρ : ℝ) + 1 - γ) * (2 * (ρ : ℝ) + 1) * u ρ := by
  intro u
  obtain ⟨C, a, ha, hdec⟩ := hF_decay
  have hF_ioi : ContDiffOn ℝ 2 F (Set.Ioi (0 : ℝ)) := hF_cd.mono Ioi_subset_Ici_self
  have hu_int : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * F x) (Set.Ioi (0 : ℝ)) :=
    fun k ↦ integrableOn_Ioi_pow_mul_of_exp_decay hF_ioi.continuousOn ha
      (fun x hx ↦ (hdec x hx).1) (2 * k)
  let c : ℝ := 2 * ((ρ : ℝ) + 1 - γ)
  let d : ℝ := 2 * ((ρ : ℝ) + 1 - γ) * (2 * (ρ : ℝ) + 1)
  let g : ℝ → ℝ := fun x ↦ x ^ (2 * ρ + 2) * deriv F x - c * x ^ (2 * ρ + 1) * F x
  let g' : ℝ → ℝ := fun x ↦
    x ^ (2 * (ρ + 4)) * F x + m * (x ^ (2 * (ρ + 2)) * F x) -
      E * (x ^ (2 * (ρ + 1)) * F x) - d * (x ^ (2 * ρ) * F x)
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have hF_diff : DifferentiableAt ℝ F x := bd_contDiffOn_two_differentiableAt isOpen_Ioi hF_ioi hx
    have hF'_diff : DifferentiableAt ℝ (deriv F) x :=
      bd_contDiffOn_two_deriv_differentiableAt isOpen_Ioi hF_ioi hx
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ (2 * ρ + 2) * deriv F z)
        (((2 * ρ + 2 : ℕ) : ℝ) * x ^ (2 * ρ + 1) * deriv F x +
          x ^ (2 * ρ + 2) * deriv (deriv F) x) x := by
      convert (hasDerivAt_pow (2 * ρ + 2) x).mul hF'_diff.hasDerivAt using 1
      simp
    have hd2 : HasDerivAt (fun z : ℝ ↦ c * z ^ (2 * ρ + 1) * F z)
        (c * (((2 * ρ + 1 : ℕ) : ℝ) * x ^ (2 * ρ)) * F x +
          c * x ^ (2 * ρ + 1) * deriv F x) x := by
      convert ((hasDerivAt_pow (2 * ρ + 1) x).const_mul c).mul hF_diff.hasDerivAt using 1
      simp [mul_assoc]
    have hp : ∀ k : ℕ, x ^ (2 * ρ + k) = x ^ k * x ^ (2 * ρ) := fun k ↦ by
      rw [pow_add, mul_comm (x ^ (2 * ρ))]
    have hode : (-deriv (deriv F) x - (2 * γ / x) * deriv F x +
        (m * x ^ 2 + x ^ 6) * F x - E * F x) * (x ^ 2 * x ^ (2 * ρ)) = 0 := by
      rw [sub_eq_zero.mpr (hF_ode x hx), zero_mul]
    have hdiv : ((2 * γ / x) * deriv F x) * (x ^ 2 * x ^ (2 * ρ)) =
        2 * γ * x * x ^ (2 * ρ) * deriv F x := by
      field_simp [hx.ne']
    convert hd1.sub hd2 using 1
    simp only [g', c, d, show 2 * (ρ + 4) = 2 * ρ + 8 by ring,
      show 2 * (ρ + 2) = 2 * ρ + 4 by ring, show 2 * (ρ + 1) = 2 * ρ + 2 by ring, hp]
    push_cast
    linear_combination hode + hdiv
  have hg_cont : ContinuousWithinAt g (Set.Ici (0 : ℝ)) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have hg0 : g 0 = 0 := by simp [g]
    rw [ContinuousWithinAt, hg0]
    have ht2 : Tendsto (fun x : ℝ ↦ c * x ^ (2 * ρ + 1) * F x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_pow_succ_mul_nhdsGT hF_cd (2 * ρ)).const_mul c
    simpa [g] using (tendsto_pow_succ_mul_deriv_nhdsGT hF_cd (2 * ρ + 1)).sub ht2
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have ht1 := tendsto_Ici_pow_mul_atTop_zero ha
      (fun x hx ↦ (hdec x (lt_of_lt_of_le zero_lt_one hx)).2) (2 * ρ + 2)
    have ht2 := (tendsto_Ici_pow_mul_atTop_zero ha
      (fun x hx ↦ (hdec x (lt_of_lt_of_le zero_lt_one hx)).1) (2 * ρ + 1)).const_mul c
    simpa [g, mul_assoc] using ht1.sub ht2
  have hg'_int : IntegrableOn g' (Set.Ioi (0 : ℝ)) :=
    (((hu_int (ρ + 4)).add ((hu_int (ρ + 2)).const_mul m)).sub
      ((hu_int (ρ + 1)).const_mul E)).sub ((hu_int ρ).const_mul d)
  have hint0 : ∫ x in Set.Ioi (0 : ℝ), g' x = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int hg_top]
    simp [g]
  have h12 : IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * (ρ + 4)) * F x + m * (x ^ (2 * (ρ + 2)) * F x)) (Set.Ioi (0 : ℝ)) :=
    (hu_int (ρ + 4)).add ((hu_int (ρ + 2)).const_mul m)
  have h123 : IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * (ρ + 4)) * F x + m * (x ^ (2 * (ρ + 2)) * F x) -
        E * (x ^ (2 * (ρ + 1)) * F x)) (Set.Ioi (0 : ℝ)) :=
    h12.sub ((hu_int (ρ + 1)).const_mul E)
  dsimp [g'] at hint0
  rw [integral_sub h123 ((hu_int ρ).const_mul d), integral_sub h12 ((hu_int (ρ + 1)).const_mul E),
    integral_add (hu_int (ρ + 4)) ((hu_int (ρ + 2)).const_mul m),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint0
  dsimp [d] at hint0
  linarith

/-- Exponentially-enhanced ($m_s = 1$) differential equation equivalence on `(0, ∞)` under
`F x = Real.exp (x ^ 4 / 4) * Ft x`. -/
theorem bd_enhanced_ode {γ m E : ℝ} {F Ft : ℝ → ℝ}
    (hF : ∀ x ∈ Set.Ioi (0 : ℝ), F x = Real.exp (x ^ 4 / 4) * Ft x)
    (hFt : ContDiffOn ℝ 2 Ft (Set.Ioi (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    -deriv (deriv F) x - (2 * γ / x) * deriv F x + (m * x ^ 2 + x ^ 6 - E) * F x = 0 ↔
      x * deriv (deriv Ft) x + 2 * (γ + x ^ 4) * deriv Ft x +
        (2 * γ - m + 3) * x ^ 3 * Ft x + E * x * Ft x = 0 := by
  have hexp_deriv : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.exp (z ^ 4 / 4)) (y ^ 3 * Real.exp (y ^ 4 / 4)) y := by
    intro y
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 4 / 4) (y ^ 3) y := by
      convert (hasDerivAt_pow 4 y).div_const 4 using 1
      ring
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (y ^ 4 / 4)).comp y hp
  have hF'_eq : ∀ y ∈ Set.Ioi (0 : ℝ),
      deriv F y = Real.exp (y ^ 4 / 4) * (deriv Ft y + y ^ 3 * Ft y) := by
    intro y hy
    have hFt_diff : DifferentiableAt ℝ Ft y := bd_contDiffOn_two_differentiableAt isOpen_Ioi hFt hy
    have hd := (hexp_deriv y).mul hFt_diff.hasDerivAt
    rw [bd_deriv_eqOn_open isOpen_Ioi hF hy]
    exact hd.deriv.trans (by ring)
  have hF'' : deriv (deriv F) x =
      Real.exp (x ^ 4 / 4) *
        (deriv (deriv Ft) x + 2 * x ^ 3 * deriv Ft x + (3 * x ^ 2 + x ^ 6) * Ft x) := by
    rw [bd_deriv_eqOn_open isOpen_Ioi hF'_eq hx]
    have hFt_diff : DifferentiableAt ℝ Ft x := bd_contDiffOn_two_differentiableAt isOpen_Ioi hFt hx
    have hFt'_diff : DifferentiableAt ℝ (deriv Ft) x :=
      bd_contDiffOn_two_deriv_differentiableAt isOpen_Ioi hFt hx
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 * Ft y)
        (3 * x ^ 2 * Ft x + x ^ 3 * deriv Ft x) x := by
      convert (hasDerivAt_pow 3 x).mul hFt_diff.hasDerivAt using 1
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 4 / 4) * (deriv Ft y + y ^ 3 * Ft y))
        (x ^ 3 * Real.exp (x ^ 4 / 4) * (deriv Ft x + x ^ 3 * Ft x) +
          Real.exp (x ^ 4 / 4) * (deriv (deriv Ft) x + (3 * x ^ 2 * Ft x + x ^ 3 * deriv Ft x)))
        x := by
      convert (hexp_deriv x).mul (hFt'_diff.hasDerivAt.add h3) using 1
    exact hd.deriv.trans (by ring)
  have hcomb : -deriv (deriv F) x - (2 * γ / x) * deriv F x + (m * x ^ 2 + x ^ 6 - E) * F x =
      -(Real.exp (x ^ 4 / 4) / x) *
        (x * deriv (deriv Ft) x + 2 * (γ + x ^ 4) * deriv Ft x +
          (2 * γ - m + 3) * x ^ 3 * Ft x + E * x * Ft x) := by
    rw [hF'', hF'_eq x hx, hF x hx]
    field_simp [hx.ne']
    ring
  have hfac_ne : -(Real.exp (x ^ 4 / 4) / x) ≠ 0 :=
    neg_ne_zero.mpr (div_pos (Real.exp_pos _) hx).ne'
  rw [hcomb, mul_eq_zero, or_iff_right hfac_ne]

/-- Moment recursion for regular exponentially decaying solutions `Ft` of the
exponentially-enhanced equation on `(0, ∞)`. -/
theorem bd_enhanced_moment_eq {γ m E : ℝ} {Ft : ℝ → ℝ}
    (hFt_cd : ContDiffOn ℝ 2 Ft (Set.Ici (0 : ℝ)))
    (hFt_decay : ∃ C a : ℝ, 0 < a ∧ ∀ x ∈ Set.Ioi (0 : ℝ),
      |Ft x| ≤ C * Real.exp (-a * x) ∧ |deriv Ft x| ≤ C * Real.exp (-a * x))
    (hFt_ode : ∀ x ∈ Set.Ioi (0 : ℝ),
      x * deriv (deriv Ft) x + 2 * (γ + x ^ 4) * deriv Ft x +
        (2 * γ - m + 3) * x ^ 3 * Ft x + E * x * Ft x = 0)
    (ρ : ℕ) :
    let u : ℕ → ℝ := fun k ↦ ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Ft x
    (4 * (ρ : ℝ) - 2 * γ + m + 7) * u (ρ + 2) =
      E * u (ρ + 1) + 2 * (2 * (ρ : ℝ) + 1) * ((ρ : ℝ) + 1 - γ) * u ρ := by
  intro u
  obtain ⟨C, a, ha, hdec⟩ := hFt_decay
  have hFt_ioi : ContDiffOn ℝ 2 Ft (Set.Ioi (0 : ℝ)) := hFt_cd.mono Ioi_subset_Ici_self
  have hu_int : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ (2 * k) * Ft x) (Set.Ioi (0 : ℝ)) :=
    fun k ↦ integrableOn_Ioi_pow_mul_of_exp_decay hFt_ioi.continuousOn ha
      (fun x hx ↦ (hdec x hx).1) (2 * k)
  let c : ℝ := 2 * (γ - (ρ : ℝ) - 1)
  let d : ℝ := 2 * (2 * (ρ : ℝ) + 1) * ((ρ : ℝ) + 1 - γ)
  let g : ℝ → ℝ := fun x ↦
    x ^ (2 * ρ + 2) * deriv Ft x + (2 * x ^ (2 * ρ + 5) + c * x ^ (2 * ρ + 1)) * Ft x
  let g' : ℝ → ℝ := fun x ↦
    (4 * (ρ : ℝ) - 2 * γ + m + 7) * (x ^ (2 * (ρ + 2)) * Ft x) -
      E * (x ^ (2 * (ρ + 1)) * Ft x) - d * (x ^ (2 * ρ) * Ft x)
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have hFt_diff : DifferentiableAt ℝ Ft x :=
      bd_contDiffOn_two_differentiableAt isOpen_Ioi hFt_ioi hx
    have hFt'_diff : DifferentiableAt ℝ (deriv Ft) x :=
      bd_contDiffOn_two_deriv_differentiableAt isOpen_Ioi hFt_ioi hx
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ (2 * ρ + 2) * deriv Ft z)
        (((2 * ρ + 2 : ℕ) : ℝ) * x ^ (2 * ρ + 1) * deriv Ft x +
          x ^ (2 * ρ + 2) * deriv (deriv Ft) x) x := by
      convert (hasDerivAt_pow (2 * ρ + 2) x).mul hFt'_diff.hasDerivAt using 1
      simp
    have hd_poly : HasDerivAt (fun z : ℝ ↦ 2 * z ^ (2 * ρ + 5) + c * z ^ (2 * ρ + 1))
        (2 * (((2 * ρ + 5 : ℕ) : ℝ) * x ^ (2 * ρ + 4)) +
          c * (((2 * ρ + 1 : ℕ) : ℝ) * x ^ (2 * ρ))) x := by
      convert ((hasDerivAt_pow (2 * ρ + 5) x).const_mul 2).add
        ((hasDerivAt_pow (2 * ρ + 1) x).const_mul c) using 1
      simp
    have hp : ∀ k : ℕ, x ^ (2 * ρ + k) = x ^ k * x ^ (2 * ρ) := fun k ↦ by
      rw [pow_add, mul_comm (x ^ (2 * ρ))]
    have hode : (x * deriv (deriv Ft) x + 2 * (γ + x ^ 4) * deriv Ft x +
        (2 * γ - m + 3) * x ^ 3 * Ft x + E * x * Ft x) * (x * x ^ (2 * ρ)) = 0 := by
      rw [hFt_ode x hx, zero_mul]
    convert hd1.add (hd_poly.mul hFt_diff.hasDerivAt) using 1
    simp only [g', c, d, show 2 * (ρ + 2) = 2 * ρ + 4 by ring,
      show 2 * (ρ + 1) = 2 * ρ + 2 by ring, hp]
    push_cast
    linear_combination -hode
  have hg_cont : ContinuousWithinAt g (Set.Ici (0 : ℝ)) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have hg0 : g 0 = 0 := by simp [g]
    rw [ContinuousWithinAt, hg0]
    have ht2 := (tendsto_pow_succ_mul_nhdsGT hFt_cd (2 * ρ + 4)).const_mul 2
    have ht3 := (tendsto_pow_succ_mul_nhdsGT hFt_cd (2 * ρ)).const_mul c
    have hfun : g = fun x : ℝ ↦ x ^ (2 * ρ + 2) * deriv Ft x +
        (2 * (x ^ (2 * ρ + 5) * Ft x) + c * (x ^ (2 * ρ + 1) * Ft x)) := by
      ext x; simp [g]; ring
    rw [hfun]
    simpa using (tendsto_pow_succ_mul_deriv_nhdsGT hFt_cd (2 * ρ + 1)).add (ht2.add ht3)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have ht1 := tendsto_Ici_pow_mul_atTop_zero ha
      (fun x hx ↦ (hdec x (lt_of_lt_of_le zero_lt_one hx)).2) (2 * ρ + 2)
    have ht2 := (tendsto_Ici_pow_mul_atTop_zero ha
      (fun x hx ↦ (hdec x (lt_of_lt_of_le zero_lt_one hx)).1) (2 * ρ + 5)).const_mul 2
    have ht3 := (tendsto_Ici_pow_mul_atTop_zero ha
      (fun x hx ↦ (hdec x (lt_of_lt_of_le zero_lt_one hx)).1) (2 * ρ + 1)).const_mul c
    have hfun : g = fun x : ℝ ↦ x ^ (2 * ρ + 2) * deriv Ft x +
        (2 * (x ^ (2 * ρ + 5) * Ft x) + c * (x ^ (2 * ρ + 1) * Ft x)) := by
      ext x; simp [g]; ring
    rw [hfun]
    simpa using ht1.add (ht2.add ht3)
  have hg'_int : IntegrableOn g' (Set.Ioi (0 : ℝ)) :=
    (((hu_int (ρ + 2)).const_mul (4 * (ρ : ℝ) - 2 * γ + m + 7)).sub
      ((hu_int (ρ + 1)).const_mul E)).sub ((hu_int ρ).const_mul d)
  have hint0 : ∫ x in Set.Ioi (0 : ℝ), g' x = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int hg_top]
    simp [g]
  have h12 : IntegrableOn
      (fun x : ℝ ↦ (4 * (ρ : ℝ) - 2 * γ + m + 7) * (x ^ (2 * (ρ + 2)) * Ft x) -
        E * (x ^ (2 * (ρ + 1)) * Ft x)) (Set.Ioi (0 : ℝ)) :=
    ((hu_int (ρ + 2)).const_mul (4 * (ρ : ℝ) - 2 * γ + m + 7)).sub ((hu_int (ρ + 1)).const_mul E)
  dsimp [g'] at hint0
  rw [integral_sub h12 ((hu_int ρ).const_mul d),
    integral_sub ((hu_int (ρ + 2)).const_mul (4 * (ρ : ℝ) - 2 * γ + m + 7))
      ((hu_int (ρ + 1)).const_mul E),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint0
  dsimp [d] at hint0
  linarith


/-- Monic three-term polynomial recurrence `P 0 = 1`, `P 1 = X`,
`P (k + 2) = X * P (k + 1) - C (β k) * P k`. -/
@[expose]
noncomputable def monicThreeTerm (β : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | k + 2 => X * monicThreeTerm β (k + 1) - C (β k) * monicThreeTerm β k

/-- Zero-index value `monicThreeTerm β 0 = 1`. -/
@[simp, grind =]
theorem monicThreeTerm_zero (β : ℕ → ℝ) :
    monicThreeTerm β 0 = 1 := by
  simp [monicThreeTerm]

/-- First-index value `monicThreeTerm β 1 = X`. -/
@[simp, grind =]
theorem monicThreeTerm_one (β : ℕ → ℝ) :
    monicThreeTerm β 1 = X := by
  simp [monicThreeTerm]

/-- Recurrence relation for `monicThreeTerm` at index `k + 2`. -/
@[simp, grind =]
theorem monicThreeTerm_add_two (β : ℕ → ℝ) (k : ℕ) :
    monicThreeTerm β (k + 2) =
      X * monicThreeTerm β (k + 1) - C (β k) * monicThreeTerm β k := by
  simp [monicThreeTerm]

/-- Definitional unfolding of `monicThreeTerm`. -/
theorem monicThreeTerm_def (β : ℕ → ℝ) (k : ℕ) :
    monicThreeTerm β k =
      match k with
      | 0 => 1
      | 1 => X
      | j + 2 => X * monicThreeTerm β (j + 1) - C (β j) * monicThreeTerm β j := by
  rcases k with _ | _ | j
  · exact monicThreeTerm_zero β
  · exact monicThreeTerm_one β
  · exact monicThreeTerm_add_two β j

/-- Degree and monicity of `monicThreeTerm β m`. -/
theorem monicThreeTerm_monic_natDegree (β : ℕ → ℝ) (m : ℕ) :
    (monicThreeTerm β m).Monic ∧ (monicThreeTerm β m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · exact ⟨monic_one, natDegree_one⟩
    · exact ⟨monic_X, natDegree_X⟩
    · obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨_, hd0⟩ := ih k (by omega)
      have hxm : (X * monicThreeTerm β (k + 1)).Monic := monic_X.mul hm1
      have hxd : (X * monicThreeTerm β (k + 1)).natDegree = k + 2 := by
        rw [natDegree_mul X_ne_zero hm1.ne_zero, natDegree_X, hd1, add_comm]
      have hcd : (C (β k) * monicThreeTerm β k).natDegree <
          (X * monicThreeTerm β (k + 1)).natDegree := by
        rw [hxd]
        exact (natDegree_C_mul_le (β k) _).trans_lt (by omega)
      rw [monicThreeTerm_add_two]
      exact ⟨hxm.sub_of_left (degree_lt_degree hcd),
        (natDegree_sub_eq_left_of_natDegree_lt hcd).trans hxd⟩

private lemma exists_root_Ioo_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hneg : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with ha | ha
  · have hb : 0 < f b := by nlinarith
    exact intermediate_value_Ioo hab.le hf.continuousOn ⟨ha, hb⟩
  · have hb : f b < 0 := by nlinarith
    exact intermediate_value_Ioo' hab.le hf.continuousOn ⟨hb, ha⟩

private lemma monic_pos_for_large_x {P : ℝ[X]} (hP : P.Monic) (hd : 1 ≤ P.natDegree) :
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

private lemma monicThreeTerm_roots_aux (β : ℕ → ℝ) (n : ℕ) (hβ : ∀ k < n, 0 < β k) :
    ∀ m : ℕ, m ≤ n + 1 →
      ∃ r : Fin m → ℝ, StrictMono r ∧
        (∀ i : Fin m, (monicThreeTerm β m).eval (r i) = 0) ∧
        (1 ≤ m → ∀ i : Fin m,
          0 < (-1 : ℝ) ^ (m - 1 - i.1) * (monicThreeTerm β (m - 1)).eval (r i)) := by
  have hneg_pow : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ (-1) (k + 1), pow_succ (-1) k]
      linear_combination ih
  intro m _hm
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun h ↦ by omega⟩
  | succ m ih =>
    rcases m with _ | m
    · refine ⟨fun _ ↦ 0, fun i j hij ↦ by omega, fun i ↦ by simp, fun _ i ↦ ?_⟩
      simp
    · obtain ⟨r, hr_mono, hr_root, hr_sign⟩ := ih (by omega)
      set Q₀ := monicThreeTerm β m
      set Q₁ := monicThreeTerm β (m + 1)
      set Q₂ := monicThreeTerm β (m + 2)
      obtain ⟨hQ₁_monic, hQ₁_deg⟩ := monicThreeTerm_monic_natDegree β (m + 1)
      obtain ⟨hQ₂_monic, hQ₂_deg⟩ := monicThreeTerm_monic_natDegree β (m + 2)
      have hβm : 0 < β m := hβ m (by omega)
      have hQ₂_sign : ∀ i : Fin (m + 1),
          0 < (-1 : ℝ) ^ (m + 1 - i.1) * Q₂.eval (r i) := by
        intro i
        have hrec : Q₂.eval (r i) = r i * Q₁.eval (r i) - β m * Q₀.eval (r i) := by
          simp [Q₂, Q₁, Q₀]
        rw [hrec, hr_root i, mul_zero, zero_sub]
        have hexp : m + 1 - i.1 = (m - i.1) + 1 := by omega
        rw [hexp, pow_succ]
        have hi_sign := hr_sign (by omega) i
        have hmul : (-1 : ℝ) ^ (m - i.1) * (-1) * -(β m * Q₀.eval (r i)) =
            β m * ((-1 : ℝ) ^ (m - i.1) * Q₀.eval (r i)) := by ring
        rw [hmul]
        exact mul_pos hβm hi_sign
      obtain ⟨M₁, hM₁⟩ := monic_pos_for_large_x hQ₂_monic (by rw [hQ₂_deg]; omega)
      let P_neg : ℝ[X] := C ((-1 : ℝ) ^ (m + 2)) * Q₂.comp (-X)
      have hnx_deg : (-X : ℝ[X]).natDegree = 1 := by simp
      have hnx_lc : (-X : ℝ[X]).leadingCoeff = -1 := by simp
      have hcomp_deg : (Q₂.comp (-X)).natDegree = m + 2 := by
        rw [natDegree_comp, hnx_deg, mul_one, hQ₂_deg]
      have hcomp_lc : (Q₂.comp (-X)).leadingCoeff = (-1 : ℝ) ^ (m + 2) := by
        rw [leadingCoeff_comp (by rw [hnx_deg]; exact one_ne_zero), hnx_lc,
          hQ₂_monic.leadingCoeff, hQ₂_deg, one_mul]
      have hc_ne : (-1 : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hP_deg : P_neg.natDegree = m + 2 := by rw [natDegree_C_mul hc_ne, hcomp_deg]
      have hP_monic : P_neg.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, hcomp_lc]
        rcases neg_one_pow_eq_or ℝ (m + 2) with h | h <;> rw [h] <;> norm_num
      obtain ⟨M₂, hM₂⟩ := monic_pos_for_large_x hP_monic (by rw [hP_deg]; omega)
      let r0 := r ⟨0, Nat.succ_pos m⟩
      let rm := r ⟨m, Nat.lt_succ_self m⟩
      let B : ℝ := max (max M₁ M₂) (max (|r0| + 1) (|rm| + 1))
      have hB_pos : 0 < Q₂.eval B :=
        lt_of_lt_of_le zero_lt_one (hM₁ B ((le_max_left _ _).trans (le_max_left _ _)))
      have hB_neg : 0 < (-1 : ℝ) ^ (m + 2) * Q₂.eval (-B) := by
        have h := lt_of_lt_of_le zero_lt_one (hM₂ B ((le_max_right _ _).trans (le_max_left _ _)))
        simpa [P_neg] using h
      have hBr0 : -B < r0 := by
        have h1 : |r0| + 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
        linarith [abs_nonneg r0, neg_abs_le r0]
      have hrmB : rm < B := by
        have h1 : |rm| + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
        linarith [le_abs_self rm]
      have h0_exists : ∃ x ∈ Set.Ioo (-B) r0, Q₂.eval x = 0 := by
        refine exists_root_Ioo_of_mul_neg Q₂.continuous hBr0 ?_
        have h1 := hQ₂_sign ⟨0, Nat.succ_pos m⟩
        have hprod : 0 < ((-1 : ℝ) ^ (m + 2) * Q₂.eval (-B)) *
            ((-1 : ℝ) ^ (m + 1) * Q₂.eval r0) := mul_pos hB_neg h1
        have hmul : ((-1 : ℝ) ^ (m + 2) * Q₂.eval (-B)) * ((-1 : ℝ) ^ (m + 1) * Q₂.eval r0) =
            (((-1 : ℝ) ^ (m + 2)) * ((-1 : ℝ) ^ (m + 1))) * (Q₂.eval (-B) * Q₂.eval r0) := by ring
        rw [hmul, hneg_pow (m + 1)] at hprod
        linarith
      have hmid_exists : ∀ k : Fin m,
          ∃ x ∈ Set.Ioo (r ⟨k.1, by omega⟩) (r ⟨k.1 + 1, by omega⟩), Q₂.eval x = 0 := by
        intro k
        refine exists_root_Ioo_of_mul_neg Q₂.continuous (hr_mono (by simp)) ?_
        have h1 := hQ₂_sign ⟨k.1, by omega⟩
        have h2 := hQ₂_sign ⟨k.1 + 1, by omega⟩
        have hprod : 0 < ((-1 : ℝ) ^ (m + 1 - k.1) * Q₂.eval (r ⟨k.1, by omega⟩)) *
            ((-1 : ℝ) ^ (m + 1 - (k.1 + 1)) * Q₂.eval (r ⟨k.1 + 1, by omega⟩)) :=
          mul_pos h1 h2
        have hexp : m + 1 - k.1 = (m + 1 - (k.1 + 1)) + 1 := by omega
        have hmul : ((-1 : ℝ) ^ (m + 1 - k.1) * Q₂.eval (r ⟨k.1, by omega⟩)) *
            ((-1 : ℝ) ^ (m + 1 - (k.1 + 1)) * Q₂.eval (r ⟨k.1 + 1, by omega⟩)) =
            (((-1 : ℝ) ^ (m + 1 - k.1)) * ((-1 : ℝ) ^ (m + 1 - (k.1 + 1)))) *
              (Q₂.eval (r ⟨k.1, by omega⟩) * Q₂.eval (r ⟨k.1 + 1, by omega⟩)) := by ring
        rw [hmul, hexp, hneg_pow (m + 1 - (k.1 + 1))] at hprod
        linarith
      have hlast_exists : ∃ x ∈ Set.Ioo rm B, Q₂.eval x = 0 := by
        refine exists_root_Ioo_of_mul_neg Q₂.continuous hrmB ?_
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
      have hQ₁_prod : Q₁ = ∏ i : Fin (m + 1), (X - C (r i)) := by
        let P_prod : ℝ[X] := ∏ i : Fin (m + 1), (X - C (r i))
        have hP_monic : P_prod.Monic :=
          monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)
        have hP_deg : P_prod.natDegree = m + 1 := by
          rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)]
          simp
        have hP_dvd : P_prod ∣ Q₁ := by
          refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_)
            (fun i _ ↦ dvd_iff_isRoot.mpr (hr_root i))
          refine ⟨-C ((r i - r j)⁻¹), C ((r i - r j)⁻¹), ?_⟩
          dsimp only
          calc (-C ((r i - r j)⁻¹)) * (X - C (r i)) + C ((r i - r j)⁻¹) * (X - C (r j))
              = C ((r i - r j)⁻¹) * (C (r i) - C (r j)) := by ring
          _ = C ((r i - r j)⁻¹ * (r i - r j)) := by rw [← C_sub, ← C_mul]
          _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr (hr_mono.injective.ne hij)), C_1]
        obtain ⟨D, hD⟩ := hP_dvd
        have hQ₁_ne : Q₁ ≠ 0 := hQ₁_monic.ne_zero
        rw [hD] at hQ₁_ne
        have hD_ne : D ≠ 0 := right_ne_zero_of_mul hQ₁_ne
        have hD_deg : D.natDegree = 0 := by
          have h : Q₁.natDegree = m + 1 := hQ₁_deg
          rw [hD, natDegree_mul hP_monic.ne_zero hD_ne, hP_deg] at h
          omega
        have hD_monic : D.Monic := by
          have h : Q₁.Monic := hQ₁_monic
          rw [hD, Monic, leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at h
          exact h
        rw [hD, eq_one_of_monic_natDegree_zero hD_monic hD_deg, mul_one]
      refine ⟨s, hs_mono, hs_root, fun _ j ↦ ?_⟩
      rw [show m + 1 + 1 - 1 - j.1 = m + 1 - j.1 by omega, show m + 1 + 1 - 1 = m + 1 by rfl]
      change 0 < (-1 : ℝ) ^ (m + 1 - j.1) * Q₁.eval (s j)
      rw [hQ₁_prod, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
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

/-- Existence of `m` strictly increasing real roots of `monicThreeTerm β m` whenever
`∀ k < n, 0 < β k` and `m ≤ n + 1`. -/
theorem monicThreeTerm_distinct_roots {β : ℕ → ℝ} {n : ℕ} (hβ : ∀ k < n, 0 < β k)
    {m : ℕ} (hm : m ≤ n + 1) :
    ∃ r : Fin m → ℝ, StrictMono r ∧ ∀ i : Fin m, (monicThreeTerm β m).eval (r i) = 0 :=
  let ⟨r, hr_mono, hr_root, _⟩ := monicThreeTerm_roots_aux β n hβ m hm
  ⟨r, hr_mono, hr_root⟩

private noncomputable def bdHillScale (γ : ℝ) : ℕ → ℝ
  | 0 => 1
  | ρ + 1 => -(((ρ + 1 : ℕ) : ℝ) * (4 * γ + 4 * (ρ : ℝ) + 2)) * bdHillScale γ ρ

private lemma bdHillScale_ne_zero {γ : ℝ} (hγ : -1 / 2 < γ) (ρ : ℕ) :
    bdHillScale γ ρ ≠ 0 := by
  induction ρ with
  | zero => simp [bdHillScale]
  | succ ρ ih =>
    rw [bdHillScale]
    have hρ : (0 : ℝ) ≤ (ρ : ℝ) := Nat.cast_nonneg ρ
    have h1 : (((ρ + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero ρ)
    have h2 : 4 * γ + 4 * (ρ : ℝ) + 2 ≠ 0 := by linarith
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h1 h2)) ih

/-- Under `-1 / 2 < γ` and `4 * n₀ + 2 * γ + m + 3 = 0`, the Hill truncation polynomial
`bdHillPoly γ m (n₀ + 1)` has degree `n₀ + 1`, nonzero leading coefficient, and `n₀ + 1`
strictly increasing real roots. -/
theorem bdHillPoly_distinct_roots {γ m : ℝ} (hγ : -1 / 2 < γ) (n₀ : ℕ)
    (hqes : 4 * (n₀ : ℝ) + 2 * γ + m + 3 = 0) :
    (bdHillPoly γ m (n₀ + 1)).natDegree = n₀ + 1 ∧
      (bdHillPoly γ m (n₀ + 1)).leadingCoeff ≠ 0 ∧
      ∃ r : Fin (n₀ + 1) → ℝ, StrictMono r ∧
        ∀ i : Fin (n₀ + 1), (bdHillPoly γ m (n₀ + 1)).eval (r i) = 0 := by
  let β : ℕ → ℝ := fun k ↦
    4 * ((k + 1 : ℕ) : ℝ) * ((n₀ - k : ℕ) : ℝ) * (4 * γ + 4 * ((k + 1 : ℕ) : ℝ) - 2)
  have hβ : ∀ k < n₀, 0 < β k := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have h2 : 0 < ((n₀ - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
    have h3 : 0 < 4 * γ + 4 * ((k + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
    exact mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) h3
  have hrel : ∀ ρ ≤ n₀ + 1,
      monicThreeTerm β ρ = C (bdHillScale γ ρ) * bdHillPoly γ m ρ := by
    intro ρ hρ
    induction ρ using Nat.strong_induction_on with
    | _ ρ ih =>
      rcases ρ with _ | _ | k
      · simp [bdHillScale]
      · rw [monicThreeTerm_one, bdHillPoly_one]
        dsimp only [bdHillScale]
        rw [← mul_assoc, ← C_mul]
        have h4g : 4 * γ + 2 ≠ 0 := by linarith
        have hscalar :
            -(((0 + 1 : ℕ) : ℝ) * (4 * γ + 4 * ((0 : ℕ) : ℝ) + 2)) * 1 * (4 * γ + 2)⁻¹ = -1 := by
          push_cast
          field_simp [h4g]
          ring
        rw [hscalar, map_neg, map_one, neg_one_mul, neg_neg]
      · have hk_lt : k < n₀ := by omega
        rw [monicThreeTerm_add_two, bdHillPoly_add_two,
          ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)]
        set d : ℝ := ((k + 2 : ℕ) : ℝ) * (4 * γ + 4 * ((k + 1 : ℕ) : ℝ) + 2)
        have hd_pos : 0 < d := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : 0 < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (k + 1))
          have h2 : 0 < 4 * γ + 4 * ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
          exact mul_pos h1 h2
        have hm_eq : 2 * γ + m + 4 * ((k + 1 : ℕ) : ℝ) - 1 = -4 * ((n₀ - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub hk_lt.le]
          push_cast
          linarith
        have hs2 : bdHillScale γ (k + 2) = -d * bdHillScale γ (k + 1) := rfl
        have hmul1 : bdHillScale γ (k + 2) * d⁻¹ = -bdHillScale γ (k + 1) := by
          rw [hs2]
          field_simp [hd_pos.ne']
        have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hk_cast] at hm_eq
        rw [hm_eq, ← mul_assoc (C (bdHillScale γ (k + 2))), ← C_mul]
        have hd_eq : ((k + 2 : ℕ) : ℝ) * (4 * γ + 4 * ((k : ℝ) + 1) + 2) = d := by
          dsimp only [d]; push_cast; ring
        rw [hd_eq, hmul1, mul_add]
        have hterm1 :
            C (-bdHillScale γ (k + 1)) * (-X * bdHillPoly γ m (k + 1)) =
              X * (C (bdHillScale γ (k + 1)) * bdHillPoly γ m (k + 1)) := by
          rw [map_neg]
          ring
        have hterm2 :
            C (-bdHillScale γ (k + 1)) * (C (-4 * ((n₀ - k : ℕ) : ℝ)) * bdHillPoly γ m k) =
              -(C (β k) * (C (bdHillScale γ k) * bdHillPoly γ m k)) := by
          rw [← mul_assoc, ← C_mul, ← mul_assoc (C (β k)), ← C_mul, ← neg_mul, ← C_neg]
          congr 1
          dsimp only [bdHillScale, β]
          push_cast
          ring_nf
        rw [hterm1, hterm2]
        ring
  obtain ⟨hm_mon, hm_deg⟩ := monicThreeTerm_monic_natDegree β (n₀ + 1)
  have hpoly_eq : bdHillPoly γ m (n₀ + 1) =
      C ((bdHillScale γ (n₀ + 1))⁻¹) * monicThreeTerm β (n₀ + 1) := by
    rw [hrel (n₀ + 1) le_rfl, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ (bdHillScale_ne_zero hγ (n₀ + 1)), C_1, one_mul]
  have hinv_ne : (bdHillScale γ (n₀ + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (bdHillScale_ne_zero hγ (n₀ + 1))
  refine ⟨?_, ?_, ?_⟩
  · rw [hpoly_eq, natDegree_C_mul hinv_ne, hm_deg]
  · rw [hpoly_eq, leadingCoeff_mul, leadingCoeff_C, hm_mon.leadingCoeff, mul_one]
    exact hinv_ne
  · obtain ⟨r, hr_mono, hr_root⟩ := monicThreeTerm_distinct_roots hβ le_rfl
    refine ⟨r, hr_mono, fun i ↦ ?_⟩
    rw [hpoly_eq, eval_mul, hr_root i, mul_zero]

end Papers.arxiv_1402_5868
end
