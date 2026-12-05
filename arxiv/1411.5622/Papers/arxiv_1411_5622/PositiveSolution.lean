module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Richard I. Avery,
   "Fractional-order boundary value problem with Sturm-Liouville boundary conditions",
   arXiv:1411.5622v1, https://arxiv.org/abs/1411.5622v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1411_5622.ConformableCalculus
public import Papers.arxiv_1411_5622.GreenBounds
public import Papers.arxiv_1411_5622.FixedPointTheorem
public import Papers.arxiv_1411_5622.GreensFunction
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Existence of Positive Solutions for Conformable Conjugate Boundary Value Problems

This module formalizes Section 4 of Douglas R. Anderson and Richard I. Avery,
*Fractional-order boundary value problem with Sturm-Liouville boundary conditions*
(`arXiv:1411.5622v1`), establishing the existence of positive solutions to the nonlinear
conformable fractional conjugate boundary value problem
$$-D^\beta D^\alpha x(t) = f(t, x(t)), \quad t \in [0, 1], \qquad x(0) = x(1) = 0,$$
for $\alpha, \beta \in (0, 1]$, together with the $\frac{3}{2}$-order illustrative example
$-D^{1/2} x'(t) = 1 + \frac{1}{4} \sin t + x(t)^2$, under standard Lean axioms.

## Main declarations

* `UnitIntervalCont`, `minSliceFunctional`, `maxNormFunctional`, `solutionCone`:
  the Banach space $C[0, 1]$ with the supremum norm, the functionals
  $\psi(x) = \min_{t \in [1/4, 3/4]} x(t)$ and $\varphi(x) = \|x\|$, and the positive cone
  $P \subset C[0, 1]$.
* `isProperConvexCone_solutionCone`, `satisfiesPropertyA1_maxNormFunctional`,
  `satisfiesPropertyA2_minSliceFunctional`:
  verification that $P$ is a proper closed convex cone and that $\varphi, \psi$ satisfy
  properties `(A1)` and `(A2)`.
* `conjugateIntegralOp`, `conjugateIntegralOp_mapsTo_solutionCone`,
  `isCompletelyContinuousOn_conjugateIntegralOp`, `fixedPt_conjugateIntegralOp_solves_bvp`:
  the nonlinear Green's integral operator $A : P \to P$, its complete continuity via the
  Arzelà--Ascoli theorem, and correspondence between fixed points of $A$ and BVP solutions.
* `betaIntegral_conjugateGreensKernel_diag_unit`,
  `betaIntegral_conjugateGreensKernel_diag_quarter`, `thresholdConstantN`, `thresholdConstantN_pos`:
  closed-form diagonal $\beta$-fractional integrals of the conjugate Green's kernel and the
  positivity threshold constant $N$.
* `exists_positive_solution_conjugate_bvp`, `thresholdConstantN_one_half`,
  `example_conjugate_bvp_three_halves`:
  existence of a positive solution $x^*$ satisfying $r \le \min_{t \in [1/4, 3/4]} x^*(t)$ and
  $\|x^*\| \le R$, together with the concrete $\alpha = 1, \beta = \frac{1}{2}$ application.

## Source correspondence

* `main.tex` (`arXiv:1411.5622v1`, Section 4, lines 450--593):
  * Lines 454--475, Eqs. (4.1)--(4.2): `UnitIntervalCont`, `minSliceFunctional`,
    `maxNormFunctional`, `solutionCone`, `isProperConvexCone_solutionCone`,
    `satisfiesPropertyA1_maxNormFunctional`, `satisfiesPropertyA2_minSliceFunctional`.
  * Theorem 4.1 (`\label{app}`, lines 478--569): `betaIntegral_conjugateGreensKernel_diag_unit`,
    `betaIntegral_conjugateGreensKernel_diag_quarter`, `thresholdConstantN`,
    `conjugateIntegralOp`, `conjugateIntegralOp_mapsTo_solutionCone`,
    `isCompletelyContinuousOn_conjugateIntegralOp`, `fixedPt_conjugateIntegralOp_solves_bvp`,
    `exists_positive_solution_conjugate_bvp`.
  * Example 1 (lines 576--592): `thresholdConstantN_one_half`,
    `example_conjugate_bvp_three_halves`.
-/

public section

namespace Papers.arxiv_1411_5622

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction Topology

/-! ### 1. Banach Space, Positive Cone, and Cone Functionals -/

/-- The Banach space $E = C[0, 1]$ of continuous real-valued functions on $[0, 1]$ endowed with
the supremum norm. -/
abbrev UnitIntervalCont := C(Set.Icc (0 : ℝ) 1, ℝ)

private def quarterSlice : Set (Set.Icc (0 : ℝ) 1) :=
  {t : Set.Icc (0 : ℝ) 1 | (t : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)}

private lemma quarterSlice_nonempty : quarterSlice.Nonempty :=
  ⟨⟨1 / 2, by norm_num⟩, by simp [quarterSlice]; norm_num⟩

private lemma isCompact_quarterSlice : IsCompact quarterSlice :=
  (isClosed_Icc.preimage continuous_subtype_val).isCompact

/-- The minimum-slice functional $\psi(x) = \min_{t \in [1/4, 3/4]} x(t)$ on $C[0, 1]$. -/
@[expose] noncomputable def minSliceFunctional (x : UnitIntervalCont) : ℝ :=
  sInf ((fun t : Set.Icc (0 : ℝ) 1 ↦ x t) ''
    {t : Set.Icc (0 : ℝ) 1 | (t : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)})

/-- Definitional formula for `minSliceFunctional`. -/
theorem minSliceFunctional_def :
    minSliceFunctional = fun x : UnitIntervalCont ↦
      sInf ((fun t : Set.Icc (0 : ℝ) 1 ↦ x t) ''
        {t : Set.Icc (0 : ℝ) 1 | (t : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)}) :=
  rfl

/-- Pointwise evaluation formula for `minSliceFunctional`. -/
@[simp, grind =]
theorem minSliceFunctional_apply (x : UnitIntervalCont) :
    minSliceFunctional x =
      sInf ((fun t : Set.Icc (0 : ℝ) 1 ↦ x t) ''
        {t : Set.Icc (0 : ℝ) 1 | (t : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)}) :=
  rfl

/-- Upper bound `minSliceFunctional x ≤ x t` for every `t ∈ [1/4, 3/4]`. -/
theorem minSliceFunctional_le (x : UnitIntervalCont) {t : Set.Icc (0 : ℝ) 1}
    (ht : (t : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) :
    minSliceFunctional x ≤ x t := by
  have hbdd : BddBelow ((fun s : Set.Icc (0 : ℝ) 1 ↦ x s) '' quarterSlice) :=
    (isCompact_quarterSlice.image x.continuous).bddBelow
  exact csInf_le hbdd ⟨t, ht, rfl⟩

/-- Lower bound `c ≤ minSliceFunctional x` from a pointwise lower bound on `[1/4, 3/4]`. -/
theorem le_minSliceFunctional {x : UnitIntervalCont} {c : ℝ}
    (hc : ∀ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ) → c ≤ x t) :
    c ≤ minSliceFunctional x := by
  refine le_csInf (quarterSlice_nonempty.image (fun s : Set.Icc (0 : ℝ) 1 ↦ x s)) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hc t ht

/-- Attainment of `minSliceFunctional x` at some point of `[1/4, 3/4]`. -/
theorem exists_eq_minSliceFunctional (x : UnitIntervalCont) :
    ∃ t : Set.Icc (0 : ℝ) 1,
      (t : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ) ∧ x t = minSliceFunctional x := by
  exact (isCompact_quarterSlice.image x.continuous).sInf_mem
    (quarterSlice_nonempty.image (fun s : Set.Icc (0 : ℝ) 1 ↦ x s))

/-- Nonnegativity of `minSliceFunctional x` for pointwise nonnegative `x`. -/
theorem minSliceFunctional_nonneg {x : UnitIntervalCont}
    (hx : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ x t) :
    0 ≤ minSliceFunctional x :=
  le_minSliceFunctional fun t _ ↦ hx t

/-- Bound `minSliceFunctional x ≤ ‖x‖` on $C[0, 1]$. -/
theorem minSliceFunctional_le_norm (x : UnitIntervalCont) :
    minSliceFunctional x ≤ ‖x‖ := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  calc minSliceFunctional x ≤ x t₀ := minSliceFunctional_le x (by simp [t₀]; norm_num)
    _ ≤ ‖x t₀‖ := Real.le_norm_self (x t₀)
    _ ≤ ‖x‖ := ContinuousMap.norm_coe_le_norm x t₀

/-- Evaluation of `minSliceFunctional` at `0`. -/
theorem minSliceFunctional_zero : minSliceFunctional 0 = 0 := by
  refine le_antisymm ?_ (minSliceFunctional_nonneg fun _ ↦ le_rfl)
  exact minSliceFunctional_le 0 (t := ⟨1 / 2, by norm_num⟩) (by simp; norm_num)

/-- Positive homogeneity of `minSliceFunctional` for `0 ≤ c`. -/
theorem minSliceFunctional_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : UnitIntervalCont) :
    minSliceFunctional (c • x) = c * minSliceFunctional x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht, hxt⟩ := exists_eq_minSliceFunctional x
    calc minSliceFunctional (c • x) ≤ (c • x) t := minSliceFunctional_le (c • x) ht
      _ = c * x t := rfl
      _ = c * minSliceFunctional x := by rw [hxt]
  · refine le_minSliceFunctional fun _ ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (minSliceFunctional_le x ht) hc

/-- Superadditivity of `minSliceFunctional` on $C[0, 1]$. -/
theorem minSliceFunctional_superadd (x y : UnitIntervalCont) :
    minSliceFunctional x + minSliceFunctional y ≤ minSliceFunctional (x + y) :=
  le_minSliceFunctional fun _ ht ↦
    add_le_add (minSliceFunctional_le x ht) (minSliceFunctional_le y ht)

/-- Continuity of `minSliceFunctional` on $C[0, 1]$ (via 1-Lipschitz continuity). -/
theorem continuous_minSliceFunctional : Continuous minSliceFunctional := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  obtain ⟨t₁, ht₁, hxt₁⟩ := exists_eq_minSliceFunctional x
  obtain ⟨t₂, ht₂, hyt₂⟩ := exists_eq_minSliceFunctional y
  constructor
  · have h1 : minSliceFunctional y - minSliceFunctional x ≤ ‖x - y‖ := by
      calc minSliceFunctional y - minSliceFunctional x
          = minSliceFunctional y - x t₁ := by rw [hxt₁]
        _ ≤ y t₁ - x t₁ := sub_le_sub_right (minSliceFunctional_le y ht₁) (x t₁)
        _ ≤ |x t₁ - y t₁| := by rw [abs_sub_comm]; exact le_abs_self _
        _ = ‖(x - y) t₁‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖x - y‖ := ContinuousMap.norm_coe_le_norm (x - y) t₁
    linarith
  · calc minSliceFunctional x - minSliceFunctional y
        = minSliceFunctional x - y t₂ := by rw [hyt₂]
      _ ≤ x t₂ - y t₂ := sub_le_sub_right (minSliceFunctional_le x ht₂) (y t₂)
      _ ≤ |x t₂ - y t₂| := le_abs_self _
      _ = ‖(x - y) t₂‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖x - y‖ := ContinuousMap.norm_coe_le_norm (x - y) t₂

/-- The maximum-norm functional $\varphi(x) = \|x\|$ on $C[0, 1]$. -/
@[expose] noncomputable def maxNormFunctional (x : UnitIntervalCont) : ℝ :=
  ‖x‖

/-- Definitional formula for `maxNormFunctional`. -/
theorem maxNormFunctional_def :
    maxNormFunctional = fun x : UnitIntervalCont ↦ ‖x‖ :=
  rfl

/-- Pointwise evaluation formula for `maxNormFunctional`. -/
@[simp, grind =]
theorem maxNormFunctional_apply (x : UnitIntervalCont) :
    maxNormFunctional x = ‖x‖ :=
  rfl

/-- The positive cone $P \subset C[0, 1]$ of nonnegative continuous functions satisfying
$\|x\| \le \frac{1}{1 - (3/4)^\alpha} \min_{t \in [1/4, 3/4]} x(t)$. -/
@[expose] def solutionCone (α : ℝ) : Set UnitIntervalCont :=
  {x : UnitIntervalCont |
    (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ x t) ∧
    ‖x‖ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x}

/-- Definitional formula for `solutionCone`. -/
theorem solutionCone_def (α : ℝ) :
    solutionCone α =
      {x : UnitIntervalCont |
        (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ x t) ∧
        ‖x‖ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x} :=
  rfl

/-- Membership characterization for `solutionCone`. -/
@[simp, grind =]
theorem mem_solutionCone_iff {α : ℝ} {x : UnitIntervalCont} :
    x ∈ solutionCone α ↔
      (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ x t) ∧
      ‖x‖ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x :=
  Iff.rfl

private lemma one_sub_three_quarters_rpow_pos {α : ℝ} (hα : 0 < α) :
    0 < 1 - (3 / 4 : ℝ) ^ α := by
  have hlt : (3 / 4 : ℝ) ^ α < 1 := by
    calc (3 / 4 : ℝ) ^ α < (1 : ℝ) ^ α := Real.rpow_lt_rpow (by norm_num) (by norm_num) hα
      _ = 1 := Real.one_rpow α
  exact sub_pos.mpr hlt

/-- For `α ∈ (0, 1]`, `solutionCone α` is a proper closed convex cone in $C[0, 1]$. -/
theorem isProperConvexCone_solutionCone {α : ℝ} (hα : 0 < α) (_hα1 : α ≤ 1) :
    IsProperConvexCone (solutionCone α) := by
  have hc_nonneg : 0 ≤ 1 / (1 - (3 / 4 : ℝ) ^ α) :=
    one_div_nonneg.mpr (one_sub_three_quarters_rpow_pos hα).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : IsClosed {x : UnitIntervalCont | ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ x t} := by
      have heq : {x : UnitIntervalCont | ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ x t} =
          ⋂ t : Set.Icc (0 : ℝ) 1, {x : UnitIntervalCont | 0 ≤ x t} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun t ↦ isClosed_le continuous_const (continuous_eval_const t)
    have h2 : IsClosed {x : UnitIntervalCont |
        ‖x‖ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x} :=
      isClosed_le continuous_norm (continuous_const.mul continuous_minSliceFunctional)
    exact h1.inter h2
  · intro x hx y hy a b ha hb hab
    refine ⟨fun t ↦ add_nonneg (mul_nonneg ha (hx.1 t)) (mul_nonneg hb (hy.1 t)), ?_⟩
    calc ‖a • x + b • y‖
        ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ((1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x) +
            b * ((1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional y) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = (1 / (1 - (3 / 4 : ℝ) ^ α)) *
            (minSliceFunctional (a • x) + minSliceFunctional (b • y)) := by
          rw [minSliceFunctional_smul_of_nonneg ha, minSliceFunctional_smul_of_nonneg hb]
          ring
      _ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional (a • x + b • y) :=
          mul_le_mul_of_nonneg_left (minSliceFunctional_superadd (a • x) (b • y)) hc_nonneg
  · refine ⟨fun _ ↦ le_rfl, ?_⟩
    rw [norm_zero, minSliceFunctional_zero, mul_zero]
  · intro c hc x hx
    refine ⟨fun t ↦ mul_nonneg hc (hx.1 t), ?_⟩
    calc ‖c • x‖ = c * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
      _ ≤ c * ((1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x) :=
          mul_le_mul_of_nonneg_left hx.2 hc
      _ = (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional (c • x) := by
          rw [minSliceFunctional_smul_of_nonneg hc]
          ring
  · intro x hx hnx
    ext t
    rw [ContinuousMap.zero_apply]
    have h1 : (0 : ℝ) ≤ x t := hx.1 t
    have h2 : (0 : ℝ) ≤ (-x) t := hnx.1 t
    have hneg : (-x) t = -x t := rfl
    linarith

private lemma norm_eq_of_mem_frontier_ball {E : Type*} [NormedAddCommGroup E]
    {R : ℝ} {x : E} (hx : x ∈ frontier (Metric.ball (0 : E) R)) :
    ‖x‖ = R := by
  rw [frontier, Metric.isOpen_ball.interior_eq] at hx
  have hcl : ‖x‖ ≤ R := by
    have hmem : x ∈ Metric.closedBall (0 : E) R :=
      Metric.closure_ball_subset_closedBall hx.1
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hnot : ¬ (‖x‖ < R) := by
    simpa [Metric.mem_ball, dist_zero_right] using hx.2
  linarith

private lemma const_mem_frontier_ball {R : ℝ} (hR : 0 < R) :
    (ContinuousMap.const (Set.Icc (0 : ℝ) 1) R : UnitIntervalCont) ∈
      frontier (Metric.ball (0 : UnitIntervalCont) R) := by
  let x₀ : UnitIntervalCont := ContinuousMap.const (Set.Icc (0 : ℝ) 1) R
  have hnorm : ‖x₀‖ = R := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ hR.le]
      intro t
      simp [x₀, Real.norm_eq_abs, abs_of_pos hR]
    · have hle := ContinuousMap.norm_coe_le_norm x₀ ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      simpa [x₀, Real.norm_eq_abs, abs_of_pos hR] using hle
  rw [frontier, Metric.isOpen_ball.interior_eq]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * R))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - δ) • x₀, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by linarith), hnorm]
      nlinarith
    · rw [dist_eq_norm]
      have hsub : x₀ - (1 - δ) • x₀ = δ • x₀ := by
        calc x₀ - (1 - δ) • x₀ = (1 : ℝ) • x₀ - (1 - δ) • x₀ := by rw [one_smul]
          _ = (1 - (1 - δ)) • x₀ := (sub_smul 1 (1 - δ) x₀).symm
          _ = δ • x₀ := by ring_nf
      rw [hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le, hnorm]
      have hδ_le : δ ≤ ε / (2 * R) := min_le_right _ _
      have hmul : δ * R ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right hδ_le hR.le
      have hrw : (ε / (2 * R)) * R = ε / 2 := by field_simp [hR.ne']
      linarith
  · simp only [Metric.mem_ball, dist_zero_right, not_lt]
    exact hnorm.ge

private lemma const_mem_solutionCone {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) :
    (ContinuousMap.const (Set.Icc (0 : ℝ) 1) R : UnitIntervalCont) ∈ solutionCone α := by
  let x₀ : UnitIntervalCont := ContinuousMap.const (Set.Icc (0 : ℝ) 1) R
  have hnorm : ‖x₀‖ = R := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ hR]
      intro t
      simp [x₀, Real.norm_eq_abs, abs_of_nonneg hR]
    · have hle := ContinuousMap.norm_coe_le_norm x₀ ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      simpa [x₀, Real.norm_eq_abs, abs_of_nonneg hR] using hle
  have hmin : minSliceFunctional x₀ = R := by
    refine le_antisymm ?_ (le_minSliceFunctional fun _ _ ↦ le_rfl)
    exact minSliceFunctional_le x₀ (t := ⟨1 / 2, by norm_num⟩) (by simp; norm_num)
  have hfac_pos := one_sub_three_quarters_rpow_pos hα
  have hfac_le : 1 - (3 / 4 : ℝ) ^ α ≤ 1 := by
    have : 0 ≤ (3 / 4 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) α
    linarith
  have hone_le : 1 ≤ 1 / (1 - (3 / 4 : ℝ) ^ α) := (one_le_div hfac_pos).mpr hfac_le
  refine ⟨fun _ ↦ hR, ?_⟩
  rw [hnorm, hmin]
  nlinarith

/-- For `α ∈ (0, 1]` and `0 < R`, `maxNormFunctional` satisfies property `(A1)` on
`solutionCone α` with respect to `Metric.ball 0 R`. -/
theorem satisfiesPropertyA1_maxNormFunctional {α R : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hR : 0 < R) :
    SatisfiesPropertyA1 (solutionCone α) (Metric.ball 0 R) maxNormFunctional := by
  refine ⟨continuous_norm.continuousOn, fun x _ ↦ norm_nonneg x, Or.inl ?_⟩
  refine ⟨convexOn_norm (isProperConvexCone_solutionCone hα hα1).convex, norm_zero,
    fun x _ hx ↦ norm_ne_zero_iff.mpr hx, ?_⟩
  let x₀ : UnitIntervalCont := ContinuousMap.const (Set.Icc (0 : ℝ) 1) R
  have hx₀_mem : x₀ ∈ solutionCone α ∩ frontier (Metric.ball (0 : UnitIntervalCont) R) :=
    ⟨const_mem_solutionCone hα hR.le, const_mem_frontier_ball hR⟩
  have hx₀_val : maxNormFunctional x₀ = R := norm_eq_of_mem_frontier_ball hx₀_mem.2
  have hne : (maxNormFunctional '' (solutionCone α ∩ frontier (Metric.ball 0 R))).Nonempty :=
    ⟨maxNormFunctional x₀, ⟨x₀, hx₀_mem, rfl⟩⟩
  have hinf : sInf (maxNormFunctional '' (solutionCone α ∩ frontier (Metric.ball 0 R))) = R := by
    refine le_antisymm ?_ (le_csInf hne ?_)
    · refine csInf_le ⟨R, ?_⟩ ⟨x₀, hx₀_mem, hx₀_val⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [maxNormFunctional_apply]
      exact (norm_eq_of_mem_frontier_ball hy.2).ge
    · rintro _ ⟨y, hy, rfl⟩
      rw [maxNormFunctional_apply]
      exact (norm_eq_of_mem_frontier_ball hy.2).ge
  linarith

/-- For `α ∈ (0, 1]` and `0 < r`, `minSliceFunctional` satisfies property `(A2)` on
`solutionCone α` with respect to `{x : UnitIntervalCont | minSliceFunctional x < r}`. -/
theorem satisfiesPropertyA2_minSliceFunctional {α r : ℝ}
    (_hα : 0 < α) (_hα1 : α ≤ 1) (_hr : 0 < r) :
    SatisfiesPropertyA2 (solutionCone α) {x : UnitIntervalCont | minSliceFunctional x < r}
      minSliceFunctional := by
  refine ⟨continuous_minSliceFunctional.continuousOn, fun x hx ↦ minSliceFunctional_nonneg hx.1,
    Or.inr (Or.inr ?_)⟩
  refine ⟨fun x _ y _ ↦ minSliceFunctional_superadd x y, minSliceFunctional_zero, ?_⟩
  intro x hx hne hzero
  have hnorm_le : ‖x‖ ≤ 0 := by
    calc ‖x‖ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x := hx.2
      _ = 0 := by rw [hzero, mul_zero]
  exact hne (norm_le_zero_iff.mp hnorm_le)

private lemma concaveOn_minSliceFunctional {α : ℝ} (hα : 0 < α) :
    ConcaveOn ℝ (solutionCone α) minSliceFunctional := by
  have hfac : 0 ≤ 1 / (1 - (3 / 4 : ℝ) ^ α) :=
    one_div_nonneg.mpr (one_sub_three_quarters_rpow_pos hα).le
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb _
    refine ⟨fun t ↦ add_nonneg (mul_nonneg ha (hx.1 t)) (mul_nonneg hb (hy.1 t)), ?_⟩
    calc ‖a • x + b • y‖
        ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ((1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x) +
            b * ((1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional y) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = (1 / (1 - (3 / 4 : ℝ) ^ α)) *
            (minSliceFunctional (a • x) + minSliceFunctional (b • y)) := by
          rw [minSliceFunctional_smul_of_nonneg ha, minSliceFunctional_smul_of_nonneg hb]
          ring
      _ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional (a • x + b • y) :=
          mul_le_mul_of_nonneg_left (minSliceFunctional_superadd (a • x) (b • y)) hfac
  · intro x _ y _ a b ha hb _
    calc a • minSliceFunctional x + b • minSliceFunctional y
        = minSliceFunctional (a • x) + minSliceFunctional (b • y) := by
          rw [smul_eq_mul, smul_eq_mul,
            minSliceFunctional_smul_of_nonneg ha, minSliceFunctional_smul_of_nonneg hb]
      _ ≤ minSliceFunctional (a • x + b • y) :=
          minSliceFunctional_superadd (a • x) (b • y)

private lemma satisfiesPropertyA1_minSliceFunctional {α : ℝ} (hα : 0 < α)
    (Ω₁ : Set UnitIntervalCont) :
    SatisfiesPropertyA1 (solutionCone α) Ω₁ minSliceFunctional := by
  refine ⟨continuous_minSliceFunctional.continuousOn, fun x hx ↦ minSliceFunctional_nonneg hx.1,
    Or.inr (Or.inr ⟨concaveOn_minSliceFunctional hα, ?_⟩)⟩
  rintro ⟨B, hB⟩
  let R : ℝ := max 0 (B + 1)
  have hR_nonneg : 0 ≤ R := le_max_left 0 (B + 1)
  let x₀ : UnitIntervalCont := ContinuousMap.const (Set.Icc (0 : ℝ) 1) R
  have hx₀_min : minSliceFunctional x₀ = R := by
    refine le_antisymm ?_ (le_minSliceFunctional fun _ _ ↦ le_rfl)
    exact minSliceFunctional_le x₀ (t := ⟨1 / 2, by norm_num⟩) (by simp; norm_num)
  have hle := hB ⟨x₀, const_mem_solutionCone hα hR_nonneg, hx₀_min⟩
  have hR_ge : B + 1 ≤ R := le_max_right 0 (B + 1)
  linarith

private lemma satisfiesPropertyA2_maxNormFunctional {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (Ω₂ : Set UnitIntervalCont) :
    SatisfiesPropertyA2 (solutionCone α) Ω₂ maxNormFunctional := by
  refine ⟨continuous_norm.continuousOn, fun x _ ↦ norm_nonneg x, Or.inl ?_⟩
  exact ⟨convexOn_norm (isProperConvexCone_solutionCone hα hα1).convex, norm_zero,
    fun x _ hx ↦ norm_ne_zero_iff.mpr hx⟩

/-! ### 2. Nonlinear Conjugate Green's Integral Operator -/

/-- The nonlinear conjugate Green's integral operator
$(A x)(t) = \int_0^1 G(t, s) f(s, x(s))\,d_\beta s$ on $C[0, 1]$. -/
@[expose] noncomputable def conjugateIntegralOp (α β : ℝ) (f : ℝ → ℝ → ℝ) (x : UnitIntervalCont) :
    UnitIntervalCont where
  toFun t := by
    classical
    exact if 0 < α ∧ 0 < β ∧
        (ContinuousOn (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))) (Set.Icc (0 : ℝ) 1)) then
      betaIntegral β
        (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s))) 0 1
    else
      0
  continuous_toFun := by
    classical
    split_ifs with h
    · obtain ⟨hα, hβ, hf⟩ := h
      have hcont := continuousOn_greensIntegralOp (γ := 1) (δ := 0) (η := 1) (ζ := 0) hα hβ hf
      have heq : EqOn
          (fun t : ℝ ↦ betaIntegral β
            (fun s ↦ conjugateGreensKernel α t s * f s (x (Set.projIcc 0 1 zero_le_one s))) 0 1)
          (greensIntegralOp α β 1 0 1 0
            (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))))
          (Set.Icc (0 : ℝ) 1) := by
        intro t _
        rw [greensIntegralOp_apply]
        simp_rw [greensKernel_conjugate]
      exact (continuousOn_iff_continuous_domRestrict.mp (hcont.congr heq))
    · exact continuous_const

/-- Definitional formula for `conjugateIntegralOp`. -/
theorem conjugateIntegralOp_def :
    conjugateIntegralOp = fun α β f x ↦
      ⟨fun t ↦ by
        classical
        exact if 0 < α ∧ 0 < β ∧
            (ContinuousOn (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s)))
              (Set.Icc (0 : ℝ) 1)) then
          betaIntegral β
            (fun s ↦ conjugateGreensKernel α (t : ℝ) s *
              f s (x (Set.projIcc 0 1 zero_le_one s))) 0 1
        else 0,
       (conjugateIntegralOp α β f x).continuous_toFun⟩ := by
  funext α β f x
  ext t
  rfl

/-- Pointwise evaluation formula for `conjugateIntegralOp` under positivity of `α, β` and
continuity of `s ↦ f s (x (projIcc 0 1 zero_le_one s))` on `[0, 1]`. -/
@[simp, grind =]
theorem conjugateIntegralOp_apply {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {f : ℝ → ℝ → ℝ}
    {x : UnitIntervalCont}
    (hf : ContinuousOn (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))) (Set.Icc (0 : ℝ) 1))
    (t : Set.Icc (0 : ℝ) 1) :
    conjugateIntegralOp α β f x t =
      betaIntegral β
        (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
        0 1 := by
  classical
  rw [conjugateIntegralOp]
  dsimp only [ContinuousMap.coe_mk]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hα, hβ, hf⟩)

private lemma conjugateGreensKernel_nonneg {α t s : ℝ} (hα : 0 < α)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ conjugateGreensKernel α t s := by
  have hd : 0 ≤ slDenom α 1 0 1 0 := by
    simp only [slDenom_apply, mul_zero, add_zero, zero_add, one_mul]
    exact one_div_nonneg.mpr hα.le
  have h := greensKernel_nonneg hα zero_le_one le_rfl zero_le_one le_rfl hd ht hs
  simpa only [greensKernel_conjugate] using h

private lemma continuousOn_comp_projIcc {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {x : UnitIntervalCont} (hx : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ x t) :
    ContinuousOn (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))) (Set.Icc (0 : ℝ) 1) := by
  have hmap : Continuous (fun s : ℝ ↦ (s, x (Set.projIcc 0 1 zero_le_one s))) :=
    continuous_id.prodMk (x.continuous.comp continuous_projIcc)
  exact hf.comp hmap.continuousOn fun s hs ↦ ⟨hs, hx _⟩

private lemma continuous_conjugateGreensKernel_right {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Continuous (fun s : ℝ ↦ conjugateGreensKernel α t s) := by
  simp_rw [← greensKernel_conjugate]
  exact (continuous_greensKernel hα 1 0 1 0).comp (continuous_const.prodMk continuous_id)

private lemma continuous_conjugateGreensKernel_diag {α : ℝ} (hα : 0 < α) :
    Continuous (fun s : ℝ ↦ conjugateGreensKernel α s s) := by
  simp_rw [← greensKernel_conjugate]
  exact (continuous_greensKernel hα 1 0 1 0).comp (continuous_id.prodMk continuous_id)

private lemma betaIntegrable_conjugateGreensKernel_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (t : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    BetaIntegrable β (fun s ↦ conjugateGreensKernel α t s * g s) 0 1 :=
  betaIntegrable_of_continuousOn_Icc hβ zero_le_one
    ((continuous_conjugateGreensKernel_right hα t).continuousOn.mul hg)

/-- Invariance of `solutionCone α` under `conjugateIntegralOp α β f`. -/
theorem conjugateIntegralOp_mapsTo_solutionCone {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hf_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ y → 0 ≤ f s y) :
    Set.MapsTo (conjugateIntegralOp α β f) (solutionCone α) (solutionCone α) := by
  intro x hx
  have hcomp := continuousOn_comp_projIcc hf_cont hx.1
  have hg_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f s (x (Set.projIcc 0 1 zero_le_one s)) :=
    fun s hs ↦ hf_nonneg s hs _ (hx.1 _)
  have hAx_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ conjugateIntegralOp α β f x t := by
    intro t
    rw [conjugateIntegralOp_apply hα hβ hcomp t]
    exact betaIntegral_nonneg le_rfl zero_le_one fun s hs ↦
      mul_nonneg (conjugateGreensKernel_nonneg hα t.2 hs) (hg_nonneg s hs)
  have hfac_pos := one_sub_three_quarters_rpow_pos hα
  have hc_nonneg : 0 ≤ 1 / (1 - (3 / 4 : ℝ) ^ α) := one_div_nonneg.mpr hfac_pos.le
  refine ⟨hAx_nonneg, ?_⟩
  rw [ContinuousMap.norm_le _ (mul_nonneg hc_nonneg (minSliceFunctional_nonneg hAx_nonneg))]
  intro t
  rw [Real.norm_of_nonneg (hAx_nonneg t)]
  have hslice_le : ∀ t' : Set.Icc (0 : ℝ) 1,
      (t' : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ) →
      (1 - (3 / 4 : ℝ) ^ α) * conjugateIntegralOp α β f x t ≤
        conjugateIntegralOp α β f x t' := by
    intro t' ht'
    rw [conjugateIntegralOp_apply hα hβ hcomp t, conjugateIntegralOp_apply hα hβ hcomp t',
      ← betaIntegral_const_mul]
    refine betaIntegral_mono_on le_rfl zero_le_one
      ((betaIntegrable_conjugateGreensKernel_mul hα hβ t hcomp).const_mul _)
      (betaIntegrable_conjugateGreensKernel_mul hα hβ t' hcomp)
      fun s hs ↦ ?_
    calc (1 - (3 / 4 : ℝ) ^ α) *
          (conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
        = ((1 - (3 / 4 : ℝ) ^ α) * conjugateGreensKernel α (t : ℝ) s) *
            f s (x (Set.projIcc 0 1 zero_le_one s)) := by ring
      _ ≤ conjugateGreensKernel α (t' : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)) :=
          mul_le_mul_of_nonneg_right
            (conjugateGreensKernel_le_inv_mul hα hα1 t.2 hs ht') (hg_nonneg s hs)
  have hmin_ge : (1 - (3 / 4 : ℝ) ^ α) * conjugateIntegralOp α β f x t ≤
      minSliceFunctional (conjugateIntegralOp α β f x) :=
    le_minSliceFunctional hslice_le
  calc conjugateIntegralOp α β f x t
      = (1 / (1 - (3 / 4 : ℝ) ^ α)) *
          ((1 - (3 / 4 : ℝ) ^ α) * conjugateIntegralOp α β f x t) := by
        field_simp [hfac_pos.ne']
    _ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional (conjugateIntegralOp α β f x) :=
        mul_le_mul_of_nonneg_left hmin_ge hc_nonneg

private lemma betaIntegral_one_unit {β : ℝ} (hβ : 0 < β) :
    betaIntegral β (fun _ : ℝ ↦ (1 : ℝ)) 0 1 = 1 / β := by
  have h := betaIntegral_rpow_Icc (β := β) (p := 0) le_rfl zero_le_one (by linarith)
  rw [betaIntegral_apply] at h
  simp only [Real.rpow_zero, one_mul, zero_add, Real.one_rpow, Real.zero_rpow hβ.ne',
    sub_zero, one_div] at h
  rw [betaIntegral_apply]
  simpa only [one_mul, one_div] using h

private lemma continuousOn_conjugateIntegralOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) :
    ContinuousOn (conjugateIntegralOp α β f) (solutionCone α) := by
  have hdiag_int : BetaIntegrable β (fun s : ℝ ↦ conjugateGreensKernel α s s) 0 1 :=
    betaIntegrable_of_continuousOn_Icc hβ zero_le_one
      (continuous_conjugateGreensKernel_diag hα).continuousOn
  have hdiag_nonneg : 0 ≤ betaIntegral β (fun s : ℝ ↦ conjugateGreensKernel α s s) 0 1 :=
    betaIntegral_nonneg le_rfl zero_le_one fun s hs ↦ conjugateGreensKernel_nonneg hα hs hs
  let Idiag : ℝ := betaIntegral β (fun s : ℝ ↦ conjugateGreensKernel α s s) 0 1
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  let M : ℝ := ‖x₀‖ + 1
  have hM_pos : 0 < M := by positivity
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) M
  have hunif : UniformContinuousOn (Function.uncurry f) K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hf_cont.mono (Set.prod_mono Subset.rfl fun _ hy ↦ hy.1))
  let ε' : ℝ := ε / (2 * (Idiag + 1))
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hunif ε' hε'_pos
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun x hx hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist
  have hx_norm_le : ‖x‖ ≤ M := by
    have hsub : ‖x - x₀‖ < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
    dsimp [M]; linarith
  have hcomp_x := continuousOn_comp_projIcc hf_cont hx.1
  have hcomp_x₀ := continuousOn_comp_projIcc hf_cont hx₀.1
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro t
  rw [ContinuousMap.sub_apply, conjugateIntegralOp_apply hα hβ hcomp_x t,
    conjugateIntegralOp_apply hα hβ hcomp_x₀ t, Real.norm_eq_abs]
  have hint1 := betaIntegrable_conjugateGreensKernel_mul hα hβ t hcomp_x
  have hint2 := betaIntegrable_conjugateGreensKernel_mul hα hβ t hcomp_x₀
  have hint_diff := betaIntegrable_conjugateGreensKernel_mul hα hβ t (hcomp_x.sub hcomp_x₀)
  have hsub_eq :
      betaIntegral β
          (fun s ↦ conjugateGreensKernel α (t : ℝ) s *
            f s (x (Set.projIcc 0 1 zero_le_one s))) 0 1 -
        betaIntegral β
          (fun s ↦ conjugateGreensKernel α (t : ℝ) s *
            f s (x₀ (Set.projIcc 0 1 zero_le_one s))) 0 1 =
      betaIntegral β
        (fun s ↦ conjugateGreensKernel α (t : ℝ) s *
          (f s (x (Set.projIcc 0 1 zero_le_one s)) -
            f s (x₀ (Set.projIcc 0 1 zero_le_one s)))) 0 1 := by
    rw [← betaIntegral_sub hint1 hint2]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ ?_)
    ring
  rw [hsub_eq]
  have habs_le :
      |betaIntegral β
        (fun s ↦ conjugateGreensKernel α (t : ℝ) s *
          (f s (x (Set.projIcc 0 1 zero_le_one s)) -
            f s (x₀ (Set.projIcc 0 1 zero_le_one s)))) 0 1| ≤
      betaIntegral β (fun s ↦ ε' * conjugateGreensKernel α s s) 0 1 := by
    calc |betaIntegral β
            (fun s ↦ conjugateGreensKernel α (t : ℝ) s *
              (f s (x (Set.projIcc 0 1 zero_le_one s)) -
                f s (x₀ (Set.projIcc 0 1 zero_le_one s)))) 0 1|
        ≤ ∫ s in (0 : ℝ)..1,
            ‖(conjugateGreensKernel α (t : ℝ) s *
              (f s (x (Set.projIcc 0 1 zero_le_one s)) -
                f s (x₀ (Set.projIcc 0 1 zero_le_one s)))) * s ^ (β - 1)‖ := by
          rw [betaIntegral_apply, ← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ betaIntegral β (fun s ↦ ε' * conjugateGreensKernel α s s) 0 1 := by
          rw [betaIntegral_apply]
          refine intervalIntegral.integral_mono_on zero_le_one
            hint_diff.norm (hdiag_int.const_mul ε') fun s hs ↦ ?_
          have hp1 : (s, x (Set.projIcc 0 1 zero_le_one s)) ∈ K :=
            ⟨hs, hx.1 _, le_trans (Real.le_norm_self _)
              ((ContinuousMap.norm_coe_le_norm x _).trans hx_norm_le)⟩
          have hp2 : (s, x₀ (Set.projIcc 0 1 zero_le_one s)) ∈ K :=
            ⟨hs, hx₀.1 _, le_trans (Real.le_norm_self _)
              ((ContinuousMap.norm_coe_le_norm x₀ _).trans (by dsimp [M]; linarith))⟩
          have hdist_p :
              dist (s, x (Set.projIcc 0 1 zero_le_one s))
                (s, x₀ (Set.projIcc 0 1 zero_le_one s)) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
            calc ‖x (Set.projIcc 0 1 zero_le_one s) - x₀ (Set.projIcc 0 1 zero_le_one s)‖
                ≤ ‖x - x₀‖ := ContinuousMap.norm_coe_le_norm (x - x₀) _
              _ < δ₁ := lt_of_lt_of_le hdist (min_le_right _ _)
          have hf_diff :
              |f s (x (Set.projIcc 0 1 zero_le_one s)) -
                f s (x₀ (Set.projIcc 0 1 zero_le_one s))| ≤ ε' :=
            (hδ₁ _ hp1 _ hp2 hdist_p).le
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (conjugateGreensKernel_nonneg hα t.2 hs),
            Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
          have hm := mul_le_mul (conjugateGreensKernel_le_diag hα t.2 hs) hf_diff (abs_nonneg _)
            (conjugateGreensKernel_nonneg hα hs hs)
          rw [mul_comm (conjugateGreensKernel α s s) ε'] at hm
          exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hs.1 _)
  have hconst_eval :
      betaIntegral β (fun s ↦ ε' * conjugateGreensKernel α s s) 0 1 = Idiag * ε' := by
    rw [betaIntegral_const_mul, mul_comm]
  have hlt_eps : Idiag * ε' < ε := by
    dsimp [ε']
    have hden : 0 < 2 * (Idiag + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  linarith

private lemma isCompact_closure_image_conjugateIntegralOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {S : Set UnitIntervalCont} (hSP : S ⊆ solutionCone α) (hSbdd : Bornology.IsBounded S) :
    IsCompact (closure (conjugateIntegralOp α β f '' S)) := by
  have hdiag_int : BetaIntegrable β (fun s : ℝ ↦ conjugateGreensKernel α s s) 0 1 :=
    betaIntegrable_of_continuousOn_Icc hβ zero_le_one
      (continuous_conjugateGreensKernel_diag hα).continuousOn
  have hdiag_nonneg : 0 ≤ betaIntegral β (fun s : ℝ ↦ conjugateGreensKernel α s s) 0 1 :=
    betaIntegral_nonneg le_rfl zero_le_one fun s hs ↦ conjugateGreensKernel_nonneg hα hs hs
  let Idiag : ℝ := betaIntegral β (fun s : ℝ ↦ conjugateGreensKernel α s s) 0 1
  obtain ⟨M₀, hM₀⟩ := hSbdd.exists_norm_le
  let M : ℝ := max 0 M₀
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) M
  obtain ⟨B₀, hB₀⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (hf_cont.mono (Set.prod_mono Subset.rfl fun _ hy ↦ hy.1))).isBounded.exists_norm_le
  let B : ℝ := max 0 B₀
  have hB_nonneg : 0 ≤ B := le_max_left 0 B₀
  have hB_ge : B₀ ≤ B := le_max_right 0 B₀
  have hf_bound : ∀ x ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |f s (x (Set.projIcc 0 1 zero_le_one s))| ≤ B := by
    intro x hxS s hs
    have hp : (s, x (Set.projIcc 0 1 zero_le_one s)) ∈ K :=
      ⟨hs, (hSP hxS).1 _, le_trans (Real.le_norm_self _)
        ((ContinuousMap.norm_coe_le_norm x _).trans ((hM₀ x hxS).trans (le_max_right 0 M₀)))⟩
    have hnorm_le : ‖Function.uncurry f (s, x (Set.projIcc 0 1 zero_le_one s))‖ ≤ B :=
      (hB₀ _ ⟨_, hp, rfl⟩).trans hB_ge
    simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hnorm_le
  let toBCF : UnitIntervalCont ≃ₜ (Set.Icc (0 : ℝ) 1 →ᵇ ℝ) :=
    { toFun := BoundedContinuousFunction.mkOfCompact
      invFun := BoundedContinuousFunction.toContinuousMap
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Isometry.continuous fun _ _ ↦ by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]; rfl
      continuous_invFun := Isometry.continuous fun _ _ ↦ by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]; rfl }
  let Abcf : Set (Set.Icc (0 : ℝ) 1 →ᵇ ℝ) := toBCF '' (conjugateIntegralOp α β f '' S)
  let C : ℝ := B * Idiag
  have hC_nonneg : 0 ≤ C := mul_nonneg hB_nonneg hdiag_nonneg
  have hAbcf_comp : IsCompact (closure Abcf) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-C) C) isCompact_Icc Abcf ?_ ?_
    · intro _ t hf_mem
      rcases hf_mem with ⟨_, ⟨x, ⟨hxS, hg⟩⟩, rfl⟩
      subst hg
      have hcomp_x := continuousOn_comp_projIcc hf_cont (hSP hxS).1
      have hint := betaIntegrable_conjugateGreensKernel_mul hα hβ t hcomp_x
      have hbound : |conjugateIntegralOp α β f x t| ≤ C := by
        rw [conjugateIntegralOp_apply hα hβ hcomp_x t, betaIntegral_apply, ← Real.norm_eq_abs]
        calc ‖∫ s in (0 : ℝ)..1,
                (conjugateGreensKernel α (t : ℝ) s *
                  f s (x (Set.projIcc 0 1 zero_le_one s))) * s ^ (β - 1)‖
            ≤ ∫ s in (0 : ℝ)..1,
                ‖(conjugateGreensKernel α (t : ℝ) s *
                  f s (x (Set.projIcc 0 1 zero_le_one s))) * s ^ (β - 1)‖ :=
              intervalIntegral.norm_integral_le_integral_norm zero_le_one
          _ ≤ betaIntegral β (fun s ↦ B * conjugateGreensKernel α s s) 0 1 := by
              rw [betaIntegral_apply]
              refine intervalIntegral.integral_mono_on zero_le_one
                hint.norm (hdiag_int.const_mul B) fun s hs ↦ ?_
              rw [norm_mul, norm_mul,
                Real.norm_of_nonneg (conjugateGreensKernel_nonneg hα t.2 hs),
                Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
              have hm := mul_le_mul (conjugateGreensKernel_le_diag hα t.2 hs)
                (hf_bound x hxS s hs) (abs_nonneg _) (conjugateGreensKernel_nonneg hα hs hs)
              rw [mul_comm (conjugateGreensKernel α s s) B] at hm
              exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hs.1 _)
          _ = C := by rw [betaIntegral_const_mul]
      exact abs_le.mp hbound
    · intro t₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      let Ksq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      have hker2_cont : Continuous (fun p : ℝ × ℝ ↦ conjugateGreensKernel α p.1 p.2) := by
        simp_rw [← greensKernel_conjugate]
        exact continuous_greensKernel hα 1 0 1 0
      have hunif_ker : UniformContinuousOn
          (fun p : ℝ × ℝ ↦ conjugateGreensKernel α p.1 p.2) Ksq :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          hker2_cont.continuousOn
      let ε' : ℝ := ε / (2 * (B + 1) * (1 / β + 1))
      have hε'_pos : 0 < ε' := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif_ker ε' hε'_pos
      refine ⟨δ, hδ_pos, fun t₁ ht₁ u ↦ ?_⟩
      obtain ⟨_, ⟨x, hxS, hg⟩, hu_eq⟩ := u.2
      subst hg
      have hcomp_x := continuousOn_comp_projIcc hf_cont (hSP hxS).1
      have hint1 := betaIntegrable_conjugateGreensKernel_mul hα hβ t₁ hcomp_x
      have hint2 := betaIntegrable_conjugateGreensKernel_mul hα hβ t₀ hcomp_x
      have hint_diff : BetaIntegrable β
          (fun s ↦ (conjugateGreensKernel α (t₁ : ℝ) s - conjugateGreensKernel α (t₀ : ℝ) s) *
            f s (x (Set.projIcc 0 1 zero_le_one s))) 0 1 :=
        betaIntegrable_of_continuousOn_Icc hβ zero_le_one
          (((continuous_conjugateGreensKernel_right hα t₁).continuousOn.sub
            (continuous_conjugateGreensKernel_right hα t₀).continuousOn).mul hcomp_x)
      have hdiff_eq :
          (u : Set.Icc (0 : ℝ) 1 →ᵇ ℝ) t₁ - (u : Set.Icc (0 : ℝ) 1 →ᵇ ℝ) t₀ =
            betaIntegral β
              (fun s ↦ (conjugateGreensKernel α (t₁ : ℝ) s -
                conjugateGreensKernel α (t₀ : ℝ) s) *
                f s (x (Set.projIcc 0 1 zero_le_one s))) 0 1 := by
        rw [← hu_eq]
        change conjugateIntegralOp α β f x t₁ - conjugateIntegralOp α β f x t₀ = _
        rw [conjugateIntegralOp_apply hα hβ hcomp_x t₁,
          conjugateIntegralOp_apply hα hβ hcomp_x t₀, ← betaIntegral_sub hint1 hint2]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s _ ↦ ?_)
        ring
      rw [Real.dist_eq, abs_sub_comm, hdiff_eq, betaIntegral_apply, ← Real.norm_eq_abs]
      calc ‖∫ s in (0 : ℝ)..1,
              ((conjugateGreensKernel α (t₁ : ℝ) s - conjugateGreensKernel α (t₀ : ℝ) s) *
                f s (x (Set.projIcc 0 1 zero_le_one s))) * s ^ (β - 1)‖
          ≤ ∫ s in (0 : ℝ)..1,
              ‖((conjugateGreensKernel α (t₁ : ℝ) s - conjugateGreensKernel α (t₀ : ℝ) s) *
                f s (x (Set.projIcc 0 1 zero_le_one s))) * s ^ (β - 1)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ betaIntegral β (fun _ : ℝ ↦ ε' * B) 0 1 := by
            rw [betaIntegral_apply]
            refine intervalIntegral.integral_mono_on zero_le_one
              hint_diff.norm
              (betaIntegrable_of_continuousOn_Icc hβ zero_le_one continuousOn_const)
              fun s hs ↦ ?_
            have hp1 : ((t₁ : ℝ), s) ∈ Ksq := ⟨t₁.2, hs⟩
            have hp2 : ((t₀ : ℝ), s) ∈ Ksq := ⟨t₀.2, hs⟩
            have hdist_p : dist ((t₁ : ℝ), s) ((t₀ : ℝ), s) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
              simpa [Subtype.dist_eq] using ht₁
            have hk_diff :
                |conjugateGreensKernel α (t₁ : ℝ) s - conjugateGreensKernel α (t₀ : ℝ) s| ≤ ε' :=
              (hδ _ hp1 _ hp2 hdist_p).le
            rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hk_diff (hf_bound x hxS s hs) (abs_nonneg _) hε'_pos.le)
              (Real.rpow_nonneg hs.1 _)
        _ = ε' * B * (1 / β) := by
            rw [show (fun _ : ℝ ↦ ε' * B) = (fun _ : ℝ ↦ (ε' * B) * 1) by ext; ring,
              betaIntegral_const_mul, betaIntegral_one_unit hβ]
        _ < ε := by
            dsimp [ε']
            have hden : 0 < 2 * (B + 1) * (1 / β + 1) := by positivity
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hden]
            have h1β : 0 < 1 / β := one_div_pos.mpr hβ
            nlinarith
  have hpre : toBCF.symm '' Abcf = conjugateIntegralOp α β f '' S :=
    toBCF.symm_image_image (conjugateIntegralOp α β f '' S)
  rw [← hpre, ← toBCF.symm.image_closure Abcf]
  exact hAbcf_comp.image toBCF.symm.continuous

/-- Complete continuity of `conjugateIntegralOp α β f` on `solutionCone α`. -/
theorem isCompletelyContinuousOn_conjugateIntegralOp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) :
    IsCompletelyContinuousOn (conjugateIntegralOp α β f) (solutionCone α) :=
  ⟨continuousOn_conjugateIntegralOp hα hβ hf_cont,
    fun _ hSP hSbdd ↦ isCompact_closure_image_conjugateIntegralOp hα hβ hf_cont hSP hSbdd⟩

/-- Pointwise agreement on `[0, 1]` between a fixed point `x` of `conjugateIntegralOp α β f` and
the smooth split Green's ansatz `conjugateGreensSplitAnsatz`. -/
theorem fixedPt_conjugateIntegralOp_eq_splitAnsatz {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {x : UnitIntervalCont} (hx : x ∈ solutionCone α)
    (hfix : conjugateIntegralOp α β f x = x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    conjugateGreensSplitAnsatz α β (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))) t =
      x ⟨t, ht⟩ := by
  have hcomp := continuousOn_comp_projIcc hf_cont hx.1
  rw [conjugateGreensSplitAnsatz_eq_integralOp hα hβ hcomp ht,
    ← conjugateIntegralOp_apply hα hβ hcomp ⟨t, ht⟩, hfix]

/-- Any fixed point `x ∈ solutionCone α` of `conjugateIntegralOp α β f` yields a solution to the
conjugate boundary value problem `-D^β D^α u(t) = f(t, x(t))`, `u(0) = u(1) = 0`. -/
theorem fixedPt_conjugateIntegralOp_solves_conjugate_bvp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {x : UnitIntervalCont} (hx : x ∈ solutionCone α)
    (_hfix : conjugateIntegralOp α β f x = x) :
    IsConjugateBVPSolution α β
      (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))
      (conjugateGreensSplitAnsatz α β (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))) :=
  conjugateGreensSplitAnsatz_solves_bvp hα hβ (continuousOn_comp_projIcc hf_cont hx.1)

/-- Any fixed point `x ∈ solutionCone α` of `conjugateIntegralOp α β f` yields a solution to the
Sturm-Liouville boundary value problem with conjugate parameters `γ = η = 1`, `δ = ζ = 0`. -/
theorem fixedPt_conjugateIntegralOp_solves_bvp {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {x : UnitIntervalCont} (hx : x ∈ solutionCone α)
    (hfix : conjugateIntegralOp α β f x = x) :
    IsSturmLiouvilleBVPSolution α β 1 0 1 0
      (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))
      (conjugateGreensSplitAnsatz α β (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))) :=
  isConjugateBVPSolution_iff_sturmLiouville.mp
    (fixedPt_conjugateIntegralOp_solves_conjugate_bvp hα hβ hf_cont hx hfix)

/-! ### 3. Diagonal Green's Integrals and Threshold Constant `N` -/

/-- Closed-form evaluation
$\int_0^1 G(s, s)\,d_\beta s = \frac{1}{(\alpha + \beta)(2\alpha + \beta)}$
for the conjugate Green's kernel. -/
theorem betaIntegral_conjugateGreensKernel_diag_unit {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaIntegral β (fun s ↦ conjugateGreensKernel α s s) 0 1 =
      1 / ((α + β) * (2 * α + β)) := by
  have hcongr :
      betaIntegral β (fun s ↦ conjugateGreensKernel α s s) 0 1 =
        betaIntegral β (fun s ↦ (1 / α) * (s ^ α - s ^ (2 * α))) 0 1 := by
    rw [betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hs
    rw [conjugateGreensKernel_diag, two_mul, Real.rpow_add hs.1]
    ring
  have hc1 : Continuous (fun s : ℝ ↦ s ^ α) :=
    Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα.le
  have hc2 : Continuous (fun s : ℝ ↦ s ^ (2 * α)) :=
    Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)
  rw [hcongr, betaIntegral_const_mul,
    betaIntegral_sub
      (betaIntegrable_of_continuousOn_Icc hβ zero_le_one hc1.continuousOn)
      (betaIntegrable_of_continuousOn_Icc hβ zero_le_one hc2.continuousOn),
    betaIntegral_rpow_Icc le_rfl zero_le_one (by linarith),
    betaIntegral_rpow_Icc le_rfl zero_le_one (by linarith),
    Real.one_rpow, Real.one_rpow, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  have h1 : (0 : ℝ) < α + β := by linarith
  have h2 : (0 : ℝ) < 2 * α + β := by linarith
  field_simp [hα.ne', h1.ne', h2.ne']
  ring

/-- Closed-form evaluation of $\int_{1/4}^{3/4} G(s, s)\,d_\beta s$ for the conjugate Green's
kernel. -/
theorem betaIntegral_conjugateGreensKernel_diag_quarter {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4) =
      (1 / α) * ((3 / 4 : ℝ) ^ (α + β) * (1 / (α + β) - (3 / 4 : ℝ) ^ α / (2 * α + β)) -
        (1 / 4 : ℝ) ^ (α + β) * (1 / (α + β) - (1 / 4 : ℝ) ^ α / (2 * α + β))) := by
  have hle : (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
  have hcongr :
      betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4) =
        betaIntegral β (fun s ↦ (1 / α) * (s ^ α - s ^ (2 * α))) (1 / 4) (3 / 4) := by
    rw [betaIntegral_apply, betaIntegral_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hle] at hs
    have hs_pos : 0 < s := by linarith [hs.1]
    rw [conjugateGreensKernel_diag, two_mul, Real.rpow_add hs_pos]
    ring
  have hc1 : Continuous (fun s : ℝ ↦ s ^ α) :=
    Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα.le
  have hc2 : Continuous (fun s : ℝ ↦ s ^ (2 * α)) :=
    Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)
  rw [hcongr, betaIntegral_const_mul,
    betaIntegral_sub
      (betaIntegrable_of_continuousOn_Icc hβ hle hc1.continuousOn)
      (betaIntegrable_of_continuousOn_Icc hβ hle hc2.continuousOn),
    betaIntegral_rpow_Icc (by norm_num) hle (by linarith),
    betaIntegral_rpow_Icc (by norm_num) hle (by linarith)]
  have h34_split : (3 / 4 : ℝ) ^ (2 * α + β) = (3 / 4 : ℝ) ^ (α + β) * (3 / 4 : ℝ) ^ α := by
    rw [show 2 * α + β = (α + β) + α by ring, Real.rpow_add (by norm_num)]
  have h14_split : (1 / 4 : ℝ) ^ (2 * α + β) = (1 / 4 : ℝ) ^ (α + β) * (1 / 4 : ℝ) ^ α := by
    rw [show 2 * α + β = (α + β) + α by ring, Real.rpow_add (by norm_num)]
  rw [h34_split, h14_split]
  ring

/-- The positivity threshold constant
$N = \left((1 - (3/4)^\alpha) \int_{1/4}^{3/4} G(s, s)\,d_\beta s\right)^{-1}$. -/
@[expose] noncomputable def thresholdConstantN (α β : ℝ) : ℝ :=
  ((1 - (3 / 4 : ℝ) ^ α) *
    betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4))⁻¹

/-- Definitional formula for `thresholdConstantN`. -/
theorem thresholdConstantN_def :
    thresholdConstantN = fun α β ↦
      ((1 - (3 / 4 : ℝ) ^ α) *
        betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4))⁻¹ :=
  rfl

/-- Pointwise evaluation formula for `thresholdConstantN`. -/
@[simp, grind =]
theorem thresholdConstantN_apply (α β : ℝ) :
    thresholdConstantN α β =
      ((1 - (3 / 4 : ℝ) ^ α) *
        betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4))⁻¹ :=
  rfl

private lemma betaIntegral_conjugateGreensKernel_diag_quarter_pos {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    0 < betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4) := by
  have hle : (1 / 4 : ℝ) ≤ 3 / 4 := by norm_num
  have hfac_pos := one_sub_three_quarters_rpow_pos hα
  let c₀ : ℝ := (1 / α) * (1 / 4 : ℝ) ^ α * (1 - (3 / 4 : ℝ) ^ α)
  have hc₀_pos : 0 < c₀ := by
    have h14_pos : 0 < (1 / 4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    positivity
  have hmono := betaIntegral_mono_on (f := fun _ : ℝ ↦ c₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hle
    (betaIntegrable_of_continuousOn_Icc hβ hle continuousOn_const)
    (betaIntegrable_of_continuousOn_Icc hβ hle
      (continuous_conjugateGreensKernel_diag hα).continuousOn)
    fun s hs ↦ ?_
  · have hconst : betaIntegral β (fun _ : ℝ ↦ c₀) (1 / 4) (3 / 4) =
        c₀ * (((3 / 4 : ℝ) ^ β - (1 / 4 : ℝ) ^ β) / β) := by
      have hr := betaIntegral_rpow_Icc (β := β) (p := 0) (by norm_num) hle (by linarith)
      simp only [Real.rpow_zero, zero_add] at hr
      rw [show (fun _ : ℝ ↦ c₀) = (fun _ : ℝ ↦ c₀ * 1) by ext; ring,
        betaIntegral_const_mul, hr]
    have hdiff_pos : 0 < (3 / 4 : ℝ) ^ β - (1 / 4 : ℝ) ^ β :=
      sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) hβ)
    have hpos : 0 < c₀ * (((3 / 4 : ℝ) ^ β - (1 / 4 : ℝ) ^ β) / β) := by positivity
    linarith
  · rw [conjugateGreensKernel_diag]
    have hs1 : (1 / 4 : ℝ) ^ α ≤ s ^ α := Real.rpow_le_rpow (by norm_num) hs.1 hα.le
    have hs2 : s ^ α ≤ (3 / 4 : ℝ) ^ α := Real.rpow_le_rpow (by linarith [hs.1]) hs.2 hα.le
    have h14_pos : 0 < (1 / 4 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have h1α_pos : 0 < 1 / α := one_div_pos.mpr hα
    calc c₀ = ((1 / α) * (1 / 4 : ℝ) ^ α) * (1 - (3 / 4 : ℝ) ^ α) := rfl
      _ ≤ ((1 / α) * s ^ α) * (1 - (3 / 4 : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs1 h1α_pos.le) hfac_pos.le
      _ ≤ ((1 / α) * s ^ α) * (1 - s ^ α) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hs2 1)
            (mul_nonneg h1α_pos.le (le_trans h14_pos.le hs1))

/-- Positivity of `thresholdConstantN α β` for `0 < α` and `0 < β`. -/
theorem thresholdConstantN_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < thresholdConstantN α β := by
  rw [thresholdConstantN_apply]
  exact inv_pos.mpr (mul_pos (one_sub_three_quarters_rpow_pos hα)
    (betaIntegral_conjugateGreensKernel_diag_quarter_pos hα hβ))

/-! ### 4. Main Positive-Solution Existence Theorem and Example -/

private lemma conjugateIntegralOp_claim1 {α β R : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hR_pos : 0 < R) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hf_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ y → 0 ≤ f s y)
    (hf_upper : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) R,
      f s y ≤ R * (α + β) * (2 * α + β))
    {x : UnitIntervalCont} (hxP : x ∈ solutionCone α)
    (hxfr : x ∈ frontier (Metric.ball (0 : UnitIntervalCont) R)) :
    maxNormFunctional (conjugateIntegralOp α β f x) ≤ maxNormFunctional x := by
  have hx_norm : ‖x‖ = R := norm_eq_of_mem_frontier_ball hxfr
  have hcomp := continuousOn_comp_projIcc hf_cont hxP.1
  have hAx_mem := conjugateIntegralOp_mapsTo_solutionCone hα hα1 hβ hf_cont hf_nonneg hxP
  rw [maxNormFunctional_apply, maxNormFunctional_apply, hx_norm, ContinuousMap.norm_le _ hR_pos.le]
  intro t
  rw [Real.norm_of_nonneg (hAx_mem.1 t), conjugateIntegralOp_apply hα hβ hcomp t]
  have hmono := betaIntegral_mono_on
    (f := fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
    (g := fun s ↦ (R * (α + β) * (2 * α + β)) * conjugateGreensKernel α s s)
    le_rfl zero_le_one
    (betaIntegrable_conjugateGreensKernel_mul hα hβ t hcomp)
    ((betaIntegrable_of_continuousOn_Icc hβ zero_le_one
      (continuous_conjugateGreensKernel_diag hα).continuousOn).const_mul
      (R * (α + β) * (2 * α + β)))
    fun s hs ↦ ?_
  · rw [betaIntegral_const_mul,
      betaIntegral_conjugateGreensKernel_diag_unit hα hβ] at hmono
    have h1 : (0 : ℝ) < α + β := by linarith
    have h2 : (0 : ℝ) < 2 * α + β := by linarith
    have hprod : (R * (α + β) * (2 * α + β)) * (1 / ((α + β) * (2 * α + β))) = R := by
      field_simp [h1.ne', h2.ne']
    linarith
  · have hy_mem : x (Set.projIcc 0 1 zero_le_one s) ∈ Set.Icc (0 : ℝ) R :=
      ⟨hxP.1 _, le_trans (Real.le_norm_self _)
        ((ContinuousMap.norm_coe_le_norm x _).trans hx_norm.le)⟩
    have hm := mul_le_mul (conjugateGreensKernel_le_diag hα t.2 hs)
      (hf_upper s hs _ hy_mem) (hf_nonneg s hs _ hy_mem.1)
      (conjugateGreensKernel_nonneg hα hs hs)
    linarith

private lemma conjugateIntegralOp_claim2 {α β r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hr : 0 < r) {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hf_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ y → 0 ≤ f s y)
    (hf_lower : ∀ s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ),
      ∀ y ∈ Set.Icc r ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r),
        r * thresholdConstantN α β ≤ f s y)
    {x : UnitIntervalCont} (hxP : x ∈ solutionCone α)
    (hxfr : x ∈ frontier ({y : UnitIntervalCont | minSliceFunctional y < r} ∩
      Metric.ball (0 : UnitIntervalCont) ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r))) :
    minSliceFunctional x ≤ minSliceFunctional (conjugateIntegralOp α β f x) := by
  have hfac_pos := one_sub_three_quarters_rpow_pos hα
  let M₁ : ℝ := (1 / (1 - (3 / 4 : ℝ) ^ α)) * r
  let Ω₁ : Set UnitIntervalCont :=
    {y : UnitIntervalCont | minSliceFunctional y < r} ∩ Metric.ball (0 : UnitIntervalCont) M₁
  have hΩ₁_open : IsOpen Ω₁ :=
    (isOpen_lt continuous_minSliceFunctional continuous_const).inter Metric.isOpen_ball
  rw [frontier, hΩ₁_open.interior_eq] at hxfr
  have hcl_min : minSliceFunctional x ≤ r := by
    have hsub : closure Ω₁ ⊆ {y : UnitIntervalCont | minSliceFunctional y ≤ r} :=
      (isClosed_le continuous_minSliceFunctional continuous_const).closure_subset_iff.mpr
        fun y hy ↦ hy.1.le
    exact hsub hxfr.1
  have hnorm_le_M₁ : ‖x‖ ≤ M₁ := by
    calc ‖x‖ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x := hxP.2
      _ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * r :=
          mul_le_mul_of_nonneg_left hcl_min (one_div_nonneg.mpr hfac_pos.le)
  have hmin_eq : minSliceFunctional x = r := by
    refine le_antisymm hcl_min ?_
    by_contra! hlt
    have hnorm_lt : ‖x‖ < M₁ := by
      calc ‖x‖ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x := hxP.2
        _ < (1 / (1 - (3 / 4 : ℝ) ^ α)) * r :=
            mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hfac_pos)
    exact hxfr.2 ⟨hlt, by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt⟩
  rw [hmin_eq]
  refine le_minSliceFunctional fun t ht ↦ ?_
  have hcomp := continuousOn_comp_projIcc hf_cont hxP.1
  rw [conjugateIntegralOp_apply hα hβ hcomp t]
  have hint_all := betaIntegrable_conjugateGreensKernel_mul hα hβ t hcomp
  have hsplit1 :
      betaIntegral β
          (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
          0 (1 / 4) +
        betaIntegral β
          (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
          (1 / 4) 1 =
      betaIntegral β
        (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
        0 1 :=
    betaIntegral_add_adjacent_intervals
      (hint_all.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_right (by norm_num)))
      (hint_all.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_left (by norm_num)))
  have hsplit2 :
      betaIntegral β
          (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
          (1 / 4) (3 / 4) +
        betaIntegral β
          (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
          (3 / 4) 1 =
      betaIntegral β
        (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
        (1 / 4) 1 :=
    betaIntegral_add_adjacent_intervals
      (hint_all.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc (by norm_num) (by norm_num)))
      (hint_all.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc_left (by norm_num)))
  have hnonneg1 : 0 ≤ betaIntegral β
      (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
      0 (1 / 4) :=
    betaIntegral_nonneg le_rfl (by norm_num) fun s hs ↦
      mul_nonneg (conjugateGreensKernel_nonneg hα t.2 ⟨hs.1, by linarith [hs.2]⟩)
        (hf_nonneg s ⟨hs.1, by linarith [hs.2]⟩ _ (hxP.1 _))
  have hnonneg3 : 0 ≤ betaIntegral β
      (fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
      (3 / 4) 1 :=
    betaIntegral_nonneg (by norm_num) (by norm_num) fun s hs ↦
      mul_nonneg (conjugateGreensKernel_nonneg hα t.2 ⟨by linarith [hs.1], hs.2⟩)
        (hf_nonneg s ⟨by linarith [hs.1], hs.2⟩ _ (hxP.1 _))
  let cLow : ℝ := (1 - (3 / 4 : ℝ) ^ α) * (r * thresholdConstantN α β)
  have hmid := betaIntegral_mono_on
    (f := fun s ↦ cLow * conjugateGreensKernel α s s)
    (g := fun s ↦ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    ((betaIntegrable_of_continuousOn_Icc hβ (by norm_num)
      (continuous_conjugateGreensKernel_diag hα).continuousOn).const_mul cLow)
    (hint_all.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) (by norm_num)))
    fun s hs ↦ ?_
  · rw [betaIntegral_const_mul] at hmid
    have hN_cancel : cLow *
        betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4) = r := by
      have hpos_int := betaIntegral_conjugateGreensKernel_diag_quarter_pos hα hβ
      have hprod_ne : ((1 - (3 / 4 : ℝ) ^ α) *
          betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4)) ≠ 0 :=
        (mul_pos hfac_pos hpos_int).ne'
      change (1 - (3 / 4 : ℝ) ^ α) * (r * ((1 - (3 / 4 : ℝ) ^ α) *
            betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4))⁻¹) *
            betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4) = r
      calc (1 - (3 / 4 : ℝ) ^ α) * (r * ((1 - (3 / 4 : ℝ) ^ α) *
            betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4))⁻¹) *
            betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4)
          = r * (((1 - (3 / 4 : ℝ) ^ α) *
              betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4)) *
              ((1 - (3 / 4 : ℝ) ^ α) *
              betaIntegral β (fun s ↦ conjugateGreensKernel α s s) (1 / 4) (3 / 4))⁻¹) := by
            ring
        _ = r := by rw [mul_inv_cancel₀ hprod_ne, mul_one]
    linarith
  · have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hproj_eq : (Set.projIcc 0 1 zero_le_one s : ℝ) = s := by
      rw [Set.projIcc_of_mem zero_le_one hs01]
    have hy_mem : x (Set.projIcc 0 1 zero_le_one s) ∈ Set.Icc r M₁ := by
      refine ⟨?_, ?_⟩
      · rw [← hmin_eq]
        exact minSliceFunctional_le x (by rw [hproj_eq]; exact hs)
      · exact le_trans (Real.le_norm_self _)
          ((ContinuousMap.norm_coe_le_norm x _).trans hnorm_le_M₁)
    calc cLow * conjugateGreensKernel α s s
        = ((1 - (3 / 4 : ℝ) ^ α) * conjugateGreensKernel α s s) *
            (r * thresholdConstantN α β) := by dsimp [cLow]; ring
      _ ≤ conjugateGreensKernel α (t : ℝ) s * f s (x (Set.projIcc 0 1 zero_le_one s)) :=
          mul_le_mul
            (conjugateGreensKernel_le_inv_mul hα hα1 hs01 hs01 ht)
            (hf_lower s hs _ hy_mem)
            (mul_nonneg hr.le (thresholdConstantN_pos hα hβ).le)
            (conjugateGreensKernel_nonneg hα t.2 hs01)

private lemma closure_sliceBall_subset_ball {M₁ R : ℝ} (hMR : M₁ < R) (r : ℝ) :
    closure ({x : UnitIntervalCont | minSliceFunctional x < r} ∩
      Metric.ball (0 : UnitIntervalCont) M₁) ⊆ Metric.ball (0 : UnitIntervalCont) R := by
  intro x hx
  have hcl : x ∈ Metric.closedBall (0 : UnitIntervalCont) M₁ :=
    Metric.closure_ball_subset_closedBall (closure_mono Set.inter_subset_right hx)
  rw [Metric.mem_closedBall, dist_zero_right] at hcl
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt hcl hMR

private lemma isOpen_ball_unitIntervalCont (R : ℝ) :
    IsOpen (Metric.ball (0 : UnitIntervalCont) R) :=
  Metric.isOpen_ball

private lemma isBounded_ball_unitIntervalCont (R : ℝ) :
    Bornology.IsBounded (Metric.ball (0 : UnitIntervalCont) R) :=
  Metric.isBounded_ball

private lemma exists_fixedPt_conjugateIntegralOp {α β r R : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hr : 0 < r) (hrR : (1 / (1 - (3 / 4 : ℝ) ^ α)) * r < R)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hf_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ y → 0 ≤ f s y)
    (hf_upper : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) R,
      f s y ≤ R * (α + β) * (2 * α + β))
    (hf_lower : ∀ s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ),
      ∀ y ∈ Set.Icc r ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r),
        r * thresholdConstantN α β ≤ f s y) :
    ∃ x ∈ solutionCone α ∩
      (closure (Metric.ball (0 : UnitIntervalCont) R) \
        ({y : UnitIntervalCont | minSliceFunctional y < r} ∩
          Metric.ball (0 : UnitIntervalCont) ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r))),
      conjugateIntegralOp α β f x = x := by
  have hfac_pos := one_sub_three_quarters_rpow_pos hα
  have hM₁_pos : 0 < (1 / (1 - (3 / 4 : ℝ) ^ α)) * r := mul_pos (one_div_pos.mpr hfac_pos) hr
  have hR_pos : 0 < R := lt_trans hM₁_pos hrR
  have hΩ₁_open : IsOpen ({x : UnitIntervalCont | minSliceFunctional x < r} ∩
      Metric.ball (0 : UnitIntervalCont) ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r)) :=
    (isOpen_lt continuous_minSliceFunctional continuous_const).inter
      (isOpen_ball_unitIntervalCont _)
  have h0Ω₁ : (0 : UnitIntervalCont) ∈ {x : UnitIntervalCont | minSliceFunctional x < r} ∩
      Metric.ball (0 : UnitIntervalCont) ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r) := by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, minSliceFunctional_zero,
      Metric.mem_ball, dist_zero_right, norm_zero]
    exact ⟨hr, hM₁_pos⟩
  have hΩ₁_bdd : Bornology.IsBounded ({x : UnitIntervalCont | minSliceFunctional x < r} ∩
      Metric.ball (0 : UnitIntervalCont) ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r)) :=
    (isBounded_ball_unitIntervalCont _).subset Set.inter_subset_right
  have hmaps : Set.MapsTo (conjugateIntegralOp α β f)
      (solutionCone α ∩ (closure (Metric.ball (0 : UnitIntervalCont) R) \
        ({y : UnitIntervalCont | minSliceFunctional y < r} ∩
          Metric.ball (0 : UnitIntervalCont) ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r))))
      (solutionCone α) :=
    (conjugateIntegralOp_mapsTo_solutionCone hα hα1 hβ hf_cont hf_nonneg).mono_left
      Set.inter_subset_left
  have hcc : IsCompletelyContinuousOn (conjugateIntegralOp α β f)
      (solutionCone α ∩ (closure (Metric.ball (0 : UnitIntervalCont) R) \
        ({y : UnitIntervalCont | minSliceFunctional y < r} ∩
          Metric.ball (0 : UnitIntervalCont) ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r)))) :=
    ⟨(continuousOn_conjugateIntegralOp hα hβ hf_cont).mono Set.inter_subset_left,
      fun _ hS ↦ isCompact_closure_image_conjugateIntegralOp hα hβ hf_cont
        (hS.trans Set.inter_subset_left)⟩
  have hP := isProperConvexCone_solutionCone hα hα1
  have hA1 := satisfiesPropertyA1_minSliceFunctional hα
    ({x : UnitIntervalCont | minSliceFunctional x < r} ∩
      Metric.ball (0 : UnitIntervalCont) ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r))
  have hA2 := satisfiesPropertyA2_maxNormFunctional hα hα1 (Metric.ball (0 : UnitIntervalCont) R)
  exact exists_fixedPoint_averyHendersonORegan (E := UnitIntervalCont)
    hP hΩ₁_open hΩ₁_bdd h0Ω₁
    (isOpen_ball_unitIntervalCont R) (isBounded_ball_unitIntervalCont R)
    (closure_sliceBall_subset_ball hrR r) hmaps hcc
    (Or.inl ⟨hA1,
      fun _ hx ↦ conjugateIntegralOp_claim2 hα hα1 hβ hr hf_cont hf_nonneg hf_lower hx.1 hx.2,
      hA2,
      fun _ hx ↦ conjugateIntegralOp_claim1 hα hα1 hβ hR_pos hf_cont hf_nonneg hf_upper hx.1 hx.2⟩)

/-- **Existence of a positive solution to the conjugate conformable boundary value problem**:
for $\alpha, \beta \in (0, 1]$, $0 < \frac{r}{1 - (3/4)^\alpha} < R$, and continuous nonnegative
$f : [0, 1] \times [0, \infty) \to [0, \infty)$ satisfying
- $f(s, y) \le R(\alpha + \beta)(2\alpha + \beta)$ on $[0, 1] \times [0, R]$, and
- $f(s, y) \ge r N$ on $[1/4, 3/4] \times \left[r, \frac{r}{1 - (3/4)^\alpha}\right]$,

there exists a positive solution $x^* \in C[0, 1]$ (with smooth extension solving
$-D^\beta D^\alpha u(t) = f(t, x^*(t))$, $u(0) = u(1) = 0$) satisfying
$r \le \min_{t \in [1/4, 3/4]} x^*(t)$ and $\|x^*\| \le R$. -/
theorem exists_positive_solution_conjugate_bvp {α β r R : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (_hβ1 : β ≤ 1)
    (hr : 0 < r) (hrR : (1 / (1 - (3 / 4 : ℝ) ^ α)) * r < R)
    {f : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hf_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ y → 0 ≤ f s y)
    (hf_upper : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) R,
      f s y ≤ R * (α + β) * (2 * α + β))
    (hf_lower : ∀ s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ),
      ∀ y ∈ Set.Icc r ((1 / (1 - (3 / 4 : ℝ) ^ α)) * r),
        r * thresholdConstantN α β ≤ f s y) :
    ∃ x : UnitIntervalCont,
      (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ x t) ∧
      r ≤ minSliceFunctional x ∧
      ‖x‖ ≤ R ∧
      IsConjugateBVPSolution α β
        (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))
        (conjugateGreensSplitAnsatz α β (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))) ∧
      IsSturmLiouvilleBVPSolution α β 1 0 1 0
        (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))
        (conjugateGreensSplitAnsatz α β (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))) ∧
      (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
        conjugateGreensSplitAnsatz α β (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))) t =
          x ⟨t, ht⟩) := by
  have hfac_pos := one_sub_three_quarters_rpow_pos hα
  obtain ⟨x, hxD, hfix⟩ := exists_fixedPt_conjugateIntegralOp
    hα hα1 hβ hr hrR hf_cont hf_nonneg hf_upper hf_lower
  have hx_norm_le : ‖x‖ ≤ R := by
    have hcl : x ∈ Metric.closedBall (0 : UnitIntervalCont) R :=
      Metric.closure_ball_subset_closedBall hxD.2.1
    simpa [Metric.mem_closedBall, dist_zero_right] using hcl
  have hx_min_ge : r ≤ minSliceFunctional x := by
    by_contra! hlt
    have hnorm_lt : ‖x‖ < (1 / (1 - (3 / 4 : ℝ) ^ α)) * r := by
      calc ‖x‖ ≤ (1 / (1 - (3 / 4 : ℝ) ^ α)) * minSliceFunctional x := hxD.1.2
        _ < (1 / (1 - (3 / 4 : ℝ) ^ α)) * r :=
            mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hfac_pos)
    exact hxD.2.2 ⟨hlt, by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt⟩
  exact ⟨x, hxD.1.1, hx_min_ge, hx_norm_le,
    fixedPt_conjugateIntegralOp_solves_conjugate_bvp hα hβ hf_cont hxD.1 hfix,
    fixedPt_conjugateIntegralOp_solves_bvp hα hβ hf_cont hxD.1 hfix,
    fun _ ht ↦ fixedPt_conjugateIntegralOp_eq_splitAnsatz hα hβ hf_cont hxD.1 hfix ht⟩

/-- Closed-form evaluation $N = \frac{960}{33\sqrt{3} - 17}$ for $\alpha = 1$,
$\beta = \frac{1}{2}$. -/
theorem thresholdConstantN_one_half :
    thresholdConstantN 1 (1 / 2) = 960 / (33 * Real.sqrt 3 - 17) := by
  rw [thresholdConstantN_apply,
    betaIntegral_conjugateGreensKernel_diag_quarter zero_lt_one (by norm_num)]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h34 : (3 / 4 : ℝ) ^ ((1 : ℝ) + 1 / 2) = 3 * Real.sqrt 3 / 8 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num), hsqrt4]
    ring
  have h14 : (1 / 4 : ℝ) ^ ((1 : ℝ) + 1 / 2) = 1 / 8 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  simp only [Real.rpow_one, div_one, one_mul]
  rw [h34, h14]
  have hsqrt_ne : 33 * Real.sqrt 3 - 17 ≠ 0 := by
    have hgt : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  field_simp [hsqrt_ne]
  ring

private lemma sin_le_twenty_two_div_twenty_five {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.sin s ≤ 22 / 25 := by
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hmono : Real.sin s ≤ Real.sin 1 :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.1]) hpi hs.2
  have hsin_half_le : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
  have hsin_half_ge : 23 / 48 ≤ Real.sin (1 / 2) := by
    have hg := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have hcos_half_sq : Real.cos (1 / 2) ^ 2 ≤ (22 / 25 : ℝ) ^ 2 := by
    have hid := Real.sin_sq_add_cos_sq (1 / 2)
    nlinarith
  have hcos_half_le : Real.cos (1 / 2) ≤ 22 / 25 := by
    nlinarith [Real.cos_nonneg_of_mem_Icc
      (⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ :
        (1 / 2 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))]
  have hsin_half_nonneg : 0 ≤ Real.sin (1 / 2) := by linarith
  have hdouble : Real.sin 1 = 2 * Real.sin (1 / 2) * Real.cos (1 / 2) := by
    simpa [two_mul] using Real.sin_two_mul (1 / 2)
  nlinarith

/-- Illustrative application (`arXiv:1411.5622v1`, Example 1): for $\alpha = 1$,
$\beta = \frac{1}{2}$, $r = \frac{11}{1000}$, $R = \frac{9}{25}$, and
$f(s, y) = 1 + \frac{1}{4}\sin s + y^2$, the conjugate boundary value problem
$-D^{1/2} x'(t) = 1 + \frac{1}{4}\sin t + x(t)^2$, $x(0) = x(1) = 0$ admits at least one
positive solution $x^* \in C[0, 1]$ satisfying
$\frac{11}{1000} \le \min_{t \in [1/4, 3/4]} x^*(t)$ and $\|x^*\| \le \frac{9}{25}$. -/
theorem example_conjugate_bvp_three_halves :
    let f : ℝ → ℝ → ℝ := fun s y ↦ 1 + (1 / 4 : ℝ) * Real.sin s + y ^ 2
    ∃ x : UnitIntervalCont,
      (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ x t) ∧
      (11 / 1000 : ℝ) ≤ minSliceFunctional x ∧
      ‖x‖ ≤ (9 / 25 : ℝ) ∧
      IsConjugateBVPSolution 1 (1 / 2)
        (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))
        (conjugateGreensSplitAnsatz 1 (1 / 2)
          (fun t ↦ f t (x (Set.projIcc 0 1 zero_le_one t)))) ∧
      (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
        conjugateGreensSplitAnsatz 1 (1 / 2)
          (fun s ↦ f s (x (Set.projIcc 0 1 zero_le_one s))) t = x ⟨t, ht⟩) := by
  intro f
  have hcont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ 1 + (1 / 4 : ℝ) * Real.sin p.1 + p.2 ^ 2) := by
      fun_prop
    exact hc.continuousOn
  have hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, 0 ≤ y → 0 ≤ f s y := by
    intro s hs y _
    have hsin : 0 ≤ Real.sin s :=
      Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_gt_three])
    dsimp [f]
    positivity
  have hupper : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) (9 / 25 : ℝ),
      f s y ≤ (9 / 25 : ℝ) * ((1 : ℝ) + 1 / 2) * (2 * (1 : ℝ) + 1 / 2) := by
    intro s hs y hy
    have hsin := sin_le_twenty_two_div_twenty_five hs
    have hy2 : y ^ 2 ≤ (9 / 25 : ℝ) ^ 2 := by nlinarith [hy.1, hy.2]
    dsimp [f]
    linarith
  have hlower : ∀ s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ),
      ∀ y ∈ Set.Icc (11 / 1000 : ℝ) ((1 / (1 - (3 / 4 : ℝ) ^ (1 : ℝ))) * (11 / 1000 : ℝ)),
        (11 / 1000 : ℝ) * thresholdConstantN 1 (1 / 2) ≤ f s y := by
    intro s hs y hy
    have hsin : 0 ≤ Real.sin s :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1])
        (by linarith [hs.2, Real.pi_gt_three])
    have hsqrt : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [show (17 / 10 : ℝ) = Real.sqrt ((17 / 10 : ℝ) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden_pos : 0 < 33 * Real.sqrt 3 - 17 := by linarith
    have hN_lt : (11 / 1000 : ℝ) * thresholdConstantN 1 (1 / 2) ≤ 1 := by
      rw [thresholdConstantN_one_half, mul_div_assoc', div_le_one hden_pos]
      linarith
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    calc (11 / 1000 : ℝ) * thresholdConstantN 1 (1 / 2) ≤ 1 := hN_lt
      _ ≤ 1 + (1 / 4 : ℝ) * Real.sin s + y ^ 2 := by linarith
  obtain ⟨x, hx0, hxmin, hxmax, hbvp, _, hagree⟩ :=
    exists_positive_solution_conjugate_bvp
      zero_lt_one le_rfl (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) < 11 / 1000)
      (by norm_num : (1 / (1 - (3 / 4 : ℝ) ^ (1 : ℝ))) * (11 / 1000 : ℝ) < 9 / 25)
      hcont hnonneg hupper hlower
  exact ⟨x, hx0, hxmin, hxmax, hbvp, hagree⟩

end Papers.arxiv_1411_5622
