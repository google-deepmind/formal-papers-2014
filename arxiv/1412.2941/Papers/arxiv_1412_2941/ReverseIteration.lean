module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and invariant
   set of constraints for the reversely iterated integrals (energies) in the theory of the
   Riemann zeta-function", arXiv:1412.2941v1, https://arxiv.org/abs/1412.2941. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.LSeries.HardyZ
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Primary Zeta Signal, Jacob's Ladders, and Reverse Iterations

This module formalizes the foundational objects from Sections 1 and 2 of Jan Moser,
*Jacob's ladders and invariant set of constraints for the reversely iterated integrals (energies)
in the theory of the Riemann zeta-function* (`arXiv:1412.2941v1`):

1. **Primary signal $Z(t)$ and rescaled squared signal $\tilde{Z}^2(t)$**:
   `primarySignal` (Hardy's $Z$-function `hardyZ` on the critical line $\mathrm{Re}(s) = 1/2$),
   `primarySignalSq`, and `rescaledSquaredSignal`
   ($\tilde{Z}^2(t) = \mathrm{d}\varphi_1(t)/\mathrm{d}t$).
2. **Moser's nonlinear integral equation**:
   `moserNonlinearIntegralLHS`, `moserNonlinearIntegralRHS`, and existence of solutions
   $y = \varphi(T) \ge 0$ (`exists_moser_nonlinear_integral_solution`) via continuity of Hardy's
   $Z$-function and the intermediate value theorem.
3. **Jacob's ladder predicate and reverse iterations $\overset{k}{\wideparen{X}}$**:
   `IsJacobsLadder`, single-step right inverse `revStep`, $k$-fold reverse iterate `revIter`,
   strict monotonicity of the reverse-iteration tower ($\overset{k}{T} < \overset{k+1}{T}$),
   forward-iterate interval inclusion
   ($t \in [\overset{k}{T}, \overset{k}{\wideparen{T+g}}] \implies \varphi_1^r(t) \in
   [\overset{k-r}{T}, \overset{k-r}{\wideparen{T+g}}]$), segment precedence, and the disconnected
   expanding union $\Delta(T, k, g)$.

## Main declarations

- `Papers.«arxiv-1412.2941».primarySignal`, `Papers.«arxiv-1412.2941».primarySignalSq`,
  `Papers.«arxiv-1412.2941».rescaledSquaredSignal`
- `Papers.«arxiv-1412.2941».moserNonlinearIntegralLHS`,
  `Papers.«arxiv-1412.2941».moserNonlinearIntegralRHS`,
  `Papers.«arxiv-1412.2941».exists_moser_nonlinear_integral_solution`
- `Papers.«arxiv-1412.2941».IsJacobsLadder`, `Papers.«arxiv-1412.2941».revStep`,
  `Papers.«arxiv-1412.2941».revIter`
- `Papers.«arxiv-1412.2941».apply_revIter`, `Papers.«arxiv-1412.2941».iterate_apply_revIter`,
  `Papers.«arxiv-1412.2941».revIter_lt_revIter_succ`,
  `Papers.«arxiv-1412.2941».iterate_mem_Icc_of_mem_Icc_revIter`,
  `Papers.«arxiv-1412.2941».revIter_segment_precedes`,
  `Papers.«arxiv-1412.2941».disjointSegmentUnion`,
  `Papers.«arxiv-1412.2941».pairwiseDisjoint_disjointSegmentUnion`

## Source correspondence

`main.tex` (`arXiv:1412.2941v1`):
- Eq. `(1.3)` (`primarySignal`, `abs_primarySignal`, `primarySignalSq_eq_normSq_riemannZeta`)
- Eq. `(1.4)` (`rescaledSquaredSignal`)
- Section 1.2 (b), lines 247–254 (`moserNonlinearIntegralLHS`, `moserNonlinearIntegralRHS`,
  `exists_moser_nonlinear_integral_solution`)
- Eqs. `(2.3)`–`(2.4)` (`iterate_mem_Icc_of_mem_Icc_revIter`)
- Eqs. `(2.7)` and `(2.9)` (`revIter_segment_precedes`, `disjointSegmentUnion`,
  `pairwiseDisjoint_disjointSegmentUnion`)
- Eqs. `(3.1)`–`(3.3)` (`apply_revIter`, `revIter_lt_revIter_succ`)
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped Interval

namespace Papers.arxiv_1412_2941

/-! ### 1. Primary signal Z(t), rescaled squared signal, and nonlinear integral equation -/

/-- The primary oscillatory signal $Z(t) = e^{i\vartheta(t)} \zeta(1/2 + it)$ on the critical
line, represented by Mathlib's `hardyZ`. -/
noncomputable def primarySignal (t : ℝ) : ℝ :=
  hardyZ t

/-- Definitional unfolding of `primarySignal`. -/
theorem primarySignal_def (t : ℝ) : primarySignal t = hardyZ t := rfl

/-- The squared primary signal $Z^2(t) = |\zeta(1/2 + it)|^2$. -/
noncomputable def primarySignalSq (t : ℝ) : ℝ :=
  (primarySignal t) ^ 2

/-- Definitional unfolding of `primarySignalSq`. -/
theorem primarySignalSq_def (t : ℝ) : primarySignalSq t = (primarySignal t) ^ 2 := rfl

/-- The absolute value of `primarySignal t` equals `‖riemannZeta (1/2 + t * I)‖`. -/
@[simp, grind =]
theorem abs_primarySignal (t : ℝ) :
    |primarySignal t| = ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ :=
  abs_hardyZ t

/-- The squared primary signal equals `‖riemannZeta (1/2 + t * I)‖ ^ 2`. -/
@[simp, grind =]
theorem primarySignalSq_eq_normSq_riemannZeta (t : ℝ) :
    primarySignalSq t = ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 := by
  rw [primarySignalSq_def, ← sq_abs, abs_primarySignal]

/-- The primary signal $Z(t)$ is continuous on $\mathbb{R}$. -/
theorem continuous_primarySignal : Continuous primarySignal :=
  continuous_hardyZ

/-- The squared primary signal $Z^2(t)$ is continuous on $\mathbb{R}$. -/
theorem continuous_primarySignalSq : Continuous primarySignalSq :=
  continuous_primarySignal.pow 2

/-- The squared primary signal $Z^2(t)$ is everywhere nonnegative. -/
theorem primarySignalSq_nonneg (t : ℝ) : 0 ≤ primarySignalSq t :=
  sq_nonneg _

/-- The rescaled squared signal $\tilde{Z}^2(t) = \mathrm{d}\varphi_1(t)/\mathrm{d}t$
associated with a Jacob's ladder $\varphi_1$. -/
noncomputable def rescaledSquaredSignal (φ₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv φ₁ t

/-- Definitional unfolding of `rescaledSquaredSignal`. -/
theorem rescaledSquaredSignal_def (φ₁ : ℝ → ℝ) (t : ℝ) :
    rescaledSquaredSignal φ₁ t = deriv φ₁ t := rfl

/-- Left-hand side $\int_0^{\mu(y)} Z^2(t) e^{-2t/y}\,\mathrm{d}t$ of Moser's nonlinear
integral equation for $y > 0$, extended continuously by $0$ for $y \le 0$. -/
noncomputable def moserNonlinearIntegralLHS (μ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else ∫ t in (0 : ℝ)..(μ y), primarySignalSq t * Real.exp (-(2 / y) * t)

/-- Definitional unfolding of `moserNonlinearIntegralLHS`. -/
theorem moserNonlinearIntegralLHS_def (μ : ℝ → ℝ) (y : ℝ) :
    moserNonlinearIntegralLHS μ y =
      if y ≤ 0 then 0 else ∫ t in (0 : ℝ)..(μ y), primarySignalSq t * Real.exp (-(2 / y) * t) :=
  rfl

/-- Right-hand side $\int_0^T Z^2(t)\,\mathrm{d}t$ of Moser's nonlinear integral equation. -/
noncomputable def moserNonlinearIntegralRHS (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, primarySignalSq t

/-- Definitional unfolding of `moserNonlinearIntegralRHS`. -/
theorem moserNonlinearIntegralRHS_def (T : ℝ) :
    moserNonlinearIntegralRHS T = ∫ t in (0 : ℝ)..T, primarySignalSq t := rfl

/-- For $y \le 0$, `moserNonlinearIntegralLHS μ y` vanishes. -/
@[simp, grind =]
theorem moserNonlinearIntegralLHS_of_nonpos {μ : ℝ → ℝ} {y : ℝ} (hy : y ≤ 0) :
    moserNonlinearIntegralLHS μ y = 0 := by
  simp [moserNonlinearIntegralLHS_def, hy]

/-- For $y > 0$, `moserNonlinearIntegralLHS μ y` equals the exponential-weighted integral. -/
theorem moserNonlinearIntegralLHS_of_pos {μ : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    moserNonlinearIntegralLHS μ y =
      ∫ t in (0 : ℝ)..(μ y), primarySignalSq t * Real.exp (-(2 / y) * t) := by
  simp [moserNonlinearIntegralLHS_def, not_le.mpr hy]

/-- At $T = 0$, `moserNonlinearIntegralRHS 0` vanishes. -/
@[simp, grind =]
theorem moserNonlinearIntegralRHS_zero : moserNonlinearIntegralRHS 0 = 0 := by
  simp [moserNonlinearIntegralRHS_def]

/-- For $T \ge 0$, `moserNonlinearIntegralRHS T` is nonnegative. -/
theorem moserNonlinearIntegralRHS_nonneg {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ moserNonlinearIntegralRHS T :=
  intervalIntegral.integral_nonneg hT fun t _ ↦ primarySignalSq_nonneg t

private lemma continuousAt_moserNonlinearIntegralLHS_of_pos {μ : ℝ → ℝ} (hμ : Continuous μ)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ContinuousAt (moserNonlinearIntegralLHS μ) y₀ := by
  have hcont_fn : Continuous
      (Function.uncurry fun u t : ℝ ↦ primarySignalSq t * Real.exp (-(2 / Real.exp u) * t)) :=
    (continuous_primarySignalSq.comp continuous_snd).mul
      (Real.continuous_exp.comp
        ((continuous_const.div (Real.continuous_exp.comp continuous_fst)
          fun p ↦ (Real.exp_pos p.1).ne').neg.mul continuous_snd))
  have hcont_exp : Continuous fun u : ℝ ↦
      ∫ t in (0 : ℝ)..(μ (Real.exp u)), primarySignalSq t * Real.exp (-(2 / Real.exp u) * t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hcont_fn
      (hμ.comp Real.continuous_exp)
  have hcont_pos : ContinuousAt
      (fun y : ℝ ↦ ∫ t in (0 : ℝ)..(μ y), primarySignalSq t * Real.exp (-(2 / y) * t)) y₀ := by
    have hcomp : ContinuousAt
        ((fun u : ℝ ↦ ∫ t in (0 : ℝ)..(μ (Real.exp u)),
          primarySignalSq t * Real.exp (-(2 / Real.exp u) * t)) ∘ Real.log) y₀ :=
      hcont_exp.continuousAt.comp (Real.continuousAt_log hy₀.ne')
    refine hcomp.congr ?_
    filter_upwards [eventually_gt_nhds hy₀] with y hy
    simp [Function.comp_apply, Real.exp_log hy]
  refine hcont_pos.congr ?_
  filter_upwards [eventually_gt_nhds hy₀] with y hy
  exact (moserNonlinearIntegralLHS_of_pos hy).symm

private lemma continuousWithinAt_moserNonlinearIntegralLHS_zero {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hμ0 : μ 0 = 0) (hμ_nonneg : ∀ y ≥ 0, 0 ≤ μ y) :
    ContinuousWithinAt (moserNonlinearIntegralLHS μ) (Set.Ici 0) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_primarySignalSq.continuousOn
  set C : ℝ := max M 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hμ_cont : ContinuousAt μ 0 := hμ.continuousAt
  rw [Metric.continuousAt_iff] at hμ_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := hμ_cont (min 1 (ε / (2 * C))) (lt_min zero_lt_one (by positivity))
  refine ⟨δ, hδ_pos, fun y hy_mem hy_dist ↦ ?_⟩
  rw [moserNonlinearIntegralLHS_of_nonpos le_rfl, Real.dist_eq, sub_zero]
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hy_mem) with rfl | hy_pos
  · simp [hε]
  · rw [moserNonlinearIntegralLHS_of_pos hy_pos]
    have hμy_nonneg : 0 ≤ μ y := hμ_nonneg y hy_pos.le
    have hμy_lt : |μ y| < min 1 (ε / (2 * C)) := by
      simpa [Real.dist_eq, hμ0] using hδ hy_dist
    have hμy_le_one : μ y ≤ 1 := by
      rw [abs_of_nonneg hμy_nonneg] at hμy_lt
      exact (lt_of_lt_of_le hμy_lt (min_le_left _ _)).le
    have hμy_lt_eps : μ y < ε / (2 * C) := by
      rw [abs_of_nonneg hμy_nonneg] at hμy_lt
      exact lt_of_lt_of_le hμy_lt (min_le_right _ _)
    have hbound : ‖∫ t in (0 : ℝ)..(μ y), primarySignalSq t * Real.exp (-(2 / y) * t)‖ ≤
        C * |μ y - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Set.uIoc_of_le hμy_nonneg] at ht
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hμy_le_one⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (primarySignalSq_nonneg t),
        abs_of_pos (Real.exp_pos _)]
      have h_exp_le : Real.exp (-(2 / y) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity)) ht.1.le)
      calc
        primarySignalSq t * Real.exp (-(2 / y) * t) ≤ primarySignalSq t * 1 :=
          mul_le_mul_of_nonneg_left h_exp_le (primarySignalSq_nonneg t)
        _ = ‖primarySignalSq t‖ := by
          rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (primarySignalSq_nonneg t)]
        _ ≤ M := hM t ht_Icc
        _ ≤ C := le_max_left M 1
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hμy_nonneg] at hbound
    calc
      |∫ t in (0 : ℝ)..(μ y), primarySignalSq t * Real.exp (-(2 / y) * t)| ≤ C * μ y := hbound
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hμy_lt_eps.le hC_pos.le
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ < ε := half_lt_self hε

/-- **Existence of solutions to Moser's nonlinear integral equation**: for any continuous
admissible upper-limit function $\mu : \mathbb{R} \to \mathbb{R}$ with $\mu(0) = 0$ and
$\mu(y) \ge 0$ for $y \ge 0$, if $T \ge 0$ and $y_1 > 0$ satisfies
$\int_0^T Z^2(t)\,\mathrm{d}t \le \int_0^{\mu(y_1)} Z^2(t) e^{-2t/y_1}\,\mathrm{d}t$, then there
exists $y \in [0, y_1]$ solving
$$\int_0^{\mu(y)} Z^2(t) e^{-2t/y}\,\mathrm{d}t = \int_0^T Z^2(t)\,\mathrm{d}t.$$ -/
theorem exists_moser_nonlinear_integral_solution {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hμ0 : μ 0 = 0) (hμ_nonneg : ∀ y ≥ 0, 0 ≤ μ y) {T y₁ : ℝ} (hT : 0 ≤ T) (hy₁ : 0 < y₁)
    (hdom : moserNonlinearIntegralRHS T ≤ moserNonlinearIntegralLHS μ y₁) :
    ∃ y ∈ Set.Icc (0 : ℝ) y₁, moserNonlinearIntegralLHS μ y = moserNonlinearIntegralRHS T := by
  have hcontOn : ContinuousOn (moserNonlinearIntegralLHS μ) (Set.Icc (0 : ℝ) y₁) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · exact (continuousWithinAt_moserNonlinearIntegralLHS_zero hμ hμ0 hμ_nonneg).mono
        Set.Icc_subset_Ici_self
    · exact (continuousAt_moserNonlinearIntegralLHS_of_pos hμ hy_pos).continuousWithinAt
  have hmem : moserNonlinearIntegralRHS T ∈
      Set.Icc (moserNonlinearIntegralLHS μ 0) (moserNonlinearIntegralLHS μ y₁) := by
    rw [moserNonlinearIntegralLHS_of_nonpos le_rfl]
    exact ⟨moserNonlinearIntegralRHS_nonneg hT, hdom⟩
  exact intermediate_value_Icc hy₁.le hcontOn hmem

/-! ### 2. Jacob's ladder predicate and reverse iterations -/

/-- A function $\varphi_1 : \mathbb{R} \to \mathbb{R}$ is a **Jacob's ladder** on $[T_*, \infty)$
($T_* \ge 1$) if it is continuously differentiable on $[T_*, \infty)$ with derivative
$\tilde{Z}^2(t) = \varphi_1'(t)$, strictly increasing on $[T_*, \infty)$, tends to $+\infty$ as
$t \to +\infty$, and satisfies the lag inequality $\varphi_1(t) < t$ for all $t \ge T_*$. -/
def IsJacobsLadder (φ₁ : ℝ → ℝ) (T₀ : ℝ) : Prop :=
  1 ≤ T₀ ∧
    (∀ t ≥ T₀, HasDerivAt φ₁ (deriv φ₁ t) t) ∧
    ContinuousOn (deriv φ₁) (Set.Ici T₀) ∧
    StrictMonoOn φ₁ (Set.Ici T₀) ∧
    Tendsto φ₁ atTop atTop ∧
    (∀ t ≥ T₀, φ₁ t < t)

/-- Definitional unfolding of `IsJacobsLadder`. -/
theorem isJacobsLadder_def (φ₁ : ℝ → ℝ) (T₀ : ℝ) :
    IsJacobsLadder φ₁ T₀ ↔
      1 ≤ T₀ ∧
        (∀ t ≥ T₀, HasDerivAt φ₁ (deriv φ₁ t) t) ∧
        ContinuousOn (deriv φ₁) (Set.Ici T₀) ∧
        StrictMonoOn φ₁ (Set.Ici T₀) ∧
        Tendsto φ₁ atTop atTop ∧
        (∀ t ≥ T₀, φ₁ t < t) :=
  Iff.rfl

namespace IsJacobsLadder

variable {φ₁ : ℝ → ℝ} {T₀ : ℝ}

/-- Lower bound $1 \le T_*$ on the base threshold of a Jacob's ladder. -/
theorem one_le_base (hφ : IsJacobsLadder φ₁ T₀) : 1 ≤ T₀ := hφ.1

/-- Differentiability of a Jacob's ladder on $[T_*, \infty)$ with derivative
`rescaledSquaredSignal φ₁ t`. -/
theorem hasDerivAt (hφ : IsJacobsLadder φ₁ T₀) {t : ℝ} (ht : T₀ ≤ t) :
    HasDerivAt φ₁ (rescaledSquaredSignal φ₁ t) t :=
  hφ.2.1 t ht

/-- Continuity of a Jacob's ladder on $[T_*, \infty)$. -/
theorem continuousOn (hφ : IsJacobsLadder φ₁ T₀) : ContinuousOn φ₁ (Set.Ici T₀) :=
  fun _ ht ↦ (hφ.hasDerivAt ht).continuousAt.continuousWithinAt

/-- Continuity of the rescaled squared signal $\tilde{Z}^2(t) = \varphi_1'(t)$ on
$[T_*, \infty)$. -/
theorem continuousOn_rescaledSquaredSignal (hφ : IsJacobsLadder φ₁ T₀) :
    ContinuousOn (rescaledSquaredSignal φ₁) (Set.Ici T₀) :=
  hφ.2.2.1

/-- Strict monotonicity of a Jacob's ladder on $[T_*, \infty)$. -/
theorem strictMonoOn (hφ : IsJacobsLadder φ₁ T₀) : StrictMonoOn φ₁ (Set.Ici T₀) :=
  hφ.2.2.2.1

/-- Injectivity of a Jacob's ladder on $[T_*, \infty)$. -/
theorem injOn (hφ : IsJacobsLadder φ₁ T₀) : Set.InjOn φ₁ (Set.Ici T₀) :=
  hφ.strictMonoOn.injOn

/-- Divergence $\lim_{t \to \infty} \varphi_1(t) = +\infty$. -/
theorem tendsto_atTop (hφ : IsJacobsLadder φ₁ T₀) : Tendsto φ₁ atTop atTop :=
  hφ.2.2.2.2.1

/-- Lag inequality $\varphi_1(t) < t$ for all $t \ge T_*$. -/
theorem lt_self (hφ : IsJacobsLadder φ₁ T₀) {t : ℝ} (ht : T₀ ≤ t) : φ₁ t < t :=
  hφ.2.2.2.2.2 t ht

/-- Nonnegativity of $\tilde{Z}^2(t) = \varphi_1'(t) \ge 0$ for $t \ge T_*$. -/
theorem rescaledSquaredSignal_nonneg (hφ : IsJacobsLadder φ₁ T₀) {t : ℝ} (ht : T₀ ≤ t) :
    0 ≤ rescaledSquaredSignal φ₁ t := by
  have hslope := (hφ.hasDerivAt ht).tendsto_slope_zero_right
  refine ge_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_pos : 0 < h := Set.mem_Ioi.mp hh
  have hle : φ₁ t ≤ φ₁ (t + h) :=
    hφ.strictMonoOn.monotoneOn ht (Set.mem_Ici.mpr (by linarith)) (by linarith)
  exact smul_nonneg (inv_nonneg.mpr hh_pos.le) (sub_nonneg.mpr hle)

/-- The image of $[T_*, \infty)$ under $\varphi_1$ is $[\varphi_1(T_*), \infty)$. -/
theorem image_Ici_eq (hφ : IsJacobsLadder φ₁ T₀) :
    φ₁ '' Set.Ici T₀ = Set.Ici (φ₁ T₀) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact hφ.strictMonoOn.monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht
  · exact intermediate_value_Ici hφ.continuousOn hφ.tendsto_atTop

/-- Every point $X \ge T_*$ lies in the image $\varphi_1([T_*, \infty))$. -/
theorem mem_image_Ici (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) :
    X ∈ φ₁ '' Set.Ici T₀ := by
  rw [hφ.image_Ici_eq]
  exact Set.mem_Ici.mpr ((hφ.lt_self le_rfl).le.trans hX)

end IsJacobsLadder

section ReverseIteration

variable {φ₁ : ℝ → ℝ} {T₀ : ℝ}

/-- Single-step right inverse $\overset{1}{\wideparen{X}}$ of $\varphi_1$ on $[T_*, \infty)$,
returning the unique $Y \ge T_*$ with $\varphi_1(Y) = X$ whenever $X \ge T_*$. -/
noncomputable def revStep (φ₁ : ℝ → ℝ) (T₀ X : ℝ) : ℝ :=
  Function.invFunOn φ₁ (Set.Ici T₀) X

/-- Definitional unfolding of `revStep`. -/
theorem revStep_def (φ₁ : ℝ → ℝ) (T₀ X : ℝ) :
    revStep φ₁ T₀ X = Function.invFunOn φ₁ (Set.Ici T₀) X := rfl

/-- The $k$-fold reverse iterate $\overset{k}{\wideparen{X}}$ of $X$ under $\varphi_1$, defined by
$\overset{0}{\wideparen{X}} = X$ and $\varphi_1(\overset{k}{\wideparen{X}}) =
\overset{k-1}{\wideparen{X}}$ for $k \ge 1$. -/
noncomputable def revIter (φ₁ : ℝ → ℝ) (T₀ : ℝ) (k : ℕ) (X : ℝ) : ℝ :=
  (revStep φ₁ T₀)^[k] X

/-- Definitional unfolding of `revIter`. -/
theorem revIter_def (φ₁ : ℝ → ℝ) (T₀ : ℝ) (k : ℕ) (X : ℝ) :
    revIter φ₁ T₀ k X = (revStep φ₁ T₀)^[k] X := rfl

/-- Zero-fold reverse iteration is the identity: $\overset{0}{\wideparen{X}} = X$. -/
@[simp, grind =]
theorem revIter_zero (φ₁ : ℝ → ℝ) (T₀ X : ℝ) : revIter φ₁ T₀ 0 X = X := rfl

/-- Step recurrence for reverse iteration:
$\overset{k+1}{\wideparen{X}} = \overset{1}{\wideparen{\overset{k}{\wideparen{X}}}}$. -/
@[simp, grind =]
theorem revIter_succ (φ₁ : ℝ → ℝ) (T₀ : ℝ) (k : ℕ) (X : ℝ) :
    revIter φ₁ T₀ (k + 1) X = revStep φ₁ T₀ (revIter φ₁ T₀ k X) :=
  Function.iterate_succ_apply' (revStep φ₁ T₀) k X

/-- One-fold reverse iteration equals `revStep`. -/
theorem revIter_one (φ₁ : ℝ → ℝ) (T₀ X : ℝ) :
    revIter φ₁ T₀ 1 X = revStep φ₁ T₀ X := rfl

/-- For $X \ge T_*$, `revStep φ₁ T₀ X` lies in $[T_*, \infty)$. -/
theorem mem_Ici_revStep (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) :
    T₀ ≤ revStep φ₁ T₀ X :=
  Function.invFunOn_mem (hφ.mem_image_Ici hX)

/-- Right-inverse identity $\varphi_1(\overset{1}{\wideparen{X}}) = X$ for $X \ge T_*$. -/
theorem apply_revStep (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) :
    φ₁ (revStep φ₁ T₀ X) = X :=
  Function.invFunOn_eq (hφ.mem_image_Ici hX)

/-- Left-inverse identity $\overset{1}{\wideparen{\varphi_1(t)}} = t$ for $t \ge T_*$. -/
theorem revStep_apply (hφ : IsJacobsLadder φ₁ T₀) {t : ℝ} (ht : T₀ ≤ t) :
    revStep φ₁ T₀ (φ₁ t) = t :=
  hφ.injOn.leftInvOn_invFunOn ht

/-- Strict increase in one reverse step: $X < \overset{1}{\wideparen{X}}$ for $X \ge T_*$. -/
theorem self_lt_revStep (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) :
    X < revStep φ₁ T₀ X := by
  have hY : T₀ ≤ revStep φ₁ T₀ X := mem_Ici_revStep hφ hX
  calc
    X = φ₁ (revStep φ₁ T₀ X) := (apply_revStep hφ hX).symm
    _ < revStep φ₁ T₀ X := hφ.lt_self hY

/-- Every reverse iterate $\overset{k}{\wideparen{X}}$ lies in $[T_*, \infty)$ when $X \ge T_*$. -/
theorem mem_Ici_revIter (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) (k : ℕ) :
    T₀ ≤ revIter φ₁ T₀ k X := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [revIter_succ]
    exact mem_Ici_revStep hφ ih

/-- Defining recurrence $\varphi_1(\overset{k+1}{\wideparen{X}}) = \overset{k}{\wideparen{X}}$
(Equation `(3.2)` in `arXiv:1412.2941v1`). -/
theorem apply_revIter (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) (k : ℕ) :
    φ₁ (revIter φ₁ T₀ (k + 1) X) = revIter φ₁ T₀ k X := by
  rw [revIter_succ]
  exact apply_revStep hφ (mem_Ici_revIter hφ hX k)

/-- Forward iterates act as left shifts on reverse iterates:
$\varphi_1^r(\overset{k}{\wideparen{X}}) = \overset{k-r}{\wideparen{X}}$ for $r \le k$. -/
theorem iterate_apply_revIter (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) {r k : ℕ}
    (hrk : r ≤ k) :
    φ₁^[r] (revIter φ₁ T₀ k X) = revIter φ₁ T₀ (k - r) X := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [Function.iterate_succ_apply, apply_revIter hφ hX k', ih (Nat.succ_le_succ_iff.mp hrk),
      Nat.succ_sub_succ]

/-- In particular, $\varphi_1^k(\overset{k}{\wideparen{X}}) = X$ for all $k \in \mathbb{N}$ and
$X \ge T_*$. -/
theorem iterate_apply_revIter_self (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) (k : ℕ) :
    φ₁^[k] (revIter φ₁ T₀ k X) = X := by
  simpa using iterate_apply_revIter hφ hX (le_refl k)

/-- Conversely, $\overset{k}{\wideparen{\varphi_1^k(t)}} = t$ whenever $\varphi_1^r(t) \ge T_*$
for all $r \le k$. -/
theorem revIter_iterate_apply (hφ : IsJacobsLadder φ₁ T₀) {t : ℝ} (k : ℕ)
    (hall : ∀ r ≤ k, T₀ ≤ φ₁^[r] t) :
    revIter φ₁ T₀ k (φ₁^[k] t) = t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [revIter_def, Function.iterate_succ_apply, Function.iterate_succ_apply',
      revStep_apply hφ (hall k (Nat.le_succ k)), ← revIter_def]
    exact ih fun r hr ↦ hall r (Nat.le_succ_of_le hr)

/-- Strict monotonicity of the reverse-iteration tower
$\overset{k}{\wideparen{X}} < \overset{k+1}{\wideparen{X}}$
(Equations `(3.1)` and `(3.3)` in `arXiv:1412.2941v1`). -/
theorem revIter_lt_revIter_succ (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) (k : ℕ) :
    revIter φ₁ T₀ k X < revIter φ₁ T₀ (k + 1) X := by
  rw [revIter_succ]
  exact self_lt_revStep hφ (mem_Ici_revIter hφ hX k)

/-- Strict monotonicity of $k \mapsto \overset{k}{\wideparen{X}}$ for fixed $X \ge T_*$. -/
theorem revIter_strictMono_step (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) :
    StrictMono fun k : ℕ ↦ revIter φ₁ T₀ k X :=
  strictMono_nat_of_lt_succ fun k ↦ revIter_lt_revIter_succ hφ hX k

/-- In particular, $X \le \overset{k}{\wideparen{X}}$ for all $k \in \mathbb{N}$ and $X \ge T_*$. -/
theorem self_le_revIter (hφ : IsJacobsLadder φ₁ T₀) {X : ℝ} (hX : T₀ ≤ X) (k : ℕ) :
    X ≤ revIter φ₁ T₀ k X :=
  (revIter_strictMono_step hφ hX).monotone (Nat.zero_le k)

/-- Monotonicity of $X \mapsto \overset{k}{\wideparen{X}}$ on $[T_*, \infty)$. -/
theorem revIter_le_of_le (hφ : IsJacobsLadder φ₁ T₀) {X Y : ℝ} (hX : T₀ ≤ X) (hXY : X ≤ Y)
    (k : ℕ) :
    revIter φ₁ T₀ k X ≤ revIter φ₁ T₀ k Y := by
  rcases eq_or_lt_of_le hXY with rfl | hlt
  · exact le_rfl
  · induction k with
    | zero => exact hlt.le
    | succ k _ =>
      rw [revIter_succ, revIter_succ]
      by_contra! hgt
      have hX_mem : T₀ ≤ revIter φ₁ T₀ (k + 1) X := mem_Ici_revIter hφ hX (k + 1)
      have hY_mem : T₀ ≤ revIter φ₁ T₀ (k + 1) Y :=
        mem_Ici_revIter hφ (hX.trans hlt.le) (k + 1)
      rw [← revIter_succ, ← revIter_succ] at hgt
      have hphi_lt : φ₁ (revIter φ₁ T₀ (k + 1) Y) < φ₁ (revIter φ₁ T₀ (k + 1) X) :=
        hφ.strictMonoOn hY_mem hX_mem hgt
      rw [apply_revIter hφ (hX.trans hlt.le) k, apply_revIter hφ hX k] at hphi_lt
      linarith

/-- Strict monotonicity of $X \mapsto \overset{k}{\wideparen{X}}$ on $[T_*, \infty)$. -/
theorem revIter_lt_of_lt (hφ : IsJacobsLadder φ₁ T₀) {X Y : ℝ} (hX : T₀ ≤ X) (hXY : X < Y)
    (k : ℕ) :
    revIter φ₁ T₀ k X < revIter φ₁ T₀ k Y := by
  induction k with
  | zero => exact hXY
  | succ k _ =>
    rw [revIter_succ, revIter_succ]
    by_contra! hge
    have hX_mem : T₀ ≤ revIter φ₁ T₀ (k + 1) X := mem_Ici_revIter hφ hX (k + 1)
    have hY_mem : T₀ ≤ revIter φ₁ T₀ (k + 1) Y :=
      mem_Ici_revIter hφ (hX.trans hXY.le) (k + 1)
    rw [← revIter_succ, ← revIter_succ] at hge
    have hphi_le : φ₁ (revIter φ₁ T₀ (k + 1) Y) ≤ φ₁ (revIter φ₁ T₀ (k + 1) X) :=
      hφ.strictMonoOn.monotoneOn hY_mem hX_mem hge
    rw [apply_revIter hφ (hX.trans hXY.le) k, apply_revIter hφ hX k] at hphi_le
    linarith

/-- Forward-iterate interval mapping property (Equations `(2.3)` and `(2.4)` in
`arXiv:1412.2941v1`): if $t \in [\overset{k}{T}, \overset{k}{\wideparen{T+g}}]$, then for every
$r \le k$, $\varphi_1^r(t) \in [\overset{k-r}{T}, \overset{k-r}{\wideparen{T+g}}]$. -/
theorem iterate_mem_Icc_of_mem_Icc_revIter (hφ : IsJacobsLadder φ₁ T₀) {T g t : ℝ}
    (hT : T₀ ≤ T) (hg : 0 ≤ g) {k r : ℕ}
    (ht : t ∈ Set.Icc (revIter φ₁ T₀ k T) (revIter φ₁ T₀ k (T + g))) (hrk : r ≤ k) :
    φ₁^[r] t ∈ Set.Icc (revIter φ₁ T₀ (k - r) T) (revIter φ₁ T₀ (k - r) (T + g)) := by
  have hTg : T₀ ≤ T + g := by linarith
  have h_mono : ∀ m : ℕ, m ≤ k →
      φ₁^[m] t ∈ Set.Icc (revIter φ₁ T₀ (k - m) T) (revIter φ₁ T₀ (k - m) (T + g)) := by
    intro m hmk
    induction m with
    | zero => simpa using ht
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hmk)
      have h_km : k - m = (k - (m + 1)) + 1 := by omega
      have h_lo_mem : T₀ ≤ revIter φ₁ T₀ (k - m) T := mem_Ici_revIter hφ hT (k - m)
      have h_t_mem : T₀ ≤ φ₁^[m] t := h_lo_mem.trans hprev.1
      have h_hi_mem : T₀ ≤ revIter φ₁ T₀ (k - m) (T + g) := mem_Ici_revIter hφ hTg (k - m)
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · have hle := hφ.strictMonoOn.monotoneOn h_lo_mem h_t_mem hprev.1
        rw [h_km, apply_revIter hφ hT (k - (m + 1))] at hle
        exact hle
      · have hle := hφ.strictMonoOn.monotoneOn h_t_mem h_hi_mem hprev.2
        rw [h_km, apply_revIter hφ hTg (k - (m + 1))] at hle
        exact hle
  exact h_mono r hrk

/-- Strict precedence of consecutive reverse-iterated segments
$[\overset{r}{T}, \overset{r}{\wideparen{T+g}}] \prec
[\overset{r+1}{T}, \overset{r+1}{\wideparen{T+g}}]$ whenever $0 \le g$ and
$T + g < \overset{1}{T}$ (Equation `(2.7)` in `arXiv:1412.2941v1`). -/
theorem revIter_segment_precedes (hφ : IsJacobsLadder φ₁ T₀) {T g : ℝ}
    (hT : T₀ ≤ T) (hg : 0 ≤ g) (hgap : T + g < revIter φ₁ T₀ 1 T) (r : ℕ) :
    revIter φ₁ T₀ r (T + g) < revIter φ₁ T₀ (r + 1) T := by
  have h1 : revIter φ₁ T₀ (r + 1) T = revIter φ₁ T₀ r (revIter φ₁ T₀ 1 T) := by
    rw [revIter_def, Function.iterate_succ_apply, ← revIter_def, revIter_one]
  rw [h1]
  exact revIter_lt_of_lt hφ (by linarith) hgap r

/-- The disconnected union of reverse-iterated segments
$\Delta(T, k, g) = \bigcup_{r=0}^k [\overset{r}{T}, \overset{r}{\wideparen{T+g}}]$
(Equation `(2.9)` in `arXiv:1412.2941v1`). -/
noncomputable def disjointSegmentUnion (φ₁ : ℝ → ℝ) (T₀ T g : ℝ) (k : ℕ) : Set ℝ :=
  ⋃ r ∈ Finset.range (k + 1), Set.Icc (revIter φ₁ T₀ r T) (revIter φ₁ T₀ r (T + g))

/-- Definitional unfolding of `disjointSegmentUnion`. -/
theorem disjointSegmentUnion_def (φ₁ : ℝ → ℝ) (T₀ T g : ℝ) (k : ℕ) :
    disjointSegmentUnion φ₁ T₀ T g k =
      ⋃ r ∈ Finset.range (k + 1), Set.Icc (revIter φ₁ T₀ r T) (revIter φ₁ T₀ r (T + g)) :=
  rfl

/-- Pairwise disjointness of the $k + 1$ component segments of $\Delta(T, k, g)$ whenever
$0 \le g$ and $T + g < \overset{1}{T}$. -/
theorem pairwiseDisjoint_disjointSegmentUnion (hφ : IsJacobsLadder φ₁ T₀) {T g : ℝ}
    (hT : T₀ ≤ T) (hg : 0 ≤ g) (hgap : T + g < revIter φ₁ T₀ 1 T) :
    Pairwise fun i j : ℕ ↦
      Disjoint (Set.Icc (revIter φ₁ T₀ i T) (revIter φ₁ T₀ i (T + g)))
        (Set.Icc (revIter φ₁ T₀ j T) (revIter φ₁ T₀ j (T + g))) := by
  have hstep : ∀ a b : ℕ, a < b →
      revIter φ₁ T₀ a (T + g) < revIter φ₁ T₀ b T := by
    intro a b hab
    have h1 := revIter_segment_precedes hφ hT hg hgap a
    have h2 : revIter φ₁ T₀ (a + 1) T ≤ revIter φ₁ T₀ b T :=
      (revIter_strictMono_step hφ hT).monotone (Nat.succ_le_of_lt hab)
    exact lt_of_lt_of_le h1 h2
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hxi.2, hxj.1, hstep i j hlt]
  · linarith [hxj.2, hxi.1, hstep j i hgt]

end ReverseIteration

end Papers.arxiv_1412_2941
