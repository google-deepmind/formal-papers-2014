module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanial Burch, Marta D'Elia, R. B.
   Lehoucq, "The exit-time problem for a Markov jump process", arXiv:1411.1817 (v1),
   https://arxiv.org/abs/1411.1817, DOI: https://doi.org/10.1140/epjst/e2014-02331-7. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1411_1817.VariationalAnalysis.BilinearForm
public import Papers.arxiv_1411_1817.VariationalAnalysis.Sobolev
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Semigroups.Generation.Form

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

/-!
# Variational Formulation, Lax–Milgram Well-Posedness, Minimization, and Exit-Time Moments

This module formalizes Section 9 ("Analysis and approximation of nonlocal diffusion equation") of
Nathanial Burch, Marta D'Elia, and R. B. Lehoucq, *The exit-time problem for a Markov jump process*
(`arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under standard Lean axioms,
building on `VariationalAnalysis.Basic`, `VariationalAnalysis.Sobolev`,
`VariationalAnalysis.BilinearForm`, `Kolmogorov`, and `ExitTime`.

## Main declarations

* **Right-hand side functional, Lax–Milgram well-posedness, and energy bound**:
  `nonlocalRhsFunctional`, `nonlocalRhsFunctional_apply`, `norm_nonlocalRhsFunctional_le`,
  `existsUnique_variationalSolution`, `variationalSolution`, `variationalSolution_apply`,
  `isCoercive_flip`, `existsUnique_variationalSolution_forwardOp_eq`,
  `existsUnique_variationalSolution_backwardOp_eq`, `inner_variationalSolution_neg_rhs_le`,
  `inner_variationalSolution_rhs_le`, and `variationalSolution_norm_sq_le`.
* **Variational minimization and Euler–Lagrange equivalence**:
  `nonlocalQuadraticEnergy`, `nonlocalQuadraticEnergy_def`, `nonlocalQuadraticEnergy_apply`,
  `nonlocalQuadraticEnergy_sub_eq`, `isMinOn_nonlocalQuadraticEnergy_iff_variational`,
  `existsUnique_globalMinimizer_nonlocalQuadraticEnergy`, and `isMinOn_nonlocalBilinForm_iff`.
* **Rayleigh-quotient coercivity, finite exit-time moments, and variational moment hierarchy**:
  `rayleighQuotient`, `coercivityConstant`, `isCoercive_iff_pos_coercivityConstant`,
  `coercivityConstant_mul_sq_le`, `exponential_decay_L2_of_coercive`,
  `exponential_decay_L1_of_coercive`, `integrableOn_moment_L1_of_coercive`,
  `ae_integrableOn_exitMoment_of_coercive`, `variationalMomentHierarchy`,
  `existsUnique_variationalMomentHierarchy`, and `variationalMoment_eq_of_backwardKolmogorovOp`.
* **Parabolic semigroup from `IsCoercive B`**:
  `denseRange_nonlocalEnergySpaceToLpOmega_of_degree_bound`,
  `denseRange_nonlocalEnergySpaceToLpOmega_of_bound`, `nonlocalParabolicSemigroup`,
  `nonlocalParabolicSemigroup_hasDerivWithinAt_norm_sq`,
  `nonlocalParabolicSemigroup_exponential_decay_L2`,
  `nonlocalParabolicSemigroup_exponential_decay_L1`,
  `nonlocalParabolicSemigroup_integrableOn_moment_L1`, and
  `nonlocalParabolicSemigroup_ae_integrableOn_exitMoment`.
* **Concrete coercive benchmark witness and Section 9 formalization counterexamples**: formalized
  in `VariationalAnalysis.ContinuumWitness` (`benchVarOmega`, `benchVarOmegaI`, `benchVarBilinForm`,
  `benchVarU`, `benchVarBilinForm_symm`, `benchVarBilinForm_coercive`,
  `benchVarCoercivityConstant_eq`, `exists_witness_variationalAnalysis_real`, and
  `not_section9_raw_displays_sound`).

## Source correspondence

* Section 9, variational problem Eqs. (19)–(20) and energy bound:
  `nonlocalRhsFunctional`, `existsUnique_variationalSolution`,
  `existsUnique_variationalSolution_forwardOp_eq`,
  `existsUnique_variationalSolution_backwardOp_eq`, `inner_variationalSolution_neg_rhs_le`,
  `inner_variationalSolution_rhs_le`, `variationalSolution_norm_sq_le`.
* Section 9, quadratic energy minimization for symmetric kernels $\gamma(x,y) = \gamma(y,x)$:
  `nonlocalQuadraticEnergy`, `isMinOn_nonlocalQuadraticEnergy_iff_variational`,
  `existsUnique_globalMinimizer_nonlocalQuadraticEnergy`, `isMinOn_nonlocalBilinForm_iff`.
* Section 9, coercivity Rayleigh quotient $\sigma$, parabolic semigroup generation, finiteness of
  exit-time moments, and weak moment hierarchy: `rayleighQuotient`, `coercivityConstant`,
  `isCoercive_iff_pos_coercivityConstant`, `nonlocalParabolicSemigroup`,
  `nonlocalParabolicSemigroup_exponential_decay_L2`,
  `nonlocalParabolicSemigroup_integrableOn_moment_L1`,
  `nonlocalParabolicSemigroup_ae_integrableOn_exitMoment`, `exponential_decay_L2_of_coercive`,
  `integrableOn_moment_L1_of_coercive`, `ae_integrableOn_exitMoment_of_coercive`,
  `existsUnique_variationalMomentHierarchy`.
* Section 9, fractional Sobolev identification: re-exported from `VariationalAnalysis.Sobolev`.

## Formalization notes

* Section 9 of `rblehou-bcmg14-paper.tex` (`arXiv:1411.1817v1`)
  contains four display typos: line 526 (Eq. (20)) writes $a(u, v) = \int_\Omega u\,b\,dx$
  instead of $a(u, v) = -\int_\Omega v\,b\,dx$ (missing the integration-by-parts minus sign for
  $\mathcal{A}^\ast u = b$ and writing $u\,b$ instead of $v\,b$); line 530 omits the inner-product
  factor $\cdot\,\boldsymbol{\alpha}(x, y)$ in the expanded drift integral; line 542 writes
  $\frac{1}{2}a(u, v) - \int_\Omega u\,b\,dx$ instead of the quadratic functional
  $\frac{1}{2}a(v, v) - \ell(v)$ over $v \in V$; and line 548 (unnumbered display) writes
  $(u, v)_V$ instead of $(v, v)_V$ (over $v \in V \setminus \{0\}$) in the Rayleigh denominator.
  Refuted on nonzero elements in `not_section9_raw_displays_sound` and documented in `README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.Filter _root_.MeasureTheory Set PDE TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Topology

/-! ### Part 1: Right-hand side functional, Lax–Milgram well-posedness, and energy bound -/

section LaxMilgramAndEnergy

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous linear functional $\ell_b(v) = \int_\Omega v(x) b(x)\,d\mu(x)$ on
`NonlocalEnergySpace Ω Ω_I μ α` induced by $b \in L^2(\Omega)$. -/
def nonlocalRhsFunctional {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (b : Lp ℝ 2 (μ.restrict Ω)) :
    StrongDual ℝ (NonlocalEnergySpace Ω Ω_I μ α) :=
  LinearMap.mkContinuous
    { toFun := fun q ↦
        ∫ x in Ω, (nonlocalEnergySpaceToLpOmega hS_pos hS_lt q : X → ℝ) x * b x ∂μ
      map_add' := fun q₁ q₂ ↦ by
        have h1 := (Lp.memLp (nonlocalEnergySpaceToLpOmega hS_pos hS_lt q₁)).integrable_mul
          (Lp.memLp b)
        have h2 := (Lp.memLp (nonlocalEnergySpaceToLpOmega hS_pos hS_lt q₂)).integrable_mul
          (Lp.memLp b)
        have hq : (nonlocalEnergySpaceToLpOmega hS_pos hS_lt (q₁ + q₂) : X → ℝ) =ᵐ[μ.restrict Ω]
            fun x ↦ nonlocalEnergySpaceToLpOmega hS_pos hS_lt q₁ x +
              nonlocalEnergySpaceToLpOmega hS_pos hS_lt q₂ x := by
          rw [map_add]; exact Lp.coeFn_add _ _
        have heq : (fun x ↦ (nonlocalEnergySpaceToLpOmega hS_pos hS_lt (q₁ + q₂) : X → ℝ) x *
              b x) =ᵐ[μ.restrict Ω]
            fun x ↦ nonlocalEnergySpaceToLpOmega hS_pos hS_lt q₁ x * b x +
              nonlocalEnergySpaceToLpOmega hS_pos hS_lt q₂ x * b x := by
          filter_upwards [hq] with x hx; rw [hx, add_mul]
        rw [integral_congr_ae heq]
        simpa [Pi.mul_apply] using integral_add h1 h2
      map_smul' := fun c q ↦ by
        have hq : (nonlocalEnergySpaceToLpOmega hS_pos hS_lt (c • q) : X → ℝ) =ᵐ[μ.restrict Ω]
            fun x ↦ c * nonlocalEnergySpaceToLpOmega hS_pos hS_lt q x := by
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul c (nonlocalEnergySpaceToLpOmega hS_pos hS_lt q)]
            with x hx
          simpa [smul_eq_mul] using hx
        have heq : (fun x ↦ (nonlocalEnergySpaceToLpOmega hS_pos hS_lt (c • q) : X → ℝ) x *
              b x) =ᵐ[μ.restrict Ω]
            fun x ↦ c * (nonlocalEnergySpaceToLpOmega hS_pos hS_lt q x * b x) := by
          filter_upwards [hq] with x hx; rw [hx, mul_assoc]
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [integral_congr_ae heq, integral_const_mul] }
    ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖b‖)
    (fun q ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let u := nonlocalEnergySpaceToLpOmega hS_pos hS_lt q
      calc ‖∫ x in Ω, u x * b x ∂μ‖
          ≤ ∫ x in Ω, ‖u x‖ * ‖b x‖ ∂μ := by
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ norm_mul _ _)
        _ ≤ (eLpNorm (u : X → ℝ) 2 (μ.restrict Ω)).toReal *
              (eLpNorm (b : X → ℝ) 2 (μ.restrict Ω)).toReal :=
            integral_norm_mul_le_norm_Lp (Lp.memLp u) (Lp.memLp b)
        _ = ‖u‖ * ‖b‖ := by simp only [Lp.norm_def]
        _ ≤ ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖q‖) * ‖b‖ := by
            gcongr; exact norm_nonlocalEnergySpaceToLpOmega_le hS_pos hS_lt q
        _ = (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖b‖ * ‖q‖ := by ring)

/-- Evaluation formula for `nonlocalRhsFunctional`. -/
@[simp, grind =]
theorem nonlocalRhsFunctional_apply {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤) (b : Lp ℝ 2 (μ.restrict Ω))
    (q : NonlocalEnergySpace Ω Ω_I μ α) :
    nonlocalRhsFunctional hS_pos hS_lt b q =
      ∫ x in Ω, (nonlocalEnergySpaceToLpOmega hS_pos hS_lt q : X → ℝ) x * b x ∂μ := by rfl

/-- Dual operator-norm bound for `nonlocalRhsFunctional`. -/
theorem norm_nonlocalRhsFunctional_le {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤) (b : Lp ℝ 2 (μ.restrict Ω)) :
    ‖nonlocalRhsFunctional (α := α) hS_pos hS_lt b‖ ≤
      (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖b‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (norm_nonneg b)) _

/-- **Lax–Milgram well-posedness** on `NonlocalEnergySpace Ω Ω_I μ α`: for every coercive
continuous bilinear form `B` and every continuous linear functional `ℓ`, there exists a unique
$u \in V$ such that $B(u, v) = \ell(v)$ for all $v \in V$. -/
theorem existsUnique_variationalSolution [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) (ℓ : StrongDual ℝ (NonlocalEnergySpace Ω Ω_I μ α)) :
    ∃! u : NonlocalEnergySpace Ω Ω_I μ α,
      ∀ v : NonlocalEnergySpace Ω Ω_I μ α, B u v = ℓ v := by
  let : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
    completeSpace_nonlocalEnergySpace hS_pos hS_lt
  exact hB.existsUnique_forall_eq ℓ

/-- Unique variational solution $u = \mathrm{solutionOfFunctional}(B, \ell) \in V$. -/
def variationalSolution [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) (ℓ : StrongDual ℝ (NonlocalEnergySpace Ω Ω_I μ α)) :
    NonlocalEnergySpace Ω Ω_I μ α :=
  let : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
    completeSpace_nonlocalEnergySpace hS_pos hS_lt
  hB.solutionOfFunctional ℓ

/-- Defining variational equation $B(\mathrm{variationalSolution}\,hB\,\ell,\, v) = \ell(v)$. -/
@[simp]
theorem variationalSolution_apply [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) (ℓ : StrongDual ℝ (NonlocalEnergySpace Ω Ω_I μ α))
    (v : NonlocalEnergySpace Ω Ω_I μ α) :
    B (variationalSolution hS_pos hS_lt hB ℓ) v = ℓ v := by
  let : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
    completeSpace_nonlocalEnergySpace hS_pos hS_lt
  exact hB.apply_solutionOfFunctional_eq ℓ v

/-- Coercivity is preserved by argument swapping `B.flip`. -/
theorem isCoercive_flip {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    IsCoercive B.flip := by
  rcases hB with ⟨c, hc_pos, hc⟩
  exact ⟨c, hc_pos, fun v ↦ by simpa [ContinuousLinearMap.flip_apply] using hc v⟩

/-- Variational problem corresponding to $\mathcal{A}^\ast u = b$ on $\Omega$ (`u = 0` on
$\Omega_I$), namely $B(u, v) = -\int_\Omega v\,b\,d\mu$ for all $v \in V$. -/
theorem existsUnique_variationalSolution_forwardOp_eq [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) (b : Lp ℝ 2 (μ.restrict Ω)) :
    ∃! u : NonlocalEnergySpace Ω Ω_I μ α,
      ∀ v : NonlocalEnergySpace Ω Ω_I μ α,
        B u v = -∫ x in Ω, (nonlocalEnergySpaceToLpOmega hS_pos hS_lt v : X → ℝ) x * b x ∂μ := by
  let : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
    completeSpace_nonlocalEnergySpace hS_pos hS_lt
  exact hB.existsUnique_forall_eq (-nonlocalRhsFunctional hS_pos hS_lt b)

/-- Dual variational problem corresponding to $\mathcal{A} u = b$ on $\Omega$ (`u = 0` on
$\Omega_I$), namely $B(v, u) = -\int_\Omega v\,b\,d\mu$ for all $v \in V$. -/
theorem existsUnique_variationalSolution_backwardOp_eq [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) (b : Lp ℝ 2 (μ.restrict Ω)) :
    ∃! u : NonlocalEnergySpace Ω Ω_I μ α,
      ∀ v : NonlocalEnergySpace Ω Ω_I μ α,
        B v u = -∫ x in Ω, (nonlocalEnergySpaceToLpOmega hS_pos hS_lt v : X → ℝ) x * b x ∂μ := by
  let : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
    completeSpace_nonlocalEnergySpace hS_pos hS_lt
  exact (isCoercive_flip hB).existsUnique_forall_eq (-nonlocalRhsFunctional hS_pos hS_lt b)

private lemma norm_sq_le_of_coercive_bound
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, c * ‖v‖ * ‖v‖ ≤ B v v)
    (b : Lp ℝ 2 (μ.restrict Ω)) {u : NonlocalEnergySpace Ω Ω_I μ α}
    (hsol : |B u u| ≤ ‖nonlocalRhsFunctional (α := α) hS_pos hS_lt b u‖) :
    ‖u‖ ^ 2 ≤ ((μ.real (Ω ∪ Ω_I))⁻¹ / c ^ 2) * ∫ x in Ω, b x ^ 2 ∂μ := by
  have ha_pos : 0 < μ.real (Ω ∪ Ω_I) := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hB_nn : 0 ≤ B u u := (mul_nonneg (mul_nonneg hc.le (norm_nonneg u)) (norm_nonneg u)).trans
    (hcoerc u)
  have h1 : c * ‖u‖ ^ 2 ≤ ‖nonlocalRhsFunctional (α := α) hS_pos hS_lt b‖ * ‖u‖ := by
    calc c * ‖u‖ ^ 2 = c * ‖u‖ * ‖u‖ := by ring
      _ ≤ B u u := hcoerc u
      _ = |B u u| := (abs_of_nonneg hB_nn).symm
      _ ≤ ‖nonlocalRhsFunctional (α := α) hS_pos hS_lt b u‖ := hsol
      _ ≤ ‖nonlocalRhsFunctional (α := α) hS_pos hS_lt b‖ * ‖u‖ :=
          (nonlocalRhsFunctional hS_pos hS_lt b).le_opNorm u
  have hnorm_u : ‖u‖ ≤ (μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖b‖ / c := by
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]
      positivity [Real.rpow_nonneg ha_pos.le (-1 / 2 : ℝ)]
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hdiv := le_of_mul_le_mul_right (by linarith : c * ‖u‖ * ‖u‖ ≤
        ‖nonlocalRhsFunctional (α := α) hS_pos hS_lt b‖ * ‖u‖) hu_pos
      have hle := hdiv.trans (norm_nonlocalRhsFunctional_le hS_pos hS_lt b)
      exact (le_div_iff₀ hc).mpr (by linarith)
  have hb_sq : ‖b‖ ^ 2 = ∫ x in Ω, b x ^ 2 ∂μ := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have hint : Integrable (fun x ↦ ‖b x‖ ^ (2 : ℝ)) (μ.restrict Ω) := by
      simpa using (Lp.memLp b).integrable_norm_rpow h2ne h2top
    have hl : ∫⁻ x, ‖b x‖ₑ ^ (2 : ℝ) ∂(μ.restrict Ω) =
        ENNReal.ofReal (∫ x, ‖b x‖ ^ (2 : ℝ) ∂(μ.restrict Ω)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    have hnorm : ‖b‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x in Ω, b x ^ 2 ∂μ) := by
      rw [Lp.eNorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne h2top (Lp.aestronglyMeasurable b),
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
        ENNReal.rpow_one, hl]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, Real.rpow_two]
      exact sq_abs (b x)
    have hr := congrArg ENNReal.toReal hnorm
    rw [← ENNReal.toReal_rpow, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.rpow_two, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hr
    exact hr
  calc ‖u‖ ^ 2 ≤ ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖b‖ / c) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg u) hnorm_u 2
    _ = (((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ)) ^ 2 / c ^ 2) * ‖b‖ ^ 2 := by ring
    _ = ((μ.real (Ω ∪ Ω_I))⁻¹ / c ^ 2) * ∫ x in Ω, b x ^ 2 ∂μ := by
        rw [hb_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le,
          show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]

/-- **Continuous dependence energy bound** $(u, u)_V \le C \int_\Omega b^2\,d\mu$ for the unique
variational solution $u = \mathrm{variationalSolution}\,hB\,(-\ell_b) \in V$ of
$B(u, v) = -\int_\Omega v\,b\,d\mu$ (weak form of $\mathcal{A}^\ast u = b$). -/
theorem inner_variationalSolution_neg_rhs_le [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) :
    ∃ C > 0, ∀ b : Lp ℝ 2 (μ.restrict Ω),
      let u := variationalSolution hS_pos hS_lt hB (-nonlocalRhsFunctional hS_pos hS_lt b)
      ⟪u, u⟫_ℝ ≤ C * ∫ x in Ω, b x ^ 2 ∂μ := by
  obtain ⟨c, hc, hcoerc⟩ := id hB
  have ha_pos : 0 < μ.real (Ω ∪ Ω_I) := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  refine ⟨(μ.real (Ω ∪ Ω_I))⁻¹ / c ^ 2, by positivity, fun b ↦ ?_⟩
  dsimp only
  rw [real_inner_self_eq_norm_sq]
  refine norm_sq_le_of_coercive_bound hS_pos hS_lt hc hcoerc b ?_
  rw [variationalSolution_apply, neg_apply, abs_neg, Real.norm_eq_abs]

/-- **Continuous dependence energy bound** $(u, u)_V \le C \int_\Omega b^2\,d\mu$ for the unique
variational solution $u = \mathrm{variationalSolution}\,hB\,\ell_b \in V$ of
$B(u, v) = \int_\Omega v\,b\,d\mu$ (weak form of $-\mathcal{A}^\ast u = b$). -/
theorem inner_variationalSolution_rhs_le [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) :
    ∃ C > 0, ∀ b : Lp ℝ 2 (μ.restrict Ω),
      let u := variationalSolution hS_pos hS_lt hB (nonlocalRhsFunctional hS_pos hS_lt b)
      ⟪u, u⟫_ℝ ≤ C * ∫ x in Ω, b x ^ 2 ∂μ := by
  obtain ⟨c, hc, hcoerc⟩ := id hB
  have ha_pos : 0 < μ.real (Ω ∪ Ω_I) := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  refine ⟨(μ.real (Ω ∪ Ω_I))⁻¹ / c ^ 2, by positivity, fun b ↦ ?_⟩
  dsimp only
  rw [real_inner_self_eq_norm_sq]
  refine norm_sq_le_of_coercive_bound hS_pos hS_lt hc hcoerc b ?_
  rw [variationalSolution_apply, Real.norm_eq_abs]

/-- **Simultaneous norm-squared continuous dependence** $\|u\|_V^2 \le C \int_\Omega b^2\,d\mu$
for the variational solutions to both $\pm \ell_b$ under `IsCoercive B`. -/
theorem variationalSolution_norm_sq_le [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) :
    ∃ C > 0, ∀ b : Lp ℝ 2 (μ.restrict Ω),
      ‖variationalSolution hS_pos hS_lt hB (-nonlocalRhsFunctional hS_pos hS_lt b)‖ ^ 2 ≤
        C * ∫ x in Ω, b x ^ 2 ∂μ ∧
      ‖variationalSolution hS_pos hS_lt hB (nonlocalRhsFunctional hS_pos hS_lt b)‖ ^ 2 ≤
        C * ∫ x in Ω, b x ^ 2 ∂μ := by
  obtain ⟨c, hc, hcoerc⟩ := id hB
  have ha_pos : 0 < μ.real (Ω ∪ Ω_I) := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  refine ⟨(μ.real (Ω ∪ Ω_I))⁻¹ / c ^ 2, by positivity, fun b ↦ ⟨?_, ?_⟩⟩
  · refine norm_sq_le_of_coercive_bound hS_pos hS_lt hc hcoerc b ?_
    rw [variationalSolution_apply, neg_apply, abs_neg, Real.norm_eq_abs]
  · refine norm_sq_le_of_coercive_bound hS_pos hS_lt hc hcoerc b ?_
    rw [variationalSolution_apply, Real.norm_eq_abs]

end LaxMilgramAndEnergy

/-! ### Part 2: Quadratic energy minimization and Euler–Lagrange equivalence -/

section Minimization

/-- Quadratic energy functional $J(v) = \frac{1}{2} B(v, v) - \ell(v)$ on a Hilbert space $V$. -/
def nonlocalQuadraticEnergy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (v : V) : ℝ :=
  (1 / 2 : ℝ) * B v v - ℓ v

/-- Unfolding equality for `nonlocalQuadraticEnergy`. -/
theorem nonlocalQuadraticEnergy_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (v : V) :
    nonlocalQuadraticEnergy B ℓ v = (1 / 2 : ℝ) * B v v - ℓ v := by rfl

/-- Evaluation formula for `nonlocalQuadraticEnergy`. -/
@[simp, grind =]
theorem nonlocalQuadraticEnergy_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (v : V) :
    nonlocalQuadraticEnergy B ℓ v = (1 / 2 : ℝ) * B v v - ℓ v := by rfl

/-- Exact energy difference identity for a symmetric bilinear form `B`:
$J(v) - J(u) = \frac{1}{2} B(v - u, v - u) + (B(u, v - u) - \ell(v - u))$. -/
theorem nonlocalQuadraticEnergy_sub_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB_symm : ∀ x y : V, B x y = B y x)
    (ℓ : StrongDual ℝ V) (u v : V) :
    nonlocalQuadraticEnergy B ℓ v - nonlocalQuadraticEnergy B ℓ u =
      (1 / 2 : ℝ) * B (v - u) (v - u) + (B u (v - u) - ℓ (v - u)) := by
  have h1 : B (v - u) v = B v v - B u v := by rw [map_sub, sub_apply]
  have h2 : B (v - u) u = B v u - B u u := by rw [map_sub, sub_apply]
  have hexp : B (v - u) (v - u) = B v v - 2 * B u v + B u u := by
    rw [map_sub, h1, h2, hB_symm v u]
    ring
  have hBu : B u (v - u) = B u v - B u u := by rw [map_sub]
  have hℓ : ℓ (v - u) = ℓ v - ℓ u := by rw [map_sub]
  simp only [nonlocalQuadraticEnergy_apply, hexp, hBu, hℓ]
  ring

/-- **Euler–Lagrange characterization**: for a symmetric coercive continuous bilinear form `B` on
a Hilbert space `V`, a point `u ∈ V` minimizes `J(v) = (1/2) B(v, v) - ℓ(v)` globally on `V` if
and only if `∀ v : V, B u v = ℓ v`. -/
theorem isMinOn_nonlocalQuadraticEnergy_iff_variational {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB_symm : ∀ x y : V, B x y = B y x) (hB_coerc : IsCoercive B) (ℓ : StrongDual ℝ V)
    (u : V) :
    (∀ v : V, nonlocalQuadraticEnergy B ℓ u ≤ nonlocalQuadraticEnergy B ℓ v) ↔
      ∀ v : V, B u v = ℓ v := by
  constructor
  · intro hmin w
    have hpos : ∀ t : ℝ, 0 ≤ nonlocalQuadraticEnergy B ℓ (u + t • w) -
        nonlocalQuadraticEnergy B ℓ u := fun t ↦ sub_nonneg.mpr (hmin (u + t • w))
    have hquad : ∀ t : ℝ, 0 ≤ (1 / 2 : ℝ) * t ^ 2 * B w w + t * (B u w - ℓ w) := by
      intro t
      have hdiff := nonlocalQuadraticEnergy_sub_eq hB_symm ℓ u (u + t • w)
      have hsub : (u + t • w) - u = t • w := add_sub_cancel_left u (t • w)
      have hBww : B (t • w) (t • w) = t * (t * B w w) := by
        simp [map_smul, smul_eq_mul]
      have hBuw : B u (t • w) = t * B u w := by rw [map_smul, smul_eq_mul]
      have hℓw : ℓ (t • w) = t * ℓ w := by rw [map_smul, smul_eq_mul]
      rw [hsub, hBww, hBuw, hℓw] at hdiff
      linarith [hpos t]
    have hw_nn : 0 ≤ B w w := hB_coerc.apply_self_nonneg w
    by_contra hne
    set δ := B u w - ℓ w
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
    rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
    · have h1 := hquad (-δ)
      rw [← hw0] at h1
      nlinarith [sq_pos_of_ne_zero hδ]
    · set t : ℝ := -δ / B w w
      have h1 := hquad t
      have hval : (1 / 2 : ℝ) * t ^ 2 * B w w + t * δ = -(δ ^ 2 / (2 * B w w)) := by
        dsimp only [t, δ]; field_simp [hw_pos.ne']; ring
      rw [hval] at h1
      have hneg : 0 < δ ^ 2 / (2 * B w w) := div_pos (sq_pos_of_ne_zero hδ) (by linarith)
      linarith
  · intro hvar v
    have hdiff := nonlocalQuadraticEnergy_sub_eq hB_symm ℓ u v
    have h0 : B u (v - u) - ℓ (v - u) = 0 := by rw [hvar (v - u), sub_self]
    have hnn : 0 ≤ B (v - u) (v - u) := hB_coerc.apply_self_nonneg (v - u)
    linarith

/-- Unique global minimizer of `nonlocalQuadraticEnergy B ℓ` when `B` is symmetric and coercive.
-/
theorem existsUnique_globalMinimizer_nonlocalQuadraticEnergy {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB_symm : ∀ x y : V, B x y = B y x) (hB_coerc : IsCoercive B) (ℓ : StrongDual ℝ V) :
    ∃! u : V, ∀ v : V, nonlocalQuadraticEnergy B ℓ u ≤ nonlocalQuadraticEnergy B ℓ v := by
  refine ⟨hB_coerc.solutionOfFunctional ℓ,
    (isMinOn_nonlocalQuadraticEnergy_iff_variational hB_symm hB_coerc ℓ _).mpr
      (hB_coerc.apply_solutionOfFunctional_eq ℓ),
    fun u hu ↦ hB_coerc.eq_solutionOfFunctional
      ((isMinOn_nonlocalQuadraticEnergy_iff_variational hB_symm hB_coerc ℓ u).mp hu)⟩

/-- Specialization of Euler–Lagrange minimization to `nonlocalBilinForm` whenever
`effectiveKernel θ μ_field α` is symmetric and `nonlocalBilinForm` is coercive. -/
theorem isMinOn_nonlocalBilinForm_iff {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    {Ω Ω_I : Set X} {μ : Measure X}
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (hα : IsAntisymKernel α) (hθ_symm : ∀ a b, θ a b = θ b a)
    (heff_symm : ∀ x y, effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x)
    {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ (z : X × X) ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    (hcoerc : IsCoercive (nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ
      hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row))
    (ℓ : StrongDual ℝ (NonlocalEnergySpace Ω Ω_I μ α))
    (u : NonlocalEnergySpace Ω Ω_I μ α) :
    (∀ v : NonlocalEnergySpace Ω Ω_I μ α,
        nonlocalQuadraticEnergy
          (nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ
            hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row) ℓ u ≤
        nonlocalQuadraticEnergy
          (nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ
            hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row) ℓ v) ↔
      ∀ v : NonlocalEnergySpace Ω Ω_I μ α,
        nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ
          hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row u v = ℓ v := by
  exact isMinOn_nonlocalQuadraticEnergy_iff_variational
    (nonlocalBilinForm_symm hdisj hΩI hS_pos hS_lt μ_field θ α hα hθ_symm heff_symm hM_θ
      hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row)
    hcoerc ℓ u

end Minimization

/-! ### Part 3: Rayleigh-quotient coercivity, finite exit-time moments, and hierarchy -/

section CoercivityAndExitMoments

/-- Rayleigh quotient $\frac{a(v, v)}{(v, v)_V}$ for a continuous bilinear form $B$ on a real
inner product space $V$. -/
def rayleighQuotient {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : ℝ :=
  B v v / ⟪v, v⟫_ℝ

/-- Unfolding equality for `rayleighQuotient`. -/
theorem rayleighQuotient_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    rayleighQuotient B v = B v v / ⟪v, v⟫_ℝ := by rfl

/-- Coercivity constant $\sigma = \inf_{v \in V \setminus \{0\}} \frac{a(v, v)}{(v, v)_V}$. -/
def coercivityConstant {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = rayleighQuotient B v}

/-- Unfolding equality for `coercivityConstant`. -/
theorem coercivityConstant_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) :
    coercivityConstant B = sInf {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = rayleighQuotient B v} := by rfl

/-- On any nontrivial real inner product space `V`, `IsCoercive B` holds if and only if
$\sigma = \mathrm{coercivityConstant}\,B > 0$. -/
theorem isCoercive_iff_pos_coercivityConstant {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Nontrivial V] (B : V →L[ℝ] V →L[ℝ] ℝ) :
    IsCoercive B ↔ 0 < coercivityConstant B := by
  let S : Set ℝ := {r : ℝ | ∃ v : V, v ≠ 0 ∧ r = rayleighQuotient B v}
  have hne : S.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨rayleighQuotient B v, v, hv, rfl⟩
  constructor
  · rintro ⟨c, hc_pos, hc_le⟩
    have hlow : ∀ r ∈ S, c ≤ r := by
      rintro r ⟨v, hv, rfl⟩
      have hvv_pos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
      rw [rayleighQuotient_def, le_div_iff₀ hvv_pos]
      calc c * ⟪v, v⟫_ℝ = c * (‖v‖ * ‖v‖) := by rw [real_inner_self_eq_norm_mul_norm]
        _ = c * ‖v‖ * ‖v‖ := by ring
        _ ≤ B v v := hc_le v
    exact lt_of_lt_of_le hc_pos (le_csInf hne hlow)
  · intro hpos
    have hbdd : BddBelow S := ⟨-‖B‖, by
      rintro r ⟨v, hv, rfl⟩
      have hvv_pos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
      rw [rayleighQuotient_def, le_div_iff₀ hvv_pos, real_inner_self_eq_norm_mul_norm]
      have hle : |B v v| ≤ ‖B‖ * ‖v‖ * ‖v‖ := by
        simpa [Real.norm_eq_abs] using B.le_opNorm₂ v v
      linarith [(abs_le.mp hle).1]⟩
    refine ⟨coercivityConstant B, hpos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hvv_pos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
      have hmem : rayleighQuotient B v ∈ S := ⟨v, hv, rfl⟩
      have hle : coercivityConstant B ≤ rayleighQuotient B v := csInf_le hbdd hmem
      rw [rayleighQuotient_def, le_div_iff₀ hvv_pos, real_inner_self_eq_norm_mul_norm] at hle
      linarith

/-- If `IsCoercive B` on `[Nontrivial V]`, then `coercivityConstant B * ‖v‖ ^ 2 ≤ B v v` for
all `v : V`. -/
theorem coercivityConstant_mul_sq_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (v : V) :
    coercivityConstant B * ‖v‖ ^ 2 ≤ B v v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < coercivityConstant B :=
      (isCoercive_iff_pos_coercivityConstant B).mp hB
    have hvv_pos : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
    let S : Set ℝ := {r : ℝ | ∃ w : V, w ≠ 0 ∧ r = rayleighQuotient B w}
    obtain ⟨c, _, hc⟩ := hB
    have hbdd : BddBelow S := ⟨c, by
      rintro r ⟨w, hw, rfl⟩
      have hw_pos : 0 < ⟪w, w⟫_ℝ := real_inner_self_pos.mpr hw
      rw [rayleighQuotient_def, le_div_iff₀ hw_pos, real_inner_self_eq_norm_mul_norm]
      linarith [hc w]⟩
    have hle : coercivityConstant B ≤ rayleighQuotient B v := csInf_le hbdd ⟨v, hv, rfl⟩
    rw [rayleighQuotient_def, le_div_iff₀ hvv_pos, real_inner_self_eq_norm_sq] at hle
    exact hle

/-- **Exponential $L^2(\Omega)$ survival decay from coercivity**: if $B$ satisfies
$c \|v\|_V^2 \le B(v, v)$ ($c > 0$) and $u : \mathbb{R} \to V$ satisfies the energy dissipation
rate $\frac{d}{dt} \|u(t)\|_{L^2(\Omega)}^2 = -2\,B(u(t), u(t))$ for $t \ge 0$, then
$\|u(t)\|_{L^2(\Omega)} \le e^{-\lambda_0 t} \|u(0)\|_{L^2(\Omega)}$ for all $t \ge 0$, where
$\lambda_0 = c\,\mu(\Omega \cup \Omega_{\mathcal{I}}) > 0$. -/
theorem exponential_decay_L2_of_coercive
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, c * ‖v‖ * ‖v‖ ≤ B v v)
    (u : ℝ → NonlocalEnergySpace Ω Ω_I μ α)
    (hderiv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u s)‖ ^ 2)
        (-2 * B (u t) (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    let lam₀ := c * μ.real (Ω ∪ Ω_I)
    ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t)‖ ^ 2 ≤
        Real.exp (-2 * lam₀ * t) * ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u 0)‖ ^ 2 ∧
      ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t)‖ ≤
        Real.exp (-lam₀ * t) * ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u 0)‖ := by
  have ha_pos : 0 < μ.real (Ω ∪ Ω_I) := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  set lam₀ := c * μ.real (Ω ∪ Ω_I)
  let E_L2 : ℝ → ℝ := fun s ↦ ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u s)‖ ^ 2
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (2 * lam₀ * s) * E_L2 s
  have hΦ_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt Φ
        (Real.exp (2 * lam₀ * s) * (2 * lam₀ * E_L2 s - 2 * B (u s) (u s))) s := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * lam₀ * r))
        (Real.exp (2 * lam₀ * s) * (2 * lam₀)) s := by
      have hm : HasDerivAt (fun r : ℝ ↦ 2 * lam₀ * r) (2 * lam₀) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * lam₀)
      exact hm.exp
    have hmul := hexp.mul (hderiv s hs)
    refine hmul.congr_deriv ?_
    ring
  have hB_ge : ∀ v : NonlocalEnergySpace Ω Ω_I μ α,
      lam₀ * ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt v‖ ^ 2 ≤ B v v := by
    intro v
    have hnorm := norm_nonlocalEnergySpaceToLpOmega_le hS_pos hS_lt v
    have hsq : ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt v‖ ^ 2 ≤
        (μ.real (Ω ∪ Ω_I))⁻¹ * ‖v‖ ^ 2 := by
      have h1 : ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt v‖ ^ 2 ≤
          ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hr : ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ)) ^ 2 = (μ.real (Ω ∪ Ω_I))⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le,
          show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      rw [mul_pow, hr] at h1
      exact h1
    calc lam₀ * ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt v‖ ^ 2
        ≤ (c * μ.real (Ω ∪ Ω_I)) * ((μ.real (Ω ∪ Ω_I))⁻¹ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hc.le ha_pos.le)
      _ = c * ‖v‖ * ‖v‖ := by field_simp [ha_pos.ne']
      _ ≤ B v v := hcoerc v
  have hΦ_anti : AntitoneOn Φ (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun s ↦ Real.exp (2 * lam₀ * s) * (2 * lam₀ * E_L2 s - 2 * B (u s) (u s))) ?_ ?_ ?_
    · exact fun s hs ↦ (hΦ_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      have hs' : 0 ≤ s := interior_subset hs
      exact (hΦ_deriv s hs').hasDerivWithinAt
    · intro s hs
      have hs' : 0 ≤ s := interior_subset hs
      have hle : 2 * lam₀ * E_L2 s - 2 * B (u s) (u s) ≤ 0 := by linarith [hB_ge (u s)]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
  have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti self_mem_Ici ht ht
  have hexp_pos : 0 < Real.exp (2 * lam₀ * t) := Real.exp_pos _
  have hE_sq : E_L2 t ≤ Real.exp (-2 * lam₀ * t) * E_L2 0 := by
    simp only [Φ, mul_zero, Real.exp_zero, one_mul] at hΦ_le
    calc E_L2 t = (Real.exp (2 * lam₀ * t))⁻¹ * (Real.exp (2 * lam₀ * t) * E_L2 t) := by
          field_simp [hexp_pos.ne']
      _ ≤ (Real.exp (2 * lam₀ * t))⁻¹ * E_L2 0 :=
          mul_le_mul_of_nonneg_left hΦ_le (inv_nonneg.mpr hexp_pos.le)
      _ = Real.exp (-2 * lam₀ * t) * E_L2 0 := by
          rw [← Real.exp_neg, show -(2 * lam₀ * t) = -2 * lam₀ * t by ring]
  refine ⟨hE_sq, ?_⟩
  have hmul_sq : ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t)‖ ^ 2 ≤
      (Real.exp (-lam₀ * t) * ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u 0)‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-lam₀ * t) = -2 * lam₀ * t by ring]
    exact hE_sq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp hmul_sq

/-- **Exponential $L^1(\Omega)$ survival decay from coercivity** under $\mu(\Omega) < \infty$.
-/
theorem exponential_decay_L1_of_coercive
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, c * ‖v‖ * ‖v‖ ≤ B v v)
    (u : ℝ → NonlocalEnergySpace Ω Ω_I μ α)
    (hderiv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u s)‖ ^ 2)
        (-2 * B (u t) (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    let lam₀ := c * μ.real (Ω ∪ Ω_I)
    ∫ x in Ω, |(nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t) : X → ℝ) x| ∂μ ≤
      Real.sqrt (μ.real Ω) * ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u 0)‖ *
        Real.exp (-lam₀ * t) := by
  by_cases hΩ0 : μ Ω = 0
  · simp [Measure.real_def, hΩ0]
  have hΩ_lt : μ Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_union_left) hS_lt
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ_lt⟩
  let f := nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t)
  have h1_mem : MemLp (fun _ : X ↦ (1 : ℝ)) 2 (μ.restrict Ω) := memLp_const 1
  have h1_norm : (eLpNorm (fun _ : X ↦ (1 : ℝ)) 2 (μ.restrict Ω)).toReal =
      Real.sqrt (μ.real Ω) := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    rw [eLpNorm_const (1 : ℝ) h2ne (by simpa using hΩ0), Measure.restrict_apply_univ,
      ENNReal.toReal_ofNat, eNorm_one, one_mul, ← ENNReal.toReal_rpow, ← Measure.real_def,
      Real.sqrt_eq_rpow]
  have hcs := integral_norm_mul_le_norm_Lp h1_mem (Lp.memLp f)
  rw [h1_norm] at hcs
  have hL1 : ∫ x in Ω, |f x| ∂μ ≤ Real.sqrt (μ.real Ω) * ‖f‖ := by
    calc ∫ x in Ω, |f x| ∂μ
        = ∫ x in Ω, ‖(1 : ℝ)‖ * ‖f x‖ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
      _ ≤ Real.sqrt (μ.real Ω) * (eLpNorm (f : X → ℝ) 2 (μ.restrict Ω)).toReal := hcs
      _ = Real.sqrt (μ.real Ω) * ‖f‖ := by simp only [Lp.norm_def]
  have hL2 := (exponential_decay_L2_of_coercive hS_pos hS_lt hc hcoerc u hderiv ht).2
  calc ∫ x in Ω, |f x| ∂μ
      ≤ Real.sqrt (μ.real Ω) * ‖f‖ := hL1
    _ ≤ Real.sqrt (μ.real Ω) * (Real.exp (-(c * μ.real (Ω ∪ Ω_I)) * t) *
          ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u 0)‖) := by
        gcongr
    _ = Real.sqrt (μ.real Ω) * ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u 0)‖ *
          Real.exp (-(c * μ.real (Ω ∪ Ω_I)) * t) := by ring

/-- **Finiteness of all exit-time moments in $L^1(0, \infty; L^1(\Omega))$ from coercivity**:
for every order $k \ge 1$, $(k : \mathbb{R}) t^{k - 1} \int_\Omega |u(x, t)|\,d\mu(x)$ is
integrable on $(0, \infty)$. -/
private lemma integrableOn_pow_mul_exp_neg {C₀ lam₀ : ℝ} (hC₀_nn : 0 ≤ C₀)
    (hlam₀_pos : 0 < lam₀) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun t : ℝ ↦ ((k : ℝ) * C₀) * (t ^ (k - 1) * Real.exp (-lam₀ * t)))
      (Ioi (0 : ℝ)) := by
  have hhalf_pos : 0 < lam₀ / 2 := half_pos hlam₀_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let dom : ℝ → ℝ := fun t ↦ ((k : ℝ) * C₀) * (t ^ (k - 1) * Real.exp (-lam₀ * t))
  have hdom_cont : Continuous dom :=
    continuous_const.mul ((continuous_id.pow (k - 1)).mul
      ((continuous_const.mul continuous_id).rexp))
  have hlim : Tendsto (fun t : ℝ ↦ ((lam₀ / 2) * t) ^ (k - 1) * Real.exp (-((lam₀ / 2) * t)))
      atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k - 1)).comp
      (tendsto_id.const_mul_atTop hhalf_pos)
  have hev_le : ∀ᶠ t : ℝ in atTop,
      ((lam₀ / 2) * t) ^ (k - 1) * Real.exp (-((lam₀ / 2) * t)) ≤ 1 := by
    have hlt := (tendsto_order.mp hlim).2 1 zero_lt_one
    filter_upwards [hlt] with t ht
    exact ht.le
  have hbigO : dom =O[atTop] fun t : ℝ ↦ Real.exp (-(lam₀ / 2) * t) := by
    refine Asymptotics.IsBigO.of_bound ((k : ℝ) * C₀ / (lam₀ / 2) ^ (k - 1)) ?_
    filter_upwards [hev_le, eventually_ge_atTop (0 : ℝ)] with t ht1 ht0
    have hdom_nn : 0 ≤ dom t :=
      mul_nonneg (mul_nonneg hk_pos.le hC₀_nn)
        (mul_nonneg (pow_nonneg ht0 _) (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg hdom_nn, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsplit : Real.exp (-lam₀ * t) =
        Real.exp (-((lam₀ / 2) * t)) * Real.exp (-(lam₀ / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : t ^ (k - 1) =
        ((lam₀ / 2) * t) ^ (k - 1) / (lam₀ / 2) ^ (k - 1) := by
      rw [mul_pow]; field_simp [hhalf_pos.ne']
    calc dom t = ((k : ℝ) * C₀) * (t ^ (k - 1) * Real.exp (-lam₀ * t)) := rfl
      _ = ((k : ℝ) * C₀ / (lam₀ / 2) ^ (k - 1)) *
            (((lam₀ / 2) * t) ^ (k - 1) * Real.exp (-((lam₀ / 2) * t))) *
            Real.exp (-(lam₀ / 2) * t) := by
          rw [hsplit, hpow]; ring
      _ ≤ ((k : ℝ) * C₀ / (lam₀ / 2) ^ (k - 1)) * 1 * Real.exp (-(lam₀ / 2) * t) := by gcongr
      _ = ((k : ℝ) * C₀ / (lam₀ / 2) ^ (k - 1)) * Real.exp (-(lam₀ / 2) * t) := by ring
  exact integrable_of_isBigO_exp_neg hhalf_pos hdom_cont.continuousOn hbigO

private lemma ae_integrableOn_exitMoment_of_moment_L1
    {X : Type*} [MeasurableSpace X] {Ω : Set X} {μ : Measure X} [SFinite μ]
    (hΩ_lt : μ Ω < ⊤) {p : X → ℝ → ℝ}
    (hp_meas : AEStronglyMeasurable (Function.uncurry p)
      ((μ.restrict Ω).prod (volume.restrict (Ioi 0))))
    (hp_slice_int : ∀ t > (0 : ℝ), Integrable (fun x ↦ p x t) (μ.restrict Ω))
    {k : ℕ} (hk : 1 ≤ k)
    (hL1_mom : IntegrableOn
      (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * ∫ x in Ω, |p x t| ∂μ) (Ioi 0)) :
    (∀ᵐ x ∂μ.restrict Ω,
        IntegrableOn (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * p x t) (Ioi (0 : ℝ))) ∧
      IntegrableOn (exitMoment p k) Ω μ := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ_lt⟩
  let g : X → ℝ → ℝ := fun x t ↦ (k : ℝ) * t ^ (k - 1) * p x t
  have hg_meas : AEStronglyMeasurable (Function.uncurry g)
      ((μ.restrict Ω).prod (volume.restrict (Ioi 0))) :=
    ((measurable_const.mul (measurable_snd.pow_const (k - 1))).aestronglyMeasurable).mul hp_meas
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hswap_meas : AEStronglyMeasurable (fun z : ℝ × X ↦ g z.2 z.1)
      ((volume.restrict (Ioi 0)).prod (μ.restrict Ω)) :=
    hg_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := volume.restrict (Ioi 0))
        (ν := μ.restrict Ω)).quasiMeasurePreserving
  have hprod_swap : Integrable (fun z : ℝ × X ↦ g z.2 z.1)
      ((volume.restrict (Ioi 0)).prod (μ.restrict Ω)) := by
    refine (integrable_prod_iff hswap_meas).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [g, mul_assoc] using (hp_slice_int t ht).const_mul ((k : ℝ) * t ^ (k - 1))
    · have heq : (fun t : ℝ ↦ ∫ x, ‖g x t‖ ∂(μ.restrict Ω)) =ᵐ[volume.restrict (Ioi 0)]
          fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * ∫ x in Ω, |p x t| ∂μ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hc_nn : 0 ≤ (k : ℝ) * t ^ (k - 1) := mul_nonneg hk_pos.le (pow_nonneg ht.le _)
        have hin : (fun x ↦ ‖g x t‖) = fun x ↦ ((k : ℝ) * t ^ (k - 1)) * |p x t| := by
          ext x
          dsimp only [g]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nn]
        rw [hin, integral_const_mul]
      exact hL1_mom.congr heq.symm
  have hprod_int : Integrable (Function.uncurry g)
      ((μ.restrict Ω).prod (volume.restrict (Ioi 0))) :=
    hprod_swap.swap.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨((integrable_prod_iff hg_meas).mp hprod_int).1, ?_⟩
  exact (hprod_int.integral_prod_left).congr (.of_forall fun x ↦ (exitMoment_apply p k x).symm)

/-- **Finiteness of all exit-time moments in $L^1(0, \infty; L^1(\Omega))$ from coercivity**:
for every order $k \ge 1$, $(k : \mathbb{R}) t^{k - 1} \int_\Omega |u(x, t)|\,d\mu(x)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_moment_L1_of_coercive
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, c * ‖v‖ * ‖v‖ ≤ B v v)
    (u : ℝ → NonlocalEnergySpace Ω Ω_I μ α)
    (hderiv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u s)‖ ^ 2)
        (-2 * B (u t) (u t)) t)
    (hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ∫ x in Ω, |(nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t) : X → ℝ) x| ∂μ)
      (volume.restrict (Ioi 0)))
    {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn
      (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) *
        ∫ x in Ω, |(nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t) : X → ℝ) x| ∂μ)
      (Ioi (0 : ℝ)) := by
  have ha_pos : 0 < μ.real (Ω ∪ Ω_I) := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  set lam₀ := c * μ.real (Ω ∪ Ω_I)
  set C₀ := Real.sqrt (μ.real Ω) * ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u 0)‖
  have hdom := integrableOn_pow_mul_exp_neg (C₀ := C₀)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (mul_pos hc ha_pos) hk
  refine hdom.mono' ?_ ?_
  · exact ((continuous_const.mul (continuous_id.pow (k - 1))).aestronglyMeasurable).mul hmeas
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hL1 := exponential_decay_L1_of_coercive hS_pos hS_lt hc hcoerc u hderiv ht_pos.le
    dsimp only at hL1 ⊢
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hk_pos.le (pow_nonneg ht_pos.le _))
      (integral_nonneg fun _ ↦ abs_nonneg _))]
    calc (k : ℝ) * t ^ (k - 1) *
          ∫ x in Ω, |(nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t) : X → ℝ) x| ∂μ
        ≤ (k : ℝ) * t ^ (k - 1) * (C₀ * Real.exp (-lam₀ * t)) := by gcongr
      _ = ((k : ℝ) * C₀) * (t ^ (k - 1) * Real.exp (-lam₀ * t)) := by ring

/-- **Pointwise exit-time moment finiteness almost everywhere on $\Omega$**: if a jointly
measurable kernel $p(x, t)$ represents `u t` on $\Omega$ for each $t > 0$ under coercivity, then
for $\mu|_\Omega$-a.e. $x \in \Omega$, $t \mapsto k\,t^{k - 1}\,|p(x, t)|$ is integrable on
$(0, \infty)$ (hence `exitMoment p k x` is well-defined and finite a.e., and `IntegrableOn` over
$\Omega$). -/
theorem ae_integrableOn_exitMoment_of_coercive
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω Ω_I : Set X} {μ : Measure X} [SFinite μ] {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, c * ‖v‖ * ‖v‖ ≤ B v v)
    (u : ℝ → NonlocalEnergySpace Ω Ω_I μ α)
    (hderiv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ ‖nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u s)‖ ^ 2)
        (-2 * B (u t) (u t)) t)
    {p : X → ℝ → ℝ}
    (hp_meas : AEStronglyMeasurable (Function.uncurry p)
      ((μ.restrict Ω).prod (volume.restrict (Ioi 0))))
    (hp_rep : ∀ t > (0 : ℝ),
      (fun x ↦ p x t) =ᵐ[μ.restrict Ω]
        (nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t) : X → ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ᵐ x ∂μ.restrict Ω,
        IntegrableOn (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * p x t) (Ioi (0 : ℝ))) ∧
      IntegrableOn (exitMoment p k) Ω μ := by
  have hΩ_lt : μ Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_union_left) hS_lt
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ_lt⟩
  have hslice_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ ∫ x in Ω, |p x t| ∂μ) (volume.restrict (Ioi 0)) := by
    have hm_abs : AEStronglyMeasurable (fun z : ℝ × X ↦ |p z.2 z.1|)
        ((volume.restrict (Ioi 0)).prod (μ.restrict Ω)) := by
      have hm := (hp_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_swap (μ := volume.restrict (Ioi 0))
          (ν := μ.restrict Ω)).quasiMeasurePreserving).norm
      simpa only [Function.comp_def, Prod.swap, Function.uncurry_apply_pair,
        Real.norm_eq_abs] using hm
    exact hm_abs.integral_prod_right'
  have hslice_eq : (fun t : ℝ ↦ ∫ x in Ω, |p x t| ∂μ) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ ∫ x in Ω, |(nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t) : X → ℝ) x| ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine integral_congr_ae ?_
    filter_upwards [hp_rep t ht] with x hx
    rw [hx]
  have hL1_mom : IntegrableOn
      (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * ∫ x in Ω, |p x t| ∂μ) (Ioi 0) :=
    (integrableOn_moment_L1_of_coercive hS_pos hS_lt hc hcoerc u hderiv
      (hslice_meas.congr hslice_eq) hk).congr
      (hslice_eq.mono fun t ht ↦ congr_arg ((k : ℝ) * t ^ (k - 1) * ·) ht.symm)
  refine ae_integrableOn_exitMoment_of_moment_L1 hΩ_lt hp_meas (fun t ht ↦ ?_) hk hL1_mom
  exact ((Lp.memLp (nonlocalEnergySpaceToLpOmega hS_pos hS_lt (u t))).integrable
    one_le_two).congr (hp_rep t ht).symm

/-- Recursive Lax–Milgram exit-time moment hierarchy $w_0, w_1, w_2, \dots \in V$ solving
$B(v, w_{k + 1}) = (k + 1) \int_\Omega v(x) w_k(x)\,d\mu(x)$ for all $v \in V$, corresponding
weakly to $\mathcal{A} w_{k + 1} = -(k + 1) w_k$ on $\Omega$ with $w_{k + 1} = 0$ on $\Omega_I$.
-/
def variationalMomentHierarchy
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) (w₀ : NonlocalEnergySpace Ω Ω_I μ α) :
    ℕ → NonlocalEnergySpace Ω Ω_I μ α
  | 0 => w₀
  | k + 1 =>
    have : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
      completeSpace_nonlocalEnergySpace hS_pos hS_lt
    (isCoercive_flip hB).solutionOfFunctional
      (nonlocalRhsFunctional hS_pos hS_lt
        (((k + 1 : ℕ) : ℝ) •
          nonlocalEnergySpaceToLpOmega hS_pos hS_lt
            (variationalMomentHierarchy hS_pos hS_lt hB w₀ k)))

/-- Existence and step-by-step uniqueness of the weak exit-time moment hierarchy in `V`. -/
theorem existsUnique_variationalMomentHierarchy
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B) (w₀ : NonlocalEnergySpace Ω Ω_I μ α) :
    let w := variationalMomentHierarchy hS_pos hS_lt hB w₀
    w 0 = w₀ ∧
      ∀ k : ℕ, ∀ v : NonlocalEnergySpace Ω Ω_I μ α,
        B v (w (k + 1)) = ((k + 1 : ℕ) : ℝ) *
          ∫ x in Ω, (nonlocalEnergySpaceToLpOmega hS_pos hS_lt v : X → ℝ) x *
            (nonlocalEnergySpaceToLpOmega hS_pos hS_lt (w k) : X → ℝ) x ∂μ := by
  dsimp only
  refine ⟨rfl, fun k v ↦ ?_⟩
  let : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
    completeSpace_nonlocalEnergySpace hS_pos hS_lt
  let wk := variationalMomentHierarchy hS_pos hS_lt hB w₀ k
  have hsol := (isCoercive_flip hB).apply_solutionOfFunctional_eq
    (nonlocalRhsFunctional (α := α) hS_pos hS_lt
      (((k + 1 : ℕ) : ℝ) • nonlocalEnergySpaceToLpOmega hS_pos hS_lt wk)) v
  have hsol' : B v (variationalMomentHierarchy hS_pos hS_lt hB w₀ (k + 1)) =
      ∫ x in Ω, (nonlocalEnergySpaceToLpOmega hS_pos hS_lt v : X → ℝ) x *
        ((((k + 1 : ℕ) : ℝ) • nonlocalEnergySpaceToLpOmega hS_pos hS_lt wk :
          Lp ℝ 2 (μ.restrict Ω)) : X → ℝ) x ∂μ := hsol
  rw [hsol', ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul ((k + 1 : ℕ) : ℝ)
    (nonlocalEnergySpaceToLpOmega hS_pos hS_lt wk)] with x hx
  simp only [Pi.smul_apply, smul_eq_mul] at hx
  rw [hx]
  ring

/-- Bridge from the pointwise backward Kolmogorov moment PDE
$\mathcal{A} w(x) = -f(x)$ on $\Omega$ (`w = 0` on $\Omega_I$) to the weak variational form
$B(v, w) = \int_\Omega v(x) f(x)\,d\mu(x)$. -/
theorem variationalMoment_eq_of_backwardKolmogorovOp
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} [SFinite μ]
    (hdisj : Disjoint Ω Ω_I) (hΩI : MeasurableSet Ω_I)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)
    (hα : IsAntisymKernel α) (hθ_sa : ∀ x y, IsSelfAdjoint (θ x y))
    {M_θ : ℝ} (hM_θ : 0 ≤ M_θ)
    (hθ_meas : AEStronglyMeasurable (Function.uncurry θ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hθ_bound : ∀ᵐ (z : X × X) ∂((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))),
      ‖θ z.1 z.2‖ ≤ M_θ)
    (hd_meas : AEStronglyMeasurable (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hd_l2 : MemLp (fun z : X × X ↦ ⟪μ_field z.1 z.2, α z.1 z.2⟫_ℝ) 2
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M_d1 : ℝ} (hM_d1 : 0 ≤ M_d1)
    (hd_row : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω ∪ Ω_I, ‖⟪μ_field x y, α x y⟫_ℝ‖ₑ ∂μ ≤ ENNReal.ofReal M_d1)
    {v_fn w_fn f : X → ℝ} (v w : NonlocalEnergySpace Ω Ω_I μ α)
    (hv_rep : v_fn =ᵐ[μ.restrict (Ω ∪ Ω_I)] nonlocalEnergySpaceToLpS hS_pos hS_lt v)
    (hw_rep : w_fn =ᵐ[μ.restrict (Ω ∪ Ω_I)] nonlocalEnergySpaceToLpS hS_pos hS_lt w)
    (hv_I : ∀ᵐ x ∂μ.restrict Ω_I, v_fn x = 0)
    (hw_I : ∀ᵐ x ∂μ.restrict Ω_I, w_fn x = 0)
    (hpde : ∀ᵐ x ∂μ.restrict Ω,
      backwardKolmogorovOp μ (Ω ∪ Ω_I) μ_field θ α w_fn x = -f x)
    (hF₁ : Integrable (fun z : X × X ↦ w_fn z.1 * ⟪v_fn z.1 • μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hG₁ : Integrable (fun z : X × X ↦ w_fn z.1 * ⟪v_fn z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hF₂ : Integrable
      (fun z : X × X ↦ w_fn z.1 * ⟪θ z.1 z.2 (nonlocalGrad α v_fn z.1 z.2), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hG₂ : Integrable
      (fun z : X × X ↦ w_fn z.1 * ⟪θ z.2 z.1 (nonlocalGrad α v_fn z.2 z.1), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hF₃ : Integrable
      (fun z : X × X ↦ v_fn z.1 * ⟪θ z.1 z.2 (nonlocalGrad α w_fn z.1 z.2), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    (hG₃ : Integrable
      (fun z : X × X ↦ v_fn z.1 * ⟪θ z.2 z.1 (nonlocalGrad α w_fn z.2 z.1), α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I)))) :
    nonlocalBilinForm hdisj hΩI hS_pos hS_lt μ_field θ α hα hM_θ hθ_meas hθ_bound
        hd_meas hd_l2 hM_d1 hd_row v w =
      ∫ x in Ω, (nonlocalEnergySpaceToLpOmega hS_pos hS_lt v : X → ℝ) x * f x ∂μ := by
  have hweak := integral_mul_backwardKolmogorovOp_eq_neg_nonlocalBilinForm hdisj hΩI hS_pos hS_lt
    μ_field θ α hα hθ_sa hM_θ hθ_meas hθ_bound hd_meas hd_l2 hM_d1 hd_row v w hv_rep hw_rep
    hv_I hw_I hF₁ hG₁ hF₂ hG₂ hF₃ hG₃
  have hv_Ω : v_fn =ᵐ[μ.restrict Ω]
      (nonlocalEnergySpaceToLpOmega hS_pos hS_lt v : X → ℝ) :=
    (hv_rep.filter_mono (ae_mono (Measure.restrict_mono subset_union_left le_rfl))).trans
      (nonlocalEnergySpaceToLpOmega_ae_eq_toLpS hS_pos hS_lt v).symm
  have hleft : ∫ x in Ω, v_fn x * backwardKolmogorovOp μ (Ω ∪ Ω_I) μ_field θ α w_fn x ∂μ =
      -∫ x in Ω, (nonlocalEnergySpaceToLpOmega hS_pos hS_lt v : X → ℝ) x * f x ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hv_Ω, hpde] with x hvx hpx
    rw [hvx, hpx]
    ring
  linarith

end CoercivityAndExitMoments

/-! ### Part 4: Constructive parabolic semigroup from `IsCoercive B` -/

section ParabolicSemigroup

open TauCeti.Semigroups

private lemma abs_integral_abs_sub_integral_abs_le
    {X : Type*} [MeasurableSpace X] {Ω : Set X} {μ : Measure X}
    (hΩ_lt : μ Ω < ⊤) (g₁ g₂ : Lp ℝ 2 (μ.restrict Ω)) :
    |∫ x in Ω, |g₁ x| ∂μ - ∫ x in Ω, |g₂ x| ∂μ| ≤ Real.sqrt (μ.real Ω) * ‖g₁ - g₂‖ := by
  by_cases hΩ0 : μ Ω = 0
  · simp [Measure.restrict_eq_zero.mpr hΩ0, Measure.real_def, hΩ0]
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ_lt⟩
  have h1 : Integrable (fun x ↦ |g₁ x|) (μ.restrict Ω) :=
    ((Lp.memLp g₁).integrable one_le_two).abs
  have h2 : Integrable (fun x ↦ |g₂ x|) (μ.restrict Ω) :=
    ((Lp.memLp g₂).integrable one_le_two).abs
  have hdiff : Integrable (fun x ↦ |g₁ x - g₂ x|) (μ.restrict Ω) :=
    ((Lp.memLp (g₁ - g₂)).integrable one_le_two).abs.congr
      (Lp.coeFn_sub g₁ g₂ |>.mono fun x hx ↦ by
        simp only [Pi.sub_apply] at hx
        dsimp only
        rw [hx])
  have h1_mem : MemLp (fun _ : X ↦ (1 : ℝ)) 2 (μ.restrict Ω) := memLp_const 1
  have h1_norm : (eLpNorm (fun _ : X ↦ (1 : ℝ)) 2 (μ.restrict Ω)).toReal =
      Real.sqrt (μ.real Ω) := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    rw [eLpNorm_const (1 : ℝ) h2ne (by simpa using hΩ0), Measure.restrict_apply_univ,
      ENNReal.toReal_ofNat, eNorm_one, one_mul, ← ENNReal.toReal_rpow, ← Measure.real_def,
      Real.sqrt_eq_rpow]
  have hcs := integral_norm_mul_le_norm_Lp h1_mem (Lp.memLp (g₁ - g₂))
  rw [h1_norm] at hcs
  calc |∫ x in Ω, |g₁ x| ∂μ - ∫ x in Ω, |g₂ x| ∂μ|
      = ‖∫ x in Ω, (|g₁ x| - |g₂ x|) ∂μ‖ := by
        rw [integral_sub h1 h2, Real.norm_eq_abs]
    _ ≤ ∫ x in Ω, ‖|g₁ x| - |g₂ x|‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ω, |g₁ x - g₂ x| ∂μ := by
        refine integral_mono_ae ((h1.sub h2).norm) hdiff (.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_abs_sub_abs_le_abs_sub (g₁ x) (g₂ x)
    _ = ∫ x in Ω, ‖(1 : ℝ)‖ * ‖(g₁ - g₂ : Lp ℝ 2 (μ.restrict Ω)) x‖ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub g₁ g₂] with x hx
        simp only [Pi.sub_apply] at hx
        rw [norm_one, one_mul, Real.norm_eq_abs, hx]
    _ ≤ Real.sqrt (μ.real Ω) * (eLpNorm ((g₁ - g₂ : Lp ℝ 2 (μ.restrict Ω)) : X → ℝ) 2
          (μ.restrict Ω)).toReal := hcs
    _ = Real.sqrt (μ.real Ω) * ‖g₁ - g₂‖ := by simp only [Lp.norm_def]

/-- Automatic `DenseRange` of `nonlocalEnergySpaceToLpOmega` when the kernel has bounded
$L^2$-degree on `S × S` (via the continuous linear equivalence `nonlocalEnergySpaceEquivLp`). -/
theorem denseRange_nonlocalEnergySpaceToLpOmega_of_degree_bound
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {C : ℝ} (hC : 0 ≤ C)
    (hdeg1 : ∀ᵐ x ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ y in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C)
    (hdeg2 : ∀ᵐ y ∂μ.restrict (Ω ∪ Ω_I),
      ∫⁻ x in Ω ∪ Ω_I, ‖α x y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal C) :
    DenseRange (nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt) := by
  let e := nonlocalEnergySpaceEquivLp hdisj hΩ hS_pos hS_lt hα_meas hC hdeg1 hdeg2
  refine Function.Surjective.denseRange fun u ↦ ⟨e.symm u, ?_⟩
  rw [← nonlocalEnergySpaceEquivLp_apply hdisj hΩ hS_pos hS_lt hα_meas hC hdeg1 hdeg2]
  exact e.apply_symm_apply u

/-- Automatic `DenseRange` of `nonlocalEnergySpaceToLpOmega` when `‖α(x, y)‖ ≤ M` on `S × S`. -/
theorem denseRange_nonlocalEnergySpaceToLpOmega_of_bound
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hdisj : Disjoint Ω Ω_I) (hΩ : MeasurableSet Ω)
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    (hS_meas : MeasurableSet (Ω ∪ Ω_I))
    (hα_meas : AEStronglyMeasurable (Function.uncurry α)
      ((μ.restrict (Ω ∪ Ω_I)).prod (μ.restrict (Ω ∪ Ω_I))))
    {M : ℝ} (hM : 0 ≤ M) (hα_bdd : ∀ x ∈ Ω ∪ Ω_I, ∀ y ∈ Ω ∪ Ω_I, ‖α x y‖ ≤ M) :
    DenseRange (nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt) := by
  let e := nonlocalEnergySpaceEquivLpOfBound hdisj hΩ hS_pos hS_lt hS_meas hα_meas hM hα_bdd
  refine Function.Surjective.denseRange fun u ↦ ⟨e.symm u, ?_⟩
  rw [← nonlocalEnergySpaceEquivLpOfBound_apply hdisj hΩ hS_pos hS_lt hS_meas hα_meas hM hα_bdd]
  exact e.apply_symm_apply u

/-- **Strongly continuous contraction semigroup on $L^2(\Omega)$ generated by a coercive form $B$**:
given `hB : IsCoercive B` on `V = NonlocalEnergySpace Ω Ω_I μ α` and dense embedding
`J = nonlocalEnergySpaceToLpOmega hS_pos hS_lt : V →L[ℝ] L²(Ω)`, `IsCoercive.formSemigroup`
constructs the parabolic evolution semigroup $e^{-t\mathcal{A}}$. -/
def nonlocalParabolicSemigroup
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B)
    (hJ : DenseRange (nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt)) :
    ContractionSemigroup (Lp ℝ 2 (μ.restrict Ω)) :=
  let : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
    completeSpace_nonlocalEnergySpace hS_pos hS_lt
  hB.formSemigroup hJ

/-- **Derived $L^2(\Omega)$ energy dissipation identity on the generator domain**: for any initial
datum $x_0$ in the generator domain of `nonlocalParabolicSemigroup`, the semigroup orbit
$t \mapsto S(t)x_0$ lies in `V` at every $t \ge 0$ and satisfies
$\frac{d}{dt}\|S(t)x_0\|_{L^2(\Omega)}^2 = -2\,B(u_t, u_t)$ within $[0, \infty)$. -/
theorem nonlocalParabolicSemigroup_hasDerivWithinAt_norm_sq
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    (hB : IsCoercive B)
    (hJ : DenseRange (nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt))
    (x₀ : (nonlocalParabolicSemigroup hS_pos hS_lt hB hJ).toStronglyContinuousSemigroup.domain)
    {t : ℝ} (ht : 0 ≤ t) :
    let S := nonlocalParabolicSemigroup hS_pos hS_lt hB hJ
    ∃ u : NonlocalEnergySpace Ω Ω_I μ α,
      nonlocalEnergySpaceToLpOmega hS_pos hS_lt u = S.realOperator t (x₀ : Lp ℝ 2 (μ.restrict Ω)) ∧
      HasDerivWithinAt
        (fun s : ℝ ↦ ‖S.realOperator s (x₀ : Lp ℝ 2 (μ.restrict Ω))‖ ^ 2)
        (-2 * B u u) (Set.Ici 0) t := by
  let : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
    completeSpace_nonlocalEnergySpace hS_pos hS_lt
  let J := nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt
  let S := nonlocalParabolicSemigroup hS_pos hS_lt hB hJ
  have hS_eq :
      S.toStronglyContinuousSemigroup = (hB.formSemigroup hJ).toStronglyContinuousSemigroup :=
  by rfl
  have ht_dom_S : S.realOperator t (x₀ : Lp ℝ 2 (μ.restrict Ω)) ∈
      S.toStronglyContinuousSemigroup.domain :=
    S.toStronglyContinuousSemigroup.realOperator_mem_domain x₀.2
  have ht_dom : S.realOperator t (x₀ : Lp ℝ 2 (μ.restrict Ω)) ∈ (hB.formGenerator J).domain := by
    rw [← hB.formSemigroup_domain hJ]
    exact ht_dom_S
  obtain ⟨u, hu_eq, hu_var⟩ :=
    hB.exists_apply_eq_forall_apply_eq_inner hJ ⟨S.realOperator t (x₀ : _), ht_dom⟩
  have h_orb := S.toStronglyContinuousSemigroup.realOperator_hasDerivWithinAt_Ici x₀ ht
  have hgen_eq :
      S.toStronglyContinuousSemigroup.generator
          ⟨S.realOperator t (x₀ : Lp ℝ 2 (μ.restrict Ω)), by
            rw [S.toStronglyContinuousSemigroup.generator_domain]
            exact ht_dom_S⟩ =
        hB.formGenerator J ⟨S.realOperator t (x₀ : Lp ℝ 2 (μ.restrict Ω)), ht_dom⟩ :=
    hB.formSemigroup_generator_apply hJ _ ht_dom
  have h_sq := h_orb.norm_sq
  rw [hgen_eq] at h_sq
  have hderiv_eq :
      2 * ⟪S.realOperator t (x₀ : Lp ℝ 2 (μ.restrict Ω)),
          hB.formGenerator J ⟨S.realOperator t (x₀ : Lp ℝ 2 (μ.restrict Ω)), ht_dom⟩⟫_ℝ =
        -2 * B u u := by
    have hBuu := hu_var u
    rw [hu_eq, inner_neg_left, real_inner_comm] at hBuu
    linarith
  exact ⟨u, hu_eq, hderiv_eq ▸ h_sq⟩

/-- **Exponential $L^2(\Omega)$ survival decay for the constructed parabolic semigroup**: for any
`hcoerc : ∀ v, c * ‖v‖ * ‖v‖ ≤ B v v` ($c > 0$), dense `J = nonlocalEnergySpaceToLpOmega`, and
arbitrary initial datum `f : L²(Ω)`, the semigroup orbit satisfies
$\|S(t)f\|_{L^2(\Omega)} \le e^{-\lambda_0 t} \|f\|_{L^2(\Omega)}$ for all $t \ge 0$, where
$\lambda_0 = c\,\mu(\Omega \cup \Omega_{\mathcal{I}}) > 0$. -/
theorem nonlocalParabolicSemigroup_exponential_decay_L2
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, c * ‖v‖ * ‖v‖ ≤ B v v)
    (hJ : DenseRange (nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt))
    (f : Lp ℝ 2 (μ.restrict Ω)) {t : ℝ} (ht : 0 ≤ t) :
    let S := nonlocalParabolicSemigroup hS_pos hS_lt ⟨c, hc, hcoerc⟩ hJ
    let lam₀ := c * μ.real (Ω ∪ Ω_I)
    ‖S.realOperator t f‖ ^ 2 ≤ Real.exp (-2 * lam₀ * t) * ‖f‖ ^ 2 ∧
      ‖S.realOperator t f‖ ≤ Real.exp (-lam₀ * t) * ‖f‖ := by
  let : CompleteSpace (NonlocalEnergySpace Ω Ω_I μ α) :=
    completeSpace_nonlocalEnergySpace hS_pos hS_lt
  let hB : IsCoercive B := ⟨c, hc, hcoerc⟩
  let J := nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt
  let S := nonlocalParabolicSemigroup hS_pos hS_lt hB hJ
  have ha_pos : 0 < μ.real (Ω ∪ Ω_I) := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  set lam₀ := c * μ.real (Ω ∪ Ω_I)
  have hB_ge : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, lam₀ * ‖J v‖ ^ 2 ≤ B v v := by
    intro v
    have hnorm := norm_nonlocalEnergySpaceToLpOmega_le hS_pos hS_lt v
    have hsq : ‖J v‖ ^ 2 ≤ (μ.real (Ω ∪ Ω_I))⁻¹ * ‖v‖ ^ 2 := by
      have h1 : ‖J v‖ ^ 2 ≤ ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ) * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hr : ((μ.real (Ω ∪ Ω_I)) ^ (-1 / 2 : ℝ)) ^ 2 = (μ.real (Ω ∪ Ω_I))⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le,
          show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      rw [mul_pow, hr] at h1
      exact h1
    calc lam₀ * ‖J v‖ ^ 2
        ≤ (c * μ.real (Ω ∪ Ω_I)) * ((μ.real (Ω ∪ Ω_I))⁻¹ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hc.le ha_pos.le)
      _ = c * ‖v‖ * ‖v‖ := by field_simp [ha_pos.ne']
      _ ≤ B v v := hcoerc v
  have h_dom_decay : ∀ x₀ ∈ S.toStronglyContinuousSemigroup.domain,
      ‖S.realOperator t x₀‖ ≤ Real.exp (-lam₀ * t) * ‖x₀‖ := by
    intro x₀ hx₀
    let x' : S.toStronglyContinuousSemigroup.domain := ⟨x₀, hx₀⟩
    let E_L2 : ℝ → ℝ := fun s ↦ ‖S.realOperator s x₀‖ ^ 2
    let Φ : ℝ → ℝ := fun s ↦ Real.exp (2 * lam₀ * s) * E_L2 s
    let u_of : ℝ → NonlocalEnergySpace Ω Ω_I μ α := fun s ↦
      if hs : 0 ≤ s then
        (nonlocalParabolicSemigroup_hasDerivWithinAt_norm_sq hS_pos hS_lt hB hJ x' hs).choose
      else 0
    have hΦ_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt Φ
          (Real.exp (2 * lam₀ * s) * (2 * lam₀ * E_L2 s - 2 * B (u_of s) (u_of s)))
          (Set.Ici 0) s := by
      intro s hs
      have hs' : 0 ≤ s := hs
      have hspec :=
        (nonlocalParabolicSemigroup_hasDerivWithinAt_norm_sq hS_pos hS_lt hB hJ x' hs').choose_spec
      have hu_deriv : HasDerivWithinAt E_L2 (-2 * B (u_of s) (u_of s)) (Set.Ici 0) s := by
        simp only [E_L2, u_of, hs', ↓reduceDIte]
        exact hspec.2
      have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (2 * lam₀ * r))
          (Real.exp (2 * lam₀ * s) * (2 * lam₀)) (Set.Ici 0) s :=
        (((hasDerivAt_id' s).const_mul (2 * lam₀)).exp.hasDerivWithinAt).congr_deriv (by ring)
      exact (hexp.mul hu_deriv).congr_deriv (by ring)
    have hΦ_cont : ContinuousOn Φ (Set.Ici 0) :=
      (((continuous_const.mul continuous_id).rexp).mul
        ((S.toStronglyContinuousSemigroup.continuous_realOperator_apply x₀).norm.pow
          2)).continuousOn
    have hΦ_anti : AntitoneOn Φ (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hΦ_cont
        (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ ?_
      have hs' : 0 ≤ s := interior_subset hs
      have hspec :=
        (nonlocalParabolicSemigroup_hasDerivWithinAt_norm_sq hS_pos hS_lt hB hJ x'
          hs').choose_spec
      have hu_eq : J (u_of s) = S.realOperator s x₀ := by
        simp only [u_of, hs', ↓reduceDIte]
        exact hspec.1
      have hle : 2 * lam₀ * E_L2 s - 2 * B (u_of s) (u_of s) ≤ 0 := by
        have hBs := hB_ge (u_of s)
        rw [hu_eq] at hBs
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
    have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti self_mem_Ici ht ht
    have hexp_pos : 0 < Real.exp (2 * lam₀ * t) := Real.exp_pos _
    have hE_sq : E_L2 t ≤ Real.exp (-2 * lam₀ * t) * E_L2 0 := by
      simp only [Φ, mul_zero, Real.exp_zero, one_mul] at hΦ_le
      calc E_L2 t = (Real.exp (2 * lam₀ * t))⁻¹ * (Real.exp (2 * lam₀ * t) * E_L2 t) := by
            field_simp [hexp_pos.ne']
        _ ≤ (Real.exp (2 * lam₀ * t))⁻¹ * E_L2 0 :=
            mul_le_mul_of_nonneg_left hΦ_le (inv_nonneg.mpr hexp_pos.le)
        _ = Real.exp (-2 * lam₀ * t) * E_L2 0 := by
            rw [← Real.exp_neg, show -(2 * lam₀ * t) = -2 * lam₀ * t by ring]
    have hE0 : E_L2 0 = ‖x₀‖ ^ 2 := by
      simp [E_L2]
    have hmul_sq : ‖S.realOperator t x₀‖ ^ 2 ≤ (Real.exp (-lam₀ * t) * ‖x₀‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-lam₀ * t) = -2 * lam₀ * t by ring,
        ← hE0]
      exact hE_sq
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp hmul_sq
  have h_dense : Dense (S.toStronglyContinuousSemigroup.domain : Set (Lp ℝ 2 (μ.restrict Ω))) := by
    rw [show (S.toStronglyContinuousSemigroup.domain : Set (Lp ℝ 2 (μ.restrict Ω))) =
        ((hB.formGenerator J).domain : Set (Lp ℝ 2 (μ.restrict Ω))) from
      congrArg SetLike.coe (hB.formSemigroup_domain hJ)]
    exact hB.dense_formGenerator_domain hJ
  have h_closed : IsClosed {g : Lp ℝ 2 (μ.restrict Ω) |
      ‖S.realOperator t g‖ ≤ Real.exp (-lam₀ * t) * ‖g‖} :=
    isClosed_le (S.realOperator t).continuous.norm (continuous_const.mul continuous_norm)
  have hf_norm : ‖S.realOperator t f‖ ≤ Real.exp (-lam₀ * t) * ‖f‖ := by
    have hsub : (Set.univ : Set (Lp ℝ 2 (μ.restrict Ω))) ⊆
        {g | ‖S.realOperator t g‖ ≤ Real.exp (-lam₀ * t) * ‖g‖} := by
      rw [← h_dense.closure_eq]
      exact h_closed.closure_subset_iff.mpr h_dom_decay
    exact hsub (Set.mem_univ f)
  have hf_sq : ‖S.realOperator t f‖ ^ 2 ≤ Real.exp (-2 * lam₀ * t) * ‖f‖ ^ 2 := by
    have h1 : ‖S.realOperator t f‖ ^ 2 ≤ (Real.exp (-lam₀ * t) * ‖f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hf_norm 2
    refine h1.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-lam₀ * t) = -2 * lam₀ * t by ring]
  exact ⟨hf_sq, hf_norm⟩

/-- **Exponential $L^1(\Omega)$ survival decay for the constructed parabolic semigroup** under
$\mu(\Omega) < \infty$. -/
theorem nonlocalParabolicSemigroup_exponential_decay_L1
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, c * ‖v‖ * ‖v‖ ≤ B v v)
    (hJ : DenseRange (nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt))
    (f : Lp ℝ 2 (μ.restrict Ω)) {t : ℝ} (ht : 0 ≤ t) :
    let S := nonlocalParabolicSemigroup hS_pos hS_lt ⟨c, hc, hcoerc⟩ hJ
    let lam₀ := c * μ.real (Ω ∪ Ω_I)
    ∫ x in Ω, |(S.realOperator t f : X → ℝ) x| ∂μ ≤
      Real.sqrt (μ.real Ω) * ‖f‖ * Real.exp (-lam₀ * t) := by
  by_cases hΩ0 : μ Ω = 0
  · simp [Measure.restrict_eq_zero.mpr hΩ0, Measure.real_def, hΩ0]
  have hΩ_lt : μ Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_union_left) hS_lt
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ_lt⟩
  let S := nonlocalParabolicSemigroup hS_pos hS_lt ⟨c, hc, hcoerc⟩ hJ
  let g := S.realOperator t f
  have h1_mem : MemLp (fun _ : X ↦ (1 : ℝ)) 2 (μ.restrict Ω) := memLp_const 1
  have h1_norm : (eLpNorm (fun _ : X ↦ (1 : ℝ)) 2 (μ.restrict Ω)).toReal =
      Real.sqrt (μ.real Ω) := by
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    rw [eLpNorm_const (1 : ℝ) h2ne (by simpa using hΩ0), Measure.restrict_apply_univ,
      ENNReal.toReal_ofNat, eNorm_one, one_mul, ← ENNReal.toReal_rpow, ← Measure.real_def,
      Real.sqrt_eq_rpow]
  have hcs := integral_norm_mul_le_norm_Lp h1_mem (Lp.memLp g)
  rw [h1_norm] at hcs
  have hL1 : ∫ x in Ω, |g x| ∂μ ≤ Real.sqrt (μ.real Ω) * ‖g‖ := by
    calc ∫ x in Ω, |g x| ∂μ
        = ∫ x in Ω, ‖(1 : ℝ)‖ * ‖g x‖ ∂μ :=
          integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
      _ ≤ Real.sqrt (μ.real Ω) * (eLpNorm (g : X → ℝ) 2 (μ.restrict Ω)).toReal := hcs
      _ = Real.sqrt (μ.real Ω) * ‖g‖ := by simp only [Lp.norm_def]
  have hL2 := (nonlocalParabolicSemigroup_exponential_decay_L2 hS_pos hS_lt hc hcoerc hJ f ht).2
  calc ∫ x in Ω, |g x| ∂μ
      ≤ Real.sqrt (μ.real Ω) * ‖g‖ := hL1
    _ ≤ Real.sqrt (μ.real Ω) * (Real.exp (-(c * μ.real (Ω ∪ Ω_I)) * t) * ‖f‖) := by gcongr
    _ = Real.sqrt (μ.real Ω) * ‖f‖ * Real.exp (-(c * μ.real (Ω ∪ Ω_I)) * t) := by ring

/-- **Finiteness of all exit-time moments in $L^1(0, \infty; L^1(\Omega))$ for the constructed
parabolic semigroup**: for every order $k \ge 1$ and arbitrary $f \in L^2(\Omega)$,
$(k : \mathbb{R}) t^{k - 1} \int_\Omega |(S(t)f)(x)|\,d\mu(x)$ is integrable on $(0, \infty)$
(measurability is proved automatically from orbit continuity). -/
theorem nonlocalParabolicSemigroup_integrableOn_moment_L1
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, c * ‖v‖ * ‖v‖ ≤ B v v)
    (hJ : DenseRange (nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt))
    (f : Lp ℝ 2 (μ.restrict Ω)) {k : ℕ} (hk : 1 ≤ k) :
    let S := nonlocalParabolicSemigroup hS_pos hS_lt ⟨c, hc, hcoerc⟩ hJ
    IntegrableOn
      (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * ∫ x in Ω, |(S.realOperator t f : X → ℝ) x| ∂μ)
      (Ioi (0 : ℝ)) := by
  let S := nonlocalParabolicSemigroup hS_pos hS_lt ⟨c, hc, hcoerc⟩ hJ
  have hΩ_lt : μ Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_union_left) hS_lt
  have hcont_L1 : Continuous (fun t : ℝ ↦ ∫ x in Ω, |(S.realOperator t f : X → ℝ) x| ∂μ) := by
    have hcont_orb := S.toStronglyContinuousSemigroup.continuous_realOperator_apply f
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    set K : ℝ := Real.sqrt (μ.real Ω) + 1
    have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_orb.continuousAt (x := t₀))
      (ε / K) (div_pos hε hK_pos)
    refine ⟨δ, hδ_pos, fun {t₁} ht ↦ ?_⟩
    have hdist := abs_integral_abs_sub_integral_abs_le hΩ_lt
      (S.realOperator t₁ f) (S.realOperator t₀ f)
    have hd := hδ ht
    rw [dist_eq_norm] at hd
    rw [Real.dist_eq]
    calc |∫ x in Ω, |(S.realOperator t₁ f : X → ℝ) x| ∂μ -
          ∫ x in Ω, |(S.realOperator t₀ f : X → ℝ) x| ∂μ|
        ≤ Real.sqrt (μ.real Ω) * ‖S.realOperator t₁ f - S.realOperator t₀ f‖ := hdist
      _ ≤ K * ‖S.realOperator t₁ f - S.realOperator t₀ f‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hd hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have ha_pos : 0 < μ.real (Ω ∪ Ω_I) := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  set lam₀ := c * μ.real (Ω ∪ Ω_I)
  set C₀ := Real.sqrt (μ.real Ω) * ‖f‖
  have hdom := integrableOn_pow_mul_exp_neg (C₀ := C₀)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (mul_pos hc ha_pos) hk
  refine hdom.mono' ?_ ?_
  · exact ((continuous_const.mul (continuous_id.pow (k - 1))).mul hcont_L1).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hL1 :=
      nonlocalParabolicSemigroup_exponential_decay_L1 hS_pos hS_lt hc hcoerc hJ f ht_pos.le
    dsimp only at hL1 ⊢
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hk_pos.le (pow_nonneg ht_pos.le _))
      (integral_nonneg fun _ ↦ abs_nonneg _))]
    calc (k : ℝ) * t ^ (k - 1) * ∫ x in Ω, |(S.realOperator t f : X → ℝ) x| ∂μ
        ≤ (k : ℝ) * t ^ (k - 1) * (C₀ * Real.exp (-lam₀ * t)) := by gcongr
      _ = ((k : ℝ) * C₀) * (t ^ (k - 1) * Real.exp (-lam₀ * t)) := by ring

/-- **Pointwise exit-time moment finiteness almost everywhere on $\Omega$ for the constructed
parabolic semigroup**: if a jointly measurable kernel $p(x, t)$ represents
`S.realOperator t f` on $\Omega$ for each $t > 0$, then for $\mu|_\Omega$-a.e. $x \in \Omega$,
$t \mapsto k\,t^{k - 1}\,|p(x, t)|$ is integrable on $(0, \infty)$ and `exitMoment p k` is
`IntegrableOn` over $\Omega$. -/
theorem nonlocalParabolicSemigroup_ae_integrableOn_exitMoment
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {Ω Ω_I : Set X} {μ : Measure X} [SFinite μ] {α : X → X → H}
    (hS_pos : 0 < μ (Ω ∪ Ω_I)) (hS_lt : μ (Ω ∪ Ω_I) < ⊤)
    {B : NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] NonlocalEnergySpace Ω Ω_I μ α →L[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : NonlocalEnergySpace Ω Ω_I μ α, c * ‖v‖ * ‖v‖ ≤ B v v)
    (hJ : DenseRange (nonlocalEnergySpaceToLpOmega (α := α) hS_pos hS_lt))
    (f : Lp ℝ 2 (μ.restrict Ω))
    {p : X → ℝ → ℝ}
    (hp_meas : AEStronglyMeasurable (Function.uncurry p)
      ((μ.restrict Ω).prod (volume.restrict (Ioi 0))))
    (hp_rep : ∀ t > (0 : ℝ),
      (fun x ↦ p x t) =ᵐ[μ.restrict Ω]
        ((nonlocalParabolicSemigroup hS_pos hS_lt ⟨c, hc, hcoerc⟩ hJ).realOperator t f : X → ℝ))
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ᵐ x ∂μ.restrict Ω,
        IntegrableOn (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * p x t) (Ioi (0 : ℝ))) ∧
      IntegrableOn (exitMoment p k) Ω μ := by
  let S := nonlocalParabolicSemigroup hS_pos hS_lt ⟨c, hc, hcoerc⟩ hJ
  have hΩ_lt : μ Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_union_left) hS_lt
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ_lt⟩
  have hslice_eq : (fun t : ℝ ↦ ∫ x in Ω, |p x t| ∂μ) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ ∫ x in Ω, |(S.realOperator t f : X → ℝ) x| ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine integral_congr_ae ?_
    filter_upwards [hp_rep t ht] with x hx
    rw [hx]
  have hL1_mom : IntegrableOn
      (fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) * ∫ x in Ω, |p x t| ∂μ) (Ioi 0) :=
    (nonlocalParabolicSemigroup_integrableOn_moment_L1 hS_pos hS_lt hc hcoerc hJ f hk).congr
      (hslice_eq.mono fun t ht ↦ congr_arg ((k : ℝ) * t ^ (k - 1) * ·) ht.symm)
  refine ae_integrableOn_exitMoment_of_moment_L1 hΩ_lt hp_meas (fun t ht ↦ ?_) hk hL1_mom
  exact ((Lp.memLp (S.realOperator t f)).integrable one_le_two).congr (hp_rep t ht).symm

end ParabolicSemigroup

end Papers.arxiv_1411_1817

end
