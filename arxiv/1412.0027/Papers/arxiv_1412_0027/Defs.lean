module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Nevanlinna–Pick–Carathéodory Interpolation and the Takahashi Matrix (`arXiv:1412.0027v2`)

Definitions and foundational analytic results from Sections 1 and 2 of Tran Duc-Anh,
*Une note sur l'article de S. Takahashi* (`main.tex`,
`arXiv:1412.0027v2`, submitted `2014-11-28`, revised `2015-09-03`, public domain `CC0 1.0`).
In Eq. (1) (line 121 of `main.tex`), the prescribed coefficients `c_{ij}` from lines 116–117 are
restored into `HasClosedDiskInterpolation` and `HasDiskInterpolation`, and both closed-disk and
open-disk codomains are formalized and linked by the maximum modulus dichotomy (see `README.md`,
`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_1412_0027.HasClosedDiskInterpolation`,
  `Papers.arxiv_1412_0027.HasDiskInterpolation`: the closed-disk and open-disk
  Nevanlinna–Pick–Carathéodory interpolation problems at nodes `α : Fin N → ℂ` with multiplicities
  `n : Fin N → ℕ` and Taylor coefficients `c : ∀ i : Fin N, Fin (n i) → ℂ`.
* `Papers.arxiv_1412_0027.analyticAt_isBigO_sub_sum_pow_iff_iteratedDeriv`,
  `Papers.arxiv_1412_0027.hasClosedDiskInterpolation_iff_iteratedDeriv`,
  `Papers.arxiv_1412_0027.hasDiskInterpolation_iff_iteratedDeriv`: equivalence between the
  `=O((z - α i) ^ n i)` asymptotic condition and matching normalized iterated derivatives at each
  interior node.
* `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_exists_hasClosedDiskInterpolation`:
  maximum modulus dichotomy relating open-disk and closed-disk solvability via
  `‖c i ⟨0, hi⟩‖ < 1`.
* `Papers.arxiv_1412_0027.takahashiGammaEntry`,
  `Papers.arxiv_1412_0027.takahashiGammaEntry_eq_sum`,
  `Papers.arxiv_1412_0027.hasSum_takahashiGammaEntry_one_sub_mul_conj`,
  `Papers.arxiv_1412_0027.starRingEnd_takahashiGammaEntry`: bivariate Taylor coefficients of
  `(1 - z * conj ζ)⁻¹`, their explicit finite sum, convergent double power-series representation,
  and unconditional conjugate symmetry.
* `Papers.arxiv_1412_0027.takahashiGamma`, `Papers.arxiv_1412_0027.takahashiCoeffBlock`,
  `Papers.arxiv_1412_0027.takahashiCoeffMatrix`, `Papers.arxiv_1412_0027.takahashiMatrix`,
  `Papers.arxiv_1412_0027.takahashiGamma_isHermitian`,
  `Papers.arxiv_1412_0027.takahashiMatrix_isHermitian`,
  `Papers.arxiv_1412_0027.takahashiIndex_card`: the block Gram-type matrix `\Gamma`,
  lower-triangular Toeplitz coefficient matrix `C`, Hermitian Takahashi matrix
  `A = \Gamma - C \Gamma C^*`, and its block-index cardinality `∑ i, n i`.

## Source correspondence

* `main.tex`, Section 1 (Eq. (1), with coefficients `c_{ij}` from
  lines 116–117 restored): `Papers.arxiv_1412_0027.HasClosedDiskInterpolation`,
  `Papers.arxiv_1412_0027.HasDiskInterpolation`,
  `Papers.arxiv_1412_0027.HasDiskInterpolation.hasClosedDiskInterpolation`,
  `Papers.arxiv_1412_0027.hasClosedDiskInterpolation_iff_iteratedDeriv`,
  `Papers.arxiv_1412_0027.hasDiskInterpolation_iff_iteratedDeriv`,
  `Papers.arxiv_1412_0027.exists_hasDiskInterpolation_iff_exists_hasClosedDiskInterpolation`.
* `main.tex`, Section 2 (Eq. (2) and line 144):
  `Papers.arxiv_1412_0027.takahashiGammaEntry`,
  `Papers.arxiv_1412_0027.hasSum_takahashiGammaEntry_one_sub_mul_conj`,
  `Papers.arxiv_1412_0027.starRingEnd_takahashiGammaEntry`,
  `Papers.arxiv_1412_0027.takahashiGamma`, `Papers.arxiv_1412_0027.takahashiCoeffBlock`,
  `Papers.arxiv_1412_0027.takahashiCoeffMatrix`, `Papers.arxiv_1412_0027.takahashiMatrix`,
  `Papers.arxiv_1412_0027.takahashiGamma_isHermitian`,
  `Papers.arxiv_1412_0027.takahashiMatrix_isHermitian`,
  `Papers.arxiv_1412_0027.takahashiIndex_card`.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_1412_0027

/-! ### Section 1: Interpolation Problem and Analytic Equivalences -/

section Interpolation

/-- The Nevanlinna–Pick–Carathéodory interpolation problem with closed-disk target
`Metric.closedBall (0 : ℂ) 1`: `φ : ℂ → ℂ` is complex differentiable on `Metric.ball 0 1`, maps
`Metric.ball 0 1` into `Metric.closedBall 0 1`, and satisfies
`φ z - ∑ j : Fin (n i), c i j * (z - α i) ^ (j : ℕ) = O((z - α i) ^ n i)` as `z → α i`. -/
@[expose] def HasClosedDiskInterpolation {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ)
    (c : ∀ i : Fin N, Fin (n i) → ℂ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
    Set.MapsTo φ (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
    ∀ i : Fin N,
      (fun z : ℂ ↦ φ z - ∑ j : Fin (n i), c i j * (z - α i) ^ (j : ℕ)) =O[𝓝 (α i)]
        fun z : ℂ ↦ (z - α i) ^ n i

/-- Definitional equality for `Papers.arxiv_1412_0027.HasClosedDiskInterpolation`. -/
theorem hasClosedDiskInterpolation_def {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ)
    (c : ∀ i : Fin N, Fin (n i) → ℂ) (φ : ℂ → ℂ) :
    HasClosedDiskInterpolation α n c φ =
      (DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
        ∀ i : Fin N,
          (fun z : ℂ ↦ φ z - ∑ j : Fin (n i), c i j * (z - α i) ^ (j : ℕ)) =O[𝓝 (α i)]
            fun z : ℂ ↦ (z - α i) ^ n i) :=
  rfl

/-- Definitional characterization of `Papers.arxiv_1412_0027.HasClosedDiskInterpolation`. -/
@[simp, grind =]
theorem hasClosedDiskInterpolation_iff {N : ℕ} {α : Fin N → ℂ} {n : Fin N → ℕ}
    {c : ∀ i : Fin N, Fin (n i) → ℂ} {φ : ℂ → ℂ} :
    HasClosedDiskInterpolation α n c φ ↔
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
        ∀ i : Fin N,
          (fun z : ℂ ↦ φ z - ∑ j : Fin (n i), c i j * (z - α i) ^ (j : ℕ)) =O[𝓝 (α i)]
            fun z : ℂ ↦ (z - α i) ^ n i :=
  Iff.rfl

/-- The Nevanlinna–Pick–Carathéodory interpolation problem with open-disk target
`Metric.ball (0 : ℂ) 1`: `φ : ℂ → ℂ` is complex differentiable on `Metric.ball 0 1`, maps
`Metric.ball 0 1` into `Metric.ball 0 1`, and satisfies
`φ z - ∑ j : Fin (n i), c i j * (z - α i) ^ (j : ℕ) = O((z - α i) ^ n i)` as `z → α i`. -/
@[expose] def HasDiskInterpolation {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ)
    (c : ∀ i : Fin N, Fin (n i) → ℂ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
    Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
    ∀ i : Fin N,
      (fun z : ℂ ↦ φ z - ∑ j : Fin (n i), c i j * (z - α i) ^ (j : ℕ)) =O[𝓝 (α i)]
        fun z : ℂ ↦ (z - α i) ^ n i

/-- Definitional equality for `Papers.arxiv_1412_0027.HasDiskInterpolation`. -/
theorem hasDiskInterpolation_def {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ)
    (c : ∀ i : Fin N, Fin (n i) → ℂ) (φ : ℂ → ℂ) :
    HasDiskInterpolation α n c φ =
      (DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
        ∀ i : Fin N,
          (fun z : ℂ ↦ φ z - ∑ j : Fin (n i), c i j * (z - α i) ^ (j : ℕ)) =O[𝓝 (α i)]
            fun z : ℂ ↦ (z - α i) ^ n i) :=
  rfl

/-- Definitional characterization of `Papers.arxiv_1412_0027.HasDiskInterpolation`. -/
@[simp, grind =]
theorem hasDiskInterpolation_iff {N : ℕ} {α : Fin N → ℂ} {n : Fin N → ℕ}
    {c : ∀ i : Fin N, Fin (n i) → ℂ} {φ : ℂ → ℂ} :
    HasDiskInterpolation α n c φ ↔
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
        ∀ i : Fin N,
          (fun z : ℂ ↦ φ z - ∑ j : Fin (n i), c i j * (z - α i) ^ (j : ℕ)) =O[𝓝 (α i)]
            fun z : ℂ ↦ (z - α i) ^ n i :=
  Iff.rfl

/-- Every open-disk interpolant is also a closed-disk interpolant. -/
theorem HasDiskInterpolation.hasClosedDiskInterpolation {N : ℕ} {α : Fin N → ℂ} {n : Fin N → ℕ}
    {c : ∀ i : Fin N, Fin (n i) → ℂ} {φ : ℂ → ℂ} (hφ : HasDiskInterpolation α n c φ) :
    HasClosedDiskInterpolation α n c φ :=
  ⟨hφ.1, hφ.2.1.mono_right Metric.ball_subset_closedBall, hφ.2.2⟩

private lemma iteratedDeriv_taylorPoly {a : ℂ} {m : ℕ} (v : Fin m → ℂ) {k : ℕ} (hk : k < m) :
    iteratedDeriv k (fun z : ℂ ↦ ∑ j : Fin m, v j * (z - a) ^ (j : ℕ)) a =
      (k.factorial : ℂ) * v ⟨k, hk⟩ := by
  have hc : ∀ j ∈ Finset.univ, ContDiffAt ℂ k (fun z : ℂ ↦ v j * (z - a) ^ (j : ℕ)) a :=
    fun j _ ↦ by fun_prop
  rw [iteratedDeriv_fun_sum hc]
  have hterm (j : Fin m) :
      iteratedDeriv k (fun z : ℂ ↦ v j * (z - a) ^ (j : ℕ)) a =
        if j = ⟨k, hk⟩ then (k.factorial : ℂ) * v ⟨k, hk⟩ else 0 := by
    have hcomp := congrFun (iteratedDeriv_comp_sub_const k (fun w : ℂ ↦ w ^ (j : ℕ)) a) a
    rw [iteratedDeriv_const_mul_field, hcomp, sub_self, iteratedDeriv_pow]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk
      simp [Nat.descFactorial_self, mul_comm]
    · have hne : (j : ℕ) ≠ k := fun h ↦ hjk (Fin.ext h)
      obtain hlt | hgt := lt_or_gt_of_ne hne
      · simp [hjk, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      · have hpos : (j : ℕ) - k ≠ 0 := Nat.sub_ne_zero_of_lt hgt
        simp [hjk, zero_pow hpos]
  simp_rw [hterm]
  simp

private lemma isBigO_sub_sum_pow_iff_le_analyticOrderAt {φ : ℂ → ℂ} {a : ℂ} {m : ℕ}
    {v : Fin m → ℂ} (hφ : AnalyticAt ℂ φ a) :
    ((fun z : ℂ ↦ φ z - ∑ j : Fin m, v j * (z - a) ^ (j : ℕ)) =O[𝓝 a]
      fun z : ℂ ↦ (z - a) ^ m) ↔
      (m : ℕ∞) ≤ analyticOrderAt (fun z : ℂ ↦ φ z - ∑ j : Fin m, v j * (z - a) ^ (j : ℕ)) a := by
  let P : ℂ → ℂ := fun z ↦ ∑ j : Fin m, v j * (z - a) ^ (j : ℕ)
  let g : ℂ → ℂ := fun z ↦ φ z - P z
  have hP : AnalyticAt ℂ P a := Finset.analyticAt_fun_sum _ fun j _ ↦ by fun_prop
  have hg : AnalyticAt ℂ g a := hφ.fun_sub hP
  change (g =O[𝓝 a] fun z ↦ (z - a) ^ m) ↔ (m : ℕ∞) ≤ analyticOrderAt g a
  constructor
  · intro hO
    by_contra! hlt
    have hneTop : analyticOrderAt g a ≠ ⊤ := hlt.ne_top
    let r : ℕ := analyticOrderNatAt g a
    have hrm : r < m := by
      have hr : (r : ℕ∞) = analyticOrderAt g a := Nat.cast_analyticOrderNatAt hneTop
      exact_mod_cast hr ▸ hlt
    have hΘ : g =Θ[𝓝 a] fun z ↦ (z - a) ^ r := hg.isTheta_pow_sub hneTop
    have hO_rm : (fun z : ℂ ↦ (z - a) ^ r) =O[𝓝 a] fun z : ℂ ↦ (z - a) ^ m :=
      hΘ.symm.isBigO.trans hO
    have ho_mr : (fun z : ℂ ↦ (z - a) ^ m) =o[𝓝 a] fun z : ℂ ↦ (z - a) ^ r := by
      rw [← isLittleO_norm_left, ← isLittleO_norm_right]
      simpa only [norm_pow] using isLittleO_pow_sub_pow_sub a hrm
    have ho_rr : (fun z : ℂ ↦ (z - a) ^ r) =o[𝓝 a] fun z : ℂ ↦ (z - a) ^ r :=
      hO_rm.trans_isLittleO ho_mr
    have hzero : ∀ᶠ z in 𝓝 a, (z - a) ^ r = 0 := by
      filter_upwards [ho_rr.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
      by_contra hnz
      have hpos : 0 < ‖(z - a) ^ r‖ := norm_pos_iff.mpr hnz
      linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hzero
    have hzmem : a + (δ / 2 : ℝ) ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hpow0 : (a + (δ / 2 : ℝ) - a) ^ r = 0 := hball hzmem
    have hne : a + (δ / 2 : ℝ) - a ≠ 0 := by
      rw [add_sub_cancel_left, Complex.ofReal_ne_zero]
      exact (half_pos hδ).ne'
    exact (pow_ne_zero r hne) hpow0
  · intro hle
    obtain ⟨h, hh, hfg⟩ := (natCast_le_analyticOrderAt hg).mp hle
    have hO_h : h =O[𝓝 a] fun _ : ℂ ↦ (1 : ℂ) :=
      hh.continuousAt.tendsto.isBigO_one ℂ
    have hO_prod : (fun z : ℂ ↦ (z - a) ^ m * h z) =O[𝓝 a] fun z : ℂ ↦ (z - a) ^ m * 1 :=
      (isBigO_refl _ _).mul hO_h
    have hfg' : (fun z : ℂ ↦ (z - a) ^ m * h z) =ᶠ[𝓝 a] g :=
      hfg.mono fun z hz ↦ by simpa [smul_eq_mul] using hz.symm
    exact (hO_prod.congr' hfg' (Eventually.of_forall fun _ ↦ mul_one _))

/-- For a function `φ : ℂ → ℂ` analytic at `a`, matching a Taylor polynomial of degree `< m` up
to `O((z - a) ^ m)` near `a` is equivalent to matching the normalized iterated derivatives
`((j.1.factorial : ℂ)⁻¹) * iteratedDeriv j.1 φ a = v j`. -/
theorem analyticAt_isBigO_sub_sum_pow_iff_iteratedDeriv {φ : ℂ → ℂ} {a : ℂ} {m : ℕ}
    {v : Fin m → ℂ} (hφ : AnalyticAt ℂ φ a) :
    ((fun z : ℂ ↦ φ z - ∑ j : Fin m, v j * (z - a) ^ (j : ℕ)) =O[𝓝 a]
      fun z : ℂ ↦ (z - a) ^ m) ↔
      ∀ j : Fin m, ((j.1.factorial : ℂ)⁻¹) * iteratedDeriv j.1 φ a = v j := by
  let P : ℂ → ℂ := fun z ↦ ∑ j : Fin m, v j * (z - a) ^ (j : ℕ)
  have hP : AnalyticAt ℂ P a := Finset.analyticAt_fun_sum _ fun j _ ↦ by fun_prop
  rw [isBigO_sub_sum_pow_iff_le_analyticOrderAt hφ,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hφ.fun_sub hP)]
  constructor
  · intro h j
    have hj := h j.1 j.2
    rw [iteratedDeriv_fun_sub hφ.contDiffAt hP.contDiffAt, iteratedDeriv_taylorPoly v j.2] at hj
    have hfac : (j.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1)
    rw [sub_eq_zero] at hj
    calc
      ((j.1.factorial : ℂ)⁻¹) * iteratedDeriv j.1 φ a
          = ((j.1.factorial : ℂ)⁻¹) * ((j.1.factorial : ℂ) * v j) := by rw [hj]
      _ = v j := inv_mul_cancel_left₀ hfac (v j)
  · intro h k hk
    have hk' := h ⟨k, hk⟩
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [iteratedDeriv_fun_sub hφ.contDiffAt hP.contDiffAt, iteratedDeriv_taylorPoly v hk,
      sub_eq_zero]
    calc
      iteratedDeriv k φ a = (k.factorial : ℂ) * (((k.factorial : ℂ)⁻¹) * iteratedDeriv k φ a) :=
        (mul_inv_cancel_left₀ hfac _).symm
      _ = (k.factorial : ℂ) * v ⟨k, hk⟩ := by rw [hk']

/-- When every interpolation node `α i` lies in `Metric.ball (0 : ℂ) 1`,
`HasClosedDiskInterpolation` is equivalent to holomorphy on `Metric.ball 0 1`, mapping into
`Metric.closedBall 0 1`, and matching `((j.1.factorial : ℂ)⁻¹) * iteratedDeriv j.1 φ (α i) = c i j`
at every node. -/
theorem hasClosedDiskInterpolation_iff_iteratedDeriv {N : ℕ} {α : Fin N → ℂ} {n : Fin N → ℕ}
    {c : ∀ i : Fin N, Fin (n i) → ℂ} {φ : ℂ → ℂ}
    (hα : ∀ i : Fin N, α i ∈ Metric.ball (0 : ℂ) 1) :
    HasClosedDiskInterpolation α n c φ ↔
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
        ∀ i : Fin N, ∀ j : Fin (n i),
          ((j.1.factorial : ℂ)⁻¹) * iteratedDeriv j.1 φ (α i) = c i j := by
  rw [hasClosedDiskInterpolation_iff]
  refine and_congr_right fun hdiff ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun i ↦ ?_
  exact analyticAt_isBigO_sub_sum_pow_iff_iteratedDeriv
    (hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (hα i)))

/-- When every interpolation node `α i` lies in `Metric.ball (0 : ℂ) 1`, `HasDiskInterpolation`
is equivalent to holomorphy on `Metric.ball 0 1`, mapping into `Metric.ball 0 1`, and matching
`((j.1.factorial : ℂ)⁻¹) * iteratedDeriv j.1 φ (α i) = c i j` at every node. -/
theorem hasDiskInterpolation_iff_iteratedDeriv {N : ℕ} {α : Fin N → ℂ} {n : Fin N → ℕ}
    {c : ∀ i : Fin N, Fin (n i) → ℂ} {φ : ℂ → ℂ}
    (hα : ∀ i : Fin N, α i ∈ Metric.ball (0 : ℂ) 1) :
    HasDiskInterpolation α n c φ ↔
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
        ∀ i : Fin N, ∀ j : Fin (n i),
          ((j.1.factorial : ℂ)⁻¹) * iteratedDeriv j.1 φ (α i) = c i j := by
  rw [hasDiskInterpolation_iff]
  refine and_congr_right fun hdiff ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun i ↦ ?_
  exact analyticAt_isBigO_sub_sum_pow_iff_iteratedDeriv
    (hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (hα i)))

/-- **Maximum modulus dichotomy**: for interpolation nodes `α i ∈ Metric.ball (0 : ℂ) 1`, an
open-disk interpolant exists if and only if a closed-disk interpolant exists and every degree-`0`
prescribed value satisfies `‖c i ⟨0, hi⟩‖ < 1`. -/
theorem exists_hasDiskInterpolation_iff_exists_hasClosedDiskInterpolation {N : ℕ}
    {α : Fin N → ℂ} {n : Fin N → ℕ} {c : ∀ i : Fin N, Fin (n i) → ℂ}
    (hα : ∀ i : Fin N, α i ∈ Metric.ball (0 : ℂ) 1) :
    (∃ φ, HasDiskInterpolation α n c φ) ↔
      (∃ φ, HasClosedDiskInterpolation α n c φ) ∧ ∀ i (hi : 0 < n i), ‖c i ⟨0, hi⟩‖ < 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨⟨φ, hφ.hasClosedDiskInterpolation⟩, fun i hi ↦ ?_⟩
    have hderiv := ((hasDiskInterpolation_iff_iteratedDeriv hα).mp hφ).2.2 i ⟨0, hi⟩
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero] at hderiv
    rw [← hderiv]
    simpa [Metric.mem_ball, dist_zero_right] using hφ.2.1 (hα i)
  · rintro ⟨⟨φ, hφ⟩, hc0⟩
    by_cases hpos : ∃ i : Fin N, 0 < n i
    · obtain ⟨i₀, hi₀⟩ := hpos
      refine ⟨φ, hφ.1, fun z hz ↦ ?_, hφ.2.2⟩
      by_contra hlt
      have hle : ‖φ z‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hφ.2.1 hz
      have hnorm : ‖φ z‖ = 1 :=
        le_antisymm hle (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
      have hmax : IsMaxOn (norm ∘ φ) (Metric.ball 0 1) z := fun w hw ↦ by
        have hwle : ‖φ w‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hφ.2.1 hw
        simpa [Function.comp_apply, hnorm] using hwle
      have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hφ.1 hz hmax
      have heq : φ (α i₀) = φ z := hconst (hα i₀)
      have hderiv := ((hasClosedDiskInterpolation_iff_iteratedDeriv hα).mp hφ).2.2 i₀ ⟨0, hi₀⟩
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero] at hderiv
      have hlt1 : ‖φ (α i₀)‖ < 1 := hderiv ▸ hc0 i₀ hi₀
      linarith [show ‖φ (α i₀)‖ = 1 by rw [heq, hnorm]]
    · push Not at hpos
      have hn0 : ∀ i : Fin N, n i = 0 := fun i ↦ Nat.eq_zero_of_le_zero (hpos i)
      refine ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ Metric.mem_ball_self one_pos, ?_⟩
      intro i
      simpa [hn0 i] using (Asymptotics.isBigO_zero (E' := ℂ) (fun _ : ℂ ↦ (1 : ℂ)) (𝓝 (α i)))

end Interpolation

/-! ### Section 2: Takahashi Kernel Coefficients and Block Matrices -/

section TakahashiKernel

/-- Taylor coefficient $a_{kl}(\alpha, \beta)$ in the bivariate expansion of
$(1 - z \bar{\zeta})^{-1}$ around $(z, \zeta) = (\alpha, \beta)$, defined via the $l$-th
iterated derivative of $w \mapsto w^k / (1 - \alpha w)^{k+1}$ at $\bar{\beta}$. -/
def takahashiGammaEntry (α β : ℂ) (k l : ℕ) : ℂ :=
  ((l.factorial : ℂ)⁻¹) *
    iteratedDeriv l (fun w : ℂ ↦ w ^ k / (1 - α * w) ^ (k + 1)) (starRingEnd ℂ β)

/-- Definitional equality for `Papers.arxiv_1412_0027.takahashiGammaEntry`. -/
theorem takahashiGammaEntry_def (α β : ℂ) (k l : ℕ) :
    takahashiGammaEntry α β k l =
      ((l.factorial : ℂ)⁻¹) *
        iteratedDeriv l (fun w : ℂ ↦ w ^ k / (1 - α * w) ^ (k + 1)) (starRingEnd ℂ β) := by
  rfl

private lemma takahashiGammaEntry_eq_zero_of_one_sub_mul_eq_zero {α β : ℂ}
    (h : 1 - α * starRingEnd ℂ β = 0) (k l : ℕ) : takahashiGammaEntry α β k l = 0 := by
  let w₀ : ℂ := starRingEnd ℂ β
  have hw₀mul : α * w₀ = 1 := sub_eq_zero.mp h |>.symm
  have hα : α ≠ 0 := left_ne_zero_of_mul_eq_one hw₀mul
  have hw₀ : w₀ ≠ 0 := right_ne_zero_of_mul_eq_one hw₀mul
  let f : ℂ → ℂ := fun w ↦ w ^ k / (1 - α * w) ^ (k + 1)
  let U : Set ℂ := {w : ℂ | w ≠ w₀}
  have hUopen : IsOpen U := isOpen_ne
  have hUneq : ∀ w ∈ U, 1 - α * w ≠ 0 := fun w hw h0 ↦ hw (by
    have haw : α * w = α * w₀ := (sub_eq_zero.mp h0).symm.trans hw₀mul.symm
    exact mul_left_cancel₀ hα haw)
  have hrec : ∀ m : ℕ, ∃ P : Polynomial ℂ,
      P.eval w₀ ≠ 0 ∧ iteratedDeriv m f w₀ = 0 ∧
      ∀ w ∈ U, iteratedDeriv m f w = P.eval w / (1 - α * w) ^ (k + m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨Polynomial.X ^ k, by simp [hw₀], ?_, fun w _ ↦ ?_⟩
      · simp [f, w₀, h]
      · simp [f]
    | succ m ih =>
      obtain ⟨P, hP₀, hfw₀, hUeq⟩ := ih
      have hnotCont : ¬ ContinuousAt (iteratedDeriv m f) w₀ := by
        intro hc
        have hlim0 : Tendsto (fun w ↦ (1 - α * w) ^ (k + m + 1) * iteratedDeriv m f w)
            (𝓝[≠] w₀) (𝓝 0) := by
          have h1 : Tendsto (fun w ↦ (1 - α * w) ^ (k + m + 1)) (𝓝 w₀) (𝓝 0) := by
            have hc1 : ContinuousAt (fun w : ℂ ↦ (1 - α * w) ^ (k + m + 1)) w₀ := by fun_prop
            simpa [w₀, h] using hc1.tendsto
          have h2 : Tendsto (iteratedDeriv m f) (𝓝 w₀) (𝓝 0) := by
            simpa [hfw₀] using hc.tendsto
          simpa using (h1.mul h2).mono_left nhdsWithin_le_nhds
        have hlimP : Tendsto (fun w ↦ (1 - α * w) ^ (k + m + 1) * iteratedDeriv m f w)
            (𝓝[≠] w₀) (𝓝 (P.eval w₀)) := by
          have hcP : ContinuousAt (fun w ↦ P.eval w) w₀ := (P.hasDerivAt w₀).continuousAt
          refine (hcP.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          have h1w : 1 - α * w ≠ 0 := hUneq w hw
          rw [hUeq w hw, mul_div_cancel₀ _ (pow_ne_zero _ h1w)]
        exact hP₀ (tendsto_nhds_unique hlimP hlim0)
      have hnotDiff : ¬ DifferentiableAt ℂ (iteratedDeriv m f) w₀ :=
        fun hd ↦ hnotCont hd.continuousAt
      let P' : Polynomial ℂ :=
        Polynomial.derivative P * (1 - Polynomial.C α * Polynomial.X) +
          Polynomial.C ((k + m + 1 : ℕ) : ℂ) * Polynomial.C α * P
      refine ⟨P', ?_, ?_, fun w hw ↦ ?_⟩
      · have hev : P'.eval w₀ = ((k + m + 1 : ℕ) : ℂ) * α * P.eval w₀ := by
          simp [P', w₀, h]
        rw [hev]
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hα) hP₀
      · rw [iteratedDeriv_succ, deriv_zero_of_not_differentiableAt hnotDiff]
      · have heq : iteratedDeriv m f =ᶠ[𝓝 w] fun z ↦ P.eval z / (1 - α * z) ^ (k + m + 1) := by
          filter_upwards [hUopen.mem_nhds hw] with z hz using hUeq z hz
        rw [iteratedDeriv_succ, heq.deriv_eq]
        have h1w : 1 - α * w ≠ 0 := hUneq w hw
        have hlin : HasDerivAt (fun z : ℂ ↦ 1 - α * z) (-α) w := by
          simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id w).const_mul α)
        have hden : HasDerivAt (fun z : ℂ ↦ (1 - α * z) ^ (k + m + 1))
            (((k + m + 1 : ℕ) : ℂ) * (1 - α * w) ^ (k + m) * (-α)) w :=
          hlin.pow (k + m + 1)
        have hdiv := (P.hasDerivAt w).fun_div hden (pow_ne_zero _ h1w)
        rw [hdiv.deriv]
        have hnum : P'.eval w = P.derivative.eval w * (1 - α * w) +
            ((k + m + 1 : ℕ) : ℂ) * α * P.eval w := by
          simp [P']
        rw [hnum]
        field_simp [h1w]
        ring
  obtain ⟨_, _, h0, _⟩ := hrec l
  rw [takahashiGammaEntry_def]
  change ((l.factorial : ℂ)⁻¹) * iteratedDeriv l f w₀ = 0
  rw [h0, mul_zero]

private lemma iteratedDeriv_one_sub_mul_inv_pow {α w₀ : ℂ} (hw₀ : 1 - α * w₀ ≠ 0) (m r : ℕ) :
    iteratedDeriv r (fun w : ℂ ↦ (1 - α * w)⁻¹ ^ m) w₀ =
      (Nat.ascFactorial m r : ℂ) * α ^ r * (1 - α * w₀)⁻¹ ^ (m + r) := by
  let V : Set ℂ := {w : ℂ | 1 - α * w ≠ 0}
  have hVopen : IsOpen V := isOpen_ne.preimage (by fun_prop)
  suffices h : ∀ w ∈ V, iteratedDeriv r (fun u : ℂ ↦ (1 - α * u)⁻¹ ^ m) w =
      (Nat.ascFactorial m r : ℂ) * α ^ r * (1 - α * w)⁻¹ ^ (m + r) from h w₀ hw₀
  induction r with
  | zero =>
    intro w _
    simp [Nat.ascFactorial_zero]
  | succ r ih =>
    intro w hw
    have heq : iteratedDeriv r (fun u : ℂ ↦ (1 - α * u)⁻¹ ^ m) =ᶠ[𝓝 w]
        fun u ↦ (Nat.ascFactorial m r : ℂ) * α ^ r * (1 - α * u)⁻¹ ^ (m + r) := by
      filter_upwards [hVopen.mem_nhds hw] with u hu using ih u hu
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have h1w : 1 - α * w ≠ 0 := hw
    have hinv : HasDerivAt (fun u : ℂ ↦ (1 - α * u)⁻¹) (α * (1 - α * w)⁻¹ ^ 2) w := by
      have hlin : HasDerivAt (fun u : ℂ ↦ 1 - α * u) (-α) w := by
        simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id w).const_mul α)
      convert hlin.inv h1w using 1
      rw [inv_pow]
      ring
    have hpow : HasDerivAt (fun u : ℂ ↦ (1 - α * u)⁻¹ ^ (m + r))
        (((m + r : ℕ) : ℂ) * (1 - α * w)⁻¹ ^ (m + r - 1) * (α * (1 - α * w)⁻¹ ^ 2)) w :=
      hinv.pow (m + r)
    rw [(hpow.const_mul ((Nat.ascFactorial m r : ℂ) * α ^ r)).deriv]
    rw [Nat.ascFactorial_succ]
    rcases Nat.eq_zero_or_pos (m + r) with hmr0 | _
    · simp [hmr0]
    · have hpow_eq : (1 - α * w)⁻¹ ^ (m + r - 1) * (1 - α * w)⁻¹ ^ 2 =
          (1 - α * w)⁻¹ ^ (m + (r + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        (Nat.ascFactorial m r : ℂ) * α ^ r *
            (((m + r : ℕ) : ℂ) * (1 - α * w)⁻¹ ^ (m + r - 1) * (α * (1 - α * w)⁻¹ ^ 2))
            = ((m + r : ℕ) : ℂ) * (Nat.ascFactorial m r : ℂ) * (α ^ r * α) *
                ((1 - α * w)⁻¹ ^ (m + r - 1) * (1 - α * w)⁻¹ ^ 2) := by ring
        _ = (↑((m + r) * Nat.ascFactorial m r) : ℂ) * α ^ (r + 1) *
              (1 - α * w)⁻¹ ^ (m + (r + 1)) := by
            rw [hpow_eq, pow_succ, Nat.cast_mul]

/-- Explicit finite-sum formula for `Papers.arxiv_1412_0027.takahashiGammaEntry` whenever
`1 - α * starRingEnd ℂ β ≠ 0`. -/
theorem takahashiGammaEntry_eq_sum {α β : ℂ} (h : 1 - α * starRingEnd ℂ β ≠ 0) (k l : ℕ) :
    takahashiGammaEntry α β k l =
      ∑ m ∈ Finset.range (min k l + 1),
        (((k + l - m).factorial : ℂ) /
          (((m.factorial * (k - m).factorial * (l - m).factorial : ℕ) : ℂ))) *
          α ^ (l - m) * (starRingEnd ℂ β) ^ (k - m) *
          (1 - α * starRingEnd ℂ β)⁻¹ ^ (k + l - m + 1) := by
  let w₀ : ℂ := starRingEnd ℂ β
  change ((l.factorial : ℂ)⁻¹) * iteratedDeriv l (fun w : ℂ ↦ w ^ k / (1 - α * w) ^ (k + 1)) w₀ =
    ∑ m ∈ Finset.range (min k l + 1),
      (((k + l - m).factorial : ℂ) /
        (((m.factorial * (k - m).factorial * (l - m).factorial : ℕ) : ℂ))) *
        α ^ (l - m) * w₀ ^ (k - m) * (1 - α * w₀)⁻¹ ^ (k + l - m + 1)
  have hfun : (fun w : ℂ ↦ w ^ k / (1 - α * w) ^ (k + 1)) =
      (fun w : ℂ ↦ w ^ k) * (fun w : ℂ ↦ (1 - α * w)⁻¹ ^ (k + 1)) := by
    ext w
    simp [div_eq_mul_inv, inv_pow]
  have hf1 : ContDiffAt ℂ l (fun w : ℂ ↦ w ^ k) w₀ := by fun_prop
  have hf2 : ContDiffAt ℂ l (fun w : ℂ ↦ (1 - α * w)⁻¹ ^ (k + 1)) w₀ := by
    have ha : AnalyticAt ℂ (fun w : ℂ ↦ (1 - α * w)⁻¹ ^ (k + 1)) w₀ :=
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv h).pow (k + 1)
    exact ha.contDiffAt
  rw [hfun, iteratedDeriv_mul hf1 hf2, Finset.mul_sum]
  have hzero : ∀ m ∈ Finset.range (l + 1), m ∉ Finset.range (min k l + 1) →
      ((l.factorial : ℂ)⁻¹) *
        ((l.choose m : ℂ) * iteratedDeriv m (fun w : ℂ ↦ w ^ k) w₀ *
          iteratedDeriv (l - m) (fun w : ℂ ↦ (1 - α * w)⁻¹ ^ (k + 1)) w₀) = 0 := by
    intro m hm hnotin
    rw [Finset.mem_range] at hm hnotin
    have hgt : k < m := by omega
    simp [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right k l))) hzero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hmk : m ≤ k := by omega
  have hml : m ≤ l := by omega
  rw [iteratedDeriv_pow, iteratedDeriv_one_sub_mul_inv_pow h (k + 1) (l - m)]
  have hpow : k + 1 + (l - m) = k + l - m + 1 := by omega
  rw [hpow]
  have hcoeff : ((l.factorial : ℂ)⁻¹) * (l.choose m : ℂ) * (k.descFactorial m : ℂ) *
      ((k + 1).ascFactorial (l - m) : ℂ) =
      ((k + l - m).factorial : ℂ) /
        (((m.factorial * (k - m).factorial * (l - m).factorial : ℕ) : ℂ)) := by
    have hlf : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have hdenom : ((m.factorial * (k - m).factorial * (l - m).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero m.factorial_ne_zero
        (k - m).factorial_ne_zero) (l - m).factorial_ne_zero)
    have hnat1 : l.choose m * m.factorial * (l - m).factorial = l.factorial :=
      Nat.choose_mul_factorial_mul_factorial hml
    have hnat2 : (k - m).factorial * k.descFactorial m = k.factorial :=
      Nat.factorial_mul_descFactorial hmk
    have hnat3 : k.factorial * (k + 1).ascFactorial (l - m) = (k + (l - m)).factorial :=
      Nat.factorial_mul_ascFactorial k (l - m)
    have hklm : k + (l - m) = k + l - m := by omega
    rw [hklm] at hnat3
    have hc1 : (l.choose m : ℂ) * (m.factorial : ℂ) * ((l - m).factorial : ℂ) =
        (l.factorial : ℂ) := by
      exact_mod_cast hnat1
    have hc2 : (k.descFactorial m : ℂ) * ((k - m).factorial : ℂ) = (k.factorial : ℂ) := by
      exact_mod_cast (mul_comm (k - m).factorial (k.descFactorial m) ▸ hnat2)
    have hc3 : (k.factorial : ℂ) * ((k + 1).ascFactorial (l - m) : ℂ) =
        ((k + l - m).factorial : ℂ) := by
      exact_mod_cast hnat3
    rw [eq_div_iff hdenom]
    calc
      ((l.factorial : ℂ)⁻¹) * (l.choose m : ℂ) * (k.descFactorial m : ℂ) *
          ((k + 1).ascFactorial (l - m) : ℂ) *
          (((m.factorial * (k - m).factorial * (l - m).factorial : ℕ) : ℂ))
          = ((l.factorial : ℂ)⁻¹) *
              ((l.choose m : ℂ) * (m.factorial : ℂ) * ((l - m).factorial : ℂ)) *
              ((k.descFactorial m : ℂ) * ((k - m).factorial : ℂ) *
                ((k + 1).ascFactorial (l - m) : ℂ)) := by
            push_cast
            ring
      _ = ((l.factorial : ℂ)⁻¹) * (l.factorial : ℂ) *
            ((k.factorial : ℂ) * ((k + 1).ascFactorial (l - m) : ℂ)) := by
          rw [hc1, hc2]
      _ = ((k + l - m).factorial : ℂ) := by
          rw [inv_mul_cancel₀ hlf, one_mul, hc3]
  calc
    ((l.factorial : ℂ)⁻¹) *
        ((l.choose m : ℂ) * ((k.descFactorial m : ℂ) * w₀ ^ (k - m)) *
          ((Nat.ascFactorial (k + 1) (l - m) : ℂ) * α ^ (l - m) * (1 - α * w₀)⁻¹ ^ (k + l - m + 1)))
        = (((l.factorial : ℂ)⁻¹) * (l.choose m : ℂ) * (k.descFactorial m : ℂ) *
            ((k + 1).ascFactorial (l - m) : ℂ)) *
            α ^ (l - m) * w₀ ^ (k - m) * (1 - α * w₀)⁻¹ ^ (k + l - m + 1) := by ring
    _ = (((k + l - m).factorial : ℂ) /
          (((m.factorial * (k - m).factorial * (l - m).factorial : ℕ) : ℂ))) *
          α ^ (l - m) * w₀ ^ (k - m) * (1 - α * w₀)⁻¹ ^ (k + l - m + 1) := by rw [hcoeff]

/-- Conjugate symmetry of the Takahashi kernel coefficients:
`starRingEnd ℂ (takahashiGammaEntry α β k l) = takahashiGammaEntry β α l k` for all `α, β : ℂ`
and `k, l : ℕ`. -/
theorem starRingEnd_takahashiGammaEntry (α β : ℂ) (k l : ℕ) :
    starRingEnd ℂ (takahashiGammaEntry α β k l) = takahashiGammaEntry β α l k := by
  by_cases h : 1 - α * starRingEnd ℂ β = 0
  · have h' : 1 - β * starRingEnd ℂ α = 0 := by
      have hc := congrArg (starRingEnd ℂ) h
      simpa [mul_comm] using hc
    rw [takahashiGammaEntry_eq_zero_of_one_sub_mul_eq_zero h k l,
      takahashiGammaEntry_eq_zero_of_one_sub_mul_eq_zero h' l k, map_zero]
  · have h' : 1 - β * starRingEnd ℂ α ≠ 0 := by
      intro h0
      apply h
      have hc := congrArg (starRingEnd ℂ) h0
      simpa [mul_comm] using hc
    rw [takahashiGammaEntry_eq_sum h k l, takahashiGammaEntry_eq_sum h' l k, min_comm]
    simp only [map_sum, map_mul, map_div₀, map_pow, map_inv₀, map_sub, map_one, map_natCast,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hkl : k + l - m = l + k - m := by omega
    have hdenom : ((m.factorial * (k - m).factorial * (l - m).factorial : ℕ) : ℂ) =
        ((m.factorial * (l - m).factorial * (k - m).factorial : ℕ) : ℂ) := by
      push_cast
      ring
    rw [hkl, hdenom]
    ring_nf

/-- Bivariate power-series expansion of the Szegő kernel `(1 - z * starRingEnd ℂ ζ)⁻¹` around
`(α, β)` inside the polydisk `‖z - α‖ < (1 - ‖α‖) / 2`, `‖ζ - β‖ < (1 - ‖β‖) / 2`. -/
theorem hasSum_takahashiGammaEntry_one_sub_mul_conj {α β z ζ : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hβ : β ∈ Metric.ball (0 : ℂ) 1)
    (hz : ‖z - α‖ < (1 - ‖α‖) / 2) (hζ : ‖ζ - β‖ < (1 - ‖β‖) / 2) :
    HasSum
      (fun p : ℕ × ℕ ↦
        takahashiGammaEntry α β p.1 p.2 * (z - α) ^ p.1 * (starRingEnd ℂ (ζ - β)) ^ p.2)
      (1 - z * starRingEnd ℂ ζ)⁻¹ := by
  have hα1 : ‖α‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hα
  have hβ1 : ‖β‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hβ
  have h1α : 0 < 1 - ‖α‖ := sub_pos.mpr hα1
  have h1β : 0 < 1 - ‖β‖ := sub_pos.mpr hβ1
  have hz1 : ‖z - α‖ < 1 - ‖α‖ := hz.trans (half_lt_self h1α)
  have hζ1 : ‖ζ - β‖ < 1 - ‖β‖ := hζ.trans (half_lt_self h1β)
  let w : ℂ := starRingEnd ℂ ζ
  let b : ℂ := starRingEnd ℂ β
  have hw_ball : w ∈ Metric.ball b (1 - ‖β‖) := by
    simpa [w, b, Metric.mem_ball, dist_eq_norm, ← map_sub, Complex.norm_conj] using hζ1
  have hw_lt : ‖w‖ < 1 := by
    have htri : ‖w‖ ≤ ‖b‖ + ‖w - b‖ := norm_le_norm_add_norm_sub' w b
    have hwb : ‖w - b‖ < 1 - ‖β‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
    have hb : ‖b‖ = ‖β‖ := Complex.norm_conj β
    linarith
  have hball_lt1 : ∀ u ∈ Metric.ball b (1 - ‖β‖), ‖u‖ < 1 := fun u hu ↦ by
    have htri : ‖u‖ ≤ ‖b‖ + ‖u - b‖ := norm_le_norm_add_norm_sub' u b
    have hub : ‖u - b‖ < 1 - ‖β‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hb : ‖b‖ = ‖β‖ := Complex.norm_conj β
    linarith
  have h1αu : ∀ u : ℂ, ‖u‖ ≤ 1 → 1 - ‖α‖ ≤ ‖1 - α * u‖ := fun u hu ↦ by
    have htri : 1 - ‖α * u‖ ≤ ‖1 - α * u‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (α * u)
    have hle : ‖α * u‖ ≤ ‖α‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg α) hu
    linarith
  have hdiff_k (k : ℕ) :
      DifferentiableOn ℂ (fun u : ℂ ↦ u ^ k / (1 - α * u) ^ (k + 1)) (Metric.ball b (1 - ‖β‖)) := by
    intro u hu
    have hu1 : ‖u‖ < 1 := hball_lt1 u hu
    have h1u : 1 - α * u ≠ 0 := by
      rw [← norm_pos_iff]
      linarith [h1αu u hu1.le]
    exact (((differentiableAt_id.pow k).div
      (((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const α).mul differentiableAt_id)).pow (k + 1))
      (pow_ne_zero _ h1u))).differentiableWithinAt
  have hinner (k : ℕ) :
      HasSum (fun l : ℕ ↦ takahashiGammaEntry α β k l * (z - α) ^ k * (starRingEnd ℂ (ζ - β)) ^ l)
        ((w ^ k / (1 - α * w) ^ (k + 1)) * (z - α) ^ k) := by
    have ht := Complex.hasSum_taylorSeries_on_ball (hdiff_k k) hw_ball
    have hmul := ht.mul_right ((z - α) ^ k)
    refine hmul.congr_fun fun l ↦ ?_
    have hconj : w - b = starRingEnd ℂ (ζ - β) := by
      simp [w, b, map_sub]
    simp only [smul_eq_mul, takahashiGammaEntry_def, b, hconj]
    ring
  have h1αw_pos : 0 < ‖1 - α * w‖ := by linarith [h1αu w hw_lt.le]
  have h1αw_ne : 1 - α * w ≠ 0 := norm_pos_iff.mp h1αw_pos
  have hratio_lt : ‖w * (z - α) / (1 - α * w)‖ < 1 := by
    rw [norm_div, norm_mul, div_lt_one h1αw_pos]
    have h1 : ‖w‖ * ‖z - α‖ ≤ ‖z - α‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hw_lt.le
    linarith [h1αu w hw_lt.le]
  have houter : HasSum (fun k : ℕ ↦ (w ^ k / (1 - α * w) ^ (k + 1)) * (z - α) ^ k)
      (1 - z * w)⁻¹ := by
    have hg := (hasSum_geometric_of_norm_lt_one hratio_lt).mul_left (1 - α * w)⁻¹
    have hval : (1 - α * w)⁻¹ * (1 - w * (z - α) / (1 - α * w))⁻¹ = (1 - z * w)⁻¹ := by
      have h1zw : 1 - z * w ≠ 0 := by
        intro h0
        have heq : z * w = 1 := sub_eq_zero.mp h0 |>.symm
        have hz_lt1 : ‖z‖ < 1 := by
          have htri : ‖z‖ ≤ ‖α‖ + ‖z - α‖ := norm_le_norm_add_norm_sub' z α
          linarith
        have hnorm : ‖z * w‖ < 1 := by
          rw [norm_mul]
          calc
            ‖z‖ * ‖w‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hw_lt.le (norm_nonneg z)
            _ < 1 := by simpa using hz_lt1
        linarith [show ‖z * w‖ = 1 by rw [heq, norm_one]]
      field_simp [h1αw_ne, h1zw]
      ring
    rw [hval] at hg
    refine hg.congr_fun fun k ↦ ?_
    rw [div_pow, mul_pow, pow_succ]
    field_simp [h1αw_ne]
  let R : ℝ := (1 - ‖β‖) / 2
  have hR_pos : 0 < R := half_pos h1β
  have hR_lt : R < 1 - ‖β‖ := half_lt_self h1β
  have hentry_bound (k l : ℕ) :
      ‖takahashiGammaEntry α β k l‖ ≤ (1 - ‖α‖)⁻¹ ^ (k + 1) / R ^ l := by
    have hdiff_cl : DiffContOnCl ℂ (fun u : ℂ ↦ u ^ k / (1 - α * u) ^ (k + 1))
        (Metric.ball b R) :=
      (hdiff_k k).diffContOnCl_ball (Metric.closedBall_subset_ball hR_lt)
    have hsphere : ∀ u ∈ Metric.sphere b R,
        ‖u ^ k / (1 - α * u) ^ (k + 1)‖ ≤ (1 - ‖α‖)⁻¹ ^ (k + 1) := by
      intro u hu
      have hu_ball : u ∈ Metric.ball b (1 - ‖β‖) :=
        Metric.closedBall_subset_ball hR_lt (Metric.sphere_subset_closedBall hu)
      have hu1 : ‖u‖ < 1 := hball_lt1 u hu_ball
      have h1u : 1 - ‖α‖ ≤ ‖1 - α * u‖ := h1αu u hu1.le
      rw [norm_div, norm_pow, norm_pow, inv_pow, ← one_div]
      refine div_le_div₀ (by positivity) (pow_le_one₀ (norm_nonneg u) hu1.le)
        (pow_pos h1α _) (pow_le_pow_left₀ h1α.le h1u _)
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      l hR_pos hdiff_cl hsphere
    have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr l.factorial_pos
    rw [takahashiGammaEntry_def, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      (l.factorial : ℝ)⁻¹ *
          ‖iteratedDeriv l (fun u : ℂ ↦ u ^ k / (1 - α * u) ^ (k + 1)) b‖
          ≤ (l.factorial : ℝ)⁻¹ * (l.factorial * (1 - ‖α‖)⁻¹ ^ (k + 1) / R ^ l) := by
            gcongr
      _ = (1 - ‖α‖)⁻¹ ^ (k + 1) / R ^ l := by
            rw [mul_div_assoc', inv_mul_cancel_left₀ hfac_pos.ne']
  have hsummable_prod : Summable (fun p : ℕ × ℕ ↦
      takahashiGammaEntry α β p.1 p.2 * (z - α) ^ p.1 * (starRingEnd ℂ (ζ - β)) ^ p.2) := by
    have hs1 : Summable fun k : ℕ ↦ (1 - ‖α‖)⁻¹ * (‖z - α‖ / (1 - ‖α‖)) ^ k :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) h1α.le)
        ((div_lt_one h1α).2 hz1)).mul_left _
    have hs2 : Summable fun l : ℕ ↦ (‖ζ - β‖ / R) ^ l :=
      summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hR_pos.le)
        ((div_lt_one hR_pos).2 hζ)
    refine Summable.of_norm_bounded (hs1.mul_of_nonneg hs2
      (fun k ↦ mul_nonneg (inv_nonneg.mpr h1α.le)
        (pow_nonneg (div_nonneg (norm_nonneg _) h1α.le) _))
      (fun l ↦ pow_nonneg (div_nonneg (norm_nonneg _) hR_pos.le) _)) ?_
    intro ⟨k, l⟩
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj]
    calc
      ‖takahashiGammaEntry α β k l‖ * ‖z - α‖ ^ k * ‖ζ - β‖ ^ l
          ≤ ((1 - ‖α‖)⁻¹ ^ (k + 1) / R ^ l) * ‖z - α‖ ^ k * ‖ζ - β‖ ^ l := by
            gcongr
            exact hentry_bound k l
      _ = (1 - ‖α‖)⁻¹ * (‖z - α‖ / (1 - ‖α‖)) ^ k * (‖ζ - β‖ / R) ^ l := by
            rw [show R = (1 - ‖β‖) / 2 from rfl, pow_succ]
            simp only [div_pow, inv_pow]
            field_simp [h1α.ne', h1β.ne']
  have hinner_summable (k : ℕ) : Summable fun l : ℕ ↦
      takahashiGammaEntry α β k l * (z - α) ^ k * (starRingEnd ℂ (ζ - β)) ^ l :=
    (hinner k).summable
  have hsum_eq : (∑' p : ℕ × ℕ,
      takahashiGammaEntry α β p.1 p.2 * (z - α) ^ p.1 * (starRingEnd ℂ (ζ - β)) ^ p.2) =
      (1 - z * w)⁻¹ := by
    rw [hsummable_prod.tsum_prod' hinner_summable]
    simp_rw [(hinner _).tsum_eq]
    exact houter.tsum_eq
  simpa only [← hsum_eq, w] using hsummable_prod.hasSum

end TakahashiKernel

/-! ### Section 2: Takahashi Block Matrices and Hermitian Symmetry -/

section Matrices

/-- The Gram-type block matrix `\Gamma` indexed by `(i : Fin N) × Fin (n i)`, whose `(⟨i, k⟩,
⟨j, l⟩)` entry is `takahashiGammaEntry (α i) (α j) k l`. -/
def takahashiGamma {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ) :
    Matrix ((i : Fin N) × Fin (n i)) ((i : Fin N) × Fin (n i)) ℂ :=
  Matrix.of fun p q ↦ takahashiGammaEntry (α p.1) (α q.1) p.2.1 q.2.1

/-- Definitional equality for `Papers.arxiv_1412_0027.takahashiGamma`. -/
theorem takahashiGamma_def {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ) :
    takahashiGamma α n =
      Matrix.of fun p q ↦ takahashiGammaEntry (α p.1) (α q.1) p.2.1 q.2.1 := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.takahashiGamma`. -/
@[simp, grind =]
theorem takahashiGamma_apply {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ)
    (p q : (i : Fin N) × Fin (n i)) :
    takahashiGamma α n p q = takahashiGammaEntry (α p.1) (α q.1) p.2.1 q.2.1 := by
  rfl

/-- The `m × m` lower-triangular Toeplitz block `C_i` associated to `v : Fin m → ℂ`, with
`(r, s)` entry `v ⟨r.1 - s.1, ...⟩` when `s ≤ r` and `0` when `r < s`. -/
def takahashiCoeffBlock (m : ℕ) (v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun r s ↦
    if s ≤ r then v ⟨r.1 - s.1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 s.1) r.2⟩ else 0

/-- Definitional equality for `Papers.arxiv_1412_0027.takahashiCoeffBlock`. -/
theorem takahashiCoeffBlock_def (m : ℕ) (v : Fin m → ℂ) :
    takahashiCoeffBlock m v =
      Matrix.of fun r s ↦
        if s ≤ r then v ⟨r.1 - s.1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 s.1) r.2⟩ else 0 := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.takahashiCoeffBlock`. -/
@[simp, grind =]
theorem takahashiCoeffBlock_apply (m : ℕ) (v : Fin m → ℂ) (r s : Fin m) :
    takahashiCoeffBlock m v r s =
      if s ≤ r then v ⟨r.1 - s.1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 s.1) r.2⟩ else 0 := by
  rfl

/-- Subdiagonal and diagonal entries of `Papers.arxiv_1412_0027.takahashiCoeffBlock`. -/
theorem takahashiCoeffBlock_apply_of_le {m : ℕ} (v : Fin m → ℂ) {r s : Fin m} (h : s ≤ r) :
    takahashiCoeffBlock m v r s = v ⟨r.1 - s.1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 s.1) r.2⟩ :=
  ite_eq_left h

/-- Strictly upper-triangular entries of `Papers.arxiv_1412_0027.takahashiCoeffBlock` vanish. -/
theorem takahashiCoeffBlock_apply_of_lt {m : ℕ} (v : Fin m → ℂ) {r s : Fin m} (h : r < s) :
    takahashiCoeffBlock m v r s = 0 :=
  ite_eq_right (not_le.mpr h)

/-- Each coefficient block `Papers.arxiv_1412_0027.takahashiCoeffBlock m v` is lower
triangular. -/
theorem takahashiCoeffBlock_isLowerTriangular (m : ℕ) (v : Fin m → ℂ) :
    (takahashiCoeffBlock m v).IsLowerTriangular := fun _ _ h ↦
  takahashiCoeffBlock_apply_of_lt v h

/-- The block-diagonal coefficient matrix `C = diag(C_1, …, C_N)` indexed by
`(i : Fin N) × Fin (n i)`. -/
def takahashiCoeffMatrix {N : ℕ} {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    Matrix ((i : Fin N) × Fin (n i)) ((i : Fin N) × Fin (n i)) ℂ :=
  Matrix.blockDiagonal' fun i ↦ takahashiCoeffBlock (n i) (c i)

/-- Definitional equality for `Papers.arxiv_1412_0027.takahashiCoeffMatrix`. -/
theorem takahashiCoeffMatrix_def {N : ℕ} {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    takahashiCoeffMatrix c = Matrix.blockDiagonal' fun i ↦ takahashiCoeffBlock (n i) (c i) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.takahashiCoeffMatrix`. -/
@[simp, grind =]
theorem takahashiCoeffMatrix_apply {N : ℕ} {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ)
    (p q : (i : Fin N) × Fin (n i)) :
    takahashiCoeffMatrix c p q =
      if p.1 = q.1 then
        if q.2.1 ≤ p.2.1 then
          c p.1 ⟨p.2.1 - q.2.1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 q.2.1) p.2.2⟩
        else 0
      else 0 := by
  rcases p with ⟨i, r⟩
  rcases q with ⟨j, s⟩
  rw [takahashiCoeffMatrix_def, Matrix.blockDiagonal'_apply]
  by_cases hij : i = j
  · subst hij
    simp [takahashiCoeffBlock_apply]
  · simp [hij]

/-- Within-block entry evaluation of `Papers.arxiv_1412_0027.takahashiCoeffMatrix`. -/
theorem takahashiCoeffMatrix_apply_eq {N : ℕ} {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ)
    (i : Fin N) (r s : Fin (n i)) :
    takahashiCoeffMatrix c ⟨i, r⟩ ⟨i, s⟩ = takahashiCoeffBlock (n i) (c i) r s := by
  rw [takahashiCoeffMatrix_def, Matrix.blockDiagonal'_apply_eq]

/-- Off-block entries of `Papers.arxiv_1412_0027.takahashiCoeffMatrix` vanish. -/
theorem takahashiCoeffMatrix_apply_ne {N : ℕ} {n : Fin N → ℕ} (c : ∀ i : Fin N, Fin (n i) → ℂ)
    {p q : (i : Fin N) × Fin (n i)} (h : p.1 ≠ q.1) :
    takahashiCoeffMatrix c p q = 0 := by
  simp [takahashiCoeffMatrix_apply, h]

/-- The Hermitian Takahashi matrix `A = \Gamma - C \Gamma C^*` indexed by
`(i : Fin N) × Fin (n i)`. -/
def takahashiMatrix {N : ℕ} (α : Fin N → ℂ) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    Matrix ((i : Fin N) × Fin (n i)) ((i : Fin N) × Fin (n i)) ℂ :=
  takahashiGamma α n - takahashiCoeffMatrix c * takahashiGamma α n * (takahashiCoeffMatrix c)ᴴ

/-- Definitional equality for `Papers.arxiv_1412_0027.takahashiMatrix`. -/
theorem takahashiMatrix_def {N : ℕ} (α : Fin N → ℂ) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    takahashiMatrix α c =
      takahashiGamma α n -
        takahashiCoeffMatrix c * takahashiGamma α n * (takahashiCoeffMatrix c)ᴴ := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.takahashiMatrix` in terms of
`Papers.arxiv_1412_0027.takahashiGamma` and `Papers.arxiv_1412_0027.takahashiCoeffBlock`. -/
theorem takahashiMatrix_apply_eq_sub {N : ℕ} (α : Fin N → ℂ) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) (p q : (i : Fin N) × Fin (n i)) :
    takahashiMatrix α c p q =
      takahashiGamma α n p q -
        ∑ a : Fin (n p.1), ∑ b : Fin (n q.1),
          takahashiCoeffBlock (n p.1) (c p.1) p.2 a *
            takahashiGamma α n ⟨p.1, a⟩ ⟨q.1, b⟩ *
            starRingEnd ℂ (takahashiCoeffBlock (n q.1) (c q.1) q.2 b) := by
  rw [takahashiMatrix_def, Matrix.sub_apply, Matrix.mul_apply]
  congr 1
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    takahashiCoeffMatrix_apply]
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single q.1
    (fun j _ hj ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hj.symm])
    (fun hq ↦ absurd (Finset.mem_univ q.1) hq)]
  have hinner (b : Fin (n q.1)) :
      (∑ i : Fin N, ∑ a : Fin (n i),
        (if p.1 = i then
          if a.1 ≤ p.2.1 then
            c p.1 ⟨p.2.1 - a.1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 a.1) p.2.2⟩
          else 0
        else 0) *
          takahashiGamma α n ⟨i, a⟩ ⟨q.1, b⟩) =
        ∑ a : Fin (n p.1),
          takahashiCoeffBlock (n p.1) (c p.1) p.2 a *
            takahashiGamma α n ⟨p.1, a⟩ ⟨q.1, b⟩ := by
    rw [Finset.sum_eq_single p.1
      (fun i _ hi ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hi.symm])
      (fun hp ↦ absurd (Finset.mem_univ p.1) hp)]
    simp [takahashiCoeffBlock_apply]
  simp_rw [hinner, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [↓reduceIte, Fin.val_fin_le, takahashiCoeffBlock_apply, mul_assoc]

/-- Entrywise evaluation of `Papers.arxiv_1412_0027.takahashiMatrix` expanded over
lower-triangular index ranges `Finset.Iic p.2` and `Finset.Iic q.2`. -/
@[simp, grind =]
theorem takahashiMatrix_apply {N : ℕ} (α : Fin N → ℂ) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) (p q : (i : Fin N) × Fin (n i)) :
    takahashiMatrix α c p q =
      takahashiGammaEntry (α p.1) (α q.1) p.2.1 q.2.1 -
        ∑ a ∈ Finset.Iic p.2, ∑ b ∈ Finset.Iic q.2,
          c p.1 ⟨p.2.1 - a.1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 a.1) p.2.2⟩ *
            takahashiGammaEntry (α p.1) (α q.1) a.1 b.1 *
            starRingEnd ℂ
              (c q.1 ⟨q.2.1 - b.1, Nat.lt_of_le_of_lt (Nat.sub_le q.2.1 b.1) q.2.2⟩) := by
  rw [takahashiMatrix_apply_eq_sub, takahashiGamma_apply]
  congr 1
  have hIic {m : ℕ} (x : Fin m) (f : Fin m → ℂ) :
      (∑ a : Fin m, if a ≤ x then f a else 0) = ∑ a ∈ Finset.Iic x, f a := by
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp
  have hsub (a : Fin (n p.1)) :
      (∑ b : Fin (n q.1),
        takahashiCoeffBlock (n p.1) (c p.1) p.2 a *
          takahashiGamma α n ⟨p.1, a⟩ ⟨q.1, b⟩ *
          starRingEnd ℂ (takahashiCoeffBlock (n q.1) (c q.1) q.2 b)) =
        if a ≤ p.2 then
          ∑ b ∈ Finset.Iic q.2,
            c p.1 ⟨p.2.1 - a.1, Nat.lt_of_le_of_lt (Nat.sub_le p.2.1 a.1) p.2.2⟩ *
              takahashiGammaEntry (α p.1) (α q.1) a.1 b.1 *
              starRingEnd ℂ
                (c q.1 ⟨q.2.1 - b.1, Nat.lt_of_le_of_lt (Nat.sub_le q.2.1 b.1) q.2.2⟩)
        else 0 := by
    by_cases ha : a ≤ p.2
    · rw [ite_eq_left ha, ← hIic q.2]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : b ≤ q.2
      · simp [takahashiCoeffBlock_apply, ha, hb]
      · simp [takahashiCoeffBlock_apply, hb]
    · rw [ite_eq_right ha]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [takahashiCoeffBlock_apply, ha]
  simp_rw [hsub]
  exact hIic p.2 _

/-- The Gram-type matrix `Papers.arxiv_1412_0027.takahashiGamma α n` is Hermitian. -/
theorem takahashiGamma_isHermitian {N : ℕ} (α : Fin N → ℂ) (n : Fin N → ℕ) :
    (takahashiGamma α n).IsHermitian :=
  Matrix.IsHermitian.ext fun p q ↦ by
    simp only [Complex.star_def, takahashiGamma_apply, starRingEnd_takahashiGammaEntry]

/-- The Takahashi matrix `Papers.arxiv_1412_0027.takahashiMatrix α c` is Hermitian. -/
theorem takahashiMatrix_isHermitian {N : ℕ} (α : Fin N → ℂ) {n : Fin N → ℕ}
    (c : ∀ i : Fin N, Fin (n i) → ℂ) :
    (takahashiMatrix α c).IsHermitian := by
  rw [takahashiMatrix_def]
  exact (takahashiGamma_isHermitian α n).sub
    (Matrix.isHermitian_mul_mul_conjTranspose _ (takahashiGamma_isHermitian α n))

/-- The block-index type `(i : Fin N) × Fin (n i)` of `Papers.arxiv_1412_0027.takahashiGamma` and
`Papers.arxiv_1412_0027.takahashiMatrix` has cardinality `∑ i : Fin N, n i`. -/
theorem takahashiIndex_card (N : ℕ) (n : Fin N → ℕ) :
    Fintype.card ((i : Fin N) × Fin (n i)) = ∑ i : Fin N, n i := by
  simp [Fintype.card_sigma]

end Matrices

end Papers.arxiv_1412_0027

end
