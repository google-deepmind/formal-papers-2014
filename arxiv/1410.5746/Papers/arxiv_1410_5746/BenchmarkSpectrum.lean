module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy E. Kozdon, Lucas C. Wilcox, "Stable
   Coupling of Nonconforming, High-Order Finite Difference Methods", arXiv:1410.5746v2,
   https://arxiv.org/abs/1410.5746v2, DOI: https://doi.org/10.1137/15M1022823. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Acoustic Standing Wave, Curvilinear Multiblock Geometry, and Eigenvalue Spectrum

Formalization of the analytical, geometric, and spectral results of Section 5 from Jeremy E. Kozdon
and Lucas C. Wilcox, *Stable Coupling of Nonconforming, High-Order Finite Difference Methods*
(`arXiv:1410.5746v2`, CC0 1.0):

1. **Exact 2D acoustic wave benchmark solution** (Section 5, Eqs. (5.1)--(5.5), lines 1761--1795):
   wavenumbers $k_1 = \pi/2$, $k_2 = \pi$, dispersion relation $\omega(k) = k\sqrt{2}$,
   standing-wave fields $(p, v_1, v_2)$, initial data recovery at $t = 0$, free-surface Dirichlet
   boundary conditions $p = 0$ on $\partial([-1, 1]^2)$, and the first-order 2D acoustic wave PDE
   (Section 3, Eq. (3.1) with $\rho = \lambda = 1$).
2. **Curvilinear sinusoidal multiblock coordinate transforms** (Sections 5.1--5.2,
   Eqs. (5.6)--(5.7) & Eqs. (5.10)--(5.11), lines 1796--1818 & 2019--2039, and Eq. (3.8)):
   left, right, right-top, and right-bottom block maps, interface and T-junction conformity,
   exterior boundary mapping on $[-1, 1]^2$, exact partial derivatives, uniformly positive
   Jacobians ($J^{(L)}, J^{(R)} \ge 2/5$; $J^{(RT)}, J^{(RB)} \ge 1/5$), and surface-Jacobian
   agreement with $S_J(\xi_2) = \sqrt{1 + (\pi/5)^2\cos^2(\pi(\xi_2 + 1))} \ge 1$.
3. **Discrete multiblock $L^2$ error measure and convergence rate** (Section 5.1,
   Eqs. (5.8)--(5.9), lines 1985--2016): definiteness of the block acoustic energy error norm
   and exact order recovery $(\log \varepsilon_f - \log \varepsilon_c)/(\log N_c - \log N_f) = p$
   on algebraic error profiles $\varepsilon(N) = C N^{-p}$.
4. **Semi-discrete eigenvalue spectrum bounds** (Section 5.3, Eq. (5.12), lines 2315--2334):
   $W$-dissipativity $u^T W A u \le 0$ implies $\mathrm{Re}(\mu) \le 0$ for every complex eigenpair
   $A z = \mu z$, $W$-conservation $u^T W A u = 0$ ($\alpha = 0$) implies $\mathrm{Re}(\mu) = 0$,
   and an explicit $2 \times 2$ rotation-damping family witnesses both cases plus sharpness for
   $\alpha < 0$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_1410_5746`:

- Benchmark standing wave: `standingWaveK1`, `standingWaveK2`, `standingWaveOmega`,
  `standingWaveP`, `standingWaveV1`, `standingWaveV2`, `benchmarkWaveP`, `benchmarkWaveV1`,
  `benchmarkWaveV2`, `standingWaveP_zero`, `standingWaveV1_zero`, `standingWaveV2_zero`,
  `standingWaveP_boundary_x1_neg_one`, `standingWaveP_boundary_x1_one`,
  `standingWaveP_boundary_x2_neg_one`, `standingWaveP_boundary_x2_one`, `standingWave_pde_v1`,
  `standingWave_pde_v2`, `standingWave_pde_p`, `benchmarkWave_satisfies_ibvp`.
- Curvilinear multiblock geometry: `leftBlockX1`, `leftBlockX2`, `leftBlockCoord`, `rightBlockX1`,
  `rightBlockX2`, `rightBlockCoord`, `leftBlockCoord_east_eq_rightBlockCoord_west`,
  `leftBlockJacobian`, `rightBlockJacobian`, `two_fifths_le_leftBlockJacobian`,
  `two_fifths_le_rightBlockJacobian`, `coordJacobian2D`, `xi1SurfaceJacobian`,
  `interfaceCurveSpeed`, `one_le_interfaceCurveSpeed`, `interfaceCurveSpeed_nonconst`,
  `xi1SurfaceJacobian_leftBlock_east`, `xi1SurfaceJacobian_rightBlock_west`, `rightTopBlockCoord`,
  `rightBottomBlockCoord`, `rightTopBlockJacobian`, `rightBottomBlockJacobian`,
  `rightTopBlockCoord_west`, `rightBottomBlockCoord_west`,
  `rightBottomBlockCoord_north_eq_rightTopBlockCoord_south`,
  `xi1SurfaceJacobian_rightTopBlock_west`, `xi1SurfaceJacobian_rightBottomBlock_west`.
- Error norm and convergence rate: `blockAcousticEnergyErrorSq`,
  `blockAcousticEnergyErrorSq_nonneg`, `blockAcousticEnergyErrorSq_eq_zero_iff`, `convergenceRate`,
  `convergenceRate_rpow`.
- Semi-discrete spectrum: `IsComplexEigenpair`, `eigenpair_weighted_quad_sum`,
  `eigenvalue_re_nonpos_of_dissipative`, `eigenvalue_re_eq_zero_of_conservative`,
  `rotationDampingMatrix`, `isComplexEigenpair_rotationDampingMatrix`,
  `rotationDampingMatrix_eigenvalue_re_nonpos`, `rotationDampingMatrix_zero_eigenvalue_re_eq_zero`,
  `rotationDampingMatrix_eigenvalue_re_pos_of_neg`.

## Source correspondence

- `sbp_projection.tex` (`arXiv:1410.5746v2`):
  - Section 3 (Eq. (3.1), Eq. (3.8), lines 530--635) & Section 5 (Eqs. (5.1)--(5.5),
    lines 1761--1795): standing-wave benchmark fields, initial/boundary conditions, and PDEs.
  - Section 5.1 (Eqs. (5.6)--(5.9), lines 1796--2016): curvilinear block transforms, Jacobians,
    curved interface surface Jacobian, discrete acoustic energy error, and convergence rate.
  - Section 5.2 (Eqs. (5.10)--(5.11), lines 2019--2039) & Figure 1
    (`sbp_3block.tex`): 2-to-1 T-intersection block transforms,
    Jacobians, and scaled west-face surface Jacobians.
  - Section 5.3, *Eigenvalue Spectrum* (Eq. (5.12), lines 2315--2334): semi-discrete spectral
    stability and purely imaginary eigenvalues under central flux ($\alpha = 0$).

## Formalization Notes

- **Section 5.2, Eqs. (5.10)--(5.11) (`sbp_projection.tex`, lines 2027--2036,
  `arXiv:1410.5746v2`)**: The printed equations apply $(\xi \pm 1)/2$ to the first argument $\xi_1$
  of $x_i^{(R)}$, which maps the right-top west face $\xi_1 = -1$ to
  $x_1^{(R)}(0, 0) = 1/2 \neq 0 = x_1^{(L)}(1, 0)$
  (`rightBlockX1_firstArg_halving_ne_leftBlockX1`). Applying $(\xi_2 \pm 1)/2$ to the second
  argument (`rightTopBlockCoord`, `rightBottomBlockCoord`) matches Figure 1 (`sbp_3block.tex`),
  Section 4.1, Eq. (4.11), and the $1:2$ interface refinement ratio at $M = N$.
-/

@[expose] public section

namespace Papers.arxiv_1410_5746

open scoped Matrix

/-! ### 1. Exact 2D Acoustic Wave Benchmark Solution -/

section StandingWaveBenchmark

/-- First benchmark wavenumber $k_1 = \pi / 2$ on $[-1, 1]^2$. -/
noncomputable def standingWaveK1 : ℝ := Real.pi / 2

theorem standingWaveK1_def : standingWaveK1 = Real.pi / 2 := rfl

/-- Second benchmark wavenumber $k_2 = \pi$ on $[-1, 1]^2$. -/
noncomputable def standingWaveK2 : ℝ := Real.pi

theorem standingWaveK2_def : standingWaveK2 = Real.pi := rfl

/-- The first benchmark wavenumber $k_1 = \pi/2$ is strictly positive. -/
theorem standingWaveK1_pos : 0 < standingWaveK1 := by rw [standingWaveK1_def]; positivity

/-- The first benchmark wavenumber $k_1 = \pi/2$ is nonzero. -/
theorem standingWaveK1_ne_zero : standingWaveK1 ≠ 0 := standingWaveK1_pos.ne'

/-- The second benchmark wavenumber $k_2 = \pi$ is strictly positive. -/
theorem standingWaveK2_pos : 0 < standingWaveK2 := by rw [standingWaveK2_def]; exact Real.pi_pos

/-- The second benchmark wavenumber $k_2 = \pi$ is nonzero. -/
theorem standingWaveK2_ne_zero : standingWaveK2 ≠ 0 := standingWaveK2_pos.ne'

/-- Angular frequency $\omega(k) = k \sqrt{2}$ for a 2D diagonal standing acoustic mode $(k, k)$. -/
noncomputable def standingWaveOmega (k : ℝ) : ℝ := k * Real.sqrt 2

theorem standingWaveOmega_def : standingWaveOmega = fun k ↦ k * Real.sqrt 2 := rfl

@[simp, grind =]
theorem standingWaveOmega_apply (k : ℝ) : standingWaveOmega k = k * Real.sqrt 2 := rfl

/-- For nonzero wavenumber $k \neq 0$, the angular frequency $\omega(k) = k\sqrt{2}$ is nonzero. -/
theorem standingWaveOmega_ne_zero {k : ℝ} (hk : k ≠ 0) : standingWaveOmega k ≠ 0 :=
  mul_ne_zero hk (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- Exact two-mode standing-wave pressure field $p(x_1, x_2, t)$. -/
noncomputable def standingWaveP (k₁ k₂ x₁ x₂ t : ℝ) : ℝ :=
  Real.cos (standingWaveOmega k₁ * t) * Real.cos (k₁ * x₁) * Real.cos (k₁ * x₂) +
    Real.cos (standingWaveOmega k₂ * t) * Real.sin (k₂ * x₁) * Real.sin (k₂ * x₂)

theorem standingWaveP_def (k₁ k₂ x₁ x₂ t : ℝ) :
    standingWaveP k₁ k₂ x₁ x₂ t =
      Real.cos (standingWaveOmega k₁ * t) * Real.cos (k₁ * x₁) * Real.cos (k₁ * x₂) +
        Real.cos (standingWaveOmega k₂ * t) * Real.sin (k₂ * x₁) * Real.sin (k₂ * x₂) := rfl

/-- Exact two-mode standing-wave horizontal velocity field $v_1(x_1, x_2, t)$. -/
noncomputable def standingWaveV1 (k₁ k₂ x₁ x₂ t : ℝ) : ℝ :=
  (k₁ / standingWaveOmega k₁) * Real.sin (standingWaveOmega k₁ * t) *
      Real.sin (k₁ * x₁) * Real.cos (k₁ * x₂) -
    (k₂ / standingWaveOmega k₂) * Real.sin (standingWaveOmega k₂ * t) *
      Real.cos (k₂ * x₁) * Real.sin (k₂ * x₂)

theorem standingWaveV1_def (k₁ k₂ x₁ x₂ t : ℝ) :
    standingWaveV1 k₁ k₂ x₁ x₂ t =
      (k₁ / standingWaveOmega k₁) * Real.sin (standingWaveOmega k₁ * t) *
          Real.sin (k₁ * x₁) * Real.cos (k₁ * x₂) -
        (k₂ / standingWaveOmega k₂) * Real.sin (standingWaveOmega k₂ * t) *
          Real.cos (k₂ * x₁) * Real.sin (k₂ * x₂) := rfl

/-- Exact two-mode standing-wave vertical velocity field $v_2(x_1, x_2, t)$. -/
noncomputable def standingWaveV2 (k₁ k₂ x₁ x₂ t : ℝ) : ℝ :=
  (k₁ / standingWaveOmega k₁) * Real.sin (standingWaveOmega k₁ * t) *
      Real.cos (k₁ * x₁) * Real.sin (k₁ * x₂) -
    (k₂ / standingWaveOmega k₂) * Real.sin (standingWaveOmega k₂ * t) *
      Real.sin (k₂ * x₁) * Real.cos (k₂ * x₂)

theorem standingWaveV2_def (k₁ k₂ x₁ x₂ t : ℝ) :
    standingWaveV2 k₁ k₂ x₁ x₂ t =
      (k₁ / standingWaveOmega k₁) * Real.sin (standingWaveOmega k₁ * t) *
          Real.cos (k₁ * x₁) * Real.sin (k₁ * x₂) -
        (k₂ / standingWaveOmega k₂) * Real.sin (standingWaveOmega k₂ * t) *
          Real.sin (k₂ * x₁) * Real.cos (k₂ * x₂) := rfl

/-- Benchmark pressure field specialized to $(k_1, k_2) = (\pi/2, \pi)$. -/
noncomputable def benchmarkWaveP (x₁ x₂ t : ℝ) : ℝ :=
  standingWaveP standingWaveK1 standingWaveK2 x₁ x₂ t

theorem benchmarkWaveP_def : benchmarkWaveP = standingWaveP standingWaveK1 standingWaveK2 := rfl

@[simp, grind =]
theorem benchmarkWaveP_apply (x₁ x₂ t : ℝ) :
    benchmarkWaveP x₁ x₂ t = standingWaveP standingWaveK1 standingWaveK2 x₁ x₂ t := rfl

/-- Benchmark horizontal velocity field specialized to $(k_1, k_2) = (\pi/2, \pi)$. -/
noncomputable def benchmarkWaveV1 (x₁ x₂ t : ℝ) : ℝ :=
  standingWaveV1 standingWaveK1 standingWaveK2 x₁ x₂ t

theorem benchmarkWaveV1_def : benchmarkWaveV1 = standingWaveV1 standingWaveK1 standingWaveK2 := rfl

@[simp, grind =]
theorem benchmarkWaveV1_apply (x₁ x₂ t : ℝ) :
    benchmarkWaveV1 x₁ x₂ t = standingWaveV1 standingWaveK1 standingWaveK2 x₁ x₂ t := rfl

/-- Benchmark vertical velocity field specialized to $(k_1, k_2) = (\pi/2, \pi)$. -/
noncomputable def benchmarkWaveV2 (x₁ x₂ t : ℝ) : ℝ :=
  standingWaveV2 standingWaveK1 standingWaveK2 x₁ x₂ t

theorem benchmarkWaveV2_def : benchmarkWaveV2 = standingWaveV2 standingWaveK1 standingWaveK2 := rfl

@[simp, grind =]
theorem benchmarkWaveV2_apply (x₁ x₂ t : ℝ) :
    benchmarkWaveV2 x₁ x₂ t = standingWaveV2 standingWaveK1 standingWaveK2 x₁ x₂ t := rfl

/-- At $t = 0$, `standingWaveP` recovers the initial pressure profile. -/
@[simp, grind =]
theorem standingWaveP_zero (k₁ k₂ x₁ x₂ : ℝ) :
    standingWaveP k₁ k₂ x₁ x₂ 0 =
      Real.cos (k₁ * x₁) * Real.cos (k₁ * x₂) + Real.sin (k₂ * x₁) * Real.sin (k₂ * x₂) := by
  simp [standingWaveP_def]

/-- At $t = 0$, the standing-wave horizontal velocity vanishes identically. -/
@[simp, grind =]
theorem standingWaveV1_zero (k₁ k₂ x₁ x₂ : ℝ) : standingWaveV1 k₁ k₂ x₁ x₂ 0 = 0 := by
  simp [standingWaveV1_def]

/-- At $t = 0$, the standing-wave vertical velocity vanishes identically. -/
@[simp, grind =]
theorem standingWaveV2_zero (k₁ k₂ x₁ x₂ : ℝ) : standingWaveV2 k₁ k₂ x₁ x₂ 0 = 0 := by
  simp [standingWaveV2_def]

/-- Free-surface Dirichlet boundary condition $p(-1, x_2, t) = 0$ on the west edge. -/
@[simp, grind =]
theorem standingWaveP_boundary_x1_neg_one (x₂ t : ℝ) :
    standingWaveP standingWaveK1 standingWaveK2 (-1) x₂ t = 0 := by
  simp [standingWaveP_def, standingWaveK1_def, standingWaveK2_def]

/-- Free-surface Dirichlet boundary condition $p(1, x_2, t) = 0$ on the east edge. -/
@[simp, grind =]
theorem standingWaveP_boundary_x1_one (x₂ t : ℝ) :
    standingWaveP standingWaveK1 standingWaveK2 1 x₂ t = 0 := by
  simp [standingWaveP_def, standingWaveK1_def, standingWaveK2_def]

/-- Free-surface Dirichlet boundary condition $p(x_1, -1, t) = 0$ on the south edge. -/
@[simp, grind =]
theorem standingWaveP_boundary_x2_neg_one (x₁ t : ℝ) :
    standingWaveP standingWaveK1 standingWaveK2 x₁ (-1) t = 0 := by
  simp [standingWaveP_def, standingWaveK1_def, standingWaveK2_def]

/-- Free-surface Dirichlet boundary condition $p(x_1, 1, t) = 0$ on the north edge. -/
@[simp, grind =]
theorem standingWaveP_boundary_x2_one (x₁ t : ℝ) :
    standingWaveP standingWaveK1 standingWaveK2 x₁ 1 t = 0 := by
  simp [standingWaveP_def, standingWaveK1_def, standingWaveK2_def]

private lemma hasDerivAt_cos_mul (c x : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (c * s)) (-Real.sin (c * x) * c) x :=
  (Real.hasDerivAt_cos (c * x)).comp x (by simpa using (hasDerivAt_id x).const_mul c)

private lemma hasDerivAt_sin_mul (c x : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s)) (Real.cos (c * x) * c) x :=
  (Real.hasDerivAt_sin (c * x)).comp x (by simpa using (hasDerivAt_id x).const_mul c)

private lemma hasDerivAt_standingWaveP_t (k₁ k₂ x₁ x₂ t : ℝ) :
    HasDerivAt (standingWaveP k₁ k₂ x₁ x₂)
      (-standingWaveOmega k₁ * Real.sin (standingWaveOmega k₁ * t) *
          Real.cos (k₁ * x₁) * Real.cos (k₁ * x₂) -
        standingWaveOmega k₂ * Real.sin (standingWaveOmega k₂ * t) *
          Real.sin (k₂ * x₁) * Real.sin (k₂ * x₂)) t := by
  unfold standingWaveP
  exact ((((hasDerivAt_cos_mul (standingWaveOmega k₁) t).mul_const _).mul_const _).add
    (((hasDerivAt_cos_mul (standingWaveOmega k₂) t).mul_const _).mul_const _)).congr_deriv (by ring)

private lemma hasDerivAt_standingWaveP_x1 (k₁ k₂ x₁ x₂ t : ℝ) :
    HasDerivAt (fun ξ ↦ standingWaveP k₁ k₂ ξ x₂ t)
      (-k₁ * Real.cos (standingWaveOmega k₁ * t) * Real.sin (k₁ * x₁) * Real.cos (k₁ * x₂) +
        k₂ * Real.cos (standingWaveOmega k₂ * t) * Real.cos (k₂ * x₁) * Real.sin (k₂ * x₂)) x₁ := by
  unfold standingWaveP
  exact ((((hasDerivAt_cos_mul k₁ x₁).const_mul _).mul_const _).add
    (((hasDerivAt_sin_mul k₂ x₁).const_mul _).mul_const _)).congr_deriv (by ring)

private lemma hasDerivAt_standingWaveP_x2 (k₁ k₂ x₁ x₂ t : ℝ) :
    HasDerivAt (fun ξ ↦ standingWaveP k₁ k₂ x₁ ξ t)
      (-k₁ * Real.cos (standingWaveOmega k₁ * t) * Real.cos (k₁ * x₁) * Real.sin (k₁ * x₂) +
        k₂ * Real.cos (standingWaveOmega k₂ * t) * Real.sin (k₂ * x₁) * Real.cos (k₂ * x₂)) x₂ := by
  unfold standingWaveP
  exact (((hasDerivAt_cos_mul k₁ x₂).const_mul _).add
    ((hasDerivAt_sin_mul k₂ x₂).const_mul _)).congr_deriv (by ring)

private lemma hasDerivAt_standingWaveV1_t {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x₁ x₂ t : ℝ) :
    HasDerivAt (standingWaveV1 k₁ k₂ x₁ x₂)
      (k₁ * Real.cos (standingWaveOmega k₁ * t) * Real.sin (k₁ * x₁) * Real.cos (k₁ * x₂) -
        k₂ * Real.cos (standingWaveOmega k₂ * t) * Real.cos (k₂ * x₁) * Real.sin (k₂ * x₂)) t := by
  have hω₁ := standingWaveOmega_ne_zero hk₁; have hω₂ := standingWaveOmega_ne_zero hk₂
  unfold standingWaveV1
  exact (((((hasDerivAt_sin_mul (standingWaveOmega k₁) t).const_mul _).mul_const _).mul_const _).sub
    ((((hasDerivAt_sin_mul (standingWaveOmega k₂) t).const_mul _).mul_const _).mul_const
      _)).congr_deriv (by field_simp [hω₁, hω₂])

private lemma hasDerivAt_standingWaveV2_t {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x₁ x₂ t : ℝ) :
    HasDerivAt (standingWaveV2 k₁ k₂ x₁ x₂)
      (k₁ * Real.cos (standingWaveOmega k₁ * t) * Real.cos (k₁ * x₁) * Real.sin (k₁ * x₂) -
        k₂ * Real.cos (standingWaveOmega k₂ * t) * Real.sin (k₂ * x₁) * Real.cos (k₂ * x₂)) t := by
  have hω₁ := standingWaveOmega_ne_zero hk₁; have hω₂ := standingWaveOmega_ne_zero hk₂
  unfold standingWaveV2
  exact (((((hasDerivAt_sin_mul (standingWaveOmega k₁) t).const_mul _).mul_const _).mul_const _).sub
    ((((hasDerivAt_sin_mul (standingWaveOmega k₂) t).const_mul _).mul_const _).mul_const
      _)).congr_deriv (by field_simp [hω₁, hω₂])

private lemma hasDerivAt_standingWaveV1_x1 (k₁ k₂ x₁ x₂ t : ℝ) :
    HasDerivAt (fun ξ ↦ standingWaveV1 k₁ k₂ ξ x₂ t)
      ((k₁ ^ 2 / standingWaveOmega k₁) * Real.sin (standingWaveOmega k₁ * t) *
          Real.cos (k₁ * x₁) * Real.cos (k₁ * x₂) +
        (k₂ ^ 2 / standingWaveOmega k₂) * Real.sin (standingWaveOmega k₂ * t) *
          Real.sin (k₂ * x₁) * Real.sin (k₂ * x₂)) x₁ := by
  unfold standingWaveV1
  exact ((((hasDerivAt_sin_mul k₁ x₁).const_mul _).mul_const _).sub
    (((hasDerivAt_cos_mul k₂ x₁).const_mul _).mul_const _)).congr_deriv (by ring)

private lemma hasDerivAt_standingWaveV2_x2 (k₁ k₂ x₁ x₂ t : ℝ) :
    HasDerivAt (fun ξ ↦ standingWaveV2 k₁ k₂ x₁ ξ t)
      ((k₁ ^ 2 / standingWaveOmega k₁) * Real.sin (standingWaveOmega k₁ * t) *
          Real.cos (k₁ * x₁) * Real.cos (k₁ * x₂) +
        (k₂ ^ 2 / standingWaveOmega k₂) * Real.sin (standingWaveOmega k₂ * t) *
          Real.sin (k₂ * x₁) * Real.sin (k₂ * x₂)) x₂ := by
  unfold standingWaveV2
  exact (((hasDerivAt_sin_mul k₁ x₂).const_mul _).sub
    ((hasDerivAt_cos_mul k₂ x₂).const_mul _)).congr_deriv (by ring)

/-- First momentum equation $\partial v_1 / \partial t + \partial p / \partial x_1 = 0$ with
$\rho = \lambda = 1$ for any nonzero wavenumbers $k_1, k_2 \neq 0$. -/
theorem standingWave_pde_v1 {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x₁ x₂ t : ℝ) :
    deriv (standingWaveV1 k₁ k₂ x₁ x₂) t + deriv (fun ξ ↦ standingWaveP k₁ k₂ ξ x₂ t) x₁ = 0 := by
  rw [(hasDerivAt_standingWaveV1_t hk₁ hk₂ x₁ x₂ t).deriv,
    (hasDerivAt_standingWaveP_x1 k₁ k₂ x₁ x₂ t).deriv]; ring

/-- Second momentum equation $\partial v_2 / \partial t + \partial p / \partial x_2 = 0$ with
$\rho = \lambda = 1$ for any nonzero wavenumbers $k_1, k_2 \neq 0$. -/
theorem standingWave_pde_v2 {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x₁ x₂ t : ℝ) :
    deriv (standingWaveV2 k₁ k₂ x₁ x₂) t + deriv (fun ξ ↦ standingWaveP k₁ k₂ x₁ ξ t) x₂ = 0 := by
  rw [(hasDerivAt_standingWaveV2_t hk₁ hk₂ x₁ x₂ t).deriv,
    (hasDerivAt_standingWaveP_x2 k₁ k₂ x₁ x₂ t).deriv]; ring

/-- Pressure continuity equation
$\partial p / \partial t + (\partial v_1 / \partial x_1 + \partial v_2 / \partial x_2) = 0$ with
$\rho = \lambda = 1$ for all wavenumbers $k_1, k_2 \in \mathbb{R}$. -/
theorem standingWave_pde_p (k₁ k₂ x₁ x₂ t : ℝ) :
    deriv (standingWaveP k₁ k₂ x₁ x₂) t +
      (deriv (fun ξ ↦ standingWaveV1 k₁ k₂ ξ x₂ t) x₁ +
        deriv (fun ξ ↦ standingWaveV2 k₁ k₂ x₁ ξ t) x₂) = 0 := by
  rw [(hasDerivAt_standingWaveP_t k₁ k₂ x₁ x₂ t).deriv,
    (hasDerivAt_standingWaveV1_x1 k₁ k₂ x₁ x₂ t).deriv,
    (hasDerivAt_standingWaveV2_x2 k₁ k₂ x₁ x₂ t).deriv]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [standingWaveOmega_apply]
  by_cases hk₁ : k₁ = 0 <;> by_cases hk₂ : k₂ = 0
  · simp [hk₁, hk₂]
  · simp only [hk₁, zero_mul, neg_zero, Real.sin_zero, mul_zero, zero_sub, sq, div_zero, zero_add]
    field_simp [hk₂, hsqrt2_ne]; rw [hsqrt2_sq]; ring
  · simp only [hk₂, zero_mul, Real.sin_zero, mul_zero, sub_zero, sq, div_zero, add_zero]
    field_simp [hk₁, hsqrt2_ne]; rw [hsqrt2_sq]; ring
  · field_simp [hk₁, hk₂, hsqrt2_ne]; rw [hsqrt2_sq]; ring

/-- Complete initial-boundary-value verification for `(benchmarkWaveP, benchmarkWaveV1,
benchmarkWaveV2)` on $[-1, 1]^2 \times \mathbb{R}$: initial conditions at $t = 0$, free-surface
Dirichlet conditions $p = 0$ on all four faces of $[-1, 1]^2$, and all three acoustic wave PDEs. -/
theorem benchmarkWave_satisfies_ibvp (x₁ x₂ t : ℝ) :
    benchmarkWaveP x₁ x₂ 0 =
        Real.cos (standingWaveK1 * x₁) * Real.cos (standingWaveK1 * x₂) +
          Real.sin (standingWaveK2 * x₁) * Real.sin (standingWaveK2 * x₂) ∧
      benchmarkWaveV1 x₁ x₂ 0 = 0 ∧ benchmarkWaveV2 x₁ x₂ 0 = 0 ∧
      benchmarkWaveP (-1) x₂ t = 0 ∧ benchmarkWaveP 1 x₂ t = 0 ∧
      benchmarkWaveP x₁ (-1) t = 0 ∧ benchmarkWaveP x₁ 1 t = 0 ∧
      deriv (benchmarkWaveV1 x₁ x₂) t + deriv (fun ξ ↦ benchmarkWaveP ξ x₂ t) x₁ = 0 ∧
      deriv (benchmarkWaveV2 x₁ x₂) t + deriv (fun ξ ↦ benchmarkWaveP x₁ ξ t) x₂ = 0 ∧
      deriv (benchmarkWaveP x₁ x₂) t +
        (deriv (fun ξ ↦ benchmarkWaveV1 ξ x₂ t) x₁ +
          deriv (fun ξ ↦ benchmarkWaveV2 x₁ ξ t) x₂) = 0 :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    standingWave_pde_v1 standingWaveK1_ne_zero standingWaveK2_ne_zero x₁ x₂ t,
    standingWave_pde_v2 standingWaveK1_ne_zero standingWaveK2_ne_zero x₁ x₂ t,
    standingWave_pde_p standingWaveK1 standingWaveK2 x₁ x₂ t⟩

end StandingWaveBenchmark

/-! ### 2. Curvilinear Sinusoidal Multiblock Coordinate Transforms -/

section CurvilinearCoordinates

/-- Horizontal physical coordinate $x_1^{(L)}(\xi_1, \xi_2) =
\frac{1 + \xi_1}{10}\sin(\pi(\xi_2 + 1)) - \frac{1 - \xi_1}{2}$ of the left curvilinear block. -/
noncomputable def leftBlockX1 (ξ₁ ξ₂ : ℝ) : ℝ :=
  ((1 + ξ₁) / 10) * Real.sin (Real.pi * (ξ₂ + 1)) - (1 - ξ₁) / 2

theorem leftBlockX1_def (ξ₁ ξ₂ : ℝ) :
    leftBlockX1 ξ₁ ξ₂ = ((1 + ξ₁) / 10) * Real.sin (Real.pi * (ξ₂ + 1)) - (1 - ξ₁) / 2 := rfl

/-- Vertical physical coordinate $x_2^{(L)}(\xi_1, \xi_2) = \xi_2$ of the left curvilinear block. -/
def leftBlockX2 (_ ξ₂ : ℝ) : ℝ := ξ₂

theorem leftBlockX2_def (ξ₁ ξ₂ : ℝ) : leftBlockX2 ξ₁ ξ₂ = ξ₂ := rfl

@[simp, grind =]
theorem leftBlockX2_apply (ξ₁ ξ₂ : ℝ) : leftBlockX2 ξ₁ ξ₂ = ξ₂ := rfl

/-- Full 2D coordinate map of the left curvilinear block. -/
noncomputable def leftBlockCoord (ξ₁ ξ₂ : ℝ) : ℝ × ℝ := (leftBlockX1 ξ₁ ξ₂, leftBlockX2 ξ₁ ξ₂)

theorem leftBlockCoord_def (ξ₁ ξ₂ : ℝ) :
    leftBlockCoord ξ₁ ξ₂ = (leftBlockX1 ξ₁ ξ₂, leftBlockX2 ξ₁ ξ₂) := rfl

@[simp, grind =]
theorem leftBlockCoord_apply (ξ₁ ξ₂ : ℝ) : leftBlockCoord ξ₁ ξ₂ = (leftBlockX1 ξ₁ ξ₂, ξ₂) := rfl

/-- Horizontal physical coordinate $x_1^{(R)}(\xi_1, \xi_2) =
\frac{1 - \xi_1}{10}\sin(\pi(\xi_2 + 1)) + \frac{1 + \xi_1}{2}$ of the right curvilinear block. -/
noncomputable def rightBlockX1 (ξ₁ ξ₂ : ℝ) : ℝ :=
  ((1 - ξ₁) / 10) * Real.sin (Real.pi * (ξ₂ + 1)) + (1 + ξ₁) / 2

theorem rightBlockX1_def (ξ₁ ξ₂ : ℝ) :
    rightBlockX1 ξ₁ ξ₂ = ((1 - ξ₁) / 10) * Real.sin (Real.pi * (ξ₂ + 1)) + (1 + ξ₁) / 2 := rfl

/-- Vertical physical coordinate $x_2^{(R)}(\xi_1, \xi_2) = \xi_2$ of the right block. -/
def rightBlockX2 (_ ξ₂ : ℝ) : ℝ := ξ₂

theorem rightBlockX2_def (ξ₁ ξ₂ : ℝ) : rightBlockX2 ξ₁ ξ₂ = ξ₂ := rfl

@[simp, grind =]
theorem rightBlockX2_apply (ξ₁ ξ₂ : ℝ) : rightBlockX2 ξ₁ ξ₂ = ξ₂ := rfl

/-- Full 2D coordinate map of the right curvilinear block. -/
noncomputable def rightBlockCoord (ξ₁ ξ₂ : ℝ) : ℝ × ℝ := (rightBlockX1 ξ₁ ξ₂, rightBlockX2 ξ₁ ξ₂)

theorem rightBlockCoord_def (ξ₁ ξ₂ : ℝ) :
    rightBlockCoord ξ₁ ξ₂ = (rightBlockX1 ξ₁ ξ₂, rightBlockX2 ξ₁ ξ₂) := rfl

@[simp, grind =]
theorem rightBlockCoord_apply (ξ₁ ξ₂ : ℝ) : rightBlockCoord ξ₁ ξ₂ = (rightBlockX1 ξ₁ ξ₂, ξ₂) := rfl

/-- On the east face $\xi_1 = 1$, the left block lies on $x_1 = \frac{1}{5}\sin(\pi(\xi_2 + 1))$. -/
@[simp, grind =]
theorem leftBlockX1_east (ξ₂ : ℝ) :
    leftBlockX1 1 ξ₂ = (1 / 5) * Real.sin (Real.pi * (ξ₂ + 1)) := by rw [leftBlockX1_def]; ring

/-- On the west face $\xi_1 = -1$, the right block lies on $x_1 = \frac{1}{5}\sin(\pi(\xi_2 + 1))$.
-/
@[simp, grind =]
theorem rightBlockX1_west (ξ₂ : ℝ) :
    rightBlockX1 (-1) ξ₂ = (1 / 5) * Real.sin (Real.pi * (ξ₂ + 1)) := by rw [rightBlockX1_def]; ring

/-- Continuous horizontal interface conformity $x_1^{(L)}(1, \xi_2) = x_1^{(R)}(-1, \xi_2)$. -/
theorem leftBlockX1_east_eq_rightBlockX1_west (ξ₂ : ℝ) :
    leftBlockX1 1 ξ₂ = rightBlockX1 (-1) ξ₂ := by rw [leftBlockX1_east, rightBlockX1_west]

/-- Continuous vertical interface conformity $x_2^{(L)}(1, \xi_2) = x_2^{(R)}(-1, \xi_2)$. -/
theorem leftBlockX2_east_eq_rightBlockX2_west (ξ₂ : ℝ) :
    leftBlockX2 1 ξ₂ = rightBlockX2 (-1) ξ₂ := rfl

/-- Full 2D coordinate conformity $x^{(L)}(1, \xi_2) = x^{(R)}(-1, \xi_2)$ along the interface. -/
theorem leftBlockCoord_east_eq_rightBlockCoord_west (ξ₂ : ℝ) :
    leftBlockCoord 1 ξ₂ = rightBlockCoord (-1) ξ₂ := by simp

/-- The west face $\xi_1 = -1$ of the left block maps onto the exterior boundary $x_1 = -1$. -/
@[simp, grind =]
theorem leftBlockX1_west (ξ₂ : ℝ) : leftBlockX1 (-1) ξ₂ = -1 := by rw [leftBlockX1_def]; ring

/-- The east face $\xi_1 = 1$ of the right block maps onto the exterior boundary $x_1 = 1$. -/
@[simp, grind =]
theorem rightBlockX1_east (ξ₂ : ℝ) : rightBlockX1 1 ξ₂ = 1 := by rw [rightBlockX1_def]; ring

/-- Both curvilinear coordinate maps carry $[-1, 1]^2$ into the physical domain $[-1, 1]^2$. -/
theorem leftBlock_and_rightBlock_mem_unitSquare {ξ₁ ξ₂ : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Icc (-1 : ℝ) 1) (hξ₂ : ξ₂ ∈ Set.Icc (-1 : ℝ) 1) :
    leftBlockX1 ξ₁ ξ₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ leftBlockX2 ξ₁ ξ₂ ∈ Set.Icc (-1 : ℝ) 1 ∧
      rightBlockX1 ξ₁ ξ₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ rightBlockX2 ξ₁ ξ₂ ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hξ₁ with ⟨hξ₁_lo, hξ₁_hi⟩
  have hsin_lo : -1 ≤ Real.sin (Real.pi * (ξ₂ + 1)) := Real.neg_one_le_sin _
  have hsin_hi : Real.sin (Real.pi * (ξ₂ + 1)) ≤ 1 := Real.sin_le_one _
  refine ⟨⟨?_, ?_⟩, hξ₂, ⟨?_, ?_⟩, hξ₂⟩ <;>
    simp only [leftBlockX1_def, rightBlockX1_def] <;> nlinarith

/-- Exact Jacobian determinant $J^{(L)}(\xi_2) = \frac{1}{2} + \frac{1}{10}\sin(\pi(\xi_2 + 1))$. -/
noncomputable def leftBlockJacobian (ξ₂ : ℝ) : ℝ :=
  1 / 2 + (1 / 10) * Real.sin (Real.pi * (ξ₂ + 1))

theorem leftBlockJacobian_def (ξ₂ : ℝ) :
    leftBlockJacobian ξ₂ = 1 / 2 + (1 / 10) * Real.sin (Real.pi * (ξ₂ + 1)) := rfl

/-- Exact Jacobian determinant $J^{(R)}(\xi_2) = \frac{1}{2} - \frac{1}{10}\sin(\pi(\xi_2 + 1))$. -/
noncomputable def rightBlockJacobian (ξ₂ : ℝ) : ℝ :=
  1 / 2 - (1 / 10) * Real.sin (Real.pi * (ξ₂ + 1))

theorem rightBlockJacobian_def (ξ₂ : ℝ) :
    rightBlockJacobian ξ₂ = 1 / 2 - (1 / 10) * Real.sin (Real.pi * (ξ₂ + 1)) := rfl

/-- Uniform lower bound $2/5 \le J^{(L)}(\xi_2)$ for the left-block Jacobian determinant. -/
theorem two_fifths_le_leftBlockJacobian (ξ₂ : ℝ) : 2 / 5 ≤ leftBlockJacobian ξ₂ := by
  have hsin : -1 ≤ Real.sin (Real.pi * (ξ₂ + 1)) := Real.neg_one_le_sin _
  rw [leftBlockJacobian_def]; linarith

/-- Uniform strict positivity $0 < J^{(L)}(\xi_2)$ of the left-block Jacobian determinant. -/
theorem leftBlockJacobian_pos (ξ₂ : ℝ) : 0 < leftBlockJacobian ξ₂ :=
  lt_of_lt_of_le (by norm_num) (two_fifths_le_leftBlockJacobian ξ₂)

/-- Uniform lower bound $2/5 \le J^{(R)}(\xi_2)$ for the right-block Jacobian determinant. -/
theorem two_fifths_le_rightBlockJacobian (ξ₂ : ℝ) : 2 / 5 ≤ rightBlockJacobian ξ₂ := by
  have hsin : Real.sin (Real.pi * (ξ₂ + 1)) ≤ 1 := Real.sin_le_one _
  rw [rightBlockJacobian_def]; linarith

/-- Uniform strict positivity $0 < J^{(R)}(\xi_2)$ of the right-block Jacobian determinant. -/
theorem rightBlockJacobian_pos (ξ₂ : ℝ) : 0 < rightBlockJacobian ξ₂ :=
  lt_of_lt_of_le (by norm_num) (two_fifths_le_rightBlockJacobian ξ₂)

/-- Partial derivative $\partial x_1^{(L)} / \partial \xi_1 = J^{(L)}(\xi_2)$. -/
theorem hasDerivAt_leftBlockX1_xi1 (ξ₁ ξ₂ : ℝ) :
    HasDerivAt (fun s ↦ leftBlockX1 s ξ₂) (leftBlockJacobian ξ₂) ξ₁ := by
  unfold leftBlockX1; rw [leftBlockJacobian_def]
  exact (((((hasDerivAt_id ξ₁).const_add 1).div_const 10).mul_const _).sub
    (((hasDerivAt_const ξ₁ (1 : ℝ)).sub (hasDerivAt_id ξ₁)).div_const 2)).congr_deriv (by ring)

/-- Partial derivative $\partial x_1^{(L)} / \partial \xi_2 =
\frac{1 + \xi_1}{10}\pi\cos(\pi(\xi_2 + 1))$. -/
theorem hasDerivAt_leftBlockX1_xi2 (ξ₁ ξ₂ : ℝ) :
    HasDerivAt (fun s ↦ leftBlockX1 ξ₁ s)
      (((1 + ξ₁) / 10) * Real.pi * Real.cos (Real.pi * (ξ₂ + 1))) ξ₂ := by
  have harg : HasDerivAt (fun s ↦ Real.pi * (s + 1)) Real.pi ξ₂ := by
    simpa using ((hasDerivAt_id ξ₂).add_const (1 : ℝ)).const_mul Real.pi
  unfold leftBlockX1
  exact ((((Real.hasDerivAt_sin _).comp ξ₂ harg).const_mul _).sub_const _).congr_deriv (by ring)

/-- Partial derivative $\partial x_1^{(R)} / \partial \xi_1 = J^{(R)}(\xi_2)$. -/
theorem hasDerivAt_rightBlockX1_xi1 (ξ₁ ξ₂ : ℝ) :
    HasDerivAt (fun s ↦ rightBlockX1 s ξ₂) (rightBlockJacobian ξ₂) ξ₁ := by
  unfold rightBlockX1; rw [rightBlockJacobian_def]
  exact (((((hasDerivAt_const ξ₁ (1 : ℝ)).sub (hasDerivAt_id ξ₁)).div_const 10).mul_const _).add
    (((hasDerivAt_id ξ₁).const_add 1).div_const 2)).congr_deriv (by ring)

/-- Partial derivative $\partial x_1^{(R)} / \partial \xi_2 =
\frac{1 - \xi_1}{10}\pi\cos(\pi(\xi_2 + 1))$. -/
theorem hasDerivAt_rightBlockX1_xi2 (ξ₁ ξ₂ : ℝ) :
    HasDerivAt (fun s ↦ rightBlockX1 ξ₁ s)
      (((1 - ξ₁) / 10) * Real.pi * Real.cos (Real.pi * (ξ₂ + 1))) ξ₂ := by
  have harg : HasDerivAt (fun s ↦ Real.pi * (s + 1)) Real.pi ξ₂ := by
    simpa using ((hasDerivAt_id ξ₂).add_const (1 : ℝ)).const_mul Real.pi
  unfold rightBlockX1
  exact ((((Real.hasDerivAt_sin _).comp ξ₂ harg).const_mul _).add_const _).congr_deriv (by ring)

/-- Two-dimensional coordinate-transform Jacobian determinant
$J = (\partial x_1/\partial \xi_1)(\partial x_2/\partial \xi_2) -
(\partial x_2/\partial \xi_1)(\partial x_1/\partial \xi_2)$. -/
noncomputable def coordJacobian2D (x₁ x₂ : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ) : ℝ :=
  deriv (fun s ↦ x₁ s ξ₂) ξ₁ * deriv (fun s ↦ x₂ ξ₁ s) ξ₂ -
    deriv (fun s ↦ x₂ s ξ₂) ξ₁ * deriv (fun s ↦ x₁ ξ₁ s) ξ₂

theorem coordJacobian2D_def (x₁ x₂ : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ) :
    coordJacobian2D x₁ x₂ ξ₁ ξ₂ =
      deriv (fun s ↦ x₁ s ξ₂) ξ₁ * deriv (fun s ↦ x₂ ξ₁ s) ξ₂ -
        deriv (fun s ↦ x₂ s ξ₂) ξ₁ * deriv (fun s ↦ x₁ ξ₁ s) ξ₂ := rfl

/-- The Jacobian determinant of the left block equals `leftBlockJacobian ξ₂`. -/
@[simp, grind =]
theorem coordJacobian2D_leftBlock (ξ₁ ξ₂ : ℝ) :
    coordJacobian2D leftBlockX1 leftBlockX2 ξ₁ ξ₂ = leftBlockJacobian ξ₂ := by
  rw [coordJacobian2D_def, (hasDerivAt_leftBlockX1_xi1 ξ₁ ξ₂).deriv]; simp

/-- The Jacobian determinant of the right block equals `rightBlockJacobian ξ₂`. -/
@[simp, grind =]
theorem coordJacobian2D_rightBlock (ξ₁ ξ₂ : ℝ) :
    coordJacobian2D rightBlockX1 rightBlockX2 ξ₁ ξ₂ = rightBlockJacobian ξ₂ := by
  rw [coordJacobian2D_def, (hasDerivAt_rightBlockX1_xi1 ξ₁ ξ₂).deriv]; simp

/-- Constant-$\xi_1$ face surface Jacobian
$S_J = J \sqrt{(\partial \xi_1 / \partial x_2)^2 + (\partial \xi_1 / \partial x_1)^2}$ expressed
via the metric identities $J (\partial \xi_1 / \partial x_1) = \partial x_2 / \partial \xi_2$ and
$J (\partial \xi_1 / \partial x_2) = -\partial x_1 / \partial \xi_2$. -/
noncomputable def xi1SurfaceJacobian (x₁ x₂ : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ) : ℝ :=
  let J := coordJacobian2D x₁ x₂ ξ₁ ξ₂
  J * Real.sqrt ((-deriv (fun s ↦ x₁ ξ₁ s) ξ₂ / J) ^ 2 + (deriv (fun s ↦ x₂ ξ₁ s) ξ₂ / J) ^ 2)

theorem xi1SurfaceJacobian_def (x₁ x₂ : ℝ → ℝ → ℝ) (ξ₁ ξ₂ : ℝ) :
    xi1SurfaceJacobian x₁ x₂ ξ₁ ξ₂ =
      coordJacobian2D x₁ x₂ ξ₁ ξ₂ *
        Real.sqrt ((-deriv (fun s ↦ x₁ ξ₁ s) ξ₂ / coordJacobian2D x₁ x₂ ξ₁ ξ₂) ^ 2 +
          (deriv (fun s ↦ x₂ ξ₁ s) ξ₂ / coordJacobian2D x₁ x₂ ξ₁ ξ₂) ^ 2) := rfl

/-- When $J > 0$, `xi1SurfaceJacobian` equals the tangential speed
$\sqrt{(\partial x_1 / \partial \xi_2)^2 + (\partial x_2 / \partial \xi_2)^2}$. -/
theorem xi1SurfaceJacobian_eq_sqrt_tangent_sq {x₁ x₂ : ℝ → ℝ → ℝ} {ξ₁ ξ₂ : ℝ}
    (hJ : 0 < coordJacobian2D x₁ x₂ ξ₁ ξ₂) :
    xi1SurfaceJacobian x₁ x₂ ξ₁ ξ₂ =
      Real.sqrt (deriv (fun s ↦ x₁ ξ₁ s) ξ₂ ^ 2 + deriv (fun s ↦ x₂ ξ₁ s) ξ₂ ^ 2) := by
  rw [xi1SurfaceJacobian_def]; set J := coordJacobian2D x₁ x₂ ξ₁ ξ₂; have hJ_ne : J ≠ 0 := hJ.ne'
  calc J * Real.sqrt ((-deriv (fun s ↦ x₁ ξ₁ s) ξ₂ / J) ^ 2 +
          (deriv (fun s ↦ x₂ ξ₁ s) ξ₂ / J) ^ 2)
      = Real.sqrt (J ^ 2) * Real.sqrt ((-deriv (fun s ↦ x₁ ξ₁ s) ξ₂ / J) ^ 2 +
          (deriv (fun s ↦ x₂ ξ₁ s) ξ₂ / J) ^ 2) := by rw [Real.sqrt_sq hJ.le]
    _ = Real.sqrt (J ^ 2 * ((-deriv (fun s ↦ x₁ ξ₁ s) ξ₂ / J) ^ 2 +
          (deriv (fun s ↦ x₂ ξ₁ s) ξ₂ / J) ^ 2)) := (Real.sqrt_mul (sq_nonneg J) _).symm
    _ = Real.sqrt (deriv (fun s ↦ x₁ ξ₁ s) ξ₂ ^ 2 + deriv (fun s ↦ x₂ ξ₁ s) ξ₂ ^ 2) := by
        congr 1; field_simp [hJ_ne]

/-- Exact arc-length speed $S_J(\xi_2) = \sqrt{1 + (\pi/5)^2 \cos^2(\pi(\xi_2 + 1))}$ along the
sinusoidal interface $x_1 = \frac{1}{5}\sin(\pi(\xi_2 + 1))$, $x_2 = \xi_2$. -/
noncomputable def interfaceCurveSpeed (ξ₂ : ℝ) : ℝ :=
  Real.sqrt (1 + (Real.pi / 5) ^ 2 * Real.cos (Real.pi * (ξ₂ + 1)) ^ 2)

theorem interfaceCurveSpeed_def (ξ₂ : ℝ) :
    interfaceCurveSpeed ξ₂ =
      Real.sqrt (1 + (Real.pi / 5) ^ 2 * Real.cos (Real.pi * (ξ₂ + 1)) ^ 2) := rfl

/-- Uniform lower bound $1 \le S_J(\xi_2)$ on the curved sinusoidal interface speed. -/
theorem one_le_interfaceCurveSpeed (ξ₂ : ℝ) : 1 ≤ interfaceCurveSpeed ξ₂ := by
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ interfaceCurveSpeed ξ₂ := by
      rw [interfaceCurveSpeed_def]; apply Real.sqrt_le_sqrt
      have hsq : 0 ≤ (Real.pi / 5) ^ 2 * Real.cos (Real.pi * (ξ₂ + 1)) ^ 2 := by positivity
      linarith

/-- Strict positivity $0 < S_J(\xi_2)$ of the curved sinusoidal interface speed for all $\xi_2$. -/
theorem interfaceCurveSpeed_pos (ξ₂ : ℝ) : 0 < interfaceCurveSpeed ξ₂ :=
  lt_of_lt_of_le zero_lt_one (one_le_interfaceCurveSpeed ξ₂)

/-- Non-constancy witness: the curved sinusoidal interface speed varies genuinely along the
interface ($S_J(0) = \sqrt{1 + (\pi/5)^2} > 1 = S_J(1/2)$). -/
theorem interfaceCurveSpeed_nonconst : interfaceCurveSpeed 0 ≠ interfaceCurveSpeed (1 / 2) := by
  have h0 : 1 < interfaceCurveSpeed 0 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < interfaceCurveSpeed 0 := by
        rw [interfaceCurveSpeed_def]
        have hcos : Real.cos (Real.pi * (0 + 1)) = -1 := by simp
        rw [hcos]; apply Real.sqrt_lt_sqrt (by norm_num)
        have hpi : 0 < (Real.pi / 5) ^ 2 := sq_pos_of_pos (div_pos Real.pi_pos (by norm_num))
        linarith
  have hhalf : interfaceCurveSpeed (1 / 2) = 1 := by
    rw [interfaceCurveSpeed_def]
    have harg : Real.pi * (1 / 2 + 1) = Real.pi / 2 + Real.pi := by ring
    rw [harg, Real.cos_add_pi, Real.cos_pi_div_two]; norm_num
  rw [hhalf]; exact h0.ne'

/-- On the east face $\xi_1 = 1$ of the left block, `xi1SurfaceJacobian` equals
`interfaceCurveSpeed ξ₂`. -/
@[simp, grind =]
theorem xi1SurfaceJacobian_leftBlock_east (ξ₂ : ℝ) :
    xi1SurfaceJacobian leftBlockX1 leftBlockX2 1 ξ₂ = interfaceCurveSpeed ξ₂ := by
  have hJ : 0 < coordJacobian2D leftBlockX1 leftBlockX2 1 ξ₂ := by
    rw [coordJacobian2D_leftBlock]; exact leftBlockJacobian_pos ξ₂
  rw [xi1SurfaceJacobian_eq_sqrt_tangent_sq hJ, (hasDerivAt_leftBlockX1_xi2 1 ξ₂).deriv,
    interfaceCurveSpeed_def]
  have hx2 : deriv (fun s ↦ leftBlockX2 1 s) ξ₂ = 1 := (hasDerivAt_id ξ₂).deriv
  rw [hx2]; congr 1; ring

/-- On the west face $\xi_1 = -1$ of the right block, `xi1SurfaceJacobian` equals
`interfaceCurveSpeed ξ₂`. -/
@[simp, grind =]
theorem xi1SurfaceJacobian_rightBlock_west (ξ₂ : ℝ) :
    xi1SurfaceJacobian rightBlockX1 rightBlockX2 (-1) ξ₂ = interfaceCurveSpeed ξ₂ := by
  have hJ : 0 < coordJacobian2D rightBlockX1 rightBlockX2 (-1) ξ₂ := by
    rw [coordJacobian2D_rightBlock]; exact rightBlockJacobian_pos ξ₂
  rw [xi1SurfaceJacobian_eq_sqrt_tangent_sq hJ, (hasDerivAt_rightBlockX1_xi2 (-1) ξ₂).deriv,
    interfaceCurveSpeed_def]
  have hx2 : deriv (fun s ↦ rightBlockX2 (-1) s) ξ₂ = 1 := (hasDerivAt_id ξ₂).deriv
  rw [hx2]; congr 1; ring

/-- Surface-Jacobian agreement between the left east face ($\xi_1 = 1$) and right west face
($\xi_1 = -1$). -/
theorem xi1SurfaceJacobian_leftBlock_east_eq_rightBlock_west (ξ₂ : ℝ) :
    xi1SurfaceJacobian leftBlockX1 leftBlockX2 1 ξ₂ =
      xi1SurfaceJacobian rightBlockX1 rightBlockX2 (-1) ξ₂ := by
  rw [xi1SurfaceJacobian_leftBlock_east, xi1SurfaceJacobian_rightBlock_west]

/-- Horizontal coordinate $x_1^{(RT)}(\xi_1, \xi_2) = x_1^{(R)}(\xi_1, (\xi_2 + 1)/2)$ of the
right-top block in the 2-to-1 T-intersection coupling. -/
noncomputable def rightTopBlockX1 (ξ₁ ξ₂ : ℝ) : ℝ := rightBlockX1 ξ₁ ((ξ₂ + 1) / 2)

theorem rightTopBlockX1_def (ξ₁ ξ₂ : ℝ) :
    rightTopBlockX1 ξ₁ ξ₂ = rightBlockX1 ξ₁ ((ξ₂ + 1) / 2) := rfl

/-- Vertical coordinate $x_2^{(RT)}(\xi_1, \xi_2) = (\xi_2 + 1)/2$ of the right-top block. -/
noncomputable def rightTopBlockX2 (ξ₁ ξ₂ : ℝ) : ℝ := rightBlockX2 ξ₁ ((ξ₂ + 1) / 2)

theorem rightTopBlockX2_def (ξ₁ ξ₂ : ℝ) :
    rightTopBlockX2 ξ₁ ξ₂ = rightBlockX2 ξ₁ ((ξ₂ + 1) / 2) := rfl

@[simp, grind =]
theorem rightTopBlockX2_apply (ξ₁ ξ₂ : ℝ) : rightTopBlockX2 ξ₁ ξ₂ = (ξ₂ + 1) / 2 := rfl

/-- Full 2D coordinate map of the right-top block in the 2-to-1 T-intersection coupling. -/
noncomputable def rightTopBlockCoord (ξ₁ ξ₂ : ℝ) : ℝ × ℝ :=
  (rightTopBlockX1 ξ₁ ξ₂, rightTopBlockX2 ξ₁ ξ₂)

theorem rightTopBlockCoord_def (ξ₁ ξ₂ : ℝ) :
    rightTopBlockCoord ξ₁ ξ₂ = (rightTopBlockX1 ξ₁ ξ₂, rightTopBlockX2 ξ₁ ξ₂) := rfl

/-- Horizontal coordinate $x_1^{(RB)}(\xi_1, \xi_2) = x_1^{(R)}(\xi_1, (\xi_2 - 1)/2)$ of the
right-bottom block in the 2-to-1 T-intersection coupling. -/
noncomputable def rightBottomBlockX1 (ξ₁ ξ₂ : ℝ) : ℝ := rightBlockX1 ξ₁ ((ξ₂ - 1) / 2)

theorem rightBottomBlockX1_def (ξ₁ ξ₂ : ℝ) :
    rightBottomBlockX1 ξ₁ ξ₂ = rightBlockX1 ξ₁ ((ξ₂ - 1) / 2) := rfl

/-- Vertical coordinate $x_2^{(RB)}(\xi_1, \xi_2) = (\xi_2 - 1)/2$ of the right-bottom block. -/
noncomputable def rightBottomBlockX2 (ξ₁ ξ₂ : ℝ) : ℝ := rightBlockX2 ξ₁ ((ξ₂ - 1) / 2)

theorem rightBottomBlockX2_def (ξ₁ ξ₂ : ℝ) :
    rightBottomBlockX2 ξ₁ ξ₂ = rightBlockX2 ξ₁ ((ξ₂ - 1) / 2) := rfl

@[simp, grind =]
theorem rightBottomBlockX2_apply (ξ₁ ξ₂ : ℝ) : rightBottomBlockX2 ξ₁ ξ₂ = (ξ₂ - 1) / 2 := rfl

/-- Full 2D coordinate map of the right-bottom block in the 2-to-1 T-intersection coupling. -/
noncomputable def rightBottomBlockCoord (ξ₁ ξ₂ : ℝ) : ℝ × ℝ :=
  (rightBottomBlockX1 ξ₁ ξ₂, rightBottomBlockX2 ξ₁ ξ₂)

theorem rightBottomBlockCoord_def (ξ₁ ξ₂ : ℝ) :
    rightBottomBlockCoord ξ₁ ξ₂ = (rightBottomBlockX1 ξ₁ ξ₂, rightBottomBlockX2 ξ₁ ξ₂) := rfl

/-- West-face conformity of the right-top block with the upper half $\eta = (\xi_2 + 1)/2$ of the
left block's east face. -/
theorem rightTopBlockCoord_west (ξ₂ : ℝ) :
    rightTopBlockCoord (-1) ξ₂ = leftBlockCoord 1 ((ξ₂ + 1) / 2) := by
  simp [rightTopBlockCoord_def, rightTopBlockX1_def]

/-- West-face conformity of the right-bottom block with the lower half $\eta = (\xi_2 - 1)/2$ of
the left block's east face. -/
theorem rightBottomBlockCoord_west (ξ₂ : ℝ) :
    rightBottomBlockCoord (-1) ξ₂ = leftBlockCoord 1 ((ξ₂ - 1) / 2) := by
  simp [rightBottomBlockCoord_def, rightBottomBlockX1_def]

/-- Conforming horizontal interface at $x_2 = 0$ between the north face of `rightBottomBlockCoord`
and the south face of `rightTopBlockCoord`. -/
theorem rightBottomBlockCoord_north_eq_rightTopBlockCoord_south (ξ₁ : ℝ) :
    rightBottomBlockCoord ξ₁ 1 = rightTopBlockCoord ξ₁ (-1) := by
  simp [rightBottomBlockCoord_def, rightTopBlockCoord_def, rightBottomBlockX1_def,
    rightTopBlockX1_def]

/-- First-coordinate halving $x_1^{(R)}((\xi_1 + 1)/2, \xi_2)$ at $(\xi_1, \xi_2) = (-1, 0)$ gives
$1/2 \neq 0 = x_1^{(L)}(1, 0)$, confirming that T-junction halving acts on $\xi_2$. -/
theorem rightBlockX1_firstArg_halving_ne_leftBlockX1 :
    rightBlockX1 (((-1 : ℝ) + 1) / 2) 0 ≠ leftBlockX1 1 0 := by
  simp [rightBlockX1_def, leftBlockX1_def]

/-- Exact Jacobian determinant $J^{(RT)}(\xi_2) = \frac{1}{2} J^{(R)}((\xi_2 + 1)/2)$. -/
noncomputable def rightTopBlockJacobian (ξ₂ : ℝ) : ℝ :=
  (1 / 2) * rightBlockJacobian ((ξ₂ + 1) / 2)

theorem rightTopBlockJacobian_def (ξ₂ : ℝ) :
    rightTopBlockJacobian ξ₂ = (1 / 2) * rightBlockJacobian ((ξ₂ + 1) / 2) := rfl

/-- Exact Jacobian determinant $J^{(RB)}(\xi_2) = \frac{1}{2} J^{(R)}((\xi_2 - 1)/2)$. -/
noncomputable def rightBottomBlockJacobian (ξ₂ : ℝ) : ℝ :=
  (1 / 2) * rightBlockJacobian ((ξ₂ - 1) / 2)

theorem rightBottomBlockJacobian_def (ξ₂ : ℝ) :
    rightBottomBlockJacobian ξ₂ = (1 / 2) * rightBlockJacobian ((ξ₂ - 1) / 2) := rfl

/-- Uniform lower bound $1/5 \le J^{(RT)}(\xi_2)$ for the right-top block Jacobian. -/
theorem one_fifth_le_rightTopBlockJacobian (ξ₂ : ℝ) : 1 / 5 ≤ rightTopBlockJacobian ξ₂ := by
  have h := two_fifths_le_rightBlockJacobian ((ξ₂ + 1) / 2)
  rw [rightTopBlockJacobian_def]; linarith

/-- Uniform strict positivity $0 < J^{(RT)}(\xi_2)$ of the right-top block Jacobian. -/
theorem rightTopBlockJacobian_pos (ξ₂ : ℝ) : 0 < rightTopBlockJacobian ξ₂ :=
  lt_of_lt_of_le (by norm_num) (one_fifth_le_rightTopBlockJacobian ξ₂)

/-- Uniform lower bound $1/5 \le J^{(RB)}(\xi_2)$ for the right-bottom block Jacobian. -/
theorem one_fifth_le_rightBottomBlockJacobian (ξ₂ : ℝ) : 1 / 5 ≤ rightBottomBlockJacobian ξ₂ := by
  have h := two_fifths_le_rightBlockJacobian ((ξ₂ - 1) / 2)
  rw [rightBottomBlockJacobian_def]; linarith

/-- Uniform strict positivity $0 < J^{(RB)}(\xi_2)$ of the right-bottom block Jacobian. -/
theorem rightBottomBlockJacobian_pos (ξ₂ : ℝ) : 0 < rightBottomBlockJacobian ξ₂ :=
  lt_of_lt_of_le (by norm_num) (one_fifth_le_rightBottomBlockJacobian ξ₂)

private lemma hasDerivAt_rightTopBlockX1_xi2 (ξ₁ ξ₂ : ℝ) :
    HasDerivAt (fun s ↦ rightTopBlockX1 ξ₁ s)
      ((1 / 2) * (((1 - ξ₁) / 10) * Real.pi *
        Real.cos (Real.pi * ((ξ₂ + 1) / 2 + 1)))) ξ₂ := by
  have hhalf : HasDerivAt (fun s ↦ (s + 1) / 2) (1 / 2) ξ₂ := by
    simpa using ((hasDerivAt_id ξ₂).add_const (1 : ℝ)).div_const 2
  exact ((hasDerivAt_rightBlockX1_xi2 ξ₁ ((ξ₂ + 1) / 2)).comp ξ₂ hhalf).congr_deriv (by ring)

private lemma hasDerivAt_rightTopBlockX2_xi2 (ξ₁ ξ₂ : ℝ) :
    HasDerivAt (fun s ↦ rightTopBlockX2 ξ₁ s) (1 / 2) ξ₂ := by
  simpa [rightTopBlockX2_def] using ((hasDerivAt_id ξ₂).add_const (1 : ℝ)).div_const 2

private lemma hasDerivAt_rightBottomBlockX1_xi2 (ξ₁ ξ₂ : ℝ) :
    HasDerivAt (fun s ↦ rightBottomBlockX1 ξ₁ s)
      ((1 / 2) * (((1 - ξ₁) / 10) * Real.pi *
        Real.cos (Real.pi * ((ξ₂ - 1) / 2 + 1)))) ξ₂ := by
  have hhalf : HasDerivAt (fun s ↦ (s - 1) / 2) (1 / 2) ξ₂ := by
    simpa using ((hasDerivAt_id ξ₂).sub_const (1 : ℝ)).div_const 2
  exact ((hasDerivAt_rightBlockX1_xi2 ξ₁ ((ξ₂ - 1) / 2)).comp ξ₂ hhalf).congr_deriv (by ring)

private lemma hasDerivAt_rightBottomBlockX2_xi2 (ξ₁ ξ₂ : ℝ) :
    HasDerivAt (fun s ↦ rightBottomBlockX2 ξ₁ s) (1 / 2) ξ₂ := by
  simpa [rightBottomBlockX2_def] using ((hasDerivAt_id ξ₂).sub_const (1 : ℝ)).div_const 2

/-- The 2D Jacobian determinant of the right-top block equals `rightTopBlockJacobian ξ₂`. -/
@[simp, grind =]
theorem coordJacobian2D_rightTopBlock (ξ₁ ξ₂ : ℝ) :
    coordJacobian2D rightTopBlockX1 rightTopBlockX2 ξ₁ ξ₂ = rightTopBlockJacobian ξ₂ := by
  have hx1 : deriv (fun s ↦ rightTopBlockX1 s ξ₂) ξ₁ = rightBlockJacobian ((ξ₂ + 1) / 2) :=
    (hasDerivAt_rightBlockX1_xi1 ξ₁ ((ξ₂ + 1) / 2)).deriv
  have hx2 : deriv (fun s ↦ rightTopBlockX2 s ξ₂) ξ₁ = 0 :=
    (hasDerivAt_const ξ₁ ((ξ₂ + 1) / 2)).deriv
  rw [coordJacobian2D_def, hx1, (hasDerivAt_rightTopBlockX2_xi2 ξ₁ ξ₂).deriv, hx2,
    rightTopBlockJacobian_def]
  ring

/-- The 2D Jacobian determinant of the right-bottom block equals `rightBottomBlockJacobian ξ₂`. -/
@[simp, grind =]
theorem coordJacobian2D_rightBottomBlock (ξ₁ ξ₂ : ℝ) :
    coordJacobian2D rightBottomBlockX1 rightBottomBlockX2 ξ₁ ξ₂ = rightBottomBlockJacobian ξ₂ := by
  have hx1 : deriv (fun s ↦ rightBottomBlockX1 s ξ₂) ξ₁ = rightBlockJacobian ((ξ₂ - 1) / 2) :=
    (hasDerivAt_rightBlockX1_xi1 ξ₁ ((ξ₂ - 1) / 2)).deriv
  have hx2 : deriv (fun s ↦ rightBottomBlockX2 s ξ₂) ξ₁ = 0 :=
    (hasDerivAt_const ξ₁ ((ξ₂ - 1) / 2)).deriv
  rw [coordJacobian2D_def, hx1, (hasDerivAt_rightBottomBlockX2_xi2 ξ₁ ξ₂).deriv, hx2,
    rightBottomBlockJacobian_def]
  ring

private lemma half_mul_sqrt (a : ℝ) : (1 / 2 : ℝ) * Real.sqrt a = Real.sqrt ((1 / 4) * a) := by
  have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- On the west face $\xi_1 = -1$ of the right-top block, the surface Jacobian equals
$\frac{1}{2} S_J((\xi_2 + 1)/2)$, matching the interface fraction $\Delta = 1/2$. -/
@[simp, grind =]
theorem xi1SurfaceJacobian_rightTopBlock_west (ξ₂ : ℝ) :
    xi1SurfaceJacobian rightTopBlockX1 rightTopBlockX2 (-1) ξ₂ =
      (1 / 2) * interfaceCurveSpeed ((ξ₂ + 1) / 2) := by
  have hJ : 0 < coordJacobian2D rightTopBlockX1 rightTopBlockX2 (-1) ξ₂ := by
    rw [coordJacobian2D_rightTopBlock]; exact rightTopBlockJacobian_pos ξ₂
  rw [xi1SurfaceJacobian_eq_sqrt_tangent_sq hJ,
    (hasDerivAt_rightTopBlockX1_xi2 (-1) ξ₂).deriv,
    (hasDerivAt_rightTopBlockX2_xi2 (-1) ξ₂).deriv, interfaceCurveSpeed_def, half_mul_sqrt]
  congr 1; ring

/-- On the west face $\xi_1 = -1$ of the right-bottom block, the surface Jacobian equals
$\frac{1}{2} S_J((\xi_2 - 1)/2)$, matching the interface fraction $\Delta = 1/2$. -/
@[simp, grind =]
theorem xi1SurfaceJacobian_rightBottomBlock_west (ξ₂ : ℝ) :
    xi1SurfaceJacobian rightBottomBlockX1 rightBottomBlockX2 (-1) ξ₂ =
      (1 / 2) * interfaceCurveSpeed ((ξ₂ - 1) / 2) := by
  have hJ : 0 < coordJacobian2D rightBottomBlockX1 rightBottomBlockX2 (-1) ξ₂ := by
    rw [coordJacobian2D_rightBottomBlock]; exact rightBottomBlockJacobian_pos ξ₂
  rw [xi1SurfaceJacobian_eq_sqrt_tangent_sq hJ,
    (hasDerivAt_rightBottomBlockX1_xi2 (-1) ξ₂).deriv,
    (hasDerivAt_rightBottomBlockX2_xi2 (-1) ξ₂).deriv, interfaceCurveSpeed_def, half_mul_sqrt]
  congr 1; ring

end CurvilinearCoordinates

/-! ### 3. Discrete Multiblock $L^2$ Error Measure and Convergence-Rate Formula -/

section ErrorAndConvergenceRate

/-- Single-block discrete acoustic energy-norm squared error
$\frac{\rho}{2}\Delta \mathbf{v}_1^T W \Delta \mathbf{v}_1 +
\frac{\rho}{2}\Delta \mathbf{v}_2^T W \Delta \mathbf{v}_2 +
\frac{1}{2\lambda}\Delta \mathbf{p}^T W \Delta \mathbf{p}$ for volume quadrature matrix $W$. -/
noncomputable def blockAcousticEnergyErrorSq {m : ℕ} (ρ lam : ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (dv₁ dv₂ dp : Fin m → ℝ) : ℝ :=
  (ρ / 2) * (dv₁ ⬝ᵥ (W *ᵥ dv₁)) + (ρ / 2) * (dv₂ ⬝ᵥ (W *ᵥ dv₂)) +
    (1 / (2 * lam)) * (dp ⬝ᵥ (W *ᵥ dp))

theorem blockAcousticEnergyErrorSq_def {m : ℕ} (ρ lam : ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (dv₁ dv₂ dp : Fin m → ℝ) :
    blockAcousticEnergyErrorSq ρ lam W dv₁ dv₂ dp =
      (ρ / 2) * (dv₁ ⬝ᵥ (W *ᵥ dv₁)) + (ρ / 2) * (dv₂ ⬝ᵥ (W *ᵥ dv₂)) +
        (1 / (2 * lam)) * (dp ⬝ᵥ (W *ᵥ dp)) := rfl

/-- Non-negativity of `blockAcousticEnergyErrorSq` for $\rho, \lambda > 0$ and positive definite
$W$. -/
theorem blockAcousticEnergyErrorSq_nonneg {m : ℕ} {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) (dv₁ dv₂ dp : Fin m → ℝ) :
    0 ≤ blockAcousticEnergyErrorSq ρ lam W dv₁ dv₂ dp := by
  have h1 : 0 ≤ dv₁ ⬝ᵥ (W *ᵥ dv₁) := by simpa using hW.posSemidef.dotProduct_mulVec_nonneg dv₁
  have h2 : 0 ≤ dv₂ ⬝ᵥ (W *ᵥ dv₂) := by simpa using hW.posSemidef.dotProduct_mulVec_nonneg dv₂
  have h3 : 0 ≤ dp ⬝ᵥ (W *ᵥ dp) := by simpa using hW.posSemidef.dotProduct_mulVec_nonneg dp
  rw [blockAcousticEnergyErrorSq_def]; positivity

private lemma eq_zero_of_posDef_quad_nonpos {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.PosDef) {u : Fin m → ℝ} (hu : u ⬝ᵥ (W *ᵥ u) ≤ 0) : u = 0 := by
  by_contra hne
  have hpos : 0 < u ⬝ᵥ (W *ᵥ u) := by simpa using hW.dotProduct_mulVec_pos hne
  linarith

/-- Definiteness of `blockAcousticEnergyErrorSq`: for $\rho, \lambda > 0$ and positive definite $W$,
the squared error vanishes if and only if all three grid error vectors vanish. -/
theorem blockAcousticEnergyErrorSq_eq_zero_iff {m : ℕ} {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) (dv₁ dv₂ dp : Fin m → ℝ) :
    blockAcousticEnergyErrorSq ρ lam W dv₁ dv₂ dp = 0 ↔ dv₁ = 0 ∧ dv₂ = 0 ∧ dp = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by simp [blockAcousticEnergyErrorSq_def, h1, h2, h3]⟩
  have hq1 : 0 ≤ dv₁ ⬝ᵥ (W *ᵥ dv₁) := by simpa using hW.posSemidef.dotProduct_mulVec_nonneg dv₁
  have hq2 : 0 ≤ dv₂ ⬝ᵥ (W *ᵥ dv₂) := by simpa using hW.posSemidef.dotProduct_mulVec_nonneg dv₂
  have hq3 : 0 ≤ dp ⬝ᵥ (W *ᵥ dp) := by simpa using hW.posSemidef.dotProduct_mulVec_nonneg dp
  have hc1 : 0 < ρ / 2 := by positivity
  have hc3 : 0 < 1 / (2 * lam) := by positivity
  rw [blockAcousticEnergyErrorSq_def] at h
  exact ⟨eq_zero_of_posDef_quad_nonpos hW (by nlinarith),
    eq_zero_of_posDef_quad_nonpos hW (by nlinarith),
    eq_zero_of_posDef_quad_nonpos hW (by nlinarith)⟩

/-- Empirical logarithmic convergence rate
$\frac{\log \varepsilon_f - \log \varepsilon_c}{\log N_c - \log N_f}$ between a finer resolution
$(N_f, \varepsilon_f)$ and a coarser resolution $(N_c, \varepsilon_c)$. -/
noncomputable def convergenceRate (εf εc Nf Nc : ℝ) : ℝ :=
  (Real.log εf - Real.log εc) / (Real.log Nc - Real.log Nf)

theorem convergenceRate_def :
    convergenceRate = fun εf εc Nf Nc ↦
      (Real.log εf - Real.log εc) / (Real.log Nc - Real.log Nf) := rfl

@[simp, grind =]
theorem convergenceRate_apply (εf εc Nf Nc : ℝ) :
    convergenceRate εf εc Nf Nc =
      (Real.log εf - Real.log εc) / (Real.log Nc - Real.log Nf) := rfl

/-- Exact order recovery: for $C > 0$, $N_c, N_f > 0$ with $N_c \neq N_f$, and any $p \in
\mathbb{R}$, the empirical convergence rate of $\varepsilon(N) = C N^{-p}$ equals $p$. -/
theorem convergenceRate_rpow {C Nc Nf : ℝ} (hC : 0 < C) (hNc : 0 < Nc) (hNf : 0 < Nf)
    (hNe : Nc ≠ Nf) (p : ℝ) :
    convergenceRate (C * Nf ^ (-p)) (C * Nc ^ (-p)) Nf Nc = p := by
  have hNf_pow : 0 < Nf ^ (-p) := Real.rpow_pos_of_pos hNf (-p)
  have hNc_pow : 0 < Nc ^ (-p) := Real.rpow_pos_of_pos hNc (-p)
  have hlog_ne : Real.log Nc - Real.log Nf ≠ 0 := fun hsub ↦
    hNe (Real.log_injOn_pos hNc hNf (sub_eq_zero.mp hsub))
  rw [convergenceRate_apply, Real.log_mul hC.ne' hNf_pow.ne', Real.log_mul hC.ne' hNc_pow.ne',
    Real.log_rpow hNf, Real.log_rpow hNc]
  have hnum :
      Real.log C + -p * Real.log Nf - (Real.log C + -p * Real.log Nc) =
        p * (Real.log Nc - Real.log Nf) := by ring
  rw [hnum, mul_div_assoc, div_self hlog_ne, mul_one]

end ErrorAndConvergenceRate

/-! ### 4. Semi-Discrete Eigenvalue Spectrum Bounds -/

section EigenvalueSpectrum

/-- A complex scalar $\mu \in \mathbb{C}$ and nonzero complex vector $z \in \mathbb{C}^n$ form a
complex eigenpair of $A \in \mathbb{R}^{n \times n}$ when $A_{\mathbb{C}} z = \mu z$. -/
def IsComplexEigenpair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (z : Fin n → ℂ) : Prop :=
  z ≠ 0 ∧ A.map Complex.ofReal *ᵥ z = μ • z

theorem isComplexEigenpair_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (z : Fin n → ℂ) :
    IsComplexEigenpair A μ z = (z ≠ 0 ∧ A.map Complex.ofReal *ᵥ z = μ • z) := rfl

@[simp, grind =]
theorem isComplexEigenpair_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (z : Fin n → ℂ) :
    IsComplexEigenpair A μ z ↔ z ≠ 0 ∧ A.map Complex.ofReal *ᵥ z = μ • z := Iff.rfl

private lemma mulVec_ofReal_re_im {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    (fun i ↦ ((A.map Complex.ofReal *ᵥ z) i).re) = A *ᵥ (fun j ↦ (z j).re) ∧
      (fun i ↦ ((A.map Complex.ofReal *ᵥ z) i).im) = A *ᵥ (fun j ↦ (z j).im) := by
  constructor <;> ext i <;> simp [Matrix.mulVec, dotProduct, Complex.mul_re, Complex.mul_im]

private lemma eigenvec_real_imag_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ}
    {z : Fin n → ℂ} (heq : A.map Complex.ofReal *ᵥ z = μ • z) :
    A *ᵥ (fun i ↦ (z i).re) = μ.re • (fun i ↦ (z i).re) - μ.im • (fun i ↦ (z i).im) ∧
      A *ᵥ (fun i ↦ (z i).im) = μ.im • (fun i ↦ (z i).re) + μ.re • (fun i ↦ (z i).im) := by
  obtain ⟨hre, him⟩ := mulVec_ofReal_re_im A z
  refine ⟨?_, ?_⟩
  · rw [← hre, heq]; ext i; simp [Complex.mul_re]
  · rw [← him, heq]; ext i; simp [Complex.mul_im, add_comm]

/-- Weighted real-imaginary quadratic identity for complex eigenvectors of a real operator $A$:
if $W$ is symmetric and $A_{\mathbb{C}} z = \mu z$ with $z = x + i y$, then
$x^T W A x + y^T W A y = \mathrm{Re}(\mu)\,(x^T W x + y^T W y)$. -/
theorem eigenpair_weighted_quad_sum {n : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) {μ : ℂ} {z : Fin n → ℂ} (heq : A.map Complex.ofReal *ᵥ z = μ • z) :
    (fun i ↦ (z i).re) ⬝ᵥ (W *ᵥ (A *ᵥ fun i ↦ (z i).re)) +
        (fun i ↦ (z i).im) ⬝ᵥ (W *ᵥ (A *ᵥ fun i ↦ (z i).im)) =
      μ.re *
        ((fun i ↦ (z i).re) ⬝ᵥ (W *ᵥ fun i ↦ (z i).re) +
          (fun i ↦ (z i).im) ⬝ᵥ (W *ᵥ fun i ↦ (z i).im)) := by
  let x : Fin n → ℝ := fun i ↦ (z i).re; let y : Fin n → ℝ := fun i ↦ (z i).im
  have hx : A *ᵥ x = μ.re • x - μ.im • y := (eigenvec_real_imag_eq heq).1
  have hy : A *ᵥ y = μ.im • x + μ.re • y := (eigenvec_real_imag_eq heq).2
  have hsymm : x ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (W *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW.eq, dotProduct_comm]
  change x ⬝ᵥ (W *ᵥ (A *ᵥ x)) + y ⬝ᵥ (W *ᵥ (A *ᵥ y)) = μ.re * (x ⬝ᵥ (W *ᵥ x) + y ⬝ᵥ (W *ᵥ y))
  rw [hx, hy]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  linear_combination -μ.im * hsymm

private lemma pos_weighted_norm_sum_of_ne_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) {z : Fin n → ℂ} (hz : z ≠ 0) :
    0 < (fun i ↦ (z i).re) ⬝ᵥ (W *ᵥ fun i ↦ (z i).re) +
      (fun i ↦ (z i).im) ⬝ᵥ (W *ᵥ fun i ↦ (z i).im) := by
  let x : Fin n → ℝ := fun i ↦ (z i).re; let y : Fin n → ℝ := fun i ↦ (z i).im
  have hx_nonneg : 0 ≤ x ⬝ᵥ (W *ᵥ x) := by simpa using hW.posSemidef.dotProduct_mulVec_nonneg x
  have hy_nonneg : 0 ≤ y ⬝ᵥ (W *ᵥ y) := by simpa using hW.posSemidef.dotProduct_mulVec_nonneg y
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h
    exact hz (funext fun i ↦ Complex.ext (congr_fun h.1 i) (congr_fun h.2 i))
  rcases hxy with hx_ne | hy_ne
  · have hx_pos : 0 < x ⬝ᵥ (W *ᵥ x) := by simpa using hW.dotProduct_mulVec_pos hx_ne
    linarith
  · have hy_pos : 0 < y ⬝ᵥ (W *ᵥ y) := by simpa using hW.dotProduct_mulVec_pos hy_ne
    linarith

/-- Semi-discrete energy stability implies spectral stability: if $W$ is symmetric positive definite
and $A$ is $W$-dissipative ($u^T W A u \le 0$ for all $u \in \mathbb{R}^n$), then every complex
eigenvalue $\mu$ of $A$ satisfies $\mathrm{Re}(\mu) \le 0$. -/
theorem eigenvalue_re_nonpos_of_dissipative {n : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hdiss : ∀ u : Fin n → ℝ, u ⬝ᵥ (W *ᵥ (A *ᵥ u)) ≤ 0)
    {μ : ℂ} {z : Fin n → ℂ} (heig : IsComplexEigenpair A μ z) :
    μ.re ≤ 0 := by
  have hW_symm : W.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hW.isHermitian
  have hquad := eigenpair_weighted_quad_sum hW_symm heig.2
  have hpos := pos_weighted_norm_sum_of_ne_zero hW heig.1
  have hlhs :
      (fun i ↦ (z i).re) ⬝ᵥ (W *ᵥ (A *ᵥ fun i ↦ (z i).re)) +
        (fun i ↦ (z i).im) ⬝ᵥ (W *ᵥ (A *ᵥ fun i ↦ (z i).im)) ≤ 0 :=
    add_nonpos (hdiss _) (hdiss _)
  nlinarith

/-- Semi-discrete energy conservation implies a purely imaginary spectrum: if $W$ is symmetric
positive definite and $A$ is $W$-conservative ($u^T W A u = 0$ for all $u \in \mathbb{R}^n$,
central flux $\alpha = 0$), then every complex eigenvalue $\mu$ of $A$ has $\mathrm{Re}(\mu) = 0$.
-/
theorem eigenvalue_re_eq_zero_of_conservative {n : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hcons : ∀ u : Fin n → ℝ, u ⬝ᵥ (W *ᵥ (A *ᵥ u)) = 0)
    {μ : ℂ} {z : Fin n → ℂ} (heig : IsComplexEigenpair A μ z) :
    μ.re = 0 := by
  have hW_symm : W.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hW.isHermitian
  have hquad := eigenpair_weighted_quad_sum hW_symm heig.2
  have hpos := pos_weighted_norm_sum_of_ne_zero hW heig.1
  rw [hcons, hcons, add_zero] at hquad; nlinarith

/-- Canonical $2 \times 2$ rotation-damping operator
$A(\alpha) = \begin{bmatrix} -\alpha & -1 \\ 1 & -\alpha \end{bmatrix}$. -/
def rotationDampingMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-α, -1], ![1, -α]]

theorem rotationDampingMatrix_def (α : ℝ) :
    rotationDampingMatrix α = Matrix.of ![![-α, -1], ![1, -α]] := rfl

/-- Exact Euclidean dissipation identity $u^T A(\alpha) u = -\alpha (u_0^2 + u_1^2)$. -/
theorem dotProduct_rotationDampingMatrix (α : ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (rotationDampingMatrix α *ᵥ u)) =
      -α * (u 0 ^ 2 + u 1 ^ 2) := by
  rw [Matrix.one_mulVec]
  simp only [rotationDampingMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- For every $\alpha \in \mathbb{R}$, $z = [1, i]^T$ is a non-real complex eigenvector of
`rotationDampingMatrix α` with eigenvalue $\mu = -\alpha - i$ ($\mathrm{Im}(\mu) = -1 \neq 0$). -/
theorem isComplexEigenpair_rotationDampingMatrix (α : ℝ) :
    IsComplexEigenpair (rotationDampingMatrix α) (-(α : ℂ) - Complex.I) ![1, Complex.I] ∧
      (-(α : ℂ) - Complex.I).im ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · intro hz; have h0 : (![1, Complex.I] : Fin 2 → ℂ) 0 = 0 := congr_fun hz 0; norm_num at h0
  · ext i
    simp only [rotationDampingMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · simp; ring
    · simp; ring_nf; simp [Complex.I_sq]; ring

/-- Non-vacuity witness for `eigenvalue_re_nonpos_of_dissipative` on `rotationDampingMatrix α` for
$\alpha \ge 0$. -/
theorem rotationDampingMatrix_eigenvalue_re_nonpos {α : ℝ} (hα : 0 ≤ α) :
    (-(α : ℂ) - Complex.I).re ≤ 0 := by
  refine eigenvalue_re_nonpos_of_dissipative Matrix.PosDef.one (fun u ↦ ?_)
    (isComplexEigenpair_rotationDampingMatrix α).1
  rw [dotProduct_rotationDampingMatrix]
  have hsq : 0 ≤ u 0 ^ 2 + u 1 ^ 2 := by positivity
  nlinarith

/-- Non-vacuity witness for `eigenvalue_re_eq_zero_of_conservative` at $\alpha = 0$. -/
theorem rotationDampingMatrix_zero_eigenvalue_re_eq_zero :
    (-((0 : ℝ) : ℂ) - Complex.I).re = 0 := by
  refine eigenvalue_re_eq_zero_of_conservative Matrix.PosDef.one (fun u ↦ ?_)
    (isComplexEigenpair_rotationDampingMatrix 0).1
  rw [dotProduct_rotationDampingMatrix]; ring

/-- Sharpness witness: when $\alpha < 0$, `rotationDampingMatrix α` has complex eigenvalue
$\mu = -\alpha - i$ with $\mathrm{Re}(\mu) = -\alpha > 0$. -/
theorem rotationDampingMatrix_eigenvalue_re_pos_of_neg {α : ℝ} (hα : α < 0) :
    IsComplexEigenpair (rotationDampingMatrix α) (-(α : ℂ) - Complex.I) ![1, Complex.I] ∧
      0 < (-(α : ℂ) - Complex.I).re :=
  ⟨(isComplexEigenpair_rotationDampingMatrix α).1, by simp [hα]⟩

end EigenvalueSpectrum

end Papers.arxiv_1410_5746
