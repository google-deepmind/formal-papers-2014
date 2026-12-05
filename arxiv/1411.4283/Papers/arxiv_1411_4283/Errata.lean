module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Devendran, D. T. Graves, H. Johansen, "A
   higher-order finite-volume discretization method for Poisson's equation in cut cell
   geometries", arXiv:1411.4283v1, https://arxiv.org/abs/1411.4283. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1411_4283.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2 Statement Discrepancies and Repaired Counterparts (`arXiv:1411.4283v1`)

This module formalizes four compiled Section 2 statement discrepancies in
`method.tex` of Devendran, Graves, and Johansen (`arXiv:1411.4283v1`),
giving two-dimensional counterexamples ($D = 2$, $h > 0$, smooth harmonic potentials, and Subsection
2.4 expansion centers) alongside the sharp repaired statements.

## Main declarations

* `Papers.«arxiv-1411.4283».gridLowerFace_disjoint_add_single_cell`,
  `gridLowerFace_ne_gridUpperFace`, `gridAlignedFace_discrepancy_and_repair_2D`: face-interval
  discrepancy (`method.tex` lines 46–47) and $\pm\boldsymbol{e}^d$ shared-face repairs.
* `Papers.«arxiv-1411.4283».not_exists_const_order_two_approx_coord0`,
  `exists_polyInterp_exact_coord0`, `errataHarmonicCubic2D`, `contDiff_errataHarmonicCubic2D`,
  `laplacian_errataHarmonicCubic2D`, `isPoissonSolutionOn_errataHarmonicCubic2D`,
  `errataCubicTaylorCoeff`, `errataHarmonicCubic2D_sub_polyInterp`,
  `abs_errataHarmonicCubic2D_sub_polyInterp_le`, `flux_residual_errataHarmonicCubic2D`,
  `not_flux_residual_bigO_pow_four_errataHarmonicCubic2D`,
  `abs_flux_residual_le_pow_three_errataHarmonicCubic2D`: counterexamples and repairs for
  $\psi(\boldsymbol{x}_0)$ vs. $\psi(\boldsymbol{x})$ (line 124) and $O(h^{P+D-1})$ vs.
  $O(h^{P+D-2})$ (line 127 vs. line 304) at $D = 2$, $P = 3$.
* `Papers.«arxiv-1411.4283».printedNeuMomentSum`, `errataLinearX0Coeff`,
  `isPoissonSolutionOn_polyInterp_errataLinearX0Coeff`, `printedNeuMomentSum_errataLinearX0Coeff`,
  `inv_area_mul_normalFlux_errataLinearX0Coeff`, `printedNeuMomentSum_ne_inv_area_mul_normalFlux`,
  `repaired_neuMomentSum_eq_inv_area_mul_normalFlux`: counterexample ($D = 2$, $P = 2$) and
  $p_d = 0$ repair for the $\boldsymbol{p} \le \boldsymbol{e}^d$ Neumann rule (lines 160–162).
* `Papers.«arxiv-1411.4283».errataConstOneCoeff`,
  `isPoissonSolutionOn_polyInterp_errataConstOneCoeff`, `sum_errataConstOneCoeff_mul_faceMoment`,
  `sum_errataConstOneCoeff_mul_fluxMomentVec`,
  `sum_faceMoment_ne_sum_fluxMomentVec_errataConstOneCoeff`,
  `repaired_sum_gradFlux_eq_sum_fluxMomentVec`: counterexample ($D = 2$, $P = 2$) and repair for the
  missing $\nabla(\dots) \cdot \boldsymbol{n}$ integrand on line 238.

## Source correspondence

* `method.tex`, Section 2:
  * Lines 39–48: `gridLowerFace_disjoint_add_single_cell`, `gridLowerFace_ne_gridUpperFace`,
    `gridAlignedFace_discrepancy_and_repair_2D`.
  * Lines 120–128, 295–308, 337: `not_exists_const_order_two_approx_coord0`,
    `errataHarmonicCubic2D`, `errataCubicTaylorCoeff`, `flux_residual_errataHarmonicCubic2D`,
    `not_flux_residual_bigO_pow_four_errataHarmonicCubic2D`,
    `abs_flux_residual_le_pow_three_errataHarmonicCubic2D`.
  * Lines 153–163 (Eq. (2.8)): `printedNeuMomentSum`, `errataLinearX0Coeff`,
    `printedNeuMomentSum_ne_inv_area_mul_normalFlux`,
    `repaired_neuMomentSum_eq_inv_area_mul_normalFlux`.
  * Lines 230–240: `errataConstOneCoeff`, `sum_faceMoment_ne_sum_fluxMomentVec_errataConstOneCoeff`,
    `repaired_sum_gradFlux_eq_sum_fluxMomentVec`.

## Formalization notes

1. **`method.tex` lines 46–47 (`arXiv:1411.4283v1`)**: $[\boldsymbol{i}h, (\boldsymbol{i} +
   \boldsymbol{u} - \boldsymbol{e}^d)h]$ fixes $x_d = i_d h$ (`gridLowerFace`); the
   $+\frac{1}{2}\boldsymbol{e}^d$ face at $x_d = (i_d + 1)h$ is `gridUpperFace`.
2. **`method.tex` lines 124–128 (`arXiv:1411.4283v1`)**: Line 124 prints $\psi(\boldsymbol{x}_0)$
   for $\psi(\boldsymbol{x})$, and line 127 prints $O(h^{P+D-1})$ rather than $O(h^{P+D-2})$ (line
   304).
3. **`method.tex` lines 158–162 (Eq. (2.8), `arXiv:1411.4283v1`)**: Zeroing
   $m^{\boldsymbol{p} - \boldsymbol{e}^d}_{d, f_b}$ for $\boldsymbol{p} \le \boldsymbol{e}^d$ drops
   $\boldsymbol{p} = \boldsymbol{e}^d$; the sharp condition is $p_d = 0$.
4. **`method.tex` line 238 (`arXiv:1411.4283v1`)**: The left-hand side omits $\nabla(\dots) \cdot
   \boldsymbol{n}$ inside the face integral equated to $F^T c$.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Papers.arxiv_1411_4283

/-! ### 1. Discrepancy 1: Grid-Aligned Face Interval (`method.tex` lines 39–48) -/

section GridAlignedFaceInterval

/-- For $h > 0$, `gridLowerFace h i d` (`method.tex` lines 46–47) is disjoint from
`regularCell h (i + Pi.single d 1)`. -/
theorem gridLowerFace_disjoint_add_single_cell {D : ℕ} {h : ℝ} (hh : 0 < h)
    (i : Fin D → ℤ) (d : Fin D) :
    Disjoint (gridLowerFace h i d) (regularCell h (i + Pi.single d 1)) := by
  classical
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  rw [gridLowerFace_def] at hx₁; rw [regularCell_def] at hx₂
  have hupper : x d ≤ (i d : ℝ) * h := by simpa using hx₁.2 d
  have hlower : ((i d : ℝ) + 1) * h ≤ x d := by
    simpa only [cellLower_apply, Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one]
      using hx₂.1 d
  linarith

/-- For $h > 0$, `gridLowerFace h i d` and `gridUpperFace h i d` are distinct. -/
theorem gridLowerFace_ne_gridUpperFace {D : ℕ} {h : ℝ} (hh : 0 < h)
    (i : Fin D → ℤ) (d : Fin D) : gridLowerFace h i d ≠ gridUpperFace h i d := by
  intro heq
  have hmem := heq.symm ▸ gridUpperFaceCenter_mem_gridUpperFace hh.le i d
  rw [gridLowerFace_def] at hmem
  have hd := hmem.2 d; rw [gridUpperFaceCenter_def] at hd
  simp only [Function.update_self, ↓reduceIte, add_sub_cancel_right] at hd; linarith

/-- Two-dimensional ($D = 2$) statement discrepancy and repaired shared-face identities for
`method.tex` lines 46–47 at every $h > 0$. -/
theorem gridAlignedFace_discrepancy_and_repair_2D {h : ℝ} (hh : 0 < h)
    (i : Fin 2 → ℤ) (d : Fin 2) :
    Disjoint (gridLowerFace h i d) (regularCell h (i + Pi.single d 1)) ∧
      gridLowerFace h i d ≠ gridUpperFace h i d ∧
      regularCell h i ∩ regularCell h (i + Pi.single d 1) = gridUpperFace h i d ∧
      regularCell h i ∩ regularCell h (i - Pi.single d 1) = gridLowerFace h i d :=
  ⟨gridLowerFace_disjoint_add_single_cell hh i d, gridLowerFace_ne_gridUpperFace hh i d,
    regularCell_inter_add_single hh.le i d, regularCell_inter_sub_single hh.le i d⟩

end GridAlignedFaceInterval

/-! ### 2. Discrepancy 2: Flux Truncation Order (`method.tex` lines 124–128) -/

section FluxTruncationOrder

/-- For $\phi(x_0, x_1) = x_0$ on $\mathbb{R}^2$ and any $\boldsymbol{x}_0$, no constant `val`
(such as $\psi(\boldsymbol{x}_0)$ on `method.tex` line 124) satisfies
$|\phi(\boldsymbol{x}) - \mathrm{val}| \le C \|\boldsymbol{x} - \boldsymbol{x}_0\|_2^2$ near
$\boldsymbol{x}_0$. -/
theorem not_exists_const_order_two_approx_coord0 (x₀ : Fin 2 → ℝ) :
    ¬ ∃ (val C δ : ℝ), 0 < δ ∧ ∀ x : Fin 2 → ℝ, ‖WithLp.toLp 2 (x - x₀)‖ < δ →
        |x 0 - val| ≤ C * ‖WithLp.toLp 2 (x - x₀)‖ ^ 2 := by
  rintro ⟨val, C, δ, hδ, happrox⟩
  have hval : val = x₀ 0 := by
    have h0 := happrox x₀ (by simpa using hδ)
    simp only [sub_self, WithLp.toLp_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, abs_nonpos_iff] at h0; linarith
  subst hval
  set M : ℝ := max C 0 + 1
  have hM : 0 < M := by positivity
  set t : ℝ := min (δ / 2) (1 / (2 * M))
  have ht_pos : 0 < t := lt_min (half_pos hδ) (by positivity)
  let x : Fin 2 → ℝ := x₀ + Pi.single 0 t
  have hnorm : ‖WithLp.toLp 2 (x - x₀)‖ = t := by
    rw [add_sub_cancel_left, PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos ht_pos]
  have hx := happrox x (by rw [hnorm]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  rw [show x 0 - x₀ 0 = t by simp [x], hnorm, abs_of_pos ht_pos] at hx
  have hCM : C ≤ M := le_trans (le_max_left C 0) (by linarith)
  have hMt := mul_le_mul_of_nonneg_left (min_le_right (δ / 2) (1 / (2 * M))) hM.le
  have hcancel : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM.ne']
  nlinarith

/-- Variable-point evaluation $\psi(\boldsymbol{x})$ (`method.tex` line 297) reproduces the harmonic
potential $\phi(x_0, x_1) = x_0$ with zero error for $P = 2$ around any $\boldsymbol{x}_0$. -/
theorem exists_polyInterp_exact_coord0 (x₀ : Fin 2 → ℝ) :
    IsPoissonSolutionOn Set.univ (fun x : Fin 2 → ℝ ↦ x 0) 0 ∧
      ∃ c : MultiIndexLt 2 2 → ℝ, ∀ x : Fin 2 → ℝ, x 0 - polyInterp x₀ c x = 0 := by
  classical
  refine ⟨isPoissonSolutionOn_iff.mpr fun x _ ↦ ?_, ?_⟩
  · have hc0 : coordPartial 0 (fun y : Fin 2 → ℝ ↦ y 0) = fun _ ↦ 1 := funext fun _ ↦ by simp
    have hc1 : coordPartial 1 (fun y : Fin 2 → ℝ ↦ y 0) = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [laplacian_def, Fin.sum_univ_two, hc0, hc1, coordPartial_const, coordPartial_const]; simp
  · let p₀ : MultiIndexLt 2 2 := ⟨0, by simp⟩
    let p₁ : MultiIndexLt 2 2 := ⟨Pi.single 0 1, by simp⟩
    have hne : p₁ ≠ p₀ := fun h ↦ by simpa [p₀, p₁] using congr_fun (congr_arg Subtype.val h) 0
    refine ⟨fun p ↦ if p = p₀ then x₀ 0 else if p = p₁ then 1 else 0, fun x ↦ ?_⟩
    rw [polyInterp_def, Finset.sum_eq_add p₀ p₁ hne.symm
      (fun p _ hp ↦ by simp [hp.1, hp.2]) (by simp) (by simp)]
    simp only [↓reduceIte, hne, p₀, p₁, shiftedMonomial_def, multiPow_def, Fin.prod_univ_two,
      Pi.zero_apply, pow_zero, mul_one, one_mul, Pi.sub_apply, Pi.single_eq_same, pow_one,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring

/-- Smooth harmonic cubic potential $\phi(x_0, x_1) = x_0 x_1^2 - \frac{1}{3} x_0^3$ ($D = 2$,
$P = 3$). -/
noncomputable def errataHarmonicCubic2D (x : Fin 2 → ℝ) : ℝ :=
  x 0 * x 1 ^ 2 - (1 / 3 : ℝ) * x 0 ^ 3

/-- Definitional formula for `errataHarmonicCubic2D`. -/
theorem errataHarmonicCubic2D_def :
    errataHarmonicCubic2D = fun x : Fin 2 → ℝ ↦ x 0 * x 1 ^ 2 - (1 / 3 : ℝ) * x 0 ^ 3 := rfl

@[simp, grind =]
theorem errataHarmonicCubic2D_apply (x : Fin 2 → ℝ) :
    errataHarmonicCubic2D x = x 0 * x 1 ^ 2 - (1 / 3 : ℝ) * x 0 ^ 3 := rfl

/-- `errataHarmonicCubic2D` is $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_errataHarmonicCubic2D : ContDiff ℝ ⊤ errataHarmonicCubic2D := by
  rw [errataHarmonicCubic2D_def]
  exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).pow 2)).sub
    (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 3))

private theorem coordPartial_eq_of_hasDerivAt {D : ℕ} {d : Fin D} {φ : (Fin D → ℝ) → ℝ}
    {x : Fin D → ℝ} {v : ℝ} (hφ : DifferentiableAt ℝ φ x)
    (h : HasDerivAt (fun s : ℝ ↦ φ (x + s • Pi.single d 1)) v 0) : coordPartial d φ x = v := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • Pi.single d (1 : ℝ)) (Pi.single d 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single d (1 : ℝ))).const_add x
  have hfd : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • Pi.single d 1) := by
    simpa using hφ.hasFDerivAt
  rw [coordPartial_def]; exact (hfd.comp_hasDerivAt 0 hline).unique h

/-- `errataHarmonicCubic2D` has vanishing Euclidean Laplacian everywhere on $\mathbb{R}^2$. -/
theorem laplacian_errataHarmonicCubic2D (x : Fin 2 → ℝ) :
    laplacian errataHarmonicCubic2D x = 0 := by
  have hc0 : coordPartial 0 errataHarmonicCubic2D = fun y : Fin 2 → ℝ ↦ y 1 ^ 2 - y 0 ^ 2 :=
    funext fun y ↦ coordPartial_eq_of_hasDerivAt
      (contDiff_errataHarmonicCubic2D.differentiable (by simp) y) <| by
      rw [show (fun s : ℝ ↦ errataHarmonicCubic2D (y + s • Pi.single 0 1)) =
        fun s ↦ (y 0 + s) * y 1 ^ 2 - (1 / 3 : ℝ) * (y 0 + s) ^ 3 from funext fun _ ↦ by simp]
      have h1 := (hasDerivAt_id' (0 : ℝ)).const_add (y 0)
      exact ((h1.mul_const (y 1 ^ 2)).sub ((h1.pow 3).const_mul (1 / 3 : ℝ))).congr_deriv (by ring)
  have hc1 : coordPartial 1 errataHarmonicCubic2D = fun y : Fin 2 → ℝ ↦ 2 * y 0 * y 1 :=
    funext fun y ↦ coordPartial_eq_of_hasDerivAt
      (contDiff_errataHarmonicCubic2D.differentiable (by simp) y) <| by
      rw [show (fun s : ℝ ↦ errataHarmonicCubic2D (y + s • Pi.single 1 1)) =
        fun s ↦ y 0 * (y 1 + s) ^ 2 - (1 / 3 : ℝ) * y 0 ^ 3 from funext fun _ ↦ by simp]
      exact (((((hasDerivAt_id' (0 : ℝ)).const_add (y 1)).pow 2).const_mul (y 0)).sub_const
        _).congr_deriv (by ring)
  have h00 : coordPartial 0 (fun y : Fin 2 → ℝ ↦ y 1 ^ 2 - y 0 ^ 2) x = -2 * x 0 :=
    coordPartial_eq_of_hasDerivAt (((differentiableAt_pi.mp differentiableAt_id 1).fun_pow 2).sub
      ((differentiableAt_pi.mp differentiableAt_id 0).fun_pow 2)) <| by
      rw [show (fun s : ℝ ↦ (x + s • (Pi.single 0 1 : Fin 2 → ℝ)) 1 ^ 2 -
        (x + s • (Pi.single 0 1 : Fin 2 → ℝ)) 0 ^ 2) = fun s ↦ x 1 ^ 2 - (x 0 + s) ^ 2 from
        funext fun _ ↦ by simp]
      exact ((((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).pow 2).const_sub (x 1 ^ 2)).congr_deriv
        (by ring)
  have h11 : coordPartial 1 (fun y : Fin 2 → ℝ ↦ 2 * y 0 * y 1) x = 2 * x 0 :=
    coordPartial_eq_of_hasDerivAt
      (((differentiableAt_pi.mp differentiableAt_id 0).const_mul 2).fun_mul
        (differentiableAt_pi.mp differentiableAt_id 1)) <| by
      rw [show (fun s : ℝ ↦ 2 * (x + s • (Pi.single 1 1 : Fin 2 → ℝ)) 0 *
        (x + s • (Pi.single 1 1 : Fin 2 → ℝ)) 1) = fun s ↦ 2 * x 0 * (x 1 + s) from
        funext fun _ ↦ by simp]
      exact (((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).const_mul (2 * x 0)).congr_deriv (by ring)
  rw [laplacian_def, Fin.sum_univ_two, hc0, hc1, h00, h11]; ring

/-- `errataHarmonicCubic2D` solves $\Delta \phi = 0$ on `Set.univ`. -/
theorem isPoissonSolutionOn_errataHarmonicCubic2D :
    IsPoissonSolutionOn Set.univ errataHarmonicCubic2D 0 :=
  isPoissonSolutionOn_iff.mpr fun x _ ↦ laplacian_errataHarmonicCubic2D x

/-- Degree-$< 3$ Taylor coefficient vector of `errataHarmonicCubic2D` around
`gridUpperFaceCenter h 0 0 = ![h, h / 2]` (`method.tex` Subsection 2.4, line 337). -/
noncomputable def errataCubicTaylorCoeff (h : ℝ) (p : MultiIndexLt 2 3) : ℝ :=
  match p.1 0, p.1 1 with
  | 0, 0 => -h ^ 3 / 12 | 1, 0 => -(3 / 4 : ℝ) * h ^ 2 | 0, 1 => h ^ 2
  | 2, 0 => -h | 1, 1 => h | 0, 2 => h | _, _ => 0

/-- Definitional formula for `errataCubicTaylorCoeff`. -/
theorem errataCubicTaylorCoeff_def (h : ℝ) (p : MultiIndexLt 2 3) :
    errataCubicTaylorCoeff h p =
      match p.1 0, p.1 1 with
      | 0, 0 => -h ^ 3 / 12 | 1, 0 => -(3 / 4 : ℝ) * h ^ 2 | 0, 1 => h ^ 2
      | 2, 0 => -h | 1, 1 => h | 0, 2 => h | _, _ => 0 := rfl

private def mi23 (a b : ℕ) (hab : a + b < 3) : MultiIndexLt 2 3 :=
  ⟨![a, b], by rw [multiIndexDeg_def, Fin.sum_univ_two]; exact hab⟩

private def equivFin6MultiIndexLt23 : Fin 6 ≃ MultiIndexLt 2 3 where
  toFun
    | 0 => mi23 0 0 (by decide) | 1 => mi23 1 0 (by decide) | 2 => mi23 0 1 (by decide)
    | 3 => mi23 2 0 (by decide) | 4 => mi23 1 1 (by decide) | 5 => mi23 0 2 (by decide)
  invFun p :=
    match p.1 0, p.1 1 with
    | 0, 0 => 0 | 1, 0 => 1 | 0, 1 => 2 | 2, 0 => 3 | 1, 1 => 4 | 0, 2 => 5 | _, _ => 0
  left_inv k := by fin_cases k <;> rfl
  right_inv := by
    rintro ⟨p, hp⟩; rw [multiIndexDeg_def, Fin.sum_univ_two] at hp
    have h0 : p 0 < 3 := by omega
    have h1 : p 1 < 3 := by omega
    interval_cases h0' : p 0 <;> interval_cases h1' : p 1 <;>
      first
      | omega
      | (refine Subtype.ext (funext (Fin.forall_fin_two.mpr ?_)); simp [mi23, h0', h1'])

private theorem sum_multiIndexLt_two_three (g : MultiIndexLt 2 3 → ℝ) :
    ∑ p : MultiIndexLt 2 3, g p =
      g (mi23 0 0 (by decide)) + g (mi23 1 0 (by decide)) + g (mi23 0 1 (by decide)) +
        g (mi23 2 0 (by decide)) + g (mi23 1 1 (by decide)) + g (mi23 0 2 (by decide)) := by
  rw [← Equiv.sum_comp equivFin6MultiIndexLt23]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  dsimp [equivFin6MultiIndexLt23]; ring

private theorem gridUpperFaceCenter_zero_zero_apply (h : ℝ) :
    gridUpperFaceCenter h (0 : Fin 2 → ℤ) 0 0 = h ∧
      gridUpperFaceCenter h (0 : Fin 2 → ℤ) 0 1 = h / 2 := by
  refine ⟨by rw [gridUpperFaceCenter_def]; simp, ?_⟩
  rw [gridUpperFaceCenter_def, Function.update_of_ne (by decide), cellCenter_apply]
  simp only [Pi.zero_apply, Int.cast_zero, zero_add]; ring

/-- Cubic remainder identity for `errataHarmonicCubic2D` around `gridUpperFaceCenter h 0 0`. -/
theorem errataHarmonicCubic2D_sub_polyInterp (h : ℝ) (x : Fin 2 → ℝ) :
    errataHarmonicCubic2D x -
        polyInterp (gridUpperFaceCenter h 0 0) (errataCubicTaylorCoeff h) x =
      (x 0 - gridUpperFaceCenter h (0 : Fin 2 → ℤ) 0 0) *
          (x 1 - gridUpperFaceCenter h (0 : Fin 2 → ℤ) 0 1) ^ 2 -
        (1 / 3 : ℝ) * (x 0 - gridUpperFaceCenter h (0 : Fin 2 → ℤ) 0 0) ^ 3 := by
  obtain ⟨hc0, hc1⟩ := gridUpperFaceCenter_zero_zero_apply h
  rw [errataHarmonicCubic2D_apply, polyInterp_def, sum_multiIndexLt_two_three]
  simp only [mi23, errataCubicTaylorCoeff_def, shiftedMonomial_def, multiPow_def,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.sub_apply, hc0, hc1]; ring

/-- Uniform global $O(\|\boldsymbol{x} - \boldsymbol{x}_0\|_2^3)$ interpolation error bound for
`errataHarmonicCubic2D` across all $\boldsymbol{x} \in \mathbb{R}^2$ and all $h \in \mathbb{R}$. -/
theorem abs_errataHarmonicCubic2D_sub_polyInterp_le (h : ℝ) (x : Fin 2 → ℝ) :
    |errataHarmonicCubic2D x -
        polyInterp (gridUpperFaceCenter h 0 0) (errataCubicTaylorCoeff h) x| ≤
      (4 / 3 : ℝ) * ‖WithLp.toLp 2 (x - gridUpperFaceCenter h 0 0)‖ ^ 3 := by
  set x₀ : Fin 2 → ℝ := gridUpperFaceCenter h 0 0
  set R : ℝ := ‖WithLp.toLp 2 (x - x₀)‖
  have hR0 : |x 0 - x₀ 0| ≤ R := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (WithLp.toLp 2 (x - x₀)) 0
  have hR1 : |x 1 - x₀ 1| ≤ R := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (WithLp.toLp 2 (x - x₀)) 1
  have hterm1 : |(x 0 - x₀ 0) * (x 1 - x₀ 1) ^ 2| ≤ R ^ 3 := by
    rw [abs_mul, abs_pow, show R ^ 3 = R * R ^ 2 by ring]; gcongr
  have hterm2 : |(1 / 3 : ℝ) * (x 0 - x₀ 0) ^ 3| ≤ (1 / 3 : ℝ) * R ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), abs_pow]; gcongr
  rw [errataHarmonicCubic2D_sub_polyInterp]
  calc |(x 0 - x₀ 0) * (x 1 - x₀ 1) ^ 2 - (1 / 3 : ℝ) * (x 0 - x₀ 0) ^ 3|
      ≤ |(x 0 - x₀ 0) * (x 1 - x₀ 1) ^ 2| + |(1 / 3 : ℝ) * (x 0 - x₀ 0) ^ 3| := abs_sub _ _
    _ ≤ R ^ 3 + (1 / 3 : ℝ) * R ^ 3 := add_le_add hterm1 hterm2
    _ = (4 / 3 : ℝ) * R ^ 3 := by ring

private theorem normalFlux_gridUpperBoundaryFace_zero_eq_intervalIntegral {h : ℝ} (hh : 0 ≤ h)
    (V : Fin 2 → (Fin 2 → ℝ) → ℝ) :
    (gridUpperBoundaryFace 1 h 0 0).normalFlux V = ∫ t in (0 : ℝ)..h, V 0 ![h, t] := by
  rw [BoundaryFace.normalFlux_def, setIntegral_gridUpperBoundaryFace,
    show cellLower h (0 : Fin 2 → ℤ) ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 ↦ (0 : ℝ) from
      funext fun _ ↦ by simp,
    show cellUpper h (0 : Fin 2 → ℤ) ∘ (0 : Fin 2).succAbove = fun _ : Fin 1 ↦ h from
      funext fun _ ↦ by simp, show (((0 : Fin 2 → ℤ) 0 : ℝ) + 1) * h = h by simp]
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e ⁻¹' Set.Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ h) = Set.Icc 0 h := by
    ext t; simp [e, Pi.le_def]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Fin.sum_univ_two, gridUpperBoundaryFace_outNormal,
    show (0 : Fin 2).insertNth h (e t) = ![h, t] from funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)]
  simp

/-- Exact face normal-flux residual for `errataHarmonicCubic2D` on `gridUpperBoundaryFace 1 h 0 0`
around `gridUpperFaceCenter h 0 0`: for every $h > 0$, the residual equals $h^3 / 12$. -/
theorem flux_residual_errataHarmonicCubic2D {h : ℝ} (hh : 0 < h) :
    (gridUpperBoundaryFace 1 h 0 0).normalFlux (gradVec errataHarmonicCubic2D) -
        ∑ p : MultiIndexLt 2 3,
          errataCubicTaylorCoeff h p *
            fluxMomentVec (gridUpperBoundaryFace 1 h 0 0) (gridUpperFaceCenter h 0 0) p =
      h ^ 3 / 12 := by
  set x₀ : Fin 2 → ℝ := gridUpperFaceCenter h 0 0
  set c : MultiIndexLt 2 3 → ℝ := errataCubicTaylorCoeff h
  obtain ⟨hc0, hc1⟩ := gridUpperFaceCenter_zero_zero_apply h
  have hemb : Continuous (fun t : ℝ ↦ (![h, t] : Fin 2 → ℝ)) :=
    continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_const, continuous_id⟩)
  have hcont₁ : Continuous (fun t : ℝ ↦ gradVec errataHarmonicCubic2D 0 ![h, t]) :=
    (continuous_coordPartial 0 contDiff_errataHarmonicCubic2D (by simp)).comp hemb
  have hcont₂ : Continuous (fun t : ℝ ↦ gradVec (polyInterp x₀ c) 0 ![h, t]) :=
    (continuous_coordPartial 0 (contDiff_polyInterp x₀ c) (by simp)).comp hemb
  rw [← normalFlux_gradVec_polyInterp,
    normalFlux_gridUpperBoundaryFace_zero_eq_intervalIntegral hh.le,
    normalFlux_gridUpperBoundaryFace_zero_eq_intervalIntegral hh.le,
    ← intervalIntegral.integral_sub (hcont₁.intervalIntegrable 0 h)
      (hcont₂.intervalIntegrable 0 h)]
  have hdiff_integrand : ∀ t : ℝ,
      gradVec errataHarmonicCubic2D 0 ![h, t] - gradVec (polyInterp x₀ c) 0 ![h, t] =
        (t - h / 2) ^ 2 := fun t ↦ by
    have hd_phi := contDiff_errataHarmonicCubic2D.differentiable (by simp) (![h, t] : Fin 2 → ℝ)
    have hd_psi := (contDiff_polyInterp x₀ c).differentiable (by simp) (![h, t] : Fin 2 → ℝ)
    rw [gradVec_apply, gradVec_apply, ← coordPartial_sub 0 hd_phi hd_psi]
    refine coordPartial_eq_of_hasDerivAt (hd_phi.sub hd_psi) ?_
    have hfun : (fun s : ℝ ↦ errataHarmonicCubic2D (![h, t] + s • Pi.single 0 1) -
        polyInterp x₀ c (![h, t] + s • Pi.single 0 1)) =
        fun s ↦ s * (t - h / 2) ^ 2 - (1 / 3 : ℝ) * s ^ 3 := by
      funext s; rw [errataHarmonicCubic2D_sub_polyInterp]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply,
        Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, hc0, hc1]; ring
    rw [hfun]
    exact (((hasDerivAt_id' (0 : ℝ)).mul_const ((t - h / 2) ^ 2)).sub
      (((hasDerivAt_id' (0 : ℝ)).pow 3).const_mul (1 / 3 : ℝ))).congr_deriv (by ring)
  simp_rw [hdiff_integrand]
  have hftc : ∀ t ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun s : ℝ ↦ (s - h / 2) ^ 3 * (1 / 3 : ℝ)) ((t - h / 2) ^ 2) t := fun t _ ↦
    ((((hasDerivAt_id' t).sub_const (h / 2)).pow 3).mul_const (1 / 3 : ℝ)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 h)]; ring

/-- Counterexample to the $O(h^{P+D-1})$ face-flux exponent printed on `method.tex` line 127 at
$D = 2$, $P = 3$: no $C \ge 0$ and $\delta > 0$ bound the face normal-flux residual of
`errataHarmonicCubic2D` by $C h^{3 + 2 - 1} = C h^4$ on $(0, \delta)$. -/
theorem not_flux_residual_bigO_pow_four_errataHarmonicCubic2D :
    ¬ ∃ (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧ ∀ h ∈ Set.Ioo 0 δ,
      |(gridUpperBoundaryFace 1 h 0 0).normalFlux (gradVec errataHarmonicCubic2D) -
          ∑ p : MultiIndexLt 2 3,
            errataCubicTaylorCoeff h p *
              fluxMomentVec (gridUpperBoundaryFace 1 h 0 0) (gridUpperFaceCenter h 0 0) p| ≤
        C * h ^ (3 + 2 - 1) := by
  rintro ⟨C, δ, hC, hδ, hbound⟩
  have hC1 : 0 < C + 1 := by linarith
  set h : ℝ := min (δ / 2) (1 / (24 * (C + 1)))
  have hh_pos : 0 < h := lt_min (half_pos hδ) (by positivity)
  have hres := hbound h ⟨hh_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩
  rw [flux_residual_errataHarmonicCubic2D hh_pos, abs_of_pos (by positivity)] at hres
  have h1 := mul_le_mul_of_nonneg_left (min_le_right (δ / 2) (1 / (24 * (C + 1)))) hC1.le
  have h2 : (C + 1) * (1 / (24 * (C + 1))) = 1 / 24 := by field_simp [hC1.ne']
  have hCh : C * h ≤ 1 / 24 := by nlinarith
  have hpow : 0 < h ^ 3 := pow_pos hh_pos 3
  rw [show C * h ^ (3 + 2 - 1) = (C * h) * h ^ 3 by ring] at hres; nlinarith

/-- Sharp $O(h^{P+D-2}) = O(h^3)$ face-flux error bound (`method.tex` line 304) for
`errataHarmonicCubic2D` ($D = 2$, $P = 3$) at every $h > 0$. -/
theorem abs_flux_residual_le_pow_three_errataHarmonicCubic2D {h : ℝ} (hh : 0 < h) :
    |(gridUpperBoundaryFace 1 h 0 0).normalFlux (gradVec errataHarmonicCubic2D) -
        ∑ p : MultiIndexLt 2 3,
          errataCubicTaylorCoeff h p *
            fluxMomentVec (gridUpperBoundaryFace 1 h 0 0) (gridUpperFaceCenter h 0 0) p| ≤
      (1 / 12 : ℝ) * h ^ (3 + 2 - 2) := by
  rw [flux_residual_errataHarmonicCubic2D hh, abs_of_pos (by positivity)]; linarith

end FluxTruncationOrder

private theorem sum_multiIndexLt_indicator {D P : ℕ} (q : Fin D → ℕ) (hq : multiIndexDeg q < P)
    (g : MultiIndexLt D P → ℝ) :
    (∑ p : MultiIndexLt D P, (if p.1 = q then (1 : ℝ) else 0) * g p) = g ⟨q, hq⟩ := by
  classical
  rw [Finset.sum_eq_single ⟨q, hq⟩]
  · simp
  · intro p _ hp; simp [show p.1 ≠ q from fun h ↦ hp (Subtype.ext h)]
  · simp

/-! ### 3. Discrepancy 3: Neumann Boundary Moment Zeroing Rule (`method.tex` lines 153–163) -/

section NeumannMomentZeroing

/-- Literal Neumann boundary moment sum printed on `method.tex` lines 158–162
(Eq. (2.8)), setting $m^{\boldsymbol{p} - \boldsymbol{e}^d}_{d, f_b} = 0$
whenever $\boldsymbol{p} \le \boldsymbol{e}^d$ componentwise (`p.1 ≤ Pi.single d 1`). -/
noncomputable def printedNeuMomentSum {D P : ℕ} (fb : BoundaryFace D) (x₀ : Fin D → ℝ)
    (c : MultiIndexLt D P → ℝ) : ℝ :=
  fb.area⁻¹ * ∑ d : Fin D, ∑ p : MultiIndexLt D P,
    if p.1 ≤ Pi.single d 1 then 0
    else (p.1 d : ℝ) * c p * normalFaceMoment fb d (Function.update p.1 d (p.1 d - 1)) x₀

/-- Definitional formula for `printedNeuMomentSum`. -/
theorem printedNeuMomentSum_def {D P : ℕ} (fb : BoundaryFace D) (x₀ : Fin D → ℝ)
    (c : MultiIndexLt D P → ℝ) :
    printedNeuMomentSum fb x₀ c =
      fb.area⁻¹ * ∑ d : Fin D, ∑ p : MultiIndexLt D P,
        if p.1 ≤ Pi.single d 1 then 0
        else (p.1 d : ℝ) * c p * normalFaceMoment fb d (Function.update p.1 d (p.1 d - 1)) x₀ :=
  rfl

/-- Degree-$< 2$ coefficient vector supported on $\boldsymbol{p} = \boldsymbol{e}^0 = (1, 0)$ with
coefficient $1$, representing $\psi(\boldsymbol{x}) = x_0 - x_{0,0}$. -/
def errataLinearX0Coeff (p : MultiIndexLt 2 2) : ℝ := if p.1 = Pi.single 0 1 then 1 else 0

/-- Definitional formula for `errataLinearX0Coeff`. -/
theorem errataLinearX0Coeff_def (p : MultiIndexLt 2 2) :
    errataLinearX0Coeff p = if p.1 = Pi.single 0 1 then 1 else 0 := rfl

@[simp, grind =]
theorem errataLinearX0Coeff_apply (p : MultiIndexLt 2 2) :
    errataLinearX0Coeff p = if p.1 = Pi.single 0 1 then 1 else 0 := rfl

private theorem polyInterp_errataLinearX0Coeff (x₀ x : Fin 2 → ℝ) :
    polyInterp x₀ errataLinearX0Coeff x = x 0 - x₀ 0 := by
  rw [polyInterp_def]; simp_rw [errataLinearX0Coeff_apply]
  rw [sum_multiIndexLt_indicator (Pi.single 0 1) (by simp)]
  simp [shiftedMonomial_def, multiPow_def, Fin.prod_univ_two]

private theorem coordPartial_polyInterp_errataLinearX0Coeff (d : Fin 2) (x₀ : Fin 2 → ℝ) :
    coordPartial d (polyInterp x₀ errataLinearX0Coeff) = fun _ ↦ if d = 0 then 1 else 0 := by
  funext y
  rw [show polyInterp x₀ errataLinearX0Coeff = fun z : Fin 2 → ℝ ↦ z 0 - x₀ 0 from
      funext (polyInterp_errataLinearX0Coeff x₀),
    coordPartial_sub d (differentiableAt_pi.mp (differentiableAt_id (x := y)) 0)
      (differentiableAt_const (x₀ 0))]
  simp

/-- `polyInterp x₀ errataLinearX0Coeff` is harmonic ($\Delta \psi = 0$) on `Set.univ`. -/
theorem isPoissonSolutionOn_polyInterp_errataLinearX0Coeff (x₀ : Fin 2 → ℝ) :
    IsPoissonSolutionOn Set.univ (polyInterp x₀ errataLinearX0Coeff) 0 :=
  isPoissonSolutionOn_iff.mpr fun _ _ ↦ by
    rw [laplacian_def, Fin.sum_univ_two, coordPartial_polyInterp_errataLinearX0Coeff 0 x₀,
      coordPartial_polyInterp_errataLinearX0Coeff 1 x₀]
    simp

/-- `printedNeuMomentSum` vanishes on `errataLinearX0Coeff` for every boundary face and center. -/
theorem printedNeuMomentSum_errataLinearX0Coeff (fb : BoundaryFace 2) (x₀ : Fin 2 → ℝ) :
    printedNeuMomentSum fb x₀ errataLinearX0Coeff = 0 := by
  rw [printedNeuMomentSum_def]
  suffices hsum : (∑ d : Fin 2, ∑ p : MultiIndexLt 2 2,
      if p.1 ≤ Pi.single d 1 then (0 : ℝ)
      else (p.1 d : ℝ) * errataLinearX0Coeff p *
        normalFaceMoment fb d (Function.update p.1 d (p.1 d - 1)) x₀) = 0 by rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : p.1 = Pi.single 0 1
  · fin_cases d <;> simp [hp]
  · simp [hp]

/-- For every $h > 0$, the face-averaged outward normal derivative of
`polyInterp x₀ errataLinearX0Coeff` across `gridUpperBoundaryFace 1 h 0 0` equals $1$. -/
theorem inv_area_mul_normalFlux_errataLinearX0Coeff {h : ℝ} (hh : 0 < h) (x₀ : Fin 2 → ℝ) :
    (gridUpperBoundaryFace 1 h 0 0).area⁻¹ *
        (gridUpperBoundaryFace 1 h 0 0).normalFlux
          (gradVec (polyInterp x₀ errataLinearX0Coeff)) = 1 := by
  rw [gridUpperBoundaryFace_area hh.le, pow_one,
    normalFlux_gridUpperBoundaryFace_zero_eq_intervalIntegral hh.le]
  simp only [gradVec_apply, coordPartial_polyInterp_errataLinearX0Coeff, ↓reduceIte]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, inv_mul_cancel₀ hh.ne']

/-- Counterexample to the $\boldsymbol{p} \le \boldsymbol{e}^d$ zeroing rule on `method.tex`
lines 160–162 at $D = 2$, $P = 2$, $h > 0$, `fb = gridUpperBoundaryFace 1 h 0 0`, and
`x₀ = cellCenter h 0`: `printedNeuMomentSum` ($= 0$) differs from the face-averaged outward normal
derivative ($= 1$). -/
theorem printedNeuMomentSum_ne_inv_area_mul_normalFlux {h : ℝ} (hh : 0 < h) :
    printedNeuMomentSum (gridUpperBoundaryFace 1 h 0 0) (cellCenter h 0) errataLinearX0Coeff ≠
      (gridUpperBoundaryFace 1 h 0 0).area⁻¹ *
        (gridUpperBoundaryFace 1 h 0 0).normalFlux
          (gradVec (polyInterp (cellCenter h 0) errataLinearX0Coeff)) := by
  rw [printedNeuMomentSum_errataLinearX0Coeff, inv_area_mul_normalFlux_errataLinearX0Coeff hh]
  norm_num

/-- Sharp repaired Neumann moment identity for all $D, P$, boundary faces `fb`, centers
$\boldsymbol{x}_0$, and coefficient vectors `c`: replacing `p.1 ≤ Pi.single d 1` with `p.1 d = 0`
equals $|\mathcal{A}_{f_b}|^{-1} \int_{\mathcal{A}_{f_b}} \nabla \psi \cdot \boldsymbol{n}\,
\mathrm{d}\mathcal{A}$ identically. -/
theorem repaired_neuMomentSum_eq_inv_area_mul_normalFlux {D P : ℕ} (fb : BoundaryFace D)
    (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) :
    fb.area⁻¹ * (∑ d : Fin D, ∑ p : MultiIndexLt D P,
        if p.1 d = 0 then 0
        else (p.1 d : ℝ) * c p *
          normalFaceMoment fb d (Function.update p.1 d (p.1 d - 1)) x₀) =
      fb.area⁻¹ * fb.normalFlux (gradVec (polyInterp x₀ c)) := by
  rw [normalFlux_gradVec_polyInterp, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [fluxMomentVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hpd : p.1 d = 0
  · simp [hpd]
  · simp only [hpd, ↓reduceIte]; ring

end NeumannMomentZeroing

/-! ### 4. Discrepancy 4: Missing Normal-Derivative Integrand (`method.tex` line 238) -/

section FluxMatrixVectorEquation

/-- Degree-$< 2$ coefficient vector supported on $\boldsymbol{p} = \boldsymbol{0}$ with coefficient
$1$, representing $\psi \equiv 1$ in $D = 2$, $P = 2$. -/
def errataConstOneCoeff (p : MultiIndexLt 2 2) : ℝ := if p.1 = 0 then 1 else 0

/-- Definitional formula for `errataConstOneCoeff`. -/
theorem errataConstOneCoeff_def (p : MultiIndexLt 2 2) :
    errataConstOneCoeff p = if p.1 = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem errataConstOneCoeff_apply (p : MultiIndexLt 2 2) :
    errataConstOneCoeff p = if p.1 = 0 then 1 else 0 := rfl

/-- `polyInterp x₀ errataConstOneCoeff` is harmonic ($\Delta \psi = 0$) on `Set.univ`. -/
theorem isPoissonSolutionOn_polyInterp_errataConstOneCoeff (x₀ : Fin 2 → ℝ) :
    IsPoissonSolutionOn Set.univ (polyInterp x₀ errataConstOneCoeff) 0 := by
  have heq : polyInterp x₀ errataConstOneCoeff = fun _ : Fin 2 → ℝ ↦ 1 := funext fun _ ↦ by
    rw [polyInterp_def]; simp_rw [errataConstOneCoeff_apply]
    rw [sum_multiIndexLt_indicator 0 (by simp), shiftedMonomial_zero_exp]
  exact isPoissonSolutionOn_iff.mpr fun _ _ ↦ by
    have hc : ∀ d : Fin 2, coordPartial d (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 :=
      fun d ↦ funext (coordPartial_const d 1)
    rw [heq, laplacian_def, Fin.sum_univ_two, hc 0, hc 1, coordPartial_const, coordPartial_const]
    simp

/-- On `gridUpperBoundaryFace 1 h 0 0` ($h \ge 0$), the scalar face-moment sum printed on the
left-hand side of `method.tex` line 238 evaluates to $h$ for `errataConstOneCoeff`. -/
theorem sum_errataConstOneCoeff_mul_faceMoment {h : ℝ} (hh : 0 ≤ h) (x₀ : Fin 2 → ℝ) :
    ∑ p : MultiIndexLt 2 2,
        errataConstOneCoeff p * faceMoment (gridUpperBoundaryFace 1 h 0 0) p.1 x₀ = h := by
  simp_rw [errataConstOneCoeff_apply]
  rw [sum_multiIndexLt_indicator 0 (by simp), faceMoment_zero, gridUpperBoundaryFace_area hh,
    pow_one]

/-- For every boundary face `f` and center $\boldsymbol{x}_0$ in $\mathbb{R}^2$, $F^T c$ vanishes on
`errataConstOneCoeff`. -/
theorem sum_errataConstOneCoeff_mul_fluxMomentVec (f : BoundaryFace 2) (x₀ : Fin 2 → ℝ) :
    ∑ p : MultiIndexLt 2 2, errataConstOneCoeff p * fluxMomentVec f x₀ p = 0 := by
  simp_rw [errataConstOneCoeff_apply]
  rw [sum_multiIndexLt_indicator 0 (by simp), fluxMomentVec_apply]; simp

/-- Counterexample to the printed scalar face-moment equation on `method.tex` line 238 at $D = 2$,
$P = 2$, $h > 0$, `f = gridUpperBoundaryFace 1 h 0 0`, and any center $\boldsymbol{x}_0$: the
printed left-hand side ($= h > 0$) differs from $F^T c$ ($= 0$). -/
theorem sum_faceMoment_ne_sum_fluxMomentVec_errataConstOneCoeff {h : ℝ} (hh : 0 < h)
    (x₀ : Fin 2 → ℝ) :
    ∑ p : MultiIndexLt 2 2,
        errataConstOneCoeff p * faceMoment (gridUpperBoundaryFace 1 h 0 0) p.1 x₀ ≠
      ∑ p : MultiIndexLt 2 2,
        errataConstOneCoeff p * fluxMomentVec (gridUpperBoundaryFace 1 h 0 0) x₀ p := by
  rw [sum_errataConstOneCoeff_mul_faceMoment hh.le x₀, sum_errataConstOneCoeff_mul_fluxMomentVec]
  exact hh.ne'

/-- Sharp repaired matrix-vector flux identity (`method.tex` lines 127 and 238) for all $D, P$,
boundary faces `f`, centers $\boldsymbol{x}_0$, and coefficient vectors `c`. -/
theorem repaired_sum_gradFlux_eq_sum_fluxMomentVec {D P : ℕ} (f : BoundaryFace D)
    (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) :
    (∑ p : MultiIndexLt D P,
        c p * ∫ x in f.region,
          (∑ d : Fin D, gradVec (shiftedMonomial x₀ p.1) d x * f.outNormal x d)
          ∂f.surfMeasure) =
      ∑ p : MultiIndexLt D P, c p * fluxMomentVec f x₀ p ∧
    f.normalFlux (gradVec (polyInterp x₀ c)) =
      ∑ p : MultiIndexLt D P, c p * fluxMomentVec f x₀ p := by
  refine ⟨Finset.sum_congr rfl fun p _ ↦ ?_, normalFlux_gradVec_polyInterp f x₀ c⟩
  rw [← BoundaryFace.normalFlux_def, fluxMomentVec_def]

end FluxMatrixVectorEquation

end Papers.arxiv_1411_4283
