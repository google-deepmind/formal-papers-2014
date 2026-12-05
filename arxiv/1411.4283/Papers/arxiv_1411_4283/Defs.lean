module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Devendran, D. T. Graves, H. Johansen, "A
   higher-order finite-volume discretization method for Poisson's equation in cut cell
   geometries", arXiv:1411.4283v1, https://arxiv.org/abs/1411.4283. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Cut-Cell Finite-Volume Discretization for Poisson's Equation: Foundations

This module formalizes the differential operators, regular Cartesian grid geometry, cut-cell
control volumes and boundary faces, Gauss–Green flux-divergence identities, arbitrary-dimension
regular Cartesian control-volume instances, and multivariate polynomial moments underlying the
higher-order cut-cell finite-volume method of Devendran, Graves, and Johansen (`arXiv:1411.4283v1`).

## Main declarations

* `Papers.«arxiv-1411.4283».coordPartial`, `gradVec`, `divVec`, `laplacian`, `divVec_gradVec`,
  `IsPoissonSolutionOn`: coordinate partial derivatives, gradient, divergence, Laplacian, the
  continuous flux-divergence identity $\nabla \cdot \nabla \phi = \Delta \phi$, and pointwise
  Poisson solutions on $\Omega \subseteq \mathbb{R}^D$.
* `Papers.«arxiv-1411.4283».cellLower`, `cellUpper`, `cellCenter`, `regularCell`,
  `gridUpperFace`, `gridLowerFace`, `gridUpperFaceCenter`, `gridLowerFaceCenter`: Cartesian grid
  cells $[\boldsymbol{i}h, (\boldsymbol{i} + \boldsymbol{u})h]$, cell/face centers, Lebesgue volume
  $h^D$, and shared grid-aligned faces between neighboring cells.
* `Papers.«arxiv-1411.4283».BoundaryFace`, `CutCellVolume`,
  `CutCellVolume.integral_laplacian_eq_sum_face_flux`,
  `CutCellVolume.avg_laplacian_eq_inv_vol_sum_face_flux`: bounded measurable boundary faces and
  control volumes satisfying the Gauss–Green divergence identity, volume/face averages, volume/area
  fractions $\kappa_v, \alpha_f$, and the integral and cell-averaged Laplacian flux formulas.
* `Papers.«arxiv-1411.4283».gridUpperBoundaryFace`, `gridLowerBoundaryFace`,
  `gridLowerBoundaryFace_succ_eq_negNormal_gridUpperBoundaryFace`, `regularCutCellVolume`:
  arbitrary-dimension regular Cartesian control volumes in $\mathbb{R}^{n+1}$ and opposite-normal
  sharing of interior grid-aligned faces.
* `Papers.«arxiv-1411.4283».multiIndexDeg`, `multiPow`, `shiftedMonomial`, `MultiIndexLt`,
  `card_multiIndexLt_succ`, `polyInterp`, `volMoment`, `faceMoment`, `normalFaceMoment`,
  `fluxMomentVec`, `fluxMomentVec_apply`: multi-index monomials, degree-bounded polynomial
  interpolants, exact volume/face/normal-face moments, and polynomial normal-flux moment vectors.

## Source correspondence

* `method.tex`, Section 2:
  * Lines 6–13 (Poisson's equation and flux-divergence form): `coordPartial`, `gradVec`, `divVec`,
    `laplacian`, `divVec_gradVec`, `IsPoissonSolutionOn`.
  * Eq. (2.1) (lines 15–18) and line 117: `BoundaryFace`, `CutCellVolume`,
    `CutCellVolume.integral_laplacian_eq_sum_face_flux`,
    `CutCellVolume.avg_laplacian_eq_inv_vol_sum_face_flux`.
  * Lines 23–58 (spatial grid cells and faces): `cellLower`, `cellUpper`, `cellCenter`,
    `regularCell`, `volume_real_regularCell`, `gridUpperFace`, `gridLowerFace`,
    `gridUpperFaceCenter`, `gridLowerFaceCenter`, `regularCell_inter_add_single`,
    `regularCell_inter_sub_single`, `gridLowerFace_succ_eq_gridUpperFace`,
    `gridLowerBoundaryFace_succ_eq_negNormal_gridUpperBoundaryFace`, `regularCutCellVolume`.
  * Eq. (2.2) (lines 62–71) and lines 73–83 (volume/face averages and fractions $\kappa_v,
    \alpha_f$): `CutCellVolume.vol`, `CutCellVolume.avg`, `CutCellVolume.volFraction`,
    `BoundaryFace.area`, `BoundaryFace.avg`, `BoundaryFace.areaFraction`.
  * Lines 85–92, 120–128 (multi-index powers and polynomial interpolants): `multiIndexDeg`,
    `multiPow`, `multiPow_add_vec`, `shiftedMonomial`, `MultiIndexLt`, `card_multiIndexLt_succ`,
    `polyInterp`.
  * Eqs. (2.3)–(2.8) (lines 95–161) and line 233: `volMoment`, `faceMoment`, `normalFaceMoment`,
    `fluxMomentVec`, `fluxMomentVec_apply`, `avg_polyInterp`, `faceAvg_polyInterp`,
    `normalFlux_gradVec_polyInterp`.

## Formalization notes

See `Papers/arxiv-1411.4283/README.md` (`## Formalization Notes`) for details on the minor
indexing and notation repairs in `method.tex` lines 46–47 (`gridUpperFace` vs. `gridLowerFace`)
and line 238 (`normalFlux_gradVec_polyInterp`) of `arXiv:1411.4283v1`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Papers.arxiv_1411_4283

/-! ### 1. Differential Operators and Continuous Flux-Divergence Identity -/

section DifferentialOperators

/-- Coordinate partial derivative $\partial_{x_d} \phi(x)$ on $\mathbb{R}^D$, defined as the
Fréchet derivative applied to the $d$-th standard basis vector $e^d$. -/
noncomputable def coordPartial {D : ℕ} (d : Fin D) (φ : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single d 1)

/-- Definitional formula for `coordPartial`. -/
theorem coordPartial_def {D : ℕ} (d : Fin D) (φ : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) :
    coordPartial d φ x = fderiv ℝ φ x (Pi.single d 1) := rfl

@[simp]
theorem coordPartial_const {D : ℕ} (d : Fin D) (c : ℝ) (x : Fin D → ℝ) :
    coordPartial d (fun _ ↦ c) x = 0 := by simp [coordPartial_def]

@[simp]
theorem coordPartial_zero {D : ℕ} (d : Fin D) (x : Fin D → ℝ) :
    coordPartial d 0 x = 0 := by simp [coordPartial_def]

@[simp]
theorem coordPartial_neg {D : ℕ} (d : Fin D) (φ : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) :
    coordPartial d (fun y ↦ -φ y) x = -coordPartial d φ x := by
  change fderiv ℝ (-φ) x (Pi.single d 1) = -coordPartial d φ x
  rw [fderiv_neg, FunLike.coe_neg, Pi.neg_apply, ← coordPartial_def]

/-- Coordinate partial derivative of a scalar multiple $c\,\phi$. -/
theorem coordPartial_smul {D : ℕ} (d : Fin D) (c : ℝ) {φ : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    coordPartial d (fun y ↦ c * φ y) x = c * coordPartial d φ x := by
  simp [coordPartial_def, fderiv_const_mul hφ]

/-- Coordinate partial derivative of a sum $\phi + \psi$. -/
theorem coordPartial_add {D : ℕ} (d : Fin D) {φ ψ : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial d (fun y ↦ φ y + ψ y) x = coordPartial d φ x + coordPartial d ψ x := by
  simp [coordPartial_def, fderiv_fun_add hφ hψ]

/-- Coordinate partial derivative of a difference $\phi - \psi$. -/
theorem coordPartial_sub {D : ℕ} (d : Fin D) {φ ψ : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial d (fun y ↦ φ y - ψ y) x = coordPartial d φ x - coordPartial d ψ x := by
  simp [coordPartial_def, fderiv_fun_sub hφ hψ]

/-- Coordinate partial derivative of a finite sum $\sum_{i \in s} f_i$. -/
theorem coordPartial_finset_sum {D : ℕ} {ι : Type*} (d : Fin D) (s : Finset ι)
    {f : ι → (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    coordPartial d (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, coordPartial d (f i) x := by
  rw [coordPartial_def, fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply]; rfl

/-- Leibniz product rule for `coordPartial`. -/
theorem coordPartial_mul {D : ℕ} (d : Fin D) {φ ψ : (Fin D → ℝ) → ℝ} {x : Fin D → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    coordPartial d (fun y ↦ φ y * ψ y) x =
      φ x * coordPartial d ψ x + ψ x * coordPartial d φ x := by
  rw [coordPartial_def, fderiv_fun_mul hφ hψ]; simp [coordPartial_def]

/-- Coordinate partial derivative of the $d'$-th coordinate projection $x \mapsto x_{d'}$. -/
@[simp]
theorem coordPartial_apply {D : ℕ} (d d' : Fin D) (x : Fin D → ℝ) :
    coordPartial d (fun y ↦ y d') x = if d = d' then 1 else 0 := by
  have hlin := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D ↦ ℝ) d').hasFDerivAt (x := x)
  rw [coordPartial_def,
    show (fun y : Fin D → ℝ ↦ y d') = ContinuousLinearMap.proj (R := ℝ) d' from rfl,
    hlin.fderiv, ContinuousLinearMap.proj_apply]
  by_cases h : d = d'
  · subst h; simp
  · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h)]

/-- Chain rule $\partial_{x_d}(g(x_{d'})) = \delta_{d, d'}\,g'(x_d)$. -/
theorem coordPartial_comp_apply {D : ℕ} (d d' : Fin D) {g : ℝ → ℝ} {x : Fin D → ℝ}
    (hg : DifferentiableAt ℝ g (x d')) :
    coordPartial d (fun y ↦ g (y d')) x = if d = d' then deriv g (x d) else 0 := by
  have hproj : DifferentiableAt ℝ (fun y : Fin D → ℝ ↦ y d') x :=
    differentiableAt_pi.mp differentiableAt_id d'
  rw [coordPartial_def, show (fun y : Fin D → ℝ ↦ g (y d')) = g ∘ (fun y ↦ y d') from rfl,
    fderiv_comp x hg hproj, ContinuousLinearMap.comp_apply, ← coordPartial_def, coordPartial_apply]
  by_cases h : d = d' <;> simp [h]

/-- If $\phi$ is $C^n$ with $m + 1 \le n$, then $\partial_{x_d}\phi$ is $C^m$. -/
theorem contDiff_coordPartial {D : ℕ} {m n : WithTop ℕ∞} (d : Fin D) {φ : (Fin D → ℝ) → ℝ}
    (hφ : ContDiff ℝ n φ) (hmn : m + 1 ≤ n) : ContDiff ℝ m (coordPartial d φ) :=
  (hφ.contDiff_fderiv_apply hmn).comp
    (contDiff_id.prodMk (contDiff_const (c := (Pi.single d 1 : Fin D → ℝ))))

/-- If $\phi$ is $C^n$ with $n \ne 0$, then $\partial_{x_d}\phi$ is continuous. -/
theorem continuous_coordPartial {D : ℕ} {n : WithTop ℕ∞} (d : Fin D) {φ : (Fin D → ℝ) → ℝ}
    (hφ : ContDiff ℝ n φ) (hn : n ≠ 0) : Continuous (coordPartial d φ) :=
  (hφ.continuous_fderiv_apply hn).comp
    (continuous_id.prodMk (continuous_const (y := (Pi.single d 1 : Fin D → ℝ))))

/-- Gradient vector field $\nabla \phi$ on $\mathbb{R}^D$. -/
noncomputable def gradVec {D : ℕ} (φ : (Fin D → ℝ) → ℝ) : Fin D → (Fin D → ℝ) → ℝ :=
  fun d x ↦ coordPartial d φ x

/-- Definitional formula for `gradVec`. -/
theorem gradVec_def {D : ℕ} (φ : (Fin D → ℝ) → ℝ) :
    gradVec φ = fun d x ↦ coordPartial d φ x := rfl

@[simp, grind =]
theorem gradVec_apply {D : ℕ} (φ : (Fin D → ℝ) → ℝ) (d : Fin D) (x : Fin D → ℝ) :
    gradVec φ d x = coordPartial d φ x := rfl

/-- Divergence $\nabla \cdot V(x) = \sum_{d=1}^D \partial_{x_d} V_d(x)$ on $\mathbb{R}^D$. -/
noncomputable def divVec {D : ℕ} (V : Fin D → (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) : ℝ :=
  ∑ d : Fin D, coordPartial d (V d) x

/-- Definitional formula for `divVec`. -/
theorem divVec_def {D : ℕ} (V : Fin D → (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) :
    divVec V x = ∑ d : Fin D, coordPartial d (V d) x := rfl

/-- Euclidean Laplacian $\Delta \phi(x) = \sum_{d=1}^D \partial_{x_d}^2 \phi(x)$ on
$\mathbb{R}^D$. -/
noncomputable def laplacian {D : ℕ} (φ : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) : ℝ :=
  ∑ d : Fin D, coordPartial d (coordPartial d φ) x

/-- Definitional formula for `laplacian`. -/
theorem laplacian_def {D : ℕ} (φ : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) :
    laplacian φ x = ∑ d : Fin D, coordPartial d (coordPartial d φ) x := rfl

/-- Continuous flux-divergence identity $\nabla \cdot \nabla \phi = \Delta \phi$. -/
@[simp, grind =]
theorem divVec_gradVec {D : ℕ} (φ : (Fin D → ℝ) → ℝ) (x : Fin D → ℝ) :
    divVec (gradVec φ) x = laplacian φ x := rfl

/-- Pointwise solution predicate $\Delta \phi(x) = \rho(x)$ for Poisson's equation on $\Omega$. -/
def IsPoissonSolutionOn {D : ℕ} (Ω : Set (Fin D → ℝ)) (φ ρ : (Fin D → ℝ) → ℝ) : Prop :=
  ∀ x ∈ Ω, laplacian φ x = ρ x

/-- Definitional unfolding of `IsPoissonSolutionOn`. -/
theorem isPoissonSolutionOn_def {D : ℕ} (Ω : Set (Fin D → ℝ)) (φ ρ : (Fin D → ℝ) → ℝ) :
    IsPoissonSolutionOn Ω φ ρ = (∀ x ∈ Ω, laplacian φ x = ρ x) := rfl

@[simp, grind =]
theorem isPoissonSolutionOn_iff {D : ℕ} {Ω : Set (Fin D → ℝ)} {φ ρ : (Fin D → ℝ) → ℝ} :
    IsPoissonSolutionOn Ω φ ρ ↔ ∀ x ∈ Ω, laplacian φ x = ρ x := Iff.rfl

end DifferentialOperators

/-! ### 2. Regular Cartesian Grid Cells and Grid-Aligned Faces -/

section GridGeometry

/-- Lower corner $\boldsymbol{i}h$ of the regular Cartesian cell indexed by $\boldsymbol{i}$. -/
def cellLower {D : ℕ} (h : ℝ) (i : Fin D → ℤ) : Fin D → ℝ := fun d ↦ (i d : ℝ) * h

/-- Definitional formula for `cellLower`. -/
theorem cellLower_def {D : ℕ} (h : ℝ) (i : Fin D → ℤ) :
    cellLower h i = fun d ↦ (i d : ℝ) * h := rfl

@[simp, grind =]
theorem cellLower_apply {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) :
    cellLower h i d = (i d : ℝ) * h := rfl

/-- Upper corner $(\boldsymbol{i} + \boldsymbol{u})h$ of the regular Cartesian cell. -/
def cellUpper {D : ℕ} (h : ℝ) (i : Fin D → ℤ) : Fin D → ℝ := fun d ↦ ((i d : ℝ) + 1) * h

/-- Definitional formula for `cellUpper`. -/
theorem cellUpper_def {D : ℕ} (h : ℝ) (i : Fin D → ℤ) :
    cellUpper h i = fun d ↦ ((i d : ℝ) + 1) * h := rfl

@[simp, grind =]
theorem cellUpper_apply {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) :
    cellUpper h i d = ((i d : ℝ) + 1) * h := rfl

/-- Center $(\boldsymbol{i} + \frac{1}{2}\boldsymbol{u})h$ of the regular Cartesian cell. -/
noncomputable def cellCenter {D : ℕ} (h : ℝ) (i : Fin D → ℤ) : Fin D → ℝ :=
  fun d ↦ ((i d : ℝ) + 1 / 2) * h

/-- Definitional formula for `cellCenter`. -/
theorem cellCenter_def {D : ℕ} (h : ℝ) (i : Fin D → ℤ) :
    cellCenter h i = fun d ↦ ((i d : ℝ) + 1 / 2) * h := rfl

@[simp, grind =]
theorem cellCenter_apply {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) :
    cellCenter h i d = ((i d : ℝ) + 1 / 2) * h := rfl

/-- Regular Cartesian grid cell
$\mathcal{V}_{\boldsymbol{i}} = [\boldsymbol{i}h, (\boldsymbol{i} + \boldsymbol{u})h]$. -/
def regularCell {D : ℕ} (h : ℝ) (i : Fin D → ℤ) : Set (Fin D → ℝ) :=
  Set.Icc (cellLower h i) (cellUpper h i)

/-- Definitional formula for `regularCell`. -/
theorem regularCell_def {D : ℕ} (h : ℝ) (i : Fin D → ℤ) :
    regularCell h i = Set.Icc (cellLower h i) (cellUpper h i) := rfl

/-- Coordinatewise ordering `cellLower h i ≤ cellUpper h i` when `0 ≤ h`. -/
theorem cellLower_le_cellUpper {D : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin D → ℤ) :
    cellLower h i ≤ cellUpper h i :=
  fun _ ↦ mul_le_mul_of_nonneg_right (by linarith) hh

/-- Every regular grid cell is Borel measurable. -/
theorem measurableSet_regularCell {D : ℕ} (h : ℝ) (i : Fin D → ℤ) :
    MeasurableSet (regularCell h i) := measurableSet_Icc

/-- Every regular grid cell is compact. -/
theorem isCompact_regularCell {D : ℕ} (h : ℝ) (i : Fin D → ℤ) :
    IsCompact (regularCell h i) := isCompact_Icc

/-- The cell center lies inside `regularCell h i` whenever `0 ≤ h`. -/
theorem cellCenter_mem_regularCell {D : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin D → ℤ) :
    cellCenter h i ∈ regularCell h i :=
  ⟨fun _ ↦ mul_le_mul_of_nonneg_right (by linarith) hh,
    fun _ ↦ mul_le_mul_of_nonneg_right (by linarith) hh⟩

/-- Lebesgue volume of a regular Cartesian cell with spacing $h \ge 0$ equals $h^D$. -/
theorem volume_real_regularCell {D : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin D → ℤ) :
    MeasureTheory.volume.real (regularCell h i) = h ^ D := by
  rw [Measure.real_def, regularCell_def, Real.volume_Icc_pi_toReal (cellLower_le_cellUpper hh i)]
  have hdiff : ∀ d : Fin D, ((i d : ℝ) + 1) * h - (i d : ℝ) * h = h := fun _ ↦ by ring
  simp [hdiff]

/-- Upper grid-aligned face $[(\boldsymbol{i} + \boldsymbol{e}^d)h,
(\boldsymbol{i} + \boldsymbol{u})h]$ of `regularCell h i` at $x_d = (i_d + 1)h$. -/
noncomputable def gridUpperFace {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) : Set (Fin D → ℝ) :=
  Set.Icc (fun k ↦ ((i k : ℝ) + if k = d then 1 else 0) * h) (cellUpper h i)

/-- Definitional formula for `gridUpperFace`. -/
theorem gridUpperFace_def {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) :
    gridUpperFace h i d =
      Set.Icc (fun k ↦ ((i k : ℝ) + if k = d then 1 else 0) * h) (cellUpper h i) := rfl

/-- Lower grid-aligned face $[\boldsymbol{i}h, (\boldsymbol{i} + \boldsymbol{u} -
\boldsymbol{e}^d)h]$ of `regularCell h i` at $x_d = i_d h$. -/
noncomputable def gridLowerFace {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) : Set (Fin D → ℝ) :=
  Set.Icc (cellLower h i) (fun k ↦ ((i k : ℝ) + 1 - if k = d then 1 else 0) * h)

/-- Definitional formula for `gridLowerFace`. -/
theorem gridLowerFace_def {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) :
    gridLowerFace h i d =
      Set.Icc (cellLower h i) (fun k ↦ ((i k : ℝ) + 1 - if k = d then 1 else 0) * h) := rfl

/-- Center of the upper grid-aligned face `gridUpperFace h i d`. -/
noncomputable def gridUpperFaceCenter {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) : Fin D → ℝ :=
  Function.update (cellCenter h i) d (((i d : ℝ) + 1) * h)

/-- Definitional formula for `gridUpperFaceCenter`. -/
theorem gridUpperFaceCenter_def {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) :
    gridUpperFaceCenter h i d = Function.update (cellCenter h i) d (((i d : ℝ) + 1) * h) := rfl

/-- Center of the lower grid-aligned face `gridLowerFace h i d`. -/
noncomputable def gridLowerFaceCenter {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) : Fin D → ℝ :=
  Function.update (cellCenter h i) d ((i d : ℝ) * h)

/-- Definitional formula for `gridLowerFaceCenter`. -/
theorem gridLowerFaceCenter_def {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) :
    gridLowerFaceCenter h i d = Function.update (cellCenter h i) d ((i d : ℝ) * h) := rfl

/-- `gridUpperFaceCenter h i d` belongs to `gridUpperFace h i d` whenever `0 ≤ h`. -/
theorem gridUpperFaceCenter_mem_gridUpperFace {D : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin D → ℤ)
    (d : Fin D) : gridUpperFaceCenter h i d ∈ gridUpperFace h i d := by
  constructor <;> intro k <;> by_cases hk : k = d
  · subst hk; simp [gridUpperFaceCenter_def]
  · simp only [gridUpperFaceCenter_def, Function.update_of_ne hk, ite_eq_right hk, add_zero,
      cellCenter_apply]
    exact mul_le_mul_of_nonneg_right (by linarith) hh
  · subst hk; simp [gridUpperFaceCenter_def]
  · simp only [gridUpperFaceCenter_def, Function.update_of_ne hk, cellCenter_apply, cellUpper_apply]
    exact mul_le_mul_of_nonneg_right (by linarith) hh

/-- `gridLowerFaceCenter h i d` belongs to `gridLowerFace h i d` whenever `0 ≤ h`. -/
theorem gridLowerFaceCenter_mem_gridLowerFace {D : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin D → ℤ)
    (d : Fin D) : gridLowerFaceCenter h i d ∈ gridLowerFace h i d := by
  constructor <;> intro k <;> by_cases hk : k = d
  · subst hk; simp [gridLowerFaceCenter_def]
  · simp only [gridLowerFaceCenter_def, Function.update_of_ne hk, cellLower_apply, cellCenter_apply]
    exact mul_le_mul_of_nonneg_right (by linarith) hh
  · subst hk; simp [gridLowerFaceCenter_def]
  · simp only [gridLowerFaceCenter_def, Function.update_of_ne hk, ite_eq_right hk, sub_zero,
      cellCenter_apply]
    exact mul_le_mul_of_nonneg_right (by linarith) hh

/-- The intersection of `regularCell h i` with its $+e^d$ neighbor `regularCell h (i + e^d)` is
precisely `gridUpperFace h i d` when `0 ≤ h`. -/
theorem regularCell_inter_add_single {D : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin D → ℤ) (d : Fin D) :
    regularCell h i ∩ regularCell h (i + Pi.single d 1) = gridUpperFace h i d := by
  classical
  rw [regularCell_def, regularCell_def, gridUpperFace_def, Set.Icc_inter_Icc]
  congr 1 <;> funext k <;> by_cases hk : k = d
  · subst hk
    simp only [Pi.sup_apply, cellLower_apply, Pi.add_apply, Pi.single_eq_same, Int.cast_add,
      Int.cast_one, ↓reduceIte, sup_eq_right]
    exact mul_le_mul_of_nonneg_right (by linarith) hh
  · simp [hk, cellLower_apply]
  · subst hk
    simp only [Pi.inf_apply, cellUpper_apply, Pi.add_apply, Pi.single_eq_same, Int.cast_add,
      Int.cast_one, inf_eq_left]
    exact mul_le_mul_of_nonneg_right (by linarith) hh
  · simp [hk, cellUpper_apply]

/-- The intersection of `regularCell h i` with its $-e^d$ neighbor `regularCell h (i - e^d)` is
precisely `gridLowerFace h i d` when `0 ≤ h`. -/
theorem regularCell_inter_sub_single {D : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin D → ℤ) (d : Fin D) :
    regularCell h i ∩ regularCell h (i - Pi.single d 1) = gridLowerFace h i d := by
  classical
  rw [regularCell_def, regularCell_def, gridLowerFace_def, Set.Icc_inter_Icc]
  congr 1 <;> funext k <;> by_cases hk : k = d
  · subst hk
    simp only [Pi.sup_apply, cellLower_apply, Pi.sub_apply, Pi.single_eq_same, Int.cast_sub,
      Int.cast_one, sup_eq_left]
    exact mul_le_mul_of_nonneg_right (by linarith) hh
  · simp [hk, cellLower_apply]
  · subst hk
    simp only [Pi.inf_apply, cellUpper_apply, Pi.sub_apply, Pi.single_eq_same, Int.cast_sub,
      Int.cast_one, ↓reduceIte, sub_add_cancel, add_sub_cancel_right, inf_eq_right]
    exact mul_le_mul_of_nonneg_right (by linarith) hh
  · simp [hk, cellUpper_apply]

/-- The lower $d$-face of cell `i + e^d` coincides with the upper $d$-face of cell `i`. -/
@[simp]
theorem gridLowerFace_succ_eq_gridUpperFace {D : ℕ} (h : ℝ) (i : Fin D → ℤ) (d : Fin D) :
    gridLowerFace h (i + Pi.single d 1) d = gridUpperFace h i d := by
  classical
  rw [gridLowerFace_def, gridUpperFace_def]
  congr 1 <;> funext k <;> by_cases hk : k = d
  · subst hk; simp
  · simp [hk, cellLower_apply]
  · subst hk; simp [cellUpper_apply]
  · simp [hk, cellUpper_apply]

end GridGeometry

/-! ### 3. Cut-Cell Control Volumes, Boundary Faces, Averages, Fractions, and Divergence Theorem -/

section CutCellVolumes

/-- A bounded measurable $(D-1)$-dimensional boundary face in $\mathbb{R}^D$ equipped with a finite
surface measure and a Borel-measurable outward unit normal vector field. -/
@[ext]
structure BoundaryFace (D : ℕ) where
  /-- Underlying measurable subset of $\mathbb{R}^D$ forming the face. -/
  region : Set (Fin D → ℝ)
  /-- Surface measure measuring $(D-1)$-dimensional area along the face. -/
  surfMeasure : MeasureTheory.Measure (Fin D → ℝ)
  /-- Outward unit normal vector field $\boldsymbol{n}(x)$ along the face. -/
  outNormal : (Fin D → ℝ) → Fin D → ℝ
  /-- Borel measurability of `region`. -/
  measurableSet_region : MeasurableSet region
  /-- Metric boundedness of `region` in $\mathbb{R}^D$. -/
  isBounded_region : Bornology.IsBounded region
  /-- Finiteness of the surface measure of `region`. -/
  surfMeasure_lt_top : surfMeasure region < ⊤
  /-- Borel measurability of `outNormal`. -/
  measurable_outNormal : Measurable outNormal
  /-- Pointwise unit Euclidean length $\sum_d n_d(x)^2 = 1$ on `region`. -/
  outNormal_unit : ∀ x ∈ region, ∑ d : Fin D, (outNormal x d) ^ 2 = 1

namespace BoundaryFace

/-- Surface area $|\mathcal{A}_f|$ of a boundary face `F`. -/
noncomputable def area {D : ℕ} (F : BoundaryFace D) : ℝ := F.surfMeasure.real F.region

/-- Definitional formula for `BoundaryFace.area`. -/
theorem area_def {D : ℕ} (F : BoundaryFace D) : F.area = F.surfMeasure.real F.region := rfl

/-- Surface area is nonnegative. -/
theorem area_nonneg {D : ℕ} (F : BoundaryFace D) : 0 ≤ F.area := MeasureTheory.measureReal_nonneg

/-- Face average
$\langle g \rangle_f = |\mathcal{A}_f|^{-1} \int_{\mathcal{A}_f} g\,\mathrm{d}\mathcal{A}$. -/
noncomputable def avg {D : ℕ} (F : BoundaryFace D) (g : (Fin D → ℝ) → ℝ) : ℝ :=
  F.area⁻¹ * ∫ x in F.region, g x ∂F.surfMeasure

/-- Definitional formula for `BoundaryFace.avg`. -/
theorem avg_def {D : ℕ} (F : BoundaryFace D) (g : (Fin D → ℝ) → ℝ) :
    F.avg g = F.area⁻¹ * ∫ x in F.region, g x ∂F.surfMeasure := rfl

@[simp]
theorem avg_zero {D : ℕ} (F : BoundaryFace D) : F.avg (fun _ ↦ 0) = 0 := by simp [avg_def]

/-- Face average of a constant $c$ on a face of nonzero area equals $c$. -/
@[simp]
theorem avg_const {D : ℕ} {F : BoundaryFace D} (hF : F.area ≠ 0) (c : ℝ) :
    F.avg (fun _ ↦ c) = c := by
  rw [avg_def, MeasureTheory.setIntegral_const, smul_eq_mul, ← area_def, ← mul_assoc,
    inv_mul_cancel₀ hF, one_mul]

/-- Area fraction $\alpha_f = |\mathcal{A}_f| / h^{D-1}$ relative to grid spacing $h$. -/
noncomputable def areaFraction {D : ℕ} (F : BoundaryFace D) (h : ℝ) : ℝ := F.area / h ^ (D - 1)

/-- Definitional formula for `BoundaryFace.areaFraction`. -/
theorem areaFraction_def {D : ℕ} (F : BoundaryFace D) (h : ℝ) :
    F.areaFraction h = F.area / h ^ (D - 1) := rfl

/-- Recovery of face area $|\mathcal{A}_f| = \alpha_f h^{D-1}$ when $h \ne 0$. -/
theorem area_eq_areaFraction_mul_pow {D : ℕ} (F : BoundaryFace D) {h : ℝ} (hh : h ≠ 0) :
    F.area = F.areaFraction h * h ^ (D - 1) := by
  rw [areaFraction_def, div_mul_cancel₀ _ (pow_ne_zero _ hh)]

/-- Outward normal flux $\int_{\mathcal{A}_f} (V \cdot \boldsymbol{n})\,\mathrm{d}\mathcal{A}$ of a
vector field `V` through `F`. -/
noncomputable def normalFlux {D : ℕ} (F : BoundaryFace D) (V : Fin D → (Fin D → ℝ) → ℝ) : ℝ :=
  ∫ x in F.region, (∑ d : Fin D, V d x * F.outNormal x d) ∂F.surfMeasure

/-- Definitional formula for `BoundaryFace.normalFlux`. -/
theorem normalFlux_def {D : ℕ} (F : BoundaryFace D) (V : Fin D → (Fin D → ℝ) → ℝ) :
    F.normalFlux V = ∫ x in F.region, (∑ d : Fin D, V d x * F.outNormal x d) ∂F.surfMeasure := rfl

@[simp]
theorem normalFlux_zero {D : ℕ} (F : BoundaryFace D) : F.normalFlux 0 = 0 := by
  simp [normalFlux_def]

/-- Boundary face obtained from `F` by reversing the orientation of the outward unit normal. -/
def negNormal {D : ℕ} (F : BoundaryFace D) : BoundaryFace D where
  region := F.region
  surfMeasure := F.surfMeasure
  outNormal := -F.outNormal
  measurableSet_region := F.measurableSet_region
  isBounded_region := F.isBounded_region
  surfMeasure_lt_top := F.surfMeasure_lt_top
  measurable_outNormal := F.measurable_outNormal.neg
  outNormal_unit := fun x hx ↦ by simpa [Pi.neg_apply, neg_sq] using F.outNormal_unit x hx

@[simp]
theorem negNormal_region {D : ℕ} (F : BoundaryFace D) : F.negNormal.region = F.region := rfl

@[simp]
theorem negNormal_surfMeasure {D : ℕ} (F : BoundaryFace D) :
    F.negNormal.surfMeasure = F.surfMeasure := rfl

@[simp]
theorem negNormal_outNormal {D : ℕ} (F : BoundaryFace D) :
    F.negNormal.outNormal = -F.outNormal := rfl

@[simp]
theorem negNormal_area {D : ℕ} (F : BoundaryFace D) : F.negNormal.area = F.area := rfl

/-- Reversing the normal negates the outward normal flux. -/
@[simp]
theorem normalFlux_negNormal {D : ℕ} (F : BoundaryFace D) (V : Fin D → (Fin D → ℝ) → ℝ) :
    F.negNormal.normalFlux V = -F.normalFlux V := by
  simp only [normalFlux_def, negNormal_region, negNormal_outNormal, negNormal_surfMeasure,
    Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, MeasureTheory.integral_neg]

private theorem abs_outNormal_le_one {D : ℕ} (F : BoundaryFace D) {x : Fin D → ℝ}
    (hx : x ∈ F.region) (d : Fin D) : |F.outNormal x d| ≤ 1 := by
  have hsq : (F.outNormal x d) ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← F.outNormal_unit x hx]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (F.outNormal x k)) (Finset.mem_univ d)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

private theorem integrable_of_continuous {D : ℕ} (F : BoundaryFace D) {g : (Fin D → ℝ) → ℝ}
    (hg : Continuous g) : Integrable g (F.surfMeasure.restrict F.region) := by
  have hfin : IsFiniteMeasure (F.surfMeasure.restrict F.region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact F.surfMeasure_lt_top⟩
  obtain ⟨C, hC⟩ := F.isBounded_region.isCompact_closure.exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem F.measurableSet_region] with x hx using hC x (subset_closure hx)

private theorem integrable_mul_outNormal_of_continuous {D : ℕ} (F : BoundaryFace D) (d : Fin D)
    {g : (Fin D → ℝ) → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ g x * F.outNormal x d) (F.surfMeasure.restrict F.region) := by
  have hfin : IsFiniteMeasure (F.surfMeasure.restrict F.region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact F.surfMeasure_lt_top⟩
  obtain ⟨C, hC⟩ := F.isBounded_region.isCompact_closure.exists_bound_of_continuousOn
    hg.continuousOn
  have hmeas : Measurable (fun x ↦ g x * F.outNormal x d) :=
    hg.measurable.mul ((measurable_pi_iff.mp F.measurable_outNormal) d)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0) ?_
  filter_upwards [ae_restrict_mem F.measurableSet_region] with x hx
  have hgx : ‖g x‖ ≤ max C 0 := (hC x (subset_closure hx)).trans (le_max_left C 0)
  have hnx : ‖F.outNormal x d‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact F.abs_outNormal_le_one hx d
  calc ‖g x * F.outNormal x d‖ = ‖g x‖ * ‖F.outNormal x d‖ := norm_mul _ _
    _ ≤ max C 0 * 1 := mul_le_mul hgx hnx (norm_nonneg _) (le_max_right C 0)
    _ = max C 0 := mul_one _

end BoundaryFace

/-- A bounded cut-cell control volume $\mathcal{V}_v \subseteq \mathbb{R}^D$ with finitely many
boundary faces satisfying the Gauss–Green divergence identity for all $C^1$ vector fields. -/
structure CutCellVolume (D : ℕ) where
  /-- Underlying measurable control-volume subset $\mathcal{V}_v \subseteq \mathbb{R}^D$. -/
  region : Set (Fin D → ℝ)
  /-- Borel measurability of `region`. -/
  measurableSet_region : MeasurableSet region
  /-- Metric boundedness of `region` in $\mathbb{R}^D$. -/
  isBounded_region : Bornology.IsBounded region
  /-- Finiteness of the $D$-dimensional Lebesgue measure of `region`. -/
  volume_lt_top : MeasureTheory.volume region < ⊤
  /-- Number of boundary faces partitioning $\partial \mathcal{V}_v$. -/
  faceCount : ℕ
  /-- Indexed family of boundary faces of $\mathcal{V}_v$. -/
  faces : Fin faceCount → BoundaryFace D
  /-- Gauss–Green divergence identity $\int_{\mathcal{V}_v} (\nabla \cdot V)\,\mathrm{d}\mathcal{V}
  = \sum_j \int_{\mathcal{A}_j} (V \cdot \boldsymbol{n})\,\mathrm{d}\mathcal{A}$ for every $C^1$
  vector field `V`. -/
  gaussGreen : ∀ V : Fin D → (Fin D → ℝ) → ℝ, (∀ d, ContDiff ℝ 1 (V d)) →
    ∫ x in region, divVec V x = ∑ j : Fin faceCount, (faces j).normalFlux V

namespace CutCellVolume

/-- $D$-dimensional Lebesgue volume $|\mathcal{V}_v|$ of a control volume `Ωv`. -/
noncomputable def vol {D : ℕ} (Ωv : CutCellVolume D) : ℝ := MeasureTheory.volume.real Ωv.region

/-- Definitional formula for `CutCellVolume.vol`. -/
theorem vol_def {D : ℕ} (Ωv : CutCellVolume D) :
    Ωv.vol = MeasureTheory.volume.real Ωv.region := rfl

/-- Volume of a control volume is nonnegative. -/
theorem vol_nonneg {D : ℕ} (Ωv : CutCellVolume D) : 0 ≤ Ωv.vol := MeasureTheory.measureReal_nonneg

/-- Volume average
$\langle \phi \rangle_v = |\mathcal{V}_v|^{-1} \int_{\mathcal{V}_v} \phi\,\mathrm{d}\mathcal{V}$. -/
noncomputable def avg {D : ℕ} (Ωv : CutCellVolume D) (φ : (Fin D → ℝ) → ℝ) : ℝ :=
  Ωv.vol⁻¹ * ∫ x in Ωv.region, φ x

/-- Definitional formula for `CutCellVolume.avg`. -/
theorem avg_def {D : ℕ} (Ωv : CutCellVolume D) (φ : (Fin D → ℝ) → ℝ) :
    Ωv.avg φ = Ωv.vol⁻¹ * ∫ x in Ωv.region, φ x := rfl

@[simp]
theorem avg_zero {D : ℕ} (Ωv : CutCellVolume D) : Ωv.avg (fun _ ↦ 0) = 0 := by simp [avg_def]

/-- Volume average of a constant $c$ over a control volume of nonzero volume equals $c$. -/
@[simp]
theorem avg_const {D : ℕ} {Ωv : CutCellVolume D} (hΩ : Ωv.vol ≠ 0) (c : ℝ) :
    Ωv.avg (fun _ ↦ c) = c := by
  rw [avg_def, MeasureTheory.setIntegral_const, smul_eq_mul, ← vol_def, ← mul_assoc,
    inv_mul_cancel₀ hΩ, one_mul]

/-- Volume fraction $\kappa_v = |\mathcal{V}_v| / h^D$ relative to grid spacing $h$. -/
noncomputable def volFraction {D : ℕ} (Ωv : CutCellVolume D) (h : ℝ) : ℝ := Ωv.vol / h ^ D

/-- Definitional formula for `CutCellVolume.volFraction`. -/
theorem volFraction_def {D : ℕ} (Ωv : CutCellVolume D) (h : ℝ) :
    Ωv.volFraction h = Ωv.vol / h ^ D := rfl

/-- Recovery of control-volume measure $|\mathcal{V}_v| = \kappa_v h^D$ when $h \ne 0$. -/
theorem vol_eq_volFraction_mul_pow {D : ℕ} (Ωv : CutCellVolume D) {h : ℝ} (hh : h ≠ 0) :
    Ωv.vol = Ωv.volFraction h * h ^ D := by
  rw [volFraction_def, div_mul_cancel₀ _ (pow_ne_zero _ hh)]

/-- Ratio identity $\kappa_v / |\mathcal{V}_v| = h^{-D}$ when $|\mathcal{V}_v| \ne 0$. -/
theorem volFraction_div_vol_eq_inv_pow {D : ℕ} {Ωv : CutCellVolume D} (hΩ : Ωv.vol ≠ 0) (h : ℝ) :
    Ωv.volFraction h / Ωv.vol = (h ^ D)⁻¹ := by
  rw [volFraction_def, div_right_comm, div_self hΩ, one_div]

/-- Any non-degenerate control volume contained in `regularCell h i` ($h > 0$) has volume fraction
$\kappa_v \in (0, 1]$. -/
theorem volFraction_mem_Ioc_of_subset_regularCell {D : ℕ} {Ωv : CutCellVolume D} {h : ℝ}
    {i : Fin D → ℤ} (hh : 0 < h) (hvol : 0 < Ωv.vol) (hsub : Ωv.region ⊆ regularCell h i) :
    Ωv.volFraction h ∈ Set.Ioc 0 1 := by
  have hpow : 0 < h ^ D := pow_pos hh D
  refine ⟨div_pos hvol hpow, (div_le_one hpow).mpr ?_⟩
  rw [← volume_real_regularCell hh.le i, vol_def]
  exact MeasureTheory.measureReal_mono hsub (isCompact_regularCell h i).measure_lt_top.ne

private theorem integrable_of_continuous {D : ℕ} (Ωv : CutCellVolume D) {g : (Fin D → ℝ) → ℝ}
    (hg : Continuous g) : Integrable g (MeasureTheory.volume.restrict Ωv.region) := by
  have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict Ωv.region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Ωv.volume_lt_top⟩
  obtain ⟨C, hC⟩ := Ωv.isBounded_region.isCompact_closure.exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem Ωv.measurableSet_region] with x hx using hC x (subset_closure hx)

/-- **Integral flux-divergence identity for the Laplacian**: for any $C^2$ potential $\phi$,
$\int_{\mathcal{V}_v} \Delta \phi\,\mathrm{d}\mathcal{V} =
\sum_j \int_{\mathcal{A}_j} (\nabla \phi \cdot \boldsymbol{n})\,\mathrm{d}\mathcal{A}$. -/
theorem integral_laplacian_eq_sum_face_flux {D : ℕ} {Ωv : CutCellVolume D}
    {φ : (Fin D → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∫ x in Ωv.region, laplacian φ x =
      ∑ j : Fin Ωv.faceCount, (Ωv.faces j).normalFlux (gradVec φ) := by
  have hgrad : ∀ d : Fin D, ContDiff ℝ 1 (gradVec φ d) := fun d ↦
    contDiff_coordPartial d hφ (by norm_num)
  simpa only [divVec_gradVec] using Ωv.gaussGreen (gradVec φ) hgrad

/-- **Cell-averaged flux-divergence identity for the Laplacian**: for any $C^2$ potential $\phi$,
$\langle \Delta \phi \rangle_v = |\mathcal{V}_v|^{-1} \sum_j
\int_{\mathcal{A}_j} (\nabla \phi \cdot \boldsymbol{n})\,\mathrm{d}\mathcal{A}$. -/
theorem avg_laplacian_eq_inv_vol_sum_face_flux {D : ℕ} {Ωv : CutCellVolume D}
    {φ : (Fin D → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Ωv.avg (laplacian φ) =
      Ωv.vol⁻¹ * ∑ j : Fin Ωv.faceCount, (Ωv.faces j).normalFlux (gradVec φ) := by
  rw [avg_def, integral_laplacian_eq_sum_face_flux hφ]

end CutCellVolume

/-! #### Concrete Family 1: Arbitrary-Dimension Regular Cartesian Cells -/

private theorem measurableEmbedding_insertNth {n : ℕ} (d : Fin (n + 1)) (c : ℝ) :
    MeasurableEmbedding (Fin.insertNth (α := fun _ ↦ ℝ) d c) := by
  refine ⟨fun y₁ y₂ h ↦ funext fun j ↦ by simpa using congr_fun h (d.succAbove j),
    (continuous_pi (d.forall_iff_succAbove.mpr
      ⟨by simpa using continuous_const, fun j ↦ by simpa using continuous_apply j⟩)).measurable,
    fun s hs ↦ ?_⟩
  have himg : (Fin.insertNth (α := fun _ ↦ ℝ) d c) '' s =
      ((fun x : Fin (n + 1) → ℝ ↦ x ∘ d.succAbove) ⁻¹' s) ∩ {x | x d = c} := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      have hcomp : (Fin.insertNth (α := fun _ ↦ ℝ) d c y) ∘ d.succAbove = y :=
        funext fun j ↦ by simp
      exact ⟨by simpa [hcomp] using hy, by simp⟩
    · rintro ⟨hx₁, hx₂⟩
      exact ⟨x ∘ d.succAbove, hx₁,
        funext (d.forall_iff_succAbove.mpr ⟨by simp [hx₂.symm], fun _ ↦ by simp⟩)⟩
  rw [himg]
  exact (hs.preimage (continuous_pi fun j ↦ continuous_apply (d.succAbove j)).measurable).inter
    (isClosed_eq (continuous_apply d) continuous_const).measurableSet

private theorem preimage_insertNth_gridUpperFace {n : ℕ} (h : ℝ) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) :
    (Fin.insertNth (α := fun _ ↦ ℝ) d (((i d : ℝ) + 1) * h)) ⁻¹' gridUpperFace h i d =
      Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove) := by
  ext y
  simp only [Set.mem_preimage, gridUpperFace_def, Set.mem_Icc, Pi.le_def, d.forall_iff_succAbove,
    Fin.insertNth_apply_same, ↓reduceIte, cellUpper_apply, le_refl, true_and,
    Fin.insertNth_apply_succAbove, Fin.succAbove_ne, add_zero, Function.comp_apply,
    cellLower_apply]

private theorem preimage_insertNth_gridLowerFace {n : ℕ} (h : ℝ) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) :
    (Fin.insertNth (α := fun _ ↦ ℝ) d ((i d : ℝ) * h)) ⁻¹' gridLowerFace h i d =
      Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove) := by
  ext y
  simp only [Set.mem_preimage, gridLowerFace_def, Set.mem_Icc, Pi.le_def, d.forall_iff_succAbove,
    Fin.insertNth_apply_same, ↓reduceIte, add_sub_cancel_right, cellLower_apply, le_refl, true_and,
    Fin.insertNth_apply_succAbove, Fin.succAbove_ne, sub_zero, Function.comp_apply,
    cellUpper_apply]

/-- Upper $+e^d$ boundary face of `regularCell h i` in $\mathbb{R}^{n+1}$ with outward normal
$+e^d$. -/
noncomputable def gridUpperBoundaryFace (n : ℕ) (h : ℝ) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) : BoundaryFace (n + 1) where
  region := gridUpperFace h i d
  surfMeasure :=
    (MeasureTheory.volume.restrict
      (Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove))).map
      (Fin.insertNth (α := fun _ ↦ ℝ) d (((i d : ℝ) + 1) * h))
  outNormal := fun _ ↦ Pi.single d 1
  measurableSet_region := measurableSet_Icc
  isBounded_region := isCompact_Icc.isBounded
  surfMeasure_lt_top := by
    have hemb := measurableEmbedding_insertNth d (((i d : ℝ) + 1) * h)
    have hmeas : MeasurableSet (gridUpperFace h i d) := measurableSet_Icc
    rw [Measure.map_apply hemb.measurable hmeas, preimage_insertNth_gridUpperFace,
      Measure.restrict_apply_self]
    exact isCompact_Icc.measure_lt_top
  measurable_outNormal := measurable_const
  outNormal_unit := fun _ _ ↦ by
    classical
    rw [Finset.sum_eq_single d]; · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp

/-- Lower $-e^d$ boundary face of `regularCell h i` in $\mathbb{R}^{n+1}$ with outward normal
$-e^d$. -/
noncomputable def gridLowerBoundaryFace (n : ℕ) (h : ℝ) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) : BoundaryFace (n + 1) where
  region := gridLowerFace h i d
  surfMeasure :=
    (MeasureTheory.volume.restrict
      (Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove))).map
      (Fin.insertNth (α := fun _ ↦ ℝ) d ((i d : ℝ) * h))
  outNormal := fun _ ↦ -Pi.single d 1
  measurableSet_region := measurableSet_Icc
  isBounded_region := isCompact_Icc.isBounded
  surfMeasure_lt_top := by
    have hemb := measurableEmbedding_insertNth d ((i d : ℝ) * h)
    have hmeas : MeasurableSet (gridLowerFace h i d) := measurableSet_Icc
    rw [Measure.map_apply hemb.measurable hmeas, preimage_insertNth_gridLowerFace,
      Measure.restrict_apply_self]
    exact isCompact_Icc.measure_lt_top
  measurable_outNormal := measurable_const
  outNormal_unit := fun _ _ ↦ by
    classical
    rw [Finset.sum_eq_single d]; · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp

/-- Area of `gridUpperBoundaryFace n h i d` equals $h^n$ for $h \ge 0$. -/
@[simp]
theorem gridUpperBoundaryFace_area {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) : (gridUpperBoundaryFace n h i d).area = h ^ n := by
  have hemb := measurableEmbedding_insertNth d (((i d : ℝ) + 1) * h)
  have hle : cellLower h i ∘ d.succAbove ≤ cellUpper h i ∘ d.succAbove :=
    fun j ↦ cellLower_le_cellUpper hh i (d.succAbove j)
  have hmeas : MeasurableSet (gridUpperFace h i d) := measurableSet_Icc
  rw [BoundaryFace.area_def, Measure.real_def, gridUpperBoundaryFace]; dsimp only
  rw [Measure.map_apply hemb.measurable hmeas, preimage_insertNth_gridUpperFace,
    Measure.restrict_apply_self, Real.volume_Icc_pi_toReal hle]
  have hdiff : ∀ j : Fin n,
      ((i (d.succAbove j) : ℝ) + 1) * h - (i (d.succAbove j) : ℝ) * h = h := fun _ ↦ by ring
  simp [hdiff]

/-- Area of `gridLowerBoundaryFace n h i d` equals $h^n$ for $h \ge 0$. -/
@[simp]
theorem gridLowerBoundaryFace_area {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) : (gridLowerBoundaryFace n h i d).area = h ^ n := by
  have hemb := measurableEmbedding_insertNth d ((i d : ℝ) * h)
  have hle : cellLower h i ∘ d.succAbove ≤ cellUpper h i ∘ d.succAbove :=
    fun j ↦ cellLower_le_cellUpper hh i (d.succAbove j)
  have hmeas : MeasurableSet (gridLowerFace h i d) := measurableSet_Icc
  rw [BoundaryFace.area_def, Measure.real_def, gridLowerBoundaryFace]; dsimp only
  rw [Measure.map_apply hemb.measurable hmeas, preimage_insertNth_gridLowerFace,
    Measure.restrict_apply_self, Real.volume_Icc_pi_toReal hle]
  have hdiff : ∀ j : Fin n,
      ((i (d.succAbove j) : ℝ) + 1) * h - (i (d.succAbove j) : ℝ) * h = h := fun _ ↦ by ring
  simp [hdiff]

/-- Area fraction of `gridUpperBoundaryFace n h i d` equals $1$ when $h > 0$. -/
@[simp]
theorem gridUpperBoundaryFace_areaFraction {n : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) : (gridUpperBoundaryFace n h i d).areaFraction h = 1 := by
  rw [BoundaryFace.areaFraction_def, gridUpperBoundaryFace_area hh.le, Nat.add_sub_cancel,
    div_self (pow_ne_zero n hh.ne')]

/-- Area fraction of `gridLowerBoundaryFace n h i d` equals $1$ when $h > 0$. -/
@[simp]
theorem gridLowerBoundaryFace_areaFraction {n : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) : (gridLowerBoundaryFace n h i d).areaFraction h = 1 := by
  rw [BoundaryFace.areaFraction_def, gridLowerBoundaryFace_area hh.le, Nat.add_sub_cancel,
    div_self (pow_ne_zero n hh.ne')]

private theorem normalFlux_gridUpperBoundaryFace {n : ℕ} (h : ℝ) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ) :
    (gridUpperBoundaryFace n h i d).normalFlux V =
      ∫ y in Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove),
        V d (d.insertNth (((i d : ℝ) + 1) * h) y) := by
  classical
  have hemb := measurableEmbedding_insertNth d (((i d : ℝ) + 1) * h)
  rw [BoundaryFace.normalFlux_def, gridUpperBoundaryFace, hemb.setIntegral_map,
    preimage_insertNth_gridUpperFace, Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [Finset.sum_eq_single d]; · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

private theorem normalFlux_gridLowerBoundaryFace {n : ℕ} (h : ℝ) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ) :
    (gridLowerBoundaryFace n h i d).normalFlux V =
      -∫ y in Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove),
        V d (d.insertNth ((i d : ℝ) * h) y) := by
  classical
  have hemb := measurableEmbedding_insertNth d ((i d : ℝ) * h)
  rw [BoundaryFace.normalFlux_def, gridLowerBoundaryFace, hemb.setIntegral_map,
    preimage_insertNth_gridLowerFace, Measure.restrict_restrict measurableSet_Icc, Set.inter_self,
    ← MeasureTheory.integral_neg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [Finset.sum_eq_single d]; · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

/-- Regular Cartesian control volume `regularCell h i` in dimension $n + 1$ ($h > 0$) with its
$2(n + 1)$ grid-aligned boundary faces and Gauss–Green identity proved from the Bochner box
divergence theorem. -/
noncomputable def regularCutCellVolume (n : ℕ) {h : ℝ} (hh : 0 < h) (i : Fin (n + 1) → ℤ) :
    CutCellVolume (n + 1) where
  region := regularCell h i
  measurableSet_region := measurableSet_regularCell h i
  isBounded_region := (isCompact_regularCell h i).isBounded
  volume_lt_top := (isCompact_regularCell h i).measure_lt_top
  faceCount := 2 * (n + 1)
  faces := fun j ↦
    let p := finProdFinEquiv.symm j
    if p.1 = 0 then gridUpperBoundaryFace n h i p.2 else gridLowerBoundaryFace n h i p.2
  gaussGreen := fun V hV ↦ by
    have hle : cellLower h i ≤ cellUpper h i := cellLower_le_cellUpper hh.le i
    have hcont : ∀ d, ContinuousOn (V d) (Set.Icc (cellLower h i) (cellUpper h i)) :=
      fun d ↦ (hV d).continuous.continuousOn
    have hderiv : ∀ x ∈ (Set.pi Set.univ fun d ↦
        Set.Ioo (cellLower h i d) (cellUpper h i d)) \ (∅ : Set (Fin (n + 1) → ℝ)),
        ∀ d, HasFDerivAt (V d) (fderiv ℝ (V d) x) x :=
      fun x _ d ↦ ((hV d).differentiable one_ne_zero x).hasFDerivAt
    have hdiv_cont : Continuous (fun x ↦ ∑ d : Fin (n + 1), fderiv ℝ (V d) x (Pi.single d 1)) :=
      continuous_finsetSum Finset.univ fun d _ ↦ continuous_coordPartial d (hV d) one_ne_zero
    have hint : IntegrableOn (fun x ↦ ∑ d : Fin (n + 1), fderiv ℝ (V d) x (Pi.single d 1))
        (Set.Icc (cellLower h i) (cellUpper h i)) := hdiv_cont.integrableOn_Icc
    have hbox := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
      (cellLower h i) (cellUpper h i) hle V (fun d x ↦ fderiv ℝ (V d) x) ∅
      Set.countable_empty hcont hderiv hint
    calc ∫ x in regularCell h i, divVec V x
        = ∑ d : Fin (n + 1),
            ((∫ y in Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove),
                V d (d.insertNth (cellUpper h i d) y)) -
              ∫ y in Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove),
                V d (d.insertNth (cellLower h i d) y)) := hbox
      _ = ∑ d : Fin (n + 1),
            ((gridUpperBoundaryFace n h i d).normalFlux V +
              (gridLowerBoundaryFace n h i d).normalFlux V) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [normalFlux_gridUpperBoundaryFace, normalFlux_gridLowerBoundaryFace, cellUpper_apply,
            cellLower_apply, sub_eq_add_neg]
      _ = ∑ p : Fin 2 × Fin (n + 1),
            (if p.1 = 0 then gridUpperBoundaryFace n h i p.2
              else gridLowerBoundaryFace n h i p.2).normalFlux V := by
          rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]; simp
      _ = ∑ j : Fin (2 * (n + 1)),
            (let p := finProdFinEquiv.symm j
              if p.1 = 0 then gridUpperBoundaryFace n h i p.2
                else gridLowerBoundaryFace n h i p.2).normalFlux V := by
          simpa using (Equiv.sum_comp finProdFinEquiv.symm fun p : Fin 2 × Fin (n + 1) ↦
            (if p.1 = 0 then gridUpperBoundaryFace n h i p.2
              else gridLowerBoundaryFace n h i p.2).normalFlux V).symm

@[simp]
theorem gridUpperBoundaryFace_region (n : ℕ) (h : ℝ) (i : Fin (n + 1) → ℤ) (d : Fin (n + 1)) :
    (gridUpperBoundaryFace n h i d).region = gridUpperFace h i d := rfl

@[simp]
theorem gridUpperBoundaryFace_outNormal (n : ℕ) (h : ℝ) (i : Fin (n + 1) → ℤ) (d : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    (gridUpperBoundaryFace n h i d).outNormal x = Pi.single d 1 := rfl

@[simp]
theorem gridLowerBoundaryFace_region (n : ℕ) (h : ℝ) (i : Fin (n + 1) → ℤ) (d : Fin (n + 1)) :
    (gridLowerBoundaryFace n h i d).region = gridLowerFace h i d := rfl

@[simp]
theorem gridLowerBoundaryFace_outNormal (n : ℕ) (h : ℝ) (i : Fin (n + 1) → ℤ) (d : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) :
    (gridLowerBoundaryFace n h i d).outNormal x = -Pi.single d 1 := rfl

/-- Surface integral over `gridUpperBoundaryFace n h i d` expressed as a Lebesgue integral over the
$n$-dimensional cross-section
$[(\boldsymbol{i}h)_{-d}, ((\boldsymbol{i}+\boldsymbol{u})h)_{-d}]$. -/
theorem setIntegral_gridUpperBoundaryFace {n : ℕ} (h : ℝ) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) (g : (Fin (n + 1) → ℝ) → ℝ) :
    ∫ x in (gridUpperBoundaryFace n h i d).region, g x
        ∂(gridUpperBoundaryFace n h i d).surfMeasure =
      ∫ y in Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove),
        g (d.insertNth (((i d : ℝ) + 1) * h) y) := by
  have hemb := measurableEmbedding_insertNth d (((i d : ℝ) + 1) * h)
  rw [gridUpperBoundaryFace, hemb.setIntegral_map, preimage_insertNth_gridUpperFace,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_self]

/-- Surface integral over `gridLowerBoundaryFace n h i d` expressed as a Lebesgue integral over the
$n$-dimensional cross-section
$[(\boldsymbol{i}h)_{-d}, ((\boldsymbol{i}+\boldsymbol{u})h)_{-d}]$. -/
theorem setIntegral_gridLowerBoundaryFace {n : ℕ} (h : ℝ) (i : Fin (n + 1) → ℤ)
    (d : Fin (n + 1)) (g : (Fin (n + 1) → ℝ) → ℝ) :
    ∫ x in (gridLowerBoundaryFace n h i d).region, g x
        ∂(gridLowerBoundaryFace n h i d).surfMeasure =
      ∫ y in Set.Icc (cellLower h i ∘ d.succAbove) (cellUpper h i ∘ d.succAbove),
        g (d.insertNth ((i d : ℝ) * h) y) := by
  have hemb := measurableEmbedding_insertNth d ((i d : ℝ) * h)
  rw [gridLowerBoundaryFace, hemb.setIntegral_map, preimage_insertNth_gridLowerFace,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_self]

/-- The lower $d$-boundary face of cell `i + e^d` is the opposite-normal counterpart of the upper
$d$-boundary face of cell `i`. -/
@[simp]
theorem gridLowerBoundaryFace_succ_eq_negNormal_gridUpperBoundaryFace (n : ℕ) (h : ℝ)
    (i : Fin (n + 1) → ℤ) (d : Fin (n + 1)) :
    gridLowerBoundaryFace n h (i + Pi.single d 1) d =
      (gridUpperBoundaryFace n h i d).negNormal := by
  classical
  ext1
  · simp
  · dsimp only [gridLowerBoundaryFace, gridUpperBoundaryFace, BoundaryFace.negNormal_surfMeasure]
    have hlow : cellLower h (i + Pi.single d 1) ∘ d.succAbove = cellLower h i ∘ d.succAbove := by
      funext j; simp [cellLower_apply, Fin.succAbove_ne]
    have hupp : cellUpper h (i + Pi.single d 1) ∘ d.succAbove = cellUpper h i ∘ d.succAbove := by
      funext j; simp [cellUpper_apply, Fin.succAbove_ne]
    have hpt : (((i + (Pi.single d 1 : Fin (n + 1) → ℤ)) d : ℝ) * h) = ((i d : ℝ) + 1) * h := by
      simp
    rw [hlow, hupp, hpt]
  · rfl

@[simp]
theorem regularCutCellVolume_region {n : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (n + 1) → ℤ) :
    (regularCutCellVolume n hh i).region = regularCell h i := rfl

@[simp]
theorem regularCutCellVolume_faceCount {n : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (n + 1) → ℤ) :
    (regularCutCellVolume n hh i).faceCount = 2 * (n + 1) := rfl

/-- Summing any quantity over the $2(n + 1)$ boundary faces of `regularCutCellVolume n hh i` splits
into upper and lower grid-aligned faces along each coordinate axis $d$. -/
theorem regularCutCellVolume_sum_faces {n : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (n + 1) → ℤ)
    (g : BoundaryFace (n + 1) → ℝ) :
    ∑ j : Fin (regularCutCellVolume n hh i).faceCount, g ((regularCutCellVolume n hh i).faces j) =
      ∑ d : Fin (n + 1),
        (g (gridUpperBoundaryFace n h i d) + g (gridLowerBoundaryFace n h i d)) := by
  change ∑ j : Fin (2 * (n + 1)),
      g (let p := finProdFinEquiv.symm j
        if p.1 = 0 then gridUpperBoundaryFace n h i p.2
          else gridLowerBoundaryFace n h i p.2) = _
  rw [show (∑ j : Fin (2 * (n + 1)),
      g (let p := finProdFinEquiv.symm j
        if p.1 = 0 then gridUpperBoundaryFace n h i p.2
          else gridLowerBoundaryFace n h i p.2)) =
    ∑ p : Fin 2 × Fin (n + 1),
      g (if p.1 = 0 then gridUpperBoundaryFace n h i p.2
        else gridLowerBoundaryFace n h i p.2) from
    Equiv.sum_comp finProdFinEquiv.symm fun p : Fin 2 × Fin (n + 1) ↦
      g (if p.1 = 0 then gridUpperBoundaryFace n h i p.2
        else gridLowerBoundaryFace n h i p.2)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  simp

/-- Volume of `regularCutCellVolume n hh i` equals $h^{n+1}$. -/
@[simp]
theorem regularCutCellVolume_vol {n : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (n + 1) → ℤ) :
    (regularCutCellVolume n hh i).vol = h ^ (n + 1) :=
  volume_real_regularCell hh.le i

/-- Volume fraction of `regularCutCellVolume n hh i` equals $1$. -/
@[simp]
theorem regularCutCellVolume_volFraction {n : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (n + 1) → ℤ) :
    (regularCutCellVolume n hh i).volFraction h = 1 := by
  rw [CutCellVolume.volFraction_def, regularCutCellVolume_vol, div_self (pow_ne_zero _ hh.ne')]

end CutCellVolumes

/-! ### 4. Multi-Index Monomials, Polynomial Interpolants, and Exact Moments -/

section PolynomialMoments

/-- Total degree $|\boldsymbol{p}| = \sum_{d=1}^D p_d$ of a multi-index. -/
def multiIndexDeg {D : ℕ} (p : Fin D → ℕ) : ℕ := ∑ d : Fin D, p d

/-- Definitional formula for `multiIndexDeg`. -/
theorem multiIndexDeg_def {D : ℕ} (p : Fin D → ℕ) : multiIndexDeg p = ∑ d : Fin D, p d := rfl

@[simp, grind =]
theorem multiIndexDeg_zero {D : ℕ} : multiIndexDeg (0 : Fin D → ℕ) = 0 := by
  simp [multiIndexDeg_def]

/-- Additivity $|\boldsymbol{p} + \boldsymbol{q}| = |\boldsymbol{p}| + |\boldsymbol{q}|$. -/
theorem multiIndexDeg_add {D : ℕ} (p q : Fin D → ℕ) :
    multiIndexDeg (p + q) = multiIndexDeg p + multiIndexDeg q := by
  simp [multiIndexDeg_def, Finset.sum_add_distrib]

@[simp]
theorem multiIndexDeg_single {D : ℕ} (d : Fin D) (k : ℕ) :
    multiIndexDeg (Pi.single d k) = k := by classical simp [multiIndexDeg_def]

/-- Multi-index monomial power $\boldsymbol{z}^{\boldsymbol{p}} = \prod_{d=1}^D z_d^{p_d}$. -/
def multiPow {D : ℕ} (z : Fin D → ℝ) (p : Fin D → ℕ) : ℝ := ∏ d : Fin D, z d ^ p d

/-- Definitional formula for `multiPow`. -/
theorem multiPow_def {D : ℕ} (z : Fin D → ℝ) (p : Fin D → ℕ) :
    multiPow z p = ∏ d : Fin D, z d ^ p d := rfl

@[simp, grind =]
theorem multiPow_zero_right {D : ℕ} (z : Fin D → ℝ) : multiPow z 0 = 1 := by simp [multiPow_def]

/-- Evaluating $\boldsymbol{0}^{\boldsymbol{p}}$ gives $1$ when $\boldsymbol{p} = 0$ and $0$
otherwise. -/
@[simp]
theorem multiPow_zero_left {D : ℕ} (p : Fin D → ℕ) :
    multiPow (0 : Fin D → ℝ) p = if p = 0 then 1 else 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [ite_eq_right hp, multiPow_def]
    have hex : ∃ d : Fin D, p d ≠ 0 := by
      by_contra hall; push Not at hall; exact hp (funext hall)
    obtain ⟨d, hd⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ d) (zero_pow hd)

/-- Exponent law $\boldsymbol{z}^{\boldsymbol{p} + \boldsymbol{q}} =
\boldsymbol{z}^{\boldsymbol{p}} \boldsymbol{z}^{\boldsymbol{q}}$. -/
theorem multiPow_add_exp {D : ℕ} (z : Fin D → ℝ) (p q : Fin D → ℕ) :
    multiPow z (p + q) = multiPow z p * multiPow z q := by
  simp only [multiPow_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Vector-sum expansion $(\boldsymbol{x} + \boldsymbol{y})^{\boldsymbol{p}} =
\prod_{d=1}^D (x_d + y_d)^{p_d}$. -/
theorem multiPow_add_vec {D : ℕ} (x y : Fin D → ℝ) (p : Fin D → ℕ) :
    multiPow (x + y) p = ∏ d : Fin D, (x d + y d) ^ p d := rfl

/-- Homogeneity
$(c\boldsymbol{z})^{\boldsymbol{p}} = c^{|\boldsymbol{p}|}\boldsymbol{z}^{\boldsymbol{p}}$. -/
theorem multiPow_smul {D : ℕ} (c : ℝ) (z : Fin D → ℝ) (p : Fin D → ℕ) :
    multiPow (c • z) p = c ^ multiIndexDeg p * multiPow z p := by
  simp only [multiPow_def, multiIndexDeg_def, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Shifted Taylor monomial $(\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}}$ centered at
$\boldsymbol{x}_0 \in \mathbb{R}^D$. -/
def shiftedMonomial {D : ℕ} (x₀ : Fin D → ℝ) (p : Fin D → ℕ) (x : Fin D → ℝ) : ℝ :=
  multiPow (x - x₀) p

/-- Definitional formula for `shiftedMonomial`. -/
theorem shiftedMonomial_def {D : ℕ} (x₀ : Fin D → ℝ) (p : Fin D → ℕ) (x : Fin D → ℝ) :
    shiftedMonomial x₀ p x = multiPow (x - x₀) p := rfl

@[simp]
theorem shiftedMonomial_zero_exp {D : ℕ} (x₀ x : Fin D → ℝ) : shiftedMonomial x₀ 0 x = 1 := by
  simp [shiftedMonomial_def]

/-- Every shifted monomial $(\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}}$ is $C^\infty$. -/
theorem contDiff_shiftedMonomial {D : ℕ} (x₀ : Fin D → ℝ) (p : Fin D → ℕ) :
    ContDiff ℝ ⊤ (shiftedMonomial x₀ p) := by
  have heq : shiftedMonomial x₀ p = fun x ↦ ∏ d : Fin D, (x d - x₀ d) ^ p d := rfl
  rw [heq]
  exact contDiff_prod fun d _ ↦
    ((contDiff_apply ℝ (fun _ : Fin D ↦ ℝ) d).sub (contDiff_const (c := x₀ d))).pow (p d)

/-- Every shifted monomial is differentiable on $\mathbb{R}^D$. -/
theorem differentiable_shiftedMonomial {D : ℕ} (x₀ : Fin D → ℝ) (p : Fin D → ℕ) :
    Differentiable ℝ (shiftedMonomial x₀ p) :=
  (contDiff_shiftedMonomial x₀ p).differentiable (by simp)

/-- Exact coordinate partial derivative
$\partial_{x_d} (\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}} =
p_d (\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p} - \boldsymbol{e}^d}$ (vanishing when
$p_d = 0$). -/
theorem coordPartial_shiftedMonomial {D : ℕ} (d : Fin D) (x₀ : Fin D → ℝ) (p : Fin D → ℕ)
    (x : Fin D → ℝ) :
    coordPartial d (shiftedMonomial x₀ p) x =
      if p d = 0 then 0
      else (p d : ℝ) * shiftedMonomial x₀ (Function.update p d (p d - 1)) x := by
  classical
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single d (1 : ℝ)) (Pi.single d 1) 0 := by
    simpa [zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single d (1 : ℝ))).const_add x
  have hpt0 : x + (0 : ℝ) • Pi.single d (1 : ℝ) = x := by simp
  have hfd : HasFDerivAt (shiftedMonomial x₀ p) (fderiv ℝ (shiftedMonomial x₀ p) x)
      (x + (0 : ℝ) • Pi.single d 1) := by
    rw [hpt0]; exact (differentiable_shiftedMonomial x₀ p x).hasFDerivAt
  have hcomp : HasDerivAt (shiftedMonomial x₀ p ∘ fun t : ℝ ↦ x + t • Pi.single d 1)
      (coordPartial d (shiftedMonomial x₀ p) x) 0 := hfd.comp_hasDerivAt 0 hline
  set C : ℝ := ∏ k ∈ Finset.univ.erase d, (x k - x₀ k) ^ p k
  have hfun : (shiftedMonomial x₀ p ∘ fun t : ℝ ↦ x + t • Pi.single d 1) =
      fun t : ℝ ↦ (x d - x₀ d + t) ^ p d * C := by
    funext t; change shiftedMonomial x₀ p (x + t • Pi.single d 1) = _
    rw [shiftedMonomial_def, multiPow_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
    congr 1; · simp [add_sub_right_comm]
    · exact Finset.prod_congr rfl fun k hk ↦ by
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hfun] at hcomp
  by_cases hpd : p d = 0
  · rw [ite_eq_left hpd]
    refine hcomp.unique ?_
    simp only [hpd, pow_zero, one_mul]; exact hasDerivAt_const 0 C
  · rw [ite_eq_right hpd]
    have hpow : HasDerivAt (fun t : ℝ ↦ (x d - x₀ d + t) ^ p d * C)
        ((p d : ℝ) * (x d - x₀ d) ^ (p d - 1) * C) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x d - x₀ d + t) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x d - x₀ d)
      simpa [add_zero, mul_one] using (h1.pow (p d)).mul_const C
    rw [hcomp.unique hpow, mul_assoc]; congr 1
    rw [shiftedMonomial_def, multiPow_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d), Function.update_self]
    congr 1; refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Pi.sub_apply]

/-- Finite set of multi-indices $\boldsymbol{p} : \mathrm{Fin}\,D \to \mathbb{N}$ of total degree
$|\boldsymbol{p}| < P$. -/
def multiIndexLtFinset (D P : ℕ) : Finset (Fin D → ℕ) :=
  {p ∈ Fintype.piFinset (fun _ : Fin D ↦ Finset.range P) | multiIndexDeg p < P}

/-- Definitional formula for `multiIndexLtFinset`. -/
theorem multiIndexLtFinset_def (D P : ℕ) :
    multiIndexLtFinset D P =
      {p ∈ Fintype.piFinset (fun _ : Fin D ↦ Finset.range P) | multiIndexDeg p < P} := rfl

@[simp, grind =]
theorem mem_multiIndexLtFinset_iff {D P : ℕ} {p : Fin D → ℕ} :
    p ∈ multiIndexLtFinset D P ↔ multiIndexDeg p < P := by
  rw [multiIndexLtFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun d ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hd : p d ≤ multiIndexDeg p :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ d)
  omega

/-- Type of multi-indices $\boldsymbol{p} : \mathrm{Fin}\,D \to \mathbb{N}$ of strict degree bound
$|\boldsymbol{p}| < P$. -/
abbrev MultiIndexLt (D P : ℕ) : Type := {p : Fin D → ℕ // multiIndexDeg p < P}

/-- Computable `Fintype` instance on `MultiIndexLt D P` backed by `multiIndexLtFinset D P`. -/
instance instFintypeMultiIndexLt (D P : ℕ) : Fintype (MultiIndexLt D P) :=
  Fintype.ofFinset (p := {p : Fin D → ℕ | multiIndexDeg p < P}) (multiIndexLtFinset D P)
    fun _ ↦ mem_multiIndexLtFinset_iff

/-- `MultiIndexLt D 0` has cardinality $0$. -/
@[simp]
theorem card_multiIndexLt_zero (D : ℕ) : Fintype.card (MultiIndexLt D 0) = 0 := by
  rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, hp⟩ ↦ Nat.not_lt_zero _ hp⟩

/-- Exact stars-and-bars count $|\{\boldsymbol{p} \in \mathbb{N}^D : |\boldsymbol{p}| < Q + 1\}| =
\binom{Q + D}{D}$. -/
theorem card_multiIndexLt_succ (D Q : ℕ) :
    Fintype.card (MultiIndexLt D (Q + 1)) = (Q + D).choose D := by
  let e : MultiIndexLt D (Q + 1) ≃ MvPolynomial.PrincipalLattice D Q :=
    { toFun := fun p ↦ ⟨p.1, Nat.lt_succ_iff.mp p.2⟩
      invFun := fun p ↦ ⟨p.1, Nat.lt_succ_iff.mpr p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, MvPolynomial.card_principalLattice, add_comm D Q, Nat.choose_symm_add]

/-- Multivariate polynomial interpolant
$\psi(\boldsymbol{x}) = \sum_{|\boldsymbol{p}| < P} c_{\boldsymbol{p}}
(\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}}$. -/
def polyInterp {D P : ℕ} (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) (x : Fin D → ℝ) : ℝ :=
  ∑ p : MultiIndexLt D P, c p * shiftedMonomial x₀ p.1 x

/-- Definitional formula for `polyInterp`. -/
theorem polyInterp_def {D P : ℕ} (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) (x : Fin D → ℝ) :
    polyInterp x₀ c x = ∑ p : MultiIndexLt D P, c p * shiftedMonomial x₀ p.1 x := rfl

@[simp]
theorem polyInterp_zero {D P : ℕ} (x₀ : Fin D → ℝ) (x : Fin D → ℝ) :
    polyInterp x₀ (0 : MultiIndexLt D P → ℝ) x = 0 := by simp [polyInterp_def]

/-- Linearity of `polyInterp` in the coefficient vector (addition). -/
theorem polyInterp_add {D P : ℕ} (x₀ : Fin D → ℝ) (c₁ c₂ : MultiIndexLt D P → ℝ)
    (x : Fin D → ℝ) :
    polyInterp x₀ (c₁ + c₂) x = polyInterp x₀ c₁ x + polyInterp x₀ c₂ x := by
  simp only [polyInterp_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linearity of `polyInterp` in the coefficient vector (scalar multiplication). -/
theorem polyInterp_smul {D P : ℕ} (x₀ : Fin D → ℝ) (a : ℝ) (c : MultiIndexLt D P → ℝ)
    (x : Fin D → ℝ) :
    polyInterp x₀ (a • c) x = a * polyInterp x₀ c x := by
  simp only [polyInterp_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Every polynomial interpolant `polyInterp x₀ c` is $C^\infty$. -/
theorem contDiff_polyInterp {D P : ℕ} (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) :
    ContDiff ℝ ⊤ (polyInterp x₀ c) := by
  have heq : polyInterp x₀ c = fun x ↦ ∑ p : MultiIndexLt D P, c p * shiftedMonomial x₀ p.1 x :=
    rfl
  rw [heq]; exact ContDiff.sum fun p _ ↦ contDiff_const.mul (contDiff_shiftedMonomial x₀ p.1)

/-- Coordinate partial derivative of a polynomial interpolant expands term-by-term. -/
theorem coordPartial_polyInterp {D P : ℕ} (d : Fin D) (x₀ : Fin D → ℝ)
    (c : MultiIndexLt D P → ℝ) (x : Fin D → ℝ) :
    coordPartial d (polyInterp x₀ c) x =
      ∑ p : MultiIndexLt D P, c p * coordPartial d (shiftedMonomial x₀ p.1) x := by
  rw [show polyInterp x₀ c = fun y ↦ ∑ p : MultiIndexLt D P, c p * shiftedMonomial x₀ p.1 y
    from rfl,
    coordPartial_finset_sum d Finset.univ
      (fun p _ ↦ (differentiable_shiftedMonomial x₀ p.1 x).const_mul (c p))]
  exact Finset.sum_congr rfl fun p _ ↦
    coordPartial_smul d (c p) (differentiable_shiftedMonomial x₀ p.1 x)

/-- Exact volume moment $m^{\boldsymbol{p}}_v(\boldsymbol{x}_0) =
\int_{\mathcal{V}_v} (\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}}\,
\mathrm{d}\mathcal{V}$. -/
noncomputable def volMoment {D : ℕ} (Ωv : CutCellVolume D) (p : Fin D → ℕ) (x₀ : Fin D → ℝ) : ℝ :=
  ∫ x in Ωv.region, shiftedMonomial x₀ p x

/-- Definitional formula for `volMoment`. -/
theorem volMoment_def {D : ℕ} (Ωv : CutCellVolume D) (p : Fin D → ℕ) (x₀ : Fin D → ℝ) :
    volMoment Ωv p x₀ = ∫ x in Ωv.region, shiftedMonomial x₀ p x := rfl

/-- Zeroth volume moment identity $m^{\boldsymbol{0}}_v(\boldsymbol{x}_0) = |\mathcal{V}_v|$. -/
@[simp]
theorem volMoment_zero {D : ℕ} (Ωv : CutCellVolume D) (x₀ : Fin D → ℝ) :
    volMoment Ωv 0 x₀ = Ωv.vol := by simp [volMoment_def, CutCellVolume.vol_def]

/-- Exact face moment $m^{\boldsymbol{p}}_f(\boldsymbol{x}_0) =
\int_{\mathcal{A}_f} (\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}}\,
\mathrm{d}\mathcal{A}$. -/
noncomputable def faceMoment {D : ℕ} (F : BoundaryFace D) (p : Fin D → ℕ) (x₀ : Fin D → ℝ) : ℝ :=
  ∫ x in F.region, shiftedMonomial x₀ p x ∂F.surfMeasure

/-- Definitional formula for `faceMoment`. -/
theorem faceMoment_def {D : ℕ} (F : BoundaryFace D) (p : Fin D → ℕ) (x₀ : Fin D → ℝ) :
    faceMoment F p x₀ = ∫ x in F.region, shiftedMonomial x₀ p x ∂F.surfMeasure := rfl

/-- Zeroth face moment identity $m^{\boldsymbol{0}}_f(\boldsymbol{x}_0) = |\mathcal{A}_f|$. -/
@[simp]
theorem faceMoment_zero {D : ℕ} (F : BoundaryFace D) (x₀ : Fin D → ℝ) :
    faceMoment F 0 x₀ = F.area := by simp [faceMoment_def, BoundaryFace.area_def]

/-- Exact normal-weighted face moment $m^{\boldsymbol{p}}_{d, f}(\boldsymbol{x}_0) =
\int_{\mathcal{A}_f} (\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}}
n_d(\boldsymbol{x})\,\mathrm{d}\mathcal{A}$. -/
noncomputable def normalFaceMoment {D : ℕ} (F : BoundaryFace D) (d : Fin D) (p : Fin D → ℕ)
    (x₀ : Fin D → ℝ) : ℝ :=
  ∫ x in F.region, shiftedMonomial x₀ p x * F.outNormal x d ∂F.surfMeasure

/-- Definitional formula for `normalFaceMoment`. -/
theorem normalFaceMoment_def {D : ℕ} (F : BoundaryFace D) (d : Fin D) (p : Fin D → ℕ)
    (x₀ : Fin D → ℝ) :
    normalFaceMoment F d p x₀ =
      ∫ x in F.region, shiftedMonomial x₀ p x * F.outNormal x d ∂F.surfMeasure := rfl

/-- Reversing the face normal negates `normalFaceMoment`. -/
@[simp]
theorem normalFaceMoment_negNormal {D : ℕ} (F : BoundaryFace D) (d : Fin D) (p : Fin D → ℕ)
    (x₀ : Fin D → ℝ) :
    normalFaceMoment F.negNormal d p x₀ = -normalFaceMoment F d p x₀ := by
  simp [normalFaceMoment_def, MeasureTheory.integral_neg]

/-- Monomial normal-flux vector $F_{\boldsymbol{p}} =
\int_{\mathcal{A}_f} \nabla(\boldsymbol{x} - \boldsymbol{x}_0)^{\boldsymbol{p}} \cdot
\boldsymbol{n}\,\mathrm{d}\mathcal{A}$ indexed by $\boldsymbol{p} : \mathrm{MultiIndexLt}\,D\,P$. -/
noncomputable def fluxMomentVec {D P : ℕ} (F : BoundaryFace D) (x₀ : Fin D → ℝ) :
    MultiIndexLt D P → ℝ :=
  fun p ↦ F.normalFlux (gradVec (shiftedMonomial x₀ p.1))

/-- Definitional formula for `fluxMomentVec`. -/
theorem fluxMomentVec_def {D P : ℕ} (F : BoundaryFace D) (x₀ : Fin D → ℝ) :
    (fluxMomentVec F x₀ : MultiIndexLt D P → ℝ) =
      fun (p : MultiIndexLt D P) ↦ F.normalFlux (gradVec (shiftedMonomial x₀ p.1)) := rfl

/-- Explicit expansion of $F_{\boldsymbol{p}}$ in terms of normal-weighted face moments
$m^{\boldsymbol{p} - \boldsymbol{e}^d}_{d, f}(\boldsymbol{x}_0)$. -/
theorem fluxMomentVec_apply {D P : ℕ} (F : BoundaryFace D) (x₀ : Fin D → ℝ)
    (p : MultiIndexLt D P) :
    fluxMomentVec F x₀ p =
      ∑ d : Fin D, if p.1 d = 0 then 0
        else (p.1 d : ℝ) * normalFaceMoment F d (Function.update p.1 d (p.1 d - 1)) x₀ := by
  change F.normalFlux (gradVec (shiftedMonomial x₀ p.1)) = _
  rw [BoundaryFace.normalFlux_def]
  have hint : ∀ d ∈ (Finset.univ : Finset (Fin D)),
      Integrable (fun x ↦ gradVec (shiftedMonomial x₀ p.1) d x * F.outNormal x d)
        (F.surfMeasure.restrict F.region) := fun d _ ↦
    F.integrable_mul_outNormal_of_continuous d
      (continuous_coordPartial d (contDiff_shiftedMonomial x₀ p.1) (by simp))
  rw [MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hpd : p.1 d = 0
  · rw [ite_eq_left hpd]; simp [coordPartial_shiftedMonomial, hpd]
  · rw [ite_eq_right hpd, normalFaceMoment_def, ← MeasureTheory.integral_const_mul]
    congr 1; funext x; simp [gradVec_apply, coordPartial_shiftedMonomial, hpd, mul_assoc]

/-- Reversing the face normal negates the entire flux moment vector $F_{\boldsymbol{p}}$. -/
@[simp]
theorem fluxMomentVec_negNormal {D P : ℕ} (F : BoundaryFace D) (x₀ : Fin D → ℝ) :
    (fluxMomentVec F.negNormal x₀ : MultiIndexLt D P → ℝ) = -fluxMomentVec F x₀ := by
  funext p; simp [fluxMomentVec_def]

/-- Volume average of a polynomial interpolant $\psi$ in terms of exact volume moments. -/
theorem avg_polyInterp {D P : ℕ} (Ωv : CutCellVolume D) (x₀ : Fin D → ℝ)
    (c : MultiIndexLt D P → ℝ) :
    Ωv.avg (polyInterp x₀ c) =
      Ωv.vol⁻¹ * ∑ p : MultiIndexLt D P, c p * volMoment Ωv p.1 x₀ := by
  rw [CutCellVolume.avg_def]; congr 1
  have hint : ∀ p ∈ (Finset.univ : Finset (MultiIndexLt D P)),
      Integrable (fun x ↦ c p * shiftedMonomial x₀ p.1 x)
        (MeasureTheory.volume.restrict Ωv.region) := fun p _ ↦
    Ωv.integrable_of_continuous
      (continuous_const.mul (contDiff_shiftedMonomial x₀ p.1).continuous)
  rw [show polyInterp x₀ c = fun x ↦ ∑ p : MultiIndexLt D P, c p * shiftedMonomial x₀ p.1 x
    from rfl, MeasureTheory.integral_finsetSum Finset.univ hint]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [MeasureTheory.integral_const_mul, volMoment_def]

/-- Face average of a polynomial interpolant $\psi$ in terms of exact face moments. -/
theorem faceAvg_polyInterp {D P : ℕ} (F : BoundaryFace D) (x₀ : Fin D → ℝ)
    (c : MultiIndexLt D P → ℝ) :
    F.avg (polyInterp x₀ c) =
      F.area⁻¹ * ∑ p : MultiIndexLt D P, c p * faceMoment F p.1 x₀ := by
  rw [BoundaryFace.avg_def]; congr 1
  have hint : ∀ p ∈ (Finset.univ : Finset (MultiIndexLt D P)),
      Integrable (fun x ↦ c p * shiftedMonomial x₀ p.1 x)
        (F.surfMeasure.restrict F.region) := fun p _ ↦
    F.integrable_of_continuous
      (continuous_const.mul (contDiff_shiftedMonomial x₀ p.1).continuous)
  rw [show polyInterp x₀ c = fun x ↦ ∑ p : MultiIndexLt D P, c p * shiftedMonomial x₀ p.1 x
    from rfl, MeasureTheory.integral_finsetSum Finset.univ hint]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [MeasureTheory.integral_const_mul, faceMoment_def]

/-- Outward normal flux of $\nabla \psi$ through a face `F` equals
$\sum_{|\boldsymbol{p}| < P} c_{\boldsymbol{p}} F_{\boldsymbol{p}}$. -/
theorem normalFlux_gradVec_polyInterp {D P : ℕ} (F : BoundaryFace D) (x₀ : Fin D → ℝ)
    (c : MultiIndexLt D P → ℝ) :
    F.normalFlux (gradVec (polyInterp x₀ c)) =
      ∑ p : MultiIndexLt D P, c p * fluxMomentVec F x₀ p := by
  have hpt : (fun x ↦ ∑ d : Fin D, gradVec (polyInterp x₀ c) d x * F.outNormal x d) =
      fun x ↦ ∑ p : MultiIndexLt D P,
        c p * (∑ d : Fin D, gradVec (shiftedMonomial x₀ p.1) d x * F.outNormal x d) := by
    funext x
    simp_rw [gradVec_apply, coordPartial_polyInterp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hint : ∀ p ∈ (Finset.univ : Finset (MultiIndexLt D P)),
      Integrable
        (fun x ↦ c p * (∑ d : Fin D, gradVec (shiftedMonomial x₀ p.1) d x * F.outNormal x d))
        (F.surfMeasure.restrict F.region) := fun p _ ↦
    (integrable_finsetSum Finset.univ fun d _ ↦
      F.integrable_mul_outNormal_of_continuous d
        (continuous_coordPartial d (contDiff_shiftedMonomial x₀ p.1) (by simp))).const_mul (c p)
  rw [BoundaryFace.normalFlux_def, hpt, MeasureTheory.integral_finsetSum Finset.univ hint]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [MeasureTheory.integral_const_mul]; rfl

end PolynomialMoments

end Papers.arxiv_1411_4283
