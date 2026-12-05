module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Devendran, D. T. Graves, H. Johansen, "A
   higher-order finite-volume discretization method for Poisson's equation in cut cell
   geometries", arXiv:1411.4283v1, https://arxiv.org/abs/1411.4283. Public domain dedication under
   CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_1411_4283.Defs

/-!
# Moment Linear Systems, Weighted Least-Squares Flux Stencils, and Discrete Conservation

This module formalizes the moment linear system $A c = \Phi$, the weighted least-squares
interpolant $c = (WA)^\dagger W \Phi$, the distance-weighted minimum-norm flux stencil
$s = W (A^T W)^\dagger F$, adjoint duality $s \cdot \Phi = F \cdot c$, exact polynomial flux
reproduction, unique $\|W^{-1} s\|_2$-norm minimization over $\{s' \mid A^T s' = F\}$, grid-based
path radii and distance-decaying diagonal weights $W$, and exact discrete flux-divergence
conservation for the higher-order cut-cell Poisson method of Devendran, Graves, and Johansen
(`arXiv:1411.4283v1`).

## Main declarations

* **Moment linear system $A c = \Phi$**:
  `Papers.«arxiv-1411.4283».volMomentRow`,
  `volMomentRow_dotProduct_eq_avg_polyInterp`,
  `dirMomentRow`, `dirMomentRow_dotProduct_eq_faceAvg_polyInterp`,
  `neuMomentRow`, `neuMomentRow_eq_inv_area_mul_fluxMomentVec`,
  `neuMomentRow_dotProduct_eq_inv_area_normalFlux_polyInterp`,
  `neuMomentRow_dotProduct_eq_faceAvg_normalFlux_polyInterp`,
  `momentMatrix`, `momentRhsVec`, `exactPotentialRhsVec`,
  `momentMatrix_mulVec_eq_exactPotentialRhsVec_polyInterp`.
* **Weighted least squares & flux stencils**:
  `Papers.«arxiv-1411.4283».weightedLeastSquaresCoeff`,
  `isLeastSquaresSol_weightedLeastSquaresCoeff`,
  `weightedLeastSquaresCoeff_mulVec_eq_self`,
  `fluxStencil`, `fluxStencil_zero`, `fluxStencil_add`, `fluxStencil_neg`, `fluxStencil_smul`,
  `fluxStencil_fluxMomentVec_negNormal`, `fluxStencil_dotProduct_eq`,
  `transpose_mulVec_fluxStencil_of_mem_range`, `transpose_mulVec_fluxStencil`,
  `fluxStencil_dotProduct_exactPotentialRhsVec_polyInterp`,
  `norm_inv_mulVec_sq_eq_fluxStencil_add_sub`,
  `norm_inv_mulVec_fluxStencil_le`,
  `eq_fluxStencil_iff_norm_inv_mulVec_eq`,
  `fluxStencil_one`, `norm_fluxStencil_one_le`, `eq_fluxStencil_one_iff_norm_eq`.
* **Neighbors, path radii, and distance-decaying weights**:
  `Papers.«arxiv-1411.4283».gridManhattanDist`, `withinPathRadius`,
  `secondOrderPathRadius`, `fourthOrderPathRadius`,
  `cutCellWeightScalar`, `continuous_cutCellWeightScalar`,
  `cutCellWeightScalar_pos`, `cutCellWeightScalar_le_one`, `antitone_cutCellWeightScalar`,
  `stencilWeightEntry`, `stencilWeightEntry_gridUpperFaceCenter_cellCenter`,
  `stencilWeightEntry_gridUpperFaceCenter_cellCenter_add_single`,
  `stencilWeightMatrix`, `stencilWeightMatrix_isSymm`,
  `stencilWeightMatrix_posDef`, `stencilWeightMatrix_isUnit`.
* **Discrete flux-divergence conservation**:
  `Papers.«arxiv-1411.4283».discreteVolLaplacian`,
  `discreteKappaLaplacian`, `volFraction_mul_discreteVolLaplacian`,
  `sum_involution_flux_eq_zero`, `sum_discreteVolLaplacian_eq_boundary_flux`.

## Source correspondence

* `method.tex`, Section 2:
  * Subsection 2.2.1 (lines 130–222, Eqs. (2.6)–(2.10)):
    `volMomentRow`, `volMomentRow_dotProduct_eq_avg_polyInterp`,
    `dirMomentRow`, `dirMomentRow_dotProduct_eq_faceAvg_polyInterp`,
    `neuMomentRow`, `neuMomentRow_eq_inv_area_mul_fluxMomentVec`,
    `neuMomentRow_dotProduct_eq_inv_area_normalFlux_polyInterp`,
    `neuMomentRow_dotProduct_eq_faceAvg_normalFlux_polyInterp`,
    `momentMatrix`, `momentRhsVec`, `exactPotentialRhsVec`,
    `momentMatrix_mulVec_eq_exactPotentialRhsVec_polyInterp`.
  * Subsection 2.2.1 (lines 223–260, Eqs. (2.11)–(2.12)):
    `weightedLeastSquaresCoeff`, `isLeastSquaresSol_weightedLeastSquaresCoeff`,
    `weightedLeastSquaresCoeff_mulVec_eq_self`, `fluxStencil`,
    `fluxStencil_dotProduct_eq`, `transpose_mulVec_fluxStencil_of_mem_range`,
    `transpose_mulVec_fluxStencil`,
    `fluxStencil_dotProduct_exactPotentialRhsVec_polyInterp`,
    `norm_inv_mulVec_sq_eq_fluxStencil_add_sub`, `norm_inv_mulVec_fluxStencil_le`,
    `eq_fluxStencil_iff_norm_inv_mulVec_eq`, `fluxStencil_one`,
    `norm_fluxStencil_one_le`, `eq_fluxStencil_one_iff_norm_eq`.
  * Subsection 2.4 (lines 330–368):
    `gridManhattanDist`, `withinPathRadius`, `secondOrderPathRadius`, `fourthOrderPathRadius`,
    `cutCellWeightScalar`, `continuous_cutCellWeightScalar`, `cutCellWeightScalar_pos`,
    `cutCellWeightScalar_le_one`, `antitone_cutCellWeightScalar`,
    `stencilWeightEntry`, `stencilWeightMatrix`,
    `stencilWeightMatrix_isSymm`, `stencilWeightMatrix_posDef`,
    `stencilWeightMatrix_isUnit`.
* `introduction.tex` (lines 34–37) and `method.tex` (lines 6, 52,
  117): `discreteVolLaplacian`, `discreteKappaLaplacian`,
  `volFraction_mul_discreteVolLaplacian`, `sum_involution_flux_eq_zero`,
  `sum_discreteVolLaplacian_eq_boundary_flux`.

## Formalization notes

See `Papers/arxiv-1411.4283/README.md` (`## Formalization Notes`) for details on the minor
notation repairs in `method.tex` line 162 (Eq. (2.8), coordinatewise guard `p.1 d = 0` in
`neuMomentRow`) and line 238 (missing normal-derivative integrand in the LHS equated to $F^T c$)
of `arXiv:1411.4283v1`.
-/

@[expose] public section

open scoped BigOperators Matrix Interval

namespace Papers.arxiv_1411_4283

/-! ### 1. Moment Linear System $A c = \Phi$ -/

section MomentLinearSystem

/-- Volume moment row $A_{v, \boldsymbol{p}} = m^{\boldsymbol{p}}_v(\boldsymbol{x}_0) /
m^{\boldsymbol{0}}_v(\boldsymbol{x}_0)$ of the interpolant linear system. -/
noncomputable def volMomentRow {D P : ℕ} (Ωv : CutCellVolume D) (x₀ : Fin D → ℝ) :
    MultiIndexLt D P → ℝ :=
  fun p ↦ volMoment Ωv p.1 x₀ / volMoment Ωv 0 x₀

/-- Definitional formula for `volMomentRow`. -/
theorem volMomentRow_def {D P : ℕ} (Ωv : CutCellVolume D) (x₀ : Fin D → ℝ) :
    (volMomentRow Ωv x₀ : MultiIndexLt D P → ℝ) =
      fun p ↦ volMoment Ωv p.1 x₀ / volMoment Ωv 0 x₀ := rfl

@[simp]
theorem volMomentRow_apply {D P : ℕ} (Ωv : CutCellVolume D) (x₀ : Fin D → ℝ)
    (p : MultiIndexLt D P) :
    volMomentRow Ωv x₀ p = volMoment Ωv p.1 x₀ / volMoment Ωv 0 x₀ := rfl

/-- Volume moment equation: when $|\mathcal{V}_v| \ne 0$, the dot product of `volMomentRow` with
coefficient vector `c` equals the volume average $\langle \psi \rangle_v$ of `polyInterp x₀ c`. -/
theorem volMomentRow_dotProduct_eq_avg_polyInterp {D P : ℕ} {Ωv : CutCellVolume D}
    (_hΩ : Ωv.vol ≠ 0) (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) :
    volMomentRow Ωv x₀ ⬝ᵥ c = Ωv.avg (polyInterp x₀ c) := by
  rw [dotProduct, avg_polyInterp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [volMomentRow_apply, volMoment_zero, div_eq_inv_mul]
  ring

/-- Dirichlet boundary face moment row $b_{f_b, \boldsymbol{p}} =
m^{\boldsymbol{p}}_{f_b}(\boldsymbol{x}_0) / m^{\boldsymbol{0}}_{f_b}(\boldsymbol{x}_0)$. -/
noncomputable def dirMomentRow {D P : ℕ} (fb : BoundaryFace D) (x₀ : Fin D → ℝ) :
    MultiIndexLt D P → ℝ :=
  fun p ↦ faceMoment fb p.1 x₀ / faceMoment fb 0 x₀

/-- Definitional formula for `dirMomentRow`. -/
theorem dirMomentRow_def {D P : ℕ} (fb : BoundaryFace D) (x₀ : Fin D → ℝ) :
    (dirMomentRow fb x₀ : MultiIndexLt D P → ℝ) =
      fun p ↦ faceMoment fb p.1 x₀ / faceMoment fb 0 x₀ := rfl

@[simp]
theorem dirMomentRow_apply {D P : ℕ} (fb : BoundaryFace D) (x₀ : Fin D → ℝ)
    (p : MultiIndexLt D P) :
    dirMomentRow fb x₀ p = faceMoment fb p.1 x₀ / faceMoment fb 0 x₀ := rfl

/-- Dirichlet boundary moment equation: when $|\mathcal{A}_{f_b}| \ne 0$, the dot product of
`dirMomentRow` with `c` equals the face average $\langle \psi \rangle_{f_b}$ of
`polyInterp x₀ c`. -/
theorem dirMomentRow_dotProduct_eq_faceAvg_polyInterp {D P : ℕ} {fb : BoundaryFace D}
    (_hfb : fb.area ≠ 0) (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) :
    dirMomentRow fb x₀ ⬝ᵥ c = fb.avg (polyInterp x₀ c) := by
  rw [dotProduct, faceAvg_polyInterp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [dirMomentRow_apply, faceMoment_zero, div_eq_inv_mul]
  ring

/-- Neumann boundary face moment row
$b_{f_b, \boldsymbol{p}} = (m^{\boldsymbol{0}}_{f_b}(\boldsymbol{x}_0))^{-1} \sum_{d=1}^D
p_d\, m^{\boldsymbol{p} - \boldsymbol{e}^d}_{d, f_b}(\boldsymbol{x}_0)$ (with zero term when
$p_d = 0$). -/
noncomputable def neuMomentRow {D P : ℕ} (fb : BoundaryFace D) (x₀ : Fin D → ℝ) :
    MultiIndexLt D P → ℝ :=
  fun p ↦ (faceMoment fb 0 x₀)⁻¹ * ∑ d : Fin D,
    if p.1 d = 0 then 0
    else (p.1 d : ℝ) * normalFaceMoment fb d (Function.update p.1 d (p.1 d - 1)) x₀

/-- Definitional formula for `neuMomentRow`. -/
theorem neuMomentRow_def {D P : ℕ} (fb : BoundaryFace D) (x₀ : Fin D → ℝ) :
    (neuMomentRow fb x₀ : MultiIndexLt D P → ℝ) =
      fun p ↦ (faceMoment fb 0 x₀)⁻¹ * ∑ d : Fin D,
        if p.1 d = 0 then 0
        else (p.1 d : ℝ) * normalFaceMoment fb d (Function.update p.1 d (p.1 d - 1)) x₀ := rfl

@[simp]
theorem neuMomentRow_apply {D P : ℕ} (fb : BoundaryFace D) (x₀ : Fin D → ℝ)
    (p : MultiIndexLt D P) :
    neuMomentRow fb x₀ p = (faceMoment fb 0 x₀)⁻¹ * ∑ d : Fin D,
      if p.1 d = 0 then 0
      else (p.1 d : ℝ) * normalFaceMoment fb d (Function.update p.1 d (p.1 d - 1)) x₀ := rfl

/-- Relationship between the Neumann boundary row `neuMomentRow` and the monomial normal-flux
moment vector `fluxMomentVec`: `neuMomentRow fb x₀ p = fb.area⁻¹ * fluxMomentVec fb x₀ p`. -/
theorem neuMomentRow_eq_inv_area_mul_fluxMomentVec {D P : ℕ} (fb : BoundaryFace D)
    (x₀ : Fin D → ℝ) (p : MultiIndexLt D P) :
    neuMomentRow fb x₀ p = fb.area⁻¹ * fluxMomentVec fb x₀ p := by
  rw [neuMomentRow_apply, faceMoment_zero, fluxMomentVec_apply]

/-- Neumann boundary moment equation: `neuMomentRow fb x₀ ⬝ᵥ c` equals the normalized normal flux
$|\mathcal{A}_{f_b}|^{-1} \int_{\mathcal{A}_{f_b}}
\nabla \psi \cdot \boldsymbol{n}\,\mathrm{d}\mathcal{A}$
of `polyInterp x₀ c`. -/
theorem neuMomentRow_dotProduct_eq_inv_area_normalFlux_polyInterp {D P : ℕ}
    (fb : BoundaryFace D) (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) :
    neuMomentRow fb x₀ ⬝ᵥ c = fb.area⁻¹ * fb.normalFlux (gradVec (polyInterp x₀ c)) := by
  rw [dotProduct, normalFlux_gradVec_polyInterp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [neuMomentRow_eq_inv_area_mul_fluxMomentVec]
  ring

/-- When $|\mathcal{A}_{f_b}| \ne 0$, `neuMomentRow fb x₀ ⬝ᵥ c` equals the face average
$\langle \nabla \psi \cdot \boldsymbol{n} \rangle_{f_b}$ of the polynomial normal derivative. -/
theorem neuMomentRow_dotProduct_eq_faceAvg_normalFlux_polyInterp {D P : ℕ} {fb : BoundaryFace D}
    (_hfb : fb.area ≠ 0) (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) :
    neuMomentRow fb x₀ ⬝ᵥ c =
      fb.avg (fun x ↦ ∑ d : Fin D, gradVec (polyInterp x₀ c) d x * fb.outNormal x d) := by
  rw [neuMomentRow_dotProduct_eq_inv_area_normalFlux_polyInterp,
    BoundaryFace.avg_def, BoundaryFace.normalFlux_def]

/-- Combined moment matrix $A$ indexed by volume rows `ιVol`, Dirichlet boundary face rows `ιDir`,
and Neumann boundary face rows `ιNeu` on the left, and `MultiIndexLt D P` on the right. -/
noncomputable def momentMatrix {D P : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (x₀ : Fin D → ℝ) :
    Matrix (ιVol ⊕ ιDir ⊕ ιNeu) (MultiIndexLt D P) ℝ :=
  Matrix.of (Sum.elim (fun v ↦ volMomentRow (vols v) x₀)
    (Sum.elim (fun fd ↦ dirMomentRow (dirFaces fd) x₀) (fun fn ↦ neuMomentRow (neuFaces fn) x₀)))

/-- Definitional formula for `momentMatrix`. -/
theorem momentMatrix_def {D P : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (x₀ : Fin D → ℝ) :
    (momentMatrix vols dirFaces neuFaces x₀ :
        Matrix (ιVol ⊕ ιDir ⊕ ιNeu) (MultiIndexLt D P) ℝ) =
      Matrix.of (Sum.elim (fun v ↦ volMomentRow (vols v) x₀)
        (Sum.elim (fun fd ↦ dirMomentRow (dirFaces fd) x₀)
          (fun fn ↦ neuMomentRow (neuFaces fn) x₀))) := rfl

@[simp]
theorem momentMatrix_inl {D P : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (x₀ : Fin D → ℝ) (v : ιVol) (p : MultiIndexLt D P) :
    (momentMatrix vols dirFaces neuFaces x₀ :
        Matrix (ιVol ⊕ ιDir ⊕ ιNeu) (MultiIndexLt D P) ℝ) (Sum.inl v) p =
      volMomentRow (vols v) x₀ p := rfl

@[simp]
theorem momentMatrix_inr_inl {D P : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (x₀ : Fin D → ℝ) (fd : ιDir) (p : MultiIndexLt D P) :
    (momentMatrix vols dirFaces neuFaces x₀ :
        Matrix (ιVol ⊕ ιDir ⊕ ιNeu) (MultiIndexLt D P) ℝ) (Sum.inr (Sum.inl fd)) p =
      dirMomentRow (dirFaces fd) x₀ p := rfl

@[simp]
theorem momentMatrix_inr_inr {D P : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (x₀ : Fin D → ℝ) (fn : ιNeu) (p : MultiIndexLt D P) :
    (momentMatrix vols dirFaces neuFaces x₀ :
        Matrix (ιVol ⊕ ιDir ⊕ ιNeu) (MultiIndexLt D P) ℝ) (Sum.inr (Sum.inr fn)) p =
      neuMomentRow (neuFaces fn) x₀ p := rfl

/-- Combined right-hand-side vector
$\Phi = [\Phi_{\mathrm{vol}}; G_{\mathrm{dir}}; G_{\mathrm{neu}}]$
for the moment system $Ac = \Phi$. -/
def momentRhsVec {ιVol ιDir ιNeu : Type*}
    (volAvg : ιVol → ℝ) (dirAvg : ιDir → ℝ) (neuAvg : ιNeu → ℝ) :
    ιVol ⊕ ιDir ⊕ ιNeu → ℝ :=
  Sum.elim volAvg (Sum.elim dirAvg neuAvg)

/-- Definitional formula for `momentRhsVec`. -/
theorem momentRhsVec_def {ιVol ιDir ιNeu : Type*}
    (volAvg : ιVol → ℝ) (dirAvg : ιDir → ℝ) (neuAvg : ιNeu → ℝ) :
    momentRhsVec volAvg dirAvg neuAvg = Sum.elim volAvg (Sum.elim dirAvg neuAvg) := rfl

@[simp]
theorem momentRhsVec_inl {ιVol ιDir ιNeu : Type*}
    (volAvg : ιVol → ℝ) (dirAvg : ιDir → ℝ) (neuAvg : ιNeu → ℝ) (v : ιVol) :
    momentRhsVec volAvg dirAvg neuAvg (Sum.inl v) = volAvg v := rfl

@[simp]
theorem momentRhsVec_inr_inl {ιVol ιDir ιNeu : Type*}
    (volAvg : ιVol → ℝ) (dirAvg : ιDir → ℝ) (neuAvg : ιNeu → ℝ) (fd : ιDir) :
    momentRhsVec volAvg dirAvg neuAvg (Sum.inr (Sum.inl fd)) = dirAvg fd := rfl

@[simp]
theorem momentRhsVec_inr_inr {ιVol ιDir ιNeu : Type*}
    (volAvg : ιVol → ℝ) (dirAvg : ιDir → ℝ) (neuAvg : ιNeu → ℝ) (fn : ιNeu) :
    momentRhsVec volAvg dirAvg neuAvg (Sum.inr (Sum.inr fn)) = neuAvg fn := rfl

/-- Exact right-hand-side vector $\Phi(\phi)$ evaluated on a differentiable potential field $\phi$,
consisting of cell volume averages $\langle \phi \rangle_v$, Dirichlet face averages
$\langle \phi \rangle_{f_d}$, and Neumann face normal-flux averages
$|\mathcal{A}_{f_n}|^{-1} \int_{\mathcal{A}_{f_n}}
\nabla \phi \cdot \boldsymbol{n}\,\mathrm{d}\mathcal{A}$. -/
noncomputable def exactPotentialRhsVec {D : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (φ : (Fin D → ℝ) → ℝ) :
    ιVol ⊕ ιDir ⊕ ιNeu → ℝ :=
  momentRhsVec (fun v ↦ (vols v).avg φ) (fun fd ↦ (dirFaces fd).avg φ)
    (fun fn ↦ (neuFaces fn).area⁻¹ * (neuFaces fn).normalFlux (gradVec φ))

/-- Definitional formula for `exactPotentialRhsVec`. -/
theorem exactPotentialRhsVec_def {D : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (φ : (Fin D → ℝ) → ℝ) :
    exactPotentialRhsVec vols dirFaces neuFaces φ =
      momentRhsVec (fun v ↦ (vols v).avg φ) (fun fd ↦ (dirFaces fd).avg φ)
        (fun fn ↦ (neuFaces fn).area⁻¹ * (neuFaces fn).normalFlux (gradVec φ)) := rfl

@[simp]
theorem exactPotentialRhsVec_inl {D : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (φ : (Fin D → ℝ) → ℝ) (v : ιVol) :
    exactPotentialRhsVec vols dirFaces neuFaces φ (Sum.inl v) = (vols v).avg φ := rfl

@[simp]
theorem exactPotentialRhsVec_inr_inl {D : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (φ : (Fin D → ℝ) → ℝ) (fd : ιDir) :
    exactPotentialRhsVec vols dirFaces neuFaces φ (Sum.inr (Sum.inl fd)) = (dirFaces fd).avg φ :=
  rfl

@[simp]
theorem exactPotentialRhsVec_inr_inr {D : ℕ} {ιVol ιDir ιNeu : Type*}
    (vols : ιVol → CutCellVolume D) (dirFaces : ιDir → BoundaryFace D)
    (neuFaces : ιNeu → BoundaryFace D) (φ : (Fin D → ℝ) → ℝ) (fn : ιNeu) :
    exactPotentialRhsVec vols dirFaces neuFaces φ (Sum.inr (Sum.inr fn)) =
      (neuFaces fn).area⁻¹ * (neuFaces fn).normalFlux (gradVec φ) := rfl

/-- Exact polynomial moment identity $A c = \Phi(\psi)$ for $\psi = \mathrm{polyInterp}\,x_0\,c$
whenever all included volumes have nonzero Lebesgue measure and all Dirichlet boundary faces have
nonzero surface area. -/
theorem momentMatrix_mulVec_eq_exactPotentialRhsVec_polyInterp {D P : ℕ}
    {ιVol ιDir ιNeu : Type*} {vols : ιVol → CutCellVolume D}
    {dirFaces : ιDir → BoundaryFace D} (neuFaces : ιNeu → BoundaryFace D)
    (hvols : ∀ v, (vols v).vol ≠ 0) (hdir : ∀ fd, (dirFaces fd).area ≠ 0)
    (x₀ : Fin D → ℝ) (c : MultiIndexLt D P → ℝ) :
    momentMatrix vols dirFaces neuFaces x₀ *ᵥ c =
      exactPotentialRhsVec vols dirFaces neuFaces (polyInterp x₀ c) := by
  ext (v | fd | fn)
  · rw [Matrix.mulVec, exactPotentialRhsVec_inl]
    exact volMomentRow_dotProduct_eq_avg_polyInterp (hvols v) x₀ c
  · rw [Matrix.mulVec, exactPotentialRhsVec_inr_inl]
    exact dirMomentRow_dotProduct_eq_faceAvg_polyInterp (hdir fd) x₀ c
  · rw [Matrix.mulVec, exactPotentialRhsVec_inr_inr]
    exact neuMomentRow_dotProduct_eq_inv_area_normalFlux_polyInterp (neuFaces fn) x₀ c

end MomentLinearSystem

/-! ### 2. Weighted Least Squares and Flux Stencil Algebra -/

section WeightedLeastSquaresStencil

/-- Weighted least-squares polynomial coefficient solution $c = (WA)^\dagger W \Phi$. -/
noncomputable def weightedLeastSquaresCoeff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (Φ : ι → ℝ) : κ → ℝ :=
  ((W * A).pinv * W) *ᵥ Φ

/-- Definitional formula for `weightedLeastSquaresCoeff`. -/
theorem weightedLeastSquaresCoeff_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (Φ : ι → ℝ) :
    weightedLeastSquaresCoeff W A Φ = ((W * A).pinv * W) *ᵥ Φ := rfl

/-- `WithLp.toLp 2 (weightedLeastSquaresCoeff W A Φ)` is the unique minimum-norm Euclidean
least-squares solution of `(W * A) c ≈ W *ᵥ Φ`. -/
theorem isLeastSquaresSol_weightedLeastSquaresCoeff {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (Φ : ι → ℝ) :
    let c₀ : EuclideanSpace ℝ κ := WithLp.toLp 2 (weightedLeastSquaresCoeff W A Φ)
    let b : EuclideanSpace ℝ ι := WithLp.toLp 2 (W *ᵥ Φ)
    (W * A).IsLeastSquaresSol b c₀ ∧
      ∀ y : EuclideanSpace ℝ κ, (W * A).IsLeastSquaresSol b y → ‖c₀‖ ≤ ‖y‖ := by
  classical
  intro c₀ b
  have hc₀ : c₀ = (W * A).pinv.toEuclideanLin b := by
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    change weightedLeastSquaresCoeff W A Φ = (W * A).pinv *ᵥ (W *ᵥ Φ)
    rw [weightedLeastSquaresCoeff_def, Matrix.mulVec_mulVec]
  rw [hc₀]
  exact ⟨Matrix.isLeastSquaresSol_pinv (W * A) b,
    fun y hy ↦ Matrix.norm_pinv_toEuclideanLin_le hy⟩

/-- Overdetermined full-rank exact recovery: if $W$ is invertible and `A.mulVec` is injective,
then `weightedLeastSquaresCoeff W A (A *ᵥ c) = c` for every coefficient vector `c`. -/
theorem weightedLeastSquaresCoeff_mulVec_eq_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {W : Matrix ι ι ℝ} {A : Matrix ι κ ℝ}
    (hW : IsUnit W) (hA : Function.Injective A.mulVec) (c : κ → ℝ) :
    weightedLeastSquaresCoeff W A (A *ᵥ c) = c := by
  classical
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hW_inj : Function.Injective W.mulVec := by
    intro x y hxy
    have h := congrArg (W⁻¹ *ᵥ ·) hxy
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hW_det, Matrix.one_mulVec] using h
  have hWA_inj : Function.Injective (W * A).mulVec := by
    intro x y hxy
    exact hA (hW_inj (by simpa only [← Matrix.mulVec_mulVec] using hxy))
  have hpinv : (W * A).pinv = ((W * A)ᵀ * (W * A))⁻¹ * (W * A)ᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hWA_inj
  have hgram_unit : IsUnit ((W * A)ᵀ * (W * A)) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (W * A)).mpr hWA_inj
  have hgram_det : IsUnit ((W * A)ᵀ * (W * A)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hgram_unit
  calc weightedLeastSquaresCoeff W A (A *ᵥ c)
      = (((W * A).pinv * W) * A) *ᵥ c := by
          rw [weightedLeastSquaresCoeff_def, Matrix.mulVec_mulVec]
    _ = ((W * A).pinv * (W * A)) *ᵥ c := by rw [Matrix.mul_assoc]
    _ = ((((W * A)ᵀ * (W * A))⁻¹ * (W * A)ᵀ) * (W * A)) *ᵥ c := by rw [hpinv]
    _ = (((W * A)ᵀ * (W * A))⁻¹ * ((W * A)ᵀ * (W * A))) *ᵥ c := by rw [Matrix.mul_assoc]
    _ = c := by rw [Matrix.nonsing_inv_mul _ hgram_det, Matrix.one_mulVec]

/-- Weighted minimum-norm flux stencil $s = W (A^T W)^\dagger F$ solving $A^T s = F$. -/
noncomputable def fluxStencil {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (F : κ → ℝ) : ι → ℝ :=
  (W * (Aᵀ * W).pinv) *ᵥ F

/-- Definitional formula for `fluxStencil`. -/
theorem fluxStencil_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (F : κ → ℝ) :
    fluxStencil W A F = (W * (Aᵀ * W).pinv) *ᵥ F := rfl

@[simp]
theorem fluxStencil_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) :
    fluxStencil W A 0 = 0 := by
  simp [fluxStencil_def]

@[simp]
theorem fluxStencil_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (F₁ F₂ : κ → ℝ) :
    fluxStencil W A (F₁ + F₂) = fluxStencil W A F₁ + fluxStencil W A F₂ := by
  simp [fluxStencil_def, Matrix.mulVec_add]

@[simp]
theorem fluxStencil_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (F : κ → ℝ) :
    fluxStencil W A (-F) = -fluxStencil W A F := by
  simp [fluxStencil_def, Matrix.mulVec_neg]

@[simp]
theorem fluxStencil_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (a : ℝ) (F : κ → ℝ) :
    fluxStencil W A (a • F) = a • fluxStencil W A F := by
  simp [fluxStencil_def, Matrix.mulVec_smul]

/-- Reversing the outward unit normal of a boundary face negates its flux stencil. -/
theorem fluxStencil_fluxMomentVec_negNormal {D P : ℕ} {ι : Type*} [Fintype ι]
    (W : Matrix ι ι ℝ) (A : Matrix ι (MultiIndexLt D P) ℝ)
    (f : BoundaryFace D) (x₀ : Fin D → ℝ) :
    fluxStencil W A (fluxMomentVec f.negNormal x₀) =
      -fluxStencil W A (fluxMomentVec f x₀) := by
  rw [fluxMomentVec_negNormal, fluxStencil_neg]

/-- **Adjoint duality** between the flux stencil and weighted least-squares coefficients: for any
symmetric weighting matrix $W$, $s \cdot \Phi = F \cdot c$ where $s = W(A^T W)^\dagger F$ and
$c = (WA)^\dagger W \Phi$. -/
theorem fluxStencil_dotProduct_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) (A : Matrix ι κ ℝ) (F : κ → ℝ) (Φ : ι → ℝ) :
    fluxStencil W A F ⬝ᵥ Φ = F ⬝ᵥ weightedLeastSquaresCoeff W A Φ := by
  have hpinvT : (Aᵀ * W).pinvᵀ = (W * A).pinv := by
    calc (Aᵀ * W).pinvᵀ
        = (Aᵀ * W)ᵀ.pinv := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
              (Matrix.pinv_conjTranspose (Aᵀ * W)).symm
      _ = (Wᵀ * A).pinv := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (W * A).pinv := by rw [hW.eq]
  calc fluxStencil W A F ⬝ᵥ Φ
      = ((W * (Aᵀ * W).pinv) *ᵥ F) ⬝ᵥ Φ := by rw [fluxStencil_def]
    _ = Φ ⬝ᵥ ((W * (Aᵀ * W).pinv) *ᵥ F) := by rw [dotProduct_comm]
    _ = (Φ ᵥ* (W * (Aᵀ * W).pinv)) ⬝ᵥ F := by rw [Matrix.dotProduct_mulVec]
    _ = ((W * (Aᵀ * W).pinv)ᵀ *ᵥ Φ) ⬝ᵥ F := by rw [Matrix.mulVec_transpose]
    _ = F ⬝ᵥ ((W * (Aᵀ * W).pinv)ᵀ *ᵥ Φ) := by rw [dotProduct_comm]
    _ = F ⬝ᵥ (((Aᵀ * W).pinvᵀ * Wᵀ) *ᵥ Φ) := by rw [Matrix.transpose_mul]
    _ = F ⬝ᵥ (((W * A).pinv * W) *ᵥ Φ) := by rw [hpinvT, hW.eq]
    _ = F ⬝ᵥ weightedLeastSquaresCoeff W A Φ := by rw [weightedLeastSquaresCoeff_def]

/-- Whenever $W$ is invertible and $F$ lies in the range of $A^T$, the stencil
$s = W(A^T W)^\dagger F$ solves the underdetermined stencil equation $A^T s = F$. -/
theorem transpose_mulVec_fluxStencil_of_mem_range {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : IsUnit W) (A : Matrix ι κ ℝ) {F : κ → ℝ}
    (hF : ∃ s₀ : ι → ℝ, Aᵀ *ᵥ s₀ = F) :
    Aᵀ *ᵥ fluxStencil W A F = F := by
  obtain ⟨s₀, rfl⟩ := hF
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  let u₀ : ι → ℝ := W⁻¹ *ᵥ s₀
  have hu₀ : (Aᵀ * W) *ᵥ u₀ = Aᵀ *ᵥ s₀ := by
    dsimp [u₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hW_det, Matrix.mul_one]
  calc Aᵀ *ᵥ fluxStencil W A (Aᵀ *ᵥ s₀)
      = (Aᵀ * (W * (Aᵀ * W).pinv)) *ᵥ (Aᵀ *ᵥ s₀) := by
          rw [fluxStencil_def, Matrix.mulVec_mulVec]
    _ = ((Aᵀ * W) * (Aᵀ * W).pinv) *ᵥ ((Aᵀ * W) *ᵥ u₀) := by
          rw [← Matrix.mul_assoc Aᵀ W _, hu₀]
    _ = ((Aᵀ * W) * (Aᵀ * W).pinv * (Aᵀ * W)) *ᵥ u₀ := by rw [Matrix.mulVec_mulVec]
    _ = (Aᵀ * W) *ᵥ u₀ := by rw [Matrix.mul_pinv_mul_self]
    _ = Aᵀ *ᵥ s₀ := hu₀

/-- When $W$ is invertible and `A.mulVec` is injective, $s = W (A^T W)^\dagger F$ satisfies
$A^T s = F$ for every right-hand-side vector $F$. -/
theorem transpose_mulVec_fluxStencil {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {W : Matrix ι ι ℝ} {A : Matrix ι κ ℝ}
    (hW : IsUnit W) (hA : Function.Injective A.mulVec) (F : κ → ℝ) :
    Aᵀ *ᵥ fluxStencil W A F = F := by
  classical
  have hAtA_unit : IsUnit (Aᵀ * A) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  have hAtA_det : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hAtA_unit
  refine transpose_mulVec_fluxStencil_of_mem_range hW A ?_
  refine ⟨A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ F), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAtA_det,
    Matrix.one_mulVec]

/-- **Polynomial flux reproduction**: for an invertible weighting matrix $W$ and full-column-rank
moment matrix $A = \mathrm{momentMatrix}\,\dots$ (with nonzero cell volumes and Dirichlet face
areas),
the flux stencil dot product with $\Phi(\psi)$ reproduces the exact normal flux of $\nabla \psi$
through face $f$ for every degree-bounded polynomial $\psi = \mathrm{polyInterp}\,x_0\,c$. -/
theorem fluxStencil_dotProduct_exactPotentialRhsVec_polyInterp {D P : ℕ}
    {ιVol ιDir ιNeu : Type*} [Fintype ιVol] [Fintype ιDir] [Fintype ιNeu]
    [DecidableEq ιVol] [DecidableEq ιDir] [DecidableEq ιNeu]
    {vols : ιVol → CutCellVolume D} {dirFaces : ιDir → BoundaryFace D}
    (neuFaces : ιNeu → BoundaryFace D) (hvols : ∀ v, (vols v).vol ≠ 0)
    (hdir : ∀ fd, (dirFaces fd).area ≠ 0) (x₀ : Fin D → ℝ)
    {W : Matrix (ιVol ⊕ ιDir ⊕ ιNeu) (ιVol ⊕ ιDir ⊕ ιNeu) ℝ} (hW : IsUnit W)
    (hA : Function.Injective
      (momentMatrix (D := D) (P := P) vols dirFaces neuFaces x₀).mulVec)
    (f : BoundaryFace D) (c : MultiIndexLt D P → ℝ) :
    fluxStencil W (momentMatrix (D := D) (P := P) vols dirFaces neuFaces x₀)
          (fluxMomentVec f x₀) ⬝ᵥ
        exactPotentialRhsVec vols dirFaces neuFaces (polyInterp x₀ c) =
      f.normalFlux (gradVec (polyInterp x₀ c)) := by
  let A := momentMatrix (D := D) (P := P) vols dirFaces neuFaces x₀
  have hAt : Aᵀ *ᵥ fluxStencil W A (fluxMomentVec f x₀) = fluxMomentVec f x₀ :=
    transpose_mulVec_fluxStencil hW hA (fluxMomentVec f x₀)
  calc fluxStencil W A (fluxMomentVec f x₀) ⬝ᵥ
          exactPotentialRhsVec vols dirFaces neuFaces (polyInterp x₀ c)
      = fluxStencil W A (fluxMomentVec f x₀) ⬝ᵥ (A *ᵥ c) := by
          rw [momentMatrix_mulVec_eq_exactPotentialRhsVec_polyInterp neuFaces hvols hdir]
    _ = (fluxStencil W A (fluxMomentVec f x₀) ᵥ* A) ⬝ᵥ c := by
          rw [Matrix.dotProduct_mulVec]
    _ = (Aᵀ *ᵥ fluxStencil W A (fluxMomentVec f x₀)) ⬝ᵥ c := by
          rw [Matrix.mulVec_transpose]
    _ = fluxMomentVec f x₀ ⬝ᵥ c := by rw [hAt]
    _ = ∑ p : MultiIndexLt D P, c p * fluxMomentVec f x₀ p := by
          rw [dotProduct]; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    _ = f.normalFlux (gradVec (polyInterp x₀ c)) :=
          (normalFlux_gradVec_polyInterp f x₀ c).symm

/-- **Pythagorean weighted-norm identity** for any solution $s'$ of $A^T s' = F$:
$\|W^{-1} s'\|_2^2 = \|W^{-1} s\|_2^2 + \|W^{-1}(s' - s)\|_2^2$, where
$s = \mathrm{fluxStencil}\,W\,A\,F$. -/
theorem norm_inv_mulVec_sq_eq_fluxStencil_add_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {W : Matrix ι ι ℝ} (hW : IsUnit W) (A : Matrix ι κ ℝ)
    {F : κ → ℝ} {s' : ι → ℝ} (hs' : Aᵀ *ᵥ s' = F) :
    let s := fluxStencil W A F
    ‖WithLp.toLp 2 (W⁻¹ *ᵥ s')‖ ^ 2 =
      ‖WithLp.toLp 2 (W⁻¹ *ᵥ s)‖ ^ 2 + ‖WithLp.toLp 2 (W⁻¹ *ᵥ (s' - s))‖ ^ 2 := by
  classical
  intro s
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hs_pinv : (Aᵀ * W).pinv *ᵥ F = W⁻¹ *ᵥ s := by
    dsimp [s]
    rw [fluxStencil_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc W⁻¹ W _,
      Matrix.nonsing_inv_mul _ hW_det, Matrix.one_mul]
  have hls : (Aᵀ * W).IsLeastSquaresSol (WithLp.toLp 2 F) (WithLp.toLp 2 (W⁻¹ *ᵥ s')) := by
    refine Matrix.isLeastSquaresSol_of_toEuclideanLin_eq ?_
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    change (Aᵀ * W) *ᵥ (W⁻¹ *ᵥ s') = F
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hW_det,
      Matrix.mul_one, hs']
  have hpyth := Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hls
  have hpinv_lp : (Aᵀ * W).pinv.toEuclideanLin (WithLp.toLp 2 F) =
      WithLp.toLp 2 (W⁻¹ *ᵥ s) := by
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    change (Aᵀ * W).pinv *ᵥ F = W⁻¹ *ᵥ s
    exact hs_pinv
  have hsub_lp : WithLp.toLp 2 (W⁻¹ *ᵥ s') - WithLp.toLp 2 (W⁻¹ *ᵥ s) =
      WithLp.toLp 2 (W⁻¹ *ᵥ (s' - s)) := by
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    change W⁻¹ *ᵥ s' - W⁻¹ *ᵥ s = W⁻¹ *ᵥ (s' - s)
    rw [Matrix.mulVec_sub]
  rwa [hpinv_lp, hsub_lp] at hpyth

/-- **Unique $\|W^{-1} s\|_2$ minimization**: for any invertible $W$ and any $s'$ satisfying
$A^T s' = F$, $\|W^{-1} (\mathrm{fluxStencil}\,W\,A\,F)\|_2 \le \|W^{-1} s'\|_2$. -/
theorem norm_inv_mulVec_fluxStencil_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {W : Matrix ι ι ℝ} (hW : IsUnit W) (A : Matrix ι κ ℝ)
    {F : κ → ℝ} {s' : ι → ℝ} (hs' : Aᵀ *ᵥ s' = F) :
    ‖WithLp.toLp 2 (W⁻¹ *ᵥ fluxStencil W A F)‖ ≤ ‖WithLp.toLp 2 (W⁻¹ *ᵥ s')‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_inv_mulVec_sq_eq_fluxStencil_add_sub hW A hs']
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Uniqueness of $\|W^{-1} s\|_2$ minimization: among solutions $s'$ of $A^T s' = F$, equality
$\|W^{-1} s'\|_2 = \|W^{-1} (\mathrm{fluxStencil}\,W\,A\,F)\|_2$ holds if and only if
$s' = \mathrm{fluxStencil}\,W\,A\,F$. -/
theorem eq_fluxStencil_iff_norm_inv_mulVec_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {W : Matrix ι ι ℝ} (hW : IsUnit W) (A : Matrix ι κ ℝ)
    {F : κ → ℝ} {s' : ι → ℝ} (hs' : Aᵀ *ᵥ s' = F) :
    ‖WithLp.toLp 2 (W⁻¹ *ᵥ s')‖ = ‖WithLp.toLp 2 (W⁻¹ *ᵥ fluxStencil W A F)‖ ↔
      s' = fluxStencil W A F := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := norm_inv_mulVec_sq_eq_fluxStencil_add_sub hW A hs'
  dsimp only at hpyth
  rw [heq] at hpyth
  have hzero : ‖WithLp.toLp 2 (W⁻¹ *ᵥ (s' - fluxStencil W A F))‖ = 0 := by
    have hsq0 : ‖WithLp.toLp 2 (W⁻¹ *ᵥ (s' - fluxStencil W A F))‖ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  have hvec0 : W⁻¹ *ᵥ (s' - fluxStencil W A F) = 0 := by
    have hlp := norm_eq_zero.mp hzero
    exact congrArg WithLp.ofLp hlp
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hmul := congrArg (W *ᵥ ·) hvec0
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hW_det, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
  exact sub_eq_zero.mp hmul

/-- Unweighted specialization $W = I$: `fluxStencil 1 A F = Aᵀ.pinv *ᵥ F`. -/
@[simp]
theorem fluxStencil_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (F : κ → ℝ) :
    fluxStencil 1 A F = Aᵀ.pinv *ᵥ F := by
  rw [fluxStencil_def, Matrix.one_mul, Matrix.mul_one]

/-- In the unweighted case $W = I$, `fluxStencil 1 A F` minimizes the Euclidean $L_2$ norm among
all solutions $s'$ of $A^T s' = F$. -/
theorem norm_fluxStencil_one_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix ι κ ℝ) {F : κ → ℝ} {s' : ι → ℝ} (hs' : Aᵀ *ᵥ s' = F) :
    ‖WithLp.toLp 2 (fluxStencil 1 A F)‖ ≤ ‖WithLp.toLp 2 s'‖ := by
  have hone : (1 : Matrix ι ι ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix ι ι ℝ))
  simpa only [hone, Matrix.one_mulVec] using
    norm_inv_mulVec_fluxStencil_le (isUnit_one : IsUnit (1 : Matrix ι ι ℝ)) A hs'

/-- In the unweighted case $W = I$, `fluxStencil 1 A F` is the unique minimizer of the Euclidean
$L_2$ norm over $\{s' \mid A^T s' = F\}$. -/
theorem eq_fluxStencil_one_iff_norm_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (A : Matrix ι κ ℝ) {F : κ → ℝ} {s' : ι → ℝ} (hs' : Aᵀ *ᵥ s' = F) :
    ‖WithLp.toLp 2 s'‖ = ‖WithLp.toLp 2 (fluxStencil 1 A F)‖ ↔ s' = fluxStencil 1 A F := by
  have hone : (1 : Matrix ι ι ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix ι ι ℝ))
  simpa only [hone, Matrix.one_mulVec] using
    eq_fluxStencil_iff_norm_inv_mulVec_eq (isUnit_one : IsUnit (1 : Matrix ι ι ℝ)) A hs'

end WeightedLeastSquaresStencil

/-! ### 3. Neighborhood Path Radii and Distance-Decaying Weights -/

section NeighborsAndWeights

/-- Grid Manhattan step distance $\sum_{d=1}^D |i_d - j_d|$ between multi-indices
`i, j : Fin D → ℤ`. -/
def gridManhattanDist {D : ℕ} (i j : Fin D → ℤ) : ℕ :=
  ∑ d : Fin D, (i d - j d).natAbs

/-- Definitional formula for `gridManhattanDist`. -/
theorem gridManhattanDist_def {D : ℕ} (i j : Fin D → ℤ) :
    gridManhattanDist i j = ∑ d : Fin D, (i d - j d).natAbs := rfl

@[simp]
theorem gridManhattanDist_self {D : ℕ} (i : Fin D → ℤ) :
    gridManhattanDist i i = 0 := by
  simp [gridManhattanDist_def]

/-- Symmetry of `gridManhattanDist`. -/
theorem gridManhattanDist_comm {D : ℕ} (i j : Fin D → ℤ) :
    gridManhattanDist i j = gridManhattanDist j i := by
  rw [gridManhattanDist_def, gridManhattanDist_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for `gridManhattanDist`. -/
theorem gridManhattanDist_triangle {D : ℕ} (i j k : Fin D → ℤ) :
    gridManhattanDist i k ≤ gridManhattanDist i j + gridManhattanDist j k := by
  rw [gridManhattanDist_def, gridManhattanDist_def, gridManhattanDist_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  calc (i d - k d).natAbs
      = ((i d - j d) + (j d - k d)).natAbs := by ring_nf
    _ ≤ (i d - j d).natAbs + (j d - k d).natAbs := Int.natAbs_add_le _ _

/-- Adjacent Cartesian step along axis $d$ has unit `gridManhattanDist`. -/
@[simp]
theorem gridManhattanDist_add_single {D : ℕ} (i : Fin D → ℤ) (d : Fin D) :
    gridManhattanDist i (i + Pi.single d 1) = 1 := by
  classical
  rw [gridManhattanDist_def, Finset.sum_eq_single d]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

/-- Graph walk-radius predicate: `w` is reachable from `v` via an `adj`-chain of at most `Rn`
steps. -/
def withinPathRadius {V : Type*} (adj : V → V → Prop) (Rn : ℕ) (v w : V) : Prop :=
  ∃ chain : List V, chain.length ≤ Rn ∧ List.IsChain adj (v :: chain) ∧
    (v :: chain).getLast (List.cons_ne_nil v chain) = w

/-- Definitional formula for `withinPathRadius`. -/
theorem withinPathRadius_def {V : Type*} (adj : V → V → Prop) (Rn : ℕ) (v w : V) :
    withinPathRadius adj Rn v w ↔
      ∃ chain : List V, chain.length ≤ Rn ∧ List.IsChain adj (v :: chain) ∧
        (v :: chain).getLast (List.cons_ne_nil v chain) = w := Iff.rfl

@[simp]
theorem withinPathRadius_zero {V : Type*} (adj : V → V → Prop) (v w : V) :
    withinPathRadius adj 0 v w ↔ v = w := by
  rw [withinPathRadius_def]
  refine ⟨fun ⟨chain, hlen, _, hlast⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : chain = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    simpa using hlast
  · subst h
    exact ⟨[], Nat.le_refl 0, List.isChain_singleton v, rfl⟩

/-- Self-reachability for every path radius `Rn`. -/
theorem withinPathRadius_refl {V : Type*} (adj : V → V → Prop) (Rn : ℕ) (v : V) :
    withinPathRadius adj Rn v v :=
  ⟨[], Nat.zero_le Rn, List.isChain_singleton v, rfl⟩

/-- Direct adjacency implies `withinPathRadius adj 1 v w`. -/
theorem withinPathRadius_of_adj {V : Type*} {adj : V → V → Prop} {v w : V} (h : adj v w) :
    withinPathRadius adj 1 v w :=
  ⟨[w], Nat.le_refl 1, List.isChain_pair.mpr h, rfl⟩

/-- Monotonicity of `withinPathRadius` in the path radius `Rn`. -/
theorem withinPathRadius_mono {V : Type*} {adj : V → V → Prop} {Rn₁ Rn₂ : ℕ}
    (hR : Rn₁ ≤ Rn₂) {v w : V} (h : withinPathRadius adj Rn₁ v w) :
    withinPathRadius adj Rn₂ v w := by
  obtain ⟨chain, hlen, hchain, hlast⟩ := h
  exact ⟨chain, hlen.trans hR, hchain, hlast⟩

/-- Transitive additivity of `withinPathRadius`: chains of length `≤ Rn₁` and `≤ Rn₂` compose
to a chain of length `≤ Rn₁ + Rn₂`. -/
theorem withinPathRadius_trans {V : Type*} {adj : V → V → Prop} {Rn₁ Rn₂ : ℕ}
    {u v w : V} (h₁ : withinPathRadius adj Rn₁ u v) (h₂ : withinPathRadius adj Rn₂ v w) :
    withinPathRadius adj (Rn₁ + Rn₂) u w := by
  obtain ⟨c₁, hlen₁, hchain₁, hlast₁⟩ := h₁
  obtain ⟨c₂, hlen₂, hchain₂, hlast₂⟩ := h₂
  refine ⟨c₁ ++ c₂, by simp only [List.length_append]; omega, ?_, ?_⟩
  · rw [← List.cons_append]
    refine hchain₁.append hchain₂.tail fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u c₁), Option.mem_some_iff] at hx
    subst hx
    rw [hlast₁]
    cases hc₂ : c₂ with
    | nil => simp [hc₂] at hy
    | cons z zs =>
      subst hc₂
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hy
      exact (List.isChain_cons_cons.mp hchain₂).1
  · cases hc₂ : c₂ with
    | nil =>
      have hvw : v = w := by simpa [hc₂] using hlast₂
      simpa [hc₂, hvw] using hlast₁
    | cons y ys =>
      have heq : u :: (c₁ ++ y :: ys) = (u :: c₁) ++ (y :: ys) := rfl
      have hne : u :: (c₁ ++ y :: ys) ≠ [] := List.cons_ne_nil _ _
      have hlast_app : (u :: (c₁ ++ y :: ys)).getLast hne =
          (y :: ys).getLast (List.cons_ne_nil y ys) := by
        rw [List.getLast_congr hne (List.append_ne_nil_of_right_ne_nil (u :: c₁)
          (List.cons_ne_nil y ys)) heq]
        exact List.getLast_append_of_ne_nil
          (List.append_ne_nil_of_right_ne_nil (u :: c₁) (List.cons_ne_nil y ys))
          (List.cons_ne_nil y ys)
      rw [hlast_app]
      simpa [hc₂] using hlast₂

/-- Default neighbor path radius $R_n = 2$ used for the second-order method. -/
def secondOrderPathRadius : ℕ := 2

/-- Default neighbor path radius $R_n = 3$ used for the fourth-order method. -/
def fourthOrderPathRadius : ℕ := 3

/-- Path-radius inclusion: any cell within the second-order neighbor radius $R_n = 2$ lies
within the fourth-order neighbor radius $R_n = 3$. -/
theorem withinPathRadius_fourthOrder_of_secondOrder {V : Type*} {adj : V → V → Prop} {v w : V}
    (h : withinPathRadius adj secondOrderPathRadius v w) :
    withinPathRadius adj fourthOrderPathRadius v w :=
  withinPathRadius_mono (by decide : secondOrderPathRadius ≤ fourthOrderPathRadius) h

/-- Scalar distance-decaying weight function
$w(r) = 1$ for $r < 1/2$ and $(2r)^{-5}$ for $r \ge 1/2$. -/
noncomputable def cutCellWeightScalar (r : ℝ) : ℝ :=
  if r < 1 / 2 then 1 else (2 * r)⁻¹ ^ 5

/-- Definitional formula for `cutCellWeightScalar`. -/
theorem cutCellWeightScalar_def (r : ℝ) :
    cutCellWeightScalar r = if r < 1 / 2 then 1 else (2 * r)⁻¹ ^ 5 := rfl

/-- For $r < 1 / 2$, `cutCellWeightScalar r` equals $1$. -/
theorem cutCellWeightScalar_of_lt_half {r : ℝ} (hr : r < 1 / 2) :
    cutCellWeightScalar r = 1 :=
  ite_eq_left_iff.mpr fun h ↦ (h hr).elim

/-- For $1 / 2 \le r$, `cutCellWeightScalar r` equals $(2 r)^{-5}$. -/
theorem cutCellWeightScalar_of_ge_half {r : ℝ} (hr : 1 / 2 ≤ r) :
    cutCellWeightScalar r = (2 * r)⁻¹ ^ 5 :=
  ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hr) h).elim

/-- At the nearest-neighbor normalized distance $r = 1 / 2$, `cutCellWeightScalar` equals $1$. -/
theorem cutCellWeightScalar_at_half :
    cutCellWeightScalar (1 / 2) = 1 := by
  rw [cutCellWeightScalar_of_ge_half (le_refl _)]
  norm_num

@[simp]
theorem cutCellWeightScalar_two_inv :
    cutCellWeightScalar (2 : ℝ)⁻¹ = 1 := by
  simpa only [one_div] using cutCellWeightScalar_at_half

/-- Continuity of the piecewise weight profile `cutCellWeightScalar` across $r = 1/2$. -/
theorem continuous_cutCellWeightScalar : Continuous cutCellWeightScalar := by
  have heq : cutCellWeightScalar =
      fun r : ℝ ↦ if (1 / 2 : ℝ) ≤ r then (2 * r)⁻¹ ^ 5 else 1 := by
    funext r
    by_cases hr : r < 1 / 2
    · rw [cutCellWeightScalar_of_lt_half hr]
      exact (ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hr) h).elim).symm
    · rw [cutCellWeightScalar_of_ge_half (not_lt.mp hr)]
      exact (ite_eq_left_iff.mpr fun h ↦ (h (not_lt.mp hr)).elim).symm
  rw [heq]
  refine continuous_if_le continuous_const continuous_id ?_ continuousOn_const ?_
  · refine ContinuousOn.pow ?_ 5
    refine ContinuousOn.inv₀ (continuous_const.mul continuous_id).continuousOn fun r hr ↦ ?_
    have hr' : 1 / 2 ≤ r := hr
    linarith
  · intro r hr
    have hr' : r = 1 / 2 := hr.symm
    subst hr'
    norm_num

/-- Strict positivity of `cutCellWeightScalar r` for all $r \in \mathbb{R}$. -/
theorem cutCellWeightScalar_pos (r : ℝ) : 0 < cutCellWeightScalar r := by
  by_cases hr : r < 1 / 2
  · rw [cutCellWeightScalar_of_lt_half hr]; exact zero_lt_one
  · have hge : 1 / 2 ≤ r := not_lt.mp hr
    rw [cutCellWeightScalar_of_ge_half hge]
    exact pow_pos (inv_pos.mpr (by linarith)) 5

/-- Upper bound `cutCellWeightScalar r ≤ 1` for all $r \in \mathbb{R}$. -/
theorem cutCellWeightScalar_le_one (r : ℝ) : cutCellWeightScalar r ≤ 1 := by
  by_cases hr : r < 1 / 2
  · rw [cutCellWeightScalar_of_lt_half hr]
  · have hge : 1 / 2 ≤ r := not_lt.mp hr
    rw [cutCellWeightScalar_of_ge_half hge]
    have hinv : (2 * r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) hinv

/-- Monotone decay (`Antitone`) of `cutCellWeightScalar`: larger normalized distance yields smaller
or equal weight. -/
theorem antitone_cutCellWeightScalar : Antitone cutCellWeightScalar := by
  intro r₁ r₂ hle
  by_cases h₂ : r₂ < 1 / 2
  · have h₁ : r₁ < 1 / 2 := hle.trans_lt h₂
    rw [cutCellWeightScalar_of_lt_half h₁, cutCellWeightScalar_of_lt_half h₂]
  · have hge₂ : 1 / 2 ≤ r₂ := not_lt.mp h₂
    by_cases h₁ : r₁ < 1 / 2
    · rw [cutCellWeightScalar_of_lt_half h₁]
      exact cutCellWeightScalar_le_one r₂
    · have hge₁ : 1 / 2 ≤ r₁ := not_lt.mp h₁
      rw [cutCellWeightScalar_of_ge_half hge₁, cutCellWeightScalar_of_ge_half hge₂]
      refine pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) ?_ 5
      exact inv_anti₀ (by linarith) (by linarith)

/-- Distance-decaying weight entry $W_{ii} = \mathrm{cutCellWeightScalar}(\|\boldsymbol{x}_i -
\boldsymbol{x}_0\|_2 / h)$ for anchor $\boldsymbol{x}_i$, expansion center $\boldsymbol{x}_0$,
and grid spacing $h$. -/
noncomputable def stencilWeightEntry {D : ℕ} (h : ℝ) (x₀ xᵢ : Fin D → ℝ) : ℝ :=
  cutCellWeightScalar (‖WithLp.toLp 2 (xᵢ - x₀)‖ / h)

/-- Definitional formula for `stencilWeightEntry`. -/
theorem stencilWeightEntry_def {D : ℕ} (h : ℝ) (x₀ xᵢ : Fin D → ℝ) :
    stencilWeightEntry h x₀ xᵢ = cutCellWeightScalar (‖WithLp.toLp 2 (xᵢ - x₀)‖ / h) := rfl

@[simp]
theorem stencilWeightEntry_self {D : ℕ} (h : ℝ) (x₀ : Fin D → ℝ) :
    stencilWeightEntry h x₀ x₀ = 1 := by
  rw [stencilWeightEntry_def, sub_self, WithLp.toLp_zero, norm_zero, zero_div,
    cutCellWeightScalar_of_lt_half (by norm_num)]

/-- Strict positivity of every `stencilWeightEntry`. -/
theorem stencilWeightEntry_pos {D : ℕ} (h : ℝ) (x₀ xᵢ : Fin D → ℝ) :
    0 < stencilWeightEntry h x₀ xᵢ :=
  cutCellWeightScalar_pos _

/-- Upper bound `stencilWeightEntry h x₀ xᵢ ≤ 1`. -/
theorem stencilWeightEntry_le_one {D : ℕ} (h : ℝ) (x₀ xᵢ : Fin D → ℝ) :
    stencilWeightEntry h x₀ xᵢ ≤ 1 :=
  cutCellWeightScalar_le_one _

private lemma norm_cellCenter_sub_gridUpperFaceCenter {D : ℕ} {h : ℝ} (hh : 0 < h)
    (i : Fin D → ℤ) (d : Fin D) :
    ‖WithLp.toLp 2 (cellCenter h i - gridUpperFaceCenter h i d)‖ = h / 2 := by
  have hdiff : cellCenter h i - gridUpperFaceCenter h i d = Pi.single d (-(h / 2)) := by
    ext k
    by_cases hk : k = d
    · subst hk
      rw [Pi.sub_apply, cellCenter_apply, gridUpperFaceCenter_def, Function.update_self,
        Pi.single_eq_same]
      ring
    · rw [Pi.sub_apply, gridUpperFaceCenter_def, Function.update_of_ne hk, sub_self,
        Pi.single_eq_of_ne hk]
  rw [hdiff, PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs, abs_neg,
    abs_of_pos (half_pos hh)]

private lemma norm_cellCenter_add_single_sub_gridUpperFaceCenter {D : ℕ} {h : ℝ} (hh : 0 < h)
    (i : Fin D → ℤ) (d : Fin D) :
    ‖WithLp.toLp 2 (cellCenter h (i + Pi.single d 1) - gridUpperFaceCenter h i d)‖ = h / 2 := by
  have hdiff : cellCenter h (i + Pi.single d 1) - gridUpperFaceCenter h i d =
      Pi.single d (h / 2) := by
    ext k
    by_cases hk : k = d
    · subst hk
      rw [Pi.sub_apply, cellCenter_apply, Pi.add_apply, Pi.single_eq_same, Int.cast_add,
        Int.cast_one, gridUpperFaceCenter_def, Function.update_self, Pi.single_eq_same]
      ring
    · rw [Pi.sub_apply, cellCenter_apply, Pi.add_apply, Pi.single_eq_of_ne hk, add_zero,
        gridUpperFaceCenter_def, Function.update_of_ne hk, cellCenter_apply, sub_self,
        Pi.single_eq_of_ne hk]
  rw [hdiff, PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hh)]

/-- Nearest-neighbor unit weight at the cell center $\boldsymbol{x}_i$ adjacent to the upper face
center $\boldsymbol{x}_0 = \mathrm{gridUpperFaceCenter}\,h\,i\,d$: since
$\|\boldsymbol{x}_i - \boldsymbol{x}_0\|_2 / h = 1/2$, `stencilWeightEntry` equals $1$. -/
@[simp]
theorem stencilWeightEntry_gridUpperFaceCenter_cellCenter {D : ℕ} {h : ℝ} (hh : 0 < h)
    (i : Fin D → ℤ) (d : Fin D) :
    stencilWeightEntry h (gridUpperFaceCenter h i d) (cellCenter h i) = 1 := by
  rw [stencilWeightEntry_def, norm_cellCenter_sub_gridUpperFaceCenter hh i d,
    show h / 2 / h = 1 / 2 by field_simp [hh.ne'], cutCellWeightScalar_at_half]

/-- Nearest-neighbor unit weight at the $+e^d$-adjacent cell center
$\boldsymbol{x}_{i + e^d}$ relative to
$\boldsymbol{x}_0 = \mathrm{gridUpperFaceCenter}\,h\,i\,d$:
since $\|\boldsymbol{x}_{i + e^d} - \boldsymbol{x}_0\|_2 / h = 1/2$, `stencilWeightEntry`
equals $1$. -/
@[simp]
theorem stencilWeightEntry_gridUpperFaceCenter_cellCenter_add_single {D : ℕ} {h : ℝ} (hh : 0 < h)
    (i : Fin D → ℤ) (d : Fin D) :
    stencilWeightEntry h (gridUpperFaceCenter h i d) (cellCenter h (i + Pi.single d 1)) = 1 := by
  rw [stencilWeightEntry_def, norm_cellCenter_add_single_sub_gridUpperFaceCenter hh i d,
    show h / 2 / h = 1 / 2 by field_simp [hh.ne'], cutCellWeightScalar_at_half]

/-- Invertible diagonal weighting matrix $W = \mathrm{diag}(w_i)$ built from row anchor centers
`rowAnchor : ι → Fin D → ℝ`, expansion center `x₀`, and grid spacing `h`. -/
noncomputable def stencilWeightMatrix {D : ℕ} {ι : Type*} [DecidableEq ι]
    (h : ℝ) (x₀ : Fin D → ℝ) (rowAnchor : ι → Fin D → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ stencilWeightEntry h x₀ (rowAnchor i))

/-- Definitional formula for `stencilWeightMatrix`. -/
theorem stencilWeightMatrix_def {D : ℕ} {ι : Type*} [DecidableEq ι]
    (h : ℝ) (x₀ : Fin D → ℝ) (rowAnchor : ι → Fin D → ℝ) :
    stencilWeightMatrix h x₀ rowAnchor =
      Matrix.diagonal (fun i ↦ stencilWeightEntry h x₀ (rowAnchor i)) := rfl

@[simp]
theorem stencilWeightMatrix_apply_same {D : ℕ} {ι : Type*} [DecidableEq ι]
    (h : ℝ) (x₀ : Fin D → ℝ) (rowAnchor : ι → Fin D → ℝ) (i : ι) :
    stencilWeightMatrix h x₀ rowAnchor i i = stencilWeightEntry h x₀ (rowAnchor i) := by
  simp [stencilWeightMatrix_def]

@[simp]
theorem stencilWeightMatrix_apply_ne {D : ℕ} {ι : Type*} [DecidableEq ι]
    (h : ℝ) (x₀ : Fin D → ℝ) (rowAnchor : ι → Fin D → ℝ) {i j : ι} (hij : i ≠ j) :
    stencilWeightMatrix h x₀ rowAnchor i j = 0 := by
  simp [stencilWeightMatrix_def, hij]

/-- Symmetry of the diagonal weighting matrix `stencilWeightMatrix`. -/
theorem stencilWeightMatrix_isSymm {D : ℕ} {ι : Type*} [DecidableEq ι]
    (h : ℝ) (x₀ : Fin D → ℝ) (rowAnchor : ι → Fin D → ℝ) :
    (stencilWeightMatrix h x₀ rowAnchor).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Positive definiteness of `stencilWeightMatrix` over any index type `[Fintype ι]`. -/
theorem stencilWeightMatrix_posDef {D : ℕ} {ι : Type*} [DecidableEq ι]
    (h : ℝ) (x₀ : Fin D → ℝ) (rowAnchor : ι → Fin D → ℝ) :
    (stencilWeightMatrix h x₀ rowAnchor).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ stencilWeightEntry_pos h x₀ (rowAnchor i)

/-- Invertibility (`IsUnit`) of `stencilWeightMatrix` over `[Fintype ι]`. -/
theorem stencilWeightMatrix_isUnit {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ) (x₀ : Fin D → ℝ) (rowAnchor : ι → Fin D → ℝ) :
    IsUnit (stencilWeightMatrix h x₀ rowAnchor) :=
  (stencilWeightMatrix_posDef h x₀ rowAnchor).isUnit

end NeighborsAndWeights

/-! ### 4. Discrete Flux-Divergence Operator and Exact Discrete Conservation -/

section DiscreteConservation

/-- Cell-volume discrete Laplacian $(\Delta_h \phi)_v = |\mathcal{V}_v|^{-1}
\sum_{f(v)} \mathcal{F}_{v, f}$ from a cell volume $|\mathcal{V}_v|$ and summed face fluxes. -/
noncomputable def discreteVolLaplacian (volVal faceFluxSum : ℝ) : ℝ :=
  volVal⁻¹ * faceFluxSum

/-- Definitional formula for `discreteVolLaplacian`. -/
theorem discreteVolLaplacian_def (volVal faceFluxSum : ℝ) :
    discreteVolLaplacian volVal faceFluxSum = volVal⁻¹ * faceFluxSum := rfl

/-- Volume-fraction-weighted ($\kappa_v$-weighted) discrete Laplacian
$(\kappa_v \Delta_h \phi)_v = h^{-D} \sum_{f(v)} \mathcal{F}_{v, f}$. -/
noncomputable def discreteKappaLaplacian (h : ℝ) (D : ℕ) (faceFluxSum : ℝ) : ℝ :=
  (h ^ D)⁻¹ * faceFluxSum

/-- Definitional formula for `discreteKappaLaplacian`. -/
theorem discreteKappaLaplacian_def (h : ℝ) (D : ℕ) (faceFluxSum : ℝ) :
    discreteKappaLaplacian h D faceFluxSum = (h ^ D)⁻¹ * faceFluxSum := rfl

/-- Exact scaling relation $\kappa_v (\Delta_h \phi)_v = (\kappa_v \Delta_h \phi)_v$ whenever
$|\mathcal{V}_v| \ne 0$. -/
theorem volFraction_mul_discreteVolLaplacian {D : ℕ} {Ωv : CutCellVolume D}
    (hΩ : Ωv.vol ≠ 0) (h : ℝ) (faceFluxSum : ℝ) :
    Ωv.volFraction h * discreteVolLaplacian Ωv.vol faceFluxSum =
      discreteKappaLaplacian h D faceFluxSum := by
  rw [CutCellVolume.volFraction_def, discreteVolLaplacian_def, discreteKappaLaplacian_def]
  calc Ωv.vol / h ^ D * (Ωv.vol⁻¹ * faceFluxSum)
      = (Ωv.vol * Ωv.vol⁻¹) * (h ^ D)⁻¹ * faceFluxSum := by ring
    _ = (h ^ D)⁻¹ * faceFluxSum := by rw [mul_inv_cancel₀ hΩ, one_mul]

/-- Exact cancellation of paired interior face fluxes under a fixed-point-free involution `flip`
with opposite flux `flux (flip e) = -flux e`. -/
theorem sum_involution_flux_eq_zero {E : Type*} [Fintype E] (flip : E → E)
    (hflip_inv : Function.Involutive flip) (flux : E → ℝ) (hanti : ∀ e, flux (flip e) = -flux e) :
    ∑ e : E, flux e = 0 := by
  have hbij : ∑ e : E, flux (flip e) = ∑ e : E, flux e :=
    Fintype.sum_bijective flip hflip_inv.bijective _ _ fun _ ↦ rfl
  have hneg : ∑ e : E, flux (flip e) = -∑ e : E, flux e := by
    simp only [hanti, Finset.sum_neg_distrib]
  linarith

/-- **Exact discrete flux-divergence conservation** over a finite mesh of cells `V`: if the
oriented faces of each cell `v` partition via `Equiv` into interior faces `E` (paired by an
involution `flip` with `intFlux (flip e) = -intFlux e`) and exterior boundary faces `B`, then the
volume-weighted sum of discrete Laplacians equals the total exterior boundary flux alone. -/
theorem sum_discreteVolLaplacian_eq_boundary_flux {V E B : Type*} [Fintype V]
    [Fintype B] (volVal : V → ℝ) (hvol : ∀ v, volVal v ≠ 0)
    (cellFace : V → Type*) [∀ v, Fintype (cellFace v)]
    (faceFlux : ∀ v, cellFace v → ℝ)
    (intFlux : E → ℝ) (bdyFlux : B → ℝ)
    (meshEquiv : (Σ v : V, cellFace v) ≃ E ⊕ B)
    (hflux : ∀ v j, faceFlux v j = Sum.elim intFlux bdyFlux (meshEquiv ⟨v, j⟩))
    (flip : E → E) (hflip_inv : Function.Involutive flip)
    (hanti : ∀ e, intFlux (flip e) = -intFlux e) :
    ∑ v : V, volVal v * discreteVolLaplacian (volVal v) (∑ j : cellFace v, faceFlux v j) =
      ∑ b : B, bdyFlux b := by
  classical
  have : Finite (E ⊕ B) := Finite.of_equiv _ meshEquiv
  have : Finite E := Finite.of_injective (@Sum.inl E B) Sum.inl_injective
  let _ : Fintype E := Fintype.ofFinite E
  have hcancel : ∀ v : V,
      volVal v * discreteVolLaplacian (volVal v) (∑ j : cellFace v, faceFlux v j) =
        ∑ j : cellFace v, faceFlux v j := fun v ↦ by
    rw [discreteVolLaplacian_def, ← mul_assoc, mul_inv_cancel₀ (hvol v), one_mul]
  calc ∑ v : V, volVal v * discreteVolLaplacian (volVal v) (∑ j : cellFace v, faceFlux v j)
      = ∑ v : V, ∑ j : cellFace v, faceFlux v j := Finset.sum_congr rfl fun v _ ↦ hcancel v
    _ = ∑ p : Σ v : V, cellFace v, faceFlux p.1 p.2 := (Fintype.sum_sigma' faceFlux).symm
    _ = ∑ p : Σ v : V, cellFace v, Sum.elim intFlux bdyFlux (meshEquiv p) :=
          Finset.sum_congr rfl fun p _ ↦ hflux p.1 p.2
    _ = ∑ u : E ⊕ B, Sum.elim intFlux bdyFlux u :=
          Fintype.sum_bijective meshEquiv meshEquiv.bijective _ _ fun _ ↦ rfl
    _ = (∑ e : E, intFlux e) + ∑ b : B, bdyFlux b := by
          rw [Fintype.sum_sum_type]; rfl
    _ = ∑ b : B, bdyFlux b := by
          rw [sum_involution_flux_eq_zero flip hflip_inv intFlux hanti, zero_add]

end DiscreteConservation

end Papers.arxiv_1411_4283
