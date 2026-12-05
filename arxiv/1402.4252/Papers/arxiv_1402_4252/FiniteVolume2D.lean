module

/- Source paper attribution (adapted work):
   Adapted from: José A. Carrillo, Alina Chertock, Yanghong Huang,
   "A Finite-Volume Method for Nonlinear Nonlocal Equations with a Gradient Flow Structure",
   arXiv:1402.4252v2, https://arxiv.org/abs/1402.4252, DOI 10.4208/cicp.160214.010814a.
   Copyright (c) 2014 José A. Carrillo, Alina Chertock, Yanghong Huang (retained under CC BY 3.0),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties (see
   Sections 5-6 of the license). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1402_4252.FiniteVolume1D

/-!
# Two-Dimensional Finite-Volume Scheme for Nonlinear Nonlocal Gradient Flows

Formalization of the 2D second-order positivity-preserving, entropy-dissipating finite-volume
method of Carrillo, Chertock, and Huang (`arXiv:1402.4252v2`, Subsection 2.2), building on
`Papers.arxiv_1402_4252.FiniteVolume1D`.

## Main declarations

- **2D Reconstruction & Limiter**: `reconstructedPoly2D`, `eastValue2D`, `westValue2D`,
  `northValue2D`, `southValue2D`, `reconstructedPoly2D_cellCenter`,
  `reconstructedPoly2D_eastMidpoint`, `reconstructedPoly2D_westMidpoint`,
  `reconstructedPoly2D_northMidpoint`, `reconstructedPoly2D_southMidpoint`,
  `tendsto_reconstructedPoly2D_east`, `tendsto_reconstructedPoly2D_west`,
  `tendsto_reconstructedPoly2D_north`, `tendsto_reconstructedPoly2D_south`, `cellAverageInt2D`,
  `cellAverageInt2D_reconstructedPoly2D`, `quarter_east_add_west_add_north_add_south_2D`,
  `adaptiveMinmodSlopeX2D`, `adaptiveMinmodSlopeY2D`, `adaptiveMinmodSlope2D_nonneg`,
  `firstOrderSlope2D`.
- **Semi-discrete 2D**: `discreteXi2D`, `discreteVelX2D`, `discreteVelY2D`, `upwindFluxX2D`,
  `upwindFluxY2D`, `semiDiscreteRHS2D`, `eval_reconstructedPoly2D_cellCenter`.
- **Positivity & SSP-RK3**: `forwardEulerStep2D`, `forwardEulerStep2D_upwind_eq`,
  `forwardEuler2D_nonneg`, `forwardEuler2D_nonneg_of_le_min_div`, `forwardEuler2D_nonneg_Icc`,
  `forwardEuler2D_nonneg_Icc_of_le_min_div`, `sum_forwardEulerStep2D_Icc_eq`,
  `firstOrderEuler2D_nonneg`, `firstOrderEuler2D_nonneg_of_le_min_div`,
  `firstOrderEuler2D_nonneg_quarter_cfl`, `firstOrderEuler2D_nonneg_quarter_cfl_of_le_min_div`,
  `semiDiscreteOp2D`, `semiDiscreteOp2DIcc`, `shuOsherRK3_2D_nonneg`,
  `shuOsherRK3_2D_nonneg_Icc`.
- **Entropy & Witnesses**: `discreteEntropy2D`, `discreteDissipation2D`,
  `discreteDissipation2DGlobalMin`, `discreteDissipation2DGlobalMin_le_discreteDissipation2D`,
  `discreteDissipation2D_nonneg`, `discreteEntropy2D_hasDerivAt_eq`,
  `discreteEntropy2D_hasDerivAt_le`, `discreteEntropy2D_hasDerivAt_nonpos`,
  `discreteVel2D_eq_zero_of_dissipation_zero`, `witness2D_positivity_and_mass`,
  `witness2D_strict_dissipation`.

## Source correspondence

`arxiv_preprint.tex` (Subsection 2.2, lines 373–509):
Equations (2.14)–(2.18), Remark 2.6, Theorem 2.7, and Theorem 2.8.
-/

@[expose] public section

namespace Papers.arxiv_1402_4252

open NumericalAnalysis.FiniteVolume

/-! ### 1. 2D Piecewise Linear Reconstruction and Adaptive Generalized Minmod Limiter -/

section Reconstruction2D

/-- 2D piecewise linear cell reconstruction on `C_{j,k}`:
`ρ j k + sx j k * (x - cellCenter dx j) + sy j k * (y - cellCenter dy k)`. -/
def reconstructedPoly2D (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) (x y : ℝ) : ℝ :=
  ρ j k + sx j k * (x - cellCenter dx j) + sy j k * (y - cellCenter dy k)
/-- East interface midpoint trace `ρ j k + (dx / 2) * sx j k`. -/
noncomputable def eastValue2D (ρ sx : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) : ℝ :=
  ρ j k + (dx / 2) * sx j k
/-- West interface midpoint trace `ρ j k - (dx / 2) * sx j k`. -/
noncomputable def westValue2D (ρ sx : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) : ℝ :=
  ρ j k - (dx / 2) * sx j k
/-- North interface midpoint trace `ρ j k + (dy / 2) * sy j k`. -/
noncomputable def northValue2D (ρ sy : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) : ℝ :=
  ρ j k + (dy / 2) * sy j k
/-- South interface midpoint trace `ρ j k - (dy / 2) * sy j k`. -/
noncomputable def southValue2D (ρ sy : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) : ℝ :=
  ρ j k - (dy / 2) * sy j k

theorem reconstructedPoly2D_def (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) (x y : ℝ) :
    reconstructedPoly2D ρ sx sy dx dy j k x y =
      ρ j k + sx j k * (x - cellCenter dx j) + sy j k * (y - cellCenter dy k) := rfl
theorem eastValue2D_def (ρ sx : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) :
    eastValue2D ρ sx dx j k = ρ j k + (dx / 2) * sx j k := rfl
theorem westValue2D_def (ρ sx : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) :
    westValue2D ρ sx dx j k = ρ j k - (dx / 2) * sx j k := rfl
theorem northValue2D_def (ρ sy : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) :
    northValue2D ρ sy dy j k = ρ j k + (dy / 2) * sy j k := rfl
theorem southValue2D_def (ρ sy : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) :
    southValue2D ρ sy dy j k = ρ j k - (dy / 2) * sy j k := rfl
/-- Reduction of `eastValue2D` to 1D row-slice `eastValue1D`. -/
theorem eastValue2D_eq_eastValue1D (ρ sx : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) :
    eastValue2D ρ sx dx j k = eastValue1D (fun i ↦ ρ i k) (fun i ↦ sx i k) dx j := by
  rw [eastValue2D_def, eastValue1D_def]
/-- Reduction of `westValue2D` to 1D row-slice `westValue1D`. -/
theorem westValue2D_eq_westValue1D (ρ sx : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) :
    westValue2D ρ sx dx j k = westValue1D (fun i ↦ ρ i k) (fun i ↦ sx i k) dx j := by
  rw [westValue2D_def, westValue1D_def]
/-- Reduction of `northValue2D` to 1D column-slice `eastValue1D`. -/
theorem northValue2D_eq_eastValue1D (ρ sy : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) :
    northValue2D ρ sy dy j k = eastValue1D (fun l ↦ ρ j l) (fun l ↦ sy j l) dy k := by
  rw [northValue2D_def, eastValue1D_def]
/-- Reduction of `southValue2D` to 1D column-slice `westValue1D`. -/
theorem southValue2D_eq_westValue1D (ρ sy : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) :
    southValue2D ρ sy dy j k = westValue1D (fun l ↦ ρ j l) (fun l ↦ sy j l) dy k := by
  rw [southValue2D_def, westValue1D_def]
@[simp, grind =]
theorem reconstructedPoly2D_cellCenter (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) :
    reconstructedPoly2D ρ sx sy dx dy j k (cellCenter dx j) (cellCenter dy k) = ρ j k := by
  simp [reconstructedPoly2D_def]
@[simp, grind =]
theorem reconstructedPoly2D_eastMidpoint (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) :
    reconstructedPoly2D ρ sx sy dx dy j k (cellRightEdge dx j) (cellCenter dy k) =
      eastValue2D ρ sx dx j k := by
  rw [reconstructedPoly2D_def, eastValue2D_def, cellRightEdge_def]; simp_rw [cellCenter_def]; ring
@[simp, grind =]
theorem reconstructedPoly2D_westMidpoint (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) :
    reconstructedPoly2D ρ sx sy dx dy j k (cellLeftEdge dx j) (cellCenter dy k) =
      westValue2D ρ sx dx j k := by
  rw [reconstructedPoly2D_def, westValue2D_def, cellLeftEdge_def]; simp_rw [cellCenter_def]; ring
@[simp, grind =]
theorem reconstructedPoly2D_northMidpoint (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) :
    reconstructedPoly2D ρ sx sy dx dy j k (cellCenter dx j) (cellRightEdge dy k) =
      northValue2D ρ sy dy j k := by
  rw [reconstructedPoly2D_def, northValue2D_def, cellRightEdge_def]; simp_rw [cellCenter_def]; ring
@[simp, grind =]
theorem reconstructedPoly2D_southMidpoint (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) :
    reconstructedPoly2D ρ sx sy dx dy j k (cellCenter dx j) (cellLeftEdge dy k) =
      southValue2D ρ sy dy j k := by
  rw [reconstructedPoly2D_def, southValue2D_def, cellLeftEdge_def]; simp_rw [cellCenter_def]; ring
@[simp, grind =] theorem eastValue2D_zero_slope (ρ : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) :
    eastValue2D ρ (fun _ _ ↦ 0) dx j k = ρ j k := by simp [eastValue2D_def]
@[simp, grind =] theorem westValue2D_zero_slope (ρ : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) :
    westValue2D ρ (fun _ _ ↦ 0) dx j k = ρ j k := by simp [westValue2D_def]
@[simp, grind =] theorem northValue2D_zero_slope (ρ : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) :
    northValue2D ρ (fun _ _ ↦ 0) dy j k = ρ j k := by simp [northValue2D_def]
@[simp, grind =] theorem southValue2D_zero_slope (ρ : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) :
    southValue2D ρ (fun _ _ ↦ 0) dy j k = ρ j k := by simp [southValue2D_def]

private lemma tendsto_reconstructedPoly2D_at (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ)
    {p : ℝ × ℝ} {v : ℝ} {s : Set (ℝ × ℝ)}
    (hv : reconstructedPoly2D ρ sx sy dx dy j k p.1 p.2 = v) :
    Filter.Tendsto (fun q : ℝ × ℝ ↦ reconstructedPoly2D ρ sx sy dx dy j k q.1 q.2)
      (nhdsWithin p s) (nhds v) := by
  have hc : Continuous (fun q : ℝ × ℝ ↦ reconstructedPoly2D ρ sx sy dx dy j k q.1 q.2) := by
    change Continuous fun q : ℝ × ℝ ↦
      ρ j k + sx j k * (q.1 - cellCenter dx j) + sy j k * (q.2 - cellCenter dy k)
    fun_prop
  exact hv ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
/-- Exact left-sided interface limit of `reconstructedPoly2D` at `(x_{j+1/2}, y_k)`. -/
theorem tendsto_reconstructedPoly2D_east (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ reconstructedPoly2D ρ sx sy dx dy j k p.1 p.2)
      (nhdsWithin (cellRightEdge dx j, cellCenter dy k) (Set.Iio (cellRightEdge dx j) ×ˢ Set.univ))
      (nhds (eastValue2D ρ sx dx j k)) :=
  tendsto_reconstructedPoly2D_at ρ sx sy dx dy j k (reconstructedPoly2D_eastMidpoint ..)
/-- Exact right-sided interface limit of `reconstructedPoly2D` at `(x_{j-1/2}, y_k)`. -/
theorem tendsto_reconstructedPoly2D_west (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ reconstructedPoly2D ρ sx sy dx dy j k p.1 p.2)
      (nhdsWithin (cellLeftEdge dx j, cellCenter dy k) (Set.Ioi (cellLeftEdge dx j) ×ˢ Set.univ))
      (nhds (westValue2D ρ sx dx j k)) :=
  tendsto_reconstructedPoly2D_at ρ sx sy dx dy j k (reconstructedPoly2D_westMidpoint ..)
/-- Exact bottom-sided interface limit of `reconstructedPoly2D` at `(x_j, y_{k+1/2})`. -/
theorem tendsto_reconstructedPoly2D_north (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ reconstructedPoly2D ρ sx sy dx dy j k p.1 p.2)
      (nhdsWithin (cellCenter dx j, cellRightEdge dy k) (Set.univ ×ˢ Set.Iio (cellRightEdge dy k)))
      (nhds (northValue2D ρ sy dy j k)) :=
  tendsto_reconstructedPoly2D_at ρ sx sy dx dy j k (reconstructedPoly2D_northMidpoint ..)
/-- Exact top-sided interface limit of `reconstructedPoly2D` at `(x_j, y_{k-1/2})`. -/
theorem tendsto_reconstructedPoly2D_south (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ) (j k : ℤ) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ reconstructedPoly2D ρ sx sy dx dy j k p.1 p.2)
      (nhdsWithin (cellCenter dx j, cellLeftEdge dy k) (Set.univ ×ˢ Set.Ioi (cellLeftEdge dy k)))
      (nhds (southValue2D ρ sy dy j k)) :=
  tendsto_reconstructedPoly2D_at ρ sx sy dx dy j k (reconstructedPoly2D_southMidpoint ..)
/-- Exact 2D cell average over `C_{j,k}` via iterated interval integration. -/
noncomputable def cellAverageInt2D (dx dy : ℝ) (u : ℝ → ℝ → ℝ) (j k : ℤ) : ℝ :=
  (dx * dy)⁻¹ * ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
    ∫ y in cellLeftEdge dy k..cellRightEdge dy k, u x y
theorem cellAverageInt2D_def (dx dy : ℝ) (u : ℝ → ℝ → ℝ) (j k : ℤ) :
    cellAverageInt2D dx dy u j k = (dx * dy)⁻¹ *
      ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
        ∫ y in cellLeftEdge dy k..cellRightEdge dy k, u x y := rfl
/-- Reduction of `cellAverageInt2D` to iterated 1D `cellAverageInt`. -/
theorem cellAverageInt2D_eq_iterated (dx dy : ℝ) (u : ℝ → ℝ → ℝ) (j k : ℤ) :
    cellAverageInt2D dx dy u j k = cellAverageInt dx (fun x ↦ cellAverageInt dy (u x) k) j := by
  rw [cellAverageInt2D_def, cellAverageInt_def]; simp_rw [cellAverageInt_def, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, ← mul_inv]
/-- Exact 2D cell average of `reconstructedPoly2D` over cell `(j, k)` equals `ρ j k`
for `dx ≠ 0` and `dy ≠ 0`. -/
theorem cellAverageInt2D_reconstructedPoly2D {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ρ sx sy : ℤ → ℤ → ℝ) (j k : ℤ) :
    cellAverageInt2D dx dy (reconstructedPoly2D ρ sx sy dx dy j k) j k = ρ j k := by
  rw [cellAverageInt2D_eq_iterated]
  have hy : ∀ x : ℝ, cellAverageInt dy (fun y ↦ reconstructedPoly2D ρ sx sy dx dy j k x y) k =
      reconstructedPoly1D (fun i ↦ ρ i k) (fun i ↦ sx i k) dx j x := fun x ↦ by
    have hfun : (fun y ↦ reconstructedPoly2D ρ sx sy dx dy j k x y) =
        reconstructedPoly1D (fun _ ↦ reconstructedPoly1D (fun i ↦ ρ i k) (fun i ↦ sx i k) dx j x)
          (fun _ ↦ sy j k) dy k := by
      ext y; rw [reconstructedPoly2D_def, reconstructedPoly1D_def, reconstructedPoly1D_def]
    rw [hfun, cellAverageInt_reconstructedPoly1D hdy]
  simp_rw [hy]; exact cellAverageInt_reconstructedPoly1D hdx (fun i ↦ ρ i k) (fun i ↦ sx i k) j
/-- Horizontal trace average identity `(ρ^E + ρ^W) / 2 = ρ`. -/
theorem half_east_add_west_2D (ρ sx : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) :
    (eastValue2D ρ sx dx j k + westValue2D ρ sx dx j k) / 2 = ρ j k := by
  rw [eastValue2D_def, westValue2D_def]; ring
/-- Vertical trace average identity `(ρ^N + ρ^S) / 2 = ρ`. -/
theorem half_north_add_south_2D (ρ sy : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) :
    (northValue2D ρ sy dy j k + southValue2D ρ sy dy j k) / 2 = ρ j k := by
  rw [northValue2D_def, southValue2D_def]; ring
/-- 2D cell-average consistency identity `(ρ^E + ρ^W + ρ^N + ρ^S) / 4 = ρ`. -/
theorem quarter_east_add_west_add_north_add_south_2D (ρ sx sy : ℤ → ℤ → ℝ) (dx dy : ℝ)
    (j k : ℤ) :
    (eastValue2D ρ sx dx j k + westValue2D ρ sx dx j k +
      northValue2D ρ sy dy j k + southValue2D ρ sy dy j k) / 4 = ρ j k := by
  rw [eastValue2D_def, westValue2D_def, northValue2D_def, southValue2D_def]; ring
/-- Adaptive generalized minmod slope in the `x`-direction, applied along each row slice. -/
noncomputable def adaptiveMinmodSlopeX2D (θ dx : ℝ) (ρ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  adaptiveMinmodSlope1D θ dx (fun i ↦ ρ i k) j
/-- Adaptive generalized minmod slope in the `y`-direction, applied along each column slice. -/
noncomputable def adaptiveMinmodSlopeY2D (θ dy : ℝ) (ρ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  adaptiveMinmodSlope1D θ dy (fun l ↦ ρ j l) k
theorem adaptiveMinmodSlopeX2D_def (θ dx : ℝ) (ρ : ℤ → ℤ → ℝ) (j k : ℤ) :
    adaptiveMinmodSlopeX2D θ dx ρ j k = adaptiveMinmodSlope1D θ dx (fun i ↦ ρ i k) j := rfl
theorem adaptiveMinmodSlopeY2D_def (θ dy : ℝ) (ρ : ℤ → ℤ → ℝ) (j k : ℤ) :
    adaptiveMinmodSlopeY2D θ dy ρ j k = adaptiveMinmodSlope1D θ dy (fun l ↦ ρ j l) k := rfl
/-- Positivity preservation of `adaptiveMinmodSlopeX2D` and `adaptiveMinmodSlopeY2D`
for `0 < dx`, `0 < dy`, and `0 ≤ θ ≤ 2`. -/
theorem adaptiveMinmodSlope2D_nonneg {θ dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) {ρ : ℤ → ℤ → ℝ} {j k : ℤ}
    (hW : 0 ≤ ρ (j - 1) k) (hC : 0 ≤ ρ j k) (hE : 0 ≤ ρ (j + 1) k)
    (hS : 0 ≤ ρ j (k - 1)) (hN : 0 ≤ ρ j (k + 1)) :
    0 ≤ eastValue2D ρ (adaptiveMinmodSlopeX2D θ dx ρ) dx j k ∧
      0 ≤ westValue2D ρ (adaptiveMinmodSlopeX2D θ dx ρ) dx j k ∧
      0 ≤ northValue2D ρ (adaptiveMinmodSlopeY2D θ dy ρ) dy j k ∧
      0 ≤ southValue2D ρ (adaptiveMinmodSlopeY2D θ dy ρ) dy j k := by
  have hx := adaptiveMinmodSlope1D_nonneg (ρ := fun i ↦ ρ i k) (j := j) hdx hθ0 hθ2 hW hC hE
  have hy := adaptiveMinmodSlope1D_nonneg (ρ := fun l ↦ ρ j l) (j := k) hdy hθ0 hθ2 hS hC hN
  rw [eastValue2D_eq_eastValue1D, westValue2D_eq_westValue1D,
    northValue2D_eq_eastValue1D, southValue2D_eq_westValue1D]
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩
/-- First-order piecewise constant 2D slope `0`. -/
def firstOrderSlope2D : ℤ → ℤ → ℝ := fun _ _ ↦ 0
theorem firstOrderSlope2D_def : firstOrderSlope2D = fun _ _ ↦ (0 : ℝ) := rfl
@[simp, grind =] theorem firstOrderSlope2D_apply (j k : ℤ) : firstOrderSlope2D j k = 0 := rfl
@[simp, grind =] theorem reconstructedPoly2D_firstOrderSlope2D (ρ : ℤ → ℤ → ℝ) (dx dy : ℝ)
    (j k : ℤ) (x y : ℝ) :
    reconstructedPoly2D ρ firstOrderSlope2D firstOrderSlope2D dx dy j k x y = ρ j k := by
  simp [reconstructedPoly2D_def]
@[simp, grind =] theorem eastValue2D_firstOrderSlope2D (ρ : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) :
    eastValue2D ρ firstOrderSlope2D dx j k = ρ j k := by simp [eastValue2D_def]
@[simp, grind =] theorem westValue2D_firstOrderSlope2D (ρ : ℤ → ℤ → ℝ) (dx : ℝ) (j k : ℤ) :
    westValue2D ρ firstOrderSlope2D dx j k = ρ j k := by simp [westValue2D_def]
@[simp, grind =] theorem northValue2D_firstOrderSlope2D (ρ : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) :
    northValue2D ρ firstOrderSlope2D dy j k = ρ j k := by simp [northValue2D_def]
@[simp, grind =] theorem southValue2D_firstOrderSlope2D (ρ : ℤ → ℤ → ℝ) (dy : ℝ) (j k : ℤ) :
    southValue2D ρ firstOrderSlope2D dy j k = ρ j k := by simp [southValue2D_def]
/-- Nonnegativity of all four first-order traces whenever `0 ≤ ρ j k`. -/
theorem firstOrderSlope2D_nonneg_values {ρ : ℤ → ℤ → ℝ} {j k : ℤ} (hρ : 0 ≤ ρ j k)
    (dx dy : ℝ) :
    0 ≤ eastValue2D ρ firstOrderSlope2D dx j k ∧
      0 ≤ westValue2D ρ firstOrderSlope2D dx j k ∧
      0 ≤ northValue2D ρ firstOrderSlope2D dy j k ∧
      0 ≤ southValue2D ρ firstOrderSlope2D dy j k := by simp [hρ]

end Reconstruction2D

/-! ### 2. 2D Numerical Fluxes, Discrete Chemical Potential, and Semi-Discrete Scheme -/

section SemiDiscreteScheme2D

/-- Discrete 2D chemical potential
`ξ_{j,k} = Δx Δy ∑_{i,l} W_{j-i,k-l} ρ_{i,l} + H'(ρ_{j,k}) + V(x_j, y_k)`. -/
def discreteXi2D (Mx My : ℕ) (dx dy : ℝ) (W : ℤ → ℤ → ℝ) (H' : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (ρ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  dx * dy * (∑ i ∈ Finset.Icc (-(Mx : ℤ)) Mx,
      ∑ l ∈ Finset.Icc (-(My : ℤ)) My, W (j - i) (k - l) * ρ i l) +
    H' (ρ j k) + V (cellCenter dx j) (cellCenter dy k)
/-- Discrete horizontal interface velocity `u_{j+1/2,k} = -(ξ_{j+1,k} - ξ_{j,k}) / Δx`. -/
noncomputable def discreteVelX2D (dx : ℝ) (ξ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  -(ξ (j + 1) k - ξ j k) / dx
/-- Discrete vertical interface velocity `v_{j,k+1/2} = -(ξ_{j,k+1} - ξ_{j,k}) / Δy`. -/
noncomputable def discreteVelY2D (dy : ℝ) (ξ : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  -(ξ j (k + 1) - ξ j k) / dy
/-- Upwind numerical flux in the `x`-direction:
`F^x_{j+1/2,k} = u_{j+1/2,k}⁺ ρ_{j,k}^E + u_{j+1/2,k}⁻ ρ_{j+1,k}^W`. -/
def upwindFluxX2D (u ρE ρW : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  posPart (u j k) * ρE j k + negPart (u j k) * ρW (j + 1) k
/-- Upwind numerical flux in the `y`-direction:
`F^y_{j,k+1/2} = v_{j,k+1/2}⁺ ρ_{j,k}^N + v_{j,k+1/2}⁻ ρ_{j,k+1}^S`. -/
def upwindFluxY2D (v ρN ρS : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  posPart (v j k) * ρN j k + negPart (v j k) * ρS j (k + 1)
/-- Semi-discrete 2D finite-volume right-hand side
`-(F^x_{j+1/2,k} - F^x_{j-1/2,k}) / Δx - (F^y_{j,k+1/2} - F^y_{j,k-1/2}) / Δy`. -/
noncomputable def semiDiscreteRHS2D (dx dy : ℝ) (Fx Fy : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  -(Fx j k - Fx (j - 1) k) / dx - (Fy j k - Fy j (k - 1)) / dy

theorem discreteXi2D_def (Mx My : ℕ) (dx dy : ℝ) (W : ℤ → ℤ → ℝ) (H' : ℝ → ℝ)
    (V : ℝ → ℝ → ℝ) (ρ : ℤ → ℤ → ℝ) (j k : ℤ) :
    discreteXi2D Mx My dx dy W H' V ρ j k =
      dx * dy * (∑ i ∈ Finset.Icc (-(Mx : ℤ)) Mx,
          ∑ l ∈ Finset.Icc (-(My : ℤ)) My, W (j - i) (k - l) * ρ i l) +
        H' (ρ j k) + V (cellCenter dx j) (cellCenter dy k) := rfl
theorem discreteVelX2D_def (dx : ℝ) (ξ : ℤ → ℤ → ℝ) (j k : ℤ) :
    discreteVelX2D dx ξ j k = -(ξ (j + 1) k - ξ j k) / dx := rfl
theorem discreteVelY2D_def (dy : ℝ) (ξ : ℤ → ℤ → ℝ) (j k : ℤ) :
    discreteVelY2D dy ξ j k = -(ξ j (k + 1) - ξ j k) / dy := rfl
theorem upwindFluxX2D_def (u ρE ρW : ℤ → ℤ → ℝ) (j k : ℤ) :
    upwindFluxX2D u ρE ρW j k = posPart (u j k) * ρE j k + negPart (u j k) * ρW (j + 1) k := rfl
theorem upwindFluxY2D_def (v ρN ρS : ℤ → ℤ → ℝ) (j k : ℤ) :
    upwindFluxY2D v ρN ρS j k = posPart (v j k) * ρN j k + negPart (v j k) * ρS j (k + 1) := rfl
theorem semiDiscreteRHS2D_def (dx dy : ℝ) (Fx Fy : ℤ → ℤ → ℝ) (j k : ℤ) :
    semiDiscreteRHS2D dx dy Fx Fy j k =
      -(Fx j k - Fx (j - 1) k) / dx - (Fy j k - Fy j (k - 1)) / dy := rfl
/-- Reduction of `upwindFluxX2D` to 1D row-slice `upwindFlux1D`. -/
theorem upwindFluxX2D_eq_upwindFlux1D (u ρE ρW : ℤ → ℤ → ℝ) (j k : ℤ) :
    upwindFluxX2D u ρE ρW j k =
      upwindFlux1D (fun i ↦ u i k) (fun i ↦ ρE i k) (fun i ↦ ρW i k) j := by
  rw [upwindFluxX2D_def, upwindFlux1D_def]
/-- Reduction of `upwindFluxY2D` to 1D column-slice `upwindFlux1D`. -/
theorem upwindFluxY2D_eq_upwindFlux1D (v ρN ρS : ℤ → ℤ → ℝ) (j k : ℤ) :
    upwindFluxY2D v ρN ρS j k =
      upwindFlux1D (fun l ↦ v j l) (fun l ↦ ρN j l) (fun l ↦ ρS j l) k := by
  rw [upwindFluxY2D_def, upwindFlux1D_def]
@[simp] theorem discreteVelX2D_const (dx c : ℝ) (j k : ℤ) :
    discreteVelX2D dx (fun _ _ ↦ c) j k = 0 := by simp [discreteVelX2D_def]
@[simp] theorem discreteVelY2D_const (dy c : ℝ) (j k : ℤ) :
    discreteVelY2D dy (fun _ _ ↦ c) j k = 0 := by simp [discreteVelY2D_def]
@[simp, grind =] theorem upwindFluxX2D_zero_vel (ρE ρW : ℤ → ℤ → ℝ) (j k : ℤ) :
    upwindFluxX2D (fun _ _ ↦ 0) ρE ρW j k = 0 := by simp [upwindFluxX2D_def]
@[simp, grind =] theorem upwindFluxY2D_zero_vel (ρN ρS : ℤ → ℤ → ℝ) (j k : ℤ) :
    upwindFluxY2D (fun _ _ ↦ 0) ρN ρS j k = 0 := by simp [upwindFluxY2D_def]
@[simp] theorem semiDiscreteRHS2D_const_flux (dx dy cx cy : ℝ) (j k : ℤ) :
    semiDiscreteRHS2D dx dy (fun _ _ ↦ cx) (fun _ _ ↦ cy) j k = 0 := by
  simp [semiDiscreteRHS2D_def]
/-- Exact cell-center evaluation of `H'` on the 2D piecewise linear cell reconstruction. -/
theorem eval_reconstructedPoly2D_cellCenter (H' : ℝ → ℝ) (ρ sx sy : ℤ → ℤ → ℝ)
    (dx dy : ℝ) (j k : ℤ) :
    H' (reconstructedPoly2D ρ sx sy dx dy j k (cellCenter dx j) (cellCenter dy k)) =
      H' (ρ j k) := by rw [reconstructedPoly2D_cellCenter]

end SemiDiscreteScheme2D

/-! ### 3. 2D Positivity Preservation, Conservation, and SSP-RK3 -/

section PositivityAndSSPRK3_2D

/-- Explicit 2D forward Euler update
`ρ_{j,k}^{n+1} = ρ_{j,k}^n - (dt/dx)(F^x_{j,k} - F^x_{j-1,k}) - (dt/dy)(F^y_{j,k} - F^y_{j,k-1})`.
-/
noncomputable def forwardEulerStep2D (dt dx dy : ℝ) (ρ Fx Fy : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  ρ j k - (dt / dx) * (Fx j k - Fx (j - 1) k) - (dt / dy) * (Fy j k - Fy j (k - 1))
theorem forwardEulerStep2D_def (dt dx dy : ℝ) (ρ Fx Fy : ℤ → ℤ → ℝ) (j k : ℤ) :
    forwardEulerStep2D dt dx dy ρ Fx Fy j k =
      ρ j k - (dt / dx) * (Fx j k - Fx (j - 1) k) - (dt / dy) * (Fy j k - Fy j (k - 1)) := rfl
@[simp, grind =] theorem forwardEulerStep2D_zero_dt (dx dy : ℝ) (ρ Fx Fy : ℤ → ℤ → ℝ) (j k : ℤ) :
    forwardEulerStep2D 0 dx dy ρ Fx Fy j k = ρ j k := by simp [forwardEulerStep2D_def]
/-- Exact 8-term convex-combination identity for a 2D forward Euler upwind step. -/
theorem forwardEulerStep2D_upwind_eq {dt dx dy : ℝ} {ρ u v ρE ρW ρN ρS : ℤ → ℤ → ℝ} {j k : ℤ}
    (havg : (ρE j k + ρW j k + ρN j k + ρS j k) / 4 = ρ j k) :
    forwardEulerStep2D dt dx dy ρ (upwindFluxX2D u ρE ρW) (upwindFluxY2D v ρN ρS) j k =
      (dt / dx) * posPart (u (j - 1) k) * ρE (j - 1) k +
        (1 / 4 - (dt / dx) * posPart (u j k)) * ρE j k +
        (1 / 4 + (dt / dx) * negPart (u (j - 1) k)) * ρW j k +
        (-((dt / dx) * negPart (u j k))) * ρW (j + 1) k +
        (dt / dy) * posPart (v j (k - 1)) * ρN j (k - 1) +
        (1 / 4 - (dt / dy) * posPart (v j k)) * ρN j k +
        (1 / 4 + (dt / dy) * negPart (v j (k - 1))) * ρS j k +
        (-((dt / dy) * negPart (v j k))) * ρS j (k + 1) := by
  rw [forwardEulerStep2D_def, ← havg, upwindFluxX2D_def, upwindFluxX2D_def,
    upwindFluxY2D_def, upwindFluxY2D_def, sub_add_cancel, sub_add_cancel]; ring

private lemma forwardEuler2D_half_nonneg_step {lam a ρEm ρE ρW ρWp um u : ℝ}
    (hlam : 0 ≤ lam) (hlam_a : lam * a ≤ 1 / 4) (hEm : 0 ≤ ρEm) (hEc : 0 ≤ ρE)
    (hWc : 0 ≤ ρW) (hWp : 0 ≤ ρWp) (hum : -negPart um ≤ a) (hu : posPart u ≤ a) :
    0 ≤ lam * posPart um * ρEm + (1 / 4 - lam * posPart u) * ρE +
      (1 / 4 + lam * negPart um) * ρW + (-(lam * negPart u)) * ρWp :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hlam (posPart_nonneg _)) hEm)
    (mul_nonneg (by linarith [mul_le_mul_of_nonneg_left hu hlam, hlam_a]) hEc))
    (mul_nonneg (by linarith [mul_le_mul_of_nonneg_left hum hlam, hlam_a]) hWc))
    (mul_nonneg (by rw [← mul_neg]; exact mul_nonneg hlam (neg_nonneg.mpr (negPart_nonpos _))) hWp)

/-- 2D Positivity Preservation on `ℤ × ℤ` under CFL bounds `4 * a * dt ≤ dx` and `4 * b * dt ≤ dy`.
-/
theorem forwardEuler2D_nonneg {dt dx dy a b : ℝ} {ρ u v ρE ρW ρN ρS : ℤ → ℤ → ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (havg : ∀ j k, (ρE j k + ρW j k + ρN j k + ρS j k) / 4 = ρ j k)
    (hE : ∀ j k, 0 ≤ ρE j k) (hW : ∀ j k, 0 ≤ ρW j k)
    (hN : ∀ j k, 0 ≤ ρN j k) (hS : ∀ j k, 0 ≤ ρS j k)
    (hu : ∀ j k, posPart (u j k) ≤ a ∧ -negPart (u j k) ≤ a)
    (hv : ∀ j k, posPart (v j k) ≤ b ∧ -negPart (v j k) ≤ b)
    (hcflx : 4 * a * dt ≤ dx) (hcfly : 4 * b * dt ≤ dy) :
    ∀ j k, 0 ≤ forwardEulerStep2D dt dx dy ρ (upwindFluxX2D u ρE ρW)
      (upwindFluxY2D v ρN ρS) j k := fun j k ↦ by
  rw [forwardEulerStep2D_upwind_eq (havg j k), add_assoc, add_assoc, add_assoc]
  have hx := forwardEuler2D_half_nonneg_step (div_nonneg hdt hdx.le)
    (by rw [div_mul_eq_mul_div, div_le_div_iff₀ hdx (by norm_num : (0 : ℝ) < 4)]; linarith)
    (hE (j - 1) k) (hE j k) (hW j k) (hW (j + 1) k) (hu (j - 1) k).2 (hu j k).1
  have hy := forwardEuler2D_half_nonneg_step (div_nonneg hdt hdy.le)
    (by rw [div_mul_eq_mul_div, div_le_div_iff₀ hdy (by norm_num : (0 : ℝ) < 4)]; linarith)
    (hN j (k - 1)) (hN j k) (hS j k) (hS j (k + 1)) (hv j (k - 1)).2 (hv j k).1
  linarith
/-- Division-form corollary of `forwardEuler2D_nonneg` for `0 < a`, `0 < b`, and
`dt ≤ min (dx / (4 * a)) (dy / (4 * b))`. -/
theorem forwardEuler2D_nonneg_of_le_min_div {dt dx dy a b : ℝ} {ρ u v ρE ρW ρN ρS : ℤ → ℤ → ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt) (ha : 0 < a) (hb : 0 < b)
    (havg : ∀ j k, (ρE j k + ρW j k + ρN j k + ρS j k) / 4 = ρ j k)
    (hE : ∀ j k, 0 ≤ ρE j k) (hW : ∀ j k, 0 ≤ ρW j k)
    (hN : ∀ j k, 0 ≤ ρN j k) (hS : ∀ j k, 0 ≤ ρS j k)
    (hu : ∀ j k, posPart (u j k) ≤ a ∧ -negPart (u j k) ≤ a)
    (hv : ∀ j k, posPart (v j k) ≤ b ∧ -negPart (v j k) ≤ b)
    (hcfl : dt ≤ min (dx / (4 * a)) (dy / (4 * b))) :
    ∀ j k, 0 ≤ forwardEulerStep2D dt dx dy ρ (upwindFluxX2D u ρE ρW)
      (upwindFluxY2D v ρN ρS) j k :=
  forwardEuler2D_nonneg hdx hdy hdt havg hE hW hN hS hu hv
    (by linarith [(le_div_iff₀ (by positivity)).mp (hcfl.trans (min_le_left _ _))])
    (by linarith [(le_div_iff₀ (by positivity)).mp (hcfl.trans (min_le_right _ _))])
/-- 2D Positivity Preservation on `Finset.Icc (-Mx) Mx ×ˢ Finset.Icc (-My) My`
under discrete no-flux boundary conditions. -/
theorem forwardEuler2D_nonneg_Icc {Mx My : ℕ} {dt dx dy a b : ℝ}
    {ρ u v ρE ρW ρN ρS Fx Fy : ℤ → ℤ → ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (hFxL : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx (-(Mx : ℤ) - 1) k = 0)
    (hFxR : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx Mx k = 0)
    (hFyB : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy j (-(My : ℤ) - 1) = 0)
    (hFyT : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy j My = 0)
    (hFx_int : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      Fx j k = upwindFluxX2D u ρE ρW j k)
    (hFy_int : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      Fy j k = upwindFluxY2D v ρN ρS j k)
    (havg : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      (ρE j k + ρW j k + ρN j k + ρS j k) / 4 = ρ j k)
    (hE : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My, 0 ≤ ρE j k)
    (hW : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My, 0 ≤ ρW j k)
    (hN : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My, 0 ≤ ρN j k)
    (hS : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My, 0 ≤ ρS j k)
    (hu : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      posPart (u j k) ≤ a ∧ -negPart (u j k) ≤ a)
    (hv : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      posPart (v j k) ≤ b ∧ -negPart (v j k) ≤ b)
    (hcflx : 4 * a * dt ≤ dx) (hcfly : 4 * b * dt ≤ dy) :
    ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      0 ≤ forwardEulerStep2D dt dx dy ρ Fx Fy j k := by
  intro j hj k hk
  have hsplit : forwardEulerStep2D dt dx dy ρ Fx Fy j k =
      (1 / 2 : ℝ) * forwardEulerStep1D (2 * dt) dx (fun i ↦ (ρE i k + ρW i k) / 2)
          (fun i ↦ Fx i k) j +
        (1 / 2 : ℝ) * forwardEulerStep1D (2 * dt) dy (fun l ↦ (ρN j l + ρS j l) / 2)
          (fun l ↦ Fy j l) k := by
    rw [forwardEulerStep2D_def, forwardEulerStep1D_def, forwardEulerStep1D_def, ← havg j hj k hk]
    ring
  have hx := forwardEuler1D_nonneg_Icc (M := Mx) (dt := 2 * dt) (dx := dx) (a := a)
    (ρ := fun i ↦ (ρE i k + ρW i k) / 2) (u := fun i ↦ u i k) (ρE := fun i ↦ ρE i k)
    (ρW := fun i ↦ ρW i k) (F := fun i ↦ Fx i k) hdx (by positivity) (hFxL k hk) (hFxR k hk)
    (fun i hi ↦ (hFx_int i hi k hk).trans (upwindFluxX2D_eq_upwindFlux1D u ρE ρW i k))
    (fun _ _ ↦ rfl) (fun i hi ↦ hE i hi k hk) (fun i hi ↦ hW i hi k hk)
    (fun i hi ↦ hu i hi k hk) (by linarith) j hj
  have hy := forwardEuler1D_nonneg_Icc (M := My) (dt := 2 * dt) (dx := dy) (a := b)
    (ρ := fun l ↦ (ρN j l + ρS j l) / 2) (u := fun l ↦ v j l) (ρE := fun l ↦ ρN j l)
    (ρW := fun l ↦ ρS j l) (F := fun l ↦ Fy j l) hdy (by positivity) (hFyB j hj) (hFyT j hj)
    (fun l hl ↦ (hFy_int j hj l hl).trans (upwindFluxY2D_eq_upwindFlux1D v ρN ρS j l))
    (fun _ _ ↦ rfl) (fun l hl ↦ hN j hj l hl) (fun l hl ↦ hS j hj l hl)
    (fun l hl ↦ hv j hj l hl) (by linarith) k hk
  rw [hsplit]; exact add_nonneg (mul_nonneg (by norm_num) hx) (mul_nonneg (by norm_num) hy)
/-- Division-form corollary of `forwardEuler2D_nonneg_Icc`. -/
theorem forwardEuler2D_nonneg_Icc_of_le_min_div {Mx My : ℕ} {dt dx dy a b : ℝ}
    {ρ u v ρE ρW ρN ρS Fx Fy : ℤ → ℤ → ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt)
    (ha : 0 < a) (hb : 0 < b) (hFxL : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx (-(Mx : ℤ) - 1) k = 0)
    (hFxR : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx Mx k = 0)
    (hFyB : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy j (-(My : ℤ) - 1) = 0)
    (hFyT : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy j My = 0)
    (hFx_int : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      Fx j k = upwindFluxX2D u ρE ρW j k)
    (hFy_int : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      Fy j k = upwindFluxY2D v ρN ρS j k)
    (havg : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      (ρE j k + ρW j k + ρN j k + ρS j k) / 4 = ρ j k)
    (hE : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My, 0 ≤ ρE j k)
    (hW : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My, 0 ≤ ρW j k)
    (hN : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My, 0 ≤ ρN j k)
    (hS : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My, 0 ≤ ρS j k)
    (hu : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      posPart (u j k) ≤ a ∧ -negPart (u j k) ≤ a)
    (hv : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      posPart (v j k) ≤ b ∧ -negPart (v j k) ≤ b)
    (hcfl : dt ≤ min (dx / (4 * a)) (dy / (4 * b))) :
    ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      0 ≤ forwardEulerStep2D dt dx dy ρ Fx Fy j k :=
  forwardEuler2D_nonneg_Icc hdx hdy hdt hFxL hFxR hFyB hFyT hFx_int hFy_int havg hE hW hN hS
    hu hv (by linarith [(le_div_iff₀ (by positivity)).mp (hcfl.trans (min_le_left _ _))])
    (by linarith [(le_div_iff₀ (by positivity)).mp (hcfl.trans (min_le_right _ _))])
/-- Exact 2D discrete mass conservation over `Finset.Icc (-Mx) Mx ×ˢ Finset.Icc (-My) My`
under discrete no-flux boundary conditions. -/
theorem sum_forwardEulerStep2D_Icc_eq (Mx My : ℕ) (dt dx dy : ℝ) (ρ Fx Fy : ℤ → ℤ → ℝ)
    (hFxL : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx (-(Mx : ℤ) - 1) k = 0)
    (hFxR : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx Mx k = 0)
    (hFyB : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy j (-(My : ℤ) - 1) = 0)
    (hFyT : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy j My = 0) :
    ∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
        forwardEulerStep2D dt dx dy ρ Fx Fy p.1 p.2 =
      ∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My, ρ p.1 p.2 := by
  simp_rw [forwardEulerStep2D_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hx0 : ∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
      (Fx p.1 p.2 - Fx (p.1 - 1) p.2) = 0 := by
    rw [Finset.sum_product_right]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [sum_Icc_sub_pred_int (fun j ↦ Fx j k) (by omega), hFxR k hk, hFxL k hk, sub_self]
  have hy0 : ∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
      (Fy p.1 p.2 - Fy p.1 (p.2 - 1)) = 0 := by
    rw [Finset.sum_product]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [sum_Icc_sub_pred_int (fun k ↦ Fy j k) (by omega), hFyT j hj, hFyB j hj, sub_self]
  rw [hx0, hy0, mul_zero, mul_zero, sub_zero, sub_zero]
/-- Sharp first-order 2D positivity preservation under `2 * a * dt ≤ dx` and `2 * b * dt ≤ dy`
where `posPart (u j k) - negPart (u (j - 1) k) ≤ a` and
`posPart (v j k) - negPart (v j (k - 1)) ≤ b`. -/
theorem firstOrderEuler2D_nonneg {dt dx dy a b : ℝ} {ρ u v : ℤ → ℤ → ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt) (hρ : ∀ j k, 0 ≤ ρ j k)
    (hu : ∀ j k, posPart (u j k) - negPart (u (j - 1) k) ≤ a)
    (hv : ∀ j k, posPart (v j k) - negPart (v j (k - 1)) ≤ b)
    (hcflx : 2 * a * dt ≤ dx) (hcfly : 2 * b * dt ≤ dy) :
    ∀ j k, 0 ≤ forwardEulerStep2D dt dx dy ρ (upwindFluxX2D u ρ ρ) (upwindFluxY2D v ρ ρ)
      j k := fun j k ↦ by
  rw [forwardEulerStep2D_def, upwindFluxX2D_def, upwindFluxX2D_def, upwindFluxY2D_def,
    upwindFluxY2D_def, sub_add_cancel, sub_add_cancel]
  have hid : ρ j k - (dt / dx) * (posPart (u j k) * ρ j k + negPart (u j k) * ρ (j + 1) k -
        (posPart (u (j - 1) k) * ρ (j - 1) k + negPart (u (j - 1) k) * ρ j k)) -
      (dt / dy) * (posPart (v j k) * ρ j k + negPart (v j k) * ρ j (k + 1) -
        (posPart (v j (k - 1)) * ρ j (k - 1) + negPart (v j (k - 1)) * ρ j k)) =
      (dt / dx) * posPart (u (j - 1) k) * ρ (j - 1) k +
        (-((dt / dx) * negPart (u j k))) * ρ (j + 1) k +
        (dt / dy) * posPart (v j (k - 1)) * ρ j (k - 1) +
        (-((dt / dy) * negPart (v j k))) * ρ j (k + 1) +
        (1 - (dt / dx) * (posPart (u j k) - negPart (u (j - 1) k)) -
          (dt / dy) * (posPart (v j k) - negPart (v j (k - 1)))) * ρ j k := by ring
  have hlamx : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hlamy : 0 ≤ dt / dy := div_nonneg hdt hdy.le
  have hlamx_a : (dt / dx) * a ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hdx zero_lt_two]; linarith
  have hlamy_b : (dt / dy) * b ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hdy zero_lt_two]; linarith
  rw [hid]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg hlamx (posPart_nonneg _)) (hρ (j - 1) k))
    (mul_nonneg (by rw [← mul_neg]; exact mul_nonneg hlamx (neg_nonneg.mpr (negPart_nonpos _)))
      (hρ (j + 1) k)))
    (mul_nonneg (mul_nonneg hlamy (posPart_nonneg _)) (hρ j (k - 1))))
    (mul_nonneg (by rw [← mul_neg]; exact mul_nonneg hlamy (neg_nonneg.mpr (negPart_nonpos _)))
      (hρ j (k + 1))))
    (mul_nonneg (by linarith [mul_le_mul_of_nonneg_left (hu j k) hlamx,
      mul_le_mul_of_nonneg_left (hv j k) hlamy, hlamx_a, hlamy_b]) (hρ j k))
/-- Sharp division-form first-order 2D positivity preservation under
`dt ≤ min (dx / (2 * a)) (dy / (2 * b))`. -/
theorem firstOrderEuler2D_nonneg_of_le_min_div {dt dx dy a b : ℝ} {ρ u v : ℤ → ℤ → ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt) (ha : 0 < a) (hb : 0 < b)
    (hρ : ∀ j k, 0 ≤ ρ j k)
    (hu : ∀ j k, posPart (u j k) - negPart (u (j - 1) k) ≤ a)
    (hv : ∀ j k, posPart (v j k) - negPart (v j (k - 1)) ≤ b)
    (hcfl : dt ≤ min (dx / (2 * a)) (dy / (2 * b))) :
    ∀ j k, 0 ≤ forwardEulerStep2D dt dx dy ρ (upwindFluxX2D u ρ ρ) (upwindFluxY2D v ρ ρ)
      j k :=
  firstOrderEuler2D_nonneg hdx hdy hdt hρ hu hv
    (by linarith [(le_div_iff₀ (by positivity)).mp (hcfl.trans (min_le_left _ _))])
    (by linarith [(le_div_iff₀ (by positivity)).mp (hcfl.trans (min_le_right _ _))])
/-- First-order 2D positivity preservation under componentwise bounds
`posPart ≤ a`, `-negPart ≤ a` and `4 * a * dt ≤ dx`, `4 * b * dt ≤ dy`. -/
theorem firstOrderEuler2D_nonneg_quarter_cfl {dt dx dy a b : ℝ} {ρ u v : ℤ → ℤ → ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt) (hρ : ∀ j k, 0 ≤ ρ j k)
    (hu : ∀ j k, posPart (u j k) ≤ a ∧ -negPart (u j k) ≤ a)
    (hv : ∀ j k, posPart (v j k) ≤ b ∧ -negPart (v j k) ≤ b)
    (hcflx : 4 * a * dt ≤ dx) (hcfly : 4 * b * dt ≤ dy) :
    ∀ j k, 0 ≤ forwardEulerStep2D dt dx dy ρ (upwindFluxX2D u ρ ρ) (upwindFluxY2D v ρ ρ)
      j k :=
  forwardEuler2D_nonneg hdx hdy hdt (fun j k ↦ by ring) hρ hρ hρ hρ hu hv hcflx hcfly
/-- Division-form first-order 2D positivity preservation under
`dt ≤ min (dx / (4 * a)) (dy / (4 * b))`. -/
theorem firstOrderEuler2D_nonneg_quarter_cfl_of_le_min_div {dt dx dy a b : ℝ}
    {ρ u v : ℤ → ℤ → ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 ≤ dt) (ha : 0 < a) (hb : 0 < b)
    (hρ : ∀ j k, 0 ≤ ρ j k)
    (hu : ∀ j k, posPart (u j k) ≤ a ∧ -negPart (u j k) ≤ a)
    (hv : ∀ j k, posPart (v j k) ≤ b ∧ -negPart (v j k) ≤ b)
    (hcfl : dt ≤ min (dx / (4 * a)) (dy / (4 * b))) :
    ∀ j k, 0 ≤ forwardEulerStep2D dt dx dy ρ (upwindFluxX2D u ρ ρ) (upwindFluxY2D v ρ ρ)
      j k :=
  firstOrderEuler2D_nonneg_quarter_cfl hdx hdy hdt hρ hu hv
    (by linarith [(le_div_iff₀ (by positivity)).mp (hcfl.trans (min_le_left _ _))])
    (by linarith [(le_div_iff₀ (by positivity)).mp (hcfl.trans (min_le_right _ _))])
/-- Semi-discrete 2D finite-volume operator on `ℤ → ℤ → ℝ`. -/
noncomputable def semiDiscreteOp2D (dx dy : ℝ)
    (velX velY slopeX slopeY : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ) (ρ : ℤ → ℤ → ℝ) : ℤ → ℤ → ℝ :=
  semiDiscreteRHS2D dx dy
    (upwindFluxX2D (velX ρ) (fun j k ↦ eastValue2D ρ (slopeX ρ) dx j k)
      (fun j k ↦ westValue2D ρ (slopeX ρ) dx j k))
    (upwindFluxY2D (velY ρ) (fun j k ↦ northValue2D ρ (slopeY ρ) dy j k)
      (fun j k ↦ southValue2D ρ (slopeY ρ) dy j k))
/-- Semi-discrete 2D finite-volume operator restricted to `[-Mx, Mx] × [-My, My]` with no-flux
boundary conditions. -/
noncomputable def semiDiscreteOp2DIcc (Mx My : ℕ) (dx dy : ℝ)
    (velX velY slopeX slopeY : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ) (ρ : ℤ → ℤ → ℝ) : ℤ → ℤ → ℝ :=
  semiDiscreteRHS2D dx dy
    (fun j k ↦ if (-(Mx : ℤ) ≤ j ∧ j < Mx) ∧ (-(My : ℤ) ≤ k ∧ k ≤ My) then
      upwindFluxX2D (velX ρ) (fun i l ↦ eastValue2D ρ (slopeX ρ) dx i l)
        (fun i l ↦ westValue2D ρ (slopeX ρ) dx i l) j k else 0)
    (fun j k ↦ if (-(Mx : ℤ) ≤ j ∧ j ≤ Mx) ∧ (-(My : ℤ) ≤ k ∧ k < My) then
      upwindFluxY2D (velY ρ) (fun i l ↦ northValue2D ρ (slopeY ρ) dy i l)
        (fun i l ↦ southValue2D ρ (slopeY ρ) dy i l) j k else 0)
theorem semiDiscreteOp2D_def (dx dy : ℝ)
    (velX velY slopeX slopeY : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ) (ρ : ℤ → ℤ → ℝ) :
    semiDiscreteOp2D dx dy velX velY slopeX slopeY ρ = semiDiscreteRHS2D dx dy
      (upwindFluxX2D (velX ρ) (fun j k ↦ eastValue2D ρ (slopeX ρ) dx j k)
        (fun j k ↦ westValue2D ρ (slopeX ρ) dx j k))
      (upwindFluxY2D (velY ρ) (fun j k ↦ northValue2D ρ (slopeY ρ) dy j k)
        (fun j k ↦ southValue2D ρ (slopeY ρ) dy j k)) := rfl
theorem semiDiscreteOp2DIcc_def (Mx My : ℕ) (dx dy : ℝ)
    (velX velY slopeX slopeY : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ) (ρ : ℤ → ℤ → ℝ) :
    semiDiscreteOp2DIcc Mx My dx dy velX velY slopeX slopeY ρ = semiDiscreteRHS2D dx dy
      (fun j k ↦ if (-(Mx : ℤ) ≤ j ∧ j < Mx) ∧ (-(My : ℤ) ≤ k ∧ k ≤ My) then
        upwindFluxX2D (velX ρ) (fun i l ↦ eastValue2D ρ (slopeX ρ) dx i l)
          (fun i l ↦ westValue2D ρ (slopeX ρ) dx i l) j k else 0)
      (fun j k ↦ if (-(Mx : ℤ) ≤ j ∧ j ≤ Mx) ∧ (-(My : ℤ) ≤ k ∧ k < My) then
        upwindFluxY2D (velY ρ) (fun i l ↦ northValue2D ρ (slopeY ρ) dy i l)
          (fun i l ↦ southValue2D ρ (slopeY ρ) dy i l) j k else 0) := rfl
/-- Equivalence between `forwardEulerStep` on `semiDiscreteOp2D` and `forwardEulerStep2D`. -/
theorem forwardEulerStep_semiDiscreteOp2D_eq (dt dx dy : ℝ)
    (velX velY slopeX slopeY : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ) (ρ : ℤ → ℤ → ℝ) (j k : ℤ) :
    forwardEulerStep (semiDiscreteOp2D dx dy velX velY slopeX slopeY) dt ρ j k =
      forwardEulerStep2D dt dx dy ρ
        (upwindFluxX2D (velX ρ) (fun i l ↦ eastValue2D ρ (slopeX ρ) dx i l)
          (fun i l ↦ westValue2D ρ (slopeX ρ) dx i l))
        (upwindFluxY2D (velY ρ) (fun i l ↦ northValue2D ρ (slopeY ρ) dy i l)
          (fun i l ↦ southValue2D ρ (slopeY ρ) dy i l)) j k := by
  rw [forwardEulerStep_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, semiDiscreteOp2D_def, semiDiscreteRHS2D_def, forwardEulerStep2D_def]; ring
/-- Equivalence between `forwardEulerStep` on `semiDiscreteOp2DIcc` and `forwardEulerStep2D`. -/
theorem forwardEulerStep_semiDiscreteOp2DIcc_eq (Mx My : ℕ) (dt dx dy : ℝ)
    (velX velY slopeX slopeY : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ) (ρ : ℤ → ℤ → ℝ) (j k : ℤ) :
    forwardEulerStep (semiDiscreteOp2DIcc Mx My dx dy velX velY slopeX slopeY) dt ρ j k =
      forwardEulerStep2D dt dx dy ρ
        (fun a b ↦ if (-(Mx : ℤ) ≤ a ∧ a < Mx) ∧ (-(My : ℤ) ≤ b ∧ b ≤ My) then
          upwindFluxX2D (velX ρ) (fun i l ↦ eastValue2D ρ (slopeX ρ) dx i l)
            (fun i l ↦ westValue2D ρ (slopeX ρ) dx i l) a b else 0)
        (fun a b ↦ if (-(Mx : ℤ) ≤ a ∧ a ≤ Mx) ∧ (-(My : ℤ) ≤ b ∧ b < My) then
          upwindFluxY2D (velY ρ) (fun i l ↦ northValue2D ρ (slopeY ρ) dy i l)
            (fun i l ↦ southValue2D ρ (slopeY ρ) dy i l) a b else 0) j k := by
  rw [forwardEulerStep_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, semiDiscreteOp2DIcc_def, semiDiscreteRHS2D_def, forwardEulerStep2D_def]; ring
/-- 2D SSP-RK3 positivity preservation on `ℤ × ℤ` with `adaptiveMinmodSlopeX2D` and
`adaptiveMinmodSlopeY2D`. -/
theorem shuOsherRK3_2D_nonneg {K : Set (ℤ → ℤ → ℝ)} (hK : Convex ℝ K)
    (hK_nn : ∀ ρ ∈ K, ∀ j k, 0 ≤ ρ j k) {dt dx dy θ : ℝ}
    {velX velY : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ} {ρ₀ : ℤ → ℤ → ℝ} (hρ₀ : ρ₀ ∈ K)
    (hstep_K : ∀ ρ ∈ K, forwardEulerStep (semiDiscreteOp2D dx dy velX velY
      (adaptiveMinmodSlopeX2D θ dx) (adaptiveMinmodSlopeY2D θ dy)) dt ρ ∈ K) :
    ∀ i ≤ 3, ∀ j k, 0 ≤ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (semiDiscreteOp2D dx dy velX velY
        (adaptiveMinmodSlopeX2D θ dx) (adaptiveMinmodSlopeY2D θ dy)) dt ρ₀ i j k :=
  fun i hi j k ↦ hK_nn _ (shuOsherRK3_mem_of_convex hK hρ₀ hstep_K i hi) j k
/-- 2D SSP-RK3 positivity preservation and discrete mass conservation on
`Finset.Icc (-Mx) Mx ×ˢ Finset.Icc (-My) My`. -/
theorem shuOsherRK3_2D_nonneg_Icc {Mx My : ℕ} {K : Set (ℤ → ℤ → ℝ)} (hK : Convex ℝ K)
    (hK_nn : ∀ ρ ∈ K, ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx,
      ∀ k ∈ Finset.Icc (-(My : ℤ)) My, 0 ≤ ρ j k)
    {dt dx dy θ : ℝ} {velX velY : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ} {ρ₀ : ℤ → ℤ → ℝ} (hρ₀ : ρ₀ ∈ K)
    (hstep_K : ∀ ρ ∈ K, forwardEulerStep (semiDiscreteOp2DIcc Mx My dx dy velX velY
      (adaptiveMinmodSlopeX2D θ dx) (adaptiveMinmodSlopeY2D θ dy)) dt ρ ∈ K) :
    (∀ i ≤ 3, ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      0 ≤ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (semiDiscreteOp2DIcc Mx My dx dy velX velY
          (adaptiveMinmodSlopeX2D θ dx) (adaptiveMinmodSlopeY2D θ dy)) dt ρ₀ i j k) ∧
    (∀ i ≤ 3, ∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (semiDiscreteOp2DIcc Mx My dx dy velX velY
          (adaptiveMinmodSlopeX2D θ dx) (adaptiveMinmodSlopeY2D θ dy)) dt ρ₀ i p.1 p.2 =
      ∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My, ρ₀ p.1 p.2) := by
  let L := semiDiscreteOp2DIcc Mx My dx dy velX velY
    (adaptiveMinmodSlopeX2D θ dx) (adaptiveMinmodSlopeY2D θ dy)
  let S := Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My
  let Kmass : Set (ℤ → ℤ → ℝ) := K ∩ {ρ | ∑ p ∈ S, ρ p.1 p.2 = ∑ p ∈ S, ρ₀ p.1 p.2}
  have hKm_conv : Convex ℝ Kmass := hK.inter fun x hx y hy a b _ _ hab ↦ by
    change ∑ p ∈ S, (a * x p.1 p.2 + b * y p.1 p.2) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy, ← add_mul, hab,
      one_mul]
  have hKm_step : ∀ ρ ∈ Kmass, forwardEulerStep L dt ρ ∈ Kmass := fun ρ hρ ↦ ⟨hstep_K ρ hρ.1, by
    change (∑ p ∈ S, forwardEulerStep (semiDiscreteOp2DIcc Mx My dx dy velX velY
        (adaptiveMinmodSlopeX2D θ dx) (adaptiveMinmodSlopeY2D θ dy)) dt ρ p.1 p.2) = _
    simp_rw [forwardEulerStep_semiDiscreteOp2DIcc_eq]
    rw [sum_forwardEulerStep2D_Icc_eq Mx My dt dx dy ρ _ _
      (fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.1 (by omega))
      (fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.2 (by omega))
      (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 (by omega))
      (fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 (by omega)), hρ.2]⟩
  have hall := shuOsherRK3_mem_of_convex hKm_conv ⟨hρ₀, rfl⟩ hKm_step
  exact ⟨fun i hi j hj k hk ↦ hK_nn _ (hall i hi).1 j hj k hk, fun i hi ↦ (hall i hi).2⟩

end PositivityAndSSPRK3_2D

/-! ### 4. 2D Discrete Entropy Dissipation and Steady States -/

section DiscreteEntropyDissipation2D

/-- 2D discrete free energy over cells `[-Mx, Mx] × [-My, My]`. -/
noncomputable def discreteEntropy2D (Mx My : ℕ) (dx dy : ℝ) (W : ℤ → ℤ → ℝ)
    (H : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (ρ : ℤ → ℤ → ℝ) : ℝ :=
  dx * dy * ∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
    ((1 / 2 : ℝ) * (dx * dy) *
      (∑ q ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
        W (p.1 - q.1) (p.2 - q.2) * ρ q.1 q.2) * ρ p.1 p.2 +
      H (ρ p.1 p.2) + V (cellCenter dx p.1) (cellCenter dy p.2) * ρ p.1 p.2)
/-- Edgewise local-minimum 2D discrete entropy dissipation functional over interior `x`-edges
`Ico (-Mx) Mx ×ˢ Icc (-My) My` and interior `y`-edges `Icc (-Mx) Mx ×ˢ Ico (-My) My`. -/
def discreteDissipation2D (Mx My : ℕ) (dx dy : ℝ) (u v ρE ρW ρN ρS : ℤ → ℤ → ℝ) : ℝ :=
  dx * dy *
    ((∑ p ∈ Finset.Ico (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
        (u p.1 p.2) ^ 2 * min (ρE p.1 p.2) (ρW (p.1 + 1) p.2)) +
      (∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Ico (-(My : ℤ)) My,
        (v p.1 p.2) ^ 2 * min (ρN p.1 p.2) (ρS p.1 (p.2 + 1))))
/-- Global-minimum 2D discrete entropy dissipation functional over all interior edges. -/
noncomputable def discreteDissipation2DGlobalMin (Mx My : ℕ) (dx dy : ℝ)
    (u v ρE ρW ρN ρS : ℤ → ℤ → ℝ) : ℝ :=
  let Sx := Finset.Ico (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My
  let Sy := Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Ico (-(My : ℤ)) My
  if hx : Sx.Nonempty then
    if hy : Sy.Nonempty then
      let m := min (Sx.inf' hx fun p ↦ min (ρE p.1 p.2) (ρW (p.1 + 1) p.2))
        (Sy.inf' hy fun p ↦ min (ρN p.1 p.2) (ρS p.1 (p.2 + 1)))
      dx * dy * ((∑ p ∈ Sx, (u p.1 p.2) ^ 2 * m) + (∑ p ∈ Sy, (v p.1 p.2) ^ 2 * m))
    else
      let m := Sx.inf' hx fun p ↦ min (ρE p.1 p.2) (ρW (p.1 + 1) p.2)
      dx * dy * ∑ p ∈ Sx, (u p.1 p.2) ^ 2 * m
  else if hy : Sy.Nonempty then
    let m := Sy.inf' hy fun p ↦ min (ρN p.1 p.2) (ρS p.1 (p.2 + 1))
    dx * dy * ∑ p ∈ Sy, (v p.1 p.2) ^ 2 * m
  else 0
theorem discreteEntropy2D_def (Mx My : ℕ) (dx dy : ℝ) (W : ℤ → ℤ → ℝ) (H : ℝ → ℝ)
    (V : ℝ → ℝ → ℝ) (ρ : ℤ → ℤ → ℝ) :
    discreteEntropy2D Mx My dx dy W H V ρ =
      dx * dy * ∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
        ((1 / 2 : ℝ) * (dx * dy) *
          (∑ q ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
            W (p.1 - q.1) (p.2 - q.2) * ρ q.1 q.2) * ρ p.1 p.2 +
          H (ρ p.1 p.2) + V (cellCenter dx p.1) (cellCenter dy p.2) * ρ p.1 p.2) := rfl
theorem discreteDissipation2D_def (Mx My : ℕ) (dx dy : ℝ) (u v ρE ρW ρN ρS : ℤ → ℤ → ℝ) :
    discreteDissipation2D Mx My dx dy u v ρE ρW ρN ρS = dx * dy *
      ((∑ p ∈ Finset.Ico (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
          (u p.1 p.2) ^ 2 * min (ρE p.1 p.2) (ρW (p.1 + 1) p.2)) +
        (∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Ico (-(My : ℤ)) My,
          (v p.1 p.2) ^ 2 * min (ρN p.1 p.2) (ρS p.1 (p.2 + 1)))) := rfl
theorem discreteDissipation2DGlobalMin_def (Mx My : ℕ) (dx dy : ℝ)
    (u v ρE ρW ρN ρS : ℤ → ℤ → ℝ) :
    discreteDissipation2DGlobalMin Mx My dx dy u v ρE ρW ρN ρS =
      let Sx := Finset.Ico (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My
      let Sy := Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Ico (-(My : ℤ)) My
      if hx : Sx.Nonempty then
        if hy : Sy.Nonempty then
          let m := min (Sx.inf' hx fun p ↦ min (ρE p.1 p.2) (ρW (p.1 + 1) p.2))
            (Sy.inf' hy fun p ↦ min (ρN p.1 p.2) (ρS p.1 (p.2 + 1)))
          dx * dy * ((∑ p ∈ Sx, (u p.1 p.2) ^ 2 * m) + (∑ p ∈ Sy, (v p.1 p.2) ^ 2 * m))
        else let m := Sx.inf' hx fun p ↦ min (ρE p.1 p.2) (ρW (p.1 + 1) p.2)
             dx * dy * ∑ p ∈ Sx, (u p.1 p.2) ^ 2 * m
      else if hy : Sy.Nonempty then
        let m := Sy.inf' hy fun p ↦ min (ρN p.1 p.2) (ρS p.1 (p.2 + 1))
        dx * dy * ∑ p ∈ Sy, (v p.1 p.2) ^ 2 * m
      else 0 := rfl
@[simp, grind =] theorem discreteDissipation2D_zero_zero (dx dy : ℝ)
    (u v ρE ρW ρN ρS : ℤ → ℤ → ℝ) :
    discreteDissipation2D 0 0 dx dy u v ρE ρW ρN ρS = 0 := by simp [discreteDissipation2D_def]
@[simp, grind =] theorem discreteDissipation2DGlobalMin_zero_zero (dx dy : ℝ)
    (u v ρE ρW ρN ρS : ℤ → ℤ → ℝ) :
    discreteDissipation2DGlobalMin 0 0 dx dy u v ρE ρW ρN ρS = 0 := by
  simp [discreteDissipation2DGlobalMin_def]
/-- Domination of 2D global-minimum dissipation by local-minimum dissipation for
`0 ≤ dx` and `0 ≤ dy`. -/
theorem discreteDissipation2DGlobalMin_le_discreteDissipation2D {Mx My : ℕ} {dx dy : ℝ}
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (u v ρE ρW ρN ρS : ℤ → ℤ → ℝ) :
    discreteDissipation2DGlobalMin Mx My dx dy u v ρE ρW ρN ρS ≤
      discreteDissipation2D Mx My dx dy u v ρE ρW ρN ρS := by
  rw [discreteDissipation2DGlobalMin_def, discreteDissipation2D_def]; dsimp only
  have harea : 0 ≤ dx * dy := mul_nonneg hdx hdy
  split_ifs with hx hy hy'
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (Finset.inf'_le _ hp)) (sq_nonneg _))
      (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans (Finset.inf'_le _ hp)) (sq_nonneg _))) harea
  · simp only [Finset.not_nonempty_iff_eq_empty] at hy; rw [hy, Finset.sum_empty, add_zero]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ hp) (sq_nonneg _)) harea
  · simp only [Finset.not_nonempty_iff_eq_empty] at hx; rw [hx, Finset.sum_empty, zero_add]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ hp) (sq_nonneg _)) harea
  · simp only [Finset.not_nonempty_iff_eq_empty] at hx hy'; simp [hx, hy']
/-- Nonnegativity of `discreteDissipation2D` when `0 ≤ dx`, `0 ≤ dy`, and interior traces are
nonnegative. -/
theorem discreteDissipation2D_nonneg {Mx My : ℕ} {dx dy : ℝ} (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (u v : ℤ → ℤ → ℝ) {ρE ρW ρN ρS : ℤ → ℤ → ℝ}
    (hX : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      0 ≤ ρE j k ∧ 0 ≤ ρW (j + 1) k)
    (hY : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      0 ≤ ρN j k ∧ 0 ≤ ρS j (k + 1)) :
    0 ≤ discreteDissipation2D Mx My dx dy u v ρE ρW ρN ρS := by
  rw [discreteDissipation2D_def]
  refine mul_nonneg (mul_nonneg hdx hdy) (add_nonneg
    (Finset.sum_nonneg fun p hp ↦ ?_) (Finset.sum_nonneg fun p hp ↦ ?_))
  · rw [Finset.mem_product] at hp
    exact mul_nonneg (sq_nonneg _) (le_min (hX p.1 hp.1 p.2 hp.2).1 (hX p.1 hp.1 p.2 hp.2).2)
  · rw [Finset.mem_product] at hp
    exact mul_nonneg (sq_nonneg _) (le_min (hY p.1 hp.1 p.2 hp.2).1 (hY p.1 hp.1 p.2 hp.2).2)
/-- Exact time derivative of `discreteEntropy2D` along the 2D semi-discrete ODE for centrally
symmetric kernels `W (-i) (-l) = W i l` and discrete no-flux boundary conditions. -/
theorem discreteEntropy2D_hasDerivAt_eq {Mx My : ℕ} {dx dy t : ℝ} {W : ℤ → ℤ → ℝ}
    {H H' : ℝ → ℝ} {V : ℝ → ℝ → ℝ} {ρ Fx Fy : ℝ → ℤ → ℤ → ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (hW : ∀ i l, W (-i) (-l) = W i l)
    (hρ : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      HasDerivAt (fun τ ↦ ρ τ j k)
        (-(Fx t j k - Fx t (j - 1) k) / dx - (Fy t j k - Fy t j (k - 1)) / dy) t)
    (hH : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      HasDerivAt H (H' (ρ t j k)) (ρ t j k))
    (hFxL : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx t (-(Mx : ℤ) - 1) k = 0)
    (hFxR : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx t Mx k = 0)
    (hFyB : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy t j (-(My : ℤ) - 1) = 0)
    (hFyT : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy t j My = 0) :
    let ξ := discreteXi2D Mx My dx dy W H' V (ρ t)
    let u := discreteVelX2D dx ξ
    let v := discreteVelY2D dy ξ
    HasDerivAt (fun τ ↦ discreteEntropy2D Mx My dx dy W H V (ρ τ))
      (-(dx * dy) *
        ((∑ p ∈ Finset.Ico (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
            u p.1 p.2 * Fx t p.1 p.2) +
          (∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Ico (-(My : ℤ)) My,
            v p.1 p.2 * Fy t p.1 p.2))) t := by
  intro ξ u v
  set Sx : Finset ℤ := Finset.Icc (-(Mx : ℤ)) Mx
  set Sy : Finset ℤ := Finset.Icc (-(My : ℤ)) My
  set S : Finset (ℤ × ℤ) := Sx ×ˢ Sy
  let rhs : ℤ → ℤ → ℝ := fun j k ↦
    -(Fx t j k - Fx t (j - 1) k) / dx - (Fy t j k - Fy t j (k - 1)) / dy
  have hρ' : ∀ p ∈ S, HasDerivAt (fun τ ↦ ρ τ p.1 p.2) (rhs p.1 p.2) t := fun p hp ↦ by
    rw [Finset.mem_product] at hp; exact hρ p.1 hp.1 p.2 hp.2
  have hH' : ∀ p ∈ S, HasDerivAt H (H' (ρ t p.1 p.2)) (ρ t p.1 p.2) := fun p hp ↦ by
    rw [Finset.mem_product] at hp; exact hH p.1 hp.1 p.2 hp.2
  have hsum_p : ∀ p ∈ S, HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (dx * dy) *
        (∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * ρ τ q.1 q.2) * ρ τ p.1 p.2 +
      H (ρ τ p.1 p.2) + V (cellCenter dx p.1) (cellCenter dy p.2) * ρ τ p.1 p.2)
      ((1 / 2 : ℝ) * (dx * dy) *
          ((∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * rhs q.1 q.2 * ρ t p.1 p.2) +
            (∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * ρ t q.1 q.2 * rhs p.1 p.2)) +
        (H' (ρ t p.1 p.2) + V (cellCenter dx p.1) (cellCenter dy p.2)) * rhs p.1 p.2) t :=
    fun p hp ↦ by
    have hin := HasDerivAt.fun_sum fun q hq ↦ (hρ' q hq).const_mul (W (p.1 - q.1) (p.2 - q.2))
    refine (((hin.const_mul ((1 / 2 : ℝ) * (dx * dy))).fun_mul (hρ' p hp)).fun_add
      ((hH' p hp).comp t (hρ' p hp))).fun_add
      ((hρ' p hp).const_mul (V (cellCenter dx p.1) (cellCenter dy p.2))) |>.congr_deriv ?_
    simp_rw [← Finset.sum_mul]; ring
  have hsymm : (∑ p ∈ S, ∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * rhs q.1 q.2 * ρ t p.1 p.2) =
      ∑ p ∈ S, ∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * ρ t q.1 q.2 * rhs p.1 p.2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show q.1 - p.1 = -(p.1 - q.1) by ring, show q.2 - p.2 = -(p.2 - q.2) by ring, hW]; ring
  have hcomb : ∑ p ∈ S, ((1 / 2 : ℝ) * (dx * dy) *
        ((∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * rhs q.1 q.2 * ρ t p.1 p.2) +
          (∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * ρ t q.1 q.2 * rhs p.1 p.2)) +
      (H' (ρ t p.1 p.2) + V (cellCenter dx p.1) (cellCenter dy p.2)) * rhs p.1 p.2) =
      ∑ p ∈ S, ξ p.1 p.2 * rhs p.1 p.2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsymm]
    have h2 : (1 / 2 : ℝ) * (dx * dy) *
          (∑ p ∈ S, ∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * ρ t q.1 q.2 * rhs p.1 p.2) +
        (1 / 2 : ℝ) * (dx * dy) *
          (∑ p ∈ S, ∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * ρ t q.1 q.2 * rhs p.1 p.2) =
        ∑ p ∈ S, (dx * dy * ∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * ρ t q.1 q.2) * rhs p.1 p.2 := by
      rw [← two_mul, ← mul_assoc, ← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_mul]; ring
    rw [add_comm _ (∑ p ∈ S, (H' (ρ t p.1 p.2) + V (cellCenter dx p.1) (cellCenter dy p.2)) *
        rhs p.1 p.2), ← add_assoc, add_assoc (∑ p ∈ S, _), h2,
      add_comm (∑ p ∈ S, _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by
      dsimp only [ξ]; rw [discreteXi2D_def, ← Finset.sum_product']; ring
  have hibp_x : dy * ∑ p ∈ S, ξ p.1 p.2 * (Fx t p.1 p.2 - Fx t (p.1 - 1) p.2) =
      (dx * dy) * ∑ p ∈ Finset.Ico (-(Mx : ℤ)) Mx ×ˢ Sy, u p.1 p.2 * Fx t p.1 p.2 := by
    rw [Finset.sum_product_right, Finset.sum_congr rfl fun k hk ↦ sum_Icc_mul_sub_pred_eq
        (fun j ↦ ξ j k) (fun j ↦ Fx t j k) (by omega) (hFxL k hk) (hFxR k hk),
      Finset.sum_product_right, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [u]; rw [discreteVelX2D_def]; field_simp [hdx]; ring
  have hibp_y : dx * ∑ p ∈ S, ξ p.1 p.2 * (Fy t p.1 p.2 - Fy t p.1 (p.2 - 1)) =
      (dx * dy) * ∑ p ∈ Sx ×ˢ Finset.Ico (-(My : ℤ)) My, v p.1 p.2 * Fy t p.1 p.2 := by
    rw [Finset.sum_product, Finset.sum_congr rfl fun j hj ↦ sum_Icc_mul_sub_pred_eq
        (fun k ↦ ξ j k) (fun k ↦ Fy t j k) (by omega) (hFyB j hj) (hFyT j hj),
      Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [v]; rw [discreteVelY2D_def]; field_simp [hdy]; ring
  have hderiv_eq : (dx * dy) * ∑ p ∈ S, ((1 / 2 : ℝ) * (dx * dy) *
        ((∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * rhs q.1 q.2 * ρ t p.1 p.2) +
          (∑ q ∈ S, W (p.1 - q.1) (p.2 - q.2) * ρ t q.1 q.2 * rhs p.1 p.2)) +
      (H' (ρ t p.1 p.2) + V (cellCenter dx p.1) (cellCenter dy p.2)) * rhs p.1 p.2) =
      -(dx * dy) * ((∑ p ∈ Finset.Ico (-(Mx : ℤ)) Mx ×ˢ Sy, u p.1 p.2 * Fx t p.1 p.2) +
        (∑ p ∈ Sx ×ˢ Finset.Ico (-(My : ℤ)) My, v p.1 p.2 * Fy t p.1 p.2)) := by
    have hsplit : (dx * dy) * ∑ p ∈ S, ξ p.1 p.2 * rhs p.1 p.2 =
        -(dy * ∑ p ∈ S, ξ p.1 p.2 * (Fx t p.1 p.2 - Fx t (p.1 - 1) p.2)) -
          (dx * ∑ p ∈ S, ξ p.1 p.2 * (Fy t p.1 p.2 - Fy t p.1 (p.2 - 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [rhs]; field_simp [hdx, hdy]
    rw [hcomb, hsplit, hibp_x, hibp_y]; ring
  exact hderiv_eq ▸ (HasDerivAt.fun_sum hsum_p).const_mul (dx * dy)
/-- **2D Discrete Entropy Dissipation**: along 2D semi-discrete upwind ODEs with centrally
symmetric `W` and no-flux boundary conditions, `discreteEntropy2D` decays at rate
`≤ -discreteDissipation2D` and `≤ -discreteDissipation2DGlobalMin`. -/
theorem discreteEntropy2D_hasDerivAt_le {Mx My : ℕ} {dx dy t : ℝ} {W : ℤ → ℤ → ℝ}
    {H H' : ℝ → ℝ} {V : ℝ → ℝ → ℝ} {ρ ρE ρW ρN ρS Fx Fy : ℝ → ℤ → ℤ → ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hW : ∀ i l, W (-i) (-l) = W i l)
    (hρ : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      HasDerivAt (fun τ ↦ ρ τ j k)
        (-(Fx t j k - Fx t (j - 1) k) / dx - (Fy t j k - Fy t j (k - 1)) / dy) t)
    (hH : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      HasDerivAt H (H' (ρ t j k)) (ρ t j k))
    (hFxL : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx t (-(Mx : ℤ) - 1) k = 0)
    (hFxR : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx t Mx k = 0)
    (hFyB : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy t j (-(My : ℤ) - 1) = 0)
    (hFyT : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy t j My = 0)
    (hFx : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      Fx t j k = upwindFluxX2D (discreteVelX2D dx (discreteXi2D Mx My dx dy W H' V (ρ t)))
        (ρE t) (ρW t) j k)
    (hFy : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      Fy t j k = upwindFluxY2D (discreteVelY2D dy (discreteXi2D Mx My dx dy W H' V (ρ t)))
        (ρN t) (ρS t) j k) :
    let u := discreteVelX2D dx (discreteXi2D Mx My dx dy W H' V (ρ t))
    let v := discreteVelY2D dy (discreteXi2D Mx My dx dy W H' V (ρ t))
    ∃ E' : ℝ, HasDerivAt (fun τ ↦ discreteEntropy2D Mx My dx dy W H V (ρ τ)) E' t ∧
      E' ≤ -discreteDissipation2D Mx My dx dy u v (ρE t) (ρW t) (ρN t) (ρS t) ∧
      E' ≤ -discreteDissipation2DGlobalMin Mx My dx dy u v (ρE t) (ρW t) (ρN t) (ρS t) := by
  intro u v
  have hlocal : -(dx * dy) *
        ((∑ p ∈ Finset.Ico (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
            u p.1 p.2 * Fx t p.1 p.2) +
          (∑ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Ico (-(My : ℤ)) My,
            v p.1 p.2 * Fy t p.1 p.2)) ≤
      -discreteDissipation2D Mx My dx dy u v (ρE t) (ρW t) (ρN t) (ρS t) := by
    rw [discreteDissipation2D_def, neg_mul]
    refine neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add
      (Finset.sum_le_sum fun p hp ↦ ?_) (Finset.sum_le_sum fun p hp ↦ ?_))
      (mul_nonneg hdx.le hdy.le))
    · rw [Finset.mem_product] at hp; rw [hFx p.1 hp.1 p.2 hp.2, upwindFluxX2D_def]
      exact mul_upwindFlux_ge_sq_mul_min (u p.1 p.2) (ρE t p.1 p.2) (ρW t (p.1 + 1) p.2)
    · rw [Finset.mem_product] at hp; rw [hFy p.1 hp.1 p.2 hp.2, upwindFluxY2D_def]
      exact mul_upwindFlux_ge_sq_mul_min (v p.1 p.2) (ρN t p.1 p.2) (ρS t p.1 (p.2 + 1))
  exact ⟨_, discreteEntropy2D_hasDerivAt_eq hdx.ne' hdy.ne' hW hρ hH hFxL hFxR hFyB hFyT,
    hlocal, hlocal.trans (neg_le_neg
      (discreteDissipation2DGlobalMin_le_discreteDissipation2D hdx.le hdy.le _ _ _ _ _ _))⟩
/-- Nonpositivity corollary of `discreteEntropy2D_hasDerivAt_le` for nonnegative traces. -/
theorem discreteEntropy2D_hasDerivAt_nonpos {Mx My : ℕ} {dx dy t : ℝ} {W : ℤ → ℤ → ℝ}
    {H H' : ℝ → ℝ} {V : ℝ → ℝ → ℝ} {ρ ρE ρW ρN ρS Fx Fy : ℝ → ℤ → ℤ → ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hW : ∀ i l, W (-i) (-l) = W i l)
    (hρ : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      HasDerivAt (fun τ ↦ ρ τ j k)
        (-(Fx t j k - Fx t (j - 1) k) / dx - (Fy t j k - Fy t j (k - 1)) / dy) t)
    (hH : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      HasDerivAt H (H' (ρ t j k)) (ρ t j k))
    (hFxL : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx t (-(Mx : ℤ) - 1) k = 0)
    (hFxR : ∀ k ∈ Finset.Icc (-(My : ℤ)) My, Fx t Mx k = 0)
    (hFyB : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy t j (-(My : ℤ) - 1) = 0)
    (hFyT : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, Fy t j My = 0)
    (hFx : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      Fx t j k = upwindFluxX2D (discreteVelX2D dx (discreteXi2D Mx My dx dy W H' V (ρ t)))
        (ρE t) (ρW t) j k)
    (hFy : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      Fy t j k = upwindFluxY2D (discreteVelY2D dy (discreteXi2D Mx My dx dy W H' V (ρ t)))
        (ρN t) (ρS t) j k)
    (hnnX : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      0 ≤ ρE t j k ∧ 0 ≤ ρW t (j + 1) k)
    (hnnY : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      0 ≤ ρN t j k ∧ 0 ≤ ρS t j (k + 1)) :
    ∃ E' : ℝ, HasDerivAt (fun τ ↦ discreteEntropy2D Mx My dx dy W H V (ρ τ)) E' t ∧ E' ≤ 0 := by
  obtain ⟨E', hd, hle, _⟩ := discreteEntropy2D_hasDerivAt_le hdx hdy hW hρ hH hFxL hFxR hFyB hFyT
    hFx hFy
  exact ⟨E', hd, hle.trans (neg_nonpos.mpr
    (discreteDissipation2D_nonneg hdx.le hdy.le _ _ hnnX hnnY))⟩

private lemma eq_of_succ_eq_on_Icc {f : ℤ → ℝ} {a b : ℤ}
    (hstep : ∀ m ∈ Finset.Ico a b, f (m + 1) = f m) :
    ∀ m ∈ Finset.Icc a b, f m = f a := by
  intro m hm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = a + n := ⟨(m - a).toNat, by rw [Finset.mem_Icc] at hm; omega⟩
  subst hn; induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.mem_Icc] at hm
    have hm1 : a + (n : ℤ) ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hco : a + (n : ℤ) ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Nat.cast_succ, ← add_assoc, hstep _ hco, ih hm1]
/-- 2D discrete steady-state characterization: vanishing dissipation with strictly positive
interface traces forces every interior `x`- and `y`-velocity to vanish and forces `ξ` to be
constant across the entire grid `[-Mx, Mx] × [-My, My]`. -/
theorem discreteVel2D_eq_zero_of_dissipation_zero {Mx My : ℕ} {dx dy : ℝ}
    {ξ ρE ρW ρN ρS : ℤ → ℤ → ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hdiss : discreteDissipation2D Mx My dx dy
      (discreteVelX2D dx ξ) (discreteVelY2D dy ξ) ρE ρW ρN ρS = 0)
    (hposX : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      0 < ρE j k ∧ 0 < ρW (j + 1) k)
    (hposY : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      0 < ρN j k ∧ 0 < ρS j (k + 1)) :
    (∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      discreteVelX2D dx ξ j k = 0 ∧ ξ (j + 1) k = ξ j k) ∧
    (∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      discreteVelY2D dy ξ j k = 0 ∧ ξ j (k + 1) = ξ j k) ∧
    (∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My, ξ j k = ξ 0 0) := by
  rw [discreteDissipation2D_def] at hdiss
  have hsum_nnX : ∀ p ∈ Finset.Ico (-(Mx : ℤ)) Mx ×ˢ Finset.Icc (-(My : ℤ)) My,
      0 ≤ (discreteVelX2D dx ξ p.1 p.2) ^ 2 * min (ρE p.1 p.2) (ρW (p.1 + 1) p.2) := by
    intro p hp; rw [Finset.mem_product] at hp
    exact mul_nonneg (sq_nonneg _)
      (le_min (hposX p.1 hp.1 p.2 hp.2).1.le (hposX p.1 hp.1 p.2 hp.2).2.le)
  have hsum_nnY : ∀ p ∈ Finset.Icc (-(Mx : ℤ)) Mx ×ˢ Finset.Ico (-(My : ℤ)) My,
      0 ≤ (discreteVelY2D dy ξ p.1 p.2) ^ 2 * min (ρN p.1 p.2) (ρS p.1 (p.2 + 1)) := by
    intro p hp; rw [Finset.mem_product] at hp
    exact mul_nonneg (sq_nonneg _)
      (le_min (hposY p.1 hp.1 p.2 hp.2).1.le (hposY p.1 hp.1 p.2 hp.2).2.le)
  have hsum_zero := (mul_eq_zero.mp hdiss).resolve_left (mul_pos hdx hdy).ne'
  have hsum_pair := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hsum_nnX)
    (Finset.sum_nonneg hsum_nnY)).mp hsum_zero
  have htermX := (Finset.sum_eq_zero_iff_of_nonneg hsum_nnX).mp hsum_pair.1
  have htermY := (Finset.sum_eq_zero_iff_of_nonneg hsum_nnY).mp hsum_pair.2
  have hX : ∀ j ∈ Finset.Ico (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Icc (-(My : ℤ)) My,
      discreteVelX2D dx ξ j k = 0 ∧ ξ (j + 1) k = ξ j k := fun j hj k hk ↦ by
    have hu : discreteVelX2D dx ξ j k = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (htermX (j, k) (Finset.mem_product.mpr ⟨hj, hk⟩))).resolve_right
      (lt_min (hposX j hj k hk).1 (hposX j hj k hk).2).ne')
    exact ⟨hu, by rw [discreteVelX2D_def] at hu
                  linarith [(div_eq_zero_iff.mp hu).resolve_right hdx.ne']⟩
  have hY : ∀ j ∈ Finset.Icc (-(Mx : ℤ)) Mx, ∀ k ∈ Finset.Ico (-(My : ℤ)) My,
      discreteVelY2D dy ξ j k = 0 ∧ ξ j (k + 1) = ξ j k := fun j hj k hk ↦ by
    have hv : discreteVelY2D dy ξ j k = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (htermY (j, k) (Finset.mem_product.mpr ⟨hj, hk⟩))).resolve_right
      (lt_min (hposY j hj k hk).1 (hposY j hj k hk).2).ne')
    exact ⟨hv, by rw [discreteVelY2D_def] at hv
                  linarith [(div_eq_zero_iff.mp hv).resolve_right hdy.ne']⟩
  refine ⟨hX, hY, fun j hj k hk ↦ ?_⟩
  have h0x : (0 : ℤ) ∈ Finset.Icc (-(Mx : ℤ)) Mx := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h0y : (0 : ℤ) ∈ Finset.Icc (-(My : ℤ)) My := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hx_eq : ξ j k = ξ 0 k :=
    (eq_of_succ_eq_on_Icc (f := fun i ↦ ξ i k)
      (fun i hi ↦ (hX i hi k hk).2) j hj).trans
      (eq_of_succ_eq_on_Icc (f := fun i ↦ ξ i k)
        (fun i hi ↦ (hX i hi k hk).2) 0 h0x).symm
  have hy_eq : ξ 0 k = ξ 0 0 :=
    (eq_of_succ_eq_on_Icc (f := fun l ↦ ξ 0 l)
      (fun l hl ↦ (hY 0 h0x l hl).2) k hk).trans
      (eq_of_succ_eq_on_Icc (f := fun l ↦ ξ 0 l)
        (fun l hl ↦ (hY 0 h0x l hl).2) 0 h0y).symm
  exact hx_eq.trans hy_eq

end DiscreteEntropyDissipation2D

/-! ### 5. Non-Degenerate Concrete 2D Witnesses -/

section Witness2D

private lemma sum_Icc_neg1_1 (f : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (-1 : ℤ) 1, f j = f (-1) + f 0 + f 1 := by
  rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private noncomputable def witnessW2D (i l : ℤ) : ℝ :=
  -(max (1 - |(i : ℝ)|) 0) * max (1 - |(l : ℝ)|) 0

private def witnessRho02D (j k : ℤ) : ℝ :=
  if k = 1 then (if j = -1 then 1 else if j = 0 then 2 else if j = 1 then 1 else 0)
  else if k = 0 then (if j = -1 then 2 else if j = 0 then 5 else if j = 1 then 3 else 0)
  else if k = -1 then (if j = -1 then 1 else if j = 0 then 3 else if j = 1 then 2 else 0)
  else 0

private lemma witness2D_traces_pos :
    ∀ j ∈ Finset.Icc (-1 : ℤ) 1, ∀ k ∈ Finset.Icc (-1 : ℤ) 1,
      0 < eastValue2D witnessRho02D (adaptiveMinmodSlopeX2D 2 1 witnessRho02D) 1 j k ∧
        0 < westValue2D witnessRho02D (adaptiveMinmodSlopeX2D 2 1 witnessRho02D) 1 j k ∧
        0 < northValue2D witnessRho02D (adaptiveMinmodSlopeY2D 2 1 witnessRho02D) 1 j k ∧
        0 < southValue2D witnessRho02D (adaptiveMinmodSlopeY2D 2 1 witnessRho02D) 1 j k := by
  intro j hj k hk
  have hcdx : ∀ a b : ℤ, centralDiff 1 (fun i ↦ witnessRho02D i b) a =
      (witnessRho02D (a + 1) b - witnessRho02D (a - 1) b) / 2 := fun a b ↦ by
    rw [centralDiff_def, smul_eq_mul, mul_one]; ring
  have hcdy : ∀ a b : ℤ, centralDiff 1 (fun l ↦ witnessRho02D a l) b =
      (witnessRho02D a (b + 1) - witnessRho02D a (b - 1)) / 2 := fun a b ↦ by
    rw [centralDiff_def, smul_eq_mul, mul_one]; ring
  rw [eastValue2D_def, westValue2D_def, northValue2D_def, southValue2D_def,
    adaptiveMinmodSlopeX2D_def, adaptiveMinmodSlopeY2D_def, adaptiveMinmodSlope1D_def,
    adaptiveMinmodSlope1D_def]
  simp_rw [eastValue1D_def, westValue1D_def, hcdx, hcdy]
  fin_cases hj <;> fin_cases hk <;> norm_num [witnessRho02D]

private lemma witness2D_W_eval {ρ : ℤ → ℤ → ℝ} {j k : ℤ}
    (hj : j ∈ Finset.Icc (-1 : ℤ) 1) (hk : k ∈ Finset.Icc (-1 : ℤ) 1) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) 1, ∑ l ∈ Finset.Icc (-1 : ℤ) 1,
        witnessW2D (j - i) (k - l) * ρ i l = -ρ j k := by
  have hinner : ∀ i ∈ Finset.Icc (-1 : ℤ) 1,
      ∑ l ∈ Finset.Icc (-1 : ℤ) 1, witnessW2D (j - i) (k - l) * ρ i l =
        witnessW2D (j - i) 0 * ρ i k := fun i _ ↦ by
    rw [Finset.sum_eq_single k]; · simp
    · intro l _ hlk
      have h1 : (1 : ℝ) ≤ |(k - l : ℤ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hlk.symm)
      have hl0 : max (1 - |((k - l : ℤ) : ℝ)|) 0 = 0 :=
        max_eq_right (by simpa using sub_nonpos.mpr h1)
      rw [show witnessW2D (j - i) (k - l) = 0 by dsimp [witnessW2D]; rw [hl0, mul_zero], zero_mul]
    · exact fun hnk ↦ absurd hk hnk
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single j]; · simp [witnessW2D]
  · intro i _ hij
    have h1 : (1 : ℝ) ≤ |(j - i : ℤ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij.symm)
    have hi0 : max (1 - |((j - i : ℤ) : ℝ)|) 0 = 0 :=
      max_eq_right (by simpa using sub_nonpos.mpr h1)
    rw [show witnessW2D (j - i) 0 = 0 by dsimp [witnessW2D]; rw [hi0, neg_zero, zero_mul], zero_mul]
  · exact fun hnj ↦ absurd hj hnj

private lemma witness2D_step_in_K {ρ : ℤ → ℤ → ℝ}
    (hρ : (∀ j k : ℤ, 0 ≤ ρ j k) ∧
      ∑ p ∈ Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1, ρ p.1 p.2 = 20) :
    let velX := fun r ↦ discreteVelX2D 1 (discreteXi2D 1 1 1 1 witnessW2D (fun x ↦ 2 * x)
      (fun x y ↦ (x ^ 2 + y ^ 2) / 2) r)
    let velY := fun r ↦ discreteVelY2D 1 (discreteXi2D 1 1 1 1 witnessW2D (fun x ↦ 2 * x)
      (fun x y ↦ (x ^ 2 + y ^ 2) / 2) r)
    let L := semiDiscreteOp2DIcc 1 1 1 1 velX velY
      (adaptiveMinmodSlopeX2D 2 1) (adaptiveMinmodSlopeY2D 2 1)
    (∀ j k : ℤ, 0 ≤ forwardEulerStep L (1 / 84) ρ j k) ∧
      ∑ p ∈ Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1,
        forwardEulerStep L (1 / 84) ρ p.1 p.2 = 20 := by
  intro velX velY L
  let sx := adaptiveMinmodSlopeX2D 2 1; let sy := adaptiveMinmodSlopeY2D 2 1
  have hξ_bd : ∀ j ∈ Finset.Icc (-1 : ℤ) 1, ∀ k ∈ Finset.Icc (-1 : ℤ) 1,
      0 ≤ discreteXi2D 1 1 1 1 witnessW2D (fun x ↦ 2 * x)
          (fun x y ↦ (x ^ 2 + y ^ 2) / 2) ρ j k ∧
        discreteXi2D 1 1 1 1 witnessW2D (fun x ↦ 2 * x)
          (fun x y ↦ (x ^ 2 + y ^ 2) / 2) ρ j k ≤ 21 := fun j hj k hk ↦ by
    rw [discreteXi2D_def, Nat.cast_one, one_mul, one_mul, witness2D_W_eval hj hk]
    have hj_bd : (-1 : ℝ) ≤ j ∧ (j : ℝ) ≤ 1 := by
      rw [Finset.mem_Icc] at hj; exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    have hk_bd : (-1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 := by
      rw [Finset.mem_Icc] at hk; exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    have hV_le : ((cellCenter 1 j) ^ 2 + (cellCenter 1 k) ^ 2) / 2 ≤ 1 := by
      rw [cellCenter_def, cellCenter_def, mul_one, mul_one]
      nlinarith [hj_bd.1, hj_bd.2, hk_bd.1, hk_bd.2]
    have hV_ge : 0 ≤ ((cellCenter 1 j) ^ 2 + (cellCenter 1 k) ^ 2) / 2 := by positivity
    have hρ_le : ρ j k ≤ 20 := (Finset.single_le_sum (f := fun q : ℤ × ℤ ↦ ρ q.1 q.2)
      (fun q _ ↦ hρ.1 q.1 q.2) (Finset.mem_product.mpr ⟨hj, hk⟩ : (j, k) ∈ _)).trans_eq hρ.2
    exact ⟨by linarith [hρ.1 j k], by linarith⟩
  have hu_bd : ∀ j ∈ Finset.Ico (-1 : ℤ) 1, ∀ k ∈ Finset.Icc (-1 : ℤ) 1,
      posPart (velX ρ j k) ≤ 21 ∧ -negPart (velX ρ j k) ≤ 21 := fun j hj k hk ↦ by
    rw [Finset.mem_Ico] at hj
    have h1 := hξ_bd j (Finset.mem_Icc.mpr ⟨hj.1, hj.2.le⟩) k hk
    have h2 := hξ_bd (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) k hk
    have hu_abs : |velX ρ j k| ≤ 21 := by
      dsimp [velX]; rw [discreteVelX2D_def, div_one, abs_neg, abs_le]; constructor <;> linarith
    rw [posPart_def, negPart_def]
    exact ⟨max_le (abs_le.mp hu_abs).2 (by norm_num),
      by rw [neg_le, le_min_iff]; exact ⟨(abs_le.mp hu_abs).1, by norm_num⟩⟩
  have hv_bd : ∀ j ∈ Finset.Icc (-1 : ℤ) 1, ∀ k ∈ Finset.Ico (-1 : ℤ) 1,
      posPart (velY ρ j k) ≤ 21 ∧ -negPart (velY ρ j k) ≤ 21 := fun j hj k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have h1 := hξ_bd j hj k (Finset.mem_Icc.mpr ⟨hk.1, hk.2.le⟩)
    have h2 := hξ_bd j hj (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hv_abs : |velY ρ j k| ≤ 21 := by
      dsimp [velY]; rw [discreteVelY2D_def, div_one, abs_neg, abs_le]; constructor <;> linarith
    rw [posPart_def, negPart_def]
    exact ⟨max_le (abs_le.mp hv_abs).2 (by norm_num),
      by rw [neg_le, le_min_iff]; exact ⟨(abs_le.mp hv_abs).1, by norm_num⟩⟩
  have hsl_nn : ∀ j ∈ Finset.Icc (-1 : ℤ) 1, ∀ k ∈ Finset.Icc (-1 : ℤ) 1,
      0 ≤ eastValue2D ρ (sx ρ) 1 j k ∧ 0 ≤ westValue2D ρ (sx ρ) 1 j k ∧
        0 ≤ northValue2D ρ (sy ρ) 1 j k ∧ 0 ≤ southValue2D ρ (sy ρ) 1 j k := fun j _ k _ ↦
    adaptiveMinmodSlope2D_nonneg one_pos one_pos (by norm_num) (by norm_num)
      (hρ.1 _ _) (hρ.1 _ _) (hρ.1 _ _) (hρ.1 _ _) (hρ.1 _ _)
  let Fx : ℤ → ℤ → ℝ := fun a b ↦ if (-(1 : ℤ) ≤ a ∧ a < 1) ∧ (-(1 : ℤ) ≤ b ∧ b ≤ 1) then
    upwindFluxX2D (velX ρ) (fun i l ↦ eastValue2D ρ (sx ρ) 1 i l)
      (fun i l ↦ westValue2D ρ (sx ρ) 1 i l) a b else 0
  let Fy : ℤ → ℤ → ℝ := fun a b ↦ if (-(1 : ℤ) ≤ a ∧ a ≤ 1) ∧ (-(1 : ℤ) ≤ b ∧ b < 1) then
    upwindFluxY2D (velY ρ) (fun i l ↦ northValue2D ρ (sy ρ) 1 i l)
      (fun i l ↦ southValue2D ρ (sy ρ) 1 i l) a b else 0
  refine ⟨fun j k ↦ ?_, ?_⟩
  · by_cases hjk : j ∈ Finset.Icc (-1 : ℤ) 1 ∧ k ∈ Finset.Icc (-1 : ℤ) 1
    · rw [show L = semiDiscreteOp2DIcc 1 1 1 1 velX velY sx sy from rfl,
        forwardEulerStep_semiDiscreteOp2DIcc_eq]
      exact forwardEuler2D_nonneg_Icc (Mx := 1) (My := 1) (dt := 1 / 84) (dx := 1) (dy := 1)
        (a := 21) (b := 21) (Fx := Fx) (Fy := Fy) one_pos one_pos (by norm_num)
        (fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega))
        (fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega))
        (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega))
        (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega))
        (fun i hi l hl ↦ by
          simp only [Nat.cast_one, Finset.mem_Ico, Finset.mem_Icc] at hi hl
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, hl⟩ h)
        (fun i hi l hl ↦ by
          simp only [Nat.cast_one, Finset.mem_Ico, Finset.mem_Icc] at hi hl
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi, hl⟩ h)
        (fun i _ l _ ↦ quarter_east_add_west_add_north_add_south_2D ρ _ _ 1 1 i l)
        (fun i hi l hl ↦ (hsl_nn i hi l hl).1) (fun i hi l hl ↦ (hsl_nn i hi l hl).2.1)
        (fun i hi l hl ↦ (hsl_nn i hi l hl).2.2.1) (fun i hi l hl ↦ (hsl_nn i hi l hl).2.2.2)
        hu_bd hv_bd (by norm_num) (by norm_num) j hjk.1 k hjk.2
    · rw [show L = semiDiscreteOp2DIcc 1 1 1 1 velX velY sx sy from rfl,
        forwardEulerStep_semiDiscreteOp2DIcc_eq, forwardEulerStep2D_def]
      simp only [Finset.mem_Icc, not_and_or, not_le] at hjk
      have hfx1 : Fx j k = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
      have hfx2 : Fx (j - 1) k = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
      have hfy1 : Fy j k = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
      have hfy2 : Fy j (k - 1) = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
      change 0 ≤ ρ j k - (1 / 84 / 1) * (Fx j k - Fx (j - 1) k) -
        (1 / 84 / 1) * (Fy j k - Fy j (k - 1))
      rw [hfx1, hfx2, hfy1, hfy2]; simp [hρ.1 j k]
  · simp_rw [show L = semiDiscreteOp2DIcc 1 1 1 1 velX velY sx sy from rfl,
      forwardEulerStep_semiDiscreteOp2DIcc_eq, Nat.cast_one]
    rw [show (∑ p ∈ Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1,
          forwardEulerStep2D (1 / 84) 1 1 ρ
            (fun a b ↦ if (-(1 : ℤ) ≤ a ∧ a < 1) ∧ (-(1 : ℤ) ≤ b ∧ b ≤ 1) then
              upwindFluxX2D (velX ρ) (fun i l ↦ eastValue2D ρ (sx ρ) 1 i l)
                (fun i l ↦ westValue2D ρ (sx ρ) 1 i l) a b else 0)
            (fun a b ↦ if (-(1 : ℤ) ≤ a ∧ a ≤ 1) ∧ (-(1 : ℤ) ≤ b ∧ b < 1) then
              upwindFluxY2D (velY ρ) (fun i l ↦ northValue2D ρ (sy ρ) 1 i l)
                (fun i l ↦ southValue2D ρ (sy ρ) 1 i l) a b else 0)
            p.1 p.2) =
        ∑ p ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) ×ˢ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ),
          forwardEulerStep2D (1 / 84) 1 1 ρ Fx Fy p.1 p.2 from rfl,
      sum_forwardEulerStep2D_Icc_eq 1 1 (1 / 84) 1 1 ρ Fx Fy
        (fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega))
        (fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega))
        (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega))
        (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega))]
    exact hρ.2

private lemma witness2D_diss_pos :
    let ξ₀ := discreteXi2D 1 1 1 1 witnessW2D (fun r ↦ 2 * r)
      (fun x y ↦ (x ^ 2 + y ^ 2) / 2) witnessRho02D
    let u₀ := discreteVelX2D 1 ξ₀
    let v₀ := discreteVelY2D 1 ξ₀
    let ρE₀ := fun j k ↦ eastValue2D witnessRho02D (adaptiveMinmodSlopeX2D 2 1 witnessRho02D) 1 j k
    let ρW₀ := fun j k ↦ westValue2D witnessRho02D (adaptiveMinmodSlopeX2D 2 1 witnessRho02D) 1 j k
    let ρN₀ := fun j k ↦ northValue2D witnessRho02D (adaptiveMinmodSlopeY2D 2 1 witnessRho02D) 1 j k
    let ρS₀ := fun j k ↦ southValue2D witnessRho02D (adaptiveMinmodSlopeY2D 2 1 witnessRho02D) 1 j k
    0 < discreteDissipation2D 1 1 1 1 u₀ v₀ ρE₀ ρW₀ ρN₀ ρS₀ := by
  intro ξ₀ u₀ v₀ ρE₀ ρW₀ ρN₀ ρS₀
  have hξ00 : ξ₀ 0 0 = 5 := by
    dsimp only [ξ₀]
    rw [discreteXi2D_def, Nat.cast_one, one_mul, one_mul, witness2D_W_eval (by decide) (by decide)]
    norm_num [witnessRho02D, cellCenter_def]
  have hξ10 : ξ₀ 1 0 = 7 / 2 := by
    dsimp only [ξ₀]
    rw [discreteXi2D_def, Nat.cast_one, one_mul, one_mul, witness2D_W_eval (by decide) (by decide)]
    norm_num [witnessRho02D, cellCenter_def]
  have hu0 : u₀ 0 0 ≠ 0 := by
    dsimp only [u₀]; rw [discreteVelX2D_def, zero_add, hξ00, hξ10]; norm_num
  rw [discreteDissipation2D_def, Nat.cast_one, one_mul, one_mul]
  let Sx := Finset.Ico (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1
  let Sy := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Ico (-1 : ℤ) 1
  let fX : ℤ × ℤ → ℝ := fun p ↦ (u₀ p.1 p.2) ^ 2 * min (ρE₀ p.1 p.2) (ρW₀ (p.1 + 1) p.2)
  let fY : ℤ × ℤ → ℝ := fun p ↦ (v₀ p.1 p.2) ^ 2 * min (ρN₀ p.1 p.2) (ρS₀ p.1 (p.2 + 1))
  have htermX_nn : ∀ p ∈ Sx, 0 ≤ fX p := fun p hp ↦ by
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hp
    exact mul_nonneg (sq_nonneg _)
      (le_min (witness2D_traces_pos p.1 (Finset.mem_Icc.mpr ⟨hp.1.1, hp.1.2.le⟩) p.2
        (Finset.mem_Icc.mpr hp.2)).1.le
        (witness2D_traces_pos (p.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) p.2
        (Finset.mem_Icc.mpr hp.2)).2.1.le)
  have htermY_nn : ∀ p ∈ Sy, 0 ≤ fY p := fun p hp ↦ by
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hp
    exact mul_nonneg (sq_nonneg _)
      (le_min (witness2D_traces_pos p.1 (Finset.mem_Icc.mpr hp.1) p.2
        (Finset.mem_Icc.mpr ⟨hp.2.1, hp.2.2.le⟩)).2.2.1.le
        (witness2D_traces_pos p.1 (Finset.mem_Icc.mpr hp.1) (p.2 + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2.2.le)
  have hmem : (0, 0) ∈ Sx := by decide
  have h00 : 0 < fX (0, 0) := mul_pos (sq_pos_of_ne_zero hu0)
    (lt_min (witness2D_traces_pos 0 (by decide) 0 (by decide)).1
      (witness2D_traces_pos 1 (by decide) 0 (by decide)).2.1)
  exact lt_of_lt_of_le h00
    (le_add_of_le_of_nonneg (Finset.single_le_sum (f := fX) htermX_nn hmem)
      (Finset.sum_nonneg htermY_nn))

/-- Non-degenerate concrete 2D witness (`Mx = My = 1`, `dx = dy = 1`, `θ = 2`,
`H r = r^2`, `V x y = (x^2 + y^2) / 2`, `W i l = -(max (1 - |i|) 0) * max (1 - |l|) 0`,
total mass `20`): verifies strict positivity of all four adaptive minmod traces and full
nonlinear 2D SSP-RK3 positivity and mass conservation at `dt = 1 / 84`. -/
theorem witness2D_positivity_and_mass :
    let W : ℤ → ℤ → ℝ := fun i l ↦ -(max (1 - |(i : ℝ)|) 0) * max (1 - |(l : ℝ)|) 0
    let ρ₀ : ℤ → ℤ → ℝ := fun j k ↦
      if k = 1 then (if j = -1 then 1 else if j = 0 then 2 else if j = 1 then 1 else 0)
      else if k = 0 then (if j = -1 then 2 else if j = 0 then 5 else if j = 1 then 3 else 0)
      else if k = -1 then (if j = -1 then 1 else if j = 0 then 3 else if j = 1 then 2 else 0)
      else 0
    let velX : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ := fun ρ ↦
      discreteVelX2D 1 (discreteXi2D 1 1 1 1 W (fun r ↦ 2 * r) (fun x y ↦ (x ^ 2 + y ^ 2) / 2) ρ)
    let velY : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ := fun ρ ↦
      discreteVelY2D 1 (discreteXi2D 1 1 1 1 W (fun r ↦ 2 * r) (fun x y ↦ (x ^ 2 + y ^ 2) / 2) ρ)
    let sx : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ := adaptiveMinmodSlopeX2D 2 1
    let sy : (ℤ → ℤ → ℝ) → ℤ → ℤ → ℝ := adaptiveMinmodSlopeY2D 2 1
    let L := semiDiscreteOp2DIcc 1 1 1 1 velX velY sx sy
    (∀ j ∈ Finset.Icc (-1 : ℤ) 1, ∀ k ∈ Finset.Icc (-1 : ℤ) 1,
      0 < eastValue2D ρ₀ (sx ρ₀) 1 j k ∧ 0 < westValue2D ρ₀ (sx ρ₀) 1 j k ∧
        0 < northValue2D ρ₀ (sy ρ₀) 1 j k ∧ 0 < southValue2D ρ₀ (sy ρ₀) 1 j k) ∧
    (∀ i ≤ 3, ∀ j ∈ Finset.Icc (-1 : ℤ) 1, ∀ k ∈ Finset.Icc (-1 : ℤ) 1,
      0 ≤ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L (1 / 84) ρ₀ i j k) ∧
    (∀ i ≤ 3, ∑ p ∈ Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L (1 / 84) ρ₀ i p.1 p.2 = 20) := by
  intro W ρ₀ velX velY sx sy L
  let S := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1
  let K : Set (ℤ → ℤ → ℝ) := {ρ | (∀ j k : ℤ, 0 ≤ ρ j k) ∧ ∑ p ∈ S, ρ p.1 p.2 = 20}
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb hab ↦
    ⟨fun j k ↦ add_nonneg (mul_nonneg ha (hx.1 j k)) (mul_nonneg hb (hy.1 j k)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2, ← add_mul, hab, one_mul]⟩
  have hρ₀_sum : ∑ p ∈ S, ρ₀ p.1 p.2 = 20 := by
    dsimp only [S]; rw [Finset.sum_product]; simp_rw [sum_Icc_neg1_1]; norm_num [ρ₀]
  have hρ₀_K : ρ₀ ∈ K := ⟨fun j k ↦ by dsimp [ρ₀]; split_ifs <;> norm_num, hρ₀_sum⟩
  have hrk := shuOsherRK3_2D_nonneg_Icc (Mx := 1) (My := 1) hK_conv
    (fun ρ hρ j _ k _ ↦ hρ.1 j k) hρ₀_K fun ρ hρ ↦ witness2D_step_in_K hρ
  exact ⟨witness2D_traces_pos, hrk.1, fun i hi ↦ (hrk.2 i hi).trans hρ₀_K.2⟩

/-- Non-degenerate concrete 2D entropy dissipation witness: proves strict decay `E' < 0`. -/
theorem witness2D_strict_dissipation :
    let W : ℤ → ℤ → ℝ := fun i l ↦ -(max (1 - |(i : ℝ)|) 0) * max (1 - |(l : ℝ)|) 0
    let ρ₀ : ℤ → ℤ → ℝ := fun j k ↦
      if k = 1 then (if j = -1 then 1 else if j = 0 then 2 else if j = 1 then 1 else 0)
      else if k = 0 then (if j = -1 then 2 else if j = 0 then 5 else if j = 1 then 3 else 0)
      else if k = -1 then (if j = -1 then 1 else if j = 0 then 3 else if j = 1 then 2 else 0)
      else 0
    let H : ℝ → ℝ := fun r ↦ r ^ 2
    let H' : ℝ → ℝ := fun r ↦ 2 * r
    let V : ℝ → ℝ → ℝ := fun x y ↦ (x ^ 2 + y ^ 2) / 2
    let ξ₀ : ℤ → ℤ → ℝ := discreteXi2D 1 1 1 1 W H' V ρ₀
    let u₀ : ℤ → ℤ → ℝ := discreteVelX2D 1 ξ₀
    let v₀ : ℤ → ℤ → ℝ := discreteVelY2D 1 ξ₀
    let sx₀ : ℤ → ℤ → ℝ := adaptiveMinmodSlopeX2D 2 1 ρ₀
    let sy₀ : ℤ → ℤ → ℝ := adaptiveMinmodSlopeY2D 2 1 ρ₀
    let ρE₀ : ℤ → ℤ → ℝ := fun j k ↦ eastValue2D ρ₀ sx₀ 1 j k
    let ρW₀ : ℤ → ℤ → ℝ := fun j k ↦ westValue2D ρ₀ sx₀ 1 j k
    let ρN₀ : ℤ → ℤ → ℝ := fun j k ↦ northValue2D ρ₀ sy₀ 1 j k
    let ρS₀ : ℤ → ℤ → ℝ := fun j k ↦ southValue2D ρ₀ sy₀ 1 j k
    let Fx₀ : ℤ → ℤ → ℝ := fun j k ↦
      if (-(1 : ℤ) ≤ j ∧ j < 1) ∧ (-(1 : ℤ) ≤ k ∧ k ≤ 1) then upwindFluxX2D u₀ ρE₀ ρW₀ j k
      else 0
    let Fy₀ : ℤ → ℤ → ℝ := fun j k ↦
      if (-(1 : ℤ) ≤ j ∧ j ≤ 1) ∧ (-(1 : ℤ) ≤ k ∧ k < 1) then upwindFluxY2D v₀ ρN₀ ρS₀ j k
      else 0
    let ρ : ℝ → ℤ → ℤ → ℝ := fun τ j k ↦
      ρ₀ j k + τ * (-(Fx₀ j k - Fx₀ (j - 1) k) / 1 - (Fy₀ j k - Fy₀ j (k - 1)) / 1)
    ∃ E' : ℝ, HasDerivAt (fun τ ↦ discreteEntropy2D 1 1 1 1 W H V (ρ τ)) E' 0 ∧
      E' ≤ -discreteDissipation2D 1 1 1 1 u₀ v₀ ρE₀ ρW₀ ρN₀ ρS₀ ∧ E' < 0 := by
  intro W ρ₀ H H' V ξ₀ u₀ v₀ sx₀ sy₀ ρE₀ ρW₀ ρN₀ ρS₀ Fx₀ Fy₀ ρ
  have hρ₀_eq : ρ 0 = ρ₀ := by funext j k; simp [ρ]
  obtain ⟨E', hEd, hEle, _⟩ := discreteEntropy2D_hasDerivAt_le (Mx := 1) (My := 1) (dx := 1)
    (dy := 1) (t := 0) (W := W) (H := H) (H' := H') (V := V) (ρ := ρ) (Fx := fun _ ↦ Fx₀)
    (Fy := fun _ ↦ Fy₀) (ρE := fun _ ↦ ρE₀) (ρW := fun _ ↦ ρW₀) (ρN := fun _ ↦ ρN₀)
    (ρS := fun _ ↦ ρS₀) one_pos one_pos (fun i l ↦ by simp [W, abs_neg])
    (fun j _ k _ ↦ ((hasDerivAt_const (0 : ℝ) (ρ₀ j k)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const
        (-(Fx₀ j k - Fx₀ (j - 1) k) / 1 - (Fy₀ j k - Fy₀ j (k - 1)) / 1))).congr_deriv
      (by ring))
    (fun j _ k _ ↦ by simpa [H, H'] using hasDerivAt_pow 2 (ρ 0 j k))
    (fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega))
    (fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega))
    (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega))
    (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega))
    (fun j hj k hk ↦ by
      simp only [Nat.cast_one, Finset.mem_Ico, Finset.mem_Icc] at hj hk
      dsimp only [Fx₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, hk⟩ h, hρ₀_eq])
    (fun j hj k hk ↦ by
      simp only [Nat.cast_one, Finset.mem_Ico, Finset.mem_Icc] at hj hk
      dsimp only [Fy₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, hk⟩ h, hρ₀_eq])
  rw [hρ₀_eq] at hEle
  exact ⟨E', hEd, hEle, lt_of_le_of_lt hEle (neg_lt_zero.mpr witness2D_diss_pos)⟩

end Witness2D

end Papers.arxiv_1402_4252
