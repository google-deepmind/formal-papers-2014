module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Mehdi Jafari, "Symmetry
   Reduction of the Two-Dimensional Ricci Flow Equation", arXiv:1408.0242 (v1),
   https://arxiv.org/abs/1408.0242, DOI: https://doi.org/10.1155/2013/373701. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Lie.AffineLine

/-!
# Core Definitions for the 2D Ricci Flow Symmetry Reduction Formalization

Defines the two-dimensional Ricci flow PDE (Eq. (2)), partial derivative operators and `C²`
solution predicates, the 6-dimensional symmetry Lie algebra `RicciFlowLieAlgebra` on the
canonical carrier `Fin 3 → TauCeti.LieAlgebra.AffineLine ℝ`, the infinitesimal symmetry vector
fields `vfX` (Eq. (3)), and the one-parameter symmetry groups `symGroup` (Eq. (4)).
-/

namespace Papers.arxiv_1408_0242

open TauCeti.LieAlgebra

/-- The canonical 6-dimensional Lie algebra carrier for the symmetry algebra `𝔤` of the
two-dimensional Ricci flow equation, realized as the product of three copies of the
two-dimensional affine Lie algebra `TauCeti.LieAlgebra.AffineLine ℝ` corresponding to the
commuting pairs `(X₁, X₅)`, `(X₂, X₆)`, and `(X₃, X₄)`. -/
public abbrev RicciFlowLieAlgebra : Type := Fin 3 → AffineLine ℝ

public section

/-! ### Partial Derivative Operators and PDE/ODE Solution Predicates -/

/-- Uncurry a 3-variable scalar function `(x, y, t) ↦ u x y t` to `ℝ × ℝ × ℝ → ℝ`. -/
def uncurry3 (u : ℝ → ℝ → ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ u p.1 p.2.1 p.2.2

@[simp] theorem uncurry3_apply (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    uncurry3 u (x, y, t) = u x y t := by rfl

/-- Uncurry a 2-variable scalar function `(z, w) ↦ f z w` to `ℝ × ℝ → ℝ`. -/
def uncurry2 (f : ℝ → ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q ↦ f q.1 q.2

@[simp] theorem uncurry2_apply (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    uncurry2 f (z, w) = f z w := by rfl

/-- Partial derivative `∂u/∂x` at `(x, y, t)`. -/
noncomputable def partialX (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun x' ↦ u x' y t) x

/-- Partial derivative `∂u/∂y` at `(x, y, t)`. -/
noncomputable def partialY (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun y' ↦ u x y' t) y

/-- Partial derivative `∂u/∂t` at `(x, y, t)`. -/
noncomputable def partialT (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun t' ↦ u x y t') t

/-- Mixed second partial derivative `∂²u/(∂y ∂x)` at `(x, y, t)`. -/
noncomputable def partialXY (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun y' ↦ partialX u x y' t) y

/-- Mixed second partial derivative `∂²u/(∂x ∂y)` at `(x, y, t)`. -/
noncomputable def partialYX (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun x' ↦ partialY u x' y t) x

theorem partialX_def (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialX u x y t = deriv (fun x' ↦ u x' y t) x := by rfl

theorem partialY_def (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialY u x y t = deriv (fun y' ↦ u x y' t) y := by rfl

theorem partialT_def (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialT u x y t = deriv (fun t' ↦ u x y t') t := by rfl

theorem partialXY_def (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialXY u x y t = deriv (fun y' ↦ partialX u x y' t) y := by rfl

theorem partialYX_def (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    partialYX u x y t = deriv (fun x' ↦ partialY u x' y t) x := by rfl

/-- Partial derivative `∂f/∂z` at `(z, w)`. -/
noncomputable def partialZ (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  deriv (fun z' ↦ f z' w) z

/-- Partial derivative `∂f/∂w` at `(z, w)`. -/
noncomputable def partialW (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  deriv (fun w' ↦ f z w') w

/-- Second partial derivative `∂²f/∂z²` at `(z, w)`. -/
noncomputable def partialZZ (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  deriv (fun z' ↦ partialZ f z' w) z

/-- Mixed second partial derivative `∂²f/(∂w ∂z)` at `(z, w)`. -/
noncomputable def partialZW (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  deriv (fun w' ↦ partialZ f z w') w

/-- Mixed second partial derivative `∂²f/(∂z ∂w)` at `(z, w)`. -/
noncomputable def partialWZ (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  deriv (fun z' ↦ partialW f z' w) z

/-- Second partial derivative `∂²f/∂w²` at `(z, w)`. -/
noncomputable def partialWW (f : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  deriv (fun w' ↦ partialW f z w') w

theorem partialZ_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    partialZ f z w = deriv (fun z' ↦ f z' w) z := by rfl

theorem partialW_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    partialW f z w = deriv (fun w' ↦ f z w') w := by rfl

theorem partialZZ_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    partialZZ f z w = deriv (fun z' ↦ partialZ f z' w) z := by rfl

theorem partialZW_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    partialZW f z w = deriv (fun w' ↦ partialZ f z w') w := by rfl

theorem partialWZ_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    partialWZ f z w = deriv (fun z' ↦ partialW f z' w) z := by rfl

theorem partialWW_def (f : ℝ → ℝ → ℝ) (z w : ℝ) :
    partialWW f z w = deriv (fun w' ↦ partialW f z w') w := by rfl

/-- The two-dimensional Ricci flow differential operator (Eq. (2), `main.tex:56-58`):
`u² u_t + u_y u_x - u u_{xy}`. -/
noncomputable def ricciFlow2DOp (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  (u x y t) ^ 2 * partialT u x y t + partialY u x y t * partialX u x y t -
    u x y t * partialXY u x y t

theorem ricciFlow2DOp_def (u : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    ricciFlow2DOp u x y t =
      (u x y t) ^ 2 * partialT u x y t + partialY u x y t * partialX u x y t -
        u x y t * partialXY u x y t := by rfl

/-- A `C²` classical solution of the two-dimensional Ricci flow PDE (Eq. (2), `main.tex:56-58`)
on an open domain `U ⊆ ℝ³`. Requiring `ContDiffAt ℝ 2` at every point of `U` rules out totalized
junk derivatives. -/
def IsRicciFlow2DSolution (U : Set (ℝ × ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsOpen U ∧ (∀ p ∈ U, ContDiffAt ℝ 2 (uncurry3 u) p) ∧
    ∀ p ∈ U, ricciFlow2DOp u p.1 p.2.1 p.2.2 = 0

theorem isRicciFlow2DSolution_iff (U : Set (ℝ × ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) :
    IsRicciFlow2DSolution U u ↔
      IsOpen U ∧ (∀ p ∈ U, ContDiffAt ℝ 2 (uncurry3 u) p) ∧
        ∀ p ∈ U, ricciFlow2DOp u p.1 p.2.1 p.2.2 = 0 := by rfl

/-- A `C²` classical solution of a two-variable reduced PDE `op f z w = 0` on an open domain
`V ⊆ ℝ²`. -/
def IsReducedPDESolution (op : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (V : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) : Prop :=
  IsOpen V ∧ (∀ q ∈ V, ContDiffAt ℝ 2 (uncurry2 f) q) ∧
    ∀ q ∈ V, op f q.1 q.2 = 0

theorem isReducedPDESolution_iff (op : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (V : Set (ℝ × ℝ)) (f : ℝ → ℝ → ℝ) :
    IsReducedPDESolution op V f ↔
      IsOpen V ∧ (∀ q ∈ V, ContDiffAt ℝ 2 (uncurry2 f) q) ∧
        ∀ q ∈ V, op f q.1 q.2 = 0 := by rfl

/-- A `C²` classical solution of a second-order ODE `op g s = 0` on an open domain `I ⊆ ℝ`. -/
def IsReducedODESolution (op : (ℝ → ℝ) → ℝ → ℝ) (I : Set ℝ) (g : ℝ → ℝ) : Prop :=
  IsOpen I ∧ (∀ s ∈ I, ContDiffAt ℝ 2 g s) ∧ ∀ s ∈ I, op g s = 0

theorem isReducedODESolution_iff (op : (ℝ → ℝ) → ℝ → ℝ) (I : Set ℝ) (g : ℝ → ℝ) :
    IsReducedODESolution op I g ↔
      IsOpen I ∧ (∀ s ∈ I, ContDiffAt ℝ 2 g s) ∧ ∀ s ∈ I, op g s = 0 := by rfl

/-! ### The 6-Dimensional Symmetry Lie Algebra `𝔤`, Vector Fields, and 1-Parameter Groups -/

/-- The six basis generators `X₁, ..., X₆` of `RicciFlowLieAlgebra` (Eq. (3) and Table 1,
`main.tex:60-84`), indexed by `Fin 6` (0-based: `0 ↦ X₁`, ..., `5 ↦ X₆`).
The commuting affine pairs are `(X₁, X₅)`, `(X₂, X₆)`, and `(X₃, X₄)`, satisfying
`[X₁, X₅] = X₁`, `[X₂, X₆] = X₂`, and `[X₃, X₄] = X₃`. -/
def genX (i : Fin 6) : RicciFlowLieAlgebra :=
  match i with
  | 0 => Pi.single 0 (AffineLine.translation ℝ)
  | 1 => Pi.single 1 (AffineLine.translation ℝ)
  | 2 => Pi.single 2 (AffineLine.translation ℝ)
  | 3 => Pi.single 2 (-AffineLine.dilation ℝ)
  | 4 => Pi.single 0 (-AffineLine.dilation ℝ)
  | 5 => Pi.single 1 (-AffineLine.dilation ℝ)

@[simp] theorem genX_0 : genX 0 = Pi.single 0 (AffineLine.translation ℝ) := by rfl
@[simp] theorem genX_1 : genX 1 = Pi.single 1 (AffineLine.translation ℝ) := by rfl
@[simp] theorem genX_2 : genX 2 = Pi.single 2 (AffineLine.translation ℝ) := by rfl
@[simp] theorem genX_3 : genX 3 = Pi.single 2 (-AffineLine.dilation ℝ) := by rfl
@[simp] theorem genX_4 : genX 4 = Pi.single 0 (-AffineLine.dilation ℝ) := by rfl
@[simp] theorem genX_5 : genX 5 = Pi.single 1 (-AffineLine.dilation ℝ) := by rfl

/-- Coordinate extraction `a₁, ..., a₆` of `X = ∑ᵢ aᵢ Xᵢ ∈ RicciFlowLieAlgebra`. -/
def coordX (X : RicciFlowLieAlgebra) (i : Fin 6) : ℝ :=
  match i with
  | 0 => (X 0).2
  | 1 => (X 1).2
  | 2 => (X 2).2
  | 3 => -(X 2).1
  | 4 => -(X 0).1
  | 5 => -(X 1).1

@[simp] theorem coordX_0 (X : RicciFlowLieAlgebra) : coordX X 0 = (X 0).2 := by rfl
@[simp] theorem coordX_1 (X : RicciFlowLieAlgebra) : coordX X 1 = (X 1).2 := by rfl
@[simp] theorem coordX_2 (X : RicciFlowLieAlgebra) : coordX X 2 = (X 2).2 := by rfl
@[simp] theorem coordX_3 (X : RicciFlowLieAlgebra) : coordX X 3 = -(X 2).1 := by rfl
@[simp] theorem coordX_4 (X : RicciFlowLieAlgebra) : coordX X 4 = -(X 0).1 := by rfl
@[simp] theorem coordX_5 (X : RicciFlowLieAlgebra) : coordX X 5 = -(X 1).1 := by rfl

/-- Construct an element `∑ᵢ aᵢ Xᵢ` of `RicciFlowLieAlgebra` from its 6 coordinates. -/
def mkX (a : Fin 6 → ℝ) : RicciFlowLieAlgebra :=
  fun k ↦ match k with
  | 0 => (-a 4, a 0)
  | 1 => (-a 5, a 1)
  | 2 => (-a 3, a 2)

@[simp] theorem coordX_mkX (a : Fin 6 → ℝ) (i : Fin 6) : coordX (mkX a) i = a i := by
  fin_cases i <;> simp [coordX, mkX]

@[simp] theorem mkX_coordX (X : RicciFlowLieAlgebra) : mkX (coordX X) = X := by
  funext k; fin_cases k <;> exact AffineLine.ext (by simp [mkX, coordX]) (by simp [mkX, coordX])

theorem mkX_eq_sum (a : Fin 6 → ℝ) : mkX a = ∑ i : Fin 6, a i • genX i := by
  funext k; fin_cases k <;>
    exact AffineLine.ext (by simp [Fin.sum_univ_six, mkX, genX])
      (by simp [Fin.sum_univ_six, mkX, genX])

theorem eq_sum_coordX (X : RicciFlowLieAlgebra) : X = ∑ i : Fin 6, coordX X i • genX i := by
  rw [← mkX_eq_sum, mkX_coordX]

/-- The linear equivalence between `RicciFlowLieAlgebra` and `Fin 6 → ℝ` given by `coordX`. -/
def ricciFlowCoordEquiv : RicciFlowLieAlgebra ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := coordX
  invFun := mkX
  left_inv := mkX_coordX
  right_inv a := by funext i; exact coordX_mkX a i
  map_add' X Y := by funext i; fin_cases i <;> simp [coordX] <;> ring
  map_smul' c X := by funext i; fin_cases i <;> simp [coordX]

/-- The ordered basis `{X₁, ..., X₆}` of `RicciFlowLieAlgebra`. -/
noncomputable def ricciFlowBasis : Module.Basis (Fin 6) ℝ RicciFlowLieAlgebra :=
  Module.Basis.ofEquivFun ricciFlowCoordEquiv

@[simp] theorem ricciFlowBasis_apply (i : Fin 6) : ricciFlowBasis i = genX i := by
  rw [ricciFlowBasis, Module.Basis.coe_ofEquivFun]
  change mkX (Pi.single i 1) = genX i
  fin_cases i <;> funext k <;> fin_cases k <;>
    exact AffineLine.ext (by simp [mkX, genX]) (by simp [mkX, genX])

@[simp] theorem ricciFlowBasis_repr (X : RicciFlowLieAlgebra) (i : Fin 6) :
    ricciFlowBasis.repr X i = coordX X i := by rfl

theorem finrank_ricciFlowLieAlgebra : Module.finrank ℝ RicciFlowLieAlgebra = 6 := by
  rw [Module.finrank_eq_card_basis ricciFlowBasis, Fintype.card_fin]

/-- Concrete infinitesimal generator vector fields `X₁, ..., X₆` on `ℝ⁴` with coordinates
`(x, y, t, u)` (Eq. (3), `main.tex:60-65`):
`X₁ = ∂_x`, `X₂ = ∂_y`, `X₃ = ∂_t`, `X₄ = t ∂_t + u ∂_u`, `X₅ = x ∂_x - u ∂_u`,
`X₆ = y ∂_y - u ∂_u`. -/
def vfX (i : Fin 6) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (x, y, t, u) := p
  match i with
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, t, u)
  | 4 => (x, 0, 0, -u)
  | 5 => (0, y, 0, -u)

@[simp] theorem vfX_0 (x y t u : ℝ) : vfX 0 (x, y, t, u) = (1, 0, 0, 0) := by rfl
@[simp] theorem vfX_1 (x y t u : ℝ) : vfX 1 (x, y, t, u) = (0, 1, 0, 0) := by rfl
@[simp] theorem vfX_2 (x y t u : ℝ) : vfX 2 (x, y, t, u) = (0, 0, 1, 0) := by rfl
@[simp] theorem vfX_3 (x y t u : ℝ) : vfX 3 (x, y, t, u) = (0, 0, t, u) := by rfl
@[simp] theorem vfX_4 (x y t u : ℝ) : vfX 4 (x, y, t, u) = (x, 0, 0, -u) := by rfl
@[simp] theorem vfX_5 (x y t u : ℝ) : vfX 5 (x, y, t, u) = (0, y, 0, -u) := by rfl

/-- Directional derivative of a function `I : ℝ × ℝ × ℝ × ℝ → ℝ` along a vector field
`V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def vfApply (V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ)
    (I : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ I p (V p)

theorem vfApply_def (V : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ)
    (I : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    vfApply V I p = fderiv ℝ I p (V p) := by rfl

/-- The six one-parameter symmetry groups `g₁(s), ..., g₆(s)` on `ℝ⁴` obtained by exponentiating
`X₁, ..., X₆` (Eq. (4), `main.tex:87-90`). -/
noncomputable def symGroup (i : Fin 6) (s : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (x, y, t, u) := p
  match i with
  | 0 => (x + s, y, t, u)
  | 1 => (x, y + s, t, u)
  | 2 => (x, y, t + s, u)
  | 3 => (x, y, t * Real.exp s, u * Real.exp s)
  | 4 => (x * Real.exp s, y, t, u * Real.exp (-s))
  | 5 => (x, y * Real.exp s, t, u * Real.exp (-s))

@[simp] theorem symGroup_0 (s x y t u : ℝ) :
    symGroup 0 s (x, y, t, u) = (x + s, y, t, u) := by rfl
@[simp] theorem symGroup_1 (s x y t u : ℝ) :
    symGroup 1 s (x, y, t, u) = (x, y + s, t, u) := by rfl
@[simp] theorem symGroup_2 (s x y t u : ℝ) :
    symGroup 2 s (x, y, t, u) = (x, y, t + s, u) := by rfl
@[simp] theorem symGroup_3 (s x y t u : ℝ) :
    symGroup 3 s (x, y, t, u) = (x, y, t * Real.exp s, u * Real.exp s) := by rfl
@[simp] theorem symGroup_4 (s x y t u : ℝ) :
    symGroup 4 s (x, y, t, u) = (x * Real.exp s, y, t, u * Real.exp (-s)) := by rfl
@[simp] theorem symGroup_5 (s x y t u : ℝ) :
    symGroup 5 s (x, y, t, u) = (x, y * Real.exp s, t, u * Real.exp (-s)) := by rfl

end

end Papers.arxiv_1408_0242
