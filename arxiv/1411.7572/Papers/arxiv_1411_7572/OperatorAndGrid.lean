
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuil H. Georgoulis, Omar Lakkis,
   Charalambos G. Makridakis, Juha M. Virtanen, "A posteriori error estimates for leap-frog
   and cosine methods for second order evolution problems", arXiv:1411.7572 (v1),
   https://arxiv.org/abs/1411.7572, DOI: https://doi.org/10.1137/140996318. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections
   5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive-Definite Symmetric Operators, Energy Norm, and Staggered Time Grids

This module provides the functional-analytic and time-discretization primitives for
Georgoulis, Lakkis, Makridakis, and Virtanen (`arXiv:1411.7572v1`):

## Main declarations

- `SelfAdjointPosDefOperator`: a densely defined, symmetric, positive-definite linear operator
  `A` on a real Hilbert space `H` together with its positive square root `A^{1/2}` satisfying
  `A = (A^{1/2})^2` on `D(A)`.
- `energyInner` and `energyNorm`: the energy inner product
  `⟪⟪(φ₁, φ₂), (ψ₁, ψ₂)⟫⟫ = ⟪A^{1/2} φ₁, A^{1/2} ψ₁⟫ + ⟪φ₂, ψ₂⟫` and induced norm `|||Φ|||` on
  `D(A^{1/2}) × H`, together with Cauchy-Schwarz, triangle inequality, and derivative identities.
- `gridNode`, `fwdDiff`, `secondDiff`, `pwLinear`, `pwConstLeft`, `pwConstMid`: uniform and
  staggered time meshes, discrete difference operators, continuous piecewise linear interpolants,
  piecewise constant midpoint interpolants, and exact midpoint quadrature for affine functions.

## Source correspondence

- Section 1 (lines 373–415): model operator `A`, time grid `t^n`, and discrete
  operators `∂` and `∂²`.
- Section 2 (lines 506–576): piecewise linear and piecewise constant
  midpoint interpolants on primal and staggered time meshes.
- Section 3 (lines 757–787): energy inner product `⟪⟪·, ·⟫⟫`, energy
  norm `|||·|||`, and energy differentiation identity.
-/

@[expose] public section

namespace Papers.arxiv_1411_7572

open scoped RealInnerProductSpace

section Operator

/-- A densely defined, symmetric, positive-definite linear operator `A` on a real Hilbert space
`H`, equipped with its positive square-root operator `A^{1/2}` on `D(A^{1/2}) ⊇ D(A)`. -/
structure SelfAdjointPosDefOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The unbounded linear operator `A : D(A) → H`. -/
  op : H →ₗ.[ℝ] H
  /-- The positive square-root operator `A^{1/2} : D(A^{1/2}) → H`. -/
  sqrtOp : H →ₗ.[ℝ] H
  /-- Density of `D(A)` in `H`. -/
  dense_domain : Dense (op.domain : Set H)
  /-- Domain inclusion `D(A) ≤ D(A^{1/2})`. -/
  domain_le : op.domain ≤ sqrtOp.domain
  /-- `A^{1/2}` maps `D(A)` into `D(A^{1/2})`. -/
  sqrt_maps_domain : ∀ (x : H) (hx : x ∈ op.domain), sqrtOp ⟨x, domain_le hx⟩ ∈ sqrtOp.domain
  /-- Factorization `A = (A^{1/2})^2` on `D(A)`. -/
  sqrt_sq : ∀ x : op.domain,
    sqrtOp ⟨sqrtOp ⟨x.1, domain_le x.2⟩, sqrt_maps_domain x.1 x.2⟩ = op x
  /-- Symmetry of `A^{1/2}` on `D(A^{1/2})`. -/
  sqrt_symm : ∀ x y : sqrtOp.domain, inner ℝ (sqrtOp x) (y : H) = inner ℝ (x : H) (sqrtOp y)
  /-- Positive definiteness of `A^{1/2}` on `D(A^{1/2})`. -/
  sqrt_pos : ∀ x : sqrtOp.domain, x ≠ 0 → 0 < inner ℝ (sqrtOp x) (sqrtOp x)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Embed an element of `D(A)` into `D(A^{1/2})`. -/
def SelfAdjointPosDefOperator.toSqrtDomain (A : SelfAdjointPosDefOperator H)
    (x : A.op.domain) : A.sqrtOp.domain :=
  ⟨x.1, A.domain_le x.2⟩

theorem SelfAdjointPosDefOperator.toSqrtDomain_def (A : SelfAdjointPosDefOperator H)
    (x : A.op.domain) : A.toSqrtDomain x = ⟨x.1, A.domain_le x.2⟩ :=
  rfl

@[simp]
theorem SelfAdjointPosDefOperator.coe_toSqrtDomain (A : SelfAdjointPosDefOperator H)
    (x : A.op.domain) : ((A.toSqrtDomain x : A.sqrtOp.domain) : H) = (x : H) :=
  rfl

/-- Duality identity `⟪A^{1/2} x, A^{1/2} y⟫ = ⟪x, A y⟫` for `x ∈ D(A^{1/2})` and `y ∈ D(A)`. -/
theorem SelfAdjointPosDefOperator.inner_sqrt_eq_inner_op (A : SelfAdjointPosDefOperator H)
    (x : A.sqrtOp.domain) (y : A.op.domain) :
    inner ℝ (A.sqrtOp x) (A.sqrtOp (A.toSqrtDomain y)) = inner ℝ (x : H) (A.op y) := by
  let sy : A.sqrtOp.domain := ⟨A.sqrtOp (A.toSqrtDomain y), A.sqrt_maps_domain y.1 y.2⟩
  have h1 : inner ℝ (A.sqrtOp x) (sy : H) = inner ℝ (x : H) (A.sqrtOp sy) := A.sqrt_symm x sy
  have hsy : A.sqrtOp sy = A.op y := A.sqrt_sq y
  rw [hsy] at h1
  exact h1

/-- Symmetry of `A` on `D(A)`. -/
theorem SelfAdjointPosDefOperator.op_symm (A : SelfAdjointPosDefOperator H)
    (x y : A.op.domain) : inner ℝ (A.op x) (y : H) = inner ℝ (x : H) (A.op y) := by
  have h1 := A.inner_sqrt_eq_inner_op (A.toSqrtDomain x) y
  have h2 := A.inner_sqrt_eq_inner_op (A.toSqrtDomain y) x
  rw [real_inner_comm (A.sqrtOp (A.toSqrtDomain y)) (A.sqrtOp (A.toSqrtDomain x))] at h1
  rw [real_inner_comm (y : H) (A.op x)]
  exact h2.symm.trans h1

/-- Positive definiteness of `A` on `D(A)`. -/
theorem SelfAdjointPosDefOperator.op_pos (A : SelfAdjointPosDefOperator H)
    (x : A.op.domain) (hx : x ≠ 0) : 0 < inner ℝ (A.op x) (x : H) := by
  have hx' : A.toSqrtDomain x ≠ 0 := by
    intro h0
    apply hx
    ext
    exact congrArg (Subtype.val : A.sqrtOp.domain → H) h0
  have h1 := A.inner_sqrt_eq_inner_op (A.toSqrtDomain x) x
  rw [A.coe_toSqrtDomain] at h1
  rw [real_inner_comm (x : H) (A.op x), ← h1]
  exact A.sqrt_pos (A.toSqrtDomain x) hx'

/-- Energy inner product `⟪⟪(φ₁, φ₂), (ψ₁, ψ₂)⟫⟫ = ⟪A^{1/2} φ₁, A^{1/2} ψ₁⟫ + ⟪φ₂, ψ₂⟫`
on `D(A^{1/2}) × H`. -/
def energyInner (A : SelfAdjointPosDefOperator H) (Φ Ψ : A.sqrtOp.domain × H) : ℝ :=
  inner ℝ (A.sqrtOp Φ.1) (A.sqrtOp Ψ.1) + inner ℝ Φ.2 Ψ.2

theorem energyInner_def (A : SelfAdjointPosDefOperator H) (Φ Ψ : A.sqrtOp.domain × H) :
    energyInner A Φ Ψ = inner ℝ (A.sqrtOp Φ.1) (A.sqrtOp Ψ.1) + inner ℝ Φ.2 Ψ.2 :=
  rfl

/-- Energy norm `|||Φ||| = (‖A^{1/2} φ₁‖² + ‖φ₂‖²)^{1/2}` on `D(A^{1/2}) × H`. -/
noncomputable def energyNorm (A : SelfAdjointPosDefOperator H) (Φ : A.sqrtOp.domain × H) : ℝ :=
  Real.sqrt (energyInner A Φ Φ)

theorem energyNorm_def (A : SelfAdjointPosDefOperator H) (Φ : A.sqrtOp.domain × H) :
    energyNorm A Φ = Real.sqrt (energyInner A Φ Φ) :=
  rfl

theorem energyInner_self_eq_norm_sq (A : SelfAdjointPosDefOperator H)
    (Φ : A.sqrtOp.domain × H) :
    energyInner A Φ Φ = ‖A.sqrtOp Φ.1‖ ^ 2 + ‖Φ.2‖ ^ 2 := by
  rw [energyInner_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem energyInner_self_nonneg (A : SelfAdjointPosDefOperator H) (Φ : A.sqrtOp.domain × H) :
    0 ≤ energyInner A Φ Φ := by
  rw [energyInner_self_eq_norm_sq]
  positivity

@[simp]
theorem energyNorm_nonneg (A : SelfAdjointPosDefOperator H) (Φ : A.sqrtOp.domain × H) :
    0 ≤ energyNorm A Φ :=
  Real.sqrt_nonneg _

@[simp]
theorem energyNorm_sq (A : SelfAdjointPosDefOperator H) (Φ : A.sqrtOp.domain × H) :
    energyNorm A Φ ^ 2 = energyInner A Φ Φ :=
  Real.sq_sqrt (energyInner_self_nonneg A Φ)

theorem energyInner_symm (A : SelfAdjointPosDefOperator H)
    (Φ Ψ : A.sqrtOp.domain × H) :
    energyInner A Φ Ψ = energyInner A Ψ Φ := by
  simp only [energyInner_def, real_inner_comm]

theorem energyInner_add_left (A : SelfAdjointPosDefOperator H)
    (Φ₁ Φ₂ Ψ : A.sqrtOp.domain × H) :
    energyInner A (Φ₁ + Φ₂) Ψ = energyInner A Φ₁ Ψ + energyInner A Φ₂ Ψ := by
  simp only [energyInner_def, Prod.fst_add, Prod.snd_add, A.sqrtOp.map_add, inner_add_left]
  ring

theorem energyInner_add_right (A : SelfAdjointPosDefOperator H)
    (Φ Ψ₁ Ψ₂ : A.sqrtOp.domain × H) :
    energyInner A Φ (Ψ₁ + Ψ₂) = energyInner A Φ Ψ₁ + energyInner A Φ Ψ₂ := by
  rw [energyInner_symm, energyInner_add_left,
    energyInner_symm A Ψ₁ Φ, energyInner_symm A Ψ₂ Φ]

theorem energyInner_smul_left (A : SelfAdjointPosDefOperator H) (c : ℝ)
    (Φ Ψ : A.sqrtOp.domain × H) :
    energyInner A (c • Φ) Ψ = c * energyInner A Φ Ψ := by
  simp only [energyInner_def, Prod.smul_fst, Prod.smul_snd, A.sqrtOp.map_smul, inner_smul_left,
    RCLike.conj_to_real]
  ring

theorem energyInner_smul_right (A : SelfAdjointPosDefOperator H) (c : ℝ)
    (Φ Ψ : A.sqrtOp.domain × H) :
    energyInner A Φ (c • Ψ) = c * energyInner A Φ Ψ := by
  rw [energyInner_symm, energyInner_smul_left, energyInner_symm]

/-- Cauchy-Schwarz inequality for the energy inner product `⟪⟪·, ·⟫⟫`. -/
theorem abs_energyInner_le (A : SelfAdjointPosDefOperator H)
    (Φ Ψ : A.sqrtOp.domain × H) :
    abs (energyInner A Φ Ψ) ≤ energyNorm A Φ * energyNorm A Ψ := by
  have hcs1 : abs (inner ℝ (A.sqrtOp Φ.1) (A.sqrtOp Ψ.1)) ≤
      ‖A.sqrtOp Φ.1‖ * ‖A.sqrtOp Ψ.1‖ :=
    abs_real_inner_le_norm _ _
  have hcs2 : abs (inner ℝ Φ.2 Ψ.2) ≤ ‖Φ.2‖ * ‖Ψ.2‖ :=
    abs_real_inner_le_norm _ _
  have htri : abs (energyInner A Φ Ψ) ≤
      ‖A.sqrtOp Φ.1‖ * ‖A.sqrtOp Ψ.1‖ + ‖Φ.2‖ * ‖Ψ.2‖ := by
    rw [energyInner_def]
    exact (abs_add_le _ _).trans (add_le_add hcs1 hcs2)
  have hsq : (‖A.sqrtOp Φ.1‖ * ‖A.sqrtOp Ψ.1‖ + ‖Φ.2‖ * ‖Ψ.2‖) ^ 2 ≤
      (energyNorm A Φ * energyNorm A Ψ) ^ 2 := by
    rw [mul_pow, energyNorm_sq, energyNorm_sq,
      energyInner_self_eq_norm_sq, energyInner_self_eq_norm_sq]
    nlinarith [sq_nonneg (‖A.sqrtOp Φ.1‖ * ‖Ψ.2‖ - ‖Φ.2‖ * ‖A.sqrtOp Ψ.1‖)]
  have hnonneg : 0 ≤ energyNorm A Φ * energyNorm A Ψ :=
    mul_nonneg (energyNorm_nonneg A Φ) (energyNorm_nonneg A Ψ)
  refine htri.trans ?_
  nlinarith [norm_nonneg (A.sqrtOp Φ.1), norm_nonneg (A.sqrtOp Ψ.1),
    norm_nonneg Φ.2, norm_nonneg Ψ.2]

/-- Triangle inequality for the energy norm `|||·|||`. -/
theorem energyNorm_add_le (A : SelfAdjointPosDefOperator H)
    (Φ Ψ : A.sqrtOp.domain × H) :
    energyNorm A (Φ + Ψ) ≤ energyNorm A Φ + energyNorm A Ψ := by
  have hsq : energyNorm A (Φ + Ψ) ^ 2 ≤ (energyNorm A Φ + energyNorm A Ψ) ^ 2 := by
    rw [energyNorm_sq, energyInner_add_left, energyInner_add_right, energyInner_add_right,
      energyInner_symm A Ψ Φ, ← energyNorm_sq A Φ, ← energyNorm_sq A Ψ]
    have hcs : energyInner A Φ Ψ ≤ energyNorm A Φ * energyNorm A Ψ :=
      (le_abs_self _).trans (abs_energyInner_le A Φ Ψ)
    linarith
  have hrhs : 0 ≤ energyNorm A Φ + energyNorm A Ψ :=
    add_nonneg (energyNorm_nonneg A Φ) (energyNorm_nonneg A Ψ)
  nlinarith [energyNorm_nonneg A (Φ + Ψ)]

/-- Differentiating `t ↦ (1/2) * ‖w t‖²` along a differentiable Hilbert-space curve. -/
theorem hasDerivAt_half_norm_sq {w w' : ℝ → H} {t : ℝ} (hw : HasDerivAt w (w' t) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖w s‖ ^ 2) (inner ℝ (w' t) (w t)) t := by
  have h1 : HasDerivAt (fun s ↦ inner ℝ (w s) (w s))
      (inner ℝ (w t) (w' t) + inner ℝ (w' t) (w t)) t :=
    _root_.HasDerivAt.inner (𝕜 := ℝ) hw hw
  have h2 : (fun s ↦ (1 / 2 : ℝ) * ‖w s‖ ^ 2) =
      (fun s ↦ (1 / 2 : ℝ) * inner ℝ (w s) (w s)) := by
    ext s
    rw [real_inner_self_eq_norm_sq]
  rw [h2]
  convert h1.const_mul (1 / 2 : ℝ) using 1
  rw [real_inner_comm (w t) (w' t)]
  ring

end Operator

section Grid

/-- Uniform grid node `a + n * k`. For `a = 0`, `gridNode 0 k n = t^n = n k`;
for `a = k / 2`, `gridNode (k / 2) k n = t^{n+1/2} = (n + 1/2) k`. -/
def gridNode (a k : ℝ) (n : ℤ) : ℝ :=
  a + (n : ℝ) * k

theorem gridNode_def (a k : ℝ) (n : ℤ) :
    gridNode a k n = a + (n : ℝ) * k :=
  rfl

@[simp]
theorem gridNode_zero (a k : ℝ) : gridNode a k 0 = a := by
  simp [gridNode]

theorem gridNode_add_one (a k : ℝ) (n : ℤ) :
    gridNode a k (n + 1) = gridNode a k n + k := by
  simp only [gridNode, Int.cast_add, Int.cast_one]
  ring

theorem gridNode_sub_one (a k : ℝ) (n : ℤ) :
    gridNode a k (n - 1) = gridNode a k n - k := by
  simp only [gridNode, Int.cast_sub, Int.cast_one]
  ring

theorem gridNode_midpoint (a k : ℝ) (n : ℤ) :
    (gridNode a k n + gridNode a k (n + 1)) / 2 = gridNode a k n + k / 2 := by
  rw [gridNode_add_one]
  ring

/-- Floor cell index `⌊(t - a) / k⌋` selecting the cell `[gridNode a k n, gridNode a k (n + 1))`. -/
noncomputable def cellIndex (a k t : ℝ) : ℤ :=
  ⌊(t - a) / k⌋

theorem cellIndex_eq_iff {a k t : ℝ} (hk : 0 < k) (n : ℤ) :
    cellIndex a k t = n ↔ gridNode a k n ≤ t ∧ t < gridNode a k (n + 1) := by
  rw [cellIndex, Int.floor_eq_iff, le_div_iff₀ hk, div_lt_iff₀ hk]
  simp only [gridNode, Int.cast_add, Int.cast_one]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Ceiling-based left cell index `⌈(t - a) / k⌉ - 1` selecting
`(gridNode a k n, gridNode a k (n + 1)]`. -/
noncomputable def leftCellIndex (a k t : ℝ) : ℤ :=
  ⌈(t - a) / k⌉ - 1

theorem leftCellIndex_eq_iff {a k t : ℝ} (hk : 0 < k) (n : ℤ) :
    leftCellIndex a k t = n ↔ gridNode a k n < t ∧ t ≤ gridNode a k (n + 1) := by
  rw [leftCellIndex, sub_eq_iff_eq_add, Int.ceil_eq_iff, lt_div_iff₀ hk, div_le_iff₀ hk]
  simp only [gridNode, Int.cast_add, Int.cast_one]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Piecewise constant function taking value `c n` on `(gridNode a k n, gridNode a k (n + 1)]`. -/
noncomputable def pwConstLeft {α : Type*} (a k : ℝ) (c : ℤ → α) (t : ℝ) : α :=
  c (leftCellIndex a k t)

theorem pwConstLeft_eq_on_Ioc {α : Type*} {a k : ℝ} (hk : 0 < k) (c : ℤ → α) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioc (gridNode a k n) (gridNode a k (n + 1))) :
    pwConstLeft a k c t = c n := by
  rw [pwConstLeft, (leftCellIndex_eq_iff hk n).2 ht]

/-- Piecewise constant midpoint interpolant on `{(gridNode a k n, gridNode a k (n + 1)]}`. -/
noncomputable def pwConstMid {α : Type*} (a k : ℝ) (g : ℝ → α) (t : ℝ) : α :=
  pwConstLeft a k (fun n ↦ g (gridNode a k n + k / 2)) t

theorem pwConstMid_eq_on_Ioc {α : Type*} {a k : ℝ} (hk : 0 < k) (g : ℝ → α) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioc (gridNode a k n) (gridNode a k (n + 1))) :
    pwConstMid a k g t = g (gridNode a k n + k / 2) :=
  pwConstLeft_eq_on_Ioc hk (fun m ↦ g (gridNode a k m + k / 2)) n ht

end Grid

section VectorInterpolants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward difference `∂U^{n+1} = (U^{n+1} - U^n) / k`. -/
noncomputable def fwdDiff (k : ℝ) (U : ℤ → E) (n : ℤ) : E :=
  k⁻¹ • (U (n + 1) - U n)

theorem fwdDiff_def (k : ℝ) (U : ℤ → E) (n : ℤ) :
    fwdDiff k U n = k⁻¹ • (U (n + 1) - U n) :=
  rfl

/-- Second difference `∂²U^{n+1} = (∂U^{n+1} - ∂U^n) / k = (U^{n+1} - 2 U^n + U^{n-1}) / k²`. -/
noncomputable def secondDiff (k : ℝ) (U : ℤ → E) (n : ℤ) : E :=
  (k ^ 2)⁻¹ • (U (n + 1) - (2 : ℝ) • U n + U (n - 1))

theorem secondDiff_def (k : ℝ) (U : ℤ → E) (n : ℤ) :
    secondDiff k U n = (k ^ 2)⁻¹ • (U (n + 1) - (2 : ℝ) • U n + U (n - 1)) :=
  rfl

theorem secondDiff_eq_fwdDiff (k : ℝ) (U : ℤ → E) (n : ℤ) :
    secondDiff k U n = fwdDiff k (fwdDiff k U) (n - 1) := by
  simp only [secondDiff_def, fwdDiff_def, sub_add_cancel]
  rw [← smul_sub, smul_smul, sq, mul_inv]
  congr 1
  module

/-- Continuous piecewise linear interpolant of `y : ℤ → E` on the uniform mesh
`{gridNode a k n}_{n ∈ ℤ}`. -/
noncomputable def pwLinear (a k : ℝ) (y : ℤ → E) (t : ℝ) : E :=
  let n := cellIndex a k t
  y n + ((t - gridNode a k n) / k) • (y (n + 1) - y n)

theorem pwLinear_def (a k : ℝ) (y : ℤ → E) (t : ℝ) :
    pwLinear a k y t =
      y (cellIndex a k t) + ((t - gridNode a k (cellIndex a k t)) / k) •
        (y (cellIndex a k t + 1) - y (cellIndex a k t)) :=
  rfl

theorem pwLinear_eq_on_Icc {a k : ℝ} (hk : 0 < k) (y : ℤ → E) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc (gridNode a k n) (gridNode a k (n + 1))) :
    pwLinear a k y t = y n + ((t - gridNode a k n) / k) • (y (n + 1) - y n) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hidx : cellIndex a k t = n := (cellIndex_eq_iff hk n).2 ⟨ht.1, hlt⟩
    rw [pwLinear_def, hidx]
  · have hlt2 : gridNode a k (n + 1) < gridNode a k (n + 1 + 1) := by
      rw [gridNode_add_one a k (n + 1)]
      linarith
    have hidx : cellIndex a k (gridNode a k (n + 1)) = n + 1 :=
      (cellIndex_eq_iff hk (n + 1)).2 ⟨le_rfl, hlt2⟩
    rw [pwLinear_def, hidx, gridNode_add_one, add_sub_cancel_left, div_self (ne_of_gt hk)]
    simp

@[simp]
theorem pwLinear_at_node {a k : ℝ} (hk : 0 < k) (y : ℤ → E) (n : ℤ) :
    pwLinear a k y (gridNode a k n) = y n := by
  have hmem : gridNode a k n ∈ Set.Icc (gridNode a k n) (gridNode a k (n + 1)) := by
    rw [gridNode_add_one]
    exact ⟨le_rfl, by linarith⟩
  rw [pwLinear_eq_on_Icc hk y n hmem]
  simp

theorem pwLinear_at_midpoint {a k : ℝ} (hk : 0 < k) (y : ℤ → E) (n : ℤ) :
    pwLinear a k y (gridNode a k n + k / 2) = (1 / 2 : ℝ) • (y n + y (n + 1)) := by
  have hmem : gridNode a k n + k / 2 ∈ Set.Icc (gridNode a k n) (gridNode a k (n + 1)) := by
    rw [gridNode_add_one]
    exact ⟨by linarith, by linarith⟩
  rw [pwLinear_eq_on_Icc hk y n hmem, add_sub_cancel_left]
  have hcoeff : (k / 2) / k = 1 / 2 := by
    field_simp [ne_of_gt hk]
  rw [hcoeff]
  module

theorem pwLinear_continuousOn_Icc {a k : ℝ} (hk : 0 < k) (y : ℤ → E) (n : ℤ) :
    ContinuousOn (pwLinear a k y) (Set.Icc (gridNode a k n) (gridNode a k (n + 1))) := by
  have hcont : Continuous (fun t : ℝ ↦ y n + ((t - gridNode a k n) / k) • (y (n + 1) - y n)) := by
    fun_prop
  refine hcont.continuousOn.congr ?_
  intro t ht
  exact pwLinear_eq_on_Icc hk y n ht

/-- Global continuity of the piecewise linear interpolant `pwLinear a k y`. -/
theorem pwLinear_continuous {a k : ℝ} (hk : 0 < k) (y : ℤ → E) :
    Continuous (pwLinear a k y) := by
  rw [continuous_iff_continuousAt]
  intro t
  set n := cellIndex a k t
  have ht : gridNode a k n ≤ t ∧ t < gridNode a k (n + 1) := (cellIndex_eq_iff hk n).1 rfl
  have hleft : ContinuousOn (pwLinear a k y) (Set.Icc (gridNode a k (n - 1)) (gridNode a k n)) := by
    simpa [sub_add_cancel] using pwLinear_continuousOn_Icc hk y (n - 1)
  have hunion : ContinuousOn (pwLinear a k y)
      (Set.Icc (gridNode a k (n - 1)) (gridNode a k n) ∪
        Set.Icc (gridNode a k n) (gridNode a k (n + 1))) :=
    hleft.union_of_isClosed (pwLinear_continuousOn_Icc hk y n) isClosed_Icc isClosed_Icc
  have hnhds : Set.Icc (gridNode a k (n - 1)) (gridNode a k n) ∪
      Set.Icc (gridNode a k n) (gridNode a k (n + 1)) ∈ nhds t := by
    have heq : Set.Icc (gridNode a k (n - 1)) (gridNode a k n) ∪
        Set.Icc (gridNode a k n) (gridNode a k (n + 1)) =
        Set.Icc (gridNode a k (n - 1)) (gridNode a k (n + 1)) := by
      apply Set.Icc_union_Icc_eq_Icc
      · rw [gridNode_sub_one]; linarith
      · rw [gridNode_add_one]; linarith
    rw [heq]
    apply Icc_mem_nhds
    · rw [gridNode_sub_one]; linarith
    · exact ht.2
  exact hunion.continuousAt hnhds

/-- Derivative of `pwLinear a k y` on the open cell `(gridNode a k n, gridNode a k (n + 1))`. -/
theorem pwLinear_hasDerivAt {a k : ℝ} (hk : 0 < k) (y : ℤ → E) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo (gridNode a k n) (gridNode a k (n + 1))) :
    HasDerivAt (pwLinear a k y) (fwdDiff k y n) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ y n + ((s - gridNode a k n) / k) • (y (n + 1) - y n))
      (k⁻¹ • (y (n + 1) - y n)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - gridNode a k n) / k) k⁻¹ t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const (gridNode a k n)).mul_const k⁻¹
    simpa using (h1.smul_const (y (n + 1) - y n)).const_add (y n)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact pwLinear_eq_on_Icc hk y n ⟨le_of_lt hs.1, le_of_lt hs.2⟩

theorem pwConstLeft_hasDerivAt {a k : ℝ} (hk : 0 < k) (c : ℤ → E) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo (gridNode a k n) (gridNode a k (n + 1))) :
    HasDerivAt (pwConstLeft a k c) 0 t := by
  refine (hasDerivAt_const t (c n)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact pwConstLeft_eq_on_Ioc hk c n ⟨hs.1, le_of_lt hs.2⟩

/-- Exact midpoint quadrature rule for affine functions `t ↦ y₀ + ((t - a) / k) • d` on
`[a, a + k]`. -/
theorem intervalIntegral_affine_midpoint [CompleteSpace E] {a k : ℝ} (hk : k ≠ 0)
    (y₀ d : E) :
    (∫ t in a..(a + k), (y₀ + ((t - a) / k) • d)) = k • (y₀ + (1 / 2 : ℝ) • d) := by
  let F : ℝ → E := fun t ↦ t • y₀ + (((t - a) ^ 2) / (2 * k)) • d
  have hderiv : ∀ t ∈ Set.uIcc a (a + k), HasDerivAt F (y₀ + ((t - a) / k) • d) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s • y₀) y₀ t := by
      simpa using (hasDerivAt_id t).smul_const y₀
    have h2 : HasDerivAt (fun s : ℝ ↦ ((s - a) ^ 2) / (2 * k)) ((t - a) / k) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) ((2 : ℕ) * (t - a) ^ 1 * 1) t :=
        ((hasDerivAt_id t).sub_const a).pow 2
      convert hp.div_const (2 * k) using 1
      push_cast
      field_simp [hk]
    exact h1.add (h2.smul_const d)
  have hint : IntervalIntegrable (fun t ↦ y₀ + ((t - a) / k) • d)
      MeasureTheory.volume a (a + k) := by
    have hcont : Continuous (fun t : ℝ ↦ y₀ + ((t - a) / k) • d) := by fun_prop
    exact hcont.intervalIntegrable a (a + k)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  have h1 : ((a + k - a) ^ 2) / (2 * k) = k / 2 := by
    rw [add_sub_cancel_left]
    field_simp [hk]
  have h2 : ((a - a) ^ 2) / (2 * k) = 0 := by simp
  rw [h1, h2, zero_smul, add_zero]
  rw [add_smul, smul_add, smul_smul]
  have hk2 : k * (1 / 2 : ℝ) = k / 2 := by ring
  rw [hk2]
  abel

end VectorInterpolants

end Papers.arxiv_1411_7572
