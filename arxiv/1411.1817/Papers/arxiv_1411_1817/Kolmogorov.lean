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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_1411_1817.ConvectionDiffusion
public import Papers.arxiv_1411_1817.ExitTime

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backward and Forward Kolmogorov Equations

This module formalizes Section 7 (lines 377–399) of Nathanial Burch,
Marta D'Elia, and R. B. Lehoucq, *The exit-time problem for a Markov jump process*
(`arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under standard Lean axioms,
connecting Sections 5–6 (`ConvectionDiffusion`) and Section 8 (`ExitTime`).

## Main declarations

* **Forward and backward Kolmogorov operators**: `forwardKolmogorovOp`,
  `backwardKolmogorovOp`, with `_def`, `_apply`, and linearity APIs.
* **Bridges to convection-diffusion and master operators**:
  `forwardKolmogorovOp_eq_nonlocalConvDiffOp`, `forwardKolmogorovOp_eq_confinedMasterOp`,
  `forwardKolmogorovOp_eq_confinedMasterOp_of_symm`, `backwardKolmogorovOp_eq_backwardMasterOp`,
  and `backwardKolmogorovOp_eq_backwardMasterOp_of_symm`.
* **Weak adjoint duality**:
  `integral_mul_forwardKolmogorovOp_eq_integral_mul_backwardKolmogorovOp` (direct proof via
  `IsAntisymKernel.setIntegral_mul_nonlocalDivOn_eq` and pointwise self-adjointness
  `IsSelfAdjoint (θ x y)`) and
  `integral_mul_forwardKolmogorovOp_eq_integral_mul_backwardKolmogorovOp_via_master` (via the
  master-operator bridges and `integral_mul_confinedMasterOp_eq_integral_mul_backwardMasterOp`).
* **Kernel symmetry and operator equality**:
  `effectiveKernel_symm_iff_inner_add_eq_zero`, `effectiveKernel_symm_of_antisym_drift`,
  `forwardKolmogorovOp_eq_backwardKolmogorovOp_of_symm`, and
  `forwardKolmogorovOp_eq_backwardKolmogorovOp_of_antisym_drift`.
* **Exit-time bridges and continuum witness**:
  `isExitDensitySolution_of_forwardKolmogorovOp`,
  `isBackwardExitSurvivalSolution_of_backwardKolmogorovOp`,
  `backwardKolmogorovOp_exitMoment_one_eq_neg_one`,
  `backwardKolmogorovOp_exitMoment_one_eq_neg_one_of_pde`,
  `backwardKolmogorovOp_exitMoment_succ_eq`, `benchSignKernel`, `benchDiffusivity`, and
  `benchExitDensity_kolmogorov_witness`.
* **Formalization note counterexample**: `not_effectiveKernel_symm_iff_antisym_drift`.

## Source correspondence

* Section 7, Eq. (15a): `forwardKolmogorovOp` and `forwardKolmogorovOp_eq_nonlocalConvDiffOp`.
* Section 7, Eqs. (15b)–(15c): `backwardKolmogorovOp`,
  `integral_mul_forwardKolmogorovOp_eq_integral_mul_backwardKolmogorovOp`, and
  `backwardKolmogorovOp_eq_backwardMasterOp`.
* Section 7, line 398 (`\gamma(x, y) = \gamma(y, x)` and `\mathcal{A} = \mathcal{A}^\ast`):
  `effectiveKernel_symm_iff_inner_add_eq_zero`, `effectiveKernel_symm_of_antisym_drift`, and
  `forwardKolmogorovOp_eq_backwardKolmogorovOp_of_symm`.
* Section 8, Eqs. (17) and (18):
  `isExitDensitySolution_of_forwardKolmogorovOp`,
  `isBackwardExitSurvivalSolution_of_backwardKolmogorovOp`,
  `backwardKolmogorovOp_exitMoment_one_eq_neg_one`, and `benchExitDensity_kolmogorov_witness`.

## Formalization notes

* Section 7 of `rblehou-bcmg14-paper.tex` (`arXiv:1411.1817v1`),
  line 398: the paper states that symmetry of the effective jump-rate kernel
  $\gamma(x, y) = \gamma(y, x)$ is equivalent to antisymmetry of the drift field
  $\boldsymbol{\mu}(x, y) = -\boldsymbol{\mu}(y, x)$ via Eq. (14b). In fact, for an
  antisymmetric kernel $\boldsymbol{\alpha}$, symmetry of `effectiveKernel` holds if and only
  if $\langle \boldsymbol{\mu}(x, y) + \boldsymbol{\mu}(y, x), \boldsymbol{\alpha}(x, y)
  \rangle = 0$ (`effectiveKernel_symm_iff_inner_add_eq_zero`). On $\mathbb{R}^2$ with
  $\boldsymbol{\alpha}(x, y) = \max(0, 1 - \|x - y\|)(y - x)$, $\boldsymbol{\Theta} = I$, and
  tangential drift $\boldsymbol{\mu}(x, y) = x_1 (-(y_2 - x_2),\, y_1 - x_1)$,
  $\langle \boldsymbol{\mu}(x, y), \boldsymbol{\alpha}(x, y) \rangle = 0$ everywhere so both
  `effectiveKernel` is symmetric (with $\mathcal{A} = \mathcal{A}^\ast$) and
  `effectiveKernel ≥ 0`, yet $\boldsymbol{\mu}(x, y) \ne -\boldsymbol{\mu}(y, x)$ even on pairs
  where $\boldsymbol{\alpha}(x, y) \ne 0$ (`not_effectiveKernel_symm_iff_antisym_drift`).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.Filter _root_.MeasureTheory Set PDE TauCeti.PDE
open scoped InnerProductSpace Topology

/-! ### Forward and backward Kolmogorov operators -/

section Operators

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward Kolmogorov (Fokker–Planck) operator on $S \subseteq X$:
$\mathcal{A}^\ast u = \mathcal{D}_{\mu, S}(u\,\boldsymbol{\mu}) -
\mathcal{D}_{\mu, S}(\boldsymbol{\Theta}\,\mathcal{D}^\ast_\alpha u)$. -/
def forwardKolmogorovOp (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (u : X → ℝ) (x : X) : ℝ :=
  nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x -
    nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x

/-- Definitional expansion of `forwardKolmogorovOp`. -/
theorem forwardKolmogorovOp_def (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (u : X → ℝ) :
    forwardKolmogorovOp μ S μ_field θ α u = fun x ↦
      nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x -
        nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x := by rfl

/-- Pointwise evaluation formula for `forwardKolmogorovOp`. -/
@[grind =]
theorem forwardKolmogorovOp_apply (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (u : X → ℝ) (x : X) :
    forwardKolmogorovOp μ S μ_field θ α u x =
      nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x -
        nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x := by rfl

/-- `forwardKolmogorovOp` vanishes on `0`. -/
@[simp, grind =]
theorem forwardKolmogorovOp_zero (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (x : X) :
    forwardKolmogorovOp μ S μ_field θ α 0 x = 0 := by
  simp [forwardKolmogorovOp_apply]

/-- Negation linearity of `forwardKolmogorovOp`. -/
theorem forwardKolmogorovOp_neg (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (u : X → ℝ) (x : X) :
    forwardKolmogorovOp μ S μ_field θ α (-u) x =
      -forwardKolmogorovOp μ S μ_field θ α u x := by
  have h1 : (fun a b ↦ (-u) a • μ_field a b) = -fun a b ↦ u a • μ_field a b := by
    ext a b; simp [neg_smul]
  have h2 : (fun a b ↦ θ a b (nonlocalGrad α (-u) a b)) =
      -fun a b ↦ θ a b (nonlocalGrad α u a b) := by
    ext a b; rw [nonlocalGrad_neg, map_neg]; rfl
  rw [forwardKolmogorovOp_apply, forwardKolmogorovOp_apply, h1, h2, nonlocalDivOn_def,
    nonlocalDivOn_def, nonlocalDiv_neg, nonlocalDiv_neg, ← nonlocalDivOn_def,
    ← nonlocalDivOn_def]
  ring

/-- Scalar homogeneity of `forwardKolmogorovOp`. -/
theorem forwardKolmogorovOp_smul (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (c : ℝ) (u : X → ℝ) (x : X) :
    forwardKolmogorovOp μ S μ_field θ α (c • u) x =
      c * forwardKolmogorovOp μ S μ_field θ α u x := by
  have h1 : (fun a b ↦ (c • u) a • μ_field a b) = c • fun a b ↦ u a • μ_field a b := by
    ext a b; simp [smul_smul]
  have h2 : (fun a b ↦ θ a b (nonlocalGrad α (c • u) a b)) =
      c • fun a b ↦ θ a b (nonlocalGrad α u a b) := by
    ext a b; rw [nonlocalGrad_smul, map_smul]; rfl
  rw [forwardKolmogorovOp_apply, forwardKolmogorovOp_apply, h1, h2, nonlocalDivOn_smul,
    nonlocalDivOn_smul]
  ring

/-- Additivity of `forwardKolmogorovOp` under drift and diffusion slice integrability on $S$. -/
theorem forwardKolmogorovOp_add {μ : Measure X} {S : Set X} (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) {u v : X → ℝ} {x : X}
    (hu_adv : Integrable (fun y ↦ ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ)
      (μ.restrict S))
    (hv_adv : Integrable (fun y ↦ ⟪v x • μ_field x y + v y • μ_field y x, α x y⟫_ℝ)
      (μ.restrict S))
    (hu_diff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α u x y) + θ y x (nonlocalGrad α u y x), α x y⟫_ℝ)
      (μ.restrict S))
    (hv_diff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α v x y) + θ y x (nonlocalGrad α v y x), α x y⟫_ℝ)
      (μ.restrict S)) :
    forwardKolmogorovOp μ S μ_field θ α (u + v) x =
      forwardKolmogorovOp μ S μ_field θ α u x + forwardKolmogorovOp μ S μ_field θ α v x := by
  have h1 : (fun a b ↦ (u + v) a • μ_field a b) =
      (fun a b ↦ u a • μ_field a b) + fun a b ↦ v a • μ_field a b := by
    ext a b; simp [add_smul]
  have h2 : (fun a b ↦ θ a b (nonlocalGrad α (u + v) a b)) =
      (fun a b ↦ θ a b (nonlocalGrad α u a b)) + fun a b ↦ θ a b (nonlocalGrad α v a b) := by
    ext a b; rw [nonlocalGrad_add, map_add]; rfl
  rw [forwardKolmogorovOp_apply, forwardKolmogorovOp_apply, forwardKolmogorovOp_apply, h1, h2,
    nonlocalDivOn_add hu_adv hv_adv, nonlocalDivOn_add hu_diff hv_diff]
  ring

/-- Subtraction linearity of `forwardKolmogorovOp` under drift and diffusion slice integrability on
$S$. -/
theorem forwardKolmogorovOp_sub {μ : Measure X} {S : Set X} (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) {u v : X → ℝ} {x : X}
    (hu_adv : Integrable (fun y ↦ ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ)
      (μ.restrict S))
    (hv_adv : Integrable (fun y ↦ ⟪v x • μ_field x y + v y • μ_field y x, α x y⟫_ℝ)
      (μ.restrict S))
    (hu_diff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α u x y) + θ y x (nonlocalGrad α u y x), α x y⟫_ℝ)
      (μ.restrict S))
    (hv_diff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α v x y) + θ y x (nonlocalGrad α v y x), α x y⟫_ℝ)
      (μ.restrict S)) :
    forwardKolmogorovOp μ S μ_field θ α (u - v) x =
      forwardKolmogorovOp μ S μ_field θ α u x - forwardKolmogorovOp μ S μ_field θ α v x := by
  have hv_adv' : Integrable
      (fun y ↦ ⟪(-v) x • μ_field x y + (-v) y • μ_field y x, α x y⟫_ℝ) (μ.restrict S) := by
    refine hv_adv.neg.congr (.of_forall fun y ↦ ?_)
    dsimp only; simp only [Pi.neg_apply, neg_smul, ← neg_add, inner_neg_left]
  have hv_diff' : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α (-v) x y) + θ y x (nonlocalGrad α (-v) y x), α x y⟫_ℝ)
      (μ.restrict S) := by
    refine hv_diff.neg.congr (.of_forall fun y ↦ ?_)
    rw [Pi.neg_apply]; simp only [nonlocalGrad_neg, map_neg, ← neg_add, inner_neg_left]
  rw [sub_eq_add_neg, forwardKolmogorovOp_add μ_field θ α hu_adv hv_adv' hu_diff hv_diff',
    forwardKolmogorovOp_neg, sub_eq_add_neg]

/-- Backward Kolmogorov generator operator on $S \subseteq X$:
$(\mathcal{A} v)(x) = \int_S \langle \boldsymbol{\mu}(x, y), (\mathcal{D}^\ast_\alpha v)(x, y)
\rangle_H \, d\mu(y) - \mathcal{D}_{\mu, S}(\boldsymbol{\Theta}\,\mathcal{D}^\ast_\alpha v)(x)$.
-/
def backwardKolmogorovOp (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (v : X → ℝ) (x : X) : ℝ :=
  (∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ) -
    nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x

/-- Definitional expansion of `backwardKolmogorovOp`. -/
theorem backwardKolmogorovOp_def (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (v : X → ℝ) :
    backwardKolmogorovOp μ S μ_field θ α v = fun x ↦
      (∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ) -
        nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x := by rfl

/-- Pointwise evaluation formula for `backwardKolmogorovOp`. -/
@[grind =]
theorem backwardKolmogorovOp_apply (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (v : X → ℝ) (x : X) :
    backwardKolmogorovOp μ S μ_field θ α v x =
      (∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ) -
        nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x := by rfl

/-- `backwardKolmogorovOp` vanishes on `0`. -/
@[simp, grind =]
theorem backwardKolmogorovOp_zero (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (x : X) :
    backwardKolmogorovOp μ S μ_field θ α 0 x = 0 := by
  simp [backwardKolmogorovOp_apply]

/-- `backwardKolmogorovOp` vanishes on every constant function. -/
@[simp]
theorem backwardKolmogorovOp_const (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (c : ℝ) (x : X) :
    backwardKolmogorovOp μ S μ_field θ α (fun _ ↦ c) x = 0 := by
  simp [backwardKolmogorovOp_apply]

/-- Negation linearity of `backwardKolmogorovOp`. -/
theorem backwardKolmogorovOp_neg (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (v : X → ℝ) (x : X) :
    backwardKolmogorovOp μ S μ_field θ α (-v) x =
      -backwardKolmogorovOp μ S μ_field θ α v x := by
  have h1 : (fun y ↦ ⟪μ_field x y, nonlocalGrad α (-v) x y⟫_ℝ) =
      fun y ↦ -⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ := by
    ext y; rw [nonlocalGrad_neg, inner_neg_right]
  have h2 : (fun a b ↦ θ a b (nonlocalGrad α (-v) a b)) =
      -fun a b ↦ θ a b (nonlocalGrad α v a b) := by
    ext a b; rw [nonlocalGrad_neg, map_neg]; rfl
  rw [backwardKolmogorovOp_apply, backwardKolmogorovOp_apply, h1, integral_neg, h2,
    nonlocalDivOn_def, nonlocalDiv_neg, ← nonlocalDivOn_def]
  ring

/-- Scalar homogeneity of `backwardKolmogorovOp`. -/
theorem backwardKolmogorovOp_smul (μ : Measure X) (S : Set X) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) (c : ℝ) (v : X → ℝ) (x : X) :
    backwardKolmogorovOp μ S μ_field θ α (c • v) x =
      c * backwardKolmogorovOp μ S μ_field θ α v x := by
  have h1 : (fun y ↦ ⟪μ_field x y, nonlocalGrad α (c • v) x y⟫_ℝ) =
      fun y ↦ c * ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ := by
    ext y; rw [nonlocalGrad_smul, inner_smul_right]
  have h2 : (fun a b ↦ θ a b (nonlocalGrad α (c • v) a b)) =
      c • fun a b ↦ θ a b (nonlocalGrad α v a b) := by
    ext a b; rw [nonlocalGrad_smul, map_smul]; rfl
  rw [backwardKolmogorovOp_apply, backwardKolmogorovOp_apply, h1, integral_const_mul, h2,
    nonlocalDivOn_smul]
  ring

/-- Additivity of `backwardKolmogorovOp` under drift and diffusion slice integrability on $S$. -/
theorem backwardKolmogorovOp_add {μ : Measure X} {S : Set X} (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) {v₁ v₂ : X → ℝ} {x : X}
    (hv₁_adv : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α v₁ x y⟫_ℝ) (μ.restrict S))
    (hv₂_adv : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α v₂ x y⟫_ℝ) (μ.restrict S))
    (hv₁_diff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α v₁ x y) + θ y x (nonlocalGrad α v₁ y x), α x y⟫_ℝ)
      (μ.restrict S))
    (hv₂_diff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α v₂ x y) + θ y x (nonlocalGrad α v₂ y x), α x y⟫_ℝ)
      (μ.restrict S)) :
    backwardKolmogorovOp μ S μ_field θ α (v₁ + v₂) x =
      backwardKolmogorovOp μ S μ_field θ α v₁ x +
        backwardKolmogorovOp μ S μ_field θ α v₂ x := by
  have h1 : (fun y ↦ ⟪μ_field x y, nonlocalGrad α (v₁ + v₂) x y⟫_ℝ) =
      fun y ↦ ⟪μ_field x y, nonlocalGrad α v₁ x y⟫_ℝ +
        ⟪μ_field x y, nonlocalGrad α v₂ x y⟫_ℝ := by
    ext y; rw [nonlocalGrad_add, inner_add_right]
  have h2 : (fun a b ↦ θ a b (nonlocalGrad α (v₁ + v₂) a b)) =
      (fun a b ↦ θ a b (nonlocalGrad α v₁ a b)) +
        fun a b ↦ θ a b (nonlocalGrad α v₂ a b) := by
    ext a b; rw [nonlocalGrad_add, map_add]; rfl
  rw [backwardKolmogorovOp_apply, backwardKolmogorovOp_apply, backwardKolmogorovOp_apply, h1,
    integral_add hv₁_adv hv₂_adv, h2, nonlocalDivOn_add hv₁_diff hv₂_diff]
  ring

/-- Subtraction linearity of `backwardKolmogorovOp` under drift and diffusion slice integrability
on $S$. -/
theorem backwardKolmogorovOp_sub {μ : Measure X} {S : Set X} (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) {v₁ v₂ : X → ℝ} {x : X}
    (hv₁_adv : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α v₁ x y⟫_ℝ) (μ.restrict S))
    (hv₂_adv : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α v₂ x y⟫_ℝ) (μ.restrict S))
    (hv₁_diff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α v₁ x y) + θ y x (nonlocalGrad α v₁ y x), α x y⟫_ℝ)
      (μ.restrict S))
    (hv₂_diff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α v₂ x y) + θ y x (nonlocalGrad α v₂ y x), α x y⟫_ℝ)
      (μ.restrict S)) :
    backwardKolmogorovOp μ S μ_field θ α (v₁ - v₂) x =
      backwardKolmogorovOp μ S μ_field θ α v₁ x -
        backwardKolmogorovOp μ S μ_field θ α v₂ x := by
  have hv₂_adv' : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α (-v₂) x y⟫_ℝ)
      (μ.restrict S) := by
    refine hv₂_adv.neg.congr (.of_forall fun y ↦ ?_)
    rw [Pi.neg_apply]; dsimp only; rw [nonlocalGrad_neg, inner_neg_right]
  have hv₂_diff' : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α (-v₂) x y) + θ y x (nonlocalGrad α (-v₂) y x), α x y⟫_ℝ)
      (μ.restrict S) := by
    refine hv₂_diff.neg.congr (.of_forall fun y ↦ ?_)
    rw [Pi.neg_apply]; simp only [nonlocalGrad_neg, map_neg, ← neg_add, inner_neg_left]
  rw [sub_eq_add_neg, backwardKolmogorovOp_add μ_field θ α hv₁_adv hv₂_adv' hv₁_diff hv₂_diff',
    backwardKolmogorovOp_neg, sub_eq_add_neg]

end Operators

/-! ### Bridges to nonlocal convection-diffusion and master operators -/

section Bridges

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence of the divergence diffusion slice integrability and the scalar nonlocal-operator
slice integrability under antisymmetric $\alpha$ and symmetric $\Theta(x, y) = \Theta(y, x)$. -/
theorem integrable_nonlocalGrad_clm_iff (μ : Measure X) (S : Set X) {α : X → X → H}
    (hα : IsAntisymKernel α) {θ : X → X → H →L[ℝ] H} (hθ : ∀ a b, θ a b = θ b a)
    (w : X → ℝ) (x : X) :
    Integrable (fun y ↦ ⟪θ x y (nonlocalGrad α w x y) + θ y x (nonlocalGrad α w y x), α x y⟫_ℝ)
        (μ.restrict S) ↔
      Integrable (fun y ↦ (w x - w y) * ⟪α x y, θ x y (α x y)⟫_ℝ) (μ.restrict S) := by
  have hcongr : (fun y ↦ ⟪θ x y (nonlocalGrad α w x y) + θ y x (nonlocalGrad α w y x), α x y⟫_ℝ) =
      fun y ↦ 2 * ((w x - w y) * ⟪α x y, θ x y (α x y)⟫_ℝ) := by
    ext y
    rw [hθ y x, hα.nonlocalGrad_symm w x y, nonlocalGrad_apply, ← neg_smul, neg_sub, map_smul,
      inner_add_left, inner_smul_left, real_inner_comm (θ x y (α x y)) (α x y)]
    simp only [conj_trivial]
    ring
  rw [hcongr]
  exact ⟨fun h ↦ by simpa using h.const_mul (1 / 2 : ℝ), fun h ↦ h.const_mul 2⟩

/-- Pointwise identification between `forwardKolmogorovOp` and `nonlocalConvDiffOp` under drift
and diffusion slice integrability on $S$. -/
theorem forwardKolmogorovOp_eq_nonlocalConvDiffOp (μ : Measure X) (S : Set X)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H) {u : X → ℝ} {x : X}
    (hadv : Integrable (fun y ↦ ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ)
      (μ.restrict S))
    (hdiff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α u x y) + θ y x (nonlocalGrad α u y x), α x y⟫_ℝ)
      (μ.restrict S)) :
    forwardKolmogorovOp μ S μ_field θ α u x = nonlocalConvDiffOp μ S μ_field θ α u x := by
  have hdiff' : Integrable
      (fun y ↦ ⟪-(θ x y (nonlocalGrad α u x y)) + -(θ y x (nonlocalGrad α u y x)), α x y⟫_ℝ)
      (μ.restrict S) := by
    refine hdiff.neg.congr (.of_forall fun y ↦ ?_)
    rw [Pi.neg_apply]; simp only [← neg_add, inner_neg_left]
  rw [nonlocalConvDiffOp_eq_add μ_field θ α hadv hdiff', forwardKolmogorovOp_apply,
    sub_eq_add_neg]
  congr 1
  rw [show (fun a b ↦ -(θ a b (nonlocalGrad α u a b))) =
    -fun a b ↦ θ a b (nonlocalGrad α u a b) from rfl, nonlocalDivOn_def, nonlocalDivOn_def,
    nonlocalDiv_neg]

/-- Identification between `forwardKolmogorovOp` and `confinedMasterOp` with `effectiveKernel`
under antisymmetry of $\alpha$ and slice integrability on $S$. -/
theorem forwardKolmogorovOp_eq_confinedMasterOp (μ : Measure X) (S : Set X) {α : X → X → H}
    (hα : IsAntisymKernel α) (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H)
    {u : X → ℝ} {x : X}
    (hadv : Integrable (fun y ↦ ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ)
      (μ.restrict S))
    (hdiff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α u x y) + θ y x (nonlocalGrad α u y x), α x y⟫_ℝ)
      (μ.restrict S)) :
    forwardKolmogorovOp μ S μ_field θ α u x =
      confinedMasterOp μ S (effectiveKernel θ μ_field α) u x :=
  (forwardKolmogorovOp_eq_nonlocalConvDiffOp μ S μ_field θ α hadv hdiff).trans
    (nonlocalConvDiffOp_eq_confinedMasterOp μ S hα μ_field θ u x)

/-- Symmetric-diffusivity identification between `forwardKolmogorovOp` and `confinedMasterOp`. -/
theorem forwardKolmogorovOp_eq_confinedMasterOp_of_symm (μ : Measure X) (S : Set X)
    {α : X → X → H} (hα : IsAntisymKernel α) (μ_field : X → X → H)
    {θ : X → X → H →L[ℝ] H} (hθ : ∀ a b, θ a b = θ b a) {u : X → ℝ} {x : X}
    (hadv : Integrable (fun y ↦ ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ)
      (μ.restrict S))
    (hdiff : Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α u x y) + θ y x (nonlocalGrad α u y x), α x y⟫_ℝ)
      (μ.restrict S)) :
    forwardKolmogorovOp μ S μ_field θ α u x =
      confinedMasterOp μ S
        (fun a b ↦ 2 * ⟪α a b, θ a b (α a b)⟫_ℝ - ⟪μ_field a b, α a b⟫_ℝ) u x :=
  (forwardKolmogorovOp_eq_nonlocalConvDiffOp μ S μ_field θ α hadv hdiff).trans
    (nonlocalConvDiffOp_eq_confinedMasterOp_of_symm μ S hα μ_field hθ u x)

/-- Identification between `backwardKolmogorovOp` and `backwardMasterOp` with `effectiveKernel`
under antisymmetry of $\alpha$, symmetry $\Theta(a, b) = \Theta(b, a)$, and slice integrability
on $S$. -/
theorem backwardKolmogorovOp_eq_backwardMasterOp (μ : Measure X) (S : Set X) {α : X → X → H}
    (hα : IsAntisymKernel α) (μ_field : X → X → H) {θ : X → X → H →L[ℝ] H}
    (hθ : ∀ a b, θ a b = θ b a) {w : X → ℝ} {x : X}
    (hadv : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α w x y⟫_ℝ) (μ.restrict S))
    (hdiff : Integrable (fun y ↦ (w x - w y) * ⟪α x y, θ x y (α x y)⟫_ℝ) (μ.restrict S)) :
    backwardKolmogorovOp μ S μ_field θ α w x =
      backwardMasterOp μ S (effectiveKernel θ μ_field α) w x := by
  have hneg_div :
      -nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α w a b)) x =
        -2 * nonlocalOperator (μ.restrict S) (fun a b ↦ ⟪α a b, θ a b (α a b)⟫_ℝ) w x := by
    rw [nonlocalDivOn_def, ← nonlocalDiv_neg (μ.restrict S) α
      (fun a b ↦ θ a b (nonlocalGrad α w a b)) x]
    exact hα.nonlocalDivOn_neg_clm_nonlocalGrad_eq μ S θ hθ w x hdiff
  have hdiff_int : Integrable (fun y ↦ 2 * ((w y - w x) * ⟪α x y, θ x y (α x y)⟫_ℝ))
      (μ.restrict S) := by
    refine (hdiff.const_mul (-2)).congr (.of_forall fun y ↦ ?_)
    dsimp only; ring
  have hdiff_val :
      -2 * nonlocalOperator (μ.restrict S) (fun a b ↦ ⟪α a b, θ a b (α a b)⟫_ℝ) w x =
        ∫ y in S, 2 * ((w y - w x) * ⟪α x y, θ x y (α x y)⟫_ℝ) ∂μ := by
    rw [nonlocalOperator_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; ring
  rw [backwardKolmogorovOp_apply, sub_eq_add_neg, hneg_div, hdiff_val,
    ← integral_add hadv hdiff_int, backwardMasterOp_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [effectiveKernel_eq_of_symm hθ μ_field α x y, nonlocalGrad_apply, inner_neg_right,
    inner_smul_right]
  ring

/-- Symmetric-diffusivity explicit-kernel version of `backwardKolmogorovOp_eq_backwardMasterOp`.
-/
theorem backwardKolmogorovOp_eq_backwardMasterOp_of_symm (μ : Measure X) (S : Set X)
    {α : X → X → H} (hα : IsAntisymKernel α) (μ_field : X → X → H) {θ : X → X → H →L[ℝ] H}
    (hθ : ∀ a b, θ a b = θ b a) {w : X → ℝ} {x : X}
    (hadv : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α w x y⟫_ℝ) (μ.restrict S))
    (hdiff : Integrable (fun y ↦ (w x - w y) * ⟪α x y, θ x y (α x y)⟫_ℝ) (μ.restrict S)) :
    backwardKolmogorovOp μ S μ_field θ α w x =
      backwardMasterOp μ S
        (fun a b ↦ 2 * ⟪α a b, θ a b (α a b)⟫_ℝ - ⟪μ_field a b, α a b⟫_ℝ) w x := by
  rw [backwardKolmogorovOp_eq_backwardMasterOp μ S hα μ_field hθ hadv hdiff,
    backwardMasterOp_apply, backwardMasterOp_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [effectiveKernel_eq_of_symm hθ μ_field α x y]

end Bridges

/-! ### Weak adjoint duality via two independent proofs -/

section WeakAdjointDuality

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Weak adjoint duality (direct proof)**: for an antisymmetric kernel $\alpha$ and pointwise
self-adjoint diffusivity tensor $\Theta(x, y) = \Theta(x, y)^\ast$,
$\int_S v(x)\,(\mathcal{A}^\ast u)(x)\,d\mu(x) = \int_S u(x)\,(\mathcal{A} v)(x)\,d\mu(x)$,
proved directly from the nonlocal adjoint identity for $\mathcal{D}_{\mu, S}$ and
$\mathcal{D}^\ast_\alpha$. -/
theorem integral_mul_forwardKolmogorovOp_eq_integral_mul_backwardKolmogorovOp [CompleteSpace H]
    {μ : Measure X} [SFinite μ] {S : Set X} {μ_field : X → X → H}
    {θ : X → X → H →L[ℝ] H} {α : X → X → H} (hα : IsAntisymKernel α)
    (hθ_sa : ∀ x y, IsSelfAdjoint (θ x y)) {u v : X → ℝ}
    (hF₁ : Integrable (fun z : X × X ↦ v z.1 * ⟪u z.1 • μ_field z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S)))
    (hG₁ : Integrable (fun z : X × X ↦ v z.1 * ⟪u z.2 • μ_field z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S)))
    (hF₂ : Integrable
      (fun z : X × X ↦ v z.1 * ⟪θ z.1 z.2 (nonlocalGrad α u z.1 z.2), α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S)))
    (hG₂ : Integrable
      (fun z : X × X ↦ v z.1 * ⟪θ z.2 z.1 (nonlocalGrad α u z.2 z.1), α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S)))
    (hF₃ : Integrable
      (fun z : X × X ↦ u z.1 * ⟪θ z.1 z.2 (nonlocalGrad α v z.1 z.2), α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S)))
    (hG₃ : Integrable
      (fun z : X × X ↦ u z.1 * ⟪θ z.2 z.1 (nonlocalGrad α v z.2 z.1), α z.1 z.2⟫_ℝ)
      ((μ.restrict S).prod (μ.restrict S))) :
    ∫ x in S, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ =
      ∫ x in S, u x * backwardKolmogorovOp μ S μ_field θ α v x ∂μ := by
  have hint_lhs1 : Integrable (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x)
      (μ.restrict S) := by
    have heq : (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x) =
        fun x ↦ ∫ y in S, (v x * ⟪u x • μ_field x y, α x y⟫_ℝ +
          v x * ⟪u y • μ_field y x, α x y⟫_ℝ) ∂μ := by
      ext x
      rw [nonlocalDivOn_apply, ← integral_const_mul]
      congr 1 with y
      rw [inner_add_left, mul_add]
    rw [heq]
    exact (hF₁.add hG₁).integral_prod_left
  have hint_lhs2 :
      Integrable (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x)
        (μ.restrict S) := by
    have heq :
        (fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x) =
          fun x ↦ ∫ y in S, (v x * ⟪θ x y (nonlocalGrad α u x y), α x y⟫_ℝ +
            v x * ⟪θ y x (nonlocalGrad α u y x), α x y⟫_ℝ) ∂μ := by
      ext x
      rw [nonlocalDivOn_apply, ← integral_const_mul]
      congr 1 with y
      rw [inner_add_left, mul_add]
    rw [heq]
    exact (hF₂.add hG₂).integral_prod_left
  have hprod_rhs1 :
      Integrable (fun z : X × X ↦ ⟪nonlocalGrad α v z.1 z.2, u z.1 • μ_field z.1 z.2⟫_ℝ)
        ((μ.restrict S).prod (μ.restrict S)) := by
    have hgrad_eq : (fun z : X × X ↦ ⟪nonlocalGrad α v z.1 z.2, u z.1 • μ_field z.1 z.2⟫_ℝ) =
        fun z ↦ v z.1 * ⟪u z.1 • μ_field z.1 z.2, α z.1 z.2⟫_ℝ +
          (fun w : X × X ↦ v w.1 * ⟪u w.2 • μ_field w.2 w.1, α w.1 w.2⟫_ℝ) z.swap := by
      ext ⟨x, y⟩
      dsimp only [Prod.fst_swap, Prod.snd_swap]
      rw [hα.symm_neg x y, inner_neg_right, mul_neg, nonlocalGrad_apply, inner_neg_left,
        inner_smul_left, real_inner_comm (α x y)]
      simp only [conj_trivial]
      ring
    exact hgrad_eq ▸ hF₁.add hG₁.swap
  have hint_rhs1 :
      Integrable (fun x ↦ u x * ∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ)
        (μ.restrict S) := by
    have heq : (fun x ↦ u x * ∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ) =
        fun x ↦ ∫ y in S, ⟪nonlocalGrad α v x y, u x • μ_field x y⟫_ℝ ∂μ := by
      ext x
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [inner_smul_right, real_inner_comm]
    rw [heq]
    exact hprod_rhs1.integral_prod_left
  have hint_rhs2 :
      Integrable (fun x ↦ u x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x)
        (μ.restrict S) := by
    have heq :
        (fun x ↦ u x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x) =
          fun x ↦ ∫ y in S, (u x * ⟪θ x y (nonlocalGrad α v x y), α x y⟫_ℝ +
            u x * ⟪θ y x (nonlocalGrad α v y x), α x y⟫_ℝ) ∂μ := by
      ext x
      rw [nonlocalDivOn_apply, ← integral_const_mul]
      congr 1 with y
      rw [inner_add_left, mul_add]
    rw [heq]
    exact (hF₃.add hG₃).integral_prod_left
  have hlhs_split :
      ∫ x in S, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ =
        (∫ x in S, v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x ∂μ) -
          ∫ x in S, v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x ∂μ := by
    have hcongr : (fun x ↦ v x * forwardKolmogorovOp μ S μ_field θ α u x) =
        fun x ↦ v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x -
          v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x :=
      funext fun x ↦ by rw [forwardKolmogorovOp_apply, mul_sub]
    rw [hcongr, integral_sub hint_lhs1 hint_lhs2]
  have hrhs_split :
      ∫ x in S, u x * backwardKolmogorovOp μ S μ_field θ α v x ∂μ =
        (∫ x in S, u x * ∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ ∂μ) -
          ∫ x in S, u x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x ∂μ := by
    have hcongr : (fun x ↦ u x * backwardKolmogorovOp μ S μ_field θ α v x) =
        fun x ↦ u x * (∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ) -
          u x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x :=
      funext fun x ↦ by rw [backwardKolmogorovOp_apply, mul_sub]
    rw [hcongr, integral_sub hint_rhs1 hint_rhs2]
  have hadj1 :
      ∫ x in S, v x * nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x ∂μ =
        ∫ x in S, u x * ∫ y in S, ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ ∂μ ∂μ := by
    rw [hα.setIntegral_mul_nonlocalDivOn_eq hF₁ hG₁]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [inner_smul_right, real_inner_comm]
  have hadj2 :
      ∫ x in S, v x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α u a b)) x ∂μ =
        ∫ x in S, u x * nonlocalDivOn μ S α (fun a b ↦ θ a b (nonlocalGrad α v a b)) x ∂μ := by
    rw [hα.setIntegral_mul_nonlocalDivOn_eq hF₂ hG₂, hα.setIntegral_mul_nonlocalDivOn_eq hF₃ hG₃]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hsym : ⟪(θ x y) (nonlocalGrad α v x y), nonlocalGrad α u x y⟫_ℝ =
        ⟪nonlocalGrad α v x y, (θ x y) (nonlocalGrad α u x y)⟫_ℝ :=
      (hθ_sa x y).isSymmetric _ _
    rw [← hsym, real_inner_comm]
  rw [hlhs_split, hrhs_split, hadj1, hadj2]

/-- **Weak adjoint duality (master-operator proof)**: under antisymmetry of $\alpha$ and
symmetry $\Theta(a, b) = \Theta(b, a)$,
$\int_S v(x)\,(\mathcal{A}^\ast u)(x)\,d\mu(x) = \int_S u(x)\,(\mathcal{A} v)(x)\,d\mu(x)$
follows by bridging both operators to `confinedMasterOp` and `backwardMasterOp` with
`effectiveKernel`. -/
theorem integral_mul_forwardKolmogorovOp_eq_integral_mul_backwardKolmogorovOp_via_master
    {μ : Measure X} [SFinite μ] {S : Set X} {μ_field : X → X → H}
    {θ : X → X → H →L[ℝ] H} {α : X → X → H} (hα : IsAntisymKernel α)
    (hθ : ∀ a b, θ a b = θ b a) {u v : X → ℝ}
    (hgain : IntegrableOn (Function.uncurry fun x y ↦
        v x * u y * effectiveKernel θ μ_field α y x) (S ×ˢ S) (μ.prod μ))
    (hloss : IntegrableOn (Function.uncurry fun x y ↦
        u x * v x * effectiveKernel θ μ_field α x y) (S ×ˢ S) (μ.prod μ))
    (hadv_u : ∀ᵐ x ∂μ.restrict S,
      Integrable (fun y ↦ ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ) (μ.restrict S))
    (hdiff_u : ∀ᵐ x ∂μ.restrict S, Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α u x y) + θ y x (nonlocalGrad α u y x), α x y⟫_ℝ)
      (μ.restrict S))
    (hadv_v : ∀ᵐ x ∂μ.restrict S,
      Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α v x y⟫_ℝ) (μ.restrict S))
    (hdiff_v : ∀ᵐ x ∂μ.restrict S,
      Integrable (fun y ↦ (v x - v y) * ⟪α x y, θ x y (α x y)⟫_ℝ) (μ.restrict S)) :
    ∫ x in S, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ =
      ∫ x in S, u x * backwardKolmogorovOp μ S μ_field θ α v x ∂μ := by
  have hlhs : ∫ x in S, v x * forwardKolmogorovOp μ S μ_field θ α u x ∂μ =
      ∫ x in S, v x * confinedMasterOp μ S (effectiveKernel θ μ_field α) u x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hadv_u, hdiff_u] with x ha hd
    rw [forwardKolmogorovOp_eq_confinedMasterOp μ S hα μ_field θ ha hd]
  have hrhs : ∫ x in S, u x * backwardKolmogorovOp μ S μ_field θ α v x ∂μ =
      ∫ x in S, u x * backwardMasterOp μ S (effectiveKernel θ μ_field α) v x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hadv_v, hdiff_v] with x ha hd
    rw [backwardKolmogorovOp_eq_backwardMasterOp μ S hα μ_field hθ ha hd]
  rw [hlhs, hrhs]
  exact integral_mul_confinedMasterOp_eq_integral_mul_backwardMasterOp hgain hloss

end WeakAdjointDuality

/-! ### Effective-kernel symmetry, operator equality, and line 398 counterexample -/

section SymmetryAndErratum

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact characterization of `effectiveKernel` symmetry for an antisymmetric kernel $\alpha$:
`effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x` if and only if
$\langle \boldsymbol{\mu}(x, y) + \boldsymbol{\mu}(y, x),\, \alpha(x, y) \rangle_H = 0$. -/
theorem effectiveKernel_symm_iff_inner_add_eq_zero {α : X → X → H} (hα : IsAntisymKernel α)
    (θ : X → X → H →L[ℝ] H) (μ_field : X → X → H) (x y : X) :
    effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x ↔
      ⟪μ_field x y + μ_field y x, α x y⟫_ℝ = 0 := by
  have hdiff : ⟪α y x, (θ y x + θ x y) (α y x)⟫_ℝ = ⟪α x y, (θ x y + θ y x) (α x y)⟫_ℝ := by
    rw [hα y x, map_neg, inner_neg_left, inner_neg_right, neg_neg, add_comm (θ y x) (θ x y)]
  rw [effectiveKernel_apply, effectiveKernel_apply, hdiff, hα y x, inner_neg_right,
    inner_add_left]
  constructor <;> intro h <;> linarith

/-- Antisymmetry of the drift field $\boldsymbol{\mu}(x, y) = -\boldsymbol{\mu}(y, x)$ implies
symmetry of `effectiveKernel` when $\alpha$ is antisymmetric. -/
theorem effectiveKernel_symm_of_antisym_drift {α : X → X → H} (hα : IsAntisymKernel α)
    (θ : X → X → H →L[ℝ] H) {μ_field : X → X → H} (hμ : ∀ x y, μ_field x y = -μ_field y x)
    (x y : X) :
    effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x := by
  rw [effectiveKernel_symm_iff_inner_add_eq_zero hα, hμ x y, neg_add_cancel, inner_zero_left]

/-- When `effectiveKernel θ μ_field α` is symmetric and $\alpha$ is antisymmetric, the forward
and backward Kolmogorov operators coincide everywhere. -/
theorem forwardKolmogorovOp_eq_backwardKolmogorovOp_of_symm [MeasurableSpace X]
    (μ : Measure X) (S : Set X) {α : X → X → H} (hα : IsAntisymKernel α)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H)
    (hsymm : ∀ a b, effectiveKernel θ μ_field α a b = effectiveKernel θ μ_field α b a)
    (u : X → ℝ) (x : X) :
    forwardKolmogorovOp μ S μ_field θ α u x =
      backwardKolmogorovOp μ S μ_field θ α u x := by
  rw [forwardKolmogorovOp_apply, backwardKolmogorovOp_apply, nonlocalDivOn_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hinner : ⟪μ_field x y + μ_field y x, α x y⟫_ℝ = 0 :=
    (effectiveKernel_symm_iff_inner_add_eq_zero hα θ μ_field x y).mp (hsymm x y)
  have hyx : ⟪μ_field y x, α x y⟫_ℝ = -⟪μ_field x y, α x y⟫_ℝ := by
    rw [inner_add_left] at hinner; linarith
  dsimp only
  rw [inner_add_left, inner_smul_left, inner_smul_left, hyx, nonlocalGrad_apply,
    inner_neg_right, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- Antisymmetry of $\boldsymbol{\mu}$ implies `forwardKolmogorovOp = backwardKolmogorovOp`
whenever $\alpha$ is antisymmetric. -/
theorem forwardKolmogorovOp_eq_backwardKolmogorovOp_of_antisym_drift [MeasurableSpace X]
    (μ : Measure X) (S : Set X) {α : X → X → H} (hα : IsAntisymKernel α)
    {μ_field : X → X → H} (hμ : ∀ a b, μ_field a b = -μ_field b a)
    (θ : X → X → H →L[ℝ] H) (u : X → ℝ) (x : X) :
    forwardKolmogorovOp μ S μ_field θ α u x =
      backwardKolmogorovOp μ S μ_field θ α u x :=
  forwardKolmogorovOp_eq_backwardKolmogorovOp_of_symm μ S hα μ_field θ
    (effectiveKernel_symm_of_antisym_drift hα θ hμ) u x

private def rot2LM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 1, v 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c u := by
    ext i
    fin_cases i <;> simp

private lemma inner_rot2LM_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪rot2LM v, v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [rot2LM, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **Counterexample (non-equivalence of effective-kernel symmetry and drift antisymmetry).**
On $\mathbb{R}^2$ with $\alpha(x, y) = \max(0, 1 - \|x - y\|)(y - x)$, $\Theta = I$, and tangential
drift $\boldsymbol{\mu}(x, y) = x_0 (-(y_1 - x_1),\, y_0 - x_0)$:
1. $\alpha$ is continuous, antisymmetric, and vanishes for $\|x - y\| \ge 1$;
2. $\boldsymbol{\mu}$ is continuous and orthogonal to $\alpha$ everywhere;
3. `effectiveKernel` is symmetric, nonnegative, and of finite range `1`, and
   `forwardKolmogorovOp` equals `backwardKolmogorovOp` everywhere;
4. Yet there exist $x, y \in \mathbb{R}^2$ with $\alpha(x, y) \ne 0$ and
   $\boldsymbol{\mu}(x, y) \ne -\boldsymbol{\mu}(y, x)$, refuting the claimed equivalence
   between $\gamma(x, y) = \gamma(y, x)$ and $\boldsymbol{\mu}(x, y) = -\boldsymbol{\mu}(y, x)$.
-/
theorem not_effectiveKernel_symm_iff_antisym_drift :
    let E := EuclideanSpace ℝ (Fin 2)
    let α : E → E → E := fun x y ↦ max (0 : ℝ) (1 - ‖x - y‖) • (y - x)
    let θ : E → E → E →L[ℝ] E := fun _ _ ↦ ContinuousLinearMap.id ℝ E
    let μ_field : E → E → E := fun x y ↦ (x 0) • !₂[-(y 1 - x 1), y 0 - x 0]
    IsAntisymKernel α ∧ (∀ x y, 1 ≤ dist x y → α x y = 0) ∧
      (∀ a b, θ a b = θ b a) ∧ (∀ a b, IsSelfAdjoint (θ a b)) ∧
      Continuous (Function.uncurry α) ∧ Continuous (Function.uncurry μ_field) ∧
      (∀ x y, ⟪μ_field x y, α x y⟫_ℝ = 0) ∧
      (∀ x y, effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x) ∧
      (∀ x y, 0 ≤ effectiveKernel θ μ_field α x y) ∧
      IsFiniteRangeKernel (effectiveKernel θ μ_field α) 1 ∧
      (∀ (μ : Measure E) (S : Set E) (u : E → ℝ) (x : E),
        forwardKolmogorovOp μ S μ_field θ α u x = backwardKolmogorovOp μ S μ_field θ α u x) ∧
      (∃ x y : E, α x y ≠ 0 ∧ μ_field x y ≠ -μ_field y x) ∧
      ¬ ((∀ x y, effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x) ↔
          (∀ x y, μ_field x y = -μ_field y x)) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let α : E → E → E := fun x y ↦ max (0 : ℝ) (1 - ‖x - y‖) • (y - x)
  let θ : E → E → E →L[ℝ] E := fun _ _ ↦ ContinuousLinearMap.id ℝ E
  let μ_field : E → E → E := fun x y ↦ (x 0) • !₂[-(y 1 - x 1), y 0 - x 0]
  have hα : IsAntisymKernel α := fun x y ↦ by
    dsimp only [α]
    rw [norm_sub_rev, ← smul_neg, neg_sub]
  have hfr_α : ∀ x y, 1 ≤ dist x y → α x y = 0 := fun x y hd ↦ by
    rw [dist_eq_norm] at hd
    dsimp only [α]
    rw [max_eq_left (by linarith), zero_smul]
  have hθ_symm : ∀ a b, θ a b = θ b a := fun _ _ ↦ rfl
  have hθ_sa : ∀ a b, IsSelfAdjoint (θ a b) := fun _ _ ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro _ _; rfl
  have hα_cont : Continuous (Function.uncurry α) :=
    (continuous_const.max (continuous_const.sub (continuous_fst.sub continuous_snd).norm)).smul
      (continuous_snd.sub continuous_fst)
  have hμ_cont : Continuous (Function.uncurry μ_field) := by
    let rotCLM : E →L[ℝ] E := rot2LM.toContinuousLinearMap
    have hcoord : Continuous (fun z : E × E ↦ z.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
    have hfun : Function.uncurry μ_field =
        fun z : E × E ↦ (z.1 0) • rotCLM (z.2 - z.1) := by
      ext ⟨x, y⟩ i
      fin_cases i <;> rfl
    rw [hfun]
    exact hcoord.smul (rotCLM.continuous.comp (continuous_snd.sub continuous_fst))
  have horth : ∀ x y, ⟪μ_field x y, α x y⟫_ℝ = 0 := fun x y ↦ by
    have hμ_eq : μ_field x y = (x 0) • rot2LM (y - x) := rfl
    dsimp only [α]
    rw [hμ_eq, inner_smul_left, inner_smul_right, inner_rot2LM_self]
    simp
  have hker_symm : ∀ x y, effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x :=
    fun x y ↦ by
      rw [effectiveKernel_symm_iff_inner_add_eq_zero hα, inner_add_left, horth x y,
        show ⟪μ_field y x, α x y⟫_ℝ = -⟪μ_field y x, α y x⟫_ℝ by
          rw [hα.symm_neg x y, inner_neg_right, neg_neg],
        horth y x, neg_zero, add_zero]
  have hker_nn : ∀ x y, 0 ≤ effectiveKernel θ μ_field α x y := fun x y ↦ by
    rw [effectiveKernel_eq_of_symm hθ_symm, horth x y, sub_zero]
    simp only [θ, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    positivity
  have hfr_ker : IsFiniteRangeKernel (effectiveKernel θ μ_field α) 1 :=
    isFiniteRangeKernel_iff.mpr ⟨one_pos, fun x y hd ↦ by
    rw [effectiveKernel_eq_of_symm hθ_symm, hfr_α x y hd]
    simp⟩
  have hop_eq : ∀ (μ : Measure E) (S : Set E) (u : E → ℝ) (x : E),
      forwardKolmogorovOp μ S μ_field θ α u x = backwardKolmogorovOp μ S μ_field θ α u x :=
    fun μ S u x ↦ forwardKolmogorovOp_eq_backwardKolmogorovOp_of_symm μ S hα μ_field θ hker_symm u x
  have hwit : ∃ x y : E, α x y ≠ 0 ∧ μ_field x y ≠ -μ_field y x := by
    let x₀ : E := 0
    let y₀ : E := !₂[1 / 2, 0]
    refine ⟨x₀, y₀, ?_, ?_⟩
    · have hnorm_sq : ‖x₀ - y₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (0 - 1 / 2 : ℝ) ^ 2 + (0 - 0 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2
        norm_num
      have hnorm : ‖x₀ - y₀‖ = 1 / 2 := by
        nlinarith [norm_nonneg (x₀ - y₀)]
      intro h0
      have hc := congrArg (fun v : E ↦ v 0) h0
      dsimp only [α] at hc
      rw [hnorm] at hc
      change (max (0 : ℝ) (1 - 1 / 2)) * (1 / 2 - 0) = 0 at hc
      norm_num at hc
    · intro hneg
      have hc := congrArg (fun v : E ↦ v 1) hneg
      change (0 : ℝ) * (1 / 2 - 0) = -((1 / 2 : ℝ) * (0 - 1 / 2)) at hc
      norm_num at hc
  have hnot_iff : ¬ ((∀ x y, effectiveKernel θ μ_field α x y = effectiveKernel θ μ_field α y x) ↔
      (∀ x y, μ_field x y = -μ_field y x)) := by
    intro hiff
    rcases hwit with ⟨x₀, y₀, _, hne⟩
    exact hne (hiff.mp hker_symm x₀ y₀)
  exact ⟨hα, hfr_α, hθ_symm, hθ_sa, hα_cont, hμ_cont, horth, hker_symm, hker_nn, hfr_ker,
    hop_eq, hwit, hnot_iff⟩

end SymmetryAndErratum

/-! ### Cross-links to Section 8 exit-time equations and continuum witness -/

section ExitTimeBridges

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any solution to the forward Kolmogorov PDE on $\Omega$ with absorbing volume constraint on
$\Omega_d$ and probability-density initial data $u_0$ is an `IsExitDensitySolution` for
`effectiveKernel θ μ_field α`. -/
theorem isExitDensitySolution_of_forwardKolmogorovOp {μ : Measure X} {Ω Ω_d : Set X}
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) {α : X → X → H} (hα : IsAntisymKernel α)
    {u₀ : X → ℝ} {u : X → ℝ → ℝ}
    (hu₀_nn : ∀ x ∈ Ω, 0 ≤ u₀ x) (hu₀_int : ∫ x in Ω, u₀ x ∂μ = 1)
    (hpde : ∀ t ≥ 0, ∀ x ∈ Ω, HasDerivAt (fun s ↦ u x s)
      (forwardKolmogorovOp μ (Ω ∪ Ω_d) μ_field θ α (fun y ↦ u y t) x) t)
    (hvol : ∀ t ≥ 0, ∀ x ∈ Ω_d, u x t = 0) (hinit : ∀ x ∈ Ω, u x 0 = u₀ x)
    (hadv : ∀ t ≥ 0, ∀ x ∈ Ω,
      Integrable (fun y ↦ ⟪u x t • μ_field x y + u y t • μ_field y x, α x y⟫_ℝ)
        (μ.restrict (Ω ∪ Ω_d)))
    (hdiff : ∀ t ≥ 0, ∀ x ∈ Ω, Integrable
      (fun y ↦ ⟪θ x y (nonlocalGrad α (fun z ↦ u z t) x y) +
        θ y x (nonlocalGrad α (fun z ↦ u z t) y x), α x y⟫_ℝ)
      (μ.restrict (Ω ∪ Ω_d))) :
    IsExitDensitySolution μ Ω Ω_d (effectiveKernel θ μ_field α) u₀ u := by
  rw [isExitDensitySolution_iff]
  refine ⟨hu₀_nn, hu₀_int, fun t ht x hx ↦ ?_, hvol, hinit⟩
  rw [← forwardKolmogorovOp_eq_confinedMasterOp μ (Ω ∪ Ω_d) hα μ_field θ (hadv t ht x hx)
    (hdiff t ht x hx)]
  exact hpde t ht x hx

/-- Any solution to the backward Kolmogorov PDE on $\Omega$ with absorbing volume constraint on
$\Omega_d$ and unit initial condition on $\Omega$ is an `IsBackwardExitSurvivalSolution` for
`effectiveKernel θ μ_field α`. -/
theorem isBackwardExitSurvivalSolution_of_backwardKolmogorovOp {μ : Measure X} {Ω Ω_d : Set X}
    (μ_field : X → X → H) {θ : X → X → H →L[ℝ] H} (hθ : ∀ a b, θ a b = θ b a)
    {α : X → X → H} (hα : IsAntisymKernel α) {p : X → ℝ → ℝ}
    (hpde : ∀ t ≥ 0, ∀ x ∈ Ω, HasDerivAt (fun s ↦ p x s)
      (backwardKolmogorovOp μ (Ω ∪ Ω_d) μ_field θ α (fun y ↦ p y t) x) t)
    (hvol : ∀ t ≥ 0, ∀ x ∈ Ω_d, p x t = 0) (hinit : ∀ x ∈ Ω, p x 0 = 1)
    (hadv : ∀ t ≥ 0, ∀ x ∈ Ω,
      Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α (fun z ↦ p z t) x y⟫_ℝ)
        (μ.restrict (Ω ∪ Ω_d)))
    (hdiff : ∀ t ≥ 0, ∀ x ∈ Ω,
      Integrable (fun y ↦ (p x t - p y t) * ⟪α x y, θ x y (α x y)⟫_ℝ)
        (μ.restrict (Ω ∪ Ω_d))) :
    IsBackwardExitSurvivalSolution μ Ω Ω_d (effectiveKernel θ μ_field α) p := by
  rw [isBackwardExitSurvivalSolution_iff]
  refine ⟨fun t ht x hx ↦ ?_, hvol, hinit⟩
  rw [← backwardKolmogorovOp_eq_backwardMasterOp μ (Ω ∪ Ω_d) hα μ_field hθ (hadv t ht x hx)
    (hdiff t ht x hx)]
  exact hpde t ht x hx

/-- **Mean exit-time steady-state backward Kolmogorov equation**: for a backward survival
solution `IsBackwardExitSurvivalSolution μ Ω Ω_d (effectiveKernel θ μ_field α) p` satisfying
decay and Fubini integrability hypotheses, `backwardKolmogorovOp` applied to `exitMoment p 1`
equals `-1` at `x ∈ Ω` and `exitMoment p 1` vanishes on `Ω_d`. -/
theorem backwardKolmogorovOp_exitMoment_one_eq_neg_one {μ : Measure X} [SFinite μ]
    {Ω Ω_d : Set X} (hS : MeasurableSet (Ω ∪ Ω_d)) (μ_field : X → X → H)
    {θ : X → X → H →L[ℝ] H} (hθ : ∀ a b, θ a b = θ b a) {α : X → X → H}
    (hα : IsAntisymKernel α) {p : X → ℝ → ℝ}
    (hp : IsBackwardExitSurvivalSolution μ Ω Ω_d (effectiveKernel θ μ_field α) p)
    {x : X} (hx : x ∈ Ω)
    (hp_int : ∀ y ∈ Ω ∪ Ω_d, IntegrableOn (fun t ↦ p y t) (Ioi 0))
    (hpx_int : IntegrableOn (fun t ↦ p x t) (Ioi 0))
    (hjoint : IntegrableOn
      (fun q : X × ℝ ↦ (p q.1 q.2 - p x q.2) * effectiveKernel θ μ_field α x q.1)
      ((Ω ∪ Ω_d) ×ˢ Ioi (0 : ℝ)) (μ.prod volume))
    (hderiv_int : IntegrableOn
      (fun t ↦ backwardMasterOp μ (Ω ∪ Ω_d) (effectiveKernel θ μ_field α) (fun y ↦ p y t) x)
      (Ioi 0))
    (hlim : Tendsto (fun t ↦ p x t) atTop (𝓝 0))
    (hadv_mom : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α (exitMoment p 1) x y⟫_ℝ)
      (μ.restrict (Ω ∪ Ω_d)))
    (hdiff_mom : Integrable
      (fun y ↦ (exitMoment p 1 x - exitMoment p 1 y) * ⟪α x y, θ x y (α x y)⟫_ℝ)
      (μ.restrict (Ω ∪ Ω_d))) :
    backwardKolmogorovOp μ (Ω ∪ Ω_d) μ_field θ α (exitMoment p 1) x = -1 ∧
      ∀ z ∈ Ω_d, exitMoment p 1 z = 0 := by
  rw [backwardKolmogorovOp_eq_backwardMasterOp μ (Ω ∪ Ω_d) hα μ_field hθ hadv_mom hdiff_mom]
  exact backwardMasterOp_exitMoment_one_eq_neg_one hS hp hx hp_int hpx_int hjoint hderiv_int hlim

/-- Direct PDE-to-mean-exit-time version of `backwardKolmogorovOp_exitMoment_one_eq_neg_one`,
starting from $p_t = \mathcal{A} p$ on $\Omega$. -/
theorem backwardKolmogorovOp_exitMoment_one_eq_neg_one_of_pde {μ : Measure X} [SFinite μ]
    {Ω Ω_d : Set X} (hS : MeasurableSet (Ω ∪ Ω_d)) (μ_field : X → X → H)
    {θ : X → X → H →L[ℝ] H} (hθ : ∀ a b, θ a b = θ b a) {α : X → X → H}
    (hα : IsAntisymKernel α) {p : X → ℝ → ℝ}
    (hpde : ∀ t ≥ 0, ∀ y ∈ Ω, HasDerivAt (fun s ↦ p y s)
      (backwardKolmogorovOp μ (Ω ∪ Ω_d) μ_field θ α (fun z ↦ p z t) y) t)
    (hvol : ∀ t ≥ 0, ∀ y ∈ Ω_d, p y t = 0) (hinit : ∀ y ∈ Ω, p y 0 = 1)
    (hadv_p : ∀ t ≥ 0, ∀ y ∈ Ω,
      Integrable (fun z ↦ ⟪μ_field y z, nonlocalGrad α (fun w ↦ p w t) y z⟫_ℝ)
        (μ.restrict (Ω ∪ Ω_d)))
    (hdiff_p : ∀ t ≥ 0, ∀ y ∈ Ω,
      Integrable (fun z ↦ (p y t - p z t) * ⟪α y z, θ y z (α y z)⟫_ℝ)
        (μ.restrict (Ω ∪ Ω_d)))
    {x : X} (hx : x ∈ Ω)
    (hp_int : ∀ y ∈ Ω ∪ Ω_d, IntegrableOn (fun t ↦ p y t) (Ioi 0))
    (hpx_int : IntegrableOn (fun t ↦ p x t) (Ioi 0))
    (hjoint : IntegrableOn
      (fun q : X × ℝ ↦ (p q.1 q.2 - p x q.2) * effectiveKernel θ μ_field α x q.1)
      ((Ω ∪ Ω_d) ×ˢ Ioi (0 : ℝ)) (μ.prod volume))
    (hderiv_int : IntegrableOn
      (fun t ↦ backwardKolmogorovOp μ (Ω ∪ Ω_d) μ_field θ α (fun y ↦ p y t) x) (Ioi 0))
    (hlim : Tendsto (fun t ↦ p x t) atTop (𝓝 0))
    (hadv_mom : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α (exitMoment p 1) x y⟫_ℝ)
      (μ.restrict (Ω ∪ Ω_d)))
    (hdiff_mom : Integrable
      (fun y ↦ (exitMoment p 1 x - exitMoment p 1 y) * ⟪α x y, θ x y (α x y)⟫_ℝ)
      (μ.restrict (Ω ∪ Ω_d))) :
    backwardKolmogorovOp μ (Ω ∪ Ω_d) μ_field θ α (exitMoment p 1) x = -1 ∧
      ∀ z ∈ Ω_d, exitMoment p 1 z = 0 := by
  have hp := isBackwardExitSurvivalSolution_of_backwardKolmogorovOp μ_field hθ hα hpde hvol hinit
    hadv_p hdiff_p
  have hderiv_int' : IntegrableOn
      (fun t ↦ backwardMasterOp μ (Ω ∪ Ω_d) (effectiveKernel θ μ_field α) (fun y ↦ p y t) x)
      (Ioi 0) := by
    refine hderiv_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    exact backwardKolmogorovOp_eq_backwardMasterOp μ (Ω ∪ Ω_d) hα μ_field hθ
      (hadv_p t ht.le x hx) (hdiff_p t ht.le x hx)
  exact backwardKolmogorovOp_exitMoment_one_eq_neg_one hS μ_field hθ hα hp hx hp_int hpx_int hjoint
    hderiv_int' hlim hadv_mom hdiff_mom

/-- Higher-moment backward Kolmogorov hierarchy:
$\mathcal{A} w_{k + 1}(x) = -(k + 1) w_k(x)$ for $x \in \Omega$ and $k \ge 1$. -/
theorem backwardKolmogorovOp_exitMoment_succ_eq {μ : Measure X} [SFinite μ] {Ω Ω_d : Set X}
    (hS : MeasurableSet (Ω ∪ Ω_d)) (μ_field : X → X → H) {θ : X → X → H →L[ℝ] H}
    (hθ : ∀ a b, θ a b = θ b a) {α : X → X → H} (hα : IsAntisymKernel α) {p : X → ℝ → ℝ}
    (hp : IsBackwardExitSurvivalSolution μ Ω Ω_d (effectiveKernel θ μ_field α) p)
    {k : ℕ} (hk : 1 ≤ k) {x : X} (hx : x ∈ Ω)
    (hp_int : ∀ y ∈ Ω ∪ Ω_d,
      IntegrableOn (fun t ↦ ((k + 1 : ℕ) : ℝ) * t ^ k * p y t) (Ioi 0))
    (hpx_int : IntegrableOn (fun t ↦ ((k + 1 : ℕ) : ℝ) * t ^ k * p x t) (Ioi 0))
    (hjoint : IntegrableOn (fun q : X × ℝ ↦
        (((k + 1 : ℕ) : ℝ) * q.2 ^ k * (p q.1 q.2 - p x q.2)) * effectiveKernel θ μ_field α x q.1)
      ((Ω ∪ Ω_d) ×ˢ Ioi (0 : ℝ)) (μ.prod volume))
    (hderiv_int : IntegrableOn (fun t ↦
      ((k + 1 : ℕ) : ℝ) * t ^ k *
        backwardMasterOp μ (Ω ∪ Ω_d) (effectiveKernel θ μ_field α) (fun y ↦ p y t) x) (Ioi 0))
    (hmom_int : IntegrableOn (fun t ↦ (k : ℝ) * t ^ (k - 1) * p x t) (Ioi 0))
    (hlim : Tendsto (fun t ↦ t ^ k * p x t) atTop (𝓝 0))
    (hadv_mom : Integrable (fun y ↦ ⟪μ_field x y, nonlocalGrad α (exitMoment p (k + 1)) x y⟫_ℝ)
      (μ.restrict (Ω ∪ Ω_d)))
    (hdiff_mom : Integrable
      (fun y ↦ (exitMoment p (k + 1) x - exitMoment p (k + 1) y) * ⟪α x y, θ x y (α x y)⟫_ℝ)
      (μ.restrict (Ω ∪ Ω_d))) :
    backwardKolmogorovOp μ (Ω ∪ Ω_d) μ_field θ α (exitMoment p (k + 1)) x =
      -((k + 1 : ℕ) : ℝ) * exitMoment p k x := by
  rw [backwardKolmogorovOp_eq_backwardMasterOp μ (Ω ∪ Ω_d) hα μ_field hθ hadv_mom hdiff_mom]
  exact backwardMasterOp_exitMoment_succ_eq hS hp hk hx hp_int hpx_int hjoint hderiv_int
    hmom_int hlim

/-! #### Continuum benchmark witness connecting Sections 6, 7, and 8 -/

/-- Sign-cutoff antisymmetric interaction kernel $\alpha(x, y) = \mathbf{1}_{|x - y| < 1}
\mathrm{sgn}(y - x)$ on `ℝ`. -/
def benchSignKernel (x y : ℝ) : ℝ :=
  if |x - y| < 1 then Real.sign (y - x) else 0

/-- Unfolding equality for `benchSignKernel`. -/
theorem benchSignKernel_def (x y : ℝ) :
    benchSignKernel x y = if |x - y| < 1 then Real.sign (y - x) else 0 := by rfl

/-- Evaluation formula for `benchSignKernel`. -/
@[simp, grind =]
theorem benchSignKernel_apply (x y : ℝ) :
    benchSignKernel x y = if |x - y| < 1 then Real.sign (y - x) else 0 := by rfl

/-- Half-identity constant diffusivity tensor field $\Theta(x, y) = \frac{1}{2} I$ on `ℝ`. -/
def benchDiffusivity (_ _ : ℝ) : ℝ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

/-- Unfolding equality for `benchDiffusivity`. -/
theorem benchDiffusivity_def (x y : ℝ) :
    benchDiffusivity x y = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by rfl

/-- Evaluation formula for `benchDiffusivity`. -/
@[simp, grind =]
theorem benchDiffusivity_apply (x y : ℝ) (v : ℝ) :
    benchDiffusivity x y v = (1 / 2 : ℝ) * v := by
  simp [benchDiffusivity]

/-- `benchSignKernel` is antisymmetric. -/
theorem isAntisymKernel_benchSignKernel : IsAntisymKernel benchSignKernel := fun x y ↦ by
  simp only [benchSignKernel_apply, abs_sub_comm]
  split_ifs with h
  · rw [show x - y = -(y - x) by ring, Real.sign_neg, neg_neg]
  · rw [neg_zero]

/-- `benchSignKernel` has finite jump range `1`. -/
theorem isFiniteRangeKernel_benchSignKernel : IsFiniteRangeKernel benchSignKernel 1 :=
  isFiniteRangeKernel_iff.mpr ⟨one_pos, fun x y hd ↦ by
    rw [Real.dist_eq] at hd
    simp [benchSignKernel_apply, ite_eq_right (not_lt.mpr hd)]⟩

private lemma benchKernel_eq (x y : ℝ) :
    benchKernel x y = if |x - y| < 1 then 1 else 0 := by rw [benchKernel_apply]

private lemma benchExitDensity_eq (x t : ℝ) :
    benchExitDensity x t = if x ∈ Ioo (0 : ℝ) 1 then Real.exp (-t) else 0 := by
  rw [benchExitDensity_apply]

private lemma benchMoment_eq (k : ℕ) (x : ℝ) :
    benchMoment k x = if x ∈ Ioo (0 : ℝ) 1 then (k.factorial : ℝ) else 0 := by
  rw [benchMoment_apply]

/-- Off the diagonal $x \ne y$, `effectiveKernel benchDiffusivity 0 benchSignKernel x y` agrees
identically with `benchKernel x y`. -/
theorem effectiveKernel_benchSignKernel_eq_benchKernel_of_ne {x y : ℝ} (hxy : x ≠ y) :
    effectiveKernel benchDiffusivity 0 benchSignKernel x y = benchKernel x y := by
  rw [effectiveKernel_eq_of_symm (fun _ _ ↦ rfl), benchKernel_eq]
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  simp only [benchSignKernel_apply, benchDiffusivity_apply, Pi.zero_apply, RCLike.inner_apply,
    conj_trivial]
  rw [mul_zero, sub_zero]
  by_cases h : |x - y| < 1
  · rcases Real.sign_apply_eq_of_ne_zero (y - x) hne with hs | hs <;> simp [h, hs]
  · simp [h]

/-- On every measurable/arbitrary set $S \subseteq \mathbb{R}$, `confinedMasterOp` with
`effectiveKernel benchDiffusivity 0 benchSignKernel` equals `confinedMasterOp` with `benchKernel`.
-/
theorem confinedMasterOp_effectiveKernel_bench_eq (S : Set ℝ) (u : ℝ → ℝ) (x : ℝ) :
    confinedMasterOp volume S (effectiveKernel benchDiffusivity 0 benchSignKernel) u x =
      confinedMasterOp volume S benchKernel u x := by
  simp only [confinedMasterOp_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases h : y = x
  · subst h; ring
  · rw [effectiveKernel_benchSignKernel_eq_benchKernel_of_ne h,
      effectiveKernel_benchSignKernel_eq_benchKernel_of_ne (Ne.symm h)]

/-- On every set $S \subseteq \mathbb{R}$, `backwardMasterOp` with
`effectiveKernel benchDiffusivity 0 benchSignKernel` equals `backwardMasterOp` with `benchKernel`.
-/
theorem backwardMasterOp_effectiveKernel_bench_eq (S : Set ℝ) (w : ℝ → ℝ) (x : ℝ) :
    backwardMasterOp volume S (effectiveKernel benchDiffusivity 0 benchSignKernel) w x =
      backwardMasterOp volume S benchKernel w x := by
  simp only [backwardMasterOp_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases h : y = x
  · subst h; ring
  · rw [effectiveKernel_benchSignKernel_eq_benchKernel_of_ne (Ne.symm h)]

private lemma bench_slice_integrable (x : ℝ) {u : ℝ → ℝ} (hu_meas : Measurable u)
    {C : ℝ} (hu_bdd : ∀ y ∈ Ioo (-1 : ℝ) 2, |u y| ≤ C) :
    Integrable (fun y ↦ ⟪benchDiffusivity x y (nonlocalGrad benchSignKernel u x y) +
      benchDiffusivity y x (nonlocalGrad benchSignKernel u y x), benchSignKernel x y⟫_ℝ)
      (volume.restrict (Ioo (-1 : ℝ) 2)) ∧
      Integrable (fun y ↦ (u x - u y) * ⟪benchSignKernel x y,
        benchDiffusivity x y (benchSignKernel x y)⟫_ℝ) (volume.restrict (Ioo (-1 : ℝ) 2)) := by
  have hS : MeasurableSet (Ioo (-1 : ℝ) 2) := measurableSet_Ioo
  have hfin : volume (Ioo (-1 : ℝ) 2) < ⊤ := measure_Ioo_lt_top
  have hsign_meas : Measurable (fun y ↦ benchSignKernel x y) := by
    have h1 : MeasurableSet {y : ℝ | |x - y| < 1} :=
      measurableSet_lt (continuous_const.sub continuous_id).abs.measurable measurable_const
    have h2 : MeasurableSet {y : ℝ | y - x < 0} :=
      measurableSet_lt (measurable_id.sub measurable_const) measurable_const
    have h3 : MeasurableSet {y : ℝ | 0 < y - x} :=
      measurableSet_lt measurable_const (measurable_id.sub measurable_const)
    have h_eq : (fun y ↦ benchSignKernel x y) = fun y ↦
        if |x - y| < 1 then (if y - x < 0 then -1 else if 0 < y - x then 1 else 0) else 0 := by
      ext y; simp only [benchSignKernel_apply, Real.sign]
    rw [h_eq]
    exact Measurable.ite h1
      (Measurable.ite h2 measurable_const (Measurable.ite h3 measurable_const measurable_const))
      measurable_const
  have hsign_bdd : ∀ y, |benchSignKernel x y| ≤ 1 := fun y ↦ by
    rw [benchSignKernel_apply]
    split_ifs
    · rcases Real.sign_apply_eq (y - x) with hs | hs | hs <;> simp [hs]
    · norm_num
  have hdiff_meas : Measurable (fun y ↦ (u x - u y) * ⟪benchSignKernel x y,
      benchDiffusivity x y (benchSignKernel x y)⟫_ℝ) := by
    have h_eq : (fun y ↦ (u x - u y) * ⟪benchSignKernel x y,
        benchDiffusivity x y (benchSignKernel x y)⟫_ℝ) =
        fun y ↦ (u x - u y) * ((1 / 2 : ℝ) * (benchSignKernel x y * benchSignKernel x y)) := by
      ext y
      simp only [benchDiffusivity_apply, RCLike.inner_apply, conj_trivial]
      ring
    rw [h_eq]
    exact (measurable_const.sub hu_meas).mul
      (measurable_const.mul (hsign_meas.mul hsign_meas))
  have hdiff_int : Integrable (fun y ↦ (u x - u y) * ⟪benchSignKernel x y,
      benchDiffusivity x y (benchSignKernel x y)⟫_ℝ) (volume.restrict (Ioo (-1 : ℝ) 2)) := by
    refine IntegrableOn.of_bound hfin hdiff_meas.aestronglyMeasurable.restrict
      ((|u x| + max C 0) * (1 / 2)) (ae_restrict_of_forall_mem hS fun y hy ↦ ?_)
    have h1 : |u x - u y| ≤ |u x| + max C 0 :=
      (abs_sub _ _).trans (add_le_add le_rfl ((hu_bdd y hy).trans (le_max_left C 0)))
    have h2 : |(1 / 2 : ℝ) * benchSignKernel x y * benchSignKernel x y| ≤ 1 / 2 := by
      have hs1 := hsign_bdd y
      have hsq : |benchSignKernel x y| * |benchSignKernel x y| ≤ 1 :=
        (mul_le_mul hs1 hs1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, RCLike.inner_apply, conj_trivial, benchDiffusivity_apply]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hdiv_int : Integrable (fun y ↦
      ⟪benchDiffusivity x y (nonlocalGrad benchSignKernel u x y) +
        benchDiffusivity y x (nonlocalGrad benchSignKernel u y x), benchSignKernel x y⟫_ℝ)
      (volume.restrict (Ioo (-1 : ℝ) 2)) :=
    (integrable_nonlocalGrad_clm_iff volume (Ioo (-1 : ℝ) 2) isAntisymKernel_benchSignKernel
      (fun _ _ ↦ rfl) u x).mpr hdiff_int
  exact ⟨hdiv_int, hdiff_int⟩

/-- **Continuum Kolmogorov–exit-time bridge witness** on $\Omega = (0, 1)$, $\lambda = 1$,
$\Omega_d = (-1, 2) \setminus (0, 1)$ with `benchSignKernel`, `benchDiffusivity`, and zero drift:
connects `forwardKolmogorovOp` and `backwardKolmogorovOp` directly to `benchExitDensity` and
`benchMoment` from `ExitTime`. -/
theorem benchExitDensity_kolmogorov_witness :
    let Ω : Set ℝ := Ioo 0 1
    let Ω_d : Set ℝ := interactionDomain Ω 1
    let γ_eff : ℝ → ℝ → ℝ := effectiveKernel benchDiffusivity 0 benchSignKernel
    IsAntisymKernel benchSignKernel ∧ IsFiniteRangeKernel benchSignKernel 1 ∧
      (∀ x y, γ_eff x y = γ_eff y x) ∧
      (∀ x y, x ≠ y → γ_eff x y = benchKernel x y) ∧
      IsExitDensitySolution volume Ω Ω_d γ_eff benchInitDensity benchExitDensity ∧
      IsBackwardExitSurvivalSolution volume Ω Ω_d γ_eff benchExitDensity ∧
      (∀ t ≥ 0, ∀ x ∈ Ω, HasDerivAt (fun s ↦ benchExitDensity x s)
        (forwardKolmogorovOp volume (Ω ∪ Ω_d) 0 benchDiffusivity benchSignKernel
          (fun y ↦ benchExitDensity y t) x) t) ∧
      (∀ t ≥ 0, ∀ x ∈ Ω, HasDerivAt (fun s ↦ benchExitDensity x s)
        (backwardKolmogorovOp volume (Ω ∪ Ω_d) 0 benchDiffusivity benchSignKernel
          (fun y ↦ benchExitDensity y t) x) t) ∧
      (∀ x ∈ Ω, backwardKolmogorovOp volume (Ω ∪ Ω_d) 0 benchDiffusivity benchSignKernel
        (exitMoment benchExitDensity 1) x = -1) ∧
      (∀ z ∈ Ω_d, exitMoment benchExitDensity 1 z = 0) ∧
      (∀ k : ℕ, ∀ x ∈ Ω, backwardKolmogorovOp volume (Ω ∪ Ω_d) 0 benchDiffusivity benchSignKernel
        (benchMoment (k + 1)) x = -((k + 1 : ℕ) : ℝ) * benchMoment k x) := by
  dsimp only
  let Ω : Set ℝ := Ioo 0 1
  let Ω_d : Set ℝ := interactionDomain Ω 1
  let γ_eff : ℝ → ℝ → ℝ := effectiveKernel benchDiffusivity 0 benchSignKernel
  have hS_eq : Ω ∪ Ω_d = Ioo (-1 : ℝ) 2 := by
    have h := union_interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
    norm_num at h
    exact h
  have hα := isAntisymKernel_benchSignKernel
  have hfr := isFiniteRangeKernel_benchSignKernel
  have hγ_symm : ∀ x y, γ_eff x y = γ_eff y x := fun x y ↦
    effectiveKernel_symm_of_antisym_drift hα benchDiffusivity (fun _ _ ↦ neg_zero.symm) x y
  have hγ_ne : ∀ x y, x ≠ y → γ_eff x y = benchKernel x y := fun _ _ hxy ↦
    effectiveKernel_benchSignKernel_eq_benchKernel_of_ne hxy
  have hsol_base := benchExitDensity_isSolution
  have hid_base := benchExitDensity_identities
  have hsol_fwd : IsExitDensitySolution volume Ω Ω_d γ_eff benchInitDensity benchExitDensity := by
    rcases (isExitDensitySolution_iff _ _ _ _ _ _).mp hsol_base.2.1 with ⟨h1, h2, h3, h4, h5⟩
    rw [isExitDensitySolution_iff]
    refine ⟨h1, h2, fun t ht x hx ↦ ?_, h4, h5⟩
    have hderiv := h3 t ht x hx
    rwa [← confinedMasterOp_effectiveKernel_bench_eq] at hderiv
  have hsol_bwd : IsBackwardExitSurvivalSolution volume Ω Ω_d γ_eff benchExitDensity := by
    rcases (isBackwardExitSurvivalSolution_iff _ _ _ _ _).mp hsol_base.2.2 with ⟨h1, h2, h3⟩
    rw [isBackwardExitSurvivalSolution_iff]
    refine ⟨fun t ht x hx ↦ ?_, h2, h3⟩
    have hderiv := h1 t ht x hx
    rwa [← backwardMasterOp_effectiveKernel_bench_eq] at hderiv
  have hint_u : ∀ t (x : ℝ),
      Integrable (fun y ↦ ⟪benchDiffusivity x y (nonlocalGrad benchSignKernel
        (fun z ↦ benchExitDensity z t) x y) + benchDiffusivity y x (nonlocalGrad benchSignKernel
        (fun z ↦ benchExitDensity z t) y x), benchSignKernel x y⟫_ℝ)
        (volume.restrict (Ω ∪ Ω_d)) ∧
      Integrable (fun y ↦ (benchExitDensity x t - benchExitDensity y t) *
        ⟪benchSignKernel x y, benchDiffusivity x y (benchSignKernel x y)⟫_ℝ)
        (volume.restrict (Ω ∪ Ω_d)) := by
    intro t x
    rw [hS_eq]
    have hm : Measurable (fun z : ℝ ↦ benchExitDensity z t) := by
      simp_rw [benchExitDensity_eq]
      exact Measurable.ite measurableSet_Ioo measurable_const measurable_const
    refine bench_slice_integrable x hm (C := Real.exp (-t)) fun y _ ↦ ?_
    rw [benchExitDensity_eq]
    split_ifs
    · exact (abs_of_pos (Real.exp_pos (-t))).le
    · simp only [abs_zero]; exact (Real.exp_pos (-t)).le
  have hpde_fwd : ∀ t ≥ 0, ∀ x ∈ Ω, HasDerivAt (fun s ↦ benchExitDensity x s)
      (forwardKolmogorovOp volume (Ω ∪ Ω_d) 0 benchDiffusivity benchSignKernel
        (fun y ↦ benchExitDensity y t) x) t := by
    intro t ht x hx
    have hadv : Integrable (fun y ↦ ⟪benchExitDensity x t • (0 : ℝ → ℝ → ℝ) x y +
        benchExitDensity y t • (0 : ℝ → ℝ → ℝ) y x, benchSignKernel x y⟫_ℝ)
        (volume.restrict (Ω ∪ Ω_d)) := by simp
    rw [forwardKolmogorovOp_eq_confinedMasterOp volume (Ω ∪ Ω_d) hα 0 benchDiffusivity hadv
      (hint_u t x).1]
    exact hsol_fwd.hasDerivAt_pde ht hx
  have hpde_bwd : ∀ t ≥ 0, ∀ x ∈ Ω, HasDerivAt (fun s ↦ benchExitDensity x s)
      (backwardKolmogorovOp volume (Ω ∪ Ω_d) 0 benchDiffusivity benchSignKernel
        (fun y ↦ benchExitDensity y t) x) t := by
    intro t ht x hx
    have hadv : Integrable (fun y ↦ ⟪(0 : ℝ → ℝ → ℝ) x y,
        nonlocalGrad benchSignKernel (fun z ↦ benchExitDensity z t) x y⟫_ℝ)
        (volume.restrict (Ω ∪ Ω_d)) := by simp
    rw [backwardKolmogorovOp_eq_backwardMasterOp volume (Ω ∪ Ω_d) hα 0 (fun _ _ ↦ rfl) hadv
      (hint_u t x).2]
    exact hsol_bwd.hasDerivAt_pde ht hx
  have hint_mom : ∀ k : ℕ, ∀ x : ℝ,
      Integrable (fun y ↦ (benchMoment k x - benchMoment k y) *
        ⟪benchSignKernel x y, benchDiffusivity x y (benchSignKernel x y)⟫_ℝ)
        (volume.restrict (Ω ∪ Ω_d)) := by
    intro k x
    rw [hS_eq]
    have hm : Measurable (benchMoment k) := by
      simp_rw [funext (benchMoment_eq k)]
      exact Measurable.ite measurableSet_Ioo measurable_const measurable_const
    refine (bench_slice_integrable x hm (C := (k.factorial : ℝ)) fun y _ ↦ ?_).2
    rw [benchMoment_eq]
    split_ifs
    · exact (abs_of_nonneg (Nat.cast_nonneg _)).le
    · simp only [abs_zero]; exact Nat.cast_nonneg _
  have hmean : ∀ x ∈ Ω, backwardKolmogorovOp volume (Ω ∪ Ω_d) 0 benchDiffusivity benchSignKernel
      (exitMoment benchExitDensity 1) x = -1 := by
    intro x hx
    have heq : exitMoment benchExitDensity 1 = benchMoment 1 :=
      funext (hid_base.2.2.1 1 le_rfl)
    have hadv : Integrable (fun y ↦ ⟪(0 : ℝ → ℝ → ℝ) x y,
        nonlocalGrad benchSignKernel (benchMoment 1) x y⟫_ℝ)
        (volume.restrict (Ω ∪ Ω_d)) := by simp
    rw [heq, backwardKolmogorovOp_eq_backwardMasterOp volume (Ω ∪ Ω_d) hα 0 (fun _ _ ↦ rfl)
      hadv (hint_mom 1 x), backwardMasterOp_effectiveKernel_bench_eq]
    exact hid_base.2.2.2.2.1 x hx
  have hvol_mom : ∀ z ∈ Ω_d, exitMoment benchExitDensity 1 z = 0 := fun z hz ↦
    exitMoment_eq_zero_of_mem_absorp (fun t ht x hx ↦ hsol_bwd.volume_constraint ht hx) 1 hz
  have hhier : ∀ k : ℕ, ∀ x ∈ Ω, backwardKolmogorovOp volume (Ω ∪ Ω_d) 0 benchDiffusivity
      benchSignKernel (benchMoment (k + 1)) x = -((k + 1 : ℕ) : ℝ) * benchMoment k x := by
    intro k x hx
    have hadv : Integrable (fun y ↦ ⟪(0 : ℝ → ℝ → ℝ) x y,
        nonlocalGrad benchSignKernel (benchMoment (k + 1)) x y⟫_ℝ)
        (volume.restrict (Ω ∪ Ω_d)) := by simp
    rw [backwardKolmogorovOp_eq_backwardMasterOp volume (Ω ∪ Ω_d) hα 0 (fun _ _ ↦ rfl) hadv
      (hint_mom (k + 1) x), backwardMasterOp_effectiveKernel_bench_eq]
    exact hid_base.2.2.2.1 k x hx
  exact ⟨hα, hfr, hγ_symm, hγ_ne, hsol_fwd, hsol_bwd, hpde_fwd, hpde_bwd, hmean, hvol_mom,
    hhier⟩

end ExitTimeBridges

end Papers.arxiv_1411_1817

end
