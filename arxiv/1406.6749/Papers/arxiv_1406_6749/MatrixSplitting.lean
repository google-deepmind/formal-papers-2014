module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyi Zhu, Yonghui Kuang, "Cusp solitons to
   the long-short waves equation and the $\bar\partial$-dressing method", arXiv:1406.6749,
   https://arxiv.org/abs/1406.6749, DOI: https://doi.org/10.1016/S0034-4877(15)30003-3. Original
   paper copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Matrix Splitting, Zero-Curvature Representation, and Coupled LSW Equations

This module formalizes the classical partial differential equation predicates, $3 \times 3$
matrix splitting, Lax pair algebraic equivalence, asymptotic hierarchy equations, and
Hermitian symmetry reduction from Sections 1–3 of Junyi Zhu and Yonghui Kuang,
*Cusp solitons to the long-short waves equation and the $\bar\partial$-dressing method*
(`arXiv:1406.6749`).

## Main declarations

- **Classical PDE solution predicates and real reduction**:
  - `Papers.arxiv_1406_6749.differentiableAt_norm_sq_of_differentiableAt`,
    `Papers.arxiv_1406_6749.ofReal_deriv_norm_sq_eq`: differentiability and complexified
    derivative of $|f|^2$ under real differentiability of $f$.
  - `Papers.arxiv_1406_6749.IsLongShortWaveSolutionOn`,
    `Papers.arxiv_1406_6749.IsLongShortWaveSolution`: classical solutions of the long-short
    waves (LSW) system.
  - `Papers.arxiv_1406_6749.IsCoupledLSWSolutionOn`,
    `Papers.arxiv_1406_6749.IsCoupledLSWSolution`: classical solutions of the three-field
    coupled LSW system.
  - `Papers.arxiv_1406_6749.isCoupledLSWSolutionOn_iff_isLongShortWaveSolutionOn`,
    `Papers.arxiv_1406_6749.isCoupledLSWSolution_iff_isLongShortWaveSolution`: reduction
    equivalence under $w = \sigma \bar{u}$ for $\sigma = \pm 1$.
  - `Papers.arxiv_1406_6749.isLongShortWaveSolution_planeWave_iff`: non-trivial plane-wave
    dispersion characterization establishing positive inhabitation and sharp dispersion failure.
- **$3 \times 3$ Lax matrices, direct-sum grading, and symmetry characterization**:
  - `Papers.arxiv_1406_6749.laxJ`, `Papers.arxiv_1406_6749.laxJtilde`,
    `Papers.arxiv_1406_6749.flipMatrix`, `Papers.arxiv_1406_6749.metricMatrix`,
    `Papers.arxiv_1406_6749.potentialMatrix`.
  - `Papers.arxiv_1406_6749.diagPart`, `Papers.arxiv_1406_6749.semiOffPart`,
    `Papers.arxiv_1406_6749.cornerPart`: linear idempotent pairwise-orthogonal projections
    summing to the identity.
  - `Papers.arxiv_1406_6749.diagPart_eq_zero_and_flipMatrix_conj_eq_iff`: characterization of
    off-diagonal $\mathcal{A}$-symmetric matrices by `potentialMatrix`.
- **Dressing splitting, zero-curvature representation, hierarchy, and $\mathcal{B}$-reduction**:
  - `Papers.arxiv_1406_6749.diagPart_eq_zero_of_eq_I_smul_comm`,
    `Papers.arxiv_1406_6749.semiOffPart_eq_of_eq_I_smul_comm`,
    `Papers.arxiv_1406_6749.cornerPart_eq_of_eq_I_smul_comm`,
    `Papers.arxiv_1406_6749.diagPart_potentialMatrix_mul_of_eq_I_smul_comm`,
    `Papers.arxiv_1406_6749.temporalOp_const_eq_of_diagPart_semiOffPart`,
    `Papers.arxiv_1406_6749.temporalOp_const_eq_of_dressing`.
  - `Papers.arxiv_1406_6749.laxSpatialOp`, `Papers.arxiv_1406_6749.laxTemporalM0`,
    `Papers.arxiv_1406_6749.laxTemporalOp`,
    `Papers.arxiv_1406_6749.laxTemporalOpDerivX`,
    `Papers.arxiv_1406_6749.zeroCurvature_iff_coupledLSW`.
  - `Papers.arxiv_1406_6749.hierarchyU1`, `Papers.arxiv_1406_6749.hierarchyU2`,
    `Papers.arxiv_1406_6749.hierarchyU2DerivX`,
    `Papers.arxiv_1406_6749.I_smul_comm_laxJ_hierarchyU1`,
    `Papers.arxiv_1406_6749.hierarchyU1_eq_I_smul_comm_laxJ_hierarchyU2_add_comm`,
    `Papers.arxiv_1406_6749.I_smul_hierarchyU2DerivX_sub_comm_eq_potentialMatrix`.
  - `Papers.arxiv_1406_6749.potentialMatrix_conjTranspose_eq_neg_metricMatrix_conj_iff`:
    Hermitian $\mathcal{B}$-reduction equivalence.

## Source correspondence

- Section 1: `IsLongShortWaveSolutionOn`, `IsLongShortWaveSolution`.
- Section 2: `laxJ`, `laxJtilde`, `flipMatrix`, `diagPart`, `semiOffPart`, `cornerPart`,
  `potentialMatrix`, `diagPart_eq_zero_and_flipMatrix_conj_eq_iff`,
  `temporalOp_const_eq_of_dressing`, `laxSpatialOp`, `laxTemporalOp`.
- Section 3 (`\label{c8a}`–`\label{c13}`, line 215 of `cusp_LSW.tex` in `arXiv:1406.6749`):
  `hierarchyU1`, `hierarchyU2`, `hierarchyU2DerivX`, `IsCoupledLSWSolutionOn`,
  `zeroCurvature_iff_coupledLSW`, `isCoupledLSWSolutionOn_iff_isLongShortWaveSolutionOn`,
  `potentialMatrix_conjTranspose_eq_neg_metricMatrix_conj_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1406_6749

/-! ### Classical PDE solution predicates and real reduction -/

/-- If `f : ℝ → ℂ` is real-differentiable at `x`, then `fun x' ↦ ‖f x'‖ ^ 2` is differentiable
at `x`. -/
theorem differentiableAt_norm_sq_of_differentiableAt {f : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun x' ↦ ‖f x'‖ ^ 2) x := by
  have hmul : DifferentiableAt ℝ (fun x' ↦ f x' * starRingEnd ℂ (f x')) x := by
    refine hf.mul ?_
    have hc : (fun x' ↦ starRingEnd ℂ (f x')) = (starRingEnd ℂ ∘ f) := rfl
    rw [hc]
    exact Complex.differentiable_conj.differentiableAt.comp x hf
  have hre : DifferentiableAt ℝ (fun x' ↦ (f x' * starRingEnd ℂ (f x')).re) x :=
    Complex.differentiable_re.differentiableAt.comp x hmul
  have heq : (fun x' ↦ (f x' * starRingEnd ℂ (f x')).re) = fun x' ↦ ‖f x'‖ ^ 2 := by
    ext x'
    have hmc : f x' * starRingEnd ℂ (f x') = (Complex.normSq (f x') : ℂ) :=
      Complex.mul_conj (f x')
    rw [hmc, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [heq] using hre

/-- Under real differentiability of `f : ℝ → ℂ` at `x`, the complexified real derivative of
`‖f ·‖ ^ 2` equals the derivative of `f · * starRingEnd ℂ (f ·)` at `x`. -/
theorem ofReal_deriv_norm_sq_eq {f : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    ((deriv (fun x' ↦ ‖f x'‖ ^ 2) x : ℝ) : ℂ) =
      deriv (fun x' ↦ f x' * starRingEnd ℂ (f x')) x := by
  have hdiff : DifferentiableAt ℝ (fun x' ↦ ‖f x'‖ ^ 2) x :=
    differentiableAt_norm_sq_of_differentiableAt hf
  have hhas : HasDerivAt (fun x' ↦ ((‖f x'‖ ^ 2 : ℝ) : ℂ))
      ((deriv (fun x' ↦ ‖f x'‖ ^ 2) x : ℝ) : ℂ) x :=
    hdiff.hasDerivAt.ofReal_comp
  have heq : (fun x' ↦ ((‖f x'‖ ^ 2 : ℝ) : ℂ)) =
      fun x' ↦ f x' * starRingEnd ℂ (f x') := by
    ext x'
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  rw [heq] at hhas
  exact hhas.deriv.symm

/-- Classical solution predicate on `Ω : Set (ℝ × ℝ)` for the long-short waves equation
`u_t = i u_{xx} - v_x u + i v^2 u - 2 i σ u |u|^2`, `v_t = 2 σ (|u|^2)_x`. -/
def IsLongShortWaveSolutionOn (σ : ℝ) (Ω : Set (ℝ × ℝ))
    (u : ℝ → ℝ → ℂ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ u x t') t ∧
    DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧
    DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x ∧
    DifferentiableAt ℝ (fun t' ↦ v x t') t ∧
    DifferentiableAt ℝ (fun x' ↦ v x' t) x ∧
    deriv (fun t' ↦ u x t') t =
      Complex.I * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x -
        (deriv (fun x' ↦ v x' t) x : ℂ) * u x t +
        Complex.I * (v x t : ℂ) ^ 2 * u x t -
        2 * Complex.I * (σ : ℂ) * u x t * (‖u x t‖ ^ 2 : ℂ) ∧
    deriv (fun t' ↦ v x t') t = 2 * σ * deriv (fun x' ↦ ‖u x' t‖ ^ 2) x

/-- Unfolding characterization of `IsLongShortWaveSolutionOn`. -/
theorem isLongShortWaveSolutionOn_def (σ : ℝ) (Ω : Set (ℝ × ℝ))
    (u : ℝ → ℝ → ℂ) (v : ℝ → ℝ → ℝ) :
    IsLongShortWaveSolutionOn σ Ω u v ↔
      ∀ x t : ℝ, (x, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ u x t') t ∧
        DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x ∧
        DifferentiableAt ℝ (fun t' ↦ v x t') t ∧
        DifferentiableAt ℝ (fun x' ↦ v x' t) x ∧
        deriv (fun t' ↦ u x t') t =
          Complex.I * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x -
            (deriv (fun x' ↦ v x' t) x : ℂ) * u x t +
            Complex.I * (v x t : ℂ) ^ 2 * u x t -
            2 * Complex.I * (σ : ℂ) * u x t * (‖u x t‖ ^ 2 : ℂ) ∧
        deriv (fun t' ↦ v x t') t = 2 * σ * deriv (fun x' ↦ ‖u x' t‖ ^ 2) x :=
  Iff.rfl

/-- Domain monotonicity for classical LSW solutions. -/
theorem IsLongShortWaveSolutionOn.mono {σ : ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    {u : ℝ → ℝ → ℂ} {v : ℝ → ℝ → ℝ}
    (hsub : Ω₁ ⊆ Ω₂) (hsol : IsLongShortWaveSolutionOn σ Ω₂ u v) :
    IsLongShortWaveSolutionOn σ Ω₁ u v :=
  fun x t hx ↦ hsol x t (hsub hx)

/-- Global classical solution predicate on `ℝ × ℝ` for the long-short waves equation. -/
def IsLongShortWaveSolution (σ : ℝ) (u : ℝ → ℝ → ℂ) (v : ℝ → ℝ → ℝ) : Prop :=
  IsLongShortWaveSolutionOn σ Set.univ u v

/-- Unfolding equality for `IsLongShortWaveSolution`. -/
theorem isLongShortWaveSolution_def (σ : ℝ) (u : ℝ → ℝ → ℂ) (v : ℝ → ℝ → ℝ) :
    IsLongShortWaveSolution σ u v = IsLongShortWaveSolutionOn σ Set.univ u v := by
  rfl

/-- Equivalence between global LSW solutions and LSW solutions on `Set.univ`. -/
@[simp, grind =]
theorem isLongShortWaveSolution_iff (σ : ℝ) (u : ℝ → ℝ → ℂ) (v : ℝ → ℝ → ℝ) :
    IsLongShortWaveSolution σ u v ↔ IsLongShortWaveSolutionOn σ Set.univ u v :=
  Iff.rfl

/-- Classical solution predicate on `Ω : Set (ℝ × ℝ)` for the three-field coupled LSW system
`u_t = i u_{xx} - u v_x - 2 i u^2 w + i u v^2`,
`w_t = -i w_{xx} - w v_x + 2 i u w^2 - i w v^2`, `v_t = 2 (u w)_x`. -/
def IsCoupledLSWSolutionOn (Ω : Set (ℝ × ℝ)) (u v w : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun t' ↦ u x t') t ∧
    DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧
    DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x ∧
    DifferentiableAt ℝ (fun t' ↦ w x t') t ∧
    DifferentiableAt ℝ (fun x' ↦ w x' t) x ∧
    DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ w x'' t) x') x ∧
    DifferentiableAt ℝ (fun t' ↦ v x t') t ∧
    DifferentiableAt ℝ (fun x' ↦ v x' t) x ∧
    deriv (fun t' ↦ u x t') t =
      Complex.I * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x -
        u x t * deriv (fun x' ↦ v x' t) x -
        2 * Complex.I * (u x t) ^ 2 * w x t +
        Complex.I * u x t * (v x t) ^ 2 ∧
    deriv (fun t' ↦ w x t') t =
      -Complex.I * deriv (fun x' ↦ deriv (fun x'' ↦ w x'' t) x') x -
        w x t * deriv (fun x' ↦ v x' t) x +
        2 * Complex.I * u x t * (w x t) ^ 2 -
        Complex.I * w x t * (v x t) ^ 2 ∧
    deriv (fun t' ↦ v x t') t = 2 * deriv (fun x' ↦ u x' t * w x' t) x

/-- Unfolding characterization of `IsCoupledLSWSolutionOn`. -/
theorem isCoupledLSWSolutionOn_def (Ω : Set (ℝ × ℝ)) (u v w : ℝ → ℝ → ℂ) :
    IsCoupledLSWSolutionOn Ω u v w ↔
      ∀ x t : ℝ, (x, t) ∈ Ω →
        DifferentiableAt ℝ (fun t' ↦ u x t') t ∧
        DifferentiableAt ℝ (fun x' ↦ u x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x ∧
        DifferentiableAt ℝ (fun t' ↦ w x t') t ∧
        DifferentiableAt ℝ (fun x' ↦ w x' t) x ∧
        DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ w x'' t) x') x ∧
        DifferentiableAt ℝ (fun t' ↦ v x t') t ∧
        DifferentiableAt ℝ (fun x' ↦ v x' t) x ∧
        deriv (fun t' ↦ u x t') t =
          Complex.I * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x -
            u x t * deriv (fun x' ↦ v x' t) x -
            2 * Complex.I * (u x t) ^ 2 * w x t +
            Complex.I * u x t * (v x t) ^ 2 ∧
        deriv (fun t' ↦ w x t') t =
          -Complex.I * deriv (fun x' ↦ deriv (fun x'' ↦ w x'' t) x') x -
            w x t * deriv (fun x' ↦ v x' t) x +
            2 * Complex.I * u x t * (w x t) ^ 2 -
            Complex.I * w x t * (v x t) ^ 2 ∧
        deriv (fun t' ↦ v x t') t = 2 * deriv (fun x' ↦ u x' t * w x' t) x :=
  Iff.rfl

/-- Domain monotonicity for classical coupled LSW solutions. -/
theorem IsCoupledLSWSolutionOn.mono {Ω₁ Ω₂ : Set (ℝ × ℝ)} {u v w : ℝ → ℝ → ℂ}
    (hsub : Ω₁ ⊆ Ω₂) (hsol : IsCoupledLSWSolutionOn Ω₂ u v w) :
    IsCoupledLSWSolutionOn Ω₁ u v w :=
  fun x t hx ↦ hsol x t (hsub hx)

/-- Global classical solution predicate on `ℝ × ℝ` for the three-field coupled LSW system. -/
def IsCoupledLSWSolution (u v w : ℝ → ℝ → ℂ) : Prop :=
  IsCoupledLSWSolutionOn Set.univ u v w

/-- Unfolding equality for `IsCoupledLSWSolution`. -/
theorem isCoupledLSWSolution_def (u v w : ℝ → ℝ → ℂ) :
    IsCoupledLSWSolution u v w = IsCoupledLSWSolutionOn Set.univ u v w := by
  rfl

/-- Equivalence between global coupled LSW solutions and coupled LSW solutions on `Set.univ`. -/
@[simp, grind =]
theorem isCoupledLSWSolution_iff (u v w : ℝ → ℝ → ℂ) :
    IsCoupledLSWSolution u v w ↔ IsCoupledLSWSolutionOn Set.univ u v w :=
  Iff.rfl

private lemma differentiableAt_ofReal_iff (f : ℝ → ℝ) (x : ℝ) :
    DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x ↔ DifferentiableAt ℝ f x := by
  constructor
  · intro hf
    have hre : (Complex.reCLM ∘ fun y ↦ (f y : ℂ)) = f := by
      ext y
      simp [Complex.reCLM_apply]
    rw [← hre]
    exact Complex.reCLM.differentiableAt.comp x hf
  · intro hf
    exact Complex.ofRealCLM.differentiableAt.comp x hf

private lemma deriv_ofReal_comp_eq {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  hf.hasDerivAt.ofReal_comp.deriv

private lemma deriv_conj_mul_const_eq (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun y ↦ c * starRingEnd ℂ (f y)) x = c * starRingEnd ℂ (deriv f x) := by
  have h1 : (fun y ↦ c * starRingEnd ℂ (f y)) = fun y ↦ c * star (f y) := rfl
  rw [h1, deriv_const_mul_field, deriv.star]
  rfl

/-- Under `σ = 1 ∨ σ = -1`, the coupled LSW system reduces on `Ω` under `w = σ * conj u` and
real-valued `v` to the LSW system. -/
theorem isCoupledLSWSolutionOn_iff_isLongShortWaveSolutionOn
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (Ω : Set (ℝ × ℝ))
    (u : ℝ → ℝ → ℂ) (v : ℝ → ℝ → ℝ) :
    IsCoupledLSWSolutionOn Ω u (fun x t ↦ (v x t : ℂ))
        (fun x t ↦ (σ : ℂ) * starRingEnd ℂ (u x t)) ↔
      IsLongShortWaveSolutionOn σ Ω u v := by
  have hσsq : (σ : ℂ) ^ 2 = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  constructor
  · intro h x t hx
    obtain ⟨hut, hux, huxx, _, _, _, hvtC, hvxC, heqU, _, heqV⟩ := h x t hx
    have hvt : DifferentiableAt ℝ (fun t' ↦ v x t') t :=
      (differentiableAt_ofReal_iff (fun t' ↦ v x t') t).1 hvtC
    have hvx : DifferentiableAt ℝ (fun x' ↦ v x' t) x :=
      (differentiableAt_ofReal_iff (fun x' ↦ v x' t) x).1 hvxC
    refine ⟨hut, hux, huxx, hvt, hvx, ?_, ?_⟩
    · dsimp only at heqU ⊢
      rw [heqU]
      have hns : u x t * starRingEnd ℂ (u x t) = (‖u x t‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [← hns]
      ring
    · have heqV' : ((deriv (fun t' ↦ v x t') t : ℝ) : ℂ) =
          ((2 * σ * deriv (fun x' ↦ ‖u x' t‖ ^ 2) x : ℝ) : ℂ) := by
        rw [← deriv_ofReal_comp_eq hvt, heqV]
        have hmul : (fun x' ↦ u x' t * ((σ : ℂ) * starRingEnd ℂ (u x' t))) =
            fun x' ↦ (σ : ℂ) * (u x' t * starRingEnd ℂ (u x' t)) := by
          ext x'
          ring
        rw [hmul, deriv_const_mul_field, ← ofReal_deriv_norm_sq_eq hux]
        push_cast
        ring
      exact Complex.ofReal_inj.1 heqV'
  · intro h x t hx
    obtain ⟨hut, hux, huxx, hvt, hvx, heqU, heqV⟩ := h x t hx
    have hwt : DifferentiableAt ℝ (fun t' ↦ (σ : ℂ) * starRingEnd ℂ (u x t')) t := by
      refine DifferentiableAt.const_mul ?_ (σ : ℂ)
      change DifferentiableAt ℝ (starRingEnd ℂ ∘ fun t' ↦ u x t') t
      exact Complex.differentiable_conj.differentiableAt.comp t hut
    have hwx : DifferentiableAt ℝ (fun x' ↦ (σ : ℂ) * starRingEnd ℂ (u x' t)) x := by
      refine DifferentiableAt.const_mul ?_ (σ : ℂ)
      change DifferentiableAt ℝ (starRingEnd ℂ ∘ fun x' ↦ u x' t) x
      exact Complex.differentiable_conj.differentiableAt.comp x hux
    have hwxx_eq : (fun x' ↦ deriv (fun x'' ↦ (σ : ℂ) * starRingEnd ℂ (u x'' t)) x') =
        fun x' ↦ (σ : ℂ) * starRingEnd ℂ (deriv (fun x'' ↦ u x'' t) x') := by
      ext x'
      exact deriv_conj_mul_const_eq (σ : ℂ) (fun x'' ↦ u x'' t) x'
    have hwxx : DifferentiableAt ℝ
        (fun x' ↦ deriv (fun x'' ↦ (σ : ℂ) * starRingEnd ℂ (u x'' t)) x') x := by
      rw [hwxx_eq]
      refine DifferentiableAt.const_mul ?_ (σ : ℂ)
      change DifferentiableAt ℝ (starRingEnd ℂ ∘ fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x
      exact Complex.differentiable_conj.differentiableAt.comp x huxx
    have hvtC : DifferentiableAt ℝ (fun t' ↦ (v x t' : ℂ)) t :=
      (differentiableAt_ofReal_iff (fun t' ↦ v x t') t).2 hvt
    have hvxC : DifferentiableAt ℝ (fun x' ↦ (v x' t : ℂ)) x :=
      (differentiableAt_ofReal_iff (fun x' ↦ v x' t) x).2 hvx
    have hns : (‖u x t‖ : ℂ) ^ 2 = u x t * starRingEnd ℂ (u x t) := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    refine ⟨hut, hux, huxx, hwt, hwx, hwxx, hvtC, hvxC, ?_, ?_, ?_⟩
    · dsimp only
      rw [heqU, hns]
      ring
    · rw [deriv_conj_mul_const_eq, heqU, hwxx_eq, deriv_conj_mul_const_eq,
        deriv_ofReal_comp_eq hvx]
      have hconj_eq : starRingEnd ℂ (Complex.I * deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x -
          ((deriv (fun x' ↦ v x' t) x : ℝ) : ℂ) * u x t +
          Complex.I * (v x t : ℂ) ^ 2 * u x t -
          2 * Complex.I * (σ : ℂ) * u x t * (‖u x t‖ : ℂ) ^ 2) =
          -Complex.I * starRingEnd ℂ (deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x) -
            ((deriv (fun x' ↦ v x' t) x : ℝ) : ℂ) * starRingEnd ℂ (u x t) -
            Complex.I * (v x t : ℂ) ^ 2 * starRingEnd ℂ (u x t) +
            2 * Complex.I * (σ : ℂ) * starRingEnd ℂ (u x t) * (‖u x t‖ : ℂ) ^ 2 := by
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
          Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hconj_eq, hns]
      calc
        (σ : ℂ) * (-Complex.I * starRingEnd ℂ (deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x) -
            ((deriv (fun x' ↦ v x' t) x : ℝ) : ℂ) * starRingEnd ℂ (u x t) -
            Complex.I * (v x t : ℂ) ^ 2 * starRingEnd ℂ (u x t) +
            2 * Complex.I * (σ : ℂ) * starRingEnd ℂ (u x t) *
              (u x t * starRingEnd ℂ (u x t)))
          = -Complex.I * ((σ : ℂ) *
                starRingEnd ℂ (deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x)) -
              (σ : ℂ) * starRingEnd ℂ (u x t) * ((deriv (fun x' ↦ v x' t) x : ℝ) : ℂ) +
              2 * Complex.I * u x t * ((σ : ℂ) ^ 2 * (starRingEnd ℂ (u x t)) ^ 2) -
              Complex.I * ((σ : ℂ) * starRingEnd ℂ (u x t)) * (v x t : ℂ) ^ 2 := by
            ring
        _ = -Complex.I * ((σ : ℂ) *
                starRingEnd ℂ (deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x)) -
              (σ : ℂ) * starRingEnd ℂ (u x t) * ((deriv (fun x' ↦ v x' t) x : ℝ) : ℂ) +
              2 * Complex.I * u x t * ((σ : ℂ) * starRingEnd ℂ (u x t)) ^ 2 -
              Complex.I * ((σ : ℂ) * starRingEnd ℂ (u x t)) * (v x t : ℂ) ^ 2 := by
            rw [mul_pow, hσsq, one_mul]
    · rw [deriv_ofReal_comp_eq hvt, heqV]
      have hmul : (fun x' ↦ u x' t * ((σ : ℂ) * starRingEnd ℂ (u x' t))) =
          fun x' ↦ (σ : ℂ) * (u x' t * starRingEnd ℂ (u x' t)) := by
        ext x'
        ring
      rw [hmul, deriv_const_mul_field, ← ofReal_deriv_norm_sq_eq hux]
      push_cast
      ring

/-- Global version of `isCoupledLSWSolutionOn_iff_isLongShortWaveSolutionOn`. -/
theorem isCoupledLSWSolution_iff_isLongShortWaveSolution
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ℝ → ℝ → ℂ) (v : ℝ → ℝ → ℝ) :
    IsCoupledLSWSolution u (fun x t ↦ (v x t : ℂ))
        (fun x t ↦ (σ : ℂ) * starRingEnd ℂ (u x t)) ↔
      IsLongShortWaveSolution σ u v :=
  isCoupledLSWSolutionOn_iff_isLongShortWaveSolutionOn hσ Set.univ u v

/-- A nonzero plane wave `u x t = a * exp (i (k x - ω t))` with constant `v x t = v₀` solves
the LSW equation if and only if `ω = k ^ 2 - v₀ ^ 2 + 2 * σ * ‖a‖ ^ 2`. -/
theorem isLongShortWaveSolution_planeWave_iff
    {a : ℂ} (ha : a ≠ 0) (k ω v₀ σ : ℝ) :
    IsLongShortWaveSolution σ
        (fun x t ↦ a * Complex.exp (Complex.I * ((k : ℂ) * x - (ω : ℂ) * t)))
        (fun _ _ ↦ v₀) ↔
      ω = k ^ 2 - v₀ ^ 2 + 2 * σ * ‖a‖ ^ 2 := by
  let u : ℝ → ℝ → ℂ := fun x t ↦ a * Complex.exp (Complex.I * ((k : ℂ) * x - (ω : ℂ) * t))
  have hut_has : ∀ x t : ℝ,
      HasDerivAt (fun t' ↦ u x t') (-Complex.I * (ω : ℂ) * u x t) t := by
    intro x t
    have harg : HasDerivAt (fun t' : ℝ ↦ Complex.I * ((k : ℂ) * x - (ω : ℂ) * t'))
        (-Complex.I * (ω : ℂ)) t := by
      have hlin : HasDerivAt (fun t' : ℝ ↦ ((t' : ℂ))) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have hmul := (hlin.const_mul (-(ω : ℂ))).const_add ((k : ℂ) * x)
      have hscaled := hmul.const_mul Complex.I
      have hfun : (fun t' : ℝ ↦ Complex.I * ((k : ℂ) * x + -(ω : ℂ) * (t' : ℂ))) =
          fun t' : ℝ ↦ Complex.I * ((k : ℂ) * x - (ω : ℂ) * t') := by
        ext t'
        ring
      rw [hfun] at hscaled
      convert hscaled using 1
      ring
    have hexp := (harg.cexp).const_mul a
    convert hexp using 1
    simp only [u]
    ring
  have hux_has : ∀ x t : ℝ,
      HasDerivAt (fun x' ↦ u x' t) (Complex.I * (k : ℂ) * u x t) x := by
    intro x t
    have harg : HasDerivAt (fun x' : ℝ ↦ Complex.I * ((k : ℂ) * x' - (ω : ℂ) * t))
        (Complex.I * (k : ℂ)) x := by
      have hlin : HasDerivAt (fun x' : ℝ ↦ ((x' : ℂ))) (1 : ℂ) x := by
        simpa using (hasDerivAt_id x).ofReal_comp
      have hmul := (hlin.const_mul (k : ℂ)).sub_const ((ω : ℂ) * t)
      have hscaled := hmul.const_mul Complex.I
      convert hscaled using 1
      ring
    have hexp := (harg.cexp).const_mul a
    convert hexp using 1
    simp only [u]
    ring
  have hux_eq : ∀ t : ℝ,
      (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') = fun x' ↦ Complex.I * (k : ℂ) * u x' t := by
    intro t
    ext x'
    exact (hux_has x' t).deriv
  have hnorm : ∀ x' t : ℝ, ‖u x' t‖ = ‖a‖ := by
    intro x' t
    have harg : Complex.I * ((k : ℂ) * x' - (ω : ℂ) * t) =
        Complex.I * ((k * x' - ω * t : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [u, Complex.norm_mul, harg, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hI3 : ∀ x t : ℝ,
      Complex.I * (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * u x t)) =
        -Complex.I * (k : ℂ) ^ 2 * u x t := by
    intro x t
    calc
      Complex.I * (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * u x t))
        = (Complex.I * Complex.I) * Complex.I * (k : ℂ) ^ 2 * u x t := by ring
      _ = -Complex.I * (k : ℂ) ^ 2 * u x t := by rw [Complex.I_mul_I]; ring
  rw [isLongShortWaveSolution_iff, isLongShortWaveSolutionOn_def]
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, heqU, _⟩ := h 0 0 (Set.mem_univ _)
    have hdt : deriv (fun t' ↦ u 0 t') 0 = -Complex.I * (ω : ℂ) * u 0 0 := (hut_has 0 0).deriv
    have hdxx : deriv (fun x' ↦ deriv (fun x'' ↦ u x'' 0) x') 0 =
        (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ) * u 0 0) := by
      rw [hux_eq 0]
      exact ((hux_has 0 0).const_mul (Complex.I * (k : ℂ))).deriv
    have hdvx : deriv (fun _ : ℝ ↦ (v₀ : ℂ)) 0 = 0 := deriv_const 0 (v₀ : ℂ)
    rw [hdt, hdxx, hdvx, hnorm 0 0, hI3 0 0] at heqU
    change -Complex.I * (ω : ℂ) * u 0 0 =
        -Complex.I * (k : ℂ) ^ 2 * u 0 0 - 0 * u 0 0 +
          Complex.I * (v₀ : ℂ) ^ 2 * u 0 0 -
          2 * Complex.I * (σ : ℂ) * u 0 0 * (‖a‖ : ℂ) ^ 2 at heqU
    have hu_ne : u 0 0 ≠ 0 := mul_ne_zero ha (Complex.exp_ne_zero _)
    have hdiff_zero : (-Complex.I * ((ω : ℂ) -
        ((k ^ 2 - v₀ ^ 2 + 2 * σ * ‖a‖ ^ 2 : ℝ) : ℂ))) * u 0 0 = 0 := by
      calc
        (-Complex.I * ((ω : ℂ) - ((k ^ 2 - v₀ ^ 2 + 2 * σ * ‖a‖ ^ 2 : ℝ) : ℂ))) * u 0 0
          = -Complex.I * (ω : ℂ) * u 0 0 -
              (-Complex.I * (k : ℂ) ^ 2 * u 0 0 - 0 * u 0 0 +
                Complex.I * (v₀ : ℂ) ^ 2 * u 0 0 -
                2 * Complex.I * (σ : ℂ) * u 0 0 * (‖a‖ : ℂ) ^ 2) := by
            push_cast
            ring
        _ = 0 := sub_eq_zero.2 heqU
    rcases mul_eq_zero.1 hdiff_zero with hfac | hu0
    · rcases mul_eq_zero.1 hfac with hI | hsub
      · exact False.elim (neg_ne_zero.2 Complex.I_ne_zero hI)
      · exact Complex.ofReal_inj.1 (sub_eq_zero.1 hsub)
    · exact False.elim (hu_ne hu0)
  · intro hω x t _
    have hωC : (ω : ℂ) = (k : ℂ) ^ 2 - (v₀ : ℂ) ^ 2 + 2 * (σ : ℂ) * (‖a‖ : ℂ) ^ 2 := by
      rw [hω]
      push_cast
      ring
    have hdt : deriv (fun t' ↦ u x t') t = -Complex.I * (ω : ℂ) * u x t := (hut_has x t).deriv
    have hdxx : deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x =
        (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ) * u x t) := by
      rw [hux_eq t]
      exact ((hux_has x t).const_mul (Complex.I * (k : ℂ))).deriv
    have hns_fun : (fun x' ↦ ‖u x' t‖ ^ 2) = fun _ ↦ ‖a‖ ^ 2 := by
      ext x'
      rw [hnorm x' t]
    refine ⟨(hut_has x t).differentiableAt, (hux_has x t).differentiableAt, ?_,
      differentiableAt_const v₀, differentiableAt_const v₀, ?_, ?_⟩
    · rw [hux_eq t]
      exact (hux_has x t).differentiableAt.const_mul (Complex.I * (k : ℂ))
    · rw [hdt, hdxx, deriv_const x (v₀ : ℂ), hnorm x t]
      change -Complex.I * (ω : ℂ) * u x t =
          Complex.I * (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * u x t)) - 0 * u x t +
            Complex.I * (v₀ : ℂ) ^ 2 * u x t -
            2 * Complex.I * (σ : ℂ) * u x t * (‖a‖ : ℂ) ^ 2
      rw [hI3 x t, hωC]
      ring
    · rw [hns_fun, deriv_const, deriv_const, mul_zero]

/-! ### $3 \times 3$ Lax matrices, direct-sum grading, and symmetry characterization -/

/-- Spectral matrix `J = diag(1, 0, -1)` in the $3 \times 3$ Lax pair. -/
def laxJ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, 0, -1]

/-- Unfolding equality for `laxJ`. -/
theorem laxJ_def : laxJ = Matrix.diagonal ![1, 0, -1] := by
  rfl

/-- Entry evaluation for `laxJ`. -/
@[simp, grind =]
theorem laxJ_apply (i j : Fin 3) :
    laxJ i j = if i = j then (![1, 0, -1] : Fin 3 → ℂ) i else 0 := by
  rw [laxJ_def]
  exact Matrix.diagonal_apply ![1, 0, -1] i j

/-- Temporal spectral matrix `J̃ = diag(-1/3, 2/3, -1/3)`. -/
def laxJtilde : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![-(1 / 3 : ℂ), 2 / 3, -(1 / 3 : ℂ)]

/-- Unfolding equality for `laxJtilde`. -/
theorem laxJtilde_def :
    laxJtilde = Matrix.diagonal ![-(1 / 3 : ℂ), 2 / 3, -(1 / 3 : ℂ)] := by
  rfl

/-- Entry evaluation for `laxJtilde`. -/
@[simp, grind =]
theorem laxJtilde_apply (i j : Fin 3) :
    laxJtilde i j =
      if i = j then (![-(1 / 3 : ℂ), 2 / 3, -(1 / 3 : ℂ)] : Fin 3 → ℂ) i else 0 := by
  rw [laxJtilde_def]
  exact Matrix.diagonal_apply ![-(1 / 3 : ℂ), 2 / 3, -(1 / 3 : ℂ)] i j

/-- Involution matrix `𝒜` reversing the outer coordinates `(0 ↔ 2)` and fixing `1`. -/
def flipMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

/-- Unfolding equality for `flipMatrix`. -/
theorem flipMatrix_def :
    flipMatrix = Matrix.of fun i j ↦ if i.rev = j then 1 else 0 := by
  rfl

/-- Entry evaluation for `flipMatrix`. -/
@[simp, grind =]
theorem flipMatrix_apply (i j : Fin 3) :
    flipMatrix i j = if i.rev = j then 1 else 0 := by
  rfl

/-- Metric involution matrix `ℬ = diag(1, -σ, 1)` implementing the Hermitian reduction. -/
def metricMatrix (σ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, -(σ : ℂ), 1]

/-- Unfolding equality for `metricMatrix`. -/
theorem metricMatrix_def (σ : ℝ) :
    metricMatrix σ = Matrix.diagonal ![1, -(σ : ℂ), 1] := by
  rfl

/-- Entry evaluation for `metricMatrix`. -/
@[simp, grind =]
theorem metricMatrix_apply (σ : ℝ) (i j : Fin 3) :
    metricMatrix σ i j = if i = j then (![1, -(σ : ℂ), 1] : Fin 3 → ℂ) i else 0 := by
  rw [metricMatrix_def]
  exact Matrix.diagonal_apply ![1, -(σ : ℂ), 1] i j

/-- Potential matrix `Q(u, v, w)` for the $3 \times 3$ coupled LSW spectral problem. -/
def potentialMatrix (u v w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then u
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then Complex.I * v
    else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then w
    else 0

/-- Unfolding equality for `potentialMatrix`. -/
theorem potentialMatrix_def (u v w : ℂ) :
    potentialMatrix u v w =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then u
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then Complex.I * v
        else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then w
        else 0 := by
  rfl

/-- Entry evaluation for `potentialMatrix`. -/
@[simp, grind =]
theorem potentialMatrix_apply (u v w : ℂ) (i j : Fin 3) :
    potentialMatrix u v w i j =
      if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then u
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then Complex.I * v
      else if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then w
      else 0 := by
  rfl

private lemma fin3_matrix_ext {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) :
    A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

@[simp]
theorem potentialMatrix_zero : potentialMatrix 0 0 0 = 0 := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem potentialMatrix_add (u₁ v₁ w₁ u₂ v₂ w₂ : ℂ) :
    potentialMatrix u₁ v₁ w₁ + potentialMatrix u₂ v₂ w₂ =
      potentialMatrix (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) := by
  apply fin3_matrix_ext <;> simp [mul_add]

@[simp]
theorem potentialMatrix_neg (u v w : ℂ) :
    -potentialMatrix u v w = potentialMatrix (-u) (-v) (-w) := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem potentialMatrix_sub (u₁ v₁ w₁ u₂ v₂ w₂ : ℂ) :
    potentialMatrix u₁ v₁ w₁ - potentialMatrix u₂ v₂ w₂ =
      potentialMatrix (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) := by
  apply fin3_matrix_ext <;> simp [mul_sub]

@[simp]
theorem potentialMatrix_smul (c u v w : ℂ) :
    c • potentialMatrix u v w = potentialMatrix (c * u) (c * v) (c * w) := by
  apply fin3_matrix_ext <;> simp [mul_left_comm]

/-- Equality of `potentialMatrix`es reduces to equality of their three scalar coordinates. -/
@[simp, grind =]
theorem potentialMatrix_eq_iff (u₁ v₁ w₁ u₂ v₂ w₂ : ℂ) :
    potentialMatrix u₁ v₁ w₁ = potentialMatrix u₂ v₂ w₂ ↔
      u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    have h01 : potentialMatrix u₁ v₁ w₁ 0 1 = potentialMatrix u₂ v₂ w₂ 0 1 := by rw [h]
    have h02 : potentialMatrix u₁ v₁ w₁ 0 2 = potentialMatrix u₂ v₂ w₂ 0 2 := by rw [h]
    have h10 : potentialMatrix u₁ v₁ w₁ 1 0 = potentialMatrix u₂ v₂ w₂ 1 0 := by rw [h]
    simp only [potentialMatrix_apply] at h01 h02 h10
    refine ⟨h01, ?_, h10⟩
    exact mul_left_cancel₀ Complex.I_ne_zero h02
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- A `potentialMatrix` vanishes if and only if all three scalar parameters vanish. -/
@[simp, grind =]
theorem potentialMatrix_eq_zero_iff (u v w : ℂ) :
    potentialMatrix u v w = 0 ↔ u = 0 ∧ v = 0 ∧ w = 0 := by
  rw [← potentialMatrix_zero, potentialMatrix_eq_iff]

/-- Diagonal projection `A^{(d)}` retaining entries `(0, 0)`, `(1, 1)`, `(2, 2)`. -/
def diagPart (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = j then A i j else 0

/-- Unfolding equality for `diagPart`. -/
theorem diagPart_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart A = Matrix.of fun i j ↦ if i = j then A i j else 0 := by
  rfl

/-- Entry evaluation for `diagPart`. -/
@[simp, grind =]
theorem diagPart_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    diagPart A i j = if i = j then A i j else 0 := by
  rfl

/-- Semi-off-diagonal projection `A^{(s)}` retaining entries `(0, 1)`, `(1, 0)`, `(1, 2)`,
`(2, 1)`. -/
def semiOffPart (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then A i j
    else 0

/-- Unfolding equality for `semiOffPart`. -/
theorem semiOffPart_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart A =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then A i j
        else 0 := by
  rfl

/-- Entry evaluation for `semiOffPart`. -/
@[simp, grind =]
theorem semiOffPart_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    semiOffPart A i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then A i j
      else 0 := by
  rfl

/-- Corner off-diagonal projection `A^{(o)}` retaining entries `(0, 2)` and `(2, 0)`. -/
def cornerPart (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then A i j else 0

/-- Unfolding equality for `cornerPart`. -/
theorem cornerPart_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart A =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then A i j else 0 := by
  rfl

/-- Entry evaluation for `cornerPart`. -/
@[simp, grind =]
theorem cornerPart_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    cornerPart A i j = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then A i j else 0 := by
  rfl

/-- Direct-sum decomposition `A = A^{(d)} + A^{(s)} + A^{(o)}`. -/
theorem diagPart_add_semiOffPart_add_cornerPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart A + semiOffPart A + cornerPart A = A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem diagPart_zero : diagPart 0 = 0 := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem diagPart_add (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart (A + B) = diagPart A + diagPart B := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem diagPart_neg (A : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart (-A) = -diagPart A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem diagPart_sub (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart (A - B) = diagPart A - diagPart B := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem diagPart_smul (c : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart (c • A) = c • diagPart A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem semiOffPart_zero : semiOffPart 0 = 0 := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem semiOffPart_add (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (A + B) = semiOffPart A + semiOffPart B := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem semiOffPart_neg (A : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (-A) = -semiOffPart A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem semiOffPart_sub (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (A - B) = semiOffPart A - semiOffPart B := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem semiOffPart_smul (c : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (c • A) = c • semiOffPart A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem cornerPart_zero : cornerPart 0 = 0 := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem cornerPart_add (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart (A + B) = cornerPart A + cornerPart B := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem cornerPart_neg (A : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart (-A) = -cornerPart A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem cornerPart_sub (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart (A - B) = cornerPart A - cornerPart B := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem cornerPart_smul (c : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart (c • A) = c • cornerPart A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem diagPart_diagPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart (diagPart A) = diagPart A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem semiOffPart_semiOffPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (semiOffPart A) = semiOffPart A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem cornerPart_cornerPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart (cornerPart A) = cornerPart A := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem diagPart_semiOffPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart (semiOffPart A) = 0 := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem diagPart_cornerPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart (cornerPart A) = 0 := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem semiOffPart_diagPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (diagPart A) = 0 := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem semiOffPart_cornerPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (cornerPart A) = 0 := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem cornerPart_diagPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart (diagPart A) = 0 := by
  apply fin3_matrix_ext <;> simp

@[simp]
theorem cornerPart_semiOffPart (A : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart (semiOffPart A) = 0 := by
  apply fin3_matrix_ext <;> simp

private lemma fin3_mul_apply (A B : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

/-- Commutation of the diagonal spectral generators `laxJ` and `laxJtilde`. -/
theorem laxJ_mul_laxJtilde : laxJ * laxJtilde = laxJtilde * laxJ := by
  apply fin3_matrix_ext <;> simp [fin3_mul_apply]

/-- Relation `J̃ = (2 / 3) I - J^2`. -/
theorem laxJtilde_eq : laxJtilde = (2 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - laxJ ^ 2 := by
  apply fin3_matrix_ext <;>
    simp [sq, fin3_mul_apply] <;> norm_num

/-- Quadratic identity `J̃^2 = (1 / 3) J̃ + (2 / 9) I`. -/
theorem laxJtilde_sq :
    laxJtilde ^ 2 =
      (1 / 3 : ℂ) • laxJtilde + (2 / 9 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  apply fin3_matrix_ext <;>
    simp [sq, fin3_mul_apply] <;> norm_num

/-- Involution property `𝒜^2 = 1`. -/
theorem flipMatrix_mul_self : flipMatrix * flipMatrix = 1 := by
  apply fin3_matrix_ext <;> simp [fin3_mul_apply]

/-- Involution property `ℬ^2 = 1` for `σ = ±1`. -/
theorem metricMatrix_mul_self {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    metricMatrix σ * metricMatrix σ = 1 := by
  rcases hσ with rfl | rfl <;>
    (apply fin3_matrix_ext <;> simp [fin3_mul_apply])

/-- `potentialMatrix` has vanishing diagonal projection. -/
@[simp]
theorem diagPart_potentialMatrix (u v w : ℂ) : diagPart (potentialMatrix u v w) = 0 := by
  apply fin3_matrix_ext <;> simp

/-- `potentialMatrix` is invariant under conjugation by `flipMatrix`. -/
@[simp]
theorem flipMatrix_mul_potentialMatrix_mul_flipMatrix (u v w : ℂ) :
    flipMatrix * potentialMatrix u v w * flipMatrix = potentialMatrix u v w := by
  apply fin3_matrix_ext <;> simp [fin3_mul_apply]

/-- Equivalence between off-diagonal `𝒜`-symmetry (`Q^{(d)} = 0` and `𝒜 Q 𝒜 = Q`) and the
three-parameter potential matrix form. -/
theorem diagPart_eq_zero_and_flipMatrix_conj_eq_iff (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart Q = 0 ∧ flipMatrix * Q * flipMatrix = Q ↔
      Q = potentialMatrix (Q 0 1) (-Complex.I * Q 0 2) (Q 1 0) := by
  constructor
  · rintro ⟨hd, hf⟩
    have h00 : Q 0 0 = 0 := by simpa using congr_fun (congr_fun hd 0) 0
    have h11 : Q 1 1 = 0 := by simpa using congr_fun (congr_fun hd 1) 1
    have h22 : Q 2 2 = 0 := by simpa using congr_fun (congr_fun hd 2) 2
    have h21 : Q 2 1 = Q 0 1 := by
      have := congr_fun (congr_fun hf 0) 1
      simpa [fin3_mul_apply] using this
    have h20 : Q 2 0 = Q 0 2 := by
      have := congr_fun (congr_fun hf 0) 2
      simpa [fin3_mul_apply] using this
    have h12 : Q 1 2 = Q 1 0 := by
      have := congr_fun (congr_fun hf 1) 0
      simpa [fin3_mul_apply] using this
    apply fin3_matrix_ext <;>
      simp [h00, h11, h22, h21, h20, h12] <;>
      ring_nf <;>
      simp [Complex.I_sq]
  · intro h
    rw [h]
    refine ⟨diagPart_potentialMatrix _ _ _, flipMatrix_mul_potentialMatrix_mul_flipMatrix _ _ _⟩

/-- Grading decomposition `Q = Q^{(s)} + Q^{(o)}` for `potentialMatrix`. -/
theorem potentialMatrix_eq_semiOffPart_add_cornerPart (u v w : ℂ) :
    potentialMatrix u v w =
      semiOffPart (potentialMatrix u v w) + cornerPart (potentialMatrix u v w) := by
  apply fin3_matrix_ext <;> simp

/-! ### Dressing splitting, zero-curvature representation, hierarchy, and $\mathcal{B}$-reduction -/

/-- If `Q = i [J, P]`, then the diagonal part `Q^{(d)}` vanishes. -/
theorem diagPart_eq_zero_of_eq_I_smul_comm {P Q : Matrix (Fin 3) (Fin 3) ℂ}
    (hQ : Q = Complex.I • (laxJ * P - P * laxJ)) :
    diagPart Q = 0 := by
  subst hQ
  apply fin3_matrix_ext <;> simp [fin3_mul_apply]

/-- If `Q = i [J, P]`, then `P^{(s)} = -i [J, Q^{(s)}]`. -/
theorem semiOffPart_eq_of_eq_I_smul_comm {P Q : Matrix (Fin 3) (Fin 3) ℂ}
    (hQ : Q = Complex.I • (laxJ * P - P * laxJ)) :
    semiOffPart P = -Complex.I • (laxJ * semiOffPart Q - semiOffPart Q * laxJ) := by
  subst hQ
  apply fin3_matrix_ext <;> simp [fin3_mul_apply] <;> ring_nf <;> simp [Complex.I_sq]

/-- If `Q = i [J, P]`, then `P^{(o)} = -(i / 4) [J, Q^{(o)}]`. -/
theorem cornerPart_eq_of_eq_I_smul_comm {P Q : Matrix (Fin 3) (Fin 3) ℂ}
    (hQ : Q = Complex.I • (laxJ * P - P * laxJ)) :
    cornerPart P = -(Complex.I / 4) • (laxJ * cornerPart Q - cornerPart Q * laxJ) := by
  subst hQ
  apply fin3_matrix_ext <;> simp [fin3_mul_apply] <;> ring_nf <;> simp [Complex.I_sq]

/-- If `Q = potentialMatrix u v w` and `Q = i [J, P]`, then
`(Q P)^{(d)} = i (u w - v^2 / 2) J`. -/
theorem diagPart_potentialMatrix_mul_of_eq_I_smul_comm {P Q : Matrix (Fin 3) (Fin 3) ℂ}
    {u v w : ℂ} (hQuvw : Q = potentialMatrix u v w)
    (hQ : Q = Complex.I • (laxJ * P - P * laxJ)) :
    diagPart (Q * P) = (Complex.I * (u * w - v ^ 2 / 2)) • laxJ := by
  have hp01 : P 0 1 = -Complex.I * u := by
    have h01 : u = Complex.I * P 0 1 := by
      simpa [fin3_mul_apply] using congr_fun (congr_fun (hQuvw.symm.trans hQ) 0) 1
    rw [h01]
    ring_nf
    simp [Complex.I_sq]
  have hp10 : P 1 0 = Complex.I * w := by
    have h10 : w = -(Complex.I * P 1 0) := by
      simpa [fin3_mul_apply] using congr_fun (congr_fun (hQuvw.symm.trans hQ) 1) 0
    rw [h10]
    ring_nf
    simp [Complex.I_sq]
  have hp12 : P 1 2 = -Complex.I * w := by
    have h12 : w = Complex.I * P 1 2 := by
      simpa [fin3_mul_apply] using congr_fun (congr_fun (hQuvw.symm.trans hQ) 1) 2
    rw [h12]
    ring_nf
    simp [Complex.I_sq]
  have hp21 : P 2 1 = Complex.I * u := by
    have h21 : u = -(Complex.I * P 2 1) := by
      simpa [fin3_mul_apply] using congr_fun (congr_fun (hQuvw.symm.trans hQ) 2) 1
    rw [h21]
    ring_nf
    simp [Complex.I_sq]
  have hp02 : P 0 2 = v / 2 := by
    have h02 : v = P 0 2 + P 0 2 := by
      simpa [fin3_mul_apply] using congr_fun (congr_fun (hQuvw.symm.trans hQ) 0) 2
    rw [h02]
    ring
  have hp20 : P 2 0 = -(v / 2) := by
    have h20 : v = -P 2 0 - P 2 0 := by
      simpa [fin3_mul_apply] using congr_fun (congr_fun (hQuvw.symm.trans hQ) 2) 0
    rw [h20]
    ring
  rw [hQuvw]
  apply fin3_matrix_ext <;> simp [fin3_mul_apply, hp01, hp10, hp12, hp21, hp02, hp20] <;> ring

/-- Every corner matrix `A^{(o)}` anticommutes with `laxJ`: `J A^{(o)} + A^{(o)} J = 0`. -/
@[simp]
theorem laxJ_mul_cornerPart_add_cornerPart_mul_laxJ (A : Matrix (Fin 3) (Fin 3) ℂ) :
    laxJ * cornerPart A + cornerPart A * laxJ = 0 := by
  apply fin3_matrix_ext <;> simp [fin3_mul_apply]

/-- Spatial Lax operator `L(k) = i k J + Q` associated with `ψ_x - i k [J, ψ] = Q ψ`. -/
def laxSpatialOp (k : ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I * k) • laxJ + Q

/-- Unfolding equality for `laxSpatialOp`. -/
theorem laxSpatialOp_def (k : ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    laxSpatialOp k Q = (Complex.I * k) • laxJ + Q := by
  rfl

/-- Zero-order term `M₀ = i Q^2 + i [J^2, Q_x^{(s)}] - i (2 u w - v^2) J^2` in the temporal
Lax operator. -/
def laxTemporalM0 (u v w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • (Q ^ 2) + Complex.I • (laxJ ^ 2 * semiOffPart Qx - semiOffPart Qx * laxJ ^ 2) -
    (Complex.I * (2 * u * w - v ^ 2)) • (laxJ ^ 2)

/-- Unfolding equality for `laxTemporalM0`. -/
theorem laxTemporalM0_def (u v w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    laxTemporalM0 u v w Q Qx =
      Complex.I • (Q ^ 2) +
        Complex.I • (laxJ ^ 2 * semiOffPart Qx - semiOffPart Qx * laxJ ^ 2) -
        (Complex.I * (2 * u * w - v ^ 2)) • (laxJ ^ 2) := by
  rfl

/-- Temporal Lax operator `M(k) = i k^2 J̃ - k (J Q + Q J) + M₀`. -/
def laxTemporalOp (k u v w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I * k ^ 2) • laxJtilde - k • (laxJ * Q + Q * laxJ) +
    laxTemporalM0 u v w Q Qx

/-- Unfolding equality for `laxTemporalOp`. -/
theorem laxTemporalOp_def (k u v w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    laxTemporalOp k u v w Q Qx =
      (Complex.I * k ^ 2) • laxJtilde - k • (laxJ * Q + Q * laxJ) +
        laxTemporalM0 u v w Q Qx := by
  rfl

/-- From the diagonal and semi-off-diagonal splitting relations on `Px`, the expression
`i Q^2 - (J Px + Px J)` equals `laxTemporalM0 u v w Q Qx` (the corner part `Px^{(o)}` drops out
identically because `laxJ * cornerPart Px + cornerPart Px * laxJ = 0`). -/
theorem temporalOp_const_eq_of_diagPart_semiOffPart
    {Px Q Qx : Matrix (Fin 3) (Fin 3) ℂ} {u v w : ℂ}
    (hdiag : diagPart Px = (Complex.I * (u * w - v ^ 2 / 2)) • laxJ)
    (hsemi : semiOffPart Px = -Complex.I • (laxJ * semiOffPart Qx - semiOffPart Qx * laxJ)) :
    Complex.I • (Q ^ 2) - (laxJ * Px + Px * laxJ) =
      Complex.I • (Q ^ 2) +
        Complex.I • (laxJ ^ 2 * semiOffPart Qx - semiOffPart Qx * laxJ ^ 2) -
        (Complex.I * (2 * u * w - v ^ 2)) • (laxJ ^ 2) := by
  have hsplit : Px = diagPart Px + semiOffPart Px + cornerPart Px :=
    (diagPart_add_semiOffPart_add_cornerPart Px).symm
  have hdiag_anti : laxJ * diagPart Px + diagPart Px * laxJ =
      (Complex.I * (2 * u * w - v ^ 2)) • (laxJ ^ 2) := by
    rw [hdiag]
    apply fin3_matrix_ext <;> simp [sq, fin3_mul_apply] <;> ring
  have hsemi_anti : laxJ * semiOffPart Px + semiOffPart Px * laxJ =
      -(Complex.I • (laxJ ^ 2 * semiOffPart Qx - semiOffPart Qx * laxJ ^ 2)) := by
    rw [hsemi]
    apply fin3_matrix_ext <;> simp [sq, fin3_mul_apply]
  have hanti : laxJ * Px + Px * laxJ =
      (Complex.I * (2 * u * w - v ^ 2)) • (laxJ ^ 2) -
        Complex.I • (laxJ ^ 2 * semiOffPart Qx - semiOffPart Qx * laxJ ^ 2) := by
    calc
      laxJ * Px + Px * laxJ
        = (laxJ * diagPart Px + diagPart Px * laxJ) +
            (laxJ * semiOffPart Px + semiOffPart Px * laxJ) +
            (laxJ * cornerPart Px + cornerPart Px * laxJ) := by
          conv_lhs => rw [hsplit]
          simp only [Matrix.mul_add, Matrix.add_mul]
          abel
      _ = (Complex.I * (2 * u * w - v ^ 2)) • (laxJ ^ 2) -
            Complex.I • (laxJ ^ 2 * semiOffPart Qx - semiOffPart Qx * laxJ ^ 2) := by
          rw [hdiag_anti, hsemi_anti, laxJ_mul_cornerPart_add_cornerPart_mul_laxJ,
            add_zero, ← sub_eq_add_neg]
  rw [hanti]
  abel

/-- Combined dressing derivation: from `Q = potentialMatrix u v w`, `Q = i [J, P]`,
`Qx = i [J, Px]`, and `Px^{(d)} = (Q P)^{(d)}`, one obtains the temporal zero-order operator
`laxTemporalM0 u v w Q Qx`. -/
theorem temporalOp_const_eq_of_dressing
    {P Px Q Qx : Matrix (Fin 3) (Fin 3) ℂ} {u v w : ℂ}
    (hQuvw : Q = potentialMatrix u v w)
    (hQP : Q = Complex.I • (laxJ * P - P * laxJ))
    (hQxP : Qx = Complex.I • (laxJ * Px - Px * laxJ))
    (hdiag : diagPart Px = diagPart (Q * P)) :
    Complex.I • (Q ^ 2) - (laxJ * Px + Px * laxJ) = laxTemporalM0 u v w Q Qx := by
  rw [laxTemporalM0_def]
  exact temporalOp_const_eq_of_diagPart_semiOffPart
    (hdiag.trans (diagPart_potentialMatrix_mul_of_eq_I_smul_comm hQuvw hQP))
    (semiOffPart_eq_of_eq_I_smul_comm hQxP)

/-- Pointwise spatial derivative expression `M_x(k)` of `laxTemporalOp`. -/
def laxTemporalOpDerivX (k u v w ux vx wx : ℂ)
    (Q Qx Qxx : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  -k • (laxJ * Qx + Qx * laxJ) + Complex.I • (Qx * Q + Q * Qx) +
    Complex.I • (laxJ ^ 2 * semiOffPart Qxx - semiOffPart Qxx * laxJ ^ 2) -
    (Complex.I * (2 * (ux * w + u * wx) - 2 * v * vx)) • (laxJ ^ 2)

/-- Unfolding equality for `laxTemporalOpDerivX`. -/
theorem laxTemporalOpDerivX_def (k u v w ux vx wx : ℂ)
    (Q Qx Qxx : Matrix (Fin 3) (Fin 3) ℂ) :
    laxTemporalOpDerivX k u v w ux vx wx Q Qx Qxx =
      -k • (laxJ * Qx + Qx * laxJ) + Complex.I • (Qx * Q + Q * Qx) +
        Complex.I • (laxJ ^ 2 * semiOffPart Qxx - semiOffPart Qxx * laxJ ^ 2) -
        (Complex.I * (2 * (ux * w + u * wx) - 2 * v * vx)) • (laxJ ^ 2) := by
  rfl

/-- For any spectral parameter `k : ℂ`, the zero-curvature residual
`Q_t - M_x(k) + [L(k), M(k)]` is independent of `k` and equals the potential matrix of the
three coupled LSW residuals. -/
theorem zeroCurvature_eq_potentialMatrix
    (k u v w ux vx wx uxx vxx wxx ut vt wt : ℂ) :
    let Q := potentialMatrix u v w
    let Qx := potentialMatrix ux vx wx
    let Qxx := potentialMatrix uxx vxx wxx
    let Qt := potentialMatrix ut vt wt
    Qt - laxTemporalOpDerivX k u v w ux vx wx Q Qx Qxx +
        (laxSpatialOp k Q * laxTemporalOp k u v w Q Qx -
          laxTemporalOp k u v w Q Qx * laxSpatialOp k Q) =
      potentialMatrix
        (ut - (Complex.I * uxx - u * vx - 2 * Complex.I * u ^ 2 * w + Complex.I * u * v ^ 2))
        (vt - 2 * (ux * w + u * wx))
        (wt - (-Complex.I * wxx - w * vx + 2 * Complex.I * u * w ^ 2 - Complex.I * w * v ^ 2)) := by
  dsimp only
  rw [laxTemporalOpDerivX_def, laxSpatialOp_def, laxTemporalOp_def, laxTemporalM0_def]
  apply fin3_matrix_ext <;>
    simp [sq, fin3_mul_apply] <;>
    ring_nf <;>
    simp [Complex.I_sq]

/-- Pointwise zero-curvature algebraic equivalence: the zero-curvature equation holds for all
`k : ℂ` if and only if the three scalar algebraic coupled LSW equations hold. -/
theorem zeroCurvature_iff_coupledLSW (u v w ux vx wx uxx vxx wxx ut vt wt : ℂ) :
    (let Q := potentialMatrix u v w
     let Qx := potentialMatrix ux vx wx
     let Qxx := potentialMatrix uxx vxx wxx
     let Qt := potentialMatrix ut vt wt
     ∀ k : ℂ,
       Qt - (-k • (laxJ * Qx + Qx * laxJ) + Complex.I • (Qx * Q + Q * Qx) +
         Complex.I • (laxJ ^ 2 * semiOffPart Qxx - semiOffPart Qxx * laxJ ^ 2) -
         (Complex.I * (2 * (ux * w + u * wx) - 2 * v * vx)) • (laxJ ^ 2)) +
         (laxSpatialOp k Q * laxTemporalOp k u v w Q Qx -
           laxTemporalOp k u v w Q Qx * laxSpatialOp k Q) = 0) ↔
      (ut = Complex.I * uxx - u * vx - 2 * Complex.I * u ^ 2 * w + Complex.I * u * v ^ 2 ∧
       wt = -Complex.I * wxx - w * vx + 2 * Complex.I * u * w ^ 2 - Complex.I * w * v ^ 2 ∧
       vt = 2 * (ux * w + u * wx)) := by
  have heq : ∀ k : ℂ,
      (potentialMatrix ut vt wt -
          (-k • (laxJ * potentialMatrix ux vx wx + potentialMatrix ux vx wx * laxJ) +
            Complex.I • (potentialMatrix ux vx wx * potentialMatrix u v w +
              potentialMatrix u v w * potentialMatrix ux vx wx) +
            Complex.I • (laxJ ^ 2 * semiOffPart (potentialMatrix uxx vxx wxx) -
              semiOffPart (potentialMatrix uxx vxx wxx) * laxJ ^ 2) -
            (Complex.I * (2 * (ux * w + u * wx) - 2 * v * vx)) • (laxJ ^ 2)) +
          (laxSpatialOp k (potentialMatrix u v w) *
              laxTemporalOp k u v w (potentialMatrix u v w) (potentialMatrix ux vx wx) -
            laxTemporalOp k u v w (potentialMatrix u v w) (potentialMatrix ux vx wx) *
              laxSpatialOp k (potentialMatrix u v w)) = 0) ↔
        (ut = Complex.I * uxx - u * vx - 2 * Complex.I * u ^ 2 * w + Complex.I * u * v ^ 2 ∧
         vt = 2 * (ux * w + u * wx) ∧
         wt = -Complex.I * wxx - w * vx + 2 * Complex.I * u * w ^ 2 - Complex.I * w * v ^ 2) := by
    intro k
    have hzc := zeroCurvature_eq_potentialMatrix k u v w ux vx wx uxx vxx wxx ut vt wt
    dsimp only at hzc
    rw [laxTemporalOpDerivX_def] at hzc
    rw [hzc, potentialMatrix_eq_zero_iff, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · intro h
    dsimp only at h
    obtain ⟨hu, hv, hw⟩ := (heq 0).1 (h 0)
    exact ⟨hu, hw, hv⟩
  · rintro ⟨hu, hw, hv⟩
    dsimp only
    intro k
    exact (heq k).2 ⟨hu, hv, hw⟩

/-- First asymptotic hierarchy coefficient `u₁ = -i [J, [J̃, Q]]`. -/
def hierarchyU1 (Q : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  -Complex.I • (laxJ * (laxJtilde * Q - Q * laxJtilde) - (laxJtilde * Q - Q * laxJtilde) * laxJ)

/-- Unfolding equality for `hierarchyU1`. -/
theorem hierarchyU1_def (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    hierarchyU1 Q =
      -Complex.I •
        (laxJ * (laxJtilde * Q - Q * laxJtilde) - (laxJtilde * Q - Q * laxJtilde) * laxJ) := by
  rfl

/-- Second asymptotic hierarchy coefficient `u₂ = u₂^{(d)} + u₂^{(s)} + u₂^{(o)}`. -/
def hierarchyU2 (u w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (3 * u * w) • laxJtilde +
    (-Complex.I • (laxJ * semiOffPart (hierarchyU1 Qx) - semiOffPart (hierarchyU1 Qx) * laxJ) +
      Complex.I •
        (laxJ * (cornerPart Q * semiOffPart (hierarchyU1 Q) -
            semiOffPart (hierarchyU1 Q) * cornerPart Q) -
          (cornerPart Q * semiOffPart (hierarchyU1 Q) -
            semiOffPart (hierarchyU1 Q) * cornerPart Q) * laxJ)) +
    (Complex.I / 4) •
      (laxJ * (semiOffPart Q * semiOffPart (hierarchyU1 Q) -
          semiOffPart (hierarchyU1 Q) * semiOffPart Q) -
        (semiOffPart Q * semiOffPart (hierarchyU1 Q) -
          semiOffPart (hierarchyU1 Q) * semiOffPart Q) * laxJ)

/-- Unfolding equality for `hierarchyU2`. -/
theorem hierarchyU2_def (u w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    hierarchyU2 u w Q Qx =
      (3 * u * w) • laxJtilde +
        (-Complex.I • (laxJ * semiOffPart (hierarchyU1 Qx) - semiOffPart (hierarchyU1 Qx) * laxJ) +
          Complex.I •
            (laxJ * (cornerPart Q * semiOffPart (hierarchyU1 Q) -
                semiOffPart (hierarchyU1 Q) * cornerPart Q) -
              (cornerPart Q * semiOffPart (hierarchyU1 Q) -
                semiOffPart (hierarchyU1 Q) * cornerPart Q) * laxJ)) +
        (Complex.I / 4) •
          (laxJ * (semiOffPart Q * semiOffPart (hierarchyU1 Q) -
              semiOffPart (hierarchyU1 Q) * semiOffPart Q) -
            (semiOffPart Q * semiOffPart (hierarchyU1 Q) -
              semiOffPart (hierarchyU1 Q) * semiOffPart Q) * laxJ) := by
  rfl

/-- Spatial derivative `u_{2,x}` of the second asymptotic hierarchy coefficient `u₂`. -/
def hierarchyU2DerivX (u w ux wx : ℂ) (Q Qx Qxx : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (3 * (ux * w + u * wx)) • laxJtilde +
    (-Complex.I •
        (laxJ * semiOffPart (hierarchyU1 Qxx) - semiOffPart (hierarchyU1 Qxx) * laxJ) +
      Complex.I •
        (laxJ * ((cornerPart Qx * semiOffPart (hierarchyU1 Q) -
              semiOffPart (hierarchyU1 Q) * cornerPart Qx) +
            (cornerPart Q * semiOffPart (hierarchyU1 Qx) -
              semiOffPart (hierarchyU1 Qx) * cornerPart Q)) -
          ((cornerPart Qx * semiOffPart (hierarchyU1 Q) -
              semiOffPart (hierarchyU1 Q) * cornerPart Qx) +
            (cornerPart Q * semiOffPart (hierarchyU1 Qx) -
              semiOffPart (hierarchyU1 Qx) * cornerPart Q)) * laxJ)) +
    (Complex.I / 4) •
      (laxJ * ((semiOffPart Qx * semiOffPart (hierarchyU1 Q) -
            semiOffPart (hierarchyU1 Q) * semiOffPart Qx) +
          (semiOffPart Q * semiOffPart (hierarchyU1 Qx) -
            semiOffPart (hierarchyU1 Qx) * semiOffPart Q)) -
        ((semiOffPart Qx * semiOffPart (hierarchyU1 Q) -
            semiOffPart (hierarchyU1 Q) * semiOffPart Qx) +
          (semiOffPart Q * semiOffPart (hierarchyU1 Qx) -
            semiOffPart (hierarchyU1 Qx) * semiOffPart Q)) * laxJ)

/-- Unfolding equality for `hierarchyU2DerivX`. -/
theorem hierarchyU2DerivX_def (u w ux wx : ℂ) (Q Qx Qxx : Matrix (Fin 3) (Fin 3) ℂ) :
    hierarchyU2DerivX u w ux wx Q Qx Qxx =
      (3 * (ux * w + u * wx)) • laxJtilde +
        (-Complex.I •
            (laxJ * semiOffPart (hierarchyU1 Qxx) - semiOffPart (hierarchyU1 Qxx) * laxJ) +
          Complex.I •
            (laxJ * ((cornerPart Qx * semiOffPart (hierarchyU1 Q) -
                  semiOffPart (hierarchyU1 Q) * cornerPart Qx) +
                (cornerPart Q * semiOffPart (hierarchyU1 Qx) -
                  semiOffPart (hierarchyU1 Qx) * cornerPart Q)) -
              ((cornerPart Qx * semiOffPart (hierarchyU1 Q) -
                  semiOffPart (hierarchyU1 Q) * cornerPart Qx) +
                (cornerPart Q * semiOffPart (hierarchyU1 Qx) -
                  semiOffPart (hierarchyU1 Qx) * cornerPart Q)) * laxJ)) +
        (Complex.I / 4) •
          (laxJ * ((semiOffPart Qx * semiOffPart (hierarchyU1 Q) -
                semiOffPart (hierarchyU1 Q) * semiOffPart Qx) +
              (semiOffPart Q * semiOffPart (hierarchyU1 Qx) -
                semiOffPart (hierarchyU1 Qx) * semiOffPart Q)) -
            ((semiOffPart Qx * semiOffPart (hierarchyU1 Q) -
                semiOffPart (hierarchyU1 Q) * semiOffPart Qx) +
              (semiOffPart Q * semiOffPart (hierarchyU1 Qx) -
                semiOffPart (hierarchyU1 Qx) * semiOffPart Q)) * laxJ) := by
  rfl

private lemma hierarchyU1_entry (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    hierarchyU1 Q =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then Complex.I * Q 0 1
        else if i = 1 ∧ j = 0 then Complex.I * Q 1 0
        else if i = 1 ∧ j = 2 then -Complex.I * Q 1 2
        else if i = 2 ∧ j = 1 then -Complex.I * Q 2 1
        else 0 := by
  rw [hierarchyU1_def]
  apply fin3_matrix_ext <;> simp [fin3_mul_apply] <;> ring

/-- `u₁^{(d)} = 0`. -/
@[simp]
theorem diagPart_hierarchyU1 (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart (hierarchyU1 Q) = 0 := by
  rw [hierarchyU1_entry]
  apply fin3_matrix_ext <;> simp

/-- `u₁^{(o)} = 0`. -/
@[simp]
theorem cornerPart_hierarchyU1 (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart (hierarchyU1 Q) = 0 := by
  rw [hierarchyU1_entry]
  apply fin3_matrix_ext <;> simp

/-- `u₁^{(s)} = u₁`. -/
@[simp]
theorem semiOffPart_hierarchyU1 (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (hierarchyU1 Q) = hierarchyU1 Q := by
  rw [hierarchyU1_entry]
  apply fin3_matrix_ext <;> simp

/-- First hierarchy equation `i [J, u₁] = [J̃, Q]`. -/
theorem I_smul_comm_laxJ_hierarchyU1 (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    Complex.I • (laxJ * hierarchyU1 Q - hierarchyU1 Q * laxJ) = laxJtilde * Q - Q * laxJtilde := by
  rw [hierarchyU1_entry]
  apply fin3_matrix_ext <;>
    simp [fin3_mul_apply] <;>
    ring_nf <;>
    simp [Complex.I_sq]

/-- Diagonal projection `u₂^{(d)} = 3 u w J̃`. -/
theorem diagPart_hierarchyU2 (u w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    diagPart (hierarchyU2 u w Q Qx) = (3 * u * w) • laxJtilde := by
  simp only [hierarchyU2_def, hierarchyU1_entry]
  apply fin3_matrix_ext <;> simp [fin3_mul_apply]

/-- Semi-off-diagonal projection `u₂^{(s)} = -i [J, u_{1,x}^{(s)}] + i [J, [Q^{(o)}, u₁^{(s)}]]`.
-/
theorem semiOffPart_hierarchyU2 (u w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (hierarchyU2 u w Q Qx) =
      -Complex.I • (laxJ * semiOffPart (hierarchyU1 Qx) - semiOffPart (hierarchyU1 Qx) * laxJ) +
        Complex.I •
          (laxJ * (cornerPart Q * semiOffPart (hierarchyU1 Q) -
              semiOffPart (hierarchyU1 Q) * cornerPart Q) -
            (cornerPart Q * semiOffPart (hierarchyU1 Q) -
              semiOffPart (hierarchyU1 Q) * cornerPart Q) * laxJ) := by
  simp only [hierarchyU2_def, hierarchyU1_entry]
  apply fin3_matrix_ext <;> simp [fin3_mul_apply]

/-- Corner off-diagonal projection `u₂^{(o)} = (i / 4) [J, [Q^{(s)}, u₁^{(s)}]]`. -/
theorem cornerPart_hierarchyU2 (u w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    cornerPart (hierarchyU2 u w Q Qx) =
      (Complex.I / 4) •
        (laxJ * (semiOffPart Q * semiOffPart (hierarchyU1 Q) -
            semiOffPart (hierarchyU1 Q) * semiOffPart Q) -
          (semiOffPart Q * semiOffPart (hierarchyU1 Q) -
            semiOffPart (hierarchyU1 Q) * semiOffPart Q) * laxJ) := by
  simp only [hierarchyU2_def, hierarchyU1_entry]
  apply fin3_matrix_ext <;> simp [fin3_mul_apply]

/-- Semi-off-diagonal projection of the second hierarchy equation:
`u_{1,x}^{(s)} - [Q^{(o)}, u₁^{(s)}] = i [J, u₂^{(s)}]`. -/
theorem semiOffPart_hierarchyU1_sub_comm_cornerPart
    (u w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart (hierarchyU1 Qx) -
        (cornerPart Q * semiOffPart (hierarchyU1 Q) -
          semiOffPart (hierarchyU1 Q) * cornerPart Q) =
      Complex.I • (laxJ * semiOffPart (hierarchyU2 u w Q Qx) -
        semiOffPart (hierarchyU2 u w Q Qx) * laxJ) := by
  simp only [semiOffPart_hierarchyU2, hierarchyU1_entry]
  apply fin3_matrix_ext <;> apply Complex.ext <;> simp [fin3_mul_apply] <;> ring

/-- Corner projection of the second hierarchy equation:
`[Q^{(s)}, u₁^{(s)}] = -i [J, u₂^{(o)}]`. -/
theorem comm_semiOffPart_hierarchyU1
    (u w : ℂ) (Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    semiOffPart Q * semiOffPart (hierarchyU1 Q) -
        semiOffPart (hierarchyU1 Q) * semiOffPart Q =
      -Complex.I • (laxJ * cornerPart (hierarchyU2 u w Q Qx) -
        cornerPart (hierarchyU2 u w Q Qx) * laxJ) := by
  simp only [cornerPart_hierarchyU2, hierarchyU1_entry]
  apply fin3_matrix_ext <;> apply Complex.ext <;> simp [fin3_mul_apply] <;> ring

/-- Full second hierarchy equation `u_{1,x} = i [J, u₂] + [Q, u₁]` when `diagPart Q = 0`. -/
theorem hierarchyU1_eq_I_smul_comm_laxJ_hierarchyU2_add_comm
    {Q : Matrix (Fin 3) (Fin 3) ℂ} (hdiag : diagPart Q = 0)
    (u w : ℂ) (Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    hierarchyU1 Qx =
      Complex.I • (laxJ * hierarchyU2 u w Q Qx - hierarchyU2 u w Q Qx * laxJ) +
        (Q * hierarchyU1 Q - hierarchyU1 Q * Q) := by
  have hQsplit : Q = semiOffPart Q + cornerPart Q := by
    have h := (diagPart_add_semiOffPart_add_cornerPart Q).symm
    rwa [hdiag, zero_add] at h
  conv_rhs => rw [hQsplit]
  simp only [hierarchyU2_def, hierarchyU1_entry]
  apply fin3_matrix_ext <;> apply Complex.ext <;> simp [fin3_mul_apply] <;> ring

/-- Identification `i u₂ = M₀` between the second hierarchy coefficient and the zero-order
temporal Lax operator. -/
theorem I_smul_hierarchyU2_eq_laxTemporalM0 (u v w ux vx wx : ℂ) :
    Complex.I • hierarchyU2 u w (potentialMatrix u v w) (potentialMatrix ux vx wx) =
      laxTemporalM0 u v w (potentialMatrix u v w) (potentialMatrix ux vx wx) := by
  simp only [hierarchyU2_def, hierarchyU1_entry, laxTemporalM0_def]
  apply fin3_matrix_ext <;>
    simp [sq, fin3_mul_apply] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Compatibility equation `i (u_{2,x} - [Q, u₂])` reproduces the right-hand side of the
coupled LSW system inside `potentialMatrix`. -/
theorem I_smul_hierarchyU2DerivX_sub_comm_eq_potentialMatrix
    (u v w ux vx wx uxx vxx wxx : ℂ) :
    let Q := potentialMatrix u v w
    let Qx := potentialMatrix ux vx wx
    let Qxx := potentialMatrix uxx vxx wxx
    let u2 := hierarchyU2 u w Q Qx
    let u2x := hierarchyU2DerivX u w ux wx Q Qx Qxx
    Complex.I • (u2x - (Q * u2 - u2 * Q)) =
      potentialMatrix
        (Complex.I * uxx - u * vx - 2 * Complex.I * u ^ 2 * w + Complex.I * u * v ^ 2)
        (2 * (ux * w + u * wx))
        (-Complex.I * wxx - w * vx + 2 * Complex.I * u * w ^ 2 - Complex.I * w * v ^ 2) := by
  dsimp only
  simp only [hierarchyU2DerivX_def, hierarchyU2_def, hierarchyU1_entry]
  apply fin3_matrix_ext <;>
    simp [fin3_mul_apply] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Hermitian $\mathcal{B}$-reduction: for `σ = ±1`, `Q† = -ℬ Q ℬ` holds for
`Q = potentialMatrix u v w` if and only if `w = σ * conj u` and `conj v = v`. -/
theorem potentialMatrix_conjTranspose_eq_neg_metricMatrix_conj_iff
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u v w : ℂ) :
    (potentialMatrix u v w).conjTranspose =
        -(metricMatrix σ * potentialMatrix u v w * metricMatrix σ) ↔
      w = (σ : ℂ) * starRingEnd ℂ u ∧ starRingEnd ℂ v = v := by
  have hσsq : (σ : ℂ) ^ 2 = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  constructor
  · intro h
    have h10 : starRingEnd ℂ u = (σ : ℂ) * w := by
      have h10' := congr_fun (congr_fun h 1) 0
      simpa [Matrix.conjTranspose_apply, fin3_mul_apply] using h10'
    have h02 : -Complex.I * starRingEnd ℂ v = -(Complex.I * v) := by
      have h02' := congr_fun (congr_fun h 0) 2
      simpa [Matrix.conjTranspose_apply, fin3_mul_apply, Complex.conj_I] using h02'
    constructor
    · calc
        w = (σ : ℂ) ^ 2 * w := by rw [hσsq, one_mul]
        _ = (σ : ℂ) * ((σ : ℂ) * w) := by ring
        _ = (σ : ℂ) * starRingEnd ℂ u := by rw [← h10]
    · have hv' : Complex.I * starRingEnd ℂ v = Complex.I * v := by
        calc
          Complex.I * starRingEnd ℂ v = -(-Complex.I * starRingEnd ℂ v) := by ring
          _ = -(-(Complex.I * v)) := by rw [h02]
          _ = Complex.I * v := by ring
      exact mul_left_cancel₀ Complex.I_ne_zero hv'
  · rintro ⟨hw, hv⟩
    apply fin3_matrix_ext <;>
      simp [Matrix.conjTranspose_apply, fin3_mul_apply, Complex.conj_I, hw, hv] <;>
      ring_nf <;>
      simp [hσsq]

end Papers.arxiv_1406_6749

end
