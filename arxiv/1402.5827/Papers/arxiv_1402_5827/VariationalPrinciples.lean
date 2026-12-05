module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Llibre, R. Ramírez, N. Sadovskaia, "A
   new approach to the vakonomic mechanics", arXiv:1402.5827 (v1),
   https://arxiv.org/abs/1402.5827. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_1402_5827.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Variational Principles and Transpositional Relations

First variation of the action with non-zero transpositional defect, the fundamental lemma of
the calculus of variations, Hamilton's principle, the d'Alembert--Lagrange principle with
Lagrange multipliers, admissible variations and transpositional relations, the holonomic
specialization, the Hamilton--Suslov principle, and the incompatibility of conditions
`(A)`, `(B)`, and `(C)` for nonholonomic constraints. All results are proved under standard
Lean axioms.

## Main declarations

- `actionVariation_eq_boundary_sub_integral`, `actionVariation_eq_neg_integral_with_defect`:
  first variation of the action with transpositional defect (Proposition 9, Eq. (28)),
  and bridges `hasDerivAt_lagrangianAction_eq_actionVariation`,
  `hasDerivAt_lagrangianAction_eq_boundary_sub_eulerLagrange` to `TauCeti.lagrangianAction`.
- `actionVariation_eq_neg_integral_eulerLagrange`, `hasDerivAt_lagrangianAction_fixedEndpoint`:
  zero-defect first variation (Corollary 10) and bridge to
  `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_lagrangianAction`.
- `lagrange_lemma_contDiff`, `lagrange_lemma`, `lagrange_lemma_vec_contDiff`,
  `lagrange_lemma_vec`: scalar and vector-valued fundamental lemma of the calculus of variations
  (Lemma 11).
- `hamiltonPrinciple_iff_eulerLagrange`, `isActionStationary_iff_eulerLagrange_Icc`,
  `isActionStationary_two_iff_actionVariation_eq_zero`: equivalence of Hamilton's principle with
  the Euler--Lagrange equations (Corollary 12) and bridge to
  `TauCeti.isActionStationary_iff_eulerLagrange`.
- `constraintVelocityJacobian`, `dAlembertLagrange_iff_multipliers_at`,
  `dAlembertLagrange_iff_lagrangeEquations_with_multipliers`,
  `exists_unique_continuousOn_multipliers_of_dAlembertLagrange`: equivalence of the
  d'Alembert--Lagrange principle with Lagrange multiplier equations (Proposition 13, Eq. (33)),
  including uniqueness and continuity of multipliers under full row rank.
- `admissibleVariation_transpositional_eq_eulerLagrange`,
  `sum_modifiedEulerLagrange_eq_zero_of_transpositionalRel`,
  `holonomic_admissible_iff_velPartial_defect_eq_zero`: admissible variation identity
  (Proposition 14, Eqs. (34) and (36)) and holonomic specialization (Corollary 15, Eq. (37)).
- `neg_sum_eulerLagrange_eq_hamiltonSuslov_sub_deriv`, `hamiltonSuslov_integral_eq`,
  `dAlembertLagrange_iff_hamiltonSuslov`: Hamilton--Suslov principle (Proposition 16, Eq. (2)) and
  equivalence with the d'Alembert--Lagrange principle.
- `incompatibility_ABC_at`, `eulerLagrange_eq_zero_of_forall_ABC`,
  `not_compatible_ABC_of_exists_eulerLagrange_ne_zero`: incompatibility of `(A)`, `(B)`, `(C)`
  for nonintegrable constraints.

## Source correspondence

- `main.tex` (`arXiv:1402.5827v1`), Section 3:
  - Section 3.1: Proposition 9, Corollary 10, Lemma 11, Corollary 12.
  - Section 3.2: d'Alembert--Lagrange principle, Proposition 13 (Eq. (33)).
  - Section 3.3: Proposition 14 (Eqs. (34) and (36)), Corollary 15 (Eq. (37)).
  - Section 3.5: Proposition 16 (Hamilton--Suslov principle, Eq. (2)).
  - Section 3.6: incompatibility of `(A)`, `(B)`, `(C)`.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Manifold Topology

namespace Papers.arxiv_1402_5827

variable {N M : ℕ}

/-! ### 1. First Variation with Transpositional Defect (Proposition `LL`) -/

private theorem hasDerivAt_coord {f : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (k : Fin N) : HasDerivAt (fun s ↦ f s k) (deriv f t k) t :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    hf.hasDerivAt

private theorem continuousAt_coord {f : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hf : ContinuousAt f t) (k : Fin N) : ContinuousAt (fun s ↦ f s k) t :=
  (EuclideanSpace.proj k).continuous.continuousAt.comp hf

private theorem eqOn_Icc_zero_of_eqOn_Ioo {f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hf : ContinuousOn f (Icc t₀ t₁)) (hopen : EqOn f 0 (Ioo t₀ t₁)) :
    ∀ t ∈ Icc t₀ t₁, f t = 0 := by
  intro t htIcc
  have : (𝓝[Ioo t₀ t₁] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo ht.ne])
  exact tendsto_nhds_unique ((hf t htIcc).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hopen hs).symm))

private theorem intervalIntegrable_eulerLagrange_pairing
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (hγ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t)))
    (hδx : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 1 δx t) :
    IntervalIntegrable (fun t ↦ ∑ k : Fin N, eulerLagrange L γ t k * δx t k) volume t₀ t₁ :=
  ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt <|
    tendsto_finsetSum Finset.univ fun k _ ↦ (continuousAt_eulerLagrange (hγ t ht) (hL t ht) k).mul
      (continuousAt_coord (hδx t ht).continuousAt k)

private theorem intervalIntegrable_velPartial_defect_pairing
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (hγ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t)))
    (hδx : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 1 δx t) (hδv : ContinuousOn δv (uIcc t₀ t₁)) :
    IntervalIntegrable
      (fun t ↦ ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k)
      volume t₀ t₁ :=
  ContinuousOn.intervalIntegrable fun t ht ↦ tendsto_finsetSum Finset.univ fun k _ ↦
    (contDiffAt_velPartial (hγ t ht) (hL t ht) k).continuousAt.continuousWithinAt.mul
      (((EuclideanSpace.proj k).continuous.continuousAt.comp_continuousWithinAt (hδv t ht)).sub
        (continuousAt_coord (((hδx t ht).derivWithin (m := 0) (by norm_num)).continuousAt)
          k).continuousWithinAt)

/-- Time derivative of the momentum pairing `∑ k, (∂L/∂v_k) δx_k` along a `C²` curve and
differentiable variation field `δx`. -/
theorem hasDerivAt_momentum_pairing
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) (hδx : DifferentiableAt ℝ δx t) :
    HasDerivAt (fun s ↦ ∑ k : Fin N, velPartial L s (γ s) (deriv γ s) k * δx s k)
      (∑ k : Fin N, (deriv (fun s ↦ velPartial L s (γ s) (deriv γ s) k) t * δx t k +
        velPartial L t (γ t) (deriv γ t) k * deriv δx t k)) t :=
  HasDerivAt.fun_sum fun k _ ↦
    ((contDiffAt_velPartial hγ hL k).differentiableAt one_ne_zero).hasDerivAt.mul
      (hasDerivAt_coord hδx k)

/-- Pointwise identity splitting `δL` into the total time derivative of the momentum pairing,
the Euler--Lagrange pairing, and the transpositional defect pairing. -/
theorem lagrangianVariation_eq_deriv_sub_eulerLagrange_add_defect
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) (hδx : DifferentiableAt ℝ δx t) :
    lagrangianVariation L γ δx δv t =
      deriv (fun s ↦ ∑ k : Fin N, velPartial L s (γ s) (deriv γ s) k * δx s k) t -
        ∑ k : Fin N, (eulerLagrange L γ t k * δx t k -
          velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k) := by
  rw [(hasDerivAt_momentum_pairing hγ hL hδx).deriv, lagrangianVariation_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eulerLagrange_def, transpositionalDefect_apply, PiLp.sub_apply]
  dsimp only
  ring

/-- General first variation formula for the action functional including endpoint boundary terms
and non-zero transpositional defect. -/
theorem actionVariation_eq_boundary_sub_integral
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (hγ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t)))
    (hδx : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 1 δx t) (hδv : ContinuousOn δv (uIcc t₀ t₁)) :
    actionVariation L γ δx δv t₀ t₁ =
      (∑ k : Fin N, velPartial L t₁ (γ t₁) (deriv γ t₁) k * δx t₁ k) -
        (∑ k : Fin N, velPartial L t₀ (γ t₀) (deriv γ t₀) k * δx t₀ k) -
        ∫ t in t₀..t₁, ∑ k : Fin N, (eulerLagrange L γ t k * δx t k -
          velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k) := by
  have hFTC : ∀ t ∈ uIcc t₀ t₁,
      HasDerivAt (fun s ↦ ∑ k : Fin N, velPartial L s (γ s) (deriv γ s) k * δx s k)
        (∑ k : Fin N, (deriv (fun s ↦ velPartial L s (γ s) (deriv γ s) k) t * δx t k +
          velPartial L t (γ t) (deriv γ t) k * deriv δx t k)) t := fun t ht ↦
    hasDerivAt_momentum_pairing (hγ t ht) (hL t ht) ((hδx t ht).differentiableAt one_ne_zero)
  have hint₁ : IntervalIntegrable (fun t ↦ ∑ k : Fin N,
      (deriv (fun s ↦ velPartial L s (γ s) (deriv γ s) k) t * δx t k +
        velPartial L t (γ t) (deriv γ t) k * deriv δx t k)) volume t₀ t₁ :=
    ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt <|
      tendsto_finsetSum Finset.univ fun k _ ↦
        (((contDiffAt_velPartial (hγ t ht) (hL t ht) k).derivWithin (m := 0)
            (by norm_num)).continuousAt.mul (continuousAt_coord (hδx t ht).continuousAt k)).add
          ((contDiffAt_velPartial (hγ t ht) (hL t ht) k).continuousAt.mul
            (continuousAt_coord (((hδx t ht).derivWithin (m := 0)
              (by norm_num)).continuousAt) k))
  have hint₂ : IntervalIntegrable (fun t ↦ ∑ k : Fin N,
      (eulerLagrange L γ t k * δx t k -
        velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k)) volume t₀ t₁ := by
    have heq : (fun t ↦ ∑ k : Fin N, (eulerLagrange L γ t k * δx t k -
        velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k)) =
        fun t ↦ (∑ k : Fin N, eulerLagrange L γ t k * δx t k) -
          ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k :=
      funext fun _ ↦ Finset.sum_sub_distrib _ _
    rw [heq]
    exact (intervalIntegrable_eulerLagrange_pairing hγ hL hδx).sub
      (intervalIntegrable_velPartial_defect_pairing hγ hL hδx hδv)
  rw [actionVariation_def, intervalIntegral.integral_congr (g := fun t ↦
      (∑ k : Fin N, (deriv (fun s ↦ velPartial L s (γ s) (deriv γ s) k) t * δx t k +
        velPartial L t (γ t) (deriv γ t) k * deriv δx t k)) -
      (∑ k : Fin N, (eulerLagrange L γ t k * δx t k -
        velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k)))
      fun t ht ↦ by
        rw [lagrangianVariation_eq_deriv_sub_eulerLagrange_add_defect (hγ t ht) (hL t ht)
          ((hδx t ht).differentiableAt one_ne_zero), (hFTC t ht).deriv],
    intervalIntegral.integral_sub hint₁ hint₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC hint₁]

/-- **Proposition `LL` (`\eqref{ttt}`).** First variation of the action functional for a virtual
variation with vanishing endpoints and general transpositional defect. -/
theorem actionVariation_eq_neg_integral_with_defect
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (hγ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t)))
    (hδx : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 1 δx t)
    (hδv : ContinuousOn δv (uIcc t₀ t₁)) (h0 : δx t₀ = 0) (h1 : δx t₁ = 0) :
    actionVariation L γ δx δv t₀ t₁ = - ∫ t in t₀..t₁, ∑ k : Fin N,
      (eulerLagrange L γ t k * δx t k -
        velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k) := by
  rw [actionVariation_eq_boundary_sub_integral hγ hL hδx hδv, h0, h1]; simp

/-- Bridge to `TauCeti.hasDerivAt_lagrangianAction`: for a `C²` two-parameter variation `Q` of `γ`,
the derivative of `TauCeti.lagrangianAction L (Q s) t₀ t₁` at `s = 0` equals the coordinate
`actionVariation` with `δv = deriv δx`. -/
theorem hasDerivAt_lagrangianAction_eq_actionVariation
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {Q : ℝ → ℝ → EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (hQ0 : Q 0 = γ) (hQ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 1 (uncurry L) (t, (γ t, deriv γ t))) :
    HasDerivAt (fun s ↦ TauCeti.lagrangianAction L (Q s) t₀ t₁)
      (actionVariation L γ (fun t ↦ deriv (fun s ↦ Q s t) 0)
        (deriv (fun t ↦ deriv (fun s ↦ Q s t) 0)) t₀ t₁) 0 := by
  refine (TauCeti.hasDerivAt_lagrangianAction hQ (by simpa only [hQ0] using hL)).congr_deriv ?_
  rw [actionVariation_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hLt : DifferentiableAt ℝ (L t) (γ t, deriv γ t) :=
    ((hL t ht).differentiableAt one_ne_zero).comp (γ t, deriv γ t)
      ((differentiableAt_const t).prodMk differentiableAt_id)
  rw [hQ0, TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hLt,
    fderiv_pos_eq_sum_posPartial, fderiv_vel_eq_sum_velPartial, ← Finset.sum_add_distrib,
    lagrangianVariation_def]

/-- Bridge to `TauCeti.hasDerivAt_lagrangianAction_of_contDiffAt_two`: coordinate boundary and
Euler--Lagrange formula for the derivative of `TauCeti.lagrangianAction` along a `C²` variation. -/
theorem hasDerivAt_lagrangianAction_eq_boundary_sub_eulerLagrange
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {Q : ℝ → ℝ → EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (hQ0 : Q 0 = γ) (hQ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) :
    HasDerivAt (fun s ↦ TauCeti.lagrangianAction L (Q s) t₀ t₁)
      ((∑ k : Fin N, velPartial L t₁ (γ t₁) (deriv γ t₁) k * deriv (fun s ↦ Q s t₁) 0 k) -
        (∑ k : Fin N, velPartial L t₀ (γ t₀) (deriv γ t₀) k * deriv (fun s ↦ Q s t₀) 0 k) -
        ∫ t in t₀..t₁, ∑ k : Fin N, eulerLagrange L γ t k * deriv (fun s ↦ Q s t) 0 k) 0 := by
  have hγ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 γ t := fun t ht ↦ by
    rw [← hQ0]; exact (hQ t ht).comp t (contDiff_prodMk_right (0 : ℝ)).contDiffAt
  refine (TauCeti.hasDerivAt_lagrangianAction_of_contDiffAt_two hQ
    (by simpa only [hQ0] using hL)).congr_deriv ?_
  simp only [hQ0, fderiv_vel_eq_sum_velPartial]
  have hint : ∫ t in t₀..t₁, (fderiv ℝ (fun y ↦ L t (y, deriv γ t)) (γ t) -
      deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (γ r, u)) (deriv γ r)) t)
        (deriv (fun s ↦ Q s t) 0) =
      - ∫ t in t₀..t₁, ∑ k : Fin N, eulerLagrange L γ t k * deriv (fun s ↦ Q s t) 0 k := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hp := (TauCeti.contDiffAt_momentum (hγ t ht) (hL t ht)).differentiableAt one_ne_zero
    rw [sub_apply, fderiv_pos_eq_sum_posPartial,
      clm_apply_eq_sum_single (deriv (fun r ↦ fderiv ℝ (fun u ↦ L r (γ r, u)) (deriv γ r)) t),
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := hp.hasDerivAt.clm_apply (hasDerivAt_const t (EuclideanSpace.single k (1 : ℝ)))
    rw [map_zero, add_zero] at hk
    rw [← hk.deriv, eulerLagrange_def]
    simp only [velPartial_apply]
    ring
  rw [hint]; ring

/-! ### 2. Corollary `ll`, Lemma `Lagrange`, and Corollary `Lag` -/

/-- **Corollary `ll`.** When the transpositional defect vanishes along `[t₀, t₁]`, the first
variation of the action reduces to `- ∫_{t₀}^{t₁} ∑_k E_k L · δx_k dt`. -/
theorem actionVariation_eq_neg_integral_eulerLagrange
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (hγ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t)))
    (hδx : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 1 δx t)
    (hδv : ContinuousOn δv (uIcc t₀ t₁)) (h0 : δx t₀ = 0) (h1 : δx t₁ = 0)
    (hdef : ∀ t ∈ uIcc t₀ t₁, transpositionalDefect δx δv t = 0) :
    actionVariation L γ δx δv t₀ t₁ =
      - ∫ t in t₀..t₁, ∑ k : Fin N, eulerLagrange L γ t k * δx t k := by
  rw [actionVariation_eq_neg_integral_with_defect hγ hL hδx hδv h0 h1]
  congr 1
  exact intervalIntegral.integral_congr fun t ht ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [hdef t ht]; simp

/-- Bridge to `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_lagrangianAction`: for a `C²`
fixed-endpoint variation `Q` of `γ`, the derivative of `TauCeti.lagrangianAction` at `s = 0`
equals `- ∫_{t₀}^{t₁} ∑_k E_k L · δx_k dt`. -/
theorem hasDerivAt_lagrangianAction_fixedEndpoint
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {Q : ℝ → ℝ → EuclideanSpace ℝ (Fin N)} {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (hQ0 : Q 0 = γ)
    (hQ : TauCeti.Manifold.IsFixedEndpointVariation 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 2 Q t₀ t₁)
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) :
    HasDerivAt (fun s ↦ TauCeti.lagrangianAction L (Q s) t₀ t₁)
      (- ∫ t in t₀..t₁, ∑ k : Fin N, eulerLagrange L γ t k * deriv (fun s ↦ Q s t) 0 k) 0 := by
  have hQ' : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry Q) (0, t) := fun t ht ↦
    contMDiffAt_iff_contDiffAt.mp (hQ.contMDiffAt t ht)
  refine (hasDerivAt_lagrangianAction_eq_boundary_sub_eulerLagrange hQ0 hQ' hL).congr_deriv ?_
  have ha : (fun s ↦ Q s t₀) =ᶠ[𝓝 0] fun _ ↦ Q 0 t₀ := hQ.eventually_apply_left
  have hb : (fun s ↦ Q s t₁) =ᶠ[𝓝 0] fun _ ↦ Q 0 t₁ := hQ.eventually_apply_right
  simp [ha.deriv_eq, hb.deriv_eq]

/-- **Fundamental lemma of the calculus of variations (`C²` test functions).** If `f` is
continuous on `[t₀, t₁]` with `t₀ < t₁` and `∫_{t₀}^{t₁} f(t) ζ(t) dt = 0` for every `C²`
function `ζ` vanishing at `t₀` and `t₁`, then `f = 0` on `[t₀, t₁]`. -/
theorem lagrange_lemma_contDiff {f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hf : ContinuousOn f (Icc t₀ t₁))
    (h : ∀ ζ : ℝ → ℝ, ContDiff ℝ 2 ζ → ζ t₀ = 0 → ζ t₁ = 0 → ∫ t in t₀..t₁, f t * ζ t = 0) :
    ∀ t ∈ Icc t₀ t₁, f t = 0 := by
  have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo t₀ t₁ →
      ∫ x, ψ x • f x = 0 := by
    intro ψ hψ _ hψU
    have hψ0 : ∀ x ∉ Ioo t₀ t₁, ψ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hψU hmem)
    have hint := h ψ (hψ.of_le (by simp)) (hψ0 t₀ (by simp)) (hψ0 t₁ (by simp))
    rw [intervalIntegral.integral_of_le ht.le] at hint
    have hset : ∫ x in Ioc t₀ t₁, ψ x • f x = 0 := by simpa only [smul_eq_mul, mul_comm] using hint
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_, hset]
    rw [hψ0 x fun hmem ↦ hx (Ioo_subset_Ioc_self hmem), zero_smul]
  have hf_open : ContinuousOn f (Ioo t₀ t₁) := hf.mono Ioo_subset_Icc_self
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf_open.locallyIntegrableOn measurableSet_Ioo) htest
  exact eqOn_Icc_zero_of_eqOn_Ioo ht hf <|
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr hae)
      isOpen_Ioo hf_open continuousOn_const

/-- **Lemma `Lagrange`.** Fundamental lemma of the calculus of variations for continuous test
functions vanishing at the endpoints of `[t₀, t₁]` (`t₀ < t₁`). -/
theorem lagrange_lemma {f : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hf : ContinuousOn f (Icc t₀ t₁))
    (h : ∀ ζ : ℝ → ℝ, ContinuousOn ζ (Icc t₀ t₁) → ζ t₀ = 0 → ζ t₁ = 0 →
      ∫ t in t₀..t₁, f t * ζ t = 0) :
    ∀ t ∈ Icc t₀ t₁, f t = 0 :=
  lagrange_lemma_contDiff ht hf fun ζ hζ h0 h1 ↦ h ζ hζ.continuous.continuousOn h0 h1

/-- Vector-valued fundamental lemma of the calculus of variations on `EuclideanSpace ℝ (Fin N)`
for `C²` zero-endpoint test variations. -/
theorem lagrange_lemma_vec_contDiff {f : ℝ → Fin N → ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hf : ∀ k : Fin N, ContinuousOn (fun t ↦ f t k) (Icc t₀ t₁))
    (h : ∀ ζ : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ 2 ζ → ζ t₀ = 0 → ζ t₁ = 0 →
      ∫ t in t₀..t₁, ∑ k : Fin N, f t k * ζ t k = 0) :
    ∀ t ∈ Icc t₀ t₁, ∀ k : Fin N, f t k = 0 := by
  intro t htIcc k
  refine lagrange_lemma_contDiff ht (hf k) (fun φ hφ h0 h1 ↦ ?_) t htIcc
  let ζ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ φ s • EuclideanSpace.single k (1 : ℝ)
  have hint := h ζ (hφ.smul contDiff_const) (by simp [ζ, h0]) (by simp [ζ, h1])
  have hEq : (fun s ↦ ∑ j : Fin N, f s j * ζ s j) = fun s ↦ f s k * φ s := by
    funext s; simp [ζ, PiLp.smul_apply, EuclideanSpace.single]
  rwa [hEq] at hint

/-- Vector-valued fundamental lemma of the calculus of variations on `EuclideanSpace ℝ (Fin N)`
for continuous zero-endpoint test variations. -/
theorem lagrange_lemma_vec {f : ℝ → Fin N → ℝ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hf : ∀ k : Fin N, ContinuousOn (fun t ↦ f t k) (Icc t₀ t₁))
    (h : ∀ ζ : ℝ → EuclideanSpace ℝ (Fin N), ContinuousOn ζ (Icc t₀ t₁) → ζ t₀ = 0 → ζ t₁ = 0 →
      ∫ t in t₀..t₁, ∑ k : Fin N, f t k * ζ t k = 0) :
    ∀ t ∈ Icc t₀ t₁, ∀ k : Fin N, f t k = 0 :=
  lagrange_lemma_vec_contDiff ht hf fun ζ hζ h0 h1 ↦ h ζ hζ.continuous.continuousOn h0 h1

/-- **Corollary `Lag` (`\eqref{Lag}`).** Hamilton's variational principle for `C²` zero-endpoint
variations with `δv = d(δx)/dt` is equivalent to the Euler--Lagrange equations on `[t₀, t₁]`. -/
theorem hamiltonPrinciple_iff_eulerLagrange
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hγ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) :
    (∀ δx : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ 2 δx → δx t₀ = 0 → δx t₁ = 0 →
      actionVariation L γ δx (deriv δx) t₀ t₁ = 0) ↔
      ∀ t ∈ Icc t₀ t₁, ∀ ν : Fin N, eulerLagrange L γ t ν = 0 := by
  have hu : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le ht.le
  refine ⟨fun hstat ↦ lagrange_lemma_vec_contDiff ht
    (fun ν t htIcc ↦ (continuousAt_eulerLagrange (hγ t htIcc) (hL t htIcc) ν).continuousWithinAt)
    fun δx hδx h0 h1 ↦ ?_, fun hEL δx hδx h0 h1 ↦ ?_⟩
  · have hvar := hstat δx hδx h0 h1
    rw [actionVariation_eq_neg_integral_eulerLagrange (γ := γ) (L := L)
      (by rwa [hu]) (by rwa [hu]) (fun t _ ↦ (hδx.of_le one_le_two).contDiffAt)
      (hδx.continuous_deriv one_le_two).continuousOn h0 h1
      (fun t _ ↦ by simp [transpositionalDefect_apply]), neg_eq_zero] at hvar
    exact hvar
  · rw [actionVariation_eq_neg_integral_eulerLagrange (γ := γ) (L := L)
      (by rwa [hu]) (by rwa [hu]) (fun t _ ↦ (hδx.of_le one_le_two).contDiffAt)
      (hδx.continuous_deriv one_le_two).continuousOn h0 h1
      (fun t _ ↦ by simp [transpositionalDefect_apply]),
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t htI ↦
        Finset.sum_eq_zero fun k _ ↦ by rw [hEL t (hu ▸ htI) k, zero_mul],
      intervalIntegral.integral_zero, neg_zero]

/-- Bridge to `TauCeti.isActionStationary_iff_eulerLagrange`: stationarity in `TauCeti` on
`[t₀, t₁]` (`t₀ < t₁`) is equivalent to the coordinate Euler--Lagrange equations on `[t₀, t₁]`. -/
theorem isActionStationary_iff_eulerLagrange_Icc
    {n : WithTop ℕ∞} {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) (hn : 2 ≤ n) (hn' : n ≤ ∞)
    (hγ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ n γ t)
    (hL : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) :
    TauCeti.IsActionStationary n L γ t₀ t₁ ↔
      ∀ t ∈ Icc t₀ t₁, ∀ ν : Fin N, eulerLagrange L γ t ν = 0 := by
  have hu : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le ht.le
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' (by rwa [hu]) (by rwa [hu]),
    uIoo_of_le ht.le]
  refine ⟨fun h t htIcc ν ↦ eqOn_Icc_zero_of_eqOn_Ioo ht
    (fun s hs ↦ (continuousAt_eulerLagrange ((hγ s hs).of_le hn) (hL s hs) ν).continuousWithinAt)
    (fun s hs ↦ (hasDerivAt_fderiv_vel_iff_eulerLagrange_eq_zero
      ((hγ s (Ioo_subset_Icc_self hs)).of_le hn) (hL s (Ioo_subset_Icc_self hs))).mp (h s hs) ν)
    t htIcc, fun h t htIoo ↦ ?_⟩
  have htIcc := Ioo_subset_Icc_self htIoo
  exact (hasDerivAt_fderiv_vel_iff_eulerLagrange_eq_zero ((hγ t htIcc).of_le hn)
    (hL t htIcc)).mpr (h t htIcc)

/-- Equivalence between `TauCeti.IsActionStationary 2` and vanishing of `actionVariation` for all
`C²` zero-endpoint variations. -/
theorem isActionStationary_two_iff_actionVariation_eq_zero
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hγ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) :
    TauCeti.IsActionStationary 2 L γ t₀ t₁ ↔
      ∀ δx : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ 2 δx → δx t₀ = 0 → δx t₁ = 0 →
        actionVariation L γ δx (deriv δx) t₀ t₁ = 0 := by
  rw [isActionStationary_iff_eulerLagrange_Icc ht le_rfl (by simp) hγ hL,
    hamiltonPrinciple_iff_eulerLagrange ht hγ hL]

/-! ### 3. D'Alembert--Lagrange Principle and Lagrange Multipliers (Proposition `35`) -/

/-- The `M × N` constraint velocity Jacobian `(W_c)_{α j} = ∂L_α/∂v_j` of `M` constraints. -/
noncomputable def constraintVelocityJacobian
    (Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun α j ↦ velPartial (Lc α) t x v j

/-- Definitional formula for `constraintVelocityJacobian`. -/
theorem constraintVelocityJacobian_def
    (Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) :
    constraintVelocityJacobian Lc t x v =
      Matrix.of fun α j ↦ velPartial (Lc α) t x v j := by
  rfl

/-- Entrywise evaluation of `constraintVelocityJacobian`. -/
@[simp, grind =]
theorem constraintVelocityJacobian_apply
    (Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (α : Fin M) (j : Fin N) :
    constraintVelocityJacobian Lc t x v α j = velPartial (Lc α) t x v j := by
  rfl

/-- Pointwise finite-dimensional orthogonality duality: a linear functional vanishes on the kernel
of `W : Matrix (Fin M) (Fin N) ℝ` if and only if it is a linear combination of the rows of `W`. -/
theorem forall_orth_iff_exists_linearComb (W : Matrix (Fin M) (Fin N) ℝ) (e : Fin N → ℝ) :
    (∀ w : EuclideanSpace ℝ (Fin N),
      (∀ α : Fin M, ∑ k : Fin N, W α k * w k = 0) → ∑ j : Fin N, e j * w j = 0) ↔
      ∃ μ : Fin M → ℝ, ∀ j : Fin N, e j = ∑ α : Fin M, μ α * W α j := by
  let r : Fin M → EuclideanSpace ℝ (Fin N) := fun α ↦ WithLp.toLp 2 (fun k ↦ W α k)
  let eVec : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 e
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range r)
  have hinner_r : ∀ (α : Fin M) (w : EuclideanSpace ℝ (Fin N)),
      ⟪r α, w⟫_ℝ = ∑ k : Fin N, W α k * w k := fun α w ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [r, mul_comm]
  have hinner_e : ∀ w : EuclideanSpace ℝ (Fin N), ⟪w, eVec⟫_ℝ = ∑ j : Fin N, e j * w j :=
    fun w ↦ by rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [eVec]
  have hmem_orth : ∀ w : EuclideanSpace ℝ (Fin N),
      w ∈ Sᗮ ↔ ∀ α : Fin M, ∑ k : Fin N, W α k * w k = 0 := fun w ↦ by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun hw α ↦ by rw [← hinner_r]; exact hw (r α) (Submodule.subset_span ⟨α, rfl⟩),
      fun hw u hu ↦ Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu⟩
    rintro _ ⟨α, rfl⟩; rw [hinner_r]; exact hw α
  have hS_iff : eVec ∈ S ↔ ∃ μ : Fin M → ℝ, ∀ j : Fin N, e j = ∑ α : Fin M, μ α * W α j := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ, fun j ↦ ?_⟩, fun ⟨μ, hμ⟩ ↦ ⟨μ, ?_⟩⟩
    · have hj := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v j) hμ.symm
      simpa [eVec, r, Finset.sum_apply, PiLp.smul_apply] using hj
    · ext j; simpa [eVec, r, Finset.sum_apply, PiLp.smul_apply] using (hμ j).symm
  rw [← hS_iff, ← Submodule.orthogonal_orthogonal S]
  simp only [Submodule.mem_orthogonal, hmem_orth, hinner_e]

/-- **Proposition `35` (pointwise).** At any time `t`, the d'Alembert--Lagrange condition holds
for all Chetaev virtual displacements if and only if `E_j L₀` is a linear combination of the
constraint velocity gradients `∂L_α/∂v_j` with multipliers `μ_α`. -/
theorem dAlembertLagrange_iff_multipliers_at
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    (∀ w : EuclideanSpace ℝ (Fin N),
      ChetaevCondition Lc t (γ t) (deriv γ t) w →
        ∑ j : Fin N, eulerLagrange L₀ γ t j * w j = 0) ↔
      ∃ μ : Fin M → ℝ, ∀ j : Fin N,
        eulerLagrange L₀ γ t j = ∑ α : Fin M, μ α * velPartial (Lc α) t (γ t) (deriv γ t) j := by
  simpa only [chetaevCondition_iff, constraintVelocityJacobian_apply, eulerLagrangeVec_apply] using
    forall_orth_iff_exists_linearComb (constraintVelocityJacobian Lc t (γ t) (deriv γ t))
      (eulerLagrangeVec L₀ γ t)

/-- **Proposition `35` (curve version).** An admissible curve `γ` satisfies the
d'Alembert--Lagrange principle on `s` if and only if it satisfies the Lagrange equations with
multipliers `\eqref{35}` on `s`. -/
theorem dAlembertLagrange_iff_lagrangeEquations_with_multipliers
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin N)) (s : Set ℝ) :
    ((∀ t ∈ s, ∀ α : Fin M, Lc α t (γ t, deriv γ t) = 0) ∧
      (∀ t ∈ s, ∀ w : EuclideanSpace ℝ (Fin N),
        ChetaevCondition Lc t (γ t) (deriv γ t) w →
          ∑ j : Fin N, eulerLagrange L₀ γ t j * w j = 0)) ↔
      ∃ μ : ℝ → Fin M → ℝ,
        (∀ t ∈ s, ∀ j : Fin N,
          eulerLagrange L₀ γ t j =
            ∑ α : Fin M, μ t α * velPartial (Lc α) t (γ t) (deriv γ t) j) ∧
        (∀ t ∈ s, ∀ α : Fin M, Lc α t (γ t, deriv γ t) = 0) := by
  constructor
  · rintro ⟨hadm, hdAL⟩
    have hex : ∀ t : ℝ, ∃ μ : Fin M → ℝ, t ∈ s → ∀ j : Fin N,
        eulerLagrange L₀ γ t j =
          ∑ α : Fin M, μ α * velPartial (Lc α) t (γ t) (deriv γ t) j := fun t ↦ by
      by_cases ht : t ∈ s
      · obtain ⟨μ, hμ⟩ := (dAlembertLagrange_iff_multipliers_at L₀ Lc γ t).mp (hdAL t ht)
        exact ⟨μ, fun _ ↦ hμ⟩
      · exact ⟨0, fun h ↦ absurd h ht⟩
    choose μ hμ using hex
    exact ⟨μ, fun t ht ↦ hμ t ht, hadm⟩
  · rintro ⟨μ, heq, hadm⟩
    exact ⟨hadm, fun t ht ↦ (dAlembertLagrange_iff_multipliers_at L₀ Lc γ t).mpr ⟨μ t, heq t ht⟩⟩

/-- If an `M × N` real matrix `W` has full row rank `M`, then its Gram matrix `W * Wᵀ` is
nonsingular (`det (W * Wᵀ) ≠ 0`). -/
theorem det_mul_transpose_ne_zero_of_rank_eq
    {W : Matrix (Fin M) (Fin N) ℝ} (hrank : W.rank = M) : (W * Wᵀ).det ≠ 0 := by
  have hGrank : (W * Wᵀ).rank = Fintype.card (Fin M) := by
    rw [Matrix.rank_self_mul_transpose, hrank, Fintype.card_fin]
  have hinj : Function.Injective (W * Wᵀ).mulVecLin :=
    LinearMap.injective_iff_surjective.mpr (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hGrank)
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (hinj (by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hv, Matrix.mulVec_zero]))

/-- **Proposition `35` (uniqueness and continuity under full row rank).** Along a `C²` curve `γ`
where `L₀`, `L_α` are `C²` and the constraint velocity Jacobian `W_c` has full row rank `M`, the
d'Alembert--Lagrange principle yields unique Lagrange multipliers `μ : ℝ → Fin M → ℝ` that are
continuous on `s`. -/
theorem exists_unique_continuousOn_multipliers_of_dAlembertLagrange
    {L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ}
    (hγ : ∀ t ∈ s, ContDiffAt ℝ 2 γ t)
    (hL₀ : ∀ t ∈ s, ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hLc : ∀ α : Fin M, ∀ t ∈ s, ContDiffAt ℝ 2 (uncurry (Lc α)) (t, (γ t, deriv γ t)))
    (hrank : ∀ t ∈ s, (constraintVelocityJacobian Lc t (γ t) (deriv γ t)).rank = M)
    (hdAL : ∀ t ∈ s, ∀ w : EuclideanSpace ℝ (Fin N),
      ChetaevCondition Lc t (γ t) (deriv γ t) w →
        ∑ j : Fin N, eulerLagrange L₀ γ t j * w j = 0) :
    ∃ μ : ℝ → Fin M → ℝ,
      (∀ α : Fin M, ContinuousOn (fun t ↦ μ t α) s) ∧
      (∀ t ∈ s, ∀ j : Fin N,
        eulerLagrange L₀ γ t j =
          ∑ α : Fin M, μ t α * velPartial (Lc α) t (γ t) (deriv γ t) j) ∧
      ∀ μ' : ℝ → Fin M → ℝ,
        (∀ t ∈ s, ∀ j : Fin N,
          eulerLagrange L₀ γ t j =
            ∑ α : Fin M, μ' t α * velPartial (Lc α) t (γ t) (deriv γ t) j) →
        ∀ t ∈ s, μ' t = μ t := by
  let W : ℝ → Matrix (Fin M) (Fin N) ℝ :=
    fun t ↦ constraintVelocityJacobian Lc t (γ t) (deriv γ t)
  let G : ℝ → Matrix (Fin M) (Fin M) ℝ := fun t ↦ W t * (W t)ᵀ
  let μ : ℝ → Fin M → ℝ := fun t ↦ (G t)⁻¹ *ᵥ (W t *ᵥ eulerLagrangeVec L₀ γ t)
  have huniq : ∀ {t : ℝ} (ht : t ∈ s) (ν : Fin M → ℝ),
      (∀ j : Fin N, eulerLagrange L₀ γ t j =
        ∑ α : Fin M, ν α * velPartial (Lc α) t (γ t) (deriv γ t) j) → ν = μ t := by
    intro t ht ν hν
    have he : eulerLagrangeVec L₀ γ t = (W t)ᵀ *ᵥ ν := by
      ext j; simpa [W, Matrix.mulVec, dotProduct, mul_comm] using hν j
    have hdet : IsUnit (G t).det :=
      isUnit_iff_ne_zero.mpr (det_mul_transpose_ne_zero_of_rank_eq (hrank t ht))
    calc ν = (1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ ν := by simp
      _ = ((G t)⁻¹ * G t) *ᵥ ν := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (G t)⁻¹ *ᵥ (W t *ᵥ ((W t)ᵀ *ᵥ ν)) := by simp [G, Matrix.mulVec_mulVec]
      _ = μ t := by rw [← he]
  refine ⟨μ, ?_, fun t ht ↦ ?_, fun μ' hμ' t ht ↦ huniq ht (μ' t) (hμ' t ht)⟩
  · intro α t ht
    have hW : ContinuousAt W t := continuousAt_pi.mpr fun β ↦ continuousAt_pi.mpr fun j ↦
      (contDiffAt_velPartial (hγ t ht) (hLc β t ht) j).continuousAt
    have hG : ContinuousAt G t := continuousAt_pi.mpr fun β ↦ continuousAt_pi.mpr fun γ' ↦
      tendsto_finsetSum Finset.univ fun j _ ↦
        (contDiffAt_velPartial (hγ t ht) (hLc β t ht) j).continuousAt.mul
          (contDiffAt_velPartial (hγ t ht) (hLc γ' t ht) j).continuousAt
    have hinv : ContinuousAt (fun r ↦ (G r)⁻¹) t :=
      (continuousAt_matrix_inv (G t) (by
        simpa only [Ring.inverse_eq_inv'] using
          continuousAt_inv₀ (det_mul_transpose_ne_zero_of_rank_eq (hrank t ht)))).comp hG
    have he : ContinuousAt (fun r ↦ eulerLagrangeVec L₀ γ r) t :=
      continuousAt_pi.mpr fun j ↦ continuousAt_eulerLagrange (hγ t ht) (hL₀ t ht) j
    have hWe : ContinuousAt (fun r ↦ W r *ᵥ eulerLagrangeVec L₀ γ r) t :=
      continuousAt_pi.mpr fun β ↦ tendsto_finsetSum Finset.univ fun j _ ↦
        (continuousAt_pi.mp (continuousAt_pi.mp hW β) j).mul (continuousAt_pi.mp he j)
    exact ContinuousAt.continuousWithinAt <| tendsto_finsetSum Finset.univ fun β _ ↦
      (continuousAt_pi.mp (continuousAt_pi.mp hinv α) β).mul (continuousAt_pi.mp hWe β)
  · obtain ⟨ν, hν⟩ := (dAlembertLagrange_iff_multipliers_at L₀ Lc γ t).mp (hdAL t ht)
    rwa [← huniq ht ν hν]

/-! ### 4. Admissible Variations, Proposition `QP`, and Corollary `main11` -/

/-- First-order admissibility: if a one-parameter family `(x*, v*)` stays on the constraint
surface `L(t, x*(ε, t), v*(ε, t)) = 0` near `ε = 0`, then `δL(t) = 0`. -/
theorem lagrangianVariation_eq_zero_of_admissible_variation
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)}
    {xstar vstar : ℝ → ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hx0 : xstar 0 t = γ t) (hv0 : vstar 0 t = deriv γ t)
    (hx : HasDerivAt (fun ε ↦ xstar ε t) (δx t) 0)
    (hv : HasDerivAt (fun ε ↦ vstar ε t) (δv t) 0)
    (hL : DifferentiableAt ℝ (L t) (γ t, deriv γ t))
    (hadm : ∀ᶠ ε in 𝓝 (0 : ℝ), L t (xstar ε t, vstar ε t) = 0) :
    lagrangianVariation L γ δx δv t = 0 := by
  have hcomp : HasDerivAt (fun ε ↦ L t (xstar ε t, vstar ε t))
      (fderiv ℝ (L t) (γ t, deriv γ t) (δx t, δv t)) 0 :=
    (by simpa only [hx0, hv0] using hL.hasFDerivAt :
      HasFDerivAt (L t) _ (xstar 0 t, vstar 0 t)).comp_hasDerivAt 0 (hx.prodMk hv)
  have hev : (fun ε ↦ L t (xstar ε t, vstar ε t)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := hadm
  rw [← show deriv (fun ε ↦ L t (xstar ε t, vstar ε t)) 0 = 0 by rw [hev.deriv_eq, deriv_const],
    hcomp.deriv, TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hL,
    fderiv_pos_eq_sum_posPartial, fderiv_vel_eq_sum_velPartial,
    ← Finset.sum_add_distrib, lagrangianVariation_def]

/-- **Proposition `QP` (`\eqref{Nat1}`, single constraint).** If the first variation `δL(t) = 0`
and the Chetaev relation `∑_k (∂L/∂v_k) δx_k = 0` holds in a neighborhood of `t`, then
`∑_k (∂L/∂v_k)(δv_k - d(δx_k)/dt) = ∑_k (E_k L) δx_k`. -/
theorem admissibleVariation_transpositional_eq_eulerLagrange
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t)))
    (hδx : DifferentiableAt ℝ δx t)
    (hvar : lagrangianVariation L γ δx δv t = 0)
    (hchet : ∀ᶠ s in 𝓝 t, ∑ k : Fin N, velPartial L s (γ s) (deriv γ s) k * δx s k = 0) :
    ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k =
      ∑ k : Fin N, eulerLagrange L γ t k * δx t k := by
  have hid := lagrangianVariation_eq_deriv_sub_eulerLagrange_add_defect (δv := δv) hγ hL hδx
  have hev : (fun s ↦ ∑ k : Fin N, velPartial L s (γ s) (deriv γ s) k * δx s k) =ᶠ[𝓝 t]
      fun _ ↦ (0 : ℝ) := hchet
  have hdt : deriv (fun s ↦ ∑ k : Fin N, velPartial L s (γ s) (deriv γ s) k * δx s k) t = 0 := by
    rw [hev.deriv_eq, deriv_const]
  rw [hvar, hdt, zero_sub] at hid
  have hsum := neg_eq_zero.mp hid.symm
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum
  exact hsum.symm

/-- **Proposition `QP` (`\eqref{Nat1}`, constraint family).** Family version for `M` constraints
satisfying `δL_α(t) = 0` and the Chetaev conditions on a neighborhood of `t`. -/
theorem admissibleVariation_transpositional_eq_eulerLagrange_family
    {Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hLc : ∀ α : Fin M, ContDiffAt ℝ 2 (uncurry (Lc α)) (t, (γ t, deriv γ t)))
    (hδx : DifferentiableAt ℝ δx t)
    (hvar : ∀ α : Fin M, lagrangianVariation (Lc α) γ δx δv t = 0)
    (hchet : ∀ᶠ s in 𝓝 t, ChetaevCondition Lc s (γ s) (deriv γ s) (δx s)) :
    ∀ α : Fin M,
      ∑ k : Fin N, velPartial (Lc α) t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k =
        ∑ k : Fin N, eulerLagrange (Lc α) γ t k * δx t k := fun α ↦
  admissibleVariation_transpositional_eq_eulerLagrange hγ (hLc α) hδx (hvar α)
    (hchet.mono fun _ hs ↦ hs α)

/-- **Equation `\eqref{ff1}`.** Combining Eq. `\eqref{Nat1}` with the linear transpositional
relation `δv - d(δx)/dt = A δx` yields `∑_m δx_m · D_m L = 0`. -/
theorem sum_modifiedEulerLagrange_eq_zero_of_transpositionalRel
    {A : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hNat : ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k =
      ∑ k : Fin N, eulerLagrange L γ t k * δx t k)
    (hrel : SatisfiesTranspositionalRel A δx δv t) :
    ∑ m : Fin N, δx t m * modifiedEulerLagrange A L γ t m = 0 := by
  have hsub : ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k =
      ∑ m : Fin N, δx t m * ∑ k : Fin N, A t k m * velPartial L t (γ t) (deriv γ t) k := by
    calc ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k
        = ∑ k : Fin N, ∑ m : Fin N, velPartial L t (γ t) (deriv γ t) k * (A t k m * δx t m) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [hrel k, Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = ∑ m : Fin N, ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * (A t k m * δx t m) :=
          Finset.sum_comm
      _ = ∑ m : Fin N, δx t m * ∑ k : Fin N, A t k m * velPartial L t (γ t) (deriv γ t) k :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hzero : ∑ m : Fin N, δx t m * eulerLagrange L γ t m -
      ∑ m : Fin N, δx t m * ∑ k : Fin N, A t k m * velPartial L t (γ t) (deriv γ t) k = 0 := by
    rw [← hsub, hNat, Finset.sum_congr rfl fun m _ ↦ mul_comm _ _, sub_self]
  rw [← Finset.sum_sub_distrib] at hzero
  simpa only [← mul_sub, modifiedEulerLagrange_def] using hzero

/-- **Corollary `main11` (`\eqref{Val}`).** For holonomic (integrable) constraints
`L_α = dG_α/dt`, Eq. `\eqref{Nat1}` holds if and only if
`∑_k (∂L_α/∂v_k)(δv_k - d(δx_k)/dt) = 0`. -/
theorem holonomic_admissible_iff_velPartial_defect_eq_zero
    {Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {G : Fin M → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hhol : ∀ α : Fin M, Lc α = totalTimeDeriv (G α))
    (hγ : DifferentiableAt ℝ γ t)
    (hG : ∀ α : Fin M, ContDiffAt ℝ 2 (uncurry (G α)) (t, γ t)) :
    (∀ α : Fin M,
      ∑ k : Fin N, velPartial (Lc α) t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k =
        ∑ k : Fin N, eulerLagrange (Lc α) γ t k * δx t k) ↔
      ∀ α : Fin M,
        ∑ k : Fin N, velPartial (Lc α) t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k =
          0 := by
  have hEL : ∀ α : Fin M, ∑ k : Fin N, eulerLagrange (Lc α) γ t k * δx t k = 0 := fun α ↦
    Finset.sum_eq_zero fun k _ ↦ by
      rw [hhol α, eulerLagrange_totalTimeDeriv_eq_zero hγ (hG α) k, zero_mul]
  simp only [hEL]

/-! ### 5. Hamilton--Suslov Principle and `(A)`, `(B)`, `(C)` Incompatibility -/

/-- Pointwise identity underlying the Hamilton--Suslov principle:
`- ∑_k δx_k E_k L = δL - ∑_k (∂L/∂v_k)(δv_k - d(δx_k)/dt) - d/dt (∑_k (∂L/∂v_k) δx_k)`. -/
theorem neg_sum_eulerLagrange_eq_hamiltonSuslov_sub_deriv
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hL : ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t)))
    (hδx : DifferentiableAt ℝ δx t) :
    - ∑ k : Fin N, δx t k * eulerLagrange L γ t k =
      lagrangianVariation L γ δx δv t -
        ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k -
        deriv (fun s ↦ ∑ k : Fin N, velPartial L s (γ s) (deriv γ s) k * δx s k) t := by
  have hid := lagrangianVariation_eq_deriv_sub_eulerLagrange_add_defect (δv := δv) hγ hL hδx
  rw [Finset.sum_sub_distrib] at hid
  rw [Finset.sum_congr rfl fun k _ ↦ mul_comm _ _, hid]
  ring

/-- Integral Hamilton--Suslov identity for variations vanishing at `t₀` and `t₁`. -/
theorem hamiltonSuslov_integral_eq
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ}
    (hγ : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t)))
    (hδx : ∀ t ∈ uIcc t₀ t₁, ContDiffAt ℝ 1 δx t)
    (hδv : ContinuousOn δv (uIcc t₀ t₁)) (h0 : δx t₀ = 0) (h1 : δx t₁ = 0) :
    ∫ t in t₀..t₁,
      (lagrangianVariation L γ δx δv t -
        ∑ k : Fin N, velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k) =
      - ∫ t in t₀..t₁, ∑ k : Fin N, δx t k * eulerLagrange L γ t k := by
  have hvar := actionVariation_eq_neg_integral_with_defect hγ hL hδx hδv h0 h1
  rw [actionVariation_def] at hvar
  have hint_def := intervalIntegrable_velPartial_defect_pairing hγ hL hδx hδv
  have hint_E := intervalIntegrable_eulerLagrange_pairing hγ hL hδx
  have hint_var : IntervalIntegrable (fun t ↦ lagrangianVariation L γ δx δv t) volume t₀ t₁ :=
    ContinuousOn.intervalIntegrable fun t ht ↦ tendsto_finsetSum Finset.univ fun k _ ↦
      ((continuousAt_posPartial ((hγ t ht).of_le one_le_two)
          ((hL t ht).of_le one_le_two) k).continuousWithinAt.mul
        (continuousAt_coord (hδx t ht).continuousAt k).continuousWithinAt).add
      ((contDiffAt_velPartial (hγ t ht) (hL t ht) k).continuousAt.continuousWithinAt.mul
        ((EuclideanSpace.proj k).continuous.continuousAt.comp_continuousWithinAt (hδv t ht)))
  have hsplit : ∫ t in t₀..t₁, ∑ k : Fin N,
      (eulerLagrange L γ t k * δx t k -
        velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k) =
      (∫ t in t₀..t₁, ∑ k : Fin N, eulerLagrange L γ t k * δx t k) -
        ∫ t in t₀..t₁, ∑ k : Fin N,
          velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k := by
    rw [← intervalIntegral.integral_sub hint_E hint_def]
    exact intervalIntegral.integral_congr fun t _ ↦ Finset.sum_sub_distrib _ _
  rw [intervalIntegral.integral_sub hint_var hint_def, hvar, hsplit,
    intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]
  ring

/-- **Hamilton--Suslov Proposition (`\eqref{Su11}`).** For constrained (or unconstrained, `M = 0`)
Lagrangian systems, the d'Alembert--Lagrange principle for `C²` zero-endpoint Chetaev virtual
displacements is equivalent to the Hamilton--Suslov variational principle `\eqref{Su11}`. -/
theorem dAlembertLagrange_iff_hamiltonSuslov
    {L : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hγ : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 γ t)
    (hL : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 (uncurry L) (t, (γ t, deriv γ t))) :
    (∀ δx : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ t ∈ Icc t₀ t₁, ChetaevCondition Lc t (γ t) (deriv γ t) (δx t)) →
      ContDiff ℝ 2 δx → δx t₀ = 0 → δx t₁ = 0 →
      ∀ t ∈ Icc t₀ t₁, ∑ k : Fin N, δx t k * eulerLagrange L γ t k = 0) ↔
    (∀ δx δv : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ t ∈ Icc t₀ t₁, ChetaevCondition Lc t (γ t) (deriv γ t) (δx t)) →
      ContDiff ℝ 2 δx → ContinuousOn δv (Icc t₀ t₁) → δx t₀ = 0 → δx t₁ = 0 →
      ∫ t in t₀..t₁, (lagrangianVariation L γ δx δv t -
        ∑ k : Fin N,
          velPartial L t (γ t) (deriv γ t) k * transpositionalDefect δx δv t k) = 0) := by
  have hu : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le ht.le
  refine ⟨fun hdAL δx δv hchet hδx hδv h0 h1 ↦ ?_, fun hHS δx hchet hδx h0 h1 ↦ ?_⟩
  · rw [hamiltonSuslov_integral_eq (by rwa [hu]) (by rwa [hu])
      (fun t _ ↦ (hδx.of_le one_le_two).contDiffAt) (by rwa [hu]) h0 h1,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t htI ↦
        hdAL δx hchet hδx h0 h1 t (hu ▸ htI),
      intervalIntegral.integral_zero, neg_zero]
  · have hf_cont : ContinuousOn (fun t ↦ ∑ k : Fin N, δx t k * eulerLagrange L γ t k)
        (Icc t₀ t₁) := fun t htIcc ↦ ContinuousAt.continuousWithinAt <|
      tendsto_finsetSum Finset.univ fun k _ ↦
        (continuousAt_coord hδx.continuous.continuousAt k).mul
          (continuousAt_eulerLagrange (hγ t htIcc) (hL t htIcc) k)
    refine lagrange_lemma_contDiff ht hf_cont fun φ hφ hφ0 hφ1 ↦ ?_
    let δx' : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ φ t • δx t
    have hchet' : ∀ t ∈ Icc t₀ t₁, ChetaevCondition Lc t (γ t) (deriv γ t) (δx' t) :=
      fun t htIcc α ↦ by
        calc ∑ k : Fin N, velPartial (Lc α) t (γ t) (deriv γ t) k * (φ t • δx t) k
            = φ t * ∑ k : Fin N, velPartial (Lc α) t (γ t) (deriv γ t) k * δx t k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
                simp only [PiLp.smul_apply, smul_eq_mul]; ring
          _ = 0 := by rw [hchet t htIcc α, mul_zero]
    have hδx' : ContDiff ℝ 2 δx' := hφ.smul hδx
    have h0' : δx' t₀ = 0 := by simp [δx', hφ0]
    have h1' : δx' t₁ = 0 := by simp [δx', hφ1]
    have hzero := hHS δx' (deriv δx') hchet' hδx'
      (hδx'.continuous_deriv one_le_two).continuousOn h0' h1'
    rw [hamiltonSuslov_integral_eq (by rwa [hu]) (by rwa [hu])
      (fun t _ ↦ (hδx'.of_le one_le_two).contDiffAt)
      (by rw [hu]; exact (hδx'.continuous_deriv one_le_two).continuousOn) h0' h1',
      neg_eq_zero] at hzero
    have hmul : (fun t ↦ ∑ k : Fin N, δx' t k * eulerLagrange L γ t k) =
        fun t ↦ (∑ k : Fin N, δx t k * eulerLagrange L γ t k) * φ t := by
      funext t; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by
        simp only [δx', PiLp.smul_apply, smul_eq_mul]; ring
    rwa [hmul] at hzero

/-- **Incompatibility of `(A)`, `(B)`, `(C)` (pointwise).** If a differentiable variation
`(δx, δv)` simultaneously satisfies `(A)` (`δL_α = 0`), `(B)` (Chetaev conditions near `t`), and
`(C)` (`δv - d(δx)/dt = 0`), then `∑_k (E_k L_α) δx_k = 0` for all `α`. -/
theorem incompatibility_ABC_at
    {Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ δx δv : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hLc : ∀ α : Fin M, ContDiffAt ℝ 2 (uncurry (Lc α)) (t, (γ t, deriv γ t)))
    (hδx : DifferentiableAt ℝ δx t)
    (hA : ∀ α : Fin M, lagrangianVariation (Lc α) γ δx δv t = 0)
    (hB : ∀ᶠ s in 𝓝 t, ChetaevCondition Lc s (γ s) (deriv γ s) (δx s))
    (hC : transpositionalDefect δx δv t = 0) :
    ∀ α : Fin M, ∑ k : Fin N, eulerLagrange (Lc α) γ t k * δx t k = 0 := fun α ↦ by
  have hNat := admissibleVariation_transpositional_eq_eulerLagrange_family hγ hLc hδx hA hB α
  rw [hC] at hNat
  simpa using hNat.symm

/-- If conditions `(A)`, `(B)`, and `(C)` hold for variations passing through every displacement
`w : EuclideanSpace ℝ (Fin N)` at time `t`, then `E_k L_α = 0` for all `α, k`. -/
theorem eulerLagrange_eq_zero_of_forall_ABC
    {Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hLc : ∀ α : Fin M, ContDiffAt ℝ 2 (uncurry (Lc α)) (t, (γ t, deriv γ t)))
    (hAll : ∀ w : EuclideanSpace ℝ (Fin N), ∃ δx δv : ℝ → EuclideanSpace ℝ (Fin N),
      DifferentiableAt ℝ δx t ∧ δx t = w ∧
      (∀ α : Fin M, lagrangianVariation (Lc α) γ δx δv t = 0) ∧
      (∀ᶠ s in 𝓝 t, ChetaevCondition Lc s (γ s) (deriv γ s) (δx s)) ∧
      transpositionalDefect δx δv t = 0) :
    ∀ α : Fin M, ∀ k : Fin N, eulerLagrange (Lc α) γ t k = 0 := by
  intro α k
  obtain ⟨δx, δv, hδx, hw, hA, hB, hC⟩ := hAll (EuclideanSpace.single k (1 : ℝ))
  have hzero := incompatibility_ABC_at hγ hLc hδx hA hB hC α
  rw [hw] at hzero
  simpa [EuclideanSpace.single, Pi.single_apply] using hzero

/-- Non-existence of `(A)`--`(B)`--`(C)` variations along a nonholonomic direction: if a
displacement `w` satisfies `∑_k (E_k L_α) w_k ≠ 0` for some constraint `α`, then no differentiable
variation `(δx, δv)` with `δx(t) = w` can satisfy `(A)`, `(B)` near `t`, and `(C)` at `t`. -/
theorem not_compatible_ABC_of_exists_eulerLagrange_ne_zero
    {Lc : Fin M → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hLc : ∀ α : Fin M, ContDiffAt ℝ 2 (uncurry (Lc α)) (t, (γ t, deriv γ t)))
    {w : EuclideanSpace ℝ (Fin N)} {α : Fin M}
    (hne : ∑ k : Fin N, eulerLagrange (Lc α) γ t k * w k ≠ 0) :
    ¬ ∃ δx δv : ℝ → EuclideanSpace ℝ (Fin N),
      DifferentiableAt ℝ δx t ∧ δx t = w ∧
      (∀ β : Fin M, lagrangianVariation (Lc β) γ δx δv t = 0) ∧
      (∀ᶠ s in 𝓝 t, ChetaevCondition Lc s (γ s) (deriv γ s) (δx s)) ∧
      transpositionalDefect δx δv t = 0 := by
  rintro ⟨δx, δv, hδx, rfl, hA, hB, hC⟩
  exact hne (incompatibility_ABC_at hγ hLc hδx hA hB hC α)

end Papers.arxiv_1402_5827
