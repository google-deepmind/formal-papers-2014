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

public import Papers.arxiv_1402_5827.AppellHamel
public import Papers.arxiv_1402_5827.ConstrainedExamples
public import Papers.arxiv_1402_5827.Defs
public import Papers.arxiv_1402_5827.MainTheorems
public import Papers.arxiv_1402_5827.VoronetsChaplygin
public import Papers.arxiv_1402_5827.VoronetsDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 9: Consequences of Theorems 2 and 3 and Determinacy

Formalization of Section 9 `(I)(c)` and `(II)` (`arXiv:1402.5827v1`, lines 3222--3354):
- `(I)(c)` Constraint forces `F = F₁ + F₂` (`constraintTotalForce`, `constraintAccelForce`,
  `constraintReactionForce`), `theorem_A1_force_decomposition`, and the generalized Voronets
  component formula Eq. (81) (`voronetsAccelForce_eq_eulerLagrange_sum`,
  `voronetsAccelForce_eq_Kk01`), showing `F₁` vanishes for constant-coefficient velocity-affine
  constraints (`voronetsAccelForce_const_affine_eq_zero`) and depends linearly on `ẍ` in general.
- `(II)` Acceleration-coefficient determinacy matrix `G` (`determinacyMatrix`, Eq. (82)),
  `determinacy_solve_iff` (`G ẍ + f = 0 ↔ ẍ = -G⁻¹ f` when `IsUnit G.det`),
  `modifiedEulerLagrange_eq_determinacyMatrix_mulVec`, and the printed transpose counterexample
  (`determinacyMatrix_printed_transpose_counterexample`), plus the Appell--Hamel determinacy
  realization (`det G = 1 + a²` in `AppellHamel.lean`).

See `Papers/arxiv-1402.5827/ConsequencesConjecture.lean` for Section 9 `(III)` (`corollary_CC`,
Corollary 7) and Conjecture 8 (`ConjectureCC11`). All results are proved under standard Lean
axioms.
-/

public section

open Filter Function Matrix Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_1402_5827

variable {N M s₁ s₂ : ℕ}

/-! ### 1. Section 9 `(I)(c)`: Constraint Forces `F = F₁ + F₂` and Formula `\eqref{Kk01}` -/

section ForceDecomposition

variable (hMN : M ≤ N)
  (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
  (Lfam : Fin N → ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
  (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
  (lam : Fin M → ℝ → ℝ)
  (γ : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ)

/-- Acceleration-dependent constraint force `F₁ = (W₁⁻¹ Ω₁)ᵀ ∂L₀/∂v` (`\eqref{F1}`, L3268). -/
noncomputable def constraintAccelForce : Fin N → ℝ :=
  ((velocityJacobian Lfam t (γ t) (deriv γ t))⁻¹ * eulerLagrangeMatrix Lfam γ t)ᵀ *ᵥ
    velGrad L₀ t (γ t) (deriv γ t)

/-- Definitional formula for `constraintAccelForce`. -/
theorem constraintAccelForce_def :
    constraintAccelForce L₀ Lfam γ t =
      ((velocityJacobian Lfam t (γ t) (deriv γ t))⁻¹ * eulerLagrangeMatrix Lfam γ t)ᵀ *ᵥ
        velGrad L₀ t (γ t) (deriv γ t) := by
  rfl

/-- Component evaluation of `constraintAccelForce`. -/
@[simp, grind =]
theorem constraintAccelForce_apply (ν : Fin N) :
    constraintAccelForce L₀ Lfam γ t ν =
      ∑ j : Fin N,
        ((velocityJacobian Lfam t (γ t) (deriv γ t))⁻¹ * eulerLagrangeMatrix Lfam γ t) j ν *
          velPartial L₀ t (γ t) (deriv γ t) j := by
  rw [constraintAccelForce_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.transpose_apply, velGrad_apply]

/-- Constraint reaction force `F₂ = W₁ᵀ (dλ/dt)` (L3265). -/
noncomputable def constraintReactionForce : Fin N → ℝ :=
  (velocityJacobian Lfam t (γ t) (deriv γ t))ᵀ *ᵥ
    padMultipliers hMN (fun α ↦ deriv (lam α) t)

/-- Definitional formula for `constraintReactionForce`. -/
theorem constraintReactionForce_def :
    constraintReactionForce hMN Lfam lam γ t =
      (velocityJacobian Lfam t (γ t) (deriv γ t))ᵀ *ᵥ
        padMultipliers hMN (fun α ↦ deriv (lam α) t) := by
  rfl

/-- Component evaluation of `constraintReactionForce`. -/
@[simp, grind =]
theorem constraintReactionForce_apply (ν : Fin N) :
    constraintReactionForce hMN Lfam lam γ t ν =
      ∑ α : Fin M, deriv (lam α) t *
        velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν := by
  rw [constraintReactionForce_def, transpose_mulVec_padMultipliers]
  simp

/-- Total constraint force `F = F₁ + F₂` (L3260--3263). -/
noncomputable def constraintTotalForce : Fin N → ℝ :=
  constraintAccelForce L₀ Lfam γ t + constraintReactionForce hMN Lfam lam γ t

/-- Definitional formula for `constraintTotalForce`. -/
theorem constraintTotalForce_def :
    constraintTotalForce hMN L₀ Lfam lam γ t =
      constraintAccelForce L₀ Lfam γ t + constraintReactionForce hMN Lfam lam γ t := by
  rfl

/-- **Section 9 `(I)(c)` (generalized Newton law `E L₀ = F₁ + F₂`, L3255--3263).** Under
`|W₁| ≠ 0` and `W₁ A = Ω₁`, Eq. `\eqref{210}` is equivalent to `eulerLagrangeVec L₀ γ t =
constraintAccelForce L₀ Lfam γ t + constraintReactionForce hMN Lfam lam γ t`. -/
theorem theorem_A1_force_decomposition
    (hW₁ : IsUnit (velocityJacobian Lfam t (γ t) (deriv γ t)).det)
    (hWA : velocityJacobian Lfam t (γ t) (deriv γ t) * A t = eulerLagrangeMatrix Lfam γ t) :
    (∀ ν : Fin N, modifiedEulerLagrange A L₀ γ t ν =
      ∑ α : Fin M, deriv (lam α) t *
        velPartial (Lfam (Fin.castLE hMN α)) t (γ t) (deriv γ t) ν) ↔
    eulerLagrangeVec L₀ γ t = constraintTotalForce hMN L₀ Lfam lam γ t := by
  rw [(theorem_A1 hMN lam 0 hW₁ hWA).2.2.1, constraintTotalForce_def,
    constraintAccelForce_def, constraintReactionForce_def]

end ForceDecomposition

/-! ### 2. Generalized Voronets Component Formula `\eqref{Kk01}` -/

section VoronetsForceComponents

private lemma total_deriv_along_jet
    {g : ℝ × PhasePt (s₁ + s₂) → ℝ} {γ : ℝ → PhaseVec (s₁ + s₂)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hg : DifferentiableAt ℝ g (t, (γ t, deriv γ t))) :
    deriv (fun s ↦ g (s, (γ s, deriv γ s))) t =
      (∑ j : Fin (s₁ + s₂),
        velPartial (fun s zv ↦ g (s, zv)) t (γ t) (deriv γ t) j * deriv (deriv γ) t j) +
      (∑ j : Fin (s₁ + s₂),
        posPartial (fun s zv ↦ g (s, zv)) t (γ t) (deriv γ t) j * deriv γ t j) +
      deriv (fun s ↦ g (s, (γ t, deriv γ t))) t := by
  let pt := (t, (γ t, deriv γ t))
  let D := fderiv ℝ g pt
  have hdγ := hγ.differentiableAt two_ne_zero
  have hdv := (hγ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hjet :
      HasDerivAt (fun s ↦ (s, (γ s, deriv γ s))) (1, (deriv γ t, deriv (deriv γ) t)) t :=
    (hasDerivAt_id t).prodMk (hdγ.hasDerivAt.prodMk hdv.hasDerivAt)
  have hcomp : HasDerivAt (fun s ↦ g (s, (γ s, deriv γ s)))
      (D (1, (deriv γ t, deriv (deriv γ) t))) t :=
    hg.hasFDerivAt.comp_hasDerivAt t hjet
  have hsplit : (1, (deriv γ t, deriv (deriv γ) t)) =
      ((1 : ℝ), ((0 : PhaseVec (s₁ + s₂)), (0 : PhaseVec (s₁ + s₂)))) +
      (0, (deriv γ t, 0)) + (0, (0, deriv (deriv γ) t)) := by
    ext <;> simp
  have ht_slice : HasDerivAt (fun s ↦ g (s, (γ t, deriv γ t)))
      (D (1, (0, 0))) t :=
    hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
      ((hasDerivAt_const t (γ t)).prodMk (hasDerivAt_const t (deriv γ t))))
  have hx_slice : HasFDerivAt (fun z ↦ g (t, (z, deriv γ t)))
      (D.comp ((0 : PhaseVec (s₁ + s₂) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ (PhaseVec (s₁ + s₂))).prod
          (0 : PhaseVec (s₁ + s₂) →L[ℝ] PhaseVec (s₁ + s₂))))) (γ t) :=
    hg.hasFDerivAt.comp (f := fun z : PhaseVec (s₁ + s₂) ↦ (t, (z, deriv γ t))) (γ t)
      ((hasFDerivAt_const t (γ t)).prodMk ((hasFDerivAt_id (γ t)).prodMk
        (hasFDerivAt_const (deriv γ t) (γ t))))
  have hv_slice : HasFDerivAt (fun v ↦ g (t, (γ t, v)))
      (D.comp ((0 : PhaseVec (s₁ + s₂) →L[ℝ] ℝ).prod
        ((0 : PhaseVec (s₁ + s₂) →L[ℝ] PhaseVec (s₁ + s₂)).prod
          (ContinuousLinearMap.id ℝ (PhaseVec (s₁ + s₂)))))) (deriv γ t) :=
    hg.hasFDerivAt.comp (f := fun v : PhaseVec (s₁ + s₂) ↦ (t, (γ t, v))) (deriv γ t)
      ((hasFDerivAt_const t (deriv γ t)).prodMk ((hasFDerivAt_const (γ t) (deriv γ t)).prodMk
        (hasFDerivAt_id (deriv γ t))))
  have hx_eq : D (0, (deriv γ t, 0)) =
      ∑ j : Fin (s₁ + s₂),
        posPartial (fun s zv ↦ g (s, zv)) t (γ t) (deriv γ t) j * deriv γ t j := by
    have hsum := clm_apply_eq_sum_single (fderiv ℝ (fun z ↦ g (t, (z,
      deriv γ t))) (γ t)) (deriv γ t)
    rw [hx_slice.fderiv] at hsum
    simpa [posPartial_apply, hx_slice.fderiv, mul_comm] using hsum
  have hv_eq : D (0, (0, deriv (deriv γ) t)) =
      ∑ j : Fin (s₁ + s₂),
        velPartial (fun s zv ↦ g (s, zv)) t (γ t) (deriv γ t) j * deriv (deriv γ) t j := by
    have hsum := clm_apply_eq_sum_single
      (fderiv ℝ (fun v ↦ g (t, (γ t, v))) (deriv γ t)) (deriv (deriv γ) t)
    rw [hv_slice.fderiv] at hsum
    simpa [velPartial_apply, hv_slice.fderiv, mul_comm] using hsum
  rw [hcomp.deriv, hsplit, map_add, map_add, ht_slice.deriv, hx_eq, hv_eq]
  ring

/-- **Section 9 `(I)(c)`, Eq. `\eqref{Kk01}` (Voronets force `F₁` via `E_k L_α`).** For any
generalized Voronets system `L_α = ẋ_α - Φ_α(t, x, y, ẏ)` (`\eqref{Ch22}`), `constraintAccelForce`
equals `∑ α, (E_k L_α) (∂L₀/∂ẋ_α)`, matching the first line of Eq. `\eqref{Kk01}` (L3297--3299). -/
theorem voronetsAccelForce_eq_eulerLagrange_sum
    (L₀ : MechanicsFn s₁ s₂) (Φ : Fin s₁ → VoronetsFn s₁ s₂)
    {γ : ℝ → PhaseVec (s₁ + s₂)} {t : ℝ}
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ
      (fun vy' ↦ Φ α t (fstCoords (γ t), sndCoords (γ t), vy')) (sndCoords (deriv γ t)))
    (k : Fin (s₁ + s₂)) :
    constraintAccelForce L₀ (voronetsFamily Φ) γ t k =
      ∑ α : Fin s₁,
        eulerLagrange (voronetsFamily Φ (Fin.castAdd s₂ α)) γ t k *
          velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α) := by
  rw [constraintAccelForce_apply, voronetsW1_inv_mul_omega1 hΦ, Fin.sum_univ_add]
  have htail : ∑ m : Fin s₂,
      eulerLagrangeMatrix (voronetsFamily Φ) γ t (Fin.natAdd s₁ m) k *
        velPartial L₀ t (γ t) (deriv γ t) (Fin.natAdd s₁ m) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [eulerLagrangeMatrix_apply, eulerLagrange_voronetsFamily_natAdd, zero_mul]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun α _ ↦ by rw [eulerLagrangeMatrix_apply]

/-- **Section 9 `(I)(c)`, Eq. `\eqref{Kk01}` (second-derivative expansion of `F₁`).** Expanding
`E_k L_α = d/dt(∂L_α/∂v_k) - ∂L_α/∂z_k` expresses the `k`-th component of `F₁` in terms of
`z̈_j`, `ż_j`, explicit time derivative, and `- (∂L_α/∂z_k)(∂L₀/∂ẋ_α)` (Eq. `\eqref{Kk01}`,
L3300--3306; note the printed text omits `- ∑_α (∂L_α/∂z_k)(∂L₀/∂ẋ_α)` from `E_k L_α`, which
vanishes for position-independent constraints). -/
theorem voronetsAccelForce_eq_Kk01
    (L₀ : MechanicsFn s₁ s₂) (Φ : Fin s₁ → VoronetsFn s₁ s₂)
    {γ : ℝ → PhaseVec (s₁ + s₂)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hΦ : ∀ α : Fin s₁, ContDiffAt ℝ 2 (uncurry (Φ α))
      (t, (fstCoords (γ t), sndCoords (γ t), sndCoords (deriv γ t))))
    (k : Fin (s₁ + s₂)) :
    let Lfam := voronetsFamily Φ
    let g (α : Fin s₁) : ℝ × PhasePt (s₁ + s₂) → ℝ :=
      fun p ↦ velPartial (Lfam (Fin.castAdd s₂ α)) p.1 p.2.1 p.2.2 k
    constraintAccelForce L₀ Lfam γ t k =
      (∑ j : Fin (s₁ + s₂), ∑ α : Fin s₁,
        velPartial (fun s zv ↦ g α (s, zv)) t (γ t) (deriv γ t) j *
          velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α) *
          deriv (deriv γ) t j) +
      (∑ j : Fin (s₁ + s₂), ∑ α : Fin s₁,
        posPartial (fun s zv ↦ g α (s, zv)) t (γ t) (deriv γ t) j *
          velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α) *
          deriv γ t j) +
      (∑ α : Fin s₁,
        deriv (fun s ↦ g α (s, (γ t, deriv γ t))) t *
          velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α)) -
      (∑ α : Fin s₁,
        posPartial (Lfam (Fin.castAdd s₂ α)) t (γ t) (deriv γ t) k *
          velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α)) := by
  intro Lfam g
  have hdΦ := fun α ↦ differentiableAt_voronets_vy ((hΦ α).differentiableAt two_ne_zero)
  rw [voronetsAccelForce_eq_eulerLagrange_sum L₀ Φ hdΦ k]
  have hEL (α : Fin s₁) :
      eulerLagrange (Lfam (Fin.castAdd s₂ α)) γ t k =
        (∑ j : Fin (s₁ + s₂),
          velPartial (fun s zv ↦ g α (s, zv)) t (γ t) (deriv γ t) j * deriv (deriv γ) t j) +
        (∑ j : Fin (s₁ + s₂),
          posPartial (fun s zv ↦ g α (s, zv)) t (γ t) (deriv γ t) j * deriv γ t j) +
        deriv (fun s ↦ g α (s, (γ t, deriv γ t))) t -
        posPartial (Lfam (Fin.castAdd s₂ α)) t (γ t) (deriv γ t) k := by
    have hLfam_cd := contDiffAt_voronetsFamily hΦ (Fin.castAdd s₂ α)
    have hg_diff : DifferentiableAt ℝ (g α) (t, (γ t, deriv γ t)) := by
      let V : ℝ × PhasePt (s₁ + s₂) := (0, (0, EuclideanSpace.single k (1 : ℝ)))
      have hdf : ContDiffAt ℝ 1
          (fun p ↦ fderiv ℝ (uncurry (Lfam (Fin.castAdd s₂ α))) p V)
          (t, (γ t, deriv γ t)) :=
        (hLfam_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
      have hev : (fun p : ℝ × PhasePt (s₁ + s₂) ↦
          fderiv ℝ (uncurry (Lfam (Fin.castAdd s₂ α))) p V) =ᶠ[𝓝 (t, (γ t, deriv γ t))]
          g α := by
        filter_upwards [hLfam_cd.eventually (by simp)] with p hp
        let e : PhaseVec (s₁ + s₂) →L[ℝ] ℝ × PhasePt (s₁ + s₂) :=
          (0 : _ →L[ℝ] ℝ).prod ((0 : _ →L[ℝ] PhaseVec (s₁ + s₂)).prod
            (ContinuousLinearMap.id ℝ (PhaseVec (s₁ + s₂))))
        have hcomp : HasFDerivAt (fun u ↦ Lfam (Fin.castAdd s₂ α) p.1 (p.2.1, u))
            ((fderiv ℝ (uncurry (Lfam (Fin.castAdd s₂ α))) p).comp e) p.2.2 :=
          (hp.differentiableAt two_ne_zero).hasFDerivAt.comp
            (f := fun u ↦ (p.1, (p.2.1, u))) p.2.2
            ((hasFDerivAt_const p.1 p.2.2).prodMk
              ((hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2)))
        have hev' : e (EuclideanSpace.single k (1 : ℝ)) = V := by ext <;> simp [e, V]
        change (fderiv ℝ (uncurry (Lfam (Fin.castAdd s₂ α))) p) V =
          velPartial (Lfam (Fin.castAdd s₂ α)) p.1 p.2.1 p.2.2 k
        rw [velPartial_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, hev']
      exact (hdf.differentiableAt one_ne_zero).congr_of_eventuallyEq hev.symm
    rw [eulerLagrange_def]
    exact congrArg (· - posPartial (Lfam (Fin.castAdd s₂ α)) t (γ t) (deriv γ t) k)
      (total_deriv_along_jet hγ hg_diff)
  have hsum :
      (∑ α : Fin s₁,
        eulerLagrange (Lfam (Fin.castAdd s₂ α)) γ t k *
          velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α)) =
      ∑ α : Fin s₁,
        (((∑ j : Fin (s₁ + s₂),
            velPartial (fun s zv ↦ g α (s, zv)) t (γ t) (deriv γ t) j * deriv (deriv γ) t j) +
          (∑ j : Fin (s₁ + s₂),
            posPartial (fun s zv ↦ g α (s, zv)) t (γ t) (deriv γ t) j * deriv γ t j) +
          deriv (fun s ↦ g α (s, (γ t, deriv γ t))) t -
          posPartial (Lfam (Fin.castAdd s₂ α)) t (γ t) (deriv γ t) k) *
          velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α)) :=
    Finset.sum_congr rfl fun α _ ↦ by rw [hEL α]
  change (∑ α : Fin s₁,
    eulerLagrange (Lfam (Fin.castAdd s₂ α)) γ t k *
      velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α)) = _
  rw [hsum]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  have hS1 : (∑ x : Fin s₁, ∑ x_1 : Fin (s₁ + s₂),
      velPartial (fun s zv ↦ g x (s, zv)) t (γ t) (deriv γ t) x_1 * deriv (deriv γ) t x_1 *
        velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ x)) =
      ∑ j : Fin (s₁ + s₂), ∑ α : Fin s₁,
        velPartial (fun s zv ↦ g α (s, zv)) t (γ t) (deriv γ t) j *
          velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α) * deriv (deriv γ) t j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  have hS2 : (∑ x : Fin s₁, ∑ x_1 : Fin (s₁ + s₂),
      posPartial (fun s zv ↦ g x (s, zv)) t (γ t) (deriv γ t) x_1 * deriv γ t x_1 *
        velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ x)) =
      ∑ j : Fin (s₁ + s₂), ∑ α : Fin s₁,
        posPartial (fun s zv ↦ g α (s, zv)) t (γ t) (deriv γ t) j *
          velPartial L₀ t (γ t) (deriv γ t) (Fin.castAdd s₂ α) * deriv γ t j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  rw [hS1, hS2]

/-- Explicit counterexample showing the printed Eq. `\eqref{Kk01}` expansion (`main.tex:3300--3306`)
omits `- ∑ α, posPartial (Lfam α) t (γ t) (deriv γ t) k * velPartial L₀ t (γ t) (deriv γ t) α`:
for `L₀ = ½(v₀² + v₁²)` and position-dependent Voronets constraint `ẋ₀ = x₀`
(`Φ₀(t, x, y, vy) = x₀`), `constraintAccelForce L₀ (voronetsFamily Φ) γ 0 0 = 1`, whereas dropping
the `- posPartial` term yields `0`. -/
theorem voronetsAccelForce_printed_Kk01_omits_posPartial :
    let L₀ : MechanicsFn 1 1 := fun _ zv ↦ (1 / 2 : ℝ) * (zv.2 0 ^ 2 + zv.2 1 ^ 2)
    let Φ : Fin 1 → VoronetsFn 1 1 := fun _ _ q ↦ q.1 0
    let Lfam := voronetsFamily Φ
    let g (α : Fin 1) : ℝ × PhasePt 2 → ℝ :=
      fun p ↦ velPartial (Lfam (Fin.castAdd 1 α)) p.1 p.2.1 p.2.2 0
    let γ : ℝ → PhaseVec 2 := fun s ↦ WithLp.toLp 2 ![s, 0]
    let printedRHS : ℝ :=
      (∑ j : Fin 2, ∑ α : Fin 1,
        velPartial (fun s zv ↦ g α (s, zv)) 0 (γ 0) (deriv γ 0) j *
          velPartial L₀ 0 (γ 0) (deriv γ 0) (Fin.castAdd 1 α) *
          deriv (deriv γ) 0 j) +
      (∑ j : Fin 2, ∑ α : Fin 1,
        posPartial (fun s zv ↦ g α (s, zv)) 0 (γ 0) (deriv γ 0) j *
          velPartial L₀ 0 (γ 0) (deriv γ 0) (Fin.castAdd 1 α) *
          deriv γ 0 j) +
      (∑ α : Fin 1,
        deriv (fun s ↦ g α (s, (γ 0, deriv γ 0))) 0 *
          velPartial L₀ 0 (γ 0) (deriv γ 0) (Fin.castAdd 1 α))
    constraintAccelForce L₀ Lfam γ 0 0 = 1 ∧ printedRHS = 0 ∧
      constraintAccelForce L₀ Lfam γ 0 0 ≠ printedRHS := by
  intro L₀ Φ Lfam g γ printedRHS
  have hγ_cd : ContDiff ℝ 2 γ := by
    have heq : γ = fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext s k; fin_cases k <;> simp [γ, EuclideanSpace.single]
    rw [heq]
    exact contDiff_id.smul contDiff_const
  have hΦ_cd : ∀ α : Fin 1, ContDiff ℝ 2 (uncurry (Φ α)) := fun α ↦
    (EuclideanSpace.proj (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hKk := voronetsAccelForce_eq_Kk01 L₀ Φ (t := 0) hγ_cd.contDiffAt
    (fun α ↦ (hΦ_cd α).contDiffAt) 0
  have hpos : posPartial (Lfam (Fin.castAdd 1 0)) 0 (γ 0) (deriv γ 0) 0 = -1 := by
    have hd : DifferentiableAt ℝ (uncurry (Φ 0))
        (0, (fstCoords (s₁ := 1) (s₂ := 1) (γ 0), sndCoords (s₁ := 1) (s₂ := 1) (γ 0),
          sndCoords (s₁ := 1) (s₂ := 1) (deriv γ 0))) :=
      (hΦ_cd 0).contDiffAt.differentiableAt two_ne_zero
    have h0 := posPartial_voronetsFamily_castAdd_castAdd (Φ := Φ) (t := 0)
      (z := γ 0) (vz := deriv γ 0) (α := (0 : Fin 1)) hd 0
    have hvx : voronetsPosXPartial (Φ 0) 0 (fstCoords (s₁ := 1) (s₂ := 1) (γ 0))
        (sndCoords (s₁ := 1) (s₂ := 1) (γ 0))
        (sndCoords (s₁ := 1) (s₂ := 1) (deriv γ 0)) 0 = 1 := by
      rw [voronetsPosXPartial_apply]
      have hp : (fun x' : PhaseVec 1 ↦ Φ 0 0 (x', sndCoords (s₁ := 1) (s₂ := 1) (γ 0),
          sndCoords (s₁ := 1) (s₂ := 1) (deriv γ 0))) =
          (EuclideanSpace.proj (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ) := by ext x'; rfl
      rw [hp, (EuclideanSpace.proj (0 : Fin 1) : PhaseVec 1 →L[ℝ] ℝ).hasFDerivAt.fderiv]
      simp [EuclideanSpace.single]
    change posPartial (voronetsFamily Φ (Fin.castAdd 1 0)) 0 (γ 0) (deriv γ 0)
      (Fin.castAdd 1 (0 : Fin 1)) = -1
    rw [h0, hvx]
  have hvelL₀ : velPartial L₀ 0 (γ 0) (deriv γ 0) (Fin.castAdd 1 0) = 1 := by
    have hγd : deriv γ 0 = WithLp.toLp 2 ![1, 0] := by
      have heq : γ = fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) 1 := by
        ext s k; fin_cases k <;> simp [γ, EuclideanSpace.single]
      rw [heq]
      have hd : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const _
      rw [hd.deriv]; ext k; fin_cases k <;> simp [EuclideanSpace.single]
    have hfd : HasFDerivAt (fun u : PhaseVec 2 ↦ L₀ 0 (γ 0, u))
        ((deriv γ 0 0) • (EuclideanSpace.proj (0 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ) +
         (deriv γ 0 1) • (EuclideanSpace.proj (1 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ)) (deriv γ 0) := by
      have h0 : HasFDerivAt (fun u : PhaseVec 2 ↦ u 0 ^ 2)
          ((2 * deriv γ 0 0) • (EuclideanSpace.proj (0 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ))
          (deriv γ 0) := by
        simpa [two_mul, smul_smul, mul_comm] using
          ((EuclideanSpace.proj (0 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ).hasFDerivAt.pow 2)
      have h1 : HasFDerivAt (fun u : PhaseVec 2 ↦ u 1 ^ 2)
          ((2 * deriv γ 0 1) • (EuclideanSpace.proj (1 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ))
          (deriv γ 0) := by
        simpa [two_mul, smul_smul, mul_comm] using
          ((EuclideanSpace.proj (1 : Fin 2) : PhaseVec 2 →L[ℝ] ℝ).hasFDerivAt.pow 2)
      refine ((h0.add h1).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext w; simp [smul_apply, PiLp.proj_apply]; ring
    rw [velPartial_apply, hfd.fderiv]
    simp [hγd, EuclideanSpace.single]
  have hg_const : ∀ α p, g α p = 1 := fun α p ↦ by
    have hd : DifferentiableAt ℝ (fun vy' : PhaseVec 1 ↦ Φ (0 : Fin 1) p.1
        (fstCoords (s₁ := 1) (s₂ := 1) p.2.1, sndCoords (s₁ := 1) (s₂ := 1) p.2.1, vy'))
        (sndCoords (s₁ := 1) (s₂ := 1) p.2.2) := by
      have hfn : (fun vy' : PhaseVec 1 ↦ Φ (0 : Fin 1) p.1
          (fstCoords (s₁ := 1) (s₂ := 1) p.2.1, sndCoords (s₁ := 1) (s₂ := 1) p.2.1, vy')) =
          fun _ ↦ (fstCoords (s₁ := 1) (s₂ := 1) p.2.1) 0 := rfl
      rw [hfn]
      exact differentiableAt_const _
    have h1 := velPartial_voronetsFamily_castAdd_castAdd (Φ := Φ) (t := p.1)
      (z := p.2.1) (vz := p.2.2) (α := (0 : Fin 1)) hd 0
    fin_cases α
    change velPartial (voronetsFamily Φ (Fin.castAdd 1 0)) p.1 p.2.1 p.2.2
      (Fin.castAdd 1 (0 : Fin 1)) = 1
    rw [h1]
    simp
  have hpr : printedRHS = 0 := by
    simp [printedRHS, hg_const, posPartial_apply, velPartial_apply]
  have hF1 : constraintAccelForce L₀ Lfam γ 0 0 = 1 := by
    rw [hKk]
    have hpr' : (∑ j : Fin 2, ∑ α : Fin 1,
        velPartial (fun s zv ↦ g α (s, zv)) 0 (γ 0) (deriv γ 0) j *
          velPartial L₀ 0 (γ 0) (deriv γ 0) (Fin.castAdd 1 α) *
          deriv (deriv γ) 0 j) +
      (∑ j : Fin 2, ∑ α : Fin 1,
        posPartial (fun s zv ↦ g α (s, zv)) 0 (γ 0) (deriv γ 0) j *
          velPartial L₀ 0 (γ 0) (deriv γ 0) (Fin.castAdd 1 α) *
          deriv γ 0 j) +
      (∑ α : Fin 1,
        deriv (fun s ↦ g α (s, (γ 0, deriv γ 0))) 0 *
          velPartial L₀ 0 (γ 0) (deriv γ 0) (Fin.castAdd 1 α)) = printedRHS := rfl
    rw [hpr', hpr, zero_sub, Fin.sum_univ_one]
    change -(posPartial (Lfam (Fin.castAdd 1 0)) 0 (γ 0) (deriv γ 0) 0 *
        velPartial L₀ 0 (γ 0) (deriv γ 0) (Fin.castAdd 1 0)) = 1
    rw [hpos, hvelL₀]
    norm_num
  exact ⟨hF1, hpr, by rw [hF1, hpr]; norm_num⟩

/-- For position-independent velocity-affine constraints `L_α = ẋ_α - ∑_m a_{α m} ẏ_m - c_α`
(with constant `a_{α m}, c_α`), the acceleration-dependent constraint force vanishes: `F₁ = 0`. -/
theorem voronetsAccelForce_const_affine_eq_zero
    (L₀ : MechanicsFn s₁ s₂) (a : Fin s₁ → Fin s₂ → ℝ) (c : Fin s₁ → ℝ)
    (γ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ) :
    let Φ : Fin s₁ → VoronetsFn s₁ s₂ :=
      voronetsAffineConstraint (fun α m _ _ ↦ a α m) (fun α _ _ ↦ c α)
    constraintAccelForce L₀ (voronetsFamily Φ) γ t = 0 := by
  intro Φ
  have hΦ_cd : ∀ α : Fin s₁, ContDiff ℝ 2 (uncurry (Φ α)) := fun α ↦ by
    have heq : uncurry (Φ α) = fun p : ℝ × VorPt s₁ s₂ ↦
        (∑ m : Fin s₂, a α m * p.2.2.2 m) + c α := by
      ext p; simp [Φ, uncurry]
    rw [heq]
    have hvy : ContDiff ℝ 2 (fun p : ℝ × VorPt s₁ s₂ ↦ p.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    exact (ContDiff.sum fun m _ ↦ contDiff_const.mul
      ((EuclideanSpace.proj m : PhaseVec s₂ →L[ℝ] ℝ).contDiff.comp hvy)).add contDiff_const
  have hdΦ : ∀ α : Fin s₁, DifferentiableAt ℝ
      (fun vy' ↦ Φ α t (fstCoords (γ t), sndCoords (γ t), vy')) (sndCoords (deriv γ t)) :=
    fun α ↦ differentiableAt_voronets_vy ((hΦ_cd α).contDiffAt.differentiableAt two_ne_zero)
  ext k
  rw [voronetsAccelForce_eq_eulerLagrange_sum L₀ Φ hdΦ k, Pi.zero_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  let Llin : PhaseVec (s₁ + s₂) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (Fin.castAdd s₂ α) : PhaseVec (s₁ + s₂) →L[ℝ] ℝ) -
      ∑ m : Fin s₂, a α m •
        (EuclideanSpace.proj (Fin.natAdd s₁ m) : PhaseVec (s₁ + s₂) →L[ℝ] ℝ)
  have hL_eq : voronetsFamily Φ (Fin.castAdd s₂ α) =
      fun s zv ↦ Llin zv.2 - c α := by
    ext s ⟨z, vz⟩
    rw [voronetsFamily_castAdd]
    simp only [Φ, voronetsAffineConstraint_apply, Llin, sub_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, sndCoords_apply]
    ring
  have hEL : eulerLagrange (voronetsFamily Φ (Fin.castAdd s₂ α)) γ t k = 0 := by
    rw [hL_eq, eulerLagrange_def]; dsimp only
    have hv : ∀ s z vz, velPartial (fun _ zv ↦ Llin zv.2 - c α) s z vz k =
        Llin (EuclideanSpace.single k 1) := fun s z vz ↦ by
      rw [velPartial_apply, (Llin.hasFDerivAt.sub_const (c α)).fderiv]
    simp_rw [hv, deriv_const, posPartial_apply, fderiv_const_apply, zero_apply, sub_zero]
  rw [hEL, zero_mul]

end VoronetsForceComponents

/-! ### 3. Section 9 `(II)`: Determinacy Matrix `G` and Equation `\eqref{K01}` -/

section Determinacy

/-- Acceleration-coefficient matrix `G_{k j} = ∂²L₀/(∂v_k ∂v_j) - ∑_n (∂A_{n k}/∂a_j)(∂L₀/∂v_n)`
multiplying `ẍ_j` in the `k`-th row of `\eqref{210}` (`modifiedEulerLagrange A L₀ γ t k`), from
Section 9 `(II)` (Eq. `\eqref{K01}`, L3320--3325). Note: `main.tex:3321` writes `G_{jk}` with the
row/column indices swapped relative to `(G ẍ)_k = ∑_j G_{k j} ẍ_j`. -/
noncomputable def determinacyMatrix
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Aacc : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) →
      Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (acc : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k j ↦
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin N) ↦ velPartial L₀ t x u k) v
        (EuclideanSpace.single j 1) -
      ∑ n : Fin N,
        fderiv ℝ (fun a' : Fin N → ℝ ↦ Aacc t (x, v, a') n k) acc (Pi.single j 1) *
          velPartial L₀ t x v n

/-- Entrywise formula for `determinacyMatrix` (Eq. `\eqref{K01}`, L3321--3324). -/
@[simp, grind =]
theorem determinacyMatrix_apply
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Aacc : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) →
      Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (acc : Fin N → ℝ) (k j : Fin N) :
    determinacyMatrix L₀ Aacc t x v acc k j =
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin N) ↦ velPartial L₀ t x u k) v
          (EuclideanSpace.single j 1) -
        ∑ n : Fin N,
          fderiv ℝ (fun a' : Fin N → ℝ ↦ Aacc t (x, v, a') n k) acc (Pi.single j 1) *
            velPartial L₀ t x v n := by
  rfl

/-- **Section 9 `(II)` (Principle of Determinacy, Eq. `\eqref{K01}`, L3326--3331).** Whenever
`det G ≠ 0` (`IsUnit G.det`), the acceleration system `G ẍ + f = 0` uniquely determines
`ẍ = - G⁻¹ f`. -/
theorem determinacy_solve_iff {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnit G.det)
    (acc f : Fin N → ℝ) :
    G *ᵥ acc + f = 0 ↔ acc = -(G⁻¹ *ᵥ f) :=
  ⟨fun h ↦ by
    calc acc = 1 *ᵥ acc := (Matrix.one_mulVec _).symm
      _ = (G⁻¹ * G) *ᵥ acc := by rw [Matrix.nonsing_inv_mul G hG]
      _ = G⁻¹ *ᵥ (G *ᵥ acc) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = -(G⁻¹ *ᵥ f) := by rw [eq_neg_of_add_eq_zero_left h, Matrix.mulVec_neg],
   fun h ↦ by
    rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG,
      Matrix.one_mulVec, neg_add_cancel]⟩

/-- **Section 9 `(II)`, Eq. `\eqref{K01}` (General MVM acceleration-linear decomposition).**
Whenever `L₀` has quadratic velocity dependence (Hessian `H(t, x)`) and `A` depends affinely on the
acceleration `ẍ` (`Aacc t (x, v, a) n k = ∑ j, C(t, x, v) n k j * a j + A₀(t, x, v) n k`), the
modified Euler--Lagrange operator `modifiedEulerLagrange (fun s ↦ Aacc s (γ s, deriv γ s,
deriv (deriv γ) s)) L₀ γ t` equals `determinacyMatrix L₀ Aacc t (γ t) (deriv γ t) acc *ᵥ acc + f`,
and when `IsUnit G.det`, the MVM equations `\eqref{210}` uniquely determine `ẍ = -G⁻¹ f`. -/
theorem modifiedEulerLagrange_eq_determinacyMatrix_mulVec
    (L₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (Aacc : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) →
      Matrix (Fin N) (Fin N) ℝ)
    (H : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (Llin : ℝ → EuclideanSpace ℝ (Fin N) → Fin N → ℝ)
    (Lbase : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (C : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) →
      Fin N → Fin N → Fin N → ℝ)
    (A₀ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (hL₀_quad : ∀ t x v, L₀ t (x, v) =
      (1 / 2 : ℝ) * (∑ k : Fin N, ∑ j : Fin N, H t x k j * v k * v j) +
        (∑ k : Fin N, Llin t x k * v k) + Lbase t x)
    (hH_symm : ∀ t x k j, H t x k j = H t x j k)
    (hAacc : ∀ t x v acc n k,
      Aacc t (x, v, acc) n k = (∑ j : Fin N, C t (x, v) n k j * acc j) + A₀ t (x, v) n k)
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hH_diff : ∀ k j : Fin N,
      DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ H p.1 p.2 k j) (t, γ t))
    (hLlin_diff : ∀ k : Fin N,
      DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ Llin p.1 p.2 k) (t, γ t)) :
    let A : ℝ → Matrix (Fin N) (Fin N) ℝ :=
      fun s ↦ Aacc s (γ s, deriv γ s, fun j ↦ deriv (deriv γ) s j)
    let G := determinacyMatrix L₀ Aacc t (γ t) (deriv γ t) (fun j ↦ deriv (deriv γ) t j)
    let f : Fin N → ℝ := fun k ↦
      (∑ j : Fin N, deriv (fun s ↦ H s (γ s) k j) t * deriv γ t j) +
        deriv (fun s ↦ Llin s (γ s) k) t -
        posPartial L₀ t (γ t) (deriv γ t) k -
        ∑ n : Fin N, A₀ t (γ t, deriv γ t) n k * velPartial L₀ t (γ t) (deriv γ t) n
    modifiedEulerLagrange A L₀ γ t = G *ᵥ (fun j ↦ deriv (deriv γ) t j) + f ∧
    (IsUnit G.det → ∀ (rhs : Fin N → ℝ),
      (∀ k : Fin N, modifiedEulerLagrange A L₀ γ t k = rhs k) ↔
        (fun j ↦ deriv (deriv γ) t j) = -(G⁻¹ *ᵥ (f - rhs))) := by
  intro A G f
  let projE : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fun m ↦ EuclideanSpace.proj m
  have hvel (s : ℝ) (x v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
      velPartial L₀ s x v k = (∑ j : Fin N, H s x k j * v j) + Llin s x k := by
    have hterm : ∀ k' j : Fin N,
        HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ H s x k' j * u k' * u j)
          ((H s x k' j * v k') • projE j + (H s x k' j * v j) • projE k') v := fun k' j ↦ by
      refine (((projE k').hasFDerivAt.const_mul (H s x k' j)).mul
        (projE j).hasFDerivAt).congr_fderiv ?_
      ext w; simp [projE]; ring
    have hquad_fd : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin N) ↦
          (1 / 2 : ℝ) * (∑ k' : Fin N, ∑ j : Fin N, H s x k' j * u k' * u j))
        ((1 / 2 : ℝ) • ∑ k' : Fin N, ∑ j : Fin N,
          ((H s x k' j * v k') • projE j + (H s x k' j * v j) • projE k')) v :=
      (HasFDerivAt.fun_sum fun k' _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm k' j).const_mul
        (1 / 2 : ℝ)
    have hlin_fd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ ∑ k' : Fin N, Llin s x k' * u k')
        (∑ k' : Fin N, Llin s x k' • projE k') v :=
      HasFDerivAt.fun_sum fun k' _ ↦ (projE k').hasFDerivAt.const_mul (Llin s x k')
    have hfd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ L₀ s (x, u))
        (((1 / 2 : ℝ) • ∑ k' : Fin N, ∑ j : Fin N,
          ((H s x k' j * v k') • projE j + (H s x k' j * v j) • projE k')) +
          (∑ k' : Fin N, Llin s x k' • projE k')) v := by
      have heq : (fun u : EuclideanSpace ℝ (Fin N) ↦ L₀ s (x, u)) = fun u ↦
          ((1 / 2 : ℝ) * (∑ k' : Fin N, ∑ j : Fin N, H s x k' j * u k' * u j) +
            (∑ k' : Fin N, Llin s x k' * u k')) + Lbase s x := by
        ext u; exact hL₀_quad s x u
      rw [heq]
      exact (hquad_fd.add hlin_fd).add_const (Lbase s x)
    rw [velPartial_apply, hfd.fderiv]
    simp only [projE, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul, PiLp.proj_apply, PiLp.single_apply]
    have h1 : (∑ k' : Fin N, ∑ j : Fin N,
        (H s x k' j * v k' * (if j = k then (1 : ℝ) else 0) +
          H s x k' j * v j * (if k' = k then (1 : ℝ) else 0))) =
        2 * ∑ j : Fin N, H s x k j * v j := by
      simp_rw [Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
      have hsA : (∑ k' : Fin N, ∑ j : Fin N, if j = k then H s x k' j * v k' else 0) =
          ∑ j : Fin N, H s x k j * v j := by
        simp_rw [Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hH_symm s x j k]
      have hsB : (∑ k' : Fin N, ∑ j : Fin N, if k' = k then H s x k' j * v j else 0) =
          ∑ j : Fin N, H s x k j * v j := by
        simp
      rw [hsA, hsB, two_mul]
    have h2 : (∑ k' : Fin N, Llin s x k' * (if k' = k then (1 : ℝ) else 0)) = Llin s x k := by
      simp
    rw [h1, h2]
    ring
  have hd2L₀ (k j : Fin N) :
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin N) ↦ velPartial L₀ t (γ t) u k) (deriv γ t)
          (EuclideanSpace.single j 1) = H t (γ t) k j := by
    let Λ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      ∑ j' : Fin N, H t (γ t) k j' • projE j'
    have hfd : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin N) ↦ velPartial L₀ t (γ t) u k) Λ (deriv γ t) := by
      have heq : (fun u : EuclideanSpace ℝ (Fin N) ↦ velPartial L₀ t (γ t) u k) =
          fun u ↦ Λ u + Llin t (γ t) k := by
        ext u; rw [hvel]; simp [Λ, projE]
      rw [heq]
      exact Λ.hasFDerivAt.add_const (Llin t (γ t) k)
    rw [hfd.fderiv]
    simp [Λ, projE, PiLp.single_apply]
  have hdAacc (n k j : Fin N) :
      fderiv ℝ (fun a' : Fin N → ℝ ↦ Aacc t (γ t, deriv γ t, a') n k)
          (fun j' ↦ deriv (deriv γ) t j') (Pi.single j 1) =
        C t (γ t, deriv γ t) n k j := by
    let Λ : (Fin N → ℝ) →L[ℝ] ℝ :=
      ∑ j' : Fin N, C t (γ t, deriv γ t) n k j' • ContinuousLinearMap.proj (R := ℝ) j'
    have hfd : HasFDerivAt (fun a' : Fin N → ℝ ↦ Aacc t (γ t, deriv γ t, a') n k)
        Λ (fun j' ↦ deriv (deriv γ) t j') := by
      have heq : (fun a' : Fin N → ℝ ↦ Aacc t (γ t, deriv γ t, a') n k) =
          fun a' ↦ Λ a' + A₀ t (γ t, deriv γ t) n k := by
        ext a'; rw [hAacc]; simp [Λ, mul_comm]
      rw [heq]
      exact Λ.hasFDerivAt.add_const (A₀ t (γ t, deriv γ t) n k)
    rw [hfd.fderiv]
    simp [Λ, Pi.single_apply]
  have hEL_exp (k : Fin N) :
      eulerLagrange L₀ γ t k =
        (∑ j : Fin N, H t (γ t) k j * deriv (deriv γ) t j) +
          (∑ j : Fin N, deriv (fun s ↦ H s (γ s) k j) t * deriv γ t j) +
          deriv (fun s ↦ Llin s (γ s) k) t -
          posPartial L₀ t (γ t) (deriv γ t) k := by
    rw [eulerLagrange_def]
    have hjet : HasDerivAt (fun s : ℝ ↦ (s, γ s)) (1, deriv γ t) t :=
      (hasDerivAt_id t).prodMk (hγ.differentiableAt two_ne_zero).hasDerivAt
    have hHd (j : Fin N) : DifferentiableAt ℝ (fun s ↦ H s (γ s) k j) t := by
      have h1 : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ H p.1 p.2 k j)
          (t, γ t) := hH_diff k j
      exact (h1.hasFDerivAt.comp_hasDerivAt t hjet).differentiableAt
    have hLd (j : Fin N) : DifferentiableAt ℝ (fun s ↦ Llin s (γ s) j) t := by
      have h1 : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ Llin p.1 p.2 j)
          (t, γ t) := hLlin_diff j
      exact (h1.hasFDerivAt.comp_hasDerivAt t hjet).differentiableAt
    have hdv (j : Fin N) : HasDerivAt (fun s ↦ deriv γ s j) (deriv (deriv γ) t j) t :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        ((hγ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
    have hsum_hd : HasDerivAt (fun s ↦ ∑ j : Fin N, H s (γ s) k j * deriv γ s j)
        (∑ j : Fin N,
          (deriv (fun s ↦ H s (γ s) k j) t * deriv γ t j +
            H t (γ t) k j * deriv (deriv γ) t j)) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hHd j).hasDerivAt.mul (hdv j)
    have hvel_eq : (fun s ↦ velPartial L₀ s (γ s) (deriv γ s) k) =
        (fun s ↦ ∑ j : Fin N, H s (γ s) k j * deriv γ s j) +
          (fun s ↦ Llin s (γ s) k) := by
      ext s; exact hvel s (γ s) (deriv γ s) k
    change deriv (fun s ↦ velPartial L₀ s (γ s) (deriv γ s) k) t -
        posPartial L₀ t (γ t) (deriv γ t) k = _
    rw [hvel_eq, deriv_add hsum_hd.differentiableAt (hLd k), hsum_hd.deriv,
      Finset.sum_add_distrib]
    ring
  have hvec : modifiedEulerLagrange A L₀ γ t = G *ᵥ (fun j ↦ deriv (deriv γ) t j) + f := by
    ext k
    rw [modifiedEulerLagrange_def]; dsimp only
    rw [hEL_exp k]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, G, determinacyMatrix_apply, hd2L₀,
      f, A]
    simp_rw [hdAacc, hAacc]
    have hC_sum :
        (∑ n : Fin N,
          ((∑ j : Fin N, C t (γ t, deriv γ t) n k j * deriv (deriv γ) t j) +
            A₀ t (γ t, deriv γ t) n k) * velPartial L₀ t (γ t) (deriv γ t) n) =
        (∑ j : Fin N,
          (∑ n : Fin N, C t (γ t, deriv γ t) n k j * velPartial L₀ t (γ t) (deriv γ t) n) *
            deriv (deriv γ) t j) +
        (∑ n : Fin N, A₀ t (γ t, deriv γ t) n k * velPartial L₀ t (γ t) (deriv γ t) n) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hC_sum]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  refine ⟨hvec, fun hG rhs ↦ ?_⟩
  have hiff := determinacy_solve_iff hG (fun j ↦ deriv (deriv γ) t j) (f - rhs)
  refine ⟨fun h ↦ hiff.mp ?_, fun h k ↦ ?_⟩
  · ext k
    have hk := congrFun hvec k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hk ⊢
    linarith [h k]
  · have hmul := hiff.mpr h
    have hk := congrFun hvec k
    have hmk := congrFun hmul k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hk hmk
    linarith

/-- Explicit counterexample showing the printed index order `G_{j k} = ∂²L₀/(∂v_j ∂v_k) -
∑_n (∂A_{n k}/∂a_j)(∂L₀/∂v_n)` (`main.tex:3321`) differs from the acceleration-coefficient matrix
`(G_true ẍ)_k` whenever the `A`-correction is non-symmetric: for `L₀ = ½(v₀² + v₁²) + v₀`,
`Aacc(x, v, a) = !![a₁, 0; 0, 0]`, and `γ(t) = (0, ½ t²)`, `determinacyMatrix *ᵥ acc = (-1, 1)`
matches `modifiedEulerLagrange A L₀ γ 0`, whereas the printed index order yields `(0, 1) ≠
  (-1, 1)`. -/
theorem determinacyMatrix_printed_transpose_counterexample :
    let L₀ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ xv ↦ (1 / 2 : ℝ) * (xv.2 0 ^ 2 + xv.2 1 ^ 2) + xv.2 0
    let Aacc : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ) →
        Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ p ↦ Matrix.of ![![p.2.2 1, 0], ![0, 0]]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![0, (1 / 2 : ℝ) * t ^ 2]
    let acc : Fin 2 → ℝ := fun j ↦ deriv (deriv γ) 0 j
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun s ↦ Aacc s (γ s, deriv γ s, fun j ↦ deriv (deriv γ) s j)
    let G := determinacyMatrix L₀ Aacc 0 (γ 0) (deriv γ 0) acc
    let G_printed : Matrix (Fin 2) (Fin 2) ℝ := Gᵀ
    modifiedEulerLagrange A L₀ γ 0 = G *ᵥ acc ∧
      modifiedEulerLagrange A L₀ γ 0 ≠ G_printed *ᵥ acc := by
  intro L₀ Aacc γ acc A G G_printed
  let H : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
  let Llin : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun _ _ ↦ ![1, 0]
  let C : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ n k j ↦
    if n = 0 ∧ k = 0 ∧ j = 1 then 1 else 0
  have hquad : ∀ t x v, L₀ t (x, v) =
      (1 / 2 : ℝ) * (∑ k : Fin 2, ∑ j : Fin 2, H t x k j * v k * v j) +
        (∑ k : Fin 2, Llin t x k * v k) + 0 := fun t x v ↦ by
    simp [L₀, H, Llin, Fin.sum_univ_two]; ring
  have hAeq : ∀ t x v a' n k,
      Aacc t (x, v, a') n k =
        (∑ j : Fin 2, C t (x, v) n k j * a' j) + (0 : Matrix (Fin 2) (Fin 2) ℝ) n k :=
    fun t x v a' n k ↦ by
      fin_cases n <;> fin_cases k <;> simp [Aacc, C]
  have hγ_cd : ContDiff ℝ 2 γ := by
    have heq : γ = fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ 2) • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext t k; fin_cases k <;> simp [γ, EuclideanSpace.single]
    rw [heq]
    exact (contDiff_const.mul (contDiff_id.pow 2)).smul contDiff_const
  obtain ⟨hvec, _⟩ := modifiedEulerLagrange_eq_determinacyMatrix_mulVec L₀ Aacc H Llin
    (fun _ _ ↦ 0) C (fun _ _ ↦ 0) hquad (fun _ _ k j ↦ by simp [H, Matrix.one_apply, eq_comm])
    hAeq (t := 0) hγ_cd.contDiffAt (fun _ _ ↦ differentiableAt_const _)
    (fun _ ↦ differentiableAt_const _)
  have hf0 : ∀ k : Fin 2,
      (∑ j : Fin 2, deriv (fun s ↦ H s (γ s) k j) 0 * deriv γ 0 j) +
        deriv (fun s ↦ Llin s (γ s) k) 0 -
        posPartial L₀ 0 (γ 0) (deriv γ 0) k -
        ∑ n : Fin 2, (0 : Matrix (Fin 2) (Fin 2) ℝ) n k * velPartial L₀ 0 (γ 0) (deriv γ 0) n = 0 :=
    fun k ↦ by
      fin_cases k <;> simp [H, Llin, posPartial_apply, L₀, fderiv_const_apply, zero_apply]
  have hf_zero : modifiedEulerLagrange A L₀ γ 0 = G *ᵥ acc := by
    ext k
    have hk := congrFun hvec k
    change modifiedEulerLagrange A L₀ γ 0 k = (G *ᵥ acc) k
    rw [hk]
    dsimp only [Pi.add_apply]
    rw [hf0 k, add_zero]
  have hacc : acc = ![0, 1] := by
    have heq : γ = fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ 2) • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext t k; fin_cases k <;> simp [γ, EuclideanSpace.single]
    have hd1 : deriv γ = fun t : ℝ ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext t k
      have h1 : HasDerivAt
          (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          (t • EuclideanSpace.single (1 : Fin 2) 1) t := by
        have hsc : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
        exact hsc.smul_const _
      rw [heq, h1.deriv]
    ext j
    change deriv (deriv γ) 0 j = ![0, 1] j
    rw [hd1]
    have hd2 : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const _
    rw [hd2.deriv]
    fin_cases j <;> simp [EuclideanSpace.single]
  have hG : G = Matrix.of ![![1, -1], ![0, 1]] := by
    have hγ0 : γ 0 = 0 := by ext k; fin_cases k <;> simp [γ]
    have hdγ0 : deriv γ 0 = 0 := by
      have heq : γ = fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ 2) • EuclideanSpace.single (1 : Fin 2) 1 := by
        ext t k; fin_cases k <;> simp [γ, EuclideanSpace.single]
      rw [heq]
      have h1 : HasDerivAt
          (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          ((0 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1) 0 := by
        have hsc : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ))
        exact hsc.smul_const _
      rw [h1.deriv, zero_smul]
    let projE : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun m ↦ EuclideanSpace.proj m
    have hvel_all : ∀ (u : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
        velPartial L₀ 0 0 u k = u k + ![1, 0] k := fun u k ↦ by
      have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ L₀ 0 (0, w))
          (u 0 • projE 0 + u 1 • projE 1 + projE 0) u := by
        have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ 2)
            ((2 * u 0) • projE 0) u := by
          simpa [two_mul, smul_smul, mul_comm, projE] using (projE 0).hasFDerivAt.pow 2
        have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2)
            ((2 * u 1) • projE 1) u := by
          simpa [two_mul, smul_smul, mul_comm, projE] using (projE 1).hasFDerivAt.pow 2
        refine (((h0.add h1).const_mul (1 / 2 : ℝ)).add (projE 0).hasFDerivAt).congr_fderiv ?_
        ext w; simp [projE]; ring
      rw [velPartial_apply, hfd.fderiv]
      fin_cases k <;> simp [projE, EuclideanSpace.single]
    have hvel0 : ∀ n : Fin 2, velPartial L₀ 0 0 0 n = ![1, 0] n := fun n ↦ by
      simpa using hvel_all 0 n
    have hd2 : ∀ k j : Fin 2,
        fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ velPartial L₀ 0 0 u k) 0
            (EuclideanSpace.single j 1) = (1 : Matrix (Fin 2) (Fin 2) ℝ) k j := fun k j ↦ by
      have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ velPartial L₀ 0 0 u k) =
          fun u ↦ projE k u + ![1, 0] k := by
        ext u; exact hvel_all u k
      rw [heq, ((projE k).hasFDerivAt.add_const _).fderiv]
      fin_cases k <;> fin_cases j <;> simp [projE, EuclideanSpace.single]
    have hdA : ∀ n k j : Fin 2,
        fderiv ℝ (fun a' : Fin 2 → ℝ ↦ Aacc 0 (0, 0, a') n k) acc (Pi.single j 1) =
          if n = 0 ∧ k = 0 ∧ j = 1 then 1 else 0 := fun n k j ↦ by
      fin_cases n <;> fin_cases k
      · have hfd : HasFDerivAt (fun a' : Fin 2 → ℝ ↦ Aacc 0 (0, 0, a') 0 0)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) acc :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
        change (fderiv ℝ (fun a' : Fin 2 → ℝ ↦ Aacc 0 (0, 0, a') 0 0) acc) (Pi.single j 1) = _
        rw [hfd.fderiv]; fin_cases j <;> simp
      · change (fderiv ℝ (fun a' : Fin 2 → ℝ ↦ (0 : ℝ)) acc) (Pi.single j 1) = _
        simp
      · change (fderiv ℝ (fun a' : Fin 2 → ℝ ↦ (0 : ℝ)) acc) (Pi.single j 1) = _
        simp
      · change (fderiv ℝ (fun a' : Fin 2 → ℝ ↦ (0 : ℝ)) acc) (Pi.single j 1) = _
        simp
    ext k j
    change determinacyMatrix L₀ Aacc 0 (γ 0) (deriv γ 0) acc k j = _
    rw [determinacyMatrix_apply, hγ0, hdγ0, hd2 k j]
    simp_rw [hvel0, hdA]
    fin_cases k <;> fin_cases j <;> simp
  refine ⟨hf_zero, fun hne ↦ ?_⟩
  have h0 := congrFun (hf_zero.symm.trans hne) 0
  change (G *ᵥ acc) 0 = (Gᵀ *ᵥ acc) 0 at h0
  rw [hG, hacc] at h0
  simp [Matrix.mulVec, dotProduct] at h0

end Determinacy

end Papers.arxiv_1402_5827
