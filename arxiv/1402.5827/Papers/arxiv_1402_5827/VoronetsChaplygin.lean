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

public import Papers.arxiv_1402_5827.Defs
public import Papers.arxiv_1402_5827.MainTheorems
public import Papers.arxiv_1402_5827.VoronetsDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Voronets and Chaplygin Systems

Formalization of Theorem 4 and Propositions 5 and 6 on generalized and classical Voronets and
Chaplygin nonholonomic systems (`arXiv:1402.5827v1`, Sec. 2 L572--709 and Sec. 8 L2769--3075)
under standard Lean axioms.

## Formalization notes
- Theorem 4 (L578) prints a spurious extra `\dot{\textbf{x}}` alongside `\dot{\textbf{y}}` in
  `\Phi_\alpha`, whereas Eqs. (65), (66), and (69) (`|W_1| = 1`) require
  `\Phi_\alpha(t, x, y, \dot{y})`.
- Eqs. (67) (L2786) and (21) (L638) flip the Chetaev sign for `L_α = ẋ_α - Φ_α`, so Eq. (21)
  carries `- ∑_j E_j(L_α) ∂L_j/∂ẏ_k` (`theorem_A0_eq_44_49_printed_sign_counterexample`).
- Proposition 5 (L650--663): `x`-dependence of `a_j(t, x)` in Eq. (22) adds
  `- ∑_α (∑_ν (∂a_α/∂x_ν) a_{ν k}) Ψ_α` (`proposition_aa1_omitted_term_counterexample`);
  `a_α = 0` yields the printed formula (`proposition_aa1_classical`, L2922).
- Eq. (78) (L3029) duplicates `∂L̃/∂ẋ_α` with `Ψ_α`; Eq. (79) (L3060, L3067) writes
  `∂L^*/∂ẋ_j` (`= 0`) instead of `∂L̃/∂ẋ_j`.
-/

public section
open Filter Function Matrix Set
open scoped ContDiff Topology
namespace Papers.arxiv_1402_5827
variable {s₁ s₂ : ℕ}
local notation "eSingle" => EuclideanSpace.single
local notation "eProj" => EuclideanSpace.proj
local notation "∂coord" => partialDeriv
local notation "vJac" => velocityJacobian
local notation "elMat" => eulerLagrangeMatrix
local notation "eLag" => eulerLagrange
local notation "vPart" => velPartial
local notation "pPart" => posPartial
local notation "cAdd" => Fin.castAdd
local notation "nAdd" => Fin.natAdd
local notation "cF" => ContinuousLinearMap.fst
local notation "cS" => ContinuousLinearMap.snd
local notation "xPt" => fstCoords
local notation "yPt" => sndCoords
local notation "vJX" => voronetsPosXPartial
local notation "vJY" => voronetsPosYPartial
local notation "vJV" => voronetsVelYPartial
local notation "vFam" => voronetsFamily
local notation "vCon" => voronetsConstraints
/-- Modified Euler--Lagrange equations (Eq. (12)) for `voronetsFamily Φ`. -/
noncomputable abbrev voronetsModELagEq (A : ℝ → Matrix (Fin (s₁ + s₂)) (Fin (s₁ + s₂)) ℝ)
    (L₀ : MechanicsFn s₁ s₂) (Φ : Fin s₁ → VoronetsFn s₁ s₂) (lam : Fin s₁ → ℝ → ℝ)
    (γ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ) : Prop :=
  ∀ ν : Fin (s₁ + s₂), modifiedEulerLagrange A L₀ γ t ν = ∑ α : Fin s₁, deriv (lam α) t *
    vPart (vFam Φ (Fin.castLE (Nat.le_add_right s₁ s₂) α)) t (γ t) (deriv γ t) ν
/-- Split `x`/`y`-block Voronets equations (Eq. (18)) with multiplier derivative `dlam`. -/
noncomputable abbrev voronetsSplitEq48 (L₀ : MechanicsFn s₁ s₂) (Φ : Fin s₁ → VoronetsFn s₁ s₂)
    (dlam : Fin s₁ → ℝ) (γ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ) : Prop :=
  (∀ j : Fin s₁, eLag L₀ γ t (cAdd s₂ j) = (∑ α : Fin s₁,
      eLag (vFam Φ (cAdd s₂ α)) γ t (cAdd s₂ j) * vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ α)) +
    dlam j) ∧
  (∀ k : Fin s₂, eLag L₀ γ t (nAdd s₁ k) = ∑ α : Fin s₁,
    (eLag (vFam Φ (cAdd s₂ α)) γ t (nAdd s₁ k) * vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ α) +
      dlam α * vPart (vFam Φ (cAdd s₂ α)) t (γ t) (deriv γ t) (nAdd s₁ k)))
/-- Nonholonomic Euler--Lagrange equation (Eqs. (19)/(20)) for `Ltilde` along `γ`. -/
noncomputable abbrev voronetsNonholonomicEq (Ltilde : MechanicsFn s₁ s₂)
    (Φ : Fin s₁ → VoronetsFn s₁ s₂) (γ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ) : Prop :=
  ∀ k : Fin s₂, eLag Ltilde γ t (nAdd s₁ k) = ∑ α : Fin s₁,
    eLag Ltilde γ t (cAdd s₂ α) * vPart (vFam Φ (cAdd s₂ α)) t (γ t) (deriv γ t) (nAdd s₁ k)
local notation "vNhEq" => voronetsNonholonomicEq
/-- **Theorem 4, Eq. (18).** Under `W₁ A = Ω₁`, `A(t) = Ω₁` and Eq. (12) splits
into the `x`-block and `y`-block equations (Eq. (18)). -/
theorem theorem_A0_eq_48 {A : ℝ → Matrix (Fin (s₁ + s₂)) (Fin (s₁ + s₂)) ℝ}
    {L₀ : MechanicsFn s₁ s₂} {Φ : Fin s₁ → VoronetsFn s₁ s₂} {lam : Fin s₁ → ℝ → ℝ}
    {γ : ℝ → PhaseVec (s₁ + s₂)} {t : ℝ}
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ
      (fun vy' ↦ Φ α t (xPt (γ t), yPt (γ t), vy')) (yPt (deriv γ t)))
    (hWA : vJac (vFam Φ) t (γ t) (deriv γ t) * A t = elMat (vFam Φ) γ t) :
    A t = elMat (vFam Φ) γ t ∧ (voronetsModELagEq A L₀ Φ lam γ t ↔
      voronetsSplitEq48 L₀ Φ (fun α ↦ deriv (lam α) t) γ t) := by
  have hA : A t = elMat (vFam Φ) γ t :=
    (theorem_A1 (L₀ := L₀) (Nat.le_add_right s₁ s₂) lam 0
      (by rw [voronetsW1_det_eq_one hΦ]; exact isUnit_one) hWA).1.trans
      (voronetsW1_inv_mul_omega1 hΦ)
  have hm (ν) : modifiedEulerLagrange A L₀ γ t ν = eLag L₀ γ t ν - ∑ α : Fin s₁,
      eLag (vFam Φ (cAdd s₂ α)) γ t ν * vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ α) := by
    rw [modifiedEulerLagrange_def]; dsimp only; rw [hA, Fin.sum_univ_add]; simp
  have hrhs (j : Fin s₁) : ∑ α : Fin s₁, deriv (lam α) t *
      vPart (vFam Φ (Fin.castLE (Nat.le_add_right s₁ s₂) α)) t (γ t) (deriv γ t) (cAdd s₂ j) =
      deriv (lam j) t := by
    simp only [voronetsFamily_castLE, velPartial_voronetsFamily_castAdd_castAdd (hΦ _)]
    rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
  refine ⟨hA, ⟨fun h ↦ ⟨fun j ↦ by have := h (cAdd s₂ j); rw [hm, hrhs] at this; linarith,
      fun k ↦ by have := h (nAdd s₁ k); rw [hm] at this
                 simp only [voronetsFamily_castLE, Finset.sum_add_distrib] at this ⊢; linarith⟩,
    fun ⟨h1, h2⟩ ν ↦ Fin.addCases (fun j ↦ by rw [hm, hrhs, h1 j]; ring) (fun k ↦ by
      rw [hm, h2 k]; simp only [voronetsFamily_castLE, Finset.sum_add_distrib]; ring) ν⟩⟩
section VoronetsRHSDefs
variable (L₀ Ltilde : MechanicsFn s₁ s₂) (Φ : Fin s₁ → VoronetsFn s₁ s₂)
  (γ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ) (z vz : PhaseVec (s₁ + s₂)) (zv : PhasePt (s₁ + s₂))
/-- Right-hand side of the multiplier-eliminated Voronets equations (Eq. (19)). -/
noncomputable abbrev voronetsPa3RHS (k : Fin s₂) : ℝ :=
  ∑ α : Fin s₁, (eLag (vFam Φ (cAdd s₂ α)) γ t (nAdd s₁ k) *
      vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ α) +
    (eLag L₀ γ t (cAdd s₂ α) - ∑ β : Fin s₁, eLag (vFam Φ (cAdd s₂ β)) γ t (cAdd s₂ α) *
        vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ β)) *
      vPart (vFam Φ (cAdd s₂ α)) t (γ t) (deriv γ t) (nAdd s₁ k))
/-- **Theorem 4, Eq. (19).** Eliminating `dlam` from Eq. (18). -/
theorem theorem_A0_eq_Pa3 :
    (∃ dlam : Fin s₁ → ℝ, voronetsSplitEq48 L₀ Φ dlam γ t) ↔
      ∀ k : Fin s₂, eLag L₀ γ t (nAdd s₁ k) = voronetsPa3RHS L₀ Φ γ t k :=
  ⟨fun ⟨dlam, h1, h2⟩ k ↦ (h2 k).trans (Finset.sum_congr rfl fun α _ ↦ by
      rw [show dlam α = eLag L₀ γ t (cAdd s₂ α) - ∑ β : Fin s₁, eLag (vFam Φ (cAdd s₂ β)) γ t
        (cAdd s₂ α) * vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ β) by linarith [h1 α]]),
    fun h ↦ ⟨fun α ↦ eLag L₀ γ t (cAdd s₂ α) - ∑ β : Fin s₁, eLag (vFam Φ (cAdd s₂ β)) γ t
      (cAdd s₂ α) * vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ β), fun _ ↦ by ring, h⟩⟩
/-- Velocity vector `(Φ(t, x, y, vy), vy)` obtained by substituting `ẋ_α = Φ_α`. -/
noncomputable def voronetsVelSubst : PhaseVec (s₁ + s₂) :=
  joinCoords (WithLp.toLp 2 fun α ↦ Φ α t (xPt z, yPt z, yPt vz)) (yPt vz)
@[simp, grind =] theorem voronetsVelSubst_castAdd (α : Fin s₁) :
    voronetsVelSubst Φ t z vz (cAdd s₂ α) = Φ α t (xPt z, yPt z, yPt vz) := by
  unfold voronetsVelSubst; simp
@[simp, grind =] theorem voronetsVelSubst_natAdd (k : Fin s₂) :
    voronetsVelSubst Φ t z vz (nAdd s₁ k) = yPt vz k := by unfold voronetsVelSubst; simp
@[simp] theorem sndCoords_voronetsVelSubst : yPt (voronetsVelSubst Φ t z vz) = yPt vz := by
  ext k; simp
/-- Restriction `Θ = L₀|_{L_1 = ... = L_{s₁} = 0}` (Eq. (72)). -/
noncomputable def voronetsRestricted : MechanicsFn s₁ s₂ :=
  fun t zv ↦ L₀ t (zv.1, voronetsVelSubst Φ t zv.1 zv.2)
@[simp, grind =] theorem voronetsRestricted_apply :
    voronetsRestricted L₀ Φ t zv = L₀ t (zv.1, voronetsVelSubst Φ t zv.1 zv.2) := by rfl
/-- Constrained Lagrangian `L^*(t, (x, y), (vx, vy)) = L̃(t, (x, y), (Φ(t, x, y, vy), vy))`. -/
noncomputable abbrev voronetsConstrainedLagrangian : MechanicsFn s₁ s₂ :=
  voronetsRestricted Ltilde Φ
/-- Constrained momentum `Ψ_α = (∂L̃/∂ẋ_α)|_{ẋ = Φ}` (Eq. (20)). -/
noncomputable def voronetsMomentum (α : Fin s₁) : ℝ :=
  vPart Ltilde t z (voronetsVelSubst Φ t z vz) (cAdd s₂ α)
@[simp, grind =] theorem voronetsMomentum_apply (α : Fin s₁) :
    voronetsMomentum Ltilde Φ t z vz α =
      vPart Ltilde t z (voronetsVelSubst Φ t z vz) (cAdd s₂ α) := by rfl
/-- Right-hand side of the generalized Voronets equations (Eq. (20)). -/
noncomputable abbrev voronetsEquationRHS (k : Fin s₂) : ℝ :=
  (∑ α : Fin s₁, (deriv (fun s ↦ vJV (Φ α) s (xPt (γ s)) (yPt (γ s)) (yPt (deriv γ s)) k) t -
      (vJY (Φ α) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) k +
        ∑ ν : Fin s₁, vJX (Φ α) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) ν *
          vJV (Φ ν) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) k)) *
      voronetsMomentum Ltilde Φ t (γ t) (deriv γ t) α) +
  ∑ ν : Fin s₁, pPart (voronetsConstrainedLagrangian Ltilde Φ) t (γ t) (deriv γ t) (cAdd s₂ ν) *
    vJV (Φ ν) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) k
end VoronetsRHSDefs
local notation "vPa3" => voronetsPa3RHS
local notation "vSub" => voronetsVelSubst
local notation "vRes" => voronetsRestricted
local notation "vCLag" => voronetsConstrainedLagrangian
local notation "vMom" => voronetsMomentum
/-- On the constraint zero locus `L_α = 0`, `voronetsVelSubst Φ t z vz = vz`. -/
theorem voronetsVelSubst_eq_self_of_constraints {Φ : Fin s₁ → VoronetsFn s₁ s₂}
    {t : ℝ} {z vz : PhaseVec (s₁ + s₂)} (hc : ∀ α : Fin s₁, vCon Φ α t (z, vz) = 0) :
    vSub Φ t z vz = vz := by
  ext i; refine Fin.addCases (fun α ↦ ?_) (fun _ ↦ by simp) i
  simp [sub_eq_zero.mp (by simpa [voronetsConstraints_apply] using hc α)]
section VoronetsChainRule
variable {L₀ Ltilde : MechanicsFn s₁ s₂} {Φ : Fin s₁ → VoronetsFn s₁ s₂}
  {t : ℝ} {z vz : PhaseVec (s₁ + s₂)} {γ : ℝ → PhaseVec (s₁ + s₂)}
private lemma voronetsVelSubst_eq_sum (t : ℝ) (z vz : PhaseVec (s₁ + s₂)) :
    vSub Φ t z vz =
      (∑ α : Fin s₁, inlS s₁ s₂ α (Φ α t (xPt z, yPt z, yPt vz))) + inrC s₁ s₂ (yPt vz) := by
  ext i; exact Fin.addCases
    (fun _ ↦ by simp [inlS_apply, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply,
      Fin.castAdd_inj])
    (fun k ↦ by simp [inlS_apply, Finset.sum_apply, EuclideanSpace.single,
      natAdd_ne_castAdd _ k]) i
private lemma inlS_sum_apply (s₂ : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin s₁ → E →L[ℝ] ℝ) (w : E) :
    (∀ α : Fin s₁, (∑ β, (inlS s₁ s₂ β).comp (f β)) w (cAdd s₂ α) = f α w) ∧
    (∀ m : Fin s₂, (∑ β, (inlS s₁ s₂ β).comp (f β)) w (nAdd s₁ m) = 0) :=
  ⟨fun _ ↦ by simp [inlS_apply, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply,
      Fin.castAdd_inj],
    fun m ↦ by simp [inlS_apply, Finset.sum_apply, EuclideanSpace.single,
      natAdd_ne_castAdd _ m]⟩
/-- `C^n` regularity of `voronetsRestricted L₀ Φ`. -/
theorem contDiffAt_voronetsRestricted {n : ℕ∞ω}
    (hL₀ : ContDiffAt ℝ n (uncurry L₀) (t, (z, vSub Φ t z vz)))
    (hΦ : ∀ α : Fin s₁, ContDiffAt ℝ n (uncurry (Φ α)) (t, (xPt z, yPt z, yPt vz))) :
    ContDiffAt ℝ n (uncurry (vRes L₀ Φ)) (t, (z, vz)) := by
  let pt := (t, (z, vz))
  have hvsub : ContDiffAt ℝ n (fun p : ℝ × PhasePt (s₁ + s₂) ↦ vSub Φ p.1 p.2.1 p.2.2) pt := by
    simp only [voronetsVelSubst_eq_sum]
    exact (ContDiffAt.sum fun α _ ↦ (inlS s₁ s₂ α).contDiff.contDiffAt.comp pt
      (ContDiffAt.comp pt (hΦ α) (voronetsJetCLM s₁ s₂).contDiff.contDiffAt)).add
      ((inrC s₁ s₂).contDiff.comp ((sndC s₁ s₂).contDiff.comp
        (contDiff_snd.comp contDiff_snd))).contDiffAt
  exact ContDiffAt.comp pt hL₀
    (contDiffAt_fst.prodMk ((contDiffAt_fst.comp pt contDiffAt_snd).prodMk hvsub))
/-- `voronetsRestricted` is independent of `ẋ_α`: `∂Θ/∂ẋ_α = 0`. -/
theorem velPartial_voronetsRestricted_castAdd {L₀ : MechanicsFn s₁ s₂}
    {Φ : Fin s₁ → VoronetsFn s₁ s₂} {t : ℝ} {z vz : PhaseVec (s₁ + s₂)}
    (hL₀ : DifferentiableAt ℝ (fun u ↦ L₀ t (z, u)) (vSub Φ t z vz))
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz))
    (α : Fin s₁) :
    vPart (vRes L₀ Φ) t z vz (cAdd s₂ α) = 0 := by
  have hsub : DifferentiableAt ℝ (fun vy ↦
      joinCoords (WithLp.toLp 2 fun β ↦ Φ β t (xPt z, yPt z, vy)) vy) (yPt vz) := by
    have hsum : (fun vy ↦ joinCoords (WithLp.toLp 2 fun β ↦ Φ β t (xPt z, yPt z, vy)) vy) =
        fun vy ↦ (∑ β : Fin s₁, inlS s₁ s₂ β (Φ β t (xPt z, yPt z, vy))) + inrC s₁ s₂ vy := by
      ext vy i; exact Fin.addCases
        (fun _ ↦ by simp [inlS_apply, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply,
          Fin.castAdd_inj])
        (fun m ↦ by simp [inlS_apply, Finset.sum_apply, EuclideanSpace.single,
          natAdd_ne_castAdd _ m]) i
    rw [hsum]
    exact (DifferentiableAt.fun_sum fun β _ ↦ (inlS s₁ s₂ β).differentiableAt.comp (yPt vz)
      (hΦ β)).add (inrC s₁ s₂).differentiableAt
  exact fderiv_sndCoords_single_castAdd (g := fun vy ↦
    L₀ t (z, joinCoords (WithLp.toLp 2 fun β ↦ Φ β t (xPt z, yPt z, vy)) vy)) (fun _ ↦ rfl)
    (DifferentiableAt.comp (yPt vz) (g := fun u ↦ L₀ t (z, u))
      (f := fun vy ↦ joinCoords (WithLp.toLp 2 fun β ↦ Φ β t (xPt z, yPt z, vy)) vy)
      hL₀ hsub) α
/-- Chain rule for `∂Θ/∂ẏ_k` (Eqs. (71)--(72)). -/
theorem velPartial_voronetsRestricted_natAdd
    (hL₀ : DifferentiableAt ℝ (fun u ↦ L₀ t (z, u)) (vSub Φ t z vz))
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz))
    (k : Fin s₂) :
    vPart (vRes L₀ Φ) t z vz (nAdd s₁ k) = vPart L₀ t z (vSub Φ t z vz) (nAdd s₁ k) -
      ∑ α : Fin s₁, vPart (vFam Φ (cAdd s₂ α)) t z vz (nAdd s₁ k) *
        vPart L₀ t z (vSub Φ t z vz) (cAdd s₂ α) := by
  let f (β : Fin s₁) :=
    (fderiv ℝ (fun vy' ↦ Φ β t (xPt z, yPt z, vy')) (yPt vz)).comp (sndC s₁ s₂)
  let D := (∑ β, (inlS s₁ s₂ β).comp (f β)) + (inrC s₁ s₂).comp (sndC s₁ s₂)
  have hsub : HasFDerivAt (fun u ↦ vSub Φ t z u) D vz := by
    simp only [voronetsVelSubst_eq_sum]
    exact (HasFDerivAt.fun_sum fun β _ ↦ (inlS s₁ s₂ β).hasFDerivAt.comp vz
      ((hΦ β).hasFDerivAt.comp vz (sndC s₁ s₂).hasFDerivAt)).add
      ((inrC s₁ s₂).hasFDerivAt.comp vz (sndC s₁ s₂).hasFDerivAt)
  rw [velPartial_apply, show (fun u ↦ vRes L₀ Φ t (z, u)) = (fun u ↦ L₀ t (z, u)) ∘
    (fun u ↦ vSub Φ t z u) from rfl, (hL₀.hasFDerivAt.comp vz hsub).fderiv,
    ContinuousLinearMap.comp_apply, fderiv_vel_eq_sum_velPartial, Fin.sum_univ_add]
  have hS := inlS_sum_apply s₂ f (eSingle (nAdd s₁ k) 1)
  have h1 (α) : D (eSingle (nAdd s₁ k) 1) (cAdd s₂ α) =
      -vPart (vFam Φ (cAdd s₂ α)) t z vz (nAdd s₁ k) := by
    dsimp only [D]; rw [add_apply, PiLp.add_apply, hS.1 α,
      velPartial_voronetsFamily_castAdd_natAdd (hΦ α) k, neg_neg]; simp [f, castAdd_ne_natAdd α k]
  have h2 (m) : D (eSingle (nAdd s₁ k) 1) (nAdd s₁ m) = if m = k then 1 else 0 := by
    dsimp only [D]; rw [add_apply, PiLp.add_apply, hS.2 m]; simp [EuclideanSpace.single, eq_comm]
  simp only [h1, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma fderiv_comp_pos_vel {g : PhaseVec (s₁ + s₂) → PhaseVec (s₁ + s₂)}
    (hL₀ : DifferentiableAt ℝ (uncurry L₀) (t, (z, g z))) (hg : DifferentiableAt ℝ g z)
    (w : PhaseVec (s₁ + s₂)) :
    fderiv ℝ (fun z' ↦ L₀ t (z', g z')) z w = fderiv ℝ (fun z' ↦ L₀ t (z', g z)) z w +
      fderiv ℝ (fun u' ↦ L₀ t (z, u')) (g z) (fderiv ℝ g z w) := by
  have hF : DifferentiableAt ℝ (L₀ t) (z, g z) :=
    hL₀.comp (z, g z) ((differentiableAt_const t).prodMk differentiableAt_id)
  have h0 : HasFDerivAt (fun z' ↦ L₀ t (z', g z')) _ z :=
    hF.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hg.hasFDerivAt)
  have h1 : HasFDerivAt (fun z' ↦ L₀ t (z', g z)) _ z :=
    hF.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (g z) z))
  have h2 : HasFDerivAt (fun u' ↦ L₀ t (z, u')) _ (g z) :=
    hF.hasFDerivAt.comp (g z) ((hasFDerivAt_const z (g z)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (g z)))
  rw [h0.fderiv, h1.fderiv, h2.fderiv]
  change fderiv ℝ (L₀ t) (z, g z) (w, fderiv ℝ g z w) =
    fderiv ℝ (L₀ t) (z, g z) (w, 0) + fderiv ℝ (L₀ t) (z, g z) (0, fderiv ℝ g z w)
  rw [← map_add]; congr 1; ext <;> simp
/-- Chain rule for `∂Θ/∂z_j` (Eqs. (71)--(72)). -/
theorem posPartial_voronetsRestricted
    (hL₀ : DifferentiableAt ℝ (uncurry L₀) (t, (z, vSub Φ t z vz)))
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ (uncurry (Φ α)) (t, (xPt z, yPt z, yPt vz)))
    (j : Fin (s₁ + s₂)) :
    pPart (vRes L₀ Φ) t z vz j = pPart L₀ t z (vSub Φ t z vz) j -
      ∑ α : Fin s₁, pPart (vFam Φ (cAdd s₂ α)) t z vz j *
        vPart L₀ t z (vSub Φ t z vz) (cAdd s₂ α) := by
  let f (β : Fin s₁) := fderiv ℝ (fun z' ↦ Φ β t (xPt z', yPt z', yPt vz)) z
  have hg : HasFDerivAt (fun z' ↦ vSub Φ t z' vz) (∑ β, (inlS s₁ s₂ β).comp (f β)) z := by
    simp only [voronetsVelSubst_eq_sum]
    simpa [f] using (HasFDerivAt.fun_sum fun α _ ↦ (inlS s₁ s₂ α).hasFDerivAt.comp z
      (differentiableAt_voronetsLift_pos (hΦ α)).hasFDerivAt).add_const (inrC s₁ s₂ (yPt vz))
  rw [posPartial_apply, show (fun z' ↦ vRes L₀ Φ t (z', vz)) = fun z' ↦ L₀ t (z', vSub Φ t z' vz)
    from rfl, fderiv_comp_pos_vel hL₀ hg.differentiableAt (eSingle j 1), ← posPartial_apply,
    hg.fderiv, fderiv_vel_eq_sum_velPartial, Fin.sum_univ_add]
  have hS := inlS_sum_apply s₂ f (eSingle j 1)
  have h1 (α) : (∑ β, (inlS s₁ s₂ β).comp (f β)) (eSingle j 1) (cAdd s₂ α) =
      -pPart (vFam Φ (cAdd s₂ α)) t z vz j := by
    rw [hS.1 α, posPartial_apply, fderiv_voronetsFamily_pos (hΦ α)]; simp [f]
  simp only [h1, hS.2, mul_zero, Finset.sum_const_zero, add_zero, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Theorem 4, Eq. (71).** Along a `C²` curve `γ`, Eq. (19) ↔ Eq. (71). -/
theorem theorem_A0_eq_488 (hγ : ContDiffAt ℝ 2 γ t)
    (hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hΦ : ∀ α : Fin s₁,
      ContDiffAt ℝ 2 (uncurry (Φ α)) (t, (xPt (γ t), yPt (γ t), yPt (deriv γ t))))
    (k : Fin s₂) :
    eLag L₀ γ t (nAdd s₁ k) = vPa3 L₀ Φ γ t k ↔
    deriv (fun s ↦ vPart L₀ s (γ s) (deriv γ s) (nAdd s₁ k) -
        ∑ α : Fin s₁, vPart (vFam Φ (cAdd s₂ α)) s (γ s) (deriv γ s) (nAdd s₁ k) *
          vPart L₀ s (γ s) (deriv γ s) (cAdd s₂ α)) t -
      (pPart L₀ t (γ t) (deriv γ t) (nAdd s₁ k) -
        ∑ α : Fin s₁, pPart (vFam Φ (cAdd s₂ α)) t (γ t) (deriv γ t) (nAdd s₁ k) *
          vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ α)) +
      (∑ α : Fin s₁, (pPart L₀ t (γ t) (deriv γ t) (cAdd s₂ α) -
          ∑ β : Fin s₁, pPart (vFam Φ (cAdd s₂ β)) t (γ t) (deriv γ t) (cAdd s₂ α) *
            vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ β)) *
        vPart (vFam Φ (cAdd s₂ α)) t (γ t) (deriv γ t) (nAdd s₁ k)) = 0 := by
  let vL (i) (s) := vPart L₀ s (γ s) (deriv γ s) i
  let vF (α) (s) := vPart (vFam Φ (cAdd s₂ α)) s (γ s) (deriv γ s) (nAdd s₁ k)
  have hdL (i) := ((contDiffAt_velPartial hγ hL₀ i).differentiableAt one_ne_zero).hasDerivAt
  have hdF (α) := ((contDiffAt_velPartial hγ (contDiffAt_voronetsFamily hΦ (cAdd s₂ α))
    (nAdd s₁ k)).differentiableAt one_ne_zero).hasDerivAt
  have hEL_x (β α) : eLag (vFam Φ (cAdd s₂ β)) γ t (cAdd s₂ α) =
      -pPart (vFam Φ (cAdd s₂ β)) t (γ t) (deriv γ t) (cAdd s₂ α) := by
    rw [eulerLagrange_voronetsFamily_castAdd_castAdd hγ ((hΦ β).of_le one_le_two) α,
      posPartial_voronetsFamily_castAdd_castAdd ((hΦ β).differentiableAt two_ne_zero) α, neg_neg]
  have hsum : HasDerivAt (fun s ↦ ∑ α : Fin s₁, vF α s * vL (cAdd s₂ α) s)
      (∑ α : Fin s₁, (deriv (vF α) t * vL (cAdd s₂ α) t + vF α t * deriv (vL (cAdd s₂ α)) t))
      t := HasDerivAt.fun_sum fun α _ ↦ (hdF α).mul (hdL (cAdd s₂ α))
  rw [show deriv (fun s ↦ vL (nAdd s₁ k) s - ∑ α, vF α s * vL (cAdd s₂ α) s) t =
      deriv (vL (nAdd s₁ k)) t - ∑ α, (deriv (vF α) t * vL (cAdd s₂ α) t +
        vF α t * deriv (vL (cAdd s₂ α)) t) from ((hdL (nAdd s₁ k)).sub hsum).deriv]
  dsimp only [voronetsPa3RHS, vL, vF]
  simp only [hEL_x, eulerLagrange_def, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, neg_mul]
  have hcomm (α : Fin s₁) := mul_comm (vF α t) (deriv (vL (cAdd s₂ α)) t)
  dsimp only [vL, vF] at hcomm; simp only [hcomm]; constructor <;> intro h <;> linarith
/-- **Theorem 4, Eq. (72).** Along a constrained `C²` curve `γ`, Eq. (19) ↔ Eq. (72)
for `Θ = voronetsRestricted L₀ Φ`. -/
theorem theorem_A0_eq_4488 (hγ : ContDiffAt ℝ 2 γ t)
    (hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)))
    (hΦ : ∀ α : Fin s₁,
      ContDiffAt ℝ 2 (uncurry (Φ α)) (t, (xPt (γ t), yPt (γ t), yPt (deriv γ t))))
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ α : Fin s₁, vCon Φ α s (γ s, deriv γ s) = 0) (k : Fin s₂) :
    eLag L₀ γ t (nAdd s₁ k) = vPa3 L₀ Φ γ t k ↔
    eLag (vRes L₀ Φ) γ t (nAdd s₁ k) + ∑ α : Fin s₁,
      pPart (vRes L₀ Φ) t (γ t) (deriv γ t) (cAdd s₂ α) *
        vPart (vFam Φ (cAdd s₂ α)) t (γ t) (deriv γ t) (nAdd s₁ k) = 0 := by
  rw [theorem_A0_eq_488 hγ hL₀ hΦ k]
  have hev_vel : (fun s ↦ vPart (vRes L₀ Φ) s (γ s) (deriv γ s) (nAdd s₁ k)) =ᶠ[𝓝 t]
      fun s ↦ vPart L₀ s (γ s) (deriv γ s) (nAdd s₁ k) - ∑ α : Fin s₁,
        vPart (vFam Φ (cAdd s₂ α)) s (γ s) (deriv γ s) (nAdd s₁ k) *
          vPart L₀ s (γ s) (deriv γ s) (cAdd s₂ α) := by
    filter_upwards [hconstr, (continuousAt_phaseJet hγ).eventually (hL₀.eventually (by simp)),
      eventually_all.mpr fun α ↦ (continuousAt_voronetsJet hγ).eventually
        ((hΦ α).eventually (by simp))] with s hc hsL hsΦ
    have hv := voronetsVelSubst_eq_self_of_constraints hc
    rw [velPartial_voronetsRestricted_natAdd
      (hv.symm ▸ differentiableAt_vel_of_uncurry (hsL.differentiableAt two_ne_zero))
      (fun α ↦ differentiableAt_voronets_vy ((hsΦ α).differentiableAt two_ne_zero)) k, hv]
  have hvt := voronetsVelSubst_eq_self_of_constraints hconstr.self_of_nhds
  have hdLt := hvt.symm ▸ hL₀.differentiableAt two_ne_zero
  have hdΦt := fun α ↦ (hΦ α).differentiableAt two_ne_zero
  rw [eulerLagrange_def]; dsimp only
  rw [hev_vel.deriv_eq, posPartial_voronetsRestricted hdLt hdΦt (nAdd s₁ k), hvt]
  simp_rw [posPartial_voronetsRestricted hdLt hdΦt (cAdd s₂ _), hvt]
/-- **Theorem 4, Eq. (20) (Voronets reduction).** `L₀ = L̃ - L^*` makes Eq. (19)
hold identically and gives equivalence to the generalized Voronets equations (Eq. (20)). -/
theorem theorem_A0_eq_C48 (hγ : ContDiffAt ℝ 2 γ t)
    (hLtilde : ContDiffAt ℝ 2 (uncurry Ltilde) (t, (γ t, deriv γ t)))
    (hΦ : ∀ α : Fin s₁,
      ContDiffAt ℝ 2 (uncurry (Φ α)) (t, (xPt (γ t), yPt (γ t), yPt (deriv γ t))))
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ α : Fin s₁, vCon Φ α s (γ s, deriv γ s) = 0) :
    let Lstar := vCLag Ltilde Φ
    let L₀ : MechanicsFn s₁ s₂ := fun s zv ↦ Ltilde s zv - Lstar s zv
    (∀ k : Fin s₂, eLag L₀ γ t (nAdd s₁ k) = vPa3 L₀ Φ γ t k) ∧
    (vNhEq Ltilde Φ γ t ↔
      ∀ k : Fin s₂, eLag Lstar γ t (nAdd s₁ k) = voronetsEquationRHS Ltilde Φ γ t k) := by
  intro Lstar L₀; have hvt := voronetsVelSubst_eq_self_of_constraints hconstr.self_of_nhds
  have hLstar : ContDiffAt ℝ 2 (uncurry Lstar) (t, (γ t, deriv γ t)) :=
    contDiffAt_voronetsRestricted (hvt.symm ▸ hLtilde) hΦ
  have hL₀ : ContDiffAt ℝ 2 (uncurry L₀) (t, (γ t, deriv γ t)) := hLtilde.sub hLstar
  have hθ0 : vRes L₀ Φ = fun _ _ ↦ 0 := by
    ext s ⟨z, vz⟩; simp [L₀, Lstar, voronetsRestricted_apply,
      show vSub Φ s z (vSub Φ s z vz) = vSub Φ s z vz by
        ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i]
  have hPa3 (k) : eLag L₀ γ t (nAdd s₁ k) = vPa3 L₀ Φ γ t k := by
    rw [theorem_A0_eq_4488 hγ hL₀ hΦ hconstr k, hθ0]; simp
  refine ⟨hPa3, forall_congr' fun k ↦ ?_⟩
  have hvL₀ (α) : vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ α) =
      vMom Ltilde Φ t (γ t) (deriv γ t) α := by
    dsimp only [L₀, Lstar]
    rw [velPartial_sub (differentiableAt_vel_of_uncurry (hLtilde.differentiableAt two_ne_zero))
      (differentiableAt_vel_of_uncurry (hLstar.differentiableAt two_ne_zero)),
      velPartial_voronetsRestricted_castAdd
        (hvt.symm ▸ differentiableAt_vel_of_uncurry (hLtilde.differentiableAt two_ne_zero))
        (fun β ↦ differentiableAt_voronets_vy ((hΦ β).differentiableAt two_ne_zero)),
      sub_zero, voronetsMomentum_apply, hvt]
  have hEL0_x (α) : eLag L₀ γ t (cAdd s₂ α) =
      eLag Ltilde γ t (cAdd s₂ α) + pPart Lstar t (γ t) (deriv γ t) (cAdd s₂ α) := by
    have hev_vLstar : (fun s ↦ vPart Lstar s (γ s) (deriv γ s) (cAdd s₂ α)) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hconstr, (continuousAt_phaseJet hγ).eventually (hLtilde.eventually (by simp)),
        eventually_all.mpr fun β ↦ (continuousAt_voronetsJet hγ).eventually
          ((hΦ β).eventually (by simp))] with s hc hsL hsΦ
      have hvs := voronetsVelSubst_eq_self_of_constraints hc
      exact velPartial_voronetsRestricted_castAdd
        (hvs.symm ▸ differentiableAt_vel_of_uncurry (hsL.differentiableAt two_ne_zero))
        (fun β ↦ differentiableAt_voronets_vy ((hsΦ β).differentiableAt two_ne_zero)) α
    rw [eulerLagrange_sub hγ hLtilde hLstar (cAdd s₂ α),
      show eLag Lstar γ t (cAdd s₂ α) = -pPart Lstar t (γ t) (deriv γ t) (cAdd s₂ α) by
        rw [eulerLagrange_def]; simp only [hev_vLstar.deriv_eq, deriv_const, zero_sub],
      sub_neg_eq_add]
  have hk := hPa3 k; rw [eulerLagrange_sub hγ hLtilde hLstar (nAdd s₁ k)] at hk
  dsimp only [voronetsPa3RHS, voronetsEquationRHS] at hk ⊢
  simp only [hvL₀, hEL0_x,
    fun β α ↦ eulerLagrange_voronetsFamily_castAdd_castAdd hγ ((hΦ β).of_le one_le_two) α,
    fun α ↦ eulerLagrange_voronetsFamily_castAdd_natAdd hγ ((hΦ α).of_le one_le_two) k,
    fun α ↦ velPartial_voronetsFamily_castAdd_natAdd
      (differentiableAt_voronets_vy ((hΦ α).differentiableAt two_ne_zero)) k,
    mul_neg, sub_mul, add_mul, neg_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, neg_mul, Finset.sum_mul] at hk ⊢
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun α β ↦
    vJX (Φ β) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) α *
    vMom Ltilde Φ t (γ t) (deriv γ t) β *
    vJV (Φ α) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) k)] at hk
  simp_rw [mul_right_comm _ (vMom Ltilde Φ t (γ t) (deriv γ t) _)] at hk
  constructor <;> intro h <;> linarith
end VoronetsChainRule
/-- Chetaev's condition for `voronetsConstraints Φ` (`δx_α = -∑_k (∂L_α/∂ẏ_k) δy_k`). -/
theorem voronets_chetaevCondition_iff {Φ : Fin s₁ → VoronetsFn s₁ s₂} {t : ℝ}
    {z vz w : PhaseVec (s₁ + s₂)} (hΦ : ∀ α : Fin s₁,
      DifferentiableAt ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz)) :
    ChetaevCondition (vCon Φ) t z vz w ↔ ∀ α : Fin s₁, xPt w α =
      -∑ k : Fin s₂, vPart (vFam Φ (cAdd s₂ α)) t z vz (nAdd s₁ k) * yPt w k := by
  rw [chetaevCondition_iff]; refine forall_congr' fun α ↦ ?_; rw [Fin.sum_univ_add]
  simp only [velPartial_voronetsFamily_castAdd_castAdd (hΦ α), ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, fstCoords_apply, sndCoords_apply]
  constructor <;> intro h <;> linarith
/-- **Theorem 4, Eq. (21) (transpositional relations).** Under `W₁ A = Ω₁` and
Chetaev's condition, `SatisfiesTranspositionalRel A δz δvz t` gives Eq. (21) (with
`- ∑_j E_j(L_α) ∂L_j/∂ẏ_k = + ∑_j E_j(L_α) ∂Φ_j/∂ẏ_k`) and `δẏ_m - (δy_m)' = 0`. -/
theorem theorem_A0_eq_49 {A : ℝ → Matrix (Fin (s₁ + s₂)) (Fin (s₁ + s₂)) ℝ}
    {Φ : Fin s₁ → VoronetsFn s₁ s₂} {γ δz δvz : ℝ → PhaseVec (s₁ + s₂)} {t : ℝ}
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ
      (fun vy' ↦ Φ α t (xPt (γ t), yPt (γ t), vy')) (yPt (deriv γ t)))
    (hWA : vJac (vFam Φ) t (γ t) (deriv γ t) * A t = elMat (vFam Φ) γ t)
    (hChet : ChetaevCondition (vCon Φ) t (γ t) (deriv γ t) (δz t)) :
    (SatisfiesTranspositionalRel A δz δvz t ↔
      (∀ α : Fin s₁, transpositionalDefect δz δvz t (cAdd s₂ α) =
        ∑ k : Fin s₂, ((-∑ j : Fin s₁, eLag (vFam Φ (cAdd s₂ α)) γ t (cAdd s₂ j) *
            vPart (vFam Φ (cAdd s₂ j)) t (γ t) (deriv γ t) (nAdd s₁ k)) +
          eLag (vFam Φ (cAdd s₂ α)) γ t (nAdd s₁ k)) * yPt (δz t) k) ∧
      (∀ m : Fin s₂, transpositionalDefect δz δvz t (nAdd s₁ m) = 0)) ∧
    (∀ (α : Fin s₁) (k : Fin s₂),
      -∑ j : Fin s₁, eLag (vFam Φ (cAdd s₂ α)) γ t (cAdd s₂ j) *
          vPart (vFam Φ (cAdd s₂ j)) t (γ t) (deriv γ t) (nAdd s₁ k) =
        ∑ j : Fin s₁, eLag (vFam Φ (cAdd s₂ α)) γ t (cAdd s₂ j) *
          vJV (Φ j) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) k) := by
  have hA : A t = elMat (vFam Φ) γ t :=
    ((matrix_mul_eq_iff_eq_inv_mul (by rw [voronetsW1_det_eq_one hΦ]; exact isUnit_one)).mp
      hWA).trans (voronetsW1_inv_mul_omega1 hΦ)
  have hrow_x (α : Fin s₁) : ((elMat (vFam Φ) γ t) *ᵥ (δz t).ofLp) (cAdd s₂ α) =
      ∑ k : Fin s₂, ((-∑ j : Fin s₁, eLag (vFam Φ (cAdd s₂ α)) γ t (cAdd s₂ j) *
            vPart (vFam Φ (cAdd s₂ j)) t (γ t) (deriv γ t) (nAdd s₁ k)) +
          eLag (vFam Φ (cAdd s₂ α)) γ t (nAdd s₁ k)) * yPt (δz t) k := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    have hδx_eq : ∀ j : Fin s₁, (δz t).ofLp (cAdd s₂ j) =
        -∑ k : Fin s₂, vPart (vFam Φ (cAdd s₂ j)) t (γ t) (deriv γ t) (nAdd s₁ k) *
          yPt (δz t) k := fun j ↦ by
      simpa [fstCoords_apply] using (voronets_chetaevCondition_iff hΦ).mp hChet j
    have hδy_eq : ∀ m : Fin s₂, (δz t).ofLp (nAdd s₁ m) = (yPt (δz t)).ofLp m := fun _ ↦ rfl
    simp only [eulerLagrangeMatrix_apply, hδx_eq, hδy_eq, mul_neg, Finset.mul_sum,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow_y (m : Fin s₂) : ((elMat (vFam Φ) γ t) *ᵥ (δz t).ofLp) (nAdd s₁ m) = 0 := by
    simp [Matrix.mulVec, dotProduct]
  refine ⟨by simp only [satisfiesTranspositionalRel_def, hA]; exact
      ⟨fun h ↦ ⟨fun α ↦ (h _).trans (hrow_x α), fun m ↦ (h _).trans (hrow_y m)⟩,
        fun ⟨h1, h2⟩ i ↦ Fin.addCases (fun α ↦ (h1 α).trans (hrow_x α).symm)
          (fun m ↦ (h2 m).trans (hrow_y m).symm) i⟩, fun α k ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [velPartial_voronetsFamily_castAdd_natAdd (hΦ j) k]; ring⟩
/-- **Theorem 4 (combined statement).** Packages `|W₁| = 1`, `A(t) = Ω₁`,
Eq. (18), and the Voronets reduction (Eq. (20)). -/
theorem theorem_A0 {A : ℝ → Matrix (Fin (s₁ + s₂)) (Fin (s₁ + s₂)) ℝ}
    {L₀ Ltilde : MechanicsFn s₁ s₂} {Φ : Fin s₁ → VoronetsFn s₁ s₂} {lam : Fin s₁ → ℝ → ℝ}
    {γ : ℝ → PhaseVec (s₁ + s₂)} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hLtilde : ContDiffAt ℝ 2 (uncurry Ltilde) (t, (γ t, deriv γ t)))
    (hΦ : ∀ α : Fin s₁,
      ContDiffAt ℝ 2 (uncurry (Φ α)) (t, (xPt (γ t), yPt (γ t), yPt (deriv γ t))))
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ α : Fin s₁, vCon Φ α s (γ s, deriv γ s) = 0)
    (hWA : vJac (vFam Φ) t (γ t) (deriv γ t) * A t = elMat (vFam Φ) γ t) :
    (vJac (vFam Φ) t (γ t) (deriv γ t)).det = 1 ∧ A t = elMat (vFam Φ) γ t ∧
    (voronetsModELagEq A L₀ Φ lam γ t ↔
      voronetsSplitEq48 L₀ Φ (fun α ↦ deriv (lam α) t) γ t) ∧
    (vNhEq Ltilde Φ γ t ↔ ∀ k : Fin s₂,
      eLag (vCLag Ltilde Φ) γ t (nAdd s₁ k) = voronetsEquationRHS Ltilde Φ γ t k) := by
  have hdΦ := fun α ↦ differentiableAt_voronets_vy ((hΦ α).differentiableAt two_ne_zero)
  obtain ⟨hA, h48⟩ := theorem_A0_eq_48 (L₀ := L₀) (lam := lam) hdΦ hWA
  exact ⟨voronetsW1_det_eq_one hdΦ, hA, h48, (theorem_A0_eq_C48 hγ hLtilde hΦ hconstr).2⟩
/-- **Counterexample to the printed sign in Eqs. (67) and (21).**
`Φ_0 = x_0 + vy_0`, `γ(s) = (1, -s)`, `δz = (1, 1)`, `δvz = (1, 0)` witness the sign reversal. -/
theorem theorem_A0_eq_44_49_printed_sign_counterexample :
    ∃ (Φ : Fin 1 → VoronetsFn 1 1) (A : ℝ → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)
      (γ δz δvz : ℝ → PhaseVec (1 + 1)),
      (∀ α : Fin 1, ContDiff ℝ 2 (uncurry (Φ α))) ∧ ContDiff ℝ 2 γ ∧ ContDiff ℝ 2 δz ∧
      ContDiff ℝ 2 δvz ∧ (∀ s : ℝ, ∀ α : Fin 1, vCon Φ α s (γ s, deriv γ s) = 0) ∧
      vJac (vFam Φ) 0 (γ 0) (deriv γ 0) * A 0 = elMat (vFam Φ) γ 0 ∧
      ChetaevCondition (vCon Φ) 0 (γ 0) (deriv γ 0) (δz 0) ∧
      SatisfiesTranspositionalRel A δz δvz 0 ∧
      xPt (δz 0) 0 - (∑ j : Fin 1, vPart (vFam Φ (cAdd 1 0)) 0 (γ 0) (deriv γ 0) (nAdd 1 j) *
        yPt (δz 0) j) ≠ 0 ∧
      transpositionalDefect δz δvz 0 (cAdd 1 0) ≠
        ∑ k : Fin 1, ((∑ j : Fin 1, eLag (vFam Φ (cAdd 1 0)) γ 0 (cAdd 1 j) *
            vPart (vFam Φ (cAdd 1 j)) 0 (γ 0) (deriv γ 0) (nAdd 1 k)) +
          eLag (vFam Φ (cAdd 1 0)) γ 0 (nAdd 1 k)) * yPt (δz 0) k := by
  let P₀ : PhaseVec 1 →L[ℝ] ℝ := eProj 0; let e₀ : PhaseVec 1 := eSingle 0 1
  let Φ : Fin 1 → VoronetsFn 1 1 := fun _ _ q ↦ P₀ q.1 + P₀ q.2.2
  let γ : ℝ → PhaseVec (1 + 1) := fun s ↦ inlC 1 1 e₀ + (-s) • inrC 1 1 e₀
  let δz : ℝ → PhaseVec (1 + 1) := fun _ ↦ joinCoords e₀ e₀
  let δvz : ℝ → PhaseVec (1 + 1) := fun _ ↦ joinCoords e₀ 0
  have hΦ_cd (α : Fin 1) : ContDiff ℝ 2 (uncurry (Φ α)) :=
    (P₀.contDiff.comp (contDiff_fst.comp contDiff_snd)).add
      (P₀.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.neg.smul contDiff_const)
  have hγ_d (s) : deriv γ s = -inrC 1 1 e₀ := by
    simpa [γ] using ((hasDerivAt_const s (inlC 1 1 e₀)).add
      ((hasDerivAt_id s).neg.smul_const (inrC 1 1 e₀))).deriv
  have hvy (s x y vy) : vJV (Φ 0) s x y vy 0 = 1 := by
    rw [voronetsVelYPartial_apply, show (fun v ↦ Φ 0 s (x, y, v)) = (fun _ ↦ P₀ x) + ⇑P₀ from rfl,
      ((hasFDerivAt_const (P₀ x) vy).add P₀.hasFDerivAt).fderiv]; simp [P₀, EuclideanSpace.single]
  have hx (s x y vy) : vJX (Φ 0) s x y vy 0 = 1 := by
    rw [voronetsPosXPartial_apply, show (fun u ↦ Φ 0 s (u, y, vy)) = ⇑P₀ + fun _ ↦ P₀ vy from rfl,
      (P₀.hasFDerivAt.add (hasFDerivAt_const (P₀ vy) x)).fderiv]; simp [P₀, EuclideanSpace.single]
  have hdΦ0 (α : Fin 1) : DifferentiableAt ℝ
      (fun vy' ↦ Φ α 0 (xPt (γ 0), yPt (γ 0), vy')) (yPt (deriv γ 0)) :=
    differentiableAt_voronets_vy ((hΦ_cd α).contDiffAt.differentiableAt two_ne_zero)
  have hvel01 : vPart (vFam Φ (cAdd 1 0)) 0 (γ 0) (deriv γ 0) (nAdd 1 0) = -1 := by
    rw [velPartial_voronetsFamily_castAdd_natAdd (hdΦ0 0) 0, hvy]
  have hEL00 : eLag (vFam Φ (cAdd 1 0)) γ 0 (cAdd 1 0) = 1 := by
    rw [eulerLagrange_voronetsFamily_castAdd_castAdd hγ_cd.contDiffAt
      ((hΦ_cd 0).contDiffAt.of_le one_le_two) 0, hx]
  have hEL01 : eLag (vFam Φ (cAdd 1 0)) γ 0 (nAdd 1 0) = 0 := by
    rw [eulerLagrange_voronetsFamily_castAdd_natAdd hγ_cd.contDiffAt
      ((hΦ_cd 0).contDiffAt.of_le one_le_two) 0, voronetsPosYPartial_apply]
    simp only [hvy, deriv_const, neg_zero, zero_add]; simp [Φ]
  have hWA : vJac (vFam Φ) 0 (γ 0) (deriv γ 0) * elMat (vFam Φ) γ 0 = elMat (vFam Φ) γ 0 :=
    (matrix_mul_eq_iff_eq_inv_mul (by rw [voronetsW1_det_eq_one hdΦ0]; exact isUnit_one)).mpr
      (voronetsW1_inv_mul_omega1 hdΦ0).symm
  have hChet : ChetaevCondition (vCon Φ) 0 (γ 0) (deriv γ 0) (δz 0) :=
    (voronets_chetaevCondition_iff hdΦ0).mpr fun α ↦ by
      rw [Subsingleton.elim α 0, Fin.sum_univ_one, hvel01]; simp [δz, e₀, EuclideanSpace.single]
  have hdef (i) : transpositionalDefect δz δvz 0 i = δvz 0 i := by
    rw [transpositionalDefect_apply]; simp [δz]
  refine ⟨Φ, elMat (vFam Φ) γ, γ, δz, δvz, hΦ_cd, hγ_cd, contDiff_const, contDiff_const,
    fun s α ↦ by
      rw [Subsingleton.elim α 0, voronetsConstraints_apply, hγ_d s]
      simp only [γ, Φ, P₀, PiLp.proj_apply, PiLp.neg_apply, inlC_apply, inrC_apply,
        fstCoords_apply, sndCoords_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hz0 : (joinCoords (0 : PhaseVec 1) e₀ : PhaseVec (1 + 1)) (cAdd 1 (0 : Fin 1)) = 0 :=
        joinCoords_castAdd (0 : PhaseVec 1) e₀ (0 : Fin 1)
      have hz1 : (joinCoords (0 : PhaseVec 1) e₀ : PhaseVec (1 + 1)) (nAdd 1 (0 : Fin 1)) = 1 := by
        rw [joinCoords_natAdd]; simp [e₀, EuclideanSpace.single]
      have hx0 : (joinCoords e₀ (0 : PhaseVec 1) : PhaseVec (1 + 1)) (cAdd 1 (0 : Fin 1)) = 1 := by
        rw [joinCoords_castAdd]; simp [e₀, EuclideanSpace.single]
      change -(joinCoords (0 : PhaseVec 1) e₀ (cAdd 1 (0 : Fin 1))) -
        ((joinCoords e₀ (0 : PhaseVec 1) (cAdd 1 (0 : Fin 1)) +
          -s * joinCoords (0 : PhaseVec 1) e₀ (cAdd 1 (0 : Fin 1))) +
          -(joinCoords (0 : PhaseVec 1) e₀ (nAdd 1 (0 : Fin 1)))) = 0
      rw [hz0, hz1, hx0]; ring,
    hWA, hChet, (theorem_A0_eq_49 hdΦ0 hWA hChet).1.mpr ⟨fun α ↦ by
        rw [Subsingleton.elim α 0, Fin.sum_univ_one, Fin.sum_univ_one, hdef, hEL00, hvel01, hEL01]
        simp [δvz, δz, e₀, EuclideanSpace.single],
      fun m ↦ by rw [Subsingleton.elim m 0, hdef]; exact joinCoords_natAdd e₀ 0 0⟩,
    by rw [Fin.sum_univ_one, hvel01]; simp [δz, e₀, EuclideanSpace.single],
    by rw [Fin.sum_univ_one, Fin.sum_univ_one, hdef, hEL00, hvel01, hEL01]
       simp [δvz, δz, e₀, EuclideanSpace.single]; norm_num⟩
/-! ### 4. Proposition 5: Rheonomic Affine and Classical Voronets Equations -/
/-- Rheonomic affine Voronets constraint `Φ_α = ∑_m a_{α m}(t, x, y) ẏ_m + a₀_α(t, x)`
(Eq. (22)). -/
noncomputable def voronetsAffineConstraint
    (a : Fin s₁ → Fin s₂ → ℝ → PhaseVec s₁ × PhaseVec s₂ → ℝ)
    (a₀ : Fin s₁ → ℝ → PhaseVec s₁ → ℝ) : Fin s₁ → VoronetsFn s₁ s₂ :=
  fun α t q ↦ (∑ m : Fin s₂, a α m t (q.1, q.2.1) * q.2.2 m) + a₀ α t q.1
local notation "vAff" => voronetsAffineConstraint
section VoronetsAffine
variable (a : Fin s₁ → Fin s₂ → ℝ → PhaseVec s₁ × PhaseVec s₂ → ℝ)
  (a₀ : Fin s₁ → ℝ → PhaseVec s₁ → ℝ)
@[simp, grind =] theorem voronetsAffineConstraint_apply (α : Fin s₁) (t : ℝ) (q : VorPt s₁ s₂) :
    vAff a a₀ α t q = (∑ m : Fin s₂, a α m t (q.1, q.2.1) * q.2.2 m) + a₀ α t q.1 := by rfl
theorem voronetsVelYPartial_voronetsAffineConstraint (α : Fin s₁) (t : ℝ)
    (x : PhaseVec s₁) (y vy : PhaseVec s₂) (k : Fin s₂) :
    vJV (vAff a a₀ α) t x y vy k = a α k t (x, y) := by
  let L : PhaseVec s₂ →L[ℝ] ℝ := ∑ m, (a α m t (x, y)) • (eProj m : PhaseVec s₂ →L[ℝ] ℝ)
  rw [voronetsVelYPartial_apply,
    show (fun vy' ↦ vAff a a₀ α t (x, y, vy')) = fun vy' ↦ L vy' + a₀ α t x by ext vy'; simp [L],
    (L.hasFDerivAt.add_const (a₀ α t x)).fderiv]
  simp [L, PiLp.proj_apply, EuclideanSpace.single, eq_comm]
end VoronetsAffine
/-- Classical Voronets right-hand side (Eq. (22)) without the `∂a₀/∂x_ν` correction. -/
noncomputable abbrev voronetsClassicalRHS (Ltilde : MechanicsFn s₁ s₂)
    (a : Fin s₁ → Fin s₂ → ℝ → PhaseVec s₁ × PhaseVec s₂ → ℝ)
    (a₀ : Fin s₁ → ℝ → PhaseVec s₁ → ℝ) (γ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ) (k : Fin s₂) : ℝ :=
  let Φ := vAff a a₀; let x := xPt (γ t); let y := yPt (γ t)
  (∑ α : Fin s₁, (deriv (fun s ↦ a α k s (xPt (γ s), yPt (γ s))) t -
      ∑ m : Fin s₂, (∂coord (fun y' ↦ a α m t (x, y')) y k +
        ∑ ν : Fin s₁, ∂coord (fun x' ↦ a α m t (x', y)) x ν * a ν k t (x, y)) *
        yPt (deriv γ t) m) * vMom Ltilde Φ t (γ t) (deriv γ t) α) +
  ∑ ν : Fin s₁, pPart (vCLag Ltilde Φ) t (γ t) (deriv γ t) (cAdd s₂ ν) * a ν k t (x, y)
private lemma hasFDerivAt_sum_mul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin s₂ → E → ℝ} {c : Fin s₂ → ℝ} {u : E} (hf : ∀ m, DifferentiableAt ℝ (f m) u) :
    HasFDerivAt (fun x ↦ ∑ m : Fin s₂, f m x * c m) (∑ m : Fin s₂, c m • fderiv ℝ (f m) u) u :=
  HasFDerivAt.fun_sum fun m _ ↦ by
    convert ((hf m).hasFDerivAt.const_mul (c m)) using 1; ext x; exact mul_comm _ _
section VoronetsAffineTheorems
variable {a : Fin s₁ → Fin s₂ → ℝ → PhaseVec s₁ × PhaseVec s₂ → ℝ}
  {a₀ : Fin s₁ → ℝ → PhaseVec s₁ → ℝ} {α : Fin s₁} {t : ℝ} {x : PhaseVec s₁} {y vy : PhaseVec s₂}
theorem contDiffAt_voronetsAffineConstraint {n : ℕ∞ω}
    (ha : ∀ m : Fin s₂, ContDiffAt ℝ n (uncurry (a α m)) (t, (x, y)))
    (ha₀ : ContDiffAt ℝ n (uncurry (a₀ α)) (t, x)) :
    ContDiffAt ℝ n (uncurry (vAff a a₀ α)) (t, (x, y, vy)) := by
  let p := (t, (x, y, vy))
  let πxy : (ℝ × VorPt s₁ s₂) → (ℝ × PhaseVec s₁ × PhaseVec s₂) := fun q ↦ (q.1, (q.2.1, q.2.2.1))
  have hπxy : ContDiff ℝ n πxy := contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  have h1 : ContDiffAt ℝ n (fun q : ℝ × VorPt s₁ s₂ ↦
      ∑ m : Fin s₂, uncurry (a α m) (πxy q) * (eProj m : PhaseVec s₂ →L[ℝ] ℝ) q.2.2.2) p :=
    ContDiffAt.sum fun m _ ↦
      (ContDiffAt.comp (f := πxy) (g := uncurry (a α m)) p (ha m) hπxy.contDiffAt).mul
        (((eProj m : PhaseVec s₂ →L[ℝ] ℝ).contDiff.comp
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffAt)
  exact h1.add (ContDiffAt.comp p ha₀
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt)
theorem voronetsPosYPartial_voronetsAffineConstraint
    (ha : ∀ m : Fin s₂, DifferentiableAt ℝ (fun y' ↦ a α m t (x, y')) y) (k : Fin s₂) :
    vJY (vAff a a₀ α) t x y vy k =
      ∑ m : Fin s₂, ∂coord (fun y' ↦ a α m t (x, y')) y k * vy m := by
  rw [voronetsPosYPartial_apply]; simp only [voronetsAffineConstraint_apply]
  rw [((hasFDerivAt_sum_mul_const (c := vy) ha).add_const (a₀ α t x)).fderiv]; simp [mul_comm]
theorem voronetsPosXPartial_voronetsAffineConstraint
    (ha : ∀ m : Fin s₂, DifferentiableAt ℝ (fun x' ↦ a α m t (x', y)) x)
    (ha₀ : DifferentiableAt ℝ (a₀ α t) x) (ν : Fin s₁) :
    vJX (vAff a a₀ α) t x y vy ν =
      (∑ m : Fin s₂, ∂coord (fun x' ↦ a α m t (x', y)) x ν * vy m) + ∂coord (a₀ α t) x ν := by
  rw [voronetsPosXPartial_apply]; simp only [voronetsAffineConstraint_apply]
  rw [show (fun x' ↦ (∑ m, a α m t (x', y) * vy m) + a₀ α t x') =
    (fun x' ↦ ∑ m, a α m t (x', y) * vy m) + a₀ α t from rfl,
    ((hasFDerivAt_sum_mul_const (c := vy) ha).add ha₀.hasFDerivAt).fderiv]; simp [mul_comm]
/-- **Proposition 5 (rheonomic affine specialization, Eq. (22)).**
For `Φ_α = ∑_m a_{α m}(t, x, y) ẏ_m + a₀_α(t, x)`, Eq. (20) carries the extra affine
term `- ∑_α (∑_ν (∂a₀_α/∂x_ν) a_{ν k}) Ψ_α`. -/
theorem proposition_aa1_rheonomic {Ltilde : MechanicsFn s₁ s₂} {γ : ℝ → PhaseVec (s₁ + s₂)}
    (hγ : ContDiffAt ℝ 2 γ t) (hLtilde : ContDiffAt ℝ 2 (uncurry Ltilde) (t, (γ t, deriv γ t)))
    (ha : ∀ α m, ContDiffAt ℝ 2 (uncurry (a α m)) (t, (xPt (γ t), yPt (γ t))))
    (ha₀ : ∀ α, ContDiffAt ℝ 2 (uncurry (a₀ α)) (t, xPt (γ t)))
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ α : Fin s₁, vCon (vAff a a₀) α s (γ s, deriv γ s) = 0) :
    let Φ := vAff a a₀; let x := xPt (γ t); let y := yPt (γ t)
    vNhEq Ltilde Φ γ t ↔ ∀ k : Fin s₂, eLag (vCLag Ltilde Φ) γ t (nAdd s₁ k) =
      voronetsClassicalRHS Ltilde a a₀ γ t k -
        ∑ α : Fin s₁, (∑ ν : Fin s₁, ∂coord (a₀ α t) x ν * a ν k t (x, y)) *
          vMom Ltilde Φ t (γ t) (deriv γ t) α := by
  intro Φ x y
  rw [(theorem_A0_eq_C48 hγ hLtilde (fun α ↦ contDiffAt_voronetsAffineConstraint (ha α) (ha₀ α))
    hconstr).2]; refine forall_congr' fun k ↦ Iff.of_eq (congrArg _ ?_)
  have hax (α m) : DifferentiableAt ℝ (fun x' ↦ a α m t (x', y)) x :=
    ((ha α m).differentiableAt two_ne_zero).comp (f := fun x' ↦ (t, (x', y))) x
      ((differentiableAt_const t).prodMk (differentiableAt_id.prodMk (differentiableAt_const y)))
  have hay (α m) : DifferentiableAt ℝ (fun y' ↦ a α m t (x, y')) y :=
    ((ha α m).differentiableAt two_ne_zero).comp (f := fun y' ↦ (t, (x, y'))) y
      ((differentiableAt_const t).prodMk ((differentiableAt_const x).prodMk differentiableAt_id))
  have ha₀x (α) : DifferentiableAt ℝ (a₀ α t) x := ((ha₀ α).differentiableAt two_ne_zero).comp
    (f := fun x' ↦ (t, x')) x ((differentiableAt_const t).prodMk differentiableAt_id)
  dsimp only [voronetsEquationRHS, voronetsClassicalRHS]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]; congr 1
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Φ, voronetsVelYPartial_voronetsAffineConstraint, ← sub_mul]
    rw [voronetsPosYPartial_voronetsAffineConstraint (hay α) k]
    have hpx (ν : Fin s₁) := voronetsPosXPartial_voronetsAffineConstraint
      (vy := yPt (deriv γ t)) (hax α) (ha₀x α) ν
    dsimp only [x, y] at hpx; simp only [hpx, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun ν m ↦
      ∂coord (fun x' ↦ a α m t (x', y)) x ν * yPt (deriv γ t) m * a ν k t (x, y)),
      ← add_assoc, sub_add_eq_sub_sub]
    congr 4; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [voronetsVelYPartial_voronetsAffineConstraint]
/-- **Proposition 5 (classical Voronets equations, `a₀ = 0`, `main.tex:2922`).** -/
theorem proposition_aa1_classical {Ltilde : MechanicsFn s₁ s₂} {γ : ℝ → PhaseVec (s₁ + s₂)}
    (hγ : ContDiffAt ℝ 2 γ t) (hLtilde : ContDiffAt ℝ 2 (uncurry Ltilde) (t, (γ t, deriv γ t)))
    (ha : ∀ α m, ContDiffAt ℝ 2 (uncurry (a α m)) (t, (xPt (γ t), yPt (γ t))))
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ α : Fin s₁, vCon (vAff a 0) α s (γ s, deriv γ s) = 0) :
    vNhEq Ltilde (vAff a 0) γ t ↔ ∀ k : Fin s₂,
      eLag (vCLag Ltilde (vAff a 0)) γ t (nAdd s₁ k) = voronetsClassicalRHS Ltilde a 0 γ t k := by
  have hzero (α ν : Fin s₁) : ∂coord ((0 : Fin s₁ → ℝ → PhaseVec s₁ → ℝ) α t) (xPt (γ t)) ν = 0 :=
    by simp [partialDeriv_apply]
  simpa [hzero] using proposition_aa1_rheonomic hγ hLtilde ha (fun _ ↦ contDiffAt_const) hconstr
end VoronetsAffineTheorems
/-- **Counterexample to the omitted `∂a₀/∂x_ν` term in Proposition 5.**
`L̃ = (ẋ_0² + ẏ_0²)/2`, `ẋ_0 = ẏ_0 + x_0`, `γ(s) = (2 e^{s/2}, -2 e^{s/2})`. -/
theorem proposition_aa1_omitted_term_counterexample :
    ∃ (Ltilde : MechanicsFn 1 1) (a : Fin 1 → Fin 1 → ℝ → PhaseVec 1 × PhaseVec 1 → ℝ)
      (a₀ : Fin 1 → ℝ → PhaseVec 1 → ℝ) (γ : ℝ → PhaseVec (1 + 1)),
      let Φ := vAff a a₀
      ContDiff ℝ 2 (uncurry Ltilde) ∧ (∀ α m, ContDiff ℝ 2 (uncurry (a α m))) ∧
      (∀ α, ContDiff ℝ 2 (uncurry (a₀ α))) ∧ ContDiff ℝ 2 γ ∧
      (∀ s : ℝ, ∀ α : Fin 1, vCon Φ α s (γ s, deriv γ s) = 0) ∧
      (∀ s : ℝ, vNhEq Ltilde Φ γ s) ∧
      eLag (vCLag Ltilde Φ) γ 0 (nAdd 1 0) ≠ voronetsClassicalRHS Ltilde a a₀ γ 0 0 := by
  let Q0 : PhaseVec (1 + 1) →L[ℝ] ℝ := eProj (cAdd 1 0)
  let Q1 : PhaseVec (1 + 1) →L[ℝ] ℝ := eProj (nAdd 1 0)
  let P0 : PhaseVec 1 →L[ℝ] ℝ := eProj 0; let e₀ : PhaseVec 1 := eSingle 0 1
  let Ltilde : MechanicsFn 1 1 := fun _ zv ↦ (1 / 2 : ℝ) * ((Q0 zv.2) ^ 2 + (Q1 zv.2) ^ 2)
  let a : Fin 1 → Fin 1 → ℝ → PhaseVec 1 × PhaseVec 1 → ℝ := fun _ _ _ _ ↦ 1
  let a₀ : Fin 1 → ℝ → PhaseVec 1 → ℝ := fun _ _ x ↦ P0 x
  let vdir : PhaseVec (1 + 1) := joinCoords e₀ (-e₀)
  let γ : ℝ → PhaseVec (1 + 1) := fun s ↦ (2 * Real.exp (s / 2)) • vdir; let Φ := vAff a a₀
  have hLt_cd : ContDiff ℝ 2 (uncurry Ltilde) :=
    contDiff_const.mul (((Q0.contDiff.comp (contDiff_snd.comp contDiff_snd)).pow 2).add
      ((Q1.contDiff.comp (contDiff_snd.comp contDiff_snd)).pow 2))
  have hexp_d (s) : HasDerivAt (fun u ↦ Real.exp (u / 2)) ((1 / 2 : ℝ) * Real.exp (s / 2)) s := by
    have hu : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℝ)
    convert (Real.hasDerivAt_exp (s / 2)).comp s hu using 1
    · ext u; simp [div_eq_mul_inv]
    · ring
  have hγ_cd : ContDiff ℝ 2 γ :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2))).smul contDiff_const
  have hγ_d (s) : deriv γ s = Real.exp (s / 2) • vdir := by
    convert (((hexp_d s).const_mul (2 : ℝ)).smul_const vdir).deriv using 1; congr 1; ring
  have hv (s z vz i) : vPart Ltilde s z vz i = vz i := by
    have hLt_vel : HasFDerivAt (fun u ↦ Ltilde s (z, u))
        (vz (cAdd 1 0) • Q0 + vz (nAdd 1 0) • Q1) vz := by
      convert ((Q0.hasFDerivAt.pow 2 (x := vz)).add (Q1.hasFDerivAt.pow 2 (x := vz))).const_mul
        (1 / 2 : ℝ) using 1; ext u; simp [Q0, Q1, PiLp.proj_apply]; ring
    rw [velPartial_apply, hLt_vel.fderiv]
    exact Fin.addCases (fun α ↦ by rw [Subsingleton.elim α 0]; simp [Q0, Q1, PiLp.proj_apply,
      EuclideanSpace.single]) (fun k ↦ by rw [Subsingleton.elim k 0]; simp [Q0, Q1,
      PiLp.proj_apply, EuclideanSpace.single]) i
  have hvdir0 : vdir (cAdd 1 0) = 1 := by
    dsimp only [vdir]; rw [joinCoords_castAdd]; simp [e₀, EuclideanSpace.single]
  have hvdir1 : vdir (nAdd 1 0) = -1 := by
    dsimp only [vdir]; rw [joinCoords_natAdd]; simp [e₀, EuclideanSpace.single]
  have hconstr (s α) : vCon Φ α s (γ s, deriv γ s) = 0 := by
    rw [Subsingleton.elim α 0, voronetsConstraints_apply, hγ_d s]
    simp only [Φ, voronetsAffineConstraint_apply, Fin.sum_univ_one, a, a₀, γ, PiLp.smul_apply,
      smul_eq_mul, fstCoords_apply, sndCoords_apply, hvdir0, hvdir1, P0, PiLp.proj_apply]; ring
  have hEL (s i) : eLag Ltilde γ s i = (1 / 2 : ℝ) * Real.exp (s / 2) * vdir i := by
    rw [eulerLagrange_def]; dsimp only
    rw [posPartial_apply, fderiv_const_apply (Ltilde s (γ s, deriv γ s)), zero_apply, sub_zero,
      show (fun u ↦ vPart Ltilde u (γ u) (deriv γ u) i) = fun u ↦ Real.exp (u / 2) * vdir i by
        ext u; rw [hv, hγ_d u, PiLp.smul_apply, smul_eq_mul],
      ((hexp_d s).mul_const (vdir i)).deriv]
  have hsol (s k) : eLag Ltilde γ s (nAdd 1 k) = ∑ α : Fin 1,
      eLag Ltilde γ s (cAdd 1 α) * vPart (vFam Φ (cAdd 1 α)) s (γ s) (deriv γ s) (nAdd 1 k) := by
    rw [Subsingleton.elim k 0, Fin.sum_univ_one, hEL, hEL, hvdir0, hvdir1]
    have hΦs := contDiffAt_voronetsAffineConstraint (n := 2) (a := a) (a₀ := a₀) (α := 0)
      (t := s) (x := xPt (γ s)) (y := yPt (γ s)) (vy := yPt (deriv γ s))
      (fun _ ↦ contDiffAt_const) (P0.contDiff.comp contDiff_snd).contDiffAt
    rw [velPartial_voronetsFamily_castAdd_natAdd
      (differentiableAt_voronets_vy (hΦs.differentiableAt two_ne_zero)) 0,
      voronetsVelYPartial_voronetsAffineConstraint]; dsimp [a]; ring
  refine ⟨Ltilde, a, a₀, γ, hLt_cd, fun _ _ ↦ contDiff_const,
    fun _ ↦ P0.contDiff.comp contDiff_snd, hγ_cd, hconstr, hsol, ?_⟩
  rw [(proposition_aa1_rheonomic (t := 0) hγ_cd.contDiffAt hLt_cd.contDiffAt
    (fun _ _ ↦ contDiffAt_const) (fun _ ↦ (P0.contDiff.comp contDiff_snd).contDiffAt)
    (Filter.Eventually.of_forall hconstr)).mp (hsol 0) 0]
  have hΨ0 : vMom Ltilde Φ 0 (γ 0) (deriv γ 0) 0 = 1 := by
    rw [voronetsMomentum_apply, voronetsVelSubst_eq_self_of_constraints (hconstr 0), hv, hγ_d 0,
      PiLp.smul_apply, smul_eq_mul, hvdir0]; norm_num
  have hpa₀ : ∂coord (a₀ 0 0) (xPt (γ 0)) 0 = 1 := by
    rw [partialDeriv_apply, show a₀ 0 0 = ⇑P0 from rfl, P0.hasFDerivAt.fderiv]
    simp [P0, PiLp.proj_apply, EuclideanSpace.single]
  rw [Fin.sum_univ_one, Fin.sum_univ_one, hpa₀, hΨ0]; simp [a]
/-! ### 5. Proposition 6: Generalized and Classical Chaplygin Systems -/
/-- Generalized Chaplygin constraint `Φ_α(t, y, vy)` independent of `x` (Section 8.1). -/
noncomputable def chaplyginConstraint (Φc : Fin s₁ → ℝ → PhasePt s₂ → ℝ) :
    Fin s₁ → VoronetsFn s₁ s₂ := fun α t q ↦ Φc α t (q.2.1, q.2.2)
/-- Generalized Chaplygin Lagrangian `L̃(t, y, v)` independent of `x` (Section 8.1). -/
noncomputable def genChaplyginLagrangian (Lc : ℝ → PhaseVec s₂ × PhaseVec (s₁ + s₂) → ℝ) :
    MechanicsFn s₁ s₂ := fun t zv ↦ Lc t (yPt zv.1, zv.2)
/-- Classical Chaplygin linear constraint `Φ_α(y, vy) = ∑_r a_{α r}(y) vy_r` (Eq. (24)). -/
noncomputable def chaplyginLinearConstraint (a : Fin s₁ → Fin s₂ → PhaseVec s₂ → ℝ) :
    Fin s₁ → VoronetsFn s₁ s₂ :=
  chaplyginConstraint fun α _ yvy ↦ ∑ r : Fin s₂, a α r yvy.1 * yvy.2 r
local notation "cCon" => chaplyginConstraint
local notation "cLag" => genChaplyginLagrangian
section ChaplyginDefs
variable (Φc : Fin s₁ → ℝ → PhasePt s₂ → ℝ) (Lc : ℝ → PhaseVec s₂ × PhaseVec (s₁ + s₂) → ℝ)
  (a : Fin s₁ → Fin s₂ → PhaseVec s₂ → ℝ) (t : ℝ) (z vz : PhaseVec (s₁ + s₂))
@[simp, grind =] theorem chaplyginConstraint_apply (α : Fin s₁) (q : VorPt s₁ s₂) :
    cCon Φc α t q = Φc α t (q.2.1, q.2.2) := by rfl
@[simp, grind =] theorem genChaplyginLagrangian_apply (zv : PhasePt (s₁ + s₂)) :
    cLag Lc t zv = Lc t (yPt zv.1, zv.2) := by rfl
@[simp, grind =] theorem chaplyginLinearConstraint_apply (α : Fin s₁) (q : VorPt s₁ s₂) :
    chaplyginLinearConstraint a α t q = ∑ r : Fin s₂, a α r q.2.1 * q.2.2 r := by rfl
theorem voronetsPosXPartial_chaplyginConstraint (α : Fin s₁) (x : PhaseVec s₁)
    (y vy : PhaseVec s₂) (ν : Fin s₁) : vJX (cCon Φc α) t x y vy ν = 0 := by
  rw [voronetsPosXPartial_apply]; simp [chaplyginConstraint_apply]
theorem posPartial_genChaplyginLagrangian_castAdd {Lc : ℝ → PhaseVec s₂ × PhaseVec (s₁ + s₂) → ℝ}
    {t : ℝ} {z vz : PhaseVec (s₁ + s₂)}
    (hLc : DifferentiableAt ℝ (fun y ↦ Lc t (y, vz)) (yPt z)) (ν : Fin s₁) :
    pPart (cLag Lc) t z vz (cAdd s₂ ν) = 0 :=
  fderiv_sndCoords_single_castAdd (g := fun y ↦ Lc t (y, vz)) (fun _ ↦ rfl) hLc ν
theorem posPartial_chaplyginConstrained_castAdd {Φc : Fin s₁ → ℝ → PhasePt s₂ → ℝ}
    {Lc : ℝ → PhaseVec s₂ × PhaseVec (s₁ + s₂) → ℝ} {t : ℝ} {z vz : PhaseVec (s₁ + s₂)}
    (hLc : DifferentiableAt ℝ (uncurry Lc)
      (t, (yPt z, joinCoords (WithLp.toLp 2 fun α ↦ Φc α t (yPt z, yPt vz)) (yPt vz))))
    (hΦc : ∀ α : Fin s₁, DifferentiableAt ℝ (fun y ↦ Φc α t (y, yPt vz)) (yPt z))
    (ν : Fin s₁) :
    pPart (vCLag (cLag Lc) (cCon Φc)) t z vz (cAdd s₂ ν) = 0 := by
  rw [show vCLag (cLag Lc) (cCon Φc) = cLag fun s yv ↦ Lc s
      (yv.1, joinCoords (WithLp.toLp 2 fun α ↦ Φc α s (yv.1, yPt yv.2)) (yPt yv.2)) by
    ext s ⟨_, _⟩; simp [voronetsConstrainedLagrangian, voronetsVelSubst]]
  refine posPartial_genChaplyginLagrangian_castAdd ?_ ν
  have hsub : DifferentiableAt ℝ (fun y ↦
      joinCoords (WithLp.toLp 2 fun α ↦ Φc α t (y, yPt vz)) (yPt vz)) (yPt z) := by
    have hsum : (fun y ↦ joinCoords (WithLp.toLp 2 fun α ↦ Φc α t (y, yPt vz)) (yPt vz)) =
        fun y ↦ (∑ α : Fin s₁, inlS s₁ s₂ α (Φc α t (y, yPt vz))) + inrC s₁ s₂ (yPt vz) := by
      ext y i; exact Fin.addCases
        (fun _ ↦ by simp [inlS_apply, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply,
          Fin.castAdd_inj])
        (fun m ↦ by simp [inlS_apply, Finset.sum_apply, EuclideanSpace.single,
          natAdd_ne_castAdd _ m]) i
    rw [hsum]
    exact (DifferentiableAt.fun_sum fun α _ ↦ (inlS s₁ s₂ α).differentiableAt.comp (yPt z)
      (hΦc α)).add (differentiableAt_const _)
  exact DifferentiableAt.comp (yPt z) (g := uncurry Lc)
    (f := fun y ↦ (t, (y, joinCoords (WithLp.toLp 2 fun α ↦ Φc α t (y, yPt vz)) (yPt vz))))
    hLc ((differentiableAt_const t).prodMk (differentiableAt_id.prodMk hsub))
end ChaplyginDefs
section ChaplyginTheorems
variable {Φc : Fin s₁ → ℝ → PhasePt s₂ → ℝ} {Lc : ℝ → PhaseVec s₂ × PhaseVec (s₁ + s₂) → ℝ}
  {γ : ℝ → PhaseVec (s₁ + s₂)} {t : ℝ}
theorem contDiffAt_chaplyginConstraint {n : ℕ∞ω} {α : Fin s₁} {x : PhaseVec s₁}
    {y vy : PhaseVec s₂} (hΦc : ContDiffAt ℝ n (uncurry (Φc α)) (t, (y, vy))) :
    ContDiffAt ℝ n (uncurry (cCon Φc α)) (t, (x, y, vy)) :=
  ContDiffAt.comp (t, (x, y, vy)) hΦc
    (contDiffAt_fst.prodMk (contDiffAt_snd.comp (t, (x, y, vy)) contDiffAt_snd))
theorem contDiffAt_genChaplyginLagrangian {n : ℕ∞ω} {z vz : PhaseVec (s₁ + s₂)}
    (hLc : ContDiffAt ℝ n (uncurry Lc) (t, (yPt z, vz))) :
    ContDiffAt ℝ n (uncurry (cLag Lc)) (t, (z, vz)) :=
  ContDiffAt.comp (t, (z, vz)) hLc (contDiffAt_fst.prodMk
    (((sndC s₁ s₂).contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt.prodMk
      (contDiffAt_snd.comp (t, (z, vz)) contDiffAt_snd)))
/-- **Eq. (74).** First `s₁` columns of `Ω₁` vanish for Chaplygin constraints. -/
theorem chaplygin_omega1_castAdd_eq_zero (hγ : ContDiffAt ℝ 2 γ t)
    (hΦc : ∀ α : Fin s₁, ContDiffAt ℝ 1 (uncurry (Φc α)) (t, (yPt (γ t), yPt (deriv γ t))))
    (i : Fin (s₁ + s₂)) (ν : Fin s₁) : elMat (vFam (cCon Φc)) γ t i (cAdd s₂ ν) = 0 := by
  rw [eulerLagrangeMatrix_apply]
  refine Fin.addCases (fun α ↦ ?_) (fun m ↦ eulerLagrange_voronetsFamily_natAdd _ _ _ m _) i
  rw [eulerLagrange_voronetsFamily_castAdd_castAdd hγ (contDiffAt_chaplyginConstraint (hΦc α)) ν,
    voronetsPosXPartial_chaplyginConstraint]
/-- **Eqs. (75) and (76).** Generalized Chaplygin specialization of
Eq. (18) (`d/dt(∂L₀/∂ẋ_j) = λ̇_j`) and Eq. (21). -/
theorem chaplygin_eq_4000_and_449 {A : ℝ → Matrix (Fin (s₁ + s₂)) (Fin (s₁ + s₂)) ℝ}
    {L₀c : ℝ → PhaseVec s₂ × PhaseVec (s₁ + s₂) → ℝ} {lam : Fin s₁ → ℝ → ℝ}
    {δz δvz : ℝ → PhaseVec (s₁ + s₂)} (hγ : ContDiffAt ℝ 2 γ t)
    (hL₀c : DifferentiableAt ℝ (fun y ↦ L₀c t (y, deriv γ t)) (yPt (γ t)))
    (hΦc : ∀ α : Fin s₁, ContDiffAt ℝ 1 (uncurry (Φc α)) (t, (yPt (γ t), yPt (deriv γ t))))
    (hWA : vJac (vFam (cCon Φc)) t (γ t) (deriv γ t) * A t = elMat (vFam (cCon Φc)) γ t)
    (hChet : ChetaevCondition (vCon (cCon Φc)) t (γ t) (deriv γ t) (δz t)) :
    let L₀ := cLag L₀c; let Φ := cCon Φc
    (voronetsModELagEq A L₀ Φ lam γ t ↔
      (∀ j : Fin s₁,
        deriv (fun s ↦ vPart L₀ s (γ s) (deriv γ s) (cAdd s₂ j)) t = deriv (lam j) t) ∧
      (∀ k : Fin s₂, eLag L₀ γ t (nAdd s₁ k) = ∑ α : Fin s₁,
        (eLag (vFam Φ (cAdd s₂ α)) γ t (nAdd s₁ k) * vPart L₀ t (γ t) (deriv γ t) (cAdd s₂ α) +
          deriv (lam α) t * vPart (vFam Φ (cAdd s₂ α)) t (γ t) (deriv γ t) (nAdd s₁ k)))) ∧
    (SatisfiesTranspositionalRel A δz δvz t ↔
      (∀ α : Fin s₁, transpositionalDefect δz δvz t (cAdd s₂ α) =
        ∑ k : Fin s₂, eLag (vFam Φ (cAdd s₂ α)) γ t (nAdd s₁ k) * yPt (δz t) k) ∧
      (∀ m : Fin s₂, transpositionalDefect δz δvz t (nAdd s₁ m) = 0)) := by
  intro L₀ Φ
  have hdΦ := fun α ↦ differentiableAt_voronets_vy
    ((contDiffAt_chaplyginConstraint (x := xPt (γ t)) (hΦc α)).differentiableAt one_ne_zero)
  have hELx0 (α j : Fin s₁) : eLag (vFam (cCon Φc) (cAdd s₂ α)) γ t (cAdd s₂ j) = 0 := by
    simpa [eulerLagrangeMatrix_apply] using chaplygin_omega1_castAdd_eq_zero hγ hΦc (cAdd s₂ α) j
  have hEL_L0x (j : Fin s₁) : eLag L₀ γ t (cAdd s₂ j) =
      deriv (fun s ↦ vPart L₀ s (γ s) (deriv γ s) (cAdd s₂ j)) t := by
    rw [eulerLagrange_def]; dsimp only [L₀]
    rw [posPartial_genChaplyginLagrangian_castAdd hL₀c, sub_zero]
  refine ⟨(theorem_A0_eq_48 (L₀ := L₀) (lam := lam) hdΦ hWA).2.trans (by
      dsimp only [voronetsSplitEq48]
      simp only [hELx0, zero_mul, Finset.sum_const_zero, zero_add, hEL_L0x]; rfl),
    (theorem_A0_eq_49 hdΦ hWA hChet).1.trans (by
      simp only [hELx0, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]; rfl)⟩
/-- **Proposition 6 (generalized Chaplygin equations, Eqs. (23), (78)).** -/
theorem proposition_aa2_generalized (hγ : ContDiffAt ℝ 2 γ t)
    (hLc : ContDiffAt ℝ 2 (uncurry Lc) (t, (yPt (γ t), deriv γ t)))
    (hΦc : ∀ α : Fin s₁, ContDiffAt ℝ 2 (uncurry (Φc α)) (t, (yPt (γ t), yPt (deriv γ t))))
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ α : Fin s₁, vCon (cCon Φc) α s (γ s, deriv γ s) = 0) :
    let Ltilde := cLag Lc; let Φ := cCon Φc
    (vNhEq Ltilde Φ γ t ↔
      ∀ k : Fin s₂, eLag (vCLag Ltilde Φ) γ t (nAdd s₁ k) = ∑ α : Fin s₁,
        (deriv (fun s ↦ vJV (Φ α) s (xPt (γ s)) (yPt (γ s)) (yPt (deriv γ s)) k) t -
          vJY (Φ α) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) k) *
          vMom Ltilde Φ t (γ t) (deriv γ t) α) ∧
    (∀ k : Fin s₂, ∑ α : Fin s₁,
        (deriv (fun s ↦ vJV (Φ α) s (xPt (γ s)) (yPt (γ s)) (yPt (deriv γ s)) k) t -
          vJY (Φ α) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) k) *
          vMom Ltilde Φ t (γ t) (deriv γ t) α =
      -∑ α : Fin s₁, eLag (vFam Φ (cAdd s₂ α)) γ t (nAdd s₁ k) *
        vMom Ltilde Φ t (γ t) (deriv γ t) α) := by
  intro Ltilde Φ; have hΦ := fun α ↦ contDiffAt_chaplyginConstraint (x := xPt (γ t)) (hΦc α)
  have hvt : joinCoords (WithLp.toLp 2 fun α ↦ Φc α t (yPt (γ t), yPt (deriv γ t)))
      (yPt (deriv γ t)) = deriv γ t :=
    voronetsVelSubst_eq_self_of_constraints hconstr.self_of_nhds
  have hdΦc (α : Fin s₁) : DifferentiableAt ℝ (fun y ↦ Φc α t (y, yPt (deriv γ t))) (yPt (γ t)) :=
    DifferentiableAt.comp (yPt (γ t)) (g := uncurry (Φc α))
      (f := fun y ↦ (t, (y, yPt (deriv γ t))))
      ((hΦc α).differentiableAt two_ne_zero)
      ((differentiableAt_const t).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
  refine ⟨(theorem_A0_eq_C48 hγ (contDiffAt_genChaplyginLagrangian hLc) hΦ hconstr).2.trans
    (forall_congr' fun k ↦ by dsimp only [voronetsEquationRHS, Φ, Ltilde]; simp only [
      voronetsPosXPartial_chaplyginConstraint,
      posPartial_chaplyginConstrained_castAdd (hvt.symm ▸ hLc.differentiableAt two_ne_zero) hdΦc,
      zero_mul, Finset.sum_const_zero, add_zero]), fun k ↦ by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [eulerLagrange_voronetsFamily_castAdd_natAdd hγ ((hΦ α).of_le one_le_two) k]; ring⟩
/-- **Proposition 6 (classical Chaplygin equations, Eqs. (24), (25)).** -/
theorem proposition_aa2_classical {a : Fin s₁ → Fin s₂ → PhaseVec s₂ → ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hLc : ContDiffAt ℝ 2 (uncurry Lc) (t, (yPt (γ t), deriv γ t)))
    (ha : ∀ j r, ContDiffAt ℝ 2 (a j r) (yPt (γ t)))
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ α : Fin s₁,
      vCon (chaplyginLinearConstraint a) α s (γ s, deriv γ s) = 0) :
    let Ltilde := cLag Lc; let Φ := chaplyginLinearConstraint a
    vNhEq Ltilde Φ γ t ↔ ∀ k : Fin s₂, eLag (vCLag Ltilde Φ) γ t (nAdd s₁ k) =
      ∑ j : Fin s₁, ∑ r : Fin s₂,
        (∂coord (a j k) (yPt (γ t)) r - ∂coord (a j r) (yPt (γ t)) k) *
          yPt (deriv γ t) r * vMom Ltilde Φ t (γ t) (deriv γ t) j := by
  intro Ltilde Φ
  let ac : Fin s₁ → Fin s₂ → ℝ → PhaseVec s₁ × PhaseVec s₂ → ℝ := fun j r _ xy ↦ a j r xy.2
  have hΦ_eq : Φ = vAff ac 0 := by ext j s ⟨x, y, vy⟩; simp [Φ, ac]
  have hac (j r) : ContDiffAt ℝ 2 (uncurry (ac j r)) (t, (xPt (γ t), yPt (γ t))) :=
    ContDiffAt.comp (f := fun p : ℝ × PhaseVec s₁ × PhaseVec s₂ ↦ p.2.2) _ (ha j r)
      (contDiff_snd.comp contDiff_snd).contDiffAt
  have hcl :=
    proposition_aa1_classical hγ (contDiffAt_genChaplyginLagrangian hLc) hac (hΦ_eq ▸ hconstr)
  rw [← hΦ_eq] at hcl; refine hcl.trans (forall_congr' fun k ↦ Iff.of_eq (congrArg _ ?_))
  have hda (j : Fin s₁) : deriv (fun s ↦ ac j k s (xPt (γ s), yPt (γ s))) t =
      ∑ r : Fin s₂, ∂coord (a j k) (yPt (γ t)) r * yPt (deriv γ t) r := by
    have hy_deriv : HasDerivAt (fun s ↦ yPt (γ s)) (yPt (deriv γ t)) t :=
      (sndC s₁ s₂).hasFDerivAt.comp_hasDerivAt t (hγ.differentiableAt two_ne_zero).hasDerivAt
    have hcomp : HasDerivAt (fun s ↦ a j k (yPt (γ s))) _ t :=
      ((ha j k).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t hy_deriv
    rw [show (fun s ↦ ac j k s (xPt (γ s), yPt (γ s))) = fun s ↦ a j k (yPt (γ s)) from rfl,
      hcomp.deriv, clm_apply_eq_sum_single]; rfl
  have hvt : joinCoords (WithLp.toLp 2 fun α ↦ ∑ r : Fin s₂, a α r (yPt (γ t)) *
      yPt (deriv γ t) r) (yPt (deriv γ t)) = deriv γ t :=
    voronetsVelSubst_eq_self_of_constraints hconstr.self_of_nhds
  have hd_lin (α : Fin s₁) : DifferentiableAt ℝ
      (fun y ↦ ∑ r : Fin s₂, a α r y * yPt (deriv γ t) r) (yPt (γ t)) :=
    DifferentiableAt.fun_sum fun r _ ↦
      ((ha α r).differentiableAt two_ne_zero).mul_const _
  have htail : ∑ ν : Fin s₁, pPart (vCLag Ltilde Φ) t (γ t) (deriv γ t) (cAdd s₂ ν) *
      ac ν k t (xPt (γ t), yPt (γ t)) = 0 := Finset.sum_eq_zero fun ν _ ↦ by
    dsimp only [Ltilde, Φ, chaplyginLinearConstraint]
    rw [posPartial_chaplyginConstrained_castAdd (hvt.symm ▸ hLc.differentiableAt two_ne_zero)
      hd_lin, zero_mul]
  dsimp only [voronetsClassicalRHS]; rw [← hΦ_eq, htail, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hac_x (r ν) : ∂coord (fun x' ↦ ac j r t (x', yPt (γ t))) (xPt (γ t)) ν = 0 := by
    simp [ac, partialDeriv_apply]
  rw [hda j]; simp only [hac_x, zero_mul, Finset.sum_const_zero, add_zero,
    show ∀ r, ∂coord (fun y' ↦ ac j r t (xPt (γ t), y')) (yPt (γ t)) k =
      ∂coord (a j r) (yPt (γ t)) k from fun _ ↦ rfl, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Ltilde]; ring
/-- **Eq. (79) (Chaplygin multiplier integration).** On a preconnected open `I`,
`d/dt(∂L₀/∂ẋ_j) = λ̇_j` gives `λ_j(s) = ∂L̃/∂ẋ_j(s) + C_j` along `γ` (`∂L^*/∂ẋ_j = 0`). -/
theorem chaplygin_extendedLagrangian_eq_bbb {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {lam : Fin s₁ → ℝ → ℝ} {lam0 : Fin (s₁ + s₂) → ℝ}
    (hγ : ∀ s ∈ I, ContDiffAt ℝ 2 γ s)
    (hLc : ∀ s ∈ I, ContDiffAt ℝ 2 (uncurry Lc) (s, (yPt (γ s), deriv γ s)))
    (hΦc : ∀ α : Fin s₁, ∀ s ∈ I,
      ContDiffAt ℝ 2 (uncurry (Φc α)) (s, (yPt (γ s), yPt (deriv γ s))))
    (hconstr : ∀ s ∈ I, ∀ α : Fin s₁, vCon (cCon Φc) α s (γ s, deriv γ s) = 0)
    (hlam : ∀ j : Fin s₁, DifferentiableOn ℝ (lam j) I)
    (hdlam : ∀ s ∈ I, ∀ j : Fin s₁, deriv (fun u ↦ vPart
      (fun r zv ↦ cLag Lc r zv - vCLag (cLag Lc) (cCon Φc) r zv)
      u (γ u) (deriv γ u) (cAdd s₂ j)) s = deriv (lam j) s) :
    let Ltilde := cLag Lc; let Φ := cCon Φc; let Lstar := vCLag Ltilde Φ
    let L₀ : MechanicsFn s₁ s₂ := fun r zv ↦ Ltilde r zv - Lstar r zv
    ∃ C : Fin s₁ → ℝ,
      (∀ s ∈ I, ∀ j : Fin s₁, lam j s = vPart Ltilde s (γ s) (deriv γ s) (cAdd s₂ j) + C j) ∧
      (∀ s ∈ I, ∀ zv : PhasePt (s₁ + s₂),
        extendedLagrangian (Nat.le_add_right s₁ s₂) L₀ (vFam Φ) lam lam0 s zv =
          Ltilde s zv - Lstar s zv -
            (∑ j : Fin s₁, (vPart Ltilde s (γ s) (deriv γ s) (cAdd s₂ j) + C j) *
              (zv.2 (cAdd s₂ j) - Φc j s (yPt zv.1, yPt zv.2))) -
            ∑ m : Fin s₂, lam0 (nAdd s₁ m) * zv.2 (nAdd s₁ m)) := by
  intro Ltilde Φ Lstar L₀
  have hLs_cd (s) (hs : s ∈ I) : ContDiffAt ℝ 2 (uncurry Ltilde) (s, (γ s, deriv γ s)) ∧
      ContDiffAt ℝ 2 (uncurry Lstar) (s, (γ s, deriv γ s)) :=
    let hLt := contDiffAt_genChaplyginLagrangian (hLc s hs)
    ⟨hLt, contDiffAt_voronetsRestricted ((voronetsVelSubst_eq_self_of_constraints
      (hconstr s hs)).symm ▸ hLt) (fun α ↦ contDiffAt_chaplyginConstraint (hΦc α s hs))⟩
  have hex (j : Fin s₁) : ∃ c : ℝ, ∀ s ∈ I,
      lam j s = vPart Ltilde s (γ s) (deriv γ s) (cAdd s₂ j) + c := by
    obtain ⟨c, hc⟩ := hI_open.exists_eq_add_of_deriv_eq hI_conn (hlam j) (fun s hs ↦
      ((contDiffAt_velPartial (L := L₀) (hγ s hs) ((hLs_cd s hs).1.sub (hLs_cd s hs).2)
        (cAdd s₂ j)).differentiableAt one_ne_zero).differentiableWithinAt)
      fun s hs ↦ (hdlam s hs j).symm
    exact ⟨c, fun s hs ↦ (hc hs).trans (by
      dsimp only; obtain ⟨hLt, hLs⟩ := hLs_cd s hs
      have hvs := voronetsVelSubst_eq_self_of_constraints (hconstr s hs)
      rw [velPartial_sub (differentiableAt_vel_of_uncurry (hLt.differentiableAt two_ne_zero))
        (differentiableAt_vel_of_uncurry (hLs.differentiableAt two_ne_zero)),
        velPartial_voronetsRestricted_castAdd
          (hvs.symm ▸ differentiableAt_vel_of_uncurry (hLt.differentiableAt two_ne_zero))
          (fun α ↦ differentiableAt_voronets_vy
            ((contDiffAt_chaplyginConstraint (x := xPt (γ s)) (hΦc α s hs)).differentiableAt
              two_ne_zero)),
        sub_zero])⟩
  choose C hC using hex; refine ⟨C, fun s hs j ↦ hC j s hs, fun s hs zv ↦ ?_⟩
  rw [extendedLagrangian_def]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hC j s hs, voronetsFamily_castLE, voronetsFamily_castAdd]; rfl
  · rw [Finset.sum_filter, Fin.sum_univ_add, Finset.sum_eq_zero (fun α _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr α.isLt)), zero_add]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have hge : s₁ ≤ (nAdd s₁ m).1 := Nat.le_add_right s₁ m.1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h, voronetsFamily_natAdd]
end ChaplyginTheorems
end Papers.arxiv_1402_5827
