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
public import Papers.arxiv_1402_5827.MainTheorems

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Generalized Voronets and Chaplygin Systems

Formalization of Theorem 4, Propositions 5 and 6, and Corollary 22 on generalized and classical
Voronets and Chaplygin nonholonomic systems (`arXiv:1402.5827v1`, Sec. 2 L572--709 and Sec. 8
L2720--3075) under standard Lean axioms.

## Formalization notes
- Theorem 4 (L578) prints a spurious extra `\dot{\textbf{x}}` alongside `\dot{\textbf{y}}` in
  `\Phi_\alpha`, whereas Eqs. (65), (66), and (69) (`|W_1| = 1`) require
  `\Phi_\alpha(t, x, y, \dot{y})`; Eq. (69) (L2815) omits the minus sign on the `(s₁, s₁ + 1)`
  entry of `W_1⁻¹`.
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
variable {s₁ s₂ N M : ℕ}
/-- `n`-dimensional Euclidean configuration or velocity space `ℝ^n`. -/
abbrev PhaseVec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
/-- Tangent/phase-space pair `(z, vz) ∈ ℝ^n × ℝ^n`. -/
abbrev PhasePt (n : ℕ) : Type := PhaseVec n × PhaseVec n
/-- Generalized Voronets jet point `(x, y, vy) ∈ ℝ^{s₁} × ℝ^{s₂} × ℝ^{s₂}`. -/
abbrev VorPt (s₁ s₂ : ℕ) : Type := PhaseVec s₁ × PhaseVec s₂ × PhaseVec s₂
/-- Time-dependent Lagrangian on `ℝ^{s₁ + s₂}`. -/
abbrev MechanicsFn (s₁ s₂ : ℕ) : Type := ℝ → PhasePt (s₁ + s₂) → ℝ
/-- Generalized Voronets constraint function `Φ(t, x, y, vy)`. -/
abbrev VoronetsFn (s₁ s₂ : ℕ) : Type := ℝ → VorPt s₁ s₂ → ℝ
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
/-! ### 1. Block Coordinate Splitting and Generalized Voronets Carriers -/
/-- Extraction of the first `s₁` coordinates `x ∈ ℝ^{s₁}` from `(x, y) ∈ ℝ^{s₁ + s₂}`. -/
@[expose] noncomputable def fstCoords (z : PhaseVec (s₁ + s₂)) : PhaseVec s₁ :=
  WithLp.toLp 2 fun α ↦ z (cAdd s₂ α)
/-- Extraction of the last `s₂` coordinates `y ∈ ℝ^{s₂}` from `(x, y) ∈ ℝ^{s₁ + s₂}`. -/
@[expose] noncomputable def sndCoords (z : PhaseVec (s₁ + s₂)) : PhaseVec s₂ :=
  WithLp.toLp 2 fun k ↦ z (nAdd s₁ k)
/-- Concatenation `(x, y) ∈ ℝ^{s₁ + s₂}` of `x ∈ ℝ^{s₁}` and `y ∈ ℝ^{s₂}`. -/
@[expose] noncomputable def joinCoords (x : PhaseVec s₁) (y : PhaseVec s₂) : PhaseVec (s₁ + s₂) :=
  WithLp.toLp 2 (Fin.addCases x.ofLp y.ofLp)
local notation "xPt" => fstCoords
local notation "yPt" => sndCoords
section SplitSimp
variable (z : PhaseVec (s₁ + s₂)) (x : PhaseVec s₁) (y : PhaseVec s₂)
  (α : Fin s₁) (k : Fin s₂) (c : ℝ)
@[simp, grind =] theorem fstCoords_apply : xPt z α = z (cAdd s₂ α) := by rfl
@[simp, grind =] theorem sndCoords_apply : yPt z k = z (nAdd s₁ k) := by rfl
@[simp, grind =] theorem joinCoords_castAdd : joinCoords x y (cAdd s₂ α) = x α := by
  simp [joinCoords]
@[simp, grind =] theorem joinCoords_natAdd : joinCoords x y (nAdd s₁ k) = y k := by
  simp [joinCoords]
@[simp] theorem fstCoords_joinCoords : xPt (joinCoords x y) = x := by ext α; simp
@[simp] theorem sndCoords_joinCoords : yPt (joinCoords x y) = y := by ext k; simp
@[simp] theorem joinCoords_fstCoords_sndCoords : joinCoords (xPt z) (yPt z) = z := by
  ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
/-- Continuous linear equivalence `(ℝ^{s₁} × ℝ^{s₂}) ≃L[ℝ] ℝ^{s₁ + s₂}`. -/
@[expose] noncomputable def splitCoordsEquiv (s₁ s₂ : ℕ) :
    (PhaseVec s₁ × PhaseVec s₂) ≃L[ℝ] PhaseVec (s₁ + s₂) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun xy ↦ joinCoords xy.1 xy.2, invFun := fun z ↦ (xPt z, yPt z)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := joinCoords_fstCoords_sndCoords
      map_add' := fun _ _ ↦ by ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
      map_smul' := fun _ _ ↦ by ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i }
@[simp] theorem splitCoordsEquiv_apply : splitCoordsEquiv s₁ s₂ (x, y) = joinCoords x y := by rfl
@[simp] theorem splitCoordsEquiv_symm_apply : (splitCoordsEquiv s₁ s₂).symm z = (xPt z, yPt z) :=
  by rfl
theorem castAdd_ne_natAdd : cAdd s₂ α ≠ nAdd s₁ k :=
  fun h ↦ by have := congrArg Fin.val h; simp at this; omega
theorem natAdd_ne_castAdd : nAdd s₁ k ≠ cAdd s₂ α := (castAdd_ne_natAdd α k).symm
@[simp] theorem joinCoords_single_zero :
    joinCoords (eSingle α c) (0 : PhaseVec s₂) = eSingle (cAdd s₂ α) c := by
  ext i; exact Fin.addCases (fun _ ↦ by simp [EuclideanSpace.single, Fin.castAdd_inj])
    (fun _ ↦ by simp [EuclideanSpace.single, natAdd_ne_castAdd]) i
@[simp] theorem joinCoords_zero_single :
    joinCoords (0 : PhaseVec s₁) (eSingle k c) = eSingle (nAdd s₁ k) c := by
  ext i; exact Fin.addCases (fun _ ↦ by simp [EuclideanSpace.single, castAdd_ne_natAdd])
    (fun _ ↦ by simp [EuclideanSpace.single, Fin.natAdd_inj]) i
/-- Continuous linear projection onto the first `s₁` coordinates. -/
@[expose] noncomputable def fstC (s₁ s₂ : ℕ) : PhaseVec (s₁ + s₂) →L[ℝ] PhaseVec s₁ :=
  (cF ℝ _ _).comp (splitCoordsEquiv s₁ s₂).symm.toContinuousLinearMap
/-- Continuous linear projection onto the last `s₂` coordinates. -/
@[expose] noncomputable def sndC (s₁ s₂ : ℕ) : PhaseVec (s₁ + s₂) →L[ℝ] PhaseVec s₂ :=
  (cS ℝ _ _).comp (splitCoordsEquiv s₁ s₂).symm.toContinuousLinearMap
/-- Continuous linear inclusion into the first `s₁` coordinates. -/
@[expose] noncomputable def inlC (s₁ s₂ : ℕ) : PhaseVec s₁ →L[ℝ] PhaseVec (s₁ + s₂) :=
  (splitCoordsEquiv s₁ s₂).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
/-- Continuous linear inclusion into the last `s₂` coordinates. -/
@[expose] noncomputable def inrC (s₁ s₂ : ℕ) : PhaseVec s₂ →L[ℝ] PhaseVec (s₁ + s₂) :=
  (splitCoordsEquiv s₁ s₂).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
/-- Continuous linear embedding of a scalar along the `α`-th dependent coordinate. -/
@[expose] noncomputable def inlS (s₁ s₂ : ℕ) (α : Fin s₁) : ℝ →L[ℝ] PhaseVec (s₁ + s₂) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (inlC s₁ s₂ (eSingle α 1))
@[simp] theorem fstC_apply : fstC s₁ s₂ z = xPt z := by simp [fstC]
@[simp] theorem sndC_apply : sndC s₁ s₂ z = yPt z := by simp [sndC]
@[simp] theorem inlC_apply : inlC s₁ s₂ x = joinCoords x 0 := by simp [inlC]
@[simp] theorem inrC_apply : inrC s₁ s₂ y = joinCoords 0 y := by simp [inrC]
@[simp] theorem inlS_apply (α : Fin s₁) (c : ℝ) :
    inlS s₁ s₂ α c = joinCoords (eSingle α c) 0 := by
  ext i; simp [inlS, EuclideanSpace.single]
@[simp] theorem fstCoords_single_castAdd : xPt (eSingle (cAdd s₂ α) c) = eSingle α c :=
  joinCoords_single_zero α c ▸ fstCoords_joinCoords _ _
@[simp] theorem fstCoords_single_natAdd : xPt (eSingle (nAdd s₁ k) c) = 0 :=
  joinCoords_zero_single k c ▸ fstCoords_joinCoords _ _
@[simp] theorem sndCoords_single_castAdd : yPt (eSingle (cAdd s₂ α) c) = 0 :=
  joinCoords_single_zero α c ▸ sndCoords_joinCoords _ _
@[simp] theorem sndCoords_single_natAdd : yPt (eSingle (nAdd s₁ k) c) = eSingle k c :=
  joinCoords_zero_single k c ▸ sndCoords_joinCoords _ _
theorem joinCoords_eq_inl_add_inr : joinCoords x y = inlC s₁ s₂ x + inrC s₁ s₂ y := by
  ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
end SplitSimp
theorem fderiv_sndCoords_single_castAdd {F : PhaseVec (s₁ + s₂) → ℝ} {g : PhaseVec s₂ → ℝ}
    (hF : ∀ u, F u = g (yPt u)) (u : PhaseVec (s₁ + s₂)) (α : Fin s₁) :
    fderiv ℝ F u (eSingle (cAdd s₂ α) 1) = 0 := by
  by_cases hd : DifferentiableAt ℝ F u; swap; · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
  let ι := fun y ↦ inlC s₁ s₂ (xPt u) + inrC s₁ s₂ y
  have hι : ι (yPt u) = u := by
    dsimp only [ι]; rw [← joinCoords_eq_inl_add_inr, joinCoords_fstCoords_sndCoords]
  have hg : DifferentiableAt ℝ g (yPt u) := (funext fun y ↦ by
    dsimp only [Function.comp_apply, ι]
    rw [hF, ← joinCoords_eq_inl_add_inr, sndCoords_joinCoords] : g = F ∘ ι) ▸
    (hι.symm ▸ hd).comp (yPt u) ((inrC s₁ s₂).differentiableAt.const_add _)
  rw [show F = g ∘ yPt from funext hF, (hg.hasFDerivAt.comp u (sndC s₁ s₂).hasFDerivAt).fderiv]
  simp
theorem fderiv_comp_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PhaseVec (s₁ + s₂) → ℝ) {L : E →L[ℝ] PhaseVec (s₁ + s₂)} {c : PhaseVec (s₁ + s₂)} {a : E}
    (hF : DifferentiableAt ℝ F (L a + c)) (w : E) :
    fderiv ℝ (fun x ↦ F (L x + c)) a w = fderiv ℝ F (L a + c) (L w) := by
  rw [show (fun x ↦ F (L x + c)) = F ∘ fun x ↦ L x + c from rfl,
    (hF.hasFDerivAt.comp a (L.hasFDerivAt.add_const c)).fderiv]; rfl
section VoronetsDefs
variable (Φ : VoronetsFn s₁ s₂) (t : ℝ) (x : PhaseVec s₁) (y vy : PhaseVec s₂)
/-- Partial derivative `∂Φ/∂x_ν` of `Φ(t, x, y, vy)`. -/
noncomputable def voronetsPosXPartial (ν : Fin s₁) : ℝ := ∂coord (fun x' ↦ Φ t (x', y, vy)) x ν
/-- Partial derivative `∂Φ/∂y_k` of `Φ(t, x, y, vy)`. -/
noncomputable def voronetsPosYPartial (k : Fin s₂) : ℝ := ∂coord (fun y' ↦ Φ t (x, y', vy)) y k
/-- Partial derivative `∂Φ/∂ẏ_k` of `Φ(t, x, y, vy)`. -/
noncomputable def voronetsVelYPartial (k : Fin s₂) : ℝ := ∂coord (fun vy' ↦ Φ t (x, y, vy')) vy k
local notation "vJX" => voronetsPosXPartial
local notation "vJY" => voronetsPosYPartial
local notation "vJV" => voronetsVelYPartial
@[simp, grind =] theorem voronetsPosXPartial_apply (ν : Fin s₁) :
    vJX Φ t x y vy ν = fderiv ℝ (fun x' ↦ Φ t (x', y, vy)) x (eSingle ν 1) := by rfl
@[simp, grind =] theorem voronetsPosYPartial_apply (k : Fin s₂) :
    vJY Φ t x y vy k = fderiv ℝ (fun y' ↦ Φ t (x, y', vy)) y (eSingle k 1) := by rfl
@[simp, grind =] theorem voronetsVelYPartial_apply (k : Fin s₂) :
    vJV Φ t x y vy k = fderiv ℝ (fun vy' ↦ Φ t (x, y, vy')) vy (eSingle k 1) := by rfl
end VoronetsDefs
local notation "vJX" => voronetsPosXPartial
local notation "vJY" => voronetsPosYPartial
local notation "vJV" => voronetsVelYPartial
/-- Generalized Voronets family `L_α = ẋ_α - Φ_α(t, x, y, ẏ)` and `L_{s₁ + m} = ẏ_m`. -/
noncomputable def voronetsFamily (Φ : Fin s₁ → VoronetsFn s₁ s₂) :
    Fin (s₁ + s₂) → MechanicsFn s₁ s₂ :=
  Fin.addCases (fun α t zv ↦ zv.2 (cAdd s₂ α) - Φ α t (xPt zv.1, yPt zv.1, yPt zv.2))
    (fun m _ zv ↦ zv.2 (nAdd s₁ m))
local notation "vFam" => voronetsFamily
/-- The `s₁` generalized Voronets constraints `L_α = ẋ_α - Φ_α(t, x, y, ẏ)`. -/
noncomputable abbrev voronetsConstraints (Φ : Fin s₁ → VoronetsFn s₁ s₂) :
    Fin s₁ → MechanicsFn s₁ s₂ := fun α ↦ vFam Φ (cAdd s₂ α)
local notation "vCon" => voronetsConstraints
section VoronetsFamilySimp
variable (Φ : Fin s₁ → VoronetsFn s₁ s₂) (t : ℝ) (zv : PhasePt (s₁ + s₂))
@[simp, grind =] theorem voronetsFamily_castAdd (α : Fin s₁) :
    vFam Φ (cAdd s₂ α) t zv = zv.2 (cAdd s₂ α) - Φ α t (xPt zv.1, yPt zv.1, yPt zv.2) := by
  unfold voronetsFamily; rw [Fin.addCases_left]
@[simp] theorem voronetsFamily_castLE (α : Fin s₁) :
    vFam Φ (Fin.castLE (Nat.le_add_right s₁ s₂) α) = vFam Φ (cAdd s₂ α) := by rfl
@[simp, grind =] theorem voronetsFamily_natAdd (m : Fin s₂) :
    vFam Φ (nAdd s₁ m) t zv = zv.2 (nAdd s₁ m) := by simp [voronetsFamily]
theorem voronetsConstraints_apply (α : Fin s₁) :
    vCon Φ α t zv = zv.2 (cAdd s₂ α) - Φ α t (xPt zv.1, yPt zv.1, yPt zv.2) :=
  voronetsFamily_castAdd Φ t zv α
end VoronetsFamilySimp
/-- Slice differentiability of `Φ` in `vy`. -/
theorem differentiableAt_voronets_vy {Φ : VoronetsFn s₁ s₂} {t : ℝ} {x : PhaseVec s₁}
    {y vy : PhaseVec s₂} (hΦ : DifferentiableAt ℝ (uncurry Φ) (t, (x, y, vy))) :
    DifferentiableAt ℝ (fun vy' ↦ Φ t (x, y, vy')) vy :=
  hΦ.comp (f := fun vy' ↦ (t, (x, y, vy'))) vy ((differentiableAt_const t).prodMk
    ((differentiableAt_const x).prodMk ((differentiableAt_const y).prodMk differentiableAt_id)))
section VoronetsPartials
variable {Φ : Fin s₁ → VoronetsFn s₁ s₂} {t : ℝ} {z vz : PhaseVec (s₁ + s₂)}
  {γ : ℝ → PhaseVec (s₁ + s₂)}
/-- Continuous linear map extracting `(t, x, y, ẏ)` from the phase-space jet `(t, z, ż)`. -/
@[expose] noncomputable def voronetsJetCLM (s₁ s₂ : ℕ) :
    (ℝ × PhasePt (s₁ + s₂)) →L[ℝ] (ℝ × VorPt s₁ s₂) :=
  let π₁ := (cF ℝ _ _).comp (cS ℝ _ _); let π₂ := (cS ℝ _ _).comp (cS ℝ _ _)
  (cF ℝ _ _).prod (((fstC s₁ s₂).comp π₁).prod
    (((sndC s₁ s₂).comp π₁).prod ((sndC s₁ s₂).comp π₂)))
/-- `C^n` regularity of `voronetsFamily Φ i` from `C^n` regularity of `Φ`. -/
theorem contDiffAt_voronetsFamily {n : ℕ∞ω}
    (hΦ : ∀ α : Fin s₁, ContDiffAt ℝ n (uncurry (Φ α)) (t, (xPt z, yPt z, yPt vz)))
    (i : Fin (s₁ + s₂)) : ContDiffAt ℝ n (uncurry (vFam Φ i)) (t, (z, vz)) :=
  let P (j : Fin (s₁ + s₂)) : (ℝ × PhasePt (s₁ + s₂)) →L[ℝ] ℝ :=
    (eProj j : PhaseVec (s₁ + s₂) →L[ℝ] ℝ).comp ((cS ℝ _ _).comp (cS ℝ _ _))
  Fin.addCases (fun α ↦ (show uncurry (vFam Φ (cAdd s₂ α)) =
      ⇑(P (cAdd s₂ α)) - (uncurry (Φ α) ∘ voronetsJetCLM s₁ s₂) by
        ext ⟨_, _⟩; simp [P, voronetsJetCLM]) ▸ (P _).contDiff.contDiffAt.sub
      (ContDiffAt.comp (t, (z, vz)) (hΦ α) (voronetsJetCLM s₁ s₂).contDiff.contDiffAt))
    (fun m ↦ (show uncurry (vFam Φ (nAdd s₁ m)) = ⇑(P (nAdd s₁ m)) by
      ext ⟨_, _⟩; simp [P]) ▸ (P _).contDiff.contDiffAt) i
private lemma fderiv_voronetsFamily_vel {α : Fin s₁}
    (hd : DifferentiableAt ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz)) :
    fderiv ℝ (fun u ↦ vFam Φ (cAdd s₂ α) t (z, u)) vz =
      (eProj (cAdd s₂ α) : PhaseVec (s₁ + s₂) →L[ℝ] ℝ) -
        (fderiv ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz)).comp (sndC s₁ s₂) := by
  let P : PhaseVec (s₁ + s₂) →L[ℝ] ℝ := eProj (cAdd s₂ α)
  rw [show (fun u ↦ vFam Φ (cAdd s₂ α) t (z, u)) = ⇑P - (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) ∘
      yPt by ext u; simp [P],
    (P.hasFDerivAt.sub (hd.hasFDerivAt.comp vz (sndC s₁ s₂).hasFDerivAt)).fderiv]
theorem velPartial_voronetsFamily_castAdd_castAdd {α : Fin s₁}
    (hd : DifferentiableAt ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz)) (β : Fin s₁) :
    vPart (vFam Φ (cAdd s₂ α)) t z vz (cAdd s₂ β) = if β = α then 1 else 0 := by
  rw [velPartial_apply, fderiv_voronetsFamily_vel hd]
  simp [PiLp.proj_apply, EuclideanSpace.single, Fin.castAdd_inj, eq_comm]
theorem velPartial_voronetsFamily_castAdd_natAdd {α : Fin s₁}
    (hd : DifferentiableAt ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz)) (k : Fin s₂) :
    vPart (vFam Φ (cAdd s₂ α)) t z vz (nAdd s₁ k) = - vJV (Φ α) t (xPt z) (yPt z) (yPt vz) k := by
  rw [velPartial_apply, fderiv_voronetsFamily_vel hd]
  simp [PiLp.proj_apply, EuclideanSpace.single, castAdd_ne_natAdd α k]
theorem velPartial_voronetsFamily_natAdd (Φ : Fin s₁ → VoronetsFn s₁ s₂)
    (t : ℝ) (z vz : PhaseVec (s₁ + s₂)) (m : Fin s₂) (j : Fin (s₁ + s₂)) :
    vPart (vFam Φ (nAdd s₁ m)) t z vz j = if j = nAdd s₁ m then 1 else 0 := by
  let P : PhaseVec (s₁ + s₂) →L[ℝ] ℝ := eProj (nAdd s₁ m)
  rw [velPartial_apply, show (fun u ↦ vFam Φ (nAdd s₁ m) t (z, u)) = P by ext u; simp [P],
    P.hasFDerivAt.fderiv]; simp [P, PiLp.proj_apply, EuclideanSpace.single, eq_comm]
theorem differentiableAt_voronetsLift_pos {α : Fin s₁}
    (hd : DifferentiableAt ℝ (uncurry (Φ α)) (t, (xPt z, yPt z, yPt vz))) :
    DifferentiableAt ℝ (fun z' ↦ Φ α t (xPt z', yPt z', yPt vz)) z :=
  hd.comp (f := fun z' ↦ (t, (xPt z', yPt z', yPt vz))) z ((differentiableAt_const t).prodMk
    ((fstC s₁ s₂).differentiableAt.prodMk
      ((sndC s₁ s₂).differentiableAt.prodMk (differentiableAt_const (yPt vz)))))
theorem fderiv_voronetsFamily_pos {α : Fin s₁}
    (hd : DifferentiableAt ℝ (uncurry (Φ α)) (t, (xPt z, yPt z, yPt vz))) :
    fderiv ℝ (fun z' ↦ vFam Φ (cAdd s₂ α) t (z', vz)) z =
      - fderiv ℝ (fun z' ↦ Φ α t (xPt z', yPt z', yPt vz)) z := by
  rw [show (fun z' ↦ vFam Φ (cAdd s₂ α) t (z', vz)) = (fun _ ↦ vz (cAdd s₂ α)) -
      fun z' ↦ Φ α t (xPt z', yPt z', yPt vz) by ext z'; simp, ((hasFDerivAt_const _ z).sub
      (differentiableAt_voronetsLift_pos hd).hasFDerivAt).fderiv, zero_sub]
private lemma posPartial_voronetsFamily_slice {α : Fin s₁} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →L[ℝ] PhaseVec (s₁ + s₂)} {c : PhaseVec (s₁ + s₂)} {a w : E}
    {j : Fin (s₁ + s₂)} (hd : DifferentiableAt ℝ (uncurry (Φ α)) (t, (xPt z, yPt z, yPt vz)))
    (hLa : L a + c = z) (hLw : L w = eSingle j 1) {ψ : E → ℝ}
    (hψ : ∀ u, ψ u = Φ α t (xPt (L u + c), yPt (L u + c), yPt vz)) :
    pPart (vFam Φ (cAdd s₂ α)) t z vz j = - fderiv ℝ ψ a w := by
  rw [posPartial_apply, fderiv_voronetsFamily_pos hd, show ψ = fun u ↦
      Φ α t (xPt (L u + c), yPt (L u + c), yPt vz) from funext hψ, fderiv_comp_add_const
    (fun z' ↦ Φ α t (xPt z', yPt z', yPt vz)) (hLa.symm ▸ differentiableAt_voronetsLift_pos hd) w,
    hLa, hLw]; rfl
theorem posPartial_voronetsFamily_castAdd_castAdd {α : Fin s₁}
    (hd : DifferentiableAt ℝ (uncurry (Φ α)) (t, (xPt z, yPt z, yPt vz))) (ν : Fin s₁) :
    pPart (vFam Φ (cAdd s₂ α)) t z vz (cAdd s₂ ν) = - vJX (Φ α) t (xPt z) (yPt z) (yPt vz) ν :=
  posPartial_voronetsFamily_slice (L := inlC s₁ s₂) (c := inrC s₁ s₂ (yPt z))
    (a := xPt z) (w := eSingle ν 1) hd (by rw [← joinCoords_eq_inl_add_inr]; simp) (by simp)
    fun _ ↦ by rw [← joinCoords_eq_inl_add_inr]; simp
theorem posPartial_voronetsFamily_castAdd_natAdd {α : Fin s₁}
    (hd : DifferentiableAt ℝ (uncurry (Φ α)) (t, (xPt z, yPt z, yPt vz))) (k : Fin s₂) :
    pPart (vFam Φ (cAdd s₂ α)) t z vz (nAdd s₁ k) = - vJY (Φ α) t (xPt z) (yPt z) (yPt vz) k :=
  posPartial_voronetsFamily_slice (L := inrC s₁ s₂) (c := inlC s₁ s₂ (xPt z))
    (a := yPt z) (w := eSingle k 1) hd
    (by rw [add_comm (inrC s₁ s₂ _), ← joinCoords_eq_inl_add_inr]; simp) (by simp)
    fun _ ↦ by rw [add_comm (inrC s₁ s₂ _), ← joinCoords_eq_inl_add_inr]; simp
theorem posPartial_voronetsFamily_natAdd (Φ : Fin s₁ → VoronetsFn s₁ s₂)
    (t : ℝ) (z vz : PhaseVec (s₁ + s₂)) (m : Fin s₂) (j : Fin (s₁ + s₂)) :
    pPart (vFam Φ (nAdd s₁ m)) t z vz j = 0 := by
  rw [posPartial_apply, show (fun z' ↦ vFam Φ (nAdd s₁ m) t (z', vz)) = fun _ ↦ vz (nAdd s₁ m)
    by ext z'; simp]; simp
@[simp] theorem eulerLagrange_voronetsFamily_natAdd (Φ : Fin s₁ → VoronetsFn s₁ s₂)
    (γ : ℝ → PhaseVec (s₁ + s₂)) (t : ℝ) (m : Fin s₂) (j : Fin (s₁ + s₂)) :
    eLag (vFam Φ (nAdd s₁ m)) γ t j = 0 := by
  rw [eulerLagrange_def]; dsimp only
  rw [show (fun s ↦ vPart (vFam Φ (nAdd s₁ m)) s (γ s) (deriv γ s) j) = fun _ ↦
    if j = nAdd s₁ m then 1 else 0 by ext s; exact velPartial_voronetsFamily_natAdd ..]
  simp
theorem continuousAt_phaseJet (hγ : ContDiffAt ℝ 2 γ t) :
    ContinuousAt (fun s ↦ (s, (γ s, deriv γ s))) t :=
  continuousAt_id.prodMk (hγ.continuousAt.prodMk (hγ.derivWithin (m := 1) le_rfl).continuousAt)
theorem continuousAt_voronetsJet (hγ : ContDiffAt ℝ 2 γ t) :
    ContinuousAt (fun s ↦ (s, (xPt (γ s), yPt (γ s), yPt (deriv γ s)))) t :=
  (voronetsJetCLM s₁ s₂).continuous.continuousAt.comp (continuousAt_phaseJet hγ)
/-- Euler--Lagrange derivative `E_ν(L_α) = ∂Φ_α/∂x_ν` for `ν < s₁`. -/
theorem eulerLagrange_voronetsFamily_castAdd_castAdd {α : Fin s₁} (hγ : ContDiffAt ℝ 2 γ t)
    (hΦ : ContDiffAt ℝ 1 (uncurry (Φ α)) (t, (xPt (γ t), yPt (γ t), yPt (deriv γ t))))
    (ν : Fin s₁) : eLag (vFam Φ (cAdd s₂ α)) γ t (cAdd s₂ ν) =
      vJX (Φ α) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) ν := by
  have hev := ((continuousAt_voronetsJet hγ).eventually (hΦ.eventually (by simp))).mono fun _ hs ↦
    velPartial_voronetsFamily_castAdd_castAdd
      (differentiableAt_voronets_vy (hs.differentiableAt one_ne_zero)) ν
  rw [eulerLagrange_def]; dsimp only; rw [Filter.EventuallyEq.deriv_eq hev, deriv_const,
    posPartial_voronetsFamily_castAdd_castAdd (hΦ.differentiableAt one_ne_zero) ν]; ring
/-- Euler--Lagrange derivative `E_{s₁ + k}(L_α) = - d/dt(∂Φ_α/∂ẏ_k) + ∂Φ_α/∂y_k`. -/
theorem eulerLagrange_voronetsFamily_castAdd_natAdd {α : Fin s₁} (hγ : ContDiffAt ℝ 2 γ t)
    (hΦ : ContDiffAt ℝ 1 (uncurry (Φ α)) (t, (xPt (γ t), yPt (γ t), yPt (deriv γ t))))
    (k : Fin s₂) : eLag (vFam Φ (cAdd s₂ α)) γ t (nAdd s₁ k) =
      - deriv (fun s ↦ vJV (Φ α) s (xPt (γ s)) (yPt (γ s)) (yPt (deriv γ s)) k) t +
        vJY (Φ α) t (xPt (γ t)) (yPt (γ t)) (yPt (deriv γ t)) k := by
  have hev := ((continuousAt_voronetsJet hγ).eventually (hΦ.eventually (by simp))).mono fun _ hs ↦
    velPartial_voronetsFamily_castAdd_natAdd
      (differentiableAt_voronets_vy (hs.differentiableAt one_ne_zero)) k
  rw [eulerLagrange_def]; dsimp only; rw [Filter.EventuallyEq.deriv_eq hev, deriv.fun_neg,
    posPartial_voronetsFamily_castAdd_natAdd (hΦ.differentiableAt one_ne_zero) k]; ring
end VoronetsPartials
/-! ### 2. Corollary `BBB`: Local Generalized Voronets Form via Implicit Function Theorem -/
/-- **Corollary `BBB` (leading nonsingular velocity block).** `C¹` constraints `Lc` vanishing at
`(t₀, z₀, vz₀)` with nonsingular leading `s₁ × s₁` velocity block locally solve `vz_α = Φ_α`. -/
theorem corollary_BBB_leadingBlock {Lc : Fin s₁ → MechanicsFn s₁ s₂} {t₀ : ℝ}
    {z₀ vz₀ : PhaseVec (s₁ + s₂)}
    (hLc : ∀ α : Fin s₁, ContDiffAt ℝ 1 (uncurry (Lc α)) (t₀, (z₀, vz₀)))
    (hzero : ∀ α : Fin s₁, Lc α t₀ (z₀, vz₀) = 0)
    (hdet : IsUnit (Matrix.of fun α β : Fin s₁ ↦ vPart (Lc α) t₀ z₀ vz₀ (cAdd s₂ β)).det) :
    ∃ (U : Set (ℝ × PhasePt (s₁ + s₂))) (W : Set (ℝ × VorPt s₁ s₂))
      (Φ : Fin s₁ → VoronetsFn s₁ s₂), IsOpen U ∧ (t₀, (z₀, vz₀)) ∈ U ∧
      IsOpen W ∧ (t₀, (xPt z₀, yPt z₀, yPt vz₀)) ∈ W ∧
      (∀ α : Fin s₁, ContDiffOn ℝ 1 (uncurry (Φ α)) W) ∧
      (∀ α : Fin s₁, Φ α t₀ (xPt z₀, yPt z₀, yPt vz₀) = xPt vz₀ α) ∧
      (∀ t z vz, (t, (z, vz)) ∈ U → (t, (xPt z, yPt z, yPt vz)) ∈ W ∧
        ((∀ α : Fin s₁, Lc α t (z, vz) = 0) ↔
          ∀ α : Fin s₁, vz (cAdd s₂ α) = Φ α t (xPt z, yPt z, yPt vz))) := by
  set pt := (t₀, (z₀, vz₀))
  let S (α : Fin s₁) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (eSingle α (1 : ℝ))
  let fL (p : ℝ × PhasePt (s₁ + s₂)) : PhaseVec s₁ := ∑ α, S α (uncurry (Lc α) p)
  have hfL_app (p α) : fL p α = uncurry (Lc α) p := by
    simp [fL, S, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hfL_cd : ContDiffAt ℝ 1 fL pt :=
    ContDiffAt.sum fun α _ ↦ (S α).contDiff.contDiffAt.comp pt (hLc α)
  let dL := fderiv ℝ fL pt; let dR := voronetsJetCLM s₁ s₂
  let ιv : PhaseVec s₁ →L[ℝ] ℝ × PhasePt (s₁ + s₂) :=
    (0 : _ →L[ℝ] ℝ).prod ((0 : _ →L[ℝ] PhaseVec (s₁ + s₂)).prod (inlC s₁ s₂))
  have hdR_ιv (w) : dR (ιv w) = 0 := by ext <;> simp [dR, voronetsJetCLM, ιv]
  have hkerR (p) : p ∈ dR.ker ↔ p = ιv (xPt p.2.2) := ⟨fun hp ↦ by
    have ⟨h1, h2, h3, h4⟩ : p.1 = 0 ∧ xPt p.2.1 = 0 ∧ yPt p.2.1 = 0 ∧ yPt p.2.2 = 0 := by
      simpa [dR, voronetsJetCLM, Prod.ext_iff] using LinearMap.mem_ker.mp hp
    exact Prod.ext h1 (Prod.ext (by rw [← joinCoords_fstCoords_sndCoords p.2.1, h2, h3]; exact
      (splitCoordsEquiv s₁ s₂).map_zero) (by rw [← joinCoords_fstCoords_sndCoords p.2.2, h4]; simp
      [ιv])), fun hp ↦ hp ▸ LinearMap.mem_ker.mpr (hdR_ιv _)⟩
  let J : Matrix (Fin s₁) (Fin s₁) ℝ := Matrix.of fun α β ↦ vPart (Lc α) t₀ z₀ vz₀ (cAdd s₂ β)
  have hdL_ιv (w : PhaseVec s₁) (α : Fin s₁) : dL (ιv w) α = (J *ᵥ w.ofLp) α := by
    have hsum : HasFDerivAt fL (∑ β : Fin s₁,
        (S β).comp (fderiv ℝ (uncurry (Lc β)) pt)) pt :=
      HasFDerivAt.fun_sum fun β _ ↦
        (S β).hasFDerivAt.comp pt ((hLc β).differentiableAt one_ne_zero).hasFDerivAt
    have hvel : HasFDerivAt (fun u ↦ Lc α t₀ (z₀, u))
        ((fderiv ℝ (uncurry (Lc α)) pt).comp
          ((0 : PhaseVec (s₁ + s₂) →L[ℝ] ℝ).prod
            ((0 : PhaseVec (s₁ + s₂) →L[ℝ] PhaseVec (s₁ + s₂)).prod
              (ContinuousLinearMap.id ℝ (PhaseVec (s₁ + s₂)))))) vz₀ :=
      ((hLc α).differentiableAt one_ne_zero).hasFDerivAt.comp
        (f := fun u : PhaseVec (s₁ + s₂) ↦ (t₀, (z₀, u))) vz₀
        ((hasFDerivAt_const t₀ vz₀).prodMk ((hasFDerivAt_const z₀ vz₀).prodMk (hasFDerivAt_id vz₀)))
    have hcoord : dL (ιv w) α = fderiv ℝ (fun u ↦ Lc α t₀ (z₀, u)) vz₀ (inlC s₁ s₂ w) := by
      change fderiv ℝ fL pt (ιv w) α = _
      rw [hsum.fderiv, hvel.fderiv]; simp [S, Finset.sum_apply, EuclideanSpace.single,
        Pi.single_apply]
      rfl
    rw [hcoord, fderiv_vel_eq_sum_velPartial, Fin.sum_univ_add]; simp [J, Matrix.mulVec, dotProduct]
  have hrInv (y : PhaseVec s₁) : dL (ιv (WithLp.toLp 2 (J⁻¹ *ᵥ y.ofLp))) = y := by
    ext α; rw [hdL_ιv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hdet, Matrix.one_mulVec]
  let φ : ImplicitFunctionData ℝ (ℝ × PhasePt (s₁ + s₂)) (PhaseVec s₁) (ℝ × VorPt s₁ s₂) :=
    { leftFun := fL, leftDeriv := dL, rightFun := dR, rightDeriv := dR, pt
      hasStrictFDerivAt_leftFun :=
        hfL_cd.hasStrictFDerivAt (hfL_cd.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
      hasStrictFDerivAt_rightFun := dR.hasStrictFDerivAt
      range_leftDeriv := LinearMap.range_eq_top.mpr fun y ↦ ⟨_, hrInv y⟩
      range_rightDeriv := LinearMap.range_eq_top.mpr fun ⟨t, x, y, vy⟩ ↦
        ⟨(t, (joinCoords x y, joinCoords 0 vy)), by ext <;> simp [dR, voronetsJetCLM]⟩
      isCompl_ker := ⟨disjoint_iff_inf_le.mpr fun p ⟨hpL, hpR⟩ ↦ by
          have hpR' := (hkerR p).mp hpR
          have hpL' : dL p = 0 := LinearMap.mem_ker.mp hpL
          have hJw : J *ᵥ (xPt p.2.2).ofLp = 0 := by
            ext α; rw [← hdL_ιv, ← hpR', hpL']; rfl
          rw [Submodule.mem_bot, hpR', show xPt p.2.2 = 0 by
            ext β; simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hdet] using
              congrFun (congrArg (J⁻¹ *ᵥ ·) hJw) β, map_zero],
        codisjoint_iff_le_sup.mpr fun p _ ↦ let q := ιv (WithLp.toLp 2 (J⁻¹ *ᵥ (dL p).ofLp))
          Submodule.mem_sup.mpr ⟨p - q, by simp [q, hrInv], q, by simp [q, hdR_ιv],
            sub_add_cancel p q⟩⟩ }
  have hpeq : φ.prodFun = fun x ↦ (fL x, dR x) := funext φ.prodFun_apply
  have hpcd : ContDiffAt ℝ 1 φ.prodFun pt := hpeq ▸ hfL_cd.prodMk dR.contDiff.contDiffAt
  have hf' := φ.hasStrictFDerivAt.hasFDerivAt
  let e := hpcd.toOpenPartialHomeomorph φ.prodFun hf' one_ne_zero
  have he_coe : (e : _ → _) = φ.prodFun := hpcd.toOpenPartialHomeomorph_coe hf' one_ne_zero
  have hpt : φ.prodFun pt = (0, dR pt) := hpeq ▸ Prod.ext (by ext α; simp [hfL_app, pt, hzero]) rfl
  let zInr : (ℝ × VorPt s₁ s₂) → PhaseVec s₁ × (ℝ × VorPt s₁ s₂) := fun g ↦ (0, g)
  have hzInr : ContDiff ℝ 1 zInr := contDiff_const.prodMk contDiff_id; let ψ := e.symm ∘ zInr
  obtain ⟨W₁, hW₁, hg₁, hψ_on⟩ := (ContDiffAt.comp (dR pt) (show ContDiffAt ℝ 1 e.symm (0, dR pt)
    from hpt ▸ (hpcd.hasStrictFDerivAt hf' one_ne_zero).localInverse_def.symm ▸
      hpcd.to_localInverse hf' one_ne_zero) hzInr.contDiffAt).contDiffOn' (m := 1) le_rfl (by simp)
  rw [show insert (dR pt) univ ∩ W₁ = W₁ by ext x; simp] at hψ_on
  have hg₀ : dR pt ∈ zInr ⁻¹' e.target :=
    show (0, dR pt) ∈ e.target from
      hpt ▸ hpcd.image_mem_toOpenPartialHomeomorph_target hf' one_ne_zero
  have hpt_src : pt ∈ e.source := hpcd.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  let Pα (α : Fin s₁) : (ℝ × PhasePt (s₁ + s₂)) →L[ℝ] ℝ :=
    (eProj α : PhaseVec s₁ →L[ℝ] ℝ).comp ((fstC s₁ s₂).comp ((cS ℝ _ _).comp (cS ℝ _ _)))
  refine ⟨e.source ∩ dR ⁻¹' ((zInr ⁻¹' e.target) ∩ W₁), (zInr ⁻¹' e.target) ∩ W₁,
    fun α t q ↦ Pα α (ψ (t, q)), e.open_source.inter
      (((e.open_target.preimage hzInr.continuous).inter hW₁).preimage dR.continuous),
    ⟨hpt_src, hg₀, hg₁⟩, (e.open_target.preimage hzInr.continuous).inter hW₁, ⟨hg₀, hg₁⟩,
    fun α ↦ (Pα α).contDiff.comp_contDiffOn (hψ_on.mono inter_subset_right), fun α ↦ by
      change Pα α (ψ (dR pt)) = xPt vz₀ α
      rw [show ψ (dR pt) = pt from show e.symm (0, dR pt) = pt from hpt ▸ he_coe ▸ e.left_inv
        hpt_src]; rfl, fun t z vz hpU ↦ ⟨hpU.2, ?_⟩⟩
  let q := ψ (dR (t, (z, vz)))
  have hpr : (fL q, dR q) = (0, dR (t, (z, vz))) := by
    have h := e.right_inv hpU.2.1; rwa [he_coe, hpeq] at h
  refine ⟨fun hL α ↦ ?_, fun hv α ↦ ?_⟩
  · have hep : e (t, (z, vz)) = (0, dR (t, (z, vz))) :=
      he_coe ▸ hpeq ▸ Prod.ext (by ext β; simp [hfL_app, hL β]) rfl
    change Pα α (t, (z, vz)) = Pα α (e.symm (0, dR (t, (z, vz)))); rw [← hep, e.left_inv hpU.1]
  · have hEq : (t, (z, vz)) = q := sub_eq_zero.mp <| ((hkerR _).mp (by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      exact (congrArg Prod.snd hpr).symm)).trans <| by
      rw [show xPt ((t, (z, vz)) - q).2.2 = 0 by ext β; exact sub_eq_zero.mpr (hv β), map_zero]
    change uncurry (Lc α) (t, (z, vz)) = 0
    simpa [hfL_app, hEq] using congrFun (congrArg WithLp.ofLp (congrArg Prod.fst hpr)) α
/-- Full row rank `M` of an `M × N` real matrix yields `M ≤ N` and a column permutation `σ` with
nonsingular leading `M × M` submatrix. -/
theorem exists_perm_isUnit_leading_submatrix_of_rank_eq
    {J : Matrix (Fin M) (Fin N) ℝ} (hrank : J.rank = M) :
    ∃ (hMN : M ≤ N) (σ : Equiv.Perm (Fin N)),
      IsUnit (Matrix.of fun α β : Fin M ↦ J α (σ (Fin.castLE hMN β))).det := by
  classical
  have hMN : M ≤ N := hrank ▸ J.rank_le_width
  have hspan_top : Submodule.span ℝ (Set.range J.col) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun])
  obtain ⟨b, -, -, hb_sub, hb_li⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ J.col) (Set.empty_subset Set.univ)
  let B : Module.Basis b ℝ (Fin M → ℝ) := Module.Basis.mk hb_li (by
    rw [← Set.image_eq_range]
    exact hspan_top.ge.trans (by rw [← Set.image_univ]; exact Submodule.span_le.mpr hb_sub))
  have hcard_b : Fintype.card b = M :=
    (Module.finrank_fin_fun (R := ℝ) (n := M)) ▸ (Module.finrank_eq_card_basis B).symm
  let s₀ : Set (Fin N) := {i : Fin N | i.1 < M}
  let es₀ : Fin M ≃ s₀ := ⟨fun α ↦ ⟨Fin.castLE hMN α, α.isLt⟩, fun i ↦ ⟨i.1.1, i.2⟩,
    fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
  let e₀ : s₀ ≃ b :=
    es₀.symm.trans (Fintype.equivOfCardEq ((Fintype.card_fin M).trans hcard_b.symm))
  let ec : (s₀ᶜ : Set (Fin N)) ≃ (bᶜ : Set (Fin N)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_compl_set,
      (Fintype.card_congr es₀.symm).trans (Fintype.card_fin M), hcard_b])
  let σ := ((Equiv.Set.compl e₀).symm ec).1; have hσ := ((Equiv.Set.compl e₀).symm ec).2
  let B' := B.reindex (es₀.trans e₀).symm
  have hB' (β : Fin M) : B' β = fun α ↦ J α (σ (Fin.castLE hMN β)) := by
    ext α; rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply,
      show B (e₀ (es₀ β)) = J.col (e₀ (es₀ β)).1 by
        simpa [B] using congrFun (Module.Basis.coe_mk hb_li _) (e₀ (es₀ β)), Matrix.col_apply]
    exact congrArg (J α) (hσ (es₀ β)).symm
  let R : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun β γ ↦ B'.repr (Pi.single γ 1) β
  refine ⟨hMN, σ, IsUnit.of_mul_eq_one R.det ?_⟩
  rw [← Matrix.det_mul, show (Matrix.of fun α β ↦ J α (σ (Fin.castLE hMN β))) * R = 1 by
    ext α γ; simp only [Matrix.mul_apply, R, Matrix.of_apply, Matrix.one_apply]
    have hr := congrFun (B'.sum_repr (Pi.single γ (1 : ℝ))) α
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hB', Pi.single_apply] at hr
    rw [← hr]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, Matrix.det_one]
/-- **Corollary `BBB` (`\label{BBB}`, Eq. `\eqref{qpr}`).** Every `C¹` constrained system with
full rank-`M` velocity Jacobian at `(t₀, x₀, v₀)` is locally in generalized Voronets form after a
coordinate permutation `σ : Equiv.Perm (Fin N)`. -/
theorem corollary_BBB {Lc : Fin M → ℝ → PhasePt N → ℝ} {t₀ : ℝ} {x₀ v₀ : PhaseVec N}
    (hLc : ∀ α : Fin M, ContDiffAt ℝ 1 (uncurry (Lc α)) (t₀, (x₀, v₀)))
    (hzero : ∀ α : Fin M, Lc α t₀ (x₀, v₀) = 0)
    (hrank : (Matrix.of fun (α : Fin M) (j : Fin N) ↦ vPart (Lc α) t₀ x₀ v₀ j).rank = M) :
    ∃ (hMN : M ≤ N) (σ : Equiv.Perm (Fin N)) (U : Set (ℝ × PhasePt N))
      (W : Set (ℝ × PhaseVec N × PhaseVec (N - M)))
      (Φ : Fin M → ℝ → PhaseVec N × PhaseVec (N - M) → ℝ),
      let vr : PhaseVec N → PhaseVec (N - M) :=
        fun v ↦ WithLp.toLp 2 fun k : Fin (N - M) ↦ v (σ ⟨M + k.1, by omega⟩)
      IsOpen U ∧ (t₀, (x₀, v₀)) ∈ U ∧ IsOpen W ∧ (t₀, (x₀, vr v₀)) ∈ W ∧
      (∀ α : Fin M, ContDiffOn ℝ 1 (uncurry (Φ α)) W) ∧
      (∀ α : Fin M, Φ α t₀ (x₀, vr v₀) = v₀ (σ (Fin.castLE hMN α))) ∧
      (∀ t x v, (t, (x, v)) ∈ U → (t, (x, vr v)) ∈ W ∧
        ((∀ α : Fin M, Lc α t (x, v) = 0) ↔
          ∀ α : Fin M, v (σ (Fin.castLE hMN α)) = Φ α t (x, vr v))) := by
  obtain ⟨hMN, σ, hdet⟩ := exists_perm_isUnit_leading_submatrix_of_rank_eq hrank
  let idx : Fin (M + (N - M)) ≃ Fin N := (finCongr (Nat.add_sub_of_le hMN)).trans σ
  let Eeq : PhaseVec (M + (N - M)) ≃L[ℝ] PhaseVec N := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ WithLp.toLp 2 (z.ofLp ∘ idx.symm),
      invFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ idx),
      left_inv := fun _ ↦ by ext i; simp, right_inv := fun _ ↦ by ext j; simp,
      map_add' := fun _ _ ↦ by ext j; simp, map_smul' := fun _ _ ↦ by ext j; simp }
  let Lc' : Fin M → MechanicsFn M (N - M) := fun α t zv ↦ Lc α t (Eeq zv.1, Eeq zv.2)
  let z₀ := Eeq.symm x₀; let vz₀ := Eeq.symm v₀
  let Pprod := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (Eeq.prodCongr Eeq)
  have hPpt : Pprod (t₀, (z₀, vz₀)) = (t₀, (x₀, v₀)) := by simp [Pprod, z₀, vz₀]
  have hdet' : IsUnit (Matrix.of fun α β : Fin M ↦
      vPart (Lc' α) t₀ z₀ vz₀ (cAdd (N - M) β)).det := by
    suffices h : (Matrix.of fun α β : Fin M ↦ vPart (Lc' α) t₀ z₀ vz₀ (cAdd (N - M) β)) =
        Matrix.of fun α β : Fin M ↦ vPart (Lc α) t₀ x₀ v₀ (σ (Fin.castLE hMN β)) by rwa [h]
    ext α β; simp only [Matrix.of_apply, velPartial_apply]
    have hcomp : HasFDerivAt ((fun u ↦ Lc α t₀ (x₀, u)) ∘ Eeq)
        ((fderiv ℝ (fun u ↦ Lc α t₀ (x₀, u)) v₀).comp Eeq.toContinuousLinearMap) vz₀ := by
      simpa only [vz₀, Eeq.apply_symm_apply] using ((Eeq.apply_symm_apply v₀ ▸
        (differentiableAt_vel_of_uncurry ((hLc α).differentiableAt one_ne_zero)).hasFDerivAt :
        HasFDerivAt (fun u ↦ Lc α t₀ (x₀, u)) _ (Eeq vz₀))).comp vz₀ Eeq.hasFDerivAt
    rw [show (fun u ↦ Lc' α t₀ (z₀, u)) = (fun u ↦ Lc α t₀ (x₀, u)) ∘ Eeq by
      ext u; simp [Lc', z₀], hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]; congr 1; ext j; obtain ⟨i, rfl⟩ := idx.surjective j
    change (eSingle (cAdd (N - M) β) (1 : ℝ)) (idx.symm (idx i)) = _
    rw [Equiv.symm_apply_apply, show σ (Fin.castLE hMN β) = idx (cAdd (N - M) β) from
      congrArg σ (Fin.ext rfl)]; simp [EuclideanSpace.single]
  obtain ⟨U', W', Φ', hU'_o, _, hW'_o, hW₀, hΦ'_cd, hΦ'_0, hU'_iff⟩ := corollary_BBB_leadingBlock
    (fun α ↦ ContDiffAt.comp (t₀, (z₀, vz₀)) (hPpt ▸ hLc α) Pprod.contDiff.contDiffAt)
    (fun α ↦ by simp [Lc', z₀, vz₀, hzero α]) hdet'
  let Qx : (ℝ × PhaseVec N × PhaseVec (N - M)) →L[ℝ] PhaseVec (M + (N - M)) :=
    Eeq.symm.toContinuousLinearMap.comp ((cF ℝ _ _).comp (cS ℝ _ _))
  let Qmap : (ℝ × PhaseVec N × PhaseVec (N - M)) →L[ℝ] (ℝ × VorPt M (N - M)) :=
    (cF ℝ _ _).prod (((fstC M (N - M)).comp Qx).prod
      (((sndC M (N - M)).comp Qx).prod ((cS ℝ _ _).comp (cS ℝ _ _))))
  have hsnd (v : PhaseVec N) : yPt (Eeq.symm v) =
      WithLp.toLp 2 fun k : Fin (N - M) ↦ v (σ ⟨M + k.1, by omega⟩) := by
    ext k; exact congrArg (fun j ↦ v.ofLp (σ j)) (Fin.ext rfl)
  have hfst (v : PhaseVec N) (α : Fin M) : Eeq.symm v (cAdd (N - M) α) =
      v (σ (Fin.castLE hMN α)) := congrArg (fun j ↦ v.ofLp (σ j)) (Fin.ext rfl)
  refine ⟨hMN, σ, Pprod.symm ⁻¹' U', Qmap ⁻¹' W', fun α t xvr ↦ uncurry (Φ' α) (Qmap (t, xvr)),
    hU'_o.preimage Pprod.symm.continuous,
    by change Pprod.symm (t₀, (x₀, v₀)) ∈ U'; rwa [← hPpt, Pprod.symm_apply_apply],
    hW'_o.preimage Qmap.continuous,
    by change Qmap (t₀, (x₀, _)) ∈ W'
       dsimp [Qmap, Qx]; simp only [fstC_apply, sndC_apply, ← hsnd v₀]; exact hW₀,
    fun α ↦ (hΦ'_cd α).comp Qmap.contDiff.contDiffOn (Set.mapsTo_preimage _ _), fun α ↦ by
      change uncurry (Φ' α) (Qmap (t₀, (x₀, _))) = v₀ (σ (Fin.castLE hMN α))
      dsimp [Qmap, Qx]; simp only [fstC_apply, sndC_apply, ← hsnd v₀]
      exact (hΦ'_0 α).trans (hfst v₀ α), fun t x v hpU ↦ ?_⟩
  obtain ⟨hWmem, hiff⟩ := hU'_iff t (Eeq.symm x) (Eeq.symm v) hpU
  exact ⟨by change Qmap (t, (x, _)) ∈ W'
            dsimp [Qmap, Qx]; simp only [fstC_apply, sndC_apply, ← hsnd v]; exact hWmem,
    ((forall_congr' fun _ ↦ by simp [Lc']).symm.trans hiff).trans
      (forall_congr' fun α ↦ by
        rw [hfst v α]; dsimp [Qmap, Qx]; simp only [fstC_apply, sndC_apply, ← hsnd v])⟩
/-! ### 3. Theorem `A0`: Generalized Voronets Equations and Transpositional Relations -/

section VoronetsW1
variable (Φ : Fin s₁ → VoronetsFn s₁ s₂) (t : ℝ) (z vz : PhaseVec (s₁ + s₂))
/-- Explicit inverse `[I, -B; 0, I]` of `W₁` for `voronetsFamily Φ` (Eq. `\eqref{45}`). -/
noncomputable def voronetsW1Inv : Matrix (Fin (s₁ + s₂)) (Fin (s₁ + s₂)) ℝ :=
  Matrix.of <| Fin.addCases
    (fun α ↦ Fin.addCases (fun β ↦ if β = α then 1 else 0)
      (fun k ↦ -vPart (vFam Φ (cAdd s₂ α)) t z vz (nAdd s₁ k)))
    (fun m ↦ Fin.addCases (fun _ ↦ 0) (fun k ↦ if k = m then 1 else 0))
@[simp, grind =] theorem voronetsW1Inv_castAdd_castAdd (α β : Fin s₁) :
    voronetsW1Inv Φ t z vz (cAdd s₂ α) (cAdd s₂ β) = if β = α then 1 else 0 := by
  unfold voronetsW1Inv; simp
@[simp, grind =] theorem voronetsW1Inv_castAdd_natAdd (α : Fin s₁) (k : Fin s₂) :
    voronetsW1Inv Φ t z vz (cAdd s₂ α) (nAdd s₁ k) =
      -vPart (vFam Φ (cAdd s₂ α)) t z vz (nAdd s₁ k) := by unfold voronetsW1Inv; simp
@[simp, grind =] theorem voronetsW1Inv_natAdd_castAdd (m : Fin s₂) (β : Fin s₁) :
    voronetsW1Inv Φ t z vz (nAdd s₁ m) (cAdd s₂ β) = 0 := by unfold voronetsW1Inv; simp
@[simp, grind =] theorem voronetsW1Inv_natAdd_natAdd (m k : Fin s₂) :
    voronetsW1Inv Φ t z vz (nAdd s₁ m) (nAdd s₁ k) = if k = m then 1 else 0 := by
  unfold voronetsW1Inv; simp
end VoronetsW1
section VoronetsA0Core
variable {Φ : Fin s₁ → VoronetsFn s₁ s₂} {t : ℝ} {z vz : PhaseVec (s₁ + s₂)}
  {γ : ℝ → PhaseVec (s₁ + s₂)}
/-- `W₁` is upper unitriangular, so `|W₁| = 1` (Theorem `A0`, Eq. `\eqref{45}`). -/
theorem voronetsW1_det_eq_one
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz)) :
    (vJac (vFam Φ) t z vz).det = 1 := by
  have htri : (vJac (vFam Φ) t z vz).IsUpperTriangular := fun i j hji ↦ by
    change j < i at hji; revert hji; refine Fin.addCases (fun α hji ↦ ?_) (fun m hji ↦ ?_) i
    · let β : Fin s₁ := ⟨j.1, lt_trans hji α.isLt⟩; have hj : j = cAdd s₂ β := Fin.ext rfl
      rw [hj, velocityJacobian_apply, velPartial_voronetsFamily_castAdd_castAdd (hΦ α) β]
      simp [show β ≠ α from fun h ↦ hji.ne (by rw [hj, h])]
    · rw [velocityJacobian_apply, velPartial_voronetsFamily_natAdd]; simp [hji.ne]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ Fin.addCases (fun α ↦ by
      rw [velocityJacobian_apply, velPartial_voronetsFamily_castAdd_castAdd (hΦ α) α]; simp)
    (fun m ↦ by rw [velocityJacobian_apply, velPartial_voronetsFamily_natAdd]; simp) i
/-- Right-inverse relation `W₁ * voronetsW1Inv = 1`. -/
theorem voronetsW1_mul_voronetsW1Inv
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz)) :
    vJac (vFam Φ) t z vz * voronetsW1Inv Φ t z vz = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  refine Fin.addCases (fun α ↦ ?_) (fun m ↦ ?_) i <;>
    refine Fin.addCases (fun β ↦ ?_) (fun k ↦ ?_) j
  · simp only [velocityJacobian_apply, velPartial_voronetsFamily_castAdd_castAdd (hΦ α),
      voronetsW1Inv_castAdd_castAdd, voronetsW1Inv_natAdd_castAdd, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, Fin.castAdd_inj]
    rw [Finset.sum_eq_single α] <;> simp +contextual [eq_comm]
  · simp only [velocityJacobian_apply, velPartial_voronetsFamily_castAdd_castAdd (hΦ α),
      velPartial_voronetsFamily_castAdd_natAdd (hΦ _), voronetsW1Inv_castAdd_natAdd,
      voronetsW1Inv_natAdd_natAdd, Matrix.one_apply, castAdd_ne_natAdd α k, ↓reduceIte, neg_neg]
    rw [Finset.sum_eq_single α (fun _ _ h ↦ by simp [h]) (by simp),
      Finset.sum_eq_single k (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
  · simp only [velocityJacobian_apply, velPartial_voronetsFamily_natAdd,
      voronetsW1Inv_castAdd_castAdd, voronetsW1Inv_natAdd_castAdd, Matrix.one_apply,
      castAdd_ne_natAdd _ m, natAdd_ne_castAdd β m, ↓reduceIte, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
  · simp only [velocityJacobian_apply, velPartial_voronetsFamily_natAdd,
      voronetsW1Inv_castAdd_natAdd, voronetsW1Inv_natAdd_natAdd, Matrix.one_apply, Fin.natAdd_inj,
      castAdd_ne_natAdd _ m, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single m] <;> simp +contextual [eq_comm]
/-- Explicit inverse `W₁⁻¹ = voronetsW1Inv` (Eq. `\eqref{45}`). -/
theorem voronetsW1_inv
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ (fun vy' ↦ Φ α t (xPt z, yPt z, vy')) (yPt vz)) :
    (vJac (vFam Φ) t z vz)⁻¹ = voronetsW1Inv Φ t z vz :=
  Matrix.inv_eq_right_inv (voronetsW1_mul_voronetsW1Inv hΦ)
/-- **Equation `\eqref{46}`.** `W₁⁻¹ * Ω₁ = Ω₁`. -/
theorem voronetsW1_inv_mul_omega1
    (hΦ : ∀ α : Fin s₁, DifferentiableAt ℝ
      (fun vy' ↦ Φ α t (xPt (γ t), yPt (γ t), vy')) (yPt (deriv γ t))) :
    (vJac (vFam Φ) t (γ t) (deriv γ t))⁻¹ * elMat (vFam Φ) γ t = elMat (vFam Φ) γ t := by
  rw [voronetsW1_inv hΦ]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp
end VoronetsA0Core
/-- **Equation `\eqref{Ra2}`.** Gauge equivalence of `extendedLagrangian` to `lam0 = 0`. -/
theorem voronets_extendedLagrangian_lagrangianEquiv (L₀ : MechanicsFn s₁ s₂)
    (Φ : Fin s₁ → VoronetsFn s₁ s₂) (lam : Fin s₁ → ℝ → ℝ) (lam0 : Fin (s₁ + s₂) → ℝ) :
    LagrangianEquiv (extendedLagrangian (Nat.le_add_right s₁ s₂) L₀ (vFam Φ) lam lam0)
      (extendedLagrangian (Nat.le_add_right s₁ s₂) L₀ (vFam Φ) lam 0) := by
  refine extendedLagrangian_lagrangianEquiv_classical (Nat.le_add_right s₁ s₂)
    L₀ (vFam Φ) lam lam0 fun j hj ↦ Or.inr ?_
  let m : Fin s₂ := ⟨j.1 - s₁, by omega⟩
  have hj_eq : j = nAdd s₁ m := Fin.ext (by dsimp [m]; omega)
  let P : PhaseVec (s₁ + s₂) →L[ℝ] ℝ := eProj j
  refine ⟨fun _ z ↦ P z, P.contDiff.comp contDiff_snd, ?_⟩
  ext s ⟨z, vz⟩; rw [hj_eq, voronetsFamily_natAdd, totalTimeDeriv_def]
  simp only [deriv_const, zero_add, partialDeriv_apply, P.hasFDerivAt.fderiv]
  simp [P, PiLp.proj_apply, EuclideanSpace.single, hj_eq]
end Papers.arxiv_1402_5827
