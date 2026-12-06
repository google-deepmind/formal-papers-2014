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

public import Papers.arxiv_1408_0242.Defs
public import Papers.arxiv_1408_0242.ChainRules
public import TauCeti.Algebra.Lie.Pi

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Lie Symmetries of the Two-Dimensional Ricci Flow Equation

Formalizes Section 2 of Nadjafikhah–Jafari (`main.tex`, lines 54–100)
under standard Lean axioms:

1. **Table 1**: The full commutator table of the six-dimensional symmetry Lie algebra
   `RicciFlowLieAlgebra` and the matching concrete vector-field commutators of `vfX` on `C²`
   functions over `ℝ⁴` via Schwarz's theorem (`ContDiffAt.isSymmSndFDerivAt`).
2. **Eq. (4)**: The one-parameter group laws (`symGroup_zero`, `symGroup_add`) and infinitesimal
   generator ODEs (`hasDerivAt_symGroup`, `hasDerivAt_symGroup_zero`) for `symGroup`.
3. **Theorem 2.1**: The six symmetry actions `actG1`–`actG6` on functions `f : ℝ → ℝ → ℝ → ℝ`,
   their exact pointwise PDE transformation identities under `ricciFlow2DOp`, solution preservation
   on arbitrary open domains (`theorem_2_1_g1`–`theorem_2_1_g6`, `theorem_2_1_univ`), and a
   concrete non-constant global classical solution (`exists_nontrivial_ricciFlow2DSolution`).
-/

namespace Papers.arxiv_1408_0242

open TauCeti.LieAlgebra

public section

/-! ### Table 1: Abstract Lie Brackets in `RicciFlowLieAlgebra` -/

/-- The bracket of the `x`-translation and `x`-scaling generators satisfies `[X₁, X₅] = X₁`. -/
theorem lie_genX_0_4 : ⁅genX 0, genX 4⁆ = genX 0 := by
  funext k; fin_cases k <;>
    exact AffineLine.ext (by simp) (by simp)

/-- The bracket of the `y`-translation and `y`-scaling generators satisfies `[X₂, X₆] = X₂`. -/
theorem lie_genX_1_5 : ⁅genX 1, genX 5⁆ = genX 1 := by
  funext k; fin_cases k <;>
    exact AffineLine.ext (by simp) (by simp)

/-- The bracket of the `t`-translation and `t`-scaling generators satisfies `[X₃, X₄] = X₃`. -/
theorem lie_genX_2_3 : ⁅genX 2, genX 3⁆ = genX 2 := by
  funext k; fin_cases k <;>
    exact AffineLine.ext (by simp) (by simp)

/-- Antisymmetric twin `[X₅, X₁] = -X₁`. -/
theorem lie_genX_4_0 : ⁅genX 4, genX 0⁆ = -genX 0 := by
  rw [← lie_skew, lie_genX_0_4]

/-- Antisymmetric twin `[X₆, X₂] = -X₂`. -/
theorem lie_genX_5_1 : ⁅genX 5, genX 1⁆ = -genX 1 := by
  rw [← lie_skew, lie_genX_1_5]

/-- Antisymmetric twin `[X₄, X₃] = -X₃`. -/
theorem lie_genX_3_2 : ⁅genX 3, genX 2⁆ = -genX 2 := by
  rw [← lie_skew, lie_genX_2_3]

/-- The complete commutator table of the six symmetry generators in `RicciFlowLieAlgebra`. -/
theorem lie_genX_table (i j : Fin 6) :
    ⁅genX i, genX j⁆ =
      match i, j with
      | 0, 4 => genX 0
      | 1, 5 => genX 1
      | 2, 3 => genX 2
      | 3, 2 => -genX 2
      | 4, 0 => -genX 0
      | 5, 1 => -genX 1
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    (try exact lie_genX_0_4) <;>
    (try exact lie_genX_1_5) <;>
    (try exact lie_genX_2_3) <;>
    (try exact lie_genX_3_2) <;>
    (try exact lie_genX_4_0) <;>
    (try exact lie_genX_5_1) <;>
    (funext k; fin_cases k <;> exact AffineLine.ext (by simp) (by simp))

/-! ### Table 1: Concrete Vector-Field Commutators on `ℝ⁴` -/

/-- The infinitesimal vector field on `ℝ⁴` associated to an element of `RicciFlowLieAlgebra`. -/
def vfOfLie (X : RicciFlowLieAlgebra) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ∑ i : Fin 6, coordX X i • vfX i p

theorem vfOfLie_def (X : RicciFlowLieAlgebra) (p : ℝ × ℝ × ℝ × ℝ) :
    vfOfLie X p = ∑ i : Fin 6, coordX X i • vfX i p := by rfl

/-- On each basis generator, `vfOfLie` recovers the corresponding concrete vector field `vfX`. -/
theorem vfOfLie_genX (i : Fin 6) (p : ℝ × ℝ × ℝ × ℝ) : vfOfLie (genX i) p = vfX i p := by
  rw [vfOfLie_def]
  fin_cases i <;> simp [Fin.sum_univ_six]

/-- `vfOfLie` maps the zero Lie algebra element to the zero vector field. -/
@[simp] theorem vfOfLie_zero (p : ℝ × ℝ × ℝ × ℝ) : vfOfLie 0 p = 0 := by
  rw [vfOfLie_def]
  simp [Fin.sum_univ_six]

/-- `vfOfLie` respects negation of Lie algebra elements. -/
@[simp] theorem vfOfLie_neg (X : RicciFlowLieAlgebra) (p : ℝ × ℝ × ℝ × ℝ) :
    vfOfLie (-X) p = -vfOfLie X p := by
  rw [vfOfLie_def, vfOfLie_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_smul]
  congr 1
  fin_cases i <;> simp

/-- General commutator formula for differentiable vector fields acting on a `C²` function via
Schwarz's symmetry of second Fréchet derivatives. -/
theorem vfApply_commutator
    {V W : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ)} {I : (ℝ × ℝ × ℝ × ℝ) → ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} {dV dW : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ)}
    (hV : HasFDerivAt V dV p) (hW : HasFDerivAt W dW p) (hI : ContDiffAt ℝ 2 I p) :
    vfApply V (vfApply W I) p - vfApply W (vfApply V I) p =
      fderiv ℝ I p (dW (V p) - dV (W p)) := by
  have hF_diff : DifferentiableAt ℝ (fderiv ℝ I) p :=
    (hI.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF : HasFDerivAt (fderiv ℝ I) (fderiv ℝ (fderiv ℝ I) p) p := hF_diff.hasFDerivAt
  have hWI : HasFDerivAt (vfApply W I)
      ((fderiv ℝ I p).comp dW + (fderiv ℝ (fderiv ℝ I) p).flip (W p)) p := by
    have hEq : vfApply W I = fun q ↦ fderiv ℝ I q (W q) := by
      funext q; exact vfApply_def W I q
    rw [hEq]
    exact hF.clm_apply hW
  have hVI : HasFDerivAt (vfApply V I)
      ((fderiv ℝ I p).comp dV + (fderiv ℝ (fderiv ℝ I) p).flip (V p)) p := by
    have hEq : vfApply V I = fun q ↦ fderiv ℝ I q (V q) := by
      funext q; exact vfApply_def V I q
    rw [hEq]
    exact hF.clm_apply hV
  have hsymm : fderiv ℝ (fderiv ℝ I) p (V p) (W p) = fderiv ℝ (fderiv ℝ I) p (W p) (V p) :=
    (hI.isSymmSndFDerivAt (by norm_num)).eq (V p) (W p)
  rw [vfApply_def, vfApply_def, hWI.fderiv, hVI.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_sub]
  linarith

private noncomputable def dvfX (i : Fin 6) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 =>
    (0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
      ((0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))))
  | 4 =>
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      ((0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
        ((0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
          (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))))
  | 5 =>
    (0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
      ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).prod
        ((0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ).prod
          (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))))

private lemma dvfX_apply (i : Fin 6) (x y t u : ℝ) :
    dvfX i (x, y, t, u) =
      match i with
      | 0 => (0, 0, 0, 0)
      | 1 => (0, 0, 0, 0)
      | 2 => (0, 0, 0, 0)
      | 3 => (0, 0, t, u)
      | 4 => (x, 0, 0, -u)
      | 5 => (0, y, 0, -u) := by
  fin_cases i <;> rfl

private lemma hasFDerivAt_vfX (i : Fin 6) (p : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (vfX i) (dvfX i) p := by
  fin_cases i <;> dsimp
  · have hEq : vfX 0 = fun _ : ℝ × ℝ × ℝ × ℝ ↦ ((1, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) := by
      funext ⟨x, y, t, u⟩; exact vfX_0 x y t u
    rw [hEq]; exact hasFDerivAt_const _ p
  · have hEq : vfX 1 = fun _ : ℝ × ℝ × ℝ × ℝ ↦ ((0, 1, 0, 0) : ℝ × ℝ × ℝ × ℝ) := by
      funext ⟨x, y, t, u⟩; exact vfX_1 x y t u
    rw [hEq]; exact hasFDerivAt_const _ p
  · have hEq : vfX 2 = fun _ : ℝ × ℝ × ℝ × ℝ ↦ ((0, 0, 1, 0) : ℝ × ℝ × ℝ × ℝ) := by
      funext ⟨x, y, t, u⟩; exact vfX_2 x y t u
    rw [hEq]; exact hasFDerivAt_const _ p
  · have hEq : vfX 3 = dvfX 3 := by
      funext ⟨x, y, t, u⟩; rw [vfX_3, dvfX_apply]
    rw [hEq]; exact (dvfX 3).hasFDerivAt
  · have hEq : vfX 4 = dvfX 4 := by
      funext ⟨x, y, t, u⟩; rw [vfX_4, dvfX_apply]
    rw [hEq]; exact (dvfX 4).hasFDerivAt
  · have hEq : vfX 5 = dvfX 5 := by
      funext ⟨x, y, t, u⟩; rw [vfX_5, dvfX_apply]
    rw [hEq]; exact (dvfX 5).hasFDerivAt

private lemma dvfX_comm_eq_vfOfLie (i j : Fin 6) (p : ℝ × ℝ × ℝ × ℝ) :
    dvfX j (vfX i p) - dvfX i (vfX j p) = vfOfLie ⁅genX i, genX j⁆ p := by
  rcases p with ⟨x, y, t, u⟩
  rw [lie_genX_table i j]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [vfOfLie_neg, vfOfLie_genX, vfOfLie_zero, dvfX_apply, vfX_0, vfX_1, vfX_2,
      vfX_3, vfX_4, vfX_5] <;>
    simp [Prod.ext_iff]

/-- The concrete vector fields `vfX` realize the exact Lie bracket of `RicciFlowLieAlgebra` on
every `C²` function over `ℝ⁴`. -/
theorem vfApply_vfX_commutator_eq_lie (i j : Fin 6) {I : (ℝ × ℝ × ℝ × ℝ) → ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} (hI : ContDiffAt ℝ 2 I p) :
    vfApply (vfX i) (vfApply (vfX j) I) p - vfApply (vfX j) (vfApply (vfX i) I) p =
      vfApply (vfOfLie ⁅genX i, genX j⁆) I p := by
  rw [vfApply_commutator (hasFDerivAt_vfX i p) (hasFDerivAt_vfX j p) hI,
    dvfX_comm_eq_vfOfLie i j p, vfApply_def]

/-- All thirty-six concrete vector-field commutator entries of `vfX` on `C²` functions over `ℝ⁴`. -/
theorem vfApply_vfX_commutator_table (i j : Fin 6) {I : (ℝ × ℝ × ℝ × ℝ) → ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} (hI : ContDiffAt ℝ 2 I p) :
    vfApply (vfX i) (vfApply (vfX j) I) p - vfApply (vfX j) (vfApply (vfX i) I) p =
      match i, j with
      | 0, 4 => vfApply (vfX 0) I p
      | 1, 5 => vfApply (vfX 1) I p
      | 2, 3 => vfApply (vfX 2) I p
      | 3, 2 => -vfApply (vfX 2) I p
      | 4, 0 => -vfApply (vfX 0) I p
      | 5, 1 => -vfApply (vfX 1) I p
      | _, _ => 0 := by
  rw [vfApply_vfX_commutator_eq_lie i j hI, lie_genX_table i j]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [vfApply_def, vfOfLie_neg, vfOfLie_genX, vfOfLie_zero, map_neg, map_zero]

/-! ### Eq. (4): One-Parameter Symmetry Groups `symGroup` -/

/-- Every one-parameter symmetry group acts as the identity at parameter `0`. -/
@[simp] theorem symGroup_zero (i : Fin 6) (p : ℝ × ℝ × ℝ × ℝ) : symGroup i 0 p = p := by
  rcases p with ⟨x, y, t, u⟩
  fin_cases i <;> simp

/-- Every one-parameter symmetry group satisfies the group composition law in its parameter. -/
theorem symGroup_add (i : Fin 6) (s₁ s₂ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    symGroup i (s₁ + s₂) p = symGroup i s₁ (symGroup i s₂ p) := by
  rcases p with ⟨x, y, t, u⟩
  fin_cases i
  · simp; ring
  · simp; ring
  · simp; ring
  · simp [Real.exp_add]; constructor <;> ring
  · simp [Real.exp_add]; constructor <;> ring
  · simp [Real.exp_add]; constructor <;> ring

/-- Each one-parameter symmetry group is an integral curve of its infinitesimal generator `vfX`. -/
theorem hasDerivAt_symGroup (i : Fin 6) (p : ℝ × ℝ × ℝ × ℝ) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ symGroup i s p) (vfX i (symGroup i s₀ p)) s₀ := by
  rcases p with ⟨x, y, t, u⟩
  fin_cases i <;> dsimp
  · have hEq : (fun s ↦ symGroup 0 s (x, y, t, u)) = fun s ↦ (x + s, y, t, u) := by
      funext s; exact symGroup_0 s x y t u
    rw [hEq, symGroup_0, vfX_0]
    exact (((hasDerivAt_const s₀ x).add (hasDerivAt_id s₀)).congr_deriv (by ring)).prodMk
      ((hasDerivAt_const s₀ y).prodMk ((hasDerivAt_const s₀ t).prodMk (hasDerivAt_const s₀ u)))
  · have hEq : (fun s ↦ symGroup 1 s (x, y, t, u)) = fun s ↦ (x, y + s, t, u) := by
      funext s; exact symGroup_1 s x y t u
    rw [hEq, symGroup_1, vfX_1]
    exact (hasDerivAt_const s₀ x).prodMk
      ((((hasDerivAt_const s₀ y).add (hasDerivAt_id s₀)).congr_deriv (by ring)).prodMk
        ((hasDerivAt_const s₀ t).prodMk (hasDerivAt_const s₀ u)))
  · have hEq : (fun s ↦ symGroup 2 s (x, y, t, u)) = fun s ↦ (x, y, t + s, u) := by
      funext s; exact symGroup_2 s x y t u
    rw [hEq, symGroup_2, vfX_2]
    exact (hasDerivAt_const s₀ x).prodMk
      ((hasDerivAt_const s₀ y).prodMk
        ((((hasDerivAt_const s₀ t).add (hasDerivAt_id s₀)).congr_deriv (by ring)).prodMk
          (hasDerivAt_const s₀ u)))
  · have hEq : (fun s ↦ symGroup 3 s (x, y, t, u)) =
        fun s ↦ (x, y, t * Real.exp s, u * Real.exp s) := by
      funext s; exact symGroup_3 s x y t u
    rw [hEq, symGroup_3, vfX_3]
    have ht : HasDerivAt (fun s ↦ t * Real.exp s) (t * Real.exp s₀) s₀ :=
      (Real.hasDerivAt_exp s₀).const_mul t
    have hu : HasDerivAt (fun s ↦ u * Real.exp s) (u * Real.exp s₀) s₀ :=
      (Real.hasDerivAt_exp s₀).const_mul u
    exact (hasDerivAt_const s₀ x).prodMk ((hasDerivAt_const s₀ y).prodMk (ht.prodMk hu))
  · have hEq : (fun s ↦ symGroup 4 s (x, y, t, u)) =
        fun s ↦ (x * Real.exp s, y, t, u * Real.exp (-s)) := by
      funext s; exact symGroup_4 s x y t u
    rw [hEq, symGroup_4, vfX_4]
    have hx : HasDerivAt (fun s ↦ x * Real.exp s) (x * Real.exp s₀) s₀ :=
      (Real.hasDerivAt_exp s₀).const_mul x
    have hu : HasDerivAt (fun s ↦ u * Real.exp (-s)) (-(u * Real.exp (-s₀))) s₀ := by
      have hneg : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-s₀) * (-1)) s₀ :=
        (Real.hasDerivAt_exp (-s₀)).comp s₀ (hasDerivAt_neg s₀)
      exact (hneg.const_mul u).congr_deriv (by ring)
    exact hx.prodMk ((hasDerivAt_const s₀ y).prodMk ((hasDerivAt_const s₀ t).prodMk hu))
  · have hEq : (fun s ↦ symGroup 5 s (x, y, t, u)) =
        fun s ↦ (x, y * Real.exp s, t, u * Real.exp (-s)) := by
      funext s; exact symGroup_5 s x y t u
    rw [hEq, symGroup_5, vfX_5]
    have hy : HasDerivAt (fun s ↦ y * Real.exp s) (y * Real.exp s₀) s₀ :=
      (Real.hasDerivAt_exp s₀).const_mul y
    have hu : HasDerivAt (fun s ↦ u * Real.exp (-s)) (-(u * Real.exp (-s₀))) s₀ := by
      have hneg : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-s₀) * (-1)) s₀ :=
        (Real.hasDerivAt_exp (-s₀)).comp s₀ (hasDerivAt_neg s₀)
      exact (hneg.const_mul u).congr_deriv (by ring)
    exact (hasDerivAt_const s₀ x).prodMk (hy.prodMk ((hasDerivAt_const s₀ t).prodMk hu))

/-- At parameter `0`, the velocity of each one-parameter symmetry group equals `vfX i p`. -/
theorem hasDerivAt_symGroup_zero (i : Fin 6) (p : ℝ × ℝ × ℝ × ℝ) :
    HasDerivAt (fun s ↦ symGroup i s p) (vfX i p) 0 := by
  simpa only [symGroup_zero] using hasDerivAt_symGroup i p 0

/-! ### Theorem 2.1: Symmetry Actions on Solutions of the 2D Ricci Flow PDE -/

/-- Symmetry action of the `x`-translation group `g₁(s)` on functions `f(x, y, t)`. -/
def actG1 (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  f (x - s) y t

/-- Symmetry action of the `y`-translation group `g₂(s)` on functions `f(x, y, t)`. -/
def actG2 (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  f x (y - s) t

/-- Symmetry action of the `t`-translation group `g₃(s)` on functions `f(x, y, t)`. -/
def actG3 (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  f x y (t - s)

/-- Symmetry action of the `(t, u)`-scaling group `g₄(s)` on functions `f(x, y, t)`. -/
noncomputable def actG4 (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  f x y (t * Real.exp (-s)) * Real.exp s

/-- Symmetry action of the `(x, u)`-scaling group `g₅(s)` on functions `f(x, y, t)`. -/
noncomputable def actG5 (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  f (x * Real.exp (-s)) y t * Real.exp (-s)

/-- Symmetry action of the `(y, u)`-scaling group `g₆(s)` on functions `f(x, y, t)`. -/
noncomputable def actG6 (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  f x (y * Real.exp (-s)) t * Real.exp (-s)

@[simp] theorem actG1_apply (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    actG1 s f x y t = f (x - s) y t := by rfl

@[simp] theorem actG2_apply (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    actG2 s f x y t = f x (y - s) t := by rfl

@[simp] theorem actG3_apply (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    actG3 s f x y t = f x y (t - s) := by rfl

@[simp] theorem actG4_apply (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    actG4 s f x y t = f x y (t * Real.exp (-s)) * Real.exp s := by rfl

@[simp] theorem actG5_apply (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    actG5 s f x y t = f (x * Real.exp (-s)) y t * Real.exp (-s) := by rfl

@[simp] theorem actG6_apply (s : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    actG6 s f x y t = f x (y * Real.exp (-s)) t * Real.exp (-s) := by rfl

private lemma hasDerivAt_affine1 (k b x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ k * x' + b) k x :=
  (((hasDerivAt_id x).const_mul k).congr_deriv (mul_one k)).add_const b

private lemma partialX_affine (c kx bx ky by_ kt bt : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (kx * x + bx, ky * y + by_, kt * t + bt)) :
    partialX (fun x' y' t' ↦ c * f (kx * x' + bx) (ky * y' + by_) (kt * t' + bt)) x y t =
      c * kx * partialX f (kx * x + bx) (ky * y + by_) (kt * t + bt) := by
  rw [partialX_def]
  have hpath : HasDerivAt (fun x' : ℝ ↦ ((kx * x' + bx, ky * y + by_, kt * t + bt) :
      ℝ × ℝ × ℝ)) (kx, 0, 0) x :=
    (hasDerivAt_affine1 kx bx x).prodMk
      ((hasDerivAt_const x (ky * y + by_)).prodMk (hasDerivAt_const x (kt * t + bt)))
  have hcomp : HasDerivAt (fun x' ↦ f (kx * x' + bx) (ky * y + by_) (kt * t + bt))
      (partialX f (kx * x + bx) (ky * y + by_) (kt * t + bt) * kx) x := by
    have h := hf.hasFDerivAt.comp_hasDerivAt x hpath
    simpa only [Function.comp_def, uncurry3_apply, fderiv_uncurry3_apply hf, mul_zero,
      add_zero] using h
  rw [(hcomp.const_mul c).deriv]
  ring

private lemma partialY_affine (c kx bx ky by_ kt bt : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (kx * x + bx, ky * y + by_, kt * t + bt)) :
    partialY (fun x' y' t' ↦ c * f (kx * x' + bx) (ky * y' + by_) (kt * t' + bt)) x y t =
      c * ky * partialY f (kx * x + bx) (ky * y + by_) (kt * t + bt) := by
  rw [partialY_def]
  have hpath : HasDerivAt (fun y' : ℝ ↦ ((kx * x + bx, ky * y' + by_, kt * t + bt) :
      ℝ × ℝ × ℝ)) (0, ky, 0) y :=
    (hasDerivAt_const y (kx * x + bx)).prodMk
      ((hasDerivAt_affine1 ky by_ y).prodMk (hasDerivAt_const y (kt * t + bt)))
  have hcomp : HasDerivAt (fun y' ↦ f (kx * x + bx) (ky * y' + by_) (kt * t + bt))
      (partialY f (kx * x + bx) (ky * y + by_) (kt * t + bt) * ky) y := by
    have h := hf.hasFDerivAt.comp_hasDerivAt y hpath
    simpa only [Function.comp_def, uncurry3_apply, fderiv_uncurry3_apply hf, mul_zero,
      zero_add, add_zero] using h
  rw [(hcomp.const_mul c).deriv]
  ring

private lemma partialT_affine (c kx bx ky by_ kt bt : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (kx * x + bx, ky * y + by_, kt * t + bt)) :
    partialT (fun x' y' t' ↦ c * f (kx * x' + bx) (ky * y' + by_) (kt * t' + bt)) x y t =
      c * kt * partialT f (kx * x + bx) (ky * y + by_) (kt * t + bt) := by
  rw [partialT_def]
  have hpath : HasDerivAt (fun t' : ℝ ↦ ((kx * x + bx, ky * y + by_, kt * t' + bt) :
      ℝ × ℝ × ℝ)) (0, 0, kt) t :=
    (hasDerivAt_const t (kx * x + bx)).prodMk
      ((hasDerivAt_const t (ky * y + by_)).prodMk (hasDerivAt_affine1 kt bt t))
  have hcomp : HasDerivAt (fun t' ↦ f (kx * x + bx) (ky * y + by_) (kt * t' + bt))
      (partialT f (kx * x + bx) (ky * y + by_) (kt * t + bt) * kt) t := by
    have h := hf.hasFDerivAt.comp_hasDerivAt t hpath
    simpa only [Function.comp_def, uncurry3_apply, fderiv_uncurry3_apply hf, mul_zero,
      zero_add] using h
  rw [(hcomp.const_mul c).deriv]
  ring

private lemma hasDerivAt_partialX_y {f : ℝ → ℝ → ℝ → ℝ} {X Y T : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (X, Y, T)) :
    HasDerivAt (fun y' ↦ partialX f X y' T) (partialXY f X Y T) Y := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry3 f)) (X, Y, T) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun y' ↦ fderiv ℝ (uncurry3 f) (X, y', T) (1, 0, 0))
      (fderiv ℝ (fderiv ℝ (uncurry3 f)) (X, Y, T) (0, 1, 0) (1, 0, 0)) Y := by
    have hpath : HasDerivAt (fun y' : ℝ ↦ ((X, y', T) : ℝ × ℝ × ℝ)) (0, 1, 0) Y :=
      (hasDerivAt_const Y X).prodMk ((hasDerivAt_id Y).prodMk (hasDerivAt_const Y T))
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt
      Y (hfd_diff.hasFDerivAt.comp_hasDerivAt Y hpath)
  have hev : (fun y' ↦ partialX f X y' T) =ᶠ[nhds Y]
      fun y' ↦ fderiv ℝ (uncurry3 f) (X, y', T) (1, 0, 0) := by
    have hcont : ContinuousAt (fun y' : ℝ ↦ ((X, y', T) : ℝ × ℝ × ℝ)) Y :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hcont.eventually (hf.eventually (by simp))] with y' hy'
    exact partialX_eq_fderiv (hy'.differentiableAt (by norm_num))
  have h2 := h1.congr_of_eventuallyEq hev
  rw [partialXY_def, h2.deriv]
  exact h2

private lemma partialXY_affine (c kx bx ky by_ kt bt : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (kx * x + bx, ky * y + by_, kt * t + bt)) :
    partialXY (fun x' y' t' ↦ c * f (kx * x' + bx) (ky * y' + by_) (kt * t' + bt)) x y t =
      c * kx * ky * partialXY f (kx * x + bx) (ky * y + by_) (kt * t + bt) := by
  have hlin := hasDerivAt_affine1 ky by_ y
  have hbase : HasDerivAt
      (fun y' ↦ c * kx * partialX f (kx * x + bx) (ky * y' + by_) (kt * t + bt))
      (c * kx * (partialXY f (kx * x + bx) (ky * y + by_) (kt * t + bt) * ky)) y :=
    ((hasDerivAt_partialX_y hf).comp y hlin).const_mul (c * kx)
  have hev : (fun y' ↦ partialX (fun x' y'' t' ↦
      c * f (kx * x' + bx) (ky * y'' + by_) (kt * t' + bt)) x y' t) =ᶠ[nhds y]
      fun y' ↦ c * kx * partialX f (kx * x + bx) (ky * y' + by_) (kt * t + bt) := by
    have hcont : ContinuousAt
        (fun y' : ℝ ↦ ((kx * x + bx, ky * y' + by_, kt * t + bt) : ℝ × ℝ × ℝ)) y :=
      continuousAt_const.prodMk (hlin.continuousAt.prodMk continuousAt_const)
    filter_upwards [hcont.eventually (hf.eventually (by simp))] with y' hy'
    exact partialX_affine c kx bx ky by_ kt bt (hy'.differentiableAt (by norm_num))
  rw [partialXY_def, (hbase.congr_of_eventuallyEq hev).deriv]
  ring

private lemma ricciFlow2DOp_affine (c kx bx ky by_ kt bt : ℝ)
    (hscale : c * kt = kx * ky) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (kx * x + bx, ky * y + by_, kt * t + bt)) :
    ricciFlow2DOp (fun x' y' t' ↦ c * f (kx * x' + bx) (ky * y' + by_) (kt * t' + bt)) x y t =
      c ^ 2 * kx * ky * ricciFlow2DOp f (kx * x + bx) (ky * y + by_) (kt * t + bt) := by
  have hfd := hf.differentiableAt (by norm_num)
  rw [ricciFlow2DOp_def, ricciFlow2DOp_def,
    partialX_affine c kx bx ky by_ kt bt hfd,
    partialY_affine c kx bx ky by_ kt bt hfd,
    partialT_affine c kx bx ky by_ kt bt hfd,
    partialXY_affine c kx bx ky by_ kt bt hf]
  have hcube : c ^ 3 * kt = c ^ 2 * kx * ky := by
    calc c ^ 3 * kt = c ^ 2 * (c * kt) := by ring
      _ = c ^ 2 * (kx * ky) := by rw [hscale]
      _ = c ^ 2 * kx * ky := by ring
  linear_combination
    (f (kx * x + bx) (ky * y + by_) (kt * t + bt)) ^ 2 *
      partialT f (kx * x + bx) (ky * y + by_) (kt * t + bt) * hcube

private lemma contDiffAt_affine_comp (c kx bx ky by_ kt bt : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    {p : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (kx * p.1 + bx, ky * p.2.1 + by_, kt * p.2.2 + bt)) :
    ContDiffAt ℝ 2
      (uncurry3 (fun x' y' t' ↦ c * f (kx * x' + bx) (ky * y' + by_) (kt * t' + bt))) p := by
  have hmap : ContDiff ℝ 2
      (fun q : ℝ × ℝ × ℝ ↦ (kx * q.1 + bx, ky * q.2.1 + by_, kt * q.2.2 + bt)) :=
    ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
      (((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add contDiff_const).prodMk
        ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).add contDiff_const))
  have hEq : uncurry3 (fun x' y' t' ↦ c * f (kx * x' + bx) (ky * y' + by_) (kt * t' + bt)) =
      fun q ↦ c * uncurry3 f (kx * q.1 + bx, ky * q.2.1 + by_, kt * q.2.2 + bt) := by
    funext ⟨x', y', t'⟩; simp only [uncurry3_apply]
  rw [hEq]
  exact contDiffAt_const.mul (hf.comp p hmap.contDiffAt)

/-- Pointwise invariance of the 2D Ricci flow operator under `x`-translation `actG1`. -/
theorem ricciFlow2DOp_actG1 (s : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x - s, y, t)) :
    ricciFlow2DOp (actG1 s f) x y t = ricciFlow2DOp f (x - s) y t := by
  have hEq : actG1 s f = fun x' y' t' ↦ 1 * f (1 * x' + -s) (1 * y' + 0) (1 * t' + 0) := by
    funext x' y' t'; simp [sub_eq_add_neg]
  rw [hEq]
  have hf' : ContDiffAt ℝ 2 (uncurry3 f) (1 * x + -s, 1 * y + 0, 1 * t + 0) := by
    simpa [sub_eq_add_neg] using hf
  simpa [sub_eq_add_neg] using ricciFlow2DOp_affine 1 1 (-s) 1 0 1 0 (by ring) hf'

/-- Pointwise invariance of the 2D Ricci flow operator under `y`-translation `actG2`. -/
theorem ricciFlow2DOp_actG2 (s : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y - s, t)) :
    ricciFlow2DOp (actG2 s f) x y t = ricciFlow2DOp f x (y - s) t := by
  have hEq : actG2 s f = fun x' y' t' ↦ 1 * f (1 * x' + 0) (1 * y' + -s) (1 * t' + 0) := by
    funext x' y' t'; simp [sub_eq_add_neg]
  rw [hEq]
  have hf' : ContDiffAt ℝ 2 (uncurry3 f) (1 * x + 0, 1 * y + -s, 1 * t + 0) := by
    simpa [sub_eq_add_neg] using hf
  simpa [sub_eq_add_neg] using ricciFlow2DOp_affine 1 1 0 1 (-s) 1 0 (by ring) hf'

/-- Pointwise invariance of the 2D Ricci flow operator under `t`-translation `actG3`. -/
theorem ricciFlow2DOp_actG3 (s : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t - s)) :
    ricciFlow2DOp (actG3 s f) x y t = ricciFlow2DOp f x y (t - s) := by
  have hEq : actG3 s f = fun x' y' t' ↦ 1 * f (1 * x' + 0) (1 * y' + 0) (1 * t' + -s) := by
    funext x' y' t'; simp [sub_eq_add_neg]
  rw [hEq]
  have hf' : ContDiffAt ℝ 2 (uncurry3 f) (1 * x + 0, 1 * y + 0, 1 * t + -s) := by
    simpa [sub_eq_add_neg] using hf
  simpa [sub_eq_add_neg] using ricciFlow2DOp_affine 1 1 0 1 0 1 (-s) (by ring) hf'

/-- Pointwise scaling identity of the 2D Ricci flow operator under `(t, u)`-scaling `actG4`. -/
theorem ricciFlow2DOp_actG4 (s : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y, t * Real.exp (-s))) :
    ricciFlow2DOp (actG4 s f) x y t =
      Real.exp (2 * s) * ricciFlow2DOp f x y (t * Real.exp (-s)) := by
  have hEq : actG4 s f =
      fun x' y' t' ↦ Real.exp s * f (1 * x' + 0) (1 * y' + 0) (Real.exp (-s) * t' + 0) := by
    funext x' y' t'; simp [mul_comm]
  rw [hEq]
  have hf' : ContDiffAt ℝ 2 (uncurry3 f) (1 * x + 0, 1 * y + 0, Real.exp (-s) * t + 0) := by
    simpa only [one_mul, add_zero, mul_comm (Real.exp (-s)) t] using hf
  have hscale : Real.exp s * Real.exp (-s) = 1 * 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h := ricciFlow2DOp_affine (Real.exp s) 1 0 1 0 (Real.exp (-s)) 0 hscale hf'
  have hexp : Real.exp s ^ 2 * 1 * 1 = Real.exp (2 * s) := by
    rw [mul_one, mul_one, sq, ← Real.exp_add, two_mul]
  rw [hexp, one_mul, one_mul, add_zero, add_zero, add_zero, mul_comm (Real.exp (-s)) t] at h
  exact h

/-- Pointwise scaling identity of the 2D Ricci flow operator under `(x, u)`-scaling `actG5`. -/
theorem ricciFlow2DOp_actG5 (s : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x * Real.exp (-s), y, t)) :
    ricciFlow2DOp (actG5 s f) x y t =
      Real.exp (-3 * s) * ricciFlow2DOp f (x * Real.exp (-s)) y t := by
  have hEq : actG5 s f =
      fun x' y' t' ↦ Real.exp (-s) * f (Real.exp (-s) * x' + 0) (1 * y' + 0) (1 * t' + 0) := by
    funext x' y' t'; simp [mul_comm]
  rw [hEq]
  have hf' : ContDiffAt ℝ 2 (uncurry3 f) (Real.exp (-s) * x + 0, 1 * y + 0, 1 * t + 0) := by
    simpa only [one_mul, add_zero, mul_comm (Real.exp (-s)) x] using hf
  have h := ricciFlow2DOp_affine (Real.exp (-s)) (Real.exp (-s)) 0 1 0 1 0 (by ring) hf'
  have hexp : Real.exp (-s) ^ 2 * Real.exp (-s) * 1 = Real.exp (-3 * s) := by
    rw [mul_one, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hexp, one_mul, one_mul, add_zero, add_zero, add_zero, mul_comm (Real.exp (-s)) x] at h
  exact h

/-- Pointwise scaling identity of the 2D Ricci flow operator under `(y, u)`-scaling `actG6`. -/
theorem ricciFlow2DOp_actG6 (s : ℝ) {f : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (x, y * Real.exp (-s), t)) :
    ricciFlow2DOp (actG6 s f) x y t =
      Real.exp (-3 * s) * ricciFlow2DOp f x (y * Real.exp (-s)) t := by
  have hEq : actG6 s f =
      fun x' y' t' ↦ Real.exp (-s) * f (1 * x' + 0) (Real.exp (-s) * y' + 0) (1 * t' + 0) := by
    funext x' y' t'; simp [mul_comm]
  rw [hEq]
  have hf' : ContDiffAt ℝ 2 (uncurry3 f) (1 * x + 0, Real.exp (-s) * y + 0, 1 * t + 0) := by
    simpa only [one_mul, add_zero, mul_comm (Real.exp (-s)) y] using hf
  have h := ricciFlow2DOp_affine (Real.exp (-s)) 1 0 (Real.exp (-s)) 0 1 0 (by ring) hf'
  have hexp : Real.exp (-s) ^ 2 * 1 * Real.exp (-s) = Real.exp (-3 * s) := by
    rw [mul_one, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hexp, one_mul, one_mul, add_zero, add_zero, add_zero, mul_comm (Real.exp (-s)) y] at h
  exact h

/-- Theorem 2.1 (`main.tex:92-100`): symmetry preservation of 2D Ricci flow solutions (Eq. (2))
under `actG1` on an arbitrary open domain. -/
theorem theorem_2_1_g1 (s : ℝ) {U : Set (ℝ × ℝ × ℝ)} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsRicciFlow2DSolution U f) :
    IsRicciFlow2DSolution ((fun p : ℝ × ℝ × ℝ ↦ (p.1 - s, p.2.1, p.2.2)) ⁻¹' U) (actG1 s f) := by
  rw [isRicciFlow2DSolution_iff] at hf ⊢
  rcases hf with ⟨hopen, hcd, hpde⟩
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1 - s, p.2.1, p.2.2)) :=
    (continuous_fst.sub continuous_const).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
  refine ⟨hopen.preimage hcont, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hEq : actG1 s f = fun x' y' t' ↦ 1 * f (1 * x' + -s) (1 * y' + 0) (1 * t' + 0) := by
      funext x' y' t'; simp [sub_eq_add_neg]
    rw [hEq]
    apply contDiffAt_affine_comp 1 1 (-s) 1 0 1 0
    simpa [sub_eq_add_neg] using hcd _ hp
  · rw [ricciFlow2DOp_actG1 s (hcd _ hp)]
    exact hpde _ hp

/-- Theorem 2.1 (`main.tex:92-100`): symmetry preservation of 2D Ricci flow solutions (Eq. (2))
under `actG2` on an arbitrary open domain. -/
theorem theorem_2_1_g2 (s : ℝ) {U : Set (ℝ × ℝ × ℝ)} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsRicciFlow2DSolution U f) :
    IsRicciFlow2DSolution ((fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1 - s, p.2.2)) ⁻¹' U) (actG2 s f) := by
  rw [isRicciFlow2DSolution_iff] at hf ⊢
  rcases hf with ⟨hopen, hcd, hpde⟩
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1 - s, p.2.2)) :=
    continuous_fst.prodMk
      (((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
        (continuous_snd.comp continuous_snd))
  refine ⟨hopen.preimage hcont, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hEq : actG2 s f = fun x' y' t' ↦ 1 * f (1 * x' + 0) (1 * y' + -s) (1 * t' + 0) := by
      funext x' y' t'; simp [sub_eq_add_neg]
    rw [hEq]
    apply contDiffAt_affine_comp 1 1 0 1 (-s) 1 0
    simpa [sub_eq_add_neg] using hcd _ hp
  · rw [ricciFlow2DOp_actG2 s (hcd _ hp)]
    exact hpde _ hp

/-- Theorem 2.1 (`main.tex:92-100`): symmetry preservation of 2D Ricci flow solutions (Eq. (2))
under `actG3` on an arbitrary open domain. -/
theorem theorem_2_1_g3 (s : ℝ) {U : Set (ℝ × ℝ × ℝ)} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsRicciFlow2DSolution U f) :
    IsRicciFlow2DSolution ((fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 - s)) ⁻¹' U) (actG3 s f) := by
  rw [isRicciFlow2DSolution_iff] at hf ⊢
  rcases hf with ⟨hopen, hcd, hpde⟩
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 - s)) :=
    continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).sub continuous_const))
  refine ⟨hopen.preimage hcont, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hEq : actG3 s f = fun x' y' t' ↦ 1 * f (1 * x' + 0) (1 * y' + 0) (1 * t' + -s) := by
      funext x' y' t'; simp [sub_eq_add_neg]
    rw [hEq]
    apply contDiffAt_affine_comp 1 1 0 1 0 1 (-s)
    simpa [sub_eq_add_neg] using hcd _ hp
  · rw [ricciFlow2DOp_actG3 s (hcd _ hp)]
    exact hpde _ hp

/-- Theorem 2.1 (`main.tex:92-100`): symmetry preservation of 2D Ricci flow solutions (Eq. (2))
under `actG4` on an arbitrary open domain. -/
theorem theorem_2_1_g4 (s : ℝ) {U : Set (ℝ × ℝ × ℝ)} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsRicciFlow2DSolution U f) :
    IsRicciFlow2DSolution
      ((fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 * Real.exp (-s))) ⁻¹' U) (actG4 s f) := by
  rw [isRicciFlow2DSolution_iff] at hf ⊢
  rcases hf with ⟨hopen, hcd, hpde⟩
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 * Real.exp (-s))) :=
    continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul continuous_const))
  refine ⟨hopen.preimage hcont, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hEq : actG4 s f =
        fun x' y' t' ↦ Real.exp s * f (1 * x' + 0) (1 * y' + 0) (Real.exp (-s) * t' + 0) := by
      funext x' y' t'; simp [mul_comm]
    rw [hEq]
    apply contDiffAt_affine_comp (Real.exp s) 1 0 1 0 (Real.exp (-s)) 0
    simpa only [one_mul, add_zero, mul_comm (Real.exp (-s)) p.2.2] using hcd _ hp
  · rw [ricciFlow2DOp_actG4 s (hcd _ hp), hpde _ hp, mul_zero]

/-- Theorem 2.1 (`main.tex:92-100`): symmetry preservation of 2D Ricci flow solutions (Eq. (2))
under `actG5` on an arbitrary open domain. -/
theorem theorem_2_1_g5 (s : ℝ) {U : Set (ℝ × ℝ × ℝ)} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsRicciFlow2DSolution U f) :
    IsRicciFlow2DSolution
      ((fun p : ℝ × ℝ × ℝ ↦ (p.1 * Real.exp (-s), p.2.1, p.2.2)) ⁻¹' U) (actG5 s f) := by
  rw [isRicciFlow2DSolution_iff] at hf ⊢
  rcases hf with ⟨hopen, hcd, hpde⟩
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1 * Real.exp (-s), p.2.1, p.2.2)) :=
    (continuous_fst.mul continuous_const).prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
  refine ⟨hopen.preimage hcont, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hEq : actG5 s f =
        fun x' y' t' ↦ Real.exp (-s) * f (Real.exp (-s) * x' + 0) (1 * y' + 0) (1 * t' + 0) := by
      funext x' y' t'; simp [mul_comm]
    rw [hEq]
    apply contDiffAt_affine_comp (Real.exp (-s)) (Real.exp (-s)) 0 1 0 1 0
    simpa only [one_mul, add_zero, mul_comm (Real.exp (-s)) p.1] using hcd _ hp
  · rw [ricciFlow2DOp_actG5 s (hcd _ hp), hpde _ hp, mul_zero]

/-- Theorem 2.1 (`main.tex:92-100`): symmetry preservation of 2D Ricci flow solutions (Eq. (2))
under `actG6` on an arbitrary open domain. -/
theorem theorem_2_1_g6 (s : ℝ) {U : Set (ℝ × ℝ × ℝ)} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsRicciFlow2DSolution U f) :
    IsRicciFlow2DSolution
      ((fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1 * Real.exp (-s), p.2.2)) ⁻¹' U) (actG6 s f) := by
  rw [isRicciFlow2DSolution_iff] at hf ⊢
  rcases hf with ⟨hopen, hcd, hpde⟩
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1 * Real.exp (-s), p.2.2)) :=
    continuous_fst.prodMk
      (((continuous_fst.comp continuous_snd).mul continuous_const).prodMk
        (continuous_snd.comp continuous_snd))
  refine ⟨hopen.preimage hcont, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hEq : actG6 s f =
        fun x' y' t' ↦ Real.exp (-s) * f (1 * x' + 0) (Real.exp (-s) * y' + 0) (1 * t' + 0) := by
      funext x' y' t'; simp [mul_comm]
    rw [hEq]
    apply contDiffAt_affine_comp (Real.exp (-s)) 1 0 (Real.exp (-s)) 0 1 0
    simpa only [one_mul, add_zero, mul_comm (Real.exp (-s)) p.2.1] using hcd _ hp
  · rw [ricciFlow2DOp_actG6 s (hcd _ hp), hpde _ hp, mul_zero]

/-- Theorem 2.1 (`main.tex:92-100`): all six one-parameter symmetry actions preserve global `C²`
solutions of the 2D Ricci flow equation (Eq. (2)) on `Set.univ`. -/
theorem theorem_2_1_univ (s : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsRicciFlow2DSolution Set.univ f) :
    IsRicciFlow2DSolution Set.univ (actG1 s f) ∧
    IsRicciFlow2DSolution Set.univ (actG2 s f) ∧
    IsRicciFlow2DSolution Set.univ (actG3 s f) ∧
    IsRicciFlow2DSolution Set.univ (actG4 s f) ∧
    IsRicciFlow2DSolution Set.univ (actG5 s f) ∧
    IsRicciFlow2DSolution Set.univ (actG6 s f) :=
  ⟨theorem_2_1_g1 s hf, theorem_2_1_g2 s hf, theorem_2_1_g3 s hf,
   theorem_2_1_g4 s hf, theorem_2_1_g5 s hf, theorem_2_1_g6 s hf⟩

/-! ### Non-Vacuity Witness -/

/-- The smooth stationary function `(x, y, t) ↦ exp (y - x)` is a global classical solution of the
two-dimensional Ricci flow equation. -/
theorem isRicciFlow2DSolution_exp_sub :
    IsRicciFlow2DSolution Set.univ (fun x y _ ↦ Real.exp (y - x)) := by
  rw [isRicciFlow2DSolution_iff]
  refine ⟨isOpen_univ, fun p _ ↦ ?_, fun ⟨x, y, t⟩ _ ↦ ?_⟩
  · have hEq : uncurry3 (fun x y _ ↦ Real.exp (y - x)) =
        fun q : ℝ × ℝ × ℝ ↦ Real.exp (q.2.1 - q.1) := by
      funext ⟨x, y, t⟩; simp only [uncurry3_apply]
    rw [hEq]
    exact (((contDiff_fst.comp contDiff_snd).sub contDiff_fst).exp).contDiffAt
  · have hx : partialX (fun x y _ ↦ Real.exp (y - x)) x y t = -Real.exp (y - x) := by
      rw [partialX_def]
      have h : HasDerivAt (fun x' ↦ Real.exp (y - x')) (Real.exp (y - x) * (-1)) x :=
        (Real.hasDerivAt_exp (y - x)).comp x
          (((hasDerivAt_const x y).sub (hasDerivAt_id x)).congr_deriv (by ring))
      rw [h.deriv]; ring
    have hy : partialY (fun x y _ ↦ Real.exp (y - x)) x y t = Real.exp (y - x) := by
      rw [partialY_def]
      have h : HasDerivAt (fun y' ↦ Real.exp (y' - x)) (Real.exp (y - x) * 1) y :=
        ((hasDerivAt_id' y).sub_const x).exp
      rw [h.deriv]; ring
    have ht : partialT (fun x y _ ↦ Real.exp (y - x)) x y t = 0 := by
      rw [partialT_def]; exact (hasDerivAt_const t _).deriv
    have hxy : partialXY (fun x y _ ↦ Real.exp (y - x)) x y t = -Real.exp (y - x) := by
      rw [partialXY_def]
      have hEq : (fun y' ↦ partialX (fun x' y'' _ ↦ Real.exp (y'' - x')) x y' t) =
          fun y' ↦ -Real.exp (y' - x) := by
        funext y'
        rw [partialX_def]
        have h : HasDerivAt (fun x' ↦ Real.exp (y' - x')) (Real.exp (y' - x) * (-1)) x :=
          (Real.hasDerivAt_exp (y' - x)).comp x
            (((hasDerivAt_const x y').sub (hasDerivAt_id x)).congr_deriv (by ring))
        rw [h.deriv]; ring
      rw [hEq]
      have h : HasDerivAt (fun y' ↦ -Real.exp (y' - x)) (-(Real.exp (y - x) * 1)) y :=
        (((hasDerivAt_id' y).sub_const x).exp).neg
      rw [h.deriv]; ring
    rw [ricciFlow2DOp_def, hx, hy, ht, hxy]
    ring

/-- Non-vacuity: there exists a non-constant global classical solution of the two-dimensional Ricci
flow equation. -/
theorem exists_nontrivial_ricciFlow2DSolution :
    ∃ u : ℝ → ℝ → ℝ → ℝ, IsRicciFlow2DSolution Set.univ u ∧
      ∃ p q : ℝ × ℝ × ℝ, u p.1 p.2.1 p.2.2 ≠ u q.1 q.2.1 q.2.2 := by
  refine ⟨fun x y _ ↦ Real.exp (y - x), isRicciFlow2DSolution_exp_sub, (0, 0, 0), (0, 1, 0), ?_⟩
  simp only [sub_self, sub_zero, Real.exp_zero]
  exact ne_of_lt (Real.one_lt_exp_iff.mpr one_pos)

end

end Papers.arxiv_1408_0242
