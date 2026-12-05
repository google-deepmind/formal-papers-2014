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

public import Papers.arxiv_1406_6749.MatrixSplitting
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# $\bar\partial$-Dressing Method, Lax Pair Derivation, and Asymptotic Hierarchy

Formalizes Sections 2–3 (`\label{b1}`–`\label{b31}`, `\label{c4}`–`\label{c13}`) of
Junyi Zhu and Yonghui Kuang, *Cusp solitons to the long-short waves equation and the
$\bar\partial$-dressing method* (`arXiv:1406.6749`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Entrywise $\bar\partial$, Cauchy–Green transform, and moment bracket**:
  `matConjWirtinger`, `matConjWirtinger_add`, `matConjWirtinger_sub`,
  `matConjWirtinger_const_smul`, `matConjWirtinger_mul`, `matConjWirtinger_const_mul`,
  `matConjWirtinger_mul_const`, `matConjWirtinger_smul_of_differentiableAt`,
  `matMomentBracket`, `matMomentBracket_add`, `matMomentBracket_sub`,
  `matMomentBracket_const_smul`, `matMomentBracket_const_mul`, `matMomentBracket_mul_const`,
  `matCauchyTransform`, `matConjWirtinger_one_add_matCauchyTransform`,
  `tendsto_one_add_matCauchyTransform_cobounded`,
  `tendsto_sq_smul_matCauchyTransform_add_inv_smul_matMomentBracket`,
  `tendsto_smul_matCauchyTransform_add_inv_smul_matMomentBracket`.
- **Liouville uniqueness, Lax pairs, and zero-curvature compatibility**:
  `liouville_matrix_eq_zero`, `dbar_eq_mul_eq_zero_of_isUnit`, `dbar_product_derivX_eq`,
  `dbar_spatial_lax_of_isUnit`, `dbar_temporal_lax_of_isUnit`,
  `dbar_temporal_lax_eq_laxTemporalOp`, `laxPair_xt_eq_tx_implies_zeroCurvature`.
- **Dressed potential and asymptotic hierarchy**:
  `dressedPotential`, `dressedPotential_derivX_eq`,
  `matMomentBracket_conjWirtinger_sq_smul_dressedPotential`,
  `dbar_Qt_eq_comm_matMomentBracket_conjWirtinger`,
  `hierarchy_coeffs_of_asymptotic_ode`, `hierarchy_u1_eq_of_c8a_diagZero`,
  `hierarchy_u2_offDiag_eq_of_c8b`, `diagPart_hierarchyU2_of_dressing`,
  `diagPart_comm_potentialMatrix_hierarchyU2`, `hierarchy_Qt_eq`.

## Source correspondence

- `\label{b1}`, `\label{b2}`: `matConjWirtinger`, `matCauchyTransform`,
  `matConjWirtinger_one_add_matCauchyTransform`, `tendsto_one_add_matCauchyTransform_cobounded`,
  `dbar_eq_mul_eq_zero_of_isUnit`.
- `\label{b14}`, `\label{b31}`:
  `dbar_spatial_lax_of_isUnit`, `dbar_product_derivX_eq`, `dbar_temporal_lax_of_isUnit`,
  `dbar_temporal_lax_eq_laxTemporalOp`, `laxPair_xt_eq_tx_implies_zeroCurvature`.
- `\label{c1}`, `\label{c4}`–`\label{c8c}`, `\label{c9}`–`\label{c13}`:
  `dressedPotential`, `dressedPotential_derivX_eq`,
  `matMomentBracket_conjWirtinger_sq_smul_dressedPotential`,
  `dbar_Qt_eq_comm_matMomentBracket_conjWirtinger`, `hierarchy_coeffs_of_asymptotic_ode`,
  `hierarchy_u1_eq_of_c8a_diagZero`, `hierarchy_u2_offDiag_eq_of_c8b`,
  `diagPart_hierarchyU2_of_dressing`, `diagPart_comm_potentialMatrix_hierarchyU2`,
  `hierarchy_Qt_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_1406_6749
open Bornology Filter MeasureTheory Topology
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℂ
private lemma fin3_mul_apply (A B : Mat3) (i j : Fin 3) : (A * B) i j = A i 0 * B 0 j + A i 1 *
    B 1 j + A i 2 * B 2 j := by rw [Matrix.mul_apply, Fin.sum_univ_three]
private lemma mat_entry_eq {A B : Mat3} (h : A = B) (i j : Fin 3) : A i j = B i j :=
  congr_arg (fun M : Mat3 ↦ M i j) h
section CalcHelpers
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A B : E → Mat3} {x : E}
private lemma differentiableAt_matMul (hA : ∀ i j, DifferentiableAt 𝕜 (fun t ↦ A t i j) x) (hB :
    ∀ i j, DifferentiableAt 𝕜 (fun t ↦ B t i j) x) (i j : Fin 3) : DifferentiableAt 𝕜 (fun t ↦
    (A t * B t) i j) x := by
  simp only [fin3_mul_apply]; exact (((hA i 0).fun_mul (hB 0 j)).fun_add ((hA i 1).fun_mul (hB 1
    j))).fun_add ((hA i 2).fun_mul (hB 2 j))
private lemma differentiableAt_det_fin3 (hA : ∀ i j, DifferentiableAt 𝕜 (fun z ↦ A z i j) x) :
    DifferentiableAt 𝕜 (fun z ↦ (A z).det) x := by
  rw [show (fun z ↦ (A z).det) = fun z ↦ A z 0 0 * A z 1 1 * A z 2 2 -
      A z 0 0 * A z 1 2 * A z 2 1 - A z 0 1 * A z 1 0 * A z 2 2 + A z 0 1 * A z 1 2 * A z 2 0 +
      A z 0 2 * A z 1 0 * A z 2 1 - A z 0 2 * A z 1 1 * A z 2 0 by
    ext z; exact Matrix.det_fin_three (A z)]; fun_prop
private lemma differentiableAt_inv_entry_of_isUnit (hψ : ∀ i j, DifferentiableAt 𝕜 (fun z ↦ A z
    i j) x) (hunit : IsUnit (A x)) (i j : Fin 3) : DifferentiableAt 𝕜 (fun z ↦ (A z)⁻¹ i j) x :=
    by
  rw [show (fun z ↦ (A z)⁻¹ i j) = fun z ↦ ((A z).det)⁻¹ * (A z).adjugate i j by
    ext z; by_cases hz : (A z).det = 0
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ (fun hu ↦ hu.ne_zero hz)]; simp [hz]
    · rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.2 hz)]; simp [smul_eq_mul]]
  refine ((differentiableAt_det_fin3 hψ).inv
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero).fun_mul ?_
  rw [show (fun z ↦ (A z).adjugate i j) = fun z ↦ ((A z).updateRow j (Pi.single i 1)).det by
    ext z; exact Matrix.adjugate_apply _ i j]
  refine differentiableAt_det_fin3 fun r s ↦ ?_; by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hr]; exact hψ r s
private lemma contDiff_matMul {A B : ℂ → Mat3} (hA : ∀ i j, ContDiff ℝ 2 (fun z ↦ A z i j))
    (hB : ∀ i j, ContDiff ℝ 2 (fun z ↦ B z i j)) (i j : Fin 3) :
    ContDiff ℝ 2 (fun z ↦ (A z * B z) i j) := by
  simp only [fin3_mul_apply]
  exact (((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))).add ((hA i 2).mul (hB 2 j))
private lemma contDiff_det_fin3 {A : ℂ → Mat3} (hA : ∀ i j, ContDiff ℝ 2 (fun z ↦ A z i j)) :
    ContDiff ℝ 2 (fun z ↦ (A z).det) := by
  rw [show (fun z ↦ (A z).det) = fun z ↦ A z 0 0 * A z 1 1 * A z 2 2 -
      A z 0 0 * A z 1 2 * A z 2 1 - A z 0 1 * A z 1 0 * A z 2 2 + A z 0 1 * A z 1 2 * A z 2 0 +
      A z 0 2 * A z 1 0 * A z 2 1 - A z 0 2 * A z 1 1 * A z 2 0 by
    ext z; exact Matrix.det_fin_three (A z)]; fun_prop
private lemma contDiff_inv_entry_of_isUnit {A : ℂ → Mat3}
    (hA : ∀ i j, ContDiff ℝ 2 (fun z ↦ A z i j)) (hunit : ∀ z, IsUnit (A z)) (i j : Fin 3) :
    ContDiff ℝ 2 (fun z ↦ (A z)⁻¹ i j) := by
  rw [show (fun z ↦ (A z)⁻¹ i j) = fun z ↦ ((A z).det)⁻¹ * (A z).adjugate i j by
    ext z; rw [Matrix.nonsing_inv_apply _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit z))];
      simp [smul_eq_mul]]
  refine ((contDiff_det_fin3 hA).inv fun z ↦
    ((Matrix.isUnit_iff_isUnit_det _).1 (hunit z)).ne_zero).mul ?_
  rw [show (fun z ↦ (A z).adjugate i j) = fun z ↦ ((A z).updateRow j (Pi.single i 1)).det by
    ext z; exact Matrix.adjugate_apply _ i j]
  refine contDiff_det_fin3 fun r s ↦ ?_; by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hr]; exact hA r s
end CalcHelpers
private def HasDerivAtMat (A : ℝ → Mat3) (A' : Mat3) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) s
section DerivMat
variable {A B : ℝ → Mat3} {A' B' : Mat3} {s : ℝ}
private lemma HasDerivAtMat.matrix_deriv (h : HasDerivAtMat A A' s) : Matrix.of (fun i j ↦ deriv
    (fun t ↦ A t i j) s) = A' := by ext i j; exact (h i j).deriv
private lemma hasDerivAtMat_of_diff (h : ∀ i j, DifferentiableAt ℝ (fun t ↦ A t i j) s) :
    HasDerivAtMat A (Matrix.of fun i j ↦ deriv (fun t ↦ A t i j) s) s :=
  fun i j ↦ (h i j).hasDerivAt
private lemma hasDerivAtMat_const (C : Mat3) (s : ℝ) : HasDerivAtMat (fun _ ↦ C) 0 s :=
  fun _ _ ↦ hasDerivAt_const s _
private lemma HasDerivAtMat.add (hA : HasDerivAtMat A A' s) (hB : HasDerivAtMat B B' s) :
    HasDerivAtMat (fun t ↦ A t + B t) (A' + B') s := fun i j ↦ (hA i j).add (hB i j)
private lemma HasDerivAtMat.sub (hA : HasDerivAtMat A A' s) (hB : HasDerivAtMat B B' s) :
    HasDerivAtMat (fun t ↦ A t - B t) (A' - B') s := fun i j ↦ (hA i j).sub (hB i j)
private lemma HasDerivAtMat.const_smul (c : ℂ) (hA : HasDerivAtMat A A' s) : HasDerivAtMat (fun
    t ↦ c • A t) (c • A') s := fun i j ↦ (hA i j).const_mul c
private lemma hasDerivAtMat_smul_const {c : ℝ → ℂ} {c' : ℂ} (hc : HasDerivAt c c' s) (C : Mat3)
    : HasDerivAtMat (fun t ↦ c t • C) (c' • C) s := fun i j ↦ hc.mul_const (C i j)
private lemma HasDerivAtMat.mul (hA : HasDerivAtMat A A' s) (hB : HasDerivAtMat B B' s) :
    HasDerivAtMat (fun t ↦ A t * B t) (A' * B s + A s * B') s := fun i j ↦ by
  simp only [fin3_mul_apply, Matrix.add_apply]
  convert (((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))).add ((hA i 2).mul (hB 2 j))
    using 1; ring
private lemma HasDerivAtMat.mul_const (hA : HasDerivAtMat A A' s) (C : Mat3) : HasDerivAtMat
    (fun t ↦ A t * C) (A' * C) s := by
  simpa only [Matrix.mul_zero, add_zero] using hA.mul (hasDerivAtMat_const C s)
private lemma HasDerivAtMat.semiOffPart (hA : HasDerivAtMat A A' s) : HasDerivAtMat (fun t ↦
    semiOffPart (A t)) (semiOffPart A') s := fun i j ↦ by
  by_cases h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  · simp only [semiOffPart_apply, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]; exact hA i j
  · simp only [semiOffPart_apply, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    exact hasDerivAt_const s 0
private lemma hasDerivAtMat_potentialMatrix {u v w : ℝ → ℂ} {u' v' w' : ℂ} (hu : HasDerivAt u u'
    s) (hv : HasDerivAt v v' s) (hw : HasDerivAt w w' s) : HasDerivAtMat (fun t ↦
    potentialMatrix (u t) (v t) (w t)) (potentialMatrix u' v' w') s := by
  have heq (a b c : ℂ) : potentialMatrix a b c =
      a • potentialMatrix 1 0 0 + b • potentialMatrix 0 1 0 + c • potentialMatrix 0 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  simpa only [← heq] using ((hasDerivAtMat_smul_const hu (potentialMatrix 1 0 0)).add
    (hasDerivAtMat_smul_const hv (potentialMatrix 0 1 0))).add
    (hasDerivAtMat_smul_const hw (potentialMatrix 0 0 1))
end DerivMat
private lemma tendsto_mat_iff {α : Type*} {l : Filter α} {A : α → Mat3} {C : Mat3} : (∀ i j,
    Tendsto (fun x ↦ A x i j) l (𝓝 (C i j))) ↔ Tendsto A l (𝓝 C) :=
  ⟨fun h ↦ ((continuous_matrix fun i j ↦ (continuous_apply j).comp
      (continuous_apply i)).tendsto C).comp (tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 (h i)),
    fun h i j ↦ ((continuous_id.matrix_elem i j).tendsto C).comp h⟩
private lemma tendsto_mat_zero_iff {α : Type*} {l : Filter α} {A : α → Mat3} : (∀ i j, Tendsto
    (fun x ↦ A x i j) l (𝓝 0)) ↔ Tendsto A l (𝓝 0) := tendsto_mat_iff (C := 0)
private lemma eventually_ne_zero_cobounded (R : ℝ) : ∀ᶠ k : ℂ in cobounded ℂ, R < ‖k‖ ∧ k ≠ 0 :=
    by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max R 1)] with k hk
  exact ⟨(le_max_left R 1).trans_lt hk, fun h0 ↦ by simp [h0] at hk; linarith [le_max_right R 1]⟩
private lemma tendsto_congr_cobounded {α : Type*} [TopologicalSpace α] {f g : ℂ → α} {a : α} (hf
    : Tendsto f (cobounded ℂ) (𝓝 a)) (heq : ∀ k ≠ 0, f k = g k) :
    Tendsto g (cobounded ℂ) (𝓝 a) := hf.congr' <| by
  filter_upwards [eventually_ne_zero_cobounded 1] with k ⟨_, hk⟩; exact heq k hk
section AsympHelpers
variable {f : ℂ → Mat3} {A B C : Mat3}
private lemma tendsto_comm (C : Mat3) (hf : Tendsto f (cobounded ℂ) (𝓝 A)) : Tendsto (fun z ↦ C
    * f z - f z * C) (cobounded ℂ) (𝓝 (C * A - A * C)) :=
  ((tendsto_const_nhds (x := C)).mul hf).sub (hf.mul (tendsto_const_nhds (x := C)))
private lemma tendsto_of_smul_sub_tendsto (h : Tendsto (fun k ↦ k • (f k - A)) (cobounded ℂ) (𝓝
    B)) : Tendsto f (cobounded ℂ) (𝓝 A) :=
  tendsto_congr_cobounded (f := fun k ↦ A + k⁻¹ • (k • (f k - A)))
    (by simpa using (tendsto_const_nhds (x := A)).add (tendsto_inv₀_cobounded.smul h))
    fun k hk ↦ by rw [smul_smul, inv_mul_cancel₀ hk, one_smul, add_sub_cancel]
private lemma asymp2_unpack (h : ∀ i j, Tendsto (fun k ↦ (k ^ 2 • (f k - (A + k⁻¹ • B + (k ^
    2)⁻¹ • C))) i j) (cobounded ℂ) (𝓝 0)) : Tendsto f (cobounded ℂ) (𝓝 A) ∧ Tendsto (fun k ↦ k •
    (f k - A)) (cobounded ℂ) (𝓝 B) ∧ Tendsto (fun k ↦ k ^ 2 • (f k - A - k⁻¹ • B)) (cobounded ℂ)
    (𝓝 C) := by
  have h2 : Tendsto (fun k ↦ k ^ 2 • (f k - A - k⁻¹ • B)) (cobounded ℂ) (𝓝 C) :=
    tendsto_congr_cobounded (f := fun k ↦ k ^ 2 • (f k - (A + k⁻¹ • B + (k ^ 2)⁻¹ • C)) + C)
      (by simpa using (tendsto_mat_zero_iff.1 h).add (tendsto_const_nhds (x := C))) fun k hk ↦ by
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hk]; ring
  have h1 : Tendsto (fun k ↦ k • (f k - A)) (cobounded ℂ) (𝓝 B) := tendsto_of_smul_sub_tendsto
    (tendsto_congr_cobounded h2 fun k hk ↦ by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hk])
  exact ⟨tendsto_of_smul_sub_tendsto h1, h1, h2⟩
end AsympHelpers
/-! ### Entrywise $\bar\partial$, Cauchy–Green transform, and moment bracket -/
/-- Entrywise anti-holomorphic Wirtinger derivative `∂̄ f(k)` on `3 × 3` complex matrices. -/
def matConjWirtinger (f : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ TauCeti.conjWirtingerDeriv (fun z ↦ f z i j) k 1
/-- Unfolding equality for `matConjWirtinger`. -/
theorem matConjWirtinger_def (f : ℂ → Mat3) (k : ℂ) : matConjWirtinger f k = Matrix.of fun i j ↦
    TauCeti.conjWirtingerDeriv (fun z ↦ f z i j) k 1 := by rfl
/-- Entry evaluation for `matConjWirtinger`. -/
@[simp, grind =] theorem matConjWirtinger_apply (f : ℂ → Mat3) (k : ℂ) (i j : Fin 3) :
    matConjWirtinger f k i j = TauCeti.conjWirtingerDeriv (fun z ↦ f z i j) k 1 := by rfl
/-- Constant matrix functions have vanishing `matConjWirtinger`. -/
@[simp] theorem matConjWirtinger_const (C : Mat3) (k : ℂ) : matConjWirtinger (fun _ ↦ C) k = 0
    := by ext i j; simp
section DbarOps
variable {f g : ℂ → Mat3} {k : ℂ}
/-- Entrywise additivity of `matConjWirtinger` under real differentiability. -/
theorem matConjWirtinger_add (hf : ∀ i j, DifferentiableAt ℝ (fun z ↦ f z i j) k) (hg : ∀ i j,
    DifferentiableAt ℝ (fun z ↦ g z i j) k) : matConjWirtinger (fun z ↦ f z + g z) k =
    matConjWirtinger f k + matConjWirtinger g k := by
  ext i j; exact DFunLike.congr_fun (TauCeti.conjWirtingerDeriv_add (hf i j) (hg i j)) 1
/-- Entrywise subtraction rule for `matConjWirtinger` under real differentiability. -/
theorem matConjWirtinger_sub (hf : ∀ i j, DifferentiableAt ℝ (fun z ↦ f z i j) k) (hg : ∀ i j,
    DifferentiableAt ℝ (fun z ↦ g z i j) k) : matConjWirtinger (fun z ↦ f z - g z) k =
    matConjWirtinger f k - matConjWirtinger g k := by
  ext i j; exact DFunLike.congr_fun (TauCeti.conjWirtingerDeriv_sub (hf i j) (hg i j)) 1
/-- Constant scalar multiplication commutes with `matConjWirtinger`. -/
theorem matConjWirtinger_const_smul (c : ℂ) (f : ℂ → Mat3) (k : ℂ) : matConjWirtinger (fun z ↦ c
    • f z) k = c • matConjWirtinger f k := by
  ext i j; exact DFunLike.congr_fun (TauCeti.conjWirtingerDeriv_const_smul c) 1
/-- Matrix Leibniz product rule `∂̄(f g) = (∂̄ f) g + f (∂̄ g)`. -/
theorem matConjWirtinger_mul (hf : ∀ i j, DifferentiableAt ℝ (fun z ↦ f z i j) k) (hg : ∀ i j,
    DifferentiableAt ℝ (fun z ↦ g z i j) k) : matConjWirtinger (fun z ↦ f z * g z) k =
    matConjWirtinger f k * g k + f k * matConjWirtinger g k := by
  ext i j; simp only [matConjWirtinger_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [TauCeti.conjWirtingerDeriv_fun_sum fun r _ ↦ (hf i r).fun_mul (hg r j), FunLike.coe_sum,
    Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [TauCeti.conjWirtingerDeriv_fun_mul (hf i r) (hg r j), smul_eq_mul, mul_comm, add_comm]
/-- Constant left matrix multiplication commutes with `matConjWirtinger`. -/
theorem matConjWirtinger_const_mul (A : Mat3) (hf : ∀ i j, DifferentiableAt ℝ (fun z ↦ f z i j)
    k) : matConjWirtinger (fun z ↦ A * f z) k = A * matConjWirtinger f k := by
  rw [matConjWirtinger_mul (f := fun _ ↦ A) (fun _ _ ↦ differentiableAt_const _) hf,
    matConjWirtinger_const, Matrix.zero_mul, zero_add]
/-- Constant right matrix multiplication commutes with `matConjWirtinger`. -/
theorem matConjWirtinger_mul_const (B : Mat3) (hf : ∀ i j, DifferentiableAt ℝ (fun z ↦ f z i j)
    k) : matConjWirtinger (fun z ↦ f z * B) k = matConjWirtinger f k * B := by
  rw [matConjWirtinger_mul (g := fun _ ↦ B) hf (fun _ _ ↦ differentiableAt_const _),
    matConjWirtinger_const, Matrix.mul_zero, add_zero]
/-- Multiplication by a holomorphic scalar function commutes with `matConjWirtinger`. -/
theorem matConjWirtinger_smul_of_differentiableAt {c : ℂ → ℂ} (hc : DifferentiableAt ℂ c k) (hf
    : ∀ i j, DifferentiableAt ℝ (fun z ↦ f z i j) k) : matConjWirtinger (fun z ↦ c z • f z) k =
    c k • matConjWirtinger f k := by
  ext i j; simp [matConjWirtinger_apply, Matrix.smul_apply, smul_eq_mul,
    TauCeti.conjWirtingerDeriv_fun_mul (hc.restrictScalars ℝ) (hf i j),
    hc.conjWirtingerDeriv_eq_zero]
private lemma differentiableAt_entry_iff_matConjWirtinger_eq_zero (hf : ∀ i j, DifferentiableAt
    ℝ (fun z ↦ f z i j) k) : (∀ i j, DifferentiableAt ℂ (fun z ↦ f z i j) k) ↔ matConjWirtinger
    f k = 0 := by
  refine ⟨fun h ↦ by ext i j; simp [matConjWirtinger_apply, (h i j).conjWirtingerDeriv_eq_zero],
    fun h i j ↦ (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (hf i j)).2 ?_⟩
  simpa [matConjWirtinger_apply] using mat_entry_eq h i j
private lemma matConjWirtinger_inv_of_isUnit (hψ : ∀ i j, DifferentiableAt ℝ (fun z ↦ f z i j)
    k) (hunit : IsUnit (f k)) : matConjWirtinger (fun z ↦ (f z)⁻¹) k = -((f k)⁻¹ *
    matConjWirtinger f k * (f k)⁻¹) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hmul_id : matConjWirtinger (fun z ↦ f z * (f z)⁻¹) k = 0 := by
    rw [show matConjWirtinger (fun z ↦ f z * (f z)⁻¹) k =
        matConjWirtinger (fun _ ↦ (1 : Mat3)) k by
      ext i j; simp only [matConjWirtinger_apply]
      refine DFunLike.congr_fun (Filter.EventuallyEq.conjWirtingerDeriv_eq ?_) 1
      filter_upwards [(differentiableAt_det_fin3 hψ).continuousAt.eventually_ne hdet.ne_zero]
        with z hz; exact mat_entry_eq (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hz)) i j,
      matConjWirtinger_const]
  rw [matConjWirtinger_mul hψ (differentiableAt_inv_entry_of_isUnit hψ hunit)] at hmul_id
  rw [← Matrix.one_mul (matConjWirtinger _ k), ← Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_assoc, eq_neg_of_add_eq_zero_right hmul_id, Matrix.mul_neg, Matrix.mul_assoc]
end DbarOps
/-- Normalized area integral bracket `⟨F⟩ = -π⁻¹ ∬ F(z) dA(z)` on `3 × 3` matrix functions. -/
def matMomentBracket (F : ℂ → Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ -(Real.pi : ℂ)⁻¹ * ∫ z : ℂ, F z i j
/-- Unfolding equality for `matMomentBracket`. -/
theorem matMomentBracket_def (F : ℂ → Mat3) : matMomentBracket F = Matrix.of fun i j ↦ -(Real.pi
    : ℂ)⁻¹ * ∫ z : ℂ, F z i j := by rfl
/-- Entry evaluation for `matMomentBracket`. -/
@[simp, grind =] theorem matMomentBracket_apply (F : ℂ → Mat3) (i j : Fin 3) : matMomentBracket
    F i j = -(Real.pi : ℂ)⁻¹ * ∫ z : ℂ, F z i j := by rfl
/-- Moment bracket of the zero matrix function vanishes. -/
@[simp] theorem matMomentBracket_zero : matMomentBracket 0 = 0 := by ext i j; simp
section MomentAndCauchy
variable {F G : ℂ → Mat3} {k : ℂ} {r : ℝ}
/-- Entrywise additivity of `matMomentBracket` for integrable matrix functions. -/
theorem matMomentBracket_add (hF : ∀ i j, Integrable (fun z ↦ F z i j)) (hG : ∀ i j, Integrable
    (fun z ↦ G z i j)) : matMomentBracket (fun z ↦ F z + G z) = matMomentBracket F +
    matMomentBracket G := by
  ext i j; simp only [matMomentBracket_apply, Matrix.add_apply]
  rw [integral_add (f := fun z ↦ F z i j) (g := fun z ↦ G z i j) (hF i j) (hG i j)]; ring
/-- Entrywise subtraction rule for `matMomentBracket` for integrable matrix functions. -/
theorem matMomentBracket_sub (hF : ∀ i j, Integrable (fun z ↦ F z i j)) (hG : ∀ i j, Integrable
    (fun z ↦ G z i j)) : matMomentBracket (fun z ↦ F z - G z) = matMomentBracket F -
    matMomentBracket G := by
  ext i j; simp only [matMomentBracket_apply, Matrix.sub_apply]
  rw [integral_sub (f := fun z ↦ F z i j) (g := fun z ↦ G z i j) (hF i j) (hG i j)]; ring
/-- Constant scalar multiplication commutes with `matMomentBracket`. -/
theorem matMomentBracket_const_smul (c : ℂ) (F : ℂ → Mat3) : matMomentBracket (fun z ↦ c • F z)
    = c • matMomentBracket F := by
  ext i j; simp [matMomentBracket_apply, integral_const_mul]; ring
private lemma integrable_const_mul_mat (A : Mat3) (hF : ∀ i j, Integrable (fun z ↦ F z i j)) (i
    j : Fin 3) : Integrable (fun z ↦ (A * F z) i j) := by
  simp only [fin3_mul_apply]
  exact (((hF 0 j).const_mul _).add ((hF 1 j).const_mul _)).add ((hF 2 j).const_mul _)
private lemma integrable_mul_const_mat (B : Mat3) (hF : ∀ i j, Integrable (fun z ↦ F z i j)) (i
    j : Fin 3) : Integrable (fun z ↦ (F z * B) i j) := by
  simp only [fin3_mul_apply]
  exact (((hF i 0).mul_const _).add ((hF i 1).mul_const _)).add ((hF i 2).mul_const _)
/-- Constant left matrix multiplication commutes with `matMomentBracket`. -/
theorem matMomentBracket_const_mul (A : Mat3) (hF : ∀ i j, Integrable (fun z ↦ F z i j)) :
    matMomentBracket (fun z ↦ A * F z) = A * matMomentBracket F := by
  ext i j; simp only [matMomentBracket_apply, fin3_mul_apply]
  rw [integral_add (((hF 0 j).const_mul _).fun_add ((hF 1 j).const_mul _)) ((hF 2 j).const_mul
    _), integral_add ((hF 0 j).const_mul _) ((hF 1 j).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]; ring
/-- Constant right matrix multiplication commutes with `matMomentBracket`. -/
theorem matMomentBracket_mul_const (B : Mat3) (hF : ∀ i j, Integrable (fun z ↦ F z i j)) :
    matMomentBracket (fun z ↦ F z * B) = matMomentBracket F * B := by
  ext i j; simp only [matMomentBracket_apply, fin3_mul_apply]
  rw [integral_add (((hF i 0).mul_const _).fun_add ((hF i 1).mul_const _)) ((hF i 2).mul_const
    _), integral_add ((hF i 0).mul_const _) ((hF i 1).mul_const _), integral_mul_const,
    integral_mul_const, integral_mul_const]; ring
/-- Entrywise Cauchy–Green integral operator on `3 × 3` complex matrix functions. -/
def matCauchyTransform (F : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ TauCeti.cauchyTransform (fun z ↦ F z i j) k
/-- Unfolding equality for `matCauchyTransform`. -/
theorem matCauchyTransform_def (F : ℂ → Mat3) (k : ℂ) : matCauchyTransform F k = Matrix.of fun i
    j ↦ TauCeti.cauchyTransform (fun z ↦ F z i j) k := by rfl
/-- Entry evaluation for `matCauchyTransform`. -/
@[simp, grind =] theorem matCauchyTransform_apply (F : ℂ → Mat3) (k : ℂ) (i j : Fin 3) :
    matCauchyTransform F k i j = TauCeti.cauchyTransform (fun z ↦ F z i j) k := by rfl
/-- Pompeiu–Vekua inversion `∂̄(I + C_k F) = F` for compactly supported `C¹` matrix sources. -/
theorem matConjWirtinger_one_add_matCauchyTransform (hcs : ∀ i j, HasCompactSupport (fun z ↦ F z
    i j)) (hcd : ∀ i j, ContDiff ℝ 1 (fun z ↦ F z i j)) (k : ℂ) : matConjWirtinger (fun z ↦ 1 +
    matCauchyTransform F z) k = F k := by
  rw [matConjWirtinger_add (f := fun _ ↦ 1) (g := matCauchyTransform F) (fun _ _ ↦
    differentiableAt_const _) (fun i j ↦ ((hcs i j).contDiff_cauchyTransform (hcd i
    j)).differentiable one_ne_zero k), matConjWirtinger_const, zero_add]
  ext i j; exact (hcs i j).conjWirtingerDeriv_cauchyTransform (hcd i j) k
/-- Asymptotic normalization `I + C_k F → I` at `cobounded ℂ`. -/
theorem tendsto_one_add_matCauchyTransform_cobounded (hcs : ∀ i j, HasCompactSupport (fun z ↦ F
    z i j)) (hint : ∀ i j, Integrable (fun z ↦ F z i j)) (i j : Fin 3) : Tendsto (fun k ↦ (1 +
    matCauchyTransform F k) i j) (cobounded ℂ) (𝓝 ((1 : Mat3) i j)) := by
  simpa using tendsto_const_nhds.add ((hcs i j).tendsto_cauchyTransform_cobounded (hint i j))
/-- Second-order `O(1/k^2)` asymptotic expansion `k^2 (C_k F + k⁻¹ ⟨F⟩ + k⁻² ⟨z F(z)⟩) → 0`. -/
theorem tendsto_sq_smul_matCauchyTransform_add_inv_smul_matMomentBracket (hcont : ∀ i j,
    Continuous (fun z ↦ F z i j)) (hsupp : ∀ i j, Function.support (fun z ↦ F z i j) ⊆
    Metric.closedBall 0 r) (i j : Fin 3) : Tendsto (fun k ↦ (k ^ 2 • (matCauchyTransform F k +
    k⁻¹ • matMomentBracket F + (k ^ 2)⁻¹ • matMomentBracket (fun z ↦ z • F z))) i j) (cobounded
    ℂ) (𝓝 0) := by
  let f (z : ℂ) := F z i j; let g₁ (z : ℂ) := z * f z; let g₂ (z : ℂ) := z ^ 2 * f z
  have hcs (u : ℂ → ℂ) : HasCompactSupport (fun z ↦ u z * f z) :=
    .of_support_subset_isCompact (isCompact_closedBall 0 r) fun z hz ↦
      hsupp i j (right_ne_zero_of_mul hz)
  have hcsf : HasCompactSupport f := .of_support_subset_isCompact (isCompact_closedBall 0 r)
    (hsupp i j)
  have hint : Integrable f := (hcont i j).integrable_of_hasCompactSupport hcsf
  have hint₁ : Integrable g₁ := (continuous_id'.mul (hcont i j)).integrable_of_hasCompactSupport
    (hcs _)
  have hcg₂ : Continuous g₂ := (continuous_id'.pow 2).mul (hcont i j)
  refine ((hcs _).tendsto_cauchyTransform_cobounded (hcg₂.integrable_of_hasCompactSupport
    (hcs _))).congr' ?_
  filter_upwards [eventually_ne_zero_cobounded r] with k ⟨hrk, hk_ne⟩
  have hct := congr_fun (TauCeti.cauchyTransform_add (g := -(k ^ 2)⁻¹ • g₂) (hcont i j) hcsf
    (continuous_const.smul hcg₂) (hcs _).smul_left) k
  rw [Pi.add_apply, TauCeti.cauchyTransform_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.cauchyTransform_apply (f + (-(k ^ 2)⁻¹) • g₂) k,
    show (fun z ↦ (k - z)⁻¹ • (f + -(k ^ 2)⁻¹ • g₂) z) = fun z ↦ k⁻¹ * f z + (k ^ 2)⁻¹ * g₁ z by
      ext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hz : z ∈ Metric.closedBall 0 r
      · rw [Metric.mem_closedBall, dist_zero_right] at hz
        have hkz : k - z ≠ 0 := fun h0 ↦ by have heq := sub_eq_zero.1 h0; subst heq; linarith
        dsimp only [g₁, g₂]; field_simp [hk_ne, hkz]; ring
      · have hf0 : f z = 0 := Classical.not_not.1 fun hs ↦ hz (hsupp i j hs); simp [g₁, g₂, hf0],
    integral_add (hint.const_mul _) (hint₁.const_mul _), integral_const_mul, integral_const_mul,
    smul_eq_mul] at hct
  simp only [Matrix.smul_apply, Matrix.add_apply, matCauchyTransform_apply,
    matMomentBracket_apply, smul_eq_mul]; dsimp only [f, g₁, g₂] at hct ⊢
  field_simp [hk_ne, Complex.ofReal_ne_zero.2 Real.pi_ne_zero] at hct ⊢; linear_combination hct
/-- First-order `O(1/k)` asymptotic expansion `k (C_k F + k⁻¹ ⟨F⟩) → 0` at `cobounded ℂ`. -/
theorem tendsto_smul_matCauchyTransform_add_inv_smul_matMomentBracket (hcont : ∀ i j, Continuous
    (fun z ↦ F z i j)) (hsupp : ∀ i j, Function.support (fun z ↦ F z i j) ⊆ Metric.closedBall 0
    r) (i j : Fin 3) : Tendsto (fun k ↦ (k • (matCauchyTransform F k + k⁻¹ • matMomentBracket
    F)) i j) (cobounded ℂ) (𝓝 0) := by
  have hsq := tendsto_sq_smul_matCauchyTransform_add_inv_smul_matMomentBracket hcont hsupp i j
  let M₁ := matMomentBracket (fun z ↦ z • F z)
  refine tendsto_congr_cobounded (f := fun k ↦ k⁻¹ * (k ^ 2 • (matCauchyTransform F k +
    k⁻¹ • matMomentBracket F + (k ^ 2)⁻¹ • M₁)) i j - k⁻¹ * M₁ i j) (by
      simpa [M₁] using (tendsto_inv₀_cobounded.mul hsq).sub
        (tendsto_inv₀_cobounded.mul (tendsto_const_nhds (x := M₁ i j)))) fun k hk ↦ ?_
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; field_simp [hk]; ring
end MomentAndCauchy
/-! ### Liouville uniqueness, Lax pair derivation, and zero-curvature compatibility -/
section LaxAndHierarchy
variable {ψ ψx ψt E R Rx Rt U Ux : ℂ → Mat3}
variable {P P₁ Px Q Qx ψ₁ ψ₂ u₁ u₂ u₃ u₁x u₂x : Mat3} {u v w ux vx wx : ℂ}
/-- Matrix Liouville theorem: an entire `3 × 3` matrix function vanishing at `∞` is `0`. -/
theorem liouville_matrix_eq_zero (hdiff : ∀ i j, Differentiable ℂ (fun k ↦ E k i j)) (htend : ∀
    i j, Tendsto (fun k ↦ E k i j) (cobounded ℂ) (𝓝 0)) : E = 0 := by
  ext k i j; exact congr_fun ((hdiff i j).eq_const_of_tendsto_cocompact
    (by rw [← Metric.cobounded_eq_cocompact]; exact htend i j)) k
/-- Uniqueness for the homogeneous matrix `∂̄`-equation `∂̄ E = E R` with `E → 0` at infinity. -/
theorem dbar_eq_mul_eq_zero_of_isUnit (hψ_diff : ∀ i j, Differentiable ℝ (fun k ↦ ψ k i j))
    (hE_diff : ∀ i j, Differentiable ℝ (fun k ↦ E k i j)) (hunit : ∀ k, IsUnit (ψ k)) (hψ_dbar :
    ∀ k, matConjWirtinger ψ k = ψ k * R k) (hE_dbar : ∀ k, matConjWirtinger E k = E k * R k)
    (hψ_tend : ∀ i j, Tendsto (fun k ↦ ψ k i j) (cobounded ℂ) (𝓝 ((1 : Mat3) i j))) (hE_tend : ∀
    i j, Tendsto (fun k ↦ E k i j) (cobounded ℂ) (𝓝 0)) : E = 0 := by
  let H (k : ℂ) := E k * (ψ k)⁻¹
  have hH_dbar (k : ℂ) : matConjWirtinger H k = 0 := by
    dsimp only [H]; rw [matConjWirtinger_mul (fun i j ↦ hE_diff i j k)
        (differentiableAt_inv_entry_of_isUnit (fun i j ↦ hψ_diff i j k) (hunit k)),
      matConjWirtinger_inv_of_isUnit (fun i j ↦ hψ_diff i j k) (hunit k), hE_dbar k, hψ_dbar k]
    simp only [Matrix.mul_neg, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (ψ k)⁻¹ (ψ k),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit k)), Matrix.one_mul,
      add_neg_cancel]
  have hH_tend : Tendsto H (cobounded ℂ) (𝓝 0) := by
    have hci := continuousAt_matrix_inv (1 : Mat3) (by
      rw [Matrix.det_one]; simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ one_ne_zero)
    simpa [H] using (tendsto_mat_zero_iff.1 hE_tend).mul
      (hci.tendsto.comp (tendsto_mat_iff.1 hψ_tend))
  have hH0 : H = 0 := liouville_matrix_eq_zero (fun i j k ↦
    (differentiableAt_entry_iff_matConjWirtinger_eq_zero
      (differentiableAt_matMul (fun a b ↦ hE_diff a b k)
        (differentiableAt_inv_entry_of_isUnit (fun a b ↦ hψ_diff a b k) (hunit k)))).2
      (hH_dbar k) i j) (tendsto_mat_zero_iff.2 hH_tend)
  funext k; simpa [H, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit k))] using
    congr_arg (· * ψ k) (congr_fun hH0 k)
/-- Pointwise and integrated dressing moment equation for `ψ R`. -/
theorem dbar_product_derivX_eq (hψR_int : ∀ i j, Integrable (fun k ↦ (ψ k * R k) i j)) (hkψR_int
    : ∀ i j, Integrable (fun k ↦ (k • (ψ k * R k)) i j)) (hψ : ∀ k, ψx k - (Complex.I * k) •
    (laxJ * ψ k - ψ k * laxJ) = Q * ψ k) (hR : ∀ k, Rx k = (Complex.I * k) • (laxJ * R k - R k *
    laxJ)) : (∀ k, (ψx k * R k + ψ k * Rx k) - (Complex.I * k) • (laxJ * (ψ k * R k) - (ψ k * R
    k) * laxJ) = Q * (ψ k * R k)) ∧ matMomentBracket (fun k ↦ ψx k * R k + ψ k * Rx k) =
    Complex.I • (laxJ * matMomentBracket (fun k ↦ k • (ψ k * R k)) - matMomentBracket (fun k ↦ k
    • (ψ k * R k)) * laxJ) + Q * matMomentBracket (fun k ↦ ψ k * R k) := by
  let F (k : ℂ) := ψ k * R k; let kF (k : ℂ) := k • F k
  have hpt (k : ℂ) :
      (ψx k * R k + ψ k * Rx k) - (Complex.I * k) • (laxJ * F k - F k * laxJ) = Q * F k := by
    dsimp only [F]; rw [hR k, ← Matrix.mul_assoc Q (ψ k) (R k), ← hψ k]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      Matrix.mul_assoc]; abel
  have hL := integrable_const_mul_mat laxJ hkψR_int
  have hR' := integrable_mul_const_mat laxJ hkψR_int; refine ⟨hpt, ?_⟩
  rw [show (fun k ↦ ψx k * R k + ψ k * Rx k) =
      fun k ↦ Complex.I • (laxJ * kF k - kF k * laxJ) + Q * F k by
    ext k i j; have hk := mat_entry_eq (eq_add_of_sub_eq (hpt k)) i j
    simp only [kF, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, fin3_mul_apply,
      smul_eq_mul] at hk ⊢; rw [hk]; ring,
    matMomentBracket_add (F := fun k ↦ Complex.I • (laxJ * kF k - kF k * laxJ))
      (G := fun k ↦ Q * F k) (fun i j ↦ ((hL i j).sub (hR' i j)).const_mul _)
      (integrable_const_mul_mat Q hψR_int), matMomentBracket_const_smul,
    matMomentBracket_sub (F := fun k ↦ laxJ * kF k) (G := fun k ↦ kF k * laxJ) hL hR',
    matMomentBracket_const_mul laxJ hkψR_int, matMomentBracket_mul_const laxJ hkψR_int,
    matMomentBracket_const_mul Q hψR_int]
private lemma dbar_lax_residual_eq_zero {Φ M N : ℂ → Mat3} (hψ_diff : ∀ i j, Differentiable ℝ
    (fun k ↦ ψ k i j)) (hΦ_diff : ∀ i j, Differentiable ℝ (fun k ↦ Φ k i j)) (hunit : ∀ k,
    IsUnit (ψ k)) (hM_hol : ∀ i j, Differentiable ℂ (fun k ↦ M k i j)) (hN_hol : ∀ i j,
    Differentiable ℂ (fun k ↦ N k i j)) (hψ_dbar : ∀ k, matConjWirtinger ψ k = ψ k * R k)
    (hΦ_dbar : ∀ k, matConjWirtinger Φ k = Φ k * R k + ψ k * (N k * R k - R k * N k)) (hψ1 :
    Tendsto ψ (cobounded ℂ) (𝓝 1)) (hE_tend : Tendsto (fun k ↦ Φ k - M k * ψ k + ψ k * N k)
    (cobounded ℂ) (𝓝 0)) (k : ℂ) : Φ k - M k * ψ k + ψ k * N k = 0 := by
  have hMr (z : ℂ) := differentiableAt_matMul (fun a b ↦ (hM_hol a b z).restrictScalars ℝ)
    (fun a b ↦ hψ_diff a b z)
  have hNr (z : ℂ) := differentiableAt_matMul (fun a b ↦ hψ_diff a b z)
    (fun a b ↦ (hN_hol a b z).restrictScalars ℝ)
  have hd0 {G : ℂ → Mat3} (hG : ∀ i j, Differentiable ℂ (fun k ↦ G k i j)) (z : ℂ) :
      matConjWirtinger G z = 0 := (differentiableAt_entry_iff_matConjWirtinger_eq_zero
    fun a b ↦ (hG a b z).restrictScalars ℝ).1 fun a b ↦ hG a b z
  refine congr_fun (dbar_eq_mul_eq_zero_of_isUnit (E := fun k ↦ Φ k - M k * ψ k + ψ k * N k)
    hψ_diff (fun i j z ↦ ((hΦ_diff i j z).fun_sub (hMr z i j)).fun_add (hNr z i j))
    hunit hψ_dbar (fun z ↦ ?_) (tendsto_mat_iff.2 hψ1) (tendsto_mat_zero_iff.2 hE_tend)) k
  rw [matConjWirtinger_add (f := fun w ↦ Φ w - M w * ψ w) (g := fun w ↦ ψ w * N w) (fun a b ↦
    (hΦ_diff a b z).fun_sub (hMr z a b)) (hNr z), matConjWirtinger_sub (f := Φ) (g := fun w ↦ M
    w * ψ w) (fun a b ↦ hΦ_diff a b z) (hMr z), matConjWirtinger_mul (fun a b ↦ (hM_hol a b
    z).restrictScalars ℝ) (fun a b ↦ hψ_diff a b z), matConjWirtinger_mul (fun a b ↦ hψ_diff a b
    z) (fun a b ↦ (hN_hol a b z).restrictScalars ℝ), hd0 hM_hol z, hd0 hN_hol z, hΦ_dbar z,
    hψ_dbar z]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
/-- Dressing derivation of the spatial Lax problem `ψ_x(k) - i k [J, ψ(k)] = Q ψ(k)`. -/
theorem dbar_spatial_lax_of_isUnit (hψ_diff : ∀ i j, Differentiable ℝ (fun k ↦ ψ k i j))
    (hψx_diff : ∀ i j, Differentiable ℝ (fun k ↦ ψx k i j)) (hunit : ∀ k, IsUnit (ψ k)) (hψ_dbar
    : ∀ k, matConjWirtinger ψ k = ψ k * R k) (hψx_dbar : ∀ k, matConjWirtinger ψx k = ψx k * R k
    + ψ k * Rx k) (hR_x : ∀ k, Rx k = (Complex.I * k) • (laxJ * R k - R k * laxJ)) (hψ_asymp : ∀
    i j, Tendsto (fun k ↦ (k • (ψ k - (1 - k⁻¹ • P))) i j) (cobounded ℂ) (𝓝 0)) (hψx_tend : ∀ i
    j, Tendsto (fun k ↦ ψx k i j) (cobounded ℂ) (𝓝 0)) (hQ : Q = Complex.I • (laxJ * P - P *
    laxJ)) (k : ℂ) : ψx k - (Complex.I * k) • (laxJ * ψ k - ψ k * laxJ) = Q * ψ k := by
  let p₁ (z : ℂ) := z • (ψ z - 1)
  have hp1 : Tendsto p₁ (cobounded ℂ) (𝓝 (-P)) := tendsto_congr_cobounded
    (f := fun z ↦ z • (ψ z - (1 - z⁻¹ • P)) - P)
    (by simpa using (tendsto_mat_zero_iff.1 hψ_asymp).sub (tendsto_const_nhds (x := P)))
    fun z hz ↦ by
      ext i j; simp only [p₁, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hz]
      ring
  have hψ1 := tendsto_of_smul_sub_tendsto hp1
  have hE_tend : Tendsto (fun z ↦ ψx z - ((Complex.I * z) • laxJ + Q) * ψ z +
      ψ z * ((Complex.I * z) • laxJ)) (cobounded ℂ) (𝓝 0) :=
    tendsto_congr_cobounded
      (f := fun z ↦ ψx z - Complex.I • (laxJ * p₁ z - p₁ z * laxJ) - Q * ψ z) (by
        rw [show (0 : Mat3) = 0 - Complex.I • (laxJ * (-P) - (-P) * laxJ) - Q * 1 by
          rw [zero_sub, Matrix.mul_one, hQ]
          simp only [Matrix.mul_neg, Matrix.neg_mul, smul_sub, smul_neg]; abel]
        exact ((tendsto_mat_zero_iff.1 hψx_tend).sub
          ((tendsto_comm laxJ hp1).const_smul Complex.I)).sub
          ((tendsto_const_nhds (x := Q)).mul hψ1)) fun z _ ↦ by
        simp only [p₁, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]; abel
  have h0 := dbar_lax_residual_eq_zero hψ_diff hψx_diff hunit
    (fun i j ↦ by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop)
    (fun i j ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop) hψ_dbar
    (fun z ↦ by rw [hψx_dbar z, hR_x z]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub])
    hψ1 hE_tend k
  rw [← sub_eq_zero, ← h0]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
private lemma laxJtilde_comm_eq (M : Mat3) : laxJtilde * M - M * laxJtilde = -(laxJ * (laxJ * M
    - M * laxJ) + (laxJ * M - M * laxJ) * laxJ) := by
  rw [laxJtilde_eq, sq]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
/-- Dressing derivation of `ψ_t = i k^2 [J̃, ψ] - k {J, Q} ψ + (i Q^2 - {J, Px}) ψ`. -/
theorem dbar_temporal_lax_of_isUnit (hψ_diff : ∀ i j, Differentiable ℝ (fun k ↦ ψ k i j))
    (hψt_diff : ∀ i j, Differentiable ℝ (fun k ↦ ψt k i j)) (hunit : ∀ k, IsUnit (ψ k)) (hψ_dbar
    : ∀ k, matConjWirtinger ψ k = ψ k * R k) (hψt_dbar : ∀ k, matConjWirtinger ψt k = ψt k * R k
    + ψ k * Rt k) (hR_t : ∀ k, Rt k = (Complex.I * k ^ 2) • (laxJtilde * R k - R k * laxJtilde))
    (hψ_asymp : ∀ i j, Tendsto (fun k ↦ (k ^ 2 • (ψ k - (1 - k⁻¹ • P - (k ^ 2)⁻¹ • P₁))) i j)
    (cobounded ℂ) (𝓝 0)) (hψt_tend : ∀ i j, Tendsto (fun k ↦ ψt k i j) (cobounded ℂ) (𝓝 0)) (hQ
    : Q = Complex.I • (laxJ * P - P * laxJ)) (hPx : Px = Complex.I • (laxJ * P₁ - P₁ * laxJ) + Q
    * P) (k : ℂ) : ψt k = (Complex.I * k ^ 2) • (laxJtilde * ψ k - ψ k * laxJtilde) - k • (laxJ
    * Q + Q * laxJ) * ψ k + (Complex.I • (Q ^ 2) - (laxJ * Px + Px * laxJ)) * ψ k := by
  let A := laxJ * Q + Q * laxJ; let B := Complex.I • (Q ^ 2) - (laxJ * Px + Px * laxJ)
  obtain ⟨hψ1, hp1, hp2⟩ := asymp2_unpack (B := -P) (C := -P₁) fun i j ↦ by
    simpa only [smul_neg, ← sub_eq_add_neg] using hψ_asymp i j
  have hA_cancel : Complex.I • (laxJtilde * P - P * laxJtilde) + A = 0 := by
    rw [laxJtilde_comm_eq P, smul_neg, smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul, ← hQ]
    dsimp only [A]; abel
  have hB_cancel : Complex.I • (laxJtilde * P₁ - P₁ * laxJtilde) - A * P - B = 0 := by
    have hQP2 : Q * (laxJ * P - P * laxJ) + Complex.I • Q ^ 2 = 0 := by
      rw [hQ, sq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
        Complex.I_mul_I, ← add_smul]; norm_num
    rw [laxJtilde_comm_eq P₁, smul_neg, smul_add, ← Matrix.mul_smul, ← Matrix.smul_mul,
      eq_sub_of_add_eq hPx.symm]; convert neg_eq_zero.2 hQP2 using 1; dsimp only [A, B]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  let p₁ (z : ℂ) := z • (ψ z - 1); let p₂ (z : ℂ) := z ^ 2 • (ψ z - 1 - z⁻¹ • (-P))
  have hE_tend : Tendsto (fun z ↦ ψt z - ((Complex.I * z ^ 2) • laxJtilde - z • A + B) * ψ z +
      ψ z * ((Complex.I * z ^ 2) • laxJtilde)) (cobounded ℂ) (𝓝 0) :=
    tendsto_congr_cobounded
      (f := fun z ↦ ψt z - Complex.I • (laxJtilde * p₂ z - p₂ z * laxJtilde) +
        A * p₁ z - B * ψ z) (by
        rw [show (0 : Mat3) =
            0 - Complex.I • (laxJtilde * (-P₁) - (-P₁) * laxJtilde) + A * (-P) - B * 1 by
          rw [zero_sub, Matrix.mul_one, ← hB_cancel]
          simp only [Matrix.mul_neg, Matrix.neg_mul, smul_sub, smul_neg]; abel]
        exact (((tendsto_mat_zero_iff.1 hψt_tend).sub
          ((tendsto_comm laxJtilde hp2).const_smul Complex.I)).add
          ((tendsto_const_nhds (x := A)).mul hp1)).sub
          ((tendsto_const_nhds (x := B)).mul hψ1)) fun z hz ↦ by
        ext a b; have hA_ab := mat_entry_eq hA_cancel a b; dsimp only [p₁, p₂]
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.zero_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul] at hA_ab ⊢
        field_simp [hz]; linear_combination -z * hA_ab
  have h0 := dbar_lax_residual_eq_zero hψ_diff hψt_diff hunit (fun i j ↦ by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop)
    (fun i j ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop) hψ_dbar
    (fun z ↦ by rw [hψt_dbar z, hR_t z]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub])
    hψ1 hE_tend k
  dsimp only [A, B] at h0; rw [← sub_eq_zero, ← h0]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
/-- Full temporal Lax equation `ψ_t(k) = M(k) ψ(k) - i k^2 ψ(k) J̃`. -/
theorem dbar_temporal_lax_eq_laxTemporalOp (hψ_diff : ∀ i j, Differentiable ℝ (fun k ↦ ψ k i j))
    (hψt_diff : ∀ i j, Differentiable ℝ (fun k ↦ ψt k i j)) (hunit : ∀ k, IsUnit (ψ k)) (hψ_dbar
    : ∀ k, matConjWirtinger ψ k = ψ k * R k) (hψt_dbar : ∀ k, matConjWirtinger ψt k = ψt k * R k
    + ψ k * Rt k) (hR_t : ∀ k, Rt k = (Complex.I * k ^ 2) • (laxJtilde * R k - R k * laxJtilde))
    (hψ_asymp : ∀ i j, Tendsto (fun k ↦ (k ^ 2 • (ψ k - (1 - k⁻¹ • P - (k ^ 2)⁻¹ • P₁))) i j)
    (cobounded ℂ) (𝓝 0)) (hψt_tend : ∀ i j, Tendsto (fun k ↦ ψt k i j) (cobounded ℂ) (𝓝 0))
    (hQuvw : Q = potentialMatrix u v w) (hQP : Q = Complex.I • (laxJ * P - P * laxJ)) (hQxP : Qx
    = Complex.I • (laxJ * Px - Px * laxJ)) (hPx : Px = Complex.I • (laxJ * P₁ - P₁ * laxJ) + Q *
    P) (hdiag : diagPart Px = diagPart (Q * P)) (k : ℂ) : ψt k = laxTemporalOp k u v w Q Qx * ψ
    k - (Complex.I * k ^ 2) • (ψ k * laxJtilde) := by
  rw [dbar_temporal_lax_of_isUnit hψ_diff hψt_diff hunit hψ_dbar hψt_dbar hR_t hψ_asymp hψt_tend
    hQP hPx k, temporalOp_const_eq_of_dressing hQuvw hQP hQxP hdiag, laxTemporalOp_def]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, smul_sub]; abel
private lemma contDiffAt_slices_and_swap {f : ℝ → ℝ → ℂ} {x t : ℝ} (hf : ContDiffAt ℝ 2 (fun p :
    ℝ × ℝ ↦ f p.1 p.2) (x, t)) : DifferentiableAt ℝ (fun t' ↦ f x t') t ∧ DifferentiableAt ℝ
    (fun x' ↦ f x' t) x ∧ DifferentiableAt ℝ (fun x' ↦ deriv (fun x'' ↦ f x'' t) x') x ∧ deriv
    (fun t' ↦ deriv (fun x' ↦ f x' t') x) t = deriv (fun x' ↦ deriv (fun t' ↦ f x' t') t) x :=
    by
  let g : ℝ × ℝ → ℂ := fun p ↦ f p.1 p.2; have hg : ContDiffAt ℝ 2 g (x, t) := hf
  have hdf := (hg.differentiableAt (by simp)).hasFDerivAt
  have hfd := ((by simpa using hg.fderiv_right (m := 1) le_rfl :
    ContDiffAt ℝ 1 (fderiv ℝ g) (x, t)).differentiableAt one_ne_zero).hasFDerivAt
  have hpL (a b : ℝ) : HasDerivAt (fun x' : ℝ ↦ (x', b)) (1, 0) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a b)
  have hpR (a b : ℝ) : HasDerivAt (fun t' : ℝ ↦ (a, t')) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id' b)
  have hevT := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hg.eventually (by simp))
  have hevX := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hg.eventually (by simp))
  have slL {a b : ℝ} (h : ContDiffAt ℝ 2 g (a, b)) :=
    ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a (hpL a b)).deriv
  have slR {a b : ℝ} (h : ContDiffAt ℝ 2 g (a, b)) :=
    ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt b (hpR a b)).deriv
  have hgx : (fun t' ↦ deriv (fun x' ↦ f x' t') x) =ᶠ[𝓝 t]
      fun t' ↦ fderiv ℝ g (x, t') (1, 0) := by filter_upwards [hevT] with t' ht'; exact slL ht'
  have hgt : (fun x' ↦ deriv (fun t' ↦ f x' t') t) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ g (x', t) (0, 1) := by filter_upwards [hevX] with x' hx'; exact slR hx'
  have hxx : (fun x' ↦ deriv (fun x'' ↦ f x'' t) x') =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ g (x', t) (1, 0) := by filter_upwards [hevX] with x' hx'; exact slL hx'
  let clm (v : ℝ × ℝ) := ContinuousLinearMap.apply ℝ ℂ v
  have hd1 := (clm (1, 0)).hasFDerivAt.comp_hasDerivAt t (hfd.comp_hasDerivAt t (hpR x t))
  have hd2 := (clm (0, 1)).hasFDerivAt.comp_hasDerivAt x (hfd.comp_hasDerivAt x (hpL x t))
  have hdxx := (clm (1, 0)).hasFDerivAt.comp_hasDerivAt x (hfd.comp_hasDerivAt x (hpL x t))
  have hx1 := (hdf.comp_hasDerivAt t (hpR x t)).differentiableAt
  have hx2 := (hdf.comp_hasDerivAt x (hpL x t)).differentiableAt
  refine ⟨hx1, hx2, hdxx.differentiableAt.congr_of_eventuallyEq hxx, ?_⟩
  rw [hgx.deriv_eq, hgt.deriv_eq]
  exact hd1.deriv.trans (((hg.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)).trans hd2.deriv.symm)
private lemma deriv_lax_action {φ : ℝ → Fin 3 → Fin 3 → ℂ} {A B : ℝ → Mat3} {A' : Mat3} (C :
    Mat3) {s₀ : ℝ} (hev : ∀ᶠ s in 𝓝 s₀, Matrix.of (fun i j ↦ φ s i j) = A s * B s - B s * C) (hA
    : HasDerivAtMat A A' s₀) (hB : ∀ i j, DifferentiableAt ℝ (fun s ↦ B s i j) s₀) : Matrix.of
    (fun i j ↦ deriv (fun s ↦ φ s i j) s₀) = A' * B s₀ + A s₀ * Matrix.of (fun a b ↦ deriv (fun
    s ↦ B s a b) s₀) - Matrix.of (fun a b ↦ deriv (fun s ↦ B s a b) s₀) * C := by
  rw [show Matrix.of (fun i j ↦ deriv (fun s ↦ φ s i j) s₀) =
      Matrix.of (fun i j ↦ deriv (fun s ↦ (A s * B s - B s * C) i j) s₀) by
    ext i j; exact Filter.EventuallyEq.deriv_eq (hev.mono fun s hs ↦ mat_entry_eq hs i j)]
  exact ((hA.mul (hasDerivAtMat_of_diff hB)).sub
    ((hasDerivAtMat_of_diff hB).mul_const C)).matrix_deriv
/-- Compatibility `(ψ_x)_t = (ψ_t)_x` on an open set `Ω` implies the coupled LSW PDE system. -/
theorem laxPair_xt_eq_tx_implies_zeroCurvature {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v w : ℝ → ℝ
    → ℂ} (hu : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ u p.1 p.2) Ω) (hv : ContDiffOn ℝ 2 (fun p : ℝ × ℝ
    ↦ v p.1 p.2) Ω) (hw : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ w p.1 p.2) Ω) {ψ : ℝ → ℝ → ℂ → Mat3}
    {k : ℂ} (hψ_smooth : ∀ i j, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ ψ p.1 p.2 k i j) Ω) (hψ_unit : ∀
    x t, (x, t) ∈ Ω → IsUnit (ψ x t k)) (hψ_x : ∀ x t, (x, t) ∈ Ω → Matrix.of (fun i j ↦ deriv
    (fun x' ↦ ψ x' t k i j) x) = laxSpatialOp k (potentialMatrix (u x t) (v x t) (w x t)) * ψ x
    t k - (Complex.I * k) • (ψ x t k * laxJ)) (hψ_t : ∀ x t, (x, t) ∈ Ω → Matrix.of (fun i j ↦
    deriv (fun t' ↦ ψ x t' k i j) t) = laxTemporalOp k (u x t) (v x t) (w x t) (potentialMatrix
    (u x t) (v x t) (w x t)) (potentialMatrix (deriv (fun x' ↦ u x' t) x) (deriv (fun x' ↦ v x'
    t) x) (deriv (fun x' ↦ w x' t) x)) * ψ x t k - (Complex.I * k ^ 2) • (ψ x t k * laxJtilde))
    : IsCoupledLSWSolutionOn Ω u v w := by
  rw [isCoupledLSWSolutionOn_def]; intro x t hxt
  obtain ⟨hut_d, hux_d, huxx_d, _⟩ := contDiffAt_slices_and_swap (hu.contDiffAt (hΩ.mem_nhds hxt))
  obtain ⟨hvt_d, hvx_d, hvxx_d, _⟩ := contDiffAt_slices_and_swap (hv.contDiffAt (hΩ.mem_nhds hxt))
  obtain ⟨hwt_d, hwx_d, hwxx_d, _⟩ := contDiffAt_slices_and_swap (hw.contDiffAt (hΩ.mem_nhds hxt))
  let ux := deriv (fun x' ↦ u x' t) x; let vx := deriv (fun x' ↦ v x' t) x
  let wx := deriv (fun x' ↦ w x' t) x; let ut := deriv (fun t' ↦ u x t') t
  let vt := deriv (fun t' ↦ v x t') t; let wt := deriv (fun t' ↦ w x t') t
  let uxx := deriv (fun x' ↦ deriv (fun x'' ↦ u x'' t) x') x
  let vxx := deriv (fun x' ↦ deriv (fun x'' ↦ v x'' t) x') x
  let wxx := deriv (fun x' ↦ deriv (fun x'' ↦ w x'' t) x') x
  let Qfn (x' t' : ℝ) := potentialMatrix (u x' t') (v x' t') (w x' t')
  let Qxfn (x' t' : ℝ) := potentialMatrix (deriv (fun x'' ↦ u x'' t') x')
    (deriv (fun x'' ↦ v x'' t') x') (deriv (fun x'' ↦ w x'' t') x')
  let Qxx := potentialMatrix uxx vxx wxx; let Qt := potentialMatrix ut vt wt
  let Lfn (x' t' : ℝ) := laxSpatialOp k (Qfn x' t')
  let C₁ := (Complex.I * k) • laxJ; let C₂ := (Complex.I * k ^ 2) • laxJtilde
  let Mfn (x' t' : ℝ) := laxTemporalOp k (u x' t') (v x' t') (w x' t') (Qfn x' t') (Qxfn x' t')
  let Mx := laxTemporalOpDerivX k (u x t) (v x t) (w x t) ux vx wx (Qfn x t) (Qxfn x t) Qxx
  have hψ_sl (i j : Fin 3) := contDiffAt_slices_and_swap (f := fun x' t' ↦ ψ x' t' k i j)
    ((hψ_smooth i j).contDiffAt (hΩ.mem_nhds hxt))
  have hLt : HasDerivAtMat (fun t' ↦ Lfn x t') Qt t := by
    simpa only [Lfn, laxSpatialOp_def, zero_add] using (hasDerivAtMat_const _ t).add
      (hasDerivAtMat_potentialMatrix hut_d.hasDerivAt hvt_d.hasDerivAt hwt_d.hasDerivAt)
  have hQ := hasDerivAtMat_potentialMatrix hux_d.hasDerivAt hvx_d.hasDerivAt hwx_d.hasDerivAt
  have hQx := hasDerivAtMat_potentialMatrix huxx_d.hasDerivAt hvxx_d.hasDerivAt hwxx_d.hasDerivAt
  have hsc : HasDerivAt (fun x' ↦ Complex.I * (2 * u x' t * w x' t - v x' t ^ 2))
      (Complex.I * (2 * (ux * w x t + u x t * wx) - 2 * v x t * vx)) x := by
    rw [show (fun x' ↦ Complex.I * (2 * u x' t * w x' t - v x' t ^ 2)) =
      fun x' ↦ Complex.I * ((2 : ℂ) * (u x' t * w x' t) - v x' t * v x' t) by ext x'; ring]
    convert ((((hux_d.hasDerivAt.mul hwx_d.hasDerivAt).const_mul (2 : ℂ)).sub
      (hvx_d.hasDerivAt.mul hvx_d.hasDerivAt)).const_mul Complex.I) using 1; ring
  have hMx : HasDerivAtMat (fun x' ↦ Mfn x' t) Mx x := by
    simp only [Mfn, Mx, laxTemporalOp_def, laxTemporalM0_def, laxTemporalOpDerivX_def]
    let c0 := fun M ↦ hasDerivAtMat_const M x
    have hQ2 : HasDerivAtMat (fun x' ↦ Qfn x' t ^ 2)
        (Qxfn x t * Qfn x t + Qfn x t * Qxfn x t) x := by simpa only [sq] using hQ.mul hQ
    convert (((c0 ((Complex.I * k ^ 2) • laxJtilde)).sub
        ((((c0 laxJ).mul hQ).add (hQ.mul (c0 laxJ))).const_smul k)).add
      (((hQ2.const_smul Complex.I).add ((((c0 (laxJ ^ 2)).mul hQx.semiOffPart).sub
        (hQx.semiOffPart.mul (c0 (laxJ ^ 2)))).const_smul Complex.I)).sub
        (hasDerivAtMat_smul_const hsc (laxJ ^ 2)))) using 1
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, zero_sub, neg_smul]; abel
  have hev_t := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hΩ.mem_nhds hxt)
  have hev_x := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hΩ.mem_nhds hxt)
  have hswap : Matrix.of (fun i j ↦ deriv (fun t' ↦ deriv (fun x' ↦ ψ x' t' k i j) x) t) =
      Matrix.of (fun i j ↦ deriv (fun x' ↦ deriv (fun t' ↦ ψ x' t' k i j) t) x) := by
    ext i j; exact (hψ_sl i j).2.2.2
  rw [deriv_lax_action (φ := fun t' i j ↦ deriv (fun x' ↦ ψ x' t' k i j) x) C₁
      (hev_t.mono fun t' ht' ↦ by simpa only [Lfn, Qfn, C₁, Matrix.mul_smul] using hψ_x x t' ht')
      hLt (fun i j ↦ (hψ_sl i j).1),
    deriv_lax_action (φ := fun x' i j ↦ deriv (fun t' ↦ ψ x' t' k i j) t) C₂
      (hev_x.mono fun x' hx' ↦ by
        simpa only [Mfn, Qfn, Qxfn, C₂, Matrix.mul_smul] using hψ_t x' t hx')
      hMx (fun i j ↦ (hψ_sl i j).2.1)] at hswap
  dsimp only [Lfn, Mfn, Qfn, Qxfn, C₁, C₂] at hswap; rw [hψ_t x t hxt, hψ_x x t hxt] at hswap
  have hres_mul : (Qt - Mx + (Lfn x t * Mfn x t - Mfn x t * Lfn x t)) * ψ x t k = 0 := by
    dsimp only [Lfn, Mfn, Qfn, Qxfn]; rw [← sub_eq_zero.2 hswap]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      smul_sub, Matrix.mul_assoc, laxJ_mul_laxJtilde, smul_smul, mul_comm]; abel
  have hzc : Qt - Mx + (Lfn x t * Mfn x t - Mfn x t * Lfn x t) = 0 := by
    simpa [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hψ_unit x t hxt))] using
      congr_arg (· * (ψ x t k)⁻¹) hres_mul
  dsimp only [Lfn, Mfn, Mx, Qfn, Qxfn, Qxx, Qt] at hzc
  rw [zeroCurvature_eq_potentialMatrix k (u x t) (v x t) (w x t) ux vx wx uxx vxx wxx ut vt wt,
    potentialMatrix_eq_zero_iff, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hzc
  obtain ⟨heq_u, heq_v, heq_w⟩ := hzc
  exact ⟨hut_d, hux_d, huxx_d, hwt_d, hwx_d, hwxx_d, hvt_d, hvx_d, heq_u, heq_w,
    by dsimp only [vt, ux, wx] at heq_v; rw [heq_v, deriv_fun_mul hux_d hwx_d]⟩
/-! ### Section 3 dressed potential `U` and asymptotic hierarchy -/
/-- Dressed potential `U(k) = ψ(k) J̃ ψ(k)⁻¹`. -/
def dressedPotential (ψ : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (k : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ψ k * laxJtilde * (ψ k)⁻¹
/-- Unfolding equality for `dressedPotential`. -/
theorem dressedPotential_def (ψ : ℂ → Mat3) (k : ℂ) : dressedPotential ψ k = ψ k * laxJtilde *
    (ψ k)⁻¹ := by rfl
/-- Entry evaluation for `dressedPotential`. -/
@[simp, grind =] theorem dressedPotential_apply (ψ : ℂ → Mat3) (k : ℂ) (i j : Fin 3) :
    dressedPotential ψ k i j = (ψ k * laxJtilde * (ψ k)⁻¹) i j := by rfl
/-- Spatial Lax evolution of the dressed potential: `U_x = i k [J, U] + [Q, U]`. -/
theorem dressedPotential_derivX_eq {ψ : ℝ → ℂ → Mat3} {x : ℝ} {k : ℂ} {Q : Mat3} (hψ_diff : ∀ i
    j, DifferentiableAt ℝ (fun x' ↦ ψ x' k i j) x) (hunit : IsUnit (ψ x k)) (hψ_lax : Matrix.of
    (fun i j ↦ deriv (fun x' ↦ ψ x' k i j) x) - (Complex.I * k) • (laxJ * ψ x k - ψ x k * laxJ)
    = Q * ψ x k) : Matrix.of (fun i j ↦ deriv (fun x' ↦ dressedPotential (ψ x') k i j) x) =
    (Complex.I * k) • (laxJ * dressedPotential (ψ x) k - dressedPotential (ψ x) k * laxJ) + (Q *
    dressedPotential (ψ x) k - dressedPotential (ψ x) k * Q) := by
  let Ux := Matrix.of (fun i j ↦ deriv (fun x' ↦ dressedPotential (ψ x') k i j) x)
  let ψx := Matrix.of (fun i j ↦ deriv (fun x' ↦ ψ x' k i j) x)
  let U₀ := dressedPotential (ψ x) k; have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hU_diff : ∀ i j, DifferentiableAt ℝ (fun t ↦ dressedPotential (ψ t) k i j) x :=
    differentiableAt_matMul (A := fun t ↦ ψ t k * laxJtilde) (B := fun t ↦ (ψ t k)⁻¹)
      (differentiableAt_matMul (A := fun t ↦ ψ t k) (B := fun _ ↦ laxJtilde)
        hψ_diff fun _ _ ↦ differentiableAt_const _)
      (differentiableAt_inv_entry_of_isUnit hψ_diff hunit)
  have hUψ (z : ℝ) (hz : (ψ z k).det ≠ 0) :
      dressedPotential (ψ z) k * ψ z k = ψ z k * laxJtilde := by
    rw [dressedPotential_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2
      hz), Matrix.mul_one]
  have hrel : Ux * ψ x k + U₀ * ψx = ψx * laxJtilde := by
    rw [← ((hasDerivAtMat_of_diff hU_diff).mul (hasDerivAtMat_of_diff hψ_diff)).matrix_deriv, ←
      ((hasDerivAtMat_of_diff hψ_diff).mul_const laxJtilde).matrix_deriv]
    ext p q; exact Filter.EventuallyEq.deriv_eq
      (((differentiableAt_det_fin3 hψ_diff).continuousAt.eventually_ne hdet.ne_zero).mono
        fun x' hx' ↦ mat_entry_eq (hUψ x' hx') p q)
  have hUx_mul : Ux * ψ x k =
      ((Complex.I * k) • (laxJ * U₀ - U₀ * laxJ) + (Q * U₀ - U₀ * Q)) * ψ x k := by
    rw [eq_sub_of_add_eq hrel]; dsimp only [ψx]; rw [eq_add_of_sub_eq hψ_lax]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
    rw [laxJ_mul_laxJtilde, ← Matrix.mul_assoc (ψ x k) laxJtilde laxJ, (hUψ x hdet.ne_zero).symm,
      Matrix.mul_assoc U₀ (ψ x k) laxJ]; abel
  simpa only [Ux, U₀, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] using
    congr_arg (· * (ψ x k)⁻¹) hUx_mul
/-- Moment identity `⟨∂̄(k^2 U)⟩ = -u₃` and `[J, ⟨∂̄(k^2 U)⟩] = -[J, u₃]` for dressed `U`. -/
theorem matMomentBracket_conjWirtinger_sq_smul_dressedPotential {r : ℝ} (hU_cd : ∀ i j, ContDiff
    ℝ 2 (fun k ↦ U k i j)) (hU_hol : ∀ k ∉ Metric.closedBall 0 r, ∀ i j, DifferentiableAt ℂ (fun
    z ↦ U z i j) k) (hU_asymp : ∀ i j, Tendsto (fun k ↦ (k ^ 3 • (U k - (laxJtilde + k⁻¹ • u₁ +
    (k ^ 2)⁻¹ • u₂ + (k ^ 3)⁻¹ • u₃))) i j) (cobounded ℂ) (𝓝 0)) : matMomentBracket
    (matConjWirtinger (fun k ↦ k ^ 2 • U k)) = -u₃ ∧ laxJ * matMomentBracket (matConjWirtinger
    (fun k ↦ k ^ 2 • U k)) - matMomentBracket (matConjWirtinger (fun k ↦ k ^ 2 • U k)) * laxJ =
    -(laxJ * u₃ - u₃ * laxJ) := by
  let p (z : ℂ) := z ^ 2 • laxJtilde + z • u₁ + u₂
  let g (k : ℂ) := k ^ 2 • U k - p k; let F := matConjWirtinger (fun k ↦ k ^ 2 • U k)
  have hp_hol (i j : Fin 3) : Differentiable ℂ (fun z ↦ p z i j) := by
    simp only [p, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hg_cd (i j : Fin 3) : ContDiff ℝ 2 (fun k ↦ g k i j) := by
    dsimp only [g, p]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; fun_prop
  have hg_dbar (k : ℂ) : matConjWirtinger g k = F k := by
    rw [matConjWirtinger_sub (f := fun z ↦ z ^ 2 • U z) (g := p) (fun a b ↦
      (((differentiableAt_id (𝕜 := ℂ)).pow 2).restrictScalars ℝ).fun_mul ((hU_cd a
      b).differentiable (by simp) k)) (fun a b ↦ (hp_hol a b k).restrictScalars ℝ),
      (differentiableAt_entry_iff_matConjWirtinger_eq_zero fun a b ↦ (hp_hol a b
      k).restrictScalars ℝ).1 (fun a b ↦ hp_hol a b k), sub_zero]
  have hF_cd (i j : Fin 3) : ContDiff ℝ 1 (fun k ↦ F k i j) := by
    rw [show (fun k ↦ F k i j) = fun k ↦ TauCeti.conjWirtingerDeriv (fun z ↦ g z i j) k 1 by
      ext k; rw [← hg_dbar k]; rfl, contDiff_iff_contDiffAt]
    exact fun k ↦ (hg_cd i j).contDiffAt.conjWirtingerDeriv_apply (m := 1) le_rfl 1
  have hF_supp (i j : Fin 3) : Function.support (fun k ↦ F k i j) ⊆ Metric.closedBall 0 r := by
    intro k hk; by_contra hnot; exact hk (DFunLike.congr_fun
      (((differentiableAt_id (𝕜 := ℂ)).pow 2).fun_mul
        (hU_hol k hnot i j)).conjWirtingerDeriv_eq_zero 1)
  have hF_cs (i j : Fin 3) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 r) (hF_supp i j)
  have hkg : Tendsto (fun k ↦ k • g k) (cobounded ℂ) (𝓝 u₃) := tendsto_congr_cobounded
    (f := fun k ↦ k ^ 3 • (U k - (laxJtilde + k⁻¹ • u₁ + (k ^ 2)⁻¹ • u₂ + (k ^ 3)⁻¹ • u₃)) + u₃)
    (by simpa using (tendsto_mat_zero_iff.1 hU_asymp).add (tendsto_const_nhds (x := u₃)))
    fun k hk ↦ by
      ext i j; dsimp only [g, p]; simp only [Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]; field_simp [hk]; ring
  have hg_ct : g = matCauchyTransform F := by
    have hct_d (k : ℂ) (a b : Fin 3) :
        DifferentiableAt ℝ (fun z ↦ matCauchyTransform F z a b) k :=
      (((hF_cs a b).contDiff_cauchyTransform (hF_cd a b)).differentiable one_ne_zero) k
    have hD_dbar (k : ℂ) : matConjWirtinger (fun z ↦ g z - matCauchyTransform F z) k = 0 := by
      rw [matConjWirtinger_sub (fun a b ↦ ((hg_cd a b).differentiable (by simp)) k) (hct_d k),
        hg_dbar k, show matConjWirtinger (matCauchyTransform F) k = F k by
          ext i j; exact (hF_cs i j).conjWirtingerDeriv_cauchyTransform (hF_cd i j) k, sub_self]
    have hg0 := tendsto_of_smul_sub_tendsto (A := 0) (by simpa using hkg)
    have hD0 := liouville_matrix_eq_zero (fun i j k ↦
      (differentiableAt_entry_iff_matConjWirtinger_eq_zero fun a b ↦ (((hg_cd a b).differentiable
        (by simp)) k).fun_sub (hct_d k a b)).2 (hD_dbar k) i j) fun i j ↦ by
      simpa using (tendsto_mat_zero_iff.2 hg0 i j).sub
        ((hF_cs i j).tendsto_cauchyTransform_cobounded
          ((hF_cd i j).continuous.integrable_of_hasCompactSupport (hF_cs i j)))
    ext k i j; exact sub_eq_zero.1 (mat_entry_eq (congr_fun hD0 k) i j)
  have hmoment : matMomentBracket F = -u₃ := eq_neg_of_add_eq_zero_right <| tendsto_nhds_unique
    (hkg.add tendsto_const_nhds) (tendsto_congr_cobounded (tendsto_mat_zero_iff.1 <|
      tendsto_smul_matCauchyTransform_add_inv_smul_matMomentBracket
        (fun i j ↦ (hF_cd i j).continuous) hF_supp) fun k hk ↦ by
      rw [← hg_ct, smul_add, smul_smul, mul_inv_cancel₀ hk, one_smul])
  exact ⟨hmoment, by rw [hmoment]; simp only [Matrix.neg_mul, Matrix.mul_neg]; abel⟩
private lemma eq_matCauchyTransform_of_contDiff2 {r : ℝ} {f : ℂ → Mat3}
    (hcd : ∀ i j, ContDiff ℝ 2 (fun k ↦ f k i j))
    (hsupp : ∀ i j, Function.support (fun k ↦ matConjWirtinger f k i j) ⊆ Metric.closedBall 0 r)
    (htend : ∀ i j, Tendsto (fun k ↦ f k i j) (cobounded ℂ) (𝓝 0)) :
    f = matCauchyTransform (matConjWirtinger f) := by
  let F := matConjWirtinger f
  have hF_cd (i j : Fin 3) : ContDiff ℝ 1 (fun k ↦ F k i j) := by
    rw [contDiff_iff_contDiffAt]
    exact fun k ↦ (hcd i j).contDiffAt.conjWirtingerDeriv_apply (m := 1) le_rfl 1
  have hF_cs (i j : Fin 3) : HasCompactSupport (fun k ↦ F k i j) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) (hsupp i j)
  have hct_d (k : ℂ) (a b : Fin 3) :
      DifferentiableAt ℝ (fun z ↦ matCauchyTransform F z a b) k :=
    (((hF_cs a b).contDiff_cauchyTransform (hF_cd a b)).differentiable one_ne_zero) k
  have hD_dbar (k : ℂ) : matConjWirtinger (fun z ↦ f z - matCauchyTransform F z) k = 0 := by
    rw [matConjWirtinger_sub (fun a b ↦ ((hcd a b).differentiable (by simp)) k) (hct_d k),
      show matConjWirtinger (matCauchyTransform F) k = F k by
        ext i j; exact (hF_cs i j).conjWirtingerDeriv_cauchyTransform (hF_cd i j) k, sub_self]
  have hD0 := liouville_matrix_eq_zero (fun i j k ↦
    (differentiableAt_entry_iff_matConjWirtinger_eq_zero fun a b ↦ (((hcd a b).differentiable
      (by simp)) k).fun_sub (hct_d k a b)).2 (hD_dbar k) i j) fun i j ↦ by
    have hct_tend : Tendsto (fun z ↦ matCauchyTransform F z i j) (cobounded ℂ) (𝓝 0) :=
      (hF_cs i j).tendsto_cauchyTransform_cobounded
        ((hF_cd i j).continuous.integrable_of_hasCompactSupport (hF_cs i j))
    simpa only [sub_zero] using (htend i j).sub hct_tend
  ext k i j; exact sub_eq_zero.1 (mat_entry_eq (congr_fun hD0 k) i j)
/-- Moment identity `Q_t = i [J, ⟨(ψ R)_t⟩] = [J, ⟨∂̄(k^2 U)⟩]`. -/
theorem dbar_Qt_eq_comm_matMomentBracket_conjWirtinger {r : ℝ} {Qt : Mat3}
    (hψ_cd : ∀ i j, ContDiff ℝ 2 (fun k ↦ ψ k i j))
    (hψt_cd : ∀ i j, ContDiff ℝ 2 (fun k ↦ ψt k i j)) (hunit : ∀ k, IsUnit (ψ k))
    (hψ_dbar : ∀ k, matConjWirtinger ψ k = ψ k * R k)
    (hψt_dbar : ∀ k, matConjWirtinger ψt k = ψt k * R k + ψ k * Rt k)
    (hR_t : ∀ k, Rt k = (Complex.I * k ^ 2) • (laxJtilde * R k - R k * laxJtilde))
    (hR_supp : ∀ i j, Function.support (fun k ↦ R k i j) ⊆ Metric.closedBall 0 r)
    (hψ_tend : ∀ i j, Tendsto (fun k ↦ ψ k i j) (cobounded ℂ) (𝓝 ((1 : Mat3) i j)))
    (hψt_tend : ∀ i j, Tendsto (fun k ↦ ψt k i j) (cobounded ℂ) (𝓝 0))
    (hQt : Qt = Complex.I • (laxJ * matMomentBracket (fun z ↦ ψt z * R z + ψ z * Rt z) -
      matMomentBracket (fun z ↦ ψt z * R z + ψ z * Rt z) * laxJ)) :
    Qt = laxJ * matMomentBracket (matConjWirtinger (fun k ↦ k ^ 2 • dressedPotential ψ k)) -
      matMomentBracket (matConjWirtinger (fun k ↦ k ^ 2 • dressedPotential ψ k)) * laxJ := by
  let g (k : ℂ) := ψt k * (ψ k)⁻¹; let F₀ := matConjWirtinger ψt; let F₁ := matConjWirtinger g
  have hψ_inv_cd := contDiff_inv_entry_of_isUnit hψ_cd hunit
  have hg_cd := contDiff_matMul hψt_cd hψ_inv_cd
  have hU_cd : ∀ i j, ContDiff ℝ 2 (fun k ↦ dressedPotential ψ k i j) :=
    contDiff_matMul (contDiff_matMul hψ_cd fun _ _ ↦ contDiff_const) hψ_inv_cd
  have hF₁_eq (k : ℂ) : F₁ k = ψ k * Rt k * (ψ k)⁻¹ := by
    have hψ_d (i j : Fin 3) := ((hψ_cd i j).differentiable (by simp)) k
    have hψt_d (i j : Fin 3) := ((hψt_cd i j).differentiable (by simp)) k
    dsimp only [F₁, g]
    rw [matConjWirtinger_mul hψt_d (differentiableAt_inv_entry_of_isUnit hψ_d (hunit k)),
      matConjWirtinger_inv_of_isUnit hψ_d (hunit k), hψt_dbar k, hψ_dbar k]
    simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ψ k)⁻¹ (ψ k),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit k)), Matrix.one_mul]
    abel
  have hR0 {k : ℂ} (hk : k ∉ Metric.closedBall 0 r) : R k = 0 ∧ Rt k = 0 := by
    have hRk : R k = 0 := by
      ext a b; exact Function.notMem_support.1 fun hs ↦ hk (hR_supp a b hs)
    exact ⟨hRk, by rw [hR_t k, hRk]; simp⟩
  have hF₀_supp (i j : Fin 3) :
      Function.support (fun k ↦ F₀ k i j) ⊆ Metric.closedBall 0 r := fun k hk ↦ by
    by_contra hnot; obtain ⟨hRk, hRtk⟩ := hR0 hnot
    have h0 : F₀ k = 0 := by dsimp only [F₀]; rw [hψt_dbar k, hRk, hRtk]; simp
    exact hk (congrArg (· i j) h0)
  have hF₁_supp (i j : Fin 3) :
      Function.support (fun k ↦ F₁ k i j) ⊆ Metric.closedBall 0 r := fun k hk ↦ by
    by_contra hnot; obtain ⟨_, hRtk⟩ := hR0 hnot
    have h0 : F₁ k = 0 := by rw [hF₁_eq k, hRtk]; simp
    exact hk (congrArg (· i j) h0)
  have hF₀_cont (i j : Fin 3) : Continuous (fun k ↦ F₀ k i j) := by
    rw [continuous_iff_continuousAt]
    exact fun k ↦ (((hψt_cd i j).contDiffAt.conjWirtingerDeriv_apply (m := 1) le_rfl
      1).continuousAt)
  have hF₁_cont (i j : Fin 3) : Continuous (fun k ↦ F₁ k i j) := by
    rw [continuous_iff_continuousAt]
    exact fun k ↦ (((hg_cd i j).contDiffAt.conjWirtingerDeriv_apply (m := 1) le_rfl
      1).continuousAt)
  have hψinv_tend : Tendsto (fun k ↦ (ψ k)⁻¹) (cobounded ℂ) (𝓝 1) := by
    have hci := continuousAt_matrix_inv (1 : Mat3) (by
      rw [Matrix.det_one]; simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ one_ne_zero)
    have hinv1 : (1 : Mat3)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    have ht : Tendsto (fun k ↦ (ψ k)⁻¹) (cobounded ℂ) (𝓝 (1⁻¹ : Mat3)) :=
      hci.tendsto.comp (tendsto_mat_iff.1 hψ_tend)
    rwa [hinv1] at ht
  have hg_tend : ∀ i j, Tendsto (fun k ↦ g k i j) (cobounded ℂ) (𝓝 0) := tendsto_mat_zero_iff.2 <|
    by simpa [g] using (tendsto_mat_zero_iff.1 hψt_tend).mul hψinv_tend
  have hψt_ct := eq_matCauchyTransform_of_contDiff2 hψt_cd hF₀_supp hψt_tend
  have hg_ct := eq_matCauchyTransform_of_contDiff2 hg_cd hF₁_supp hg_tend
  have hk_ψt : Tendsto (fun k ↦ k • ψt k) (cobounded ℂ) (𝓝 (-matMomentBracket F₀)) := by
    have hlin : Tendsto (fun k ↦ k • (matCauchyTransform F₀ k + k⁻¹ • matMomentBracket F₀))
        (cobounded ℂ) (𝓝 0) :=
      tendsto_mat_zero_iff.1 <|
        tendsto_smul_matCauchyTransform_add_inv_smul_matMomentBracket hF₀_cont hF₀_supp
    have hψt_ct' : matCauchyTransform F₀ = ψt := hψt_ct.symm
    rw [hψt_ct'] at hlin
    have hsub : Tendsto (fun k ↦ k • (ψt k + k⁻¹ • matMomentBracket F₀) -
        matMomentBracket F₀) (cobounded ℂ) (𝓝 (-matMomentBracket F₀)) := by
      simpa only [zero_sub] using hlin.sub (tendsto_const_nhds (x := matMomentBracket F₀))
    refine tendsto_congr_cobounded hsub fun k hk ↦ ?_
    rw [smul_add, smul_smul, mul_inv_cancel₀ hk, one_smul, add_sub_cancel_right]
  have hk_g : Tendsto (fun k ↦ k • g k) (cobounded ℂ) (𝓝 (-matMomentBracket F₁)) := by
    have hlin : Tendsto (fun k ↦ k • (matCauchyTransform F₁ k + k⁻¹ • matMomentBracket F₁))
        (cobounded ℂ) (𝓝 0) :=
      tendsto_mat_zero_iff.1 <|
        tendsto_smul_matCauchyTransform_add_inv_smul_matMomentBracket hF₁_cont hF₁_supp
    have hg_ct' : matCauchyTransform F₁ = g := hg_ct.symm
    rw [hg_ct'] at hlin
    have hsub : Tendsto (fun k ↦ k • (g k + k⁻¹ • matMomentBracket F₁) -
        matMomentBracket F₁) (cobounded ℂ) (𝓝 (-matMomentBracket F₁)) := by
      simpa only [zero_sub] using hlin.sub (tendsto_const_nhds (x := matMomentBracket F₁))
    refine tendsto_congr_cobounded hsub fun k hk ↦ ?_
    rw [smul_add, smul_smul, mul_inv_cancel₀ hk, one_smul, add_sub_cancel_right]
  have hM_eq : matMomentBracket F₁ = matMomentBracket F₀ := by
    have hk_g2 : Tendsto (fun k ↦ k • g k) (cobounded ℂ) (𝓝 (-matMomentBracket F₀)) := by
      simpa [g, Matrix.smul_mul] using hk_ψt.mul hψinv_tend
    exact neg_inj.mp (tendsto_nhds_unique hk_g hk_g2)
  have hU_dbar : matConjWirtinger (fun k ↦ k ^ 2 • dressedPotential ψ k) =
      fun k ↦ Complex.I • F₁ k := by
    ext k i j
    have hd (a b : Fin 3) := ((hU_cd a b).differentiable (by simp)) k
    have hψ_d (a b : Fin 3) := ((hψ_cd a b).differentiable (by simp)) k
    have hψJ_d :=
      differentiableAt_matMul (B := fun _ ↦ laxJtilde) hψ_d fun _ _ ↦ differentiableAt_const _
    have hinv_d := differentiableAt_inv_entry_of_isUnit hψ_d (hunit k)
    have hU0 : matConjWirtinger (dressedPotential ψ) k =
        ψ k * (R k * laxJtilde - laxJtilde * R k) * (ψ k)⁻¹ := by
      rw [show dressedPotential ψ = fun z ↦ ψ z * laxJtilde * (ψ z)⁻¹ from rfl,
        matConjWirtinger_mul hψJ_d hinv_d, matConjWirtinger_mul_const laxJtilde hψ_d,
        matConjWirtinger_inv_of_isUnit hψ_d (hunit k), hψ_dbar k]
      simp only [Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      rw [← Matrix.mul_assoc (ψ k)⁻¹ (ψ k),
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit k)), Matrix.one_mul]
      abel
    have hsm := matConjWirtinger_smul_of_differentiableAt (c := fun z : ℂ ↦ z ^ 2)
      (by fun_prop) hd
    refine mat_entry_eq ?_ i j
    rw [hsm, hU0, hF₁_eq k, hR_t k]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← mul_assoc Complex.I Complex.I (k ^ 2), Complex.I_mul_I, neg_one_mul, neg_smul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]; abel
  have hF₀_eq : F₀ = fun z ↦ ψt z * R z + ψ z * Rt z := funext hψt_dbar
  rw [hU_dbar, matMomentBracket_const_smul, hM_eq, hF₀_eq, hQt]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
/-- Asymptotic coefficient extraction from the spatial Lax ODE `U_x = i k [J, U] + [Q, U]`. -/
theorem hierarchy_coeffs_of_asymptotic_ode (hode : ∀ k, Ux k = (Complex.I * k) • (laxJ * U k - U
    k * laxJ) + (Q * U k - U k * Q)) (hU_asymp : ∀ i j, Tendsto (fun k ↦ (k ^ 3 • (U k -
    (laxJtilde + k⁻¹ • u₁ + (k ^ 2)⁻¹ • u₂ + (k ^ 3)⁻¹ • u₃))) i j) (cobounded ℂ) (𝓝 0))
    (hUx_asymp : ∀ i j, Tendsto (fun k ↦ (k ^ 2 • (Ux k - (k⁻¹ • u₁x + (k ^ 2)⁻¹ • u₂x))) i j)
    (cobounded ℂ) (𝓝 0)) : Complex.I • (laxJ * u₁ - u₁ * laxJ) = laxJtilde * Q - Q * laxJtilde ∧
    u₁x = Complex.I • (laxJ * u₂ - u₂ * laxJ) + (Q * u₁ - u₁ * Q) ∧ u₂x = Complex.I • (laxJ * u₃
    - u₃ * laxJ) + (Q * u₂ - u₂ * Q) := by
  let U₁ (k : ℂ) := k • (U k - laxJtilde)
  obtain ⟨hU1, hU2, hU3⟩ := asymp2_unpack (f := U₁) (A := u₁) (B := u₂) (C := u₃) fun i j ↦ by
    refine tendsto_congr_cobounded (hU_asymp i j) fun k hk ↦ ?_; dsimp only [U₁]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hk]; ring
  obtain ⟨hUx0, hUx1, hUx2⟩ := asymp2_unpack (f := Ux) (A := 0) (B := u₁x) (C := u₂x)
    (by simpa only [zero_add] using hUx_asymp)
  have hU0 := tendsto_of_smul_sub_tendsto hU1; let U₂ (k : ℂ) := k • (U₁ k - u₁)
  let U₃ (k : ℂ) := k ^ 2 • (U₁ k - u₁ - k⁻¹ • u₂); let Ux₁ (k : ℂ) := k • (Ux k - 0)
  let Ux₂ (k : ℂ) := k ^ 2 • (Ux k - 0 - k⁻¹ • u₁x)
  have limR {A B : ℂ → Mat3} {a b : Mat3} (hA : Tendsto A (cobounded ℂ) (𝓝 a))
      (hB : Tendsto B (cobounded ℂ) (𝓝 b)) : Tendsto
        (fun k ↦ Complex.I • (laxJ * A k - A k * laxJ) + (Q * B k - B k * Q))
        (cobounded ℂ) (𝓝 (Complex.I • (laxJ * a - a * laxJ) + (Q * b - b * Q))) :=
    ((tendsto_comm laxJ hA).const_smul Complex.I).add (tendsto_comm Q hB)
  have heq0 (k : ℂ) : Ux k = Complex.I • (laxJ * U₁ k - U₁ k * laxJ) + (Q * U k - U k * Q) := by
    rw [hode k]; dsimp only [U₁]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub, smul_smul, laxJ_mul_laxJtilde]; abel
  have hc8a_raw := tendsto_nhds_unique hUx0
    (tendsto_congr_cobounded (limR hU1 hU0) fun k _ ↦ (heq0 k).symm)
  have hc8a : Complex.I • (laxJ * u₁ - u₁ * laxJ) = laxJtilde * Q - Q * laxJtilde := by
    rw [← sub_eq_zero]; convert hc8a_raw.symm using 1; abel
  have heq1 (k : ℂ) :
      Ux₁ k = Complex.I • (laxJ * U₂ k - U₂ k * laxJ) + (Q * U₁ k - U₁ k * Q) := by
    ext i j; have h0 := mat_entry_eq (sub_eq_zero.2 (heq0 k)) i j
    have ha := mat_entry_eq (sub_eq_zero.2 hc8a) i j; dsimp only [Ux₁, U₂, U₁] at h0 ⊢
    simp only [sub_zero, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.zero_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      at h0 ha ⊢
    linear_combination k * h0 + k * ha
  have hc8b := tendsto_nhds_unique hUx1
    (tendsto_congr_cobounded (limR hU2 hU1) fun k _ ↦ (heq1 k).symm)
  have hc8c : u₂x = Complex.I • (laxJ * u₃ - u₃ * laxJ) + (Q * u₂ - u₂ * Q) :=
    tendsto_nhds_unique hUx2 <| tendsto_congr_cobounded (limR hU3 hU2) fun k hk ↦ by
      ext i j; have h1 := mat_entry_eq (sub_eq_zero.2 (heq1 k)) i j
      have hb := mat_entry_eq (sub_eq_zero.2 hc8b) i j; dsimp only [Ux₂, Ux₁, U₃, U₂] at h1 ⊢
      simp only [sub_zero, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.zero_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        at h1 hb ⊢
      field_simp [hk] at h1 ⊢; linear_combination -h1 + hb
  exact ⟨hc8a, hc8b, hc8c⟩
private lemma semiOffPart_and_cornerPart_eq_of_I_smul_comm_eq {M N : Mat3} (h : Complex.I •
    (laxJ * M - M * laxJ) = Complex.I • (laxJ * N - N * laxJ)) : semiOffPart M = semiOffPart N ∧
    cornerPart M = cornerPart N :=
  ⟨(semiOffPart_eq_of_eq_I_smul_comm rfl).trans (semiOffPart_eq_of_eq_I_smul_comm h).symm,
    (cornerPart_eq_of_eq_I_smul_comm rfl).trans (cornerPart_eq_of_eq_I_smul_comm h).symm⟩
/-- First hierarchy coefficient: `i [J, u₁] = [J̃, Q]` and `u₁^{(d)} = 0` give `u₁`. -/
theorem hierarchy_u1_eq_of_c8a_diagZero (hc8a : Complex.I • (laxJ * u₁ - u₁ * laxJ) = laxJtilde
    * Q - Q * laxJtilde) (hdiag : diagPart u₁ = 0) : u₁ = hierarchyU1 Q := by
  obtain ⟨hsemi, hcorner⟩ := semiOffPart_and_cornerPart_eq_of_I_smul_comm_eq
    (hc8a.trans (I_smul_comm_laxJ_hierarchyU1 Q).symm)
  rw [← diagPart_add_semiOffPart_add_cornerPart u₁, hdiag, ← diagPart_hierarchyU1 Q, hsemi,
    hcorner, diagPart_add_semiOffPart_add_cornerPart]
/-- Identification of `u₂^{(s)}` and `u₂^{(o)}` from `u_{1,x} = i [J, u₂] + [Q, u₁]`. -/
theorem hierarchy_u2_offDiag_eq_of_c8b (hdiagQ : diagPart Q = 0) (hu1 : u₁ = hierarchyU1 Q)
    (hu1x : u₁x = hierarchyU1 Qx) (hc8b : u₁x = Complex.I • (laxJ * u₂ - u₂ * laxJ) + (Q * u₁ -
    u₁ * Q)) : semiOffPart u₂ = semiOffPart (hierarchyU2 u w Q Qx) ∧ cornerPart u₂ = cornerPart
    (hierarchyU2 u w Q Qx) := by
  have h2 := hierarchyU1_eq_I_smul_comm_laxJ_hierarchyU2_add_comm hdiagQ u w Qx
  rw [← hu1, ← hu1x] at h2
  exact semiOffPart_and_cornerPart_eq_of_I_smul_comm_eq (add_right_cancel (hc8b.symm.trans h2))
/-- Dressing derivation of `u₂^{(d)} = 3 u w J̃` from `U = ψ J̃ ψ⁻¹` and `Q = -i [J, ψ₁]`. -/
theorem diagPart_hierarchyU2_of_dressing (hunit : ∀ k, IsUnit (ψ k)) (hψ_asymp : ∀ i j, Tendsto
    (fun k ↦ (k ^ 2 • (ψ k - (1 + k⁻¹ • ψ₁ + (k ^ 2)⁻¹ • ψ₂))) i j) (cobounded ℂ) (𝓝 0))
    (hU_asymp : ∀ i j, Tendsto (fun k ↦ (k ^ 2 • (dressedPotential ψ k - (laxJtilde + k⁻¹ • u₁ +
    (k ^ 2)⁻¹ • u₂))) i j) (cobounded ℂ) (𝓝 0)) (hQ : potentialMatrix u v w = -Complex.I • (laxJ
    * ψ₁ - ψ₁ * laxJ)) : diagPart u₂ = (3 * u * w) • laxJtilde := by
  obtain ⟨hψ0, hp1, hp2⟩ := asymp2_unpack hψ_asymp; obtain ⟨_, hq1, hq2⟩ := asymp2_unpack hU_asymp
  have hid (k : ℂ) : dressedPotential ψ k * ψ k - ψ k * laxJtilde = 0 := sub_eq_zero.2 (by
    rw [dressedPotential_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit k)), Matrix.mul_one])
  have hu1_rel : u₁ * 1 + (laxJtilde * ψ₁ - ψ₁ * laxJtilde) = 0 :=
    tendsto_nhds_unique ((hq1.mul hψ0).add (tendsto_comm laxJtilde hp1)) <|
      tendsto_congr_cobounded tendsto_const_nhds fun k _ ↦ by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← smul_add]
        rw [show dressedPotential ψ k * ψ k - laxJtilde * ψ k +
            (laxJtilde * ψ k - laxJtilde - (ψ k * laxJtilde - laxJtilde)) =
          dressedPotential ψ k * ψ k - ψ k * laxJtilde by abel, hid k, smul_zero]
  have hu2_rel : u₂ * 1 + (laxJtilde * ψ₂ - ψ₂ * laxJtilde) + u₁ * ψ₁ = 0 :=
    tendsto_nhds_unique (((hq2.mul hψ0).add (tendsto_comm laxJtilde hp2)).add
      ((tendsto_const_nhds (x := u₁)).mul hp1)) <|
      tendsto_congr_cobounded tendsto_const_nhds fun k hk ↦ by
        ext i j; have hid_ij := mat_entry_eq (hid k) i j; have hu1_ij := mat_entry_eq hu1_rel i j
        simp only [Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_apply, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hid_ij hu1_ij ⊢
        field_simp [hk]; linear_combination -k ^ 2 * hid_ij + k * hu1_ij
  rw [Matrix.mul_one] at hu1_rel hu2_rel
  have hu1_eq : u₁ = ψ₁ * laxJtilde - laxJtilde * ψ₁ := by rw [← sub_eq_zero, ← hu1_rel]; abel
  have hu2_eq : u₂ = ψ₂ * laxJtilde - laxJtilde * ψ₂ + laxJtilde * ψ₁ ^ 2 -
      ψ₁ * laxJtilde * ψ₁ := by
    rw [← sub_eq_zero, ← hu2_rel, hu1_eq]; simp only [Matrix.sub_mul, Matrix.mul_assoc, sq]; abel
  have hsemi := semiOffPart_eq_of_eq_I_smul_comm (P := ψ₁) (Q := -potentialMatrix u v w)
    (by rw [hQ, neg_smul, neg_neg])
  rw [hu2_eq, ← diagPart_add_semiOffPart_add_cornerPart ψ₁, hsemi]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, fin3_mul_apply] <;> ring_nf <;>
    simp [Complex.I_sq]
/-- Differential identity `(Q u₂ - u₂ Q)^{(d)} = 3 (u_x w + u w_x) J̃` for `u₂`. -/
theorem diagPart_comm_potentialMatrix_hierarchyU2 (hQ : Q = potentialMatrix u v w) (hsemi :
    semiOffPart u₂ = semiOffPart (hierarchyU2 u w Q (potentialMatrix ux vx wx))) (hcorner :
    cornerPart u₂ = cornerPart (hierarchyU2 u w Q (potentialMatrix ux vx wx))) : diagPart (Q *
    u₂ - u₂ * Q) = (3 * (ux * w + u * wx)) • laxJtilde := by
  rw [(diagPart_add_semiOffPart_add_cornerPart u₂).symm, hsemi, hcorner, hQ]
  simp only [hierarchyU2_def, hierarchyU1_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [fin3_mul_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring
/-- Hierarchy evolution: `Q_t = -[J, u₃]` and `u_{2,x} = i [J, u₃] + [Q, u₂]` give `Q_t`. -/
theorem hierarchy_Qt_eq {Qt : Mat3} (hc7 : Qt = -(laxJ * u₃ - u₃ * laxJ)) (hc8c : u₂x =
    Complex.I • (laxJ * u₃ - u₃ * laxJ) + (Q * u₂ - u₂ * Q)) : Qt = Complex.I • (u₂x - (Q * u₂ -
    u₂ * Q)) := by
  rw [hc7, hc8c]; simp only [add_sub_cancel_right, smul_smul, Complex.I_mul_I, neg_one_smul]
end LaxAndHierarchy
end Papers.arxiv_1406_6749
end
