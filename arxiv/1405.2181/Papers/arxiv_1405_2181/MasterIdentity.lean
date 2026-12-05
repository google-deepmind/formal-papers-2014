module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Ryszard Deszcz, Marian
   Hotloś, Jan Jełowicki, Haradhan Kundu, "On pseudosymmetric manifolds", arXiv:1405.2181v1,
   https://arxiv.org/abs/1405.2181, DOI: https://doi.org/10.5486/PMD.2015.7057. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_2181.Defs

import PaperLib.Geometry.GeometricFlowsMinMax.CovFormLaplacian
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Master Curvature-Action Identity for Weak Symmetry (`arXiv:1405.2181v1`)

Formalizes the algebraic `(0, k + 2)` tensor packaging, Kulkarni–Nomizu annihilation
`Q(D, D ∧ D) = 0`, the associated `(0, 2)` tensor `assocJ` (`J = π ⊗ π - ∇π`), the torsion-free
exterior derivative bridge, and the master curvature-action identity (`main.tex` lines 442–461).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function LinearMap Manifold
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply wedgeEndo wedgeEndoBilin
  wedgeEndo_apply wedgeEndoBilin_apply)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. `(0, k + 2)` Multilinear Tensor Packaging and Kulkarni–Nomizu Annihilation -/

section AlgebraicTensors

theorem fin_append_eval {V : Type*} {k : ℕ} (w : Fin k → V) (X Y : V) :
    (fun j : Fin k ↦ Fin.append w ![X, Y] (Fin.castAdd 2 j)) = w ∧
      Fin.append w ![X, Y] (Fin.natAdd k 0) = X ∧
      Fin.append w ![X, Y] (Fin.natAdd k 1) = Y := by
  refine ⟨funext fun j ↦ Fin.append_left w ![X, Y] j, ?_, ?_⟩
  · simp
  · simp

private theorem fin_castAdd_ne_natAdd {k : ℕ} (j : Fin k) (r : Fin 2) :
    Fin.castAdd 2 j ≠ Fin.natAdd k r := fun e ↦ by
  have h := congrArg Fin.val e
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h
  omega

private theorem fin_natAdd_01_ne (k : ℕ) : Fin.natAdd k (0 : Fin 2) ≠ Fin.natAdd k (1 : Fin 2) :=
  fun e ↦ by
    have h := congrArg Fin.val e
    simp only [Fin.val_natAdd] at h
    omega

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private def uncurryBilinML {k : ℕ}
    (F : V →ₗ[ℝ] V →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k + 2) ↦ V) ℝ where
  toFun u := F (u (Fin.natAdd k 0)) (u (Fin.natAdd k 1)) (fun j ↦ u (Fin.castAdd 2 j))
  map_update_add' u i x y := by
    refine Fin.addCases (m := k) (n := 2) (fun j₀ ↦ ?_) (fun r ↦ ?_) i
    · have hcast (z : V) : (fun j ↦ Function.update u (Fin.castAdd 2 j₀) z (Fin.castAdd 2 j)) =
          Function.update (fun j ↦ u (Fin.castAdd 2 j)) j₀ z := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp
        · have hj' : Fin.castAdd 2 j ≠ Fin.castAdd 2 j₀ :=
            fun h ↦ hj (Fin.castAdd_injective (m := k) 2 h)
          simp [hj, hj']
      simp only [Function.update_of_ne (fin_castAdd_ne_natAdd j₀ 0).symm,
        Function.update_of_ne (fin_castAdd_ne_natAdd j₀ 1).symm, hcast]
      exact (F _ _).map_update_add _ j₀ x y
    · have hcast (r' : Fin 2) (z : V) :
          (fun j ↦ Function.update u (Fin.natAdd k r') z (Fin.castAdd 2 j)) =
            fun j ↦ u (Fin.castAdd 2 j) :=
        funext fun j ↦ Function.update_of_ne (fin_castAdd_ne_natAdd j r') z u
      fin_cases r
      · simp only [Fin.zero_eta, Function.update_self,
          Function.update_of_ne (fin_natAdd_01_ne k).symm, hcast 0, map_add,
          LinearMap.add_apply, _root_.add_apply]
      · simp only [Fin.mk_one, Function.update_self,
          Function.update_of_ne (fin_natAdd_01_ne k), hcast 1, map_add, _root_.add_apply]
  map_update_smul' u i c x := by
    refine Fin.addCases (m := k) (n := 2) (fun j₀ ↦ ?_) (fun r ↦ ?_) i
    · have hcast (z : V) : (fun j ↦ Function.update u (Fin.castAdd 2 j₀) z (Fin.castAdd 2 j)) =
          Function.update (fun j ↦ u (Fin.castAdd 2 j)) j₀ z := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp
        · have hj' : Fin.castAdd 2 j ≠ Fin.castAdd 2 j₀ :=
            fun h ↦ hj (Fin.castAdd_injective (m := k) 2 h)
          simp [hj, hj']
      simp only [Function.update_of_ne (fin_castAdd_ne_natAdd j₀ 0).symm,
        Function.update_of_ne (fin_castAdd_ne_natAdd j₀ 1).symm, hcast]
      exact (F _ _).map_update_smul _ j₀ c x
    · have hcast (r' : Fin 2) (z : V) :
          (fun j ↦ Function.update u (Fin.natAdd k r') z (Fin.castAdd 2 j)) =
            fun j ↦ u (Fin.castAdd 2 j) :=
        funext fun j ↦ Function.update_of_ne (fin_castAdd_ne_natAdd j r') z u
      fin_cases r
      · simp only [Fin.zero_eta, Function.update_self,
          Function.update_of_ne (fin_natAdd_01_ne k).symm, hcast 0, map_smul,
          LinearMap.smul_apply, _root_.smul_apply, RingHom.id_apply]
      · simp only [Fin.mk_one, Function.update_self,
          Function.update_of_ne (fin_natAdd_01_ne k), hcast 1, map_smul, _root_.smul_apply,
          RingHom.id_apply]

/-- Bundled `(0, k + 2)` multilinear tensor `(B · T)(w_0, ..., w_{k-1}, X, Y)` induced by the
derivation action of a `(1, 3)` tensor `B` on a `(0, k)` multilinear tensor `T`. -/
def curvatureActTensor {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k + 2) ↦ V) ℝ :=
  uncurryBilinML <|
    LinearMap.mk₂ ℝ (fun X Y ↦ curvatureActML B T X Y)
      (fun X₁ X₂ Y ↦ by
        rw [curvatureActML_def, curvatureActML_def, curvatureActML_def, map_add,
          LinearMap.add_apply, endoActML_add_left])
      (fun c X Y ↦ by
        rw [curvatureActML_def, curvatureActML_def, map_smul, LinearMap.smul_apply,
          endoActML_smul_left])
      (fun X Y₁ Y₂ ↦ by
        rw [curvatureActML_def, curvatureActML_def, curvatureActML_def, map_add,
          endoActML_add_left])
      (fun c X Y ↦ by
        rw [curvatureActML_def, curvatureActML_def, map_smul, endoActML_smul_left])

@[simp]
theorem curvatureActTensor_apply {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (u : Fin (k + 2) → V) :
    curvatureActTensor B T u =
      curvatureActML B T (u (Fin.natAdd k 0)) (u (Fin.natAdd k 1))
        (fun j ↦ u (Fin.castAdd 2 j)) := by rfl

/-- Bundled `(0, k + 2)` Tachibana multilinear tensor `Q(A, T)(w_0, ..., w_{k-1}, X, Y)`. -/
def tachibanaTensor {k : ℕ} (A : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k + 2) ↦ V) ℝ :=
  curvatureActTensor A.wedgeEndoBilin T

theorem tachibanaTensor_def {k : ℕ} (A : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    tachibanaTensor A T = curvatureActTensor A.wedgeEndoBilin T := by rfl

@[simp]
theorem tachibanaTensor_apply {k : ℕ} (A : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (u : Fin (k + 2) → V) :
    tachibanaTensor A T u =
      tachibanaML A T (u (Fin.natAdd k 0)) (u (Fin.natAdd k 1))
        (fun j ↦ u (Fin.castAdd 2 j)) := by
  rw [tachibanaTensor_def, curvatureActTensor_apply, curvatureActML_def, tachibanaML_def,
    wedgeEndoBilin_apply]

/-- Tensor product `(ω ⊗ T)(w_0, ..., w_{k-1}, X, Y) = ω(X, Y) * T(w_0, ..., w_{k-1})` of a
continuous alternating `2`-form `ω` and a `(0, k)` multilinear tensor `T`, packaged as a
`(0, k + 2)` multilinear map. -/
def twoFormTensorProd [TopologicalSpace V] {k : ℕ}
    (ω₀ : ContinuousAlternatingMap ℝ V ℝ (Fin 2))
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k + 2) ↦ V) ℝ :=
  uncurryBilinML <|
    LinearMap.mk₂ ℝ (fun X Y ↦ ω₀ ![X, Y] • T)
      (fun X₁ X₂ Y ↦ by
        have h := ω₀.map_update_add ![X₁, Y] 0 X₁ X₂
        have hu (z : V) : Function.update ![X₁, Y] 0 z = ![z, Y] := by ext i; fin_cases i <;> rfl
        rw [hu, hu, hu] at h
        rw [h, add_smul])
      (fun c X Y ↦ by
        have h := ω₀.map_update_smul ![X, Y] 0 c X
        have hu (z : V) : Function.update ![X, Y] 0 z = ![z, Y] := by ext i; fin_cases i <;> rfl
        rw [hu, hu] at h
        rw [h, smul_eq_mul, mul_smul])
      (fun X Y₁ Y₂ ↦ by
        have h := ω₀.map_update_add ![X, Y₁] 1 Y₁ Y₂
        have hu (z : V) : Function.update ![X, Y₁] 1 z = ![X, z] := by ext i; fin_cases i <;> rfl
        rw [hu, hu, hu] at h
        rw [h, add_smul])
      (fun c X Y ↦ by
        have h := ω₀.map_update_smul ![X, Y] 1 c Y
        have hu (z : V) : Function.update ![X, Y] 1 z = ![X, z] := by ext i; fin_cases i <;> rfl
        rw [hu, hu] at h
        rw [h, smul_eq_mul, mul_smul])

@[simp]
theorem twoFormTensorProd_apply [TopologicalSpace V] {k : ℕ}
    (ω₀ : ContinuousAlternatingMap ℝ V ℝ (Fin 2))
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (u : Fin (k + 2) → V) :
    twoFormTensorProd ω₀ T u =
      ω₀ ![u (Fin.natAdd k 0), u (Fin.natAdd k 1)] * T (fun j ↦ u (Fin.castAdd 2 j)) := by
  change (ω₀ _ • T) _ = _
  rw [_root_.smul_apply, smul_eq_mul]

@[simp]
theorem twoFormTensorProd_zero_left [TopologicalSpace V] {k : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    twoFormTensorProd (0 : ContinuousAlternatingMap ℝ V ℝ (Fin 2)) T = 0 := by
  ext u; simp

@[simp]
theorem twoFormTensorProd_smul_left [TopologicalSpace V] {k : ℕ} (c : ℝ)
    (ω₀ : ContinuousAlternatingMap ℝ V ℝ (Fin 2))
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    twoFormTensorProd (c • ω₀) T = c • twoFormTensorProd ω₀ T := by
  ext u; simp [mul_assoc]

/-- Annihilation of the Kulkarni–Nomizu square `D ∧ D` of any symmetric bilinear form `D`
under its own Tachibana derivation `Q(D, D ∧ D) = 0`. -/
theorem tachibanaML_kulkarniNomizu_self {D : BilinForm ℝ V} (hD : D.IsSymm) (X Y : V) :
    tachibanaML D (quadToML (kulkarniNomizu D D)) X Y = 0 := by
  ext w
  rw [tachibanaML_apply, _root_.zero_apply, Fin.sum_univ_four]
  have hs (i : Fin 4) (z : V) : Function.update w i z i = z := Function.update_self i z w
  have hn (i j : Fin 4) (h : i ≠ j) (z : V) : Function.update w j z i = w i :=
    Function.update_of_ne h z w
  simp only [quadToML_apply, hs,
    hn 0 1 (by decide), hn 0 2 (by decide), hn 0 3 (by decide),
    hn 1 0 (by decide), hn 1 2 (by decide), hn 1 3 (by decide),
    hn 2 0 (by decide), hn 2 1 (by decide), hn 2 3 (by decide),
    hn 3 0 (by decide), hn 3 1 (by decide), hn 3 2 (by decide),
    kulkarniNomizu_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hD.eq (w 0) X, hD.eq (w 1) X, hD.eq (w 0) Y, hD.eq (w 1) Y]
  ring

end AlgebraicTensors

/-! ### 2. Associated `(0, 2)` Tensor `assocJ` and Torsion-Free Exterior Derivative Bridge -/

section AssocJAndExterior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Associated `(0, 2)` tensor `J = π ⊗ π - ∇π` of a smooth `1`-form `piForm` with respect to
a covariant derivative `cov` on `TM`. -/
def assocJ (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (piForm : SmoothForm I M ℝ 1) (x : M) : BilinForm ℝ (TangentSpace I x) :=
  (oneFormToCovForm piForm x).toLinearMap.smulRight
    (oneFormToCovForm piForm x).toLinearMap -
    (covFormConnOfCov I M cov 0 (oneFormToCovForm piForm) x).toBilinForm

theorem assocJ_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (piForm : SmoothForm I M ℝ 1) (x : M) :
    assocJ cov piForm x =
      (oneFormToCovForm piForm x).toLinearMap.smulRight
        (oneFormToCovForm piForm x).toLinearMap -
        (covFormConnOfCov I M cov 0 (oneFormToCovForm piForm) x).toBilinForm := by rfl

@[simp]
theorem assocJ_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (piForm : SmoothForm I M ℝ 1) (x : M) (u v : TangentSpace I x) :
    assocJ cov piForm x u v =
      evalOneForm piForm x u * evalOneForm piForm x v -
        covDeriv0k cov 0 (oneFormToCovForm piForm) x u ![v] := by
  rw [assocJ_def, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.toBilinForm_apply, oneFormToCovForm_apply, oneFormToCovForm_apply,
    evalOneForm_def, evalOneForm_def, covDeriv0k_def, evalCov_zero, Matrix.cons_val_zero]

@[simp]
theorem assocJ_zero (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    assocJ cov (0 : SmoothForm I M ℝ 1) x = 0 := by
  ext u v
  rw [assocJ_apply, evalOneForm_zero, zero_mul, LinearMap.zero_apply, LinearMap.zero_apply,
    covDeriv0k_def, evalCov_zero]
  have hz0 : oneFormToCovForm (I := I) (0 : SmoothForm I M ℝ 1) = 0 := by
    funext y; ext w; rw [oneFormToCovForm_apply]; rfl
  have hz := (covFormConnOfCov I M cov 0).isCovariantDerivativeOnUniv.zero (x := x) (by simp)
  rw [hz0, hz]
  simp

/-- For a torsion-free connection `cov`, the antisymmetrized covariant derivative of any smooth
`1`-form `α` equals its exterior derivative: `(∇_u α)(v) - (∇_v α)(u) = dα(u, v)`. -/
theorem covDeriv0k_oneForm_sub_swap_eq_mextDeriv
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htors : cov.torsion = 0) (α : SmoothForm I M ℝ 1) (x : M)
    (u v : TangentSpace I x) :
    covDeriv0k cov 0 (oneFormToCovForm α) x u ![v] -
      covDeriv0k cov 0 (oneFormToCovForm α) x v ![u] =
      mextDeriv α.1 x ![u, v] := by
  let U : Π y : M, TangentSpace I y := extend E u
  let V : Π y : M, TangentSpace I y := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hUx : U x = u := by simp [U]
  have hVx : V x = v := by simp [V]
  have hα : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E 0))
      (covFormSection I M 0 (oneFormToCovForm α)) x :=
    (((smoothCovForm_def 0 _).mp (smoothCovForm_oneFormToCovForm α)) x).mdifferentiableAt (by simp)
  have h1 := covFormConnOfCov_zero_apply I M cov hα hV u
  have h2 := covFormConnOfCov_zero_apply I M cov hα hU v
  rw [hVx] at h1
  rw [hUx] at h2
  have ht0 := congr_arg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x ↦
    L (U x) (V x)) (congr_fun htors x)
  simp only [Pi.zero_apply, _root_.zero_apply, cov.torsion_apply hU hV] at ht0
  have ht : cov V x u - cov U x v = mlieBracket I U V x := by
    rw [← hUx, ← hVx]; exact sub_eq_zero.mp ht0
  have hd := SmoothForm.mextDeriv_apply_one (φ := α) hU hV
  rw [hUx, hVx] at hd
  have hfunV : (fun y ↦ oneFormToCovForm α y (V y)) = fun y ↦ α.1 y ![V y] :=
    funext fun y ↦ oneFormToCovForm_apply α y (V y)
  have hfunU : (fun y ↦ oneFormToCovForm α y (U y)) = fun y ↦ α.1 y ![U y] :=
    funext fun y ↦ oneFormToCovForm_apply α y (U y)
  rw [covDeriv0k_def, covDeriv0k_def, evalCov_zero, evalCov_zero, Matrix.cons_val_zero,
    Matrix.cons_val_zero, h1, h2, hfunV, hfunU, hd, ← ht,
    ← oneFormToCovForm_apply α x (cov V x u - cov U x v), map_sub]
  ring

/-- Antisymmetric part of `assocJ` under a torsion-free connection:
`J(u, v) - J(v, u) = -dα(u, v)`. -/
theorem assocJ_sub_swap_eq_neg_mextDeriv
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htors : cov.torsion = 0) (α : SmoothForm I M ℝ 1) (x : M)
    (u v : TangentSpace I x) :
    assocJ cov α x u v - assocJ cov α x v u = -mextDeriv α.1 x ![u, v] := by
  rw [assocJ_apply, assocJ_apply, ← covDeriv0k_oneForm_sub_swap_eq_mextDeriv cov htors α x u v]
  ring

/-- Under a torsion-free connection `cov`, a smooth `1`-form `α` is closed if and only if its
associated `(0, 2)` tensor `assocJ cov α x = α ⊗ α - ∇α` is symmetric at every point `x`. -/
theorem isClosed_iff_forall_isSymm_assocJ
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htors : cov.torsion = 0) (α : SmoothForm I M ℝ 1) :
    α.IsClosed ↔ ∀ x : M, (assocJ cov α x).IsSymm := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  refine ⟨fun h x ↦ ⟨fun u v ↦ ?_⟩, fun h x ↦ ?_⟩
  · have hsub := assocJ_sub_swap_eq_neg_mextDeriv cov htors α x u v
    rw [h x] at hsub
    simpa [sub_eq_zero] using hsub
  · ext w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    have hsub := assocJ_sub_swap_eq_neg_mextDeriv cov htors α x (w 0) (w 1)
    rw [(h x).eq (w 0) (w 1), sub_self] at hsub
    rw [hw]
    simpa using neg_eq_zero.mp hsub.symm

/-- Closedness of `φ` when `φ ⊗ φ - ∇φ = 0` everywhere under a torsion-free connection. -/
theorem isClosed_of_assocJ_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htors : cov.torsion = 0) {φ : SmoothForm I M ℝ 1}
    (hJ : ∀ x : M, assocJ cov φ x = 0) : φ.IsClosed :=
  (isClosed_iff_forall_isSymm_assocJ cov htors φ).mpr fun x ↦ by
    rw [hJ x]; exact ⟨fun _ _ ↦ rfl⟩

/-- Closedness of `φ` when `φ ⊗ φ - ∇φ` is everywhere proportional to a nondegenerate metric `g`
under its Levi-Civita connection `cov`. -/
theorem isClosed_of_assocJ_eq_smul_metric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : g.IsLeviCivitaConnection cov) {φ : SmoothForm I M ℝ 1} (L : M → ℝ)
    (hJ : ∀ x : M, assocJ cov φ x = L x • (g x).toBilinForm) : φ.IsClosed :=
  (isClosed_iff_forall_isSymm_assocJ cov hcov.torsion φ).mpr fun x ↦ by
    rw [hJ x]; exact ⟨fun u v ↦ by simp [g.apply_comm x u v]⟩

/-- Symmetry of the paper's `(0, 2)` Ricci tensor `paperRicci cov x` for a Levi-Civita
connection `cov` of a nondegenerate metric `g`. -/
theorem isSymm_paperRicci [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) (x : M) :
    (paperRicci cov x).IsSymm :=
  ⟨fun u v ↦ by simp only [paperRicci_apply, hcov.ricciTensor_comm x u v]⟩

/-- Closedness of `φ` when `φ ⊗ φ - ∇φ` is everywhere proportional to the Ricci tensor `S`
under a Levi-Civita connection `cov`. -/
theorem isClosed_of_assocJ_eq_smul_ricci [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsLeviCivitaConnection cov) {φ : SmoothForm I M ℝ 1} (L : M → ℝ)
    (hJ : ∀ x : M, assocJ cov φ x = L x • paperRicci cov x) : φ.IsClosed :=
  (isClosed_iff_forall_isSymm_assocJ cov hcov.torsion φ).mpr fun x ↦ by
    rw [hJ x]; exact ⟨fun u v ↦ by simp [(isSymm_paperRicci g cov hcov x).eq u v]⟩

end AssocJAndExterior

/-! ### 3. Master Curvature-Action Identity on Open Sets and Globally -/

section MasterIdentity

private theorem double_sum_update_symm {V : Type*} {p : ℕ} (μ : V → ℝ)
    (f : (Fin (p + 1) → V) → ℝ) (w : Fin (p + 1) → V) (X Y : V) :
    (∑ s : Fin (p + 1), ∑ t : Fin (p + 1),
        μ (w s) * (μ (Function.update w s Y t) *
          f (Function.update (Function.update w s Y) t X))) -
      (∑ s : Fin (p + 1), ∑ t : Fin (p + 1),
        μ (w s) * (μ (Function.update w s X t) *
          f (Function.update (Function.update w s X) t Y))) =
      ∑ s : Fin (p + 1),
        (μ (w s) * μ Y * f (Function.update w s X) -
          μ (w s) * μ X * f (Function.update w s Y)) := by
  classical
  have hsplit (A B : V) :
      (∑ s : Fin (p + 1), ∑ t : Fin (p + 1),
          μ (w s) * (μ (Function.update w s A t) *
            f (Function.update (Function.update w s A) t B))) =
        (∑ s : Fin (p + 1), μ (w s) * μ A * f (Function.update w s B)) +
          ∑ s : Fin (p + 1), ∑ t ∈ Finset.univ.erase s,
            μ (w s) * μ (w t) * f (Function.update (Function.update w s A) t B) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    congr 1
    · rw [Function.update_self, Function.update_idem]; ring
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]; ring
  rw [hsplit Y X, hsplit X Y]
  have herase (A B : V) (s : Fin (p + 1)) :
      (∑ t ∈ Finset.univ.erase s,
          μ (w s) * μ (w t) * f (Function.update (Function.update w s A) t B)) =
        ∑ t : Fin (p + 1),
          if t ≠ s then μ (w s) * μ (w t) * f (Function.update (Function.update w s A) t B)
          else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp [Finset.mem_erase]
  have hcomm :
      (∑ s : Fin (p + 1), ∑ t ∈ Finset.univ.erase s,
          μ (w s) * μ (w t) * f (Function.update (Function.update w s Y) t X)) =
        ∑ s : Fin (p + 1), ∑ t ∈ Finset.univ.erase s,
          μ (w s) * μ (w t) * f (Function.update (Function.update w s X) t Y) := by
    simp_rw [herase]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hts : t = s
    · subst hts; simp
    · have hst : s ≠ t := Ne.symm hts
      simp only [ne_eq, hts, hst, not_false_eq_true, ↓reduceIte]
      rw [Function.update_comm hst X Y w]
      ring
  rw [hcomm, Finset.sum_sub_distrib]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
theorem curvatureActTensor_eq_zero_iff {k : ℕ} {x : M}
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) :
    curvatureActTensor B T = 0 ↔ ∀ X Y : TangentSpace I x, curvatureActML B T X Y = 0 := by
  refine ⟨fun h X Y ↦ ?_, fun h ↦ ?_⟩
  · ext w
    have hev := congrArg
      (fun M' : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k + 2) ↦ TangentSpace I x) ℝ ↦
        M' (Fin.append w ![X, Y])) h
    rcases fin_append_eval w X Y with ⟨hw, hX, hY⟩
    simpa only [curvatureActTensor_apply, hw, hX, hY, _root_.zero_apply] using hev
  · ext u; simp [h]

omit [T2Space M] in
private theorem evalCov_weakSymIII_expand
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {p : ℕ}
    {T : Π x : M, CovForm I M p x} {α piForm : SmoothForm I M ℝ 1} {y : M}
    (hy : IsWeaklyTSymmetricIIIAt cov p T α piForm y)
    (u : TangentSpace I y) (w : Fin (p + 1) → TangentSpace I y) :
    evalCov I M p (covFormConnOfCov I M cov p T y u) w =
      evalOneForm α y u * evalCov I M p (T y) w +
        ∑ s : Fin (p + 1),
          evalOneForm piForm y (w s) * evalCov I M p (T y) (Function.update w s u) := by
  have h := (isWeaklyTSymmetricIIIAt_iff cov p T α piForm y).mp hy u w
  rw [covDeriv0k_def, covectorActML_apply, sub_neg_eq_add] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, oneFormToCovForm_apply, evalOneForm_def, toMultilinear_apply]

private theorem contMDiff_evalOneForm_apply (β : SmoothForm I M ℝ 1)
    {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ evalOneForm β y (Z y)) := by
  have h := (smoothCovForm_iff 0 (oneFormToCovForm β)).mp
    (smoothCovForm_oneFormToCovForm β) (fun _ ↦ Z) (fun _ ↦ hZ)
  refine h.congr fun y ↦ ?_
  rw [evalCov_zero, oneFormToCovForm_apply, evalOneForm_def]

omit [T2Space M] in
private theorem mvfderiv_evalOneForm_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (β : SmoothForm I M ℝ 1) {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z))
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ evalOneForm β y (Z y)) x v =
      covDeriv0k cov 0 (oneFormToCovForm β) x v ![Z x] +
        evalOneForm β x (cov Z x v) := by
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E 0))
      (covFormSection I M 0 (oneFormToCovForm β)) x :=
    (((smoothCovForm_def 0 _).mp (smoothCovForm_oneFormToCovForm β)) x).mdifferentiableAt (by simp)
  have h := covFormConnOfCov_zero_apply I M cov hβ (hZ.mdifferentiableAt (by simp)) v
  have hfun : (fun y ↦ evalOneForm β y (Z y)) = fun y ↦ oneFormToCovForm β y (Z y) :=
    funext fun y ↦ by rw [evalOneForm_def, oneFormToCovForm_apply]
  rw [hfun, covDeriv0k_def, evalCov_zero, Matrix.cons_val_zero, h,
    oneFormToCovForm_apply, evalOneForm_def]
  ring

private theorem evalCov_conn_conn_weakSymIII
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {p : ℕ}
    {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} {U : Set M} (hU : IsOpen U)
    (hsym : ∀ y ∈ U, IsWeaklyTSymmetricIIIAt cov p T α piForm y)
    {x : M} (hx : x ∈ U) {V Z : Π y : M, TangentSpace I y}
    {W : Fin (p + 1) → Π y : M, TangentSpace I y}
    (_hV : CMDiff ∞ (T% V)) (hZ : CMDiff ∞ (T% Z)) (hW : ∀ i, CMDiff ∞ (T% (W i))) :
    evalCov I M p
        (covFormConnOfCov I M cov p (fun y ↦ covFormConnOfCov I M cov p T y (Z y)) x (V x))
        (fun i ↦ W i x) =
      covDeriv0k cov 0 (oneFormToCovForm α) x (V x) ![Z x] *
          evalCov I M p (T x) (fun i ↦ W i x) +
        evalOneForm α x (Z x) * covDeriv0k cov p T x (V x) (fun i ↦ W i x) +
        (∑ s : Fin (p + 1),
          covDeriv0k cov 0 (oneFormToCovForm piForm) x (V x) ![W s x] *
            evalCov I M p (T x) (Function.update (fun i ↦ W i x) s (Z x))) +
        (∑ s : Fin (p + 1),
          evalOneForm piForm x (W s x) *
            covDeriv0k cov p T x (V x) (Function.update (fun i ↦ W i x) s (Z x))) +
        covDeriv0k cov p T x (cov Z x (V x)) (fun i ↦ W i x) := by
  let conn := covFormConnOfCov I M cov p
  let _ := instContMDiffCovariantDerivativeCovFormConnOfCov I M cov p
  have hT_sm := (smoothCovForm_def p T).mp hT
  have hσZ : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun y ↦ conn T y (Z y))) :=
    conn.contMDiff_apply hZ hT_sm
  rw [evalCov_covFormConnOfCov I M cov p (hσZ.mdifferentiableAt (by simp))
    (fun i ↦ (hW i).mdifferentiableAt (by simp)) (V x)]
  let f₀ : M → ℝ := fun y ↦ evalOneForm α y (Z y) * evalCov I M p (T y) (fun i ↦ W i y)
  let fs (s : Fin (p + 1)) : M → ℝ := fun y ↦
    evalOneForm piForm y (W s y) *
      evalCov I M p (T y) (fun i ↦ Function.update W s Z i y)
  have hWupd (s : Fin (p + 1)) (i : Fin (p + 1)) : CMDiff ∞ (T% (Function.update W s Z i)) := by
    by_cases hi : i = s
    · subst hi; simpa using hZ
    · simpa [hi] using hW i
  have hfα := contMDiff_evalOneForm_apply α hZ
  have hfTW := (smoothCovForm_iff p T).mp hT W hW
  have hfπ (s : Fin (p + 1)) := contMDiff_evalOneForm_apply piForm (hW s)
  have hfTupd (s : Fin (p + 1)) := (smoothCovForm_iff p T).mp hT (Function.update W s Z) (hWupd s)
  have hev : (fun y ↦ evalCov I M p (conn T y (Z y)) (fun i ↦ W i y)) =ᶠ[𝓝 x]
      fun y ↦ f₀ y + ∑ s : Fin (p + 1), fs s y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [evalCov_weakSymIII_expand (hsym y hy) (Z y) (fun i ↦ W i y)]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 2; ext i; by_cases hi : i = s <;> simp [hi]
  have hf₀_md : MDifferentiableAt I 𝓘(ℝ) f₀ x :=
    (hfα.mul hfTW).contMDiffAt.mdifferentiableAt (by simp)
  have hfs_md (s : Fin (p + 1)) : MDifferentiableAt I 𝓘(ℝ) (fs s) x :=
    ((hfπ s).mul (hfTupd s)).contMDiffAt.mdifferentiableAt (by simp)
  have hsum_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∑ s : Fin (p + 1), fs s y) x :=
    (ContMDiff.sum fun s _ ↦ (hfπ s).mul (hfTupd s)).contMDiffAt.mdifferentiableAt (by simp)
  rw [hev.mvfderiv_eq, mvfderiv_fun_add hf₀_md hsum_md, _root_.add_apply,
    mvfderiv_finset_sum_apply I M Finset.univ (fun s _ ↦ hfs_md s) (V x)]
  have hdf₀ : mvfderiv I f₀ x (V x) =
      (covDeriv0k cov 0 (oneFormToCovForm α) x (V x) ![Z x] + evalOneForm α x (cov Z x (V x))) *
          evalCov I M p (T x) (fun i ↦ W i x) +
        evalOneForm α x (Z x) *
          (covDeriv0k cov p T x (V x) (fun i ↦ W i x) +
            ∑ r : Fin (p + 1),
              evalCov I M p (T x) (Function.update (fun i ↦ W i x) r (cov (W r) x (V x)))) := by
    have hα_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ evalOneForm α y (Z y)) x :=
      (hfα x).mdifferentiableAt (by simp)
    have hTW_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) x :=
      (hfTW x).mdifferentiableAt (by simp)
    have hm := mvfderiv_fun_mul hα_md hTW_md
    have hdT := evalCov_covFormConnOfCov I M cov p (hT_sm.mdifferentiableAt (by simp))
      (fun i ↦ (hW i).mdifferentiableAt (by simp)) (V x)
    rw [congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (V x)) hm]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mvfderiv_evalOneForm_apply cov α hZ x (V x), covDeriv0k_def, hdT]
    ring
  have hdfs (s : Fin (p + 1)) : mvfderiv I (fs s) x (V x) =
      (covDeriv0k cov 0 (oneFormToCovForm piForm) x (V x) ![W s x] +
          evalOneForm piForm x (cov (W s) x (V x))) *
          evalCov I M p (T x) (Function.update (fun i ↦ W i x) s (Z x)) +
        evalOneForm piForm x (W s x) *
          (covDeriv0k cov p T x (V x) (Function.update (fun i ↦ W i x) s (Z x)) +
            ∑ r : Fin (p + 1),
              evalCov I M p (T x)
                (Function.update (Function.update (fun i ↦ W i x) s (Z x)) r
                  (cov (Function.update W s Z r) x (V x)))) := by
    have hπ_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ evalOneForm piForm y (W s y)) x :=
      ((hfπ s) x).mdifferentiableAt (by simp)
    have hTupd_md : MDifferentiableAt I 𝓘(ℝ)
        (fun y ↦ evalCov I M p (T y) (fun i ↦ Function.update W s Z i y)) x :=
      ((hfTupd s) x).mdifferentiableAt (by simp)
    have hm := mvfderiv_fun_mul hπ_md hTupd_md
    have hdT := evalCov_covFormConnOfCov I M cov p (hT_sm.mdifferentiableAt (by simp))
      (fun i ↦ (hWupd s i).mdifferentiableAt (by simp)) (V x)
    have hpt : (fun i ↦ Function.update W s Z i x) = Function.update (fun i ↦ W i x) s (Z x) := by
      ext i; by_cases hi : i = s <;> simp [hi]
    rw [congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (V x)) hm]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mvfderiv_evalOneForm_apply cov piForm (hW s) x (V x), covDeriv0k_def, hpt]
    rw [hpt] at hdT
    rw [hdT]
    ring
  have hrem (r : Fin (p + 1)) :=
    evalCov_weakSymIII_expand (hsym x hx) (Z x)
      (Function.update (fun i ↦ W i x) r (cov (W r) x (V x)))
  have hcovZ :
      covDeriv0k cov p T x (cov Z x (V x)) (fun i ↦ W i x) =
        evalOneForm α x (cov Z x (V x)) * evalCov I M p (T x) (fun i ↦ W i x) +
          ∑ s : Fin (p + 1),
            evalOneForm piForm x (W s x) *
              evalCov I M p (T x) (Function.update (fun i ↦ W i x) s (cov Z x (V x))) := by
    rw [covDeriv0k_def]
    exact evalCov_weakSymIII_expand (hsym x hx) (cov Z x (V x)) (fun i ↦ W i x)
  rw [hdf₀]
  have hsum_fs : (∑ s : Fin (p + 1), mvfderiv I (fs s) x (V x)) =
      ∑ s : Fin (p + 1),
        ((covDeriv0k cov 0 (oneFormToCovForm piForm) x (V x) ![W s x] +
            evalOneForm piForm x (cov (W s) x (V x))) *
            evalCov I M p (T x) (Function.update (fun i ↦ W i x) s (Z x)) +
          evalOneForm piForm x (W s x) *
            (covDeriv0k cov p T x (V x) (Function.update (fun i ↦ W i x) s (Z x)) +
              ∑ r : Fin (p + 1),
                evalCov I M p (T x)
                  (Function.update (Function.update (fun i ↦ W i x) s (Z x)) r
                    (cov (Function.update W s Z r) x (V x))))) :=
    Finset.sum_congr rfl fun s _ ↦ hdfs s
  have hrem_sum :
      (∑ r : Fin (p + 1), evalCov I M p (covFormConnOfCov I M cov p T x (Z x))
          (Function.update (fun i ↦ W i x) r (cov (W r) x (V x)))) =
        ∑ r : Fin (p + 1),
          (evalOneForm α x (Z x) *
              evalCov I M p (T x) (Function.update (fun i ↦ W i x) r (cov (W r) x (V x))) +
            ∑ s : Fin (p + 1),
              evalOneForm piForm x (Function.update (fun i ↦ W i x) r (cov (W r) x (V x)) s) *
                evalCov I M p (T x)
                  (Function.update (Function.update (fun i ↦ W i x) r (cov (W r) x (V x))) s
                    (Z x))) :=
    Finset.sum_congr rfl fun r _ ↦ hrem r
  rw [hsum_fs, hrem_sum, hcovZ]
  let w0 : Fin (p + 1) → TangentSpace I x := fun i ↦ W i x
  have hdouble :
      (∑ s : Fin (p + 1),
          (evalOneForm piForm x (cov (W s) x (V x)) *
              evalCov I M p (T x) (Function.update w0 s (Z x)) +
            evalOneForm piForm x (w0 s) *
              ∑ r : Fin (p + 1),
                evalCov I M p (T x)
                  (Function.update (Function.update w0 s (Z x)) r
                    (cov (Function.update W s Z r) x (V x))))) -
        (∑ r : Fin (p + 1), ∑ s : Fin (p + 1),
          evalOneForm piForm x (Function.update w0 r (cov (W r) x (V x)) s) *
            evalCov I M p (T x)
              (Function.update (Function.update w0 r (cov (W r) x (V x))) s (Z x))) =
        ∑ s : Fin (p + 1),
          evalOneForm piForm x (w0 s) *
            evalCov I M p (T x) (Function.update w0 s (cov Z x (V x))) := by
    rw [Finset.sum_comm (f := fun r s ↦
      evalOneForm piForm x (Function.update w0 r (cov (W r) x (V x)) s) *
        evalCov I M p (T x)
          (Function.update (Function.update w0 r (cov (W r) x (V x))) s (Z x))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ (fun r ↦ evalOneForm piForm x (Function.update w0 r _ s) * _)
        (Finset.mem_univ s)]
    rw [Function.update_self s Z W, Function.update_idem, Function.update_self,
      Function.update_idem]
    have hoff :
        (∑ r ∈ Finset.univ.erase s,
          evalOneForm piForm x (w0 s) *
            evalCov I M p (T x)
              (Function.update (Function.update w0 s (Z x)) r
                (cov (Function.update W s Z r) x (V x)))) =
        ∑ r ∈ Finset.univ.erase s,
          evalOneForm piForm x (Function.update w0 r (cov (W r) x (V x)) s) *
            evalCov I M p (T x)
              (Function.update (Function.update w0 r (cov (W r) x (V x))) s (Z x)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrs : r ≠ s := Finset.ne_of_mem_erase hr
      rw [Function.update_of_ne hrs Z W, Function.update_of_ne hrs.symm _ w0,
        Function.update_comm hrs (cov (W r) x (V x)) (Z x) w0]
    rw [hoff]
    ring
  simp only [Finset.sum_add_distrib, add_mul, mul_add, ← Finset.mul_sum] at hdouble ⊢
  linarith [hdouble]

private theorem curvatureActML_paperRiemann_on_open
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (htors : cov.torsion = 0)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} {U : Set M} (hU : IsOpen U)
    (hsym : ∀ y ∈ U, IsWeaklyTSymmetricIIIAt cov p T α piForm y)
    {x : M} (hx : x ∈ U) (X₀ Y₀ : TangentSpace I x)
    (w : Fin (p + 1) → TangentSpace I x) :
    curvatureActML (paperRiemann cov x) (toMultilinear I M p (T x)) X₀ Y₀ w =
      -mextDeriv α.1 x ![X₀, Y₀] * evalCov I M p (T x) w +
        tachibanaML (assocJ cov piForm x) (toMultilinear I M p (T x)) X₀ Y₀ w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ X₀
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ Y₀
  choose W hW hWx using fun i : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (w i)
  have hWeq : (fun i ↦ W i x) = w := funext hWx
  rw [← hWeq]
  let w0 : Fin (p + 1) → TangentSpace I x := fun i ↦ W i x
  let conn := covFormConnOfCov I M cov p
  let _ := instContMDiffCovariantDerivativeCovFormConnOfCov I M cov p
  have hact : curvatureActML (paperRiemann cov x) (toMultilinear I M p (T x)) (X x) (Y x) w0 =
      -evalCov I M p (conn.curvatureTensor x (X x) (Y x) (T x)) w0 := by
    have hcurv := evalCov_curvatureTensor_covFormConnOfCov I M cov p x (X x) (Y x) (T x) w0
    rw [curvatureActML_apply, hcurv, neg_neg]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [toMultilinear_apply, paperRiemann_apply]
    have hsm := evalCov_update_smul I M p (T x) s w0 (-1 : ℝ)
      (cov.curvatureTensor x (X x) (Y x) (w0 s))
    rw [neg_one_smul, neg_one_mul] at hsm
    linarith
  rw [hact, conn.curvatureTensor_apply x hX hY ((smoothCovForm_def p T).mp hT),
    curvatureOperator_apply, evalCov_sub, evalCov_sub]
  have hXY := evalCov_conn_conn_weakSymIII cov hT hU hsym hx hX hY hW
  have hYX := evalCov_conn_conn_weakSymIII cov hT hU hsym hx hY hX hW
  have ht0 := congr_arg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x ↦
    L (X x) (Y x)) (congr_fun htors x)
  simp only [Pi.zero_apply, _root_.zero_apply,
    cov.torsion_apply (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))] at ht0
  have ht : cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x := sub_eq_zero.mp ht0
  have hbr : evalCov I M p (conn T x (mlieBracket I X Y x)) w0 =
      covDeriv0k cov p T x (cov Y x (X x)) w0 - covDeriv0k cov p T x (cov X x (Y x)) w0 := by
    rw [← ht, map_sub, evalCov_sub, covDeriv0k_def, covDeriv0k_def]
  change -(evalCov I M p (conn (fun y ↦ conn T y (Y y)) x (X x)) w0 -
      evalCov I M p (conn (fun y ↦ conn T y (X y)) x (Y x)) w0 -
      evalCov I M p (conn T x (mlieBracket I X Y x)) w0) = _
  rw [hXY, hYX, hbr]
  have hexp (u : TangentSpace I x) (v : Fin (p + 1) → TangentSpace I x) :
      covDeriv0k cov p T x u v =
        evalOneForm α x u * evalCov I M p (T x) v +
          ∑ t : Fin (p + 1),
            evalOneForm piForm x (v t) * evalCov I M p (T x) (Function.update v t u) := by
    rw [covDeriv0k_def]; exact evalCov_weakSymIII_expand (hsym x hx) u v
  rw [hexp (X x) w0, hexp (Y x) w0]
  have hsumX :
      (∑ s : Fin (p + 1),
          evalOneForm piForm x (w0 s) * covDeriv0k cov p T x (Y x) (Function.update w0 s (X x))) =
        ∑ s : Fin (p + 1),
          (evalOneForm piForm x (w0 s) *
              (evalOneForm α x (Y x) * evalCov I M p (T x) (Function.update w0 s (X x))) +
            ∑ t : Fin (p + 1),
              evalOneForm piForm x (w0 s) *
                (evalOneForm piForm x (Function.update w0 s (X x) t) *
                  evalCov I M p (T x) (Function.update (Function.update w0 s (X x)) t (Y x)))) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hexp (Y x) (Function.update w0 s (X x)), mul_add, Finset.mul_sum]
  have hsumY :
      (∑ s : Fin (p + 1),
          evalOneForm piForm x (w0 s) * covDeriv0k cov p T x (X x) (Function.update w0 s (Y x))) =
        ∑ s : Fin (p + 1),
          (evalOneForm piForm x (w0 s) *
              (evalOneForm α x (X x) * evalCov I M p (T x) (Function.update w0 s (Y x))) +
            ∑ t : Fin (p + 1),
              evalOneForm piForm x (w0 s) *
                (evalOneForm piForm x (Function.update w0 s (Y x) t) *
                  evalCov I M p (T x) (Function.update (Function.update w0 s (Y x)) t (X x)))) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hexp (X x) (Function.update w0 s (Y x)), mul_add, Finset.mul_sum]
  rw [hsumX, hsumY, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdα_mul :
      (covDeriv0k cov 0 (oneFormToCovForm α) x (X x) ![Y x] -
          covDeriv0k cov 0 (oneFormToCovForm α) x (Y x) ![X x]) *
          evalCov I M p (T x) w0 =
        mextDeriv α.1 x ![X x, Y x] * evalCov I M p (T x) w0 := by
    rw [covDeriv0k_oneForm_sub_swap_eq_mextDeriv cov htors α x (X x) (Y x)]
  have hds := double_sum_update_symm (evalOneForm piForm x) (evalCov I M p (T x)) w0 (X x) (Y x)
  have htach : tachibanaML (assocJ cov piForm x) (toMultilinear I M p (T x)) (X x) (Y x) w0 =
      -∑ s : Fin (p + 1),
        ((evalOneForm piForm x (Y x) * evalOneForm piForm x (w0 s) -
            covDeriv0k cov 0 (oneFormToCovForm piForm) x (Y x) ![w0 s]) *
            evalCov I M p (T x) (Function.update w0 s (X x)) -
          (evalOneForm piForm x (X x) * evalOneForm piForm x (w0 s) -
            covDeriv0k cov 0 (oneFormToCovForm piForm) x (X x) ![w0 s]) *
            evalCov I M p (T x) (Function.update w0 s (Y x))) := by
    rw [tachibanaML_apply]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [(toMultilinear I M p (T x)).map_update_sub,
      (toMultilinear I M p (T x)).map_update_smul,
      (toMultilinear I M p (T x)).map_update_smul,
      RingHom.id_apply, RingHom.id_apply,
      toMultilinear_apply, toMultilinear_apply, smul_eq_mul, smul_eq_mul,
      assocJ_apply, assocJ_apply]
  rw [htach]
  have hlin (u v : TangentSpace I x) :
      (∑ s : Fin (p + 1),
          evalOneForm piForm x (w0 s) *
            (evalOneForm α x u * evalCov I M p (T x) (Function.update w0 s v))) =
        evalOneForm α x u *
          ∑ s : Fin (p + 1),
            evalOneForm piForm x (w0 s) * evalCov I M p (T x) (Function.update w0 s v) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hJsum :
      (∑ s : Fin (p + 1),
          covDeriv0k cov 0 (oneFormToCovForm piForm) x (X x) ![w0 s] *
            evalCov I M p (T x) (Function.update w0 s (Y x)) -
        ∑ s : Fin (p + 1),
          covDeriv0k cov 0 (oneFormToCovForm piForm) x (Y x) ![w0 s] *
            evalCov I M p (T x) (Function.update w0 s (X x))) +
        ∑ s : Fin (p + 1),
          (evalOneForm piForm x (w0 s) * evalOneForm piForm x (Y x) *
              evalCov I M p (T x) (Function.update w0 s (X x)) -
            evalOneForm piForm x (w0 s) * evalOneForm piForm x (X x) *
              evalCov I M p (T x) (Function.update w0 s (Y x))) =
        ∑ s : Fin (p + 1),
          ((evalOneForm piForm x (Y x) * evalOneForm piForm x (w0 s) -
              covDeriv0k cov 0 (oneFormToCovForm piForm) x (Y x) ![w0 s]) *
              evalCov I M p (T x) (Function.update w0 s (X x)) -
            (evalOneForm piForm x (X x) * evalOneForm piForm x (w0 s) -
              covDeriv0k cov 0 (oneFormToCovForm piForm) x (X x) ![w0 s]) *
              evalCov I M p (T x) (Function.update w0 s (Y x))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hlin (X x) (Y x), hlin (Y x) (X x)]
  linarith [hdα_mul, hds, hJsum]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem mextDeriv_smul_apply (c : ℝ) (φ : SmoothForm I M ℝ 1) (x : M) :
    mextDeriv (c • φ).1 x = c • mextDeriv φ.1 x := by
  have hval : (c • φ).1 = c • φ.1 := rfl
  rw [hval, mextDeriv_smul c φ.1, Pi.smul_apply]

omit [T2Space M] in
theorem toWeaklyIII_of_chaki {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {p : ℕ} {T : Π x : M, CovForm I M p x} {φ : SmoothForm I M ℝ 1}
    (hchaki : IsChakiPseudosymmetricWith cov p T φ) :
    IsWeaklyTSymmetricIIIWith cov p T ((2 : ℝ) • φ) φ := by
  rw [isWeaklyTSymmetricIIIWith_iff]
  intro x
  exact (isChakiPseudosymmetricAt_iff cov p T φ x).mp
    ((isChakiPseudosymmetricWith_iff cov p T φ).mp hchaki x)

section WithMetricAndConn

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Local open-set master curvature-action identity for a smooth `(0, p + 1)` tensor `T`
satisfying weak `T`-symmetry of Type III on an open set `U`:
`(R · T)(w; X, Y) = -dα(X, Y) T(w) + Q(π ⊗ π - ∇π, T)(w; X, Y)`. -/
theorem master_curvatureAct_on_open (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} {U : Set M} (hU : IsOpen U)
    (hsym : ∀ y ∈ U, IsWeaklyTSymmetricIIIAt cov p T α piForm y)
    {x : M} (hx : x ∈ U) (X Y : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x) :
    curvatureActML (paperRiemann cov x) (toMultilinear I M p (T x)) X Y w =
      -mextDeriv α.1 x ![X, Y] * evalCov I M p (T x) w +
        tachibanaML (assocJ cov piForm x) (toMultilinear I M p (T x)) X Y w :=
  curvatureActML_paperRiemann_on_open cov hcov.torsion hT hU hsym hx X Y w

/-- Global master curvature-action identity for a smooth `(0, p + 1)` tensor `T` satisfying
weak `T`-symmetry of Type III on `(M, g)`:
`(R · T)(w; X, Y) = -dα(X, Y) T(w) + Q(π ⊗ π - ∇π, T)(w; X, Y)`. -/
theorem master_curvatureAct_weaklyTSymmetricIII (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm)
    (x : M) (X Y : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x) :
    curvatureActML (paperRiemann cov x) (toMultilinear I M p (T x)) X Y w =
      -mextDeriv α.1 x ![X, Y] * evalCov I M p (T x) w +
        tachibanaML (assocJ cov piForm x) (toMultilinear I M p (T x)) X Y w :=
  master_curvatureAct_on_open g cov hcov hT isOpen_univ
    (fun y _ ↦ (isWeaklyTSymmetricIIIWith_iff cov p T α piForm).mp hsym y)
    (Set.mem_univ x) X Y w

/-- Bundled `(0, p + 3)`-tensor form of the global master curvature-action identity for weak
`T`-symmetry of Type III. -/
theorem curvatureActTensor_weaklyTSymmetricIII (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm)
    (x : M) :
    curvatureActTensor (paperRiemann cov x) (toMultilinear I M p (T x)) =
      -twoFormTensorProd (mextDeriv α.1 x) (toMultilinear I M p (T x)) +
        tachibanaTensor (assocJ cov piForm x) (toMultilinear I M p (T x)) := by
  ext u
  rw [curvatureActTensor_apply, _root_.add_apply, _root_.neg_apply, twoFormTensorProd_apply,
    tachibanaTensor_apply, toMultilinear_apply,
    master_curvatureAct_weaklyTSymmetricIII g cov hcov hT hsym x]
  ring

/-- Global master curvature-action identity specialized to Chaki `T`-pseudosymmetry (`α = 2 • φ`,
`π = φ`): `(R · T)(w; X, Y) = -2 dφ(X, Y) T(w) + Q(φ ⊗ φ - ∇φ, T)(w; X, Y)`. -/
theorem master_curvatureAct_chakiPseudosymmetric (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ)
    (x : M) (X Y : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x) :
    curvatureActML (paperRiemann cov x) (toMultilinear I M p (T x)) X Y w =
      -2 * mextDeriv φ.1 x ![X, Y] * evalCov I M p (T x) w +
        tachibanaML (assocJ cov φ x) (toMultilinear I M p (T x)) X Y w := by
  rw [master_curvatureAct_weaklyTSymmetricIII g cov hcov hT (toWeaklyIII_of_chaki hchaki) x X Y w,
    mextDeriv_smul_apply (2 : ℝ) φ x, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- Bundled `(0, p + 3)`-tensor form of the Chaki `T`-pseudosymmetric master curvature-action
identity. -/
theorem curvatureActTensor_chakiPseudosymmetric (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ) (x : M) :
    curvatureActTensor (paperRiemann cov x) (toMultilinear I M p (T x)) =
      (-(2 : ℝ)) • twoFormTensorProd (mextDeriv φ.1 x) (toMultilinear I M p (T x)) +
        tachibanaTensor (assocJ cov φ x) (toMultilinear I M p (T x)) := by
  have hm := curvatureActTensor_weaklyTSymmetricIII g cov hcov hT (toWeaklyIII_of_chaki hchaki) x
  rw [mextDeriv_smul_apply (2 : ℝ) φ x, twoFormTensorProd_smul_left] at hm
  ext u
  simpa only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul, neg_mul] using
    congrArg
      (fun M' : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (p + 1 + 2) ↦ TangentSpace I x) ℝ ↦
        M' u)
      hm

end WithMetricAndConn

end MasterIdentity

end Papers.arxiv_1405_2181
