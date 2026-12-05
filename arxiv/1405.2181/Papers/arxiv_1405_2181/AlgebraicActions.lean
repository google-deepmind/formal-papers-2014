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

public import PaperLib.Geometry.Riemannian.Pseudosymmetry

/-!
# Algebraic Multilinear Tensor Actions for `arXiv:1405.2181v1`

Algebraic derivation actions `endoActML`, `curvatureActML` (`B · T`), Tachibana tensor
`tachibanaML` (`Q(A, T)`), covector action `covectorActML` (`μ_X · T`), `(0, 2)` and `(0, 4)`
multilinear bridges, and real two-element linear dependence (`LinearlyDependentPair`).
-/

public section

noncomputable section

open LinearMap
open LinearMap (BilinForm)
open LinearMap.BilinForm (wedgeEndo wedgeEndo_apply wedgeEndo_zero_form wedgeEndo_smul_form)

namespace Papers.arxiv_1405_2181

section AlgebraicActions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem endoActML_map_add_aux {k : ℕ} (A : V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ)
    (w : Fin k → V) (i : Fin k) (x y : V) :
    (-∑ s : Fin k, T (Function.update (Function.update w i (x + y)) s
        (A (Function.update w i (x + y) s)))) =
      (-∑ s : Fin k, T (Function.update (Function.update w i x) s
        (A (Function.update w i x s)))) +
      (-∑ s : Fin k, T (Function.update (Function.update w i y) s
        (A (Function.update w i y s)))) := by
  simp only [← Finset.sum_add_distrib, ← neg_add]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s = i
  · subst hs
    have hupd (z : V) :
        Function.update (Function.update w s z) s (A (Function.update w s z s)) =
          Function.update w s (A z) := by
      ext j
      rw [Function.update_self]
      by_cases hj : j = s
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    rw [hupd (x + y), hupd x, hupd y, map_add]
    exact T.map_update_add w s (A x) (A y)
  · have hs' : i ≠ s := Ne.symm hs
    have hswap (z : V) :
        Function.update (Function.update w i z) s (A (Function.update w i z s)) =
          Function.update (Function.update w s (A (w s))) i z := by
      simp only [Function.update_of_ne hs]
      exact Function.update_comm hs' z (A (w s)) w
    rw [hswap (x + y), hswap x, hswap y]
    exact T.map_update_add (Function.update w s (A (w s))) i x y

private theorem endoActML_map_smul_aux {k : ℕ} (A : V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ)
    (w : Fin k → V) (i : Fin k) (c : ℝ) (x : V) :
    (-∑ s : Fin k, T (Function.update (Function.update w i (c • x)) s
        (A (Function.update w i (c • x) s)))) =
      c • (-∑ s : Fin k, T (Function.update (Function.update w i x) s
        (A (Function.update w i x s)))) := by
  simp only [smul_eq_mul, Finset.mul_sum, mul_neg]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s = i
  · subst hs
    have hupd (z : V) :
        Function.update (Function.update w s z) s (A (Function.update w s z s)) =
          Function.update w s (A z) := by
      ext j
      rw [Function.update_self]
      by_cases hj : j = s
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj]
    rw [hupd (c • x), hupd x, map_smul]
    simpa only [RingHom.id_apply, smul_eq_mul] using T.map_update_smul w s c (A x)
  · have hs' : i ≠ s := Ne.symm hs
    have hswap (z : V) :
        Function.update (Function.update w i z) s (A (Function.update w i z s)) =
          Function.update (Function.update w s (A (w s))) i z := by
      simp only [Function.update_of_ne hs]
      exact Function.update_comm hs' z (A (w s)) w
    rw [hswap (c • x), hswap x]
    simpa only [RingHom.id_apply, smul_eq_mul] using
      T.map_update_smul (Function.update w s (A (w s))) i c x

/-- Derivation action `(A · T)(w_0, ..., w_{k-1}) = -∑_s T(w_0, ..., A(w_s), ..., w_{k-1})`
of an endomorphism `A : V →ₗ[ℝ] V` on a multilinear `(0, k)` tensor `T`. -/
def endoActML {k : ℕ} (A : V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ where
  toFun w := -∑ s : Fin k, T (Function.update w s (A (w s)))
  map_update_add' := fun w i x y ↦ by convert endoActML_map_add_aux A T w i x y
  map_update_smul' := fun w i c x ↦ by convert endoActML_map_smul_aux A T w i c x

@[simp]
theorem endoActML_apply {k : ℕ} (A : V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (w : Fin k → V) :
    endoActML A T w = -∑ s : Fin k, T (Function.update w s (A (w s))) := by rfl

@[simp]
theorem endoActML_zero_left {k : ℕ} (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    endoActML (0 : V →ₗ[ℝ] V) T = 0 := by
  ext w; simp [endoActML_apply]

@[simp]
theorem endoActML_zero_right {k : ℕ} (A : V →ₗ[ℝ] V) :
    endoActML A (0 : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) = 0 := by
  ext w; simp [endoActML_apply]

theorem endoActML_add_left {k : ℕ} (A₁ A₂ : V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    endoActML (A₁ + A₂) T = endoActML A₁ T + endoActML A₂ T := by
  ext w
  simp only [endoActML_apply, LinearMap.add_apply, _root_.add_apply,
    MultilinearMap.map_update_add, Finset.sum_add_distrib, neg_add]

theorem endoActML_sub_left {k : ℕ} (A₁ A₂ : V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    endoActML (A₁ - A₂) T = endoActML A₁ T - endoActML A₂ T := by
  ext w
  simp only [endoActML_apply, LinearMap.sub_apply, _root_.sub_apply,
    MultilinearMap.map_update_sub, Finset.sum_sub_distrib]; ring

@[simp]
theorem endoActML_neg_left {k : ℕ} (A : V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    endoActML (-A) T = -endoActML A T := by
  ext w
  simp only [endoActML_apply, LinearMap.neg_apply, _root_.neg_apply,
    MultilinearMap.map_update_neg, Finset.sum_neg_distrib, neg_neg]

@[simp]
theorem endoActML_smul_left {k : ℕ} (c : ℝ) (A : V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    endoActML (c • A) T = c • endoActML A T := by
  ext w
  simp only [endoActML_apply, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul,
    MultilinearMap.map_update_smul, RingHom.id_apply, ← Finset.mul_sum, mul_neg]

theorem endoActML_add_right {k : ℕ} (A : V →ₗ[ℝ] V)
    (T₁ T₂ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    endoActML A (T₁ + T₂) = endoActML A T₁ + endoActML A T₂ := by
  ext w
  simp only [endoActML_apply, _root_.add_apply, Finset.sum_add_distrib, neg_add]

theorem endoActML_sub_right {k : ℕ} (A : V →ₗ[ℝ] V)
    (T₁ T₂ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    endoActML A (T₁ - T₂) = endoActML A T₁ - endoActML A T₂ := by
  ext w
  simp only [endoActML_apply, _root_.sub_apply, Finset.sum_sub_distrib]; ring

@[simp]
theorem endoActML_smul_right {k : ℕ} (c : ℝ) (A : V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    endoActML A (c • T) = c • endoActML A T := by
  ext w
  simp only [endoActML_apply, _root_.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_neg]

/-- Action `B · T` of a `(1, 3)` tensor `B` on a multilinear `(0, k)` tensor `T`
(`eq_rdot` in `main.tex`). -/
def curvatureActML {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ :=
  endoActML (B X Y) T

theorem curvatureActML_def {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    curvatureActML B T X Y = endoActML (B X Y) T := by rfl

@[simp]
theorem curvatureActML_apply {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) (w : Fin k → V) :
    curvatureActML B T X Y w = -∑ s : Fin k, T (Function.update w s (B X Y (w s))) := by rfl

@[simp]
theorem curvatureActML_zero_left {k : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    curvatureActML (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) T X Y = 0 := by
  simp only [curvatureActML_def, LinearMap.zero_apply, endoActML_zero_left]

theorem curvatureActML_add_left {k : ℕ} (B₁ B₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    curvatureActML (B₁ + B₂) T X Y = curvatureActML B₁ T X Y + curvatureActML B₂ T X Y := by
  simp only [curvatureActML_def, LinearMap.add_apply, endoActML_add_left]

theorem curvatureActML_sub_left {k : ℕ} (B₁ B₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    curvatureActML (B₁ - B₂) T X Y = curvatureActML B₁ T X Y - curvatureActML B₂ T X Y := by
  simp only [curvatureActML_def, LinearMap.sub_apply, endoActML_sub_left]

@[simp]
theorem curvatureActML_neg_left {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    curvatureActML (-B) T X Y = -curvatureActML B T X Y := by
  simp only [curvatureActML_def, LinearMap.neg_apply, endoActML_neg_left]

@[simp]
theorem curvatureActML_smul_left {k : ℕ} (c : ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    curvatureActML (c • B) T X Y = c • curvatureActML B T X Y := by
  simp only [curvatureActML_def, LinearMap.smul_apply, endoActML_smul_left]

@[simp]
theorem curvatureActML_zero_right {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (X Y : V) :
    curvatureActML B (0 : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) X Y = 0 := by
  simp only [curvatureActML_def, endoActML_zero_right]

theorem curvatureActML_add_right {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T₁ T₂ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    curvatureActML B (T₁ + T₂) X Y = curvatureActML B T₁ X Y + curvatureActML B T₂ X Y :=
  endoActML_add_right _ T₁ T₂

theorem curvatureActML_sub_right {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (T₁ T₂ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    curvatureActML B (T₁ - T₂) X Y = curvatureActML B T₁ X Y - curvatureActML B T₂ X Y :=
  endoActML_sub_right _ T₁ T₂

@[simp]
theorem curvatureActML_smul_right {k : ℕ} (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (c : ℝ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    curvatureActML B (c • T) X Y = c • curvatureActML B T X Y :=
  endoActML_smul_right c _ T

/-- Tachibana tensor `Q(A, T)` acting on a multilinear `(0, k)` tensor `T` (`eq_qgr` in `main.tex`):
`Q(A, T)(w; X, Y) = ((X ∧_A Y) · T)(w)`. -/
def tachibanaML {k : ℕ} (A : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ :=
  endoActML (A.wedgeEndo X Y) T

theorem tachibanaML_def {k : ℕ} (A : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    tachibanaML A T X Y = endoActML (A.wedgeEndo X Y) T := by rfl

@[simp]
theorem tachibanaML_apply {k : ℕ} (A : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) (w : Fin k → V) :
    tachibanaML A T X Y w =
      -∑ s : Fin k, T (Function.update w s (A Y (w s) • X - A X (w s) • Y)) := by
  simp only [tachibanaML_def, endoActML_apply, wedgeEndo_apply]

@[simp]
theorem tachibanaML_zero_left {k : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    tachibanaML (0 : BilinForm ℝ V) T X Y = 0 := by
  simp only [tachibanaML_def, wedgeEndo_zero_form, endoActML_zero_left]

@[simp]
theorem tachibanaML_zero_right {k : ℕ} (A : BilinForm ℝ V) (X Y : V) :
    tachibanaML A (0 : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) X Y = 0 := by
  simp only [tachibanaML_def, endoActML_zero_right]

theorem tachibanaML_add_left {k : ℕ} (A₁ A₂ : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    tachibanaML (A₁ + A₂) T X Y = tachibanaML A₁ T X Y + tachibanaML A₂ T X Y := by
  have h : (A₁ + A₂).wedgeEndo X Y = A₁.wedgeEndo X Y + A₂.wedgeEndo X Y := by
    ext v; simp [wedgeEndo_apply]; module
  rw [tachibanaML_def, h, endoActML_add_left]; rfl

theorem tachibanaML_sub_left {k : ℕ} (A₁ A₂ : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    tachibanaML (A₁ - A₂) T X Y = tachibanaML A₁ T X Y - tachibanaML A₂ T X Y := by
  have h : (A₁ - A₂).wedgeEndo X Y = A₁.wedgeEndo X Y - A₂.wedgeEndo X Y := by
    ext v; simp [wedgeEndo_apply]; module
  rw [tachibanaML_def, h, endoActML_sub_left]; rfl

@[simp]
theorem tachibanaML_smul_left {k : ℕ} (c : ℝ) (A : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    tachibanaML (c • A) T X Y = c • tachibanaML A T X Y := by
  rw [tachibanaML_def, wedgeEndo_smul_form, endoActML_smul_left]; rfl

@[simp]
theorem tachibanaML_neg_left {k : ℕ} (A : BilinForm ℝ V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    tachibanaML (-A) T X Y = -tachibanaML A T X Y := by
  rw [← neg_one_smul ℝ A, tachibanaML_smul_left]
  exact neg_one_smul ℝ (tachibanaML A T X Y)

theorem tachibanaML_add_right {k : ℕ} (A : BilinForm ℝ V)
    (T₁ T₂ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    tachibanaML A (T₁ + T₂) X Y = tachibanaML A T₁ X Y + tachibanaML A T₂ X Y :=
  endoActML_add_right _ T₁ T₂

theorem tachibanaML_sub_right {k : ℕ} (A : BilinForm ℝ V)
    (T₁ T₂ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    tachibanaML A (T₁ - T₂) X Y = tachibanaML A T₁ X Y - tachibanaML A T₂ X Y :=
  endoActML_sub_right _ T₁ T₂

@[simp]
theorem tachibanaML_smul_right {k : ℕ} (A : BilinForm ℝ V) (c : ℝ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (X Y : V) :
    tachibanaML A (c • T) X Y = c • tachibanaML A T X Y :=
  endoActML_smul_right c _ T

/-- Covector action `(μ_X · T)(X_1, ..., X_k) = -∑_s μ(X_s) T(..., X, ...)` (`eq_pidot` in
`main.tex`). -/
def covectorActML {k : ℕ} (μ : V →ₗ[ℝ] ℝ) (X : V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ :=
  endoActML (μ.smulRight X) T

theorem covectorActML_def {k : ℕ} (μ : V →ₗ[ℝ] ℝ) (X : V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    covectorActML μ X T = endoActML (μ.smulRight X) T := by rfl

@[simp]
theorem covectorActML_apply {k : ℕ} (μ : V →ₗ[ℝ] ℝ) (X : V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) (w : Fin k → V) :
    covectorActML μ X T w = -∑ s : Fin k, μ (w s) * T (Function.update w s X) := by
  simp only [covectorActML_def, endoActML_apply, LinearMap.smulRight_apply]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h := T.map_update_smul w s (μ (w s)) X
  simpa only [RingHom.id_apply, smul_eq_mul] using h

@[simp]
theorem covectorActML_zero_left {k : ℕ} (X : V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    covectorActML (0 : V →ₗ[ℝ] ℝ) X T = 0 := by
  ext w; simp [covectorActML_apply]

theorem covectorActML_add_left {k : ℕ} (μ₁ μ₂ : V →ₗ[ℝ] ℝ) (X : V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    covectorActML (μ₁ + μ₂) X T = covectorActML μ₁ X T + covectorActML μ₂ X T := by
  ext w
  simp only [covectorActML_apply, LinearMap.add_apply, _root_.add_apply,
    add_mul, Finset.sum_add_distrib, neg_add]

theorem covectorActML_sub_left {k : ℕ} (μ₁ μ₂ : V →ₗ[ℝ] ℝ) (X : V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    covectorActML (μ₁ - μ₂) X T = covectorActML μ₁ X T - covectorActML μ₂ X T := by
  ext w
  simp only [covectorActML_apply, LinearMap.sub_apply, _root_.sub_apply,
    sub_mul, Finset.sum_sub_distrib]; ring

@[simp]
theorem covectorActML_neg_left {k : ℕ} (μ : V →ₗ[ℝ] ℝ) (X : V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    covectorActML (-μ) X T = -covectorActML μ X T := by
  ext w; simp [covectorActML_apply]

@[simp]
theorem covectorActML_smul_left {k : ℕ} (c : ℝ) (μ : V →ₗ[ℝ] ℝ) (X : V)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    covectorActML (c • μ) X T = c • covectorActML μ X T := by
  ext w
  simp only [covectorActML_apply, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, mul_neg]

@[simp]
theorem covectorActML_zero_right {k : ℕ} (μ : V →ₗ[ℝ] ℝ) (X : V) :
    covectorActML μ X (0 : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) = 0 := by
  simp only [covectorActML_def, endoActML_zero_right]

theorem covectorActML_add_right {k : ℕ} (μ : V →ₗ[ℝ] ℝ) (X : V)
    (T₁ T₂ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    covectorActML μ X (T₁ + T₂) = covectorActML μ X T₁ + covectorActML μ X T₂ :=
  endoActML_add_right _ T₁ T₂

theorem covectorActML_sub_right {k : ℕ} (μ : V →ₗ[ℝ] ℝ) (X : V)
    (T₁ T₂ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    covectorActML μ X (T₁ - T₂) = covectorActML μ X T₁ - covectorActML μ X T₂ :=
  endoActML_sub_right _ T₁ T₂

@[simp]
theorem covectorActML_smul_right {k : ℕ} (μ : V →ₗ[ℝ] ℝ) (X : V) (c : ℝ)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ V) ℝ) :
    covectorActML μ X (c • T) = c • covectorActML μ X T :=
  endoActML_smul_right c _ T

private theorem fin4_ne_of_val_ne {a b : Fin 4} (h : a.1 ≠ b.1) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl
  · omega

/-- Lower a `(0, 4)` quadrilinear map `T` to a multilinear map on `Fin 4 → V`. -/
def quadToML (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ V) ℝ where
  toFun w := T (w 0) (w 1) (w 2) (w 3)
  map_update_add' w i a b := by
    have hs (k : Fin 4) (x : V) : Function.update w k x k = x := Function.update_self k x w
    have hn (k j : Fin 4) (h : k.1 ≠ j.1) (x : V) : Function.update w j x k = w k :=
      Function.update_of_ne (fin4_ne_of_val_ne h) x w
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp only [hs 0, hn 1 0 (by omega), hn 2 0 (by omega), hn 3 0 (by omega),
        map_add, LinearMap.add_apply]
    · simp only [hn 0 1 (by omega), hs 1, hn 2 1 (by omega), hn 3 1 (by omega),
        map_add, LinearMap.add_apply]
    · simp only [hn 0 2 (by omega), hn 1 2 (by omega), hs 2, hn 3 2 (by omega),
        map_add, LinearMap.add_apply]
    · simp only [hn 0 3 (by omega), hn 1 3 (by omega), hn 2 3 (by omega), hs 3, map_add]
  map_update_smul' w i c a := by
    have hs (k : Fin 4) (x : V) : Function.update w k x k = x := Function.update_self k x w
    have hn (k j : Fin 4) (h : k.1 ≠ j.1) (x : V) : Function.update w j x k = w k :=
      Function.update_of_ne (fin4_ne_of_val_ne h) x w
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · simp only [hs 0, hn 1 0 (by omega), hn 2 0 (by omega), hn 3 0 (by omega),
        map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    · simp only [hn 0 1 (by omega), hs 1, hn 2 1 (by omega), hn 3 1 (by omega),
        map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    · simp only [hn 0 2 (by omega), hn 1 2 (by omega), hs 2, hn 3 2 (by omega),
        map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    · simp only [hn 0 3 (by omega), hn 1 3 (by omega), hn 2 3 (by omega), hs 3,
        map_smul, RingHom.id_apply, smul_eq_mul]

@[simp]
theorem quadToML_apply (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (w : Fin 4 → V) :
    quadToML T w = T (w 0) (w 1) (w 2) (w 3) := by rfl

/-- Convert a bilinear form `S : BilinForm ℝ V` to a multilinear map on `Fin 2 → V`. -/
def bilinToML (S : BilinForm ℝ V) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ V) ℝ where
  toFun w := S (w 0) (w 1)
  map_update_add' w i a b := by
    fin_cases i
    · simp
    · simp
  map_update_smul' w i c a := by
    fin_cases i
    · simp
    · simp

@[simp]
theorem bilinToML_apply (S : BilinForm ℝ V) (w : Fin 2 → V) :
    bilinToML S w = S (w 0) (w 1) := by rfl

/-- Lift a multilinear map on `Fin 2 → V` back to `BilinForm ℝ V`. -/
def mlToBilin (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ V) ℝ) : BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v ↦ T ![u, v])
    (fun u₁ u₂ v ↦ by
      have h := T.map_update_add ![u₁, v] 0 u₁ u₂
      have hu (x : V) : Function.update ![u₁, v] 0 x = ![x, v] := by
        ext i; fin_cases i <;> rfl
      simpa only [hu] using h)
    (fun c u v ↦ by
      have h := T.map_update_smul ![u, v] 0 c u
      have hu (x : V) : Function.update ![u, v] 0 x = ![x, v] := by
        ext i; fin_cases i <;> rfl
      simpa only [hu, RingHom.id_apply, smul_eq_mul] using h)
    (fun u v₁ v₂ ↦ by
      have h := T.map_update_add ![u, v₁] 1 v₁ v₂
      have hv (x : V) : Function.update ![u, v₁] 1 x = ![u, x] := by
        ext i; fin_cases i <;> rfl
      simpa only [hv] using h)
    (fun c u v ↦ by
      have h := T.map_update_smul ![u, v] 1 c v
      have hv (x : V) : Function.update ![u, v] 1 x = ![u, x] := by
        ext i; fin_cases i <;> rfl
      simpa only [hv, RingHom.id_apply, smul_eq_mul] using h)

@[simp]
theorem mlToBilin_apply (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ V) ℝ) (u v : V) :
    mlToBilin T u v = T ![u, v] := by rfl

@[simp]
theorem mlToBilin_bilinToML (S : BilinForm ℝ V) : mlToBilin (bilinToML S) = S := by
  ext u v; rfl

@[simp]
theorem bilinToML_mlToBilin (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ V) ℝ) :
    bilinToML (mlToBilin T) = T := by
  ext w
  rw [bilinToML_apply, mlToBilin_apply]
  congr 1; ext i; fin_cases i <;> rfl

/-- Linear dependence of two elements of a real vector space:
`∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • a + c₂ • b = 0`. -/
def LinearlyDependentPair {W : Type*} [AddCommGroup W] [Module ℝ W] (a b : W) : Prop :=
  ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • a + c₂ • b = 0

theorem linearlyDependentPair_iff {W : Type*} [AddCommGroup W] [Module ℝ W] (a b : W) :
    LinearlyDependentPair a b ↔
      ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • a + c₂ • b = 0 := Iff.rfl

theorem linearlyDependentPair_of_eq_smul {W : Type*} [AddCommGroup W] [Module ℝ W]
    {a b : W} (c : ℝ) (h : a = c • b) : LinearlyDependentPair a b :=
  ⟨1, -c, Or.inl one_ne_zero, by rw [h, one_smul, neg_smul, add_neg_cancel]⟩

theorem eq_smul_of_linearlyDependentPair {W : Type*} [AddCommGroup W] [Module ℝ W]
    {a b : W} (hb : b ≠ 0) (h : LinearlyDependentPair a b) : ∃ L : ℝ, a = L • b := by
  rcases h with ⟨c₁, c₂, hne, hlin⟩
  by_cases hc₁ : c₁ = 0
  · subst hc₁
    have hc₂ : c₂ ≠ 0 := hne.resolve_left (not_not.mpr rfl)
    rw [zero_smul, zero_add, smul_eq_zero] at hlin
    exact absurd (hlin.resolve_left hc₂) hb
  · refine ⟨-(c₂ / c₁), ?_⟩
    have h1 : a = c₁⁻¹ • (c₁ • a) := by rw [smul_smul, inv_mul_cancel₀ hc₁, one_smul]
    have h2 : c₁ • a = -(c₂ • b) := eq_neg_of_add_eq_zero_left hlin
    rw [h1, h2, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]

end AlgebraicActions

end Papers.arxiv_1405_2181
