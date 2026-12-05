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

public import Papers.arxiv_1405_2181.AlgebraicActions
public import PaperLib.Geometry.GeometricFlowsMinMax.CovForm
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

/-!
# Manifold Curvature Tensors and `CovForm` Bridges for `arXiv:1405.2181v1`

Bridges between `TauCeti.Manifold.CovForm`, smooth `1`-forms `SmoothForm I M ℝ 1`, and bilinear /
quadrilinear tensor fields, together with the paper's sign conventions (`R = -R_TC`, `S = -Ric_TC`,
`κ = -κ_TC`) and special curvature tensors `G, C, K, conh(R), P`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle LinearMap Manifold
open LinearMap.BilinForm (wedgeEndo wedgeEndoBilin kulkarniNomizu wedgeEndo_apply
  wedgeEndoBilin_apply kulkarniNomizu_apply)
open TauCeti TauCeti.Manifold
open LinearMap (BilinForm)
open scoped ContDiff Manifold

namespace Papers.arxiv_1405_2181

section ManifoldCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section SmoothCovFormSec

/-- Smoothness predicate for a `(0, p + 1)`-tensor field in `CovForm I M p`. -/
def SmoothCovForm [IsManifold I ∞ M] (p : ℕ) (T : Π x : M, CovForm I M p x) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)

theorem smoothCovForm_def [IsManifold I ∞ M] (p : ℕ) (T : Π x : M, CovForm I M p x) :
    SmoothCovForm (I := I) p T ↔
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T) := Iff.rfl

theorem smoothCovForm_iff [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (p : ℕ) (T : Π x : M, CovForm I M p x) :
    SmoothCovForm (I := I) p T ↔
      ∀ (W : Fin (p + 1) → Π y : M, TangentSpace I y), (∀ i, CMDiff ∞ (T% (W i))) →
        ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) :=
  contMDiff_covForm_iff I M p

theorem smoothCovForm_zero [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] (p : ℕ) :
    SmoothCovForm (I := I) (M := M) p (fun _ ↦ 0) := by
  rw [smoothCovForm_iff]
  intro W _
  simpa only [evalCov_zero_tensor] using contMDiff_const

theorem smoothCovForm_add [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] (p : ℕ)
    {S T : Π x : M, CovForm I M p x}
    (hS : SmoothCovForm (I := I) p S) (hT : SmoothCovForm (I := I) p T) :
    SmoothCovForm (I := I) p (fun x ↦ S x + T x) := by
  rw [smoothCovForm_iff] at hS hT ⊢
  intro W hW
  have hfun : (fun y ↦ evalCov I M p (S y + T y) (fun i ↦ W i y)) =
      (fun y ↦ evalCov I M p (S y) (fun i ↦ W i y)) +
        (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) :=
    funext fun y ↦ evalCov_add I M p (S y) (T y) (fun i ↦ W i y)
  rw [hfun]
  exact (hS W hW).add (hT W hW)

theorem smoothCovForm_neg [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] (p : ℕ)
    {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T) :
    SmoothCovForm (I := I) p (fun x ↦ -T x) := by
  rw [smoothCovForm_iff] at hT ⊢
  intro W hW
  have hfun : (fun y ↦ evalCov I M p (-T y) (fun i ↦ W i y)) =
      -(fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) :=
    funext fun y ↦ evalCov_neg I M p (T y) (fun i ↦ W i y)
  rw [hfun]
  exact (hT W hW).neg

theorem smoothCovForm_sub [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] (p : ℕ)
    {S T : Π x : M, CovForm I M p x}
    (hS : SmoothCovForm (I := I) p S) (hT : SmoothCovForm (I := I) p T) :
    SmoothCovForm (I := I) p (fun x ↦ S x - T x) := by
  rw [smoothCovForm_iff] at hS hT ⊢
  intro W hW
  have hfun : (fun y ↦ evalCov I M p (S y - T y) (fun i ↦ W i y)) =
      (fun y ↦ evalCov I M p (S y) (fun i ↦ W i y)) -
        (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) :=
    funext fun y ↦ evalCov_sub I M p (S y) (T y) (fun i ↦ W i y)
  rw [hfun]
  exact (hS W hW).sub (hT W hW)

theorem smoothCovForm_smul_fun [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] (p : ℕ)
    {f : M → ℝ} {T : Π x : M, CovForm I M p x}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hT : SmoothCovForm (I := I) p T) :
    SmoothCovForm (I := I) p (fun x ↦ f x • T x) := by
  rw [smoothCovForm_iff] at hT ⊢
  intro W hW
  have hfun : (fun y ↦ evalCov I M p (f y • T y) (fun i ↦ W i y)) =
      f * (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) :=
    funext fun y ↦ evalCov_smul I M p (f y) (T y) (fun i ↦ W i y)
  rw [hfun]
  exact hf.mul (hT W hW)

theorem smoothCovForm_smul [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] (p : ℕ)
    (c : ℝ) {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T) :
    SmoothCovForm (I := I) p (fun x ↦ c • T x) :=
  smoothCovForm_smul_fun p contMDiff_const hT

/-- Convert a multilinear map on `Fin (p + 1) → TangentSpace I x` to `CovForm I M p x`. -/
def mlToCovForm [FiniteDimensional ℝ E] (p : ℕ) {x : M}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (p + 1) ↦ TangentSpace I x) ℝ) :
    CovForm I M p x :=
  ofMultilinear I M p T

@[simp]
theorem evalCov_mlToCovForm [FiniteDimensional ℝ E] (p : ℕ) {x : M}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (p + 1) ↦ TangentSpace I x) ℝ)
    (w : Fin (p + 1) → TangentSpace I x) :
    evalCov I M p (mlToCovForm (I := I) p T) w = T w :=
  evalCov_ofMultilinear I M p T w

@[simp]
theorem toMultilinear_mlToCovForm [FiniteDimensional ℝ E] (p : ℕ) {x : M}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (p + 1) ↦ TangentSpace I x) ℝ) :
    toMultilinear I M p (mlToCovForm (I := I) p T) = T := by
  ext w; rw [toMultilinear_apply, evalCov_mlToCovForm]

@[simp]
theorem mlToCovForm_toMultilinear [FiniteDimensional ℝ E] (p : ℕ) {x : M}
    (T : CovForm I M p x) :
    mlToCovForm (I := I) p (toMultilinear I M p T) = T :=
  covForm_ext I M p fun w ↦ by rw [evalCov_mlToCovForm, toMultilinear_apply]

/-- Convert a smooth `1`-form `α : SmoothForm I M ℝ 1` into a `CovForm I M 0` field. -/
def oneFormToCovForm [IsManifold I ∞ M] (α : SmoothForm I M ℝ 1) (x : M) : CovForm I M 0 x :=
  SmoothForm.degreeOneEquiv α x

theorem oneFormToCovForm_def [IsManifold I ∞ M] (α : SmoothForm I M ℝ 1) (x : M) :
    oneFormToCovForm α x = SmoothForm.degreeOneEquiv α x := by rfl

theorem oneFormToCovForm_apply [IsManifold I ∞ M] (α : SmoothForm I M ℝ 1) (x : M)
    (u : TangentSpace I x) :
    oneFormToCovForm α x u = α.1 x ![u] := by
  rw [oneFormToCovForm_def, SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Pointwise evaluation of a smooth `1`-form on a tangent vector. -/
def evalOneForm [IsManifold I ∞ M] (α : SmoothForm I M ℝ 1) (x : M) (u : TangentSpace I x) : ℝ :=
  α.1 x ![u]

theorem evalOneForm_def [IsManifold I ∞ M] (α : SmoothForm I M ℝ 1) (x : M)
    (u : TangentSpace I x) :
    evalOneForm α x u = α.1 x ![u] := by rfl

@[simp]
theorem evalOneForm_zero [IsManifold I ∞ M] (x : M) (u : TangentSpace I x) :
    evalOneForm (0 : SmoothForm I M ℝ 1) x u = 0 := by
  rw [evalOneForm_def]; rfl

@[simp]
theorem evalOneForm_add [IsManifold I ∞ M] (α β : SmoothForm I M ℝ 1) (x : M)
    (u : TangentSpace I x) :
    evalOneForm (α + β) x u = evalOneForm α x u + evalOneForm β x u := by
  rw [evalOneForm_def, evalOneForm_def, evalOneForm_def, SmoothForm.add_toRoughForm]; rfl

@[simp]
theorem evalOneForm_neg [IsManifold I ∞ M] (α : SmoothForm I M ℝ 1) (x : M)
    (u : TangentSpace I x) :
    evalOneForm (-α) x u = -evalOneForm α x u := by
  rw [evalOneForm_def, evalOneForm_def, SmoothForm.neg_toRoughForm]; rfl

@[simp]
theorem evalOneForm_sub [IsManifold I ∞ M] (α β : SmoothForm I M ℝ 1) (x : M)
    (u : TangentSpace I x) :
    evalOneForm (α - β) x u = evalOneForm α x u - evalOneForm β x u := by
  rw [sub_eq_add_neg, evalOneForm_add, evalOneForm_neg, sub_eq_add_neg]

@[simp]
theorem evalOneForm_smul [IsManifold I ∞ M] (c : ℝ) (α : SmoothForm I M ℝ 1) (x : M)
    (u : TangentSpace I x) :
    evalOneForm (c • α) x u = c * evalOneForm α x u := by
  simp only [evalOneForm_def, SetLike.val_smul, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]

theorem smoothCovForm_oneFormToCovForm [IsManifold I ∞ M] (α : SmoothForm I M ℝ 1) :
    SmoothCovForm (I := I) 0 (oneFormToCovForm α) :=
  (SmoothForm.degreeOneEquiv α).contMDiff

/-- Convert a `(0, 2)` bilinear form `Z : BilinForm ℝ (TangentSpace I x)` to `CovForm I M 1 x`. -/
def bilinToCovForm [FiniteDimensional ℝ E] {x : M}
    (Z : BilinForm ℝ (TangentSpace I x)) : CovForm I M 1 x :=
  mlToCovForm 1 (bilinToML Z)

theorem bilinToCovForm_def [FiniteDimensional ℝ E] {x : M}
    (Z : BilinForm ℝ (TangentSpace I x)) :
    bilinToCovForm (I := I) Z = mlToCovForm 1 (bilinToML Z) := by rfl

theorem evalCov_bilinToCovForm [FiniteDimensional ℝ E] {x : M}
    (Z : BilinForm ℝ (TangentSpace I x)) (w : Fin 2 → TangentSpace I x) :
    evalCov I M 1 (bilinToCovForm (I := I) Z) w = Z (w 0) (w 1) := by
  rw [bilinToCovForm_def, evalCov_mlToCovForm, bilinToML_apply]

/-- `CovForm I M 1` section wrapping the metric `g`. -/
def metricCovForm [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) : CovForm I M 1 x :=
  bilinToCovForm (g x).toBilinForm

theorem evalCov_metricCovForm [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (w : Fin 2 → TangentSpace I x) :
    evalCov I M 1 (metricCovForm g x) w = g x (w 0) (w 1) := by
  rw [metricCovForm, evalCov_bilinToCovForm]; rfl

/-- Convert a `(0, 4)` quadrilinear map `T` to `CovForm I M 3 x`. -/
def quadToCovForm [FiniteDimensional ℝ E] {x : M}
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    CovForm I M 3 x :=
  mlToCovForm 3 (quadToML T)

theorem quadToCovForm_def [FiniteDimensional ℝ E] {x : M}
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    quadToCovForm (I := I) T = mlToCovForm 3 (quadToML T) := by rfl

theorem evalCov_quadToCovForm [FiniteDimensional ℝ E] {x : M}
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (w : Fin 4 → TangentSpace I x) :
    evalCov I M 3 (quadToCovForm (I := I) T) w = T (w 0) (w 1) (w 2) (w 3) := by
  rw [quadToCovForm_def, evalCov_mlToCovForm, quadToML_apply]

end SmoothCovFormSec

section CurvatureSigns

variable [IsManifold I ∞ M]

/-- Lower a `(1, 3)` tensor field `B` to a `(0, 4)` multilinear map via `g`. -/
def lower13 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace I x) ℝ :=
  quadToML
    (LinearMap.mk₂ ℝ
      (fun u v ↦ LinearMap.mk₂ ℝ (fun w z ↦ g x (B x u v w) z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp))

@[simp]
theorem lower13_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (w : Fin 4 → TangentSpace I x) :
    lower13 g B x w = g x (B x (w 0) (w 1) (w 2)) (w 3) := by
  rw [lower13, quadToML_apply]; rfl

/-- Generalized curvature tensor predicate (`main.tex` Section 2). -/
def IsGenCurvTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (u v w z : TangentSpace I x),
    (B x u v w + B x v w u + B x w u v = 0) ∧
    (B x u v w + B x v u w = 0) ∧
    (g x (B x u v w) z = g x (B x w z u) v)

theorem isGenCurvTensor_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    IsGenCurvTensor g B ↔
      ∀ (x : M) (u v w z : TangentSpace I x),
        (B x u v w + B x v w u + B x w u v = 0) ∧
        (B x u v w + B x v u w = 0) ∧
        (g x (B x u v w) z = g x (B x w z u) v) := Iff.rfl

/-- Gaussian `(1, 3)` curvature tensor `𝒢(u, v) = u ∧_g v`. -/
def gaussian13 (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (g x).toBilinForm.wedgeEndoBilin

theorem gaussian13_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    gaussian13 g x = (g x).toBilinForm.wedgeEndoBilin := by rfl

@[simp]
theorem gaussian13_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v w : TangentSpace I x) :
    gaussian13 g x u v w = g x v w • u - g x u w • v := by
  simp only [gaussian13_def, wedgeEndoBilin_apply, wedgeEndo_apply]; rfl

/-- Gaussian `(0, 4)` curvature tensor `G = (1/2) g ∧ g`. -/
def gaussian04 (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace I x) ℝ :=
  (1 / 2 : ℝ) • quadToML (kulkarniNomizu (g x).toBilinForm (g x).toBilinForm)

@[simp]
theorem gaussian04_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (w : Fin 4 → TangentSpace I x) :
    gaussian04 g x w =
      (1 / 2 : ℝ) * kulkarniNomizu (g x).toBilinForm (g x).toBilinForm (w 0) (w 1) (w 2) (w 3) := by
  rw [gaussian04, _root_.smul_apply, quadToML_apply, smul_eq_mul]

variable [FiniteDimensional ℝ E] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The paper's `(1, 3)` Riemann curvature tensor (`R = -R_TC`). -/
def paperRiemann (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  -(cov.curvatureTensor x)

theorem paperRiemann_def (x : M) : paperRiemann cov x = -(cov.curvatureTensor x) := by rfl

@[simp]
theorem paperRiemann_apply (x : M) (u v w : TangentSpace I x) :
    paperRiemann cov x u v w = -(cov.curvatureTensor x u v w) := by rfl

/-- The paper's `(0, 4)` Riemann curvature tensor `R(u, v, w, z) = g(R(u, v) w, z)`. -/
def paperRiemann04 (x : M) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace I x) ℝ :=
  lower13 g (paperRiemann cov) x

@[simp]
theorem paperRiemann04_apply (x : M) (w : Fin 4 → TangentSpace I x) :
    paperRiemann04 g cov x w = g x (paperRiemann cov x (w 0) (w 1) (w 2)) (w 3) := by
  rw [paperRiemann04, lower13_apply]

/-- The paper's `(0, 2)` Ricci tensor (`S = -Ric_TC`). -/
def paperRicci (x : M) : BilinForm ℝ (TangentSpace I x) := -(cov.ricciTensor x)

theorem paperRicci_def (x : M) : paperRicci cov x = -(cov.ricciTensor x) := by rfl

@[simp]
theorem paperRicci_apply (x : M) (u v : TangentSpace I x) :
    paperRicci cov x u v = -(cov.ricciTensor x u v) := by rfl

/-- The paper's scalar curvature (`κ = -κ_TC`). -/
def paperScalar (x : M) : ℝ := -(g.scalarCurvature cov x)

theorem paperScalar_def (x : M) : paperScalar g cov x = -(g.scalarCurvature cov x) := by rfl

/-- The paper's Ricci operator `𝓢` (`g(𝓢 u, v) = S(u, v)`). -/
def paperRicciOp (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := -(g.ricciOp cov x)

theorem paperRicciOp_def (x : M) : paperRicciOp g cov x = -(g.ricciOp cov x) := by rfl

@[simp]
theorem apply_paperRicciOp_apply (x : M) (u v : TangentSpace I x) :
    g x (paperRicciOp g cov x u) v = paperRicci cov x u v := by
  rw [paperRicciOp_def, paperRicci_apply, LinearMap.neg_apply, map_neg, _root_.neg_apply,
    g.apply_ricciOp_apply]

/-- The squared Ricci `(0, 2)` tensor `S²(u, v) = S(𝓢 u, v)`. -/
def paperRicciSq (x : M) : BilinForm ℝ (TangentSpace I x) :=
  (paperRicci cov x).compLeft (paperRicciOp g cov x)

theorem paperRicciSq_def (x : M) :
    paperRicciSq g cov x = (paperRicci cov x).compLeft (paperRicciOp g cov x) := by rfl

@[simp]
theorem paperRicciSq_apply (x : M) (u v : TangentSpace I x) :
    paperRicciSq g cov x u v = paperRicci cov x (paperRicciOp g cov x u) v := by rfl

/-- Weyl conformal `(1, 3)` curvature tensor `C`. -/
def weyl13 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let n : ℝ := Module.finrank ℝ E
  let gB : BilinForm ℝ (TangentSpace I x) := (g x).toBilinForm
  let sB : BilinForm ℝ (TangentSpace I x) := paperRicci cov x
  let wedgeGS := sB.wedgeEndoBilin +
    gB.wedgeEndoBilin.compr₂
      ((LinearMap.llcomp ℝ (TangentSpace I x) (TangentSpace I x) (TangentSpace I x))
        (paperRicciOp g cov x))
  paperRiemann cov x - (1 / (n - 2)) • wedgeGS +
    (paperScalar g cov x / ((n - 1) * (n - 2))) • gB.wedgeEndoBilin

theorem weyl13_def (x : M) :
    weyl13 g cov x =
      paperRiemann cov x -
        (1 / ((Module.finrank ℝ E : ℝ) - 2)) •
          ((paperRicci cov x).wedgeEndoBilin +
            (g x).toBilinForm.wedgeEndoBilin.compr₂
              ((LinearMap.llcomp ℝ (TangentSpace I x) (TangentSpace I x) (TangentSpace I x))
                (paperRicciOp g cov x))) +
        (paperScalar g cov x /
          (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))) •
          (g x).toBilinForm.wedgeEndoBilin := by rfl

/-- Weyl conformal `(0, 4)` curvature tensor `C = R - 1/(n-2) g ∧ S + κ/(2(n-1)(n-2)) g ∧ g`. -/
def weyl04 (x : M) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace I x) ℝ :=
  let n : ℝ := Module.finrank ℝ E
  paperRiemann04 g cov x -
    (1 / (n - 2)) • quadToML (kulkarniNomizu (g x).toBilinForm (paperRicci cov x)) +
    (paperScalar g cov x / (2 * (n - 1) * (n - 2))) •
      quadToML (kulkarniNomizu (g x).toBilinForm (g x).toBilinForm)

theorem weyl04_def (x : M) :
    weyl04 g cov x =
      paperRiemann04 g cov x -
        (1 / ((Module.finrank ℝ E : ℝ) - 2)) •
          quadToML (kulkarniNomizu (g x).toBilinForm (paperRicci cov x)) +
        (paperScalar g cov x /
          (2 * ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))) •
          quadToML (kulkarniNomizu (g x).toBilinForm (g x).toBilinForm) := by rfl

@[simp]
theorem weyl04_apply (x : M) (w : Fin 4 → TangentSpace I x) :
    weyl04 g cov x w =
      paperRiemann04 g cov x w -
        (1 / ((Module.finrank ℝ E : ℝ) - 2)) *
          kulkarniNomizu (g x).toBilinForm (paperRicci cov x) (w 0) (w 1) (w 2) (w 3) +
        (paperScalar g cov x /
          (2 * ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))) *
          kulkarniNomizu (g x).toBilinForm (g x).toBilinForm (w 0) (w 1) (w 2) (w 3) := by
  rw [weyl04_def]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, quadToML_apply, smul_eq_mul]

theorem lower13_weyl13 (x : M) (w : Fin 4 → TangentSpace I x) :
    lower13 g (weyl13 g cov) x w = weyl04 g cov x w := by
  simp only [lower13_apply, weyl13, weyl04_apply, paperRiemann04_apply]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.compr₂_apply, LinearMap.llcomp_apply, wedgeEndoBilin_apply, wedgeEndo_apply,
    map_add, map_sub, map_smul, ContinuousLinearMap.toBilinForm_apply, kulkarniNomizu_apply]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  rw [apply_paperRicciOp_apply, apply_paperRicciOp_apply]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Concircular `(1, 3)` curvature tensor `K`. -/
def concircular13 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let n : ℝ := Module.finrank ℝ E
  paperRiemann cov x - (paperScalar g cov x / (n * (n - 1))) • (g x).toBilinForm.wedgeEndoBilin

theorem concircular13_def (x : M) :
    concircular13 g cov x =
      paperRiemann cov x -
        (paperScalar g cov x /
          ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) •
          (g x).toBilinForm.wedgeEndoBilin := by rfl

/-- Concircular `(0, 4)` curvature tensor `K = R - κ/(2n(n-1)) g ∧ g`. -/
def concircular04 (x : M) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace I x) ℝ :=
  let n : ℝ := Module.finrank ℝ E
  paperRiemann04 g cov x -
    (paperScalar g cov x / (2 * n * (n - 1))) •
      quadToML (kulkarniNomizu (g x).toBilinForm (g x).toBilinForm)

theorem concircular04_def (x : M) :
    concircular04 g cov x =
      paperRiemann04 g cov x -
        (paperScalar g cov x /
          (2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) •
          quadToML (kulkarniNomizu (g x).toBilinForm (g x).toBilinForm) := by rfl

@[simp]
theorem concircular04_apply (x : M) (w : Fin 4 → TangentSpace I x) :
    concircular04 g cov x w =
      paperRiemann04 g cov x w -
        (paperScalar g cov x /
          (2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) *
          kulkarniNomizu (g x).toBilinForm (g x).toBilinForm (w 0) (w 1) (w 2) (w 3) := by
  rw [concircular04_def]
  simp only [_root_.sub_apply, _root_.smul_apply, quadToML_apply, smul_eq_mul]

theorem lower13_concircular13 (x : M) (w : Fin 4 → TangentSpace I x) :
    lower13 g (concircular13 g cov) x w = concircular04 g cov x w := by
  simp only [lower13_apply, concircular13, concircular04_apply, paperRiemann04_apply]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, wedgeEndoBilin_apply,
    wedgeEndo_apply, map_sub, map_smul, ContinuousLinearMap.toBilinForm_apply,
    kulkarniNomizu_apply]
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Conharmonic `(1, 3)` curvature tensor `conh(R)`. -/
def conharmonic13 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let n : ℝ := Module.finrank ℝ E
  let gB : BilinForm ℝ (TangentSpace I x) := (g x).toBilinForm
  let sB : BilinForm ℝ (TangentSpace I x) := paperRicci cov x
  let wedgeGS := sB.wedgeEndoBilin +
    gB.wedgeEndoBilin.compr₂
      ((LinearMap.llcomp ℝ (TangentSpace I x) (TangentSpace I x) (TangentSpace I x))
        (paperRicciOp g cov x))
  paperRiemann cov x - (1 / (n - 2)) • wedgeGS

theorem conharmonic13_def (x : M) :
    conharmonic13 g cov x =
      paperRiemann cov x -
        (1 / ((Module.finrank ℝ E : ℝ) - 2)) •
          ((paperRicci cov x).wedgeEndoBilin +
            (g x).toBilinForm.wedgeEndoBilin.compr₂
              ((LinearMap.llcomp ℝ (TangentSpace I x) (TangentSpace I x) (TangentSpace I x))
                (paperRicciOp g cov x))) := by rfl

/-- Conharmonic `(0, 4)` curvature tensor `conh(R) = R - 1/(n-2) g ∧ S`. -/
def conharmonic04 (x : M) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace I x) ℝ :=
  let n : ℝ := Module.finrank ℝ E
  paperRiemann04 g cov x -
    (1 / (n - 2)) • quadToML (kulkarniNomizu (g x).toBilinForm (paperRicci cov x))

theorem conharmonic04_def (x : M) :
    conharmonic04 g cov x =
      paperRiemann04 g cov x -
        (1 / ((Module.finrank ℝ E : ℝ) - 2)) •
          quadToML (kulkarniNomizu (g x).toBilinForm (paperRicci cov x)) := by rfl

@[simp]
theorem conharmonic04_apply (x : M) (w : Fin 4 → TangentSpace I x) :
    conharmonic04 g cov x w =
      paperRiemann04 g cov x w -
        (1 / ((Module.finrank ℝ E : ℝ) - 2)) *
          kulkarniNomizu (g x).toBilinForm (paperRicci cov x) (w 0) (w 1) (w 2) (w 3) := by
  rw [conharmonic04_def]
  simp only [_root_.sub_apply, _root_.smul_apply, quadToML_apply, smul_eq_mul]

theorem lower13_conharmonic13 (x : M) (w : Fin 4 → TangentSpace I x) :
    lower13 g (conharmonic13 g cov) x w = conharmonic04 g cov x w := by
  simp only [lower13_apply, conharmonic13, conharmonic04_apply, paperRiemann04_apply]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.compr₂_apply, LinearMap.llcomp_apply, wedgeEndoBilin_apply, wedgeEndo_apply,
    map_add, map_sub, map_smul, ContinuousLinearMap.toBilinForm_apply, kulkarniNomizu_apply]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  rw [apply_paperRicciOp_apply, apply_paperRicciOp_apply]
  ring

/-- Weyl projective `(1, 3)` curvature tensor `P(X,Y) = R(X,Y) - 1/(n-1) (X ∧_S Y)`
(using the trace-free factor `1/(n-1)` matching Examples 5.2 and 5.4). -/
def projective13 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.projectiveCurvature (Module.finrank ℝ E : ℝ) (paperRiemann cov x) (paperRicci cov x)

theorem projective13_def (x : M) :
    projective13 cov x =
      LinearMap.projectiveCurvature (Module.finrank ℝ E : ℝ)
        (paperRiemann cov x) (paperRicci cov x) := by rfl

@[simp]
theorem projective13_apply (x : M) (u v w : TangentSpace I x) :
    projective13 cov x u v w =
      paperRiemann cov x u v w -
        ((Module.finrank ℝ E : ℝ) - 1)⁻¹ •
          (paperRicci cov x v w • u - paperRicci cov x u w • v) := by
  rw [projective13, LinearMap.projectiveCurvature_apply]

/-- Lowered `(0, 4)` Weyl projective curvature tensor `P(u, v, w, z) = g(P(u, v) w, z)`. -/
def projective04 (x : M) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace I x) ℝ :=
  lower13 g (projective13 cov) x

theorem projective04_def (x : M) :
    projective04 g cov x = lower13 g (projective13 cov) x := by rfl

@[simp]
theorem projective04_apply (x : M) (w : Fin 4 → TangentSpace I x) :
    projective04 g cov x w =
      paperRiemann04 g cov x w -
        ((Module.finrank ℝ E : ℝ) - 1)⁻¹ *
          (paperRicci cov x (w 1) (w 2) * g x (w 0) (w 3) -
           paperRicci cov x (w 0) (w 2) * g x (w 1) (w 3)) := by
  simp only [projective04, lower13_apply, projective13_apply, map_sub, map_smul,
    _root_.sub_apply, _root_.smul_apply, smul_eq_mul, paperRiemann04_apply]

theorem lower13_projective13 (x : M) (w : Fin 4 → TangentSpace I x) :
    lower13 g (projective13 cov) x w = projective04 g cov x w := by rfl

/-- `CovForm I M 3` section wrapping `paperRiemann04`. -/
def paperRiemann04CovForm (x : M) : CovForm I M 3 x :=
  mlToCovForm 3 (paperRiemann04 g cov x)

theorem evalCov_paperRiemann04CovForm (x : M) (w : Fin 4 → TangentSpace I x) :
    evalCov I M 3 (paperRiemann04CovForm g cov x) w = paperRiemann04 g cov x w := by
  rw [paperRiemann04CovForm, evalCov_mlToCovForm]

/-- `CovForm I M 1` section wrapping `paperRicci`. -/
def paperRicciCovForm (x : M) : CovForm I M 1 x :=
  bilinToCovForm (paperRicci cov x)

theorem evalCov_paperRicciCovForm (x : M) (w : Fin 2 → TangentSpace I x) :
    evalCov I M 1 (paperRicciCovForm cov x) w = paperRicci cov x (w 0) (w 1) := by
  rw [paperRicciCovForm, evalCov_bilinToCovForm]

/-- `CovForm I M 3` section wrapping `weyl04`. -/
def weyl04CovForm (x : M) : CovForm I M 3 x :=
  mlToCovForm 3 (weyl04 g cov x)

theorem evalCov_weyl04CovForm (x : M) (w : Fin 4 → TangentSpace I x) :
    evalCov I M 3 (weyl04CovForm g cov x) w = weyl04 g cov x w := by
  rw [weyl04CovForm, evalCov_mlToCovForm]

/-- `CovForm I M 3` section wrapping `concircular04`. -/
def concircular04CovForm (x : M) : CovForm I M 3 x :=
  mlToCovForm 3 (concircular04 g cov x)

theorem evalCov_concircular04CovForm (x : M) (w : Fin 4 → TangentSpace I x) :
    evalCov I M 3 (concircular04CovForm g cov x) w = concircular04 g cov x w := by
  rw [concircular04CovForm, evalCov_mlToCovForm]

/-- `CovForm I M 3` section wrapping `conharmonic04`. -/
def conharmonic04CovForm (x : M) : CovForm I M 3 x :=
  mlToCovForm 3 (conharmonic04 g cov x)

theorem evalCov_conharmonic04CovForm (x : M) (w : Fin 4 → TangentSpace I x) :
    evalCov I M 3 (conharmonic04CovForm g cov x) w = conharmonic04 g cov x w := by
  rw [conharmonic04CovForm, evalCov_mlToCovForm]

/-- `CovForm I M 3` section wrapping `projective04`. -/
def projective04CovForm (x : M) : CovForm I M 3 x :=
  mlToCovForm 3 (projective04 g cov x)

theorem evalCov_projective04CovForm (x : M) (w : Fin 4 → TangentSpace I x) :
    evalCov I M 3 (projective04CovForm g cov x) w = projective04 g cov x w := by
  rw [projective04CovForm, evalCov_mlToCovForm]

end CurvatureSigns

end ManifoldCurvature

end Papers.arxiv_1405_2181
