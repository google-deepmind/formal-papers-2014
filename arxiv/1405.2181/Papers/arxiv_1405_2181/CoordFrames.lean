module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Ryszard Deszcz, Marian
   Hotloś, Jan Jełowicki, Haradhan Kundu, "On pseudosymmetric manifolds", arXiv:1405.2181v2,
   https://arxiv.org/abs/1405.2181, DOI: https://doi.org/10.5486/PMD.2015.7057. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1405_2181.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Coordinate Frames, Forms, and Metrics on Open Sets of `ℝⁿ` (`arXiv:1405.2181v2`)

Provides smoothness lemmas for curvature tensors and scalar curvature, general propositions on
Roter-type and conformally flat semi-Riemannian manifolds, and reusable coordinate basis,
differential-form, tensor, metric, and Levi-Civita connection constructors on open submanifolds
`U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))` under standard Lean axioms.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter LinearMap Manifold Set TopologicalSpace
open VectorField
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply)
open LinearMap (BilinForm)
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

/-! ### 1. Curvature Smoothness and General Roter / Conformally Flat Propositions -/

section RoterAndSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The metric `(0, 2)` tensor field `metricCovForm g` is smooth. -/
theorem smoothCovForm_metricCovForm : SmoothCovForm (I := I) 1 (metricCovForm g) := by
  rw [smoothCovForm_iff]; intro W hW x
  have hfun : (fun y ↦ evalCov I M 1 (metricCovForm g y) (fun i ↦ W i y)) =
      fun y ↦ g y (W 0 y) (W 1 y) := funext fun y ↦ evalCov_metricCovForm g y (fun i ↦ W i y)
  rw [hfun]
  simpa [contMDiffAt_section_iff] using (g.contMDiff x).clm_bundle_apply₂ (hW 0 x) (hW 1 x)

private theorem smoothCovForm_riemann04 :
    SmoothCovForm (I := I) 3 (paperRiemann04CovForm g cov) := by
  rw [smoothCovForm_iff]; intro W hW x
  have hR := cov.contMDiff_curvatureOperator (hW 0) (hW 1) (hW 2)
  have hfun : (fun y ↦ evalCov I M 3 (paperRiemann04CovForm g cov y) (fun i ↦ W i y)) =
      fun y ↦ -(g y (cov.curvatureOperator (W 0) (W 1) (W 2) y) (W 3 y)) := funext fun y ↦ by
    rw [evalCov_paperRiemann04CovForm, paperRiemann04_apply, paperRiemann_apply,
      curvatureTensor_apply cov y (hW 0) (hW 1) (hW 2), map_neg, _root_.neg_apply]
  rw [hfun]
  have hgW : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ g y (cov.curvatureOperator (W 0) (W 1) (W 2) y) (W 3 y)) x := by
    simpa [contMDiffAt_section_iff] using (g.contMDiff x).clm_bundle_apply₂ (hR x) (hW 3 x)
  exact hgW.neg

private theorem smoothCovForm_ricci : SmoothCovForm (I := I) 1 (paperRicciCovForm cov) := by
  rw [smoothCovForm_iff]; intro W hW x
  have hfun : (fun y ↦ evalCov I M 1 (paperRicciCovForm cov y) (fun i ↦ W i y)) =
      fun y ↦ -(cov.ricciTensor y (W 0 y) (W 1 y)) :=
    funext fun y ↦ by rw [evalCov_paperRicciCovForm, paperRicci_apply]
  rw [hfun]; exact (cov.contMDiffAt_ricciTensor_apply (hW 0 x) (hW 1 x)).neg

/-- Applying `paperRicciOp g cov` to a smooth vector field yields a smooth vector field. -/
theorem contMDiff_paperRicciOp_apply {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% (fun y ↦ paperRicciOp g cov y (V y))) := by
  have hcov0 : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 0)) ∞
      (covFormSection I M 0 (fun y ↦ paperRicciCovForm cov y (V y))) := by
    rw [contMDiff_covForm_iff]; intro W hW
    have h1 := (smoothCovForm_iff 1 (paperRicciCovForm cov)).mp (smoothCovForm_ricci cov)
      ![V, W 0] (fun i ↦ by fin_cases i <;> simp [hV, hW 0])
    have hfun : (fun y ↦ evalCov I M 0 (paperRicciCovForm cov y (V y)) (fun i ↦ W i y)) =
        fun y ↦ evalCov I M 1 (paperRicciCovForm cov y) (fun i ↦ ![V, W 0] i y) :=
      funext fun y ↦ by rw [evalCov_succ, evalCov_zero, evalCov_zero]; rfl
    rwa [hfun]
  have heq : (fun y ↦ TotalSpace.mk' E y (paperRicciOp g cov y (V y))) =
      fun y ↦ TotalSpace.mk' E y
        (g.sharp y (paperRicciCovForm cov y (V y) : Module.Dual ℝ (TangentSpace I y))) := by
    funext y; congr 1; rw [g.eq_sharp_iff]; intro w
    rw [apply_paperRicciOp_apply, ContinuousLinearMap.coe_coe]
    have hw := evalCov_paperRicciCovForm cov y ![V y, w]
    rw [evalCov_succ, evalCov_zero] at hw; exact hw.symm
  change ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (paperRicciOp g cov y (V y)))
  rw [heq]; exact g.contMDiff_sharp le_rfl hcov0

/-- The scalar curvature `paperScalar g cov` is smooth on `M`. -/
theorem contMDiff_paperScalar : ContMDiff I 𝓘(ℝ) ∞ (paperScalar g cov) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x₀; let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  let b := Module.finBasis ℝ E
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hnhds : e.baseSet ∈ 𝓝 x₀ := e.open_baseSet.mem_nhds hx₀
  obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hnhds).mem_iff.mp hnhds
  let X (k : Fin (Module.finrank ℝ E)) : Π y : M, TangentSpace I y :=
    (ρ : M → ℝ) • Riemannian.Tensor.chartLocalFrame (I := I) x₀ k
  have hSX (k : Fin (Module.finrank ℝ E)) := contMDiff_paperRicciOp_apply g cov
    (ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ
      (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) x₀ k))
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ k, e.localFrameCoeff I b k y (paperRicciOp g cov y (X k y))) x₀ :=
    ContMDiffAt.sum fun k _ ↦ contMDiffAt_localFrameCoeff b hx₀ (hSX k x₀) k
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [ρ.eventuallyEq_one, hnhds] with y hρy hy
  have hsource : (chartAt H x₀).source = e.baseSet :=
    (TangentBundle.trivializationAt_baseSet (I := I) x₀).symm
  have hXy (k : Fin (Module.finrank ℝ E)) : X k y = e.basisAt b hy k := by
    simp only [X, Pi.smul_apply', hρy, Pi.one_apply, one_smul]
    exact Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source (I := I) x₀ (hsource ▸ hy) k
  rw [paperScalar_def, g.scalarCurvature_eq_trace_ricciOp cov y]
  have hneg : -(LinearMap.trace ℝ (TangentSpace I y) (g.ricciOp cov y)) =
      LinearMap.trace ℝ (TangentSpace I y) (paperRicciOp g cov y) := by
    rw [paperRicciOp_def, map_neg]
  rw [hneg, LinearMap.trace_eq_matrix_trace ℝ (e.basisAt b hy)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← hXy k, e.localFrameCoeff_apply_of_mem_baseSet b hy
      (fun z ↦ paperRicciOp g cov z (X k z)) k]

private theorem smoothCovForm_bilin_metric :
    SmoothCovForm (I := I) 1 (fun x ↦ bilinToCovForm (g x).toBilinForm) := by
  have heq : (fun x ↦ bilinToCovForm (I := I) (g x).toBilinForm) = metricCovForm g :=
    funext fun x ↦ covForm_ext I M 1 fun w ↦ by
      rw [evalCov_bilinToCovForm, evalCov_metricCovForm]; rfl
  rw [heq]; exact smoothCovForm_metricCovForm g

private theorem smoothCovForm_bilin_paperRicci :
    SmoothCovForm (I := I) 1 (fun x ↦ bilinToCovForm (paperRicci cov x)) := by
  have heq : (fun x ↦ bilinToCovForm (I := I) (paperRicci cov x)) = paperRicciCovForm cov :=
    funext fun x ↦ covForm_ext I M 1 fun w ↦ by
      rw [evalCov_bilinToCovForm, evalCov_paperRicciCovForm]
  rw [heq]; exact smoothCovForm_ricci cov

private theorem smoothCovForm_kulkarniNomizu {A B : (x : M) → BilinForm ℝ (TangentSpace I x)}
    (hA : SmoothCovForm (I := I) 1 (fun x ↦ bilinToCovForm (A x)))
    (hB : SmoothCovForm (I := I) 1 (fun x ↦ bilinToCovForm (B x))) :
    SmoothCovForm (I := I) 3 (fun x ↦ quadToCovForm (kulkarniNomizu (A x) (B x))) := by
  rw [smoothCovForm_iff] at hA hB ⊢; intro W hW
  have hpair (i j : Fin 4) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ A y (W i y) (W j y)) ∧
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ B y (W i y) (W j y)) := by
    have hAi := hA ![W i, W j] (fun s ↦ by fin_cases s <;> simp [hW])
    have hBi := hB ![W i, W j] (fun s ↦ by fin_cases s <;> simp [hW])
    simp only [evalCov_bilinToCovForm, Matrix.cons_val_zero, Matrix.cons_val_one] at hAi hBi
    exact ⟨hAi, hBi⟩
  have hfun : (fun y ↦ evalCov I M 3 (quadToCovForm (kulkarniNomizu (A y) (B y)))
        (fun i ↦ W i y)) =
      fun y ↦ A y (W 0 y) (W 3 y) * B y (W 1 y) (W 2 y) +
        A y (W 1 y) (W 2 y) * B y (W 0 y) (W 3 y) -
        A y (W 0 y) (W 2 y) * B y (W 1 y) (W 3 y) -
        A y (W 1 y) (W 3 y) * B y (W 0 y) (W 2 y) :=
    funext fun y ↦ by rw [evalCov_quadToCovForm, kulkarniNomizu_apply]
  rw [hfun]
  exact (((((hpair 0 3).1.mul (hpair 1 2).2).add ((hpair 1 2).1.mul (hpair 0 3).2)).sub
    ((hpair 0 2).1.mul (hpair 1 3).2)).sub ((hpair 1 3).1.mul (hpair 0 2).2))

/-- The `(0, 4)` Weyl conformal curvature section `weyl04CovForm g cov` is smooth. -/
theorem smoothCovForm_weyl04CovForm : SmoothCovForm (I := I) 3 (weyl04CovForm g cov) := by
  have hgS := smoothCovForm_kulkarniNomizu (smoothCovForm_bilin_metric g)
    (smoothCovForm_bilin_paperRicci cov)
  have hgg := smoothCovForm_kulkarniNomizu (smoothCovForm_bilin_metric g)
    (smoothCovForm_bilin_metric g)
  let c₁ : ℝ := 1 / ((Module.finrank ℝ E : ℝ) - 2)
  let c₂ : ℝ := (2 * ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))⁻¹
  have heq : weyl04CovForm g cov = fun x ↦
      paperRiemann04CovForm g cov x -
        c₁ • quadToCovForm (kulkarniNomizu (g x).toBilinForm (paperRicci cov x)) +
        (paperScalar g cov x * c₂) •
          quadToCovForm (kulkarniNomizu (g x).toBilinForm (g x).toBilinForm) :=
    funext fun x ↦ covForm_ext I M 3 fun w ↦ by
      rw [evalCov_weyl04CovForm, weyl04_apply, evalCov_add I M 3, evalCov_sub I M 3,
        evalCov_smul I M 3, evalCov_smul I M 3, evalCov_paperRiemann04CovForm,
        evalCov_quadToCovForm, evalCov_quadToCovForm]
      simp only [c₁, c₂, div_eq_mul_inv]
  rw [heq]
  exact smoothCovForm_add 3
    (smoothCovForm_sub 3 (smoothCovForm_riemann04 g cov) (smoothCovForm_smul 3 c₁ hgS))
    (smoothCovForm_smul_fun 3 ((contMDiff_paperScalar g cov).mul contMDiff_const) hgg)

/-- The `(0, 4)` concircular curvature section `concircular04CovForm g cov` is smooth. -/
theorem smoothCovForm_concircular04CovForm :
    SmoothCovForm (I := I) 3 (concircular04CovForm g cov) := by
  have hgg := smoothCovForm_kulkarniNomizu (smoothCovForm_bilin_metric g)
    (smoothCovForm_bilin_metric g)
  let c : ℝ := (2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))⁻¹
  have heq : concircular04CovForm g cov = fun x ↦
      paperRiemann04CovForm g cov x -
        (paperScalar g cov x * c) •
          quadToCovForm (kulkarniNomizu (g x).toBilinForm (g x).toBilinForm) :=
    funext fun x ↦ covForm_ext I M 3 fun w ↦ by
      rw [evalCov_concircular04CovForm, concircular04_apply, evalCov_sub I M 3,
        evalCov_smul I M 3, evalCov_paperRiemann04CovForm, evalCov_quadToCovForm]
      simp only [c, div_eq_mul_inv]
  rw [heq]
  exact smoothCovForm_sub 3 (smoothCovForm_riemann04 g cov)
    (smoothCovForm_smul_fun 3 ((contMDiff_paperScalar g cov).mul contMDiff_const) hgg)

/-- The `(0, 4)` conharmonic curvature section `conharmonic04CovForm g cov` is smooth. -/
theorem smoothCovForm_conharmonic04CovForm :
    SmoothCovForm (I := I) 3 (conharmonic04CovForm g cov) := by
  have hgS := smoothCovForm_kulkarniNomizu (smoothCovForm_bilin_metric g)
    (smoothCovForm_bilin_paperRicci cov)
  have heq : conharmonic04CovForm g cov = fun x ↦
      paperRiemann04CovForm g cov x -
        (1 / ((Module.finrank ℝ E : ℝ) - 2)) •
          quadToCovForm (kulkarniNomizu (g x).toBilinForm (paperRicci cov x)) :=
    funext fun x ↦ covForm_ext I M 3 fun w ↦ by
      rw [evalCov_conharmonic04CovForm, conharmonic04_apply, evalCov_sub I M 3,
        evalCov_smul I M 3, evalCov_paperRiemann04CovForm, evalCov_quadToCovForm]
  rw [heq]
  exact smoothCovForm_sub 3 (smoothCovForm_riemann04 g cov)
    (smoothCovForm_smul 3 (1 / ((Module.finrank ℝ E : ℝ) - 2)) hgS)

/-- The `(0, 4)` Weyl projective curvature section `projective04CovForm g cov` is smooth. -/
theorem smoothCovForm_projective04CovForm :
    SmoothCovForm (I := I) 3 (projective04CovForm g cov) := by
  rw [smoothCovForm_iff]; intro W hW
  have hR := (smoothCovForm_iff 3 (paperRiemann04CovForm g cov)).mp
    (smoothCovForm_riemann04 g cov) W hW
  have hS12 := (smoothCovForm_iff 1 (paperRicciCovForm cov)).mp
    (smoothCovForm_ricci cov) ![W 1, W 2] (fun s ↦ by fin_cases s <;> simp [hW])
  have hS02 := (smoothCovForm_iff 1 (paperRicciCovForm cov)).mp
    (smoothCovForm_ricci cov) ![W 0, W 2] (fun s ↦ by fin_cases s <;> simp [hW])
  have hg03 := (smoothCovForm_iff 1 (metricCovForm g)).mp
    (smoothCovForm_metricCovForm g) ![W 0, W 3] (fun s ↦ by fin_cases s <;> simp [hW])
  have hg13 := (smoothCovForm_iff 1 (metricCovForm g)).mp
    (smoothCovForm_metricCovForm g) ![W 1, W 3] (fun s ↦ by fin_cases s <;> simp [hW])
  simp only [evalCov_paperRiemann04CovForm, evalCov_paperRicciCovForm, evalCov_metricCovForm,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hR hS12 hS02 hg03 hg13
  have hfun : (fun y ↦ evalCov I M 3 (projective04CovForm g cov y) (fun i ↦ W i y)) =
      fun y ↦ paperRiemann04 g cov y (fun i ↦ W i y) -
        ((Module.finrank ℝ E : ℝ) - 1)⁻¹ *
          (paperRicci cov y (W 1 y) (W 2 y) * g y (W 0 y) (W 3 y) -
            paperRicci cov y (W 0 y) (W 2 y) * g y (W 1 y) (W 3 y)) :=
    funext fun y ↦ by rw [evalCov_projective04CovForm, projective04_apply]
  rw [hfun]; exact hR.sub (contMDiff_const.mul ((hS12.mul hg03).sub (hS02.mul hg13)))

variable {g cov}

/-- Every Roter-type semi-Riemannian manifold is of generalized Roter type. -/
theorem IsRoterType.isGenRoterType (h : IsRoterType g cov) : IsGenRoterType g cov := by
  rw [isRoterType_iff] at h; rcases h with ⟨N₁, N₂, N₃, hN₁, hN₂, hN₃, hR⟩
  rw [isGenRoterType_iff]
  refine ⟨N₃, fun _ ↦ 0, N₂, fun _ ↦ 0, N₁, fun _ ↦ 0,
    hN₃, contMDiff_const, hN₂, contMDiff_const, hN₁, contMDiff_const, fun x w ↦ ?_⟩
  rw [hR x w]; ring

/-- At any point where `weyl04 = 0`, `paperRiemann04` decomposes into `g ∧ S` and `g ∧ g`. -/
theorem paperRiemann04_eq_of_weyl04_eq_zero {x : M} (hW : weyl04 g cov x = 0)
    (w : Fin 4 → TangentSpace I x) :
    paperRiemann04 g cov x w =
      (1 / ((Module.finrank ℝ E : ℝ) - 2)) *
        kulkarniNomizu (g x).toBilinForm (paperRicci cov x) (w 0) (w 1) (w 2) (w 3) -
      (paperScalar g cov x /
        (2 * ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))) *
        kulkarniNomizu (g x).toBilinForm (g x).toBilinForm (w 0) (w 1) (w 2) (w 3) := by
  have hw0 : weyl04 g cov x w = 0 := by rw [hW]; rfl
  rw [weyl04_apply] at hw0; linarith

/-- Every semi-Riemannian manifold with vanishing Weyl curvature tensor (`weyl04 = 0`, in
particular every conformally flat manifold of dimension at least `4`) is of Roter type. -/
theorem isRoterType_of_weyl04_eq_zero (hW : ∀ x : M, weyl04 g cov x = 0) :
    IsRoterType g cov := by
  rw [isRoterType_iff]
  let c₁ : ℝ := (2 * ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2))⁻¹
  let c₂ : ℝ := 1 / ((Module.finrank ℝ E : ℝ) - 2)
  refine ⟨fun x ↦ -(paperScalar g cov x * c₁), fun _ ↦ c₂, fun _ ↦ 0,
    ((contMDiff_paperScalar g cov).mul contMDiff_const).neg, contMDiff_const, contMDiff_const,
    fun x w ↦ ?_⟩
  rw [paperRiemann04_eq_of_weyl04_eq_zero (hW x) w]; simp only [c₁, c₂, div_eq_mul_inv]; ring

end RoterAndSmoothness

/-! ### 2. Coordinate Basis, Calculus, and Extensionality on Open Submanifolds of `ℝⁿ` -/

/-- Euclidean coordinate space `ℝⁿ` modeled by `EuclideanSpace ℝ (Fin n)`. -/
abbrev Eucl (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

section OpenSubmanifoldBasis

variable {n : ℕ} (U : TopologicalSpace.Opens (Eucl n))

/-- The `i`-th standard coordinate vector field `∂_i` on an open submanifold `U ⊆ ℝⁿ`. -/
def coordVec (i : Fin n) (x : U) : TangentSpace 𝓘(ℝ, Eucl n) x :=
  EuclideanSpace.single i (1 : ℝ)

/-- Definitional formula for `coordVec`. -/
theorem coordVec_def (i : Fin n) (x : U) :
    coordVec U i x = (EuclideanSpace.single i (1 : ℝ) : Eucl n) := by rfl

/-- Applying `tangentSpaceOpenEquiv` to `coordVec U i x` gives `EuclideanSpace.single i 1`. -/
theorem tangentSpaceOpenEquiv_coordVec (i : Fin n) (x : U) :
    tangentSpaceOpenEquiv (I := 𝓘(ℝ, Eucl n)) x (coordVec U i x) =
      EuclideanSpace.single i (1 : ℝ) := by
  rw [tangentSpaceOpenEquiv_apply]; rfl

/-- Continuous linear functional extracting the `i`-th coordinate of a tangent vector at `x : U`. -/
def coordProj (i : Fin n) (x : U) : TangentSpace 𝓘(ℝ, Eucl n) x →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ)

/-- Definitional formula for `coordProj`. -/
theorem coordProj_def (i : Fin n) (x : U) :
    coordProj U i x = (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ) := by rfl

/-- Coordinate projection of a coordinate vector field is the Kronecker delta. -/
@[simp]
theorem coordProj_coordVec (i j : Fin n) (x : U) :
    coordProj U i x (coordVec U j x) = if j = i then 1 else 0 := by
  change (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ)) =
    if j = i then 1 else 0
  simp [eq_comm]

/-- Standard coordinate basis `(∂_0, ..., ∂_{n-1})` of `TangentSpace 𝓘(ℝ, Eucl n) x`. -/
def coordBasis (x : U) : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, Eucl n) x) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- The `i`-th vector of `coordBasis U x` is `coordVec U i x`. -/
@[simp]
theorem coordBasis_apply (x : U) (i : Fin n) : coordBasis U x i = coordVec U i x := by
  change (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i = EuclideanSpace.single i (1 : ℝ); simp

/-- Coordinates in `coordBasis U x` are given by `coordProj U i x`. -/
@[simp]
theorem coordBasis_repr_apply (x : U) (v : TangentSpace 𝓘(ℝ, Eucl n) x) (i : Fin n) :
    (coordBasis U x).repr v i = coordProj U i x v := by
  change ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr (v : Eucl n)) i =
    (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ) (v : Eucl n)
  exact EuclideanSpace.basisFun_repr (Fin n) ℝ (v : Eucl n) i

/-- Expansion of any tangent vector in `coordBasis U x`. -/
theorem sum_coordProj_smul_coordVec (x : U) (v : TangentSpace 𝓘(ℝ, Eucl n) x) :
    ∑ i : Fin n, coordProj U i x v • coordVec U i x = v := by
  simpa only [coordBasis_repr_apply, coordBasis_apply] using (coordBasis U x).sum_repr v

/-- Two tangent vectors at `x : U` are equal iff all their `coordProj` coordinates agree. -/
theorem tangentVec_ext_coordProj {x : U} {u v : TangentSpace 𝓘(ℝ, Eucl n) x}
    (h : ∀ i : Fin n, coordProj U i x u = coordProj U i x v) : u = v := by
  rw [← sum_coordProj_smul_coordVec U x u, ← sum_coordProj_smul_coordVec U x v]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- Two linear maps out of `T_x U` are equal iff they agree on `coordVec U i x`. -/
theorem linearMap_ext_coordVec {F : Type*} [AddCommGroup F] [Module ℝ F] {x : U}
    {L₁ L₂ : TangentSpace 𝓘(ℝ, Eucl n) x →ₗ[ℝ] F}
    (h : ∀ i : Fin n, L₁ (coordVec U i x) = L₂ (coordVec U i x)) : L₁ = L₂ :=
  (coordBasis U x).ext fun i ↦ by simpa only [coordBasis_apply] using h i

/-- Two bilinear forms on `T_x U` are equal iff they agree on all `(coordVec i, coordVec j)`. -/
theorem bilinForm_ext_coordVec {x : U} {B₁ B₂ : BilinForm ℝ (TangentSpace 𝓘(ℝ, Eucl n) x)}
    (h : ∀ i j : Fin n, B₁ (coordVec U i x) (coordVec U j x) =
      B₂ (coordVec U i x) (coordVec U j x)) : B₁ = B₂ :=
  linearMap_ext_coordVec U fun i ↦ linearMap_ext_coordVec U fun j ↦ h i j

/-- Two multilinear maps on `Fin k → T_x U` are equal iff they agree on coordinate basis tuples. -/
theorem multilinearMap_ext_coordVec {k : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] {x : U}
    {S T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, Eucl n) x) F}
    (h : ∀ idx : Fin k → Fin n,
      S (fun s ↦ coordVec U (idx s) x) = T (fun s ↦ coordVec U (idx s) x)) : S = T :=
  Module.Basis.ext_multilinear (fun _ ↦ coordBasis U x) fun idx ↦ by
    simpa only [coordBasis_apply] using h idx

/-- A multilinear map on `Fin k → T_x U` vanishes iff it vanishes on coordinate basis tuples. -/
theorem multilinearMap_eq_zero_iff_coordVec {k : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    {x : U} (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace 𝓘(ℝ, Eucl n) x) F) :
    T = 0 ↔ ∀ idx : Fin k → Fin n, T (fun s ↦ coordVec U (idx s) x) = 0 :=
  ⟨fun hT _ ↦ by rw [hT]; rfl, fun h ↦ multilinearMap_ext_coordVec U h⟩

/-- Two `Fin 2` multilinear maps at `x : U` agree iff they agree on `![coordVec i, coordVec j]`. -/
theorem multilinearMap_fin2_ext_coordVec {F : Type*} [AddCommGroup F] [Module ℝ F] {x : U}
    {S T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ TangentSpace 𝓘(ℝ, Eucl n) x) F}
    (h : ∀ i j : Fin n, S ![coordVec U i x, coordVec U j x] =
      T ![coordVec U i x, coordVec U j x]) : S = T :=
  multilinearMap_ext_coordVec U fun idx ↦ by
    rw [show (fun s : Fin 2 ↦ coordVec U (idx s) x) =
      ![coordVec U (idx 0) x, coordVec U (idx 1) x] by ext s; fin_cases s <;> rfl]
    exact h (idx 0) (idx 1)

/-- Two `Fin 4` multilinear maps at `x : U` agree iff they agree on basis `4`-tuples. -/
theorem multilinearMap_fin4_ext_coordVec {F : Type*} [AddCommGroup F] [Module ℝ F] {x : U}
    {S T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace 𝓘(ℝ, Eucl n) x) F}
    (h : ∀ i j k l : Fin n,
      S ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] =
      T ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x]) : S = T :=
  multilinearMap_ext_coordVec U fun idx ↦ by
    rw [show (fun s : Fin 4 ↦ coordVec U (idx s) x) =
      ![coordVec U (idx 0) x, coordVec U (idx 1) x, coordVec U (idx 2) x, coordVec U (idx 3) x]
      by ext s; fin_cases s <;> rfl]
    exact h (idx 0) (idx 1) (idx 2) (idx 3)

/-- Two `CovForm` tensors at `x : U` agree iff their evaluations agree on coordinate tuples. -/
theorem covForm_ext_coordVec (p : ℕ) {x : U} {S T : CovForm 𝓘(ℝ, Eucl n) U p x}
    (h : ∀ idx : Fin (p + 1) → Fin n,
      evalCov 𝓘(ℝ, Eucl n) U p S (fun s ↦ coordVec U (idx s) x) =
      evalCov 𝓘(ℝ, Eucl n) U p T (fun s ↦ coordVec U (idx s) x)) : S = T := by
  have hml : toMultilinear 𝓘(ℝ, Eucl n) U p S = toMultilinear 𝓘(ℝ, Eucl n) U p T :=
    multilinearMap_ext_coordVec U fun idx ↦ by simpa only [toMultilinear_apply] using h idx
  exact covForm_ext 𝓘(ℝ, Eucl n) U p fun w ↦ by
    simpa only [toMultilinear_apply] using DFunLike.congr_fun hml w

/-- `i`-th partial derivative of `f : Eucl n → ℝ` at `x : Eucl n`. -/
def coordDeriv (f : Eucl n → ℝ) (i : Fin n) (x : Eucl n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- Definitional formula for `coordDeriv`. -/
theorem coordDeriv_def (f : Eucl n → ℝ) (i : Fin n) (x : Eucl n) :
    coordDeriv f i x = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Restricting a `ContDiffOn ℝ m f U.1` scalar function to `U` yields a `ContMDiff` function. -/
theorem contMDiff_restrict_opens {m : ℕ∞ω} {f : Eucl n → ℝ} (hf : ContDiffOn ℝ m f U.1) :
    ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) m (fun y : U ↦ f y.1) :=
  fun x ↦ contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr
    (hf.contDiffAt (U.2.mem_nhds x.2)))

theorem diffAt_opens {f : Eucl n → ℝ} (hf : ContDiffOn ℝ ∞ f U.1) (x : U) :
    DifferentiableAt ℝ f x.1 :=
  (hf.contDiffAt (U.2.mem_nhds x.2)).differentiableAt (by simp)

/-- Directional derivative `mvfderiv` of a restricted function along `coordVec U i x`. -/
theorem mvfderiv_restrict_coordVec {f : Eucl n → ℝ} {x : U}
    (hf : DifferentiableAt ℝ f x.1) (i : Fin n) :
    mvfderiv 𝓘(ℝ, Eucl n) (fun y : U ↦ f y.1) x (coordVec U i x) = coordDeriv f i x.1 := by
  have hsub : MDifferentiableAt 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n) (Subtype.val : U → Eucl n) x :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Eucl n)) (n := ∞) (U := U)) x).mdifferentiableAt (by simp)
  have hcomp : (fun y : U ↦ f y.1) = f ∘ (Subtype.val : U → Eucl n) := rfl
  rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, mfderiv_comp_apply x hf.mdifferentiableAt hsub,
    mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_coordVec,
    mfderiv_eq_fderiv, coordDeriv_def]
  rfl

/-- Every coordinate vector field `coordVec U i` is smooth on `U`. -/
theorem contMDiff_coordVec (i : Fin n) :
    ContMDiff 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent ∞ (T% (coordVec U i)) := by
  intro x; rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
  refine (contMDiffAt_const (c := EuclideanSpace.single i (1 : ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _) x),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ, Eucl n)) x]
    with y hyU hsymm
  have hmodel : (trivializationAt (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : Eucl n → Type _)
      x.1).symmL ℝ y.1 (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
    simp; rfl
  have h1 := hsymm (EuclideanSpace.single i (1 : ℝ)); rw [hmodel] at h1
  have h2 : coordVec U i y =
      (trivializationAt (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _) x).symmL ℝ y
        (EuclideanSpace.single i (1 : ℝ)) :=
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Eucl n)) y).injective (by
      rw [tangentSpaceOpenEquiv_coordVec, h1])
  rw [h2, ← (trivializationAt (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _)
    x).continuousLinearMapAt_apply_of_mem (R := ℝ) hyU]
  exact (trivializationAt (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _)
    x).continuousLinearMapAt_symmL hyU _

/-- The Lie bracket `[∂_i, ∂_j]` of any two coordinate vector fields on `U` vanishes. -/
@[simp]
theorem mlieBracket_coordVec (i j : Fin n) (x : U) :
    mlieBracket 𝓘(ℝ, Eucl n) (coordVec U i) (coordVec U j) x = 0 := by
  refine injective_mvfderiv_subtype_val x ?_
  have hsub : ContMDiffAt 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n) ∞ (Subtype.val : U → Eucl n) x :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, Eucl n)) (n := ∞) (U := U)).contMDiffAt
  rw [mvfderiv_mlieBracket hsub (by simp)
      ((contMDiff_coordVec U i x).mdifferentiableAt (by simp))
      ((contMDiff_coordVec U j x).mdifferentiableAt (by simp)), map_zero]
  have hconst (k : Fin n) :
      (fun y : U ↦ mvfderiv 𝓘(ℝ, Eucl n) (Subtype.val : U → Eucl n) y (coordVec U k y)) =
        fun _ ↦ EuclideanSpace.single k (1 : ℝ) := by
    funext y; rw [mvfderiv_subtype_val_apply]; rfl
  rw [hconst j, hconst i, mvfderiv_const, mvfderiv_const]; simp

/-- Each coordinate covector field `coordProj U i` is a smooth `CovForm 0` section on `U`. -/
theorem smoothCovForm_coordProj (i : Fin n) :
    SmoothCovForm (I := 𝓘(ℝ, Eucl n)) 0 (coordProj U i) := by
  rw [smoothCovForm_iff]; intro W hW x
  have htm : ContMDiffAt 𝓘(ℝ, Eucl n) (𝓘(ℝ, Eucl n)).tangent ∞
      (tangentMap 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n) (Subtype.val : U → Eucl n) ∘
        fun y : U ↦ (⟨y, W 0 y⟩ : TangentBundle 𝓘(ℝ, Eucl n) U)) x :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Eucl n)) (n := ∞) (U := U)).contMDiff_tangentMap
      le_rfl).contMDiffAt.comp x (hW 0 x)
  rw [contMDiffAt_totalSpace_iff] at htm
  have hsub : ContMDiffAt 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n) ∞
      (fun y : U ↦ tangentSpaceOpenEquiv (I := 𝓘(ℝ, Eucl n)) y (W 0 y)) x :=
    htm.2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp only [Function.comp_apply, tangentMap_subtype_val]
      simp; rfl)
  have hproj : ContMDiffAt 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞
      (fun y : U ↦ (EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Eucl n)) y (W 0 y))) x :=
    ((EuclideanSpace.proj i : Eucl n →L[ℝ] ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hsub
  exact hproj.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    dsimp only; rw [evalCov_zero, coordProj_def, tangentSpaceOpenEquiv_apply]; rfl)

end OpenSubmanifoldBasis

/-! ### 3. Coordinate Differential Forms, Tensor Constructors, and Metric on `U ⊆ ℝⁿ` -/

section CoordConstructors

variable {n : ℕ} (U : TopologicalSpace.Opens (Eucl n))

/-- Smooth `1`-form `∑_i om_i dx^i` on `U` built from smooth component functions `om x i`. -/
def coordOneForm (om : Eucl n → Fin n → ℝ)
    (hom : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x ↦ om x i) U.1) :
    SmoothForm 𝓘(ℝ, Eucl n) U ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ ∑ i : Fin n, om x.1 i • coordProj U i x,
      contMDiff_covForm_finset_sum 𝓘(ℝ, Eucl n) U Finset.univ 0 fun i _ ↦
        (smoothCovForm_def 0 _).mp
          (smoothCovForm_smul_fun 0 (contMDiff_restrict_opens U (hom i))
            (smoothCovForm_coordProj U i))⟩

/-- General evaluation of `coordOneForm U om hom` on an arbitrary tangent vector `v`. -/
theorem evalOneForm_coordOneForm_apply (om : Eucl n → Fin n → ℝ)
    (hom : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x ↦ om x i) U.1)
    (x : U) (v : TangentSpace 𝓘(ℝ, Eucl n) x) :
    evalOneForm (coordOneForm U om hom) x v = ∑ i : Fin n, om x.1 i * coordProj U i x v := by
  rw [evalOneForm_def, coordOneForm, SmoothForm.degreeOneEquiv_symm_apply_apply]
  change (∑ i : Fin n, om x.1 i • coordProj U i x) v = _
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]

/-- Evaluating `coordOneForm U om hom` on `coordVec U i x` recovers `om x.1 i`. -/
@[simp]
theorem evalOneForm_coordOneForm (om : Eucl n → Fin n → ℝ)
    (hom : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x ↦ om x i) U.1) (x : U) (i : Fin n) :
    evalOneForm (coordOneForm U om hom) x (coordVec U i x) = om x.1 i := by
  rw [evalOneForm_coordOneForm_apply]; simp [coordProj_coordVec]

/-- Coordinate formula for the exterior derivative `(d om)(∂_i, ∂_j) = ∂_i om_j - ∂_j om_i`. -/
theorem mextDeriv_coordOneForm (om : Eucl n → Fin n → ℝ)
    (hom : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x ↦ om x i) U.1) (x : U) (i j : Fin n) :
    mextDeriv (coordOneForm U om hom).1 x ![coordVec U i x, coordVec U j x] =
      coordDeriv (fun y ↦ om y j) i x.1 - coordDeriv (fun y ↦ om y i) j x.1 := by
  rw [SmoothForm.mextDeriv_apply_one
      ((contMDiff_coordVec U i x).mdifferentiableAt (by simp))
      ((contMDiff_coordVec U j x).mdifferentiableAt (by simp)), mlieBracket_coordVec]
  have hz : (coordOneForm U om hom).1 x ![0] = 0 := by
    rw [← evalOneForm_def, evalOneForm_coordOneForm_apply]; simp
  have hval (k : Fin n) :
      (fun y : U ↦ (coordOneForm U om hom).1 y ![coordVec U k y]) = fun y : U ↦ om y.1 k :=
    funext fun y ↦ by rw [← evalOneForm_def, evalOneForm_coordOneForm]
  rw [hz, sub_zero, hval j, hval i,
    mvfderiv_restrict_coordVec U (diffAt_opens U (hom j) x) i,
    mvfderiv_restrict_coordVec U (diffAt_opens U (hom i) x) j]

/-- Closedness criterion for `coordOneForm U om hom`:
`d om = 0` iff `∂_i om_j = ∂_j om_i` on `U`. -/
theorem isClosed_coordOneForm_iff (om : Eucl n → Fin n → ℝ)
    (hom : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun x ↦ om x i) U.1) :
    (coordOneForm U om hom).IsClosed ↔
      ∀ x ∈ U.1, ∀ i j : Fin n,
        coordDeriv (fun y ↦ om y j) i x = coordDeriv (fun y ↦ om y i) j x := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  refine ⟨fun h x hx i j ↦ ?_, fun h x ↦ ?_⟩
  · have h0 := mextDeriv_coordOneForm U om hom ⟨x, hx⟩ i j
    rw [h ⟨x, hx⟩] at h0; change (0 : ℝ) = _ at h0; linarith
  · ext v
    have hv : (mextDeriv (coordOneForm U om hom).1 x).toMultilinearMap = 0 :=
      multilinearMap_fin2_ext_coordVec U fun i j ↦ by
        change mextDeriv (coordOneForm U om hom).1 x ![coordVec U i x, coordVec U j x] = 0
        rw [mextDeriv_coordOneForm, h x.1 x.2 i j, sub_self]
    exact DFunLike.congr_fun hv v

/-- Coordinate `(0, 2)` covariant tensor section `∑_{i,j} Z_{ij} dx^i ⊗ dx^j` on `U`. -/
def coordBilin (Z : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, Eucl n) x →L[ℝ] TangentSpace 𝓘(ℝ, Eucl n) x →L[ℝ] ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Z x.1 i j • (coordProj U i x).smulRight (coordProj U j x)

/-- General evaluation of `coordBilin U Z` on tangent vectors `u, v`. -/
theorem coordBilin_apply (Z : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : U)
    (u v : TangentSpace 𝓘(ℝ, Eucl n) x) :
    coordBilin U Z x u v =
      ∑ i : Fin n, ∑ j : Fin n, Z x.1 i j * coordProj U i x u * coordProj U j x v := by
  simp only [coordBilin, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluating `coordBilin U Z` on `(coordVec i, coordVec j)` gives `Z x.1 i j`. -/
@[simp]
theorem coordBilin_apply_coordVec (Z : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : U) (i j : Fin n) :
    coordBilin U Z x (coordVec U i x) (coordVec U j x) = Z x.1 i j := by
  rw [coordBilin_apply]; simp [coordProj_coordVec]

/-- Evaluating `coordBilin U Z` via `evalCov 1` on `![coordVec i, coordVec j]`. -/
theorem evalCov_coordBilin_coordVec (Z : Eucl n → Matrix (Fin n) (Fin n) ℝ) (x : U) (i j : Fin n) :
    evalCov 𝓘(ℝ, Eucl n) U 1 (coordBilin U Z x) ![coordVec U i x, coordVec U j x] = Z x.1 i j := by
  rw [evalCov_succ, evalCov_zero]; exact coordBilin_apply_coordVec U Z x i j

/-- Smoothness of `coordBilin U Z` when all matrix entries `Z · i j` are smooth on `U.1`. -/
theorem smoothCovForm_coordBilin {Z : Eucl n → Matrix (Fin n) (Fin n) ℝ}
    (hZ : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ Z x i j) U.1) :
    SmoothCovForm (I := 𝓘(ℝ, Eucl n)) 1 (coordBilin U Z) := by
  rw [smoothCovForm_iff]; intro W hW
  have hfun : (fun y : U ↦ evalCov 𝓘(ℝ, Eucl n) U 1 (coordBilin U Z y) (fun s ↦ W s y)) =
      fun y : U ↦ ∑ i : Fin n, ∑ j : Fin n,
        Z y.1 i j * coordProj U i y (W 0 y) * coordProj U j y (W 1 y) :=
    funext fun y ↦ by rw [evalCov_succ, evalCov_zero]; exact coordBilin_apply U Z y (W 0 y) (W 1 y)
  rw [hfun]
  refine ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦ ?_
  have hW0 := (smoothCovForm_iff 0 (coordProj U i)).mp (smoothCovForm_coordProj U i)
    (fun _ ↦ W 0) (fun _ ↦ hW 0)
  have hW1 := (smoothCovForm_iff 0 (coordProj U j)).mp (smoothCovForm_coordProj U j)
    (fun _ ↦ W 1) (fun _ ↦ hW 1)
  simp only [evalCov_zero] at hW0 hW1
  exact ((contMDiff_restrict_opens U (hZ i j)).mul hW0).mul hW1

/-- Coordinate `(0, 4)` covariant tensor section on `U` from component array `T`. -/
def coordTensor04 (T : Eucl n → Fin n → Fin n → Fin n → Fin n → ℝ) (x : U) :
    CovForm 𝓘(ℝ, Eucl n) U 3 x :=
  quadToCovForm (I := 𝓘(ℝ, Eucl n))
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      T x.1 i j k l • (coordProj U i x).toLinearMap.smulRight
        ((coordProj U j x).toLinearMap.smulRight
          ((coordProj U k x).toLinearMap.smulRight (coordProj U l x).toLinearMap)))

/-- General evaluation of `coordTensor04 U T` on a `Fin 4` tuple of tangent vectors. -/
theorem evalCov_coordTensor04 (T : Eucl n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (x : U) (w : Fin 4 → TangentSpace 𝓘(ℝ, Eucl n) x) :
    evalCov 𝓘(ℝ, Eucl n) U 3 (coordTensor04 U T x) w =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        T x.1 i j k l * coordProj U i x (w 0) * coordProj U j x (w 1) *
          coordProj U k x (w 2) * coordProj U l x (w 3) := by
  rw [coordTensor04, evalCov_quadToCovForm]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluating `coordTensor04 U T` on `![coordVec i, coordVec j, coordVec k, coordVec l]`. -/
theorem evalCov_coordTensor04_coordVec (T : Eucl n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (x : U) (i j k l : Fin n) :
    evalCov 𝓘(ℝ, Eucl n) U 3 (coordTensor04 U T x)
      ![coordVec U i x, coordVec U j x, coordVec U k x, coordVec U l x] = T x.1 i j k l := by
  rw [evalCov_coordTensor04]; simp [coordProj_coordVec]

/-- Curried evaluation of `coordTensor04 U T` on `(∂_i, ∂_j, ∂_k, ∂_l)`. -/
theorem coordTensor04_apply_coordVec (T : Eucl n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (x : U) (i j k l : Fin n) :
    coordTensor04 U T x (coordVec U i x) (coordVec U j x) (coordVec U k x) (coordVec U l x) =
      T x.1 i j k l := by
  have h := evalCov_coordTensor04_coordVec U T x i j k l
  simpa only [evalCov_succ, evalCov_zero, Matrix.cons_val_zero, Fin.tail_vecCons,
    Matrix.cons_val_fin_one] using h

/-- Smoothness of `coordTensor04 U T` when all components `T · i j k l` are smooth on `U.1`. -/
theorem smoothCovForm_coordTensor04 {T : Eucl n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hT : ∀ i j k l : Fin n, ContDiffOn ℝ ∞ (fun x ↦ T x i j k l) U.1) :
    SmoothCovForm (I := 𝓘(ℝ, Eucl n)) 3 (coordTensor04 U T) := by
  rw [smoothCovForm_iff]; intro W hW
  have hfun : (fun y : U ↦ evalCov 𝓘(ℝ, Eucl n) U 3 (coordTensor04 U T y) (fun s ↦ W s y)) =
      fun y : U ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        T y.1 i j k l * coordProj U i y (W 0 y) * coordProj U j y (W 1 y) *
          coordProj U k y (W 2 y) * coordProj U l y (W 3 y) :=
    funext fun y ↦ evalCov_coordTensor04 U T y (fun s ↦ W s y)
  rw [hfun]
  have hproj (a : Fin n) (s : Fin 4) :
      ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ) ∞ (fun y : U ↦ coordProj U a y (W s y)) := by
    simpa only [evalCov_zero] using (smoothCovForm_iff 0 (coordProj U a)).mp
      (smoothCovForm_coordProj U a) (fun _ ↦ W s) (fun _ ↦ hW s)
  exact ContMDiff.sum fun i _ ↦ ContMDiff.sum fun j _ ↦
    ContMDiff.sum fun k _ ↦ ContMDiff.sum fun l _ ↦
      ((((contMDiff_restrict_opens U (hT i j k l)).mul (hproj i 0)).mul
        (hproj j 1)).mul (hproj k 2)).mul (hproj l 3)

theorem isSymm_of_isSymm_mul_eq_one {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hAB : A * B = 1) : B.IsSymm := by
  rw [Matrix.IsSymm]
  calc B.transpose = B.transpose * (A * B) := by rw [hAB, Matrix.mul_one]
    _ = (A.transpose * B).transpose * B := by
        rw [← Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (A * B).transpose * B := by rw [hA.eq]
    _ = B := by rw [hAB, Matrix.transpose_one, Matrix.one_mul]

private theorem coordBilin_comm {G : Eucl n → Matrix (Fin n) (Fin n) ℝ}
    (hSymm : ∀ x ∈ U.1, (G x).IsSymm) (x : U) (u v : TangentSpace 𝓘(ℝ, Eucl n) x) :
    coordBilin U G x u v = coordBilin U G x v u := by
  simp only [coordBilin_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show G x.1 i j = G x.1 j i from congrFun (congrFun (hSymm x.1 x.2).eq j) i]; ring

/-- Construct a `ContMDiffNondegenerateMetric` on `U : Opens (Eucl n)` from smooth symmetric
matrix components `G` with pointwise inverse `Ginv`. -/
def coordMetric (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U.1)
    (hSymm : ∀ x ∈ U.1, (G x).IsSymm) (hInv : ∀ x ∈ U.1, G x * Ginv x = 1) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Eucl n)) (M := U) where
  toContMDiffSection := ⟨coordBilin U G, (smoothCovForm_def 1 _).mp (smoothCovForm_coordBilin U hG)⟩
  symm x := ⟨coordBilin_comm U hSymm x⟩
  nondegenerate x := by
    have hsep : ∀ u : TangentSpace 𝓘(ℝ, Eucl n) x,
        (∀ v, coordBilin U G x u v = 0) → u = 0 := by
      intro u hu; refine tangentVec_ext_coordProj U fun k ↦ ?_; rw [map_zero]
      have hj (j : Fin n) : ∑ i : Fin n, coordProj U i x u * G x.1 i j = 0 := by
        have h0 := hu (coordVec U j x); rw [coordBilin_apply] at h0; rw [← h0]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [coordProj_coordVec, mul_comm]
      have hsum : ∑ j : Fin n, (∑ i : Fin n, coordProj U i x u * G x.1 i j) * Ginv x.1 j k = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hj j, zero_mul]
      simp_rw [Finset.sum_mul, mul_assoc] at hsum; rw [Finset.sum_comm] at hsum
      have hsum' : ∑ i : Fin n, coordProj U i x u * (G x.1 * Ginv x.1) i k = 0 := by
        simpa only [Matrix.mul_apply, Finset.mul_sum] using hsum
      rw [hInv x.1 x.2] at hsum'; simpa [Matrix.one_apply] using hsum'
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [coordBilin_comm U hSymm x]; exact hv u⟩

/-- General evaluation of `coordMetric` on tangent vectors `u, v`. -/
theorem coordMetric_apply (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U.1)
    (hSymm : ∀ x ∈ U.1, (G x).IsSymm) (hInv : ∀ x ∈ U.1, G x * Ginv x = 1)
    (x : U) (u v : TangentSpace 𝓘(ℝ, Eucl n) x) :
    coordMetric U G Ginv hG hSymm hInv x u v = coordBilin U G x u v := by rfl

/-- Evaluating `coordMetric` on `(coordVec i, coordVec j)` gives `G x.1 i j`. -/
@[simp]
theorem coordMetric_apply_coordVec (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U.1)
    (hSymm : ∀ x ∈ U.1, (G x).IsSymm) (hInv : ∀ x ∈ U.1, G x * Ginv x = 1)
    (x : U) (i j : Fin n) :
    coordMetric U G Ginv hG hSymm hInv x (coordVec U i x) (coordVec U j x) = G x.1 i j :=
  coordBilin_apply_coordVec U G x i j

/-- Levi-Civita connection of `coordMetric U G Ginv hG hSymm hInv`. -/
def coordLC (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U.1)
    (hSymm : ∀ x ∈ U.1, (G x).IsSymm) (hInv : ∀ x ∈ U.1, G x * Ginv x = 1) :
    CovariantDerivative 𝓘(ℝ, Eucl n) (Eucl n) (TangentSpace 𝓘(ℝ, Eucl n) : U → Type _) :=
  (coordMetric U G Ginv hG hSymm hInv).leviCivitaConnection

/-- Definitional formula for `coordLC`. -/
theorem coordLC_def (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U.1)
    (hSymm : ∀ x ∈ U.1, (G x).IsSymm) (hInv : ∀ x ∈ U.1, G x * Ginv x = 1) :
    coordLC U G Ginv hG hSymm hInv =
      (coordMetric U G Ginv hG hSymm hInv).leviCivitaConnection := by rfl

/-- `coordLC` is the Levi-Civita connection of `coordMetric`. -/
theorem isLeviCivitaConnection_coordLC (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U.1)
    (hSymm : ∀ x ∈ U.1, (G x).IsSymm) (hInv : ∀ x ∈ U.1, G x * Ginv x = 1) :
    (coordMetric U G Ginv hG hSymm hInv).IsLeviCivitaConnection
      (coordLC U G Ginv hG hSymm hInv) :=
  (coordMetric U G Ginv hG hSymm hInv).isLeviCivitaConnection_leviCivitaConnection

/-- Smoothness instance for `coordLC`. -/
instance instContMDiffCovariantDerivativeCoordLC (G Ginv : Eucl n → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U.1)
    (hSymm : ∀ x ∈ U.1, (G x).IsSymm) (hInv : ∀ x ∈ U.1, G x * Ginv x = 1) :
    ContMDiffCovariantDerivative (coordLC U G Ginv hG hSymm hInv) ∞ :=
  (isLeviCivitaConnection_coordLC U G Ginv hG hSymm hInv).contMDiffCovariantDerivative le_rfl

end CoordConstructors

end Papers.arxiv_1405_2181
