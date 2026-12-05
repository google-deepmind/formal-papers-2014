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

public import Papers.arxiv_1405_2181.WeakSymmetryTypes

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support

/-!
# Weak Symmetry and Chaki Pseudosymmetry for Generalized Curvature Tensors (`arXiv:1405.2181v1`)

Re-exports `Papers.«arxiv-1405.2181».WeakSymmetryTypes` and formalizes the generalized curvature
tensor weak-symmetry reductions, proper GCT equivalence with Chaki pseudosymmetry, uniqueness
criterion under `(B2)`, and Mantica–Suh curvature `2`-form recurrence `(B3)` of Section 3
(`main.tex`, lines 298–363) of `arXiv:1405.2181v1` under standard Lean axioms:

- **Source correspondence**:
  - Generalized curvature tensor reductions, proper GCT equivalence & uniqueness
    (`main.tex:301-323`):
    `isGenCurvTensor_paperRiemann`, `smoothCovForm_paperRiemann04CovForm`,
    `isProperGenCurvTensor_paperRiemann`,
    `evalOneForm_eq_of_isWeaklyTSymmetric04At_genCurv`,
    `isWeaklyTSymmetric04At_pairReduced_of_genCurv`,
    `isWeaklyTSymmetric04At_avg_of_genCurv`,
    `isChakiPseudosymmetricAt_of_properGenCurv`,
    `isWeaklyTSymmetric04_iff_chakiOnWeakSymLocus_of_properGenCurv`,
    `weaklyTSymmetricOnNonParallel_iff_isChakiPseudosymmetric_of_properGenCurv`,
    `weaklyTSymmetricGlobal_iff_isChakiPseudosymmetricWith_of_properGenCurv`,
    `eq_chakiForm_of_properGenCurv_of_condB2_trivial`,
    `unique_isWeaklyTSymmetric04_of_properGenCurv_of_condB2_trivial`.
  - Mantica–Suh curvature `2`-form recurrence `(B3)` (`main.tex:359-363`):
    `condB3_of_isWeaklyTSymmetric04At_genCurv`,
    `condB3_of_isWeaklyTSymmetric04At_genCurv_of_ne_zero`,
    `condB3_paperRiemann04CovForm_of_weaklySymmetric`,
    `condB3_paperRiemann04CovForm_of_weaklySymmetric_of_ne_zero`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace Papers.arxiv_1405_2181

/-! ### 1. Generalized Curvature Tensor Reductions and Uniqueness -/

section GeneralizedCurvatureWeakSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem smoothForm_one_ext {α β : SmoothForm I M ℝ 1}
    (h : ∀ (x : M) (u : TangentSpace I x), evalOneForm α x u = evalOneForm β x u) :
    α = β := by
  apply SmoothForm.degreeOneEquiv.injective
  ext x u
  simpa only [SmoothForm.degreeOneEquiv_apply_apply_vec, ← evalOneForm_def] using h x u

omit [FiniteDimensional ℝ E] in
private theorem lower13_skew01 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) (x : M) (u v w z : TangentSpace I x) :
    lower13 g B x ![v, u, w, z] = -lower13 g B x ![u, v, w, z] := by
  rw [isGenCurvTensor_iff] at hB
  simp only [lower13_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  rw [eq_neg_of_add_eq_zero_left (hB x v u w z).2.1, map_neg, _root_.neg_apply]

omit [FiniteDimensional ℝ E] in
private theorem lower13_pairSwap (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) (x : M) (u v w z : TangentSpace I x) :
    lower13 g B x ![w, z, u, v] = lower13 g B x ![u, v, w, z] := by
  rw [isGenCurvTensor_iff] at hB
  simp only [lower13_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  exact (hB x w z u v).2.2

omit [FiniteDimensional ℝ E] in
private theorem lower13_skew23 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) (x : M) (u v w z : TangentSpace I x) :
    lower13 g B x ![u, v, z, w] = -lower13 g B x ![u, v, w, z] := by
  rw [lower13_pairSwap g hB x z w u v, lower13_skew01 g hB x w z u v,
    ← lower13_pairSwap g hB x u v w z]

omit [FiniteDimensional ℝ E] in
private theorem lower13_bianchi1 (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) (x : M) (u v w z : TangentSpace I x) :
    lower13 g B x ![u, v, w, z] + lower13 g B x ![v, w, u, z] +
      lower13 g B x ![w, u, v, z] = 0 := by
  rw [isGenCurvTensor_iff] at hB
  simp only [lower13_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  have hmap : g x (B x u v w + B x v w u + B x w u v) z = 0 := by
    rw [(hB x u v w z).1, map_zero]; rfl
  simpa only [map_add, _root_.add_apply] using hmap

private theorem mlToCovForm_lower13_ne_zero_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    mlToCovForm 3 (lower13 g B x) ≠ 0 ↔ B x ≠ 0 := by
  constructor
  · intro hcov hB0
    refine hcov (covForm_ext I M 3 fun w ↦ ?_)
    rw [evalCov_mlToCovForm, evalCov_zero_tensor, lower13_apply, hB0]
    simp
  · intro hB hcov
    refine hB (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_)
    refine (g.nondegenerate x).1 (B x u v w) fun z ↦ ?_
    have hw := congrArg (fun T ↦ evalCov I M 3 T ![u, v, w, z]) hcov
    rw [evalCov_mlToCovForm, evalCov_zero_tensor, lower13_apply] at hw
    simpa using hw

private theorem paperRiemann04CovForm_eq [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    paperRiemann04CovForm g cov = fun y ↦ mlToCovForm 3 (lower13 g (paperRiemann cov) y) := by
  funext y
  refine covForm_ext I M 3 fun w ↦ ?_
  rw [evalCov_paperRiemann04CovForm, evalCov_mlToCovForm, paperRiemann04_apply, lower13_apply]

/-- The Riemann curvature tensor of the Levi-Civita connection of a smooth nondegenerate metric
is a generalized curvature tensor. -/
theorem isGenCurvTensor_paperRiemann [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) :
    IsGenCurvTensor g (paperRiemann cov) := by
  rw [isGenCurvTensor_iff]
  intro x u v w z
  refine ⟨?_, ?_, ?_⟩
  · simp only [paperRiemann_apply]
    have h := cov.curvatureTensor_cyclic_eq_zero hcov.torsion x u v w
    calc -(cov.curvatureTensor x u v w) + -(cov.curvatureTensor x v w u) +
            -(cov.curvatureTensor x w u v)
        = -(cov.curvatureTensor x u v w + cov.curvatureTensor x v w u +
            cov.curvatureTensor x w u v) := by abel
      _ = 0 := by rw [h, neg_zero]
  · simp only [paperRiemann_apply]
    rw [cov.curvatureTensor_antisymm x u v, LinearMap.neg_apply, neg_neg, add_neg_cancel]
  · simp only [paperRiemann_apply, map_neg, _root_.neg_apply, neg_inj]
    exact hcov.apply_curvatureTensor_swap_pairs x u v w z

/-- The lowered `(0, 4)` Riemann curvature tensor of a smooth connection and nondegenerate metric
is a smooth `CovForm I M 3` section. -/
theorem smoothCovForm_paperRiemann04CovForm [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    SmoothCovForm (I := I) 3 (paperRiemann04CovForm g cov) := by
  rw [smoothCovForm_iff]
  intro W hW
  have hRop : CMDiff ∞ (T% (cov.curvatureOperator (W 0) (W 1) (W 2))) :=
    cov.contMDiff_curvatureOperator (hW 0) (hW 1) (hW 2)
  have hg := g.contMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₃ := Bundle.Trivial M ℝ) hRop (hW 3)
  have hsc : ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ g y (cov.curvatureOperator (W 0) (W 1) (W 2) y) (W 3 y)) :=
    fun y ↦ (contMDiffAt_totalSpace_iff.mp (hg y)).2
  have hfun : (fun y ↦ evalCov I M 3 (paperRiemann04CovForm g cov y) (fun i ↦ W i y)) =
      -(fun y ↦ g y (cov.curvatureOperator (W 0) (W 1) (W 2) y) (W 3 y)) := by
    funext y
    rw [evalCov_paperRiemann04CovForm, paperRiemann04_apply, paperRiemann_apply,
      cov.curvatureTensor_apply y (hW 0) (hW 1) (hW 2), map_neg,
      _root_.neg_apply, Pi.neg_apply]
  rw [hfun]
  exact hsc.neg

/-- The Riemann curvature tensor of the Levi-Civita connection of a smooth nondegenerate metric
is a proper generalized curvature tensor (satisfying the second Bianchi identity `(B1)`). -/
theorem isProperGenCurvTensor_paperRiemann [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov) :
    IsProperGenCurvTensor cov g (paperRiemann cov) := by
  rw [isProperGenCurvTensor_iff, ← paperRiemann04CovForm_eq g cov, condB1_iff]
  refine ⟨isGenCurvTensor_paperRiemann g cov hcov, fun x h i j k l ↦ ?_⟩
  have hval (u a b c d : TangentSpace I x) :
      covDeriv0k cov 3 (paperRiemann04CovForm g cov) x u ![a, b, c, d] =
        -g x (cov.derivCurvatureTensor cov x u a b c) d := by
    obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
    obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
    obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
    obtain ⟨D, hD, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
    let W : Fin 4 → Π y : M, TangentSpace I y := ![A, B, C, D]
    have hW (s : Fin 4) : CMDiff ∞ (T% (W s)) := by
      fin_cases s
      · exact hA
      · exact hB
      · exact hC
      · exact hD
    have hT_md := ((smoothCovForm_def 3 _).mp
      (smoothCovForm_paperRiemann04CovForm g cov) x).mdifferentiableAt (by simp)
    have hW_eq : (fun s : Fin 4 ↦ W s x) = ![A x, B x, C x, D x] := by
      ext s; fin_cases s <;> rfl
    rw [covDeriv0k_def, ← hW_eq,
      evalCov_covFormConnOfCov I M cov 3 hT_md
        (fun s ↦ (hW s x).mdifferentiableAt (by simp)) u]
    have hRop : CMDiff ∞ (T% (cov.curvatureOperator A B C)) :=
      cov.contMDiff_curvatureOperator hA hB hC
    have hf_eq : (fun y ↦ evalCov I M 3 (paperRiemann04CovForm g cov y) (fun s ↦ W s y)) =
        -(fun y ↦ g y (cov.curvatureOperator A B C y) (D y)) := by
      funext y
      simp only [W, evalCov_paperRiemann04CovForm, paperRiemann04_apply, paperRiemann_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.cons_val_three, cov.curvatureTensor_apply y hA hB hC, map_neg,
        _root_.neg_apply, Pi.neg_apply]
    have hg_md : MDifferentiableAt I 𝓘(ℝ)
        (fun y ↦ g y (cov.curvatureOperator A B C y) (D y)) x :=
      g.mdifferentiableAt_apply ((hRop x).mdifferentiableAt (by simp))
        ((hD x).mdifferentiableAt (by simp))
    have hm_neg :
        mvfderiv I (-(fun y ↦ g y (cov.curvatureOperator A B C y) (D y))) x u =
          -mvfderiv I (fun y ↦ g y (cov.curvatureOperator A B C y) (D y)) x u := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
        hg_md.hasMFDerivAt.neg.mfderiv]; rfl
    have hmderiv :
        mvfderiv I (fun y ↦ evalCov I M 3 (paperRiemann04CovForm g cov y) (fun s ↦ W s y)) x u =
          -(g x (cov (cov.curvatureOperator A B C) x u) (D x) +
            g x (cov.curvatureOperator A B C x) (cov D x u)) := by
      rw [hf_eq, hm_neg, hcov.isMetricCompatible.mvfderiv_eq
        ((hRop x).mdifferentiableAt (by simp)) ((hD x).mdifferentiableAt (by simp)) u]
    rw [hmderiv, hW_eq, Fin.sum_univ_four]
    have hu0 : Function.update ![A x, B x, C x, D x] 0 (cov (W 0) x u) =
        ![cov A x u, B x, C x, D x] := by ext s; fin_cases s <;> rfl
    have hu1 : Function.update ![A x, B x, C x, D x] 1 (cov (W 1) x u) =
        ![A x, cov B x u, C x, D x] := by ext s; fin_cases s <;> rfl
    have hu2 : Function.update ![A x, B x, C x, D x] 2 (cov (W 2) x u) =
        ![A x, B x, cov C x u, D x] := by ext s; fin_cases s <;> rfl
    have hu3 : Function.update ![A x, B x, C x, D x] 3 (cov (W 3) x u) =
        ![A x, B x, C x, cov D x u] := by ext s; fin_cases s <;> rfl
    rw [hu0, hu1, hu2, hu3]
    simp only [evalCov_paperRiemann04CovForm, paperRiemann04_apply, paperRiemann_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.cons_val_three, cov.derivCurvatureTensor_apply cov x u hA hB hC,
      cov.curvatureTensor_apply x hA hB hC, map_sub, map_neg, _root_.sub_apply, _root_.neg_apply]
    ring
  rw [hval h i j k l, hval i j h k l, hval j h i k l]
  have hcyc := cov.derivCurvatureTensor_cyclic_eq_zero cov hcov.torsion x h i j
  have hmap : g x ((cov.derivCurvatureTensor cov x h i j +
      cov.derivCurvatureTensor cov x i j h +
      cov.derivCurvatureTensor cov x j h i) k) l = 0 := by
    rw [hcyc, LinearMap.zero_apply, map_zero]; rfl
  simp only [LinearMap.add_apply, map_add, _root_.add_apply] at hmap
  linarith

/-- Prvanović and De–Bandyopadhyay reduction: for any smooth generalized curvature tensor `B`,
at any point `x` where `B x ≠ 0` and `(α, β, bβ, γ, bγ)` satisfies `IsWeaklyTSymmetric04At`,
the slot forms satisfy `β = bβ` and `γ = bγ` at `x`. -/
theorem evalOneForm_eq_of_isWeaklyTSymmetric04At_genCurv [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)))
    {α β bβ γ bγ : SmoothForm I M ℝ 1} {x : M} (hBx : B x ≠ 0)
    (hw : IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β bβ γ bγ x) :
    evalOneForm β x = evalOneForm bβ x ∧ evalOneForm γ x = evalOneForm bγ x := by
  let Bcov : Π y : M, CovForm I M 3 y := fun y ↦ mlToCovForm 3 (lower13 g B y)
  have hBcovx : Bcov x ≠ 0 := (mlToCovForm_lower13_ne_zero_iff g B x).mpr hBx
  have hwII := (isWeaklyTSymmetricIIAt_three_iff cov Bcov α β bβ γ bγ x).mpr hw
  have hskew01 (y : M) (v : Fin 4 → TangentSpace I y) :
      evalCov I M 3 (Bcov y) (v ∘ Equiv.swap 0 1) = -evalCov I M 3 (Bcov y) v := by
    have hv : v = ![v 0, v 1, v 2, v 3] := by ext s; fin_cases s <;> rfl
    have hv_sw : v ∘ Equiv.swap 0 1 = ![v 1, v 0, v 2, v 3] := by ext s; fin_cases s <;> rfl
    rw [hv_sw, evalCov_mlToCovForm, lower13_skew01 g hB y (v 0) (v 1) (v 2) (v 3),
      ← evalCov_mlToCovForm, ← hv]
  have hskew23 (y : M) (v : Fin 4 → TangentSpace I y) :
      evalCov I M 3 (Bcov y) (v ∘ Equiv.swap 2 3) = -evalCov I M 3 (Bcov y) v := by
    have hv : v = ![v 0, v 1, v 2, v 3] := by ext s; fin_cases s <;> rfl
    have hv_sw : v ∘ Equiv.swap 2 3 = ![v 0, v 1, v 3, v 2] := by ext s; fin_cases s <;> rfl
    rw [hv_sw, evalCov_mlToCovForm, lower13_skew23 g hB y (v 0) (v 1) (v 2) (v 3),
      ← evalCov_mlToCovForm, ← hv]
  exact ⟨evalOneForm_eq_of_isWeaklyTSymmetricIIAt_of_skew cov 3 hBs (i := 0) (j := 1)
      (by decide) hskew01 hBcovx hwII,
    evalOneForm_eq_of_isWeaklyTSymmetricIIAt_of_skew cov 3 hBs (i := 2) (j := 3)
      (by decide) hskew23 hBcovx hwII⟩

/-- Reduced `(α, β, β, γ, γ)` form for a smooth generalized curvature tensor `B` satisfying
`IsWeaklyTSymmetric04At` at `x`. -/
theorem isWeaklyTSymmetric04At_pairReduced_of_genCurv [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)))
    {α β bβ γ bγ : SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β bβ γ bγ x) :
    IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β β γ γ x := by
  by_cases hBx : B x = 0
  · have hzero (v : Fin 4 → TangentSpace I x) :
        evalCov I M 3 (mlToCovForm 3 (lower13 g B x)) v = 0 := by
      rw [evalCov_mlToCovForm, lower13_apply, hBx]; simp
    rw [isWeaklyTSymmetric04At_iff] at hw ⊢
    intro X X₁ X₂ X₃ X₄
    rw [hw X X₁ X₂ X₃ X₄]
    simp only [hzero, mul_zero, add_zero]
  · obtain ⟨hβ, hγ⟩ := evalOneForm_eq_of_isWeaklyTSymmetric04At_genCurv g cov hB hBs hBx hw
    rw [isWeaklyTSymmetric04At_iff] at hw ⊢
    intro X X₁ X₂ X₃ X₄
    rw [hw X X₁ X₂ X₃ X₄, hβ, hγ]

/-- Ewert-Krzemieniewski first reduction: for any smooth generalized curvature tensor `B`, if
`(α, β, bβ, γ, bγ)` satisfies `IsWeaklyTSymmetric04At` at `x`, then `(α, σ, σ, σ, σ)` with
`σ = (1 / 2) • (β + γ)` also satisfies `IsWeaklyTSymmetric04At` at `x`. -/
theorem isWeaklyTSymmetric04At_avg_of_genCurv [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)))
    {α β bβ γ bγ : SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β bβ γ bγ x) :
    IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α
      ((1 / 2 : ℝ) • (β + γ)) ((1 / 2 : ℝ) • (β + γ))
      ((1 / 2 : ℝ) • (β + γ)) ((1 / 2 : ℝ) • (β + γ)) x := by
  let Bcov : Π y : M, CovForm I M 3 y := fun y ↦ mlToCovForm 3 (lower13 g B y)
  have hwII := (isWeaklyTSymmetricIIAt_three_iff cov Bcov α β β γ γ x).mpr
    (isWeaklyTSymmetric04At_pairReduced_of_genCurv g cov hB hBs hw)
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hτ (i : Fin 4) : τ (τ i) = i := by fin_cases i <;> decide
  have hsym (y : M) (v : Fin 4 → TangentSpace I y) :
      evalCov I M 3 (Bcov y) (v ∘ τ) = evalCov I M 3 (Bcov y) v := by
    have hv : v = ![v 0, v 1, v 2, v 3] := by ext s; fin_cases s <;> rfl
    have hv_τ : v ∘ τ = ![v 2, v 3, v 0, v 1] := by ext s; fin_cases s <;> rfl
    rw [hv_τ, evalCov_mlToCovForm, lower13_pairSwap g hB y (v 0) (v 1) (v 2) (v 3),
      ← evalCov_mlToCovForm, ← hv]
  have havg := (isWeaklyTSymmetricIIAt_iff cov 3 Bcov α _ x).mp
    (isWeaklyTSymmetricIIAt_pairAvg_of_symm cov 3 hBs τ hτ hsym hwII)
  have hforms (i : Fin 4) (u : TangentSpace I x) :
      evalOneForm ((1 / 2 : ℝ) • (![β, β, γ, γ] i + ![β, β, γ, γ] (τ i))) x u =
        evalOneForm ((1 / 2 : ℝ) • (β + γ)) x u := by
    fin_cases i
    · have ht : τ 0 = 2 := by decide
      change evalOneForm ((1 / 2 : ℝ) • (![β, β, γ, γ] 0 + ![β, β, γ, γ] (τ 0))) x u = _
      rw [ht]; simp only [Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons]
    · have ht : τ 1 = 3 := by decide
      change evalOneForm ((1 / 2 : ℝ) • (![β, β, γ, γ] 1 + ![β, β, γ, γ] (τ 1))) x u = _
      rw [ht]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_three, Matrix.tail_cons]
    · have ht : τ 2 = 0 := by decide
      change evalOneForm ((1 / 2 : ℝ) • (![β, β, γ, γ] 2 + ![β, β, γ, γ] (τ 2))) x u = _
      rw [ht, evalOneForm_smul, evalOneForm_add, evalOneForm_smul, evalOneForm_add]
      simp only [Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      ring
    · have ht : τ 3 = 1 := by decide
      change evalOneForm ((1 / 2 : ℝ) • (![β, β, γ, γ] 3 + ![β, β, γ, γ] (τ 3))) x u = _
      rw [ht, evalOneForm_smul, evalOneForm_add, evalOneForm_smul, evalOneForm_add]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_three, Matrix.tail_cons]
      ring
  refine (isWeaklyTSymmetricIIAt_three_iff cov Bcov α _ _ _ _ x).mp
    ((isWeaklyTSymmetricIIAt_iff cov 3 Bcov α _ x).mpr fun X w ↦ ?_)
  rw [havg X w]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hforms i (w i)]; fin_cases i <;> rfl

private theorem cyclic_covDeriv_genCurv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) {α β γ : SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β β γ γ x)
    (h i j k l : TangentSpace I x) :
    covDeriv0k cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) x h ![i, j, k, l] +
      covDeriv0k cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) x i ![j, h, k, l] +
      covDeriv0k cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) x j ![h, i, k, l] =
    evalOneForm (α - (2 : ℝ) • β) x h * lower13 g B x ![i, j, k, l] +
      evalOneForm (α - (2 : ℝ) • β) x i * lower13 g B x ![j, h, k, l] +
      evalOneForm (α - (2 : ℝ) • β) x j * lower13 g B x ![h, i, k, l] := by
  rw [isWeaklyTSymmetric04At_iff] at hw
  rw [hw h i j k l, hw i j h k l, hw j h i k l]
  simp only [evalCov_mlToCovForm, evalOneForm_sub, evalOneForm_smul]
  rw [lower13_skew01 g hB x i j k l, lower13_skew01 g hB x j h k l,
    lower13_skew01 g hB x h i k l, lower13_skew23 g hB x i j h k,
    lower13_skew23 g hB x j h i k, lower13_skew23 g hB x h i j k]
  have hγk : evalOneForm γ x k *
      (lower13 g B x ![i, j, h, l] + lower13 g B x ![j, h, i, l] +
        lower13 g B x ![h, i, j, l]) = 0 := by
    rw [lower13_bianchi1 g hB x i j h l, mul_zero]
  have hγl : evalOneForm γ x l *
      (lower13 g B x ![i, j, h, k] + lower13 g B x ![j, h, i, k] +
        lower13 g B x ![h, i, j, k]) = 0 := by
    rw [lower13_bianchi1 g hB x i j h k, mul_zero]
  linarith

private theorem covDeriv0k_pairSwap_genCurv [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)))
    (x : M) (u a b c d : TangentSpace I x) :
    covDeriv0k cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) x u ![c, d, a, b] =
      covDeriv0k cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) x u ![a, b, c, d] := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hτ : ![a, b, c, d] ∘ τ = ![c, d, a, b] := by ext s; fin_cases s <;> rfl
  have hsym (y : M) (v : Fin 4 → TangentSpace I y) :
      evalCov I M 3 (mlToCovForm 3 (lower13 g B y)) (v ∘ τ) =
        evalCov I M 3 (mlToCovForm 3 (lower13 g B y)) v := by
    have hv : v = ![v 0, v 1, v 2, v 3] := by ext s; fin_cases s <;> rfl
    have hv_τ : v ∘ τ = ![v 2, v 3, v 0, v 1] := by ext s; fin_cases s <;> rfl
    rw [hv_τ, evalCov_mlToCovForm, lower13_pairSwap g hB y (v 0) (v 1) (v 2) (v 3),
      ← evalCov_mlToCovForm, ← hv]
  rw [← hτ]
  exact covDeriv0k_comp_perm_symm cov 3 hBs τ hsym x u ![a, b, c, d]

private theorem cyclic_covDeriv_genCurv_gamma [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)))
    {α β γ : SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β β γ γ x)
    (h i j k l : TangentSpace I x) :
    covDeriv0k cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) x h ![i, j, k, l] +
      covDeriv0k cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) x i ![j, h, k, l] +
      covDeriv0k cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) x j ![h, i, k, l] =
    evalOneForm (α - (2 : ℝ) • γ) x h * lower13 g B x ![i, j, k, l] +
      evalOneForm (α - (2 : ℝ) • γ) x i * lower13 g B x ![j, h, k, l] +
      evalOneForm (α - (2 : ℝ) • γ) x j * lower13 g B x ![h, i, k, l] := by
  rw [← covDeriv0k_pairSwap_genCurv g cov hB hBs x h i j k l,
    ← covDeriv0k_pairSwap_genCurv g cov hB hBs x i j h k l,
    ← covDeriv0k_pairSwap_genCurv g cov hB hBs x j h i k l]
  rw [isWeaklyTSymmetric04At_iff] at hw
  rw [hw h k l i j, hw i k l j h, hw j k l h i]
  simp only [evalCov_mlToCovForm, evalOneForm_sub, evalOneForm_smul]
  have ha1 : lower13 g B x ![k, l, i, j] = lower13 g B x ![i, j, k, l] :=
    lower13_pairSwap g hB x i j k l
  have ha2 : lower13 g B x ![k, l, j, h] = lower13 g B x ![j, h, k, l] :=
    lower13_pairSwap g hB x j h k l
  have ha3 : lower13 g B x ![k, l, h, i] = lower13 g B x ![h, i, k, l] :=
    lower13_pairSwap g hB x h i k l
  have hg1 : lower13 g B x ![k, l, h, j] = -lower13 g B x ![j, h, k, l] := by
    rw [lower13_pairSwap g hB x h j k l, lower13_skew01 g hB x j h k l]
  have hg2 : lower13 g B x ![k, l, i, h] = -lower13 g B x ![h, i, k, l] := by
    rw [lower13_pairSwap g hB x i h k l, lower13_skew01 g hB x h i k l]
  have hg3 : lower13 g B x ![k, l, j, i] = -lower13 g B x ![i, j, k, l] := by
    rw [lower13_pairSwap g hB x j i k l, lower13_skew01 g hB x i j k l]
  have hβk : lower13 g B x ![h, l, i, j] + lower13 g B x ![i, l, j, h] +
      lower13 g B x ![j, l, h, i] = 0 := by
    rw [lower13_pairSwap g hB x i j h l, lower13_pairSwap g hB x j h i l,
      lower13_pairSwap g hB x h i j l, lower13_bianchi1 g hB x i j h l]
  have hβl : lower13 g B x ![k, h, i, j] + lower13 g B x ![k, i, j, h] +
      lower13 g B x ![k, j, h, i] = 0 := by
    rw [lower13_pairSwap g hB x i j k h, lower13_pairSwap g hB x j h k i,
      lower13_pairSwap g hB x h i k j, lower13_skew23 g hB x i j h k,
      lower13_skew23 g hB x j h i k, lower13_skew23 g hB x h i j k]
    have hb := lower13_bianchi1 g hB x i j h k
    linarith
  have hβk_mul : evalOneForm β x k *
      (lower13 g B x ![h, l, i, j] + lower13 g B x ![i, l, j, h] +
        lower13 g B x ![j, l, h, i]) = 0 := by rw [hβk, mul_zero]
  have hβl_mul : evalOneForm β x l *
      (lower13 g B x ![k, h, i, j] + lower13 g B x ![k, i, j, h] +
        lower13 g B x ![k, j, h, i]) = 0 := by rw [hβl, mul_zero]
  rw [ha1, ha2, ha3, hg1, hg2, hg3]
  linarith

private theorem dense_ne_zero_of_condB2_trivial [T2Space M] (hnt : Nontrivial E)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB2 : ∀ ξ : SmoothForm I M ℝ 1,
      CondB2 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ξ → ξ = 0) :
    Dense {x : M | B x ≠ 0} := by
  intro x₀
  rw [mem_closure_iff]
  intro U hU_open hx₀
  by_contra! hdisj
  have hU_zero : ∀ y ∈ U, B y = 0 := fun y hy ↦ by
    by_contra hne
    exact Set.notMem_empty y (by rw [← hdisj]; exact ⟨hy, hne⟩)
  have hU_mem : U ∈ nhds x₀ := hU_open.mem_nhds hx₀
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  obtain ⟨l₀, _, hlv⟩ := exists_dual_vector (𝕜 := ℝ) v₀ (norm_ne_zero_iff.mpr hv₀)
  let l : TangentSpace I x₀ →L[ℝ] ℝ := l₀
  let v : TangentSpace I x₀ := v₀
  obtain ⟨s, hsx₀, _, htsup⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := I) (F := E →L[ℝ] ℝ) (n := (⊤ : ℕ∞))
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀ l hU_mem
  let ξ : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm s
  have hξ_b2 : CondB2 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ξ := by
    rw [condB2_iff]
    intro y h i j k l'
    by_cases hy : y ∈ U
    · have hy0 : B y = 0 := hU_zero y hy
      have hz (a b c d : TangentSpace I y) :
          evalCov I M 3 (mlToCovForm 3 (lower13 g B y)) ![a, b, c, d] = 0 := by
        rw [evalCov_mlToCovForm, lower13_apply, hy0]
        simp
      rw [hz i j k l', hz j h k l', hz h i k l']
      ring
    · have hsy : s y = 0 := s.eq_zero_of_notMem_tsupport fun hmem ↦ hy (htsup hmem)
      have hev (u : TangentSpace I y) : evalOneForm ξ y u = 0 := by
        rw [evalOneForm_def, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
          LinearEquiv.apply_symm_apply, hsy, _root_.zero_apply]
      simp only [hev, zero_mul, add_zero]
  have hξ0 : ξ = 0 := hB2 ξ hξ_b2
  have hval : evalOneForm ξ x₀ v = ‖v₀‖ := by
    rw [evalOneForm_def, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
      LinearEquiv.apply_symm_apply, hsx₀]
    exact hlv
  rw [hξ0, evalOneForm_zero] at hval
  exact hv₀ (norm_eq_zero.mp hval.symm)

private theorem smoothForm_one_ext_dense [T2Space M] {S : Set M} (hS : Dense S)
    {η₁ η₂ : SmoothForm I M ℝ 1}
    (hEq : ∀ x ∈ S, evalOneForm η₁ x = evalOneForm η₂ x) : η₁ = η₂ := by
  refine smoothForm_one_ext fun x₀ u ↦ ?_
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  have hcont (η : SmoothForm I M ℝ 1) : Continuous (fun y ↦ evalOneForm η y (X y)) := by
    have hcmd := (SmoothForm.degreeOneEquiv η).contMDiff.clm_bundle_apply hX
    have hfun : (fun y ↦ evalOneForm η y (X y)) =
        fun y ↦ (⟨y, (SmoothForm.degreeOneEquiv η y) (X y)⟩ :
          Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ)).2 := by
      funext y
      rw [evalOneForm_def, ← SmoothForm.degreeOneEquiv_apply_apply_vec]
    rw [hfun]
    exact continuous_iff_continuousAt.mpr fun y ↦
      (contMDiffAt_totalSpace_iff.mp (hcmd y)).2.continuousAt
  have hfun_eq : (fun y ↦ evalOneForm η₁ y (X y)) = (fun y ↦ evalOneForm η₂ y (X y)) :=
    Continuous.ext_on hS (hcont η₁) (hcont η₂) fun y hy ↦ congrArg (fun f ↦ f (X y)) (hEq y hy)
  exact congrFun hfun_eq x₀

private theorem chaki_diff_eq_zero_of_ne_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) {x : M} (hBx : B x ≠ 0)
    {δ : TangentSpace I x →ₗ[ℝ] ℝ}
    (hδ : ∀ X X₁ X₂ X₃ X₄ : TangentSpace I x,
      2 * δ X * lower13 g B x ![X₁, X₂, X₃, X₄] +
      δ X₁ * lower13 g B x ![X, X₂, X₃, X₄] +
      δ X₂ * lower13 g B x ![X₁, X, X₃, X₄] +
      δ X₃ * lower13 g B x ![X₁, X₂, X, X₄] +
      δ X₄ * lower13 g B x ![X₁, X₂, X₃, X] = 0) :
    δ = 0 := by
  by_contra hne
  obtain ⟨u, hu⟩ : ∃ u : TangentSpace I x, δ u ≠ 0 := by
    by_contra! h0; exact hne (LinearMap.ext h0)
  have hself01 (a b c : TangentSpace I x) : lower13 g B x ![a, a, b, c] = 0 := by
    have h := lower13_skew01 g hB x a a b c; linarith
  have hself23 (a b c : TangentSpace I x) : lower13 g B x ![a, b, c, c] = 0 := by
    have h := lower13_skew23 g hB x a b c c; linarith
  have h20 (v w : TangentSpace I x) : lower13 g B x ![u, v, u, w] = 0 := by
    have h := hδ u u v u w
    rw [hself01 u u w, hself23 u v u, mul_zero, mul_zero, add_zero, add_zero] at h
    have h4 : (4 * δ u) * lower13 g B x ![u, v, u, w] = 0 := by linarith
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) hu)
  have hker (z : TangentSpace I x) : δ (z - (δ z / δ u) • u) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self]
  have hupd0 (c : ℝ) (a a' b d e : TangentSpace I x) :
      lower13 g B x ![c • a + a', b, d, e] =
        c * lower13 g B x ![a, b, d, e] + lower13 g B x ![a', b, d, e] := by
    have hs : ![c • a + a', b, d, e] =
        Function.update ![a, b, d, e] 0 (c • a + a') := by ext s; fin_cases s <;> rfl
    have ha : Function.update ![a, b, d, e] 0 a = ![a, b, d, e] := by ext s; fin_cases s <;> rfl
    have ha' : Function.update ![a, b, d, e] 0 a' = ![a', b, d, e] := by
      ext s; fin_cases s <;> rfl
    rw [hs, (lower13 g B x).map_update_add, (lower13 g B x).map_update_smul,
      RingHom.id_apply, smul_eq_mul, ha, ha']
  have hupd1 (c : ℝ) (a b b' d e : TangentSpace I x) :
      lower13 g B x ![a, c • b + b', d, e] =
        c * lower13 g B x ![a, b, d, e] + lower13 g B x ![a, b', d, e] := by
    have hs : ![a, c • b + b', d, e] =
        Function.update ![a, b, d, e] 1 (c • b + b') := by ext s; fin_cases s <;> rfl
    have hb : Function.update ![a, b, d, e] 1 b = ![a, b, d, e] := by ext s; fin_cases s <;> rfl
    have hb' : Function.update ![a, b, d, e] 1 b' = ![a, b', d, e] := by
      ext s; fin_cases s <;> rfl
    rw [hs, (lower13 g B x).map_update_add, (lower13 g B x).map_update_smul,
      RingHom.id_apply, smul_eq_mul, hb, hb']
  have hupd2 (c : ℝ) (a b d d' e : TangentSpace I x) :
      lower13 g B x ![a, b, c • d + d', e] =
        c * lower13 g B x ![a, b, d, e] + lower13 g B x ![a, b, d', e] := by
    have hs : ![a, b, c • d + d', e] =
        Function.update ![a, b, d, e] 2 (c • d + d') := by ext s; fin_cases s <;> rfl
    have hd : Function.update ![a, b, d, e] 2 d = ![a, b, d, e] := by ext s; fin_cases s <;> rfl
    have hd' : Function.update ![a, b, d, e] 2 d' = ![a, b, d', e] := by
      ext s; fin_cases s <;> rfl
    rw [hs, (lower13 g B x).map_update_add, (lower13 g B x).map_update_smul,
      RingHom.id_apply, smul_eq_mul, hd, hd']
  have hupd3 (c : ℝ) (a b d e e' : TangentSpace I x) :
      lower13 g B x ![a, b, d, c • e + e'] =
        c * lower13 g B x ![a, b, d, e] + lower13 g B x ![a, b, d, e'] := by
    have hs : ![a, b, d, c • e + e'] =
        Function.update ![a, b, d, e] 3 (c • e + e') := by ext s; fin_cases s <;> rfl
    have he : Function.update ![a, b, d, e] 3 e = ![a, b, d, e] := by ext s; fin_cases s <;> rfl
    have he' : Function.update ![a, b, d, e] 3 e' = ![a, b, d, e'] := by
      ext s; fin_cases s <;> rfl
    rw [hs, (lower13 g B x).map_update_add, (lower13 g B x).map_update_smul,
      RingHom.id_apply, smul_eq_mul, he, he']
  have h13 (v w z : TangentSpace I x) (hv : δ v = 0) (hw : δ w = 0) (hz : δ z = 0) :
      lower13 g B x ![u, v, w, z] = 0 := by
    have h := hδ u u v w z
    rw [hv, hw, hz, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero] at h
    have h3 : (3 * δ u) * lower13 g B x ![u, v, w, z] = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) hu)
  have h04 (a b c d : TangentSpace I x)
      (ha : δ a = 0) (hb : δ b = 0) (hc : δ c = 0) (hd : δ d = 0) :
      lower13 g B x ![a, b, c, d] = 0 := by
    have h := hδ u a b c d
    rw [ha, hb, hc, hd, zero_mul, zero_mul, zero_mul, zero_mul] at h
    have h2 : (2 * δ u) * lower13 g B x ![a, b, c, d] = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hu)
  have hA1 (a b c d : TangentSpace I x) (hb : δ b = 0) (hc : δ c = 0) (hd : δ d = 0) :
      lower13 g B x ![a, b, c, d] = 0 := by
    have ha : a = (δ a / δ u) • u + (a - (δ a / δ u) • u) := by abel
    rw [ha, hupd0, h13 b c d hb hc hd, h04 _ b c d (hker a) hb hc hd, mul_zero, add_zero]
  have hA2 (a b c d : TangentSpace I x) (hc : δ c = 0) (hd : δ d = 0) :
      lower13 g B x ![a, b, c, d] = 0 := by
    have hb : b = (δ b / δ u) • u + (b - (δ b / δ u) • u) := by abel
    have hbu : lower13 g B x ![a, u, c, d] = 0 := by
      rw [lower13_skew01 g hB x u a c d, neg_eq_zero]
      have ha : a = (δ a / δ u) • u + (a - (δ a / δ u) • u) := by abel
      rw [ha, hupd1 (δ a / δ u) u u (a - (δ a / δ u) • u) c d,
        hself01 u c d, h13 (a - (δ a / δ u) • u) c d (hker a) hc hd, mul_zero, add_zero]
    rw [hb, hupd1, hbu, hA1 a _ c d (hker b) hc hd, mul_zero, add_zero]
  have hA3 (a b c d : TangentSpace I x) (hd : δ d = 0) : lower13 g B x ![a, b, c, d] = 0 := by
    have hc : c = (δ c / δ u) • u + (c - (δ c / δ u) • u) := by abel
    have hcu : lower13 g B x ![a, b, u, d] = 0 := by
      have hb : b = (δ b / δ u) • u + (b - (δ b / δ u) • u) := by abel
      have hbu : lower13 g B x ![a, u, u, d] = 0 := by
        rw [lower13_skew01 g hB x u a u d, neg_eq_zero, h20]
      have hbk : lower13 g B x ![a, b - (δ b / δ u) • u, u, d] = 0 := by
        have ha : a = (δ a / δ u) • u + (a - (δ a / δ u) • u) := by abel
        rw [ha, hupd0 (δ a / δ u) u (a - (δ a / δ u) • u) (b - (δ b / δ u) • u) u d,
          h20, mul_zero, zero_add,
          lower13_pairSwap g hB x u d (a - (δ a / δ u) • u) (b - (δ b / δ u) • u)]
        exact h13 d (a - (δ a / δ u) • u) (b - (δ b / δ u) • u) hd (hker a) (hker b)
      rw [hb, hupd1, hbu, hbk, mul_zero, add_zero]
    rw [hc, hupd2, hcu, hA2 a b _ d (hker c) hd, mul_zero, add_zero]
  have hA4 (a b c d : TangentSpace I x) : lower13 g B x ![a, b, c, d] = 0 := by
    have hd : d = (δ d / δ u) • u + (d - (δ d / δ u) • u) := by abel
    have hdu : lower13 g B x ![a, b, c, u] = 0 := by
      have hc : c = (δ c / δ u) • u + (c - (δ c / δ u) • u) := by abel
      have hcu : lower13 g B x ![a, b, u, u] = 0 := hself23 a b u
      have hck : lower13 g B x ![a, b, c - (δ c / δ u) • u, u] = 0 := by
        rw [lower13_skew23 g hB x a b u (c - (δ c / δ u) • u), neg_eq_zero]
        exact hA3 a b u (c - (δ c / δ u) • u) (hker c)
      rw [hc, hupd2 (δ c / δ u) a b u (c - (δ c / δ u) • u) u, hcu, hck, mul_zero, add_zero]
    rw [hd, hupd3, hdu, hA3 a b c _ (hker d), mul_zero, add_zero]
  have hBcov0 : mlToCovForm 3 (lower13 g B x) = 0 := by
    refine covForm_ext I M 3 fun w ↦ ?_
    have hw : w = ![w 0, w 1, w 2, w 3] := by ext s; fin_cases s <;> rfl
    simp only [evalCov_mlToCovForm, evalCov_zero_tensor]
    rw [hw, hA4]
  exact (mlToCovForm_lower13_ne_zero_iff g B x).mpr hBx hBcov0

/-- Pointwise Chaki uniqueness for a generalized curvature tensor: at any point `x` where
`B x ≠ 0`, two Chaki pseudosymmetric `1`-forms `ε₁, ε₂` agree at `x`. -/
theorem evalOneForm_eq_of_isChakiPseudosymmetricAt_genCurv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) {ε₁ ε₂ : SmoothForm I M ℝ 1} {x : M} (hBx : B x ≠ 0)
    (h1 : IsChakiPseudosymmetricAt cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ε₁ x)
    (h2 : IsChakiPseudosymmetricAt cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ε₂ x) :
    evalOneForm ε₁ x = evalOneForm ε₂ x := by
  rw [isChakiPseudosymmetricAt_three_iff, isWeaklyTSymmetric04At_iff] at h1 h2
  let δ : TangentSpace I x →ₗ[ℝ] ℝ := (SmoothForm.degreeOneEquiv (ε₁ - ε₂) x).toLinearMap
  have hδ_apply (v : TangentSpace I x) :
      δ v = evalOneForm ε₁ x v - evalOneForm ε₂ x v := by
    change (SmoothForm.degreeOneEquiv (ε₁ - ε₂) x) v = _
    rw [SmoothForm.degreeOneEquiv_apply_apply_vec, ← evalOneForm_def, evalOneForm_sub]
  have hδ : δ = 0 := chaki_diff_eq_zero_of_ne_zero g hB hBx fun X X₁ X₂ X₃ X₄ ↦ by
    have e1 := h1 X X₁ X₂ X₃ X₄
    have e2 := h2 X X₁ X₂ X₃ X₄
    simp only [evalCov_mlToCovForm, evalOneForm_smul] at e1 e2
    simp only [hδ_apply]
    linarith
  exact funext fun u ↦ sub_eq_zero.mp (by
    have h0 := congrArg (fun f ↦ f u) hδ
    simpa only [hδ_apply, LinearMap.zero_apply] using h0)

/-- Pointwise Chaki reduction for a proper generalized curvature tensor: if `B` satisfies
`IsProperGenCurvTensor cov g B` and `IsWeaklyTSymmetric04At cov Bcov α σ σ σ σ x`, then `B`
satisfies `IsChakiPseudosymmetricAt cov 3 Bcov ε x` with `ε = (1 / 4) • (α + 2 • σ)`. -/
theorem isChakiPseudosymmetricAt_of_properGenCurv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsProperGenCurvTensor cov g B) {α σ : SmoothForm I M ℝ 1} {x : M}
    (hw : IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α σ σ σ σ x) :
    IsChakiPseudosymmetricAt cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y))
      ((1 / 4 : ℝ) • (α + (2 : ℝ) • σ)) x := by
  obtain ⟨hBg, hB1⟩ := (isProperGenCurvTensor_iff cov g B).mp hB
  rw [condB1_iff] at hB1
  rw [isChakiPseudosymmetricAt_three_iff, isWeaklyTSymmetric04At_iff]
  have hw' := (isWeaklyTSymmetric04At_iff cov _ α σ σ σ σ x).mp hw
  intro X X₁ X₂ X₃ X₄
  rw [hw' X X₁ X₂ X₃ X₄]
  simp only [evalCov_mlToCovForm, evalOneForm_smul, evalOneForm_add]
  have hcyc1 :
      evalOneForm (α - (2 : ℝ) • σ) x X * lower13 g B x ![X₁, X₂, X₃, X₄] +
        evalOneForm (α - (2 : ℝ) • σ) x X₁ * lower13 g B x ![X₂, X, X₃, X₄] +
        evalOneForm (α - (2 : ℝ) • σ) x X₂ * lower13 g B x ![X, X₁, X₃, X₄] = 0 := by
    have h0 := hB1 x X X₁ X₂ X₃ X₄
    rw [cyclic_covDeriv_genCurv g cov hBg hw X X₁ X₂ X₃ X₄] at h0
    exact h0
  have hcyc2 :
      evalOneForm (α - (2 : ℝ) • σ) x X * lower13 g B x ![X₃, X₄, X₁, X₂] +
        evalOneForm (α - (2 : ℝ) • σ) x X₃ * lower13 g B x ![X₄, X, X₁, X₂] +
        evalOneForm (α - (2 : ℝ) • σ) x X₄ * lower13 g B x ![X, X₃, X₁, X₂] = 0 := by
    have h0 := hB1 x X X₃ X₄ X₁ X₂
    rw [cyclic_covDeriv_genCurv g cov hBg hw X X₃ X₄ X₁ X₂] at h0
    exact h0
  simp only [evalOneForm_sub, evalOneForm_smul] at hcyc1 hcyc2
  rw [lower13_skew01 g hBg x X X₂ X₃ X₄, lower13_skew01 g hBg x X₁ X X₃ X₄] at hcyc1
  rw [lower13_pairSwap g hBg x X₁ X₂ X₃ X₄,
    lower13_pairSwap g hBg x X₁ X₂ X₄ X, lower13_skew23 g hBg x X₁ X₂ X X₄,
    lower13_pairSwap g hBg x X₁ X₂ X X₃, lower13_skew23 g hBg x X₁ X₂ X₃ X] at hcyc2
  linarith

/-- Equivalence on `WeakSymLocus` between weak `B`-symmetry and the Chaki condition for a smooth
proper generalized curvature tensor `B`. -/
theorem isWeaklyTSymmetric04_iff_chakiOnWeakSymLocus_of_properGenCurv [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsProperGenCurvTensor cov g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y))) :
    IsWeaklyTSymmetric04 cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) ↔
      ∃ ε : SmoothForm I M ℝ 1,
        ∀ x ∈ WeakSymLocus cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)),
          IsChakiPseudosymmetricAt cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ε x := by
  obtain ⟨hBg, _⟩ := (isProperGenCurvTensor_iff cov g B).mp hB
  rw [isWeaklyTSymmetric04_iff]
  exact ⟨fun ⟨α, β, bβ, γ, bγ, hw⟩ ↦ ⟨(1 / 4 : ℝ) • (α + (2 : ℝ) • ((1 / 2 : ℝ) • (β + γ))),
      fun x hx ↦ isChakiPseudosymmetricAt_of_properGenCurv g cov hB
        (isWeaklyTSymmetric04At_avg_of_genCurv g cov hBg hBs (hw x hx))⟩,
    fun ⟨ε, hε⟩ ↦ ⟨(2 : ℝ) • ε, ε, ε, ε, ε,
      fun x hx ↦ (isChakiPseudosymmetricAt_three_iff cov _ ε x).mp (hε x hx)⟩⟩

/-- Equivalence on `NonParallelLocus` between Tamássy–Binh weak `B`-symmetry and
`IsChakiPseudosymmetric` for a smooth proper generalized curvature tensor `B`. -/
theorem weaklyTSymmetricOnNonParallel_iff_isChakiPseudosymmetric_of_properGenCurv [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsProperGenCurvTensor cov g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y))) :
    (∃ α β bβ γ bγ : SmoothForm I M ℝ 1,
        ∀ x ∈ NonParallelLocus cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)),
          IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β bβ γ bγ x) ↔
      IsChakiPseudosymmetric cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) := by
  obtain ⟨hBg, _⟩ := (isProperGenCurvTensor_iff cov g B).mp hB
  rw [isChakiPseudosymmetric_iff]
  exact ⟨fun ⟨α, β, bβ, γ, bγ, hw⟩ ↦ ⟨(1 / 4 : ℝ) • (α + (2 : ℝ) • ((1 / 2 : ℝ) • (β + γ))),
      fun x hx ↦ isChakiPseudosymmetricAt_of_properGenCurv g cov hB
        (isWeaklyTSymmetric04At_avg_of_genCurv g cov hBg hBs (hw x hx))⟩,
    fun ⟨ε, hε⟩ ↦ ⟨(2 : ℝ) • ε, ε, ε, ε, ε,
      fun x hx ↦ (isChakiPseudosymmetricAt_three_iff cov _ ε x).mp (hε x hx)⟩⟩

/-- Global equivalence between Tamássy–Binh weak `B`-symmetry and `IsChakiPseudosymmetricWith`
for a smooth proper generalized curvature tensor `B`. -/
theorem weaklyTSymmetricGlobal_iff_isChakiPseudosymmetricWith_of_properGenCurv [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsProperGenCurvTensor cov g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y))) :
    (∃ α β bβ γ bγ : SmoothForm I M ℝ 1,
        ∀ x : M,
          IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β bβ γ bγ x) ↔
      ∃ ε : SmoothForm I M ℝ 1,
        IsChakiPseudosymmetricWith cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ε := by
  obtain ⟨hBg, _⟩ := (isProperGenCurvTensor_iff cov g B).mp hB
  simp only [isChakiPseudosymmetricWith_iff]
  exact ⟨fun ⟨α, β, bβ, γ, bγ, hw⟩ ↦ ⟨(1 / 4 : ℝ) • (α + (2 : ℝ) • ((1 / 2 : ℝ) • (β + γ))),
      fun x ↦ isChakiPseudosymmetricAt_of_properGenCurv g cov hB
        (isWeaklyTSymmetric04At_avg_of_genCurv g cov hBg hBs (hw x))⟩,
    fun ⟨ε, hε⟩ ↦ ⟨(2 : ℝ) • ε, ε, ε, ε, ε,
      fun x ↦ (isChakiPseudosymmetricAt_three_iff cov _ ε x).mp (hε x)⟩⟩

/-- If `B` is a smooth proper generalized curvature tensor for which `{ξ | CondB2 Bcov ξ} = {0}`,
then any global solution `(α, β, bβ, γ, bγ)` of `IsWeaklyTSymmetric04At` collapses to the Chaki
form `(2 • ε, ε, ε, ε, ε)` where `ε = (1 / 4) • (α + 2 • σ)` and `σ = (1 / 2) • (β + γ)`. -/
theorem eq_chakiForm_of_properGenCurv_of_condB2_trivial [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsProperGenCurvTensor cov g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)))
    (hB2 : ∀ ξ : SmoothForm I M ℝ 1,
      CondB2 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ξ → ξ = 0)
    {α β bβ γ bγ : SmoothForm I M ℝ 1}
    (hw : ∀ x : M,
      IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β bβ γ bγ x) :
    let σ := (1 / 2 : ℝ) • (β + γ)
    let ε := (1 / 4 : ℝ) • (α + (2 : ℝ) • σ)
    α = (2 : ℝ) • ε ∧ β = ε ∧ bβ = ε ∧ γ = ε ∧ bγ = ε := by
  by_cases hnt : Nontrivial E
  · obtain ⟨hBg, hB1⟩ := (isProperGenCurvTensor_iff cov g B).mp hB
    rw [condB1_iff] at hB1
    have hdense : Dense {x : M | B x ≠ 0} := dense_ne_zero_of_condB2_trivial hnt g hB2
    have hbβ : β = bβ := smoothForm_one_ext_dense hdense fun x hx ↦
      (evalOneForm_eq_of_isWeaklyTSymmetric04At_genCurv g cov hBg hBs hx (hw x)).1
    have hbγ : γ = bγ := smoothForm_one_ext_dense hdense fun x hx ↦
      (evalOneForm_eq_of_isWeaklyTSymmetric04At_genCurv g cov hBg hBs hx (hw x)).2
    have hw' (x : M) :
        IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β β γ γ x := by
      simpa only [← hbβ, ← hbγ] using hw x
    have hcondβ : CondB2 (fun y ↦ mlToCovForm 3 (lower13 g B y)) (α - (2 : ℝ) • β) := by
      rw [condB2_iff]
      intro x h i j k l
      simp only [evalCov_mlToCovForm]
      have h0 := hB1 x h i j k l
      rw [cyclic_covDeriv_genCurv g cov hBg (hw' x) h i j k l] at h0
      exact h0
    have hcondγ : CondB2 (fun y ↦ mlToCovForm 3 (lower13 g B y)) (α - (2 : ℝ) • γ) := by
      rw [condB2_iff]
      intro x h i j k l
      simp only [evalCov_mlToCovForm]
      have h0 := hB1 x h i j k l
      rw [cyclic_covDeriv_genCurv_gamma g cov hBg hBs (hw' x) h i j k l] at h0
      exact h0
    have hαβ : α = (2 : ℝ) • β := sub_eq_zero.mp (hB2 (α - (2 : ℝ) • β) hcondβ)
    have hαγ : α = (2 : ℝ) • γ := sub_eq_zero.mp (hB2 (α - (2 : ℝ) • γ) hcondγ)
    have hβγ : β = γ := smoothForm_one_ext fun x u ↦ by
      have h1 : evalOneForm ((2 : ℝ) • β) x u = evalOneForm ((2 : ℝ) • γ) x u := by
        rw [← hαβ, ← hαγ]
      simp only [evalOneForm_smul] at h1; linarith
    have hεβ : (1 / 4 : ℝ) • (α + (2 : ℝ) • ((1 / 2 : ℝ) • (β + γ))) = β :=
      smoothForm_one_ext fun x u ↦ by
        simp only [hαβ, ← hβγ, evalOneForm_smul, evalOneForm_add]; ring
    have hεγ : (1 / 4 : ℝ) • (α + (2 : ℝ) • ((1 / 2 : ℝ) • (β + γ))) = γ := hεβ.trans hβγ
    exact ⟨by rw [hεβ, hαβ], hεβ.symm, by rw [← hbβ, hεβ], hεγ.symm, by rw [← hbγ, hεγ]⟩
  · have hss : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hzero (η : SmoothForm I M ℝ 1) : η = 0 :=
      smoothForm_one_ext fun x u ↦ by
        have hu : u = 0 := hss.elim u 0
        rw [hu, evalOneForm_def, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
          map_zero, evalOneForm_zero]
    rw [hzero α, hzero β, hzero bβ, hzero γ, hzero bγ]
    simp

/-- Uniqueness of the weakly `B`-symmetric solution under trivial `(B2)` kernel (`main.tex`
lines 319–323): for a smooth proper generalized curvature tensor `B` with
`{ξ | CondB2 Bcov ξ} = {0}`, any two global solutions `(α₁, β₁, bβ₁, γ₁, bγ₁)` and
`(α₂, β₂, bβ₂, γ₂, bγ₂)` are equal. -/
theorem unique_isWeaklyTSymmetric04_of_properGenCurv_of_condB2_trivial [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsProperGenCurvTensor cov g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)))
    (hB2 : ∀ ξ : SmoothForm I M ℝ 1,
      CondB2 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ξ → ξ = 0)
    {α₁ β₁ bβ₁ γ₁ bγ₁ α₂ β₂ bβ₂ γ₂ bγ₂ : SmoothForm I M ℝ 1}
    (hw₁ : ∀ x : M,
      IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α₁ β₁ bβ₁ γ₁ bγ₁ x)
    (hw₂ : ∀ x : M,
      IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α₂ β₂ bβ₂ γ₂ bγ₂ x) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ bβ₁ = bβ₂ ∧ γ₁ = γ₂ ∧ bγ₁ = bγ₂ := by
  let ε₁ := (1 / 4 : ℝ) • (α₁ + (2 : ℝ) • ((1 / 2 : ℝ) • (β₁ + γ₁)))
  let ε₂ := (1 / 4 : ℝ) • (α₂ + (2 : ℝ) • ((1 / 2 : ℝ) • (β₂ + γ₂)))
  obtain ⟨hα₁, hβ₁, hbβ₁, hγ₁, hbγ₁⟩ :=
    eq_chakiForm_of_properGenCurv_of_condB2_trivial g cov hB hBs hB2 hw₁
  obtain ⟨hα₂, hβ₂, hbβ₂, hγ₂, hbγ₂⟩ :=
    eq_chakiForm_of_properGenCurv_of_condB2_trivial g cov hB hBs hB2 hw₂
  change α₁ = (2 : ℝ) • ε₁ at hα₁
  change β₁ = ε₁ at hβ₁
  change bβ₁ = ε₁ at hbβ₁
  change γ₁ = ε₁ at hγ₁
  change bγ₁ = ε₁ at hbγ₁
  change α₂ = (2 : ℝ) • ε₂ at hα₂
  change β₂ = ε₂ at hβ₂
  change bβ₂ = ε₂ at hbβ₂
  change γ₂ = ε₂ at hγ₂
  change bγ₂ = ε₂ at hbγ₂
  have hε : ε₁ = ε₂ := by
    by_cases hnt : Nontrivial E
    · obtain ⟨hBg, _⟩ := (isProperGenCurvTensor_iff cov g B).mp hB
      have hdense : Dense {x : M | B x ≠ 0} := dense_ne_zero_of_condB2_trivial hnt g hB2
      refine smoothForm_one_ext_dense hdense fun x hx ↦ ?_
      have hc₁ : IsChakiPseudosymmetricAt cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ε₁ x := by
        rw [isChakiPseudosymmetricAt_three_iff]
        have hx₁ := hw₁ x
        rw [hα₁, hβ₁, hbβ₁, hγ₁, hbγ₁] at hx₁
        exact hx₁
      have hc₂ : IsChakiPseudosymmetricAt cov 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)) ε₂ x := by
        rw [isChakiPseudosymmetricAt_three_iff]
        have hx₂ := hw₂ x
        rw [hα₂, hβ₂, hbβ₂, hγ₂, hbγ₂] at hx₂
        exact hx₂
      exact evalOneForm_eq_of_isChakiPseudosymmetricAt_genCurv g cov hBg hx hc₁ hc₂
    · have hss : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
      refine smoothForm_one_ext fun x u ↦ ?_
      have hu : u = 0 := hss.elim u 0
      simp only [hu, evalOneForm_def, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_zero]
  rw [hα₁, hβ₁, hbβ₁, hγ₁, hbγ₁, hα₂, hβ₂, hbβ₂, hγ₂, hbγ₂, hε]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end GeneralizedCurvatureWeakSymmetry

/-! ### 2. Mantica–Suh Curvature `2`-Form Recurrence `(B3)` -/

section ManticaSuhB3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Mantica–Suh theorem for a smooth generalized curvature tensor `B`: if `(α, β, β, γ, γ)`
satisfies `IsWeaklyTSymmetric04At` on `M`, then both `CondB3 cov Bcov (α - 2 • β)` and
`CondB3 cov Bcov (α - 2 • γ)` hold, and whenever `(α, β, β, γ, γ)` is not of Chaki form
`(2 • φ, φ, φ, φ, φ)`, there exists a nonzero `1`-form `η ≠ 0` satisfying `CondB3 cov Bcov η`. -/
theorem condB3_of_isWeaklyTSymmetric04At_genCurv [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)))
    {α β γ : SmoothForm I M ℝ 1}
    (hw : ∀ x : M,
      IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β β γ γ x) :
    CondB3 cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) (α - (2 : ℝ) • β) ∧
      CondB3 cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) (α - (2 : ℝ) • γ) ∧
      ((∀ φ : SmoothForm I M ℝ 1, ¬(α = (2 : ℝ) • φ ∧ β = φ ∧ γ = φ)) →
        ∃ η : SmoothForm I M ℝ 1, η ≠ 0 ∧
          CondB3 cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) η) := by
  have hbβ : CondB3 cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) (α - (2 : ℝ) • β) := by
    rw [condB3_iff]
    intro x h i j k l
    simp only [evalCov_mlToCovForm]
    exact cyclic_covDeriv_genCurv g cov hB (hw x) h i j k l
  have hbγ : CondB3 cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) (α - (2 : ℝ) • γ) := by
    rw [condB3_iff]
    intro x h i j k l
    simp only [evalCov_mlToCovForm]
    exact cyclic_covDeriv_genCurv_gamma g cov hB hBs (hw x) h i j k l
  refine ⟨hbβ, hbγ, fun hnot ↦ ?_⟩
  by_cases h1 : α - (2 : ℝ) • β ≠ 0
  · exact ⟨α - (2 : ℝ) • β, h1, hbβ⟩
  · by_cases h2 : α - (2 : ℝ) • γ ≠ 0
    · exact ⟨α - (2 : ℝ) • γ, h2, hbγ⟩
    · exfalso
      have hαβ : α = (2 : ℝ) • β := sub_eq_zero.mp (not_not.mp h1)
      have hαγ : α = (2 : ℝ) • γ := sub_eq_zero.mp (not_not.mp h2)
      have hβγ : β = γ := smoothForm_one_ext fun x u ↦ by
        have eq1 : evalOneForm ((2 : ℝ) • β) x u = evalOneForm ((2 : ℝ) • γ) x u := by
          rw [← hαβ, ← hαγ]
        simp only [evalOneForm_smul] at eq1; linarith
      exact hnot β ⟨hαβ, rfl, hβγ.symm⟩

/-- General `(α, β, bβ, γ, bγ)` version of Mantica–Suh's `(B3)` recurrence theorem for a smooth
everywhere-nonzero generalized curvature tensor `B`. -/
theorem condB3_of_isWeaklyTSymmetric04At_genCurv_of_ne_zero [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBs : SmoothCovForm (I := I) 3 (fun y ↦ mlToCovForm 3 (lower13 g B y)))
    (hBne : ∀ x : M, B x ≠ 0)
    {α β bβ γ bγ : SmoothForm I M ℝ 1}
    (hw : ∀ x : M,
      IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β bβ γ bγ x) :
    CondB3 cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) (α - (2 : ℝ) • β) ∧
      CondB3 cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) (α - (2 : ℝ) • γ) ∧
      ((∀ φ : SmoothForm I M ℝ 1,
          ¬(α = (2 : ℝ) • φ ∧ β = φ ∧ bβ = φ ∧ γ = φ ∧ bγ = φ)) →
        ∃ η : SmoothForm I M ℝ 1, η ≠ 0 ∧
          CondB3 cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) η) := by
  have hbβ : β = bβ := smoothForm_one_ext fun x u ↦
    congrArg (fun f ↦ f u) (evalOneForm_eq_of_isWeaklyTSymmetric04At_genCurv
      g cov hB hBs (hBne x) (hw x)).1
  have hbγ : γ = bγ := smoothForm_one_ext fun x u ↦
    congrArg (fun f ↦ f u) (evalOneForm_eq_of_isWeaklyTSymmetric04At_genCurv
      g cov hB hBs (hBne x) (hw x)).2
  have hw' (x : M) :
      IsWeaklyTSymmetric04At cov (fun y ↦ mlToCovForm 3 (lower13 g B y)) α β β γ γ x := by
    simpa only [← hbβ, ← hbγ] using hw x
  obtain ⟨c1, c2, hne⟩ := condB3_of_isWeaklyTSymmetric04At_genCurv g cov hB hBs hw'
  refine ⟨c1, c2, fun hnot ↦ hne fun φ ⟨h1, h2, h3⟩ ↦ ?_⟩
  exact hnot φ ⟨h1, h2, by rw [← hbβ, h2], h3, by rw [← hbγ, h3]⟩

/-- Specialization of Mantica–Suh's curvature `2`-form recurrence condition `(B3)` to the
Riemann curvature tensor under a Levi-Civita connection (`main.tex` lines 359–362): both
`CondB3 cov R (α - 2 • β)` and `CondB3 cov R (α - 2 • γ)` hold, and whenever `(α, β, β, γ, γ)`
is not of Chaki form `(2 • φ, φ, φ, φ, φ)`, `CondB3 cov R η` holds for a nonzero `1`-form `η`. -/
theorem condB3_paperRiemann04CovForm_of_weaklySymmetric [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {α β γ : SmoothForm I M ℝ 1}
    (hw : ∀ x : M, IsWeaklyTSymmetric04At cov (paperRiemann04CovForm g cov) α β β γ γ x) :
    CondB3 cov (paperRiemann04CovForm g cov) (α - (2 : ℝ) • β) ∧
      CondB3 cov (paperRiemann04CovForm g cov) (α - (2 : ℝ) • γ) ∧
      ((∀ φ : SmoothForm I M ℝ 1, ¬(α = (2 : ℝ) • φ ∧ β = φ ∧ γ = φ)) →
        ∃ η : SmoothForm I M ℝ 1, η ≠ 0 ∧ CondB3 cov (paperRiemann04CovForm g cov) η) := by
  rw [paperRiemann04CovForm_eq g cov] at hw ⊢
  exact condB3_of_isWeaklyTSymmetric04At_genCurv g cov
    (isGenCurvTensor_paperRiemann g cov hcov)
    (paperRiemann04CovForm_eq g cov ▸ smoothCovForm_paperRiemann04CovForm g cov) hw

/-- General `(α, β, bβ, γ, bγ)` specialization of Mantica–Suh's `(B3)` recurrence theorem to the
Riemann curvature tensor on a manifold with non-vanishing curvature. -/
theorem condB3_paperRiemann04CovForm_of_weaklySymmetric_of_ne_zero [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hRne : ∀ x : M, paperRiemann cov x ≠ 0)
    {α β bβ γ bγ : SmoothForm I M ℝ 1}
    (hw : ∀ x : M, IsWeaklyTSymmetric04At cov (paperRiemann04CovForm g cov) α β bβ γ bγ x) :
    CondB3 cov (paperRiemann04CovForm g cov) (α - (2 : ℝ) • β) ∧
      CondB3 cov (paperRiemann04CovForm g cov) (α - (2 : ℝ) • γ) ∧
      ((∀ φ : SmoothForm I M ℝ 1,
          ¬(α = (2 : ℝ) • φ ∧ β = φ ∧ bβ = φ ∧ γ = φ ∧ bγ = φ)) →
        ∃ η : SmoothForm I M ℝ 1, η ≠ 0 ∧ CondB3 cov (paperRiemann04CovForm g cov) η) := by
  rw [paperRiemann04CovForm_eq g cov] at hw ⊢
  exact condB3_of_isWeaklyTSymmetric04At_genCurv_of_ne_zero g cov
    (isGenCurvTensor_paperRiemann g cov hcov)
    (paperRiemann04CovForm_eq g cov ▸ smoothCovForm_paperRiemann04CovForm g cov) hRne hw

end ManticaSuhB3

end Papers.arxiv_1405_2181
