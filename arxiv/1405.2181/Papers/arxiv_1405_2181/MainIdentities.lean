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

public import Papers.arxiv_1405_2181.MasterIdentity

import PaperLib.Geometry.GeometricFlowsMinMax.CovFormLaplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Pseudosymmetry Criteria for Weakly Symmetric, Chaki, and Recurrent Manifolds (`arXiv:1405.2181v2`)

Formalizes Theorem 4.1 and Corollaries 4.1–4.7 (including the strengthened closedness-free
Corollary 4.4 remark and the closedness hypothesis on `π` / `φ` in Corollaries 4.2 and 4.6)
(`main.tex`, lines 457–542):

- Equivalences and sufficient conditions for `T`-semisymmetry, Deszcz `T`-pseudosymmetry, and
  Ricci-generalized `T`-pseudosymmetry under weak `T`-symmetry of Type III and Chaki
  `T`-pseudosymmetry.
- Generalized curvature tensor Kulkarni–Nomizu criteria (`weaklyBSymmetricIII_*` and
  `chakiBPseudosymmetric_*`).
- Corollary 4.7: every `T`-recurrent Riemannian manifold is
  `T`-semisymmetric (`isTSemisymmetric_of_isTRecurrent` and
  `isTSemisymmetric_of_isTRecurrent_riemannianBundle`).
-/

public section

noncomputable section

open Bundle Bornology CovariantDerivative FiberBundle Filter Function LinearMap Manifold
open LinearMap (BilinForm)
open LinearMap.BilinForm (kulkarniNomizu kulkarniNomizu_apply wedgeEndo wedgeEndoBilin
  wedgeEndo_apply wedgeEndoBilin_apply)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

section MasterIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section WithMetricAndConn

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-! ### 4. Pseudosymmetry Criteria for Weakly Symmetric and Chaki Pseudosymmetric Manifolds -/

private theorem exists_smul_on_tachibana_locus {k : ℕ}
    (A : Π x : M, BilinForm ℝ (TangentSpace I x))
    (T : (x : M) → MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I x) ℝ) :
    (∃ L : M → ℝ,
      ∀ x ∈ {y : M | ∃ X Y : TangentSpace I y, tachibanaML (A y) (T y) X Y ≠ 0},
        ∀ X Y : TangentSpace I x,
          curvatureActML (paperRiemann cov x) (T x) X Y =
            L x • tachibanaML (A x) (T x) X Y) ↔
      ∀ x : M, LinearlyDependentPair
        (curvatureActTensor (paperRiemann cov x) (T x))
        (tachibanaTensor (A x) (T x)) := by
  refine ⟨fun ⟨L, hL⟩ x ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : ∃ X Y : TangentSpace I x, tachibanaML (A x) (T x) X Y ≠ 0
    · refine linearlyDependentPair_of_eq_smul (L x) ?_
      ext u; simp [hL x hx]
    · push Not at hx
      have hzero : tachibanaTensor (A x) (T x) = 0 := by ext u; simp [hx]
      exact (linearlyDependentPair_iff _ _).mpr ⟨0, 1, Or.inr one_ne_zero, by simp [hzero]⟩
  · have hex (x : M) : ∃ c : ℝ,
        (∃ X Y : TangentSpace I x, tachibanaML (A x) (T x) X Y ≠ 0) →
          curvatureActTensor (paperRiemann cov x) (T x) =
            c • tachibanaTensor (A x) (T x) := by
      by_cases hx : ∃ X Y : TangentSpace I x, tachibanaML (A x) (T x) X Y ≠ 0
      · have hne : tachibanaTensor (A x) (T x) ≠ 0 := by
          rcases hx with ⟨X, Y, hXY⟩
          intro hz; apply hXY; ext w
          have hev := congrArg
            (fun M' : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k + 2) ↦ TangentSpace I x) ℝ ↦
              M' (Fin.append w ![X, Y])) hz
          rcases fin_append_eval w X Y with ⟨hw, hX, hY⟩
          simpa only [tachibanaTensor_apply, hw, hX, hY, _root_.zero_apply] using hev
        rcases eq_smul_of_linearlyDependentPair hne (h x) with ⟨c, hc⟩
        exact ⟨c, fun _ ↦ hc⟩
      · exact ⟨0, fun hx' ↦ False.elim (hx hx')⟩
    choose L hL using hex
    refine ⟨L, fun x hx X Y ↦ ?_⟩
    ext w
    have hev := congrArg
      (fun M' : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k + 2) ↦ TangentSpace I x) ℝ ↦
        M' (Fin.append w ![X, Y])) (hL x hx)
    rcases fin_append_eval w X Y with ⟨hw, hX, hY⟩
    simpa only [curvatureActTensor_apply, tachibanaTensor_apply, _root_.smul_apply,
      hw, hX, hY] using hev

/-- Characterization of `T`-semisymmetry for a weakly `T`-symmetric semi-Riemannian manifold of
Type III: `R · T = 0` if and only if `-dα ⊗ T + Q(π ⊗ π - ∇π, T) = 0`. -/
theorem weaklyTSymmetricIII_isTSemisymmetric_iff (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm) :
    IsTSemisymmetric cov (fun x ↦ toMultilinear I M p (T x)) ↔
      ∀ x : M,
        -twoFormTensorProd (mextDeriv α.1 x) (toMultilinear I M p (T x)) +
          tachibanaTensor (assocJ cov piForm x) (toMultilinear I M p (T x)) = 0 := by
  rw [isTSemisymmetric_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← curvatureActTensor_eq_zero_iff,
    curvatureActTensor_weaklyTSymmetricIII g cov hcov hT hsym x]

/-- Pointwise vector-evaluated characterization of `T`-semisymmetry under weak `T`-symmetry of
Type III. -/
theorem weaklyTSymmetricIII_isTSemisymmetric_iff_apply (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm) :
    IsTSemisymmetric cov (fun x ↦ toMultilinear I M p (T x)) ↔
      ∀ (x : M) (X Y : TangentSpace I x) (w : Fin (p + 1) → TangentSpace I x),
        -mextDeriv α.1 x ![X, Y] * evalCov I M p (T x) w +
          tachibanaML (assocJ cov piForm x) (toMultilinear I M p (T x)) X Y w = 0 := by
  rw [isTSemisymmetric_iff]
  refine ⟨fun h x X Y w ↦ ?_, fun h x X Y ↦ ?_⟩
  · rw [← master_curvatureAct_weaklyTSymmetricIII g cov hcov hT hsym x X Y w, h x X Y]; rfl
  · ext w; rw [master_curvatureAct_weaklyTSymmetricIII g cov hcov hT hsym x X Y w, h x X Y w]; rfl

/-- Characterization of Deszcz `T`-pseudosymmetry under weak `T`-symmetry of Type III:
`(M, g)` is Deszcz `T`-pseudosymmetric if and only if `-dα ⊗ T + Q(J, T)` and `Q(g, T)` are
pointwise linearly dependent at every `x ∈ M`. -/
theorem weaklyTSymmetricIII_isDeszczPseudosymmetric_iff (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm) :
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x)) ↔
      ∀ x : M, LinearlyDependentPair
        (-twoFormTensorProd (mextDeriv α.1 x) (toMultilinear I M p (T x)) +
          tachibanaTensor (assocJ cov piForm x) (toMultilinear I M p (T x)))
        (tachibanaTensor (g x).toBilinForm (toMultilinear I M p (T x))) := by
  rw [isDeszczPseudosymmetric_iff]
  have hloc : DeszczLocus g (fun x ↦ toMultilinear I M p (T x)) =
      {y : M | ∃ X Y : TangentSpace I y,
        tachibanaML (g y).toBilinForm (toMultilinear I M p (T y)) X Y ≠ 0} := by
    ext y; simp
  rw [hloc]
  refine (exists_smul_on_tachibana_locus cov (fun x ↦ (g x).toBilinForm)
    (fun x ↦ toMultilinear I M p (T x))).trans (forall_congr' fun x ↦ ?_)
  rw [curvatureActTensor_weaklyTSymmetricIII g cov hcov hT hsym x]

/-- Characterization of Ricci-generalized `T`-pseudosymmetry under weak `T`-symmetry of Type III:
`(M, g)` is Ricci-generalized `T`-pseudosymmetric if and only if `-dα ⊗ T + Q(J, T)` and
`Q(S, T)` are pointwise linearly dependent at every `x ∈ M`. -/
theorem weaklyTSymmetricIII_isRicciGenPseudosymmetric_iff (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm) :
    IsRicciGenPseudosymmetric cov (fun x ↦ toMultilinear I M p (T x)) ↔
      ∀ x : M, LinearlyDependentPair
        (-twoFormTensorProd (mextDeriv α.1 x) (toMultilinear I M p (T x)) +
          tachibanaTensor (assocJ cov piForm x) (toMultilinear I M p (T x)))
        (tachibanaTensor (paperRicci cov x) (toMultilinear I M p (T x))) := by
  rw [isRicciGenPseudosymmetric_iff]
  have hloc : RicciGenLocus cov (fun x ↦ toMultilinear I M p (T x)) =
      {y : M | ∃ X Y : TangentSpace I y,
        tachibanaML (paperRicci cov y) (toMultilinear I M p (T y)) X Y ≠ 0} := by
    ext y; simp
  rw [hloc]
  refine (exists_smul_on_tachibana_locus cov (fun x ↦ paperRicci cov x)
    (fun x ↦ toMultilinear I M p (T x))).trans (forall_congr' fun x ↦ ?_)
  rw [curvatureActTensor_weaklyTSymmetricIII g cov hcov hT hsym x]

/-- Under weak `T`-symmetry of Type III, if `α` is closed and `π ⊗ π - ∇π = 0`, then `(M, g)`
is `T`-semisymmetric. -/
theorem weaklyTSymmetricIII_isTSemisymmetric_of_assocJ_eq_zero
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm)
    (hα : α.IsClosed) (hJ : ∀ x : M, assocJ cov piForm x = 0) :
    IsTSemisymmetric cov (fun x ↦ toMultilinear I M p (T x)) := by
  rw [weaklyTSymmetricIII_isTSemisymmetric_iff g cov hcov hT hsym]
  intro x
  rw [(SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero α).mp hα x,
    twoFormTensorProd_zero_left, hJ x]
  ext u; simp

/-- Under weak `T`-symmetry of Type III, if `α` is closed and `π ⊗ π - ∇π = L • g`, then `(M, g)`
is Deszcz `T`-pseudosymmetric with factor `L`. -/
theorem weaklyTSymmetricIII_isDeszczPseudosymmetric_of_assocJ_smul_metric
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm)
    (hα : α.IsClosed) (L : M → ℝ)
    (hJ : ∀ x : M, assocJ cov piForm x = L x • (g x).toBilinForm) :
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x)) := by
  rw [isDeszczPseudosymmetric_iff]
  refine ⟨L, fun x _ X Y ↦ ?_⟩
  ext w
  rw [master_curvatureAct_weaklyTSymmetricIII g cov hcov hT hsym x X Y w,
    (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero α).mp hα x]
  simp [hJ x]

/-- Under weak `T`-symmetry of Type III, if `α` is closed and `π ⊗ π - ∇π = L • S`, then `(M, g)`
is Ricci-generalized `T`-pseudosymmetric with factor `L`. -/
theorem weaklyTSymmetricIII_isRicciGenPseudosymmetric_of_assocJ_smul_ricci
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm)
    (hα : α.IsClosed) (L : M → ℝ)
    (hJ : ∀ x : M, assocJ cov piForm x = L x • paperRicci cov x) :
    IsRicciGenPseudosymmetric cov (fun x ↦ toMultilinear I M p (T x)) := by
  rw [isRicciGenPseudosymmetric_iff]
  refine ⟨L, fun x _ X Y ↦ ?_⟩
  ext w
  rw [master_curvatureAct_weaklyTSymmetricIII g cov hcov hT hsym x X Y w,
    (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero α).mp hα x]
  simp [hJ x]

/-- Under weak `T`-symmetry of Type III, if `α` is closed and `Q(J, T) = 0`, then `(M, g)` is
`T`-semisymmetric. -/
theorem weaklyTSymmetricIII_isTSemisymmetric_of_tachibana_eq_zero
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm)
    (hα : α.IsClosed)
    (hQ : ∀ (x : M) (X Y : TangentSpace I x),
      tachibanaML (assocJ cov piForm x) (toMultilinear I M p (T x)) X Y = 0) :
    IsTSemisymmetric cov (fun x ↦ toMultilinear I M p (T x)) := by
  rw [weaklyTSymmetricIII_isTSemisymmetric_iff g cov hcov hT hsym]
  intro x
  rw [(SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero α).mp hα x,
    twoFormTensorProd_zero_left]
  ext u; simp [hQ]

/-- Under weak `T`-symmetry of Type III, if `α` is closed and `Q(J, T)` is linearly dependent
with `Q(g, T)` at every point, then `(M, g)` is Deszcz `T`-pseudosymmetric. -/
theorem weaklyTSymmetricIII_isDeszczPseudosymmetric_of_linearlyDependent
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm)
    (hα : α.IsClosed)
    (hdep : ∀ x : M, LinearlyDependentPair
      (tachibanaTensor (assocJ cov piForm x) (toMultilinear I M p (T x)))
      (tachibanaTensor (g x).toBilinForm (toMultilinear I M p (T x)))) :
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x)) := by
  rw [weaklyTSymmetricIII_isDeszczPseudosymmetric_iff g cov hcov hT hsym]
  intro x
  rw [(SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero α).mp hα x,
    twoFormTensorProd_zero_left, neg_zero, zero_add]
  exact hdep x

/-- Under weak `T`-symmetry of Type III, if `α` is closed and `Q(J, T)` is linearly dependent
with `Q(S, T)` at every point, then `(M, g)` is Ricci-generalized `T`-pseudosymmetric. -/
theorem weaklyTSymmetricIII_isRicciGenPseudosymmetric_of_linearlyDependent_ricci
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm)
    (hα : α.IsClosed)
    (hdep : ∀ x : M, LinearlyDependentPair
      (tachibanaTensor (assocJ cov piForm x) (toMultilinear I M p (T x)))
      (tachibanaTensor (paperRicci cov x) (toMultilinear I M p (T x)))) :
    IsRicciGenPseudosymmetric cov (fun x ↦ toMultilinear I M p (T x)) := by
  rw [weaklyTSymmetricIII_isRicciGenPseudosymmetric_iff g cov hcov hT hsym]
  intro x
  rw [(SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero α).mp hα x,
    twoFormTensorProd_zero_left, neg_zero, zero_add]
  exact hdep x

/-- A weakly `B`-symmetric manifold of Type III with closed `α` and closed `piForm` satisfying
`B = L₁ (J ∧ J)` is `B`-semisymmetric. -/
theorem weaklyBSymmetricIII_isSemisymmetric_of_kulkarniNomizu_assocJ
    (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (_hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    {α piForm : SmoothForm I M ℝ 1}
    (hsym : IsWeaklyTSymmetricIIIWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) α piForm)
    (hα : α.IsClosed) (hpi : piForm.IsClosed) (L₁ : M → ℝ)
    (hB_eq : ∀ x : M, lower13 g B x =
      L₁ x • quadToML (kulkarniNomizu (assocJ cov piForm x) (assocJ cov piForm x))) :
    IsTSemisymmetric cov (lower13 g B) := by
  have hts := weaklyTSymmetricIII_isTSemisymmetric_of_tachibana_eq_zero g cov hcov hBsm hsym hα
    fun x X Y ↦ by
      have hJsymm := (isClosed_iff_forall_isSymm_assocJ cov hcov.torsion piForm).mp hpi x
      rw [toMultilinear_mlToCovForm, hB_eq x, tachibanaML_smul_right,
        tachibanaML_kulkarniNomizu_self hJsymm, smul_zero]
  simpa only [toMultilinear_mlToCovForm] using hts

/-- A weakly `B`-symmetric manifold of Type III with closed `α` and closed `piForm` satisfying
`B = L₁ (D₁ ∧ D₁)` for `D₁ = L₂ g - J` obeys `R · B = L₂ Q(g, B)` everywhere and is Deszcz
`B`-pseudosymmetric. -/
theorem weaklyBSymmetricIII_isDeszczPseudosymmetric_of_kulkarniNomizu_sub
    (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (_hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    {α piForm : SmoothForm I M ℝ 1}
    (hsym : IsWeaklyTSymmetricIIIWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) α piForm)
    (hα : α.IsClosed) (hpi : piForm.IsClosed) (L₁ L₂ : M → ℝ)
    (hB_eq : ∀ x : M, lower13 g B x =
      L₁ x • quadToML (kulkarniNomizu (L₂ x • (g x).toBilinForm - assocJ cov piForm x)
        (L₂ x • (g x).toBilinForm - assocJ cov piForm x))) :
    (∀ (x : M) (X Y : TangentSpace I x),
      curvatureActML (paperRiemann cov x) (lower13 g B x) X Y =
        L₂ x • tachibanaML (g x).toBilinForm (lower13 g B x) X Y) ∧
      IsDeszczPseudosymmetric g cov (lower13 g B) := by
  have hmain (x : M) (X Y : TangentSpace I x) :
      curvatureActML (paperRiemann cov x) (lower13 g B x) X Y =
        L₂ x • tachibanaML (g x).toBilinForm (lower13 g B x) X Y := by
    let D₁ : BilinForm ℝ (TangentSpace I x) := L₂ x • (g x).toBilinForm - assocJ cov piForm x
    have hJsymm := (isClosed_iff_forall_isSymm_assocJ cov hcov.torsion piForm).mp hpi x
    have hDsymm : D₁.IsSymm := ⟨fun u v ↦ by simp [D₁, g.apply_comm x u v, hJsymm.eq u v]⟩
    have hQ0 : tachibanaML D₁ (lower13 g B x) X Y = 0 := by
      rw [hB_eq x, tachibanaML_smul_right, tachibanaML_kulkarniNomizu_self hDsymm, smul_zero]
    rw [tachibanaML_sub_left, tachibanaML_smul_left, sub_eq_zero] at hQ0
    ext w
    have hm := master_curvatureAct_weaklyTSymmetricIII g cov hcov hBsm hsym x X Y w
    rw [toMultilinear_mlToCovForm, evalCov_mlToCovForm,
      (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero α).mp hα x] at hm
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, neg_zero, zero_mul,
      zero_add] at hm
    rw [hm, ← hQ0]
  exact ⟨hmain, (isDeszczPseudosymmetric_iff g cov _).mpr ⟨L₂, fun x _ X Y ↦ hmain x X Y⟩⟩

/-- A weakly `B`-symmetric manifold of Type III with closed `α` and closed `piForm` satisfying
`B = L₃ (D₂ ∧ D₂)` for `D₂ = L₄ S - J` obeys `R · B = L₄ Q(S, B)` everywhere and is
Ricci-generalized `B`-pseudosymmetric. -/
theorem weaklyBSymmetricIII_isRicciGenPseudosymmetric_of_kulkarniNomizu_sub
    (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (_hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    {α piForm : SmoothForm I M ℝ 1}
    (hsym : IsWeaklyTSymmetricIIIWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) α piForm)
    (hα : α.IsClosed) (hpi : piForm.IsClosed) (L₃ L₄ : M → ℝ)
    (hB_eq : ∀ x : M, lower13 g B x =
      L₃ x • quadToML (kulkarniNomizu (L₄ x • paperRicci cov x - assocJ cov piForm x)
        (L₄ x • paperRicci cov x - assocJ cov piForm x))) :
    (∀ (x : M) (X Y : TangentSpace I x),
      curvatureActML (paperRiemann cov x) (lower13 g B x) X Y =
        L₄ x • tachibanaML (paperRicci cov x) (lower13 g B x) X Y) ∧
      IsRicciGenPseudosymmetric cov (lower13 g B) := by
  have hmain (x : M) (X Y : TangentSpace I x) :
      curvatureActML (paperRiemann cov x) (lower13 g B x) X Y =
        L₄ x • tachibanaML (paperRicci cov x) (lower13 g B x) X Y := by
    let D₂ : BilinForm ℝ (TangentSpace I x) := L₄ x • paperRicci cov x - assocJ cov piForm x
    have hJsymm := (isClosed_iff_forall_isSymm_assocJ cov hcov.torsion piForm).mp hpi x
    have hSsymm := isSymm_paperRicci g cov hcov x
    have hDsymm : D₂.IsSymm := ⟨fun u v ↦ by simp [D₂, hSsymm.eq u v, hJsymm.eq u v]⟩
    have hQ0 : tachibanaML D₂ (lower13 g B x) X Y = 0 := by
      rw [hB_eq x, tachibanaML_smul_right, tachibanaML_kulkarniNomizu_self hDsymm, smul_zero]
    rw [tachibanaML_sub_left, tachibanaML_smul_left, sub_eq_zero] at hQ0
    ext w
    have hm := master_curvatureAct_weaklyTSymmetricIII g cov hcov hBsm hsym x X Y w
    rw [toMultilinear_mlToCovForm, evalCov_mlToCovForm,
      (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero α).mp hα x] at hm
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, neg_zero, zero_mul,
      zero_add] at hm
    rw [hm, ← hQ0]
  exact ⟨hmain, (isRicciGenPseudosymmetric_iff cov _).mpr ⟨L₄, fun x _ X Y ↦ hmain x X Y⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem neg_twoFormTensorProd_smul_two {p : ℕ}
    (T : Π x : M, CovForm I M p x) (φ : SmoothForm I M ℝ 1) (x : M) :
    -(twoFormTensorProd (mextDeriv ((2 : ℝ) • φ).1 x) (toMultilinear I M p (T x))) =
      (-(2 : ℝ)) • twoFormTensorProd (mextDeriv φ.1 x) (toMultilinear I M p (T x)) := by
  rw [mextDeriv_smul_apply (2 : ℝ) φ x, twoFormTensorProd_smul_left]
  ext u; simp [smul_eq_mul]

/-- Characterization of `T`-semisymmetry for a Chaki `T`-pseudosymmetric manifold:
`R · T = 0` if and only if `-2 dφ ⊗ T + Q(φ ⊗ φ - ∇φ, T) = 0`. -/
theorem chakiPseudosymmetric_isTSemisymmetric_iff (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ) :
    IsTSemisymmetric cov (fun x ↦ toMultilinear I M p (T x)) ↔
      ∀ x : M,
        (-(2 : ℝ)) • twoFormTensorProd (mextDeriv φ.1 x) (toMultilinear I M p (T x)) +
          tachibanaTensor (assocJ cov φ x) (toMultilinear I M p (T x)) = 0 := by
  rw [weaklyTSymmetricIII_isTSemisymmetric_iff g cov hcov hT (toWeaklyIII_of_chaki hchaki)]
  refine forall_congr' fun x ↦ ?_
  rw [neg_twoFormTensorProd_smul_two T φ x]

/-- Characterization of Deszcz `T`-pseudosymmetry for a Chaki `T`-pseudosymmetric manifold. -/
theorem chakiPseudosymmetric_isDeszczPseudosymmetric_iff (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ) :
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x)) ↔
      ∀ x : M, LinearlyDependentPair
        ((-(2 : ℝ)) • twoFormTensorProd (mextDeriv φ.1 x) (toMultilinear I M p (T x)) +
          tachibanaTensor (assocJ cov φ x) (toMultilinear I M p (T x)))
        (tachibanaTensor (g x).toBilinForm (toMultilinear I M p (T x))) := by
  rw [weaklyTSymmetricIII_isDeszczPseudosymmetric_iff g cov hcov hT (toWeaklyIII_of_chaki hchaki)]
  refine forall_congr' fun x ↦ ?_
  rw [neg_twoFormTensorProd_smul_two T φ x]

/-- Characterization of Ricci-generalized `T`-pseudosymmetry for a Chaki `T`-pseudosymmetric
manifold. -/
theorem chakiPseudosymmetric_isRicciGenPseudosymmetric_iff (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ) :
    IsRicciGenPseudosymmetric cov (fun x ↦ toMultilinear I M p (T x)) ↔
      ∀ x : M, LinearlyDependentPair
        ((-(2 : ℝ)) • twoFormTensorProd (mextDeriv φ.1 x) (toMultilinear I M p (T x)) +
          tachibanaTensor (assocJ cov φ x) (toMultilinear I M p (T x)))
        (tachibanaTensor (paperRicci cov x) (toMultilinear I M p (T x))) := by
  rw [weaklyTSymmetricIII_isRicciGenPseudosymmetric_iff g cov hcov hT
    (toWeaklyIII_of_chaki hchaki)]
  refine forall_congr' fun x ↦ ?_
  rw [neg_twoFormTensorProd_smul_two T φ x]

/-- A Chaki `T`-pseudosymmetric manifold with closed `φ` and `φ ⊗ φ - ∇φ = 0` is
`T`-semisymmetric. -/
theorem chakiPseudosymmetric_isTSemisymmetric_of_isClosed_of_assocJ_eq_zero
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ)
    (hφ : φ.IsClosed) (hJ : ∀ x : M, assocJ cov φ x = 0) :
    IsTSemisymmetric cov (fun x ↦ toMultilinear I M p (T x)) :=
  weaklyTSymmetricIII_isTSemisymmetric_of_assocJ_eq_zero g cov hcov hT
    (toWeaklyIII_of_chaki hchaki) (hφ.smul (2 : ℝ)) hJ

/-- Strengthened closedness-free criterion: a Chaki `T`-pseudosymmetric manifold satisfying
`φ ⊗ φ - ∇φ = 0` everywhere is automatically `T`-semisymmetric (`φ` is automatically closed). -/
theorem chakiPseudosymmetric_isTSemisymmetric_of_assocJ_eq_zero
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ)
    (hJ : ∀ x : M, assocJ cov φ x = 0) :
    IsTSemisymmetric cov (fun x ↦ toMultilinear I M p (T x)) :=
  chakiPseudosymmetric_isTSemisymmetric_of_isClosed_of_assocJ_eq_zero g cov hcov hT hchaki
    (isClosed_of_assocJ_eq_zero cov hcov.torsion hJ) hJ

/-- A Chaki `T`-pseudosymmetric manifold with closed `φ` and `φ ⊗ φ - ∇φ = L • g` is Deszcz
`T`-pseudosymmetric. -/
theorem chakiPseudosymmetric_isDeszczPseudosymmetric_of_isClosed_of_assocJ_smul_metric
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ)
    (hφ : φ.IsClosed) (L : M → ℝ)
    (hJ : ∀ x : M, assocJ cov φ x = L x • (g x).toBilinForm) :
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x)) :=
  weaklyTSymmetricIII_isDeszczPseudosymmetric_of_assocJ_smul_metric g cov hcov hT
    (toWeaklyIII_of_chaki hchaki) (hφ.smul (2 : ℝ)) L hJ

/-- Strengthened closedness-free criterion: a Chaki `T`-pseudosymmetric manifold satisfying
`φ ⊗ φ - ∇φ = L • g` everywhere is Deszcz `T`-pseudosymmetric without assuming `φ` is closed. -/
theorem chakiPseudosymmetric_isDeszczPseudosymmetric_of_assocJ_smul_metric
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ)
    (L : M → ℝ) (hJ : ∀ x : M, assocJ cov φ x = L x • (g x).toBilinForm) :
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x)) :=
  chakiPseudosymmetric_isDeszczPseudosymmetric_of_isClosed_of_assocJ_smul_metric g cov hcov hT
    hchaki (isClosed_of_assocJ_eq_smul_metric g cov hcov L hJ) L hJ

/-- A Chaki `T`-pseudosymmetric manifold with closed `φ` and `φ ⊗ φ - ∇φ = L • S` is
Ricci-generalized `T`-pseudosymmetric. -/
theorem chakiPseudosymmetric_isRicciGenPseudosymmetric_of_isClosed_of_assocJ_smul_ricci
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ)
    (hφ : φ.IsClosed) (L : M → ℝ)
    (hJ : ∀ x : M, assocJ cov φ x = L x • paperRicci cov x) :
    IsRicciGenPseudosymmetric cov (fun x ↦ toMultilinear I M p (T x)) :=
  weaklyTSymmetricIII_isRicciGenPseudosymmetric_of_assocJ_smul_ricci g cov hcov hT
    (toWeaklyIII_of_chaki hchaki) (hφ.smul (2 : ℝ)) L hJ

/-- Strengthened closedness-free criterion: a Chaki `T`-pseudosymmetric manifold satisfying
`φ ⊗ φ - ∇φ = L • S` everywhere is Ricci-generalized `T`-pseudosymmetric without assuming `φ` is
closed. -/
theorem chakiPseudosymmetric_isRicciGenPseudosymmetric_of_assocJ_smul_ricci
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ)
    (L : M → ℝ) (hJ : ∀ x : M, assocJ cov φ x = L x • paperRicci cov x) :
    IsRicciGenPseudosymmetric cov (fun x ↦ toMultilinear I M p (T x)) :=
  chakiPseudosymmetric_isRicciGenPseudosymmetric_of_isClosed_of_assocJ_smul_ricci g cov hcov hT
    hchaki (isClosed_of_assocJ_eq_smul_ricci g cov hcov L hJ) L hJ

/-- A Chaki `T`-pseudosymmetric manifold with closed `φ` and `Q(φ ⊗ φ - ∇φ, T) = 0` is
`T`-semisymmetric. -/
theorem chakiPseudosymmetric_isTSemisymmetric_of_tachibana_eq_zero
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ) (hφ : φ.IsClosed)
    (hQ : ∀ (x : M) (X Y : TangentSpace I x),
      tachibanaML (assocJ cov φ x) (toMultilinear I M p (T x)) X Y = 0) :
    IsTSemisymmetric cov (fun x ↦ toMultilinear I M p (T x)) :=
  weaklyTSymmetricIII_isTSemisymmetric_of_tachibana_eq_zero g cov hcov hT
    (toWeaklyIII_of_chaki hchaki) (hφ.smul (2 : ℝ)) hQ

/-- A Chaki `T`-pseudosymmetric manifold with closed `φ` such that `Q(φ ⊗ φ - ∇φ, T)` and
`Q(g, T)` are pointwise linearly dependent is Deszcz `T`-pseudosymmetric. -/
theorem chakiPseudosymmetric_isDeszczPseudosymmetric_of_linearlyDependent
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ) (hφ : φ.IsClosed)
    (hdep : ∀ x : M, LinearlyDependentPair
      (tachibanaTensor (assocJ cov φ x) (toMultilinear I M p (T x)))
      (tachibanaTensor (g x).toBilinForm (toMultilinear I M p (T x)))) :
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x)) :=
  weaklyTSymmetricIII_isDeszczPseudosymmetric_of_linearlyDependent g cov hcov hT
    (toWeaklyIII_of_chaki hchaki) (hφ.smul (2 : ℝ)) hdep

/-- A Chaki `T`-pseudosymmetric manifold with closed `φ` such that `Q(φ ⊗ φ - ∇φ, T)` and
`Q(S, T)` are pointwise linearly dependent is Ricci-generalized `T`-pseudosymmetric. -/
theorem chakiPseudosymmetric_isRicciGenPseudosymmetric_of_linearlyDependent_ricci
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ) (hφ : φ.IsClosed)
    (hdep : ∀ x : M, LinearlyDependentPair
      (tachibanaTensor (assocJ cov φ x) (toMultilinear I M p (T x)))
      (tachibanaTensor (paperRicci cov x) (toMultilinear I M p (T x)))) :
    IsRicciGenPseudosymmetric cov (fun x ↦ toMultilinear I M p (T x)) :=
  weaklyTSymmetricIII_isRicciGenPseudosymmetric_of_linearlyDependent_ricci g cov hcov hT
    (toWeaklyIII_of_chaki hchaki) (hφ.smul (2 : ℝ)) hdep

/-- A Chaki `B`-pseudosymmetric manifold with closed `φ` satisfying `B = L₁ (H ∧ H)` for
`H = φ ⊗ φ - ∇φ` is `B`-semisymmetric. -/
theorem chakiBPseudosymmetric_isSemisymmetric_of_kulkarniNomizu_assocJ
    (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    {φ : SmoothForm I M ℝ 1}
    (hchaki : IsChakiPseudosymmetricWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) φ)
    (hφ : φ.IsClosed) (L₁ : M → ℝ)
    (hB_eq : ∀ x : M, lower13 g B x =
      L₁ x • quadToML (kulkarniNomizu (assocJ cov φ x) (assocJ cov φ x))) :
    IsTSemisymmetric cov (lower13 g B) :=
  weaklyBSymmetricIII_isSemisymmetric_of_kulkarniNomizu_assocJ g cov hcov hB hBsm
    (toWeaklyIII_of_chaki hchaki) (hφ.smul (2 : ℝ)) hφ L₁ hB_eq

/-- A Chaki `B`-pseudosymmetric manifold with closed `φ` satisfying `B = L₁ (D₁ ∧ D₁)` for
`D₁ = L₂ g - H` and `H = φ ⊗ φ - ∇φ` obeys `R · B = L₂ Q(g, B)` everywhere and is Deszcz
`B`-pseudosymmetric. -/
theorem chakiBPseudosymmetric_isDeszczPseudosymmetric_of_kulkarniNomizu_sub
    (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    {φ : SmoothForm I M ℝ 1}
    (hchaki : IsChakiPseudosymmetricWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) φ)
    (hφ : φ.IsClosed) (L₁ L₂ : M → ℝ)
    (hB_eq : ∀ x : M, lower13 g B x =
      L₁ x • quadToML (kulkarniNomizu (L₂ x • (g x).toBilinForm - assocJ cov φ x)
        (L₂ x • (g x).toBilinForm - assocJ cov φ x))) :
    (∀ (x : M) (X Y : TangentSpace I x),
      curvatureActML (paperRiemann cov x) (lower13 g B x) X Y =
        L₂ x • tachibanaML (g x).toBilinForm (lower13 g B x) X Y) ∧
      IsDeszczPseudosymmetric g cov (lower13 g B) :=
  weaklyBSymmetricIII_isDeszczPseudosymmetric_of_kulkarniNomizu_sub g cov hcov hB hBsm
    (toWeaklyIII_of_chaki hchaki) (hφ.smul (2 : ℝ)) hφ L₁ L₂ hB_eq

/-- A Chaki `B`-pseudosymmetric manifold with closed `φ` satisfying `B = L₃ (D₂ ∧ D₂)` for
`D₂ = L₄ S - H` and `H = φ ⊗ φ - ∇φ` obeys `R · B = L₄ Q(S, B)` everywhere and is
Ricci-generalized `B`-pseudosymmetric. -/
theorem chakiBPseudosymmetric_isRicciGenPseudosymmetric_of_kulkarniNomizu_sub
    (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    {φ : SmoothForm I M ℝ 1}
    (hchaki : IsChakiPseudosymmetricWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) φ)
    (hφ : φ.IsClosed) (L₃ L₄ : M → ℝ)
    (hB_eq : ∀ x : M, lower13 g B x =
      L₃ x • quadToML (kulkarniNomizu (L₄ x • paperRicci cov x - assocJ cov φ x)
        (L₄ x • paperRicci cov x - assocJ cov φ x))) :
    (∀ (x : M) (X Y : TangentSpace I x),
      curvatureActML (paperRiemann cov x) (lower13 g B x) X Y =
        L₄ x • tachibanaML (paperRicci cov x) (lower13 g B x) X Y) ∧
      IsRicciGenPseudosymmetric cov (lower13 g B) :=
  weaklyBSymmetricIII_isRicciGenPseudosymmetric_of_kulkarniNomizu_sub g cov hcov hB hBsm
    (toWeaklyIII_of_chaki hchaki) (hφ.smul (2 : ℝ)) hφ L₃ L₄ hB_eq

end WithMetricAndConn

/-! ### 5. Every `T`-Recurrent Riemannian Manifold is `T`-Semisymmetric -/

omit [T2Space M] in
private def toContMDiffRiemannianMetricOfPos
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hg_pos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) where
  inner x := g x
  symm x v w := g.apply_comm x v w
  pos x v hv := hg_pos x v hv
  isVonNBounded x := by
    let e : E ≃L[ℝ] TangentSpace I x :=
      ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
        (mem_baseSet_trivializationAt E (TangentSpace I) x)).symm
    by_cases hnt : Nontrivial E
    · let qBilin : BilinForm ℝ E := (g x).toBilinForm.comp e.toLinearMap e.toLinearMap
      let qL : E →L[ℝ] E →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          (LinearMap.toContinuousLinearMap.toLinearMap.comp qBilin)
      let q : E → ℝ := fun u ↦ g x (e u) (e u)
      have hq_eq : q = fun u ↦ qL u u := by
        funext u; simp [q, qL, qBilin]
      have hq_cont : Continuous q := by
        rw [hq_eq]; exact Continuous.clm_apply qL.continuous continuous_id
      have hne : (Metric.sphere (0 : E) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr zero_le_one
      obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hq_cont.continuousOn
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0; rw [h0, Metric.mem_sphere, dist_self] at hu₀; norm_num at hu₀
      have hC : 0 < q u₀ := hg_pos x (e u₀) (e.map_ne_zero_iff.mpr hu₀_ne)
      refine ((NormedSpace.isVonNBounded_ball ℝ E (Real.sqrt (1 / q u₀))).image
        e.toContinuousLinearMap).subset ?_
      intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      change g x v v < 1 at hv
      rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀' hC]
      by_cases hv0 : e.symm v = 0
      · rw [hv0, norm_zero, sq, mul_zero, mul_zero]; exact zero_lt_one
      · have hn_pos : 0 < ‖e.symm v‖ := norm_pos_iff.mpr hv0
        have hmem : ‖e.symm v‖⁻¹ • e.symm v ∈ Metric.sphere (0 : E) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg
            hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
        have hle : q u₀ ≤ q (‖e.symm v‖⁻¹ • e.symm v) := hmin hmem
        have hscale : q (‖e.symm v‖⁻¹ • e.symm v) = ‖e.symm v‖⁻¹ ^ 2 * g x v v := by
          simp only [q, map_smul, _root_.smul_apply, smul_eq_mul, e.apply_symm_apply]
          ring
        rw [hscale] at hle
        have hmul : q u₀ * ‖e.symm v‖ ^ 2 ≤ g x v v := by
          calc q u₀ * ‖e.symm v‖ ^ 2
              ≤ (‖e.symm v‖⁻¹ ^ 2 * g x v v) * ‖e.symm v‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hle (sq_nonneg _)
            _ = g x v v := by field_simp [hn_pos.ne']
        exact hmul.trans_lt hv
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ((NormedSpace.isVonNBounded_ball ℝ E 1).image e.toContinuousLinearMap).subset ?_
      intro v _
      refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
      rw [← e.apply_symm_apply v, Subsingleton.elim (0 : E) (e.symm v)]
      rfl
  contMDiff := g.contMDiff

private theorem isOpen_nonParallelLocus
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {p : ℕ} {T : Π x : M, CovForm I M p x}
    (hT : SmoothCovForm (I := I) p T) :
    IsOpen (NonParallelLocus cov p T) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases (mem_nonParallelLocus_iff cov p T x).mp hx with ⟨X₀, w₀, hne⟩
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ X₀
  choose W hW hWx using fun i : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (w₀ i)
  have hWeq : (fun i ↦ W i x) = w₀ := funext hWx
  rw [← hWeq] at hne
  let conn := covFormConnOfCov I M cov p
  let _ := instContMDiffCovariantDerivativeCovFormConnOfCov I M cov p
  have hdT : SmoothCovForm (I := I) p (fun y ↦ conn T y (X y)) :=
    (smoothCovForm_def p _).mpr (conn.contMDiff_apply hX ((smoothCovForm_def p T).mp hT))
  have hsm : ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ evalCov I M p (conn T y (X y)) (fun i ↦ W i y)) :=
    (smoothCovForm_iff p _).mp hdT W hW
  have hcont : Continuous (fun y ↦ covDeriv0k cov p T y (X y) (fun i ↦ W i y)) :=
    hsm.continuous.congr fun y ↦ (covDeriv0k_def cov p T y (X y) (fun i ↦ W i y)).symm
  have hopen : IsOpen {y : M | covDeriv0k cov p T y (X y) (fun i ↦ W i y) ≠ 0} :=
    isOpen_ne_fun hcont continuous_const
  exact Filter.mem_of_superset (hopen.mem_nhds hne) fun y hy ↦
    (mem_nonParallelLocus_iff cov p T y).mpr ⟨X y, fun i ↦ W i y, hy⟩

private theorem continuous_curvatureActML_eval
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] {p : ℕ} {T : Π x : M, CovForm I M p x}
    (hT : SmoothCovForm (I := I) p T)
    {X Y : Π y : M, TangentSpace I y} {W : Fin (p + 1) → Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hW : ∀ i, CMDiff ∞ (T% (W i))) :
    Continuous (fun y ↦ curvatureActML (paperRiemann cov y) (toMultilinear I M p (T y))
      (X y) (Y y) (fun i ↦ W i y)) := by
  have hterm (s : Fin (p + 1)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ evalCov I M p (T y)
        (Function.update (fun i ↦ W i y) s (cov.curvatureTensor y (X y) (Y y) (W s y)))) := by
    let W' : Fin (p + 1) → Π y : M, TangentSpace I y :=
      Function.update W s (cov.curvatureOperator X Y (W s))
    have hW' (i : Fin (p + 1)) : CMDiff ∞ (T% (W' i)) := by
      by_cases hi : i = s
      · subst hi; simpa [W'] using cov.contMDiff_curvatureOperator hX hY (hW i)
      · simpa [W', hi] using hW i
    refine ((smoothCovForm_iff p T).mp hT W' hW').congr fun y ↦ ?_
    congr 1; ext i
    by_cases hi : i = s
    · subst hi; simp [W', cov.curvatureTensor_apply y hX hY (hW i)]
    · simp [W', hi]
  have hsum : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ∑ s : Fin (p + 1), evalCov I M p (T y)
      (Function.update (fun i ↦ W i y) s (cov.curvatureTensor y (X y) (Y y) (W s y)))) :=
    ContMDiff.sum fun s _ ↦ hterm s
  refine hsum.continuous.congr fun y ↦ ?_
  rw [curvatureActML_apply]
  simp only [toMultilinear_apply, paperRiemann_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsm := evalCov_update_smul I M p (T y) s (fun i ↦ W i y) (-1 : ℝ)
    (cov.curvatureTensor y (X y) (Y y) (W s y))
  rw [neg_one_smul, neg_one_mul] at hsm
  linarith

/-- Every `T`-recurrent Riemannian manifold `(M, g)` (`g` positive-definite) is
`T`-semisymmetric. -/
theorem isTSemisymmetric_of_isTRecurrent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hg_pos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    (hrec : IsTRecurrent cov p T) :
    IsTSemisymmetric cov (fun x ↦ toMultilinear I M p (T x)) := by
  let gR := toContMDiffRiemannianMetricOfPos g hg_pos
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gR.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle gR
  have hg_inner (y : M) (u v : TangentSpace I y) : g y u v = inner ℝ u v := rfl
  have hLC_std : g.IsLeviCivitaConnection (leviCivitaConnection I M) :=
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner hg_inner).mpr
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I)
  have hcov_eq (Y : Π y : M, TangentSpace I y) (hY : CMDiff ∞ (T% Y)) (y : M)
      (u : TangentSpace I y) : cov Y y u = leviCivitaConnection I M Y y u :=
    hcov.uniqueness hLC_std (hY.mdifferentiableAt (by simp)) u
  have hT_sm := (smoothCovForm_def p T).mp hT
  have hconn_eq (y : M) (u : TangentSpace I y) :
      covFormConnOfCov I M cov p T y u = covFormConn I M p T y u := by
    rw [covFormConn_def]
    exact covFormConnOfCov_eq_of_eq_on_contMDiff I M hcov_eq p hT_sm y u
  let f : M → ℝ := fun y ↦ covFormNormSq I M p (T y)
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f := contMDiff_covFormNormSq I M p hT_sm
  have hdf (y : M) (v : TangentSpace I y) :
      mvfderiv I f y v = 2 * covFormInner I M p (covFormConnOfCov I M cov p T y v) (T y) := by
    have hm := mvfderiv_covFormInner I M p hT_sm hT_sm y v
    have hf_eq : f = fun y ↦ covFormInner I M p (T y) (T y) :=
      funext fun y ↦ covFormNormSq_def I M p (T y)
    rw [hf_eq]
    rw [covFormInner_comm I M p (T y), ← two_mul, ← hconn_eq y v] at hm
    exact hm
  obtain ⟨α, hα_rec⟩ := (isTRecurrent_iff cov p T).mp hrec
  let U_L := NonParallelLocus cov p T
  have hU_open : IsOpen U_L := isOpen_nonParallelLocus cov hT
  have hα_weak {y : M} (hy : y ∈ U_L) : IsWeaklyTSymmetricIIIAt cov p T α 0 y :=
    (isTRecurrentAt_iff cov p T α y).mp (hα_rec y hy)
  have hf_pos {y : M} (hy : y ∈ U_L) : 0 < f y := by
    have hTy_ne : T y ≠ 0 := by
      intro h0
      rcases (mem_nonParallelLocus_iff cov p T y).mp hy with ⟨X₀, w₀, hne⟩
      apply hne
      have hr := (isWeaklyTSymmetricIIIAt_iff cov p T α 0 y).mp (hα_weak hy) X₀ w₀
      rw [h0] at hr
      simpa [covectorActML_apply] using hr
    refine lt_of_le_of_ne (covFormNormSq_nonneg I M p (T y)) fun h0 ↦ hTy_ne ?_
    refine covForm_ext I M p fun w ↦ ?_
    have hb := abs_evalCov_le_covFormNorm_mul_prod I M p (T y) w
    have h0' : f y = 0 := h0.symm
    change |evalCov I M p (T y) w| ≤ covFormNorm I M p (T y) * ∏ j, ‖w j‖ at hb
    rw [covFormNorm_def] at hb
    change |evalCov I M p (T y) w| ≤ √(f y) * ∏ j, ‖w j‖ at hb
    rw [h0', Real.sqrt_zero, zero_mul, abs_nonpos_iff] at hb
    simpa using hb
  have honeZero (y : M) (v : TangentSpace I y) : oneFormToCovForm (I := I) 0 y v = 0 := by
    rw [oneFormToCovForm_apply]; rfl
  have hdf_rec {y : M} (hy : y ∈ U_L) (v : TangentSpace I y) :
      mvfderiv I f y v = 2 * evalOneForm α y v * f y := by
    have hconn_smul : covFormConnOfCov I M cov p T y v = evalOneForm α y v • T y := by
      refine covForm_ext I M p fun w ↦ ?_
      have hr := (isWeaklyTSymmetricIIIAt_iff cov p T α 0 y).mp (hα_weak hy) v w
      rw [covDeriv0k_def] at hr
      simpa [covectorActML_apply, honeZero] using hr
    rw [hdf y v, hconn_smul, covFormInner_smul_left, ← covFormNormSq_def]
    ring
  let gLog : M → ℝ := fun z ↦ (1 / 2 : ℝ) * Real.log (f z)
  have hgLog_sm {y : M} (hy : y ∈ U_L) : ContMDiffAt I 𝓘(ℝ) ∞ gLog y :=
    contMDiffAt_const.mul ((Real.contDiffAt_log.2 (hf_pos hy).ne').contMDiffAt.comp y (hf_sm y))
  have hdgLog {y : M} (hy : y ∈ U_L) (v : TangentSpace I y) :
      mvfderiv I gLog y v = α.1 y ![v] := by
    have hlog_at : ContDiffAt ℝ ∞ Real.log (f y) := Real.contDiffAt_log.2 (hf_pos hy).ne'
    have hlog_d : DifferentiableAt ℝ Real.log (f y) :=
      hlog_at.differentiableAt (by simp)
    have hf_md : MDifferentiableAt I 𝓘(ℝ) f y := (hf_sm y).mdifferentiableAt (by simp)
    have hc := mvfderiv_comp_apply_of_differentiableAt hlog_d hf_md v
    have hdl : fderiv ℝ Real.log (f y) (mvfderiv I f y v) = (f y)⁻¹ * mvfderiv I f y v := by
      rw [(Real.hasStrictDerivAt_log (hf_pos hy).ne').hasDerivAt.hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    have hc_mul : mvfderiv I gLog y v = (1 / 2 : ℝ) * mvfderiv I (Real.log ∘ f) y v := by
      have hm1 : MDifferentiableAt I 𝓘(ℝ) (fun _ : M ↦ (1 / 2 : ℝ)) y :=
        (contMDiffAt_const (c := (1 / 2 : ℝ)) (I := I) (I' := 𝓘(ℝ))
          (n := ∞) (x := y)).mdifferentiableAt (by simp)
      have hm2 : MDifferentiableAt I 𝓘(ℝ) (Real.log ∘ f) y :=
        (hlog_at.contMDiffAt.comp y (hf_sm y)).mdifferentiableAt (by simp)
      have hm := mvfderiv_fun_mul hm1 hm2
      have hconst : mvfderiv I (fun _ : M ↦ (1 / 2 : ℝ)) y = 0 := by
        ext w; rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
      have hmg := congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L v) hm
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hconst,
        _root_.zero_apply, mul_zero, add_zero] at hmg
      exact hmg
    rw [hc_mul, hc, hdl, hdf_rec hy v]
    have hfy : f y ≠ 0 := (hf_pos hy).ne'
    rw [← evalOneForm_def]
    field_simp [hfy]
  have hdα_zero {x : M} (hx : x ∈ U_L) (u v : TangentSpace I x) :
      mextDeriv α.1 x ![u, v] = 0 := by
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    rw [SmoothForm.mextDeriv_apply_one (hU.mdifferentiableAt (by simp))
      (hV.mdifferentiableAt (by simp))]
    have hevV : (fun y ↦ α.1 y ![V y]) =ᶠ[𝓝 x] fun y ↦ mvfderiv I gLog y (V y) := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact (hdgLog hy (V y)).symm
    have hevU : (fun y ↦ α.1 y ![U y]) =ᶠ[𝓝 x] fun y ↦ mvfderiv I gLog y (U y) := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact (hdgLog hy (U y)).symm
    let _ : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    have hcomm := _root_.mvfderiv_mlieBracket (hgLog_sm hx) (by simp)
      (hU.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))
    rw [hevV.mvfderiv_eq, hevU.mvfderiv_eq, ← hdgLog hx (mlieBracket I U V x), hcomm]
    ring
  have hact_UL {x : M} (hx : x ∈ U_L) (X Y : TangentSpace I x)
      (w : Fin (p + 1) → TangentSpace I x) :
      curvatureActML (paperRiemann cov x) (toMultilinear I M p (T x)) X Y w = 0 := by
    rw [master_curvatureAct_on_open g cov hcov hT hU_open (fun y hy ↦ hα_weak hy) hx X Y w,
      hdα_zero hx X Y, assocJ_zero, tachibanaML_zero_left]
    simp
  rw [isTSemisymmetric_iff]
  intro x X₀ Y₀
  ext w₀
  rw [_root_.zero_apply]
  by_cases hx : x ∈ closure U_L
  · obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ X₀
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ Y₀
    choose W hW hWx using fun i : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (w₀ i)
    have hWeq : (fun i ↦ W i x) = w₀ := funext hWx
    rw [← hWeq]
    let ψ : M → ℝ := fun y ↦ curvatureActML (paperRiemann cov y) (toMultilinear I M p (T y))
      (X y) (Y y) (fun i ↦ W i y)
    have hψ_cont : Continuous ψ := continuous_curvatureActML_eval cov hT hX hY hW
    have hsub : closure U_L ⊆ {y : M | ψ y = 0} :=
      closure_minimal (fun y hy ↦ hact_UL hy (X y) (Y y) (fun i ↦ W i y))
        (isClosed_eq hψ_cont continuous_const)
    exact hsub hx
  · have hV_open : IsOpen (closure U_L)ᶜ := isClosed_closure.isOpen_compl
    have hpar : ∀ y ∈ (closure U_L)ᶜ, IsWeaklyTSymmetricIIIAt cov p T 0 0 y := by
      intro y hy
      rw [isWeaklyTSymmetricIIIAt_iff]
      intro u w
      have hy_not : y ∉ U_L := fun hyU ↦ hy (subset_closure hyU)
      rw [mem_nonParallelLocus_iff] at hy_not
      push Not at hy_not
      rw [hy_not u w]
      simp [covectorActML_apply, honeZero]
    rw [master_curvatureAct_on_open g cov hcov hT hV_open hpar hx X₀ Y₀ w₀, assocJ_zero,
      tachibanaML_zero_left]
    simp

/-- Specialization of `isTSemisymmetric_of_isTRecurrent` to a `C^∞` `RiemannianBundle` with its
standard Levi-Civita connection `leviCivitaConnection I M`. -/
theorem isTSemisymmetric_of_isTRecurrent_riemannianBundle
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    (hrec : IsTRecurrent (leviCivitaConnection I M) p T) :
    IsTSemisymmetric (leviCivitaConnection I M) (fun x ↦ toMultilinear I M p (T x)) :=
  isTSemisymmetric_of_isTRecurrent (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
    (fun x v hv ↦ by
      rw [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
      exact real_inner_self_pos.mpr hv)
    (leviCivitaConnection I M)
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I M)
    hT hrec

end MasterIdentity

end Papers.arxiv_1405_2181
