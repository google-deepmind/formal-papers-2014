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

public import Papers.arxiv_1405_2181.MainIdentities
public import Papers.arxiv_1405_2181.CoordMetrics

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Torseforming Vector Fields, Walker Identity, and Weyl Pseudosymmetry (`arXiv:1405.2181v1`)

Formalizes the second half of Section 4 (`main.tex`, lines 546–618)
under standard Lean axioms:

- **Torseforming `1`-form bridge & fundamental properties (i)–(vi)** (`main.tex:546–576`):
  - Equivalence between `IsTorseForming` for `formSharpVec g om` and `IsTorseFormingOneForm`.
  - `(i)` Norm-squared derivative identity and non-isotropy of non-recurrent torseforming vector
    fields (`g(V, V) = 0` on an open set forces `a = 0` on that set).
  - `(ii)` Scaling invariance by constants and an explicit non-torseforming non-constant smooth
    function multiple `f • V` on an open Euclidean submanifold `U ⊆ ℝ³`.
  - `(iii)` Constant-norm / unit torseforming vector fields (`g(V̂, V̂) = ε`): closedness of `ω̂`,
    exact coefficient formula `τ = -(a / ε) ω̂`, and `∇_X V̂ = a(X - (1 / ε) ω̂(X) V̂)`.
  - `(iv)` Equivalence of closedness of `ω` and `τ` when `V` is non-recurrent (`a ≠ 0`,
    `g(V,V) ≠ 0`) and `da ∧ ω = 0`, and its converse when `ω` and `τ` are both closed.
  - `(v)` Constant nonzero norm implies closedness of `ω`.
  - `(vi)` Closedness of `ω` implies linear dependence of `ω` and `τ` (`dω = τ ∧ ω = 0`), hence
    `∇_X V = a X + b ω(X) V` and `(∇_X ω)(Y) = a g(X, Y) + b ω(X) ω(Y)`.
- **Corollaries 4.8 and 4.9 (`main.tex:579–593`)**:
  Closed torseforming `1`-form `π` (`b = 1`) in weakly `T`-symmetric Type III and Chaki
  `T`-pseudosymmetric manifolds implies Deszcz `T`-pseudosymmetry (`R · T = a Q(g, T)`).
- **Generalized Walker identity (Equation (4.2), `main.tex:595–610`)**:
  Cyclic curvature-action identity `IsWalkerCurvTensor g cov B` forces `d(α + 2π) = 0` on
  `{x | B x ≠ 0}` for weakly `B`-symmetric Type III manifolds (`dφ = 0` for Chaki), yielding
  Deszcz pseudosymmetry when only one of `α, π` is closed (or for unit proper torseforming with
  `a / (-ε) = 1`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function LinearMap Manifold Set
open LinearMap (BilinForm)
open TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1405_2181

section TorseFormingProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

omit [ContMDiffCovariantDerivative cov ∞] in
/-- A smooth `1`-form `om` satisfies `IsTorseFormingOneForm` if and only if its metric-sharp
vector field `formSharpVec g om` satisfies `IsTorseForming`. -/
theorem isTorseForming_formSharpVec_iff (hcov : g.IsLeviCivitaConnection cov)
    (om : SmoothForm I M ℝ 1) (a : M → ℝ) (τ : SmoothForm I M ℝ 1) :
    IsTorseForming cov (formSharpVec g om) a τ ↔ IsTorseFormingOneForm cov g om a τ := by
  have hV_sm : CMDiff ∞ (T% (formSharpVec g om)) := contMDiff_formSharpVec g om
  have hom_md (x : M) : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E 0))
      (covFormSection I M 0 (oneFormToCovForm om)) x :=
    (((smoothCovForm_def 0 _).mp (smoothCovForm_oneFormToCovForm om)) x).mdifferentiableAt (by simp)
  have hderiv (x : M) (X Y : TangentSpace I x) :
      covDeriv0k cov 0 (oneFormToCovForm om) x X ![Y] =
        g x (cov (formSharpVec g om) x X) Y := by
    obtain ⟨YS, hYS, rfl⟩ := exists_contMDiff_section_eq I E ∞ Y
    have hY_md := (hYS x).mdifferentiableAt (by simp)
    have hV_md := (hV_sm x).mdifferentiableAt (by simp)
    rw [covDeriv0k_def, evalCov_zero, Matrix.cons_val_zero,
      covFormConnOfCov_zero_apply I M cov (hom_md x) hY_md X]
    have heq : (fun y ↦ oneFormToCovForm om y (YS y)) = fun y ↦ g y (formSharpVec g om y) (YS y) :=
      funext fun y ↦ by rw [oneFormToCovForm_apply, ← evalOneForm_def, apply_formSharpVec]
    rw [heq, hcov.isMetricCompatible.mvfderiv_eq hV_md hY_md X, apply_formSharpVec,
      oneFormToCovForm_apply, ← evalOneForm_def]
    ring
  rw [isTorseForming_iff, isTorseFormingOneForm_iff]
  refine ⟨fun h x X Y ↦ ?_, fun h x X ↦ ?_⟩
  · rw [hderiv x X Y, h x X, map_add, map_smul, map_smul, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, apply_formSharpVec]
  · refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun Y ↦ ?_)
    have h1 := h x X Y
    rw [hderiv x X Y] at h1
    change g x (cov (formSharpVec g om) x X - (a x • X + evalOneForm τ x X • formSharpVec g om x))
      Y = 0
    rw [map_sub, _root_.sub_apply, h1, map_add, map_smul, map_smul, _root_.add_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, apply_formSharpVec, sub_self]

omit [ContMDiffCovariantDerivative cov ∞] in
/-- Covariant derivative formula for the `1`-form dual `om(X) = g(V, X)` of a smooth vector field
`V`: `(∇_X om)(Y) = g(∇_X V, Y)`. -/
theorem covDeriv0k_metricFlat_eq (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (om : SmoothForm I M ℝ 1)
    (hom : ∀ (x : M) (X : TangentSpace I x), g x (V x) X = evalOneForm om x X)
    (x : M) (X Y : TangentSpace I x) :
    covDeriv0k cov 0 (oneFormToCovForm om) x X ![Y] = g x (cov V x X) Y := by
  obtain ⟨YS, hYS, rfl⟩ := exists_contMDiff_section_eq I E ∞ Y
  have hom_md : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E 0))
      (covFormSection I M 0 (oneFormToCovForm om)) x :=
    (((smoothCovForm_def 0 _).mp (smoothCovForm_oneFormToCovForm om)) x).mdifferentiableAt (by simp)
  have heq : (fun y ↦ oneFormToCovForm om y (YS y)) = fun y ↦ g y (V y) (YS y) :=
    funext fun y ↦ by rw [oneFormToCovForm_apply, ← evalOneForm_def, hom y (YS y)]
  rw [covDeriv0k_def, evalCov_zero, Matrix.cons_val_zero,
    covFormConnOfCov_zero_apply I M cov hom_md ((hYS x).mdifferentiableAt (by simp)) X, heq,
    hcov.isMetricCompatible.mvfderiv_eq ((hV x).mdifferentiableAt (by simp))
      ((hYS x).mdifferentiableAt (by simp)) X, hom x (cov YS x X), oneFormToCovForm_apply,
    ← evalOneForm_def]
  ring

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Derivative formula for the squared length `g(V, V)` of a torseforming vector field:
`X(g(V, V)) = 2 a g(X, V) + 2 τ(X) g(V, V)`. -/
theorem mvfderiv_torseForming_self (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} {τ : SmoothForm I M ℝ 1} (ht : IsTorseForming cov V a τ)
    (x : M) (X : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (V y) (V y)) x X =
      2 * a x * g x X (V x) + 2 * evalOneForm τ x X * g x (V x) (V x) := by
  have hV_md := (hV x).mdifferentiableAt (by simp)
  rw [isTorseForming_iff] at ht
  rw [hcov.isMetricCompatible.mvfderiv_eq hV_md hV_md X, g.apply_comm x (V x) (cov V x X),
    ht x X, map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

omit [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Property `(i)`: a smooth torseforming vector field that is isotropic on an open neighborhood
`U` of `x` (`g(V, V) = 0` on `U`) is necessarily recurrent at `x` (`a x = 0`, provided `V x ≠ 0`).
Equivalently, if `a x ≠ 0` and `V x ≠ 0`, `g(V, V)` cannot vanish identically on any open
neighborhood of `x`. -/
theorem recurrent_at_of_torseForming_isotropic_on_open (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} {τ : SmoothForm I M ℝ 1} (ht : IsTorseForming cov V a τ)
    {U : Set M} (hU : IsOpen U) (hiso : ∀ y ∈ U, g y (V y) (V y) = 0)
    {x : M} (hx : x ∈ U) (hVx : V x ≠ 0) :
    a x = 0 := by
  have hzero : mvfderiv I (fun y ↦ g y (V y) (V y)) x = 0 := by
    have hev : (fun y ↦ g y (V y) (V y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hiso⟩
    ext X
    rw [hev.mvfderiv_eq, _root_.zero_apply]
    change mvfderiv I (fun _ : M ↦ (0 : ℝ)) x X = 0
    rw [mvfderiv_const]; rfl
  by_contra ha
  have hnot : ¬∀ X : TangentSpace I x, g x X (V x) = 0 := fun h ↦
    hVx ((g.nondegenerate x).2 (V x) h)
  push Not at hnot
  rcases hnot with ⟨X, hXV⟩
  have h1 := DFunLike.congr_fun hzero X
  rw [_root_.zero_apply, mvfderiv_torseForming_self g cov hcov hV ht x X,
    hiso x hx, mul_zero, add_zero] at h1
  rcases mul_eq_zero.mp h1 with h2a | hXV0
  · exact ha ((mul_eq_zero.mp h2a).resolve_left two_ne_zero)
  · exact hXV hXV0

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Property `(i)` zero-vector case: if `V` is torseforming and vanishes on an open neighborhood
`U` of `x` (assuming `Nontrivial E`), then `a x = 0`. -/
theorem eq_zero_of_torseForming_zero_on_open [Nontrivial E]
    {V : Π x : M, TangentSpace I x} {a : M → ℝ} {τ : SmoothForm I M ℝ 1}
    (ht : IsTorseForming cov V a τ) {U : Set M} (hU : IsOpen U) (hV0 : ∀ y ∈ U, V y = 0)
    {x : M} (hx : x ∈ U) : a x = 0 := by
  let e := (trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt E (TangentSpace I) x)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, v₀ ≠ 0 := exists_ne 0
  let X₀ : TangentSpace I x := e.symm v₀
  have hX₀ : X₀ ≠ 0 := fun h ↦ hv₀ (by simpa [X₀] using congrArg e h)
  have hcov0 : cov V x X₀ = 0 := by
    let Z : Π y : M, TangentSpace I y := fun _ ↦ 0
    have hz : MDiffAt (T% Z) x :=
      (0 : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)).contMDiff.contMDiffAt
        |>.mdifferentiableAt (by simp)
    have hev : ∀ᶠ y in 𝓝 x, V y = Z y :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ hV0 y hy
    have hV_md : MDiffAt (T% V) x :=
      hz.congr_of_eventuallyEq (hev.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy)
    have hcov_eq : cov V x = cov Z x :=
      cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hV_md hz Filter.univ_mem hev
    have hz0 : cov Z x = 0 := cov.isCovariantDerivativeOnUniv.zero (Set.mem_univ x)
    rw [hcov_eq, hz0, _root_.zero_apply]
  rw [isTorseForming_iff] at ht
  have ht0 := ht x X₀
  rw [hcov0, hV0 x hx, smul_zero, add_zero] at ht0
  exact (smul_eq_zero.mp ht0.symm).resolve_right hX₀

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
/-- Property `(ii)`: any constant scalar multiple `c • V` of a torseforming vector field `V`
with `(a, τ)` is torseforming with `(c • a, τ)`. -/
theorem isTorseForming_const_smul (c : ℝ)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} {τ : SmoothForm I M ℝ 1} (ht : IsTorseForming cov V a τ) :
    IsTorseForming cov (fun x ↦ c • V x) (fun x ↦ c * a x) τ := by
  rw [isTorseForming_iff] at ht ⊢
  intro x X
  have hsmul : cov (fun y ↦ c • V y) x X = c • cov V x X := by
    have hc : MDifferentiableAt I 𝓘(ℝ) (fun _ : M ↦ c) x :=
      (contMDiffAt_const (c := c) (I := I) (I' := 𝓘(ℝ)) (n := ∞) (x := x)).mdifferentiableAt
        (by simp)
    have hV_md : MDifferentiableAt I I.tangent (T% V) x := (hV x).mdifferentiableAt (by simp)
    have hl := DFunLike.congr_fun
      (cov.isCovariantDerivativeOnUniv.leibniz hV_md hc (by simp)) X
    have hconst : mvfderiv I (fun _ : M ↦ c) x X = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
    change cov ((fun _ : M ↦ c) • V) x X = c • cov V x X
    rw [hl, add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, hconst,
      zero_smul, add_zero]
  rw [hsmul, ht x X, smul_add, smul_smul, smul_smul, smul_smul, mul_comm c (evalOneForm τ x X)]

omit [ContMDiffCovariantDerivative cov ∞] in
/-- Property `(iii)` & `(v)` generalized to any nonzero constant squared norm `g(V, V) = c`
(`c ≠ 0`): `ω` is closed, `τ = -(a / c) • ω` (`τ(X) = -(a(x)/c) ω(X)`), and
`∇_X V = a X - (a / c) ω(X) V`. Note that when `c = 1` (unit spacelike), `b = -1`, whereas when
`c = -1` (unit timelike), `b = +1` (the `main.tex:567` sign `+` holds for `ε = -1` and flips to
`-` for `ε = +1`). -/
theorem torseForming_const_norm_eq (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} {τ : SmoothForm I M ℝ 1} (ht : IsTorseForming cov V a τ)
    (om : SmoothForm I M ℝ 1)
    (hom : ∀ (x : M) (X : TangentSpace I x), g x (V x) X = evalOneForm om x X)
    {c : ℝ} (hc : c ≠ 0) (hnorm : ∀ x : M, g x (V x) (V x) = c) :
    (∀ (x : M) (X : TangentSpace I x),
      evalOneForm τ x X = -(a x / c) * evalOneForm om x X) ∧
    (∀ (x : M) (X : TangentSpace I x),
      cov V x X = a x • X - (a x / c * evalOneForm om x X) • V x) ∧
    om.IsClosed := by
  have ht' := (isTorseForming_iff cov V a τ).mp ht
  have hτ_eq (x : M) (X : TangentSpace I x) :
      evalOneForm τ x X = -(a x / c) * evalOneForm om x X := by
    have hconst : mvfderiv I (fun y ↦ g y (V y) (V y)) x X = 0 := by
      have heq : (fun y ↦ g y (V y) (V y)) = fun _ ↦ c := funext hnorm
      rw [heq, mvfderiv_apply_eq_mfderiv_apply, mfderiv_const]; rfl
    rw [mvfderiv_torseForming_self g cov hcov hV ht x X, hnorm x, g.apply_comm x X (V x),
      hom x X] at hconst
    have hlin : 2 * c * evalOneForm τ x X = -(2 * a x * evalOneForm om x X) := by linarith
    have hc2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
    apply mul_left_cancel₀ hc2
    rw [hlin]; field_simp [hc]
  refine ⟨hτ_eq, fun x X ↦ ?_, ?_⟩
  · rw [ht' x X, hτ_eq x X, sub_eq_add_neg, neg_mul, neg_smul]
  · rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
    intro x; ext w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw]
    have hsub := covDeriv0k_oneForm_sub_swap_eq_mextDeriv cov hcov.torsion om x (w 0) (w 1)
    rw [covDeriv0k_metricFlat_eq g cov hcov hV om hom x (w 0) (w 1),
      covDeriv0k_metricFlat_eq g cov hcov hV om hom x (w 1) (w 0), ht' x (w 0), ht' x (w 1),
      map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      _root_.add_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hτ_eq x (w 0), hτ_eq x (w 1), hom x (w 1), hom x (w 0), g.apply_comm x (w 0) (w 1)] at hsub
    change (mextDeriv om.1 x) ![w 0, w 1] = 0
    linarith

omit [ContMDiffCovariantDerivative cov ∞] in
/-- Property `(v)`: if `V` is torseforming with nonzero constant squared norm `g(V, V) = c`, then
its dual `1`-form `ω` is closed. -/
theorem isClosed_of_torseForming_const_norm (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} {τ : SmoothForm I M ℝ 1} (ht : IsTorseForming cov V a τ)
    (om : SmoothForm I M ℝ 1)
    (hom : ∀ (x : M) (X : TangentSpace I x), g x (V x) X = evalOneForm om x X)
    {c : ℝ} (hc : c ≠ 0) (hnorm : ∀ x : M, g x (V x) (V x) = c) :
    om.IsClosed :=
  (torseForming_const_norm_eq g cov hcov hV ht om hom hc hnorm).2.2

omit [ContMDiffCovariantDerivative cov ∞] in
/-- Exterior derivative of the dual `1`-form `ω` of a torseforming vector field:
`dω(X, Y) = τ(X) ω(Y) - τ(Y) ω(X)`. -/
theorem mextDeriv_torseForming_dual (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} {τ : SmoothForm I M ℝ 1} (ht : IsTorseForming cov V a τ)
    (om : SmoothForm I M ℝ 1)
    (hom : ∀ (x : M) (X : TangentSpace I x), g x (V x) X = evalOneForm om x X)
    (x : M) (X Y : TangentSpace I x) :
    mextDeriv om.1 x ![X, Y] =
      evalOneForm τ x X * evalOneForm om x Y - evalOneForm τ x Y * evalOneForm om x X := by
  rw [isTorseForming_iff] at ht
  have hsub := covDeriv0k_oneForm_sub_swap_eq_mextDeriv cov hcov.torsion om x X Y
  rw [covDeriv0k_metricFlat_eq g cov hcov hV om hom x X Y,
    covDeriv0k_metricFlat_eq g cov hcov hV om hom x Y X, ht x X, ht x Y,
    map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    _root_.add_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hom x Y, hom x X, g.apply_comm x X Y] at hsub
  linarith

/-- Fundamental curvature-derivative identity for a smooth torseforming vector field `V` with
smooth scalar `a` and `1`-form `τ`:
`da(X) ω(Y) - da(Y) ω(X) - a dω(X, Y) + g(V, V) dτ(X, Y) = 0`. -/
theorem torseForming_curvature_identity (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) {τ : SmoothForm I M ℝ 1}
    (ht : IsTorseForming cov V a τ) (om : SmoothForm I M ℝ 1)
    (hom : ∀ (x : M) (X : TangentSpace I x), g x (V x) X = evalOneForm om x X)
    (x : M) (X₀ Y₀ : TangentSpace I x) :
    (mvfderiv I a x X₀ * evalOneForm om x Y₀ - mvfderiv I a x Y₀ * evalOneForm om x X₀) -
      a x * mextDeriv om.1 x ![X₀, Y₀] +
      g x (V x) (V x) * mextDeriv τ.1 x ![X₀, Y₀] = 0 := by
  have ht' := (isTorseForming_iff cov V a τ).mp ht
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ X₀
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ Y₀
  have hX_md := (hX x).mdifferentiableAt (by simp)
  have hY_md := (hY x).mdifferentiableAt (by simp)
  have hV_md := (hV x).mdifferentiableAt (by simp)
  have hRskew : g x (cov.curvatureTensor x (X x) (Y x) (V x)) (V x) = 0 := by
    have hneg := hcov.apply_curvatureTensor_eq_neg x (X x) (Y x) (V x) (V x)
    rw [g.apply_comm x (V x) _] at hneg
    linarith
  have hcurv : cov.curvatureTensor x (X x) (Y x) (V x) =
      cov (fun y ↦ cov V y (Y y)) x (X x) - cov (fun y ↦ cov V y (X y)) x (Y x) -
        cov V x (mlieBracket I X Y x) := by
    rw [cov.curvatureTensor_apply x hX hY hV, cov.curvatureOperator_apply]
  have hstep (Z : Π y : M, TangentSpace I y) (hZ : CMDiff ∞ (T% Z))
      (W₀ : TangentSpace I x) :
      cov (fun y ↦ cov V y (Z y)) x W₀ =
        mvfderiv I a x W₀ • Z x + a x • cov Z x W₀ +
          mvfderiv I (fun y ↦ evalOneForm τ y (Z y)) x W₀ • V x +
          evalOneForm τ x (Z x) • cov V x W₀ := by
    have heq : (fun y ↦ cov V y (Z y)) = (a • Z + (fun y ↦ evalOneForm τ y (Z y)) • V) :=
      funext fun y ↦ ht' y (Z y)
    have hZ_md := (hZ x).mdifferentiableAt (by simp)
    have ha_md := (ha x).mdifferentiableAt (by simp)
    have hτZ_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ evalOneForm τ y (Z y)) := by
      have h := (smoothCovForm_iff 0 (oneFormToCovForm τ)).mp
        (smoothCovForm_oneFormToCovForm τ) (fun _ ↦ Z) (fun _ ↦ hZ)
      refine h.congr fun y ↦ ?_
      rw [evalCov_zero, oneFormToCovForm_apply, evalOneForm_def]
    have hτZ_md := (hτZ_sm x).mdifferentiableAt (by simp)
    have h1_md := ha_md.smul_section hZ_md
    have h2_md := hτZ_md.smul_section hV_md
    have hadd := DFunLike.congr_fun
      (cov.isCovariantDerivativeOnUniv.add h1_md h2_md (by simp)) W₀
    have hl1 := DFunLike.congr_fun
      (cov.isCovariantDerivativeOnUniv.leibniz hZ_md ha_md (by simp)) W₀
    have hl2 := DFunLike.congr_fun
      (cov.isCovariantDerivativeOnUniv.leibniz hV_md hτZ_md (by simp)) W₀
    rw [heq, hadd, add_apply, hl1, hl2, add_apply, add_apply, _root_.smul_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply]
    module
  have hXY := hstep Y hY (X x)
  have hYX := hstep X hX (Y x)
  have ht0 := congr_arg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x ↦
    L (X x) (Y x)) (congr_fun hcov.torsion x)
  simp only [Pi.zero_apply, _root_.zero_apply, cov.torsion_apply hX_md hY_md] at ht0
  have hbr : mlieBracket I X Y x = cov Y x (X x) - cov X x (Y x) := (sub_eq_zero.mp ht0).symm
  have hdτ := SmoothForm.mextDeriv_apply_one (φ := τ) hX_md hY_md
  have hfV (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ τ.1 y ![Z y]) = fun y ↦ evalOneForm τ y (Z y) :=
    funext fun y ↦ (evalOneForm_def τ y (Z y)).symm
  rw [hfV Y, hfV X, ← evalOneForm_def τ x (mlieBracket I X Y x)] at hdτ
  rw [hcurv, hXY, hYX, ht' x (X x), ht' x (Y x), ht' x (mlieBracket I X Y x), hbr] at hRskew
  simp only [map_sub, map_add, map_smul, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, g.apply_comm x (X x) (V x), g.apply_comm x (Y x) (V x), hom x (X x),
    hom x (Y x)] at hRskew
  rw [mextDeriv_torseForming_dual g cov hcov hV ht om hom x (X x) (Y x), hdτ, hbr]
  linarith [hRskew]

/-- Property `(iv)`: for a smooth non-recurrent torseforming vector field (`a x ≠ 0` and
`g(V, V) ≠ 0` at `x`), if `da` and `ω` are linearly dependent at `x` (`da ∧ ω = 0`), then
`dω = 0` at `x` iff `dτ = 0` at `x`; conversely, if `dω = 0` and `dτ = 0` at `x`, then `da` and
`ω` are linearly dependent at `x`. -/
theorem mextDeriv_torseForming_iff_of_da_omega_dep (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) {τ : SmoothForm I M ℝ 1}
    (ht : IsTorseForming cov V a τ) (om : SmoothForm I M ℝ 1)
    (hom : ∀ (x : M) (X : TangentSpace I x), g x (V x) X = evalOneForm om x X)
    (x : M) :
    ((∀ X Y : TangentSpace I x,
        mvfderiv I a x X * evalOneForm om x Y - mvfderiv I a x Y * evalOneForm om x X = 0) →
        a x ≠ 0 → g x (V x) (V x) ≠ 0 →
        (mextDeriv om.1 x = 0 ↔ mextDeriv τ.1 x = 0)) ∧
      ((mextDeriv om.1 x = 0 ∧ mextDeriv τ.1 x = 0) →
        ∀ X Y : TangentSpace I x,
          mvfderiv I a x X * evalOneForm om x Y - mvfderiv I a x Y * evalOneForm om x X = 0) := by
  refine ⟨fun hdep ha0 hg0 ↦ ?_, fun ⟨hom0, hτ0⟩ X Y ↦ ?_⟩
  · constructor
    · intro hom0
      ext u
      have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
      have hid := torseForming_curvature_identity g cov hcov hV ha ht om hom x (u 0) (u 1)
      rw [hdep (u 0) (u 1), hom0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero,
        sub_zero, zero_add] at hid
      rw [hu]; change mextDeriv τ.1 x ![u 0, u 1] = 0
      exact (mul_eq_zero.mp hid).resolve_left hg0
    · intro hτ0
      ext u
      have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
      have hid := torseForming_curvature_identity g cov hcov hV ha ht om hom x (u 0) (u 1)
      rw [hdep (u 0) (u 1), hτ0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero,
        add_zero, zero_sub, neg_eq_zero] at hid
      rw [hu]; change mextDeriv om.1 x ![u 0, u 1] = 0
      exact (mul_eq_zero.mp hid).resolve_left ha0
  · have hid := torseForming_curvature_identity g cov hcov hV ha ht om hom x X Y
    rw [hom0, hτ0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero, mul_zero,
      sub_zero, add_zero] at hid
    exact hid

/-- Property `(iv)` global form: if `a ≠ 0` and `g(V, V) ≠ 0` everywhere on `M` and `da ∧ ω = 0`,
then `om.IsClosed ↔ τ.IsClosed`; conversely if `om.IsClosed ∧ τ.IsClosed`, then `da ∧ ω = 0`
everywhere on `M`. -/
theorem isClosed_torseForming_iff_global (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) {τ : SmoothForm I M ℝ 1}
    (ht : IsTorseForming cov V a τ) (om : SmoothForm I M ℝ 1)
    (hom : ∀ (x : M) (X : TangentSpace I x), g x (V x) X = evalOneForm om x X) :
    ((∀ (x : M) (X Y : TangentSpace I x),
        mvfderiv I a x X * evalOneForm om x Y - mvfderiv I a x Y * evalOneForm om x X = 0) →
        (∀ x : M, a x ≠ 0) → (∀ x : M, g x (V x) (V x) ≠ 0) →
        (om.IsClosed ↔ τ.IsClosed)) ∧
      (om.IsClosed ∧ τ.IsClosed →
        ∀ (x : M) (X Y : TangentSpace I x),
          mvfderiv I a x X * evalOneForm om x Y - mvfderiv I a x Y * evalOneForm om x X = 0) := by
  refine ⟨fun hdep ha0 hg0 ↦ ?_, fun ⟨hom0, hτ0⟩ x X Y ↦ ?_⟩
  · simp only [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
    exact forall_congr' fun x ↦
      (mextDeriv_torseForming_iff_of_da_omega_dep g cov hcov hV ha ht om hom x).1
        (hdep x) (ha0 x) (hg0 x)
  · exact (mextDeriv_torseForming_iff_of_da_omega_dep g cov hcov hV ha ht om hom x).2
      ⟨(SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero om).mp hom0 x,
       (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero τ).mp hτ0 x⟩ X Y

omit [ContMDiffCovariantDerivative cov ∞] in
/-- Property `(vi)`: if the dual `1`-form `ω` of a torseforming vector field `V` is closed, then
pointwise `τ` and `ω` are linearly dependent, and there exists `b : M → ℝ` such that
`∇_X V = a X + b ω(X) V` and `(∇_X ω)(Y) = a g(X, Y) + b ω(X) ω(Y)` everywhere. -/
theorem torseForming_of_isClosed (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {a : M → ℝ} {τ : SmoothForm I M ℝ 1} (ht : IsTorseForming cov V a τ)
    (om : SmoothForm I M ℝ 1)
    (hom : ∀ (x : M) (X : TangentSpace I x), g x (V x) X = evalOneForm om x X)
    (hom_cl : om.IsClosed) :
    (∀ x : M, LinearlyDependentPair (oneFormToCovForm τ x) (oneFormToCovForm om x)) ∧
      ∃ b : M → ℝ,
        (∀ (x : M) (X : TangentSpace I x),
          cov V x X = a x • X + (b x * evalOneForm om x X) • V x) ∧
        (∀ (x : M) (X Y : TangentSpace I x),
          covDeriv0k cov 0 (oneFormToCovForm om) x X ![Y] =
            a x * g x X Y + b x * evalOneForm om x X * evalOneForm om x Y) := by
  have ht' := (isTorseForming_iff cov V a τ).mp ht
  have hom_cl' := (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero om).mp hom_cl
  have hwedge (x : M) (X Y : TangentSpace I x) :
      evalOneForm τ x X * evalOneForm om x Y - evalOneForm τ x Y * evalOneForm om x X = 0 := by
    rw [← mextDeriv_torseForming_dual g cov hcov hV ht om hom x X Y, hom_cl' x]
    rfl
  have hex (x : M) : ∃ bx : ℝ, ∀ X : TangentSpace I x,
      cov V x X = a x • X + (bx * evalOneForm om x X) • V x := by
    by_cases hVx : V x = 0
    · refine ⟨0, fun X ↦ ?_⟩
      rw [ht' x X, hVx, smul_zero, smul_zero]
    · have hne : ∃ X₀ : TangentSpace I x, evalOneForm om x X₀ ≠ 0 := by
        by_contra! h0
        exact hVx ((g.nondegenerate x).1 (V x) fun X ↦ by
          change g x (V x) X = 0; rw [hom x X, h0 X])
      rcases hne with ⟨X₀, hX₀⟩
      refine ⟨evalOneForm τ x X₀ / evalOneForm om x X₀, fun X ↦ ?_⟩
      have hτX : evalOneForm τ x X = (evalOneForm τ x X₀ / evalOneForm om x X₀) *
          evalOneForm om x X := by
        have hw := hwedge x X₀ X
        field_simp [hX₀]; linarith
      rw [ht' x X, hτX]
  choose b hb using hex
  refine ⟨fun x ↦ ?_, b, hb, fun x X Y ↦ ?_⟩
  · by_cases homx : oneFormToCovForm om x = 0
    · exact (linearlyDependentPair_iff _ _).mpr ⟨0, 1, Or.inr one_ne_zero, by simp [homx]⟩
    · have hne : ∃ X₀ : TangentSpace I x, evalOneForm om x X₀ ≠ 0 := by
        by_contra! h0
        apply homx; ext u
        rw [oneFormToCovForm_apply, ← evalOneForm_def, _root_.zero_apply]
        exact h0 u
      rcases hne with ⟨X₀, hX₀⟩
      refine linearlyDependentPair_of_eq_smul (evalOneForm τ x X₀ / evalOneForm om x X₀) ?_
      ext X
      rw [_root_.smul_apply, smul_eq_mul, oneFormToCovForm_apply,
        oneFormToCovForm_apply, ← evalOneForm_def, ← evalOneForm_def]
      have hw := hwedge x X₀ X
      field_simp [hX₀]; linarith
  · rw [covDeriv0k_metricFlat_eq g cov hcov hV om hom x X Y, hb x X, map_add, map_smul, map_smul,
      _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      hom x Y]

end TorseFormingProperties

section CounterexamplePartII

/-- Property `(ii)` counterexample (`main.tex:565`): on `ℝ³` equipped with the Euclidean metric
`g = diag(1, 1, 1)`, the vector field `V = x⁰ ∂₀ + x¹ ∂₁ + x² ∂₂` is torseforming (`∇_X V = X`),
while its smooth multiple `f • V` with `f(x) = x⁰` is not torseforming for any scalar `a` and
`1`-form `τ`. -/
theorem non_torseForming_smooth_smul_euclidean :
    ∃ (U : TopologicalSpace.Opens (Eucl 3))
      (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Eucl 3)) (M := U))
      (cov : CovariantDerivative 𝓘(ℝ, Eucl 3) (Eucl 3) (TangentSpace 𝓘(ℝ, Eucl 3) : U → Type _)),
      g.IsLeviCivitaConnection cov ∧
      ContMDiffCovariantDerivative cov ∞ ∧
      ∃ (V : Π x : U, TangentSpace 𝓘(ℝ, Eucl 3) x) (f : U → ℝ),
        ContMDiff 𝓘(ℝ, Eucl 3) (𝓘(ℝ, Eucl 3)).tangent ∞ (T% V) ∧
        ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ) ∞ f ∧
        IsTorseForming cov V (fun _ ↦ 1) 0 ∧
        ¬∃ (a' : U → ℝ) (τ' : SmoothForm 𝓘(ℝ, Eucl 3) U ℝ 1),
          IsTorseForming cov (fun x ↦ f x • V x) a' τ' := by
  let U : TopologicalSpace.Opens (Eucl 3) := ⊤
  let G : Eucl 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  have hG : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun x ↦ G x i j) U.1 := fun _ _ ↦ contDiffOn_const
  have hSymm : ∀ x ∈ U.1, (G x).IsSymm := fun _ _ ↦ Matrix.isSymm_one
  have hInv : ∀ x ∈ U.1, G x * G x = 1 := fun _ _ ↦ Matrix.mul_one 1
  let g := coordMetric U G G hG hSymm hInv
  let cov := coordLC U G G hG hSymm hInv
  let V : Π x : U, TangentSpace 𝓘(ℝ, Eucl 3) x :=
    fun x ↦ ∑ m : Fin 3, x.1 m • coordVec U m x
  let f : U → ℝ := fun x ↦ x.1 0
  have hproj_sm (m : Fin 3) : ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ) ∞ (fun y : U ↦ y.1 m) :=
    contMDiff_restrict_opens U
      ((EuclideanSpace.proj m : Eucl 3 →L[ℝ] ℝ).contDiff (n := ∞)).contDiffOn
  have hsmul_V (m : Fin 3) :
      ContMDiff 𝓘(ℝ, Eucl 3) (𝓘(ℝ, Eucl 3)).tangent ∞
        (T% (fun y : U ↦ y.1 m • coordVec U m y)) :=
    (hproj_sm m).smul_section (contMDiff_coordVec U m)
  have hV_sm : ContMDiff 𝓘(ℝ, Eucl 3) (𝓘(ℝ, Eucl 3)).tangent ∞ (T% V) := by
    let S0 := (hproj_sm 0).smul_section (contMDiff_coordVec U 0)
    have hVeq : (T% V) = (T% (fun y : U ↦ y.1 0 • coordVec U 0 y +
        (y.1 1 • coordVec U 1 y + y.1 2 • coordVec U 2 y))) := by
      ext y <;> simp [V, Fin.sum_univ_three, add_assoc]
    rw [hVeq]; exact S0.add_section ((hsmul_V 1).add_section (hsmul_V 2))
  have hf_sm : ContMDiff 𝓘(ℝ, Eucl 3) 𝓘(ℝ) ∞ f := hproj_sm 0
  have hGamma0 (x : Eucl 3) (i j k : Fin 3) : coordChristoffel G G x i j k = 0 := by
    rw [coordChristoffel_def]
    have hd (a b c : Fin 3) : coordDeriv (fun y ↦ G y a b) c x = 0 := by
      rw [coordDeriv_def]; simp [G]
    simp [hd]
  have hcov_vec (x : U) (m : Fin 3) (u : TangentSpace 𝓘(ℝ, Eucl 3) x) :
      cov (coordVec U m) x u = 0 := by
    rw [← sum_coordProj_smul_coordVec U x u, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, coordLC_coordVec]
    simp [hGamma0]
  have hderiv_coord (m : Fin 3) (x : U) (i : Fin 3) :
      mvfderiv 𝓘(ℝ, Eucl 3) (fun y : U ↦ y.1 m) x (coordVec U i x) =
        if m = i then 1 else 0 := by
    have hp : DifferentiableAt ℝ (EuclideanSpace.proj m : Eucl 3 →L[ℝ] ℝ) x.1 :=
      (EuclideanSpace.proj m : Eucl 3 →L[ℝ] ℝ).differentiableAt
    change mvfderiv 𝓘(ℝ, Eucl 3) (fun y : U ↦ (EuclideanSpace.proj m : Eucl 3 →L[ℝ] ℝ) y.1) x
      (coordVec U i x) = _
    rw [mvfderiv_restrict_coordVec U hp i, coordDeriv_def, ContinuousLinearMap.fderiv]
    change (EuclideanSpace.proj m : Eucl 3 →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = _
    simp
  have hcov_V (x : U) (X : TangentSpace 𝓘(ℝ, Eucl 3) x) : cov V x X = X := by
    let T0 : Π y : U, TangentSpace 𝓘(ℝ, Eucl 3) y := fun y ↦ y.1 0 • coordVec U 0 y
    let T1 : Π y : U, TangentSpace 𝓘(ℝ, Eucl 3) y := fun y ↦ y.1 1 • coordVec U 1 y
    let T2 : Π y : U, TangentSpace 𝓘(ℝ, Eucl 3) y := fun y ↦ y.1 2 • coordVec U 2 y
    have hV_sum : V = T0 + (T1 + T2) := by
      funext y; simp [V, T0, T1, T2, Fin.sum_univ_three, add_assoc]
    have hmd0 : MDifferentiableAt 𝓘(ℝ, Eucl 3) (𝓘(ℝ, Eucl 3)).tangent (T% T0) x :=
      ((hsmul_V 0) x).mdifferentiableAt (by simp)
    have hmd1 : MDifferentiableAt 𝓘(ℝ, Eucl 3) (𝓘(ℝ, Eucl 3)).tangent (T% T1) x :=
      ((hsmul_V 1) x).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, Eucl 3) (𝓘(ℝ, Eucl 3)).tangent (T% T2) x :=
      ((hsmul_V 2) x).mdifferentiableAt (by simp)
    have hmd12 : MDifferentiableAt 𝓘(ℝ, Eucl 3) (𝓘(ℝ, Eucl 3)).tangent (T% (T1 + T2)) x :=
      ((hsmul_V 1).add_section (hsmul_V 2) x).mdifferentiableAt (by simp)
    have hadd1 := DFunLike.congr_fun
      (cov.isCovariantDerivativeOnUniv.add hmd0 hmd12 (by simp)) X
    have hadd2 := DFunLike.congr_fun
      (cov.isCovariantDerivativeOnUniv.add hmd1 hmd2 (by simp)) X
    have hleib (m : Fin 3) : cov (fun y : U ↦ y.1 m • coordVec U m y) x X =
        mvfderiv 𝓘(ℝ, Eucl 3) (fun y : U ↦ y.1 m) x X • coordVec U m x +
          x.1 m • cov (coordVec U m) x X := by
      have hl := DFunLike.congr_fun (cov.isCovariantDerivativeOnUniv.leibniz
        ((contMDiff_coordVec U m x).mdifferentiableAt (by simp))
        ((hproj_sm m x).mdifferentiableAt (by simp)) (by simp)) X
      rw [add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply] at hl
      exact hl.trans (add_comm _ _)
    have hm_apply (m : Fin 3) :
        mvfderiv 𝓘(ℝ, Eucl 3) (fun y : U ↦ y.1 m) x X = coordProj U m x X := by
      conv_lhs => rw [← sum_coordProj_smul_coordVec U x X]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul, hderiv_coord]
      simp
    have hcov_eq : cov V x X = cov T0 x X + (cov T1 x X + cov T2 x X) := by
      rw [hV_sum]
      exact hadd1.trans (congrArg (cov T0 x X + ·) hadd2)
    rw [hcov_eq, hleib 0, hleib 1, hleib 2, hcov_vec x 0 X, hcov_vec x 1 X, hcov_vec x 2 X,
      smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero,
      hm_apply 0, hm_apply 1, hm_apply 2]
    conv_rhs => rw [← sum_coordProj_smul_coordVec U x X, Fin.sum_univ_three]
    abel
  refine ⟨U, g, cov, isLeviCivitaConnection_coordLC U G G hG hSymm hInv,
    instContMDiffCovariantDerivativeCoordLC U G G hG hSymm hInv, V, f, hV_sm, hf_sm, ?_, ?_⟩
  · rw [isTorseForming_iff]; intro x X
    simp [hcov_V x X]
  · rintro ⟨a', τ', htf⟩
    rw [isTorseForming_iff] at htf
    let x0 : Eucl 3 := !₂[0, 1, 0]
    let x : U := ⟨x0, trivial⟩
    have hleib :
        cov (fun y : U ↦ f y • V y) x (coordVec U 0 x) =
          mvfderiv 𝓘(ℝ, Eucl 3) f x (coordVec U 0 x) • V x + f x • cov V x (coordVec U 0 x) := by
      have hf_md := (hf_sm x).mdifferentiableAt (by simp)
      have hV_md := (hV_sm x).mdifferentiableAt (by simp)
      have hl := DFunLike.congr_fun
        (cov.isCovariantDerivativeOnUniv.leibniz hV_md hf_md (by simp)) (coordVec U 0 x)
      rw [add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply] at hl
      exact hl.trans (add_comm _ _)
    have hfx : f x = 0 := by simp [f, x, x0]
    have hxV1 : coordProj U 1 x (V x) = 1 := by simp [V, x, x0, coordProj_coordVec]
    have h00 : (if (0 : Fin 3) = 0 then (1 : ℝ) else 0) = 1 := by simp
    have h0 := htf x (coordVec U 0 x)
    rw [hleib, hderiv_coord 0 x 0, h00, one_smul, hfx, zero_smul, add_zero, zero_smul,
      smul_zero, add_zero] at h0
    have hc1 := congrArg (coordProj U 1 x) h0
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp only [map_smul, smul_eq_mul, hxV1, coordProj_coordVec, h01, ↓reduceIte, mul_zero] at hc1
    exact one_ne_zero hc1

end CounterexamplePartII

section Corollaries49_410_AndWalker

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

omit [ContMDiffCovariantDerivative cov ∞] in
private theorem assocJ_eq_smul_metric_of_torseForming_closed (hcov : g.IsLeviCivitaConnection cov)
    {piForm : SmoothForm I M ℝ 1}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hsharp : ∀ (x : M) (X : TangentSpace I x), g x (V x) X = evalOneForm piForm x X)
    {a : M → ℝ} (ht : IsTorseForming cov V a piForm) (x : M) :
    assocJ cov piForm x = (-a x) • (g x).toBilinForm := by
  have ht' := (isTorseForming_iff cov V a piForm).mp ht
  ext u v
  rw [assocJ_apply, covDeriv0k_metricFlat_eq g cov hcov hV piForm hsharp x u v, ht' x u,
    map_add, map_smul, map_smul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, hsharp x v]
  change _ = (-a x) * g x u v
  ring

/-- Corollary 4.8 (`main.tex:579-586`):
In a weakly `T`-symmetric manifold of Type III with closed associated `1`-forms `α` and `π`, if
the vector field corresponding to `π` is torseforming with `b = 1` (i.e. `∇_X V = a X + π(X) V`),
then `(M, g)` is Deszcz `T`-pseudosymmetric with factor `-a`. -/
theorem weaklyTSymmetricIII_isDeszczPseudosymmetric_of_torseForming
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {α piForm : SmoothForm I M ℝ 1} (hsym : IsWeaklyTSymmetricIIIWith cov p T α piForm)
    (hα : α.IsClosed) {a : M → ℝ}
    (ht : IsTorseForming cov (formSharpVec g piForm) a piForm) :
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x)) :=
  weaklyTSymmetricIII_isDeszczPseudosymmetric_of_assocJ_smul_metric g cov hcov hT hsym hα
    (fun x ↦ -a x) fun x ↦
      assocJ_eq_smul_metric_of_torseForming_closed g cov hcov (contMDiff_formSharpVec g piForm)
        (apply_formSharpVec g piForm) ht x

/-- Corollary 4.9 (`main.tex:588-593`):
In a Chaki `T`-pseudosymmetric manifold, if the vector field corresponding to `φ` is torseforming
with `b = 1` (i.e. `∇_X V = a X + φ(X) V`, which automatically implies `φ` is closed), then `(M, g)`
is Deszcz `T`-pseudosymmetric with factor `-a`. -/
theorem chakiPseudosymmetric_isDeszczPseudosymmetric_of_torseForming
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {φ : SmoothForm I M ℝ 1} (hchaki : IsChakiPseudosymmetricWith cov p T φ)
    {a : M → ℝ} (ht : IsTorseForming cov (formSharpVec g φ) a φ) :
    IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x)) :=
  chakiPseudosymmetric_isDeszczPseudosymmetric_of_assocJ_smul_metric g cov hcov hT hchaki
    (fun x ↦ -a x) fun x ↦
      assocJ_eq_smul_metric_of_torseForming_closed g cov hcov (contMDiff_formSharpVec g φ)
        (apply_formSharpVec g φ) ht x

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
private theorem genCurv_skew23
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) (x : M) (u v w z : TangentSpace I x) :
    g x (B x u v w) z = -g x (B x u v z) w := by
  have hB' := (isGenCurvTensor_iff g B).mp hB
  have h01 : B x z w u + B x w z u = 0 := (hB' x z w u v).2.1
  have h1 : B x z w u = -B x w z u := eq_neg_of_add_eq_zero_left h01
  calc g x (B x u v w) z
      = g x (B x w z u) v := (hB' x u v w z).2.2
    _ = -g x (B x z w u) v := by
        rw [← neg_neg (B x w z u), ← h1, map_neg, _root_.neg_apply]
    _ = -g x (B x u v z) w := by rw [(hB' x z w u v).2.2]

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
private theorem exists_curv_diag_ne_zero_of_isGenCurvTensor
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) {x : M} (hBx : B x ≠ 0) :
    ∃ u v : TangentSpace I x, g x (B x u v u) v ≠ 0 := by
  have hB' := (isGenCurvTensor_iff g B).mp hB
  by_contra! hdiag
  apply hBx
  have h1 (u v w : TangentSpace I x) : g x (B x u v w) v = 0 := by
    have hp := hdiag (u + w) v
    have h0u := hdiag u v
    have h0w := hdiag w v
    simp only [map_add, LinearMap.add_apply, _root_.add_apply] at hp
    have hsym : g x (B x u v w) v = g x (B x w v u) v := (hB' x u v w v).2.2
    linarith
  have h2 (u v w z : TangentSpace I x) : g x (B x u v w) z = 0 := by
    have hp := h1 u (v + z) w
    have h0v := h1 u v w
    have h0z := h1 u z w
    simp only [map_add, LinearMap.add_apply, _root_.add_apply] at hp
    have hskew : g x (B x u z w) v = -g x (B x u v w) z := by linarith
    have hbi := (hB' x u v w z).1
    have hbi_g : g x (B x u v w) z + g x (B x v w u) z + g x (B x w u v) z = 0 := by
      have : g x (B x u v w + B x v w u + B x w u v) z = 0 := by rw [hbi, map_zero]; rfl
      simpa only [map_add, _root_.add_apply] using this
    have ht1 : g x (B x v w u) z = g x (B x u v w) z := by
      calc g x (B x v w u) z
          = g x (B x u z v) w := (hB' x v w u z).2.2
        _ = -g x (B x u z w) v := genCurv_skew23 g hB x u z v w
        _ = -(-g x (B x u v w) z) := by rw [hskew]
        _ = g x (B x u v w) z := neg_neg _
    have ht2 : g x (B x w u v) z = g x (B x u v w) z := by
      have h01' : B x v u w = -B x u v w := eq_neg_of_add_eq_zero_left (hB' x v u w z).2.1
      calc g x (B x w u v) z
          = g x (B x v z w) u := (hB' x w u v z).2.2
        _ = -g x (B x v u w) z := by
            have hp2 := h1 v (z + u) w
            have h0z2 := h1 v z w
            have h0u2 := h1 v u w
            simp only [map_add, LinearMap.add_apply, _root_.add_apply] at hp2
            linarith
        _ = g x (B x u v w) z := by rw [h01', map_neg, _root_.neg_apply, neg_neg]
    linarith
  ext u v w
  exact (g.nondegenerate x).1 (B x u v w) fun z ↦ h2 u v w z

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
private theorem tachibanaML_lower13_diag_eval
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) {x : M} (J : BilinForm ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    tachibanaML J (lower13 g B x) u v ![u, v, u, v] =
      2 * (J u v - J v u) * g x (B x u v u) v := by
  have hB' := (isGenCurvTensor_iff g B).mp hB
  rw [tachibanaML_apply, Fin.sum_univ_four]
  have hvvu : B x v v u = 0 := by
    have h01 := (hB' x v v u u).2.1
    have h2 : (2 : ℝ) • B x v v u = 0 := by rw [two_smul]; exact h01
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hvv : g x (B x u v u) u = 0 := by
    have h0 := genCurv_skew23 g hB x u v u u
    linarith
  have hvvu' : g x (B x v v u) v = 0 := by rw [hvvu, map_zero]; rfl
  have huuu : g x (B x u u u) v = 0 := by
    have h01 := (hB' x u u u v).2.1
    have h2 : (2 : ℝ) • B x u u u = 0 := by rw [two_smul]; exact h01
    have : B x u u u = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [this, map_zero]; rfl
  have hvvv : g x (B x u v v) v = 0 := by
    have h0 := genCurv_skew23 g hB x u v v v
    linarith
  have h0 : lower13 g B x (Function.update ![u, v, u, v] 0 (J v u • u - J u u • v)) =
      J v u * g x (B x u v u) v - J u u * g x (B x v v u) v := by
    have hup : Function.update ![u, v, u, v] 0 (J v u • u - J u u • v) =
        ![J v u • u - J u u • v, v, u, v] := by
      ext s; fin_cases s <;> rfl
    rw [hup, lower13_apply]
    change g x (B x (J v u • u - J u u • v) v u) v = _
    rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      map_sub, map_smul, map_smul, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have h1 : lower13 g B x (Function.update ![u, v, u, v] 1 (J v v • u - J u v • v)) =
      J v v * g x (B x u u u) v - J u v * g x (B x u v u) v := by
    have hup : Function.update ![u, v, u, v] 1 (J v v • u - J u v • v) =
        ![u, J v v • u - J u v • v, u, v] := by
      ext s; fin_cases s <;> rfl
    rw [hup, lower13_apply]
    change g x (B x u (J v v • u - J u v • v) u) v = _
    rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_sub, map_smul, map_smul, _root_.sub_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  have h2 : lower13 g B x (Function.update ![u, v, u, v] 2 (J v u • u - J u u • v)) =
      J v u * g x (B x u v u) v - J u u * g x (B x u v v) v := by
    have hup : Function.update ![u, v, u, v] 2 (J v u • u - J u u • v) =
        ![u, v, J v u • u - J u u • v, v] := by
      ext s; fin_cases s <;> rfl
    rw [hup, lower13_apply]
    change g x (B x u v (J v u • u - J u u • v)) v = _
    rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, _root_.sub_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  have h3 : lower13 g B x (Function.update ![u, v, u, v] 3 (J v v • u - J u v • v)) =
      J v v * g x (B x u v u) u - J u v * g x (B x u v u) v := by
    have hup : Function.update ![u, v, u, v] 3 (J v v • u - J u v • v) =
        ![u, v, u, J v v • u - J u v • v] := by
      ext s; fin_cases s <;> rfl
    rw [hup, lower13_apply]
    change g x (B x u v u) (J v v • u - J u v • v) = _
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h0' : (lower13 g B x (Function.update ![u, v, u, v] 0
      (J v (![u, v, u, v] 0) • u - J u (![u, v, u, v] 0) • v))) =
      J v u * g x (B x u v u) v - J u u * g x (B x v v u) v := h0
  have h1' : (lower13 g B x (Function.update ![u, v, u, v] 1
      (J v (![u, v, u, v] 1) • u - J u (![u, v, u, v] 1) • v))) =
      J v v * g x (B x u u u) v - J u v * g x (B x u v u) v := h1
  have h2' : (lower13 g B x (Function.update ![u, v, u, v] 2
      (J v (![u, v, u, v] 2) • u - J u (![u, v, u, v] 2) • v))) =
      J v u * g x (B x u v u) v - J u u * g x (B x u v v) v := h2
  have h3' : (lower13 g B x (Function.update ![u, v, u, v] 3
      (J v (![u, v, u, v] 3) • u - J u (![u, v, u, v] 3) • v))) =
      J v v * g x (B x u v u) u - J u v * g x (B x u v u) v := h3
  rw [h0', h1', h2', h3', hvvu', hvv, huuu, hvvv]
  ring

private theorem curvatureActML_self_diag_eq_zero
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hW : IsWalkerCurvTensor g cov B)
    (x : M) (u v : TangentSpace I x) :
    curvatureActML (paperRiemann cov x) (lower13 g B x) u v ![u, v, u, v] = 0 := by
  have hw := (isWalkerCurvTensor_iff g cov B).mp hW x u v u v u v
  have h3 : (3 : ℝ) * curvatureActML (paperRiemann cov x) (lower13 g B x) u v
      ![u, v, u, v] = 0 := by
    linarith
  exact (mul_eq_zero.mp h3).resolve_left three_ne_zero

omit [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞] in
private theorem alt_eq_zero_of_mul_diag_eq_zero
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B) {x : M} (hBx : B x ≠ 0)
    (ω₀ : ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin 2))
    (hmul : ∀ u v : TangentSpace I x, ω₀ ![u, v] * g x (B x u v u) v = 0) :
    ω₀ = 0 := by
  obtain ⟨u₀, v₀, huv₀⟩ := exists_curv_diag_ne_zero_of_isGenCurvTensor g hB hBx
  let d : TangentSpace I x → TangentSpace I x → ℝ := fun u v ↦ g x (B x u v u) v
  have hd_u (u₁ u₂ v : TangentSpace I x) (t : ℝ) :
      d (u₁ + t • u₂) v = d u₁ v + t * (g x (B x u₁ v u₂) v + g x (B x u₂ v u₁) v) +
        t ^ 2 * d u₂ v := by
    simp only [d, map_add, LinearMap.add_apply, _root_.add_apply, map_smul,
      LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hd_v (u v₁ v₂ : TangentSpace I x) (s : ℝ) :
      d u (v₁ + s • v₂) = d u v₁ + s * (g x (B x u v₁ u) v₂ + g x (B x u v₂ u) v₁) +
        s ^ 2 * d u v₂ := by
    simp only [d, map_add, LinearMap.add_apply, _root_.add_apply, map_smul,
      LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hq_nonvanish_u (u₁ u₂ v : TangentSpace I x) (hu₁ : d u₁ v ≠ 0) :
      ∃ t : ℝ, t ≠ 0 ∧ d (u₁ + t • u₂) v ≠ 0 := by
    by_contra! hall
    have h1 := hall 1 one_ne_zero
    have h2 := hall 2 (by norm_num)
    have h3 := hall 3 (by norm_num)
    rw [hd_u] at h1 h2 h3
    exact hu₁ (by linarith)
  have hω_lin1 (u₁ u₂ v : TangentSpace I x) (t : ℝ) :
      ω₀ ![u₁ + t • u₂, v] = ω₀ ![u₁, v] + t * ω₀ ![u₂, v] := by
    have ha := ω₀.map_update_add ![u₁, v] 0 u₁ (t • u₂)
    have hs := ω₀.map_update_smul ![u₁, v] 0 t u₂
    have hu (z : TangentSpace I x) : Function.update ![u₁, v] 0 z = ![z, v] := by
      ext i; fin_cases i <;> rfl
    rw [hu, hu, hu] at ha
    rw [hu, hu] at hs
    rw [ha, hs, smul_eq_mul]
  have hω_lin2 (u v₁ v₂ : TangentSpace I x) (s : ℝ) :
      ω₀ ![u, v₁ + s • v₂] = ω₀ ![u, v₁] + s * ω₀ ![u, v₂] := by
    have ha := ω₀.map_update_add ![u, v₁] 1 v₁ (s • v₂)
    have hs := ω₀.map_update_smul ![u, v₁] 1 s v₂
    have hu (z : TangentSpace I x) : Function.update ![u, v₁] 1 z = ![u, z] := by
      ext i; fin_cases i <;> rfl
    rw [hu, hu, hu] at ha
    rw [hu, hu] at hs
    rw [ha, hs, smul_eq_mul]
  have hω_u0_v0 : ω₀ ![u₀, v₀] = 0 := (mul_eq_zero.mp (hmul u₀ v₀)).resolve_right huv₀
  have hω_Xv0 (X : TangentSpace I x) : ω₀ ![X, v₀] = 0 := by
    by_cases hX0 : ω₀ ![X, v₀] = 0
    · exact hX0
    · exfalso
      have hz1 : d (u₀ + (1 : ℝ) • X) v₀ = 0 :=
        (mul_eq_zero.mp (hmul (u₀ + (1 : ℝ) • X) v₀)).resolve_left
          (by rw [hω_lin1, hω_u0_v0, zero_add, one_mul]; exact hX0)
      have hz2 : d (u₀ + (2 : ℝ) • X) v₀ = 0 :=
        (mul_eq_zero.mp (hmul (u₀ + (2 : ℝ) • X) v₀)).resolve_left
          (by rw [hω_lin1, hω_u0_v0, zero_add]; exact mul_ne_zero (by norm_num) hX0)
      have hz3 : d (u₀ + (3 : ℝ) • X) v₀ = 0 :=
        (mul_eq_zero.mp (hmul (u₀ + (3 : ℝ) • X) v₀)).resolve_left
          (by rw [hω_lin1, hω_u0_v0, zero_add]; exact mul_ne_zero (by norm_num) hX0)
      rw [hd_u] at hz1 hz2 hz3
      exact huv₀ (by linarith)
  have hω_u0Y (Y : TangentSpace I x) : ω₀ ![u₀, Y] = 0 := by
    by_cases hY0 : ω₀ ![u₀, Y] = 0
    · exact hY0
    · exfalso
      have hz1 : d u₀ (v₀ + (1 : ℝ) • Y) = 0 :=
        (mul_eq_zero.mp (hmul u₀ (v₀ + (1 : ℝ) • Y))).resolve_left
          (by rw [hω_lin2, hω_u0_v0, zero_add, one_mul]; exact hY0)
      have hz2 : d u₀ (v₀ + (2 : ℝ) • Y) = 0 :=
        (mul_eq_zero.mp (hmul u₀ (v₀ + (2 : ℝ) • Y))).resolve_left
          (by rw [hω_lin2, hω_u0_v0, zero_add]; exact mul_ne_zero (by norm_num) hY0)
      have hz3 : d u₀ (v₀ + (3 : ℝ) • Y) = 0 :=
        (mul_eq_zero.mp (hmul u₀ (v₀ + (3 : ℝ) • Y))).resolve_left
          (by rw [hω_lin2, hω_u0_v0, zero_add]; exact mul_ne_zero (by norm_num) hY0)
      rw [hd_v] at hz1 hz2 hz3
      exact huv₀ (by linarith)
  ext w
  have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [hw, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  obtain ⟨t, ht0, hdt⟩ := hq_nonvanish_u u₀ (w 0) v₀ huv₀
  have hdt1 (s : ℝ) :
      ω₀ ![u₀ + t • w 0, v₀ + s • w 1] * d (u₀ + t • w 0) (v₀ + s • w 1) = 0 :=
    hmul (u₀ + t • w 0) (v₀ + s • w 1)
  have hω_val (s : ℝ) :
      ω₀ ![u₀ + t • w 0, v₀ + s • w 1] = (t * s) * ω₀ ![w 0, w 1] := by
    rw [hω_lin1, hω_lin2, hω_lin2, hω_u0_v0, hω_u0Y, hω_Xv0]
    ring
  by_cases hww : ω₀ ![w 0, w 1] = 0
  · exact hww
  · exfalso
    have hts (s : ℝ) (hs0 : s ≠ 0) : d (u₀ + t • w 0) (v₀ + s • w 1) = 0 :=
      (mul_eq_zero.mp (hdt1 s)).resolve_left (by
        rw [hω_val s]; exact mul_ne_zero (mul_ne_zero ht0 hs0) hww)
    have hz1 := hts 1 one_ne_zero
    have hz2 := hts 2 (by norm_num)
    have hz3 := hts 3 (by norm_num)
    rw [hd_v] at hz1 hz2 hz3
    exact hdt (by linarith)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mextDeriv_smooth_add (α β : SmoothForm I M ℝ 1) (x : M) :
    mextDeriv (α + β).1 x = mextDeriv α.1 x + mextDeriv β.1 x := by
  have ha : (α + β).1 = α.1 + β.1 := rfl
  rw [ha, mextDeriv_add
    ((α.isSmoothForm.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp))
    ((β.isSmoothForm.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp))]

/-- Walker identity consequence for weakly `B`-symmetric manifolds of Type III (`main.tex:604-608`):
if `(M, g)` is weakly `B`-symmetric of Type III with `(α, π)` and `B` is a generalized curvature
tensor satisfying the generalized Walker identity (Equation (4.2)), then at any point `x` where
`B x ≠ 0`, `d(α + 2 • π) = 0` at `x`; in particular `mextDeriv α x = 0 ↔ mextDeriv π x = 0` at
`x`. -/
theorem walker_mextDeriv_add_two_smul_eq_zero_of_weaklyBSymmetricIII
    (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    (hW : IsWalkerCurvTensor g cov B)
    {α piForm : SmoothForm I M ℝ 1}
    (hsym : IsWeaklyTSymmetricIIIWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) α piForm)
    {x : M} (hBx : B x ≠ 0) :
    mextDeriv (α + (2 : ℝ) • piForm).1 x = 0 ∧
      (mextDeriv α.1 x = 0 ↔ mextDeriv piForm.1 x = 0) := by
  have hmul (u v : TangentSpace I x) :
      mextDeriv (α + (2 : ℝ) • piForm).1 x ![u, v] * g x (B x u v u) v = 0 := by
    have hm := master_curvatureAct_weaklyTSymmetricIII g cov hcov hBsm hsym x u v ![u, v, u, v]
    rw [toMultilinear_mlToCovForm, evalCov_mlToCovForm,
      curvatureActML_self_diag_eq_zero g cov hW x u v,
      tachibanaML_lower13_diag_eval g hB (assocJ cov piForm x) u v,
      assocJ_sub_swap_eq_neg_mextDeriv cov hcov.torsion piForm x u v] at hm
    have hlu : lower13 g B x ![u, v, u, v] = g x (B x u v u) v := lower13_apply g B x ![u, v, u, v]
    rw [hlu] at hm
    have hd : mextDeriv (α + (2 : ℝ) • piForm).1 x ![u, v] =
        mextDeriv α.1 x ![u, v] + 2 * mextDeriv piForm.1 x ![u, v] := by
      rw [mextDeriv_smooth_add, mextDeriv_smul_apply]
      simp [smul_eq_mul]
    rw [hd]
    linarith [hm]
  have hadd0 : mextDeriv (α + (2 : ℝ) • piForm).1 x = 0 :=
    alt_eq_zero_of_mul_diag_eq_zero g hB hBx (mextDeriv (α + (2 : ℝ) • piForm).1 x) hmul
  have hexp : mextDeriv α.1 x + (2 : ℝ) • mextDeriv piForm.1 x = 0 := by
    rwa [mextDeriv_smooth_add, mextDeriv_smul_apply] at hadd0
  refine ⟨hadd0, ⟨fun hα ↦ ?_, fun hπ ↦ ?_⟩⟩
  · ext w
    have he := congrArg (fun M' : ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin 2) ↦
      M' w) hexp
    rw [hα, zero_add, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  · ext w
    have he := congrArg (fun M' : ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin 2) ↦
      M' w) hexp
    rw [hπ, smul_zero, add_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at he
    exact he

/-- Walker identity closedness consequence for weakly `B`-symmetric manifolds of Type III:
if `B x ≠ 0` everywhere on `M` and `B` satisfies the generalized Walker identity (Equation (4.2)),
then `α.IsClosed ↔ piForm.IsClosed`. -/
theorem walker_isClosed_iff_of_weaklyBSymmetricIII (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    (hW : IsWalkerCurvTensor g cov B)
    {α piForm : SmoothForm I M ℝ 1}
    (hsym : IsWeaklyTSymmetricIIIWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) α piForm)
    (hBne : ∀ x : M, B x ≠ 0) :
    α.IsClosed ↔ piForm.IsClosed := by
  simp only [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  exact forall_congr' fun x ↦
    (walker_mextDeriv_add_two_smul_eq_zero_of_weaklyBSymmetricIII g cov hcov hB hBsm hW hsym
      (hBne x)).2

/-- Walker–Ewert-Krzemieniewski closedness theorem (`main.tex:601-603`):
if `(M, g)` is Chaki `B`-pseudosymmetric with `1`-form `φ`, `B` satisfies the generalized Walker
identity (Equation (4.2)), and `B x ≠ 0` everywhere, then `φ` is automatically closed
(`φ.IsClosed`). -/
theorem isClosed_of_chakiBPseudosymmetric_walker (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    (hW : IsWalkerCurvTensor g cov B)
    {φ : SmoothForm I M ℝ 1}
    (hchaki : IsChakiPseudosymmetricWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) φ)
    (hBne : ∀ x : M, B x ≠ 0) :
    φ.IsClosed := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro x
  have hw := (walker_mextDeriv_add_two_smul_eq_zero_of_weaklyBSymmetricIII g cov hcov hB hBsm hW
    (toWeaklyIII_of_chaki hchaki) (hBne x)).1
  have h4 : mextDeriv (((2 : ℝ) • φ + (2 : ℝ) • φ)).1 x =
      (4 : ℝ) • mextDeriv φ.1 x := by
    rw [mextDeriv_smooth_add, mextDeriv_smul_apply]
    ext w
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring
  rw [h4] at hw
  ext w
  have he := congrArg (fun M' : ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin 2) ↦
    M' w) hw
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

/-- Walker replacement of closedness in Corollary 4.8 (`main.tex:604-608`):
in a weakly `B`-symmetric manifold of Type III with `B` satisfying Equation (4.2) and `B x ≠ 0`
everywhere, if at least one of `α` or `piForm` is closed and the vector field corresponding to
`piForm` is torseforming with `b = 1`, then `(M, g)` is Deszcz `B`-pseudosymmetric. -/
theorem weaklyBSymmetricIII_isDeszczPseudosymmetric_of_walker_of_torseForming
    (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    (hW : IsWalkerCurvTensor g cov B)
    {α piForm : SmoothForm I M ℝ 1}
    (hsym : IsWeaklyTSymmetricIIIWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) α piForm)
    (hBne : ∀ x : M, B x ≠ 0) (hcl : α.IsClosed ∨ piForm.IsClosed) {a : M → ℝ}
    (ht : IsTorseForming cov (formSharpVec g piForm) a piForm) :
    IsDeszczPseudosymmetric g cov (lower13 g B) := by
  have hα : α.IsClosed := hcl.elim id fun hpi ↦
    (walker_isClosed_iff_of_weaklyBSymmetricIII g cov hcov hB hBsm hW hsym hBne).mpr hpi
  simpa only [toMultilinear_mlToCovForm] using
    weaklyTSymmetricIII_isDeszczPseudosymmetric_of_torseForming g cov hcov hBsm hsym hα ht

/-- Walker replacement of closedness in Corollary 4.9 (`main.tex:608`):
in a Chaki `B`-pseudosymmetric manifold with `B` satisfying Equation (4.2) and `B x ≠ 0`
everywhere, if the vector field corresponding to `φ` is torseforming with `b = 1` (even without
assuming `φ` is closed upfront), then `(M, g)` is Deszcz `B`-pseudosymmetric. -/
theorem chakiBPseudosymmetric_isDeszczPseudosymmetric_of_walker_of_torseForming
    (hcov : g.IsLeviCivitaConnection cov)
    {B : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (_hB : IsGenCurvTensor g B)
    (hBsm : SmoothCovForm (I := I) 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)))
    (_hW : IsWalkerCurvTensor g cov B)
    {φ : SmoothForm I M ℝ 1}
    (hchaki : IsChakiPseudosymmetricWith cov 3 (fun x ↦ mlToCovForm 3 (lower13 g B x)) φ)
    (_hBne : ∀ x : M, B x ≠ 0) {a : M → ℝ}
    (ht : IsTorseForming cov (formSharpVec g φ) a φ) :
    IsDeszczPseudosymmetric g cov (lower13 g B) := by
  simpa only [toMultilinear_mlToCovForm] using
    chakiPseudosymmetric_isDeszczPseudosymmetric_of_torseForming g cov hcov hBsm hchaki ht

/-- Unit torseforming specialization of Corollaries 4.8 and 4.9 (`main.tex:608-610`):
if a unit vector field `V = formSharpVec g ω̂` has `g(V, V) = ε` (`ε ≠ 0`) and satisfies
`IsTorseForming cov V a τ`, with `a / (-ε) = 1` (i.e. `a = -ε`, which equals `1` in the
timelike case `ε = -1` and `-1` in the spacelike case `ε = 1`), then `b = 1`, so both weak
`T`-symmetry of Type III (with `α` closed) and Chaki `T`-pseudosymmetry imply Deszcz
`T`-pseudosymmetry with factor `-a = ε`. -/
theorem isDeszczPseudosymmetric_of_unit_torseForming
    (hcov : g.IsLeviCivitaConnection cov)
    {p : ℕ} {T : Π x : M, CovForm I M p x} (hT : SmoothCovForm (I := I) p T)
    {piForm : SmoothForm I M ℝ 1} {a : M → ℝ} {τ : SmoothForm I M ℝ 1}
    (ht : IsTorseForming cov (formSharpVec g piForm) a τ)
    {ε : ℝ} (hε : ε ≠ 0)
    (hnorm : ∀ x : M, g x (formSharpVec g piForm x) (formSharpVec g piForm x) = ε)
    (ha_eq : ∀ x : M, a x = -ε) :
    (∀ {α : SmoothForm I M ℝ 1}, IsWeaklyTSymmetricIIIWith cov p T α piForm → α.IsClosed →
      IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x))) ∧
    (IsChakiPseudosymmetricWith cov p T piForm →
      IsDeszczPseudosymmetric g cov (fun x ↦ toMultilinear I M p (T x))) := by
  have hunit := torseForming_const_norm_eq g cov hcov (contMDiff_formSharpVec g piForm) ht
    piForm (apply_formSharpVec g piForm) hε hnorm
  have ht' : IsTorseForming cov (formSharpVec g piForm) a piForm := by
    rw [isTorseForming_iff]
    intro x X
    have hstep := hunit.2.1 x X
    have hcoeff : a x / ε * evalOneForm piForm x X = -evalOneForm piForm x X := by
      rw [ha_eq x]; field_simp [hε]
    rw [hstep, hcoeff, neg_smul, sub_neg_eq_add]
  exact ⟨fun hsym hα ↦
      weaklyTSymmetricIII_isDeszczPseudosymmetric_of_torseForming g cov hcov hT hsym hα ht',
    fun hchaki ↦
      chakiPseudosymmetric_isDeszczPseudosymmetric_of_torseForming g cov hcov hT hchaki ht'⟩

/-- Equivalence characterization for Weyl pseudosymmetric manifolds (`main.tex:611-618`):
`IsPseudosymmetricWeyl g cov` holds iff at every point `x ∈ M` the `(0, 6)` tensors `C · C` and
`Q(g, C)` are linearly dependent. -/
theorem isPseudosymmetricWeyl_iff_linearlyDependent :
    IsPseudosymmetricWeyl g cov ↔
      ∀ x : M, LinearlyDependentPair
        (curvatureActTensor (weyl13 g cov x) (weyl04 g cov x))
        (tachibanaTensor (g x).toBilinForm (weyl04 g cov x)) := by
  rw [isPseudosymmetricWeyl_iff]
  refine ⟨fun ⟨L_C, hL⟩ x ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x ∈ DeszczLocus g (weyl04 g cov)
    · refine linearlyDependentPair_of_eq_smul (L_C x) ?_
      ext u
      rw [_root_.smul_apply, curvatureActTensor_apply, tachibanaTensor_apply, hL x hx]; rfl
    · rw [mem_deszczLocus_iff] at hx; push Not at hx
      have hz : tachibanaTensor (g x).toBilinForm (weyl04 g cov x) = 0 := by ext u; simp [hx]
      exact (linearlyDependentPair_iff _ _).mpr ⟨0, 1, Or.inr one_ne_zero, by simp [hz]⟩
  · have hex (x : M) : ∃ c : ℝ,
        x ∈ DeszczLocus g (weyl04 g cov) →
          ∀ X Y : TangentSpace I x,
            curvatureActML (weyl13 g cov x) (weyl04 g cov x) X Y =
              c • tachibanaML (g x).toBilinForm (weyl04 g cov x) X Y := by
      by_cases hx : x ∈ DeszczLocus g (weyl04 g cov)
      · have hne : tachibanaTensor (g x).toBilinForm (weyl04 g cov x) ≠ 0 := by
          rcases (mem_deszczLocus_iff _ _ _).mp hx with ⟨X, Y, hXY⟩
          intro hz; apply hXY; ext w
          have hev := congrArg
            (fun M' : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (4 + 2) ↦ TangentSpace I x) ℝ ↦
              M' (Fin.append w ![X, Y])) hz
          rcases fin_append_eval w X Y with ⟨hw, hX, hY⟩
          simpa only [tachibanaTensor_apply, hw, hX, hY, _root_.zero_apply] using hev
        rcases eq_smul_of_linearlyDependentPair hne (h x) with ⟨c, hc⟩
        refine ⟨c, fun _ X Y ↦ ?_⟩
        ext w
        have hev := congrArg
          (fun M' : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (4 + 2) ↦ TangentSpace I x) ℝ ↦
            M' (Fin.append w ![X, Y])) hc
        rcases fin_append_eval w X Y with ⟨hw, hX, hY⟩
        simpa only [curvatureActTensor_apply, tachibanaTensor_apply, _root_.smul_apply,
          hw, hX, hY] using hev
      · exact ⟨0, fun hx' ↦ False.elim (hx hx')⟩
    choose L_C hL using hex
    exact ⟨L_C, hL⟩

end Corollaries49_410_AndWalker

end Papers.arxiv_1405_2181
