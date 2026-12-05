module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saidakhmat N. Lakaev, Maslina Darus, Said
   T. Dustov, "Threshold phenomenon for a family of the Generalized Generalized Friedrichs
   models with the perturbation of rank one", arXiv:1412.0598 (v1),
   https://arxiv.org/abs/1412.0598v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1412_0598.CriticalPointAndMorse

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Concrete Trigonometric Witnesses for Hypothesis 1.1

This module constructs concrete real-analytic trigonometric models on $\mathbb{T}^3$ satisfying
`Hypothesis1`, verifying joint non-vacuity of the standing assumptions in both threshold regimes
($\varphi(\mathbf{q}_0(p)) \ne 0$ for an energy resonance and $\varphi(\mathbf{q}_0(p)) = 0$ for
a threshold eigenvalue), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.circleCos`, `Papers.arxiv_1412_0598.circleSin`: periodic lifts of
  $\cos$ and $\sin$ to `AddCircle (2 * Real.pi)`.
* `Papers.arxiv_1412_0598.trigDispersion`, `Papers.arxiv_1412_0598.constFormFactor`,
  `Papers.arxiv_1412_0598.sinFormFactor`: the standard lattice cosine dispersion
  $w(p, q) = -\sum_{i=1}^3 (1 - \cos p_i) - \sum_{i=1}^3 (1 - \cos q_i)$ together with the
  constant and sine form factors on $\mathbb{T}^3$.
* `Papers.arxiv_1412_0598.contMDiff_trigDispersion`,
  `Papers.arxiv_1412_0598.contMDiff_constFormFactor`,
  `Papers.arxiv_1412_0598.contMDiff_sinFormFactor`: global real-analyticity on $\mathbb{T}^3$
  and $\mathbb{T}^3 \times \mathbb{T}^3$.
* `Papers.arxiv_1412_0598.trigDispersion_lt_at_zero`,
  `Papers.arxiv_1412_0598.isManifoldNondegenerateCriticalPoint_trigDispersion`: uniqueness and
  non-degeneracy of the global maximum $(0, 0)$.
* `Papers.arxiv_1412_0598.hypothesis1_constFormFactor_trigDispersion`,
  `Papers.arxiv_1412_0598.constFormFactor_canonicalMaxPoint_ne_zero`,
  `Papers.arxiv_1412_0598.hypothesis1_sinFormFactor_trigDispersion`,
  `Papers.arxiv_1412_0598.sinFormFactor_canonicalMaxPoint_eq_zero`,
  `Papers.arxiv_1412_0598.spectralMax_trigDispersion_zero`: joint `Hypothesis1` witnesses for
  both threshold regimes.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 1 (Hypothesis 1.1, trigonometric lattice
  dispersion and form factors illustrating $\varphi(\mathbf{q}_0(p)) \ne 0$ and
  $\varphi(\mathbf{q}_0(p)) = 0$).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold

/-! ### Periodic trigonometric functions on `AddCircle (2 * Real.pi)` -/

/-- The periodic lift of `Real.cos` to the circle `AddCircle (2 * Real.pi)`. -/
def circleCos (θ : AddCircle (2 * Real.pi)) : ℝ :=
  Function.Periodic.lift Real.cos_periodic θ

theorem circleCos_def :
    circleCos = Function.Periodic.lift Real.cos_periodic := by
  rfl

@[simp]
theorem circleCos_coe (t : ℝ) :
    circleCos (t : AddCircle (2 * Real.pi)) = Real.cos t :=
  Function.Periodic.lift_coe Real.cos_periodic t

@[simp]
theorem circleCos_zero : circleCos 0 = 1 := by
  simpa using circleCos_coe 0

theorem circleCos_le_one (θ : AddCircle (2 * Real.pi)) : circleCos θ ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simpa using Real.cos_le_one t

theorem neg_one_le_circleCos (θ : AddCircle (2 * Real.pi)) : -1 ≤ circleCos θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simpa using Real.neg_one_le_cos t

theorem circleCos_eq_one_iff {θ : AddCircle (2 * Real.pi)} :
    circleCos θ = 1 ↔ θ = 0 := by
  constructor
  · intro h
    let rep := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ
    have hmem : (rep : ℝ) ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := rep.2
    have hlow : -(2 * Real.pi) < (rep : ℝ) := by linarith [hmem.1, Real.pi_pos]
    have hhigh : (rep : ℝ) < 2 * Real.pi := by linarith [hmem.2, Real.pi_pos]
    have hcoe : ((rep : ℝ) : AddCircle (2 * Real.pi)) = θ := AddCircle.coe_equivIoc
    have hcos : Real.cos (rep : ℝ) = 1 := by
      simpa [← hcoe] using h
    have hzero : (rep : ℝ) = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt hlow hhigh).mp hcos
    rw [← hcoe, hzero]
    rfl
  · rintro rfl
    exact circleCos_zero

/-- The periodic lift of `Real.sin` to the circle `AddCircle (2 * Real.pi)`. -/
def circleSin (θ : AddCircle (2 * Real.pi)) : ℝ :=
  Function.Periodic.lift Real.sin_periodic θ

theorem circleSin_def :
    circleSin = Function.Periodic.lift Real.sin_periodic := by
  rfl

@[simp]
theorem circleSin_coe (t : ℝ) :
    circleSin (t : AddCircle (2 * Real.pi)) = Real.sin t :=
  Function.Periodic.lift_coe Real.sin_periodic t

@[simp]
theorem circleSin_zero : circleSin 0 = 0 := by
  simpa using circleSin_coe 0

theorem circleSin_le_one (θ : AddCircle (2 * Real.pi)) : circleSin θ ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simpa using Real.sin_le_one t

theorem neg_one_le_circleSin (θ : AddCircle (2 * Real.pi)) : -1 ≤ circleSin θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simpa using Real.neg_one_le_sin t

/-! ### Standard cosine dispersion and form factors on `Torus3` -/

/-- The standard lattice cosine dispersion
$w(p, q) = -\sum_{i=1}^3 (1 - \cos p_i) - \sum_{i=1}^3 (1 - \cos q_i)$ on $\mathbb{T}^3 \times
\mathbb{T}^3$, attaining its unique non-degenerate global maximum $0$ at $(0, 0)$. -/
def trigDispersion (pq : Torus3 × Torus3) : ℝ :=
  -(∑ i : Fin 3, (1 - circleCos (pq.1 i))) - (∑ i : Fin 3, (1 - circleCos (pq.2 i)))

theorem trigDispersion_def :
    trigDispersion = fun pq : Torus3 × Torus3 ↦
      -(∑ i : Fin 3, (1 - circleCos (pq.1 i))) - (∑ i : Fin 3, (1 - circleCos (pq.2 i))) := by
  rfl

@[simp]
theorem trigDispersion_apply (pq : Torus3 × Torus3) :
    trigDispersion pq =
      -(∑ i : Fin 3, (1 - circleCos (pq.1 i))) - (∑ i : Fin 3, (1 - circleCos (pq.2 i))) := by
  rfl

theorem trigDispersion_zero : trigDispersion (0, 0) = 0 := by
  simp

theorem trigDispersion_comp_torusCoverE (u v : E3) :
    trigDispersion (torusCoverE u, torusCoverE v) =
      -(∑ i : Fin 3, (1 - Real.cos (u i))) - (∑ i : Fin 3, (1 - Real.cos (v i))) := by
  simp

/-- The constant unit form factor $\varphi(q) \equiv 1$ on $\mathbb{T}^3$, satisfying
$\varphi(\mathbf{q}_0(0)) \ne 0$. -/
def constFormFactor (_ : Torus3) : ℝ := 1

theorem constFormFactor_def :
    constFormFactor = fun _ : Torus3 ↦ (1 : ℝ) := by
  rfl

@[simp]
theorem constFormFactor_apply (q : Torus3) : constFormFactor q = 1 := by
  rfl

/-- The coordinate sine form factor $\varphi(q) = \sin(q_0)$ on $\mathbb{T}^3$, nontrivial and
vanishing at $\mathbf{q}_0(0) = 0$. -/
def sinFormFactor (q : Torus3) : ℝ :=
  circleSin (q 0)

theorem sinFormFactor_def :
    sinFormFactor = fun q : Torus3 ↦ circleSin (q 0) := by
  rfl

@[simp]
theorem sinFormFactor_apply (q : Torus3) : sinFormFactor q = circleSin (q 0) := by
  rfl

theorem sinFormFactor_zero : sinFormFactor 0 = 0 := by
  simp

theorem sinFormFactor_comp_torusCoverE (u : E3) :
    sinFormFactor (torusCoverE u) = Real.sin (u 0) := by
  simp

/-! ### Global real-analyticity on `Torus3` and `Torus3 × Torus3` -/

private def trigSlice (q : Torus3) : ℝ :=
  -(∑ i : Fin 3, (1 - circleCos (q i)))

private theorem trigDispersion_eq_add_trigSlice (pq : Torus3 × Torus3) :
    trigDispersion pq = trigSlice pq.1 + trigSlice pq.2 := by
  simp [trigDispersion, trigSlice, sub_eq_add_neg]

private theorem trigSlice_zero : trigSlice 0 = 0 := by
  simp [trigSlice]

private theorem trigSlice_le_zero (q : Torus3) : trigSlice q ≤ 0 := by
  rw [trigSlice, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (circleCos_le_one (q i))

private theorem trigSlice_lt_zero {q : Torus3} (hq : q ≠ 0) : trigSlice q < 0 := by
  have hne : ∃ i : Fin 3, q i ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  have hpos : 0 < ∑ i : Fin 3, (1 - circleCos (q i)) := by
    refine Finset.sum_pos' (fun i _ ↦ sub_nonneg.mpr (circleCos_le_one (q i)))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hlt : circleCos (q i₀) < 1 :=
      lt_of_le_of_ne (circleCos_le_one (q i₀)) fun heq ↦ hi₀ (circleCos_eq_one_iff.mp heq)
    linarith
  simpa [trigSlice] using hpos

private theorem contMDiff_trigSlice : ContMDiff torusModel 𝓘(ℝ) ω trigSlice := by
  intro q
  obtain ⟨u, rfl⟩ := torusCoverE_surjective q
  rw [← contMDiffAt_comp_torusCoverE_iff]
  have heq : trigSlice ∘ torusCoverE =
      -(∑ i : Fin 3, fun x : E3 ↦ (1 - Real.cos (x i))) := by
    ext x
    simp [trigSlice]
  rw [heq]
  refine AnalyticAt.neg (Finset.analyticAt_sum Finset.univ fun i _ ↦ ?_)
  refine analyticAt_const.sub ?_
  exact Real.analyticAt_cos.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).analyticAt u)

/-- The cosine lattice dispersion `trigDispersion` is globally real-analytic on
$\mathbb{T}^3 \times \mathbb{T}^3$. -/
theorem contMDiff_trigDispersion :
    ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω trigDispersion := by
  have heq : trigDispersion = (fun pq : Torus3 × Torus3 ↦ trigSlice pq.1) +
      (fun pq : Torus3 × Torus3 ↦ trigSlice pq.2) := by
    ext pq
    exact trigDispersion_eq_add_trigSlice pq
  rw [heq]
  exact (contMDiff_trigSlice.comp contMDiff_fst).add
    (contMDiff_trigSlice.comp contMDiff_snd)

/-- The constant form factor `constFormFactor` is globally real-analytic on $\mathbb{T}^3$. -/
theorem contMDiff_constFormFactor : ContMDiff torusModel 𝓘(ℝ) ω constFormFactor :=
  contMDiff_const

/-- The sine form factor `sinFormFactor` is globally real-analytic on $\mathbb{T}^3$. -/
theorem contMDiff_sinFormFactor : ContMDiff torusModel 𝓘(ℝ) ω sinFormFactor := by
  intro q
  obtain ⟨u, rfl⟩ := torusCoverE_surjective q
  rw [← contMDiffAt_comp_torusCoverE_iff]
  have heq : sinFormFactor ∘ torusCoverE = fun x : E3 ↦ Real.sin (x 0) := by
    ext x
    exact sinFormFactor_comp_torusCoverE x
  rw [heq]
  exact Real.analyticAt_sin.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).analyticAt u)

/-! ### Unique non-degenerate global maximum at `(0, 0)` -/

theorem trigDispersion_le_zero (pq : Torus3 × Torus3) : trigDispersion pq ≤ 0 := by
  rw [trigDispersion_eq_add_trigSlice]
  linarith [trigSlice_le_zero pq.1, trigSlice_le_zero pq.2]

/-- The point `(0, 0)` is the strict unique global maximum of `trigDispersion` on
$\mathbb{T}^3 \times \mathbb{T}^3$. -/
theorem trigDispersion_lt_at_zero {pq : Torus3 × Torus3} (hpq : pq ≠ (0, 0)) :
    trigDispersion pq < trigDispersion (0, 0) := by
  rw [trigDispersion_zero, trigDispersion_eq_add_trigSlice]
  by_cases h1 : pq.1 = 0
  · have h2 : pq.2 ≠ 0 := fun h2 ↦ hpq (Prod.ext h1 h2)
    rw [h1, trigSlice_zero, zero_add]
    exact trigSlice_lt_zero h2
  · linarith [trigSlice_lt_zero h1, trigSlice_le_zero pq.2]

private def trigLift (uv : E3 × E3) : ℝ :=
  trigDispersion (torusCoverE uv.1, torusCoverE uv.2)

private theorem trigLift_eq (uv : E3 × E3) :
    trigLift uv =
      (∑ i : Fin 3, (Real.cos (uv.1 i) - 1)) + (∑ i : Fin 3, (Real.cos (uv.2 i) - 1)) := by
  simp [trigLift, sub_eq_add_neg, Finset.sum_add_distrib, add_comm]

private def coordFst (i : Fin 3) : (E3 × E3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ E3 E3)

private def coordSnd (i : Fin 3) : (E3 × E3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ E3 E3)

private theorem coordFst_apply (i : Fin 3) (uv : E3 × E3) :
    coordFst i uv = uv.1 i := by
  rfl

private theorem coordSnd_apply (i : Fin 3) (uv : E3 × E3) :
    coordSnd i uv = uv.2 i := by
  rfl

private def trigLiftGrad (uv : E3 × E3) : (E3 × E3) →L[ℝ] ℝ :=
  (∑ i : Fin 3, (-Real.sin (coordFst i uv)) • coordFst i) +
    (∑ i : Fin 3, (-Real.sin (coordSnd i uv)) • coordSnd i)

private theorem hasFDerivAt_trigLift (uv : E3 × E3) :
    HasFDerivAt trigLift (trigLiftGrad uv) uv := by
  have heq : trigLift =
      (fun x : E3 × E3 ↦ ∑ i : Fin 3, (Real.cos (coordFst i x) - 1)) +
        (fun x : E3 × E3 ↦ ∑ i : Fin 3, (Real.cos (coordSnd i x) - 1)) := by
    ext x
    exact trigLift_eq x
  rw [heq]
  have h1 : HasFDerivAt (fun x : E3 × E3 ↦ ∑ i : Fin 3, (Real.cos (coordFst i x) - 1))
      (∑ i : Fin 3, (-Real.sin (coordFst i uv)) • coordFst i) uv := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact ((Real.hasDerivAt_cos (coordFst i uv)).comp_hasFDerivAt uv
      (coordFst i).hasFDerivAt).sub_const 1
  have h2 : HasFDerivAt (fun x : E3 × E3 ↦ ∑ i : Fin 3, (Real.cos (coordSnd i x) - 1))
      (∑ i : Fin 3, (-Real.sin (coordSnd i uv)) • coordSnd i) uv := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    exact ((Real.hasDerivAt_cos (coordSnd i uv)).comp_hasFDerivAt uv
      (coordSnd i).hasFDerivAt).sub_const 1
  exact h1.add h2

private theorem fderiv_trigLift_eq : fderiv ℝ trigLift = trigLiftGrad :=
  funext fun uv ↦ (hasFDerivAt_trigLift uv).fderiv

private theorem hasFDerivAt_neg_sin_smul (L : (E3 × E3) →L[ℝ] ℝ) :
    HasFDerivAt (fun uv : E3 × E3 ↦ (-Real.sin (L uv)) • L)
      ((-L).smulRight L) (0, 0) := by
  have hsin : HasFDerivAt (fun uv : E3 × E3 ↦ Real.sin (L uv)) L (0, 0) := by
    have h0 := (Real.hasDerivAt_sin (L (0, 0))).comp_hasFDerivAt (0, 0) L.hasFDerivAt
    have hL0 : L (0, 0) = 0 := L.map_zero
    rw [hL0, Real.cos_zero, one_smul] at h0
    exact h0
  exact hsin.neg.smul_const L

private def trigLiftHessZero : (E3 × E3) →L[ℝ] (E3 × E3) →L[ℝ] ℝ :=
  (∑ i : Fin 3, (-coordFst i).smulRight (coordFst i)) +
    (∑ i : Fin 3, (-coordSnd i).smulRight (coordSnd i))

private theorem hasFDerivAt_trigLiftGrad_zero :
    HasFDerivAt trigLiftGrad trigLiftHessZero (0, 0) := by
  have h1 : HasFDerivAt
      (fun uv : E3 × E3 ↦ ∑ i : Fin 3, (-Real.sin (coordFst i uv)) • coordFst i)
      (∑ i : Fin 3, (-coordFst i).smulRight (coordFst i)) (0, 0) :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_neg_sin_smul (coordFst i)
  have h2 : HasFDerivAt
      (fun uv : E3 × E3 ↦ ∑ i : Fin 3, (-Real.sin (coordSnd i uv)) • coordSnd i)
      (∑ i : Fin 3, (-coordSnd i).smulRight (coordSnd i)) (0, 0) :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_neg_sin_smul (coordSnd i)
  exact h1.add h2

private theorem trigLiftHessZero_apply_self (v : E3 × E3) :
    ((-1 : ℝ) • trigLiftHessZero) v v = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
  simp only [trigLiftHessZero, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, coordFst_apply, coordSnd_apply,
    neg_smul, one_smul]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [smul_eq_mul, Finset.sum_neg_distrib, neg_add_rev, neg_neg]
  have h1 : ∑ i : Fin 3, v.1.ofLp i ^ 2 = ∑ i : Fin 3, v.1 i * v.1 i :=
    Finset.sum_congr rfl fun i _ ↦ sq (v.1 i)
  have h2 : ∑ i : Fin 3, v.2.ofLp i ^ 2 = ∑ i : Fin 3, v.2 i * v.2 i :=
    Finset.sum_congr rfl fun i _ ↦ sq (v.2 i)
  rw [h1, h2]
  ring

/-- The point `(0, 0)` is a non-degenerate critical point of `trigDispersion` on
$\mathbb{T}^3 \times \mathbb{T}^3$. -/
theorem isManifoldNondegenerateCriticalPoint_trigDispersion :
    TauCeti.IsManifoldNondegenerateCriticalPoint
      (torusModel.prod torusModel) trigDispersion (0, 0) := by
  have hcov : ((0 : Torus3), (0 : Torus3)) = (torusCoverE 0, torusCoverE 0) := by
    rw [torusCoverE_zero]
  rw [hcov, isManifoldNondegenerateCriticalPoint_prod_torusModel_iff]
  change TauCeti.IsNondegenerateCriticalPoint trigLift (0, 0)
  have hcd : ContDiff ℝ 2 trigLift :=
    (contDiff_prod_torusCoverE_comp contMDiff_trigDispersion).of_le (by simp)
  have hloc : IsLocalMax trigLift (0, 0) :=
    Filter.Eventually.of_forall fun uv ↦ by
      simpa [trigLift, trigDispersion_zero] using
        trigDispersion_le_zero (torusCoverE uv.1, torusCoverE uv.2)
  refine ⟨hcd.contDiffAt, hloc.fderiv_eq_zero, ?_⟩
  rw [fderiv_trigLift_eq, hasFDerivAt_trigLiftGrad_zero.fderiv,
    ← ContinuousLinearMap.isInvertible_smul_iff (c := (-1 : ℝ)) (by norm_num)]
  refine ContinuousLinearMap.isInvertible_of_pos fun v hv ↦ ?_
  rw [trigLiftHessZero_apply_self]
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext h1 h2)
    have hpos2 : 0 < ‖v.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
    linarith [sq_nonneg ‖v.1‖]
  · have hpos1 : 0 < ‖v.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
    linarith [sq_nonneg ‖v.2‖]

/-! ### Joint `Hypothesis1` witnesses in both threshold regimes -/

/-- The constant form factor `constFormFactor` and cosine dispersion `trigDispersion` satisfy
`Hypothesis1` at `(0, 0)`. -/
theorem hypothesis1_constFormFactor_trigDispersion :
    Hypothesis1 constFormFactor trigDispersion 0 0 := by
  rw [hypothesis1_iff]
  exact ⟨contMDiff_constFormFactor, ⟨0, by simp⟩, contMDiff_trigDispersion,
    fun _ hpq ↦ trigDispersion_lt_at_zero hpq,
    isManifoldNondegenerateCriticalPoint_trigDispersion⟩

/-- At the canonical maximum point of `trigDispersion`, the constant form factor is nonzero,
witnessing the energy-resonance regime $\varphi(\mathbf{q}_0(0)) \ne 0$. -/
theorem constFormFactor_canonicalMaxPoint_ne_zero :
    constFormFactor (canonicalMaxPoint trigDispersion 0) ≠ 0 := by
  rw [canonicalMaxPoint_base hypothesis1_constFormFactor_trigDispersion]
  simp

/-- The sine form factor `sinFormFactor` and cosine dispersion `trigDispersion` satisfy
`Hypothesis1` at `(0, 0)`. -/
theorem hypothesis1_sinFormFactor_trigDispersion :
    Hypothesis1 sinFormFactor trigDispersion 0 0 := by
  rw [hypothesis1_iff]
  refine ⟨contMDiff_sinFormFactor, ⟨fun _ ↦ ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)), ?_⟩,
    contMDiff_trigDispersion, fun _ hpq ↦ trigDispersion_lt_at_zero hpq,
    isManifoldNondegenerateCriticalPoint_trigDispersion⟩
  simp

/-- At the canonical maximum point `0` of `trigDispersion`, the sine form factor vanishes,
witnessing the threshold-eigenvalue regime $\varphi(\mathbf{q}_0(0)) = 0$. -/
theorem sinFormFactor_canonicalMaxPoint_eq_zero :
    sinFormFactor (canonicalMaxPoint trigDispersion 0) = 0 := by
  rw [canonicalMaxPoint_base hypothesis1_sinFormFactor_trigDispersion]
  exact sinFormFactor_zero

/-- The canonical maximum point of `trigDispersion` at `p = 0` is `0`. -/
theorem canonicalMaxPoint_trigDispersion_zero :
    canonicalMaxPoint trigDispersion 0 = 0 :=
  canonicalMaxPoint_base hypothesis1_constFormFactor_trigDispersion

/-- The upper spectral threshold $M(0)$ of `trigDispersion` is $0$. -/
theorem spectralMax_trigDispersion_zero : spectralMax trigDispersion 0 = 0 := by
  have hmax : ∀ q : Torus3, trigDispersion (0, q) ≤ trigDispersion (0, 0) := fun q ↦ by
    rw [trigDispersion_zero]
    exact trigDispersion_le_zero (0, q)
  rw [spectralMax_eq_of_max hmax, trigDispersion_zero]

end Papers.arxiv_1412_0598

end
