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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_1412_0598.Defs
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Geometry.Manifold.Morse.Hessian

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Euclidean Covering Map and Measure Bridge on the Three-Torus

This module establishes the Euclidean three-space covering map `torusCoverE : E3 → Torus3`
together with chart-transfer equivalences for real-analyticity, critical points, nondegeneracy,
and Morse indices, as well as local injectivity and Haar measure-preservation on Euclidean balls
of radius at most $\pi$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1412_0598.E3`, `Papers.arxiv_1412_0598.euclidToFin3`,
  `Papers.arxiv_1412_0598.torusCoverE`: Euclidean three-space $\mathbb{R}^3$ and the covering
  map $\mathbb{R}^3 \to \mathbb{T}^3$.
* `Papers.arxiv_1412_0598.contMDiffAt_comp_torusCoverE_iff`,
  `Papers.arxiv_1412_0598.isManifoldNondegenerateCriticalPoint_prod_torusModel_iff`,
  `Papers.arxiv_1412_0598.manifoldMorseIndex_torusModel_eq`: analyticity and Morse index
  transfers between $\mathbb{T}^3$ and $\mathbb{R}^3$.
* `Papers.arxiv_1412_0598.torusCoverE_injOn_ball`,
  `Papers.arxiv_1412_0598.setIntegral_image_torusCoverE`,
  `Papers.arxiv_1412_0598.setLIntegral_image_torusCoverE`: injectivity and local
  measure-preserving integration formulas on balls of radius at most $\pi$.

## Source correspondence

* `arXiv:1412.0598v1`, `LDD_JMAA.tex`, Section 1 (torus coordinates) and Section 2 (covering lifts
  used in Lemma 2.1 and Lemma 2.4).
-/

public section

noncomputable section

namespace Papers.arxiv_1412_0598

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold ENNReal InnerProductSpace

/-! ### Euclidean 3-space and `Torus3` covering / measure bridge -/

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Continuous linear equivalence between Euclidean 3-space `E3` and `Fin 3 → ℝ`. -/
def euclidToFin3 : E3 ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)

theorem euclidToFin3_def :
    euclidToFin3 = PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ) := by
  rfl

@[simp]
theorem euclidToFin3_apply (x : E3) (i : Fin 3) : euclidToFin3 x i = x i := by
  rfl

@[simp]
theorem euclidToFin3_symm_apply (t : Fin 3 → ℝ) (i : Fin 3) : euclidToFin3.symm t i = t i := by
  rfl

/-- The covering quotient map `E3 → Torus3` induced by `torusCover`. -/
def torusCoverE (x : E3) : Torus3 :=
  torusCover (euclidToFin3 x)

theorem torusCoverE_def : torusCoverE = torusCover ∘ euclidToFin3 := by
  rfl

@[simp]
theorem torusCoverE_apply (x : E3) (i : Fin 3) :
    torusCoverE x i = (x i : AddCircle (2 * Real.pi)) := by
  simp [torusCoverE, torusCover_apply]

@[simp]
theorem torusCoverE_zero : torusCoverE 0 = 0 := by
  ext i
  simp

theorem torusCoverE_surjective : Function.Surjective torusCoverE := by
  intro q
  choose t ht using fun i ↦ QuotientAddGroup.mk_surjective (q i)
  refine ⟨euclidToFin3.symm t, funext fun i ↦ ?_⟩
  simpa using ht i

theorem continuous_torusCoverE : Continuous torusCoverE := by
  rw [torusCoverE_def]
  exact ((contMDiff_torusCover 0).continuous).comp euclidToFin3.continuous

/-- The covering map `torusCoverE` is smooth/real-analytic of every order `n : ℕ∞ω`. -/
theorem contMDiff_torusCoverE (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, E3) torusModel n torusCoverE := by
  rw [torusCoverE_def]
  exact (contMDiff_torusCover n).comp (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)).contMDiff

/-- The manifold derivative of `torusCoverE` at `x : E3` is `euclidToFin3`. -/
theorem torusCoverE_hasMFDerivAt (x : E3) :
    HasMFDerivAt 𝓘(ℝ, E3) torusModel torusCoverE x
      (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) torusModel torusCover (euclidToFin3 x)
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) := by
    rw [torusCover_def]
    exact AddCircle.hasMFDerivAt_coe_pi (p := 2 * Real.pi) (euclidToFin3 x)
  have h2 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, Fin 3 → ℝ) euclidToFin3 x
      (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)) :=
    (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.hasMFDerivAt
  have hcomp := h1.comp x h2
  exact hcomp

private theorem torusCoverE_eventuallyEq_extChartAt_symm (u : E3) :
    ∃ c : Fin 3 → ℝ,
      euclidToFin3 u - c = extChartAt torusModel (torusCoverE u) (torusCoverE u) ∧
      torusCoverE =ᶠ[𝓝 u]
        fun x ↦ (extChartAt torusModel (torusCoverE u)).symm (euclidToFin3 x - c) := by
  have hext_eq : extChartAt torusModel (torusCoverE u) =
      extChartAt (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (torusCoverE u) := rfl
  have hk : ∀ i : Fin 3,
      ∃ k : ℤ, u i - extChartAt torusModel (torusCoverE u) (torusCoverE u) i =
        k • (2 * Real.pi) := fun i ↦ by
    have hcoe : ((extChartAt torusModel (torusCoverE u) (torusCoverE u) i : ℝ) :
        AddCircle (2 * Real.pi)) = (u i : AddCircle (2 * Real.pi)) := by
      have hy : extChartAt torusModel (torusCoverE u) (torusCoverE u) i =
          extChartAt 𝓘(ℝ) (torusCoverE u i) (torusCoverE u i) := by
        rw [hext_eq]
        simp
      rw [hy, AddCircle.coe_extChartAt_self, torusCoverE_apply]
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hcoe.symm)
    refine ⟨-k, ?_⟩
    rw [neg_smul]
    linarith
  choose k hk using hk
  let c : Fin 3 → ℝ := fun i ↦ k i • (2 * Real.pi)
  have hc : euclidToFin3 u - c = extChartAt torusModel (torusCoverE u) (torusCoverE u) := by
    ext i
    simp only [Pi.sub_apply, euclidToFin3_apply, c, ← hk i]
    ring
  have hshift : Continuous (fun x : E3 ↦ euclidToFin3 x - c) :=
    euclidToFin3.continuous.sub continuous_const
  have htgt : (fun x : E3 ↦ euclidToFin3 x - c) ⁻¹'
      (extChartAt torusModel (torusCoverE u)).target ∈ 𝓝 u :=
    hshift.continuousAt.preimage_mem_nhds <|
      (isOpen_extChartAt_target (torusCoverE u)).mem_nhds
        (hc ▸ mem_extChartAt_target (torusCoverE u))
  refine ⟨c, hc, ?_⟩
  filter_upwards [htgt] with x hx
  have hpi : ∀ i : Fin 3, (euclidToFin3 x - c) i ∈
      (extChartAt 𝓘(ℝ) (torusCoverE u i)).target := by
    intro i
    rw [Set.mem_preimage, hext_eq, TauCeti.extChartAt_pi, PartialEquiv.pi_target] at hx
    exact hx i (mem_univ i)
  ext i
  have hsymm : (extChartAt torusModel (torusCoverE u)).symm (euclidToFin3 x - c) i =
      (extChartAt 𝓘(ℝ) (torusCoverE u i)).symm ((euclidToFin3 x - c) i) := by
    rw [hext_eq, TauCeti.extChartAt_pi, PartialEquiv.pi_symm_apply]
  rw [hsymm, AddCircle.extChartAt_symm_apply _ (hpi i), torusCoverE_apply]
  simp only [Pi.sub_apply, euclidToFin3_apply, c]
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k i, ?_⟩)
  rw [neg_smul]
  ring

/-- Real-analyticity of a Banach-space-valued function on `Torus3` at `torusCoverE u` is
equivalent to real-analyticity of its lift `f ∘ torusCoverE` at `u : E3`. -/
theorem contMDiffAt_comp_torusCoverE_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : Torus3 → F} {u : E3} :
    AnalyticAt ℝ (f ∘ torusCoverE) u ↔
      ContMDiffAt torusModel 𝓘(ℝ, F) ω f (torusCoverE u) := by
  obtain ⟨c, hc, hev⟩ := torusCoverE_eventuallyEq_extChartAt_symm u
  rw [TauCeti.contMDiffAt_omega_iff_analyticAt]
  let φ : E3 → (Fin 3 → ℝ) := fun x ↦ euclidToFin3 x - c
  let ψ : (Fin 3 → ℝ) → E3 := fun y ↦ euclidToFin3.symm (y + c)
  have hφ_an : AnalyticAt ℝ φ u := (euclidToFin3.analyticAt u).sub analyticAt_const
  have hψ_an : AnalyticAt ℝ ψ (extChartAt torusModel (torusCoverE u) (torusCoverE u)) :=
    (euclidToFin3.symm.analyticAt _).comp (analyticAt_id.add analyticAt_const)
  have hcomp1 : (f ∘ torusCoverE) =ᶠ[𝓝 u]
      (f ∘ (extChartAt torusModel (torusCoverE u)).symm) ∘ φ :=
    hev.mono fun x hx ↦ congrArg f hx
  have hψu : ψ (extChartAt torusModel (torusCoverE u) (torusCoverE u)) = u := by
    rw [← hc]
    simp [ψ]
  have hcomp2 : (f ∘ (extChartAt torusModel (torusCoverE u)).symm) =ᶠ[𝓝
      (extChartAt torusModel (torusCoverE u) (torusCoverE u))]
      (f ∘ torusCoverE) ∘ ψ := by
    have hcont : ContinuousAt ψ (extChartAt torusModel (torusCoverE u) (torusCoverE u)) :=
      hψ_an.continuousAt
    have hev' : ∀ᶠ x in 𝓝 (ψ (extChartAt torusModel (torusCoverE u) (torusCoverE u))),
        torusCoverE x = (extChartAt torusModel (torusCoverE u)).symm (φ x) := by
      rw [hψu]
      exact hev
    filter_upwards [hcont.tendsto.eventually hev'] with y hy
    have hinv : φ (ψ y) = y := by simp [φ, ψ]
    simpa [Function.comp_apply, hinv] using congrArg f hy.symm
  constructor
  · intro hf
    exact (hf.comp_of_eq hψ_an hψu).congr hcomp2.symm
  · intro hf
    exact (hf.comp_of_eq hφ_an hc).congr hcomp1.symm

/-- Manifold smoothness of `g : Torus3 → M'` at `torusCoverE u` is equivalent to that of
`g ∘ torusCoverE` at `u : E3`. -/
theorem contMDiffAt_torusModel_iff_comp_torusCoverE {E' H' M' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    {n : ℕ∞ω} {g : Torus3 → M'} {u : E3} :
    ContMDiffAt torusModel I' n g (torusCoverE u) ↔
      ContMDiffAt 𝓘(ℝ, E3) I' n (g ∘ torusCoverE) u := by
  refine ⟨fun hg ↦ hg.comp u (contMDiff_torusCoverE n u), fun hg ↦ ?_⟩
  obtain ⟨c, hc, hev⟩ := torusCoverE_eventuallyEq_extChartAt_symm u
  let ψ : (Fin 3 → ℝ) → E3 := fun y ↦ euclidToFin3.symm (y + c)
  have hψ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, E3) n ψ := by
    rw [contMDiff_iff_contDiff]
    exact (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).contDiff.comp
      (contDiff_id.add contDiff_const)
  have hψu : ψ (extChartAt torusModel (torusCoverE u) (torusCoverE u)) = u := by
    rw [← hc]
    simp [ψ]
  have hid : g =ᶠ[𝓝 (torusCoverE u)] (g ∘ torusCoverE) ∘
      (ψ ∘ extChartAt torusModel (torusCoverE u)) := by
    have hcont : ContinuousAt (ψ ∘ extChartAt torusModel (torusCoverE u)) (torusCoverE u) :=
      (hψ.continuous.continuousAt).comp (continuousAt_extChartAt (torusCoverE u))
    have hev' : ∀ᶠ x in 𝓝 ((ψ ∘ extChartAt torusModel (torusCoverE u)) (torusCoverE u)),
        torusCoverE x = (extChartAt torusModel (torusCoverE u)).symm (euclidToFin3 x - c) := by
      change ∀ᶠ x in 𝓝 (ψ (extChartAt torusModel (torusCoverE u) (torusCoverE u))), _
      rw [hψu]
      exact hev
    filter_upwards [hcont.tendsto.eventually hev',
      extChartAt_source_mem_nhds (I := torusModel) (torusCoverE u)] with q hq1 hq2
    have hq3 : euclidToFin3 (ψ (extChartAt torusModel (torusCoverE u) q)) - c =
        extChartAt torusModel (torusCoverE u) q := by
      simp [ψ]
    simp only [Function.comp_apply] at hq1 ⊢
    rw [hq1, hq3, (extChartAt torusModel (torusCoverE u)).left_inv hq2]
  have hg' : ContMDiffAt torusModel I' n
      ((g ∘ torusCoverE) ∘ (ψ ∘ extChartAt torusModel (torusCoverE u))) (torusCoverE u) := by
    have hext : ContMDiffAt torusModel 𝓘(ℝ, Fin 3 → ℝ) n
        (extChartAt torusModel (torusCoverE u)) (torusCoverE u) :=
      contMDiffAt_extChartAt (I := torusModel) (x := torusCoverE u)
    exact hg.comp_of_eq ((hψ _).comp (torusCoverE u) hext) hψu
  exact hg'.congr_of_eventuallyEq hid

/-- Vanishing of the manifold derivative of `f : Torus3 → ℝ` at `torusCoverE u` is equivalent to
vanishing of `fderiv ℝ (f ∘ torusCoverE) u`. -/
theorem mfderiv_comp_torusCoverE_eq_zero_iff {f : Torus3 → ℝ} {u : E3} :
    mfderiv torusModel 𝓘(ℝ) f (torusCoverE u) = 0 ↔ fderiv ℝ (f ∘ torusCoverE) u = 0 := by
  obtain ⟨c, hc, hev⟩ := torusCoverE_eventuallyEq_extChartAt_symm u
  let trans : E3 → (Fin 3 → ℝ) := fun x ↦ euclidToFin3 x - c
  have hcomp1 : (f ∘ torusCoverE) =ᶠ[𝓝 u]
      (f ∘ (extChartAt torusModel (torusCoverE u)).symm) ∘ trans :=
    hev.mono fun x hx ↦ congrArg f hx
  have h1 : fderiv ℝ (f ∘ torusCoverE) u =
      (fderiv ℝ (f ∘ (extChartAt torusModel (torusCoverE u)).symm)
        (extChartAt torusModel (torusCoverE u) (torusCoverE u))).comp
        (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)) := by
    rw [hcomp1.fderiv_eq, ← hc]
    have hfun : (f ∘ (extChartAt torusModel (torusCoverE u)).symm) ∘ trans =
        (fun y ↦ (f ∘ (extChartAt torusModel (torusCoverE u)).symm) (y - c)) ∘
          euclidToFin3 := rfl
    rw [hfun, euclidToFin3.comp_right_fderiv, fderiv_comp_sub]
  rw [← TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero,
    TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero, h1]
  constructor
  · intro h
    rw [h, ContinuousLinearMap.zero_comp]
  · intro h
    ext v
    simpa using congr($h (euclidToFin3.symm v))

/-- Nondegeneracy of a critical point of `f : Torus3 → ℝ` at `torusCoverE u` is equivalent to
nondegeneracy of `f ∘ torusCoverE` at `u : E3`. -/
theorem isManifoldNondegenerateCriticalPoint_torusModel_iff {f : Torus3 → ℝ} {u : E3} :
    TauCeti.IsManifoldNondegenerateCriticalPoint torusModel f (torusCoverE u) ↔
      TauCeti.IsNondegenerateCriticalPoint (f ∘ torusCoverE) u := by
  obtain ⟨c, hc, hev⟩ := torusCoverE_eventuallyEq_extChartAt_symm u
  let trans : E3 → (Fin 3 → ℝ) := fun x ↦ euclidToFin3 x - c
  let transInv : (Fin 3 → ℝ) → E3 := fun y ↦ euclidToFin3.symm (y + c)
  have htrans : ContDiffAt ℝ 2 trans u :=
    ((euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)).contDiff.sub contDiff_const).contDiffAt
  have htransInv : ContDiffAt ℝ 2 transInv (trans u) :=
    ((euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).contDiff.comp
      (contDiff_id.add contDiff_const)).contDiffAt
  have hinv : (fderiv ℝ trans u).IsInvertible := by
    have hfd : fderiv ℝ trans u = (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)) :=
      ((euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.sub_const c).fderiv
    rw [hfd]
    exact ⟨euclidToFin3, rfl⟩
  have hinvInv : (fderiv ℝ transInv (trans u)).IsInvertible := by
    have hfd : fderiv ℝ transInv (trans u) = (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3) := by
      have h : HasFDerivAt transInv
          ((euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).comp (ContinuousLinearMap.id ℝ _))
          (trans u) :=
        (euclidToFin3.symm : (Fin 3 → ℝ) →L[ℝ] E3).hasFDerivAt.comp (trans u)
          ((hasFDerivAt_id (trans u)).add_const c)
      rw [ContinuousLinearMap.comp_id] at h
      exact h.fderiv
    rw [hfd]
    exact ⟨euclidToFin3.symm, rfl⟩
  have hcomp1 : (f ∘ torusCoverE) =ᶠ[𝓝 u]
      (f ∘ (extChartAt torusModel (torusCoverE u)).symm) ∘ trans :=
    hev.mono fun x hx ↦ congrArg f hx
  have hval : transInv (trans u) = u := by simp [trans, transInv]
  have hcomp2 : (f ∘ (extChartAt torusModel (torusCoverE u)).symm) =ᶠ[𝓝 (trans u)]
      (f ∘ torusCoverE) ∘ transInv := by
    have hcont : ContinuousAt transInv (trans u) := htransInv.continuousAt
    have hev' : ∀ᶠ x in 𝓝 (transInv (trans u)),
        torusCoverE x = (extChartAt torusModel (torusCoverE u)).symm (trans x) := by
      rw [hval]
      exact hev
    filter_upwards [hcont.tendsto.eventually hev'] with y hy
    have htr : trans (transInv y) = y := by simp [trans, transInv]
    simpa [Function.comp_apply, htr] using congrArg f hy.symm
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff]
  constructor
  · intro h
    have h' : TauCeti.IsNondegenerateCriticalPoint
        (f ∘ (extChartAt torusModel (torusCoverE u)).symm) (trans u) := by
      simpa [trans, hc] using h
    exact (h'.comp htrans hinv).congr_of_eventuallyEq hcomp1.symm
  · intro h
    have h' : TauCeti.IsNondegenerateCriticalPoint (f ∘ torusCoverE) (transInv (trans u)) := by
      simpa [hval] using h
    have hres := (h'.comp htransInv hinvInv).congr_of_eventuallyEq hcomp2.symm
    simpa [trans, hc] using hres

/-- The manifold Morse index of `f : Torus3 → ℝ` at `torusCoverE u` equals the Euclidean Morse
index of `f ∘ torusCoverE` at `u : E3`. -/
theorem manifoldMorseIndex_torusModel_eq {f : Torus3 → ℝ} {u : E3} :
    TauCeti.manifoldMorseIndex torusModel f (torusCoverE u) =
      TauCeti.morseIndex (f ∘ torusCoverE) u := by
  obtain ⟨c, hc, hev⟩ := torusCoverE_eventuallyEq_extChartAt_symm u
  let trans : E3 → (Fin 3 → ℝ) := fun x ↦ euclidToFin3 x - c
  have hcomp1 : (f ∘ torusCoverE) =ᶠ[𝓝 u]
      (f ∘ (extChartAt torusModel (torusCoverE u)).symm) ∘ trans :=
    hev.mono fun x hx ↦ congrArg f hx
  have hhess : TauCeti.hessianQuadraticForm (f ∘ torusCoverE) u =
      (TauCeti.hessianQuadraticForm (f ∘ (extChartAt torusModel (torusCoverE u)).symm)
        (extChartAt torusModel (torusCoverE u) (torusCoverE u))).comp
        (euclidToFin3 : E3 →L[ℝ] (Fin 3 → ℝ)).toLinearMap := by
    rw [TauCeti.hessianQuadraticForm_congr_of_eventuallyEq hcomp1]
    have h1 : (f ∘ (extChartAt torusModel (torusCoverE u)).symm) ∘ trans =
        (fun y ↦ (f ∘ (extChartAt torusModel (torusCoverE u)).symm) (y - c)) ∘
          euclidToFin3 := rfl
    rw [h1, euclidToFin3.hessianQuadraticForm_comp, ← hc]
    ext v
    simp only [TauCeti.hessianQuadraticForm_apply, QuadraticMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    have hf1 : fderiv ℝ (fun y ↦ (f ∘ (extChartAt torusModel (torusCoverE u)).symm) (y - c)) =
        fun y ↦ fderiv ℝ (f ∘ (extChartAt torusModel (torusCoverE u)).symm) (y - c) :=
      funext fun y ↦ fderiv_comp_sub c
    rw [hf1, fderiv_comp_sub c]
    rfl
  rw [TauCeti.manifoldMorseIndex_def, TauCeti.morseIndex_def, TauCeti.morseIndex_def, hhess]
  exact QuadraticMap.Equivalent.sigNeg_eq
    ⟨QuadraticMap.isometryEquivOfCompLinearEquiv
      (TauCeti.hessianQuadraticForm (f ∘ (extChartAt torusModel (torusCoverE u)).symm)
        (extChartAt torusModel (torusCoverE u) (torusCoverE u)))
      euclidToFin3.toLinearEquiv⟩

/-- Nondegeneracy of a critical point of `w : Torus3 × Torus3 → ℝ` at
`(torusCoverE u, torusCoverE v)` is equivalent to nondegeneracy of its Euclidean lift at
`(u, v) : E3 × E3`. -/
theorem isManifoldNondegenerateCriticalPoint_prod_torusModel_iff
    {w : Torus3 × Torus3 → ℝ} {u v : E3} :
    TauCeti.IsManifoldNondegenerateCriticalPoint (torusModel.prod torusModel) w
        (torusCoverE u, torusCoverE v) ↔
      TauCeti.IsNondegenerateCriticalPoint
        (fun uv : E3 × E3 ↦ w (torusCoverE uv.1, torusCoverE uv.2)) (u, v) := by
  obtain ⟨cu, hcu, hevu⟩ := torusCoverE_eventuallyEq_extChartAt_symm u
  obtain ⟨cv, hcv, hevv⟩ := torusCoverE_eventuallyEq_extChartAt_symm v
  let Eprod : (E3 × E3) ≃L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    euclidToFin3.prodCongr euclidToFin3
  let trans : E3 × E3 → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fun uv ↦ Eprod uv - (cu, cv)
  let transInv : (Fin 3 → ℝ) × (Fin 3 → ℝ) → E3 × E3 :=
    fun yz ↦ Eprod.symm (yz + (cu, cv))
  have htrans : ContDiffAt ℝ 2 trans (u, v) :=
    (((Eprod : (E3 × E3) →L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ))).contDiff (n := 2)).sub
      contDiff_const).contDiffAt
  have htransInv : ContDiffAt ℝ 2 transInv (trans (u, v)) :=
    (((Eprod.symm : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (E3 × E3)).contDiff (n := 2)).comp
      (contDiff_id.add contDiff_const)).contDiffAt
  have hinv : (fderiv ℝ trans (u, v)).IsInvertible := by
    have hfd : fderiv ℝ trans (u, v) = (Eprod : (E3 × E3) →L[ℝ] _) :=
      ((Eprod : (E3 × E3) →L[ℝ] _).hasFDerivAt.sub_const (cu, cv)).fderiv
    rw [hfd]
    exact ⟨Eprod, rfl⟩
  have hinvInv : (fderiv ℝ transInv (trans (u, v))).IsInvertible := by
    have hfd : fderiv ℝ transInv (trans (u, v)) =
        (Eprod.symm : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (E3 × E3)) := by
      have h : HasFDerivAt transInv
          ((Eprod.symm : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (E3 × E3)).comp
            (ContinuousLinearMap.id ℝ _)) (trans (u, v)) :=
        (Eprod.symm : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (E3 × E3)).hasFDerivAt.comp
          (trans (u, v)) ((hasFDerivAt_id (trans (u, v))).add_const (cu, cv))
      rw [ContinuousLinearMap.comp_id] at h
      exact h.fderiv
    rw [hfd]
    exact ⟨Eprod.symm, rfl⟩
  have hcomp1 : (fun uv : E3 × E3 ↦ w (torusCoverE uv.1, torusCoverE uv.2)) =ᶠ[𝓝 (u, v)]
      (w ∘ (extChartAt (torusModel.prod torusModel) (torusCoverE u, torusCoverE v)).symm) ∘
        trans := by
    have hevp : ∀ᶠ uv : E3 × E3 in 𝓝 (u, v),
        torusCoverE uv.1 = (extChartAt torusModel (torusCoverE u)).symm (euclidToFin3 uv.1 - cu) ∧
        torusCoverE uv.2 = (extChartAt torusModel (torusCoverE v)).symm (euclidToFin3 uv.2 - cv) :=
      (hevu.comp_tendsto continuousAt_fst.tendsto).and
        (hevv.comp_tendsto continuousAt_snd.tendsto)
    refine hevp.mono fun uv huv ↦ ?_
    simp only [Function.comp_apply, extChartAt_prod, PartialEquiv.prod_symm,
      PartialEquiv.prod_coe, trans, Eprod, ContinuousLinearEquiv.prodCongr_apply, Prod.fst_sub,
      Prod.snd_sub]
    rw [huv.1, huv.2]
  have hval : transInv (trans (u, v)) = (u, v) := by
    ext i <;> simp [trans, transInv]
  have htc : trans (u, v) = extChartAt (torusModel.prod torusModel)
      (torusCoverE u, torusCoverE v) (torusCoverE u, torusCoverE v) := by
    rw [extChartAt_prod, PartialEquiv.prod_coe]
    dsimp only
    rw [← hcu, ← hcv]
    rfl
  have hcomp2 :
      (w ∘ (extChartAt (torusModel.prod torusModel) (torusCoverE u, torusCoverE v)).symm) =ᶠ[𝓝
        (trans (u, v))]
      (fun uv : E3 × E3 ↦ w (torusCoverE uv.1, torusCoverE uv.2)) ∘ transInv := by
    have hcont : ContinuousAt transInv (trans (u, v)) := htransInv.continuousAt
    have hev' : ∀ᶠ uv in 𝓝 (transInv (trans (u, v))),
        w (torusCoverE uv.1, torusCoverE uv.2) =
          (w ∘ (extChartAt (torusModel.prod torusModel)
            (torusCoverE u, torusCoverE v)).symm) (trans uv) := by
      rw [hval]
      exact hcomp1
    refine (hcont.tendsto.eventually hev').mono fun y hy ↦ ?_
    have htr : trans (transInv y) = y := by ext i <;> simp [trans, transInv]
    simpa [Function.comp_apply, htr] using hy.symm
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff]
  constructor
  · intro h
    have h' : TauCeti.IsNondegenerateCriticalPoint
        (w ∘ (extChartAt (torusModel.prod torusModel)
          (torusCoverE u, torusCoverE v)).symm) (trans (u, v)) := by
      rwa [htc]
    exact (h'.comp htrans hinv).congr_of_eventuallyEq hcomp1.symm
  · intro h
    have h' : TauCeti.IsNondegenerateCriticalPoint
        (fun uv : E3 × E3 ↦ w (torusCoverE uv.1, torusCoverE uv.2)) (transInv (trans (u, v))) := by
      simpa [hval] using h
    have hres := (h'.comp htransInv hinvInv).congr_of_eventuallyEq hcomp2.symm
    rwa [← htc]

/-- The Euclidean lift `(u, v) ↦ w (torusCoverE u, torusCoverE v)` of a real-analytic function
`w` on `Torus3 × Torus3` is globally real-analytic on `E3 × E3`. -/
theorem contDiff_prod_torusCoverE_comp {w : Torus3 × Torus3 → ℝ}
    (hw : ContMDiff (torusModel.prod torusModel) 𝓘(ℝ) ω w) :
    ContDiff ℝ ω (fun uv : E3 × E3 ↦ w (torusCoverE uv.1, torusCoverE uv.2)) := by
  rw [← contMDiff_iff_contDiff]
  exact hw.comp
    (((contMDiff_torusCoverE ω).comp (ContinuousLinearMap.fst ℝ E3 E3).contMDiff).prodMk
      ((contMDiff_torusCoverE ω).comp (ContinuousLinearMap.snd ℝ E3 E3).contMDiff))

/-- The covering map `torusCoverE` is `1`-Lipschitz. -/
theorem dist_torusCoverE_le (x y : E3) : dist (torusCoverE x) (torusCoverE y) ≤ dist x y := by
  rw [dist_pi_le_iff (dist_nonneg)]
  intro i
  rw [torusCoverE_apply, torusCoverE_apply, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  have h1 : ‖((x i - y i : ℝ) : AddCircle (2 * Real.pi))‖ ≤ |x i - y i| := by
    have h := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi))
      (m := x i - y i)
    simpa [Real.norm_eq_abs] using h
  have h2 : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  simpa [dist_eq_norm] using h1.trans h2

theorem image_torusCoverE_ball_subset_ball (c : E3) (r : ℝ) :
    torusCoverE '' Metric.ball c r ⊆ Metric.ball (torusCoverE c) r := by
  rintro _ ⟨x, hx, rfl⟩
  exact (dist_torusCoverE_le x c).trans_lt hx

theorem ball_subset_image_torusCoverE_ball (c : E3) {r : ℝ} (hr : 0 < r) :
    Metric.ball (torusCoverE c) (min Real.pi (r / 2)) ⊆ torusCoverE '' Metric.ball c r := by
  intro q hq
  let u : E3 := euclidToFin3.symm fun i ↦
    (AddCircle.equivIoc (2 * Real.pi) (c i - Real.pi) (q i) : ℝ)
  have hu_mem : ∀ i : Fin 3, u i ∈ Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi) :=
    fun i ↦ (AddCircle.equivIoc (2 * Real.pi) (c i - Real.pi) (q i)).2
  have hu_abs : ∀ i : Fin 3, |u i - c i| ≤ Real.pi := fun i ↦ by
    have h := hu_mem i
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hq_cov : torusCoverE u = q := by
    ext i
    simp only [torusCoverE_apply, u, euclidToFin3_symm_apply]
    exact AddCircle.coe_equivIoc
  have hdist : ∀ i : Fin 3, |u i - c i| < min Real.pi (r / 2) := fun i ↦ by
    have heq : ‖((u i - c i : ℝ) : AddCircle (2 * Real.pi))‖ = |u i - c i| := by
      rw [AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne']
      simpa [abs_of_pos Real.two_pi_pos] using hu_abs i
    rw [← heq, QuotientAddGroup.mk_sub, ← dist_eq_norm, ← torusCoverE_apply, hq_cov]
    simpa only [torusCoverE_apply] using (dist_le_pi_dist q (torusCoverE c) i).trans_lt hq
  have hnorm : ‖u - c‖ < r := by
    have hsq : ‖u - c‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin 3, (u i - c i) ^ 2
          < ∑ _i : Fin 3, (r / 2) ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
            have hi := (hdist i).trans_le (min_le_right _ _)
            rw [← sq_abs (u i - c i)]
            exact sq_lt_sq' (by linarith [abs_nonneg (u i - c i)]) hi
        _ = 3 * (r / 2) ^ 2 := by simp
        _ < r ^ 2 := by nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hsq
  exact ⟨u, hnorm, hq_cov⟩

/-- On any Euclidean ball of radius at most `π`, `torusCoverE` is injective. -/
theorem torusCoverE_injOn_ball (c : E3) {r : ℝ} (hr : r ≤ Real.pi) :
    Set.InjOn torusCoverE (Metric.ball c r) := by
  intro x hx y hy hxy
  ext i
  have hx_mem : x i ∈ Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi) := by
    have hpi : |x i - c i| < r :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) i :
        |x i - c i| ≤ ‖x - c‖).trans_lt hx
    have h1 := abs_lt.mp (hpi.trans_le hr)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hy_mem : y i ∈ Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi) := by
    have hpi : |y i - c i| < r :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - c) i :
        |y i - c i| ≤ ‖y - c‖).trans_lt hy
    have h1 := abs_lt.mp (hpi.trans_le hr)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hcoe : ((x i : ℝ) : AddCircle (2 * Real.pi)) = (y i : AddCircle (2 * Real.pi)) := by
    simpa [torusCoverE_apply] using congrFun hxy i
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx_mem hy_mem).mp hcoe

/-- The covering map `torusCoverE` is an open map: it maps open sets in `E3` to open sets in
`Torus3`. -/
theorem isOpen_image_torusCoverE {U : Set E3} (hUo : IsOpen U) :
    IsOpen (torusCoverE '' U) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo u hu
  refine ⟨min Real.pi (ε / 2), lt_min Real.pi_pos (half_pos hε), ?_⟩
  exact (ball_subset_image_torusCoverE_ball u hε).trans (image_mono hball)

private def boxIoc (c : E3) : Set E3 :=
  {x : E3 | ∀ i : Fin 3, x i ∈ Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)}

private theorem ball_subset_boxIoc {c : E3} {r : ℝ} (hr : r ≤ Real.pi) :
    Metric.ball c r ⊆ boxIoc c := by
  intro x hx i
  have hpi : |x i - c i| < Real.pi :=
    ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) i :
      |x i - c i| ≤ ‖x - c‖).trans_lt hx).trans_le hr
  have h1 := abs_lt.mp hpi
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

private theorem measurableSet_boxIoc (c : E3) : MeasurableSet (boxIoc c) := by
  have heq : boxIoc c =
      ⋂ i : Fin 3, {x : E3 | x i ∈ Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)} := by
    ext x
    simp [boxIoc]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable

private def boxMeasurableEquiv (c : E3) : boxIoc c ≃ᵐ Torus3 where
  toFun x := torusCoverE x.1
  invFun q := ⟨euclidToFin3.symm fun i ↦
      (AddCircle.equivIoc (2 * Real.pi) (c i - Real.pi) (q i) : ℝ),
    fun i ↦ (AddCircle.equivIoc (2 * Real.pi) (c i - Real.pi) (q i)).2⟩
  left_inv x := by
    ext i
    simp only [euclidToFin3_symm_apply, torusCoverE_apply]
    exact AddCircle.equivIoc_coe_of_mem (x.2 i)
  right_inv q := by
    ext i
    simp only [torusCoverE_apply, euclidToFin3_symm_apply]
    exact AddCircle.coe_equivIoc
  measurable_toFun := (continuous_torusCoverE.comp continuous_subtype_val).measurable
  measurable_invFun := by
    refine Measurable.subtype_mk ?_
    refine euclidToFin3.symm.continuous.measurable.comp ?_
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc (2 * Real.pi) (c i - Real.pi)).measurable.comp
        (measurable_pi_apply i))

private theorem measurePreserving_boxMeasurableEquiv (c : E3) :
    MeasurePreserving (boxMeasurableEquiv c)
      ((volume : Measure E3).comap Subtype.val) (volume : Measure Torus3) := by
  refine ⟨(boxMeasurableEquiv c).measurable, ?_⟩
  let S : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun i ↦ Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hpre : euclidToFin3 ⁻¹' S = boxIoc c := by
    ext x
    simp [S, boxIoc]
  have heq : (boxMeasurableEquiv c : boxIoc c → Torus3) =
      torusCoverE ∘ Subtype.val := rfl
  have hmap1 : Measure.map (Subtype.val : boxIoc c → E3)
      ((volume : Measure E3).comap Subtype.val) = (volume : Measure E3).restrict (boxIoc c) :=
    map_comap_subtype_coe (measurableSet_boxIoc c) volume
  have hmp_lp :
      MeasurePreserving euclidToFin3 (volume : Measure E3) (volume : Measure (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hemb_lp : MeasurableEmbedding euclidToFin3 :=
    (Homeomorph.toMeasurableEquiv euclidToFin3.toHomeomorph).measurableEmbedding
  have hmp_res : MeasurePreserving euclidToFin3
      ((volume : Measure E3).restrict (boxIoc c))
      ((volume : Measure (Fin 3 → ℝ)).restrict S) := by
    rw [← hpre]
    exact hmp_lp.restrict_preimage_emb hemb_lp S
  have hmp_cov : MeasurePreserving torusCover
      ((volume : Measure (Fin 3 → ℝ)).restrict S) (volume : Measure Torus3) := by
    have hvol : (volume : Measure (Fin 3 → ℝ)).restrict S =
        Measure.pi fun i : Fin 3 ↦ (volume : Measure ℝ).restrict
          (Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)) := by
      rw [MeasureTheory.volume_pi]
      exact Measure.restrict_pi_pi (fun _ ↦ volume) _
    have hpi : MeasurePreserving (fun t : Fin 3 → ℝ ↦ fun i : Fin 3 ↦
          (t i : AddCircle (2 * Real.pi)))
        (Measure.pi fun i : Fin 3 ↦ (volume : Measure ℝ).restrict
          (Ioc (c i - Real.pi) (c i - Real.pi + 2 * Real.pi)))
        (Measure.pi fun _ : Fin 3 ↦ (volume : Measure (AddCircle (2 * Real.pi)))) :=
      MeasureTheory.measurePreserving_pi _ _ fun i ↦
        AddCircle.measurePreserving_mk (2 * Real.pi) (c i - Real.pi)
    rw [hvol]
    convert hpi using 1
    ext t i
    exact torusCover_apply t i
  rw [heq, ← Measure.map_map continuous_torusCoverE.measurable measurable_subtype_coe, hmap1,
    torusCoverE_def, ← Measure.map_map ((contMDiff_torusCover 0).continuous).measurable
      euclidToFin3.continuous.measurable, hmp_res.map_eq, hmp_cov.map_eq]

private theorem image_torusCoverE_eq_boxMeasurableEquiv {c : E3} {r : ℝ} (hr : r ≤ Real.pi)
    {U : Set E3} (hU : U ⊆ Metric.ball c r) :
    U ⊆ boxIoc c ∧ torusCoverE '' U = (boxMeasurableEquiv c) '' (Subtype.val ⁻¹' U) := by
  have hUB : U ⊆ boxIoc c := hU.trans (ball_subset_boxIoc hr)
  refine ⟨hUB, ?_⟩
  ext q
  simp only [mem_image, mem_preimage, Subtype.exists]
  constructor
  · rintro ⟨x, hxU, rfl⟩
    exact ⟨x, hUB hxU, hxU, rfl⟩
  · rintro ⟨x, -, hxU, rfl⟩
    exact ⟨x, hxU, rfl⟩

private theorem measurePreserving_boxIoc_subtype (c : E3) :
    MeasurableEmbedding (Subtype.val : boxIoc c → E3) ∧
      MeasurePreserving (Subtype.val : boxIoc c → E3)
        ((volume : Measure E3).comap Subtype.val) ((volume : Measure E3).restrict (boxIoc c)) :=
  ⟨MeasurableEmbedding.subtype_coe (measurableSet_boxIoc c),
    ⟨measurable_subtype_coe, map_comap_subtype_coe (measurableSet_boxIoc c) volume⟩⟩

/-- Images of measurable subsets of `Metric.ball c r` (`r ≤ π`) under `torusCoverE` are
measurable in `Torus3`. -/
theorem measurableSet_image_torusCoverE_of_subset_ball {c : E3} {r : ℝ} (hr : r ≤ Real.pi)
    {U : Set E3} (hUm : MeasurableSet U) (hU : U ⊆ Metric.ball c r) :
    MeasurableSet (torusCoverE '' U) := by
  rw [(image_torusCoverE_eq_boxMeasurableEquiv hr hU).2]
  exact (boxMeasurableEquiv c).measurableEmbedding.measurableSet_image.mpr
    (hUm.preimage measurable_subtype_coe)

/-- Integrability of `f : Torus3 → F` on `torusCoverE '' U` for `U ⊆ Metric.ball c r` (`r ≤ π`)
is equivalent to integrability of `f ∘ torusCoverE` on `U`. -/
theorem integrableOn_image_torusCoverE_iff {c : E3} {r : ℝ} (hr : r ≤ Real.pi)
    {U : Set E3} (hU : U ⊆ Metric.ball c r) {F : Type*} [NormedAddCommGroup F]
    (f : Torus3 → F) :
    IntegrableOn f (torusCoverE '' U) volume ↔ IntegrableOn (f ∘ torusCoverE) U volume := by
  obtain ⟨hUB, himg⟩ := image_torusCoverE_eq_boxMeasurableEquiv hr hU
  obtain ⟨hemb, hmp_sub⟩ := measurePreserving_boxIoc_subtype c
  have h1 := (measurePreserving_boxMeasurableEquiv c).integrableOn_comp_preimage
    (boxMeasurableEquiv c).measurableEmbedding (f := f) (s := torusCoverE '' U)
  have hpre : (boxMeasurableEquiv c) ⁻¹' (torusCoverE '' U) = Subtype.val ⁻¹' U := by
    rw [himg, Set.preimage_image_eq _ (boxMeasurableEquiv c).injective]
  have h2 := hmp_sub.integrableOn_comp_preimage hemb (f := f ∘ torusCoverE) (s := U)
  rw [← h1, hpre]
  change IntegrableOn ((f ∘ torusCoverE) ∘ Subtype.val) (Subtype.val ⁻¹' U) _ ↔ _
  rw [h2, IntegrableOn, Measure.restrict_restrict_of_subset hUB]
  rfl

/-- Change of variables for Bochner integrals on `torusCoverE '' U` with `U ⊆ Metric.ball c r`
and `r ≤ π`. -/
theorem setIntegral_image_torusCoverE {c : E3} {r : ℝ} (hr : r ≤ Real.pi)
    {U : Set E3} (hU : U ⊆ Metric.ball c r) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Torus3 → F) :
    ∫ q in torusCoverE '' U, f q ∂volume = ∫ x in U, f (torusCoverE x) ∂volume := by
  obtain ⟨hUB, himg⟩ := image_torusCoverE_eq_boxMeasurableEquiv hr hU
  obtain ⟨hemb, hmp_sub⟩ := measurePreserving_boxIoc_subtype c
  rw [himg, (measurePreserving_boxMeasurableEquiv c).setIntegral_image_emb
    (boxMeasurableEquiv c).measurableEmbedding f (Subtype.val ⁻¹' U)]
  calc ∫ x in Subtype.val ⁻¹' U, f (boxMeasurableEquiv c x)
        ∂((volume : Measure E3).comap Subtype.val)
      = ∫ x in Subtype.val ⁻¹' U, (f ∘ torusCoverE) x.1
          ∂((volume : Measure E3).comap Subtype.val) := rfl
    _ = ∫ x in U, (f ∘ torusCoverE) x ∂((volume : Measure E3).restrict (boxIoc c)) :=
        hmp_sub.setIntegral_preimage_emb hemb (f ∘ torusCoverE) U
    _ = ∫ x in U, f (torusCoverE x) ∂volume := by
        rw [Measure.restrict_restrict_of_subset hUB]
        rfl

/-- Change of variables for Lebesgue integrals on `torusCoverE '' U` with `U ⊆ Metric.ball c r`
and `r ≤ π`. -/
theorem setLIntegral_image_torusCoverE {c : E3} {r : ℝ} (hr : r ≤ Real.pi)
    {U : Set E3} (hU : U ⊆ Metric.ball c r) (f : Torus3 → ℝ≥0∞) :
    ∫⁻ q in torusCoverE '' U, f q ∂volume = ∫⁻ x in U, f (torusCoverE x) ∂volume := by
  obtain ⟨hUB, himg⟩ := image_torusCoverE_eq_boxMeasurableEquiv hr hU
  obtain ⟨hemb, hmp_sub⟩ := measurePreserving_boxIoc_subtype c
  rw [himg, ← (measurePreserving_boxMeasurableEquiv c).setLIntegral_comp_emb
    (boxMeasurableEquiv c).measurableEmbedding f (Subtype.val ⁻¹' U)]
  calc ∫⁻ x in Subtype.val ⁻¹' U, f (boxMeasurableEquiv c x)
        ∂((volume : Measure E3).comap Subtype.val)
      = ∫⁻ x in Subtype.val ⁻¹' U, (f ∘ torusCoverE) x.1
          ∂((volume : Measure E3).comap Subtype.val) := rfl
    _ = ∫⁻ x in U, (f ∘ torusCoverE) x ∂((volume : Measure E3).restrict (boxIoc c)) :=
        hmp_sub.setLIntegral_comp_preimage_emb hemb (f ∘ torusCoverE) U
    _ = ∫⁻ x in U, f (torusCoverE x) ∂volume := by
        rw [Measure.restrict_restrict_of_subset hUB]
        rfl

end Papers.arxiv_1412_0598

end
