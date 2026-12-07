module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanial Burch, Marta D'Elia, R. B.
   Lehoucq, "The exit-time problem for a Markov jump process", arXiv:1411.1817 (v1),
   https://arxiv.org/abs/1411.1817, DOI: https://doi.org/10.1140/epjst/e2014-02331-7. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalVectorCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Papers.arxiv_1411_1817.MasterEquation
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Vector Calculus and Nonlocal Convection-Diffusion Equations

Formalizes Sections 5 and 6 of Burch–D'Elia–Lehoucq (*The exit-time problem for a Markov jump
process*, `arXiv:1411.1817v1`, Eur. Phys. J. Spec. Top. 223, 3257–3271, 2014) under standard
Lean axioms.

## Source correspondence

* Section 5: Euclidean & symmetric-part identities (Eq. (8): `nonlocalDiv_euclidean_apply`,
  `nonlocalDivOn_euclidean_apply`, `nonlocalGrad_euclidean_apply`), mollified Dirac-delta limits
  (Eqs. (9a)–(9b)), divergence/adjoint/Green identities (Eqs. (10a)–(12)), zero-collar identities.
* Section 6: `effectiveKernel`, `nonlocalFlux`, `nonlocalConvDiffOp` (Eqs. (14a)–(14c)),
  factor-of-2 master-equation bridge, mass conservation, `effectiveBalanceIntegrand`, and TFAE.

## Formalization notes

* Section 5, Eq. (10b): one-sided vanishing fails to confine $\int_{\Omega^c} \mathcal{D}f$
  (`not_setIntegral_compl_nonlocalDiv_eq_interactionDomain_of_oneSided`).
* Section 6, Eq. (14b): omits factor of $2$ in the symmetric diffusivity term
  (`not_nonlocalConvDiffOp_eq_confinedMasterOp_paper_display`).
* Section 6, balance-law items 2 & 4: omits inner confinement, failing item 2
  (`not_balance_item2_of_balance_law`) while item 4 holds without antisymmetry
  (`balance_item4_holds_while_item1_fails`,
  `asymmetric_effectiveKernel_satisfies_balance_yet_oneSided_fails`).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_1817

open _root_.MeasureTheory Set
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Section 5: Nonlocal vector calculus and symmetric-part reduction -/

section NonlocalVectorCalculus
open PDE

/-- Pointwise evaluation of `nonlocalDiv` on `EuclideanSpace ℝ (Fin n)`. -/
theorem nonlocalDiv_euclidean_apply {n : ℕ}
    (α f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalDiv (volume : Measure (EuclideanSpace ℝ (Fin n))) α f x =
      ∫ y, ⟪f x y + f y x, α x y⟫_ℝ ∂volume := by rfl
/-- Pointwise evaluation of `nonlocalDivOn` on `EuclideanSpace ℝ (Fin n)`. -/
theorem nonlocalDivOn_euclidean_apply {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (α f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalDivOn (volume : Measure (EuclideanSpace ℝ (Fin n))) S α f x =
      ∫ y in S, ⟪f x y + f y x, α x y⟫_ℝ ∂volume := by rfl
/-- Pointwise evaluation of `nonlocalGrad` on `EuclideanSpace ℝ (Fin n)`. -/
theorem nonlocalGrad_euclidean_apply {n : ℕ}
    (α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    nonlocalGrad α u x y = -((u y - u x) • α x y) := by rfl

section
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- The nonlocal divergence annihilates the antisymmetric part of $f$. -/
theorem nonlocalDiv_antisymPart_eq_zero (μ : Measure X) (α f : X → X → H) (x : X) :
    nonlocalDiv μ α (fun a b ↦ (1 / 2 : ℝ) • (f a b - f b a)) x = 0 :=
  nonlocalDiv_eq_zero_of_antisym μ α (fun _ _ ↦ by rw [← smul_neg, neg_sub]) x
/-- The confined nonlocal divergence annihilates the antisymmetric part of $f$. -/
theorem nonlocalDivOn_antisymPart_eq_zero (μ : Measure X) (S : Set X) (α f : X → X → H)
    (x : X) : nonlocalDivOn μ S α (fun a b ↦ (1 / 2 : ℝ) • (f a b - f b a)) x = 0 :=
  nonlocalDiv_antisymPart_eq_zero (μ.restrict S) α f x
/-- The nonlocal divergence depends only on the symmetric part of $f$. -/
theorem nonlocalDiv_eq_symmPart (μ : Measure X) (α f : X → X → H) (x : X) :
    nonlocalDiv μ α f x = nonlocalDiv μ α (fun a b ↦ (1 / 2 : ℝ) • (f a b + f b a)) x :=
  nonlocalDiv_symmPart μ α f x
/-- The confined nonlocal divergence depends only on the symmetric part of $f$. -/
theorem nonlocalDivOn_eq_symmPart (μ : Measure X) (S : Set X) (α f : X → X → H) (x : X) :
    nonlocalDivOn μ S α f x = nonlocalDivOn μ S α (fun a b ↦ (1 / 2 : ℝ) • (f a b + f b a)) x :=
  nonlocalDivOn_symmPart μ S α f x
end
end NonlocalVectorCalculus

/-! ### Section 5: Mollified Dirac-delta calculus -/

section MollifierLimits
open PDE

/-- Mollified nonlocal interaction kernel $-\nabla \eta(y - x)$. -/
def mollifiedAntisymKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (η : E → ℝ) (x y : E) : E := -gradient η (y - x)

/-- Definitional expansion of `mollifiedAntisymKernel`. -/
theorem mollifiedAntisymKernel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (η : E → ℝ) :
    mollifiedAntisymKernel η = fun x y ↦ -gradient η (y - x) := by rfl

/-- Pointwise evaluation of `mollifiedAntisymKernel`. -/
@[simp, grind =]
theorem mollifiedAntisymKernel_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (η : E → ℝ) (x y : E) :
    mollifiedAntisymKernel η x y = -gradient η (y - x) := by rfl

private theorem gradient_neg_of_even {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {η : E → ℝ} (hη : Differentiable ℝ η) (heven : ∀ z, η (-z) = η z)
    (z : E) : gradient η (-z) = -gradient η z := by
  have hcomp : HasFDerivAt (fun w ↦ η (-w)) ((fderiv ℝ η (-z)).comp (-ContinuousLinearMap.id ℝ E))
      z := (hη (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  rw [show (fun w ↦ η (-w)) = η from funext heven] at hcomp
  have hf : fderiv ℝ η z = -fderiv ℝ η (-z) := by rw [hcomp.fderiv]; ext v; simp
  have hg : gradient η z = -gradient η (-z) := by
    apply (InnerProductSpace.toDual ℝ E).injective; simp only [toDual_gradient, map_neg, hf]
  rw [hg, neg_neg]

/-- Whenever $\eta$ is differentiable and even, `mollifiedAntisymKernel η` is antisymmetric. -/
theorem isAntisymKernel_mollifiedAntisymKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {η : E → ℝ} (hη : Differentiable ℝ η)
    (heven : ∀ z, η (-z) = η z) : IsAntisymKernel (mollifiedAntisymKernel η) := fun x y ↦ by
  simp only [mollifiedAntisymKernel_apply]
  rw [show x - y = -(y - x) by abel, gradient_neg_of_even hη heven (y - x), neg_neg]

/-- For differentiable $f : E \to E \to F$, $D_y(f(x, y) + f(y, x))|_{y=x} = D(f(x, x))$. -/
theorem fderiv_add_diag_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E → F} {x : E}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, x)) :
    fderiv ℝ (fun z ↦ f x z + f z x) x = fderiv ℝ (fun z ↦ f z z) x := by
  have h1 : HasFDerivAt (fun z ↦ f x z)
      ((fderiv ℝ (Function.uncurry f) (x, x)).comp (ContinuousLinearMap.inr ℝ E E)) x :=
    HasFDerivAt.comp (f := fun z : E ↦ (x, z)) x hf.hasFDerivAt
      ((hasFDerivAt_const x x).prodMk (hasFDerivAt_id x))
  have h2 : HasFDerivAt (fun z ↦ f z x)
      ((fderiv ℝ (Function.uncurry f) (x, x)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
    HasFDerivAt.comp (f := fun z : E ↦ (z, x)) x hf.hasFDerivAt
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const x x))
  have hdiag : HasFDerivAt (fun z ↦ f z z)
      ((fderiv ℝ (Function.uncurry f) (x, x)).comp
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) x :=
    HasFDerivAt.comp (f := fun z : E ↦ (z, z)) x hf.hasFDerivAt
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_id x))
  have hsum : HasFDerivAt (fun z ↦ f x z + f z x)
      ((fderiv ℝ (Function.uncurry f) (x, x)).comp (ContinuousLinearMap.inr ℝ E E) +
        (fderiv ℝ (Function.uncurry f) (x, x)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
    h1.add h2
  rw [hsum.fderiv, hdiag.fderiv]; ext v
  change (fderiv ℝ (Function.uncurry f) (x, x)) (0, v) +
      (fderiv ℝ (Function.uncurry f) (x, x)) (v, 0) =
    (fderiv ℝ (Function.uncurry f) (x, x)) (v, v)
  rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]

private lemma trace_fderiv_add_diag_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E → E} {x : E}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, x)) :
    LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ f x z + f z x) x : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ f z z) x : E →ₗ[ℝ] E) := by
  rw [fderiv_add_diag_eq hf]

private lemma gradient_sub_const_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {η : E → ℝ} (hη : Differentiable ℝ η) (x y : E) :
    gradient (fun z ↦ η (z - x)) y = gradient η (y - x) := by
  have hsub : HasFDerivAt (fun z : E ↦ z - x) (ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_id y).sub (hasFDerivAt_const x y)).congr_fderiv (sub_zero _)
  have hd : HasFDerivAt (fun z ↦ η (z - x)) (fderiv ℝ η (y - x)) y :=
    ((hη (y - x)).hasFDerivAt.comp (f := fun z : E ↦ z - x) y hsub).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  apply (InnerProductSpace.toDual ℝ E).injective; simp only [toDual_gradient, hd.fderiv]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integration-by-parts identity for the nonlocal divergence with $-\nabla \eta(y - x)$. -/
theorem nonlocalDiv_mollifiedAntisymKernel_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {f : E → E → E}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : E) :
    nonlocalDiv μ (mollifiedAntisymKernel η) f x =
      ∫ y, η (y - x) *
        LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ f x z + f z x) y : E →ₗ[ℝ] E) ∂μ := by
  let φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
    ⟨fun y ↦ η (y - x), hη.comp (contDiff_id.sub contDiff_const),
      hηc.comp_homeomorph (Homeomorph.subRight x), subset_univ _⟩
  let g : E → E := fun z ↦ f x z + f z x
  have hg_c1 : ContDiff ℝ 1 g :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).add (hf.comp (contDiff_id.prodMk contDiff_const))
  have hloc : LocallyIntegrableOn (fderiv ℝ g) (⊤ : TopologicalSpace.Opens E) μ :=
    ((hg_c1.continuous_fderiv one_ne_zero).locallyIntegrable (μ := μ)).locallyIntegrableOn _
  have hibp := (TauCeti.hasWeakFDerivOn_of_differentiableOn hloc fun y _ ↦
    (hg_c1.differentiable one_ne_zero) y).integral_inner_gradient_eq_neg_integral_smul_trace φ
  have hgrad : ∀ y, gradient (φ : E → ℝ) y = gradient η (y - x) := fun y ↦
    gradient_sub_const_shift (hη.differentiable (by simp)) x y
  have hcongr : (fun y ↦ ⟪g y, mollifiedAntisymKernel η x y⟫_ℝ) =
      fun y ↦ -⟪gradient (φ : E → ℝ) y, g y⟫_ℝ := by
    ext y; rw [mollifiedAntisymKernel_apply, hgrad y, inner_neg_right, real_inner_comm]
  rw [nonlocalDiv_apply, hcongr, integral_neg, hibp, neg_neg]; rfl

/-- Volume-measure specialization of `nonlocalDiv_mollifiedAntisymKernel_eq`. -/
theorem nonlocalDiv_mollifiedAntisymKernel_volume_eq
    [(volume : Measure E).IsAddHaarMeasure] {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {f : E → E → E} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (x : E) : nonlocalDiv (volume : Measure E) (mollifiedAntisymKernel η) f x =
      ∫ y, η (y - x) *
        LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ f x z + f z x) y : E →ₗ[ℝ] E) ∂volume :=
  nonlocalDiv_mollifiedAntisymKernel_eq volume hη hηc hf x

/-- Integration-by-parts identity for the integrated nonlocal gradient with $-\nabla \eta(y - x)$.
-/
theorem integral_nonlocalGrad_mollifiedAntisymKernel_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (x : E) :
    ∫ y, nonlocalGrad (mollifiedAntisymKernel η) u x y ∂μ =
      -∫ y, η (y - x) • gradient u y ∂μ := by
  let φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
    ⟨fun y ↦ η (y - x), hη.comp (contDiff_id.sub contDiff_const),
      hηc.comp_homeomorph (Homeomorph.subRight x), subset_univ _⟩
  let v : E → ℝ := fun z ↦ u z - u x
  have hweak : TauCeti.HasWeakFDerivOn μ (⊤ : TopologicalSpace.Opens E) v
      (fun y ↦ innerSL ℝ (∇ v y)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hu.sub contDiff_const).contDiffOn
  have hηd := hη.differentiable (by simp); have hφd := φ.contDiff.differentiable (by simp)
  have hgrad_φ : ∀ y, gradient (φ : E → ℝ) y = gradient η (y - x) := fun y ↦
    gradient_sub_const_shift hηd x y
  have hgrad_v : ∀ y, gradient v y = gradient u y := fun y ↦ by
    have hd : HasFDerivAt v (fderiv ℝ u y) y :=
      (((hu.differentiable one_ne_zero) y).hasFDerivAt.sub
        (hasFDerivAt_const (u x) y)).congr_fderiv (sub_zero _)
    apply (InnerProductSpace.toDual ℝ E).injective; simp only [toDual_gradient, hd.fderiv]
  have hint_lhs : Integrable (fun y ↦ nonlocalGrad (mollifiedAntisymKernel η) u x y) μ := by
    have hcont : Continuous (fun y ↦ nonlocalGrad (mollifiedAntisymKernel η) u x y) := by
      have h2 : Continuous (fun y ↦ gradient η (y - x)) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hη.continuous_fderiv (by simp)).comp (continuous_id.sub continuous_const))
      rw [show (fun y ↦ nonlocalGrad (mollifiedAntisymKernel η) u x y) =
        fun y ↦ (u y - u x) • gradient η (y - x) by
          ext y; simp [nonlocalGrad_apply, mollifiedAntisymKernel_apply]]
      exact (hu.continuous.sub continuous_const).smul h2
    refine hcont.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun y hy ↦ ?_)
    by_contra hnot; have hg0 : gradient η (y - x) = 0 := by
      rw [← hgrad_φ y]; simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
    exact hy (by simp [nonlocalGrad_apply, mollifiedAntisymKernel_apply, hg0])
  have hint_rhs : Integrable (fun y ↦ η (y - x) • gradient u y) μ := by
    have hcont : Continuous (fun y ↦ η (y - x) • gradient u y) :=
      (hη.continuous.comp (continuous_id.sub continuous_const)).smul
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu.continuous_fderiv one_ne_zero))
    refine hcont.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun y hy ↦ ?_)
    by_contra hnot
    have h0 : η (y - x) = 0 := image_eq_zero_of_notMem_tsupport (f := (φ : E → ℝ)) hnot
    exact hy (by dsimp only; rw [h0, zero_smul])
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [real_inner_comm, ← innerSL_apply_apply ℝ, ((innerSL ℝ w).integral_comp_comm hint_lhs).symm,
    inner_neg_left, real_inner_comm, ← innerSL_apply_apply ℝ,
    ((innerSL ℝ w).integral_comp_comm hint_rhs).symm]
  have hibp := (hweak.hasWeakLineDerivOn w).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hL : (fun y ↦ innerSL ℝ w (nonlocalGrad (mollifiedAntisymKernel η) u x y)) =
      fun y ↦ lineDeriv ℝ (φ : E → ℝ) y w • v y := by
    ext y; have hinner : ⟪w, gradient η (y - x)⟫_ℝ = fderiv ℝ (φ : E → ℝ) y w := by
      rw [real_inner_comm, ← hgrad_φ y,
        ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E), toDual_gradient]
    simp only [innerSL_apply_apply, nonlocalGrad_apply, mollifiedAntisymKernel_apply, smul_neg,
      neg_neg, inner_smul_right, hinner, (hφd y).lineDeriv_eq_fderiv, smul_eq_mul, v, mul_comm]
  have hR : (fun y ↦ innerSL ℝ w (η (y - x) • gradient u y)) =
      fun y ↦ (φ : E → ℝ) y • innerSL ℝ (∇ v y) w := by
    ext y; simp only [innerSL_apply_apply, inner_smul_right, hgrad_v y, real_inner_comm w,
      smul_eq_mul]; rfl
  rw [hL, hR, hibp]

/-- Volume-measure specialization of `integral_nonlocalGrad_mollifiedAntisymKernel_eq`. -/
theorem integral_nonlocalGrad_mollifiedAntisymKernel_volume_eq
    [(volume : Measure E).IsAddHaarMeasure] {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E) :
    ∫ y, nonlocalGrad (mollifiedAntisymKernel η) u x y ∂volume =
      -∫ y, η (y - x) • gradient u y ∂volume :=
  integral_nonlocalGrad_mollifiedAntisymKernel_eq volume hη hηc hu x

private lemma tendsto_integral_mollifier_at_point {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (μ : Measure E) [μ.IsAddHaarMeasure] {η : ℕ → E → ℝ}
    {r : ℕ → ℝ} (hη_cont : ∀ k, Continuous (η k)) (hη_nn : ∀ k z, 0 ≤ η k z)
    (hη_int : ∀ k, ∫ z, η k z ∂μ = 1) (hη_supp : ∀ k, tsupport (η k) ⊆ Metric.closedBall 0 (r k))
    (hr : Filter.Tendsto r Filter.atTop (𝓝 0)) {g : E → F} (hg : Continuous g) (x : E) :
    Filter.Tendsto (fun k ↦ ∫ y, η k (y - x) • g y ∂μ) Filter.atTop (𝓝 (g x)) := by
  have hint_shift : ∀ k, ∫ y, η k (y - x) • g y ∂μ = ∫ t, η k t • g (t + x) ∂μ := fun k ↦ by
    simpa [sub_add_cancel] using (integral_add_right_eq_self (fun y ↦ η k (y - x) • g y) x).symm
  simp_rw [hint_shift]; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr δ hδ; refine ⟨N, fun k hk ↦ ?_⟩
  have hrk : r k < δ := by
    have hlt := hN k hk; rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans_lt hlt
  have hk_comp : HasCompactSupport (η k) :=
    .of_support_subset_isCompact (isCompact_closedBall 0 (r k))
      ((subset_tsupport _).trans (hη_supp k))
  have hcomp_s : ∀ (h : E → F), HasCompactSupport (fun t ↦ η k t • h t) := fun h ↦
    .of_support_subset_isCompact hk_comp.isCompact fun t ht ↦
      subset_tsupport _ fun h0 ↦ ht (by simp [h0])
  have hint_g : Integrable (fun t ↦ η k t • g (t + x)) μ :=
    ((hη_cont k).smul
      (hg.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (hcomp_s _)
  have hint_c : Integrable (fun t ↦ η k t • g x) μ :=
    ((hη_cont k).smul continuous_const).integrable_of_hasCompactSupport (hcomp_s (fun _ ↦ g x))
  have hint_n : Integrable (fun t ↦ η k t) μ :=
    (hη_cont k).integrable_of_hasCompactSupport hk_comp
  have hdiff : (∫ t, η k t • g (t + x) ∂μ) - g x = ∫ t, η k t • (g (t + x) - g x) ∂μ := by
    have hconst : ∫ t, η k t • g x ∂μ = g x := by rw [integral_smul_const, hη_int k, one_smul]
    conv_lhs => rw [← hconst]
    rw [← integral_sub hint_g hint_c]; congr 1 with t; rw [smul_sub]
  rw [dist_eq_norm, hdiff]
  have hle : ∀ t, ‖η k t • (g (t + x) - g x)‖ ≤ η k t * (ε / 2) := fun t ↦ by
    by_cases ht : t ∈ Function.support (η k)
    · have hdist : dist (t + x) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_right]
        exact (mem_closedBall_zero_iff.mp (hη_supp k (subset_tsupport _ ht))).trans_lt hrk
      rw [norm_smul, Real.norm_of_nonneg (hη_nn k t)]
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (by simpa [dist_eq_norm] using hgδ hdist)) (hη_nn k t)
    · rw [Function.notMem_support.mp ht, zero_smul, norm_zero, zero_mul]
  have hnorm_le := norm_integral_le_of_norm_le (hint_n.mul_const (ε / 2)) (.of_forall hle)
  linarith [hnorm_le.trans_eq (by rw [integral_mul_const, hη_int k, one_mul] :
    ∫ t, η k t * (ε / 2) ∂μ = ε / 2)]

/-- Shrinking-radius Dirac-sequence limit for the nonlocal divergence. -/
theorem tendsto_nonlocalDiv_mollifiedAntisymKernel (μ : Measure E) [μ.IsAddHaarMeasure]
    {η : ℕ → E → ℝ} {r : ℕ → ℝ} (hη : ∀ k, ContDiff ℝ ∞ (η k)) (hηc : ∀ k, HasCompactSupport (η k))
    (hη_nn : ∀ k z, 0 ≤ η k z) (hη_int : ∀ k, ∫ z, η k z ∂μ = 1)
    (hη_supp : ∀ k, tsupport (η k) ⊆ Metric.closedBall 0 (r k))
    (hr : Filter.Tendsto r Filter.atTop (𝓝 0)) {f : E → E → E}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : E) :
    Filter.Tendsto (fun k ↦ nonlocalDiv μ (mollifiedAntisymKernel (η k)) f x)
      Filter.atTop (𝓝 (LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ f z z) x : E →ₗ[ℝ] E))) := by
  let g : E → ℝ := fun y ↦ LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ f x z + f z x) y : E →ₗ[ℝ] E)
  have hg_c1 : ContDiff ℝ 1 (fun z ↦ f x z + f z x) :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).add (hf.comp (contDiff_id.prodMk contDiff_const))
  have hg_cont : Continuous g := by
    rw [show g = fun y ↦ TauCeti.traceCLM ℝ E (fderiv ℝ (fun z ↦ f x z + f z x) y) from
      funext fun y ↦ (TauCeti.traceCLM_apply _).symm]
    exact (TauCeti.traceCLM ℝ E).continuous.comp (hg_c1.continuous_fderiv one_ne_zero)
  rw [show (fun k ↦ nonlocalDiv μ (mollifiedAntisymKernel (η k)) f x) =
    fun k ↦ ∫ y, η k (y - x) • g y ∂μ from
      funext fun k ↦ nonlocalDiv_mollifiedAntisymKernel_eq μ (hη k) (hηc k) hf x,
    ← trace_fderiv_add_diag_eq ((hf.differentiable one_ne_zero) (x, x))]
  exact tendsto_integral_mollifier_at_point μ (fun k ↦ (hη k).continuous) hη_nn hη_int hη_supp hr
    hg_cont x

/-- Shrinking-radius Dirac-sequence limit for the integrated nonlocal gradient. -/
theorem tendsto_integral_nonlocalGrad_mollifiedAntisymKernel (μ : Measure E) [μ.IsAddHaarMeasure]
    {η : ℕ → E → ℝ} {r : ℕ → ℝ} (hη : ∀ k, ContDiff ℝ ∞ (η k)) (hηc : ∀ k, HasCompactSupport (η k))
    (hη_nn : ∀ k z, 0 ≤ η k z) (hη_int : ∀ k, ∫ z, η k z ∂μ = 1)
    (hη_supp : ∀ k, tsupport (η k) ⊆ Metric.closedBall 0 (r k))
    (hr : Filter.Tendsto r Filter.atTop (𝓝 0)) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E) :
    Filter.Tendsto (fun k ↦ ∫ y, nonlocalGrad (mollifiedAntisymKernel (η k)) u x y ∂μ)
      Filter.atTop (𝓝 (-gradient u x)) := by
  have hg_cont : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)
  rw [show (fun k ↦ ∫ y, nonlocalGrad (mollifiedAntisymKernel (η k)) u x y ∂μ) =
    fun k ↦ -∫ y, η k (y - x) • gradient u y ∂μ from
      funext fun k ↦ integral_nonlocalGrad_mollifiedAntisymKernel_eq μ (hη k) (hηc k) hu x]
  exact (tendsto_integral_mollifier_at_point μ (fun k ↦ (hη k).continuous) hη_nn hη_int hη_supp
    hr hg_cont x).neg

/-- Concrete `ContDiffBump` specialization of `tendsto_nonlocalDiv_mollifiedAntisymKernel`. -/
theorem tendsto_nonlocalDiv_mollifiedAntisymKernel_contDiffBump (μ : Measure E)
    [μ.IsAddHaarMeasure] (φ : ℕ → ContDiffBump (0 : E))
    (hr : Filter.Tendsto (fun k ↦ (φ k).rOut) Filter.atTop (𝓝 0)) {f : E → E → E}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : E) :
    Filter.Tendsto (fun k ↦ nonlocalDiv μ (mollifiedAntisymKernel ((φ k).normed μ)) f x)
      Filter.atTop (𝓝 (LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ f z z) x : E →ₗ[ℝ] E))) :=
  tendsto_nonlocalDiv_mollifiedAntisymKernel μ (fun k ↦ (φ k).contDiff_normed)
    (fun k ↦ (φ k).hasCompactSupport_normed) (fun k z ↦ (φ k).nonneg_normed z)
    (fun k ↦ (φ k).integral_normed) (fun k ↦ by rw [(φ k).tsupport_normed_eq]) hr hf x

/-- Concrete `ContDiffBump` specialization of
`tendsto_integral_nonlocalGrad_mollifiedAntisymKernel`. -/
theorem tendsto_integral_nonlocalGrad_mollifiedAntisymKernel_contDiffBump (μ : Measure E)
    [μ.IsAddHaarMeasure] (φ : ℕ → ContDiffBump (0 : E))
    (hr : Filter.Tendsto (fun k ↦ (φ k).rOut) Filter.atTop (𝓝 0)) {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (x : E) :
    Filter.Tendsto (fun k ↦ ∫ y, nonlocalGrad (mollifiedAntisymKernel ((φ k).normed μ)) u x y ∂μ)
      Filter.atTop (𝓝 (-gradient u x)) :=
  tendsto_integral_nonlocalGrad_mollifiedAntisymKernel μ (fun k ↦ (φ k).contDiff_normed)
    (fun k ↦ (φ k).hasCompactSupport_normed) (fun k z ↦ (φ k).nonneg_normed z)
    (fun k ↦ (φ k).integral_normed) (fun k ↦ by rw [(φ k).tsupport_normed_eq]) hr hu x

end
end MollifierLimits

/-! ### Section 5: Divergence, adjoint, Green, and zero-collar identities -/

section DivergenceAdjointGreen
open PDE

/-- Complement of $\Omega$ inside $\Omega \cup \Omega_{\mathcal{I}}$ is $\Omega_{\mathcal{I}}$. -/
theorem union_interactionDomain_sdiff_self {E : Type*} [PseudoMetricSpace E]
    (Ω : Set E) (lam : ℝ) : (Ω ∪ interactionDomain Ω lam) \ Ω = interactionDomain Ω lam := by
  rw [union_sdiff_left]; exact (disjoint_interactionDomain Ω lam).symm.sdiff_eq_left

/-- Complementary nonlocal divergence theorem. -/
theorem setIntegral_nonlocalDiv_eq_neg_compl {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} [SFinite μ]
    {α f : X → X → H} (hα : IsAntisymKernel α) {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hint : Integrable (fun z : X × X ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ) (μ.prod μ)) :
    ∫ x in Ω, nonlocalDiv μ α f x ∂μ = -∫ x in Ωᶜ, nonlocalDiv μ α f x ∂μ :=
  hα.setIntegral_nonlocalDiv_eq_neg_compl hΩ hint

section
variable {E H : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Repaired complement-to-collar divergence reduction under two-sided vanishing outside
$\Omega \cup \Omega_{\mathcal{I}}$. -/
theorem setIntegral_compl_nonlocalDiv_eq_interactionDomain [OpensMeasurableSpace E]
    {μ : Measure E} {α f : E → E → H} (Ω : Set E) {lam : ℝ} (hlam : 0 < lam)
    (hsupp : ∀ x y, (x ∉ Ω ∪ interactionDomain Ω lam ∨ y ∉ Ω ∪ interactionDomain Ω lam) →
      α x y = 0) :
    ∫ x in Ωᶜ, nonlocalDiv μ α f x ∂μ =
      ∫ x in interactionDomain Ω lam, nonlocalDiv μ α f x ∂μ := by
  rw [IsAntisymKernel.setIntegral_compl_nonlocalDiv_eq_diff Ω
    (measurableSet_union_interactionDomain_of_pos Ω hlam) hsupp, union_interactionDomain_sdiff_self]

/-- Subdomain nonlocal divergence theorem on $\Omega$ and $\Omega_{\mathcal{I}}$ under two-sided
vanishing outside $\Omega \cup \Omega_{\mathcal{I}}$. -/
theorem setIntegral_nonlocalDiv_eq_neg_interactionDomain [OpensMeasurableSpace E] {μ : Measure E}
    [SFinite μ] {α f : E → E → H} (hα : IsAntisymKernel α) {Ω : Set E} (hΩ : MeasurableSet Ω)
    {lam : ℝ} (hlam : 0 < lam)
    (hsupp : ∀ x y, (x ∉ Ω ∪ interactionDomain Ω lam ∨ y ∉ Ω ∪ interactionDomain Ω lam) →
      α x y = 0)
    (hint : Integrable (fun z : E × E ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ) (μ.prod μ)) :
    ∫ x in Ω, nonlocalDiv μ α f x ∂μ =
      -∫ x in interactionDomain Ω lam, nonlocalDiv μ α f x ∂μ := by
  rw [hα.setIntegral_nonlocalDiv_eq_neg_compl hΩ hint,
    setIntegral_compl_nonlocalDiv_eq_interactionDomain Ω hlam hsupp]

/-- Sharper complement-to-collar reduction under antisymmetry and no boundary crossing. -/
theorem setIntegral_compl_nonlocalDiv_eq_interactionDomain_of_noCrossing [OpensMeasurableSpace E]
    {μ : Measure E} [SFinite μ] {α f : E → E → H} (hα : IsAntisymKernel α) {Ω : Set E}
    {lam : ℝ} (hlam : 0 < lam)
    (hcross : ∀ x ∈ Ω ∪ interactionDomain Ω lam, ∀ y ∉ Ω ∪ interactionDomain Ω lam, α x y = 0)
    (hint : Integrable (fun z : E × E ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ) (μ.prod μ)) :
    ∫ x in Ωᶜ, nonlocalDiv μ α f x ∂μ =
      ∫ x in interactionDomain Ω lam, nonlocalDiv μ α f x ∂μ := by
  let S : Set E := Ω ∪ interactionDomain Ω lam
  have hS : MeasurableSet S := measurableSet_union_interactionDomain_of_pos Ω hlam
  have hcompl_eq : Ωᶜ = interactionDomain Ω lam ∪ Sᶜ := by
    ext x; simp only [mem_compl_iff, mem_union, S]
    refine ⟨fun hx ↦ ?_, fun h hxΩ ↦
      h.elim (fun hxI ↦ (mem_interactionDomain_iff.mp hxI).2 hxΩ) (fun hxS ↦ hxS (Or.inl hxΩ))⟩
    by_cases hxS : x ∈ Ω ∪ interactionDomain Ω lam
    · exact hxS.elim (fun hxΩ ↦ (hx hxΩ).elim) Or.inl
    · exact Or.inr hxS
  have hint_div : Integrable (nonlocalDiv μ α f) μ := hint.integral_prod_left
  rw [hcompl_eq, setIntegral_union (disjoint_left.mpr fun _ hxI (hxSc : _ ∉ S) ↦
    hxSc (Or.inr hxI)) hS.compl hint_div.integrableOn hint_div.integrableOn]
  have hSc_zero : ∫ x in Sᶜ, nonlocalDiv μ α f x ∂μ = 0 := by
    have hcongr : EqOn (nonlocalDiv μ α f) (nonlocalDiv (μ.restrict Sᶜ) α f) Sᶜ := fun x hx ↦ by
      rw [nonlocalDiv_apply, nonlocalDiv_apply]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
      rw [mem_compl_iff, not_not] at hy
      rw [show α x y = 0 by rw [hα x y, hcross y hy x hx, neg_zero], inner_zero_right]
    rw [setIntegral_congr_fun hS.compl hcongr]
    exact hα.integral_nonlocalDiv_eq_zero (μ := μ.restrict Sᶜ)
      (by rw [Measure.prod_restrict]; exact hint.restrict)
  rw [hSc_zero, add_zero]

/-- Confined nonlocal divergence theorem on $S = \Omega \cup \Omega_{\mathcal{I}}$. -/
theorem setIntegral_nonlocalDivOn_union_interactionDomain_eq_zero {μ : Measure E} [SFinite μ]
    (Ω : Set E) (lam : ℝ) {α f : E → E → H} (hα : IsAntisymKernel α)
    (hint : Integrable (fun z : E × E ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ interactionDomain Ω lam)).prod
        (μ.restrict (Ω ∪ interactionDomain Ω lam)))) :
    ∫ x in Ω ∪ interactionDomain Ω lam,
      nonlocalDivOn μ (Ω ∪ interactionDomain Ω lam) α f x ∂μ = 0 :=
  hα.setIntegral_nonlocalDivOn_eq_zero (Ω ∪ interactionDomain Ω lam) hint

/-- Confined nonlocal divergence splitting between $\Omega$ and $\Omega_{\mathcal{I}}$. -/
theorem setIntegral_nonlocalDivOn_eq_neg_interactionDomain {μ : Measure E} [SFinite μ] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (lam : ℝ) {α f : E → E → H} (hα : IsAntisymKernel α)
    (hint : Integrable (fun z : E × E ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ interactionDomain Ω lam)).prod
        (μ.restrict (Ω ∪ interactionDomain Ω lam)))) :
    ∫ x in Ω, nonlocalDivOn μ (Ω ∪ interactionDomain Ω lam) α f x ∂μ =
      -∫ x in interactionDomain Ω lam,
        nonlocalDivOn μ (Ω ∪ interactionDomain Ω lam) α f x ∂μ := by
  have h := hα.setIntegral_nonlocalDivOn_eq_neg_diff hΩ subset_union_left hint
  rwa [union_interactionDomain_sdiff_self] at h

/-- Adjoint identity on $S = \Omega \cup \Omega_{\mathcal{I}}$. -/
theorem setIntegral_mul_nonlocalDivOn_union_interactionDomain_eq {μ : Measure E} [SFinite μ]
    (Ω : Set E) (lam : ℝ) {α f : E → E → H} {v : E → ℝ} (hα : IsAntisymKernel α)
    (hF : Integrable (fun z : E × E ↦ v z.1 * ⟪f z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ interactionDomain Ω lam)).prod
        (μ.restrict (Ω ∪ interactionDomain Ω lam))))
    (hG : Integrable (fun z : E × E ↦ v z.1 * ⟪f z.2 z.1, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ interactionDomain Ω lam)).prod
        (μ.restrict (Ω ∪ interactionDomain Ω lam)))) :
    ∫ x in Ω ∪ interactionDomain Ω lam,
        v x * nonlocalDivOn μ (Ω ∪ interactionDomain Ω lam) α f x ∂μ =
      ∫ x in Ω ∪ interactionDomain Ω lam,
        ∫ y in Ω ∪ interactionDomain Ω lam, ⟪nonlocalGrad α v x y, f x y⟫_ℝ ∂μ ∂μ :=
  hα.setIntegral_mul_nonlocalDivOn_eq hF hG

/-- Nonlocal Green identity on $\Omega$ and $S = \Omega \cup \Omega_{\mathcal{I}}$. -/
theorem setIntegral_mul_nonlocalDivOn_nonlocalGrad_union_interactionDomain_eq {μ : Measure E}
    [SFinite μ] {Ω : Set E} (hΩ : MeasurableSet Ω) (lam : ℝ) {α : E → E → H} {u v : E → ℝ}
    (hα : IsAntisymKernel α)
    (hu : Integrable (fun z : E × E ↦ v z.1 * ⟪nonlocalGrad α u z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ interactionDomain Ω lam)).prod
        (μ.restrict (Ω ∪ interactionDomain Ω lam)))) :
    ∫ x in Ω, v x * nonlocalDivOn μ (Ω ∪ interactionDomain Ω lam) α (nonlocalGrad α u) x ∂μ =
      (∫ x in Ω ∪ interactionDomain Ω lam,
        ∫ y in Ω ∪ interactionDomain Ω lam,
          ⟪nonlocalGrad α v x y, nonlocalGrad α u x y⟫_ℝ ∂μ ∂μ) -
      ∫ x in interactionDomain Ω lam,
        v x * nonlocalDivOn μ (Ω ∪ interactionDomain Ω lam) α (nonlocalGrad α u) x ∂μ := by
  have h := hα.setIntegral_mul_nonlocalDivOn_nonlocalGrad_eq hΩ subset_union_left hu
  rwa [union_interactionDomain_sdiff_self] at h

/-- Zero-collar identity when `Function.support v ⊆ Ω`. -/
theorem setIntegral_interactionDomain_mul_nonlocalDivOn_nonlocalGrad_eq_zero (μ : Measure E)
    {Ω : Set E} (lam : ℝ) (α : E → E → H) (u v : E → ℝ) (hv : Function.support v ⊆ Ω) :
    ∫ x in interactionDomain Ω lam,
      v x * nonlocalDivOn μ (Ω ∪ interactionDomain Ω lam) α (nonlocalGrad α u) x ∂μ = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [Function.notMem_support.mp fun hsupp ↦ (mem_interactionDomain_iff.mp hx).2 (hv hsupp),
    zero_mul]

/-- Zero-collar identity when `tsupport v ⊆ Ω`. -/
theorem setIntegral_interactionDomain_mul_nonlocalDivOn_nonlocalGrad_eq_zero_of_tsupport
    (μ : Measure E) {Ω : Set E} (lam : ℝ) (α : E → E → H) (u v : E → ℝ) (hv : tsupport v ⊆ Ω) :
    ∫ x in interactionDomain Ω lam,
      v x * nonlocalDivOn μ (Ω ∪ interactionDomain Ω lam) α (nonlocalGrad α u) x ∂μ = 0 :=
  setIntegral_interactionDomain_mul_nonlocalDivOn_nonlocalGrad_eq_zero μ lam α u v
    ((subset_tsupport v).trans hv)

/-- Simplified nonlocal Green identity when `tsupport v ⊆ Ω`. -/
theorem setIntegral_mul_nonlocalDivOn_nonlocalGrad_eq_zero_collar {μ : Measure E} [SFinite μ]
    {Ω : Set E} (hΩ : MeasurableSet Ω) (lam : ℝ) {α : E → E → H} {u v : E → ℝ}
    (hα : IsAntisymKernel α) (hv : tsupport v ⊆ Ω)
    (hu : Integrable (fun z : E × E ↦ v z.1 * ⟪nonlocalGrad α u z.1 z.2, α z.1 z.2⟫_ℝ)
      ((μ.restrict (Ω ∪ interactionDomain Ω lam)).prod
        (μ.restrict (Ω ∪ interactionDomain Ω lam)))) :
    ∫ x in Ω, v x * nonlocalDivOn μ (Ω ∪ interactionDomain Ω lam) α (nonlocalGrad α u) x ∂μ =
      ∫ x in Ω ∪ interactionDomain Ω lam,
        ∫ y in Ω ∪ interactionDomain Ω lam,
          ⟪nonlocalGrad α v x y, nonlocalGrad α u x y⟫_ℝ ∂μ ∂μ := by
  rw [setIntegral_mul_nonlocalDivOn_nonlocalGrad_union_interactionDomain_eq hΩ lam hα hu,
    setIntegral_interactionDomain_mul_nonlocalDivOn_nonlocalGrad_eq_zero_of_tsupport μ lam α u v hv,
    sub_zero]
end

/-! ### Formalization note 1: One-sided vanishing fails to confine complementary divergence -/

private def hatKernel (x y : ℝ) : ℝ := max 0 (1 - |x - y|) * (y - x)
private lemma hatKernel_antisym : PDE.IsAntisymKernel hatKernel := fun _ _ ↦ by
  dsimp only [hatKernel]; rw [abs_sub_comm]; ring
private lemma hatKernel_finiteRange : IsFiniteRangeKernel hatKernel 1 :=
  isFiniteRangeKernel_iff.mpr ⟨one_pos, fun x y hd ↦ by
    rw [Real.dist_eq] at hd; simp [hatKernel, max_eq_left (by linarith : 1 - |x - y| ≤ 0)]⟩
private lemma hatKernel_continuous : Continuous (Function.uncurry hatKernel) :=
  (continuous_const.max (continuous_const.sub (continuous_fst.sub continuous_snd).abs)).mul
    (continuous_snd.sub continuous_fst)
private def tentFn (c r t : ℝ) : ℝ := max 0 (r - |t - c|)
private lemma tentFn_continuous (c r : ℝ) : Continuous (tentFn c r) :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
private lemma tentFn_eq_zero {c r t : ℝ} (ht : t ∉ Ioo (c - r) (c + r)) : tentFn c r t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  have habs : r ≤ |t - c| := by
    rcases ht with h | h <;> [exact le_trans (by linarith) (neg_le_abs _);
      exact le_trans (by linarith) (le_abs_self _)]
  exact max_eq_left (by linarith)
private lemma integrable_of_bound_compact_box (a b : ℝ) {F : ℝ × ℝ → ℝ} (C : ℝ)
    (hmeas : AEStronglyMeasurable F (volume.prod volume))
    (hsupp : ∀ z : ℝ × ℝ, z ∉ Icc a b ×ˢ Icc a b → F z = 0)
    (hbdd : ∀ z ∈ Icc a b ×ˢ Icc a b, ‖F z‖ ≤ C) : Integrable F (volume.prod volume) := by
  have hfin : (volume.prod volume) (Icc a b ×ˢ Icc a b) < ⊤ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).mp (IntegrableOn.of_bound
    hfin hmeas.restrict C (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc)
    hbdd))
  by_contra hnot; exact hz (hsupp z hnot)
private lemma integrable_of_cont_box (a b : ℝ) {F : ℝ × ℝ → ℝ} (hC : Continuous F)
    (hsupp : ∀ z : ℝ × ℝ, z ∉ Icc a b ×ˢ Icc a b → F z = 0) :
    Integrable F (volume.prod volume) :=
  hC.integrable_of_hasCompactSupport (.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc) fun z hz ↦ by by_contra h; exact hz (hsupp z h))
private lemma integrable_slice_of_cont_box (a b : ℝ) {F : ℝ → ℝ → ℝ}
    (hC : Continuous (Function.uncurry F))
    (hsupp : ∀ z : ℝ × ℝ, z ∉ Icc a b ×ˢ Icc a b → F z.1 z.2 = 0) (x : ℝ) :
    Integrable (F x) volume :=
  (hC.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc fun y hy ↦ by
      by_contra h; exact hy (hsupp (x, y) fun hm ↦ h hm.2))
private lemma setIntegral_ge_of_Icc (S : Set ℝ) {g : ℝ → ℝ} (a b c : ℝ)
    (hS : MeasurableSet S) (hsub : Icc a b ⊆ S) (hab : a ≤ b) (hg : IntegrableOn g S volume)
    (hnn : ∀ x ∈ S, 0 ≤ g x) (hlow : ∀ x ∈ Icc a b, c ≤ g x) :
    c * (b - a) ≤ ∫ x in S, g x ∂volume := by
  have h1 := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hg.mono_set hsub)
    measurableSet_Icc hlow
  have h2 := setIntegral_mono_set hg (ae_restrict_of_forall_mem hS hnn) (.of_forall hsub)
  have hval : ∫ _ in Icc a b, c ∂volume = c * (b - a) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; ring
  linarith
private lemma hatKernel_abs_le_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |hatKernel a b| ≤ 1 := by
  have hd : |b - a| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have hm1 : max (0 : ℝ) (1 - |a - b|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (a - b)])
  rw [hatKernel, abs_mul, abs_of_nonneg (le_max_left _ _)]
  exact (mul_le_mul hm1 hd (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
private lemma hatKernel_lower (x y a b v : ℝ) (hv : v = (1 - b) * a) (h1 : a ≤ y - x)
    (h2 : y - x ≤ b) (ha : 0 ≤ a) : v ≤ hatKernel x y := by
  have habs : |x - y| ≤ b := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hv]; exact mul_le_mul (le_trans (by linarith) (le_max_right 0 _)) h1 ha (le_max_left _ _)
private lemma tentFn_lower (c r t d v : ℝ) (hv : v = r - d) (ht : |t - c| ≤ d) :
    v ≤ tentFn c r t := by rw [hv]; exact le_trans (by linarith) (le_max_right 0 _)
private lemma indicator_Icc_abs_le_one (a b x : ℝ) : |(Icc a b).indicator (1 : ℝ → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ Icc a b <;> [rw [indicator_of_mem h, Pi.one_apply, abs_one];
    (rw [indicator_of_notMem h, abs_zero]; exact zero_le_one)]
private lemma tentFn_prod_tsupport (c r : ℝ)
    (hsupp : ∀ t, t ∉ Ioo (c - r) (c + r) → tentFn c r t = 0) :
    tsupport (Function.uncurry fun x y ↦ tentFn c r x * tentFn c r y) ⊆
      Icc (c - r) (c + r) ×ˢ Icc (c - r) (c + r) := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_Icc.prod isClosed_Icc)
  by_contra hnot; apply hz; simp only [Function.uncurry_def, mem_prod, not_and_or] at hnot ⊢
  rcases hnot with hx | hy <;>
    [rw [hsupp z.1 fun h ↦ hx ⟨h.1.le, h.2.le⟩, zero_mul];
     rw [hsupp z.2 fun h ↦ hy ⟨h.1.le, h.2.le⟩, mul_zero]]

/-- **Counterexample (one-sided vanishing in the complement-to-collar divergence identity).** -/
theorem not_setIntegral_compl_nonlocalDiv_eq_interactionDomain_of_oneSided :
    let Ω : Set ℝ := Ioo 0 1; let lam : ℝ := 1
    let α : ℝ → ℝ → ℝ := fun x y ↦ max 0 (1 - |x - y|) * (y - x)
    let g : ℝ → ℝ := fun t ↦ max 0 (1 / 2 - |t - 2|); let f : ℝ → ℝ → ℝ := fun x y ↦ g x * g y
    IsAntisymKernel α ∧ IsFiniteRangeKernel α lam ∧
      (∀ x ∈ Ω, ∀ y ∉ Ω ∪ interactionDomain Ω lam, α x y = 0) ∧
      Continuous (Function.uncurry α) ∧ Continuous (Function.uncurry f) ∧
      HasCompactSupport (Function.uncurry f) ∧
      tsupport (Function.uncurry f) ⊆ Icc (3 / 2) (5 / 2) ×ˢ Icc (3 / 2) (5 / 2) ∧
      (∀ x y, (x ∈ Ω ∨ y ∈ Ω) → f x y = 0) ∧
      ∫ x in Ωᶜ, nonlocalDiv volume α f x ∂volume = 0 ∧
      0 < ∫ x in interactionDomain Ω lam, nonlocalDiv volume α f x ∂volume ∧
      ∫ x in Ωᶜ, nonlocalDiv volume α f x ∂volume ≠
        ∫ x in interactionDomain Ω lam, nonlocalDiv volume α f x ∂volume := by
  dsimp only
  let Ω : Set ℝ := Ioo 0 1; let lam : ℝ := 1; let α : ℝ → ℝ → ℝ := hatKernel
  let g : ℝ → ℝ := tentFn 2 (1 / 2); let f : ℝ → ℝ → ℝ := fun x y ↦ g x * g y
  have hα : IsAntisymKernel α := hatKernel_antisym
  have hfr : IsFiniteRangeKernel α lam := hatKernel_finiteRange
  have hone : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ interactionDomain Ω lam, α x y = 0 := fun _ hx _ hy ↦
    eq_zero_of_notMem_union_interactionDomain hfr hx hy
  have hf_cont : Continuous (Function.uncurry f) :=
    ((tentFn_continuous 2 (1 / 2)).comp continuous_fst).mul
      ((tentFn_continuous 2 (1 / 2)).comp continuous_snd)
  have hg_supp : ∀ t, t ∉ Ioo (3 / 2 : ℝ) (5 / 2) → g t = 0 := fun _ ht ↦
    tentFn_eq_zero fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
  have hf_tsupp : tsupport (Function.uncurry f) ⊆
      Icc (3 / 2 : ℝ) (5 / 2) ×ˢ Icc (3 / 2 : ℝ) (5 / 2) := by
    rw [show (3 / 2 : ℝ) = 2 - 1 / 2 by norm_num, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num]
    exact tentFn_prod_tsupport 2 (1 / 2) fun _ ht ↦ tentFn_eq_zero ht
  have hf_comp : HasCompactSupport (Function.uncurry f) :=
    .of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      ((subset_tsupport _).trans hf_tsupp)
  have hf_Ω : ∀ x y, (x ∈ Ω ∨ y ∈ Ω) → f x y = 0 := by
    rintro x y (hx | hy) <;> [simp [f, hg_supp x fun h ↦ by linarith [hx.2, h.1]];
      simp [f, hg_supp y fun h ↦ by linarith [hy.2, h.1]]]
  let ψ : ℝ → ℝ → ℝ := fun x y ↦ ⟪f x y + f y x, α x y⟫_ℝ
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    rw [show Function.uncurry ψ = fun z : ℝ × ℝ ↦ (f z.1 z.2 + f z.2 z.1) * α z.1 z.2 from
      funext fun z ↦ by
        dsimp only [Function.uncurry_def, ψ]; rw [RCLike.inner_apply, conj_trivial, mul_comm]]
    exact (hf_cont.add (hf_cont.comp continuous_swap)).mul hatKernel_continuous
  have hψ_supp : ∀ z : ℝ × ℝ,
      z ∉ Icc (3 / 2 : ℝ) (5 / 2) ×ˢ Icc (3 / 2 : ℝ) (5 / 2) → Function.uncurry ψ z = 0 := by
    intro z hz; by_contra hne; refine hz (hf_tsupp (subset_tsupport _ fun h0 ↦ hne ?_))
    have h1 : f z.1 z.2 = 0 := h0; have h2 : f z.2 z.1 = 0 := by simpa [f, mul_comm] using h1
    simp only [Function.uncurry_def, ψ]; rw [h1, h2, add_zero, inner_zero_left]
  have hψ_int : Integrable (Function.uncurry ψ) (volume.prod volume) :=
    integrable_of_cont_box (3 / 2) (5 / 2) hψ_cont hψ_supp
  have hcompl_zero : ∫ x in Ωᶜ, nonlocalDiv volume α f x ∂volume = 0 := by
    have hneg := hα.setIntegral_nonlocalDiv_eq_neg_compl (Ω := Ω) measurableSet_Ioo hψ_int
    have hΩ_zero : ∫ x in Ω, nonlocalDiv volume α f x ∂volume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [nonlocalDiv_apply, hf_Ω x _ (Or.inl hx), hf_Ω _ x (Or.inr hx)]
    linarith
  have hΩI_eq : interactionDomain Ω lam = Ioo (-1 : ℝ) 2 \ Ioo 0 1 := by
    have h := interactionDomain_Ioo (a := 0) (b := 1) (lam := 1) zero_lt_one one_pos
    norm_num at h; exact h
  have hΩI_pos : 0 < ∫ x in interactionDomain Ω lam, nonlocalDiv volume α f x ∂volume := by
    let I₁ : Set ℝ := Ioo (3 / 2 : ℝ) 2; let I₂ : Set ℝ := Ico (2 : ℝ) (5 / 2)
    have hI₁_sub : I₁ ⊆ interactionDomain Ω lam := by
      rw [hΩI_eq]; exact fun x hx ↦ ⟨⟨by linarith [hx.1], hx.2⟩, fun h ↦ by linarith [h.2, hx.1]⟩
    have hint_div : Integrable (nonlocalDiv volume α f) volume := hψ_int.integral_prod_left
    have hdiff_zero : ∫ x in interactionDomain Ω lam \ I₁, nonlocalDiv volume α f x ∂volume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x ⟨hxΩI, hxI₁⟩ ↦ by
        rw [hΩI_eq] at hxΩI; simp [nonlocalDiv_apply, f, hg_supp x fun hm ↦ hxI₁ ⟨hm.1, hxΩI.1.2⟩]
    rw [show ∫ x in interactionDomain Ω lam, nonlocalDiv volume α f x ∂volume =
      ∫ x in I₁, nonlocalDiv volume α f x ∂volume by
        conv_lhs => rw [← union_sdiff_cancel hI₁_sub]
        rw [setIntegral_union disjoint_sdiff_self_right ((measurableSet_interactionDomain
          measurableSet_Ioo lam).diff measurableSet_Ioo) hint_div.integrableOn
          hint_div.integrableOn, hdiff_zero, add_zero]]
    have hψ_prod₁ : Integrable (Function.uncurry ψ)
        ((volume.restrict I₁).prod (volume.restrict I₁)) := by
      rw [Measure.prod_restrict]; exact hψ_int.integrableOn
    have hψ_prod₂ : Integrable (Function.uncurry ψ)
        ((volume.restrict I₁).prod (volume.restrict I₂)) := by
      rw [Measure.prod_restrict]; exact hψ_int.integrableOn
    have hint₁ : IntegrableOn (fun x ↦ ∫ y in I₁, ψ x y ∂volume) I₁ volume :=
      hψ_prod₁.integral_prod_left
    have hint₂ : IntegrableOn (fun x ↦ ∫ y in I₂, ψ x y ∂volume) I₁ volume :=
      hψ_prod₂.integral_prod_left
    have hinner_split : ∀ x, nonlocalDiv volume α f x =
        (∫ y in I₁, ψ x y ∂volume) + ∫ y in I₂, ψ x y ∂volume := fun x ↦ by
      rw [nonlocalDiv_apply]
      have hψx_int := integrable_slice_of_cont_box (3 / 2) (5 / 2) hψ_cont hψ_supp x
      have hI₁₂_eq : I₁ ∪ I₂ = Ioo (3 / 2 : ℝ) (5 / 2) := by
        ext y; simp only [I₁, I₂, mem_union, mem_Ioo, mem_Ico]
        exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ lt_or_ge y 2 |>.elim (fun hy ↦ Or.inl ⟨h1, hy⟩) (fun hy ↦ Or.inr ⟨hy, h2⟩)⟩
      have hsupp_y : ∫ y, ψ x y ∂volume = ∫ y in Ioo (3 / 2 : ℝ) (5 / 2), ψ x y ∂volume :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          simp [ψ, f, hg_supp y hy]).symm
      rw [hsupp_y, ← hI₁₂_eq, setIntegral_union (disjoint_left.mpr fun _ (hx1 : _ ∈ Ioo _ _)
        (hx2 : _ ∈ Ico _ _) ↦ not_le_of_gt hx1.2 hx2.1) measurableSet_Ico hψx_int.integrableOn
        hψx_int.integrableOn]
    rw [setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ hinner_split x, integral_add hint₁ hint₂]
    have hdiag_zero : ∫ x in I₁, ∫ y in I₁, ψ x y ∂volume ∂volume = 0 :=
      hα.integral_nonlocalDiv_eq_zero (μ := volume.restrict I₁) hψ_prod₁
    rw [hdiag_zero, zero_add]
    have hψ_nn : ∀ x ∈ I₁, ∀ y ∈ I₂, 0 ≤ ψ x y := fun x hx y hy ↦ by
      rw [show ψ x y = 2 * g x * g y * (max 0 (1 - |x - y|) * (y - x)) by
        simp only [ψ, RCLike.inner_apply, conj_trivial, f, α, hatKernel]; ring]
      have hgx : 0 ≤ g x := le_max_left _ _; have hgy : 0 ≤ g y := le_max_left _ _
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hgx) hgy)
        (mul_nonneg (le_max_left _ _) (by linarith [hx.2, hy.1]))
    have hbox_pos : ∀ x ∈ Icc (7 / 4 : ℝ) (15 / 8),
        (1 / 64 : ℝ) * (9 / 4 - 17 / 8) ≤ ∫ y in I₂, ψ x y ∂volume := fun x hx ↦ by
      refine setIntegral_ge_of_Icc I₂ (17 / 8) (9 / 4) (1 / 64) measurableSet_Ico
        (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) (by norm_num)
        (((hψ_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set
          fun y hy ↦ ⟨hy.1, hy.2.le⟩) (hψ_nn x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        fun y hy ↦ ?_
      have hgx := tentFn_lower 2 (1 / 2) x (1 / 4) (1 / 4) (by norm_num)
        (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have hgy := tentFn_lower 2 (1 / 2) y (1 / 4) (1 / 4) (by norm_num)
        (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hhat := hatKernel_lower x y (1 / 4) (1 / 2) (1 / 8) (by norm_num)
        (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2]) (by norm_num)
      have p2 : (1 / 8 : ℝ) ≤ 2 * g x * g y := by nlinarith
      rw [show ψ x y = (2 * g x * g y) * α x y by
        simp only [ψ, RCLike.inner_apply, conj_trivial, f]; ring]; nlinarith
    have hge := setIntegral_ge_of_Icc I₁ (7 / 4) (15 / 8) _ measurableSet_Ioo
      (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by norm_num) hint₂
      (fun x hx ↦ setIntegral_nonneg measurableSet_Ico (hψ_nn x hx)) hbox_pos
    linarith [hge, show (0 : ℝ) < (1 / 64 * (9 / 4 - 17 / 8)) * (15 / 8 - 7 / 4) by norm_num]
  have hne : ∫ x in (Ioo (0 : ℝ) 1)ᶜ, nonlocalDiv volume α f x ∂volume ≠
      ∫ x in interactionDomain (Ioo (0 : ℝ) 1) 1, nonlocalDiv volume α f x ∂volume := by
    have h0 : ∫ x in (Ioo (0 : ℝ) 1)ᶜ, nonlocalDiv volume α f x ∂volume = 0 := hcompl_zero
    rw [h0]; exact hΩI_pos.ne
  exact ⟨hα, hfr, hone, hatKernel_continuous, hf_cont, hf_comp, hf_tsupp, hf_Ω, hcompl_zero,
    hΩI_pos, hne⟩

end DivergenceAdjointGreen

/-! ### Section 6: Nonlocal convection-diffusion equation and effective kernel -/

section NonlocalConvectionDiffusion
open PDE TauCeti.PDE

section
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (θ : X → X → H →L[ℝ] H) (μ_field α : X → X → H)

/-- Effective jump-rate kernel
$\langle \alpha(x, y), (\Theta(x, y) + \Theta(y, x))\alpha(x, y) \rangle_H
- \langle \mu(x, y), \alpha(x, y) \rangle_H$. -/
def effectiveKernel (x y : X) : ℝ := ⟪α x y, (θ x y + θ y x) (α x y)⟫_ℝ - ⟪μ_field x y, α x y⟫_ℝ

/-- Definitional expansion of `effectiveKernel`. -/
theorem effectiveKernel_def : effectiveKernel θ μ_field α =
    fun x y ↦ ⟪α x y, (θ x y + θ y x) (α x y)⟫_ℝ - ⟪μ_field x y, α x y⟫_ℝ := by rfl

/-- Pointwise evaluation of `effectiveKernel`. -/
@[simp, grind =] theorem effectiveKernel_apply (x y : X) : effectiveKernel θ μ_field α x y =
    ⟪α x y, (θ x y + θ y x) (α x y)⟫_ℝ - ⟪μ_field x y, α x y⟫_ℝ := by rfl

/-- Symmetric-diffusivity simplification of `effectiveKernel` carrying the factor of $2$. -/
theorem effectiveKernel_eq_of_symm {θ : X → X → H →L[ℝ] H} (hθ : ∀ a b, θ a b = θ b a)
    (μ_field α : X → X → H) (x y : X) :
    effectiveKernel θ μ_field α x y = 2 * ⟪α x y, θ x y (α x y)⟫_ℝ - ⟪μ_field x y, α x y⟫_ℝ := by
  simp only [effectiveKernel_apply, hθ y x, add_apply, inner_add_right]; ring
end

section
variable {X H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)

/-- Nonlocal convection-diffusion flux $u(x)\,\mu(x, y) - \Theta(x, y)(\mathcal{D}^\ast_\alpha
u)(x, y)$. -/
def nonlocalFlux (u : X → ℝ) (x y : X) : H := u x • μ_field x y - θ x y (nonlocalGrad α u x y)

/-- Definitional expansion of `nonlocalFlux`. -/
theorem nonlocalFlux_def (u : X → ℝ) : nonlocalFlux μ_field θ α u =
    fun x y ↦ u x • μ_field x y - θ x y (nonlocalGrad α u x y) := by rfl

/-- Pointwise evaluation of `nonlocalFlux`. -/
@[simp, grind =] theorem nonlocalFlux_apply (u : X → ℝ) (x y : X) :
    nonlocalFlux μ_field θ α u x y = u x • μ_field x y - θ x y (nonlocalGrad α u x y) := by rfl

/-- `nonlocalFlux` vanishes on `0`. -/
theorem nonlocalFlux_zero (x y : X) : nonlocalFlux μ_field θ α 0 x y = 0 := by simp

/-- Negation linearity of `nonlocalFlux`. -/
theorem nonlocalFlux_neg (u : X → ℝ) (x y : X) :
    nonlocalFlux μ_field θ α (-u) x y = -nonlocalFlux μ_field θ α u x y := by
  simp only [nonlocalFlux_apply, Pi.neg_apply, nonlocalGrad_neg, map_neg, neg_smul]; abel

/-- Scalar homogeneity of `nonlocalFlux`. -/
theorem nonlocalFlux_smul (c : ℝ) (u : X → ℝ) (x y : X) :
    nonlocalFlux μ_field θ α (c • u) x y = c • nonlocalFlux μ_field θ α u x y := by
  simp only [nonlocalFlux_apply, Pi.smul_apply, smul_eq_mul, nonlocalGrad_smul, map_smul,
    smul_sub, smul_smul]

/-- Additivity of `nonlocalFlux`. -/
theorem nonlocalFlux_add (u v : X → ℝ) (x y : X) : nonlocalFlux μ_field θ α (u + v) x y =
    nonlocalFlux μ_field θ α u x y + nonlocalFlux μ_field θ α v x y := by
  simp only [nonlocalFlux_apply, Pi.add_apply, nonlocalGrad_add, map_add, add_smul]; abel

/-- Subtraction linearity of `nonlocalFlux`. -/
theorem nonlocalFlux_sub (u v : X → ℝ) (x y : X) : nonlocalFlux μ_field θ α (u - v) x y =
    nonlocalFlux μ_field θ α u x y - nonlocalFlux μ_field θ α v x y := by
  rw [sub_eq_add_neg, nonlocalFlux_add, nonlocalFlux_neg, sub_eq_add_neg]
end

section
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (μ : Measure X) (S : Set X) (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (α : X → X → H)

/-- Confined nonlocal convection-diffusion operator on $S \subseteq X$. -/
def nonlocalConvDiffOp (u : X → ℝ) (x : X) : ℝ :=
  nonlocalDivOn μ S α (nonlocalFlux μ_field θ α u) x

/-- Definitional expansion of `nonlocalConvDiffOp`. -/
theorem nonlocalConvDiffOp_def (u : X → ℝ) : nonlocalConvDiffOp μ S μ_field θ α u =
    nonlocalDivOn μ S α (nonlocalFlux μ_field θ α u) := by rfl

/-- Pointwise evaluation of `nonlocalConvDiffOp`. -/
@[simp, grind =] theorem nonlocalConvDiffOp_apply (u : X → ℝ) (x : X) :
    nonlocalConvDiffOp μ S μ_field θ α u x =
      nonlocalDivOn μ S α (nonlocalFlux μ_field θ α u) x := by rfl

/-- `nonlocalConvDiffOp` vanishes on `0`. -/
theorem nonlocalConvDiffOp_zero (x : X) : nonlocalConvDiffOp μ S μ_field θ α 0 x = 0 := by simp

/-- Negation linearity of `nonlocalConvDiffOp`. -/
theorem nonlocalConvDiffOp_neg (u : X → ℝ) (x : X) :
    nonlocalConvDiffOp μ S μ_field θ α (-u) x = -nonlocalConvDiffOp μ S μ_field θ α u x := by
  rw [nonlocalConvDiffOp_apply, show nonlocalFlux μ_field θ α (-u) = -nonlocalFlux μ_field θ α u
    from funext fun a ↦ funext fun b ↦ nonlocalFlux_neg μ_field θ α u a b,
    nonlocalDivOn_def, nonlocalDiv_neg]; rfl

/-- Scalar homogeneity of `nonlocalConvDiffOp`. -/
theorem nonlocalConvDiffOp_smul (c : ℝ) (u : X → ℝ) (x : X) :
    nonlocalConvDiffOp μ S μ_field θ α (c • u) x = c * nonlocalConvDiffOp μ S μ_field θ α u x := by
  rw [nonlocalConvDiffOp_apply, show nonlocalFlux μ_field θ α (c • u) =
    c • nonlocalFlux μ_field θ α u from
      funext fun a ↦ funext fun b ↦ nonlocalFlux_smul μ_field θ α c u a b,
    nonlocalDivOn_smul, nonlocalConvDiffOp_apply]

/-- Additivity of `nonlocalConvDiffOp` under $S$-integrability. -/
theorem nonlocalConvDiffOp_add {μ : Measure X} {S : Set X} (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) {u v : X → ℝ} {x : X}
    (hu : Integrable
      (fun y ↦ ⟪nonlocalFlux μ_field θ α u x y + nonlocalFlux μ_field θ α u y x, α x y⟫_ℝ)
      (μ.restrict S))
    (hv : Integrable
      (fun y ↦ ⟪nonlocalFlux μ_field θ α v x y + nonlocalFlux μ_field θ α v y x, α x y⟫_ℝ)
      (μ.restrict S)) :
    nonlocalConvDiffOp μ S μ_field θ α (u + v) x =
      nonlocalConvDiffOp μ S μ_field θ α u x + nonlocalConvDiffOp μ S μ_field θ α v x := by
  rw [nonlocalConvDiffOp_apply, show nonlocalFlux μ_field θ α (u + v) =
    nonlocalFlux μ_field θ α u + nonlocalFlux μ_field θ α v from
      funext fun a ↦ funext fun b ↦ nonlocalFlux_add μ_field θ α u v a b,
    nonlocalDivOn_add hu hv]; rfl

/-- Splitting `nonlocalConvDiffOp` into convection and diffusion terms. -/
theorem nonlocalConvDiffOp_eq_add {μ : Measure X} {S : Set X} (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (α : X → X → H) {u : X → ℝ} {x : X}
    (hadv : Integrable (fun y ↦ ⟪u x • μ_field x y + u y • μ_field y x, α x y⟫_ℝ)
      (μ.restrict S))
    (hdiff : Integrable
      (fun y ↦ ⟪-(θ x y (nonlocalGrad α u x y)) + -(θ y x (nonlocalGrad α u y x)), α x y⟫_ℝ)
      (μ.restrict S)) :
    nonlocalConvDiffOp μ S μ_field θ α u x =
      nonlocalDivOn μ S α (fun a b ↦ u a • μ_field a b) x +
        nonlocalDivOn μ S α (fun a b ↦ -(θ a b (nonlocalGrad α u a b))) x := by
  rw [nonlocalConvDiffOp_apply, show nonlocalFlux μ_field θ α u =
    (fun a b ↦ u a • μ_field a b) + fun a b ↦ -(θ a b (nonlocalGrad α u a b)) from
      funext fun a ↦ funext fun b ↦ by simp [nonlocalFlux_apply, sub_eq_add_neg],
    nonlocalDivOn_add hadv hdiff]

/-- Zero-drift specialization: `nonlocalConvDiffOp μ S 0 θ α u x = -2 * nonlocalOperator ...`. -/
theorem nonlocalConvDiffOp_zero_drift_eq_neg_two_mul_nonlocalOperator (μ : Measure X) (S : Set X)
    {α : X → X → H} (hα : IsAntisymKernel α) (θ : X → X → H →L[ℝ] H)
    (hθ : ∀ a b, θ a b = θ b a) (u : X → ℝ) (x : X)
    (hint : Integrable (fun y ↦ (u x - u y) * ⟪α x y, θ x y (α x y)⟫_ℝ) (μ.restrict S)) :
    nonlocalConvDiffOp μ S 0 θ α u x =
      -2 * nonlocalOperator (μ.restrict S) (fun a b ↦ ⟪α a b, θ a b (α a b)⟫_ℝ) u x := by
  rw [nonlocalConvDiffOp_apply, show nonlocalFlux (0 : X → X → H) θ α u =
    fun a b ↦ -(θ a b (nonlocalGrad α u a b)) from
      funext fun a ↦ funext fun b ↦ by simp [nonlocalFlux_apply]]
  exact hα.nonlocalDivOn_neg_clm_nonlocalGrad_eq μ S θ hθ u x hint
end

/-- Pointwise integrand identity reducing the flux divergence pairing to `effectiveKernel`. -/
theorem inner_nonlocalFlux_add_eq_effectiveBalance {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α : X → X → H} (hα : IsAntisymKernel α)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (u : X → ℝ) (x y : X) :
    ⟪nonlocalFlux μ_field θ α u x y + nonlocalFlux μ_field θ α u y x, α x y⟫_ℝ =
      u y * effectiveKernel θ μ_field α y x - u x * effectiveKernel θ μ_field α x y := by
  have hgrad : nonlocalGrad α u x y = (u x - u y) • α x y := by
    rw [nonlocalGrad_apply, ← neg_smul, neg_sub]
  have hgrad_symm : nonlocalGrad α u y x = (u x - u y) • α x y := by
    rw [hα.nonlocalGrad_symm u x y, hgrad]
  rw [nonlocalFlux_apply, nonlocalFlux_apply, hgrad, hgrad_symm, map_smul, map_smul,
    effectiveKernel_apply, effectiveKernel_apply]
  have hinner_diff : ⟪(u x • μ_field x y - (u x - u y) • θ x y (α x y)) +
      (u y • μ_field y x - (u x - u y) • θ y x (α x y)), α x y⟫_ℝ =
      u x * ⟪μ_field x y, α x y⟫_ℝ + u y * ⟪μ_field y x, α x y⟫_ℝ -
        (u x - u y) * (⟪θ x y (α x y), α x y⟫_ℝ + ⟪θ y x (α x y), α x y⟫_ℝ) := by
    rw [sub_add_sub_comm, inner_sub_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]; ring
  have hsym_theta : ⟪α y x, (θ y x + θ x y) (α y x)⟫_ℝ = ⟪α x y, (θ x y + θ y x) (α x y)⟫_ℝ := by
    rw [hα y x, map_neg, inner_neg_left, inner_neg_right, neg_neg, add_comm (θ y x) (θ x y)]
  have hmu_yx : ⟪μ_field y x, α x y⟫_ℝ = -⟪μ_field y x, α y x⟫_ℝ := by
    rw [hα.symm_neg x y, inner_neg_right, neg_neg]
  rw [hinner_diff, hsym_theta, hmu_yx]
  simp only [add_apply, inner_add_right, real_inner_comm (α x y) (θ x y (α x y)),
    real_inner_comm (α x y) (θ y x (α x y))]; ring

/-- **Factor-of-2 master-equation identification**: `nonlocalConvDiffOp` equals
`confinedMasterOp` with kernel `effectiveKernel θ μ_field α`. -/
theorem nonlocalConvDiffOp_eq_confinedMasterOp {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X)
    {α : X → X → H} (hα : IsAntisymKernel α) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (u : X → ℝ) (x : X) :
    nonlocalConvDiffOp μ S μ_field θ α u x =
      confinedMasterOp μ S (effectiveKernel θ μ_field α) u x := by
  rw [nonlocalConvDiffOp_apply, nonlocalDivOn_apply, confinedMasterOp_apply]
  congr 1 with y; exact inner_nonlocalFlux_add_eq_effectiveBalance hα μ_field θ u x y

/-- **Factor-of-2 master-equation identification (symmetric diffusivity)**. -/
theorem nonlocalConvDiffOp_eq_confinedMasterOp_of_symm {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (μ : Measure X) (S : Set X)
    {α : X → X → H} (hα : IsAntisymKernel α) (μ_field : X → X → H)
    {θ : X → X → H →L[ℝ] H} (hθ : ∀ a b, θ a b = θ b a) (u : X → ℝ) (x : X) :
    nonlocalConvDiffOp μ S μ_field θ α u x =
      confinedMasterOp μ S
        (fun a b ↦ 2 * ⟪α a b, θ a b (α a b)⟫_ℝ - ⟪μ_field a b, α a b⟫_ℝ) u x := by
  rw [nonlocalConvDiffOp_eq_confinedMasterOp μ S hα μ_field θ u x, confinedMasterOp_apply,
    confinedMasterOp_apply]
  congr 1 with y
  rw [effectiveKernel_eq_of_symm hθ μ_field α y x, effectiveKernel_eq_of_symm hθ μ_field α x y]

/-! ### Formalization note 2: Missing factor of 2 in the printed effective kernel -/

/-- **Counterexample (missing factor of 2 in the effective kernel).** -/
theorem not_nonlocalConvDiffOp_eq_confinedMasterOp_paper_display :
    let S : Set ℝ := Ioo (-1 : ℝ) 2
    let α : ℝ → ℝ → ℝ := fun x y ↦ if |x - y| < 4 then y - x else 0
    let θ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let μ_field : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let u : ℝ → ℝ := fun x ↦ x
    let γ_paper : ℝ → ℝ → ℝ := fun x y ↦ ⟪α x y, θ x y (α x y)⟫_ℝ - ⟪μ_field x y, α x y⟫_ℝ
    IsAntisymKernel α ∧ IsFiniteRangeKernel α 4 ∧
      IsFiniteRangeKernel (effectiveKernel θ μ_field α) 4 ∧ (∀ a b, θ a b = θ b a) ∧
      nonlocalConvDiffOp volume S μ_field θ α u 0 = 15 / 2 ∧
      confinedMasterOp volume S γ_paper u 0 = 15 / 4 ∧
      nonlocalConvDiffOp volume S μ_field θ α u ≠ confinedMasterOp volume S γ_paper u := by
  dsimp only; let S : Set ℝ := Ioo (-1 : ℝ) 2
  let α : ℝ → ℝ → ℝ := fun x y ↦ if |x - y| < 4 then y - x else 0
  let θ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  let μ_field : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let u : ℝ → ℝ := fun x ↦ x
  let γ_paper : ℝ → ℝ → ℝ := fun x y ↦ ⟪α x y, θ x y (α x y)⟫_ℝ - ⟪μ_field x y, α x y⟫_ℝ
  have hα : IsAntisymKernel α := fun x y ↦ by dsimp only [α]; rw [abs_sub_comm]; split_ifs <;> ring
  have hfin_α : IsFiniteRangeKernel α 4 :=
    isFiniteRangeKernel_iff.mpr ⟨by norm_num, fun x y hdist ↦ by
      dsimp only [α]; rw [Real.dist_eq] at hdist; exact ite_eq_right (not_lt.mpr hdist)⟩
  have hfin_eff : IsFiniteRangeKernel (effectiveKernel θ μ_field α) 4 :=
    isFiniteRangeKernel_iff.mpr ⟨by norm_num, fun x y hdist ↦ by
      rw [effectiveKernel_apply, (isFiniteRangeKernel_iff.mp hfin_α).2 x y hdist]; simp⟩
  have hθ : ∀ a b, θ a b = θ b a := fun _ _ ↦ rfl
  have hcube : ∫ y in Ioo (-1 : ℝ) 2, y ^ 3 ∂volume = 15 / 4 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      integral_pow]; norm_num
  have hpaper_val : confinedMasterOp volume S γ_paper u 0 = 15 / 4 := by
    rw [confinedMasterOp_apply, setIntegral_congr_fun measurableSet_Ioo (g := fun y ↦ y ^ 3)
      fun y hy ↦ by
        have hy1 : |y - 0| < 4 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hy2 : |0 - y| < 4 := by rwa [abs_sub_comm]
        simp only [u, γ_paper, α, θ, μ_field, hy1, hy2, ↓reduceIte,
          ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]; ring, hcube]
  have htrue_val : nonlocalConvDiffOp volume S μ_field θ α u 0 = 15 / 2 := by
    rw [nonlocalConvDiffOp_eq_confinedMasterOp_of_symm volume S hα μ_field hθ u 0,
      confinedMasterOp_apply, setIntegral_congr_fun measurableSet_Ioo (g := fun y ↦ 2 * y ^ 3)
        fun y hy ↦ by
          have hy1 : |y - 0| < 4 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
          have hy2 : |0 - y| < 4 := by rwa [abs_sub_comm]
          simp only [u, α, θ, μ_field, hy1, hy2, ↓reduceIte,
            ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]; ring,
      integral_const_mul, hcube]; norm_num
  exact ⟨hα, hfin_α, hfin_eff, hθ, htrue_val, hpaper_val, fun heq ↦ by
    have h0 := congrFun heq 0; rw [htrue_val, hpaper_val] at h0; norm_num at h0⟩

/-! ### Section 6: Mass conservation and action-reaction flux splitting -/

section
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Action-reaction flux split for `nonlocalConvDiffOp` on $\Omega \subseteq S$. -/
theorem setIntegral_nonlocalConvDiffOp_eq_neg_diff {μ : Measure X} [SFinite μ] {Ω S : Set X}
    (hΩ : MeasurableSet Ω) (hΩS : Ω ⊆ S) {α : X → X → H} (hα : IsAntisymKernel α)
    (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H) (u : X → ℝ)
    (hint : IntegrableOn
      (Function.uncurry fun a b ↦
        u b * effectiveKernel θ μ_field α b a - u a * effectiveKernel θ μ_field α a b)
      (S ×ˢ S) (μ.prod μ)) :
    ∫ x in Ω, nonlocalConvDiffOp μ S μ_field θ α u x ∂μ =
      -∫ x in S \ Ω, nonlocalConvDiffOp μ S μ_field θ α u x ∂μ := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  exact hα.setIntegral_nonlocalDivOn_eq_neg_diff hΩ hΩS (hint.congr (.of_forall fun z ↦
    (inner_nonlocalFlux_add_eq_effectiveBalance hα μ_field θ u z.1 z.2).symm))

/-- Total confined integral conservation for `nonlocalConvDiffOp`. -/
theorem setIntegral_nonlocalConvDiffOp_eq_zero {μ : Measure X} [SFinite μ] (S : Set X)
    {α : X → X → H} (hα : IsAntisymKernel α) (μ_field : X → X → H) (θ : X → X → H →L[ℝ] H)
    (u : X → ℝ)
    (hint : IntegrableOn
      (Function.uncurry fun a b ↦
        u b * effectiveKernel θ μ_field α b a - u a * effectiveKernel θ μ_field α a b)
      (S ×ˢ S) (μ.prod μ)) :
    ∫ x in S, nonlocalConvDiffOp μ S μ_field θ α u x ∂μ = 0 := by
  rw [funext (nonlocalConvDiffOp_eq_confinedMasterOp μ S hα μ_field θ u)]
  exact integral_confinedMasterOp_eq_zero hint

/-- **Time-derivative mass conservation** for solutions to the nonlocal convection-diffusion
equation on a measurable set $S$. -/
theorem hasDerivAt_setIntegral_nonlocalConvDiffOp_eq_zero {μ : Measure X} [SFinite μ] {S : Set X}
    (hS : MeasurableSet S) {α : X → X → H} (hα : IsAntisymKernel α) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) {u : ℝ → X → ℝ} {t₀ : ℝ} {I : Set ℝ} (hI : I ∈ 𝓝 t₀)
    {bound : X → ℝ} (hu_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (u t) (μ.restrict S))
    (hu_int : IntegrableOn (u t₀) S μ)
    (hbound : ∀ x ∈ S, ∀ t ∈ I, ‖nonlocalConvDiffOp μ S μ_field θ α (u t) x‖ ≤ bound x)
    (hbound_int : IntegrableOn bound S μ)
    (hpde : ∀ x ∈ S, ∀ t ∈ I,
      HasDerivAt (fun s ↦ u s x) (nonlocalConvDiffOp μ S μ_field θ α (u t) x) t)
    (hint_prod : IntegrableOn
      (Function.uncurry fun a b ↦
        u t₀ b * effectiveKernel θ μ_field α b a - u t₀ a * effectiveKernel θ μ_field α a b)
      (S ×ˢ S) (μ.prod μ)) :
    HasDerivAt (fun s ↦ ∫ x in S, u s x ∂μ) 0 t₀ := by
  have hint_S : Integrable (fun x ↦ nonlocalConvDiffOp μ S μ_field θ α (u t₀) x)
      (μ.restrict S) := by
    have hprod : Integrable
        (Function.uncurry fun a b ↦
          u t₀ b * effectiveKernel θ μ_field α b a - u t₀ a * effectiveKernel θ μ_field α a b)
        ((μ.restrict S).prod (μ.restrict S)) := by rwa [Measure.prod_restrict]
    exact hprod.integral_prod_left.congr (.of_forall fun x ↦ by
      dsimp only [Function.uncurry]
      rw [← confinedMasterOp_apply,
        ← nonlocalConvDiffOp_eq_confinedMasterOp μ S hα μ_field θ (u t₀) x])
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict S)
    (F := u) (F' := fun t x ↦ nonlocalConvDiffOp μ S μ_field θ α (u t) x)
    hI hu_meas hu_int hint_S.aestronglyMeasurable
    (ae_restrict_of_forall_mem hS hbound) hbound_int (ae_restrict_of_forall_mem hS hpde)).2
  rwa [setIntegral_nonlocalConvDiffOp_eq_zero S hα μ_field θ (u t₀) hint_prod] at hderiv
end

section
variable {E H : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Action-reaction flux split between $\Omega$ and $\Omega_{\mathcal{I}}$. -/
theorem setIntegral_nonlocalConvDiffOp_eq_neg_interactionDomain {μ : Measure E} [SFinite μ]
    {Ω : Set E} (hΩ : MeasurableSet Ω) (lam : ℝ) {α : E → E → H} (hα : IsAntisymKernel α)
    (μ_field : E → E → H) (θ : E → E → H →L[ℝ] H) (u : E → ℝ)
    (hint : IntegrableOn
      (Function.uncurry fun a b ↦
        u b * effectiveKernel θ μ_field α b a - u a * effectiveKernel θ μ_field α a b)
      ((Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam)) (μ.prod μ)) :
    ∫ x in Ω, nonlocalConvDiffOp μ (Ω ∪ interactionDomain Ω lam) μ_field θ α u x ∂μ =
      -∫ x in interactionDomain Ω lam,
        nonlocalConvDiffOp μ (Ω ∪ interactionDomain Ω lam) μ_field θ α u x ∂μ := by
  have h := setIntegral_nonlocalConvDiffOp_eq_neg_diff hΩ subset_union_left hα μ_field θ u hint
  rwa [union_interactionDomain_sdiff_self] at h

/-- Specialization of `setIntegral_nonlocalConvDiffOp_eq_zero` to
$S = \Omega \cup \Omega_{\mathcal{I}}$. -/
theorem setIntegral_nonlocalConvDiffOp_union_interactionDomain_eq_zero {μ : Measure E} [SFinite μ]
    (Ω : Set E) (lam : ℝ) {α : E → E → H} (hα : IsAntisymKernel α) (μ_field : E → E → H)
    (θ : E → E → H →L[ℝ] H) (u : E → ℝ)
    (hint : IntegrableOn
      (Function.uncurry fun a b ↦
        u b * effectiveKernel θ μ_field α b a - u a * effectiveKernel θ μ_field α a b)
      ((Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam)) (μ.prod μ)) :
    ∫ x in Ω ∪ interactionDomain Ω lam,
      nonlocalConvDiffOp μ (Ω ∪ interactionDomain Ω lam) μ_field θ α u x ∂μ = 0 :=
  setIntegral_nonlocalConvDiffOp_eq_zero (Ω ∪ interactionDomain Ω lam) hα μ_field θ u hint

/-- **Time-derivative mass conservation and action-reaction flux split** on
$S = \Omega \cup \Omega_{\mathcal{I}}$. -/
theorem hasDerivAt_setIntegral_union_interactionDomain_nonlocalConvDiffOp [OpensMeasurableSpace E]
    {μ : Measure E} [SFinite μ] {Ω : Set E} (hΩ : MeasurableSet Ω) {lam : ℝ} (hlam : 0 < lam)
    {α : E → E → H} (hα : IsAntisymKernel α) (μ_field : E → E → H) (θ : E → E → H →L[ℝ] H)
    {u : ℝ → E → ℝ} {t₀ : ℝ} {I : Set ℝ} (hI : I ∈ 𝓝 t₀) {bound : E → ℝ}
    (hu_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (u t) (μ.restrict (Ω ∪ interactionDomain Ω lam)))
    (hu_int : IntegrableOn (u t₀) (Ω ∪ interactionDomain Ω lam) μ)
    (hbound : ∀ x ∈ Ω ∪ interactionDomain Ω lam, ∀ t ∈ I,
      ‖nonlocalConvDiffOp μ (Ω ∪ interactionDomain Ω lam) μ_field θ α (u t) x‖ ≤ bound x)
    (hbound_int : IntegrableOn bound (Ω ∪ interactionDomain Ω lam) μ)
    (hpde : ∀ x ∈ Ω ∪ interactionDomain Ω lam, ∀ t ∈ I,
      HasDerivAt (fun s ↦ u s x)
        (nonlocalConvDiffOp μ (Ω ∪ interactionDomain Ω lam) μ_field θ α (u t) x) t)
    (hint_prod : IntegrableOn
      (Function.uncurry fun a b ↦
        u t₀ b * effectiveKernel θ μ_field α b a - u t₀ a * effectiveKernel θ μ_field α a b)
      ((Ω ∪ interactionDomain Ω lam) ×ˢ (Ω ∪ interactionDomain Ω lam)) (μ.prod μ)) :
    HasDerivAt (fun s ↦ ∫ x in Ω ∪ interactionDomain Ω lam, u s x ∂μ) 0 t₀ ∧
      ∫ x in Ω, nonlocalConvDiffOp μ (Ω ∪ interactionDomain Ω lam) μ_field θ α (u t₀) x ∂μ =
        -∫ x in interactionDomain Ω lam,
          nonlocalConvDiffOp μ (Ω ∪ interactionDomain Ω lam) μ_field θ α (u t₀) x ∂μ :=
  ⟨hasDerivAt_setIntegral_nonlocalConvDiffOp_eq_zero
      (measurableSet_union_interactionDomain_of_pos Ω hlam) hα μ_field θ hI hu_meas hu_int
      hbound hbound_int hpde hint_prod,
    setIntegral_nonlocalConvDiffOp_eq_neg_interactionDomain hΩ lam hα μ_field θ (u t₀) hint_prod⟩
end

/-! ### Section 6: Effective balance integrand and four-way balance-law equivalence -/

section
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (θ : X → X → H →L[ℝ] H) (μ_field α : X → X → H) (u : X → ℝ)

/-- Effective two-point balance integrand
$u(y)\,\gamma_{\mathrm{eff}}(y, x) - u(x)\,\gamma_{\mathrm{eff}}(x, y)$. -/
def effectiveBalanceIntegrand (x y : X) : ℝ :=
  u y * effectiveKernel θ μ_field α y x - u x * effectiveKernel θ μ_field α x y

/-- Definitional expansion of `effectiveBalanceIntegrand`. -/
theorem effectiveBalanceIntegrand_def : effectiveBalanceIntegrand θ μ_field α u =
    fun x y ↦ u y * effectiveKernel θ μ_field α y x - u x * effectiveKernel θ μ_field α x y :=
  by rfl

/-- Pointwise evaluation of `effectiveBalanceIntegrand`. -/
@[simp, grind =] theorem effectiveBalanceIntegrand_apply (x y : X) :
    effectiveBalanceIntegrand θ μ_field α u x y =
      u y * effectiveKernel θ μ_field α y x - u x * effectiveKernel θ μ_field α x y := by rfl

/-- `effectiveBalanceIntegrand` is antisymmetric in $(x, y)$. -/
theorem effectiveBalanceIntegrand_antisym (x y : X) : effectiveBalanceIntegrand θ μ_field α u x y =
    -effectiveBalanceIntegrand θ μ_field α u y x := by
  simp only [effectiveBalanceIntegrand_apply]; ring

/-- Integrating `effectiveBalanceIntegrand` over $y \in S$ recovers `nonlocalConvDiffOp`. -/
theorem setIntegral_effectiveBalanceIntegrand_eq_nonlocalConvDiffOp [MeasurableSpace X]
    (μ : Measure X) (S : Set X) {α : X → X → H} (hα : IsAntisymKernel α) (μ_field : X → X → H)
    (θ : X → X → H →L[ℝ] H) (u : X → ℝ) (x : X) :
    ∫ y in S, effectiveBalanceIntegrand θ μ_field α u x y ∂μ =
      nonlocalConvDiffOp μ S μ_field θ α u x := by
  simpa only [effectiveBalanceIntegrand_apply, ← confinedMasterOp_apply] using
    (nonlocalConvDiffOp_eq_confinedMasterOp μ S hα μ_field θ u x).symm
end
section
variable {X H : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Four-way characterization of nonlocal balance laws** for `effectiveBalanceIntegrand`. -/
theorem effectiveBalanceIntegrand_balanceLaw_tfae (θ : X → X → H →L[ℝ] H)
    (μ_field α : X → X → H) (u : X → ℝ) {μ : Measure X} [SigmaFinite μ] [NullSingletonClass μ]
    (hψ : Integrable (Function.uncurry (effectiveBalanceIntegrand θ μ_field α u)) (μ.prod μ)) :
    List.TFAE [IsAntisymBalanceIntegrand μ (effectiveBalanceIntegrand θ μ_field α u),
      HasNoSelfInteraction μ (effectiveBalanceIntegrand θ μ_field α u),
      SatisfiesActionReaction μ (effectiveBalanceIntegrand θ μ_field α u),
      IsAdditiveInteraction μ (effectiveBalanceIntegrand θ μ_field α u)] := balanceLaw_tfae hψ

/-- **Restricted four-way characterization of nonlocal balance laws** on $S \subseteq X$. -/
theorem effectiveBalanceIntegrand_balanceLaw_tfae_restrict (θ : X → X → H →L[ℝ] H)
    (μ_field α : X → X → H) (u : X → ℝ) {μ : Measure X} [SigmaFinite μ] [NullSingletonClass μ]
    (S : Set X) (hψ : IntegrableOn (Function.uncurry (effectiveBalanceIntegrand θ μ_field α u))
      (S ×ˢ S) (μ.prod μ)) :
    List.TFAE [IsAntisymBalanceIntegrand (μ.restrict S) (effectiveBalanceIntegrand θ μ_field α u),
      HasNoSelfInteraction (μ.restrict S) (effectiveBalanceIntegrand θ μ_field α u),
      SatisfiesActionReaction (μ.restrict S) (effectiveBalanceIntegrand θ μ_field α u),
      IsAdditiveInteraction (μ.restrict S) (effectiveBalanceIntegrand θ μ_field α u)] := by
  have : NullSingletonClass (μ.restrict S) :=
    ⟨fun x ↦ le_zero_iff.mp ((Measure.restrict_apply_le S {x}).trans_eq (measure_singleton x))⟩
  rw [IntegrableOn, ← Measure.prod_restrict] at hψ; exact balanceLaw_tfae hψ
end

/-! ### Formalization note 3: Unconfined balance-law items 2 and 4 -/

/-- **Counterexample (literal balance-law item 2 fails without inner confinement).** -/
theorem not_balance_item2_of_balance_law :
    let Ω : Set ℝ := Ioo 0 1; let α : ℝ → ℝ → ℝ := fun x y ↦ max 0 (1 - |x - y|) * (y - x)
    let θ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let μ_field : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let u : ℝ → ℝ := fun x ↦ max 0 (1 / 2 - |x - 3 / 2|)
    let ψ : ℝ → ℝ → ℝ := effectiveBalanceIntegrand θ μ_field α u
    IsAntisymKernel α ∧ IsFiniteRangeKernel α 1 ∧ IsAntisymBalanceIntegrand volume ψ ∧
      HasNoSelfInteraction volume ψ ∧ SatisfiesActionReaction volume ψ ∧
      IsAdditiveInteraction volume ψ ∧
      0 < ∫ x in Ω, nonlocalDiv volume α (nonlocalFlux μ_field θ α u) x ∂volume ∧
      ∫ x in Ω, nonlocalDiv volume α (nonlocalFlux μ_field θ α u) x ∂volume ≠ 0 := by
  dsimp only; let Ω : Set ℝ := Ioo 0 1; let α : ℝ → ℝ → ℝ := hatKernel
  let θ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  let μ_field : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let u : ℝ → ℝ := tentFn (3 / 2) (1 / 2)
  let ψ : ℝ → ℝ → ℝ := effectiveBalanceIntegrand θ μ_field α u
  have hα := hatKernel_antisym; have hfr := hatKernel_finiteRange
  have hu_supp : ∀ t, t ∉ Ioo (1 : ℝ) 2 → u t = 0 := fun _ ht ↦
    tentFn_eq_zero fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    have hker : Continuous (Function.uncurry (effectiveKernel θ μ_field α)) := by
      rw [show Function.uncurry (effectiveKernel θ μ_field α) =
        fun z : ℝ × ℝ ↦ 2 * (α z.1 z.2) ^ 2 from funext fun ⟨x, y⟩ ↦ by
          simp only [Function.uncurry_def, effectiveKernel_apply, θ, μ_field, add_apply,
            ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial]; ring]
      exact continuous_const.mul (hatKernel_continuous.pow 2)
    exact (((tentFn_continuous (3 / 2) (1 / 2)).comp continuous_snd).mul
      (hker.comp continuous_swap)).sub
      (((tentFn_continuous (3 / 2) (1 / 2)).comp continuous_fst).mul hker)
  have hψ_supp : ∀ z : ℝ × ℝ, z ∉ Icc (0 : ℝ) 3 ×ˢ Icc (0 : ℝ) 3 →
      Function.uncurry ψ z = 0 := fun z hz ↦ by
    have hterm : ∀ a b : ℝ, (a ∉ Icc (0 : ℝ) 3 ∨ b ∉ Icc (0 : ℝ) 3) →
        u b * effectiveKernel θ μ_field α b a = 0 := by
      rintro a b (ha | hb)
      · by_cases hb12 : b ∈ Ioo (1 : ℝ) 2
        · simp only [mem_Icc, not_and_or, not_le] at ha
          have hd : 1 ≤ |b - a| := by
            rcases ha with ha0 | ha3 <;> [exact le_trans (by linarith [hb12.1]) (le_abs_self _);
              exact le_trans (by linarith [hb12.2]) (neg_le_abs _)]
          simp [effectiveKernel_apply, θ, μ_field, α, hatKernel,
            max_eq_left (by linarith : 1 - |b - a| ≤ 0)]
        · rw [hu_supp b hb12, zero_mul]
      · rw [hu_supp b fun h ↦ hb ⟨by linarith [h.1], by linarith [h.2]⟩, zero_mul]
    simp only [Function.uncurry_def, ψ, effectiveBalanceIntegrand_apply, mem_prod, not_and_or]
      at hz ⊢
    rcases hz with hz1 | hz2 <;>
      [rw [hterm z.1 z.2 (Or.inl hz1), hterm z.2 z.1 (Or.inr hz1), sub_self];
       rw [hterm z.1 z.2 (Or.inr hz2), hterm z.2 z.1 (Or.inl hz2), sub_self]]
  have hψ_int := integrable_of_cont_box 0 3 hψ_cont hψ_supp
  have hbal1 : IsAntisymBalanceIntegrand volume ψ :=
    .of_forall fun z ↦ effectiveBalanceIntegrand_antisym θ μ_field α u z.1 z.2
  have htfae := effectiveBalanceIntegrand_balanceLaw_tfae θ μ_field α u hψ_int
  have hdiv_eq : ∀ x, nonlocalDiv volume α (nonlocalFlux μ_field θ α u) x = ∫ y, ψ x y ∂volume :=
    fun x ↦ by
      rw [nonlocalDiv_apply, show (fun y ↦ ⟪nonlocalFlux μ_field θ α u x y +
        nonlocalFlux μ_field θ α u y x, α x y⟫_ℝ) = fun y ↦ ψ x y from
        funext fun y ↦ inner_nonlocalFlux_add_eq_effectiveBalance hα μ_field θ u x y]
  have hdiv_int := hψ_int.integral_prod_left.congr (.of_forall fun x ↦ (hdiv_eq x).symm)
  have hΩ_pos : 0 < ∫ x in Ω, nonlocalDiv volume α (nonlocalFlux μ_field θ α u) x ∂volume := by
    have hψ_nn : ∀ x ∈ Ω, ∀ y : ℝ, 0 ≤ ψ x y := fun x hx y ↦ by
      have hux : u x = 0 := hu_supp x fun h ↦ by linarith [hx.2, h.1]
      rw [show ψ x y = u y * (2 * (α y x) ^ 2) by
        simp only [ψ, effectiveBalanceIntegrand_apply, hux, zero_mul, sub_zero,
          effectiveKernel_apply, θ, μ_field, add_apply, ContinuousLinearMap.id_apply,
          RCLike.inner_apply, conj_trivial]; ring]
      exact mul_nonneg (le_max_left _ _) (by positivity)
    have hbox : ∀ x ∈ Icc (3 / 4 : ℝ) (7 / 8),
        (9 / 2048 : ℝ) * (3 / 2 - 5 / 4) ≤
          nonlocalDiv volume α (nonlocalFlux μ_field θ α u) x := fun x hx ↦ by
      rw [hdiv_eq x]; have hxΩ : x ∈ Ω := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hψx_int := integrable_slice_of_cont_box 0 3 hψ_cont hψ_supp x
      linarith [setIntegral_le_integral (s := Icc (5 / 4 : ℝ) (3 / 2)) hψx_int
        (.of_forall (hψ_nn x hxΩ)),
        setIntegral_ge_of_Icc (Icc (5 / 4 : ℝ) (3 / 2)) (5 / 4) (3 / 2) (9 / 2048)
          measurableSet_Icc Subset.rfl (by norm_num) hψx_int.integrableOn
          (fun y _ ↦ hψ_nn x hxΩ y) fun y hy ↦ by
            have hux := hu_supp x fun h ↦ by linarith [hx.2, h.1]
            have huy := tentFn_lower (3 / 2) (1 / 2) y (1 / 4) (1 / 4) (by norm_num)
              (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
            have hhat := hatKernel_lower x y (3 / 8) (3 / 4) (3 / 32) (by norm_num)
              (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2]) (by norm_num)
            have hα_sq : (9 / 1024 : ℝ) ≤ (α y x) ^ 2 := by
              rw [show α y x = -α x y from hα y x]; nlinarith
            rw [show ψ x y = u y * (2 * (α y x) ^ 2) by
              simp only [ψ, effectiveBalanceIntegrand_apply, hux, zero_mul, sub_zero,
                effectiveKernel_apply, θ, μ_field, add_apply, ContinuousLinearMap.id_apply,
                RCLike.inner_apply, conj_trivial]; ring]; nlinarith]
    have hge := setIntegral_ge_of_Icc Ω (3 / 4) (7 / 8) _ measurableSet_Ioo
      (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by norm_num) hdiv_int.integrableOn
      (fun x hx ↦ by rw [hdiv_eq x]; exact integral_nonneg (hψ_nn x hx)) hbox
    linarith [hge, show (0 : ℝ) < (9 / 2048 * (3 / 2 - 5 / 4)) * (7 / 8 - 3 / 4) by norm_num]
  exact ⟨hα, hfr, hbal1, (htfae.out 1 2).mp hbal1, (htfae.out 1 3).mp hbal1,
    (htfae.out 1 4).mp hbal1, hΩ_pos, hΩ_pos.ne'⟩

/-- **Counterexample (literal outer-integral additivity holds even when items 1, 2, and 3 fail).**
-/
theorem balance_item4_holds_while_item1_fails :
    let α : ℝ → ℝ → ℝ := fun x y ↦ (Icc (0 : ℝ) 1).indicator 1 x * (Icc (0 : ℝ) 1).indicator 1 y
    let θ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ 0; let μ_field : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let u : ℝ → ℝ := fun _ ↦ 1
    let ψ : ℝ → ℝ → ℝ := fun x y ↦
      ⟪nonlocalFlux μ_field θ α u x y + nonlocalFlux μ_field θ α u y x, α x y⟫_ℝ
    IsFiniteRangeKernel α 2 ∧ ¬ IsAntisymKernel α ∧ ¬ IsAntisymBalanceIntegrand volume ψ ∧
      ¬ HasNoSelfInteraction volume ψ ∧ ¬ SatisfiesActionReaction volume ψ ∧
      (∀ Ω₁ Ω₂ : Set ℝ, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Disjoint Ω₁ Ω₂ →
        ∫ x in Ω₁ ∪ Ω₂, nonlocalDiv volume α (nonlocalFlux μ_field θ α u) x ∂volume =
          (∫ x in Ω₁, nonlocalDiv volume α (nonlocalFlux μ_field θ α u) x ∂volume) +
            ∫ x in Ω₂, nonlocalDiv volume α (nonlocalFlux μ_field θ α u) x ∂volume) := by
  dsimp only
  let α : ℝ → ℝ → ℝ := fun x y ↦ (Icc (0 : ℝ) 1).indicator 1 x * (Icc (0 : ℝ) 1).indicator 1 y
  let θ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ 0; let μ_field : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let u : ℝ → ℝ := fun _ ↦ 1
  let ψ : ℝ → ℝ → ℝ := fun x y ↦
    ⟪nonlocalFlux μ_field θ α u x y + nonlocalFlux μ_field θ α u y x, α x y⟫_ℝ
  have hfr : IsFiniteRangeKernel α 2 := isFiniteRangeKernel_iff.mpr ⟨by norm_num, fun x y hd ↦ by
    rw [Real.dist_eq] at hd; by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hy : y ∉ Icc (0 : ℝ) 1 := fun hy ↦ by
        have habs : |x - y| ≤ 1 :=
          abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
        linarith
      simp [α, indicator_of_notMem hy]
    · simp [α, indicator_of_notMem hx]⟩
  have hnot_α : ¬ IsAntisymKernel α := fun h ↦ by
    have h0 := h 0 0; have hm : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    dsimp only [α] at h0; rw [indicator_of_mem hm, Pi.one_apply] at h0; linarith
  have hψ_eq : ψ = fun x y ↦
      2 * ((Icc (0 : ℝ) 1).indicator 1 x * (Icc (0 : ℝ) 1).indicator 1 y) := by
    ext x y; simp only [ψ, nonlocalFlux_apply, θ, μ_field, u, zero_apply, sub_zero, one_smul,
      RCLike.inner_apply, conj_trivial, α]
    by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [hx, hy]; ring
  have hind_meas : Measurable ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Icc
  have hψ_int : Integrable (Function.uncurry ψ) (volume.prod volume) := by
    refine integrable_of_bound_compact_box 0 1 2 ?_ (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rw [hψ_eq]; exact (measurable_const.mul ((hind_meas.comp measurable_fst).mul
        (hind_meas.comp measurable_snd))).aestronglyMeasurable
    · rw [Function.uncurry_def, hψ_eq]; simp only [mem_prod, not_and_or] at hz
      rcases hz with hx | hy <;> [simp [indicator_of_notMem hx]; simp [indicator_of_notMem hy]]
    · rw [Function.uncurry_def, hψ_eq]; dsimp only
      rw [indicator_of_mem hz.1, indicator_of_mem hz.2]
      simp only [Pi.one_apply, mul_one, Real.norm_eq_abs]; norm_num
  have hnot2 : ¬ HasNoSelfInteraction volume ψ := fun h ↦ by
    have h01 := h (Icc (0 : ℝ) 1) measurableSet_Icc
    have hin : ∀ x ∈ Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, ψ x y ∂volume = 2 := fun x hx ↦ by
      have hcon : EqOn (fun y ↦ ψ x y) (fun _ ↦ (2 : ℝ)) (Icc (0 : ℝ) 1) := fun y hy ↦ by
        simp [hψ_eq, indicator_of_mem hx, indicator_of_mem hy]
      rw [setIntegral_congr_fun measurableSet_Icc hcon, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc]; norm_num
    rw [setIntegral_congr_fun measurableSet_Icc hin, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc] at h01; norm_num at h01
  have htfae := balanceLaw_tfae hψ_int; have hdiv_int := hψ_int.integral_prod_left
  exact ⟨hfr, hnot_α, fun h1 ↦ hnot2 ((htfae.out 1 2).mp h1), hnot2,
    fun h3 ↦ hnot2 ((htfae.out 3 2).mp h3), fun _ _ _ hΩ₂ hdisj ↦
      setIntegral_union hdisj hΩ₂ hdiv_int.integrableOn hdiv_int.integrableOn⟩

/-- **Asymmetric effective kernel witness**: with antisymmetric finite-range $\alpha$, $\Theta = 0$,
and asymmetric drift $\boldsymbol{\mu}$, $\gamma_{\mathrm{eff}}$ is asymmetric;
`effectiveBalanceIntegrand` satisfies all four balance-law conditions, whereas $u(y)\gamma(y, x)$
fails items 1, 2, and 3 while satisfying outer-integral additivity. -/
theorem asymmetric_effectiveKernel_satisfies_balance_yet_oneSided_fails :
    let α : ℝ → ℝ → ℝ := fun x y ↦ max 0 (1 - |x - y|) * (y - x)
    let θ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ 0
    let μ_field : ℝ → ℝ → ℝ := fun x y ↦
      (Icc (0 : ℝ) (1 / 4)).indicator 1 x * (Icc (1 / 2 : ℝ) 1).indicator 1 y
    let u : ℝ → ℝ := fun _ ↦ 1; let γ : ℝ → ℝ → ℝ := effectiveKernel θ μ_field α
    let ψ_bal : ℝ → ℝ → ℝ := effectiveBalanceIntegrand θ μ_field α u
    let ψ_gain : ℝ → ℝ → ℝ := fun x y ↦ u y * γ y x
    IsAntisymKernel α ∧ IsFiniteRangeKernel α 1 ∧ γ (1 / 8) (3 / 4) ≠ γ (3 / 4) (1 / 8) ∧
      IsAntisymBalanceIntegrand volume ψ_bal ∧ HasNoSelfInteraction volume ψ_bal ∧
      SatisfiesActionReaction volume ψ_bal ∧ IsAdditiveInteraction volume ψ_bal ∧
      ¬ IsAntisymBalanceIntegrand volume ψ_gain ∧ ¬ HasNoSelfInteraction volume ψ_gain ∧
      ¬ SatisfiesActionReaction volume ψ_gain ∧
      (∀ Ω₁ Ω₂ : Set ℝ, MeasurableSet Ω₁ → MeasurableSet Ω₂ → Disjoint Ω₁ Ω₂ →
        ∫ x in Ω₁ ∪ Ω₂, (∫ y, ψ_gain x y ∂volume) ∂volume =
          (∫ x in Ω₁, (∫ y, ψ_gain x y ∂volume) ∂volume) +
            ∫ x in Ω₂, (∫ y, ψ_gain x y ∂volume) ∂volume) := by
  dsimp only; let α : ℝ → ℝ → ℝ := hatKernel; let θ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ 0
  let μ_field : ℝ → ℝ → ℝ := fun x y ↦
    (Icc (0 : ℝ) (1 / 4)).indicator 1 x * (Icc (1 / 2 : ℝ) 1).indicator 1 y
  let u : ℝ → ℝ := fun _ ↦ 1; let γ : ℝ → ℝ → ℝ := effectiveKernel θ μ_field α
  let ψ_bal : ℝ → ℝ → ℝ := effectiveBalanceIntegrand θ μ_field α u
  let ψ_gain : ℝ → ℝ → ℝ := fun x y ↦ u y * γ y x
  have hα := hatKernel_antisym; have hfr := hatKernel_finiteRange
  have hγ_eq : ∀ x y, γ x y = -μ_field x y * α x y := fun x y ↦ by
    simp [γ, effectiveKernel_apply, θ, RCLike.inner_apply, conj_trivial]; ring
  have hγ_asym : γ (1 / 8) (3 / 4) ≠ γ (3 / 4) (1 / 8) := by
    rw [hγ_eq, hγ_eq]; simp only [μ_field, α, hatKernel, indicator_of_mem
      (by norm_num : (1 / 8 : ℝ) ∈ Icc 0 (1 / 4)), indicator_of_mem
      (by norm_num : (3 / 4 : ℝ) ∈ Icc (1 / 2) 1), indicator_of_notMem
      (by norm_num : (3 / 4 : ℝ) ∉ Icc 0 (1 / 4)), Pi.one_apply, mul_one, zero_mul, neg_zero]
    norm_num
  have hγ_meas : Measurable (Function.uncurry γ) := by
    rw [show Function.uncurry γ = fun z : ℝ × ℝ ↦
      -((Icc (0 : ℝ) (1 / 4)).indicator (1 : ℝ → ℝ) z.1 *
        (Icc (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ) z.2) * Function.uncurry α z from
      funext fun z ↦ hγ_eq z.1 z.2]
    exact ((((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Icc).comp measurable_snd)).neg).mul
      hatKernel_continuous.measurable
  have hγ_supp : ∀ z : ℝ × ℝ, z ∉ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → γ z.1 z.2 = 0 := fun z hz ↦ by
    rw [hγ_eq]; simp only [mem_prod, not_and_or] at hz; rcases hz with hx | hy
    · have h1 : z.1 ∉ Icc (0 : ℝ) (1 / 4) := fun h ↦ hx ⟨h.1, by linarith [h.2]⟩
      dsimp only [μ_field]; rw [indicator_of_notMem h1, zero_mul, neg_zero, zero_mul]
    · have h2 : z.2 ∉ Icc (1 / 2 : ℝ) 1 := fun h ↦ hy ⟨by linarith [h.1], h.2⟩
      dsimp only [μ_field]; rw [indicator_of_notMem h2, mul_zero, neg_zero, zero_mul]
  have hγ_bdd : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → |γ a b| ≤ 1 :=
    fun a b ha hb ↦ by
      rw [hγ_eq, abs_mul, abs_neg]
      have hm : |μ_field a b| ≤ 1 := by
        dsimp only [μ_field]; rw [abs_mul]
        exact (mul_le_mul (indicator_Icc_abs_le_one 0 (1 / 4) a)
          (indicator_Icc_abs_le_one (1 / 2) 1 b) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul hm (hatKernel_abs_le_one ha hb) (abs_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
  have hψ_gain_int : Integrable (Function.uncurry ψ_gain) (volume.prod volume) := by
    rw [show Function.uncurry ψ_gain = Function.uncurry γ ∘ Prod.swap by
      ext ⟨x, y⟩; simp [ψ_gain, u]]
    exact integrable_of_bound_compact_box 0 1 1 (hγ_meas.comp measurable_swap).aestronglyMeasurable
      (fun z hz ↦ hγ_supp z.swap fun hm ↦ hz ⟨hm.2, hm.1⟩) (fun z hz ↦ by
        simpa [Function.comp_apply, Function.uncurry_def, Real.norm_eq_abs] using
          hγ_bdd z.2 z.1 hz.2 hz.1)
  have hψ_bal_int : Integrable (Function.uncurry ψ_bal) (volume.prod volume) := by
    rw [show Function.uncurry ψ_bal = fun z : ℝ × ℝ ↦
      Function.uncurry ψ_gain z - Function.uncurry ψ_gain z.swap from funext fun ⟨x, y⟩ ↦ by
        simp only [Function.uncurry_def, ψ_bal, ψ_gain, effectiveBalanceIntegrand_apply, u,
          one_mul, Prod.swap_prod_mk, γ]]
    exact hψ_gain_int.sub hψ_gain_int.swap
  have hbal1 : IsAntisymBalanceIntegrand volume ψ_bal :=
    .of_forall fun z ↦ effectiveBalanceIntegrand_antisym θ μ_field α u z.1 z.2
  have htfae_bal := effectiveBalanceIntegrand_balanceLaw_tfae θ μ_field α u hψ_bal_int
  have hnot_gain2 : ¬ HasNoSelfInteraction volume ψ_gain := fun h ↦ by
    have h01 := h (Icc (0 : ℝ) 1) measurableSet_Icc
    have hneg_nn : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ -ψ_gain x y := fun x _ y _ ↦ by
      simp only [ψ_gain, u, one_mul, hγ_eq]
      by_cases hy : y ∈ Icc (0 : ℝ) (1 / 4) <;> by_cases hx : x ∈ Icc (1 / 2 : ℝ) 1
      · dsimp only [μ_field, α, hatKernel]; rw [indicator_of_mem hy, indicator_of_mem hx]
        simp only [Pi.one_apply, mul_one, neg_mul, one_mul, neg_neg]
        exact mul_nonneg (le_max_left _ _) (by linarith [hy.2, hx.1])
      · dsimp only [μ_field]; rw [indicator_of_notMem hx, mul_zero, neg_zero, zero_mul, neg_zero]
      · dsimp only [μ_field]; rw [indicator_of_notMem hy, zero_mul, neg_zero, zero_mul, neg_zero]
      · dsimp only [μ_field]; rw [indicator_of_notMem hy, zero_mul, neg_zero, zero_mul, neg_zero]
    have hint_out : IntegrableOn (fun x ↦ ∫ y in Icc (0 : ℝ) 1, -ψ_gain x y ∂volume)
        (Icc (0 : ℝ) 1) volume := by
      have hres : IntegrableOn (Function.uncurry fun x y ↦ -ψ_gain x y)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := hψ_gain_int.neg.integrableOn
      rw [IntegrableOn, ← Measure.prod_restrict] at hres; exact hres.integral_prod_left
    have hbox_A : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 4),
        (1 / 16 : ℝ) * (1 / 4 - 0) ≤ ∫ y in Icc (0 : ℝ) 1, -ψ_gain x y ∂volume := fun x hx ↦ by
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hψx_meas : Measurable (fun y ↦ -ψ_gain x y) := by
        rw [show (fun y ↦ -ψ_gain x y) = fun y ↦ -(Function.uncurry γ (y, x)) from
          funext fun y ↦ by simp [ψ_gain, u]]
        exact (hγ_meas.comp (measurable_id.prodMk measurable_const)).neg
      have hψx_int : IntegrableOn (fun y ↦ -ψ_gain x y) (Icc (0 : ℝ) 1) volume :=
        IntegrableOn.of_bound measure_Icc_lt_top hψx_meas.aestronglyMeasurable.restrict 1
          (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ by
            simpa [ψ_gain, u, Real.norm_eq_abs, abs_neg] using hγ_bdd y x hy hx01)
      refine setIntegral_ge_of_Icc (Icc (0 : ℝ) 1) 0 (1 / 4) (1 / 16) measurableSet_Icc
        (fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) (by norm_num) hψx_int (hneg_nn x hx01)
        fun y hy ↦ ?_
      rw [show -ψ_gain x y = hatKernel y x by
        simp only [ψ_gain, u, one_mul, hγ_eq]; dsimp only [μ_field, α, hatKernel]
        rw [indicator_of_mem hy, indicator_of_mem (⟨hx.1, by linarith [hx.2]⟩ :
          x ∈ Icc (1 / 2 : ℝ) 1)]; simp only [Pi.one_apply, mul_one]; ring]
      exact hatKernel_lower y x (1 / 4) (3 / 4) (1 / 16) (by norm_num) (by linarith [hx.1, hy.2])
        (by linarith [hx.2, hy.1]) (by norm_num)
    have hge := setIntegral_ge_of_Icc (Icc (0 : ℝ) 1) (1 / 2) (3 / 4) _ measurableSet_Icc
      (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by norm_num) hint_out
      (fun x hx ↦ setIntegral_nonneg measurableSet_Icc (hneg_nn x hx)) hbox_A
    simp_rw [integral_neg] at hge; linarith
  have htfae_gain := balanceLaw_tfae hψ_gain_int; have hgain_left := hψ_gain_int.integral_prod_left
  exact ⟨hα, hfr, hγ_asym, hbal1, (htfae_bal.out 1 2).mp hbal1, (htfae_bal.out 1 3).mp hbal1,
    (htfae_bal.out 1 4).mp hbal1, fun h1 ↦ hnot_gain2 ((htfae_gain.out 1 2).mp h1), hnot_gain2,
    fun h3 ↦ hnot_gain2 ((htfae_gain.out 3 2).mp h3), fun _ _ _ hΩ₂ hdisj ↦
      setIntegral_union hdisj hΩ₂ hgain_left.integrableOn hgain_left.integrableOn⟩
end NonlocalConvectionDiffusion
end Papers.arxiv_1411_1817
end
