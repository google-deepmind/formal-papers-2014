/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ALzaki Fadlallah, "Linear elliptic system
   with nonlinear boundary conditions without Landesman-Lazer conditions", arXiv:1411.3184 (v1),
   https://arxiv.org/abs/1411.3184. Original paper copyright (c) 2014 ALzaki Fadlallah, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1411_3184.Lemma1

import PaperLib.Analysis.BrouwerDegree.Product
import PaperLib.Analysis.EllipticBoundarySystems.NeumannBoundedness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Resonance Existence for Elliptic Systems with Vanishing Nonlinear Boundary Conditions

Under standard Lean axioms, this module formalizes Section 2 (Theorem 2.1, in the
pure-Neumann resonance case $A = 0$) of ALzaki Fadlallah, *Linear elliptic system with nonlinear
boundary conditions without Landesman-Lazer conditions* (`arXiv:1411.3184v1`, lines 199--277).

## Main declarations

* `Papers.«arxiv-1411.3184».isCompactOperator_systemTraceL`: compactness of the vector-valued
  boundary trace $H^1(\Omega; \mathbb{R}^k) \to L^2(\partial\Omega; \mathbb{R}^k)$.
* `Papers.«arxiv-1411.3184».zeroMeanNeumannInverseL`,
  `Papers.«arxiv-1411.3184».existsUnique_zeroMean_weakNeumann`: continuous linear right inverse
  $K : L^2(\partial\Omega; \mathbb{R}^k) \to H^1(\Omega; \mathbb{R}^k)$ and unique zero-mean weak
  Neumann solvability on $\mathrm{Im}(I - P)$.
* `Papers.«arxiv-1411.3184».linearNeumannSolvable_iff_systemBoundaryMean_eq_zero`: Fredholm
  compatibility criterion ($Lu = \psi$ is solvable if and only if $P\psi = 0$, lines 221--225).
* `Papers.«arxiv-1411.3184».boundaryNemytskii`,
  `Papers.«arxiv-1411.3184».norm_systemTraceEval_boundaryNemytskii_le_ae`,
  `Papers.«arxiv-1411.3184».norm_boundaryNemytskii_le`,
  `Papers.«arxiv-1411.3184».continuous_boundaryNemytskii`: bounded continuous boundary Nemytskii
  operator $N(w)(x) = h(x) - g(w(x))$ on $L^2(\partial\Omega; \mathbb{R}^k)$.
* `Papers.«arxiv-1411.3184».exists_weakSolution_zeroPotential_of_lipschitz`,
  `Papers.«arxiv-1411.3184».theorem_main_zeroPotential`: Theorem 2.1 ($A = 0$ resonance case) on
  preconnected bounded Lipschitz and $C^{m,\gamma}$ domains.

## Source correspondence & formalization notes

Corresponds to `main.tex` (`arXiv:1411.3184v1`, Section 2,
lines 199--277). In lines 224--241, $\ker Q = \mathrm{Im} P \simeq \mathbb{R}^k$ and
$Lu = h \iff Ph = 0$ hold in the pure-Neumann resonance case $A = 0$ formalized here, whereas
coercive potentials under `(A1)`/`(A2)` have trivial kernel (see
`Papers/arxiv-1411.3184/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_3184

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

local notation "EN " m:max => EuclideanSpace ℝ (Fin m)

section LinearNeumann

variable {N k : ℕ}

private def unitBasisVec (j : Fin k) : EN k := WithLp.toLp 2 fun i ↦ if i = j then 1 else 0

private lemma unitBasisVec_apply (j i : Fin k) :
    unitBasisVec j i = if i = j then (1 : ℝ) else 0 := by rfl

private lemma piLp_sum_apply {Y : Type*} [SeminormedAddCommGroup Y] (s : Finset (Fin k))
    (f : Fin k → PiLp 2 (fun _ : Fin k ↦ Y)) (j : Fin k) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma gradient_add_eq {Ω : Opens (EN N)} (u v : W1p volume Ω 2) :
    W1p.gradient (u + v) = W1p.gradient u + W1p.gradient v := by
  rw [← W1p.gradientL_apply (u + v), map_add, W1p.gradientL_apply u, W1p.gradientL_apply v]

private def piLpSingleCLM {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (i : Fin k) :
    Y →L[ℝ] PiLp 2 (fun _ : Fin k ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ if j = i then y else 0)
      map_add' := fun y₁ y₂ ↦ PiLp.ext fun j ↦ by
        change (if j = i then y₁ + y₂ else 0) = (if j = i then y₁ else 0) + if j = i then y₂ else 0
        split_ifs <;> simp
      map_smul' := fun c y ↦ PiLp.ext fun j ↦ by
        change (if j = i then c • y else 0) = c • if j = i then y else 0
        split_ifs <;> simp }
    1 fun y ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      have hs : (∑ j : Fin k, ‖if j = i then y else (0 : Y)‖ ^ 2) =
          ∑ j : Fin k, if j = i then ‖y‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hs, Finset.sum_ite_eq' Finset.univ i]; simp

private def piLpMapCLM {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin k ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin k ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

private lemma restrict_frontier_euclideanSurfaceMeasure (S : Set (EN N)) :
    (euclideanSurfaceMeasure S).restrict (frontier S) = euclideanSurfaceMeasure S := by
  rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
    inter_self]

private lemma integrable_and_integral_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset (Fin k)) {f : Fin k → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hIs, hEs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s); simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hIs, (integral_add hfa hIs).trans (congrArg (∫ x, f a x ∂μ + ·) hEs)⟩

private lemma l2_real_inner_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (g x) (f x))

private lemma integrable_lp_mul_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : Integrable (fun x ↦ f x * g x) μ := by
  simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm (g _)] using
    L2.integrable_inner (𝕜 := ℝ) f g

variable (hN : 0 < N) {Ω : Opens (EN N)} (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N)))

private lemma systemBoundaryMean_systemTraceL_apply (u : SystemH1 Ω k) (i : Fin k) :
    systemBoundaryMean hΩ (systemTraceL hN hΩ u) i =
      boundaryMeanL hN hΩ (frontier (Ω : Set (EN N))) (u i) := by
  rw [systemBoundaryMean_apply, systemTraceL_apply, boundaryMeanL_apply]; congr 1
  exact ((integral_congr_ae
    (partialBoundaryTraceL_ae_eq hN hΩ (frontier (Ω : Set (EN N))) (u i))).trans
    (congrArg (fun μ ↦ ∫ x, (frontierTraceEuclidL hN hΩ (u i) : EN N → ℝ) x ∂μ)
      (restrict_frontier_euclideanSurfaceMeasure (Ω : Set (EN N))))).symm

/-- **Compactness of the vector-valued boundary trace operator**: on any bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^N$ ($0 < N$), `systemTraceL hN hΩ` is a compact linear operator. -/
theorem isCompactOperator_systemTraceL : IsCompactOperator (systemTraceL (k := k) hN hΩ) := by
  have htr := EllipticBoundarySystems.isCompactOperator_frontierTraceEuclidL hN hΩ
  let pL (i : Fin k) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ↦ W1p volume Ω 2) i
  have hsum : (systemTraceL (k := k) hN hΩ : SystemH1 Ω k →L[ℝ] SystemBoundaryL2 Ω k) =
      ∑ i : Fin k, (piLpSingleCLM i).comp ((frontierTraceEuclidL hN hΩ).comp (pL i)) := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun j ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, pL,
      PiLp.proj_apply, piLp_sum_apply]
    change _ = ∑ i : Fin k, if j = i then frontierTraceEuclidL hN hΩ (u i) else 0
    rw [Finset.sum_ite_eq Finset.univ j]; simp [systemTraceL_apply]
  rw [hsum]
  have hmem : ∀ s : Finset (Fin k), IsCompactOperator (fun u : SystemH1 Ω k ↦
      (∑ i ∈ s, (piLpSingleCLM i).comp ((frontierTraceEuclidL hN hΩ).comp (pL i))) u) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      convert isCompactOperator_zero (M₁ := SystemH1 Ω k) (M₂ := SystemBoundaryL2 Ω k) using 1
      funext u; simp
    | insert a s ha ih =>
      convert ((htr.comp_clm (pL a)).clm_comp (piLpSingleCLM a)).add ih using 1
      funext u; simp [Finset.sum_insert ha]
  exact hmem Finset.univ

variable (hconn : IsPreconnected (Ω : Set (EN N))) (hne : (Ω : Set (EN N)).Nonempty)
include hconn hne

private def scalarNeumannSolveL :
    Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EN N))) →L[ℝ] W1p volume Ω 2 :=
  have hσ_pos := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  (isCoercive_meanAugmentedEnergyForm hN hΩ (frontier (Ω : Set (EN N))) hconn
    hσ_pos).solutionOfFunctional.comp
    ((innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (frontierTraceEuclidL hN hΩ))

private lemma scalarNeumannSolveL_aug_eq
    (φ : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EN N)))) (v : W1p volume Ω 2) :
    meanAugmentedEnergyForm hN hΩ (frontier (Ω : Set (EN N)))
        (scalarNeumannSolveL hN hΩ hconn hne φ) v =
      ∫ x, φ x * (frontierTraceEuclidL hN hΩ v : EN N → ℝ) x
        ∂euclideanSurfaceMeasure (Ω : Set (EN N)) := by
  have hσ_pos := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  exact ((isCoercive_meanAugmentedEnergyForm hN hΩ (frontier (Ω : Set (EN N))) hconn
    hσ_pos).apply_solutionOfFunctional_eq
    (((innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) (frontierTraceEuclidL hN hΩ)) φ)
    v).trans (l2_real_inner_eq_integral φ (frontierTraceEuclidL hN hΩ v))

/-- Continuous linear zero-mean Neumann right inverse
$K : L^2(\partial\Omega; \mathbb{R}^k) \to H^1(\Omega; \mathbb{R}^k)$ sending $\psi$ to the unique
zero-boundary-mean weak solution of $-\Delta u = 0$ in $\Omega$, $\partial_\nu u = (I - P)\psi$ on
$\partial\Omega$ (`arXiv:1411.3184v1`, lines 230--235). -/
def zeroMeanNeumannInverseL : SystemBoundaryL2 Ω k →L[ℝ] SystemH1 Ω k :=
  (piLpMapCLM (k := k) (scalarNeumannSolveL hN hΩ hconn hne)).comp
    (ContinuousLinearMap.id ℝ (SystemBoundaryL2 Ω k) -
      (constSystemBoundaryL2 (k := k) hN hΩ).comp (systemBoundaryMean (k := k) hΩ))

private lemma boundaryMeanL_zeroMeanNeumannInverseL_apply (ψ : SystemBoundaryL2 Ω k) (i : Fin k) :
    boundaryMeanL hN hΩ (frontier (Ω : Set (EN N)))
      (zeroMeanNeumannInverseL hN hΩ hconn hne ψ i) = 0 := by
  let S : Set (EN N) := Ω; let σ := euclideanSurfaceMeasure S
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hfin : volume S < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hσ_pos : 0 < σ (frontier S) :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  have hS_pos : 0 < (σ (frontier S)).toReal := ENNReal.toReal_pos hσ_pos.ne' (measure_lt_top _ _).ne
  let ψ₀ := ψ - constSystemBoundaryL2 hN hΩ (systemBoundaryMean hΩ ψ)
  have hmean_ψ₀ : systemBoundaryMean hΩ ψ₀ i = 0 := by
    have hp : systemBoundaryMean hΩ ψ₀ = 0 := by
      rw [map_sub, constSystemBoundaryL2_eq_systemTraceL,
        systemBoundaryMean_systemTraceL_constSystemH1 hN hΩ hne, sub_self]
    rw [hp, PiLp.zero_apply]
  rw [systemBoundaryMean_apply, mul_eq_zero] at hmean_ψ₀
  have hint_ψ₀ := hmean_ψ₀.resolve_left (inv_ne_zero hS_pos.ne')
  have haug := scalarNeumannSolveL_aug_eq hN hΩ hconn hne (ψ₀ i) (constW1p hfin 1)
  rw [meanAugmentedEnergyForm_apply, gradient_constW1p hfin 1, inner_zero_right, zero_add,
    boundaryMeanL_constW1p hN hΩ _ hσ_pos hfin 1, mul_one] at haug
  have h1 : (fun x ↦ (ψ₀ i : EN N → ℝ) x *
      (frontierTraceEuclidL hN hΩ (constW1p hfin 1) : EN N → ℝ) x) =ᵐ[σ]
      fun x ↦ (ψ₀ i : EN N → ℝ) x :=
    (frontierTraceEuclidL_constW1p_ae hN hΩ hfin (1 : ℝ)).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, mul_one]
  exact haug.trans ((integral_congr_ae h1).trans hint_ψ₀)

/-- Every value of `zeroMeanNeumannInverseL` has zero boundary mean on $\partial\Omega$. -/
@[simp]
theorem systemBoundaryMean_zeroMeanNeumannInverseL (ψ : SystemBoundaryL2 Ω k) :
    systemBoundaryMean hΩ (systemTraceL hN hΩ (zeroMeanNeumannInverseL hN hΩ hconn hne ψ)) = 0 := by
  ext i; rw [systemBoundaryMean_systemTraceL_apply, PiLp.zero_apply]
  exact boundaryMeanL_zeroMeanNeumannInverseL_apply hN hΩ hconn hne ψ i

/-- Componentwise weak Neumann equation satisfied by `zeroMeanNeumannInverseL`. -/
theorem gradient_inner_zeroMeanNeumannInverseL_component
    (ψ : SystemBoundaryL2 Ω k) (i : Fin k) (v : W1p volume Ω 2) :
    ⟪W1p.gradient (zeroMeanNeumannInverseL hN hΩ hconn hne ψ i), W1p.gradient v⟫_ℝ =
      ∫ x, ((ψ - constSystemBoundaryL2 hN hΩ (systemBoundaryMean hΩ ψ)) i :
          EuclideanSpace ℝ (Fin N) → ℝ) x *
        (frontierTraceEuclidL hN hΩ v : EuclideanSpace ℝ (Fin N) → ℝ) x
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  have haug := scalarNeumannSolveL_aug_eq hN hΩ hconn hne
    ((ψ - constSystemBoundaryL2 hN hΩ (systemBoundaryMean hΩ ψ)) i) v
  have hm0 := boundaryMeanL_zeroMeanNeumannInverseL_apply hN hΩ hconn hne ψ i
  change boundaryMeanL hN hΩ (frontier (Ω : Set (EN N)))
    (scalarNeumannSolveL hN hΩ hconn hne
      ((ψ - constSystemBoundaryL2 hN hΩ (systemBoundaryMean hΩ ψ)) i)) = 0 at hm0
  rwa [meanAugmentedEnergyForm_apply, hm0, zero_mul, add_zero] at haug

/-- System variational identity satisfied by `zeroMeanNeumannInverseL`. -/
theorem weakNeumann_zeroMeanNeumannInverseL (ψ : SystemBoundaryL2 Ω k) (v : SystemH1 Ω k) :
    (∑ i : Fin k,
        ⟪W1p.gradient (zeroMeanNeumannInverseL hN hΩ hconn hne ψ i), W1p.gradient (v i)⟫_ℝ) =
      ∫ x, ∑ i : Fin k,
        ((ψ - constSystemBoundaryL2 hN hΩ (systemBoundaryMean hΩ ψ)) i :
            EuclideanSpace ℝ (Fin N) → ℝ) x *
          (frontierTraceEuclidL hN hΩ (v i) : EuclideanSpace ℝ (Fin N) → ℝ) x
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  simp_rw [gradient_inner_zeroMeanNeumannInverseL_component hN hΩ hconn hne ψ _ (v _)]
  exact (integrable_and_integral_sum Finset.univ fun i _ ↦
    integrable_lp_mul_lp ((ψ - constSystemBoundaryL2 hN hΩ (systemBoundaryMean hΩ ψ)) i)
      (frontierTraceEuclidL hN hΩ (v i))).2.symm

/-- **Existence and uniqueness of the zero-boundary-mean weak Neumann solution**
(`arXiv:1411.3184v1`, lines 230--232): `zeroMeanNeumannInverseL hN hΩ hconn hne ψ` is the unique
zero-mean weak solution for $(I - P)\psi$. -/
theorem existsUnique_zeroMean_weakNeumann (ψ : SystemBoundaryL2 Ω k) :
    ∃! u : SystemH1 Ω k,
      systemBoundaryMean hΩ (systemTraceL hN hΩ u) = 0 ∧
        ∀ v : SystemH1 Ω k,
          (∑ i : Fin k, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ) =
            ∫ x, ∑ i : Fin k,
              ((ψ - constSystemBoundaryL2 hN hΩ (systemBoundaryMean hΩ ψ)) i :
                  EuclideanSpace ℝ (Fin N) → ℝ) x *
                (frontierTraceEuclidL hN hΩ (v i) : EuclideanSpace ℝ (Fin N) → ℝ) x
              ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  have hu₀_mean := systemBoundaryMean_zeroMeanNeumannInverseL hN hΩ hconn hne ψ
  have hu₀_weak := weakNeumann_zeroMeanNeumannInverseL hN hΩ hconn hne ψ
  generalize zeroMeanNeumannInverseL hN hΩ hconn hne ψ = u₀ at hu₀_mean hu₀_weak
  refine ⟨u₀, ⟨hu₀_mean, hu₀_weak⟩, fun u ⟨hu_mean, hu_weak⟩ ↦ PiLp.ext fun i ↦ ?_⟩
  let S : Set (EN N) := Ω
  have hσ_pos := euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  obtain ⟨cm, hcm_pos, hcm⟩ := isCoercive_meanAugmentedEnergyForm hN hΩ (frontier S) hconn hσ_pos
  have hgrad_sum : ∑ j : Fin k, ‖W1p.gradient ((u - u₀) j)‖ ^ 2 = 0 := by
    have hsub := sub_eq_zero.mpr ((hu_weak (u - u₀)).trans (hu₀_weak (u - u₀)).symm)
    rw [← Finset.sum_sub_distrib] at hsub
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsub
    have hgj : W1p.gradient ((u - u₀) j) = W1p.gradient (u j) - W1p.gradient (u₀ j) := by
      change W1p.gradient (u j - u₀ j) = _
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    rw [← real_inner_self_eq_norm_sq, hgj, inner_sub_left]
  have hgrad0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    hgrad_sum i (Finset.mem_univ i)
  have hmean_d : boundaryMeanL hN hΩ (frontier S) ((u - u₀) i) = 0 := by
    change boundaryMeanL hN hΩ (frontier S) (u i - u₀ i) = 0
    rw [map_sub, ← systemBoundaryMean_systemTraceL_apply, ← systemBoundaryMean_systemTraceL_apply,
      hu_mean, hu₀_mean, PiLp.zero_apply, sub_self]
  have hco := hcm ((u - u₀) i)
  rw [meanAugmentedEnergyForm_self, hgrad0, hmean_d, zero_pow two_ne_zero, add_zero] at hco
  refine sub_eq_zero.mp ?_; by_contra hne0
  have hpos : 0 < ‖(u - u₀) i‖ := norm_pos_iff.mpr hne0
  linarith [mul_pos (mul_pos hcm_pos hpos) hpos]

/-- **Fredholm compatibility for the pure-Neumann linear system** (`arXiv:1411.3184v1`, lines
221--225): $-\Delta u = 0$ in $\Omega$, $\partial_\nu u = \psi$ on $\partial\Omega$ admits a weak
solution $u \in H^1(\Omega; \mathbb{R}^k)$ if and only if $P\psi = 0$. -/
theorem linearNeumannSolvable_iff_systemBoundaryMean_eq_zero (ψ : SystemBoundaryL2 Ω k) :
    (∃ u : SystemH1 Ω k, ∀ v : SystemH1 Ω k,
      (∑ i : Fin k, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ) =
        ∫ x, ∑ i : Fin k,
          (ψ i : EuclideanSpace ℝ (Fin N) → ℝ) x *
            (frontierTraceEuclidL hN hΩ (v i) : EuclideanSpace ℝ (Fin N) → ℝ) x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) ↔
      systemBoundaryMean hΩ ψ = 0 := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EN N))
  have hfin : volume (Ω : Set (EN N)) < ⊤ := (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  refine ⟨?_, fun h0 ↦ ⟨zeroMeanNeumannInverseL hN hΩ hconn hne ψ, fun v ↦ by
    have hw := weakNeumann_zeroMeanNeumannInverseL hN hΩ hconn hne ψ v
    have hψ : ψ - constSystemBoundaryL2 hN hΩ (systemBoundaryMean hΩ ψ) = ψ := by
      rw [h0, map_zero, sub_zero]
    rwa [hψ] at hw⟩⟩
  rintro ⟨u, hu⟩; ext j; rw [systemBoundaryMean_apply, PiLp.zero_apply]
  have hlhs : (∑ i : Fin k,
      ⟪W1p.gradient (u i), W1p.gradient (constSystemH1 hΩ (unitBasisVec j) i)⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [constSystemH1_apply, gradient_constW1p, inner_zero_right]
  have hae : ∀ i : Fin k, ∀ᵐ x ∂σ,
      (frontierTraceEuclidL hN hΩ (constSystemH1 hΩ (unitBasisVec j) i) : EN N → ℝ) x =
        unitBasisVec j i := fun i ↦ by
    rw [constSystemH1_apply]; exact frontierTraceEuclidL_constW1p_ae hN hΩ hfin (unitBasisVec j i)
  have hrhs : ∫ x, (∑ i : Fin k, (ψ i : EN N → ℝ) x *
        (frontierTraceEuclidL hN hΩ (constSystemH1 hΩ (unitBasisVec j) i) : EN N → ℝ) x) ∂σ =
      ∫ x, (ψ j : EN N → ℝ) x ∂σ := by
    refine integral_congr_ae ((eventually_all.mpr hae).mono fun x hx ↦ ?_)
    have hterm : ∀ i : Fin k, (ψ i : EN N → ℝ) x *
          (frontierTraceEuclidL hN hΩ (constSystemH1 hΩ (unitBasisVec j) i) : EN N → ℝ) x =
        if i = j then (ψ j : EN N → ℝ) x else 0 := fun i ↦ by
      rw [hx i, unitBasisVec_apply]; split_ifs with hij <;> [subst hij; skip] <;> ring
    simp_rw [hterm, Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ, ite_true]
  rw [hrhs.symm.trans ((hu (constSystemH1 hΩ (unitBasisVec j))).symm.trans hlhs), mul_zero]

end LinearNeumann

section BoundaryNemytskii

variable {N k : ℕ} {Ω : Opens (EN N)}

private lemma systemTraceEval_eq_sum_unitBasisVec (w : SystemBoundaryL2 Ω k) (x : EN N) :
    systemTraceEval w x = ∑ i : Fin k, ((w i : EN N → ℝ) x) • unitBasisVec i := by
  refine PiLp.ext fun j ↦ ?_; rw [systemTraceEval_apply, piLp_sum_apply]
  have hterm : ∀ i : Fin k, (((w i : EN N → ℝ) x) • unitBasisVec i) j =
      if j = i then (w j : EN N → ℝ) x else 0 := fun i ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, unitBasisVec_apply]
    split_ifs with hji <;> [subst hji; skip] <;> simp
  simp_rw [hterm, Finset.sum_ite_eq Finset.univ j, Finset.mem_univ, ite_true]

private lemma aestronglyMeasurable_systemTraceEval (w : SystemBoundaryL2 Ω k) :
    AEStronglyMeasurable (systemTraceEval w) (euclideanSurfaceMeasure (Ω : Set (EN N))) := by
  rw [show systemTraceEval w = fun x ↦ ∑ i : Fin k, ((w i : EN N → ℝ) x) • unitBasisVec i from
    funext (systemTraceEval_eq_sum_unitBasisVec w)]
  have hsum : ∀ s : Finset (Fin k), AEStronglyMeasurable
      (fun x ↦ ∑ i ∈ s, ((w i : EN N → ℝ) x) • unitBasisVec i)
      (euclideanSurfaceMeasure (Ω : Set (EN N))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; exact ((Lp.aestronglyMeasurable (w a)).smul_const _).add ih
  exact hsum Finset.univ

private lemma systemTraceEval_sub_ae (z₁ z₂ : SystemBoundaryL2 Ω k) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EN N)),
      systemTraceEval (z₁ - z₂) x = systemTraceEval z₁ x - systemTraceEval z₂ x := by
  filter_upwards [eventually_all.mpr fun i ↦ Lp.coeFn_sub (z₁ i) (z₂ i)] with x hx
  refine PiLp.ext fun i ↦ ?_
  rw [PiLp.sub_apply, systemTraceEval_apply, systemTraceEval_apply, systemTraceEval_apply]
  exact hx i

private lemma systemTraceEval_add_smul_ae (z₁ z₂ : SystemBoundaryL2 Ω k) (t : ℝ) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EN N)),
      systemTraceEval (z₁ + t • z₂) x = systemTraceEval z₁ x + t • systemTraceEval z₂ x := by
  have hc : ∀ i : Fin k, ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EN N)),
      ((z₁ + t • z₂) i : EN N → ℝ) x = (z₁ i : EN N → ℝ) x + t * (z₂ i : EN N → ℝ) x := fun i ↦ by
    filter_upwards [Lp.coeFn_add (z₁ i) ((t • z₂) i), Lp.coeFn_smul t (z₂ i)] with x hx1 hx2
    rw [PiLp.add_apply]; exact hx1.trans (congrArg ((z₁ i : EN N → ℝ) x + ·) hx2)
  filter_upwards [eventually_all.mpr hc] with x hx
  refine PiLp.ext fun i ↦ ?_
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, systemTraceEval_apply, systemTraceEval_apply,
    systemTraceEval_apply]
  exact hx i

private lemma integral_norm_systemTraceEval_sq (w : SystemBoundaryL2 Ω k) :
    ∫ x, ‖systemTraceEval w x‖ ^ 2 ∂euclideanSurfaceMeasure (Ω : Set (EN N)) = ‖w‖ ^ 2 := by
  have hpt : ∀ x, ‖systemTraceEval w x‖ ^ 2 = ∑ i : Fin k, ‖(w i : EN N → ℝ) x‖ ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp_rw [systemTraceEval_apply]
  simp_rw [hpt]
  rw [(integrable_and_integral_sum Finset.univ fun i _ ↦ (Lp.memLp (w i)).norm.integrable_sq).2,
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, l2_real_inner_eq_integral]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_eq_abs, sq_abs, sq])

variable (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N)))
include hΩ

private lemma norm_systemBoundaryL2_le_of_ae_norm_le {w : SystemBoundaryL2 Ω k} {B : ℝ}
    (hB : 0 ≤ B)
    (hae : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EN N)), ‖systemTraceEval w x‖ ≤ B) :
    ‖w‖ ≤ Real.sqrt (euclideanSurfaceMeasure (Ω : Set (EN N)) univ).toReal * B := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EN N))
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← integral_norm_systemTraceEval_sq w, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hint_w : Integrable (fun x ↦ ‖systemTraceEval w x‖ ^ 2) σ := by
    have hpt : ∀ x, ‖systemTraceEval w x‖ ^ 2 = ∑ i : Fin k, ‖(w i : EN N → ℝ) x‖ ^ 2 := fun x ↦ by
      rw [PiLp.norm_sq_eq_of_L2]; simp_rw [systemTraceEval_apply]
    simp_rw [hpt]
    exact (integrable_and_integral_sum Finset.univ fun i _ ↦ (Lp.memLp (w i)).norm.integrable_sq).1
  exact (integral_mono_ae hint_w (integrable_const (B ^ 2))
    (hae.mono fun _ hx ↦ pow_le_pow_left₀ (norm_nonneg _) hx 2)).trans_eq
    (by rw [integral_const, Measure.real_def, smul_eq_mul])

variable {g : EN k → EN k} (hg_cont : Continuous g) (hg_bdd : ∃ M_g : ℝ, ∀ z, ‖g z‖ ≤ M_g)
  {h : EN N → EN k} (hh_meas : AEStronglyMeasurable h (euclideanSurfaceMeasure (Ω : Set (EN N))))
  (hh_bdd : ∃ M_h : ℝ, ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EN N)), ‖h x‖ ≤ M_h)
include hg_cont hg_bdd hh_meas hh_bdd

private lemma memLp_nemytskii_coord (w : SystemBoundaryL2 Ω k) (i : Fin k) :
    MemLp (fun x ↦ h x i - g (systemTraceEval w x) i) 2
      (euclideanSurfaceMeasure (Ω : Set (EN N))) := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EN N))
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  refine MemLp.of_bound
    ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).comp_aestronglyMeasurable
      (hh_meas.sub (hg_cont.comp_aestronglyMeasurable (aestronglyMeasurable_systemTraceEval w))))
    (hg_bdd.choose + hh_bdd.choose) ?_
  exact hh_bdd.choose_spec.mono fun x hx ↦ (PiLp.norm_apply_le (h x - g (systemTraceEval w x))
    i).trans ((norm_sub_le _ _).trans (by linarith [hg_bdd.choose_spec (systemTraceEval w x)]))

/-- Bounded boundary Nemytskii operator $N : L^2(\partial\Omega; \mathbb{R}^k) \to
L^2(\partial\Omega; \mathbb{R}^k)$ defined componentwise by $N(w)(x) = h(x) - g(w(x))$
(`arXiv:1411.3184v1`, line 238). -/
def boundaryNemytskii (w : SystemBoundaryL2 Ω k) : SystemBoundaryL2 Ω k :=
  WithLp.toLp 2 fun i ↦ (memLp_nemytskii_coord hΩ hg_cont hg_bdd hh_meas hh_bdd w i).toLp _

/-- Almost-everywhere evaluation formula for `boundaryNemytskii`. -/
theorem systemTraceEval_boundaryNemytskii_ae (w : SystemBoundaryL2 Ω k) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      systemTraceEval (boundaryNemytskii hΩ hg_cont hg_bdd hh_meas hh_bdd w) x =
        h x - g (systemTraceEval w x) := by
  filter_upwards [eventually_all.mpr fun i ↦
    (memLp_nemytskii_coord hΩ hg_cont hg_bdd hh_meas hh_bdd w i).coeFn_toLp] with x hx
  refine PiLp.ext fun i ↦ ?_; rw [systemTraceEval_apply, PiLp.sub_apply]; exact hx i

/-- Uniform $\sigma_\partial$-a.e. $L^\infty$ bound on `boundaryNemytskii`. -/
theorem norm_systemTraceEval_boundaryNemytskii_le_ae {M_h M_g : ℝ}
    (hMh : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖h x‖ ≤ M_h)
    (hMg : ∀ z, ‖g z‖ ≤ M_g) (w : SystemBoundaryL2 Ω k) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ‖systemTraceEval (boundaryNemytskii hΩ hg_cont hg_bdd hh_meas hh_bdd w) x‖ ≤ M_h + M_g := by
  filter_upwards [systemTraceEval_boundaryNemytskii_ae hΩ hg_cont hg_bdd hh_meas hh_bdd w, hMh]
    with x hx hxh
  rw [hx]; exact (norm_sub_le _ _).trans (add_le_add hxh (hMg _))

/-- Uniform $L^2(\partial\Omega; \mathbb{R}^k)$ norm bound on `boundaryNemytskii`. -/
theorem norm_boundaryNemytskii_le {M_h M_g : ℝ} (hM_nn : 0 ≤ M_h + M_g)
    (hMh : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖h x‖ ≤ M_h)
    (hMg : ∀ z, ‖g z‖ ≤ M_g) (w : SystemBoundaryL2 Ω k) :
    ‖boundaryNemytskii hΩ hg_cont hg_bdd hh_meas hh_bdd w‖ ≤
      Real.sqrt (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) univ).toReal *
        (M_h + M_g) :=
  norm_systemBoundaryL2_le_of_ae_norm_le hΩ hM_nn
    (norm_systemTraceEval_boundaryNemytskii_le_ae hΩ hg_cont hg_bdd hh_meas hh_bdd hMh hMg w)

/-- **Continuity of the boundary Nemytskii operator**: $w \mapsto h - g \circ w$ is continuous on
$L^2(\partial\Omega; \mathbb{R}^k)$. -/
theorem continuous_boundaryNemytskii :
    Continuous (boundaryNemytskii hΩ hg_cont hg_bdd hh_meas hh_bdd) := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EN N))
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let B : ℝ := max hh_bdd.choose 0 + max hg_bdd.choose 0
  have hN_ae_bd : ∀ z : SystemBoundaryL2 Ω k, ∀ᵐ x ∂σ,
      ‖systemTraceEval (boundaryNemytskii hΩ hg_cont hg_bdd hh_meas hh_bdd z) x‖ ≤ B := fun z ↦
    norm_systemTraceEval_boundaryNemytskii_le_ae hΩ hg_cont hg_bdd hh_meas hh_bdd
      (hh_bdd.choose_spec.mono fun _ hx ↦ hx.trans (le_max_left _ _))
      (fun z' ↦ (hg_bdd.choose_spec z').trans (le_max_left _ _)) z
  have hN_eval := systemTraceEval_boundaryNemytskii_ae hΩ hg_cont hg_bdd hh_meas hh_bdd
  generalize boundaryNemytskii hΩ hg_cont hg_bdd hh_meas hh_bdd = N_op at hN_ae_bd hN_eval ⊢
  refine SeqContinuous.continuous fun u w huw ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hfinset : ∀ s : Finset (Fin k), ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ i ∈ s, ∀ᵐ x ∂σ,
      Tendsto (fun m ↦ (u (ns (ms m)) i : EN N → ℝ) x) atTop (𝓝 ((w i : EN N → ℝ) x)) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
    | insert a s ha ih =>
      obtain ⟨ms₁, hm₁, hae₁⟩ := ih
      have hua : Tendsto (fun n ↦ u (ns (ms₁ n)) a) atTop (𝓝 (w a)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin k ↦ Lp ℝ 2 σ) a).tendsto w).comp
          ((huw.comp hns).comp hm₁.tendsto_atTop)
      obtain ⟨ms₂, hm₂, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp hua).exists_seq_tendsto_ae
      refine ⟨ms₁ ∘ ms₂, hm₁.comp hm₂, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hae₂
      · exact (hae₁ i his).mono fun _ hx ↦ hx.comp hm₂.tendsto_atTop
  obtain ⟨ms, _, hms_coord⟩ := hfinset Finset.univ
  have hms_ae : ∀ᵐ x ∂σ,
      Tendsto (fun m ↦ systemTraceEval (u (ns (ms m))) x) atTop (𝓝 (systemTraceEval w x)) := by
    filter_upwards [eventually_all.mpr fun i ↦ hms_coord i (Finset.mem_univ i)] with x hx
    simp_rw [systemTraceEval_eq_sum_unitBasisVec]
    have hs : ∀ s : Finset (Fin k), Tendsto (fun m ↦ ∑ i ∈ s, ((u (ns (ms m)) i : EN N → ℝ) x) •
        unitBasisVec i) atTop (𝓝 (∑ i ∈ s, ((w i : EN N → ℝ) x) • unitBasisVec i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact ((hx a).smul_const _).add ih
    exact hs Finset.univ
  refine ⟨ms, ?_⟩
  let q : ℕ → SystemBoundaryL2 Ω k := fun m ↦ N_op (u (ns (ms m))) - N_op w
  have hq_eval : ∀ᵐ x ∂σ, ∀ m : ℕ,
      systemTraceEval (q m) x =
        g (systemTraceEval w x) - g (systemTraceEval (u (ns (ms m))) x) := by
    rw [ae_all_iff]; intro m
    filter_upwards [systemTraceEval_sub_ae (N_op (u (ns (ms m)))) (N_op w),
      hN_eval (u (ns (ms m))), hN_eval w] with x h1 h2 h3; rw [h1, h2, h3]; abel
  have hq_bd : ∀ m : ℕ, ∀ᵐ x ∂σ, ‖‖systemTraceEval (q m) x‖ ^ 2‖ ≤ (2 * B) ^ 2 := fun m ↦ by
    filter_upwards [systemTraceEval_sub_ae (N_op (u (ns (ms m)))) (N_op w),
      hN_ae_bd (u (ns (ms m))), hN_ae_bd w] with x h1 h2 h3
    rw [Real.norm_of_nonneg (sq_nonneg _), h1]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  have hq_lim : ∀ᵐ x ∂σ, Tendsto (fun m ↦ ‖systemTraceEval (q m) x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hms_ae, hq_eval] with x hx hqx
    have hsub := (tendsto_const_nhds (x := g (systemTraceEval w x))).sub
      ((hg_cont.tendsto (systemTraceEval w x)).comp hx)
    rw [sub_self] at hsub
    have hsq : Tendsto (fun m ↦ ‖g (systemTraceEval w x) -
        g (systemTraceEval (u (ns (ms m))) x)‖ ^ 2) atTop (𝓝 0) := by simpa using (hsub.norm).pow 2
    exact hsq.congr fun m ↦ by rw [hqx m]
  have hint := tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * B) ^ 2)
    (fun m ↦ ((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
      (aestronglyMeasurable_systemTraceEval (q m))) (integrable_const _) hq_bd hq_lim
  rw [integral_zero] at hint
  have hsqrt := (hint.congr fun m ↦ integral_norm_systemTraceEval_sq (q m)).sqrt
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg (q m)))

private lemma systemBoundaryMean_boundaryNemytskii_eq
    (hh_mean : ∫ x, h x ∂euclideanSurfaceMeasure (Ω : Set (EN N)) = 0)
    (w : SystemBoundaryL2 Ω k) :
    systemBoundaryMean hΩ (boundaryNemytskii hΩ hg_cont hg_bdd hh_meas hh_bdd w) =
      -((euclideanSurfaceMeasure (Ω : Set (EN N)) (frontier (Ω : Set (EN N)))).toReal⁻¹ •
        ∫ x, g (systemTraceEval w x) ∂euclideanSurfaceMeasure (Ω : Set (EN N))) := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EN N))
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hh_int : Integrable h σ := Integrable.of_bound hh_meas hh_bdd.choose hh_bdd.choose_spec
  have hg_int : Integrable (fun x ↦ g (systemTraceEval w x)) σ :=
    Integrable.of_bound (hg_cont.comp_aestronglyMeasurable (aestronglyMeasurable_systemTraceEval w))
      hg_bdd.choose (Eventually.of_forall fun _ ↦ hg_bdd.choose_spec _)
  ext i; rw [systemBoundaryMean_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  have hint_eq : ∫ x, (boundaryNemytskii hΩ hg_cont hg_bdd hh_meas hh_bdd w i : EN N → ℝ) x ∂σ =
      ∫ x, (h x i - g (systemTraceEval w x) i) ∂σ :=
    integral_congr_ae ((systemTraceEval_boundaryNemytskii_ae hΩ hg_cont hg_bdd hh_meas hh_bdd
      w).mono fun _ hx ↦ by
      have hi := congrArg (fun z : EN k ↦ z i) hx
      rwa [systemTraceEval_apply, PiLp.sub_apply] at hi)
  let piL : EN k →L[ℝ] ℝ := EuclideanSpace.proj i
  have hh_i_int : Integrable (fun x ↦ h x i) σ := piL.integrable_comp hh_int
  have hg_i_int : Integrable (fun x ↦ g (systemTraceEval w x) i) σ := piL.integrable_comp hg_int
  have hh_i : ∫ x, h x i ∂σ = 0 := by
    have hc : ∫ x, h x i ∂σ = (∫ x, h x ∂σ) i := piL.integral_comp_comm hh_int
    rw [hc, hh_mean, PiLp.zero_apply]
  have hg_i : ∫ x, g (systemTraceEval w x) i ∂σ = (∫ x, g (systemTraceEval w x) ∂σ) i :=
    piL.integral_comp_comm hg_int
  rw [hint_eq, integral_sub hh_i_int hg_i_int, hh_i, hg_i, zero_sub, mul_neg]

end BoundaryNemytskii

section ResonanceMainTheorem

variable {N k : ℕ}

private def resonanceHomotopy (hN : 0 < N) {Ω : Opens (EN N)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N)))
    (N_op : SystemBoundaryL2 Ω k → SystemBoundaryL2 Ω k)
    (K : SystemBoundaryL2 Ω k →L[ℝ] SystemH1 Ω k)
    (tp : ℝ × (EN k × SystemBoundaryL2 Ω k)) : EN k × SystemBoundaryL2 Ω k :=
  (tp.2.1 + systemBoundaryMean hΩ (N_op (constSystemBoundaryL2 hN hΩ tp.2.1 + tp.1 • tp.2.2)),
    tp.1 • systemTraceL hN hΩ (K (N_op (constSystemBoundaryL2 hN hΩ tp.2.1 + tp.1 • tp.2.2))))

private lemma resonanceHomotopy_cont_and_compact (hN : 0 < N) {Ω : Opens (EN N)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N)))
    {N_op : SystemBoundaryL2 Ω k → SystemBoundaryL2 Ω k} (hN_cont : Continuous N_op)
    {C_N : ℝ} (hN_norm_le : ∀ w, ‖N_op w‖ ≤ C_N)
    (K : SystemBoundaryL2 Ω k →L[ℝ] SystemH1 Ω k) (R R_w : ℝ) :
    Continuous (resonanceHomotopy hN hΩ N_op K) ∧
      IsCompact (closure (resonanceHomotopy hN hΩ N_op K ''
        (Icc (0 : ℝ) 1 ×ˢ
          closure (ball (0 : EN k) R ×ˢ ball (0 : SystemBoundaryL2 Ω k) R_w)))) := by
  let P := systemBoundaryMean (k := k) hΩ; let γ := systemTraceL (k := k) hN hΩ
  let C_emb := constSystemBoundaryL2 (k := k) hN hΩ
  have harg : Continuous (fun tp : ℝ × (EN k × SystemBoundaryL2 Ω k) ↦
      N_op (C_emb tp.2.1 + tp.1 • tp.2.2)) :=
    hN_cont.comp ((C_emb.continuous.comp (continuous_fst.comp continuous_snd)).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd)))
  refine ⟨((continuous_fst.comp continuous_snd).add (P.continuous.comp harg)).prodMk
    (continuous_fst.smul ((γ.comp K).continuous.comp harg)), ?_⟩
  obtain ⟨K₂₀, hK₂₀_cpt, hK₂₀_sub⟩ :=
    IsCompactOperator.image_subset_compact_of_bounded (f := (γ.comp K).toLinearMap)
      ((isCompactOperator_systemTraceL (k := k) hN hΩ).comp_clm K)
      (isBounded_closedBall (x := (0 : SystemBoundaryL2 Ω k)) (r := C_N))
  have htot : IsCompact (closedBall (0 : EN k) (R + ‖P‖ * C_N) ×ˢ
      ((fun p : ℝ × SystemBoundaryL2 Ω k ↦ p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ K₂₀))) :=
    (isCompact_closedBall _ _).prod ((isCompact_Icc.prod hK₂₀_cpt).image continuous_smul)
  refine htot.of_isClosed_subset isClosed_closure (closure_minimal ?_ htot.isClosed)
  rintro _ ⟨⟨t, c, w⟩, ⟨ht, hcw⟩, rfl⟩; rw [closure_prod_eq] at hcw
  have hc_le : ‖c‖ ≤ R := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hcw.1)
  have hz_le : ‖N_op (C_emb c + t • w)‖ ≤ C_N := hN_norm_le _
  exact ⟨mem_closedBall_zero_iff.mpr ((norm_add_le c _).trans (add_le_add hc_le
    ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz_le (norm_nonneg P))))),
    ⟨(t, (γ.comp K) (N_op (C_emb c + t • w))),
      ⟨ht, hK₂₀_sub ⟨_, mem_closedBall_zero_iff.mpr hz_le, rfl⟩⟩, rfl⟩⟩

private lemma exists_resonanceHomotopy_radii (hN : 0 < N) {Ω : Opens (EN N)}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EN N))) (hconn : IsPreconnected (Ω : Set (EN N)))
    (hne : (Ω : Set (EN N)).Nonempty) {g φ : EN k → EN k}
    (hg1 : SatisfiesG1 g) (hg3 : SatisfiesG3 g φ) (hg4 : SatisfiesG4 φ)
    {M_h M_g : ℝ} (hMh_nn : 0 ≤ M_h) (hMg_nn : 0 ≤ M_g)
    {N_op : SystemBoundaryL2 Ω k → SystemBoundaryL2 Ω k}
    (hN_ae : ∀ z, ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EN N)),
      ‖systemTraceEval (N_op z) x‖ ≤ M_h + M_g)
    (hN_mean : ∀ z, systemBoundaryMean hΩ (N_op z) =
      -((euclideanSurfaceMeasure (Ω : Set (EN N)) (frontier (Ω : Set (EN N)))).toReal⁻¹ •
        ∫ x, g (systemTraceEval z x) ∂euclideanSurfaceMeasure (Ω : Set (EN N))))
    {K : SystemBoundaryL2 Ω k →L[ℝ] SystemH1 Ω k}
    (hK_bmean : ∀ z i, boundaryMeanL hN hΩ (frontier (Ω : Set (EN N))) (K z i) = 0)
    (hK_comp : ∀ z i (v : W1p volume Ω 2), ⟪W1p.gradient (K z i), W1p.gradient v⟫_ℝ =
      ∫ x, ((z - constSystemBoundaryL2 hN hΩ (systemBoundaryMean hΩ z)) i : EN N → ℝ) x *
        (frontierTraceEuclidL hN hΩ v : EN N → ℝ) x ∂euclideanSurfaceMeasure (Ω : Set (EN N))) :
    ∃ R R_w : ℝ, 0 < R_w ∧ brouwerDegree g (ball 0 R) 0 ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ frontier (ball (0 : EN k) R ×ˢ ball (0 : SystemBoundaryL2 Ω k) R_w),
        resonanceHomotopy hN hΩ N_op K (t, p) ≠ p := by
  let S : Set (EN N) := Ω; let σ := euclideanSurfaceMeasure S
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hS_pos : 0 < (σ (frontier S)).toReal := ENNReal.toReal_pos
    (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne).ne'
    (measure_lt_top _ _).ne
  obtain ⟨C_inf, hC_inf_pos, hStamp⟩ :=
    EllipticBoundarySystems.exists_ae_abs_le_of_weakNeumann hN hΩ hconn hne
  let C₀ : ℝ := Real.sqrt (k : ℝ) * (C_inf * (M_h + M_g))
  have hC₀_nn : 0 ≤ C₀ := by positivity
  obtain ⟨R₁, _, hLemma1⟩ := integral_comp_ne_zero_of_ae_bound hΩ hne hg1 hg3 hC₀_nn
  obtain ⟨R₂, hR₂_deg⟩ := eventually_atTop.mp (brouwerDegree_largeBall_ne_zero hg1 hg3 hg4)
  let R : ℝ := max R₁ R₂ + 1; let R_w : ℝ := Real.sqrt (σ univ).toReal * C₀ + 1
  refine ⟨R, R_w, by positivity, hR₂_deg R (by linarith [le_max_right R₁ R₂]), ?_⟩
  rintro t ht ⟨c, w⟩ hp hfix
  let C_emb := constSystemBoundaryL2 (k := k) hN hΩ; let ψ := N_op (C_emb c + t • w)
  have hfst : systemBoundaryMean hΩ ψ = 0 := add_eq_left.mp (congrArg Prod.fst hfix)
  have hγ_ut : systemTraceL hN hΩ (t • K ψ) = w :=
    (map_smul (systemTraceL hN hΩ) t (K ψ)).trans (congrArg Prod.snd hfix)
  have hw_coord : ∀ i : Fin k, ∀ᵐ x ∂σ,
      |(w i : EN N → ℝ) x| ≤ C_inf * (M_h + M_g) := fun i ↦ by
    rw [show w i = frontierTraceEuclidL hN hΩ ((t • K ψ) i) by rw [← systemTraceL_apply, hγ_ut]]
    have hmi : boundaryMeanL hN hΩ (frontier S) ((t • K ψ) i) = 0 := by
      change boundaryMeanL hN hΩ (frontier S) (t • K ψ i) = 0
      rw [map_smul, smul_eq_mul, hK_bmean ψ i, mul_zero]
    have hwi_eq : ∀ v : W1p volume Ω 2, ⟪W1p.gradient ((t • K ψ) i), W1p.gradient v⟫_ℝ =
        ∫ x, (t * (ψ i : EN N → ℝ) x) * (frontierTraceEuclidL hN hΩ v : EN N → ℝ) x ∂σ := fun v ↦ by
      change ⟪W1p.gradient (t • K ψ i), W1p.gradient v⟫_ℝ = _
      rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, real_inner_smul_left]
      have h0 := hK_comp ψ i v; rw [show systemBoundaryMean hΩ ψ = 0 from hfst, map_zero,
        sub_zero] at h0
      rw [h0, ← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hψi : ∀ᵐ x ∂σ, |t * (ψ i : EN N → ℝ) x| ≤ M_h + M_g := by
      filter_upwards [hN_ae (C_emb c + t • w)] with x hx
      rw [abs_mul, abs_of_nonneg ht.1]
      have h1 := (PiLp.norm_apply_le (systemTraceEval ψ x) i).trans hx
      rw [systemTraceEval_apply, Real.norm_eq_abs] at h1
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h1
    exact (hStamp (by positivity) hψi hmi hwi_eq).1
  have hw_ae : ∀ᵐ x ∂σ, ‖systemTraceEval w x‖ ≤ C₀ := by
    filter_upwards [eventually_all.mpr hw_coord] with x hx
    refine le_of_sq_le_sq ?_ hC₀_nn; rw [PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ i : Fin k, ‖systemTraceEval w x i‖ ^ 2) ≤
        ∑ _i : Fin k, (C_inf * (M_h + M_g)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
      rw [systemTraceEval_apply, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    refine hsum.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (k : ℝ) * (C_inf * (M_h + M_g)) ^ 2
        = (Real.sqrt k) ^ 2 * (C_inf * (M_h + M_g)) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
      _ = C₀ ^ 2 := by dsimp only [C₀]; ring
  have hw_le := norm_systemBoundaryL2_le_of_ae_norm_le hΩ hC₀_nn hw_ae
  have hc_lt : ‖c‖ < R₁ := by
    by_contra hc_ge
    let w_fn : EN N → EN k := fun x ↦ t • systemTraceEval w x
    have hw_bd : ∀ᵐ x ∂σ, ‖w_fn x‖ ≤ C₀ := hw_ae.mono fun _ hx ↦ by
      dsimp only [w_fn]; rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx
    have hint0 := (smul_eq_zero.mp (neg_eq_zero.mp
      (hfst.symm.trans (hN_mean (C_emb c + t • w))).symm)).resolve_left (inv_ne_zero hS_pos.ne')
    have heval : (fun x ↦ g (systemTraceEval (C_emb c + t • w) x)) =ᵐ[σ]
        fun x ↦ g (c + w_fn x) := by
      filter_upwards [systemTraceEval_add_smul_ae (C_emb c) w t,
        systemTraceEval_constSystemBoundaryL2_ae hN hΩ c] with x h1 h2; rw [h1, h2]
    exact hLemma1 c (not_lt.mp hc_ge) w_fn ((aestronglyMeasurable_systemTraceEval w).const_smul t)
      hw_bd ((integral_congr_ae heval).symm.trans hint0)
  have hpU : (c, w) ∈ ball (0 : EN k) R ×ˢ ball (0 : SystemBoundaryL2 Ω k) R_w :=
    ⟨mem_ball_zero_iff.mpr (hc_lt.trans (by dsimp only [R]; linarith [le_max_left R₁ R₂])),
      mem_ball_zero_iff.mpr (lt_of_le_of_lt hw_le (by dsimp only [R_w]; linarith))⟩
  rw [(isOpen_ball.prod isOpen_ball).frontier_eq] at hp; exact hp.2 hpU

/-- **Resonance existence on bounded Lipschitz domains ($A = 0$)**: let $\Omega \subseteq
\mathbb{R}^N$ ($0 < N$) be a preconnected nonempty bounded Lipschitz domain, let $g : \mathbb{R}^k
\to \mathbb{R}^k$ satisfy `(G1)`, `(G3)`, and `(G4)`, and let $h : \mathbb{R}^N \to \mathbb{R}^k$
be $\sigma_\partial$-measurable, essentially bounded, and have zero boundary integral. Then
$-\Delta u = 0$ in $\Omega$, $\partial_\nu u + g(u) = h$ on $\partial\Omega$ admits at least one
weak solution $u \in H^1(\Omega; \mathbb{R}^k)$. -/
theorem exists_weakSolution_zeroPotential_of_lipschitz (hN : 0 < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {g φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hg1 : SatisfiesG1 g) (hg3 : SatisfiesG3 g φ) (hg4 : SatisfiesG4 φ)
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    (hh_meas : AEStronglyMeasurable h
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh_bdd : ∃ M_h : ℝ, 0 ≤ M_h ∧
      ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖h x‖ ≤ M_h)
    (hh_mean : ∫ x, h x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0) :
    ∃ u : SystemH1 Ω k,
      IsWeakEllipticNeumannSolution hN hΩ (fun _ ↦ (0 : Matrix (Fin k) (Fin k) ℝ)) g h u := by
  let S : Set (EN N) := Ω; let σ := euclideanSurfaceMeasure S
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hS_pos : 0 < (σ (frontier S)).toReal := ENNReal.toReal_pos
    (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne).ne'
    (measure_lt_top _ _).ne
  have hσ_univ : σ univ = σ (frontier S) := by
    rw [euclideanSurfaceMeasure_univ,
      euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
  obtain ⟨hg_cd, ⟨M_g₀, hMg₀⟩, _⟩ := satisfiesG1_iff.mp hg1
  obtain ⟨M_h, hMh_nn, hMh⟩ := hh_bdd
  let M_g : ℝ := max M_g₀ 0
  have hMg : ∀ z, ‖g z‖ ≤ M_g := fun z ↦ (hMg₀ z).trans (le_max_left _ _)
  have hg_bdd : ∃ M : ℝ, ∀ z, ‖g z‖ ≤ M := ⟨M_g, hMg⟩
  have hh_bdd' : ∃ M : ℝ, ∀ᵐ x ∂σ, ‖h x‖ ≤ M := ⟨M_h, hMh⟩
  have hN_eval := systemTraceEval_boundaryNemytskii_ae hΩ hg_cd.continuous hg_bdd hh_meas hh_bdd'
  have hN_ae := norm_systemTraceEval_boundaryNemytskii_le_ae hΩ hg_cd.continuous hg_bdd hh_meas
    hh_bdd' hMh hMg
  have hN_norm_le := norm_boundaryNemytskii_le hΩ hg_cd.continuous hg_bdd hh_meas hh_bdd'
    (add_nonneg hMh_nn (le_max_right _ _)) hMh hMg
  have hN_cont := continuous_boundaryNemytskii hΩ hg_cd.continuous hg_bdd hh_meas hh_bdd'
  have hN_mean := systemBoundaryMean_boundaryNemytskii_eq hΩ hg_cd.continuous hg_bdd hh_meas
    hh_bdd' hh_mean
  generalize boundaryNemytskii hΩ hg_cd.continuous hg_bdd hh_meas hh_bdd' = N_op
    at hN_eval hN_ae hN_norm_le hN_cont hN_mean
  have hK_bmean := boundaryMeanL_zeroMeanNeumannInverseL_apply (k := k) hN hΩ hconn hne
  have hK_comp := gradient_inner_zeroMeanNeumannInverseL_component (k := k) hN hΩ hconn hne
  have hK_weak := weakNeumann_zeroMeanNeumannInverseL (k := k) hN hΩ hconn hne
  generalize zeroMeanNeumannInverseL (k := k) hN hΩ hconn hne = K at hK_bmean hK_comp hK_weak
  obtain ⟨R, R_w, hRw_pos, hdeg_g, hH_fr⟩ := exists_resonanceHomotopy_radii hN hΩ hconn hne
    hg1 hg3 hg4 hMh_nn (le_max_right _ _) hN_ae hN_mean hK_bmean hK_comp
  obtain ⟨hH_cont, hH_cpt⟩ := resonanceHomotopy_cont_and_compact hN hΩ hN_cont hN_norm_le K R R_w
  let C_emb := constSystemBoundaryL2 (k := k) hN hΩ
  let f : EN k → EN k := fun c ↦ c - g c
  have hH₀ : ∀ p ∈ closure (ball (0 : EN k) R ×ˢ ball (0 : SystemBoundaryL2 Ω k) R_w),
      resonanceHomotopy hN hΩ N_op K (0, p) = (f p.1, 0) := by
    rintro ⟨c, w⟩ _
    have h0w : C_emb c + (0 : ℝ) • w = C_emb c :=
      (congrArg (C_emb c + ·) (zero_smul ℝ w)).trans (add_zero _)
    refine Prod.ext ?_ (zero_smul ℝ (systemTraceL hN hΩ (K (N_op (C_emb c + (0 : ℝ) • w)))))
    have hm := hN_mean (C_emb c)
    have hgc : ∫ x, g (systemTraceEval (C_emb c) x) ∂σ = (σ (frontier S)).toReal • g c := by
      have hae := (systemTraceEval_constSystemBoundaryL2_ae hN hΩ c).mono fun _ hx ↦ congrArg g hx
      rw [integral_congr_ae hae, integral_const, Measure.real_def, hσ_univ]
    rw [hgc, smul_smul, inv_mul_cancel₀ hS_pos.ne', one_smul] at hm
    change c + systemBoundaryMean hΩ (N_op (C_emb c + (0 : ℝ) • w)) = c - g c
    rw [h0w]; exact (congrArg (c + ·) hm).trans (sub_eq_add_neg c (g c)).symm
  have hdeg_f : brouwerDegree (fun c ↦ c - f c) (ball 0 R) 0 ≠ 0 := by
    rw [show (fun c : EN k ↦ c - f c) = g from funext fun c ↦ sub_sub_cancel c (g c)]
    exact hdeg_g
  obtain ⟨⟨c, w⟩, _, hfix₁⟩ := BrouwerDegree.leraySchauder_compact_homotopy_prod
    isOpen_ball isBounded_ball isOpen_ball isBounded_ball (mem_ball_self hRw_pos)
    hH_cont.continuousOn hH_cpt hH_fr hH₀ hdeg_f
  have h1w : C_emb c + (1 : ℝ) • w = C_emb c + w := congrArg (C_emb c + ·) (one_smul ℝ w)
  have hP₁ : systemBoundaryMean hΩ (N_op (C_emb c + w)) = 0 := by
    have h1 : c + systemBoundaryMean hΩ (N_op (C_emb c + (1 : ℝ) • w)) = c :=
      congrArg Prod.fst hfix₁
    rw [h1w] at h1; exact add_eq_left.mp h1
  have hw₁ : systemTraceL hN hΩ (K (N_op (C_emb c + w))) = w := by
    have h2 : (1 : ℝ) • systemTraceL hN hΩ (K (N_op (C_emb c + (1 : ℝ) • w))) = w :=
      congrArg Prod.snd hfix₁
    rw [h1w] at h2; exact (one_smul ℝ (systemTraceL hN hΩ (K (N_op (C_emb c + w))))).symm.trans h2
  let z₁ := N_op (C_emb c + w); let u : SystemH1 Ω k := constSystemH1 hΩ c + K z₁
  refine ⟨u, (isWeakEllipticNeumannSolution_zeroPotential hN hΩ g h u).mpr fun v ↦ ?_⟩
  have hγu : systemTraceL hN hΩ u = C_emb c + w :=
    (map_add (systemTraceL hN hΩ) (constSystemH1 hΩ c) (K z₁)).trans
      (congrArg₂ (· + ·) (constSystemBoundaryL2_eq_systemTraceL hN hΩ c).symm hw₁)
  have hlhs : (∑ i : Fin k, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ) =
      ∑ i : Fin k, ⟪W1p.gradient (K z₁ i), W1p.gradient (v i)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hc0 : W1p.gradient (constSystemH1 hΩ c i) = 0 :=
        (congrArg W1p.gradient (constSystemH1_apply hΩ c i)).trans (gradient_constW1p _ (c i))
      have hgi : W1p.gradient (u i) = W1p.gradient (K z₁ i) :=
        (gradient_add_eq (constSystemH1 hΩ c i) (K z₁ i)).trans
          ((congrArg (· + W1p.gradient (K z₁ i)) hc0).trans (zero_add _))
      rw [hgi]
  have hz₁_sub : z₁ - C_emb (systemBoundaryMean hΩ z₁) = z₁ := by rw [hP₁, map_zero, sub_zero]
  have hweakK := hK_weak z₁ v; rw [hz₁_sub] at hweakK
  have hrhs : ∫ x, (∑ i : Fin k, (z₁ i : EN N → ℝ) x *
        (frontierTraceEuclidL hN hΩ (v i) : EN N → ℝ) x) ∂σ =
      ∫ x, (∑ i : Fin k, (h x i - g (systemTraceEval (systemTraceL hN hΩ u) x) i) *
        (frontierTraceEuclidL hN hΩ (v i) : EN N → ℝ) x) ∂σ := by
    refine integral_congr_ae ((hN_eval (C_emb c + w)).mono fun x hx ↦
      Finset.sum_congr rfl fun i _ ↦ ?_)
    have hxi : (z₁ i : EN N → ℝ) x = h x i - g (systemTraceEval (systemTraceL hN hΩ u) x) i := by
      rw [← systemTraceEval_apply z₁ x i, hx, ← hγu]; rfl
    rw [hxi]
  exact (hlhs.trans hweakK).trans hrhs

/-- **Theorem 2.1 ($A = 0$ pure-Neumann resonance case)**: let $\Omega \subseteq
\mathbb{R}^N$ ($N \ge 2$) be a preconnected bounded $C^{m,\gamma}$ domain, let $g : \mathbb{R}^k
\to \mathbb{R}^k$ satisfy `(G1)`, `(G3)`, and `(G4)`, and let $h \in C(\partial\Omega,
\mathbb{R}^k)$ have zero boundary integral $\int_{\partial\Omega} h\,d\sigma_\partial = 0$. Then
the elliptic boundary-value system $-\Delta u = 0$ in $\Omega$, $\partial_\nu u + g(u) = h$ on
$\partial\Omega$ admits at least one weak solution $u \in H^1(\Omega; \mathbb{R}^k)$. -/
theorem theorem_main_zeroPotential {m : ℕ} {γ : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedCkHolderDomain m γ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {g φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hg1 : SatisfiesG1 g) (hg3 : SatisfiesG3 g φ) (hg4 : SatisfiesG4 φ)
    {h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k)}
    (hh_cont : ContinuousOn h (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh_mean : ∫ x, h x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0) :
    ∃ u : SystemH1 Ω k,
      IsWeakEllipticNeumannSolution (zero_lt_two.trans_le hΩ.two_le_dim)
        hΩ.isBoundedLipschitzDomain (fun _ ↦ (0 : Matrix (Fin k) (Fin k) ℝ)) g h u := by
  let S : Set (EN N) := Ω; let σ := euclideanSurfaceMeasure S
  have hfr_meas : MeasurableSet (frontier S) := isClosed_frontier.measurableSet
  have hσ_eq : σ.restrict (frontier S) = σ := restrict_frontier_euclideanSurfaceMeasure S
  have hh_meas : AEStronglyMeasurable h σ := hσ_eq ▸ hh_cont.aestronglyMeasurable hfr_meas
  have hfr_cpt : IsCompact (frontier S) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M₀, hM₀⟩ :=
    isBounded_iff_forall_norm_le.mp (hfr_cpt.image_of_continuousOn hh_cont).isBounded
  exact exists_weakSolution_zeroPotential_of_lipschitz (zero_lt_two.trans_le hΩ.two_le_dim)
    hΩ.isBoundedLipschitzDomain hconn hΩ.nonempty hg1 hg3 hg4 hh_meas
    ⟨max M₀ 0, le_max_right _ _, (hσ_eq ▸ ae_restrict_mem hfr_meas).mono fun x hx ↦
      (hM₀ (h x) ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩ hh_mean

end ResonanceMainTheorem

end Papers.arxiv_1411_3184

end
