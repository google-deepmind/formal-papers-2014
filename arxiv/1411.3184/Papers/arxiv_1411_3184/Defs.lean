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

public import PaperLib.Analysis.BrouwerDegree.Sphere
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.MeasureTheory.Function.L2Space

/-!
# Definitions and Hypotheses for Elliptic Systems with Nonlinear Boundary Conditions

Under standard Lean axioms, this module formalizes the function spaces, boundary trace and
boundary-mean operators, matrix potential conditions `(A1)`--`(A2)`, asymptotic nonlinearity
hypotheses `(G1)`, `(G3)`, and `(G4)`, and weak $H^1(\Omega; \mathbb{R}^k)$ variational formulation
for ALzaki Fadlallah, *Linear elliptic system with nonlinear boundary conditions without
Landesman-Lazer conditions* (`arXiv:1411.3184v1`, Section 1).

## Main declarations

* Function spaces & traces: `Papers.«arxiv-1411.3184».SystemH1`,
  `Papers.«arxiv-1411.3184».SystemBoundaryL2`, `Papers.«arxiv-1411.3184».systemTraceL`,
  `Papers.«arxiv-1411.3184».systemTraceEval`, `Papers.«arxiv-1411.3184».systemBoundaryMean`,
  `Papers.«arxiv-1411.3184».constSystemH1`, `Papers.«arxiv-1411.3184».constSystemBoundaryL2`.
* Potential & nonlinearity hypotheses: `Papers.«arxiv-1411.3184».HasDiagonalPotential`,
  `Papers.«arxiv-1411.3184».HasPosSemidefPotential`,
  `Papers.«arxiv-1411.3184».HasCoerciveMatrixPotential`,
  `Papers.«arxiv-1411.3184».SatisfiesG1`, `Papers.«arxiv-1411.3184».SatisfiesG3`,
  `Papers.«arxiv-1411.3184».SatisfiesG4`,
  `Papers.«arxiv-1411.3184».continuousOn_and_mapsTo_of_satisfiesG1_G3`.
* Weak solution predicate: `Papers.«arxiv-1411.3184».IsWeakEllipticNeumannSolution`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1411.3184v1`, Section 1,
lines 53--164).

## Formalization notes

See `Papers/arxiv-1411.3184/README.md` (`## Formalization Notes`) for notes on the unit-sphere
notation in `(G2)` (Section 1.1, lines 148 and 151), the potential-matrix scope in Section 2
(`A = 0` resonance vs. coercive `(A1)` / `(A2)`), and the exponent discrepancy in Example 2.1
(`1 + |u|_E^3` in Eq. (2.3) vs. `1 + |u|_E^2` in prose).
-/

public section

noncomputable section

namespace Papers.arxiv_1411_3184

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal

section FunctionSpaces

variable {N k : ℕ}

/-- Vector-valued Sobolev space $H^1(\Omega; \mathbb{R}^k) = (W^{1,2}(\Omega))^k$ equipped with
the $\ell^2$ Hilbert product norm. -/
abbrev SystemH1 (Ω : Opens (EuclideanSpace ℝ (Fin N))) (k : ℕ) :=
  PiLp 2 (fun _ : Fin k ↦ W1p volume Ω 2)

/-- Boundary trace Lebesgue space $L^2(\partial\Omega, \sigma_\partial; \mathbb{R}^k)$ equipped
with the $\ell^2$ Hilbert product norm. -/
abbrev SystemBoundaryL2 (Ω : Opens (EuclideanSpace ℝ (Fin N))) (k : ℕ) :=
  PiLp 2 (fun _ : Fin k ↦
    Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))))

/-- Componentwise Euclidean boundary trace operator
$H^1(\Omega; \mathbb{R}^k) \to L^2(\partial\Omega, \sigma_\partial; \mathbb{R}^k)$. -/
def systemTraceL (hN : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    SystemH1 Ω k →L[ℝ] SystemBoundaryL2 Ω k :=
  let tr := frontierTraceEuclidL hN hΩ
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ tr (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add tr (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul tr c (u i) }
    ‖tr‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (tr.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg tr) (norm_nonneg u))

@[simp, grind =]
theorem systemTraceL_apply (hN : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (u : SystemH1 Ω k) (i : Fin k) :
    systemTraceL (k := k) hN hΩ u i = frontierTraceEuclidL hN hΩ (u i) := by rfl

/-- Pointwise evaluation in $\mathbb{R}^k$ of a boundary trace tuple
$w \in L^2(\partial\Omega, \sigma_\partial; \mathbb{R}^k)$ at $x \in \partial\Omega$. -/
def systemTraceEval {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (w : SystemBoundaryL2 Ω k) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i ↦ (w i : EuclideanSpace ℝ (Fin N) → ℝ) x)

@[simp, grind =]
theorem systemTraceEval_apply {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (w : SystemBoundaryL2 Ω k) (x : EuclideanSpace ℝ (Fin N)) (i : Fin k) :
    systemTraceEval w x i = (w i : EuclideanSpace ℝ (Fin N) → ℝ) x := by rfl

/-- Componentwise boundary mean
$P w = |\partial\Omega|^{-1} \int_{\partial\Omega} w\,d\sigma_\partial$
in $\mathbb{R}^k$ for $w \in L^2(\partial\Omega, \sigma_\partial; \mathbb{R}^k)$. -/
def systemBoundaryMean {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    SystemBoundaryL2 Ω k →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hfin : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let Sinv : ℝ := (σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal⁻¹
  let intL : Lp ℝ 2 σ →L[ℝ] ℝ := Sinv • Set.setIntegralLp (𝕜 := ℝ) univ (measure_lt_top σ univ)
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 (fun i ↦ intL (w i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add intL (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul intL c (u i) }
    ‖intL‖ fun w ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (intL.le_opNorm (w i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg intL) (norm_nonneg w))

@[simp, grind =]
theorem systemBoundaryMean_apply {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (w : SystemBoundaryL2 Ω k) (i : Fin k) :
    systemBoundaryMean (k := k) hΩ w i =
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal⁻¹ *
        ∫ x, (w i : EuclideanSpace ℝ (Fin N) → ℝ) x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  dsimp only [systemBoundaryMean, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  have hfin : IsFiniteMeasure
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  change (((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal⁻¹ •
      Set.setIntegralLp (𝕜 := ℝ) univ (measure_lt_top _ univ)) (w i)) = _
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Set.setIntegralLp_apply,
    Measure.restrict_univ]

/-- Constant vector-valued Sobolev function $c \in H^1(\Omega; \mathbb{R}^k)$ on a bounded
Lipschitz domain $\Omega \subseteq \mathbb{R}^N$. -/
def constSystemH1 {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c : EuclideanSpace ℝ (Fin k)) : SystemH1 Ω k :=
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  WithLp.toLp 2 (fun i ↦ constW1p hfin (c i))

@[simp]
theorem constSystemH1_apply {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    constSystemH1 hΩ c i =
      constW1p ((isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top) (c i) := by rfl

private lemma constW1p_add {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) < ⊤) (a b : ℝ) :
    constW1p hfin (a + b) = constW1p hfin a + constW1p hfin b := by
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := value_constW1p_ae hfin (a + b)
  have h2 : (W1p.value (constW1p hfin a + constW1p hfin b) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ W1p.value (constW1p hfin a) x + W1p.value (constW1p hfin b) x := by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    exact Lp.coeFn_add _ _
  filter_upwards [h1, h2, value_constW1p_ae hfin a, value_constW1p_ae hfin b]
    with x hx1 hx2 hxa hxb
  rw [hx1, hx2, hxa, hxb]

private lemma constW1p_smul {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) < ⊤) (r a : ℝ) :
    constW1p hfin (r * a) = r • constW1p hfin a := by
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := value_constW1p_ae hfin (r * a)
  have h2 : (W1p.value (r • constW1p hfin a) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ r * W1p.value (constW1p hfin a) x := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    exact Lp.coeFn_smul _ _
  filter_upwards [h1, h2, value_constW1p_ae hfin a] with x hx1 hx2 hxa
  rw [hx1, hx2, hxa]

/-- Constant vector-valued boundary function $c \in L^2(\partial\Omega, \sigma_\partial;
\mathbb{R}^k)$ as a continuous linear embedding $\mathbb{R}^k \to L^2(\partial\Omega;
\mathbb{R}^k)$. -/
def constSystemBoundaryL2 (hN : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] SystemBoundaryL2 Ω k :=
  (systemTraceL (k := k) hN hΩ).comp
    (LinearMap.toContinuousLinearMap
      { toFun := constSystemH1 hΩ
        map_add' := fun c d ↦ PiLp.ext fun i ↦ by
          simp only [constSystemH1_apply, PiLp.add_apply]
          exact constW1p_add _ (c i) (d i)
        map_smul' := fun r c ↦ PiLp.ext fun i ↦ by
          simp only [constSystemH1_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact constW1p_smul _ r (c i) })

theorem constSystemBoundaryL2_eq_systemTraceL (hN : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c : EuclideanSpace ℝ (Fin k)) :
    constSystemBoundaryL2 hN hΩ c = systemTraceL hN hΩ (constSystemH1 hΩ c) := by
  ext1 i
  rfl

theorem systemBoundaryMean_systemTraceL_constSystemH1 (hN : 0 < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (c : EuclideanSpace ℝ (Fin k)) :
    systemBoundaryMean hΩ (systemTraceL hN hΩ (constSystemH1 hΩ c)) = c := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hsurf : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hσ_pos : 0 < σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  have hS_pos : 0 < (σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal :=
    ENNReal.toReal_pos hσ_pos.ne' (measure_lt_top _ _).ne
  have hσ_univ : σ univ = σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [euclideanSurfaceMeasure_univ,
      euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
  ext i
  rw [systemBoundaryMean_apply, systemTraceL_apply]
  have hae : (frontierTraceEuclidL hN hΩ
      (constW1p hfin (c i)) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[σ]
      fun _ ↦ c i :=
    frontierTraceEuclidL_constW1p_ae hN hΩ hfin (c i)
  change (σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal⁻¹ *
    ∫ x, (frontierTraceEuclidL hN hΩ (constW1p hfin (c i)) :
      EuclideanSpace ℝ (Fin N) → ℝ) x ∂σ = c i
  rw [integral_congr_ae hae, integral_const, Measure.real_def, hσ_univ, smul_eq_mul,
    inv_mul_cancel_left₀ hS_pos.ne']

theorem systemTraceEval_constSystemBoundaryL2_ae (hN : 0 < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      systemTraceEval (constSystemBoundaryL2 hN hΩ c) x = c := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hall : ∀ i : Fin k, ∀ᵐ x ∂σ,
      (frontierTraceEuclidL hN hΩ (constW1p hfin (c i)) :
        EuclideanSpace ℝ (Fin N) → ℝ) x = c i :=
    fun i ↦ frontierTraceEuclidL_constW1p_ae hN hΩ hfin (c i)
  rw [← eventually_all] at hall
  filter_upwards [hall] with x hx
  ext i
  rw [constSystemBoundaryL2_eq_systemTraceL, systemTraceEval_apply, systemTraceL_apply,
    constSystemH1_apply]
  exact hx i

end FunctionSpaces

section PotentialConditions

variable {N k : ℕ}

/-- Diagonal potential condition `(A1)`: each entry $a_i : \Omega \to \mathbb{R}$ is nonnegative on
$\Omega$ and strictly positive on a measurable subset of positive volume. -/
def HasDiagonalPotential (a : EuclideanSpace ℝ (Fin N) → Fin k → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ i : Fin k,
    (∀ x ∈ Ω, 0 ≤ a x i) ∧
      ∃ E ⊆ Ω, MeasurableSet E ∧ 0 < volume E ∧ ∀ x ∈ E, 0 < a x i

theorem hasDiagonalPotential_iff {a : EuclideanSpace ℝ (Fin N) → Fin k → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} :
    HasDiagonalPotential a Ω ↔
      ∀ i : Fin k,
        (∀ x ∈ Ω, 0 ≤ a x i) ∧
          ∃ E ⊆ Ω, MeasurableSet E ∧ 0 < volume E ∧ ∀ x ∈ E, 0 < a x i := by rfl

/-- Positive semidefinite matrix potential condition: $A(x)$ is symmetric positive semidefinite
for Lebesgue-a.e. $x \in \Omega$. -/
def HasPosSemidefPotential (A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ᵐ x ∂volume.restrict Ω, (A x).PosSemidef

theorem hasPosSemidefPotential_iff {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} :
    HasPosSemidefPotential A Ω ↔ ∀ᵐ x ∂volume.restrict Ω, (A x).PosSemidef := by rfl

/-- Condition `(A2)`: $A(x)$ is positive semidefinite a.e. on $\Omega$, strictly positive definite
on a measurable subset $E \subseteq \Omega$ of positive measure, and its entries $a_{ij}$ belong to
$L^p(\Omega)$ with $p > N/2$ when $N \ge 3$ and $p > 1$ when $N = 2$. -/
def HasCoerciveMatrixPotential (A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  HasPosSemidefPotential A Ω ∧
    (∃ E ⊆ Ω, MeasurableSet E ∧ 0 < volume E ∧ ∀ x ∈ E, (A x).PosDef) ∧
    ∃ p : ℝ, (if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p) ∧
      ∀ i j : Fin k, MemLp (fun x ↦ A x i j) (ENNReal.ofReal p) (volume.restrict Ω)

theorem hasCoerciveMatrixPotential_iff {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} :
    HasCoerciveMatrixPotential A Ω ↔
      HasPosSemidefPotential A Ω ∧
        (∃ E ⊆ Ω, MeasurableSet E ∧ 0 < volume E ∧ ∀ x ∈ E, (A x).PosDef) ∧
        ∃ p : ℝ, (if 3 ≤ N then (N : ℝ) / 2 < p else 1 < p) ∧
          ∀ i j : Fin k, MemLp (fun x ↦ A x i j) (ENNReal.ofReal p) (volume.restrict Ω) := by rfl

end PotentialConditions

section NonlinearityConditions

variable {k : ℕ}

/-- Condition `(G1)`: $g \in C^1(\mathbb{R}^k, \mathbb{R}^k)$ is globally bounded and nonvanishing
outside a large ball. -/
def SatisfiesG1 (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) : Prop :=
  ContDiff ℝ 1 g ∧ (∃ M : ℝ, ∀ w, ‖g w‖ ≤ M) ∧ ∃ R₀ : ℝ, ∀ w, R₀ ≤ ‖w‖ → g w ≠ 0

theorem satisfiesG1_iff {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} :
    SatisfiesG1 g ↔
      ContDiff ℝ 1 g ∧ (∃ M : ℝ, ∀ w, ‖g w‖ ≤ M) ∧ ∃ R₀ : ℝ, ∀ w, R₀ ≤ ‖w‖ → g w ≠ 0 := by rfl

/-- Condition `(G3)`: normalized radial limit $\lim_{r \to \infty} g(r z) / |g(r z)|_E = \varphi(z)$
exists uniformly for $z \in S^{k-1}$. -/
def SatisfiesG3 (g φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ ε > 0, ∃ R₀ : ℝ, ∀ r ≥ R₀, ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
    ‖‖g (r • z)‖⁻¹ • g (r • z) - φ z‖ < ε

theorem satisfiesG3_iff {g φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} :
    SatisfiesG3 g φ ↔
      ∀ ε > 0, ∃ R₀ : ℝ, ∀ r ≥ R₀, ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        ‖‖g (r • z)‖⁻¹ • g (r • z) - φ z‖ < ε := by rfl

/-- Condition `(G4)`: the target dimension satisfies $k \ge 1$ and the asymptotic spherical map
$\varphi : S^{k-1} \to S^{k-1}$ has nonzero topological degree `ContinuousMap.sphereDegree`. -/
def SatisfiesG4 (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ (hk : 0 < k) (hcont : ContinuousOn φ (sphere (0 : EuclideanSpace ℝ (Fin k)) 1))
    (hmap : MapsTo φ (sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin k)) 1)),
    @ContinuousMap.sphereDegree (EuclideanSpace ℝ (Fin k)) _ _ _
      (Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hk))
      (BrouwerDegree.sphereMapOfMapsTo φ hcont hmap) ≠ 0

theorem satisfiesG4_iff {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} :
    SatisfiesG4 φ ↔
      ∃ (hk : 0 < k) (hcont : ContinuousOn φ (sphere (0 : EuclideanSpace ℝ (Fin k)) 1))
        (hmap : MapsTo φ (sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
          (sphere (0 : EuclideanSpace ℝ (Fin k)) 1)),
        @ContinuousMap.sphereDegree (EuclideanSpace ℝ (Fin k)) _ _ _
          (Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hk))
          (BrouwerDegree.sphereMapOfMapsTo φ hcont hmap) ≠ 0 := by rfl

theorem SatisfiesG4.pos {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (h : SatisfiesG4 φ) : 0 < k := h.1

theorem satisfiesG4_iff_sphereDegree [Nontrivial (EuclideanSpace ℝ (Fin k))]
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hcont : ContinuousOn φ (sphere (0 : EuclideanSpace ℝ (Fin k)) 1))
    (hmap : MapsTo φ (sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin k)) 1)) :
    SatisfiesG4 φ ↔ (BrouwerDegree.sphereMapOfMapsTo φ hcont hmap).sphereDegree ≠ 0 := by
  have hk : 0 < k := by
    have hpos := Module.finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin k))
    rwa [finrank_euclideanSpace_fin] at hpos
  exact ⟨fun ⟨_, _, _, hdeg⟩ ↦ hdeg, fun hdeg ↦ ⟨hk, hcont, hmap, hdeg⟩⟩

/-- Consequences of `(G1)` and `(G3)` noted in Section 1.1: $\varphi$ is continuous on $S^{k-1}$
and maps $S^{k-1}$ into $S^{k-1}$. -/
theorem continuousOn_and_mapsTo_of_satisfiesG1_G3
    {g φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hg1 : SatisfiesG1 g) (hg3 : SatisfiesG3 g φ) :
    ContinuousOn φ (sphere (0 : EuclideanSpace ℝ (Fin k)) 1) ∧
      MapsTo φ (sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  obtain ⟨hg_cd, _, R₁, hR₁⟩ := hg1
  have hg_cont : Continuous g := hg_cd.continuous
  let S := sphere (0 : EuclideanSpace ℝ (Fin k)) 1
  let F : ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun r z ↦ ‖g (r • z)‖⁻¹ • g (r • z)
  have hF_cont (r : ℝ) (hr : max R₁ 1 ≤ r) : ContinuousOn (F r) S := by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right R₁ 1).trans hr)
    have hcomp : Continuous (fun z : EuclideanSpace ℝ (Fin k) ↦ g (r • z)) :=
      hg_cont.comp (continuous_const_smul r)
    refine (hcomp.continuousOn.norm.inv₀ fun z hz ↦ ?_).smul hcomp.continuousOn
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hrz : R₁ ≤ ‖r • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hzn, mul_one]
      exact (le_max_left R₁ 1).trans hr
    exact norm_ne_zero_iff.mpr (hR₁ (r • z) hrz)
  have hF_sphere (r : ℝ) (hr : max R₁ 1 ≤ r) (z : EuclideanSpace ℝ (Fin k)) (hz : z ∈ S) :
      F r z ∈ S := by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right R₁ 1).trans hr)
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hrz : R₁ ≤ ‖r • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hzn, mul_one]
      exact (le_max_left R₁ 1).trans hr
    have hne : g (r • z) ≠ 0 := hR₁ (r • z) hrz
    dsimp only [F]
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  constructor
  · rw [Metric.continuousOn_iff]
    intro z hz ε hε
    obtain ⟨R₂, hR₂⟩ := hg3 (ε / 3) (by positivity)
    let r := max (max R₁ 1) R₂
    have hr1 : max R₁ 1 ≤ r := le_max_left _ _
    have hr2 : R₂ ≤ r := le_max_right _ _
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousOn_iff.mp (hF_cont r hr1) z hz (ε / 3) (by positivity)
    refine ⟨δ, hδpos, fun w hw hdist ↦ ?_⟩
    have h1 := hR₂ r hr2 w hw
    have h2 := hδ w hw hdist
    have h3 := hR₂ r hr2 z hz
    rw [dist_eq_norm] at h2 ⊢
    calc ‖φ w - φ z‖
        = ‖(φ w - F r w) + (F r w - F r z) + (F r z - φ z)‖ := by congr 1; abel
      _ ≤ ‖φ w - F r w‖ + ‖F r w - F r z‖ + ‖F r z - φ z‖ := norm_add₃_le
      _ = ‖F r w - φ w‖ + ‖F r w - F r z‖ + ‖F r z - φ z‖ := by rw [norm_sub_rev (φ w)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  · intro z hz
    rw [mem_sphere_zero_iff_norm]
    by_contra hne
    set δ : ℝ := |‖φ z‖ - 1|
    have hδpos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨R₂, hR₂⟩ := hg3 δ hδpos
    let r := max (max R₁ 1) R₂
    have hr1 : max R₁ 1 ≤ r := le_max_left _ _
    have hr2 : R₂ ≤ r := le_max_right _ _
    have hF1 : ‖F r z‖ = 1 := mem_sphere_zero_iff_norm.mp (hF_sphere r hr1 z hz)
    have hlt := hR₂ r hr2 z hz
    have htri : |‖F r z‖ - ‖φ z‖| ≤ ‖F r z - φ z‖ := abs_norm_sub_norm_le _ _
    rw [hF1, abs_sub_comm] at htri
    linarith

end NonlinearityConditions

section WeakSolution

variable {N k : ℕ}

/-- Weak $H^1(\Omega; \mathbb{R}^k)$ variational solution to the elliptic Neumann boundary-value
system $-\Delta u + A(x) u = 0$ in $\Omega$, $\partial_\nu u + g(u) = h$ on $\partial\Omega$. -/
def IsWeakEllipticNeumannSolution (hN : 0 < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k))
    (u : SystemH1 Ω k) : Prop :=
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  ∀ v : SystemH1 Ω k,
    (∑ i : Fin k, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∑ i : Fin k, ∑ j : Fin k, A x i j * W1p.value (u j) x * W1p.value (v i) x) =
    ∫ x, ∑ i : Fin k,
      (h x i - g (systemTraceEval (systemTraceL hN hΩ u) x) i) *
        (frontierTraceEuclidL hN hΩ (v i) : EuclideanSpace ℝ (Fin N) → ℝ) x ∂σ

theorem isWeakEllipticNeumannSolution_iff (hN : 0 < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (A : EuclideanSpace ℝ (Fin N) → Matrix (Fin k) (Fin k) ℝ)
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k))
    (u : SystemH1 Ω k) :
    IsWeakEllipticNeumannSolution hN hΩ A g h u ↔
      ∀ v : SystemH1 Ω k,
        (∑ i : Fin k, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ∑ i : Fin k, ∑ j : Fin k, A x i j * W1p.value (u j) x * W1p.value (v i) x) =
        ∫ x, ∑ i : Fin k,
          (h x i - g (systemTraceEval (systemTraceL hN hΩ u) x) i) *
            (frontierTraceEuclidL hN hΩ (v i) : EuclideanSpace ℝ (Fin N) → ℝ) x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by rfl

@[simp]
theorem isWeakEllipticNeumannSolution_zeroPotential (hN : 0 < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin k))
    (u : SystemH1 Ω k) :
    IsWeakEllipticNeumannSolution hN hΩ (fun _ ↦ (0 : Matrix (Fin k) (Fin k) ℝ)) g h u ↔
      ∀ v : SystemH1 Ω k,
        (∑ i : Fin k, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ) =
          ∫ x, ∑ i : Fin k,
            (h x i - g (systemTraceEval (systemTraceL hN hΩ u) x) i) *
              (frontierTraceEuclidL hN hΩ (v i) :
                EuclideanSpace ℝ (Fin N) → ℝ) x
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
  simp [IsWeakEllipticNeumannSolution]

end WeakSolution

end Papers.arxiv_1411_3184

end
