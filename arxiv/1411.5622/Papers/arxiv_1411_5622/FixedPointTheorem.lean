module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Richard I. Avery,
   "Fractional-order boundary value problem with Sturm-Liouville boundary conditions",
   arXiv:1411.5622v1, https://arxiv.org/abs/1411.5622v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import PaperLib.Dynamics.FixedPoints.ANRIndex
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract

import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Functional Compression-Expansion Fixed-Point Theorem on Cones

This module formalizes Section 3 of Douglas R. Anderson and Richard I. Avery,
*Fractional-order boundary value problem with Sturm-Liouville boundary conditions*
(`arXiv:1411.5622v1`), establishing the cone partial order, complete continuity, nonnegative
concave/convex/sublinear cone functionals, properties `(A1)` and `(A2)`, and the
Avery--Henderson--O'Regan functional compression-expansion fixed-point theorem via Dugundji's
convex extension theorem and the Granas--Leray--Schauder fixed-point index on metrizable ANRs.

## Main declarations

- `ConeLE`, `coneLE_refl`, `coneLE_antisymm`, `coneLE_trans`: partial order induced by a proper
  closed convex cone `IsProperConvexCone P`.
- `IsCompletelyContinuousOn`: continuous operator sending bounded subsets to relatively compact
  sets.
- `IsNonnegConcaveOn`, `IsNonnegConvexOn`, `IsNonnegSublinearOn`: nonnegative continuous
  concave, convex, and sublinear functionals on a cone.
- `SatisfiesPropertyA1`, `SatisfiesPropertyA2`: boundary expansion and compression functional
  conditions `(A1)` and `(A2)`.
- `exists_fixedPoint_averyHendersonORegan`: the Avery--Henderson--O'Regan functional
  compression-expansion fixed-point theorem under both `(K1)` and `(K2)`.

## Source correspondence

- `main.tex` (`arXiv:1411.5622v1`, Section 3, lines 355--444):
  - Definition 3.1: `IsProperConvexCone` (from `PaperLib.Analysis.FixedPoint.KrasnoselskiiCone`)
    and `ConeLE`.
  - Definition 3.2: `IsCompletelyContinuousOn`.
  - Definition 3.3: `IsNonnegConcaveOn`, `IsNonnegConvexOn`, `IsNonnegSublinearOn`.
  - Definition 3.4 (`\label{A1}`): `SatisfiesPropertyA1`.
  - Definition 3.5 (`\label{A2}`): `SatisfiesPropertyA2`.
  - Theorem 3.1 (`\label{fpt}`): `exists_fixedPoint_averyHendersonORegan`.
-/

@[expose] public section

namespace Papers.arxiv_1411_5622

open Dynamics Filter Metric Set Topology TopologicalSpace

/-! ### 1. Section 3 Definitions (Definitions 3.1--3.5) -/

/-- Partial order $x \le_P y \iff y - x \in P$ induced by a subset $P$ of an additive group $E$. -/
def ConeLE {E : Type*} [AddGroup E] (P : Set E) (x y : E) : Prop :=
  y - x ∈ P

/-- Definitional equality expanding `ConeLE P x y`. -/
lemma coneLE_def {E : Type*} [AddGroup E] (P : Set E) (x y : E) :
    ConeLE P x y = (y - x ∈ P) := rfl

/-- Membership characterization for `ConeLE P x y`. -/
@[simp, grind =]
lemma coneLE_iff {E : Type*} [AddGroup E] {P : Set E} {x y : E} :
    ConeLE P x y ↔ y - x ∈ P := Iff.rfl

/-- Reflexivity of the cone order induced by `IsProperConvexCone P`. -/
theorem coneLE_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : IsProperConvexCone P) (x : E) : ConeLE P x x := by
  rw [coneLE_iff, sub_self]
  exact hP.zero_mem

/-- Antisymmetry of the cone order induced by `IsProperConvexCone P`. -/
theorem coneLE_antisymm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : IsProperConvexCone P) {x y : E} (hxy : ConeLE P x y) (hyx : ConeLE P y x) :
    x = y := by
  have hneg : -(y - x) ∈ P := by rwa [neg_sub]
  have hzero : y - x = 0 := hP.eq_zero_of_neg_mem hxy hneg
  exact (sub_eq_zero.mp hzero).symm

/-- Transitivity of the cone order induced by `IsProperConvexCone P`. -/
theorem coneLE_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    (hP : IsProperConvexCone P) {x y z : E} (hxy : ConeLE P x y) (hyz : ConeLE P y z) :
    ConeLE P x z := by
  rw [coneLE_iff, ← sub_add_sub_cancel z y x]
  exact hP.add_mem hyz hxy

/-- An operator $A : E \to F$ is *completely continuous* on $D \subseteq E$ if it is continuous on
$D$ and maps bounded subsets of $D$ into sets with compact closure. -/
def IsCompletelyContinuousOn {E F : Type*} [NormedAddCommGroup E] [TopologicalSpace F]
    (A : E → F) (D : Set E) : Prop :=
  ContinuousOn A D ∧ ∀ S ⊆ D, Bornology.IsBounded S → IsCompact (closure (A '' S))

/-- Definitional equality expanding `IsCompletelyContinuousOn A D`. -/
lemma isCompletelyContinuousOn_def {E F : Type*} [NormedAddCommGroup E] [TopologicalSpace F]
    (A : E → F) (D : Set E) :
    IsCompletelyContinuousOn A D =
      (ContinuousOn A D ∧ ∀ S ⊆ D, Bornology.IsBounded S → IsCompact (closure (A '' S))) := rfl

/-- Equivalence characterizing `IsCompletelyContinuousOn A D`. -/
@[simp, grind =]
lemma isCompletelyContinuousOn_iff {E F : Type*} [NormedAddCommGroup E] [TopologicalSpace F]
    {A : E → F} {D : Set E} :
    IsCompletelyContinuousOn A D ↔
      ContinuousOn A D ∧ ∀ S ⊆ D, Bornology.IsBounded S → IsCompact (closure (A '' S)) := Iff.rfl

/-- A functional $\xi : E \to \mathbb{R}$ is a *nonnegative continuous concave functional* on
$P \subseteq E$ if $\xi$ is continuous on $P$, $\xi(x) \ge 0$ on $P$, and $\xi$ is concave on
$P$. -/
def IsNonnegConcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (ξ : E → ℝ) : Prop :=
  ContinuousOn ξ P ∧ (∀ x ∈ P, 0 ≤ ξ x) ∧ ConcaveOn ℝ P ξ

/-- Definitional equality expanding `IsNonnegConcaveOn P ξ`. -/
lemma isNonnegConcaveOn_def {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (ξ : E → ℝ) :
    IsNonnegConcaveOn P ξ =
      (ContinuousOn ξ P ∧ (∀ x ∈ P, 0 ≤ ξ x) ∧ ConcaveOn ℝ P ξ) := rfl

/-- Equivalence characterizing `IsNonnegConcaveOn P ξ`. -/
@[simp, grind =]
lemma isNonnegConcaveOn_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} {ξ : E → ℝ} :
    IsNonnegConcaveOn P ξ ↔
      ContinuousOn ξ P ∧ (∀ x ∈ P, 0 ≤ ξ x) ∧ ConcaveOn ℝ P ξ := Iff.rfl

/-- A functional $\varphi : E \to \mathbb{R}$ is a *nonnegative continuous convex functional* on
$P \subseteq E$ if $\varphi$ is continuous on $P$, $\varphi(x) \ge 0$ on $P$, and $\varphi$ is
convex on $P$. -/
def IsNonnegConvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (φ : E → ℝ) : Prop :=
  ContinuousOn φ P ∧ (∀ x ∈ P, 0 ≤ φ x) ∧ ConvexOn ℝ P φ

/-- Definitional equality expanding `IsNonnegConvexOn P φ`. -/
lemma isNonnegConvexOn_def {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (φ : E → ℝ) :
    IsNonnegConvexOn P φ =
      (ContinuousOn φ P ∧ (∀ x ∈ P, 0 ≤ φ x) ∧ ConvexOn ℝ P φ) := rfl

/-- Equivalence characterizing `IsNonnegConvexOn P φ`. -/
@[simp, grind =]
lemma isNonnegConvexOn_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} {φ : E → ℝ} :
    IsNonnegConvexOn P φ ↔
      ContinuousOn φ P ∧ (∀ x ∈ P, 0 ≤ φ x) ∧ ConvexOn ℝ P φ := Iff.rfl

/-- A functional $\psi : E \to \mathbb{R}$ is a *nonnegative continuous sublinear functional* on
$P \subseteq E$ if $\psi$ is continuous on $P$, $\psi(x) \ge 0$ on $P$, and
$\psi(t x) \le t \psi(x)$ for all $x \in P$ and $t \in [0, 1]$. -/
def IsNonnegSublinearOn {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    (P : Set E) (ψ : E → ℝ) : Prop :=
  ContinuousOn ψ P ∧ (∀ x ∈ P, 0 ≤ ψ x) ∧
    ∀ x ∈ P, ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ (t • x) ≤ t * ψ x

/-- Definitional equality expanding `IsNonnegSublinearOn P ψ`. -/
lemma isNonnegSublinearOn_def {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    (P : Set E) (ψ : E → ℝ) :
    IsNonnegSublinearOn P ψ =
      (ContinuousOn ψ P ∧ (∀ x ∈ P, 0 ≤ ψ x) ∧
        ∀ x ∈ P, ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ (t • x) ≤ t * ψ x) := rfl

/-- Equivalence characterizing `IsNonnegSublinearOn P ψ`. -/
@[simp, grind =]
lemma isNonnegSublinearOn_iff {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    {P : Set E} {ψ : E → ℝ} :
    IsNonnegSublinearOn P ψ ↔
      ContinuousOn ψ P ∧ (∀ x ∈ P, 0 ≤ ψ x) ∧
        ∀ x ∈ P, ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ (t • x) ≤ t * ψ x := Iff.rfl

/-- Property `(A1)` of Anderson and Avery for a functional $\varphi$ on a cone $P \subseteq E$
with respect to a bounded open neighborhood $\Omega$ of $0$: $\varphi$ is continuous and
nonnegative on $P$, and either (i) $\varphi$ is convex on $P$, vanishes only at $0$ on $P$, and has
$\inf_{x \in P \cap \partial \Omega} \varphi(x) > 0$; (ii) $\varphi$ is sublinear on $P$,
vanishes only at $0$ on $P$, and has $\inf_{x \in P \cap \partial \Omega} \varphi(x) > 0$; or
(iii) $\varphi$ is concave and unbounded on $P$. -/
def SatisfiesPropertyA1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (Ω : Set E) (φ : E → ℝ) : Prop :=
  ContinuousOn φ P ∧ (∀ x ∈ P, 0 ≤ φ x) ∧ (
    (ConvexOn ℝ P φ ∧ φ 0 = 0 ∧ (∀ x ∈ P, x ≠ 0 → φ x ≠ 0) ∧
      0 < sInf (φ '' (P ∩ frontier Ω))) ∨
    ((∀ x ∈ P, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (t • x) ≤ t * φ x) ∧ φ 0 = 0 ∧
      (∀ x ∈ P, x ≠ 0 → φ x ≠ 0) ∧ 0 < sInf (φ '' (P ∩ frontier Ω))) ∨
    (ConcaveOn ℝ P φ ∧ ¬ BddAbove (φ '' P)))

/-- Definitional equality expanding `SatisfiesPropertyA1 P Ω φ`. -/
lemma satisfiesPropertyA1_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (Ω : Set E) (φ : E → ℝ) :
    SatisfiesPropertyA1 P Ω φ =
      (ContinuousOn φ P ∧ (∀ x ∈ P, 0 ≤ φ x) ∧ (
        (ConvexOn ℝ P φ ∧ φ 0 = 0 ∧ (∀ x ∈ P, x ≠ 0 → φ x ≠ 0) ∧
          0 < sInf (φ '' (P ∩ frontier Ω))) ∨
        ((∀ x ∈ P, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (t • x) ≤ t * φ x) ∧ φ 0 = 0 ∧
          (∀ x ∈ P, x ≠ 0 → φ x ≠ 0) ∧ 0 < sInf (φ '' (P ∩ frontier Ω))) ∨
        (ConcaveOn ℝ P φ ∧ ¬ BddAbove (φ '' P)))) := rfl

/-- Equivalence characterizing `SatisfiesPropertyA1 P Ω φ`. -/
@[simp, grind =]
lemma satisfiesPropertyA1_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {Ω : Set E} {φ : E → ℝ} :
    SatisfiesPropertyA1 P Ω φ ↔
      ContinuousOn φ P ∧ (∀ x ∈ P, 0 ≤ φ x) ∧ (
        (ConvexOn ℝ P φ ∧ φ 0 = 0 ∧ (∀ x ∈ P, x ≠ 0 → φ x ≠ 0) ∧
          0 < sInf (φ '' (P ∩ frontier Ω))) ∨
        ((∀ x ∈ P, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (t • x) ≤ t * φ x) ∧ φ 0 = 0 ∧
          (∀ x ∈ P, x ≠ 0 → φ x ≠ 0) ∧ 0 < sInf (φ '' (P ∩ frontier Ω))) ∨
        (ConcaveOn ℝ P φ ∧ ¬ BddAbove (φ '' P))) := Iff.rfl

/-- Property `(A2)` of Anderson and Avery for a functional $\varphi$ on a cone $P \subseteq E$
with respect to $\Omega$: $\varphi$ is continuous and nonnegative on $P$, vanishes only at $0$ on
$P$, and is either (i) convex on $P$, (ii) sublinear on $P$, or (iii) superadditive on $P$. -/
def SatisfiesPropertyA2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (_Ω : Set E) (φ : E → ℝ) : Prop :=
  ContinuousOn φ P ∧ (∀ x ∈ P, 0 ≤ φ x) ∧ (
    (ConvexOn ℝ P φ ∧ φ 0 = 0 ∧ (∀ x ∈ P, x ≠ 0 → φ x ≠ 0)) ∨
    ((∀ x ∈ P, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (t • x) ≤ t * φ x) ∧ φ 0 = 0 ∧
      (∀ x ∈ P, x ≠ 0 → φ x ≠ 0)) ∨
    ((∀ x ∈ P, ∀ y ∈ P, φ (x + y) ≥ φ x + φ y) ∧ φ 0 = 0 ∧ (∀ x ∈ P, x ≠ 0 → φ x ≠ 0)))

/-- Definitional equality expanding `SatisfiesPropertyA2 P Ω φ`. -/
lemma satisfiesPropertyA2_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (Ω : Set E) (φ : E → ℝ) :
    SatisfiesPropertyA2 P Ω φ =
      (ContinuousOn φ P ∧ (∀ x ∈ P, 0 ≤ φ x) ∧ (
        (ConvexOn ℝ P φ ∧ φ 0 = 0 ∧ (∀ x ∈ P, x ≠ 0 → φ x ≠ 0)) ∨
        ((∀ x ∈ P, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (t • x) ≤ t * φ x) ∧ φ 0 = 0 ∧
          (∀ x ∈ P, x ≠ 0 → φ x ≠ 0)) ∨
        ((∀ x ∈ P, ∀ y ∈ P, φ (x + y) ≥ φ x + φ y) ∧ φ 0 = 0 ∧
          (∀ x ∈ P, x ≠ 0 → φ x ≠ 0)))) := rfl

/-- Equivalence characterizing `SatisfiesPropertyA2 P Ω φ`. -/
@[simp, grind =]
lemma satisfiesPropertyA2_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {Ω : Set E} {φ : E → ℝ} :
    SatisfiesPropertyA2 P Ω φ ↔
      ContinuousOn φ P ∧ (∀ x ∈ P, 0 ≤ φ x) ∧ (
        (ConvexOn ℝ P φ ∧ φ 0 = 0 ∧ (∀ x ∈ P, x ≠ 0 → φ x ≠ 0)) ∨
        ((∀ x ∈ P, ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (t • x) ≤ t * φ x) ∧ φ 0 = 0 ∧
          (∀ x ∈ P, x ≠ 0 → φ x ≠ 0)) ∨
        ((∀ x ∈ P, ∀ y ∈ P, φ (x + y) ≥ φ x + φ y) ∧ φ 0 = 0 ∧
          (∀ x ∈ P, x ≠ 0 → φ x ≠ 0))) := Iff.rfl

/-! ### 2. Boundary Ray Exclusion, Homotopy Construction, and ANR Index Calculations -/

section HomotopyAndIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma notMem_frontier_of_mem_open {Ω : Set E} (hΩ_open : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    x ∉ frontier Ω := by
  rw [frontier, hΩ_open.interior_eq]
  exact fun h ↦ h.2 hx

omit [NormedSpace ℝ E] in
private lemma exists_norm_bound_closure {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ closure Ω, ‖x‖ ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.closure.subset_closedBall (0 : E)
  refine ⟨max R₀ 1, by positivity, fun x hx ↦ ?_⟩
  have hx0 : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall] using hR₀ hx
  exact hx0.trans (le_max_left R₀ 1)

private lemma exists_cone_point_notMem_closure {P Ω : Set E} (hP : IsProperConvexCone P)
    (hΩ_bdd : Bornology.IsBounded Ω) {y : E} (hyP : y ∈ P) (hy0 : y ≠ 0) :
    ∃ u₀ ∈ P, u₀ ∉ closure Ω := by
  obtain ⟨R, hR, hR_bd⟩ := exists_norm_bound_closure hΩ_bdd
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let c : ℝ := (R + 1) / ‖y‖
  have hc : 0 ≤ c := by positivity
  refine ⟨c • y, hP.smul_mem hc hyP, fun hmem ↦ ?_⟩
  have hle : ‖c • y‖ ≤ R := hR_bd (c • y) hmem
  rw [norm_smul, Real.norm_of_nonneg hc] at hle
  have hce : c * ‖y‖ = R + 1 := div_mul_cancel₀ (R + 1) hynorm.ne'
  linarith

private lemma nonempty_inter_frontier_of_A1 {P Ω : Set E} {φ : E → ℝ}
    (hP : IsProperConvexCone P) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (h0Ω : (0 : E) ∈ Ω) (hA1 : SatisfiesPropertyA1 P Ω φ) :
    (P ∩ frontier Ω).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rcases hA1.2.2 with ⟨_, _, _, hinf⟩ | ⟨_, _, _, hinf⟩ | ⟨_, hunbdd⟩
  · simp [hempty] at hinf
  · simp [hempty] at hinf
  · have hsub : P ⊆ Ω := by
      intro x hxP
      by_contra hxΩ
      let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | t • x ∈ Ω}
      have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using h0Ω⟩
      have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
      let t₀ : ℝ := sSup S
      have ht₀_nonneg : 0 ≤ t₀ := le_csSup hS_bdd h0S
      have ht₀_le_one : t₀ ≤ 1 := csSup_le ⟨0, h0S⟩ (fun _ ht ↦ ht.1.2)
      have ht₀_cl : t₀ • x ∈ closure Ω := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        by_cases hx0 : x = 0
        · subst hx0
          exact ⟨0, h0Ω, by simpa using hε⟩
        · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let δ : ℝ := ε / ‖x‖
          have hδ : 0 < δ := div_pos hε hxnorm
          obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self t₀ hδ)
          refine ⟨s • x, hsS.2, ?_⟩
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr
            (le_csSup hS_bdd hsS))]
          have hdiff : t₀ - s < δ := by linarith
          calc (t₀ - s) * ‖x‖ < δ * ‖x‖ := mul_lt_mul_of_pos_right hdiff hxnorm
            _ = ε := div_mul_cancel₀ ε hxnorm.ne'
      have ht₀_notΩ : t₀ • x ∉ Ω := by
        intro ht₀Ω
        have ht₀_lt_one : t₀ < 1 := by
          refine lt_of_le_of_ne ht₀_le_one fun heq ↦ hxΩ ?_
          simpa [heq] using ht₀Ω
        have hcont_ray : Continuous (fun t : ℝ ↦ t • x) := continuous_id.smul continuous_const
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
          (hΩ_open.preimage hcont_ray) t₀ ht₀Ω
        let s : ℝ := min 1 (t₀ + δ / 2)
        have hs_gt : t₀ < s := lt_min ht₀_lt_one (by linarith)
        have hs_dist : dist s t₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
          have hs_le : s ≤ t₀ + δ / 2 := min_le_right _ _
          linarith
        have hsS : s ∈ S :=
          ⟨⟨ht₀_nonneg.trans hs_gt.le, min_le_left _ _⟩,
            hball (Metric.mem_ball.mpr hs_dist)⟩
        exact not_lt_of_ge (le_csSup hS_bdd hsS) hs_gt
      have hfr : t₀ • x ∈ frontier Ω := by
        rw [frontier, hΩ_open.interior_eq]
        exact ⟨ht₀_cl, ht₀_notΩ⟩
      have hmem : t₀ • x ∈ P ∩ frontier Ω := ⟨hP.smul_mem ht₀_nonneg hxP, hfr⟩
      rw [hempty] at hmem
      exact Set.notMem_empty _ hmem
    have hP_zero : ∀ x ∈ P, x = 0 := by
      intro x hxP
      by_contra hx0
      obtain ⟨u₀, hu₀P, hu₀_not⟩ := exists_cone_point_notMem_closure hP hΩ_bdd hxP hx0
      exact hu₀_not (subset_closure (hsub hu₀P))
    refine hunbdd ⟨φ 0, ?_⟩
    rintro _ ⟨x, hxP, rfl⟩
    rw [hP_zero x hxP]

private lemma pos_of_A2_ne_zero {P Ω : Set E} {φ : E → ℝ}
    (hA2 : SatisfiesPropertyA2 P Ω φ) {x : E} (hxP : x ∈ P) (hx0 : x ≠ 0) : 0 < φ x := by
  have hnonneg : 0 ≤ φ x := hA2.2.1 x hxP
  have hne : φ x ≠ 0 := by
    rcases hA2.2.2 with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩
    · exact hne x hxP hx0
    · exact hne x hxP hx0
    · exact hne x hxP hx0
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Under Property `(A2)` and $\varphi(\tilde{A} y) \le \varphi(y)$ on $P \cap \partial\Omega$, no
boundary point $y \in P \cap \partial\Omega$ satisfies $y = \mu \tilde{A} y$ for
$\mu \in (0, 1)$. -/
theorem ray_boundary_impossible_of_A2 {P Ω : Set E} {φ : E → ℝ} {Ã : E → E}
    (hP : IsProperConvexCone P) (hΩ_open : IsOpen Ω) (h0Ω : (0 : E) ∈ Ω)
    (hA2 : SatisfiesPropertyA2 P Ω φ) (hÃ_maps : ∀ x, Ã x ∈ P)
    (hφ_le : ∀ x ∈ P ∩ frontier Ω, φ (Ã x) ≤ φ x)
    {y : E} (hy : y ∈ P ∩ frontier Ω) {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    y ≠ μ • Ã y := by
  intro hray
  have hy0 : y ≠ 0 := fun h0 ↦ notMem_frontier_of_mem_open hΩ_open h0Ω (h0 ▸ hy.2)
  have hzP : Ã y ∈ P := hÃ_maps y
  have hz0 : Ã y ≠ 0 := by
    intro hz
    rw [hz, smul_zero] at hray
    exact hy0 hray
  have hφz_pos : 0 < φ (Ã y) := pos_of_A2_ne_zero hA2 hzP hz0
  have hφ_bdry : φ (Ã y) ≤ φ y := hφ_le y hy
  rcases hA2.2.2 with ⟨hconv, hφ0, _⟩ | ⟨hsub, _, _⟩ | ⟨hsup, _, _⟩
  · have hy_comb : y = (1 - μ) • (0 : E) + μ • Ã y := by
      rw [smul_zero, zero_add]
      exact hray
    have hle := hconv.2 hP.zero_mem hzP (sub_nonneg.mpr hμ.2.le) hμ.1.le (sub_add_cancel 1 μ)
    rw [← hy_comb, hφ0, smul_zero, zero_add, smul_eq_mul] at hle
    nlinarith [hμ.2]
  · have hle := hsub (Ã y) hzP μ ⟨hμ.1.le, hμ.2.le⟩
    rw [← hray] at hle
    nlinarith [hμ.2]
  · have hz_split : Ã y = y + (1 - μ) • Ã y := by
      calc Ã y = (μ + (1 - μ)) • Ã y := by rw [add_sub_cancel, one_smul]
        _ = μ • Ã y + (1 - μ) • Ã y := add_smul _ _ _
        _ = y + (1 - μ) • Ã y := by rw [← hray]
    have hwP : (1 - μ) • Ã y ∈ P := hP.smul_mem (sub_nonneg.mpr hμ.2.le) hzP
    have hw0 : (1 - μ) • Ã y ≠ 0 := smul_ne_zero (sub_ne_zero.mpr hμ.2.ne') hz0
    have hφw_pos : 0 < φ ((1 - μ) • Ã y) := pos_of_A2_ne_zero hA2 hwP hw0
    have hge := hsup y hy.1 ((1 - μ) • Ã y) hwP
    rw [← hz_split] at hge
    linarith

private lemma concave_nonneg_add_ge_left {P : Set E} {φ : E → ℝ}
    (hP : IsProperConvexCone P) (hnonneg : ∀ x ∈ P, 0 ≤ φ x) (hconc : ConcaveOn ℝ P φ)
    {a b : E} (ha : a ∈ P) (hb : b ∈ P) : φ a ≤ φ (a + b) := by
  have htend0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) * φ a) atTop (𝓝 (φ a)) := by
    simpa using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htend0).mul (tendsto_const_nhds (x := φ a))
  refine le_of_tendsto' htend fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let t : ℝ := ((n : ℝ) + 1)⁻¹
  have ht0 : 0 ≤ t := inv_nonneg.mpr hn_pos.le
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hwP : a + ((n : ℝ) + 1) • b ∈ P := hP.add_mem ha (hP.smul_mem hn_pos.le hb)
  have hcomb : (1 - t) • a + t • (a + ((n : ℝ) + 1) • b) = a + b := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hge := hconc.2 ha hwP (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hge
  have htail : 0 ≤ t * φ (a + ((n : ℝ) + 1) • b) := mul_nonneg ht0 (hnonneg _ hwP)
  linarith

private lemma exists_upper_bound_concave_on_bounded {P Ω : Set E} {φ : E → ℝ}
    (hP : IsProperConvexCone P) (hΩ_bdd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn φ P) (hconc : ConcaveOn ℝ P φ) :
    ∃ B : ℝ, ∀ x ∈ P ∩ closure Ω, φ x ≤ B := by
  obtain ⟨R, hR, hR_bd⟩ := exists_norm_bound_closure hΩ_bdd
  have hcont0 : ContinuousWithinAt φ P 0 := hcont 0 hP.zero_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont0 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  let N : ℕ := k + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hR_lt : R < (N : ℝ) * δ := by
    have hk' : R < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
    have hstep : (k : ℝ) * δ < (N : ℝ) * δ := by
      dsimp [N]
      push_cast
      nlinarith
    linarith
  refine ⟨φ 0 + N, fun x ⟨hxP, hxΩ⟩ ↦ ?_⟩
  let z : E := (N : ℝ)⁻¹ • x
  have hzP : z ∈ P := hP.smul_mem (inv_nonneg.mpr hN_pos.le) hxP
  have hz_dist : dist z 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (N : ℝ)⁻¹ * ‖x‖ ≤ (N : ℝ)⁻¹ * R :=
          mul_le_mul_of_nonneg_left (hR_bd x hxΩ) (inv_nonneg.mpr hN_pos.le)
      _ < δ := by
          rw [inv_mul_lt_iff₀ hN_pos]
          linarith
  have hφz : φ z ≤ φ 0 + 1 := by
    have hd := hball hzP hz_dist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hz_comb : (1 - (N : ℝ)⁻¹) • (0 : E) + (N : ℝ)⁻¹ • x = z := by
    rw [smul_zero, zero_add]
  have hge := hconc.2 hP.zero_mem hxP (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
    dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])))
    (inv_nonneg.mpr hN_pos.le) (sub_add_cancel 1 (N : ℝ)⁻¹)
  rw [hz_comb] at hge
  have hmul : (N : ℝ) * ((1 - (N : ℝ)⁻¹) * φ 0 + (N : ℝ)⁻¹ * φ x) ≤ (N : ℝ) * (φ 0 + 1) :=
    mul_le_mul_of_nonneg_left (hge.trans hφz) hN_pos.le
  have hlin : (N : ℝ) * ((1 - (N : ℝ)⁻¹) * φ 0 + (N : ℝ)⁻¹ * φ x) =
      ((N : ℝ) - 1) * φ 0 + φ x := by
    have hinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN_pos.ne'
    calc (N : ℝ) * ((1 - (N : ℝ)⁻¹) * φ 0 + (N : ℝ)⁻¹ * φ x)
        = ((N : ℝ) - (N : ℝ) * (N : ℝ)⁻¹) * φ 0 + ((N : ℝ) * (N : ℝ)⁻¹) * φ x := by ring
      _ = ((N : ℝ) - 1) * φ 0 + φ x := by rw [hinv, one_mul]
  linarith

private lemma exists_dual_pos_on_cone {P : Set E} (hP : IsProperConvexCone P)
    {y₀ : E} (hy₀P : y₀ ∈ P) (hy₀0 : y₀ ≠ 0) :
    ∃ f : StrongDual ℝ E, (∀ z ∈ P, 0 ≤ f z) ∧ 0 < f y₀ := by
  have hneg_notMem : -y₀ ∉ P := fun hneg ↦ hy₀0 (hP.eq_zero_of_neg_mem hy₀P hneg)
  obtain ⟨f, u, hfu_lt, hu_lt⟩ :=
    geometric_hahn_banach_point_closed hP.convex hP.isClosed hneg_notMem
  have hu_neg : u < 0 := by
    have h0 := hu_lt 0 hP.zero_mem
    rwa [map_zero] at h0
  refine ⟨f, fun z hzP ↦ ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    let c : ℝ := (u - 1) / f z
    have hc : 0 ≤ c := div_nonneg_of_nonpos (by linarith) hlt.le
    have hcz := hu_lt (c • z) (hP.smul_mem hc hzP)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ (u - 1) hlt.ne] at hcz
    linarith
  · rw [map_neg] at hfu_lt
    linarith

private lemma homotopy_of_A1_concave {P Ω : Set E} {φ : E → ℝ} {Ã : E → E}
    (hP : IsProperConvexCone P) (hΩ_bdd : Bornology.IsBounded Ω)
    (hcont : ContinuousOn φ P) (hnonneg : ∀ x ∈ P, 0 ≤ φ x)
    (hconc : ConcaveOn ℝ P φ) (hunbdd : ¬ BddAbove (φ '' P))
    (hÃ_cont : Continuous Ã) (hÃ_maps : ∀ x, Ã x ∈ P) (hÃ_comp : IsCompact (closure (Ã '' univ)))
    (hφ_ge : ∀ y ∈ P ∩ frontier Ω, φ y ≤ φ (Ã y))
    (hÃ_no_fp : ∀ y ∈ P ∩ frontier Ω, Ã y ≠ y) :
    ∃ H : ℝ × E → E, Continuous H ∧
      (∀ p : ℝ × E, H p ∈ P) ∧
      (∀ x ∈ P ∩ closure Ω, H (0, x) = Ã x) ∧
      IsCompact (closure (H '' (Set.Icc (0 : ℝ) 1 ×ˢ (P ∩ closure Ω)))) ∧
      (∀ x ∈ P ∩ closure Ω, H (1, x) ≠ x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ P ∩ frontier Ω, H (t, y) ≠ y) := by
  obtain ⟨B, hB⟩ := exists_upper_bound_concave_on_bounded hP hΩ_bdd hcont hconc
  have hex_u₀ : ∃ u₀ ∈ P, B < φ u₀ := by
    by_contra hle
    push Not at hle
    exact hunbdd ⟨B, by rintro _ ⟨x, hxP, rfl⟩; exact hle x hxP⟩
  obtain ⟨u₀, hu₀P, hBu₀⟩ := hex_u₀
  let α : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hα_cont : Continuous α := continuous_const.max (continuous_const.min continuous_id)
  have hα_nonneg : ∀ t : ℝ, 0 ≤ α t := fun t ↦ le_max_left 0 _
  have hα0 : α 0 = 0 := by simp [α]
  have hα1 : α 1 = 1 := by simp [α]
  let H : ℝ × E → E := fun p ↦ Ã p.2 + α p.1 • u₀
  have hH_cont : Continuous H :=
    (hÃ_cont.comp continuous_snd).add ((hα_cont.comp continuous_fst).smul continuous_const)
  have hH_maps : ∀ p : ℝ × E, H p ∈ P :=
    fun p ↦ hP.add_mem (hÃ_maps p.2) (hP.smul_mem (hα_nonneg p.1) hu₀P)
  have hH0 : ∀ x ∈ P ∩ closure Ω, H (0, x) = Ã x := by
    intro x _
    simp [H, hα0]
  have hH_comp : IsCompact (closure (H '' (Set.Icc (0 : ℝ) 1 ×ˢ (P ∩ closure Ω)))) := by
    let K₀ : Set E := H '' (Set.Icc (0 : ℝ) 1 ×ˢ closure (Ã '' univ))
    have hK₀_comp : IsCompact K₀ := (isCompact_Icc.prod hÃ_comp).image hH_cont
    have hsub : H '' (Set.Icc (0 : ℝ) 1 ×ˢ (P ∩ closure Ω)) ⊆
        (fun p : ℝ × E ↦ p.2 + α p.1 • u₀) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure (Ã '' univ)) := by
      rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      exact ⟨(t, Ã x), ⟨ht, subset_closure ⟨x, mem_univ x, rfl⟩⟩, rfl⟩
    have hK₁_comp : IsCompact ((fun p : ℝ × E ↦ p.2 + α p.1 • u₀) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ closure (Ã '' univ))) :=
      (isCompact_Icc.prod hÃ_comp).image
        (continuous_snd.add ((hα_cont.comp continuous_fst).smul continuous_const))
    exact hK₁_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub hK₁_comp.isClosed)
  have hH1 : ∀ x ∈ P ∩ closure Ω, H (1, x) ≠ x := by
    intro x hx hfix
    have hφ_ge_u₀ : φ u₀ ≤ φ (Ã x + u₀) := by
      rw [add_comm]
      exact concave_nonneg_add_ge_left hP hnonneg hconc hu₀P (hÃ_maps x)
    have h1 : H (1, x) = Ã x + u₀ := by simp [H, hα1]
    rw [h1] at hfix
    have hle := hB x hx
    linarith [hfix ▸ hφ_ge_u₀]
  have hH_bdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ P ∩ frontier Ω, H (t, y) ≠ y := by
    intro t ht y hy hfix
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hH0 y ⟨hy.1, frontier_subset_closure hy.2⟩] at hfix
      exact hÃ_no_fp y hy hfix
    · have hαt : α t = t := by
        simp [α, max_eq_right ht.1, min_eq_right ht.2]
      have hcomb : (1 - t) • Ã y + t • (Ã y + u₀) = Ã y + t • u₀ := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      have hconc_ge := hconc.2 (hÃ_maps y) (hP.add_mem (hÃ_maps y) hu₀P)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      rw [hcomb] at hconc_ge
      have hH_eq : H (t, y) = Ã y + t • u₀ := by simp [H, hαt]
      rw [hH_eq] at hfix
      rw [hfix, smul_eq_mul, smul_eq_mul] at hconc_ge
      have hφ_u₀ : φ u₀ ≤ φ (Ã y + u₀) := by
        rw [add_comm]
        exact concave_nonneg_add_ge_left hP hnonneg hconc hu₀P (hÃ_maps y)
      have hφ_y_le : φ y ≤ φ (Ã y) := hφ_ge y hy
      have hφ_y_B : φ y ≤ B := hB y ⟨hy.1, frontier_subset_closure hy.2⟩
      have hstep : (1 - t) * φ y + t * φ u₀ ≤ φ y := by
        nlinarith [sub_nonneg.mpr ht.2, ht_pos]
      nlinarith
  exact ⟨H, hH_cont, hH_maps, hH0, hH_comp, hH1, hH_bdry⟩

private lemma exists_homotopy_from_norm_repulsion {P Ω : Set E} {Ã : E → E}
    (hP : IsProperConvexCone P) (hΩ_bdd : Bornology.IsBounded Ω)
    (hÃ_cont : Continuous Ã) (hÃ_maps : ∀ x, Ã x ∈ P) (hÃ_comp : IsCompact (closure (Ã '' univ)))
    {y₀ : E} (hy₀P : y₀ ∈ P) (hy₀0 : y₀ ≠ 0)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hÃ_norm : ∀ y ∈ P ∩ frontier Ω, δ₀ ≤ ‖Ã y‖)
    (h_ray_ge_one : ∀ y ∈ P ∩ frontier Ω, ∀ l : ℝ, 1 ≤ l → l • Ã y ≠ y) :
    ∃ H : ℝ × E → E, Continuous H ∧
      (∀ p : ℝ × E, H p ∈ P) ∧
      (∀ x ∈ P ∩ closure Ω, H (0, x) = Ã x) ∧
      IsCompact (closure (H '' (Set.Icc (0 : ℝ) 1 ×ˢ (P ∩ closure Ω)))) ∧
      (∀ x ∈ P ∩ closure Ω, H (1, x) ≠ x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ P ∩ frontier Ω, H (t, y) ≠ y) := by
  obtain ⟨R, hR, hR_bd⟩ := exists_norm_bound_closure hΩ_bdd
  obtain ⟨f, hf_nonneg, hfy₀_pos⟩ := exists_dual_pos_on_cone hP hy₀P hy₀0
  let c : ℝ := (‖f‖ * R + 1) / f y₀
  have hc : 0 ≤ c := by positivity
  let u₀ : E := c • y₀
  have hu₀P : u₀ ∈ P := hP.smul_mem hc hy₀P
  have hfu₀ : ‖f‖ * R + 1 ≤ f u₀ := by
    dsimp [u₀, c]
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfy₀_pos.ne']
  let M : ℝ := (R + ‖u₀‖ + 1) / δ₀ + 1
  have hM_gt_one : 1 < M := by
    have : 0 < (R + ‖u₀‖ + 1) / δ₀ := by positivity
    linarith
  let α : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 * t))
  let β : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 * t - 1))
  have hα_cont : Continuous α :=
    continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))
  have hβ_cont : Continuous β :=
    continuous_const.max
      (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))
  let H : ℝ × E → E := fun p ↦ (1 + α p.1 * (M - 1)) • Ã p.2 + β p.1 • u₀
  have hcoeff1 : ∀ t : ℝ, 0 ≤ 1 + α t * (M - 1) := by
    intro t
    have hα0 : 0 ≤ α t := le_max_left 0 _
    nlinarith
  have hcoeff2 : ∀ t : ℝ, 0 ≤ β t := fun t ↦ le_max_left 0 _
  have hH_cont : Continuous H :=
    (((continuous_const.add ((hα_cont.comp continuous_fst).mul continuous_const)).smul
      (hÃ_cont.comp continuous_snd)).add
      ((hβ_cont.comp continuous_fst).smul continuous_const))
  have hH_maps : ∀ p : ℝ × E, H p ∈ P :=
    fun p ↦ hP.add_mem (hP.smul_mem (hcoeff1 p.1) (hÃ_maps p.2))
      (hP.smul_mem (hcoeff2 p.1) hu₀P)
  have hH0 : ∀ x ∈ P ∩ closure Ω, H (0, x) = Ã x := by
    intro x _
    have hα0 : α 0 = 0 := by simp [α]
    have hβ0 : β 0 = 0 := by simp [β]
    simp [H, hα0, hβ0]
  have hH_comp : IsCompact (closure (H '' (Set.Icc (0 : ℝ) 1 ×ˢ (P ∩ closure Ω)))) := by
    let G : ℝ × E → E := fun p ↦ (1 + α p.1 * (M - 1)) • p.2 + β p.1 • u₀
    have hG_cont : Continuous G :=
      (((continuous_const.add ((hα_cont.comp continuous_fst).mul continuous_const)).smul
        continuous_snd).add ((hβ_cont.comp continuous_fst).smul continuous_const))
    have hG_comp : IsCompact (G '' (Set.Icc (0 : ℝ) 1 ×ˢ closure (Ã '' univ))) :=
      (isCompact_Icc.prod hÃ_comp).image hG_cont
    have hsub : H '' (Set.Icc (0 : ℝ) 1 ×ˢ (P ∩ closure Ω)) ⊆
        G '' (Set.Icc (0 : ℝ) 1 ×ˢ closure (Ã '' univ)) := by
      rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      exact ⟨(t, Ã x), ⟨ht, subset_closure ⟨x, mem_univ x, rfl⟩⟩, rfl⟩
    exact hG_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub hG_comp.isClosed)
  have hH1 : ∀ x ∈ P ∩ closure Ω, H (1, x) ≠ x := by
    intro x hx hfix
    have hα1 : α 1 = 1 := by simp [α]
    have hβ1 : β 1 = 1 := by dsimp [β]; norm_num
    have h1 : H (1, x) = M • Ã x + u₀ := by simp [H, hα1, hβ1]
    rw [h1] at hfix
    have hf_val : f (M • Ã x + u₀) = f x := congrArg f hfix
    rw [map_add, map_smul, smul_eq_mul] at hf_val
    have hM_nonneg : 0 ≤ M := by linarith
    have hterm1 : 0 ≤ M * f (Ã x) := mul_nonneg hM_nonneg (hf_nonneg (Ã x) (hÃ_maps x))
    have hfx_le : f x ≤ ‖f‖ * R := by
      calc f x ≤ |f x| := le_abs_self _
        _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
        _ ≤ ‖f‖ * R := mul_le_mul_of_nonneg_left (hR_bd x hx.2) (norm_nonneg f)
    linarith
  have hH_bdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ P ∩ frontier Ω, H (t, y) ≠ y := by
    intro t ht y hy hfix
    by_cases ht_half : t ≤ 1 / 2
    · have hαt : α t = 2 * t := by
        simp [α, max_eq_right (by linarith [ht.1] : 0 ≤ 2 * t),
          min_eq_right (by linarith : 2 * t ≤ 1)]
      have hβt : β t = 0 := by
        dsimp [β]
        rw [min_eq_right (by linarith : 2 * t - 1 ≤ 1),
          max_eq_left (by linarith : 2 * t - 1 ≤ 0)]
      have hHt : H (t, y) = (1 + (2 * t) * (M - 1)) • Ã y := by
        simp [H, hαt, hβt]
      rw [hHt] at hfix
      have hl : 1 ≤ 1 + (2 * t) * (M - 1) := by nlinarith [ht.1, hM_gt_one]
      exact h_ray_ge_one y hy (1 + (2 * t) * (M - 1)) hl hfix
    · push Not at ht_half
      have hαt : α t = 1 := by
        simp [α, min_eq_left (by linarith : 1 ≤ 2 * t)]
      have hβt : β t = 2 * t - 1 := by
        simp [β, max_eq_right (by linarith : 0 ≤ 2 * t - 1),
          min_eq_right (by linarith [ht.2] : 2 * t - 1 ≤ 1)]
      have hβ_le : β t ≤ 1 := by linarith [ht.2]
      have hHt : H (t, y) = M • Ã y + β t • u₀ := by
        simp [H, hαt, hβt]
      rw [hHt] at hfix
      have hM_nonneg : 0 ≤ M := by linarith
      have hnorm_ge : M * δ₀ ≤ ‖M • Ã y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hM_nonneg]
        exact mul_le_mul_of_nonneg_left (hÃ_norm y hy) hM_nonneg
      have hMδ : R + ‖u₀‖ + 1 ≤ M * δ₀ := by
        dsimp [M]
        rw [add_mul, div_mul_cancel₀ _ hδ₀.ne']
        linarith
      have htri : ‖M • Ã y‖ ≤ ‖M • Ã y + β t • u₀‖ + ‖β t • u₀‖ := by
        calc ‖M • Ã y‖ = ‖(M • Ã y + β t • u₀) - β t • u₀‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖M • Ã y + β t • u₀‖ + ‖β t • u₀‖ := norm_sub_le _ _
      have hβ_norm : ‖β t • u₀‖ ≤ ‖u₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hcoeff2 t)]
        nlinarith [norm_nonneg u₀]
      have hy_norm : ‖y‖ ≤ R := hR_bd y (frontier_subset_closure hy.2)
      rw [hfix] at htri
      linarith
  exact ⟨H, hH_cont, hH_maps, hH0, hH_comp, hH1, hH_bdry⟩

/-- Under Property `(A1)`, $\varphi(y) \le \varphi(\tilde{A} y)$ on $P \cap \partial\Omega$, and
absence of fixed points of $\tilde{A}$ on $P \cap \partial\Omega$, there exists a continuous
compact homotopy $H : \mathbb{R} \times E \to E$ into $P$ starting at $\tilde{A}$, fixed-point-free
on $P \cap \overline{\Omega}$ at $t = 1$, and fixed-point-free on $P \cap \partial\Omega$ for all
$t \in [0, 1]$. -/
theorem homotopy_of_A1 {P Ω : Set E} {φ : E → ℝ} {Ã : E → E}
    (hP : IsProperConvexCone P) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (h0Ω : (0 : E) ∈ Ω) (hA1 : SatisfiesPropertyA1 P Ω φ)
    (hÃ_cont : Continuous Ã) (hÃ_maps : ∀ x, Ã x ∈ P) (hÃ_comp : IsCompact (closure (Ã '' univ)))
    (hφ_ge : ∀ y ∈ P ∩ frontier Ω, φ y ≤ φ (Ã y))
    (hÃ_no_fp : ∀ y ∈ P ∩ frontier Ω, Ã y ≠ y) :
    ∃ H : ℝ × E → E, Continuous H ∧
      (∀ p : ℝ × E, H p ∈ P) ∧
      (∀ x ∈ P ∩ closure Ω, H (0, x) = Ã x) ∧
      IsCompact (closure (H '' (Set.Icc (0 : ℝ) 1 ×ˢ (P ∩ closure Ω)))) ∧
      (∀ x ∈ P ∩ closure Ω, H (1, x) ≠ x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ P ∩ frontier Ω, H (t, y) ≠ y) := by
  have hfr_ne : (P ∩ frontier Ω).Nonempty :=
    nonempty_inter_frontier_of_A1 hP hΩ_open hΩ_bdd h0Ω hA1
  rcases hA1.2.2 with ⟨hconv, hφ0, _, hinf_pos⟩ | ⟨hsub, hφ0, _, hinf_pos⟩ | ⟨hconc, hunbdd⟩
  · obtain ⟨y₀, hy₀⟩ := hfr_ne
    have hy₀0 : y₀ ≠ 0 := fun h0 ↦ notMem_frontier_of_mem_open hΩ_open h0Ω (h0 ▸ hy₀.2)
    let m : ℝ := sInf (φ '' (P ∩ frontier Ω))
    have hbdd_below : BddBelow (φ '' (P ∩ frontier Ω)) :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hA1.2.1 x hx.1⟩
    have hm_le : ∀ y ∈ P ∩ frontier Ω, m ≤ φ y :=
      fun y hy ↦ csInf_le hbdd_below ⟨y, hy, rfl⟩
    have hcont0 : ContinuousWithinAt φ P 0 := hA1.1 0 hP.zero_mem
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousWithinAt_iff.mp hcont0 m hinf_pos
    have hÃ_norm : ∀ y ∈ P ∩ frontier Ω, δ₀ ≤ ‖Ã y‖ := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have hd := hball (hÃ_maps y) (by simpa [dist_zero_right] using hlt)
      rw [hφ0, Real.dist_eq, sub_zero, abs_of_nonneg (hA1.2.1 _ (hÃ_maps y))] at hd
      have hmy := hm_le y hy
      have hge := hφ_ge y hy
      linarith
    have h_ray_ge_one : ∀ y ∈ P ∩ frontier Ω, ∀ l : ℝ, 1 ≤ l → l • Ã y ≠ y := by
      intro y hy l hl hray
      rcases eq_or_lt_of_le hl with rfl | hl_gt
      · rw [one_smul] at hray
        exact hÃ_no_fp y hy hray
      · have hl_pos : 0 < l := by linarith
        have hinv_pos : 0 < l⁻¹ := inv_pos.mpr hl_pos
        have hinv_lt : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl_gt
        have hÃy_eq : Ã y = l⁻¹ • y := by
          calc Ã y = (l⁻¹ * l) • Ã y := by rw [inv_mul_cancel₀ hl_pos.ne', one_smul]
            _ = l⁻¹ • (l • Ã y) := mul_smul _ _ _
            _ = l⁻¹ • y := by rw [hray]
        have hcomb : (1 - l⁻¹) • (0 : E) + l⁻¹ • y = Ã y := by
          rw [smul_zero, zero_add, hÃy_eq]
        have hle := hconv.2 hP.zero_mem hy.1 (sub_nonneg.mpr hinv_lt.le) hinv_pos.le
          (sub_add_cancel 1 l⁻¹)
        rw [hcomb, hφ0, smul_zero, zero_add, smul_eq_mul] at hle
        have hmy := hm_le y hy
        have hge := hφ_ge y hy
        nlinarith [hinv_lt]
    exact exists_homotopy_from_norm_repulsion hP hΩ_bdd hÃ_cont hÃ_maps hÃ_comp
      hy₀.1 hy₀0 hδ₀ hÃ_norm h_ray_ge_one
  · obtain ⟨y₀, hy₀⟩ := hfr_ne
    have hy₀0 : y₀ ≠ 0 := fun h0 ↦ notMem_frontier_of_mem_open hΩ_open h0Ω (h0 ▸ hy₀.2)
    let m : ℝ := sInf (φ '' (P ∩ frontier Ω))
    have hbdd_below : BddBelow (φ '' (P ∩ frontier Ω)) :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hA1.2.1 x hx.1⟩
    have hm_le : ∀ y ∈ P ∩ frontier Ω, m ≤ φ y :=
      fun y hy ↦ csInf_le hbdd_below ⟨y, hy, rfl⟩
    have hcont0 : ContinuousWithinAt φ P 0 := hA1.1 0 hP.zero_mem
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousWithinAt_iff.mp hcont0 m hinf_pos
    have hÃ_norm : ∀ y ∈ P ∩ frontier Ω, δ₀ ≤ ‖Ã y‖ := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have hd := hball (hÃ_maps y) (by simpa [dist_zero_right] using hlt)
      rw [hφ0, Real.dist_eq, sub_zero, abs_of_nonneg (hA1.2.1 _ (hÃ_maps y))] at hd
      have hmy := hm_le y hy
      have hge := hφ_ge y hy
      linarith
    have h_ray_ge_one : ∀ y ∈ P ∩ frontier Ω, ∀ l : ℝ, 1 ≤ l → l • Ã y ≠ y := by
      intro y hy l hl hray
      rcases eq_or_lt_of_le hl with rfl | hl_gt
      · rw [one_smul] at hray
        exact hÃ_no_fp y hy hray
      · have hl_pos : 0 < l := by linarith
        have hinv_pos : 0 < l⁻¹ := inv_pos.mpr hl_pos
        have hinv_lt : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl_gt
        have hÃy_eq : Ã y = l⁻¹ • y := by
          calc Ã y = (l⁻¹ * l) • Ã y := by rw [inv_mul_cancel₀ hl_pos.ne', one_smul]
            _ = l⁻¹ • (l • Ã y) := mul_smul _ _ _
            _ = l⁻¹ • y := by rw [hray]
        have hle := hsub y hy.1 l⁻¹ ⟨hinv_pos.le, hinv_lt.le⟩
        rw [← hÃy_eq] at hle
        have hmy := hm_le y hy
        have hge := hφ_ge y hy
        nlinarith [hinv_lt]
    exact exists_homotopy_from_norm_repulsion hP hΩ_bdd hÃ_cont hÃ_maps hÃ_comp
      hy₀.1 hy₀0 hδ₀ hÃ_norm h_ray_ge_one
  · exact homotopy_of_A1_concave hP hΩ_bdd hA1.1 hA1.2.1 hconc hunbdd
      hÃ_cont hÃ_maps hÃ_comp hφ_ge hÃ_no_fp

omit [NormedSpace ℝ E] in
private lemma subtypeVal_closure_sdiff_subset_frontier {P Ω : Set E} (hΩ_open : IsOpen Ω)
    {x : ↥P} (hx : x ∈ closure ((Subtype.val : ↥P → E) ⁻¹' Ω) \
      ((Subtype.val : ↥P → E) ⁻¹' Ω)) :
    (x : E) ∈ P ∩ frontier Ω := by
  refine ⟨x.2, ?_, ?_⟩
  · have hcl : ((Subtype.val : ↥P → E) '' closure ((Subtype.val : ↥P → E) ⁻¹' Ω)) ⊆
        closure Ω :=
      (image_closure_subset_closure_image continuous_subtype_val).trans
        (closure_mono (image_preimage_subset _ _))
    exact hcl ⟨x, hx.1, rfl⟩
  · rw [hΩ_open.interior_eq]
    exact hx.2

private lemma isCompact_closure_image_subcone {P : Set E} (hP : IsProperConvexCone P)
    {S : Set ↥P} {K₀ : Set E} (hK₀ : IsCompact K₀)
    (hsub : ((Subtype.val : ↥P → E) '' S) ⊆ K₀) :
    IsCompact (closure S) := by
  have hcl : ((Subtype.val : ↥P → E) '' closure S) ⊆ K₀ :=
    (image_closure_subset_closure_image continuous_subtype_val).trans
      (closure_minimal hsub hK₀.isClosed)
  exact (hP.isClosed.isClosedEmbedding_subtypeVal).isCompact_preimage hK₀
    |>.of_isClosed_subset isClosed_closure fun x hx ↦ hcl ⟨x, hx, rfl⟩

private lemma isCompactAdmissibleMapHomotopyOn_subcone {P : Set E}
    (hP : IsProperConvexCone P) {U : Set ↥P} (hU : IsOpen U) {H : ℝ → ↥P → ↥P}
    (hH_cont : ContinuousOn (fun p : ℝ × ↥P ↦ H p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure U))
    {K₀ : Set E} (hK₀ : IsCompact K₀)
    (hH_img : ((Subtype.val : ↥P → E) '' ((fun p : ℝ × ↥P ↦ H p.1 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ U))) ⊆ K₀)
    (hH_bdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ closure U \ U, H t x ≠ x) :
    IsCompactAdmissibleMapHomotopyOn H U := by
  have hcl_comp :
      IsCompact (closure ((fun p : ℝ × ↥P ↦ H p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ U))) :=
    isCompact_closure_image_subcone hP hK₀ hH_img
  refine ⟨hU, hH_cont.mono (prod_mono_right subset_closure), hcl_comp, ?_⟩
  let F_cl : Set ↥P := {x ∈ closure U | ∃ t ∈ Set.Icc (0 : ℝ) 1, H t x = x}
  have hF_eq : {x ∈ U | ∃ t ∈ Set.Icc (0 : ℝ) 1, H t x = x} = F_cl := by
    ext x
    refine ⟨fun ⟨hxU, h⟩ ↦ ⟨subset_closure hxU, h⟩, fun ⟨hxcl, t, ht, hfix⟩ ↦ ⟨?_, t, ht, hfix⟩⟩
    by_contra hxU
    exact hH_bdry t ht x ⟨hxcl, hxU⟩ hfix
  rw [hF_eq]
  have hF_sub : F_cl ⊆ closure ((fun p : ℝ × ↥P ↦ H p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ U)) := by
    rintro x ⟨hxcl, t, ht, hfix⟩
    have hmem : (t, x) ∈ closure (Set.Icc (0 : ℝ) 1 ×ˢ U) := by
      rw [closure_prod_eq, isClosed_Icc.closure_eq]
      exact ⟨ht, hxcl⟩
    have hcont_at : ContinuousWithinAt (fun p : ℝ × ↥P ↦ H p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ closure U) (t, x) :=
      hH_cont (t, x) ⟨ht, hxcl⟩
    have htend : Tendsto (fun p : ℝ × ↥P ↦ H p.1 p.2)
        (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ U] (t, x)) (𝓝 (H t x)) :=
      hcont_at.tendsto.mono_left (nhdsWithin_mono _ (prod_mono_right subset_closure))
    have : (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ U] (t, x)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem
    rw [← hfix]
    exact mem_closure_of_tendsto htend (eventually_mem_nhdsWithin.mono fun p hp ↦ ⟨p, hp, rfl⟩)
  have hF_compact : IsCompact F_cl := by
    let S_prod : Set (ℝ × ↥P) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ closure U) ∩
        (fun p : ℝ × ↥P ↦ (H p.1 p.2, p.2)) ⁻¹' diagonal ↥P
    have hS_closed : IsClosed S_prod :=
      (hH_cont.prodMk continuousOn_snd).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_closure) isClosed_diagonal
    have hS_sub : S_prod ⊆
        Set.Icc (0 : ℝ) 1 ×ˢ
          closure ((fun p : ℝ × ↥P ↦ H p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ U)) := by
      rintro ⟨t, x⟩ ⟨⟨ht, hxcl⟩, hfix⟩
      exact ⟨ht, hF_sub ⟨hxcl, t, ht, hfix⟩⟩
    have hS_comp : IsCompact S_prod :=
      (isCompact_Icc.prod hcl_comp).of_isClosed_subset hS_closed hS_sub
    have hF_img : F_cl = Prod.snd '' S_prod := by
      ext x
      exact ⟨fun ⟨hxcl, t, ht, hfix⟩ ↦ ⟨(t, x), ⟨⟨ht, hxcl⟩, hfix⟩, rfl⟩,
        fun ⟨⟨t, y⟩, ⟨⟨ht, hycl⟩, hfix⟩, hyx⟩ ↦ hyx ▸ ⟨hycl, t, ht, hfix⟩⟩
    exact hF_img ▸ hS_comp.image continuous_snd
  exact hF_compact

private lemma anrFixedPointIndex_eq_one_of_A2 {P Ω : Set E} {φ : E → ℝ} {Ã : E → E}
    (hP : IsProperConvexCone P) (hΩ_open : IsOpen Ω) (h0Ω : (0 : E) ∈ Ω)
    (hA2 : SatisfiesPropertyA2 P Ω φ)
    (hÃ_cont : Continuous Ã) (hÃ_maps : ∀ x, Ã x ∈ P) (hÃ_comp : IsCompact (closure (Ã '' univ)))
    (hφ_le : ∀ x ∈ P ∩ frontier Ω, φ (Ã x) ≤ φ x)
    (hÃ_no_fp : ∀ y ∈ P ∩ frontier Ω, Ã y ≠ y) :
    anrFixedPointIndex (fun x : ↥P ↦ (⟨Ã x.1, hÃ_maps x.1⟩ : ↥P))
      ((Subtype.val : ↥P → E) ⁻¹' Ω) = 1 := by
  have hP_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥P :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_convex hP.convex
  let U : Set ↥P := (Subtype.val : ↥P → E) ⁻¹' Ω
  have hU : IsOpen U := hΩ_open.preimage continuous_subtype_val
  let Ã_P : ↥P → ↥P := fun x ↦ ⟨Ã x.1, hÃ_maps x.1⟩
  let H : ℝ → ↥P → ↥P :=
    fun t x ↦ ⟨max 0 t • Ã x.1, hP.smul_mem (le_max_left 0 t) (hÃ_maps x.1)⟩
  have hH_cont : Continuous (fun p : ℝ × ↥P ↦ H p.1 p.2) :=
    ((continuous_const.max continuous_fst).smul
      (hÃ_cont.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let K₀ : Set E := (fun p : ℝ × E ↦ p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure (Ã '' univ))
  have hK₀ : IsCompact K₀ :=
    (isCompact_Icc.prod hÃ_comp).image (continuous_fst.smul continuous_snd)
  have hH_img : ((Subtype.val : ↥P → E) '' ((fun p : ℝ × ↥P ↦ H p.1 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ U))) ⊆ K₀ := by
    rintro _ ⟨_, ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩, rfl⟩
    have hmax : max 0 t = t := max_eq_right ht.1
    exact ⟨(t, Ã x.1), ⟨ht, subset_closure ⟨x.1, mem_univ x.1, rfl⟩⟩, by simp [H, hmax]⟩
  have hH_bdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ closure U \ U, H t x ≠ x := by
    intro t ht x hx hfix
    have hx_fr : (x : E) ∈ P ∩ frontier Ω := subtypeVal_closure_sdiff_subset_frontier hΩ_open hx
    have hmax : max 0 t = t := max_eq_right ht.1
    have hval : t • Ã x.1 = x.1 := by
      have hv := congrArg Subtype.val hfix
      simpa [H, hmax] using hv
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [zero_smul] at hval
      exact notMem_frontier_of_mem_open hΩ_open h0Ω (hval ▸ hx_fr.2)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · rw [one_smul] at hval
        exact hÃ_no_fp x.1 hx_fr hval
      · exact ray_boundary_impossible_of_A2 hP hΩ_open h0Ω hA2 hÃ_maps hφ_le hx_fr
          ⟨ht_pos, ht_lt⟩ hval.symm
  have hH_adm : IsCompactAdmissibleMapHomotopyOn H U :=
    isCompactAdmissibleMapHomotopyOn_subcone hP hU hH_cont.continuousOn hK₀ hH_img hH_bdry
  have h0_eq : H 0 = fun _ : ↥P ↦ (⟨0, hP.zero_mem⟩ : ↥P) := by
    ext x
    simp [H]
  have h1_eq : EqOn (H 1) Ã_P U := by
    intro x _
    ext
    simp [H, Ã_P]
  calc anrFixedPointIndex Ã_P U
      = anrFixedPointIndex (H 1) U := (anrFixedPointIndex_congr_eqOn h1_eq).symm
    _ = anrFixedPointIndex (H 0) U := (anrFixedPointIndex_homotopy hP_anr hH_adm).symm
    _ = anrFixedPointIndex (fun _ : ↥P ↦ (⟨0, hP.zero_mem⟩ : ↥P)) U := by rw [h0_eq]
    _ = 1 := anrFixedPointIndex_const_of_mem hP_anr hU h0Ω

private lemma anrFixedPointIndex_eq_zero_of_A1 {P Ω : Set E} {φ : E → ℝ} {Ã : E → E}
    (hP : IsProperConvexCone P) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (h0Ω : (0 : E) ∈ Ω) (hA1 : SatisfiesPropertyA1 P Ω φ)
    (hÃ_cont : Continuous Ã) (hÃ_maps : ∀ x, Ã x ∈ P) (hÃ_comp : IsCompact (closure (Ã '' univ)))
    (hφ_ge : ∀ y ∈ P ∩ frontier Ω, φ y ≤ φ (Ã y))
    (hÃ_no_fp : ∀ y ∈ P ∩ frontier Ω, Ã y ≠ y) :
    anrFixedPointIndex (fun x : ↥P ↦ (⟨Ã x.1, hÃ_maps x.1⟩ : ↥P))
      ((Subtype.val : ↥P → E) ⁻¹' Ω) = 0 := by
  have hP_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥P :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_convex hP.convex
  let U : Set ↥P := (Subtype.val : ↥P → E) ⁻¹' Ω
  have hU : IsOpen U := hΩ_open.preimage continuous_subtype_val
  let Ã_P : ↥P → ↥P := fun x ↦ ⟨Ã x.1, hÃ_maps x.1⟩
  obtain ⟨H_E, hH_cont, hH_maps, hH0, hH_comp, hH1, hH_bdry⟩ :=
    homotopy_of_A1 hP hΩ_open hΩ_bdd h0Ω hA1 hÃ_cont hÃ_maps hÃ_comp hφ_ge hÃ_no_fp
  let H : ℝ → ↥P → ↥P := fun t x ↦ ⟨H_E (t, x.1), hH_maps (t, x.1)⟩
  have hH_prod_cont : Continuous (fun p : ℝ × ↥P ↦ H p.1 p.2) :=
    (hH_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hU_sub_cl : ∀ x ∈ U, (x : E) ∈ P ∩ closure Ω :=
    fun x hx ↦ ⟨x.2, subset_closure hx⟩
  have hH_img : ((Subtype.val : ↥P → E) '' ((fun p : ℝ × ↥P ↦ H p.1 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ U))) ⊆
      closure (H_E '' (Set.Icc (0 : ℝ) 1 ×ˢ (P ∩ closure Ω))) := by
    rintro _ ⟨_, ⟨⟨t, x⟩, ⟨ht, hxU⟩, rfl⟩, rfl⟩
    exact subset_closure ⟨(t, x.1), ⟨ht, hU_sub_cl x hxU⟩, rfl⟩
  have hH_bdry' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ closure U \ U, H t x ≠ x := by
    intro t ht x hx hfix
    have hx_fr := subtypeVal_closure_sdiff_subset_frontier hΩ_open hx
    exact hH_bdry t ht x.1 hx_fr (congrArg Subtype.val hfix)
  have hH_adm : IsCompactAdmissibleMapHomotopyOn H U :=
    isCompactAdmissibleMapHomotopyOn_subcone hP hU hH_prod_cont.continuousOn hH_comp hH_img hH_bdry'
  have h0_eq : EqOn Ã_P (H 0) U := by
    intro x hx
    ext
    exact (hH0 x.1 (hU_sub_cl x hx)).symm
  have h1_no_fp : ∀ x ∈ U, H 1 x ≠ x := by
    intro x hx hfix
    exact hH1 x.1 (hU_sub_cl x hx) (congrArg Subtype.val hfix)
  calc anrFixedPointIndex Ã_P U
      = anrFixedPointIndex (H 0) U := anrFixedPointIndex_congr_eqOn h0_eq
    _ = anrFixedPointIndex (H 1) U := anrFixedPointIndex_homotopy hP_anr hH_adm
    _ = 0 := anrFixedPointIndex_eq_zero_of_no_fixedPoint h1_no_fp

end HomotopyAndIndex

/-! ### 3. Avery--Henderson--O'Regan Functional Compression-Expansion Fixed-Point Theorem -/

/-- **Avery--Henderson--O'Regan functional compression-expansion fixed-point theorem**: let
$P$ be a proper closed convex cone in a real Banach space $E$, let
$\Omega_1, \Omega_2 \subseteq E$ be bounded open neighborhoods of $0$ with
$\overline{\Omega_1} \subseteq \Omega_2$, and let
$A : P \cap (\overline{\Omega_2} \setminus \Omega_1) \to P$ be completely continuous. If
nonnegative continuous functionals $\xi, \psi$ on $P$ satisfy either `(K1)` ($\xi$ has property
`(A1)` with $\xi(A x) \ge \xi(x)$ on $P \cap \partial\Omega_1$, and $\psi$ has property `(A2)`
with $\psi(A x) \le \psi(x)$ on $P \cap \partial\Omega_2$) or `(K2)` ($\xi$ has property `(A2)`
with $\xi(A x) \le \xi(x)$ on $P \cap \partial\Omega_1$, and $\psi$ has property `(A1)` with
$\psi(A x) \ge \psi(x)$ on $P \cap \partial\Omega_2$), then $A$ has at least one fixed point in
$P \cap (\overline{\Omega_2} \setminus \Omega_1)$. -/
theorem exists_fixedPoint_averyHendersonORegan {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : Set E} (hP : IsProperConvexCone P)
    {Ω₁ Ω₂ : Set E} (hΩ₁_open : IsOpen Ω₁) (hΩ₁_bdd : Bornology.IsBounded Ω₁)
    (h0Ω₁ : (0 : E) ∈ Ω₁) (hΩ₂_open : IsOpen Ω₂) (hΩ₂_bdd : Bornology.IsBounded Ω₂)
    (hΩ₁₂ : closure Ω₁ ⊆ Ω₂) {A : E → E}
    (hA_maps : Set.MapsTo A (P ∩ (closure Ω₂ \ Ω₁)) P)
    (hA_cc : IsCompletelyContinuousOn A (P ∩ (closure Ω₂ \ Ω₁)))
    {ξ ψ : E → ℝ}
    (hK :
      (SatisfiesPropertyA1 P Ω₁ ξ ∧ (∀ x ∈ P ∩ frontier Ω₁, ξ x ≤ ξ (A x)) ∧
       SatisfiesPropertyA2 P Ω₂ ψ ∧ (∀ x ∈ P ∩ frontier Ω₂, ψ (A x) ≤ ψ x)) ∨
      (SatisfiesPropertyA2 P Ω₁ ξ ∧ (∀ x ∈ P ∩ frontier Ω₁, ξ (A x) ≤ ξ x) ∧
       SatisfiesPropertyA1 P Ω₂ ψ ∧ (∀ x ∈ P ∩ frontier Ω₂, ψ x ≤ ψ (A x)))) :
    ∃ x ∈ P ∩ (closure Ω₂ \ Ω₁), A x = x := by
  by_contra hno_fp
  push Not at hno_fp
  let D : Set E := P ∩ (closure Ω₂ \ Ω₁)
  have hD_closed : IsClosed D :=
    hP.isClosed.inter (isClosed_closure.inter hΩ₁_open.isClosed_compl)
  have h0Ω₂ : (0 : E) ∈ Ω₂ := hΩ₁₂ (subset_closure h0Ω₁)
  have hfr₁_sub : P ∩ frontier Ω₁ ⊆ D := by
    rintro x ⟨hxP, hxcl, hxint⟩
    rw [hΩ₁_open.interior_eq] at hxint
    exact ⟨hxP, subset_closure (hΩ₁₂ hxcl), hxint⟩
  have hfr₂_sub : P ∩ frontier Ω₂ ⊆ D := by
    rintro x ⟨hxP, hxcl, hxint⟩
    rw [hΩ₂_open.interior_eq] at hxint
    exact ⟨hxP, hxcl, fun hxΩ₁ ↦ hxint (hΩ₁₂ (subset_closure hxΩ₁))⟩
  have hD_ne : D.Nonempty := by
    rcases hK with ⟨hA1, _, _, _⟩ | ⟨_, _, hA1, _⟩
    · obtain ⟨x, hx⟩ := nonempty_inter_frontier_of_A1 hP hΩ₁_open hΩ₁_bdd h0Ω₁ hA1
      exact ⟨x, hfr₁_sub hx⟩
    · obtain ⟨x, hx⟩ := nonempty_inter_frontier_of_A1 hP hΩ₂_open hΩ₂_bdd h0Ω₂ hA1
      exact ⟨x, hfr₂_sub hx⟩
  let fD : C(D, P) :=
    ⟨fun x ↦ ⟨A x.1, hA_maps x.2⟩, hA_cc.1.domRestrict.subtype_mk _⟩
  obtain ⟨F, hF_eq, hF_hull⟩ :=
    dugundji_extension_of_convex hD_closed ⟨0, hP.zero_mem⟩ hP.convex fD
  let Ã : E → E := fun x ↦ (F x).1
  have hÃ_cont : Continuous Ã := continuous_subtype_val.comp F.continuous
  have hÃ_maps : ∀ x, Ã x ∈ P := fun x ↦ (F x).2
  have hÃ_agree : ∀ x ∈ D, Ã x = A x :=
    fun x hx ↦ congrArg Subtype.val (DFunLike.congr_fun hF_eq ⟨x, hx⟩)
  have hÃ_comp : IsCompact (closure (Ã '' univ)) := by
    have hD_bdd : Bornology.IsBounded D := hΩ₂_bdd.closure.subset fun _ hx ↦ hx.2.1
    have hAD_comp : IsCompact (closure (A '' D)) := hA_cc.2 D Subset.rfl hD_bdd
    have hAD_tb : TotallyBounded (A '' D) := hAD_comp.totallyBounded.subset subset_closure
    have hhull_tb : TotallyBounded (convexHull ℝ (A '' D)) :=
      totallyBounded_convexHull.mpr hAD_tb
    have himg_sub : Ã '' univ ⊆ convexHull ℝ (A '' D) := by
      have h1 : Ã '' univ = Subtype.val '' Set.range F := by
        ext y
        simp [Ã]
      have h2 : Subtype.val '' Set.range fD = A '' D := by
        ext y
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨x.1, x.2, rfl⟩
        · rintro ⟨x, hxD, rfl⟩
          exact ⟨⟨A x, hA_maps hxD⟩, ⟨⟨x, hxD⟩, rfl⟩, rfl⟩
      rw [h1, ← h2]
      exact hF_hull hD_ne
    exact (hhull_tb.subset himg_sub).closure.isCompact_of_isClosed isClosed_closure
  have hÃ_no_D : ∀ x ∈ D, Ã x ≠ x := by
    intro x hx hfix
    rw [hÃ_agree x hx] at hfix
    exact hno_fp x hx hfix
  have hP_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥P :=
    isAbsoluteNeighborhoodRetractForMetrizable_of_convex hP.convex
  let Ã_P : ↥P → ↥P := fun x ↦ ⟨Ã x.1, hÃ_maps x.1⟩
  have hÃ_P_cont : Continuous Ã_P := (hÃ_cont.comp continuous_subtype_val).subtype_mk _
  let U₁ : Set ↥P := (Subtype.val : ↥P → E) ⁻¹' Ω₁
  let U₂ : Set ↥P := (Subtype.val : ↥P → E) ⁻¹' Ω₂
  have hU₁ : IsOpen U₁ := hΩ₁_open.preimage continuous_subtype_val
  have hU₂ : IsOpen U₂ := hΩ₂_open.preimage continuous_subtype_val
  have hU₁₂ : U₁ ⊆ U₂ := fun _ hx ↦ hΩ₁₂ (subset_closure hx)
  let W : Set ↥P := U₂ \ closure U₁
  have hW : IsOpen W := hU₂.inter isClosed_closure.isOpen_compl
  have hWU₂ : W ⊆ U₂ := sdiff_subset
  have hU₁W_disj : Disjoint U₁ W :=
    disjoint_left.mpr fun _ hx₁ hxW ↦ hxW.2 (subset_closure hx₁)
  have hW_no_fp : ∀ x ∈ W, Ã_P x ≠ x := by
    intro x hxW hfix
    have hxU₁ : x ∉ U₁ := fun hx1 ↦ hxW.2 (subset_closure hx1)
    have hxD : (x : E) ∈ D := ⟨x.2, subset_closure hxW.1, hxU₁⟩
    exact hÃ_no_D x.1 hxD (congrArg Subtype.val hfix)
  have hfix_cov : {x ∈ U₂ | Ã_P x = x} ⊆ U₁ ∪ W := by
    intro x ⟨hxU₂, hfix⟩
    by_cases hxcl : x ∈ closure U₁
    · by_cases hx1 : x ∈ U₁
      · exact Or.inl hx1
      · exfalso
        have hxfr := subtypeVal_closure_sdiff_subset_frontier hΩ₁_open ⟨hxcl, hx1⟩
        exact hÃ_no_D x.1 (hfr₁_sub hxfr) (congrArg Subtype.val hfix)
    · exact Or.inr ⟨hxU₂, hxcl⟩
  have hÃ_P_comp : IsCompact (closure (Ã_P '' univ)) :=
    isCompact_closure_image_subcone hP hÃ_comp
      (by rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact subset_closure ⟨x.1, mem_univ x.1, rfl⟩)
  have hU₂_adm : IsCompactAdmissibleMapOn Ã_P U₂ := by
    refine ⟨hU₂, hÃ_P_cont.continuousOn, hÃ_P_comp.of_isClosed_subset isClosed_closure
      (closure_mono (image_mono (subset_univ U₂))), ?_⟩
    let F_cl : Set ↥P := {x ∈ closure U₂ | Ã_P x = x}
    have hF_eq : {x ∈ U₂ | Ã_P x = x} = F_cl := by
      ext x
      refine ⟨fun ⟨hx, hf⟩ ↦ ⟨subset_closure hx, hf⟩, fun ⟨hxcl, hf⟩ ↦ ⟨?_, hf⟩⟩
      by_contra hxU₂
      have hxfr := subtypeVal_closure_sdiff_subset_frontier hΩ₂_open ⟨hxcl, hxU₂⟩
      exact hÃ_no_D x.1 (hfr₂_sub hxfr) (congrArg Subtype.val hf)
    rw [hF_eq]
    have hF_closed : IsClosed F_cl :=
      isClosed_closure.inter (isClosed_eq hÃ_P_cont continuous_id)
    have hF_sub : F_cl ⊆ closure (Ã_P '' univ) :=
      fun x ⟨_, hf⟩ ↦ subset_closure ⟨x, mem_univ x, hf⟩
    exact hÃ_P_comp.of_isClosed_subset hF_closed hF_sub
  have hadd : anrFixedPointIndex Ã_P U₂ = anrFixedPointIndex Ã_P U₁ + anrFixedPointIndex Ã_P W :=
    anrFixedPointIndex_additivity hP_anr hU₂_adm hU₁ hW hU₁₂ hWU₂ hU₁W_disj hfix_cov
  have hW_zero : anrFixedPointIndex Ã_P W = 0 :=
    anrFixedPointIndex_eq_zero_of_no_fixedPoint hW_no_fp
  rcases hK with ⟨hA1_ξ, hξ_ge, hA2_ψ, hψ_le⟩ | ⟨hA2_ξ, hξ_le, hA1_ψ, hψ_ge⟩
  · have h1_zero : anrFixedPointIndex Ã_P U₁ = 0 :=
      anrFixedPointIndex_eq_zero_of_A1 hP hΩ₁_open hΩ₁_bdd h0Ω₁ hA1_ξ hÃ_cont hÃ_maps hÃ_comp
        (fun y hy ↦ (hÃ_agree y (hfr₁_sub hy)).symm ▸ hξ_ge y hy)
        (fun y hy ↦ hÃ_no_D y (hfr₁_sub hy))
    have h2_one : anrFixedPointIndex Ã_P U₂ = 1 :=
      anrFixedPointIndex_eq_one_of_A2 hP hΩ₂_open h0Ω₂ hA2_ψ hÃ_cont hÃ_maps hÃ_comp
        (fun y hy ↦ (hÃ_agree y (hfr₂_sub hy)).symm ▸ hψ_le y hy)
        (fun y hy ↦ hÃ_no_D y (hfr₂_sub hy))
    omega
  · have h1_one : anrFixedPointIndex Ã_P U₁ = 1 :=
      anrFixedPointIndex_eq_one_of_A2 hP hΩ₁_open h0Ω₁ hA2_ξ hÃ_cont hÃ_maps hÃ_comp
        (fun y hy ↦ (hÃ_agree y (hfr₁_sub hy)).symm ▸ hξ_le y hy)
        (fun y hy ↦ hÃ_no_D y (hfr₁_sub hy))
    have h2_zero : anrFixedPointIndex Ã_P U₂ = 0 :=
      anrFixedPointIndex_eq_zero_of_A1 hP hΩ₂_open hΩ₂_bdd h0Ω₂ hA1_ψ hÃ_cont hÃ_maps hÃ_comp
        (fun y hy ↦ (hÃ_agree y (hfr₂_sub hy)).symm ▸ hψ_ge y hy)
        (fun y hy ↦ hÃ_no_D y (hfr₂_sub hy))
    omega

end Papers.arxiv_1411_5622
