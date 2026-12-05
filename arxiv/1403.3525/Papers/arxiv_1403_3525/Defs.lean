module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Zsolt Páles, "Additive
   solvability and linear independence of the solutions of a system of functional equations",
   arXiv:1403.3525 (v1), https://arxiv.org/abs/1403.3525. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Analysis.FunctionalEquation.KannappanKurepa
import PaperLib.FieldTheory.Transcendence.DerivationExtension.Transcendence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization

/-!
# Additive Functions, Derivations, Higher-Order Derivations, and the `Γ`-Leibniz Triangle

Foundational definitions and structural properties from Section 1 (and the cocycle equation on
`Δ_n` from Section 2) of Eszter Gselmann and Zsolt Páles, *Additive solvability and linear
independence of the solutions of a system of functional equations* (`arXiv:1403.3525v1`):

1. **Additive functions (`IsAdditive`)**: Cauchy additive maps `a : ℝ → X`, homomorphisms `ℝ →+ X`
   and `ℝ →ₗ[ℚ] X`, `ℚ`-homogeneity in real vector spaces, and closure under algebraic operations,
   composition, iteration, and finite sums.
2. **Derivations (`IsDerivation`)**: additive maps `d : ℝ → X` satisfying `d (x * y) = x • d y +
   y • d x`, vanishing on `ℚ` and under Hausdorff continuity, unique extension from a transcendence
   basis of `ℝ` over `ℚ`, existence of nonzero discontinuous derivations, and the Leibniz rule for
   iterates `d^[k]`.
3. **Higher-order derivations (`IsHigherOrderDerivation`)**: Heyneman–Sweedler `n`-th order real
   derivations, equivalence with `IsDerivation` for `n = 1`, realization via iterates, and
   non-iterate perturbations `(d^[0], …, d^[n - 1], d^[n] + d')` for `n ≥ 2`.
4. **Triangle `Δ_n` and `Γ`-Leibniz systems**: `deltaTriangle n`, `IsSymmetricOnDelta`,
   `HasBoundaryOne`, `IsDeltaCocycle`, `IsGammaLeibnizAt`, `IsGammaLeibniz`, and `binomialDelta n`.

## Main declarations

- `Papers.«arxiv-1403.3525».IsAdditive`, `Papers.«arxiv-1403.3525».IsAdditive.toAddMonoidHom`,
  `Papers.«arxiv-1403.3525».IsAdditive.map_ratCast_smul`,
  `Papers.«arxiv-1403.3525».IsAdditive.toRatLinearMap`.
- `Papers.«arxiv-1403.3525».IsDerivation`, `Papers.«arxiv-1403.3525».IsDerivation.toDerivation`,
  `Papers.«arxiv-1403.3525».isDerivation_iff_exists_derivation`,
  `Papers.«arxiv-1403.3525».IsDerivation.eq_zero_of_continuous`,
  `Papers.«arxiv-1403.3525».existsUnique_isDerivation_extending`,
  `Papers.«arxiv-1403.3525».exists_isDerivation_ne_zero`,
  `Papers.«arxiv-1403.3525».IsDerivation.iterate_mul`.
- `Papers.«arxiv-1403.3525».IsHigherOrderDerivation`,
  `Papers.«arxiv-1403.3525».isHigherOrderDerivation_one_iff`,
  `Papers.«arxiv-1403.3525».IsDerivation.isHigherOrderDerivation_iterate`,
  `Papers.«arxiv-1403.3525».IsDerivation.isHigherOrderDerivation_iterate_add_last`.
- `Papers.«arxiv-1403.3525».deltaTriangle`, `Papers.«arxiv-1403.3525».IsSymmetricOnDelta`,
  `Papers.«arxiv-1403.3525».HasBoundaryOne`, `Papers.«arxiv-1403.3525».IsDeltaCocycle`,
  `Papers.«arxiv-1403.3525».IsGammaLeibnizAt`, `Papers.«arxiv-1403.3525».IsGammaLeibniz`,
  `Papers.«arxiv-1403.3525».binomialDelta`,
  `Papers.«arxiv-1403.3525».isHigherOrderDerivation_iff_isGammaLeibniz`.

## Source correspondence

- `GsePal14.tex`:
  - `\label{Ea}` (lines 161–164): `IsAdditive`, `IsAdditive.toAddMonoidHom`,
    `IsAdditive.map_ratCast_smul`, `IsAdditive.toRatLinearMap`, and closure lemmas.
  - `\label{Ed}` (lines 167–179): `IsDerivation`, `IsDerivation.map_one`,
    `IsDerivation.map_ratCast`, `IsDerivation.toDerivation`, `IsDerivation.eq_zero_of_continuous`,
    `existsUnique_isDerivation_extending`, `exists_isDerivation_ne_zero`.
  - `\label{EDk}` (lines 181–187): `IsDerivation.iterate_mul_range`, `IsDerivation.iterate_mul`.
  - `\label{Edk}` (lines 189–205): `IsHigherOrderDerivation`, `isHigherOrderDerivation_one_iff`,
    `IsDerivation.isHigherOrderDerivation_iterate`,
    `IsDerivation.isHigherOrderDerivation_iterate_add_last`.
  - `\label{EDel}`, `\label{Edd}`, `\label{EGam}` (lines 208–218, 264–268): `deltaTriangle`,
    `IsSymmetricOnDelta`, `HasBoundaryOne`, `IsDeltaCocycle`, `IsGammaLeibnizAt`, `IsGammaLeibniz`,
    `isGammaLeibnizAt_zero`, `binomialDelta`, `isHigherOrderDerivation_iff_isGammaLeibniz`.
-/

@[expose] public section

namespace Papers.arxiv_1403_3525

open scoped IntermediateField.algebraAdjoinAdjoin

/-! ### 1. Additive functions -/

section Additive

/-- A function `a : ℝ → X` into an additive commutative group is **additive** if
`a (x + y) = a x + a y` for all `x, y : ℝ`. -/
def IsAdditive {X : Type*} [AddCommGroup X] (a : ℝ → X) : Prop :=
  ∀ x y : ℝ, a (x + y) = a x + a y

/-- Definitional unfolding of `IsAdditive`. -/
theorem isAdditive_def {X : Type*} [AddCommGroup X] (a : ℝ → X) :
    IsAdditive a = ∀ x y : ℝ, a (x + y) = a x + a y := rfl

/-- Pointwise characterization of `IsAdditive`. -/
@[simp, grind =]
theorem isAdditive_iff {X : Type*} [AddCommGroup X] {a : ℝ → X} :
    IsAdditive a ↔ ∀ x y : ℝ, a (x + y) = a x + a y := Iff.rfl

/-- An additive function maps `0` to `0`. -/
theorem IsAdditive.map_zero {X : Type*} [AddCommGroup X] {a : ℝ → X} (ha : IsAdditive a) :
    a 0 = 0 := by
  have h := ha 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (a 0)).symm)

/-- Bundle an additive map `a : ℝ → X` as an additive monoid homomorphism `ℝ →+ X`. -/
def IsAdditive.toAddMonoidHom {X : Type*} [AddCommGroup X] {a : ℝ → X} (ha : IsAdditive a) :
    ℝ →+ X :=
  ⟨⟨a, ha.map_zero⟩, ha⟩

/-- Pointwise evaluation of `IsAdditive.toAddMonoidHom`. -/
@[simp, grind =]
theorem IsAdditive.toAddMonoidHom_apply {X : Type*} [AddCommGroup X] {a : ℝ → X}
    (ha : IsAdditive a) (x : ℝ) : ha.toAddMonoidHom x = a x := rfl

/-- An additive function commutes with negation. -/
theorem IsAdditive.map_neg {X : Type*} [AddCommGroup X] {a : ℝ → X} (ha : IsAdditive a) (x : ℝ) :
    a (-x) = -a x :=
  _root_.map_neg ha.toAddMonoidHom x

/-- An additive function preserves subtraction. -/
theorem IsAdditive.map_sub {X : Type*} [AddCommGroup X] {a : ℝ → X} (ha : IsAdditive a)
    (x y : ℝ) : a (x - y) = a x - a y :=
  _root_.map_sub ha.toAddMonoidHom x y

/-- An additive function commutes with natural-number scalar multiplication. -/
theorem IsAdditive.map_nsmul {X : Type*} [AddCommGroup X] {a : ℝ → X} (ha : IsAdditive a)
    (n : ℕ) (x : ℝ) : a (n • x) = n • a x :=
  _root_.map_nsmul ha.toAddMonoidHom n x

/-- An additive function commutes with integer scalar multiplication. -/
theorem IsAdditive.map_zsmul {X : Type*} [AddCommGroup X] {a : ℝ → X} (ha : IsAdditive a)
    (n : ℤ) (x : ℝ) : a (n • x) = n • a x :=
  _root_.map_zsmul ha.toAddMonoidHom n x

/-- Every additive map into a real vector space is `ℚ`-homogeneous:
`a ((q : ℝ) * x) = (q : ℝ) • a x` for all `q : ℚ` and `x : ℝ`. -/
theorem IsAdditive.map_ratCast_smul {X : Type*} [AddCommGroup X] [Module ℝ X] {a : ℝ → X}
    (ha : IsAdditive a) (q : ℚ) (x : ℝ) : a ((q : ℝ) * x) = (q : ℝ) • a x :=
  _root_.map_ratCast_smul ha.toAddMonoidHom ℝ ℝ q x

/-- Bundle an additive map `a : ℝ → X` into a `ℚ`-module `X` as a `ℚ`-linear map `ℝ →ₗ[ℚ] X`. -/
noncomputable def IsAdditive.toRatLinearMap {X : Type*} [AddCommGroup X] [Module ℚ X] {a : ℝ → X}
    (ha : IsAdditive a) : ℝ →ₗ[ℚ] X :=
  ha.toAddMonoidHom.toRatLinearMap

/-- Pointwise evaluation of `IsAdditive.toRatLinearMap`. -/
@[simp, grind =]
theorem IsAdditive.toRatLinearMap_apply {X : Type*} [AddCommGroup X] [Module ℚ X] {a : ℝ → X}
    (ha : IsAdditive a) (x : ℝ) : ha.toRatLinearMap x = a x := rfl

/-- The identically zero map `0 : ℝ → X` is additive. -/
theorem isAdditive_zero {X : Type*} [AddCommGroup X] : IsAdditive (0 : ℝ → X) :=
  fun _ _ ↦ (add_zero 0).symm

/-- The identity map `id : ℝ → ℝ` is additive. -/
theorem isAdditive_id : IsAdditive (id : ℝ → ℝ) := fun _ _ ↦ rfl

/-- Pointwise sum of two additive maps is additive. -/
theorem IsAdditive.add {X : Type*} [AddCommGroup X] {a b : ℝ → X}
    (ha : IsAdditive a) (hb : IsAdditive b) : IsAdditive (a + b) :=
  fun x y ↦ by simp only [Pi.add_apply, ha x y, hb x y, add_add_add_comm]

/-- Pointwise difference of two additive maps is additive. -/
theorem IsAdditive.sub {X : Type*} [AddCommGroup X] {a b : ℝ → X}
    (ha : IsAdditive a) (hb : IsAdditive b) : IsAdditive (a - b) :=
  fun x y ↦ by simp only [Pi.sub_apply, ha x y, hb x y, sub_add_sub_comm]

/-- Pointwise negation of an additive map is additive. -/
theorem IsAdditive.neg {X : Type*} [AddCommGroup X] {a : ℝ → X} (ha : IsAdditive a) :
    IsAdditive (-a) :=
  fun x y ↦ by simp only [Pi.neg_apply, ha x y, neg_add_rev, add_comm]

/-- Scalar multiple of an additive map by a distributive scalar action is additive. -/
theorem IsAdditive.smul {R X : Type*} [AddCommGroup X] [DistribSMul R X] {a : ℝ → X}
    (ha : IsAdditive a) (c : R) : IsAdditive (c • a) :=
  fun x y ↦ by simp only [Pi.smul_apply, ha x y, smul_add]

/-- Composition `a ∘ b` of an additive map `a : ℝ → X` with an additive map `b : ℝ → ℝ` is
additive. -/
theorem IsAdditive.comp {X : Type*} [AddCommGroup X] {a : ℝ → X} {b : ℝ → ℝ}
    (ha : IsAdditive a) (hb : IsAdditive b) : IsAdditive (a ∘ b) :=
  fun x y ↦ by simp only [Function.comp_apply, hb x y, ha (b x) (b y)]

/-- Post-composition of an additive map `a : ℝ → X` with an additive homomorphism `f : F` is
additive. -/
theorem IsAdditive.map_comp {X Y F : Type*} [AddCommGroup X] [AddCommGroup Y]
    [FunLike F X Y] [AddMonoidHomClass F X Y] (f : F) {a : ℝ → X} (ha : IsAdditive a) :
    IsAdditive (f ∘ a) :=
  fun x y ↦ by simp only [Function.comp_apply, ha x y, map_add]

/-- Every iterate `a^[k]` of an additive map `a : ℝ → ℝ` is additive. -/
theorem IsAdditive.iterate {a : ℝ → ℝ} (ha : IsAdditive a) (k : ℕ) : IsAdditive (a^[k]) := by
  induction k with
  | zero => exact isAdditive_id
  | succ k ih => rw [Function.iterate_succ']; exact ha.comp ih

/-- Pointwise finite sum `fun x ↦ ∑ i ∈ s, f i x` of additive maps is additive. -/
theorem IsAdditive.finset_sum {ι X : Type*} [AddCommGroup X] (s : Finset ι) {f : ι → ℝ → X}
    (hf : ∀ i ∈ s, IsAdditive (f i)) : IsAdditive (fun x ↦ ∑ i ∈ s, f i x) := by
  intro x y
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ hf i hi x y

end Additive

/-! ### 2. Derivations -/

section Derivation

/-- A function `d : ℝ → X` into a real vector space `X` is a **derivation** if it is additive and
satisfies the first-order Leibniz rule `d (x * y) = x • d y + y • d x` for all `x, y : ℝ`. -/
def IsDerivation {X : Type*} [AddCommGroup X] [Module ℝ X] (d : ℝ → X) : Prop :=
  IsAdditive d ∧ ∀ x y : ℝ, d (x * y) = x • d y + y • d x

/-- Definitional unfolding of `IsDerivation`. -/
theorem isDerivation_def {X : Type*} [AddCommGroup X] [Module ℝ X] (d : ℝ → X) :
    IsDerivation d = (IsAdditive d ∧ ∀ x y : ℝ, d (x * y) = x • d y + y • d x) := rfl

/-- Characterization of `IsDerivation` by additivity and the Leibniz rule. -/
@[simp, grind =]
theorem isDerivation_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {d : ℝ → X} :
    IsDerivation d ↔ IsAdditive d ∧ ∀ x y : ℝ, d (x * y) = x • d y + y • d x := Iff.rfl

/-- Every derivation is an additive map. -/
theorem IsDerivation.isAdditive {X : Type*} [AddCommGroup X] [Module ℝ X] {d : ℝ → X}
    (hd : IsDerivation d) : IsAdditive d := hd.1

/-- First-order Leibniz product rule for a derivation `d : ℝ → X`. -/
theorem IsDerivation.leibniz {X : Type*} [AddCommGroup X] [Module ℝ X] {d : ℝ → X}
    (hd : IsDerivation d) (x y : ℝ) : d (x * y) = x • d y + y • d x := hd.2 x y

/-- A derivation vanishes at `0`. -/
theorem IsDerivation.map_zero {X : Type*} [AddCommGroup X] [Module ℝ X] {d : ℝ → X}
    (hd : IsDerivation d) : d 0 = 0 := hd.isAdditive.map_zero

/-- A derivation vanishes at `1`. -/
theorem IsDerivation.map_one {X : Type*} [AddCommGroup X] [Module ℝ X] {d : ℝ → X}
    (hd : IsDerivation d) : d 1 = 0 := by
  have h := hd.leibniz 1 1
  rw [mul_one, one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero (d 1)).symm)

/-- Every derivation `d : ℝ → X` vanishes at all rational numbers. -/
theorem IsDerivation.map_ratCast {X : Type*} [AddCommGroup X] [Module ℝ X] {d : ℝ → X}
    (hd : IsDerivation d) (q : ℚ) : d (q : ℝ) = 0 := by
  have h := hd.isAdditive.map_ratCast_smul q 1
  rw [mul_one, hd.map_one, smul_zero] at h
  exact h

/-- Bundle a derivation `d : ℝ → X` as a `ℚ`-derivation `Derivation ℚ ℝ X`. -/
noncomputable def IsDerivation.toDerivation {X : Type*} [AddCommGroup X] [Module ℝ X] [Module ℚ X]
    {d : ℝ → X} (hd : IsDerivation d) : Derivation ℚ ℝ X where
  toLinearMap := hd.isAdditive.toRatLinearMap
  map_one_eq_zero' := hd.map_one
  leibniz' := hd.leibniz

/-- Pointwise evaluation of `IsDerivation.toDerivation`. -/
@[simp, grind =]
theorem IsDerivation.toDerivation_apply {X : Type*} [AddCommGroup X] [Module ℝ X] [Module ℚ X]
    {d : ℝ → X} (hd : IsDerivation d) (x : ℝ) : hd.toDerivation x = d x := rfl

/-- A function `d : ℝ → X` is a derivation if and only if it agrees pointwise with a bundled
`ℚ`-derivation `D : Derivation ℚ ℝ X`. -/
theorem isDerivation_iff_exists_derivation {X : Type*} [AddCommGroup X] [Module ℝ X] [Module ℚ X]
    {d : ℝ → X} : IsDerivation d ↔ ∃ D : Derivation ℚ ℝ X, ∀ x : ℝ, d x = D x :=
  ⟨fun hd ↦ ⟨hd.toDerivation, fun _ ↦ rfl⟩,
    fun ⟨D, hD⟩ ↦ ⟨fun x y ↦ by simp [hD], fun x y ↦ by simp [hD, D.leibniz]⟩⟩

/-- The identically zero map `0 : ℝ → X` is a derivation. -/
theorem isDerivation_zero {X : Type*} [AddCommGroup X] [Module ℝ X] :
    IsDerivation (0 : ℝ → X) :=
  ⟨isAdditive_zero, fun _ _ ↦ by simp⟩

/-- Pointwise sum of two derivations is a derivation. -/
theorem IsDerivation.add {X : Type*} [AddCommGroup X] [Module ℝ X] {d₁ d₂ : ℝ → X}
    (hd₁ : IsDerivation d₁) (hd₂ : IsDerivation d₂) : IsDerivation (d₁ + d₂) :=
  ⟨hd₁.isAdditive.add hd₂.isAdditive, fun x y ↦ by
    simp only [Pi.add_apply, hd₁.leibniz x y, hd₂.leibniz x y, smul_add, add_add_add_comm]⟩

/-- Pointwise difference of two derivations is a derivation. -/
theorem IsDerivation.sub {X : Type*} [AddCommGroup X] [Module ℝ X] {d₁ d₂ : ℝ → X}
    (hd₁ : IsDerivation d₁) (hd₂ : IsDerivation d₂) : IsDerivation (d₁ - d₂) :=
  ⟨hd₁.isAdditive.sub hd₂.isAdditive, fun x y ↦ by
    simp only [Pi.sub_apply, hd₁.leibniz x y, hd₂.leibniz x y, smul_sub, sub_add_sub_comm]⟩

/-- Pointwise negation of a derivation is a derivation. -/
theorem IsDerivation.neg {X : Type*} [AddCommGroup X] [Module ℝ X] {d : ℝ → X}
    (hd : IsDerivation d) : IsDerivation (-d) :=
  ⟨hd.isAdditive.neg, fun x y ↦ by
    simp only [Pi.neg_apply, hd.leibniz x y, smul_neg, neg_add_rev, add_comm]⟩

/-- Real scalar multiple of a derivation is a derivation. -/
theorem IsDerivation.smul {X : Type*} [AddCommGroup X] [Module ℝ X] {d : ℝ → X}
    (hd : IsDerivation d) (c : ℝ) : IsDerivation (c • d) :=
  ⟨hd.isAdditive.smul c, fun x y ↦ by
    simp only [Pi.smul_apply, hd.leibniz x y, smul_add, smul_comm c]⟩

/-- Every continuous derivation `d : ℝ → X` into a Hausdorff space `X` is identically zero. -/
theorem IsDerivation.eq_zero_of_continuous {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [T2Space X] {d : ℝ → X} (hd : IsDerivation d) (hcont : Continuous d) :
    d = 0 :=
  Rat.denseRange_cast.equalizer hcont continuous_const (funext hd.map_ratCast)

/-- For every transcendence basis `B` of `ℝ` over `ℚ` and every map `d₀ : B → X` into a real
vector space `X`, there exists a unique derivation `d : ℝ → X` whose restriction to `B` equals
`d₀`. -/
theorem existsUnique_isDerivation_extending {X : Type*} [AddCommGroup X] [Module ℝ X]
    {B : Set ℝ} (hB : IsTranscendenceBasis ℚ ((↑) : B → ℝ)) (d₀ : B → X) :
    ∃! d : ℝ → X, IsDerivation d ∧ ∀ b : B, d (b : ℝ) = d₀ b := by
  let : Module ℚ X := Module.compHom X (algebraMap ℚ ℝ)
  let A_B : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range ((↑) : B → ℝ))
  let F_B : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range ((↑) : B → ℝ))
  let ePoly : MvPolynomial B ℚ ≃ₐ[ℚ] A_B := hB.1.aevalEquiv
  let : Module (MvPolynomial B ℚ) X :=
    Module.compHom X ((algebraMap A_B ℝ).comp ePoly.toAlgHom.toRingHom)
  let dPoly : Derivation ℚ (MvPolynomial B ℚ) X := MvPolynomial.mkDerivation ℚ d₀
  let dA : Derivation ℚ A_B X :=
    { toFun := fun a ↦ dPoly (ePoly.symm a)
      map_add' := fun a b ↦ by simp
      map_smul' := fun q a ↦ by rw [map_smul, dPoly.map_smul, RingHom.id_apply]
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        change dPoly (ePoly.symm (a * b)) =
          (a : ℝ) • dPoly (ePoly.symm b) + (b : ℝ) • dPoly (ePoly.symm a)
        rw [map_mul, dPoly.leibniz]
        change (ePoly (ePoly.symm a) : ℝ) • dPoly (ePoly.symm b) +
            (ePoly (ePoly.symm b) : ℝ) • dPoly (ePoly.symm a) =
          (a : ℝ) • dPoly (ePoly.symm b) + (b : ℝ) • dPoly (ePoly.symm a)
        simp only [ePoly.apply_symm_apply] }
  have hdA_mem (b : B) : dA ⟨b.1, Algebra.subset_adjoin ⟨b, rfl⟩⟩ = d₀ b := by
    have hX : ePoly (MvPolynomial.X b) = ⟨b.1, Algebra.subset_adjoin ⟨b, rfl⟩⟩ :=
      Subtype.ext (MvPolynomial.aeval_X _ b)
    change dPoly (ePoly.symm ⟨b.1, Algebra.subset_adjoin ⟨b, rfl⟩⟩) = d₀ b
    rw [← hX, ePoly.symm_apply_apply, MvPolynomial.mkDerivation_X]
  have : IsScalarTower ℚ A_B ℝ := .of_algebraMap_eq' rfl
  have : IsScalarTower ℚ F_B ℝ := .of_algebraMap_eq' rfl
  have : Algebra.FormallyEtale F_B ℝ :=
    PaperLib.IsTranscendenceBasis.formallyEtale_adjoin hB
  let dF : Derivation ℚ F_B X := dA.extendOfIsLocalization (nonZeroDivisors A_B)
  let D : Derivation ℚ ℝ X := dF.extendOfFormallyEtale ℝ
  have hD_isDer : IsDerivation (D : ℝ → X) :=
    isDerivation_iff_exists_derivation.mpr ⟨D, fun _ ↦ rfl⟩
  have hD_mem (b : B) : D (b : ℝ) = d₀ b := by
    have hb : (b : ℝ) =
        algebraMap F_B ℝ (algebraMap A_B F_B ⟨b.1, Algebra.subset_adjoin ⟨b, rfl⟩⟩) := rfl
    rw [hb, Derivation.extendOfFormallyEtale_algebraMap,
      Derivation.extendOfIsLocalization_algebraMap, hdA_mem]
  refine ⟨D, ⟨hD_isDer, hD_mem⟩, fun d' ⟨hd', hd'_mem⟩ ↦ ?_⟩
  let D' : Derivation ℚ ℝ X := hd'.toDerivation
  have h_eqOn_B : Set.EqOn (D' : ℝ → X) (D : ℝ → X) (Set.range ((↑) : B → ℝ)) := by
    rintro _ ⟨b, rfl⟩; change d' (b : ℝ) = D (b : ℝ); rw [hd'_mem b, hD_mem b]
  have h_eqOn_A : ∀ a : A_B, D' (algebraMap A_B ℝ a) = D (algebraMap A_B ℝ a) :=
    fun a ↦ Derivation.eqOn_adjoin h_eqOn_B a.2
  have h_eqOn_F : (D'.compAlgebraMap F_B : F_B → X) = D.compAlgebraMap F_B :=
    IsLocalization.eq_of_leibniz (nonZeroDivisors A_B)
      (D'.compAlgebraMap F_B).leibniz (D.compAlgebraMap F_B).leibniz fun a ↦ h_eqOn_A a
  have hD_eq : D' = D :=
    Derivation.eq_of_formallyUnramified (S := F_B) fun y ↦ congr_fun h_eqOn_F y
  exact funext fun x ↦ DFunLike.congr_fun hD_eq x

/-- There exists a nonzero real derivation `d : ℝ → ℝ`, which is necessarily discontinuous. -/
theorem exists_isDerivation_ne_zero :
    ∃ d : ℝ → ℝ, IsDerivation d ∧ d ≠ 0 ∧ ¬ Continuous d := by
  obtain ⟨D, hD⟩ := Real.exists_derivation_ne_zero
  have hd : IsDerivation (D : ℝ → ℝ) :=
    isDerivation_iff_exists_derivation.mpr ⟨D, fun _ ↦ rfl⟩
  have hd_ne : (D : ℝ → ℝ) ≠ 0 := fun h0 ↦ hD (Derivation.ext (congr_fun h0))
  exact ⟨D, hd, hd_ne, fun hcont ↦ hd_ne (hd.eq_zero_of_continuous hcont)⟩

/-- Higher-order Leibniz product rule (`Finset.range` indexing) for the `k`-th iterate `d^[k]` of a
derivation `d : ℝ → ℝ`. -/
theorem IsDerivation.iterate_mul_range {d : ℝ → ℝ} (hd : IsDerivation d) (k : ℕ) (x y : ℝ) :
    d^[k] (x * y) =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * d^[i] x * d^[k - i] y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change hd.isAdditive.toAddMonoidHom _ = _
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        hd.isAdditive.toAddMonoidHom ((k.choose i : ℝ) * d^[i] x * d^[k - i] y) =
          (k.choose i : ℝ) * d^[i] x * d^[k + 1 - i] y +
            (k.choose i : ℝ) * d^[i + 1] x * d^[k - i] y := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [IsAdditive.toAddMonoidHom_apply, mul_assoc, ← Rat.cast_natCast (k.choose i),
        hd.isAdditive.map_ratCast_smul, hd.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← Function.iterate_succ_apply' d (k - i) y, ← Function.iterate_succ_apply' d i x,
        show (k - i).succ = k + 1 - i by omega]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum1 :
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * d^[i] x * d^[k + 1 - i] y) =
          ∑ i ∈ Finset.range (k + 2), (k.choose i : ℝ) * d^[i] x * d^[k + 1 - i] y := by
      rw [Finset.sum_range_succ (n := k + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]; simp
    have hsum2 :
        (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * d^[i + 1] x * d^[k - i] y) =
          ∑ i ∈ Finset.range (k + 2),
            ((if i = 0 then 0 else k.choose (i - 1) : ℕ) : ℝ) * d^[i] x * d^[k + 1 - i] y := by
      rw [Finset.sum_range_succ' _ (k + 1)]
      simp only [ite_true, Nat.cast_zero, zero_mul, add_zero, Nat.succ_ne_zero, ite_false,
        Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases i with _ | j
    · simp
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.choose_succ_succ (k := j)]
      push_cast; ring

/-- Higher-order Leibniz product rule (`Fin (k + 1)` indexing) for the `k`-th iterate `d^[k]` of a
derivation `d : ℝ → ℝ`. -/
theorem IsDerivation.iterate_mul {d : ℝ → ℝ} (hd : IsDerivation d) (k : ℕ) (x y : ℝ) :
    d^[k] (x * y) =
      ∑ i : Fin (k + 1), (k.choose i.1 : ℝ) * d^[i.1] x * d^[k - i.1] y :=
  (hd.iterate_mul_range k x y).trans
    (Fin.sum_univ_eq_sum_range (fun i ↦ (k.choose i : ℝ) * d^[i] x * d^[k - i] y) (k + 1)).symm

end Derivation

/-! ### 3. Higher-order derivations -/

section HigherOrderDerivation

/-- A family `d : Fin (n + 1) → ℝ → ℝ` is a **derivation of order `n`** (in the sense of
Heyneman–Sweedler) if `d 0 = id`, each `d k` is additive, and for every `1 ≤ k ≤ n` the binomial
higher-order Leibniz rule holds. -/
def IsHigherOrderDerivation (n : ℕ) (d : Fin (n + 1) → ℝ → ℝ) : Prop :=
  d 0 = id ∧ (∀ k : Fin (n + 1), IsAdditive (d k)) ∧
    ∀ k : Fin (n + 1), 1 ≤ k.1 → ∀ x y : ℝ,
      d k (x * y) =
        ∑ i : Fin (k.1 + 1),
          (k.1.choose i.1 : ℝ) * d ⟨i.1, by omega⟩ x * d ⟨k.1 - i.1, by omega⟩ y

/-- Definitional unfolding of `IsHigherOrderDerivation`. -/
theorem isHigherOrderDerivation_def (n : ℕ) (d : Fin (n + 1) → ℝ → ℝ) :
    IsHigherOrderDerivation n d =
      (d 0 = id ∧ (∀ k : Fin (n + 1), IsAdditive (d k)) ∧
        ∀ k : Fin (n + 1), 1 ≤ k.1 → ∀ x y : ℝ,
          d k (x * y) =
            ∑ i : Fin (k.1 + 1),
              (k.1.choose i.1 : ℝ) * d ⟨i.1, by omega⟩ x * d ⟨k.1 - i.1, by omega⟩ y) := rfl

/-- Characterization of `IsHigherOrderDerivation`. -/
@[simp, grind =]
theorem isHigherOrderDerivation_iff {n : ℕ} {d : Fin (n + 1) → ℝ → ℝ} :
    IsHigherOrderDerivation n d ↔
      d 0 = id ∧ (∀ k : Fin (n + 1), IsAdditive (d k)) ∧
        ∀ k : Fin (n + 1), 1 ≤ k.1 → ∀ x y : ℝ,
          d k (x * y) =
            ∑ i : Fin (k.1 + 1),
              (k.1.choose i.1 : ℝ) * d ⟨i.1, by omega⟩ x * d ⟨k.1 - i.1, by omega⟩ y := Iff.rfl

/-- A pair `(id, d)` is a derivation of order `1` if and only if `d` is a derivation. -/
theorem isHigherOrderDerivation_one_iff (d : ℝ → ℝ) :
    IsHigherOrderDerivation 1 (Fin.cons id (fun _ : Fin 1 ↦ d)) ↔ IsDerivation d := by
  constructor
  · rintro ⟨_, hadd, hleib⟩
    refine ⟨by simpa using hadd 1, fun x y ↦ ?_⟩
    have h1 := hleib ⟨1, by decide⟩ (by decide) x y
    rw [Fin.sum_univ_two] at h1
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Fin.val_one, Nat.choose_self, Nat.sub_self, smul_eq_mul] at h1 ⊢
    change d (x * y) = x * d y + d x * y at h1
    linarith
  · rintro ⟨hadd, hleib⟩
    refine ⟨rfl, fun k ↦ Fin.cases isAdditive_id (fun _ ↦ hadd) k, fun k hk x y ↦ ?_⟩
    rcases k with ⟨kval, hklt⟩
    have hkval : kval = 1 := by simp only at hk; omega
    subst hkval
    have h := hleib x y
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Fin.val_one, Nat.choose_self, Nat.sub_self]
    simp only [smul_eq_mul] at h
    change d (x * y) = x * d y + d x * y
    linarith

/-- For any derivation `d : ℝ → ℝ`, the sequence of iterates `(d^[0], d^[1], …, d^[n])` is a
derivation of order `n`. -/
theorem IsDerivation.isHigherOrderDerivation_iterate {d : ℝ → ℝ} (hd : IsDerivation d) (n : ℕ) :
    IsHigherOrderDerivation n (fun k : Fin (n + 1) ↦ d^[k.1]) :=
  ⟨rfl, fun k ↦ hd.isAdditive.iterate k.1, fun k _ x y ↦ hd.iterate_mul k.1 x y⟩

/-- If `d, d' : ℝ → ℝ` are derivations with `d' ≠ 0` and `2 ≤ n`, perturbing the last iterate to
`(d^[0], …, d^[n - 1], d^[n] + d')` yields a derivation of order `n` whose `n`-th component is not
the `n`-th iterate of its first component. -/
theorem IsDerivation.isHigherOrderDerivation_iterate_add_last {d d' : ℝ → ℝ}
    (hd : IsDerivation d) (hd' : IsDerivation d') (hd'_ne : d' ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    let seq := Function.update (fun k : Fin (n + 1) ↦ d^[k.1]) (Fin.last n) (d^[n] + d')
    IsHigherOrderDerivation n seq ∧ seq (Fin.last n) ≠ (seq ⟨1, by omega⟩)^[n] := by
  intro seq
  have h0_ne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
    have hv := congr_arg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
  have h1_ne : (⟨1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
    have hv := congr_arg Fin.val h; simp only [Fin.val_last] at hv; omega
  refine ⟨⟨by simp [seq, Function.update_of_ne h0_ne], ?_, ?_⟩, ?_⟩
  · intro k
    by_cases hk : k = Fin.last n
    · subst hk; simpa [seq] using (hd.isAdditive.iterate n).add hd'.isAdditive
    · simpa [seq, Function.update_of_ne hk] using hd.isAdditive.iterate k.1
  · intro k hk1 x y
    by_cases hkn : k = Fin.last n
    · subst hkn
      simp only [Fin.val_last]
      have hseq_last : seq (Fin.last n) = d^[n] + d' := Function.update_self _ _ _
      rw [hseq_last, Pi.add_apply, hd.iterate_mul n x y, hd'.leibniz x y, smul_eq_mul, smul_eq_mul]
      have hdiff : ∀ i : Fin (n + 1),
          (n.choose i.1 : ℝ) * seq ⟨i.1, i.2⟩ x * seq ⟨n - i.1, by omega⟩ y =
            (n.choose i.1 : ℝ) * d^[i.1] x * d^[n - i.1] y +
              (if i = 0 then x * d' y else 0) +
              (if i = Fin.last n then y * d' x else 0) := by
        intro i
        by_cases hi0 : i = 0
        · subst hi0
          have hlast_eq : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
          simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, ite_true,
            h0_ne, ite_false, add_zero, hlast_eq]
          have hs0 : seq ⟨0, by omega⟩ = id := by
            simpa using Function.update_of_ne h0_ne (d^[n] + d') (fun k : Fin (n + 1) ↦ d^[k.1])
          rw [hs0, hseq_last, Pi.add_apply, id_eq, Function.iterate_zero_apply, Nat.sub_zero]; ring
        · by_cases hil : i = Fin.last n
          · subst hil
            have hzero_eq : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
            simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, hi0, ite_false,
              ite_true, add_zero]
            have hs0 : seq 0 = id := by
              simpa using Function.update_of_ne h0_ne (d^[n] + d') (fun k : Fin (n + 1) ↦ d^[k.1])
            change seq (Fin.last n) x * seq ⟨n - n, by omega⟩ y = _
            rw [hzero_eq, hs0, hseq_last, Pi.add_apply, id_eq, Nat.sub_self,
              Function.iterate_zero_apply]; ring
          · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
            have hi_lt : i.1 < n :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hil (Fin.ext h)
            have hni_ne : (⟨n - i.1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
              have hv := congr_arg Fin.val h; simp only [Fin.val_last] at hv; omega
            have hsi : seq ⟨i.1, i.2⟩ = d^[i.1] := Function.update_of_ne hil _ _
            have hsni : seq ⟨n - i.1, by omega⟩ = d^[n - i.1] := Function.update_of_ne hni_ne _ _
            simp only [hi0, hil, ite_false, add_zero, hsi, hsni]
      calc
        (∑ i : Fin (n + 1), (n.choose i.1 : ℝ) * d^[i.1] x * d^[n - i.1] y) + (x * d' y + y * d' x)
          = (∑ i : Fin (n + 1), (n.choose i.1 : ℝ) * d^[i.1] x * d^[n - i.1] y) +
              (∑ i : Fin (n + 1), if i = 0 then x * d' y else 0) +
              (∑ i : Fin (n + 1), if i = Fin.last n then y * d' x else 0) := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
        _ = ∑ i : Fin (n + 1),
              ((n.choose i.1 : ℝ) * d^[i.1] x * d^[n - i.1] y +
                (if i = 0 then x * d' y else 0) +
                (if i = Fin.last n then y * d' x else 0)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = ∑ i : Fin (n + 1),
              (n.choose i.1 : ℝ) * seq ⟨i.1, by omega⟩ x * seq ⟨n - i.1, by omega⟩ y :=
            (Finset.sum_congr rfl fun i _ ↦ hdiff i).symm
    · have hk_lt : k.1 < n :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) fun h ↦ hkn (Fin.ext h)
      have hsk : seq k = d^[k.1] := Function.update_of_ne hkn _ _
      rw [hsk, hd.iterate_mul k.1 x y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_ne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
        have hv := congr_arg Fin.val h; simp only [Fin.val_last] at hv; omega
      have hki_ne : (⟨k.1 - i.1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
        have hv := congr_arg Fin.val h; simp only [Fin.val_last] at hv; omega
      have hsi : seq ⟨i.1, by omega⟩ = d^[i.1] := Function.update_of_ne hi_ne _ _
      have hski : seq ⟨k.1 - i.1, by omega⟩ = d^[k.1 - i.1] := Function.update_of_ne hki_ne _ _
      rw [hsi, hski]
  · have hlast : seq (Fin.last n) = d^[n] + d' := Function.update_self _ _ _
    have h1 : seq ⟨1, by omega⟩ = d := by
      simpa using Function.update_of_ne h1_ne (d^[n] + d') (fun k : Fin (n + 1) ↦ d^[k.1])
    rw [hlast, h1]
    intro heq
    exact hd'_ne (add_left_cancel (heq.trans (add_zero (d^[n])).symm))

end HigherOrderDerivation

/-! ### 4. Triangle `Δ_n` and `Γ`-Leibniz system -/

section DeltaTriangle

/-- The integer index triangle `Δ_n = {(i, j) ∈ ℤ × ℤ | 0 ≤ i ∧ 0 ≤ j ∧ i + j ≤ n}`. -/
def deltaTriangle (n : ℕ) : Set (ℤ × ℤ) :=
  {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ (n : ℤ)}

/-- Definitional unfolding of `deltaTriangle`. -/
theorem deltaTriangle_def (n : ℕ) :
    deltaTriangle n = {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ (n : ℤ)} := rfl

/-- Membership characterization for `deltaTriangle n`. -/
@[simp, grind =]
theorem mem_deltaTriangle_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ deltaTriangle n ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ (n : ℤ) := Iff.rfl

/-- The origin `(0, 0)` belongs to `deltaTriangle n` for every `n`. -/
theorem zero_zero_mem_deltaTriangle (n : ℕ) : ((0 : ℤ), (0 : ℤ)) ∈ deltaTriangle n := by simp

/-- Monotonicity of `deltaTriangle` in `n`. -/
theorem deltaTriangle_mono {m n : ℕ} (hmn : m ≤ n) : deltaTriangle m ⊆ deltaTriangle n :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans (by exact_mod_cast hmn)⟩

/-- `deltaTriangle n` is closed under coordinate swapping `Prod.swap`. -/
theorem swap_mem_deltaTriangle {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ deltaTriangle n) :
    p.swap ∈ deltaTriangle n := by
  simp only [mem_deltaTriangle_iff, Prod.fst_swap, Prod.snd_swap] at hp ⊢; omega

/-- A pair of cast natural numbers `(i, j)` with `i + j ≤ n` belongs to `deltaTriangle n`. -/
theorem natPair_mem_deltaTriangle {n i j : ℕ} (hij : i + j ≤ n) :
    ((i : ℤ), (j : ℤ)) ∈ deltaTriangle n := by simp only [mem_deltaTriangle_iff]; omega

/-- Antidiagonal indices `(i, k - i)` for `i < k + 1` and `k ≤ n` lie in `deltaTriangle n`. -/
theorem antidiag_mem_deltaTriangle {n k i : ℕ} (hi : i < k + 1) (hk : k ≤ n) :
    ((i : ℤ), ((k - i : ℕ) : ℤ)) ∈ deltaTriangle n := by simp only [mem_deltaTriangle_iff]; omega

/-- First cocycle index `(i + j, k) ∈ deltaTriangle n` when `0 ≤ i, j, k` and `i + j + k ≤ n`. -/
theorem cocycle_mem_deltaTriangle_add_left {n : ℕ} {i j k : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hijk : i + j + k ≤ (n : ℤ)) :
    (i + j, k) ∈ deltaTriangle n := by simp only [mem_deltaTriangle_iff]; omega

/-- Second cocycle index `(i, j) ∈ deltaTriangle n` when `0 ≤ i, j, k` and `i + j + k ≤ n`. -/
theorem cocycle_mem_deltaTriangle_fst {n : ℕ} {i j k : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hijk : i + j + k ≤ (n : ℤ)) :
    (i, j) ∈ deltaTriangle n := by simp only [mem_deltaTriangle_iff]; omega

/-- Third cocycle index `(i, j + k) ∈ deltaTriangle n` when `0 ≤ i, j, k` and `i + j + k ≤ n`. -/
theorem cocycle_mem_deltaTriangle_add_right {n : ℕ} {i j k : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hijk : i + j + k ≤ (n : ℤ)) :
    (i, j + k) ∈ deltaTriangle n := by simp only [mem_deltaTriangle_iff]; omega

/-- Fourth cocycle index `(j, k) ∈ deltaTriangle n` when `0 ≤ i, j, k` and `i + j + k ≤ n`. -/
theorem cocycle_mem_deltaTriangle_snd {n : ℕ} {i j k : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hijk : i + j + k ≤ (n : ℤ)) :
    (j, k) ∈ deltaTriangle n := by simp only [mem_deltaTriangle_iff]; omega

/-- A weight `Γ : deltaTriangle n → ℝ` is **symmetric** if `Γ (i, j) = Γ (j, i)` on `Δ_n`. -/
def IsSymmetricOnDelta {n : ℕ} (Γ : deltaTriangle n → ℝ) : Prop :=
  ∀ p : deltaTriangle n, Γ p = Γ ⟨p.1.swap, swap_mem_deltaTriangle p.2⟩

/-- Definitional unfolding of `IsSymmetricOnDelta`. -/
theorem isSymmetricOnDelta_def {n : ℕ} (Γ : deltaTriangle n → ℝ) :
    IsSymmetricOnDelta Γ =
      ∀ p : deltaTriangle n, Γ p = Γ ⟨p.1.swap, swap_mem_deltaTriangle p.2⟩ := rfl

/-- Characterization of `IsSymmetricOnDelta`. -/
@[simp, grind =]
theorem isSymmetricOnDelta_iff {n : ℕ} {Γ : deltaTriangle n → ℝ} :
    IsSymmetricOnDelta Γ ↔
      ∀ p : deltaTriangle n, Γ p = Γ ⟨p.1.swap, swap_mem_deltaTriangle p.2⟩ := Iff.rfl

/-- Coordinate-pair form of symmetry on `deltaTriangle n`. -/
theorem IsSymmetricOnDelta.apply_pair {n : ℕ} {Γ : deltaTriangle n → ℝ}
    (hΓ : IsSymmetricOnDelta Γ) {i j : ℤ} (hij : (i, j) ∈ deltaTriangle n) :
    Γ ⟨(i, j), hij⟩ = Γ ⟨(j, i), swap_mem_deltaTriangle hij⟩ := hΓ ⟨(i, j), hij⟩

/-- A weight `Γ` has **boundary normalization** if `Γ (i, j) = 1` whenever `i * j = 0`. -/
def HasBoundaryOne {n : ℕ} (Γ : deltaTriangle n → ℝ) : Prop :=
  ∀ p : deltaTriangle n, p.1.1 * p.1.2 = 0 → Γ p = 1

/-- Definitional unfolding of `HasBoundaryOne`. -/
theorem hasBoundaryOne_def {n : ℕ} (Γ : deltaTriangle n → ℝ) :
    HasBoundaryOne Γ = ∀ p : deltaTriangle n, p.1.1 * p.1.2 = 0 → Γ p = 1 := rfl

/-- Characterization of `HasBoundaryOne`. -/
@[simp, grind =]
theorem hasBoundaryOne_iff {n : ℕ} {Γ : deltaTriangle n → ℝ} :
    HasBoundaryOne Γ ↔ ∀ p : deltaTriangle n, p.1.1 * p.1.2 = 0 → Γ p = 1 := Iff.rfl

/-- Left-axis specialization `Γ (0, j) = 1` of `HasBoundaryOne`. -/
theorem HasBoundaryOne.apply_zero_left {n : ℕ} {Γ : deltaTriangle n → ℝ} (hΓ : HasBoundaryOne Γ)
    {j : ℤ} (hj : (0, j) ∈ deltaTriangle n) : Γ ⟨(0, j), hj⟩ = 1 := hΓ ⟨(0, j), hj⟩ (zero_mul j)

/-- Right-axis specialization `Γ (i, 0) = 1` of `HasBoundaryOne`. -/
theorem HasBoundaryOne.apply_zero_right {n : ℕ} {Γ : deltaTriangle n → ℝ} (hΓ : HasBoundaryOne Γ)
    {i : ℤ} (hi : (i, 0) ∈ deltaTriangle n) : Γ ⟨(i, 0), hi⟩ = 1 := hΓ ⟨(i, 0), hi⟩ (mul_zero i)

/-- Associative 2-cocycle equation
`Γ (i + j, k) * Γ (i, j) = Γ (i, j + k) * Γ (j, k)` for `0 ≤ i, j, k` with `i + j + k ≤ n`. -/
def IsDeltaCocycle {n : ℕ} (Γ : deltaTriangle n → ℝ) : Prop :=
  ∀ (i j k : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hijk : i + j + k ≤ (n : ℤ)),
    Γ ⟨(i + j, k), cocycle_mem_deltaTriangle_add_left hi hj hk hijk⟩ *
        Γ ⟨(i, j), cocycle_mem_deltaTriangle_fst hi hj hk hijk⟩ =
      Γ ⟨(i, j + k), cocycle_mem_deltaTriangle_add_right hi hj hk hijk⟩ *
        Γ ⟨(j, k), cocycle_mem_deltaTriangle_snd hi hj hk hijk⟩

/-- Definitional unfolding of `IsDeltaCocycle`. -/
theorem isDeltaCocycle_def {n : ℕ} (Γ : deltaTriangle n → ℝ) :
    IsDeltaCocycle Γ =
      ∀ (i j k : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hijk : i + j + k ≤ (n : ℤ)),
        Γ ⟨(i + j, k), cocycle_mem_deltaTriangle_add_left hi hj hk hijk⟩ *
            Γ ⟨(i, j), cocycle_mem_deltaTriangle_fst hi hj hk hijk⟩ =
          Γ ⟨(i, j + k), cocycle_mem_deltaTriangle_add_right hi hj hk hijk⟩ *
            Γ ⟨(j, k), cocycle_mem_deltaTriangle_snd hi hj hk hijk⟩ := rfl

/-- Characterization of `IsDeltaCocycle`. -/
@[simp, grind =]
theorem isDeltaCocycle_iff {n : ℕ} {Γ : deltaTriangle n → ℝ} :
    IsDeltaCocycle Γ ↔
      ∀ (i j k : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hijk : i + j + k ≤ (n : ℤ)),
        Γ ⟨(i + j, k), cocycle_mem_deltaTriangle_add_left hi hj hk hijk⟩ *
            Γ ⟨(i, j), cocycle_mem_deltaTriangle_fst hi hj hk hijk⟩ =
          Γ ⟨(i, j + k), cocycle_mem_deltaTriangle_add_right hi hj hk hijk⟩ *
            Γ ⟨(j, k), cocycle_mem_deltaTriangle_snd hi hj hk hijk⟩ := Iff.rfl

/-- Natural-number specialization of `IsDeltaCocycle` for `i + j + k ≤ n`. -/
theorem IsDeltaCocycle.natCast {n : ℕ} {Γ : deltaTriangle n → ℝ} (hΓ : IsDeltaCocycle Γ)
    {i j k : ℕ} (hijk : i + j + k ≤ n) :
    Γ ⟨(((i + j : ℕ) : ℤ), (k : ℤ)), natPair_mem_deltaTriangle (by omega)⟩ *
        Γ ⟨((i : ℤ), (j : ℤ)), natPair_mem_deltaTriangle (by omega)⟩ =
      Γ ⟨((i : ℤ), ((j + k : ℕ) : ℤ)), natPair_mem_deltaTriangle (by omega)⟩ *
        Γ ⟨((j : ℤ), (k : ℤ)), natPair_mem_deltaTriangle (by omega)⟩ := by
  have h := hΓ (i : ℤ) (j : ℤ) (k : ℤ) (Nat.cast_nonneg i) (Nat.cast_nonneg j)
    (Nat.cast_nonneg k) (by exact_mod_cast hijk)
  simpa only [Nat.cast_add] using h

/-- The `Γ`-weighted Leibniz equation at level `k` (`k < m`, `k ≤ n`) for `d : Fin m → ℝ → ℝ`. -/
def IsGammaLeibnizAt {n m : ℕ} (Γ : deltaTriangle n → ℝ) (d : Fin m → ℝ → ℝ)
    (k : ℕ) (hk_lt : k < m) (hk_le : k ≤ n) : Prop :=
  ∀ x y : ℝ,
    d ⟨k, hk_lt⟩ (x * y) =
      ∑ i : Fin (k + 1),
        Γ ⟨((i.1 : ℤ), ((k - i.1 : ℕ) : ℤ)), antidiag_mem_deltaTriangle i.2 hk_le⟩ *
          d ⟨i.1, by omega⟩ x * d ⟨k - i.1, by omega⟩ y

/-- Definitional unfolding of `IsGammaLeibnizAt`. -/
theorem isGammaLeibnizAt_def {n m : ℕ} (Γ : deltaTriangle n → ℝ) (d : Fin m → ℝ → ℝ)
    (k : ℕ) (hk_lt : k < m) (hk_le : k ≤ n) :
    IsGammaLeibnizAt Γ d k hk_lt hk_le =
      ∀ x y : ℝ,
        d ⟨k, hk_lt⟩ (x * y) =
          ∑ i : Fin (k + 1),
            Γ ⟨((i.1 : ℤ), ((k - i.1 : ℕ) : ℤ)), antidiag_mem_deltaTriangle i.2 hk_le⟩ *
              d ⟨i.1, by omega⟩ x * d ⟨k - i.1, by omega⟩ y := rfl

/-- Characterization of `IsGammaLeibnizAt`. -/
@[simp, grind =]
theorem isGammaLeibnizAt_iff {n m : ℕ} {Γ : deltaTriangle n → ℝ} {d : Fin m → ℝ → ℝ}
    {k : ℕ} {hk_lt : k < m} {hk_le : k ≤ n} :
    IsGammaLeibnizAt Γ d k hk_lt hk_le ↔
      ∀ x y : ℝ,
        d ⟨k, hk_lt⟩ (x * y) =
          ∑ i : Fin (k + 1),
            Γ ⟨((i.1 : ℤ), ((k - i.1 : ℕ) : ℤ)), antidiag_mem_deltaTriangle i.2 hk_le⟩ *
              d ⟨i.1, by omega⟩ x * d ⟨k - i.1, by omega⟩ y := Iff.rfl

/-- Full `Γ`-weighted Leibniz system for `d : Fin (n + 1) → ℝ → ℝ` across all `1 ≤ k ≤ n`. -/
def IsGammaLeibniz {n : ℕ} (Γ : deltaTriangle n → ℝ) (d : Fin (n + 1) → ℝ → ℝ) : Prop :=
  ∀ k : Fin (n + 1), 1 ≤ k.1 → IsGammaLeibnizAt Γ d k.1 k.2 (Nat.le_of_lt_succ k.2)

/-- Definitional unfolding of `IsGammaLeibniz`. -/
theorem isGammaLeibniz_def {n : ℕ} (Γ : deltaTriangle n → ℝ) (d : Fin (n + 1) → ℝ → ℝ) :
    IsGammaLeibniz Γ d =
      ∀ k : Fin (n + 1), 1 ≤ k.1 → IsGammaLeibnizAt Γ d k.1 k.2 (Nat.le_of_lt_succ k.2) := rfl

/-- Characterization of `IsGammaLeibniz`. -/
@[simp, grind =]
theorem isGammaLeibniz_iff {n : ℕ} {Γ : deltaTriangle n → ℝ} {d : Fin (n + 1) → ℝ → ℝ} :
    IsGammaLeibniz Γ d ↔
      ∀ k : Fin (n + 1), 1 ≤ k.1 → IsGammaLeibnizAt Γ d k.1 k.2 (Nat.le_of_lt_succ k.2) := Iff.rfl

/-- At `k = 0`, `IsGammaLeibnizAt Γ d 0` holds automatically whenever `d 0 = id` and
`HasBoundaryOne Γ` holds. -/
theorem isGammaLeibnizAt_zero {n m : ℕ} {Γ : deltaTriangle n → ℝ} {d : Fin m → ℝ → ℝ}
    {hm : 0 < m} (hd₀ : d ⟨0, hm⟩ = id) (hΓ : HasBoundaryOne Γ) :
    IsGammaLeibnizAt Γ d 0 hm (Nat.zero_le n) := by
  intro x y
  rw [Fin.sum_univ_one]
  have h00 : Γ ⟨(0, 0), antidiag_mem_deltaTriangle Nat.zero_lt_one (Nat.zero_le n)⟩ = 1 :=
    hΓ.apply_zero_left (antidiag_mem_deltaTriangle Nat.zero_lt_one (Nat.zero_le n))
  change d ⟨0, hm⟩ (x * y) =
    Γ ⟨(0, 0), antidiag_mem_deltaTriangle Nat.zero_lt_one (Nat.zero_le n)⟩ *
      d ⟨0, hm⟩ x * d ⟨0, hm⟩ y
  rw [h00, one_mul, hd₀, id_eq, id_eq, id_eq]

/-- When `d 0 = id`, `d 1` is additive, and `HasBoundaryOne Γ` holds, the `k = 1` equation
`IsGammaLeibnizAt Γ d 1` implies that `d 1` is a derivation. -/
theorem isDerivation_of_isGammaLeibnizAt_one {n m : ℕ} {Γ : deltaTriangle n → ℝ}
    {d : Fin m → ℝ → ℝ} {hm : 1 < m} {hn : 1 ≤ n}
    (hd₀ : d ⟨0, by omega⟩ = id) (hd₁ : IsAdditive (d ⟨1, hm⟩))
    (hΓ : HasBoundaryOne Γ) (hleib : IsGammaLeibnizAt Γ d 1 hm hn) :
    IsDerivation (d ⟨1, hm⟩) := by
  refine ⟨hd₁, fun x y ↦ ?_⟩
  have h := hleib x y
  rw [Fin.sum_univ_two] at h
  have h01 : Γ ⟨(0, 1), antidiag_mem_deltaTriangle (by decide : 0 < 2) hn⟩ = 1 :=
    hΓ.apply_zero_left (antidiag_mem_deltaTriangle (by decide : 0 < 2) hn)
  have h10 : Γ ⟨(1, 0), antidiag_mem_deltaTriangle (by decide : 1 < 2) hn⟩ = 1 :=
    hΓ.apply_zero_right (antidiag_mem_deltaTriangle (by decide : 1 < 2) hn)
  change d ⟨1, hm⟩ (x * y) =
    Γ ⟨(0, 1), antidiag_mem_deltaTriangle (by decide : 0 < 2) hn⟩ *
        d ⟨0, by omega⟩ x * d ⟨1, hm⟩ y +
      Γ ⟨(1, 0), antidiag_mem_deltaTriangle (by decide : 1 < 2) hn⟩ *
        d ⟨1, hm⟩ x * d ⟨0, by omega⟩ y at h
  have hx : d ⟨0, by omega⟩ x = x := by rw [hd₀]; rfl
  have hy : d ⟨0, by omega⟩ y = y := by rw [hd₀]; rfl
  rw [h01, h10, hx, hy, one_mul, one_mul] at h
  simp only [smul_eq_mul]
  linarith

/-- The canonical binomial weight `Γ (i, j) = (i + j).choose i` on `deltaTriangle n`, defined
via `Int.natAbs` on the nonnegative coordinates of `Δ_n`. -/
def binomialDelta (n : ℕ) : deltaTriangle n → ℝ :=
  fun p ↦ ((p.1.1 + p.1.2).natAbs.choose p.1.1.natAbs : ℝ)

/-- Definitional unfolding of `binomialDelta`. -/
theorem binomialDelta_def (n : ℕ) :
    binomialDelta n = fun p ↦ ((p.1.1 + p.1.2).natAbs.choose p.1.1.natAbs : ℝ) := rfl

/-- Evaluation of `binomialDelta n` on a pair of cast natural numbers `(i, j)`. -/
@[simp, grind =]
theorem binomialDelta_natPair {n i j : ℕ} (h : ((i : ℤ), (j : ℤ)) ∈ deltaTriangle n) :
    binomialDelta n ⟨((i : ℤ), (j : ℤ)), h⟩ = ((i + j).choose i : ℝ) := by
  simp only [binomialDelta, Int.natAbs_natCast]
  rw [← Nat.cast_add, Int.natAbs_natCast]

/-- `binomialDelta n` is symmetric on `deltaTriangle n`. -/
theorem isSymmetricOnDelta_binomialDelta (n : ℕ) : IsSymmetricOnDelta (binomialDelta n) := by
  intro p
  have h1 : (p.1.1 + p.1.2).natAbs = p.1.1.natAbs + p.1.2.natAbs :=
    Int.natAbs_add_of_nonneg p.2.1 p.2.2.1
  have h2 : (p.1.2 + p.1.1).natAbs = p.1.1.natAbs + p.1.2.natAbs := by rw [add_comm]; exact h1
  simp only [binomialDelta, Prod.fst_swap, Prod.snd_swap, h1, h2]
  congr 1
  have hsymm := Nat.choose_symm (Nat.le_add_left p.1.2.natAbs p.1.1.natAbs)
  simpa only [Nat.add_sub_cancel] using hsymm

/-- `binomialDelta n` takes the value `1` along the axes `i * j = 0`. -/
theorem hasBoundaryOne_binomialDelta (n : ℕ) : HasBoundaryOne (binomialDelta n) := by
  intro p hp
  rcases mul_eq_zero.mp hp with h1 | h2
  · simp [binomialDelta, h1]
  · have hsum : (p.1.1 + p.1.2).natAbs = p.1.1.natAbs := by rw [h2, add_zero]
    simp [binomialDelta, hsum]

/-- `binomialDelta n` satisfies the associative cocycle equation `IsDeltaCocycle`. -/
theorem isDeltaCocycle_binomialDelta (n : ℕ) : IsDeltaCocycle (binomialDelta n) := by
  intro i j k hi hj hk hijk
  let a := i.natAbs
  let b := j.natAbs
  let c := k.natAbs
  have hij : (i + j).natAbs = a + b := Int.natAbs_add_of_nonneg hi hj
  have hjk : (j + k).natAbs = b + c := Int.natAbs_add_of_nonneg hj hk
  have hijk1 : (i + j + k).natAbs = a + b + c := by
    rw [Int.natAbs_add_of_nonneg (add_nonneg hi hj) hk, hij]
  have hijk2 : (i + (j + k)).natAbs = a + b + c := by rw [← add_assoc, hijk1]
  simp only [binomialDelta, hij, hjk, hijk1, hijk2]
  have hmul := Nat.choose_mul (n := a + b + c) (k := a + b) (s := a) (Nat.le_add_right a b)
  rw [show a + b + c - a = b + c by omega, show a + b - a = b by omega] at hmul
  exact_mod_cast hmul

/-- Every value of `binomialDelta n` on `deltaTriangle n` is strictly positive. -/
theorem binomialDelta_pos {n : ℕ} (p : deltaTriangle n) : 0 < binomialDelta n p := by
  have hsum : (p.1.1 + p.1.2).natAbs = p.1.1.natAbs + p.1.2.natAbs :=
    Int.natAbs_add_of_nonneg p.2.1 p.2.2.1
  simp only [binomialDelta, hsum]
  exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))

/-- Every value of `binomialDelta n` on `deltaTriangle n` is nonzero. -/
theorem binomialDelta_ne_zero {n : ℕ} (p : deltaTriangle n) : binomialDelta n p ≠ 0 :=
  (binomialDelta_pos p).ne'

/-- Pointwise equivalence between `IsGammaLeibnizAt (binomialDelta n)` and the binomial
higher-order Leibniz identity at level `k`. -/
theorem isGammaLeibnizAt_binomialDelta_iff {n m : ℕ} {d : Fin m → ℝ → ℝ}
    {k : ℕ} {hk_lt : k < m} {hk_le : k ≤ n} :
    IsGammaLeibnizAt (binomialDelta n) d k hk_lt hk_le ↔
      ∀ x y : ℝ,
        d ⟨k, hk_lt⟩ (x * y) =
          ∑ i : Fin (k + 1),
            (k.choose i.1 : ℝ) * d ⟨i.1, by omega⟩ x * d ⟨k - i.1, by omega⟩ y := by
  simp only [isGammaLeibnizAt_iff, binomialDelta_natPair]
  refine forall₂_congr fun x y ↦ iff_of_eq ?_
  refine congrArg (d ⟨k, hk_lt⟩ (x * y) = ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]

/-- A sequence `d : Fin (n + 1) → ℝ → ℝ` is a higher-order derivation if and only if `d 0 = id`,
each `d k` is additive, and `d` satisfies `IsGammaLeibniz (binomialDelta n) d`. -/
theorem isHigherOrderDerivation_iff_isGammaLeibniz {n : ℕ} {d : Fin (n + 1) → ℝ → ℝ} :
    IsHigherOrderDerivation n d ↔
      d 0 = id ∧ (∀ k : Fin (n + 1), IsAdditive (d k)) ∧ IsGammaLeibniz (binomialDelta n) d := by
  simp only [isHigherOrderDerivation_iff, isGammaLeibniz_iff, isGammaLeibnizAt_binomialDelta_iff]

end DeltaTriangle

end Papers.arxiv_1403_3525
