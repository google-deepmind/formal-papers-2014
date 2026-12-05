module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Jinchuan Hou, Xiaofei Qi, "Maps
   preserving peripheral spectrum of generalized Jordan products of operators", arXiv:1402.0946v1,
   https://arxiv.org/abs/1402.0946. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_1402_0946.Defs

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_1402_0946.RankOnePowJordan
import Papers.arxiv_1402_0946.RankOneSpectrum
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Linearity and Structural Characterization of Rank-One Preservers

This module proves that maps between standard operator algebras on complex Banach spaces of
dimension at least `3` preserving the peripheral spectrum of positive-exponent generalized Jordan
products `B ^ r * A * B ^ s + B ^ s * A * B ^ r` (`0 < r`, `0 < s`) are `ℂ`-linear, and
establishes Hou's structural theorem characterizing injective rank-one-preserving linear maps
surjective onto rank-one operators (Claims 1.3–1.4 of `arXiv:1402.0946v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-1402.0946».rankOneOp_pow_jordan_eq_smul`,
  `Papers.«arxiv-1402.0946».peripheralSpectrum_rankOneOp_pow_jordan`: explicit scalar-multiple
  identity and singleton peripheral spectrum `{2 * f x ^ (r + s - 1) * f (A x)}` of
  `(x ⊗ f) ^ r * A * (x ⊗ f) ^ s + (x ⊗ f) ^ s * A * (x ⊗ f) ^ r` for `0 < r` and `0 < s`.
* `Papers.«arxiv-1402.0946».map_add_of_pow_jordan_preserver`,
  `Papers.«arxiv-1402.0946».map_smul_of_pow_jordan_preserver`,
  `Papers.«arxiv-1402.0946».linearMapOfPowJordanPreserver`: additivity, homogeneity, and bundled
  `ℂ`-linearity of peripheral-spectrum preservers of `B ^ r * A * B ^ s + B ^ s * A * B ^ r` for
  all `0 < r` and `0 < s`.
* `Papers.«arxiv-1402.0946».not_linearIndependent_or_not_linearIndependent_of_rank_add_le_one`,
  `Papers.«arxiv-1402.0946».exists_linearEquiv_rankOneOp_of_linear_rank_one_preserver`,
  `Papers.«arxiv-1402.0946».exists_linearEquiv_rankOneOp_of_pow_jordan_preserver`: classification
  of rank-at-most-one operator subspaces and Hou's structural theorem representing any injective
  rank-one-preserving linear map surjective onto rank-one operators as either `x ⊗ f ↦ T x ⊗ S f`
  or `x ⊗ f ↦ T f ⊗ S x` for linear equivalences `T` and `S`.

## Source correspondence

* `main.tex` (`arXiv:1402.0946v1`), Section 3, Proof of Theorem 3.1,
  Claim 1.3 and Eq. (3.3) (lines 854–891): `rankOneOp_pow_jordan_eq_smul`,
  `peripheralSpectrum_rankOneOp_pow_jordan`, `map_add_of_pow_jordan_preserver`,
  `map_smul_of_pow_jordan_preserver`, `linearMapOfPowJordanPreserver`.
* Section 3, Claim 1.4 citing `[H1]` (lines 892–905):
  `exists_linearEquiv_rankOneOp_of_linear_rank_one_preserver`,
  `exists_linearEquiv_rankOneOp_of_pow_jordan_preserver`.
-/

@[expose] public section

namespace Papers.arxiv_1402_0946

/-! ### Rank-one power-Jordan trace identity and linearity of positive-exponent preservers -/

/-- Sandwiching an operator `A` between two copies of `rankOneOp x f` yields
`f (A x) • rankOneOp x f`. -/
theorem rankOneOp_mul_op_mul_rankOneOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x : X) (f : StrongDual ℂ X) (A : X →L[ℂ] X) :
    rankOneOp x f * A * rankOneOp x f = f (A x) • rankOneOp x f := by
  rw [rankOneOp_mul, rankOneOp_mul_rankOneOp]
  rfl

/-- For positive exponents `0 < r` and `0 < s`, the generalized Jordan product of `A` with
`rankOneOp x f` simplifies to `(2 * f x ^ (r + s - 2) * f (A x)) • rankOneOp x f`. -/
theorem rankOneOp_pow_jordan_eq_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (x : X) (f : StrongDual ℂ X) (A : X →L[ℂ] X) :
    rankOneOp x f ^ r * A * rankOneOp x f ^ s + rankOneOp x f ^ s * A * rankOneOp x f ^ r =
      (2 * f x ^ (r + s - 2) * f (A x)) • rankOneOp x f := by
  have hr' : r = (r - 1) + 1 := by omega
  have hs' : s = (s - 1) + 1 := by omega
  have hsum : (r - 1) + (s - 1) = r + s - 2 := by omega
  have hterm : ∀ {a b : ℕ},
      rankOneOp x f ^ (a + 1) * A * rankOneOp x f ^ (b + 1) =
        (f x ^ (a + b) * f (A x)) • rankOneOp x f := by
    intro a b
    rw [rankOneOp_pow_succ, rankOneOp_pow_succ, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      rankOneOp_mul_op_mul_rankOneOp, smul_smul, smul_smul, ← pow_add]
  conv_lhs => rw [hr', hs']
  rw [hterm, hterm, hsum, add_comm (s - 1) (r - 1), hsum, ← add_smul]
  congr 1
  ring

/-- On a nontrivial complex normed space, for `0 < r` and `0 < s`, the peripheral spectrum of
`(rankOneOp x f) ^ r * A * (rankOneOp x f) ^ s + (rankOneOp x f) ^ s * A * (rankOneOp x f) ^ r` is
the singleton `{2 * f x ^ (r + s - 1) * f (A x)}`. -/
theorem peripheralSpectrum_rankOneOp_pow_jordan {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (x : X) (f : StrongDual ℂ X) (A : X →L[ℂ] X) :
    peripheralSpectrum
        (rankOneOp x f ^ r * A * rankOneOp x f ^ s +
          rankOneOp x f ^ s * A * rankOneOp x f ^ r) =
      {2 * f x ^ (r + s - 1) * f (A x)} := by
  rw [rankOneOp_pow_jordan_eq_smul hr hs x f A, ← rankOneOp_smul_left,
    peripheralSpectrum_rankOneOp, map_smul, smul_eq_mul]
  have hexp : (r + s - 2) + 1 = r + s - 1 := by omega
  congr 1
  calc
    2 * f x ^ (r + s - 2) * f (A x) * f x
        = 2 * (f x ^ (r + s - 2) * f x) * f (A x) := by ring
    _ = 2 * f x ^ (r + s - 1) * f (A x) := by rw [← pow_succ, hexp]

/-- Specializing `peripheralSpectrum_rankOneOp_pow_jordan` to `A = rankOneOp x f` yields
`{2 * f x ^ (r + s + 1)}`. -/
theorem peripheralSpectrum_rankOneOp_pow_self_jordan {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (x : X) (f : StrongDual ℂ X) :
    peripheralSpectrum
        (rankOneOp x f ^ r * rankOneOp x f * rankOneOp x f ^ s +
          rankOneOp x f ^ s * rankOneOp x f * rankOneOp x f ^ r) =
      {2 * f x ^ (r + s + 1)} := by
  rw [peripheralSpectrum_rankOneOp_pow_jordan hr hs x f (rankOneOp x f), rankOneOp_apply,
    map_smul, smul_eq_mul]
  have hexp : (r + s - 1) + 2 = r + s + 1 := by omega
  congr 1
  calc
    2 * f x ^ (r + s - 1) * (f x * f x)
        = 2 * (f x ^ (r + s - 1) * f x ^ 2) := by ring
    _ = 2 * f x ^ (r + s + 1) := by rw [← pow_add, hexp]

private theorem eq_of_forall_apply_eq_of_apply_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {U V : X →L[ℂ] X}
    (h : ∀ (y : X) (g : StrongDual ℂ X), g y = 1 → g (U y) = g (V y)) :
    U = V := by
  have hzero : ∀ (y : X) (g : StrongDual ℂ X), g y = 1 →
      (g ((0 : X →L[ℂ] X) y) = 0 ↔ g ((U - V) y) = 0) := by
    intro y g hgy
    simp [h y g hgy]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_apply_eq_zero_iff hzero
  exact sub_eq_zero.mp (by simpa using hc)

private theorem apply_map_eq_of_pow_jordan_preserver_rankOneOp {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [Nontrivial X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [Nontrivial X₂]
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r))
    {x : X₁} {f : StrongDual ℂ X₁} {y : X₂} {g : StrongDual ℂ X₂}
    (hgy : g y = 1)
    (hΦP : (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) = rankOneOp y g)
    (M : 𝒜₁) :
    g ((Φ M : X₂ →L[ℂ] X₂) y) = f x ^ (r + s - 1) * f ((M : X₁ →L[ℂ] X₁) x) := by
  let P : 𝒜₁ := ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩
  have hspec := hpres M P
  change peripheralSpectrum
      ((Φ P : X₂ →L[ℂ] X₂) ^ r * (Φ M : X₂ →L[ℂ] X₂) * (Φ P : X₂ →L[ℂ] X₂) ^ s +
        (Φ P : X₂ →L[ℂ] X₂) ^ s * (Φ M : X₂ →L[ℂ] X₂) * (Φ P : X₂ →L[ℂ] X₂) ^ r) =
    peripheralSpectrum
      (rankOneOp x f ^ r * (M : X₁ →L[ℂ] X₁) * rankOneOp x f ^ s +
        rankOneOp x f ^ s * (M : X₁ →L[ℂ] X₁) * rankOneOp x f ^ r) at hspec
  rw [hΦP, peripheralSpectrum_rankOneOp_pow_jordan hr hs y g (Φ M : X₂ →L[ℂ] X₂),
    peripheralSpectrum_rankOneOp_pow_jordan hr hs x f (M : X₁ →L[ℂ] X₁), hgy, one_pow, mul_one,
    Set.singleton_eq_singleton_iff, mul_assoc] at hspec
  exact mul_left_cancel₀ two_ne_zero hspec

/-- Any map `Φ : 𝒜₁ → 𝒜₂` between standard operator algebras on complex normed spaces of dimension
at least `3` whose range contains all operators of rank at most `3` and which preserves the
peripheral spectrum of `B ^ r * A * B ^ s + B ^ s * A * B ^ r` (`0 < r`, `0 < s`) is additive. -/
theorem map_add_of_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r))
    (A B : 𝒜₁) :
    Φ (A + B) = Φ A + Φ B := by
  have : Nontrivial X₁ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₁)
  have : Nontrivial X₂ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₂)
  apply Subtype.ext
  change (Φ (A + B) : X₂ →L[ℂ] X₂) = (Φ A : X₂ →L[ℂ] X₂) + (Φ B : X₂ →L[ℂ] X₂)
  refine eq_of_forall_apply_eq_of_apply_eq_one fun y g hgy ↦ ?_
  have hy : y ≠ 0 := by rintro rfl; simp at hgy
  have hg : g ≠ 0 := by rintro rfl; simp at hgy
  obtain ⟨x, f, _, _, hΦP⟩ :=
    exists_rankOneOp_map_eq_of_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres hy hg
  have hAB := apply_map_eq_of_pow_jordan_preserver_rankOneOp h𝒜₁ hr hs hpres hgy hΦP (A + B)
  have hA := apply_map_eq_of_pow_jordan_preserver_rankOneOp h𝒜₁ hr hs hpres hgy hΦP A
  have hB := apply_map_eq_of_pow_jordan_preserver_rankOneOp h𝒜₁ hr hs hpres hgy hΦP B
  simp only [add_apply, map_add]
  rw [hAB, hA, hB]
  change f x ^ (r + s - 1) * f (((A : X₁ →L[ℂ] X₁) + (B : X₁ →L[ℂ] X₁)) x) = _
  simp only [add_apply, map_add, mul_add]

/-- Any map `Φ : 𝒜₁ → 𝒜₂` between standard operator algebras on complex normed spaces of dimension
at least `3` whose range contains all operators of rank at most `3` and which preserves the
peripheral spectrum of `B ^ r * A * B ^ s + B ^ s * A * B ^ r` (`0 < r`, `0 < s`) is `ℂ`-linear
with respect to scalar multiplication. -/
theorem map_smul_of_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r))
    (c : ℂ) (A : 𝒜₁) :
    Φ (c • A) = c • Φ A := by
  have : Nontrivial X₁ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₁)
  have : Nontrivial X₂ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₂)
  apply Subtype.ext
  change (Φ (c • A) : X₂ →L[ℂ] X₂) = c • (Φ A : X₂ →L[ℂ] X₂)
  refine eq_of_forall_apply_eq_of_apply_eq_one fun y g hgy ↦ ?_
  have hy : y ≠ 0 := by rintro rfl; simp at hgy
  have hg : g ≠ 0 := by rintro rfl; simp at hgy
  obtain ⟨x, f, _, _, hΦP⟩ :=
    exists_rankOneOp_map_eq_of_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres hy hg
  have hcA := apply_map_eq_of_pow_jordan_preserver_rankOneOp h𝒜₁ hr hs hpres hgy hΦP (c • A)
  have hA := apply_map_eq_of_pow_jordan_preserver_rankOneOp h𝒜₁ hr hs hpres hgy hΦP A
  simp only [smul_apply, map_smul, smul_eq_mul]
  rw [hcA, hA]
  change f x ^ (r + s - 1) * f ((c • (A : X₁ →L[ℂ] X₁)) x) = _
  simp only [smul_apply, map_smul, smul_eq_mul]
  ring

/-- A positive-exponent generalized Jordan peripheral-spectrum preserver `Φ : 𝒜₁ → 𝒜₂` bundled as
a `ℂ`-linear map `𝒜₁ →ₗ[ℂ] 𝒜₂`. -/
noncomputable def linearMapOfPowJordanPreserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r)) :
    𝒜₁ →ₗ[ℂ] 𝒜₂ where
  toFun := Φ
  map_add' A B := by
    exact map_add_of_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres A B
  map_smul' c A := by
    exact map_smul_of_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres c A

/-- Definitional unfolding of the underlying function of `linearMapOfPowJordanPreserver`. -/
theorem linearMapOfPowJordanPreserver_def {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r)) :
    ⇑(linearMapOfPowJordanPreserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres) = Φ :=
  rfl

/-- Evaluation of `linearMapOfPowJordanPreserver` at `A` equals `Φ A`. -/
@[simp, grind =]
theorem linearMapOfPowJordanPreserver_apply {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r))
    (A : 𝒜₁) :
    linearMapOfPowJordanPreserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres A = Φ A :=
  rfl

/-! ### Rank-one linear preservers between standard operator algebras -/

private theorem linear_eq_smul_of_ker_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {φ₁ φ₂ : V →ₗ[ℂ] ℂ} (hker : ∀ v : V, φ₂ v = 0 → φ₁ v = 0)
    {v₀ : V} (hv₀ : φ₂ v₀ ≠ 0) (v : V) :
    φ₁ v = (φ₁ v₀ / φ₂ v₀) * φ₂ v := by
  have hmem : φ₂ (φ₂ v₀ • v - φ₂ v • v₀) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have h0 := hker _ hmem
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
  calc
    φ₁ v = (φ₂ v₀)⁻¹ * (φ₂ v₀ * φ₁ v) := by rw [inv_mul_cancel_left₀ hv₀]
    _ = (φ₂ v₀)⁻¹ * (φ₂ v * φ₁ v₀) := by rw [h0]
    _ = (φ₁ v₀ / φ₂ v₀) * φ₂ v := by ring

private theorem exists_apply_eq_zero_and_ne_zero_of_linearIndependent {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {g₁ g₂ : StrongDual ℂ X}
    (hg : LinearIndependent ℂ ![g₁, g₂]) :
    ∃ z : X, g₁ z = 0 ∧ g₂ z ≠ 0 := by
  by_contra! hall
  have hg₁_ne : g₁ ≠ 0 := hg.ne_zero 0
  have hex : ∃ u : X, g₁ u ≠ 0 := by
    by_contra! hzero
    exact hg₁_ne (ContinuousLinearMap.ext hzero)
  obtain ⟨u, hu⟩ := hex
  have hrel : g₂ = (g₂ u / g₁ u) • g₁ := by
    ext z
    exact linear_eq_smul_of_ker_le (φ₁ := g₂.toLinearMap) (φ₂ := g₁.toLinearMap) hall hu z
  have h0 := (LinearIndependent.pair_iff.mp hg) (g₂ u / g₁ u) (-1)
    (by rw [← hrel, neg_one_smul, add_neg_cancel])
  exact neg_ne_zero.mpr one_ne_zero h0.2

/-- If the sum of two rank-one operators `rankOneOp y₁ g₁ + rankOneOp y₂ g₂` has rank at most `1`,
then either `![y₁, y₂]` is linearly dependent or `![g₁, g₂]` is linearly dependent. -/
theorem not_linearIndependent_or_not_linearIndependent_of_rank_add_le_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {y₁ y₂ : X} {g₁ g₂ : StrongDual ℂ X}
    (hr : LinearMap.rank
      ((rankOneOp y₁ g₁ + rankOneOp y₂ g₂ : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 1) :
    ¬ LinearIndependent ℂ ![y₁, y₂] ∨ ¬ LinearIndependent ℂ ![g₁, g₂] := by
  by_contra! hli
  obtain ⟨hy, hg⟩ := hli
  obtain ⟨w, h, hsum⟩ := exists_eq_rankOneOp_of_rank_le_one hr
  obtain ⟨z₂, hz₂_1, hz₂_2⟩ := exists_apply_eq_zero_and_ne_zero_of_linearIndependent hg
  have hg_swap : LinearIndependent ℂ ![g₂, g₁] := by
    rw [LinearIndependent.pair_symm_iff]
    exact hg
  obtain ⟨z₁, hz₁_2, hz₁_1⟩ := exists_apply_eq_zero_and_ne_zero_of_linearIndependent hg_swap
  have heval₁ : g₁ z₁ • y₁ = h z₁ • w := by
    have := DFunLike.congr_fun hsum z₁
    simpa [hz₁_2] using this
  have heval₂ : g₂ z₂ • y₂ = h z₂ • w := by
    have := DFunLike.congr_fun hsum z₂
    simpa [hz₂_1] using this
  have hy₁_eq : y₁ = (h z₁ / g₁ z₁) • w := by
    calc
      y₁ = (g₁ z₁)⁻¹ • (g₁ z₁ • y₁) := by rw [inv_smul_smul₀ hz₁_1]
      _ = (g₁ z₁)⁻¹ • (h z₁ • w) := by rw [heval₁]
      _ = (h z₁ / g₁ z₁) • w := by rw [smul_smul, div_eq_inv_mul]
  have hy₂_eq : y₂ = (h z₂ / g₂ z₂) • w := by
    calc
      y₂ = (g₂ z₂)⁻¹ • (g₂ z₂ • y₂) := by rw [inv_smul_smul₀ hz₂_2]
      _ = (g₂ z₂)⁻¹ • (h z₂ • w) := by rw [heval₂]
      _ = (h z₂ / g₂ z₂) • w := by rw [smul_smul, div_eq_inv_mul]
  have hc₁_ne : h z₁ / g₁ z₁ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hy₁_eq
    exact hy.ne_zero 0 hy₁_eq
  have hw_eq : w = (h z₁ / g₁ z₁)⁻¹ • y₁ := by
    rw [hy₁_eq, inv_smul_smul₀ hc₁_ne]
  have hy₂_col : ((h z₂ / g₂ z₂) * (h z₁ / g₁ z₁)⁻¹) • y₁ = y₂ := by
    rw [← smul_smul, ← hw_eq, ← hy₂_eq]
  exact (LinearIndependent.pair_iff' (hy.ne_zero 0)).mp hy _ hy₂_col

private theorem rank_le_one_linearMap_dichotomy {V X : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (φ : V →ₗ[ℂ] (X →L[ℂ] X))
    (hφ : ∀ v : V, LinearMap.rank ((φ v : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 1) :
    (∃ y₀ : X, ∀ v : V, ∃ g : StrongDual ℂ X, φ v = rankOneOp y₀ g) ∨
      (∃ g₀ : StrongDual ℂ X, ∀ v : V, ∃ y : X, φ v = rankOneOp y g₀) := by
  by_cases hall0 : ∀ v : V, φ v = 0
  · exact Or.inl ⟨0, fun v ↦ ⟨0, by simp [hall0 v]⟩⟩
  · push Not at hall0
    obtain ⟨v₁, hv₁⟩ := hall0
    obtain ⟨y₁, g₁, hφv₁⟩ := exists_eq_rankOneOp_of_rank_le_one (hφ v₁)
    have hy₁ : y₁ ≠ 0 := by rintro rfl; simp only [rankOneOp_zero_left] at hφv₁; exact hv₁ hφv₁
    have hg₁ : g₁ ≠ 0 := by rintro rfl; simp only [rankOneOp_zero_right] at hφv₁; exact hv₁ hφv₁
    by_cases htype1 : ∀ v : V, ∃ g : StrongDual ℂ X, φ v = rankOneOp y₁ g
    · exact Or.inl ⟨y₁, htype1⟩
    · push Not at htype1
      obtain ⟨v₂, hv₂⟩ := htype1
      have hφv₂_ne : φ v₂ ≠ 0 := fun h0 ↦ hv₂ 0 (by simp [h0])
      obtain ⟨y₂, g₂, hφv₂⟩ := exists_eq_rankOneOp_of_rank_le_one (hφ v₂)
      have hy₂ : y₂ ≠ 0 := by
        rintro rfl; simp only [rankOneOp_zero_left] at hφv₂; exact hφv₂_ne hφv₂
      have hg₂ : g₂ ≠ 0 := by
        rintro rfl; simp only [rankOneOp_zero_right] at hφv₂; exact hφv₂_ne hφv₂
      have hli_y12 : LinearIndependent ℂ ![y₁, y₂] := by
        rw [LinearIndependent.pair_iff' hy₁]
        intro c hc
        apply hv₂ (c • g₂)
        rw [hφv₂, ← hc, rankOneOp_smul_left, rankOneOp_smul_right]
      have hsum12 : LinearMap.rank
          ((rankOneOp y₁ g₁ + rankOneOp y₂ g₂ : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 1 := by
        rw [← hφv₁, ← hφv₂, ← map_add]
        exact hφ (v₁ + v₂)
      have hdep_g12 : ¬ LinearIndependent ℂ ![g₁, g₂] :=
        (not_linearIndependent_or_not_linearIndependent_of_rank_add_le_one hsum12).resolve_left
          (fun hn ↦ hn hli_y12)
      have hcol_g12 : ∃ c : ℂ, c • g₁ = g₂ := by
        by_contra! hnc
        exact hdep_g12 ((LinearIndependent.pair_iff' hg₁).mpr hnc)
      obtain ⟨c₂, hc₂⟩ := hcol_g12
      have hc₂_ne : c₂ ≠ 0 := by
        rintro rfl
        have hg20 : g₂ = 0 := by ext z; simp [← hc₂]
        exact hg₂ hg20
      let y₂' : X := c₂ • y₂
      have hφv₂' : φ v₂ = rankOneOp y₂' g₁ := by
        rw [hφv₂, ← hc₂, rankOneOp_smul_right, ← rankOneOp_smul_left]
      have hli_y12' : LinearIndependent ℂ ![y₁, y₂'] := by
        rw [LinearIndependent.pair_iff' hy₁]
        intro a ha
        have hcol : (c₂⁻¹ * a) • y₁ = y₂ := by
          calc
            (c₂⁻¹ * a) • y₁ = c₂⁻¹ • (a • y₁) := mul_smul _ _ _
            _ = c₂⁻¹ • (c₂ • y₂) := by rw [ha]
            _ = y₂ := inv_smul_smul₀ hc₂_ne y₂
        exact (LinearIndependent.pair_iff' hy₁).mp hli_y12 _ hcol
      refine Or.inr ⟨g₁, fun v ↦ ?_⟩
      by_cases hφv0 : φ v = 0
      · exact ⟨0, by simp [hφv0]⟩
      · obtain ⟨y, g, hφv⟩ := exists_eq_rankOneOp_of_rank_le_one (hφ v)
        have hy : y ≠ 0 := by
          rintro rfl; simp only [rankOneOp_zero_left] at hφv; exact hφv0 hφv
        have hdep_g : ¬ LinearIndependent ℂ ![g₁, g] := by
          intro hli_g
          have hsum1 : LinearMap.rank
              ((rankOneOp y₁ g₁ + rankOneOp y g : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 1 := by
            rw [← hφv₁, ← hφv, ← map_add]; exact hφ (v₁ + v)
          have hsum2 : LinearMap.rank
              ((rankOneOp y₂' g₁ + rankOneOp y g : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤ 1 := by
            rw [← hφv₂', ← hφv, ← map_add]; exact hφ (v₂ + v)
          have hdep1 : ¬ LinearIndependent ℂ ![y₁, y] :=
            (not_linearIndependent_or_not_linearIndependent_of_rank_add_le_one hsum1).resolve_right
              (fun hn ↦ hn hli_g)
          have hdep2 : ¬ LinearIndependent ℂ ![y₂', y] :=
            (not_linearIndependent_or_not_linearIndependent_of_rank_add_le_one hsum2).resolve_right
              (fun hn ↦ hn hli_g)
          have hc1 : ∃ a₁ : ℂ, a₁ • y₁ = y := by
            by_contra! hnc; exact hdep1 ((LinearIndependent.pair_iff' hy₁).mpr hnc)
          have hc2 : ∃ a₂ : ℂ, a₂ • y₂' = y := by
            have hy₂' : y₂' ≠ 0 := hli_y12'.ne_zero 1
            by_contra! hnc; exact hdep2 ((LinearIndependent.pair_iff' hy₂').mpr hnc)
          obtain ⟨a₁, ha₁⟩ := hc1
          obtain ⟨a₂, ha₂⟩ := hc2
          have h0 := (LinearIndependent.pair_iff.mp hli_y12') a₁ (-a₂)
            (by rw [ha₁, neg_smul, ha₂, add_neg_cancel])
          rw [h0.1, zero_smul] at ha₁
          exact hy ha₁.symm
        have hcol_g : ∃ d : ℂ, d • g₁ = g := by
          by_contra! hnc
          exact hdep_g ((LinearIndependent.pair_iff' hg₁).mpr hnc)
        obtain ⟨d, hd⟩ := hcol_g
        exact ⟨d • y, by rw [hφv, ← hd, rankOneOp_smul_right, rankOneOp_smul_left]⟩

private theorem not_linearIndependent_fin3_of_mem_span_pair {W : Type*} [AddCommGroup W]
    [Module ℂ W] (u₁ u₂ : W) {v : Fin 3 → W}
    (hv : ∀ i : Fin 3, v i ∈ Submodule.span ℂ ({u₁, u₂} : Set W)) :
    ¬ LinearIndependent ℂ v := by
  intro hli
  have hrange : Set.range ![u₁, u₂] = ({u₁, u₂} : Set W) := by
    ext w
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  let S : Submodule ℂ W := Submodule.span ℂ (Set.range ![u₁, u₂])
  have : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range ![u₁, u₂])
  have hle : Module.finrank ℂ S ≤ 2 := by
    simpa [S, Set.finrank] using finrank_range_le_card (R := ℂ) ![u₁, u₂]
  let vS : Fin 3 → S := fun i ↦ ⟨v i, by dsimp only [S]; rw [hrange]; exact hv i⟩
  have hliS : LinearIndependent ℂ vS :=
    LinearIndependent.of_comp S.subtype hli
  have hge : 3 ≤ Module.finrank ℂ S := hliS.fintype_card_le_finrank
  omega

private theorem exists_strongDual_apply_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {y : X} (hy : y ≠ 0) :
    ∃ h : StrongDual ℂ X, h y = 1 := by
  have hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ y) := linearIndependent_unique_iff.mpr hy
  obtain ⟨h, hh⟩ := exists_strongDual_apply_eq_of_linearIndependent hli ![1]
  exact ⟨h, hh 0⟩

private theorem exists_apply_eq_one_of_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {g : StrongDual ℂ X} (hg : g ≠ 0) :
    ∃ z : X, g z = 1 := by
  have hex : ∃ w : X, g w ≠ 0 := by
    by_contra! hall
    exact hg (ContinuousLinearMap.ext hall)
  obtain ⟨w, hw⟩ := hex
  exact ⟨(g w)⁻¹ • w, by simp [hw]⟩

private theorem rankOneOp_collinear_left_of_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {y₁ y₂ : X} {g₁ g₂ : StrongDual ℂ X}
    (heq : rankOneOp y₁ g₁ = rankOneOp y₂ g₂) (hne : rankOneOp y₁ g₁ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ y₂ = c • y₁ := by
  have hy₁ : y₁ ≠ 0 := by rintro rfl; simp at hne
  have hg₂ : g₂ ≠ 0 := by
    rintro rfl; rw [rankOneOp_zero_right] at heq; exact hne heq
  obtain ⟨z, hz⟩ := exists_apply_eq_one_of_ne_zero hg₂
  have heval : g₁ z • y₁ = y₂ := by
    have h1 := DFunLike.congr_fun heq z
    simpa [hz] using h1
  have hc : g₁ z ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at heval
    subst heval
    rw [rankOneOp_zero_left] at heq
    exact hne heq
  exact ⟨g₁ z, hc, heval.symm⟩

private theorem rankOneOp_collinear_right_of_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {y₁ y₂ : X} {g₁ g₂ : StrongDual ℂ X}
    (heq : rankOneOp y₁ g₁ = rankOneOp y₂ g₂) (hne : rankOneOp y₁ g₁ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ g₂ = c • g₁ := by
  have hy₂ : y₂ ≠ 0 := by
    rintro rfl; rw [rankOneOp_zero_left] at heq; exact hne heq
  have hg₁ : g₁ ≠ 0 := by rintro rfl; simp at hne
  obtain ⟨h, hh⟩ := exists_strongDual_apply_eq_one hy₂
  have heval : g₂ = h y₁ • g₁ := by
    ext z
    have h1 := congrArg h (DFunLike.congr_fun heq z)
    simpa [hh, mul_comm] using h1.symm
  have hc : h y₁ ≠ 0 := by
    intro h0
    rw [h0] at heval
    have hg20 : g₂ = 0 := by ext z; simp [heval]
    subst hg20
    rw [rankOneOp_zero_right] at heq
    exact hne heq
  exact ⟨h y₁, hc, heval⟩

private theorem bilinear_type_one_equiv {U V X₂ : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (M : U →ₗ[ℂ] V →ₗ[ℂ] (X₂ →L[ℂ] X₂))
    (hM_zero : ∀ (u : U) (v : V), M u v = 0 ↔ u = 0 ∨ v = 0)
    (hM_rank_le : ∀ (u : U) (v : V), LinearMap.rank ((M u v : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 1)
    (hM_pair : ∀ (u₁ u₂ : U) (v₁ v₂ : V),
      LinearIndependent ℂ ![u₁, u₂] → LinearIndependent ℂ ![v₁, v₂] →
        ¬ LinearMap.rank ((M u₁ v₁ + M u₂ v₂ : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 1)
    (hM_surj : ∀ (y : X₂) (g : StrongDual ℂ X₂), y ≠ 0 → g ≠ 0 →
      ∃ (u : U) (v : V), M u v = rankOneOp y g)
    {e : Fin 3 → U} (he : LinearIndependent ℂ e)
    {f : Fin 3 → V} (hf : LinearIndependent ℂ f)
    (hex_type1 : ∃ u₁ : U, u₁ ≠ 0 ∧
      ∃ y₁ : X₂, ∀ v : V, ∃ g : StrongDual ℂ X₂, M u₁ v = rankOneOp y₁ g) :
    ∃ (T : U ≃ₗ[ℂ] X₂) (S : V ≃ₗ[ℂ] StrongDual ℂ X₂),
      ∀ (u : U) (v : V), M u v = rankOneOp (T u) (S v) := by
  have hM_inj_right : ∀ {u : U}, u ≠ 0 → Function.Injective (M u) := by
    intro u hu v₁ v₂ hv
    have h0 : M u (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    exact sub_eq_zero.mp ((hM_zero u (v₁ - v₂)).mp h0 |>.resolve_left hu)
  have hM_inj_left : ∀ {v : V}, v ≠ 0 → Function.Injective (M.flip v) := by
    intro v hv u₁ u₂ hu
    have h0 : M (u₁ - u₂) v = 0 := by rw [map_sub, LinearMap.sub_apply]; exact sub_eq_zero.mpr hu
    exact sub_eq_zero.mp ((hM_zero (u₁ - u₂) v).mp h0 |>.resolve_right hv)
  have hall_u_type1 : ∀ u : U,
      ∃ y : X₂, ∀ v : V, ∃ g : StrongDual ℂ X₂, M u v = rankOneOp y g := by
    obtain ⟨u₁, hu₁, y₁, hy₁_all⟩ := hex_type1
    have hy₁_ne : y₁ ≠ 0 := by
      obtain ⟨g, hg⟩ := hy₁_all (f 0)
      intro hy0
      rw [hy0, rankOneOp_zero_left] at hg
      exact ((hM_zero u₁ (f 0)).mp hg).elim hu₁ (hf.ne_zero 0)
    intro u
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨0, fun v ↦ ⟨0, by simp⟩⟩
    · by_cases hli_u : LinearIndependent ℂ ![u₁, u]
      · rcases rank_le_one_linearMap_dichotomy (M u) (hM_rank_le u) with h1 | ⟨g₂, hg₂_all⟩
        · exact h1
        · exfalso
          have hg₂_ne : g₂ ≠ 0 := by
            obtain ⟨y, hy⟩ := hg₂_all (f 0)
            intro hg0
            rw [hg0, rankOneOp_zero_right] at hy
            exact ((hM_zero u (f 0)).mp hy).elim hu0 (hf.ne_zero 0)
          have hu12_ne : u₁ + u ≠ 0 := fun h0 ↦
            one_ne_zero (LinearIndependent.pair_iff.mp hli_u 1 1 (by simpa [one_smul] using h0)).1
          rcases rank_le_one_linearMap_dichotomy (M (u₁ + u)) (hM_rank_le (u₁ + u)) with
            ⟨y₃, hy₃_all⟩ | ⟨g₃, hg₃_all⟩
          · obtain ⟨z₀, hz₀⟩ := exists_apply_eq_one_of_ne_zero hg₂_ne
            let ev : (X₂ →L[ℂ] X₂) →ₗ[ℂ] X₂ := ContinuousLinearMap.apply ℂ X₂ z₀
            let η : V →ₗ[ℂ] X₂ := ev.comp (M u)
            have hη_mem : ∀ v : V, η v ∈ Submodule.span ℂ ({y₁, y₃} : Set X₂) := by
              intro v
              obtain ⟨ga, hga⟩ := hy₁_all v
              obtain ⟨gb, hgb⟩ := hy₃_all v
              have hdiff : M u v = rankOneOp y₃ gb - rankOneOp y₁ ga := by
                have hadd : M (u₁ + u) v = M u₁ v + M u v := by simp
                rw [hgb, hga] at hadd
                exact eq_sub_of_add_eq' hadd.symm
              change (M u v) z₀ ∈ Submodule.span ℂ ({y₁, y₃} : Set X₂)
              rw [hdiff]
              change gb z₀ • y₃ - ga z₀ • y₁ ∈ Submodule.span ℂ ({y₁, y₃} : Set X₂)
              exact Submodule.sub_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            have hη_inj : Function.Injective η := by
              intro v₁ v₂ hv
              apply hM_inj_right hu0
              obtain ⟨ya, hya⟩ := hg₂_all (v₁ - v₂)
              have heval : ya = 0 := by
                have h0 : (M u (v₁ - v₂)) z₀ = 0 := by
                  change η (v₁ - v₂) = 0; rw [map_sub, hv, sub_self]
                rw [hya, rankOneOp_apply, hz₀, one_smul] at h0
                exact h0
              have hzero : M u (v₁ - v₂) = 0 := by rw [hya, heval, rankOneOp_zero_left]
              exact sub_eq_zero.mp (by rw [← map_sub]; exact hzero)
            exact not_linearIndependent_fin3_of_mem_span_pair y₁ y₃ (fun i ↦ hη_mem (f i))
              (hf.map' η (LinearMap.ker_eq_bot.mpr hη_inj))
          · obtain ⟨h₀, hh₀⟩ := exists_strongDual_apply_eq_one hy₁_ne
            let evD : (X₂ →L[ℂ] X₂) →ₗ[ℂ] StrongDual ℂ X₂ :=
              { toFun := fun A ↦ h₀.comp A
                map_add' := fun A B ↦ by ext z; simp
                map_smul' := fun c A ↦ by ext z; simp }
            let γ : V →ₗ[ℂ] StrongDual ℂ X₂ := evD.comp (M u₁)
            have hγ_mem : ∀ v : V, γ v ∈ Submodule.span ℂ ({g₂, g₃} : Set (StrongDual ℂ X₂)) := by
              intro v
              obtain ⟨ya, hya⟩ := hg₂_all v
              obtain ⟨yb, hyb⟩ := hg₃_all v
              have hdiff : M u₁ v = rankOneOp yb g₃ - rankOneOp ya g₂ := by
                have hadd : M (u₁ + u) v = M u₁ v + M u v := by simp
                rw [hyb, hya] at hadd
                exact eq_sub_of_add_eq hadd.symm
              have hγv : γ v = h₀ yb • g₃ - h₀ ya • g₂ := by
                ext z
                change h₀ ((M u₁ v) z) = _
                rw [hdiff]
                simp [mul_comm]
              rw [hγv]
              exact Submodule.sub_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            have hγ_inj : Function.Injective γ := by
              intro v₁ v₂ hv
              apply hM_inj_right hu₁
              obtain ⟨ga, hga⟩ := hy₁_all (v₁ - v₂)
              have heval : ga = 0 := by
                ext z
                have h0 : (γ (v₁ - v₂)) z = 0 := by rw [map_sub, hv, sub_self]; rfl
                change h₀ ((M u₁ (v₁ - v₂)) z) = 0 at h0
                rw [hga, rankOneOp_apply, map_smul, hh₀, smul_eq_mul, mul_one] at h0
                exact h0
              have hzero : M u₁ (v₁ - v₂) = 0 := by rw [hga, heval, rankOneOp_zero_right]
              exact sub_eq_zero.mp (by rw [← map_sub]; exact hzero)
            exact not_linearIndependent_fin3_of_mem_span_pair g₂ g₃ (fun i ↦ hγ_mem (f i))
              (hf.map' γ (LinearMap.ker_eq_bot.mpr hγ_inj))
      · have hcol : ∃ c : ℂ, c • u₁ = u := by
          by_contra! hnc
          exact hli_u ((LinearIndependent.pair_iff' hu₁).mpr hnc)
        obtain ⟨c, rfl⟩ := hcol
        refine ⟨y₁, fun v ↦ ?_⟩
        obtain ⟨g, hg⟩ := hy₁_all v
        exact ⟨c • g, by simp [hg]⟩
  let u₀ : U := e 0
  let v₀ : V := f 0
  have hu₀ : u₀ ≠ 0 := he.ne_zero 0
  have hv₀ : v₀ ≠ 0 := hf.ne_zero 0
  have hM00_ne : M u₀ v₀ ≠ 0 := fun h0 ↦ ((hM_zero u₀ v₀).mp h0).elim hu₀ hv₀
  obtain ⟨y₀, hy₀_slice⟩ := hall_u_type1 u₀
  obtain ⟨g₀, hM00⟩ := hy₀_slice v₀
  have hy₀ : y₀ ≠ 0 := by
    rintro rfl; simp only [rankOneOp_zero_left] at hM00; exact hM00_ne hM00
  have hg₀ : g₀ ≠ 0 := by
    rintro rfl; simp only [rankOneOp_zero_right] at hM00; exact hM00_ne hM00
  have hall_v_type2 : ∀ v : V, v ≠ 0 →
      ∃ g : StrongDual ℂ X₂, ∀ u : U, ∃ y : X₂, M u v = rankOneOp y g := by
    intro v hv
    rcases rank_le_one_linearMap_dichotomy (M.flip v) (fun u ↦ hM_rank_le u v) with
      ⟨w, hw_all⟩ | h2
    · exfalso
      obtain ⟨g_a, hga⟩ := hw_all (e 0)
      obtain ⟨g_b, hgb⟩ := hw_all (e 1)
      have hne_0 : M (e 0) (f 0) ≠ 0 := fun h0 ↦
        ((hM_zero (e 0) (f 0)).mp h0).elim (he.ne_zero 0) (hf.ne_zero 0)
      have hne_1 : M (e 1) (f 1) ≠ 0 := fun h0 ↦
        ((hM_zero (e 1) (f 1)).mp h0).elim (he.ne_zero 1) (hf.ne_zero 1)
      have hne_v0 : M (e 0) v ≠ 0 := fun h0 ↦
        ((hM_zero (e 0) v).mp h0).elim (he.ne_zero 0) hv
      have hne_v1 : M (e 1) v ≠ 0 := fun h0 ↦
        ((hM_zero (e 1) v).mp h0).elim (he.ne_zero 1) hv
      obtain ⟨ye0, hye0_all⟩ := hall_u_type1 (e 0)
      obtain ⟨ye1, hye1_all⟩ := hall_u_type1 (e 1)
      obtain ⟨h_0v, hh_0v⟩ := hye0_all v
      obtain ⟨h_1v, hh_1v⟩ := hye1_all v
      obtain ⟨c₀, _, hc₀⟩ := rankOneOp_collinear_left_of_eq (hga.symm.trans hh_0v)
        (hga ▸ hne_v0)
      obtain ⟨c₁, _, hc₁⟩ := rankOneOp_collinear_left_of_eq (hgb.symm.trans hh_1v)
        (hgb ▸ hne_v1)
      obtain ⟨k₀, hk₀⟩ := hye0_all (f 0)
      obtain ⟨k₁, hk₁⟩ := hye1_all (f 1)
      have hsum_eq : M (e 0) (f 0) + M (e 1) (f 1) = rankOneOp w (c₀ • k₀ + c₁ • k₁) := by
        rw [hk₀, hk₁, hc₀, hc₁, rankOneOp_smul_left, rankOneOp_smul_left,
          ← rankOneOp_smul_right, ← rankOneOp_smul_right, ← rankOneOp_add_right]
      have hli_e01 : LinearIndependent ℂ ![e 0, e 1] := by
        have hcomp := he.comp ![0, 1] (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all only [Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            one_ne_zero, zero_ne_one])
        convert hcomp using 1; ext i; fin_cases i <;> rfl
      have hli_f01 : LinearIndependent ℂ ![f 0, f 1] := by
        have hcomp := hf.comp ![0, 1] (fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all only [Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            one_ne_zero, zero_ne_one])
        convert hcomp using 1; ext i; fin_cases i <;> rfl
      exact hM_pair (e 0) (e 1) (f 0) (f 1) hli_e01 hli_f01
        (hsum_eq ▸ rank_rankOneOp_le_one w (c₀ • k₀ + c₁ • k₁))
    · exact h2
  obtain ⟨g₀', hg₀'_all⟩ := hall_v_type2 v₀ hv₀
  obtain ⟨y_init, hy_init⟩ := hg₀'_all u₀
  obtain ⟨c_init, hc_init_ne, hc_init⟩ :=
    rankOneOp_collinear_right_of_eq (hM00.symm.trans hy_init) (hM00 ▸ hM00_ne)
  have hv₀_slice : ∀ u : U, ∃ y : X₂, M u v₀ = rankOneOp y g₀ := by
    intro u
    obtain ⟨y, hy⟩ := hg₀'_all u
    exact ⟨c_init • y, by rw [hy, hc_init, rankOneOp_smul_right, rankOneOp_smul_left]⟩
  obtain ⟨z₀, hz₀⟩ := exists_apply_eq_one_of_ne_zero hg₀
  obtain ⟨h₀, hh₀⟩ := exists_strongDual_apply_eq_one hy₀
  let T_lin : U →ₗ[ℂ] X₂ :=
    ((ContinuousLinearMap.apply ℂ X₂ z₀ : (X₂ →L[ℂ] X₂) →L[ℂ] X₂) :
      (X₂ →L[ℂ] X₂) →ₗ[ℂ] X₂).comp (M.flip v₀)
  let evD₀ : (X₂ →L[ℂ] X₂) →ₗ[ℂ] StrongDual ℂ X₂ :=
    { toFun := fun A ↦ h₀.comp A
      map_add' := fun A B ↦ by ext z; simp
      map_smul' := fun c A ↦ by ext z; simp }
  let S_lin : V →ₗ[ℂ] StrongDual ℂ X₂ := evD₀.comp (M u₀)
  have hMu_v0 : ∀ u : U, M u v₀ = rankOneOp (T_lin u) g₀ := by
    intro u
    obtain ⟨y, hy⟩ := hv₀_slice u
    have hTu : T_lin u = y := by
      change (M u v₀) z₀ = y
      rw [hy, rankOneOp_apply, hz₀, one_smul]
    rw [hTu, hy]
  have hMu0_v : ∀ v : V, M u₀ v = rankOneOp y₀ (S_lin v) := by
    intro v
    obtain ⟨g, hg⟩ := hy₀_slice v
    have hSv : S_lin v = g := by
      ext z
      change h₀ ((M u₀ v) z) = g z
      rw [hg, rankOneOp_apply, map_smul, hh₀, smul_eq_mul, mul_one]
    rw [hSv, hg]
  have hTu0 : T_lin u₀ = y₀ := by
    change (M u₀ v₀) z₀ = y₀
    rw [hM00, rankOneOp_apply, hz₀, one_smul]
  have hSv0 : S_lin v₀ = g₀ := by
    ext z
    change h₀ ((M u₀ v₀) z) = g₀ z
    rw [hM00, rankOneOp_apply, map_smul, hh₀, smul_eq_mul, mul_one]
  have hT_inj : Function.Injective T_lin := by
    intro u₁ u₂ hu
    apply hM_inj_left hv₀
    change M u₁ v₀ = M u₂ v₀
    rw [hMu_v0, hMu_v0, hu]
  have hS_inj : Function.Injective S_lin := by
    intro v₁ v₂ hv
    apply hM_inj_right hu₀
    rw [hMu0_v, hMu0_v, hv]
  have hM_scalar : ∀ (u : U) (v : V), ∃ c : ℂ, M u v = c • rankOneOp (T_lin u) (S_lin v) := by
    intro u v
    by_cases huv : u = 0 ∨ v = 0
    · rcases huv with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
    · push Not at huv
      obtain ⟨hu, hv⟩ := huv
      obtain ⟨yu, hyu_all⟩ := hall_u_type1 u
      obtain ⟨ga, hga⟩ := hyu_all v₀
      have hne_uv0 : M u v₀ ≠ 0 := fun h0 ↦ ((hM_zero u v₀).mp h0).elim hu hv₀
      obtain ⟨cu, hcu_ne, hcu⟩ :=
        rankOneOp_collinear_left_of_eq ((hMu_v0 u).symm.trans hga) (hMu_v0 u ▸ hne_uv0)
      obtain ⟨gb, hgb⟩ := hyu_all v
      have hMuv_left : M u v = rankOneOp (T_lin u) (cu • gb) := by
        rw [hgb, hcu, rankOneOp_smul_left, rankOneOp_smul_right]
      obtain ⟨gv, hgv_all⟩ := hall_v_type2 v hv
      obtain ⟨ya, hya⟩ := hgv_all u₀
      have hne_u0v : M u₀ v ≠ 0 := fun h0 ↦ ((hM_zero u₀ v).mp h0).elim hu₀ hv
      obtain ⟨cv, _, hcv⟩ :=
        rankOneOp_collinear_right_of_eq ((hMu0_v v).symm.trans hya) (hMu0_v v ▸ hne_u0v)
      obtain ⟨yb, hyb⟩ := hgv_all u
      have hMuv_right : M u v = rankOneOp (cv • yb) (S_lin v) := by
        rw [hyb, hcv, rankOneOp_smul_right, rankOneOp_smul_left]
      have hSv_ne : S_lin v ≠ 0 := fun h0 ↦ hv (hS_inj (by simp [h0]))
      obtain ⟨z₁, hz₁⟩ := exists_apply_eq_one_of_ne_zero hSv_ne
      have heq_y : cv • yb = (cu * gb z₁) • T_lin u := by
        have h1 := DFunLike.congr_fun (hMuv_right.symm.trans hMuv_left) z₁
        simpa [hz₁, smul_smul] using h1
      exact ⟨cu * gb z₁, by rw [hMuv_right, heq_y, rankOneOp_smul_left]⟩
  have hM_eq : ∀ (u : U) (v : V), M u v = rankOneOp (T_lin u) (S_lin v) := by
    intro u v
    by_cases hv : v = 0
    · subst hv; simp
    · have hSv_ne : S_lin v ≠ 0 := fun h0 ↦ hv (hS_inj (by simp [h0]))
      obtain ⟨z₁, hz₁⟩ := exists_apply_eq_one_of_ne_zero hSv_ne
      by_cases hli_u : LinearIndependent ℂ ![u₀, u]
      · obtain ⟨c, hc⟩ := hM_scalar u v
        obtain ⟨d, hd⟩ := hM_scalar (u₀ + u) v
        have hsum : M (u₀ + u) v = M u₀ v + M u v := by simp
        rw [hd, hMu0_v v, hTu0.symm, hc, map_add, rankOneOp_add_left, smul_add,
          ← rankOneOp_smul_left, ← rankOneOp_smul_left, ← rankOneOp_smul_left,
          ← rankOneOp_add_left, ← rankOneOp_add_left] at hsum
        have heval : d • T_lin u₀ + d • T_lin u = T_lin u₀ + c • T_lin u := by
          have h1 := DFunLike.congr_fun hsum z₁
          simpa [hz₁] using h1
        have hrel : (d - 1) • T_lin u₀ + (d - c) • T_lin u = 0 := by
          simp only [sub_smul, one_smul]
          calc
            d • T_lin u₀ - T_lin u₀ + (d • T_lin u - c • T_lin u)
                = (d • T_lin u₀ + d • T_lin u) - (T_lin u₀ + c • T_lin u) := by abel
            _ = 0 := sub_eq_zero.mpr heval
        have hli_Tu : LinearIndependent ℂ ![T_lin u₀, T_lin u] := by
          have hcomp := hli_u.map' T_lin (LinearMap.ker_eq_bot.mpr hT_inj)
          convert hcomp using 1; ext i; fin_cases i <;> rfl
        have h0 := (LinearIndependent.pair_iff.mp hli_Tu) (d - 1) (d - c) hrel
        have hc1 : c = 1 := by linear_combination h0.1 - h0.2
        rw [hc, hc1, one_smul]
      · have hcol : ∃ a : ℂ, a • u₀ = u := by
          by_contra! hnc
          exact hli_u ((LinearIndependent.pair_iff' hu₀).mpr hnc)
        obtain ⟨a, rfl⟩ := hcol
        rw [map_smul, LinearMap.smul_apply, hMu0_v v, ← hTu0, map_smul, rankOneOp_smul_left]
  have hT_surj : Function.Surjective T_lin := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    · obtain ⟨u, v, huv⟩ := hM_surj y g₀ hy hg₀
      rw [hM_eq u v] at huv
      exact ⟨(S_lin v) z₀ • u, by
        rw [map_smul]
        have h1 := DFunLike.congr_fun huv z₀
        simpa [hz₀] using h1⟩
  have hS_surj : Function.Surjective S_lin := by
    intro g
    by_cases hg : g = 0
    · exact ⟨0, by simp [hg]⟩
    · obtain ⟨u, v, huv⟩ := hM_surj y₀ g hy₀ hg
      rw [hM_eq u v] at huv
      refine ⟨h₀ (T_lin u) • v, ?_⟩
      ext z
      rw [map_smul, smul_apply, smul_eq_mul]
      have h1 := congrArg h₀ (DFunLike.congr_fun huv z)
      simpa [hh₀, mul_comm] using h1
  exact ⟨LinearEquiv.ofBijective T_lin ⟨hT_inj, hT_surj⟩,
    LinearEquiv.ofBijective S_lin ⟨hS_inj, hS_surj⟩, hM_eq⟩

private theorem exists_fin3_linearIndependent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (hX : 3 ≤ Module.rank ℂ X) :
    ∃ (e : Fin 3 → X) (f : Fin 3 → StrongDual ℂ X),
      LinearIndependent ℂ e ∧ LinearIndependent ℂ f := by
  have h3 : ((3 : ℕ) : Cardinal) ≤ Module.rank ℂ X := by simpa using hX
  obtain ⟨e, he⟩ := Module.le_rank_iff.mp h3
  have hex_f : ∀ i : Fin 3,
      ∃ fi : StrongDual ℂ X, ∀ j : Fin 3, fi (e j) = if i = j then 1 else 0 :=
    fun i ↦ exists_strongDual_apply_eq_of_linearIndependent he (fun j ↦ if i = j then 1 else 0)
  choose f hf using hex_f
  have hf_li : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have heval : (∑ j : Fin 3, c j • f j) (e i) = 0 := by rw [hc]; rfl
    simpa [sum_apply, hf, eq_comm] using heval
  exact ⟨e, f, he, hf_li⟩

/-- Every injective `ℂ`-linear map `L : 𝒜₁ →ₗ[ℂ] 𝒜₂` between operator subalgebras (with `𝒜₁`
standard and `3 ≤ Module.rank ℂ X₁`) that preserves rank-one operators in both directions and has
every rank-one operator `rankOneOp y g` on `X₂` in `Set.range (Subtype.val ∘ L)` acts on rank-one
operators either as `x ⊗ f ↦ T x ⊗ S f` for linear equivalences `T : X₁ ≃ₗ[ℂ] X₂` and
`S : StrongDual ℂ X₁ ≃ₗ[ℂ] StrongDual ℂ X₂`, or as `x ⊗ f ↦ T f ⊗ S x` for linear equivalences
`T : StrongDual ℂ X₁ ≃ₗ[ℂ] X₂` and `S : X₁ ≃ₗ[ℂ] StrongDual ℂ X₂`. -/
theorem exists_linearEquiv_rankOneOp_of_linear_rank_one_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)}
    {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁)
    {L : 𝒜₁ →ₗ[ℂ] 𝒜₂} (hL_inj : Function.Injective L)
    (hrank : ∀ A : 𝒜₁,
      LinearMap.rank ((L A : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) = 1 ↔
        LinearMap.rank ((A : X₁ →L[ℂ] X₁) : X₁ →ₗ[ℂ] X₁) = 1)
    (hrange : ∀ (y : X₂) (g : StrongDual ℂ X₂),
      rankOneOp y g ∈ Set.range (Subtype.val ∘ L)) :
    (∃ (T : X₁ ≃ₗ[ℂ] X₂) (S : StrongDual ℂ X₁ ≃ₗ[ℂ] StrongDual ℂ X₂),
      ∀ (x : X₁) (f : StrongDual ℂ X₁),
        (L ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) =
          rankOneOp (T x) (S f)) ∨
    (∃ (T : StrongDual ℂ X₁ ≃ₗ[ℂ] X₂) (S : X₁ ≃ₗ[ℂ] StrongDual ℂ X₂),
      ∀ (x : X₁) (f : StrongDual ℂ X₁),
        (L ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) =
          rankOneOp (T f) (S x)) := by
  let M : X₁ →ₗ[ℂ] StrongDual ℂ X₁ →ₗ[ℂ] (X₂ →L[ℂ] X₂) :=
    { toFun := fun x ↦
        { toFun := fun f ↦ (L ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂)
          map_add' := fun f₁ f₂ ↦ by
            have h : (⟨rankOneOp x (f₁ + f₂), h𝒜₁.rankOneOp_mem x (f₁ + f₂)⟩ : 𝒜₁) =
                ⟨rankOneOp x f₁, h𝒜₁.rankOneOp_mem x f₁⟩ +
                  ⟨rankOneOp x f₂, h𝒜₁.rankOneOp_mem x f₂⟩ :=
              Subtype.ext (rankOneOp_add_right x f₁ f₂)
            rw [h, map_add, AddMemClass.coe_add]
          map_smul' := fun c f ↦ by
            have h : (⟨rankOneOp x (c • f), h𝒜₁.rankOneOp_mem x (c • f)⟩ : 𝒜₁) =
                c • ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ :=
              Subtype.ext (rankOneOp_smul_right x c f)
            rw [h, map_smul]; rfl }
      map_add' := fun x₁ x₂ ↦ by
        ext f z
        have h : (⟨rankOneOp (x₁ + x₂) f, h𝒜₁.rankOneOp_mem (x₁ + x₂) f⟩ : 𝒜₁) =
            ⟨rankOneOp x₁ f, h𝒜₁.rankOneOp_mem x₁ f⟩ +
              ⟨rankOneOp x₂ f, h𝒜₁.rankOneOp_mem x₂ f⟩ :=
          Subtype.ext (rankOneOp_add_left x₁ x₂ f)
        change ((L ⟨rankOneOp (x₁ + x₂) f, _⟩ : X₂ →L[ℂ] X₂)) z = _
        rw [h, map_add]; rfl
      map_smul' := fun c x ↦ by
        ext f z
        have h : (⟨rankOneOp (c • x) f, h𝒜₁.rankOneOp_mem (c • x) f⟩ : 𝒜₁) =
            c • ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ :=
          Subtype.ext (rankOneOp_smul_left c x f)
        change ((L ⟨rankOneOp (c • x) f, _⟩ : X₂ →L[ℂ] X₂)) z = _
        rw [h, map_smul]; rfl }
  have hM_val : ∀ (x : X₁) (f : StrongDual ℂ X₁),
      M x f = (L ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) := fun _ _ ↦ rfl
  have hM_zero : ∀ (x : X₁) (f : StrongDual ℂ X₁), M x f = 0 ↔ x = 0 ∨ f = 0 := by
    intro x f
    constructor
    · intro h0
      have hLA : L ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ = 0 := Subtype.ext h0
      have hA : (⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : 𝒜₁) = 0 :=
        hL_inj (hLA.trans (map_zero L).symm)
      exact rankOneOp_eq_zero_iff.mp (congrArg Subtype.val hA)
    · rintro (rfl | rfl)
      · have h0 : (⟨rankOneOp 0 f, h𝒜₁.rankOneOp_mem 0 f⟩ : 𝒜₁) = 0 :=
          Subtype.ext (rankOneOp_zero_left f)
        rw [hM_val, h0, map_zero]; rfl
      · have h0 : (⟨rankOneOp x 0, h𝒜₁.rankOneOp_mem x 0⟩ : 𝒜₁) = 0 :=
          Subtype.ext (rankOneOp_zero_right x)
        rw [hM_val, h0, map_zero]; rfl
  have hM_rank_le : ∀ (x : X₁) (f : StrongDual ℂ X₁),
      LinearMap.rank ((M x f : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 1 := by
    intro x f
    by_cases h0 : x = 0 ∨ f = 0
    · have hMx0 : M x f = 0 := (hM_zero x f).mpr h0
      simp [hMx0]
    · push Not at h0
      have hr1 : LinearMap.rank ((rankOneOp x f : X₁ →L[ℂ] X₁) : X₁ →ₗ[ℂ] X₁) = 1 :=
        rank_rankOneOp_eq_one_iff.mpr h0
      exact ((hrank ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩).mpr hr1).le
  have hM_pair : ∀ (x₁ x₂ : X₁) (f₁ f₂ : StrongDual ℂ X₁),
      LinearIndependent ℂ ![x₁, x₂] → LinearIndependent ℂ ![f₁, f₂] →
        ¬ LinearMap.rank ((M x₁ f₁ + M x₂ f₂ : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 1 := by
    intro x₁ x₂ f₁ f₂ hx hf hr_le
    let A : 𝒜₁ := ⟨rankOneOp x₁ f₁, h𝒜₁.rankOneOp_mem x₁ f₁⟩ +
      ⟨rankOneOp x₂ f₂, h𝒜₁.rankOneOp_mem x₂ f₂⟩
    have hLA_val : (L A : X₂ →L[ℂ] X₂) = M x₁ f₁ + M x₂ f₂ := by
      dsimp only [A]; rw [map_add, AddMemClass.coe_add, hM_val, hM_val]
    have hA_not_le1 : ¬ LinearMap.rank ((A : X₁ →L[ℂ] X₁) : X₁ →ₗ[ℂ] X₁) ≤ 1 := fun hle ↦
      (not_linearIndependent_or_not_linearIndependent_of_rank_add_le_one hle).elim
        (fun hnx ↦ hnx hx) (fun hnf ↦ hnf hf)
    by_cases hLA0 : (L A : X₂ →L[ℂ] X₂) = 0
    · have hA0 : A = 0 := hL_inj ((Subtype.ext hLA0).trans (map_zero L).symm)
      exact hA_not_le1 (by simp [hA0])
    · rw [← hLA_val] at hr_le
      obtain ⟨w, h, hwh⟩ := exists_eq_rankOneOp_of_rank_le_one hr_le
      have hLA_eq0 : rankOneOp w h = 0 → False := fun h0 ↦ hLA0 (hwh.trans h0)
      have hw : w ≠ 0 := fun hw0 ↦ hLA_eq0 (by simp [hw0])
      have hh : h ≠ 0 := fun hh0 ↦ hLA_eq0 (by simp [hh0])
      have hrLA1 : LinearMap.rank ((L A : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) = 1 := by
        rw [hwh]; exact rank_rankOneOp_eq_one_iff.mpr ⟨hw, hh⟩
      exact hA_not_le1 ((hrank A).mp hrLA1).le
  have hM_surj : ∀ (y : X₂) (g : StrongDual ℂ X₂), y ≠ 0 → g ≠ 0 →
      ∃ (x : X₁) (f : StrongDual ℂ X₁), M x f = rankOneOp y g := by
    intro y g hy hg
    obtain ⟨A, hA⟩ := hrange y g
    change (L A : X₂ →L[ℂ] X₂) = rankOneOp y g at hA
    have hr1 : LinearMap.rank ((A : X₁ →L[ℂ] X₁) : X₁ →ₗ[ℂ] X₁) = 1 :=
      (hrank A).mp (by rw [hA]; exact rank_rankOneOp_eq_one_iff.mpr ⟨hy, hg⟩)
    obtain ⟨x, f, _, _, hAx⟩ := exists_eq_rankOneOp_of_rank_eq_one hr1
    have hA_eq : A = ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ := Subtype.ext hAx
    exact ⟨x, f, by rw [hM_val, ← hA_eq]; exact hA⟩
  obtain ⟨e, f, he, hf⟩ := exists_fin3_linearIndependent hX₁
  by_cases hex1 : ∃ x₁ : X₁, x₁ ≠ 0 ∧
      ∃ y₁ : X₂, ∀ φ : StrongDual ℂ X₁, ∃ g : StrongDual ℂ X₂, M x₁ φ = rankOneOp y₁ g
  · exact Or.inl (bilinear_type_one_equiv M hM_zero hM_rank_le hM_pair hM_surj he hf hex1)
  · have hex2 : ∃ f₁ : StrongDual ℂ X₁, f₁ ≠ 0 ∧
        ∃ y₁ : X₂, ∀ x : X₁, ∃ g : StrongDual ℂ X₂, M.flip f₁ x = rankOneOp y₁ g := by
      by_contra! hno2
      have hnot_x0 : ¬ ∃ y₁ : X₂,
          ∀ φ : StrongDual ℂ X₁, ∃ g : StrongDual ℂ X₂, M (e 0) φ = rankOneOp y₁ g :=
        fun ⟨y₁, hy₁⟩ ↦ hex1 ⟨e 0, he.ne_zero 0, y₁, hy₁⟩
      have he0_t2 : ∃ g' : StrongDual ℂ X₂, ∀ φ : StrongDual ℂ X₁,
          ∃ y : X₂, M (e 0) φ = rankOneOp y g' :=
        (rank_le_one_linearMap_dichotomy (M (e 0)) (hM_rank_le (e 0))).resolve_left hnot_x0
      have hf0_t2 : ∃ g₀ : StrongDual ℂ X₂, ∀ x : X₁,
          ∃ y : X₂, M.flip (f 0) x = rankOneOp y g₀ :=
        (rank_le_one_linearMap_dichotomy (M.flip (f 0))
          (fun x ↦ hM_rank_le x (f 0))).resolve_left fun ⟨y₁, hy₁⟩ ↦ by
            obtain ⟨x, hx⟩ := hno2 (f 0) (hf.ne_zero 0) y₁
            obtain ⟨g, hg⟩ := hy₁ x
            exact hx g hg
      have hf1_t2 : ∃ g₁ : StrongDual ℂ X₂, ∀ x : X₁,
          ∃ y : X₂, M.flip (f 1) x = rankOneOp y g₁ :=
        (rank_le_one_linearMap_dichotomy (M.flip (f 1))
          (fun x ↦ hM_rank_le x (f 1))).resolve_left fun ⟨y₁, hy₁⟩ ↦ by
            obtain ⟨x, hx⟩ := hno2 (f 1) (hf.ne_zero 1) y₁
            obtain ⟨g, hg⟩ := hy₁ x
            exact hx g hg
      obtain ⟨g', hg'⟩ := he0_t2
      obtain ⟨g₀, hg₀⟩ := hf0_t2
      obtain ⟨g₁, hg₁⟩ := hf1_t2
      obtain ⟨ya, hya⟩ := hg' (f 0)
      obtain ⟨yb, hyb⟩ := hg₀ (e 0)
      obtain ⟨yc, hyc⟩ := hg' (f 1)
      obtain ⟨yd, hyd⟩ := hg₁ (e 0)
      obtain ⟨ye, hye⟩ := hg₁ (e 1)
      have hne00 : M (e 0) (f 0) ≠ 0 := fun h0 ↦
        ((hM_zero (e 0) (f 0)).mp h0).elim (he.ne_zero 0) (hf.ne_zero 0)
      have hne01 : M (e 0) (f 1) ≠ 0 := fun h0 ↦
        ((hM_zero (e 0) (f 1)).mp h0).elim (he.ne_zero 0) (hf.ne_zero 1)
      obtain ⟨c₀, _, hc₀⟩ :=
        rankOneOp_collinear_right_of_eq (hya.symm.trans hyb) (hya ▸ hne00)
      obtain ⟨c₁, _, hc₁⟩ :=
        rankOneOp_collinear_right_of_eq (hyc.symm.trans hyd) (hyc ▸ hne01)
      have hsum_eq : M (e 0) (f 0) + M (e 1) (f 1) = rankOneOp (c₀ • yb + c₁ • ye) g' := by
        change M.flip (f 0) (e 0) + M.flip (f 1) (e 1) = _
        rw [hyb, hye, hc₀, hc₁, rankOneOp_smul_right, rankOneOp_smul_right,
          ← rankOneOp_smul_left, ← rankOneOp_smul_left, ← rankOneOp_add_left]
      have hli_e01 : LinearIndependent ℂ ![e 0, e 1] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        have h0 := Fintype.linearIndependent_iff.mp he ![a, b, 0] (by
          rw [Fin.sum_univ_three]
          simpa using hab)
        exact ⟨h0 0, h0 1⟩
      have hli_f01 : LinearIndependent ℂ ![f 0, f 1] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        have h0 := Fintype.linearIndependent_iff.mp hf ![a, b, 0] (by
          rw [Fin.sum_univ_three]
          simp [hab])
        exact ⟨h0 0, h0 1⟩
      exact hM_pair (e 0) (e 1) (f 0) (f 1) hli_e01 hli_f01
        (hsum_eq ▸ rank_rankOneOp_le_one (c₀ • yb + c₁ • ye) g')
    let Mf : StrongDual ℂ X₁ →ₗ[ℂ] X₁ →ₗ[ℂ] (X₂ →L[ℂ] X₂) := M.flip
    have hMf_zero : ∀ f' x', Mf f' x' = 0 ↔ f' = 0 ∨ x' = 0 :=
      fun f' x' ↦ (hM_zero x' f').trans or_comm
    have hMf_rank : ∀ f' x', LinearMap.rank ((Mf f' x' : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 1 :=
      fun f' x' ↦ hM_rank_le x' f'
    have hMf_pair : ∀ f₁ f₂ x₁ x₂, LinearIndependent ℂ ![f₁, f₂] →
        LinearIndependent ℂ ![x₁, x₂] →
        ¬ LinearMap.rank ((Mf f₁ x₁ + Mf f₂ x₂ : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 1 :=
      fun f₁ f₂ x₁ x₂ hf' hx' ↦ hM_pair x₁ x₂ f₁ f₂ hx' hf'
    have hMf_surj : ∀ (y : X₂) (g : StrongDual ℂ X₂), y ≠ 0 → g ≠ 0 →
        ∃ (f' : StrongDual ℂ X₁) (x' : X₁), Mf f' x' = rankOneOp y g :=
      fun y g hy hg ↦ by obtain ⟨x', f', hxf⟩ := hM_surj y g hy hg; exact ⟨f', x', hxf⟩
    obtain ⟨T, S, hTS⟩ := bilinear_type_one_equiv Mf hMf_zero hMf_rank hMf_pair hMf_surj hf he hex2
    exact Or.inr ⟨T, S, fun x φ ↦ hTS φ x⟩

/-- Specialization of `exists_linearEquiv_rankOneOp_of_linear_rank_one_preserver` to maps
preserving the peripheral spectrum of `B ^ r * A * B ^ s + B ^ s * A * B ^ r` (`0 < r`, `0 < s`). -/
theorem exists_linearEquiv_rankOneOp_of_pow_jordan_preserver {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
    (hX₁ : 3 ≤ Module.rank ℂ X₁) (hX₂ : 3 ≤ Module.rank ℂ X₂)
    {𝒜₁ : NonUnitalSubalgebra ℂ (X₁ →L[ℂ] X₁)} {𝒜₂ : NonUnitalSubalgebra ℂ (X₂ →L[ℂ] X₂)}
    (h𝒜₁ : IsStandardOperatorAlgebra 𝒜₁) (h𝒜₂ : IsStandardOperatorAlgebra 𝒜₂)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {Φ : 𝒜₁ → 𝒜₂}
    (hrange : ∀ C : 𝒜₂, LinearMap.rank ((C : X₂ →L[ℂ] X₂) : X₂ →ₗ[ℂ] X₂) ≤ 3 → C ∈ Set.range Φ)
    (hpres : ∀ A B : 𝒜₁,
      peripheralSpectrum
          ((Φ B : X₂ →L[ℂ] X₂) ^ r * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ s +
            (Φ B : X₂ →L[ℂ] X₂) ^ s * (Φ A : X₂ →L[ℂ] X₂) * (Φ B : X₂ →L[ℂ] X₂) ^ r) =
        peripheralSpectrum
          ((B : X₁ →L[ℂ] X₁) ^ r * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ s +
            (B : X₁ →L[ℂ] X₁) ^ s * (A : X₁ →L[ℂ] X₁) * (B : X₁ →L[ℂ] X₁) ^ r)) :
    (∃ (T : X₁ ≃ₗ[ℂ] X₂) (S : StrongDual ℂ X₁ ≃ₗ[ℂ] StrongDual ℂ X₂),
      ∀ (x : X₁) (f : StrongDual ℂ X₁),
        (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) =
          rankOneOp (T x) (S f)) ∨
    (∃ (T : StrongDual ℂ X₁ ≃ₗ[ℂ] X₂) (S : X₁ ≃ₗ[ℂ] StrongDual ℂ X₂),
      ∀ (x : X₁) (f : StrongDual ℂ X₁),
        (Φ ⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩ : X₂ →L[ℂ] X₂) =
          rankOneOp (T f) (S x)) := by
  have : Nontrivial X₁ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₁)
  have : Nontrivial X₂ := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hX₂)
  obtain ⟨hΦ_inj, hΦ_zero⟩ :=
    injective_and_map_zero_of_pow_jordan_preserver h𝒜₁ h𝒜₂ (Or.inl hr.ne') hrange hpres
  let L := linearMapOfPowJordanPreserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres
  refine exists_linearEquiv_rankOneOp_of_linear_rank_one_preserver hX₁ h𝒜₁ (L := L) hΦ_inj
    (rank_map_eq_one_iff_of_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres) ?_
  intro y g
  by_cases hyg : y = 0 ∨ g = 0
  · refine ⟨0, ?_⟩
    change (Φ 0 : X₂ →L[ℂ] X₂) = rankOneOp y g
    rcases hyg with rfl | rfl <;> simp [hΦ_zero]
  · push Not at hyg
    obtain ⟨x, f, _, _, hxf⟩ :=
      exists_rankOneOp_map_eq_of_pow_jordan_preserver hX₁ hX₂ h𝒜₁ h𝒜₂ hr hs hrange hpres
        hyg.1 hyg.2
    exact ⟨⟨rankOneOp x f, h𝒜₁.rankOneOp_mem x f⟩, hxf⟩


end Papers.arxiv_1402_0946
