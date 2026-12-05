module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Zilong He, Lihua You, "New
   result and some open problems on the primitive degree of nonnegative tensors",
   arXiv:1408.3457, https://arxiv.org/abs/1408.3457. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1408_3457.ParametricFamily
public import Papers.arxiv_1408_3457.ShaoPowersAndDigraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gap-Free Exponent Set, Extremal Non-Uniqueness, and Columnwise Degree Spectrum

Formalization of `arXiv:1408.3457v1` Section 3 and Section 4 (extremal
non-uniqueness `𝔸_{n^2 - 3n + 2} ≇ 𝔸_0` and `\label{eq41}`) (`arXiv:1408.3457`),
proved under standard Lean axioms:

1. Gap-free exponent set `exponentSet m n = Set.Icc 1 ((n - 1)^2 + 1)` for all orders `3 ≤ m`
   and dimensions `2 ≤ n`, together with the concrete `E(3, 4) = [1, 10]` witness.
2. Hypermatrix permutation similarity `IsPermSimilar`, its equivalence-relation and
   majorization-support invariance properties, non-equivalence
   `¬ IsPermSimilar (familyTensor m n ((n - 1) * (n - 2))) (baseTensor m n)` at degree
   `(n - 1)^2 + 1` (`3 ≤ m`, `3 ≤ n`), and the consecutive columnwise index-primitive degree
   spectrum `Finset.Icc (k + 1) (k + n)` of `familyTensor m n k`.

## Main declarations

* `Papers.arxiv_1408_3457.mem_exponentSet_of_gt_dim`,
  `Papers.arxiv_1408_3457.exponentSet_eq_Icc`,
  `Papers.arxiv_1408_3457.exponentSet_three_four`
* `Papers.arxiv_1408_3457.IsPermSimilar`,
  `Papers.arxiv_1408_3457.IsPermSimilar.isNonneg_iff`,
  `Papers.arxiv_1408_3457.IsPermSimilar.isMajorizationSupported_iff`,
  `Papers.arxiv_1408_3457.not_isPermSimilar_familyTensor_baseTensor`,
  `Papers.arxiv_1408_3457.extremal_familyTensor_ne_permSimilar_baseTensor`,
  `Papers.arxiv_1408_3457.image_indexPrimitiveDegree_familyTensor`

## Source correspondence

* `arXiv:1408.3457v1`:
  * Section 3, `\label{thm34}` (Case 2 and full theorem, lines 737–753) ->
    `mem_exponentSet_of_gt_dim`, `exponentSet_eq_Icc`, `exponentSet_three_four`.
  * Section 4, extremal non-uniqueness & `\label{eq41}` (lines 761–774) ->
    `IsPermSimilar`, `not_isPermSimilar_familyTensor_baseTensor`,
    `extremal_familyTensor_ne_permSimilar_baseTensor`, `image_indexPrimitiveDegree_familyTensor`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_1408_3457

/-! ### Section 1: Gap-free exponent set theorem (`E(m, n) = [1, (n - 1)^2 + 1]`) -/

/-- For `3 ≤ m`, `2 ≤ n`, and `n + 1 ≤ t ≤ (n - 1)^2 + 1`, `t ∈ exponentSet m n` via
`familyTensor m n (t - n)`. -/
theorem mem_exponentSet_of_gt_dim {m n t : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (ht1 : n + 1 ≤ t)
    (ht2 : t ≤ (n - 1) ^ 2 + 1) :
    t ∈ exponentSet m n := by
  set k : ℕ := t - n
  have hk : 1 ≤ k := by omega
  have hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2 := by
    have ht2_int : (t : ℤ) ≤ ((n : ℤ) - 1) ^ 2 + 1 := by
      have hcast : (((n - 1) ^ 2 + 1 : ℕ) : ℤ) = ((n : ℤ) - 1) ^ 2 + 1 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_one]
      omega
    have hk_int : (k : ℤ) = (t : ℤ) - (n : ℤ) := Nat.cast_sub (by omega : n ≤ t)
    linarith
  rw [mem_exponentSet]
  refine ⟨familyTensor m n k, isPrimitive_familyTensor (by omega) hn k, ?_⟩
  rw [primitiveDegree_familyTensor hm hn hk hk_ub]
  omega

/-- **Gap-free exponent set theorem**: for `3 ≤ m` and `2 ≤ n`, the exponent set of order-`m`
dimension-`n` nonnegative primitive real hypermatrices is the complete integer interval
`Set.Icc 1 ((n - 1) ^ 2 + 1)`. -/
theorem exponentSet_eq_Icc {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    exponentSet m n = Set.Icc 1 ((n - 1) ^ 2 + 1) := by
  refine Set.Subset.antisymm (exponentSet_subset_Icc (by omega) (by omega)) fun t ht ↦ ?_
  rw [Set.mem_Icc] at ht
  by_cases htn : t ≤ n
  · exact mem_exponentSet_of_le_dim (by omega) ht.1 htn
  · exact mem_exponentSet_of_gt_dim hm hn (by omega) ht.2

/-- Concrete intended-domain witness (`m = 3 < 4 = n`): `E(3, 4) = {1, ..., 10}`, containing the
classical `4 × 4` matrix exponent gaps `{6, 8, 9}`. -/
theorem exponentSet_three_four : exponentSet 3 4 = Set.Icc 1 10 := by
  rw [exponentSet_eq_Icc (by decide) (by decide)]
  rfl

/-! ### Section 2: Permutation similarity, extremal non-uniqueness, and column degree spectrum -/

section PermSimilar

/-- Two order-`m` hypermatrices `A, B : Hypermatrix m V R` are permutation similar (`A ≅ B`) if
there exists a permutation `σ : Equiv.Perm V` of the index set such that `A (σ ∘ idx) = B idx`
for every multi-index `idx : Fin m → V`. -/
def IsPermSimilar {m : ℕ} {V R : Type*} (A B : Hypermatrix m V R) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ idx : Fin m → V, A (σ ∘ idx) = B idx

/-- Definitional expansion of `IsPermSimilar`. -/
theorem isPermSimilar_def {m : ℕ} {V R : Type*} (A B : Hypermatrix m V R) :
    IsPermSimilar A B = ∃ σ : Equiv.Perm V, ∀ idx : Fin m → V, A (σ ∘ idx) = B idx := by
  rfl

/-- Logical equivalence unfolding `IsPermSimilar`. -/
@[simp, grind =]
theorem isPermSimilar_iff {m : ℕ} {V R : Type*} (A B : Hypermatrix m V R) :
    IsPermSimilar A B ↔ ∃ σ : Equiv.Perm V, ∀ idx : Fin m → V, A (σ ∘ idx) = B idx := by
  rfl

/-- Permutation similarity of hypermatrices is reflexive. -/
@[refl]
theorem IsPermSimilar.refl {m : ℕ} {V R : Type*} (A : Hypermatrix m V R) :
    IsPermSimilar A A :=
  ⟨Equiv.refl V, fun _ ↦ rfl⟩

/-- Permutation similarity of hypermatrices is symmetric. -/
@[symm]
theorem IsPermSimilar.symm {m : ℕ} {V R : Type*} {A B : Hypermatrix m V R}
    (h : IsPermSimilar A B) : IsPermSimilar B A := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, fun idx ↦ by
    rw [← hσ (σ.symm ∘ idx)]
    exact congrArg A (funext fun s ↦ σ.apply_symm_apply (idx s))⟩

/-- Permutation similarity of hypermatrices is transitive. -/
@[trans]
theorem IsPermSimilar.trans {m : ℕ} {V R : Type*} {A B C : Hypermatrix m V R}
    (hAB : IsPermSimilar A B) (hBC : IsPermSimilar B C) : IsPermSimilar A C := by
  obtain ⟨σ₁, h₁⟩ := hAB
  obtain ⟨σ₂, h₂⟩ := hBC
  exact ⟨σ₂.trans σ₁, fun idx ↦ (h₁ (σ₂ ∘ idx)).trans (h₂ idx)⟩

/-- Entrywise nonnegativity is invariant under permutation similarity. -/
theorem IsPermSimilar.isNonneg_iff {m : ℕ} {V R : Type*} [Zero R] [LE R]
    {A B : Hypermatrix m V R} (h : IsPermSimilar A B) :
    A.IsNonneg ↔ B.IsNonneg := by
  have imp_dir : ∀ {X Y : Hypermatrix m V R}, IsPermSimilar X Y → X.IsNonneg → Y.IsNonneg := by
    rintro X Y ⟨σ, hσ⟩ hX idx
    rw [← hσ idx]
    exact hX (σ ∘ idx)
  exact ⟨imp_dir h, imp_dir h.symm⟩

/-- Majorization support (`IsMajorizationSupported`) is invariant under permutation similarity. -/
theorem IsPermSimilar.isMajorizationSupported_iff {m : ℕ} {V R : Type*} [Zero R]
    {A B : Hypermatrix m V R} (h : IsPermSimilar A B) :
    A.IsMajorizationSupported ↔ B.IsMajorizationSupported := by
  have imp_dir : ∀ {X Y : Hypermatrix m V R},
      IsPermSimilar X Y → X.IsMajorizationSupported → Y.IsMajorizationSupported := by
    rintro X Y ⟨σ, hσ⟩ hX
    rw [Hypermatrix.isMajorizationSupported_iff] at hX ⊢
    rintro idx ⟨j, k, hj, hk, hne⟩
    rw [← hσ idx]
    exact hX (σ ∘ idx) ⟨j, k, hj, hk, fun heq ↦ hne (σ.injective heq)⟩
  exact ⟨imp_dir h, imp_dir h.symm⟩

end PermSimilar

/-- For `3 ≤ m`, `2 ≤ n`, and `1 ≤ k ≤ n^2 - 3n + 2`, `familyTensor m n k` is not permutation
similar to `baseTensor m n`. -/
theorem not_isPermSimilar_familyTensor_baseTensor {m n k : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) :
    ¬ IsPermSimilar (familyTensor m n k) (baseTensor m n) := fun hsim ↦
  not_isMajorizationSupported_familyTensor hm hn hk hk_ub
    (hsim.isMajorizationSupported_iff.mpr (isMajorizationSupported_baseTensor m n))

/-- **Extremal non-uniqueness for `3 ≤ m` and `3 ≤ n`**: unlike Wielandt's `m = 2` matrix case,
`familyTensor m n ((n - 1) * (n - 2))` and `baseTensor m n` both attain the sharp upper bound
`primitiveDegree = (n - 1) ^ 2 + 1` while not being permutation similar. -/
theorem extremal_familyTensor_ne_permSimilar_baseTensor {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (familyTensor m n ((n - 1) * (n - 2))).primitiveDegree = (n - 1) ^ 2 + 1 ∧
      (baseTensor m n).primitiveDegree = (n - 1) ^ 2 + 1 ∧
      ¬ IsPermSimilar (familyTensor m n ((n - 1) * (n - 2))) (baseTensor m n) := by
  have hk : 1 ≤ (n - 1) * (n - 2) := Nat.mul_pos (by omega) (by omega)
  have hk_ub : (((n - 1) * (n - 2) : ℕ) : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring_nf
    exact le_rfl
  refine ⟨?_, primitiveDegree_baseTensor (by omega) (by omega),
    not_isPermSimilar_familyTensor_baseTensor hm (by omega) hk hk_ub⟩
  rw [primitiveDegree_familyTensor hm (by omega) hk hk_ub]
  have hsucc : n - 1 = (n - 2) + 1 := by omega
  calc (n - 1) * (n - 2) + n
      = (n - 1) * (n - 2) + (n - 1) + 1 := by omega
    _ = (n - 1) * ((n - 2) + 1) + 1 := by ring
    _ = (n - 1) ^ 2 + 1 := by rw [← hsucc, ← sq]

/-- **Consecutive columnwise primitive degree spectrum of `𝔸_k`**: for `3 ≤ m`, `2 ≤ n`, and
`1 ≤ k ≤ n^2 - 3n + 2`, the image of `indexPrimitiveDegree` on `Fin n` is
`Finset.Icc (k + 1) (k + n)`. -/
theorem image_indexPrimitiveDegree_familyTensor {m n k : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) :
    (Finset.univ : Finset (Fin n)).image (fun u ↦ (familyTensor m n k).indexPrimitiveDegree u) =
      Finset.Icc (k + 1) (k + n) := by
  have : NeZero n := ⟨by omega⟩
  rw [← image_range_resIdx n, Finset.image_image,
    Finset.image_congr (g := fun j : ℕ ↦ k + n - j) fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hj
      exact indexPrimitiveDegree_familyTensor hm hn hk hk_ub (by omega)]
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hx1, hx2⟩
    exact ⟨k + n - x, by omega, by omega⟩

end Papers.arxiv_1408_3457
