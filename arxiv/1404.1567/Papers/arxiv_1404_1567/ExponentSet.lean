module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilong He, Pingzhi Yuan, Lihua You,
   "On the exponent set of nonnegative primitive tensors", arXiv:1404.1567 (v1),
   https://arxiv.org/abs/1404.1567. Original paper copyright (c) 2014 Zilong He, Pingzhi Yuan,
   and Lihua You, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_1404_1567.Preliminaries
public import Papers.arxiv_1404_1567.SmallExponents
public import Papers.arxiv_1404_1567.WielandtTensor

/-!
# Full Determination of the Exponent Set $E(m, n)$ (`arXiv:1404.1567v1`)

Completion of the main theorem (Theorem 1.2) and global sharpness of the Yuan–He–You bound
(Theorem 1.1) from Zilong He, Pingzhi Yuan, and Lihua You, *On the exponent set of nonnegative
primitive tensors* (`main.tex`, `arXiv:1404.1567v1`):

1. **Sharpness of the upper bound $(n - 1)^2 + 1$ (Theorem 1.1)**:
   `sq_sub_one_add_one_mem_exponentSet` proves `(n - 1) ^ 2 + 1 ∈ exponentSet m n` for all
   `2 ≤ m` and `1 ≤ n` (`isGreatest_exponentSet_sq_sub_one_add_one`), combining the
   low-dimensional witnesses (`n = 1, 2`) from `Preliminaries` with `wielandtBaseTensor m n`
   (`n ≥ 3`) from `WielandtTensor`.
2. **Realizing tensor family $\mathbb{B}_t$ (`Section 4`, lines 573–588)**:
   `exponentWitnessTensor m n t` constructs $\mathbb{B}_t$ explicitly by lifting
   `smallExponentMatrix n t` via `Hypermatrix.ofMajorizationMatrix m` in Case 1 (`1 ≤ t ≤ n`) and
   setting $\mathbb{B}_t = \mathbb{A}_{t - n}$ (`wielandtModifiedTensor m n (t - n)`) in Case 2
   (`n + 1 ≤ t ≤ (n - 1)^2 + 1`), proving primitivity and `primitiveDegree = t` across the entire
   interval `1 ≤ t ≤ (n - 1)^2 + 1`.
3. **Complete exponent set (Theorem 1.2) and concrete intended-domain specializations**:
   `exponentSet_eq_Icc` establishes `exponentSet m n = Set.Icc 1 ((n - 1) ^ 2 + 1)` for all
   `3 ≤ n` and `n ≤ m` (and for all `1 ≤ n`, `max 2 n ≤ m` via `exponentSet_eq_Icc_of_max_le`),
   together with explicit intended-domain evaluations `exponentSet_three_three`
   (`E(3, 3) = [1, 5]`) and `exponentSet_four_four` (`E(4, 4) = [1, 10]`, including the exponents
   `7` and `8` realized by `exponentWitnessTensor 4 4 7` and `exponentWitnessTensor 4 4 8` in the
   classical `n = 4` matrix gap).

## Main declarations

All paper-specific declarations live in `namespace Papers.arxiv_1404_1567`:

* `sq_sub_one_add_one_mem_exponentSet`, `isGreatest_exponentSet_sq_sub_one_add_one`
* `exponentWitnessTensor`, `exponentWitnessTensor_def`, `isNonneg_exponentWitnessTensor`,
  `isPrimitive_exponentWitnessTensor`, `primitiveDegree_exponentWitnessTensor`
* `exponentSet_eq_Icc`, `exponentSet_eq_Icc_of_max_le`, `exponentSet_three_three`,
  `exponentSet_four_four`, `seven_and_eight_mem_exponentSet_four_four`

## Source correspondence

* Theorem 1.1 (`lines 105–107`, sharpness across all `2 ≤ m` and `1 ≤ n`):
  `sq_sub_one_add_one_mem_exponentSet`, `isGreatest_exponentSet_sq_sub_one_add_one`.
* Theorem 1.2 and its proof (`lines 117–118`, `lines 573–589`): `exponentWitnessTensor`,
  `isPrimitive_exponentWitnessTensor`, `primitiveDegree_exponentWitnessTensor`,
  `exponentSet_eq_Icc`, `exponentSet_eq_Icc_of_max_le`, `exponentSet_three_three`,
  `exponentSet_four_four`, `seven_and_eight_mem_exponentSet_four_four`.
-/

public section

namespace Papers.arxiv_1404_1567

open Hypermatrix

section SharpnessAllDimensions

/-- Sharpness of the Yuan–He–You upper bound for every order `m ≥ 2` and dimension `n ≥ 1`:
`(n - 1) ^ 2 + 1` belongs to `exponentSet m n`. -/
theorem sq_sub_one_add_one_mem_exponentSet {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (n - 1) ^ 2 + 1 ∈ exponentSet m n := by
  rcases lt_or_ge n 3 with hlt | hn3
  · interval_cases n
    · exact sq_sub_one_add_one_mem_exponentSet_one hm
    · exact sq_sub_one_add_one_mem_exponentSet_two hm
  · exact ⟨wielandtBaseTensor m n, isPrimitive_wielandtBaseTensor hm hn3,
      primitiveDegree_wielandtBaseTensor hm hn3⟩

/-- For every `2 ≤ m` and `1 ≤ n`, `(n - 1) ^ 2 + 1` is the greatest element of
`exponentSet m n`. -/
theorem isGreatest_exponentSet_sq_sub_one_add_one {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    IsGreatest (exponentSet m n) ((n - 1) ^ 2 + 1) :=
  ⟨sq_sub_one_add_one_mem_exponentSet hm hn, fun _ hk ↦
    (Set.mem_Icc.mp (exponentSet_subset_Icc hm hn hk)).2⟩

end SharpnessAllDimensions

section MainTheorem

/-- The explicit order-`m`, dimension-`n` nonnegative primitive tensor $\mathbb{B}_t$ realizing
primitive degree `t`: equal to `ofMajorizationMatrix m (smallExponentMatrix n t)` when `t ≤ n`
and `wielandtModifiedTensor m n (t - n)` when `n < t`. -/
@[expose] noncomputable def exponentWitnessTensor (m n t : ℕ) : Hypermatrix m (Fin n) ℝ :=
  if t ≤ n then ofMajorizationMatrix m (smallExponentMatrix n t)
  else wielandtModifiedTensor m n (t - n)

/-- Definitional unfolding of `exponentWitnessTensor`. -/
theorem exponentWitnessTensor_def (m n t : ℕ) :
    exponentWitnessTensor m n t =
      if t ≤ n then ofMajorizationMatrix m (smallExponentMatrix n t)
      else wielandtModifiedTensor m n (t - n) :=
  rfl

/-- Coordinate evaluation of `exponentWitnessTensor`. -/
@[simp, grind =]
theorem exponentWitnessTensor_apply (m n t : ℕ) (idx : Fin m → Fin n) :
    exponentWitnessTensor m n t idx =
      if t ≤ n then ofMajorizationMatrix m (smallExponentMatrix n t) idx
      else wielandtModifiedTensor m n (t - n) idx := by
  rw [exponentWitnessTensor_def]
  split_ifs <;> rfl

/-- For `2 ≤ m`, `exponentWitnessTensor m n t` is entrywise nonnegative for all `n, t : ℕ`. -/
theorem isNonneg_exponentWitnessTensor {m : ℕ} (hm : 2 ≤ m) (n t : ℕ) :
    (exponentWitnessTensor m n t).IsNonneg := by
  rw [exponentWitnessTensor_def]
  split_ifs
  · exact (isNonneg_ofMajorizationMatrix_iff hm _).mpr
      (smallExponentMatrix_nonneg n t)
  · exact isNonneg_wielandtModifiedTensor m n (t - n)

/-- For `3 ≤ n ≤ m` and `1 ≤ t ≤ (n - 1) ^ 2 + 1`, `exponentWitnessTensor m n t` is primitive. -/
theorem isPrimitive_exponentWitnessTensor {m n t : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ (n - 1) ^ 2 + 1) :
    (exponentWitnessTensor m n t).IsPrimitive := by
  rw [exponentWitnessTensor_def]
  split_ifs with htn
  · exact (isPrimitive_ofMajorizationMatrix_iff (by omega) _).mpr
      (isPrimitive_smallExponentMatrix ht1 htn)
  · have hsub_le : t - n ≤ n ^ 2 - 3 * n + 2 := by
      have h3n : 3 * n ≤ n ^ 2 := by nlinarith
      zify [show n ≤ t by omega, h3n, show 1 ≤ n by omega] at ht2 ⊢
      linarith
    exact isPrimitive_wielandtModifiedTensor hn hm (by omega) hsub_le

/-- For `3 ≤ n ≤ m` and `1 ≤ t ≤ (n - 1) ^ 2 + 1`, the primitive degree of
`exponentWitnessTensor m n t` equals `t`. -/
theorem primitiveDegree_exponentWitnessTensor {m n t : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ (n - 1) ^ 2 + 1) :
    (exponentWitnessTensor m n t).primitiveDegree = t := by
  rw [exponentWitnessTensor_def]
  split_ifs with htn
  · rw [primitiveDegree_ofMajorizationMatrix (by omega) (smallExponentMatrix_nonneg n t),
      primitiveIndex_smallExponentMatrix ht1 htn]
  · have hsub_le : t - n ≤ n ^ 2 - 3 * n + 2 := by
      have h3n : 3 * n ≤ n ^ 2 := by nlinarith
      zify [show n ≤ t by omega, h3n, show 1 ≤ n by omega] at ht2 ⊢
      linarith
    rw [primitiveDegree_wielandtModifiedTensor hn hm (by omega) hsub_le]
    omega

/-- For positive integers `m, n` with `m ≥ n ≥ 3`, the exponent set `exponentSet m n` of
nonnegative primitive order-`m`, dimension-`n` real tensors equals
`Set.Icc 1 ((n - 1) ^ 2 + 1)`. -/
theorem exponentSet_eq_Icc {m n : ℕ} (hn : 3 ≤ n) (hm : n ≤ m) :
    exponentSet m n = Set.Icc 1 ((n - 1) ^ 2 + 1) := by
  refine Set.Subset.antisymm (exponentSet_subset_Icc (by omega) (by omega)) ?_
  rintro t ⟨ht1, ht2⟩
  exact ⟨exponentWitnessTensor m n t, isPrimitive_exponentWitnessTensor hn hm ht1 ht2,
    primitiveDegree_exponentWitnessTensor hn hm ht1 ht2⟩

/-- Unified exponent-set identity across all positive dimensions `n ≥ 1` whenever
`max 2 n ≤ m`: `exponentSet m n = Set.Icc 1 ((n - 1) ^ 2 + 1)`. -/
theorem exponentSet_eq_Icc_of_max_le {m n : ℕ} (hn : 1 ≤ n) (hm : max 2 n ≤ m) :
    exponentSet m n = Set.Icc 1 ((n - 1) ^ 2 + 1) := by
  have hm2 : 2 ≤ m := le_of_max_le_left hm
  have hmn : n ≤ m := le_of_max_le_right hm
  rcases lt_or_ge n 3 with hlt | hn3
  · interval_cases n
    · simpa using exponentSet_one_eq_Icc hm2
    · simpa using exponentSet_two_dim_eq_Icc hm2
  · exact exponentSet_eq_Icc hn3 hmn

/-- Concrete `m = n = 3` evaluation: `exponentSet 3 3 = Set.Icc 1 5`. -/
theorem exponentSet_three_three : exponentSet 3 3 = Set.Icc 1 5 := by
  simpa using exponentSet_eq_Icc (m := 3) (n := 3) le_rfl le_rfl

/-- Concrete `m = n = 4` evaluation: `exponentSet 4 4 = Set.Icc 1 10`. -/
theorem exponentSet_four_four : exponentSet 4 4 = Set.Icc 1 10 := by
  simpa using exponentSet_eq_Icc (m := 4) (n := 4) (by decide) le_rfl

/-- Explicit realization of primitive degrees `7` and `8` in `exponentSet 4 4` via
`exponentWitnessTensor 4 4 7` and `exponentWitnessTensor 4 4 8`. -/
theorem seven_and_eight_mem_exponentSet_four_four :
    (exponentWitnessTensor 4 4 7).IsPrimitive ∧
      (exponentWitnessTensor 4 4 7).primitiveDegree = 7 ∧
      (exponentWitnessTensor 4 4 8).IsPrimitive ∧
      (exponentWitnessTensor 4 4 8).primitiveDegree = 8 ∧
      7 ∈ exponentSet 4 4 ∧
      8 ∈ exponentSet 4 4 := by
  refine ⟨isPrimitive_exponentWitnessTensor (by decide) le_rfl (by decide) (by decide),
    primitiveDegree_exponentWitnessTensor (by decide) le_rfl (by decide) (by decide),
    isPrimitive_exponentWitnessTensor (by decide) le_rfl (by decide) (by decide),
    primitiveDegree_exponentWitnessTensor (by decide) le_rfl (by decide) (by decide), ?_, ?_⟩
  · rw [exponentSet_four_four]; exact ⟨by decide, by decide⟩
  · rw [exponentSet_four_four]; exact ⟨by decide, by decide⟩

end MainTheorem

end Papers.arxiv_1404_1567
