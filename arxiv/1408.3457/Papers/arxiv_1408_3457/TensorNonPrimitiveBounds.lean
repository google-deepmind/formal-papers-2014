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

public import Papers.arxiv_1408_3457.MatrixNonPrimitiveBound
public import Papers.arxiv_1408_3457.ShaoPowersAndDigraph

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order Lifting and Extremal Columnwise Degrees of Non-Primitive Hypermatrices

Formalization of the hypermatrix non-primitive `j`-primitive degree results from Section 4
(`\label{pro46}`, and surrounding definitions)
of `arXiv:1408.3457v1`, proved under standard Lean axioms:

1. Sharp columnwise bounds `1 ≤ γ_j(𝒜) ≤ (n - 1)^2 + 1` for primitive hypermatrices (`2 ≤ m`,
   `1 ≤ n`), tightness at both endpoints, and off-diagonal positive majorization entries in every
   column.
2. Non-primitive `j`-primitive degree sets `nonPrimDegreeAtSet` (`R_j(m, n)`), `nonPrimDegreeSet`,
   and extremal invariant `maxNonPrimDegree` (`r(m, n)`), order-`2` identifications with
   `MatrixNonPrimitiveBound`, `IsGreatest` (`2 ≤ m`, `2 ≤ n`), and the universal `2^n - 1` bound.
3. Order-lifting invariance via `Hypermatrix.liftOrder` and monotonicity of
   `R_j(m, n)` and `r(m, n)` in order `m`.
4. Exact `n = 2` evaluation `maxNonPrimDegree m 2 = 1` (`2 ≤ m`), order-`2` formula
   `maxNonPrimDegree 2 n = (n - 2)^2 + 2 = n^2 - 4n + 6` (`3 ≤ n`), and `n = 2` boundary witness
   for `\label{pro46}`.

## Main declarations

* `Papers.arxiv_1408_3457.indexPrimitiveDegree_bounds_of_isPrimitive`,
  `Papers.arxiv_1408_3457.exists_indexPrimitiveDegree_eq_one`,
  `Papers.arxiv_1408_3457.exists_indexPrimitiveDegree_eq_wielandt`,
  `Papers.arxiv_1408_3457.exists_ne_majorizationMatrix_pos_fin`
* `Papers.arxiv_1408_3457.nonPrimDegreeAtSet`,
  `Papers.arxiv_1408_3457.nonPrimDegreeSet`,
  `Papers.arxiv_1408_3457.maxNonPrimDegree`,
  `Papers.arxiv_1408_3457.nonPrimDegreeAtSet_two_eq`,
  `Papers.arxiv_1408_3457.nonPrimDegreeSet_two_eq`,
  `Papers.arxiv_1408_3457.maxNonPrimDegree_two_eq`,
  `Papers.arxiv_1408_3457.isGreatest_nonPrimDegreeSet`,
  `Papers.arxiv_1408_3457.maxNonPrimDegree_le_two_pow_sub_one`
* `Papers.arxiv_1408_3457.liftOrder_fin_apply`,
  `Papers.arxiv_1408_3457.liftOrder_fin_isIndexPrimitive_and_degree`,
  `Papers.arxiv_1408_3457.liftOrder_fin_isPrimitive_and_degree`,
  `Papers.arxiv_1408_3457.nonPrimDegreeAtSet_mono`,
  `Papers.arxiv_1408_3457.maxNonPrimDegree_mono`
* `Papers.arxiv_1408_3457.maxNonPrimDegree_eq_one_of_dim_two`,
  `Papers.arxiv_1408_3457.maxNonPrimDegree_two`,
  `Papers.arxiv_1408_3457.maxNonPrimDegree_two_int`,
  `Papers.arxiv_1408_3457.maxNonPrimDegree_two_two_ne_formula`

## Source correspondence

* `arXiv:1408.3457v1`, Section 4:
  * Bounds `1 ≤ γ_j(𝒜) ≤ (n - 1)^2 + 1` (lines 842–843) & `\label{pro47}` (lines 941–946) ->
    `indexPrimitiveDegree_bounds_of_isPrimitive`, `exists_indexPrimitiveDegree_eq_one`,
    `exists_indexPrimitiveDegree_eq_wielandt`, `exists_ne_majorizationMatrix_pos_fin`.
  * Definitions of `r(m, n)` and `R_j(m, n)` (lines 849–860) ->
    `nonPrimDegreeAtSet`, `nonPrimDegreeSet`, `maxNonPrimDegree`, `isGreatest_nonPrimDegreeSet`.
  * `\label{pro46}` (lines 862–938) -> `maxNonPrimDegree_eq_one_of_dim_two`,
    `maxNonPrimDegree_two`, `maxNonPrimDegree_two_int`, `maxNonPrimDegree_two_two_ne_formula`.
  * `\label{pro48}` upper bound (lines 992–1005) -> `maxNonPrimDegree_le_two_pow_sub_one`.
  * `\label{pro49}` (lines 1008–1047) & `\label{pro410}` (lines 1056–1062) ->
    `liftOrder_fin_apply`, `liftOrder_fin_isIndexPrimitive_and_degree`,
    `liftOrder_fin_isPrimitive_and_degree`, `nonPrimDegreeAtSet_mono`,
    `maxNonPrimDegree_mono`.

## Formalization Notes

* Section 4 defines `r(m, n)` and `R_j(m, n)` under `m ≥ 2` and `n ≥ 2` (line 849), where
  `maxNonPrimDegree_eq_one_of_dim_two` gives `r(m, 2) = 1`.
* In `\label{pro46}`, `n^2 - 4n + 6` evaluates to `2` at `n = 2`
  (`maxNonPrimDegree_two_two_ne_formula`), while `maxNonPrimDegree_two` and
  `maxNonPrimDegree_two_int` establish `r(2, n) = (n - 2)^2 + 2 = n^2 - 4n + 6` for all `3 ≤ n`.
-/

public section

namespace Papers.arxiv_1408_3457

/-! ### Section 1: Columnwise degree bounds and off-diagonal majorization entries -/

/-- For `2 ≤ m`, `1 ≤ n`, and primitive `A : Hypermatrix m (Fin n) ℝ`, every `j : Fin n`
satisfies `1 ≤ A.indexPrimitiveDegree j ≤ (n - 1)^2 + 1`. -/
theorem indexPrimitiveDegree_bounds_of_isPrimitive {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) (j : Fin n) :
    1 ≤ A.indexPrimitiveDegree j ∧ A.indexPrimitiveDegree j ≤ (n - 1) ^ 2 + 1 := by
  have hj : A.IsIndexPrimitive j := (Hypermatrix.isPrimitive_iff_forall_isIndexPrimitive hm).mp hA j
  have hle_deg : A.indexPrimitiveDegree j ≤ A.primitiveDegree := by
    rw [primitiveDegree_fin_eq_sup'_indexPrimitiveDegree hm hn hA]
    exact Finset.le_sup' (fun u : Fin n ↦ A.indexPrimitiveDegree u) (Finset.mem_univ j)
  exact ⟨Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hj,
    hle_deg.trans (primitiveDegree_le_wielandt_fin hm hn hA)⟩

/-- Tightness of the lower bound `1` on `indexPrimitiveDegree` for primitive hypermatrices
(`2 ≤ m`, `1 ≤ n`). -/
theorem exists_indexPrimitiveDegree_eq_one {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ A : Hypermatrix m (Fin n) ℝ, ∃ j : Fin n,
      A.IsPrimitive ∧ A.indexPrimitiveDegree j = 1 := by
  let A : Hypermatrix m (Fin n) ℝ := Hypermatrix.allOnesTensor m (Fin n)
  let j₀ : Fin n := ⟨0, hn⟩
  have hprim : A.IsPrimitive := Hypermatrix.isPrimitive_allOnesTensor hm
  have hj₀ : A.IsIndexPrimitive j₀ :=
    (Hypermatrix.isPrimitive_iff_forall_isIndexPrimitive hm).mp hprim j₀
  have hpos1 : ∀ u : Fin n, 0 < (Hypermatrix.shaoPow A 1).majorizationMatrix u j₀ := fun u ↦ by
    rw [Hypermatrix.majorizationMatrix_shaoPow_one (by omega),
      Hypermatrix.majorizationMatrix_apply]
    dsimp only [A]
    rw [Hypermatrix.allOnesTensor_apply]
    exact zero_lt_one
  exact ⟨A, j₀, hprim, le_antisymm
    (Hypermatrix.indexPrimitiveDegree_le_of_forall_pos hj₀ Nat.one_pos hpos1)
    (Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hj₀)⟩

/-- Tightness of the upper bound `(n - 1)^2 + 1` on `indexPrimitiveDegree` for primitive
hypermatrices (`2 ≤ m`, `1 ≤ n`). -/
theorem exists_indexPrimitiveDegree_eq_wielandt {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ A : Hypermatrix m (Fin n) ℝ, ∃ j : Fin n,
      A.IsPrimitive ∧ A.indexPrimitiveDegree j = (n - 1) ^ 2 + 1 := by
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · obtain rfl : n = 1 := hn1.symm
    simpa using exists_indexPrimitiveDegree_eq_one hm le_rfl
  · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hprim := isPrimitive_baseTensor hm hn2
    have hdeg := primitiveDegree_baseTensor hm hn2
    rw [primitiveDegree_fin_eq_sup'_indexPrimitiveDegree hm hn hprim] at hdeg
    obtain ⟨j, -, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun u : Fin n ↦ (baseTensor m n).indexPrimitiveDegree u)
    exact ⟨baseTensor m n, j, hprim, hj_eq.symm.trans hdeg⟩

/-- For `2 ≤ m`, `2 ≤ n`, primitive `A : Hypermatrix m (Fin n) ℝ`, and `j : Fin n`, there exists
an off-diagonal index `i ≠ j` with `0 < A.majorizationMatrix i j`. -/
theorem exists_ne_majorizationMatrix_pos_fin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) (j : Fin n) :
    ∃ i : Fin n, i ≠ j ∧ 0 < A.majorizationMatrix i j := by
  have _ : Nontrivial (Fin n) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  exact hA.exists_ne_majorizationMatrix_pos hm j

/-! ### Section 2: Non-primitive degree sets `R_j(m, n)` and extremal invariant `r(m, n)` -/

/-- Non-primitive `j`-primitive degree set `R_j(m, n)` on `Hypermatrix m (Fin n) ℝ`. -/
def nonPrimDegreeAtSet (m n : ℕ) (j : Fin n) : Set ℕ :=
  {k : ℕ | ∃ A : Hypermatrix m (Fin n) ℝ,
    A.IsNonneg ∧ ¬ A.IsPrimitive ∧ A.IsIndexPrimitive j ∧ A.indexPrimitiveDegree j = k}

/-- Definitional expansion of `nonPrimDegreeAtSet`. -/
theorem nonPrimDegreeAtSet_def (m n : ℕ) (j : Fin n) :
    nonPrimDegreeAtSet m n j =
      {k : ℕ | ∃ A : Hypermatrix m (Fin n) ℝ,
        A.IsNonneg ∧ ¬ A.IsPrimitive ∧ A.IsIndexPrimitive j ∧ A.indexPrimitiveDegree j = k} := by
  rfl

/-- Membership characterization for `nonPrimDegreeAtSet`. -/
@[simp, grind =]
theorem mem_nonPrimDegreeAtSet {m n : ℕ} {j : Fin n} {k : ℕ} :
    k ∈ nonPrimDegreeAtSet m n j ↔
      ∃ A : Hypermatrix m (Fin n) ℝ,
        A.IsNonneg ∧ ¬ A.IsPrimitive ∧ A.IsIndexPrimitive j ∧
          A.indexPrimitiveDegree j = k := by
  rfl

/-- Set of all columnwise `j`-primitive degrees over non-primitive `A : Hypermatrix m (Fin n) ℝ`. -/
def nonPrimDegreeSet (m n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ A : Hypermatrix m (Fin n) ℝ,
    A.IsNonneg ∧ ¬ A.IsPrimitive ∧ ∃ j : Fin n, A.IsIndexPrimitive j ∧
      A.indexPrimitiveDegree j = k}

/-- Definitional expansion of `nonPrimDegreeSet`. -/
theorem nonPrimDegreeSet_def (m n : ℕ) :
    nonPrimDegreeSet m n =
      {k : ℕ | ∃ A : Hypermatrix m (Fin n) ℝ,
        A.IsNonneg ∧ ¬ A.IsPrimitive ∧
          ∃ j : Fin n, A.IsIndexPrimitive j ∧ A.indexPrimitiveDegree j = k} := by
  rfl

/-- Membership characterization for `nonPrimDegreeSet`. -/
@[simp, grind =]
theorem mem_nonPrimDegreeSet {m n k : ℕ} :
    k ∈ nonPrimDegreeSet m n ↔
      ∃ A : Hypermatrix m (Fin n) ℝ,
        A.IsNonneg ∧ ¬ A.IsPrimitive ∧
          ∃ j : Fin n, A.IsIndexPrimitive j ∧ A.indexPrimitiveDegree j = k := by
  rfl

/-- `nonPrimDegreeSet m n` is the union of `nonPrimDegreeAtSet m n j` over `j : Fin n`. -/
theorem nonPrimDegreeSet_eq_iUnion (m n : ℕ) :
    nonPrimDegreeSet m n = ⋃ j : Fin n, nonPrimDegreeAtSet m n j := by
  ext k
  simp only [mem_nonPrimDegreeSet, Set.mem_iUnion, mem_nonPrimDegreeAtSet]
  exact ⟨fun ⟨A, hnn, hnp, j, hj, hk⟩ ↦ ⟨j, A, hnn, hnp, hj, hk⟩,
    fun ⟨j, A, hnn, hnp, hj, hk⟩ ↦ ⟨A, hnn, hnp, j, hj, hk⟩⟩

/-- Extremal non-primitive `j`-primitive degree `r(m, n) := sSup (nonPrimDegreeSet m n)`. -/
noncomputable def maxNonPrimDegree (m n : ℕ) : ℕ :=
  sSup (nonPrimDegreeSet m n)

/-- Definitional expansion of `maxNonPrimDegree`. -/
theorem maxNonPrimDegree_def (m n : ℕ) :
    maxNonPrimDegree m n = sSup (nonPrimDegreeSet m n) := by
  rfl

/-- Order-`2` identification `nonPrimDegreeAtSet 2 n j = nonPrimMatrixExponentAtSet n j`. -/
theorem nonPrimDegreeAtSet_two_eq (n : ℕ) (j : Fin n) :
    nonPrimDegreeAtSet 2 n j = nonPrimMatrixExponentAtSet n j := by
  ext k
  rw [mem_nonPrimDegreeAtSet, mem_nonPrimMatrixExponentAtSet]
  constructor
  · rintro ⟨A, hnn, hnp, hj, rfl⟩
    rw [← Hypermatrix.ofMatrix_majorizationMatrix A] at hnn hnp hj ⊢
    exact ⟨A.majorizationMatrix, (Hypermatrix.isNonneg_ofMatrix_iff _).mp hnn,
      fun hM ↦ hnp ((Hypermatrix.ofMatrix_isPrimitive_iff _).mpr hM),
      (Matrix.isIndexPrimitive_ofMatrix_iff _ j).mp hj,
      (Matrix.indexPrimitiveDegree_ofMatrix _ j).symm⟩
  · rintro ⟨M, hnn, hnp, hj, rfl⟩
    exact ⟨Hypermatrix.ofMatrix M, (Hypermatrix.isNonneg_ofMatrix_iff M).mpr hnn,
      fun hA ↦ hnp ((Hypermatrix.ofMatrix_isPrimitive_iff M).mp hA),
      (Matrix.isIndexPrimitive_ofMatrix_iff M j).mpr hj,
      Matrix.indexPrimitiveDegree_ofMatrix M j⟩

/-- Order-`2` identification `nonPrimDegreeSet 2 n = nonPrimMatrixExponentSet n`. -/
theorem nonPrimDegreeSet_two_eq (n : ℕ) :
    nonPrimDegreeSet 2 n = nonPrimMatrixExponentSet n := by
  rw [nonPrimDegreeSet_eq_iUnion, nonPrimMatrixExponentSet_eq_iUnion]
  exact Set.iUnion_congr (nonPrimDegreeAtSet_two_eq n)

/-- Order-`2` identification `maxNonPrimDegree 2 n = maxNonPrimMatrixExponent n`. -/
theorem maxNonPrimDegree_two_eq (n : ℕ) :
    maxNonPrimDegree 2 n = maxNonPrimMatrixExponent n := by
  rw [maxNonPrimDegree_def, maxNonPrimMatrixExponent_def, nonPrimDegreeSet_two_eq]

/-- For `2 ≤ m`, `2 ≤ n`, and `j : Fin n`, `1 ∈ nonPrimDegreeAtSet m n j`. -/
theorem one_mem_nonPrimDegreeAtSet {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (j : Fin n) :
    1 ∈ nonPrimDegreeAtSet m n j := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ v ↦ if v = j then 1 else 0
  let A : Hypermatrix m (Fin n) ℝ := Hypermatrix.ofMajorizationMatrix m M
  have hM_nn : ∀ u v : Fin n, 0 ≤ M u v := fun _ _ ↦ by dsimp [M]; split_ifs <;> norm_num
  have hA_nn : A.IsNonneg := (Hypermatrix.isNonneg_ofMajorizationMatrix_iff hm M).mpr hM_nn
  have hmaj : A.majorizationMatrix = M := Hypermatrix.majorizationMatrix_ofMajorizationMatrix hm M
  have hnot_prim : ¬ A.IsPrimitive := fun hprim ↦ by
    have _ : Nontrivial (Fin n) :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
    obtain ⟨v, hvj⟩ := exists_ne j
    obtain ⟨i, -, hpos⟩ := exists_ne_majorizationMatrix_pos_fin hm hn hprim v
    rw [hmaj] at hpos
    simp [M, hvj] at hpos
  have hpos1 : ∀ u : Fin n, 0 < (Hypermatrix.shaoPow A 1).majorizationMatrix u j := fun u ↦ by
    rw [Hypermatrix.majorizationMatrix_shaoPow_one (by omega), hmaj]
    simp [M]
  have hj : A.IsIndexPrimitive j := ⟨hA_nn, 1, Nat.one_pos, hpos1⟩
  rw [mem_nonPrimDegreeAtSet]
  exact ⟨A, hA_nn, hnot_prim, hj,
    le_antisymm (Hypermatrix.indexPrimitiveDegree_le_of_forall_pos hj Nat.one_pos hpos1)
      (Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hj)⟩

/-- `nonPrimDegreeSet m n` (`2 ≤ m`) is bounded above by `2 ^ n - 1`. -/
theorem bddAbove_nonPrimDegreeSet {m n : ℕ} (hm : 2 ≤ m) :
    BddAbove (nonPrimDegreeSet m n) := by
  refine ⟨2 ^ n - 1, ?_⟩
  intro k hk
  rw [mem_nonPrimDegreeSet] at hk
  rcases hk with ⟨A, -, -, j, hj, rfl⟩
  simpa [Fintype.card_fin] using hj.indexPrimitiveDegree_le_two_pow_sub_one (by omega : 1 ≤ m)

/-- **Totalization guard**: for `2 ≤ m` and `2 ≤ n`, `maxNonPrimDegree m n` is the greatest
element of `nonPrimDegreeSet m n`. -/
theorem isGreatest_nonPrimDegreeSet {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsGreatest (nonPrimDegreeSet m n) (maxNonPrimDegree m n) := by
  have hne : (nonPrimDegreeSet m n).Nonempty := ⟨1, by
    rw [nonPrimDegreeSet_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, one_mem_nonPrimDegreeAtSet hm hn ⟨0, by omega⟩⟩⟩
  have hbdd := bddAbove_nonPrimDegreeSet (n := n) hm
  rw [maxNonPrimDegree_def]
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hk ↦ le_csSup hbdd hk⟩

/-- **Universal `2 ^ n - 1` upper bound**: for `2 ≤ m` and `2 ≤ n`,
`maxNonPrimDegree m n ≤ 2 ^ n - 1`. -/
theorem maxNonPrimDegree_le_two_pow_sub_one {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    maxNonPrimDegree m n ≤ 2 ^ n - 1 := by
  have hmem := (isGreatest_nonPrimDegreeSet hm hn).1
  rw [mem_nonPrimDegreeSet] at hmem
  rcases hmem with ⟨A, -, -, j, hj, hdeg⟩
  rw [← hdeg]
  simpa [Fintype.card_fin] using hj.indexPrimitiveDegree_le_two_pow_sub_one (by omega : 1 ≤ m)

/-! ### Section 3: Order-lifting invariance and monotonicity in order `m` -/

/-- Coordinate formula for `Hypermatrix.liftOrder A` on `Hypermatrix m (Fin n) ℝ` (`2 ≤ m`). -/
theorem liftOrder_fin_apply {m n : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m (Fin n) ℝ)
    (idx : Fin (m + 1) → Fin n) :
    Hypermatrix.liftOrder A idx =
      if idx (Fin.last m) = idx ⟨m - 1, by omega⟩ then A (Fin.init idx) else 0 :=
  Hypermatrix.liftOrder_apply_of_one_le (by omega) A idx

/-- For `2 ≤ m` and `A ≥ 0`, `Hypermatrix.liftOrder A` preserves `j`-primitivity, existence of a
`j`-primitive column, and every `indexPrimitiveDegree`. -/
theorem liftOrder_fin_isIndexPrimitive_and_degree {m n : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsNonneg) :
    (∀ j : Fin n, A.IsIndexPrimitive j ↔ (Hypermatrix.liftOrder A).IsIndexPrimitive j) ∧
      ((∃ j : Fin n, A.IsIndexPrimitive j) ↔
        ∃ j : Fin n, (Hypermatrix.liftOrder A).IsIndexPrimitive j) ∧
      (∀ j : Fin n, (Hypermatrix.liftOrder A).indexPrimitiveDegree j =
        A.indexPrimitiveDegree j) :=
  ⟨fun j ↦ (Hypermatrix.isIndexPrimitive_liftOrder_iff hm hA j).symm,
   exists_congr fun j ↦ (Hypermatrix.isIndexPrimitive_liftOrder_iff hm hA j).symm,
   fun j ↦ Hypermatrix.indexPrimitiveDegree_liftOrder hm hA j⟩

/-- For `2 ≤ m` and `A ≥ 0`, `A` is primitive iff `Hypermatrix.liftOrder A` is primitive, and
`(Hypermatrix.liftOrder A).primitiveDegree = A.primitiveDegree`. -/
theorem liftOrder_fin_isPrimitive_and_degree {m n : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsNonneg) :
    (A.IsPrimitive ↔ (Hypermatrix.liftOrder A).IsPrimitive) ∧
      (Hypermatrix.liftOrder A).primitiveDegree = A.primitiveDegree :=
  ⟨(Hypermatrix.isPrimitive_liftOrder_iff hm hA).symm,
   Hypermatrix.primitiveDegree_liftOrder hm hA⟩

/-- For `2 ≤ m`, `nonPrimDegreeAtSet m n j ⊆ nonPrimDegreeAtSet (m + 1) n j`. -/
theorem nonPrimDegreeAtSet_subset_succ {m n : ℕ} (hm : 2 ≤ m) (j : Fin n) :
    nonPrimDegreeAtSet m n j ⊆ nonPrimDegreeAtSet (m + 1) n j := by
  intro k hk
  rw [mem_nonPrimDegreeAtSet] at hk ⊢
  rcases hk with ⟨A, hA_nn, hnot_prim, hj, rfl⟩
  exact ⟨Hypermatrix.liftOrder A, hA_nn.liftOrder,
    fun hL ↦ hnot_prim ((Hypermatrix.isPrimitive_liftOrder_iff hm hA_nn).mp hL),
    (Hypermatrix.isIndexPrimitive_liftOrder_iff hm hA_nn j).mpr hj,
    Hypermatrix.indexPrimitiveDegree_liftOrder hm hA_nn j⟩

/-- Monotonicity of `nonPrimDegreeAtSet` in order `m`: for `2 ≤ m₁ ≤ m₂`,
`nonPrimDegreeAtSet m₁ n j ⊆ nonPrimDegreeAtSet m₂ n j`. -/
theorem nonPrimDegreeAtSet_mono {m₁ m₂ n : ℕ} (hm₁ : 2 ≤ m₁) (hm : m₁ ≤ m₂) (j : Fin n) :
    nonPrimDegreeAtSet m₁ n j ⊆ nonPrimDegreeAtSet m₂ n j := by
  induction m₂, hm using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m₂ hm ih => exact ih.trans (nonPrimDegreeAtSet_subset_succ (hm₁.trans hm) j)

/-- For `2 ≤ m` and `2 ≤ n`, `maxNonPrimDegree m n ≤ maxNonPrimDegree (m + 1) n`. -/
theorem maxNonPrimDegree_le_succ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    maxNonPrimDegree m n ≤ maxNonPrimDegree (m + 1) n := by
  have hmem := (isGreatest_nonPrimDegreeSet hm hn).1
  rw [nonPrimDegreeSet_eq_iUnion, Set.mem_iUnion] at hmem
  obtain ⟨j, hj⟩ := hmem
  exact (isGreatest_nonPrimDegreeSet (by omega) hn).2 (by
    rw [nonPrimDegreeSet_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨j, nonPrimDegreeAtSet_subset_succ hm j hj⟩)

/-- Monotonicity of `maxNonPrimDegree` in order `m`: for `2 ≤ m₁ ≤ m₂` and `2 ≤ n`,
`maxNonPrimDegree m₁ n ≤ maxNonPrimDegree m₂ n`. -/
theorem maxNonPrimDegree_mono {m₁ m₂ n : ℕ} (hm₁ : 2 ≤ m₁) (hm : m₁ ≤ m₂) (hn : 2 ≤ n) :
    maxNonPrimDegree m₁ n ≤ maxNonPrimDegree m₂ n := by
  induction m₂, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m₂ hm ih => exact ih.trans (maxNonPrimDegree_le_succ (hm₁.trans hm) hn)

/-! ### Section 4: Exact `n = 2` evaluation and matrix formula `r(2, n) = (n - 2)^2 + 2` -/

private lemma supportStep_empty_fin {m n : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m (Fin n) ℝ) :
    Hypermatrix.supportStep A ∅ = ∅ := by
  ext u
  rw [Hypermatrix.mem_supportStep_iff_cons (by omega)]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨t, ht, -⟩
  exact ht ⟨0, by omega⟩

private lemma mem_supportStep_singleton_fin {m n : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m (Fin n) ℝ)
    (v u : Fin n) :
    u ∈ Hypermatrix.supportStep A {v} ↔ 0 < A.majorizationMatrix u v := by
  simpa [Hypermatrix.reachSet_succ, Hypermatrix.reachSet_zero] using
    Hypermatrix.mem_reachSet_one_iff (by omega : 1 ≤ m) A u v

/-- **Exact `n = 2` evaluation**: for every `2 ≤ m`, `maxNonPrimDegree m 2 = 1`. -/
theorem maxNonPrimDegree_eq_one_of_dim_two {m : ℕ} (hm : 2 ≤ m) :
    maxNonPrimDegree m 2 = 1 := by
  have hgt := isGreatest_nonPrimDegreeSet (n := 2) hm (by decide)
  have h1_mem : 1 ∈ nonPrimDegreeSet m 2 := by
    rw [nonPrimDegreeSet_eq_iUnion]
    exact Set.mem_iUnion.mpr ⟨0, one_mem_nonPrimDegreeAtSet hm (by decide) 0⟩
  refine le_antisymm ?_ (hgt.2 h1_mem)
  have hmem := hgt.1
  rw [mem_nonPrimDegreeSet] at hmem
  obtain ⟨A, hA_nn, hnot_prim, j, hj, hdeg⟩ := hmem
  rw [← hdeg]
  set K := A.indexPrimitiveDegree j
  by_contra hlt
  have hK2 : 2 ≤ K := by omega
  have hK_univ : Hypermatrix.reachSet A K j = Finset.univ :=
    Hypermatrix.reachSet_indexPrimitiveDegree (by omega) hj
  have hS₁_ne_univ : Hypermatrix.supportStep A {j} ≠ Finset.univ := fun huniv ↦ by
    have hr1 : Hypermatrix.reachSet A 1 j = Finset.univ := by
      simpa [Hypermatrix.reachSet_succ, Hypermatrix.reachSet_zero] using huniv
    have hle1 := Hypermatrix.indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hj
      Nat.one_pos hr1
    omega
  have hS₁_ne_empty : Hypermatrix.supportStep A {j} ≠ ∅ := fun hemp ↦ by
    have hiter : ∀ t : ℕ, (Hypermatrix.supportStep A)^[t] (Hypermatrix.supportStep A {j}) = ∅ :=
      fun t ↦ by
        induction t with
        | zero => exact hemp
        | succ _ ih => rw [Function.iterate_succ_apply', ih, supportStep_empty_fin hm]
    have hbad : Hypermatrix.reachSet A K j = ∅ := by
      rw [Hypermatrix.reachSet_def, show K = (K - 1) + 1 by omega, Function.iterate_succ_apply]
      exact hiter (K - 1)
    exact Finset.notMem_empty j (hbad ▸ hK_univ ▸ Finset.mem_univ j)
  have hS₁_card : (Hypermatrix.supportStep A {j}).card = 1 := by
    have hpos := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS₁_ne_empty)
    have hlt2 := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS₁_ne_univ)
    rw [Finset.card_fin] at hlt2
    omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hS₁_card
  have hwj : w ≠ j := by
    intro rfl
    have hfix : ∀ t : ℕ, (Hypermatrix.supportStep A)^[t] {w} = {w} := fun t ↦ by
      induction t with
      | zero => rfl
      | succ _ ih => rw [Function.iterate_succ_apply', ih, hw_eq]
    have hc := congrArg Finset.card hK_univ
    rw [Hypermatrix.reachSet_def, hfix K, Finset.card_singleton, Finset.card_fin] at hc
    omega
  have huniv_jw : ({j, w} : Finset (Fin 2)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hwj.symm, Fintype.card_fin])
  by_cases hjT : j ∈ Hypermatrix.supportStep A {w}
  · by_cases hwT : w ∈ Hypermatrix.supportStep A {w}
    · have hM_nn : ∀ u v : Fin 2, 0 ≤ A.majorizationMatrix u v :=
        Hypermatrix.majorizationMatrix_nonneg_of_isNonneg hA_nn
      have hw_pos : 0 < A.majorizationMatrix w j :=
        (mem_supportStep_singleton_fin hm A j w).mp (hw_eq.symm ▸ Finset.mem_singleton_self w)
      have hjw_pos := (mem_supportStep_singleton_fin hm A w j).mp hjT
      have hww_pos := (mem_supportStep_singleton_fin hm A w w).mp hwT
      have hM_prim : A.majorizationMatrix.IsPrimitive := by
        refine ⟨hM_nn, 2, by decide, fun u v ↦ ?_⟩
        rw [sq, Matrix.mul_apply]
        have hu : u = j ∨ u = w := by
          simpa using (huniv_jw ▸ Finset.mem_univ u : u ∈ ({j, w} : Finset (Fin 2)))
        have hv : v = j ∨ v = w := by
          simpa using (huniv_jw ▸ Finset.mem_univ v : v ∈ ({j, w} : Finset (Fin 2)))
        refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (hM_nn u x) (hM_nn x v))
          ⟨w, Finset.mem_univ w, ?_⟩
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        exacts [mul_pos hjw_pos hw_pos, mul_pos hjw_pos hww_pos,
          mul_pos hww_pos hw_pos, mul_pos hww_pos hww_pos]
      exact hnot_prim (Hypermatrix.isPrimitive_of_isPrimitive_majorizationMatrix hm hA_nn hM_prim)
    · have hT_sub : Hypermatrix.supportStep A {w} ⊆ {j} := fun x hx ↦ by
        rcases Finset.mem_insert.mp (huniv_jw.symm ▸ Finset.mem_univ x) with rfl | hxw
        · exact Finset.mem_singleton_self x
        · exact absurd (Finset.mem_singleton.mp hxw ▸ hx) hwT
      have hcard_step : ∀ S : Finset (Fin 2), S.card ≤ 1 →
          (Hypermatrix.supportStep A S).card ≤ 1 := by
        intro S hS
        rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · rw [supportStep_empty_fin hm]
          exact Nat.zero_le 1
        · rw [Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hx, fun y hy ↦ Finset.card_le_one.mp hS y hy x hx⟩]
          rcases Finset.mem_insert.mp (huniv_jw.symm ▸ Finset.mem_univ x) with rfl | hxw
          · omega
          · rw [Finset.mem_singleton.mp hxw]
            exact (Finset.card_le_card hT_sub).trans (by simp)
      have hiter_le : ∀ t : ℕ, ((Hypermatrix.supportStep A)^[t] {j}).card ≤ 1 := fun t ↦ by
        induction t with
        | zero => simp
        | succ _ ih => rw [Function.iterate_succ_apply']; exact hcard_step _ ih
      have hc := hiter_le K
      rw [← Hypermatrix.reachSet_def, hK_univ, Finset.card_fin] at hc
      omega
  · have hT_sub : Hypermatrix.supportStep A {w} ⊆ {w} := fun x hx ↦ by
      rcases Finset.mem_insert.mp (huniv_jw.symm ▸ Finset.mem_univ x) with rfl | hxw
      · exact absurd hx hjT
      · exact hxw
    have hiter_w : ∀ t : ℕ, (Hypermatrix.supportStep A)^[t] {w} ⊆ {w} := fun t ↦ by
      induction t with
      | zero => exact Finset.Subset.rfl
      | succ _ ih =>
        rw [Function.iterate_succ_apply']
        exact (Hypermatrix.supportStep_mono ih).trans hT_sub
    have hsub_w : Hypermatrix.reachSet A K j ⊆ {w} := by
      rw [Hypermatrix.reachSet_def, show K = (K - 1) + 1 by omega, Function.iterate_succ_apply,
        hw_eq]
      exact hiter_w (K - 1)
    exact hwj (Finset.mem_singleton.mp (hsub_w (hK_univ ▸ Finset.mem_univ j))).symm

/-- Exact order-`2` evaluation for `3 ≤ n`: `maxNonPrimDegree 2 n = (n - 2)^2 + 2`. -/
theorem maxNonPrimDegree_two {n : ℕ} (hn : 3 ≤ n) :
    maxNonPrimDegree 2 n = (n - 2) ^ 2 + 2 := by
  rw [maxNonPrimDegree_two_eq, maxNonPrimMatrixExponent_eq hn]

/-- Exact integer polynomial evaluation of `maxNonPrimDegree 2 n` for `3 ≤ n`:
`(maxNonPrimDegree 2 n : ℤ) = n^2 - 4n + 6`. -/
theorem maxNonPrimDegree_two_int {n : ℕ} (hn : 3 ≤ n) :
    (maxNonPrimDegree 2 n : ℤ) = (n : ℤ) ^ 2 - 4 * (n : ℤ) + 6 := by
  rw [maxNonPrimDegree_two hn, Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  ring

/-- Boundary evaluation at `n = 2`: `maxNonPrimDegree 2 2 = 1`, whereas `2^2 - 4 * 2 + 6 = 2`. -/
theorem maxNonPrimDegree_two_two_ne_formula :
    maxNonPrimDegree 2 2 = 1 ∧ (maxNonPrimDegree 2 2 : ℤ) ≠ (2 : ℤ) ^ 2 - 4 * (2 : ℤ) + 6 := by
  have h1 := maxNonPrimDegree_eq_one_of_dim_two (le_refl 2)
  exact ⟨h1, by rw [h1]; norm_num⟩

end Papers.arxiv_1408_3457
