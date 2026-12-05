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

public import Papers.arxiv_1408_3457.BaseTensor
public import Papers.arxiv_1408_3457.IrreducibilityAndConjecture

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Extremal Index-Primitive Exponent of Non-Primitive Nonnegative Matrices

Formalization of the matrix non-primitive `j`-primitive exponent bound from Section 4
(`\label{pro46}` for `3 ≤ n`) of `arXiv:1408.3457v1`, proved
under standard Lean axioms:

1. Matrix non-primitive `j`-primitive exponent sets `nonPrimMatrixExponentAtSet n j`,
   `nonPrimMatrixExponentSet n`, and extremal invariant `maxNonPrimMatrixExponent n` (`r(2, n)`),
   together with nonemptiness (`1 ∈ nonPrimMatrixExponentAtSet n j` for `2 ≤ n`), the `2 ^ n - 1`
   upper bound via `Hypermatrix.ofMatrix`, and `IsGreatest` for `2 ≤ n`.
2. The extremal `n × n` nonnegative non-primitive matrix `extremalNonPrimMatrix n` (`M_2`),
   non-primitivity, `(n - 2)`-primitivity, and exact index-primitive degree `(n - 2) ^ 2 + 2` for
   `3 ≤ n`.
3. General upper bound `M.indexPrimitiveDegree j ≤ (n - 2) ^ 2 + 2` for every nonnegative
   non-primitive `j`-primitive `n × n` matrix (`3 ≤ n`), yielding `r(2, n) = (n - 2) ^ 2 + 2`.

## Main declarations

* `Papers.arxiv_1408_3457.nonPrimMatrixExponentAtSet`,
  `Papers.arxiv_1408_3457.nonPrimMatrixExponentSet`,
  `Papers.arxiv_1408_3457.maxNonPrimMatrixExponent`,
  `Papers.arxiv_1408_3457.one_mem_nonPrimMatrixExponentAtSet`,
  `Papers.arxiv_1408_3457.bddAbove_nonPrimMatrixExponentSet`,
  `Papers.arxiv_1408_3457.isGreatest_nonPrimMatrixExponentSet`
* `Papers.arxiv_1408_3457.extremalNonPrimMatrix`,
  `Papers.arxiv_1408_3457.extremalNonPrimMatrix_nonneg`,
  `Papers.arxiv_1408_3457.not_isPrimitive_extremalNonPrimMatrix`,
  `Papers.arxiv_1408_3457.isIndexPrimitive_extremalNonPrimMatrix`,
  `Papers.arxiv_1408_3457.indexPrimitiveDegree_extremalNonPrimMatrix`,
  `Papers.arxiv_1408_3457.nonPrim_matrix_indexPrimitiveDegree_le`,
  `Papers.arxiv_1408_3457.maxNonPrimMatrixExponent_eq`

## Source correspondence

* `arXiv:1408.3457v1`, Section 4:
  * Definitions of `R_j(2, n)` and `r(2, n)` -> `nonPrimMatrixExponentAtSet`,
    `nonPrimMatrixExponentSet`, `maxNonPrimMatrixExponent`, `isGreatest_nonPrimMatrixExponentSet`.
  * `\label{pro46}` (matrix part for `3 ≤ n`) -> `extremalNonPrimMatrix`,
    `not_isPrimitive_extremalNonPrimMatrix`, `isIndexPrimitive_extremalNonPrimMatrix`,
    `indexPrimitiveDegree_extremalNonPrimMatrix`, `nonPrim_matrix_indexPrimitiveDegree_le`,
    `maxNonPrimMatrixExponent_eq`.

## Formalization Notes

* In `arXiv:1408.3457v1`, `\label{pro46}` is stated under `n ≥ 2` as `r(2, n) = n^2 - 4n + 6`,
  which evaluates to `2` at `n = 2` whereas `r(2, 2) = 1`. The sharp matrix theorem
  `maxNonPrimMatrixExponent_eq` holds for all `3 ≤ n`, while `isGreatest_nonPrimMatrixExponentSet`
  holds for all `2 ≤ n`.
-/

public section

namespace Papers.arxiv_1408_3457

/-! ### Section 1: Non-primitive matrix exponent sets and extremal invariant -/

/-- Set of `j`-primitive exponents over `n × n` nonnegative non-primitive real matrices. -/
def nonPrimMatrixExponentAtSet (n : ℕ) (j : Fin n) : Set ℕ :=
  {k : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℝ,
    (∀ u v, 0 ≤ M u v) ∧ ¬ M.IsPrimitive ∧ M.IsIndexPrimitive j ∧
      M.indexPrimitiveDegree j = k}

/-- Definitional expansion of `nonPrimMatrixExponentAtSet`. -/
theorem nonPrimMatrixExponentAtSet_def (n : ℕ) (j : Fin n) :
    nonPrimMatrixExponentAtSet n j =
      {k : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℝ,
        (∀ u v, 0 ≤ M u v) ∧ ¬ M.IsPrimitive ∧ M.IsIndexPrimitive j ∧
          M.indexPrimitiveDegree j = k} := by
  rfl

/-- Membership characterization for `nonPrimMatrixExponentAtSet`. -/
@[simp, grind =]
theorem mem_nonPrimMatrixExponentAtSet {n : ℕ} {j : Fin n} {k : ℕ} :
    k ∈ nonPrimMatrixExponentAtSet n j ↔
      ∃ M : Matrix (Fin n) (Fin n) ℝ,
        (∀ u v, 0 ≤ M u v) ∧ ¬ M.IsPrimitive ∧ M.IsIndexPrimitive j ∧
          M.indexPrimitiveDegree j = k := by
  rfl

/-- Set of all `j`-primitive exponents over `n × n` nonnegative non-primitive real matrices. -/
def nonPrimMatrixExponentSet (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℝ,
    (∀ u v, 0 ≤ M u v) ∧ ¬ M.IsPrimitive ∧
      ∃ j : Fin n, M.IsIndexPrimitive j ∧ M.indexPrimitiveDegree j = k}

/-- Definitional expansion of `nonPrimMatrixExponentSet`. -/
theorem nonPrimMatrixExponentSet_def (n : ℕ) :
    nonPrimMatrixExponentSet n =
      {k : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℝ,
        (∀ u v, 0 ≤ M u v) ∧ ¬ M.IsPrimitive ∧
          ∃ j : Fin n, M.IsIndexPrimitive j ∧ M.indexPrimitiveDegree j = k} := by
  rfl

/-- Membership characterization for `nonPrimMatrixExponentSet`. -/
@[simp, grind =]
theorem mem_nonPrimMatrixExponentSet {n k : ℕ} :
    k ∈ nonPrimMatrixExponentSet n ↔
      ∃ M : Matrix (Fin n) (Fin n) ℝ,
        (∀ u v, 0 ≤ M u v) ∧ ¬ M.IsPrimitive ∧
          ∃ j : Fin n, M.IsIndexPrimitive j ∧ M.indexPrimitiveDegree j = k := by
  rfl

/-- `nonPrimMatrixExponentSet n` is the union of `nonPrimMatrixExponentAtSet n j` over `j`. -/
theorem nonPrimMatrixExponentSet_eq_iUnion (n : ℕ) :
    nonPrimMatrixExponentSet n = ⋃ j : Fin n, nonPrimMatrixExponentAtSet n j := by
  ext k
  simp only [mem_nonPrimMatrixExponentSet, Set.mem_iUnion, mem_nonPrimMatrixExponentAtSet]
  exact ⟨fun ⟨M, hnn, hnp, j, hj, hk⟩ ↦ ⟨j, M, hnn, hnp, hj, hk⟩,
    fun ⟨j, M, hnn, hnp, hj, hk⟩ ↦ ⟨M, hnn, hnp, j, hj, hk⟩⟩

/-- Extremal `j`-primitive exponent over `n × n` nonnegative non-primitive real matrices. -/
noncomputable def maxNonPrimMatrixExponent (n : ℕ) : ℕ :=
  sSup (nonPrimMatrixExponentSet n)

/-- Definitional expansion of `maxNonPrimMatrixExponent`. -/
theorem maxNonPrimMatrixExponent_def (n : ℕ) :
    maxNonPrimMatrixExponent n = sSup (nonPrimMatrixExponentSet n) := by
  rfl

/-- For `2 ≤ n` and `j : Fin n`, `1 ∈ nonPrimMatrixExponentAtSet n j`. -/
theorem one_mem_nonPrimMatrixExponentAtSet {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    1 ∈ nonPrimMatrixExponentAtSet n j := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ v ↦ if v = j then 1 else 0
  have hM_nn : ∀ u v : Fin n, 0 ≤ M u v := fun _ _ ↦ by
    dsimp [M]
    split_ifs <;> norm_num
  have hnontriv : Nontrivial (Fin n) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  obtain ⟨v, hvj⟩ := exists_ne j
  have hnot_prim : ¬ M.IsPrimitive := fun hprim ↦ by
    have hk : 0 < M.primitiveIndex := hprim.primitiveIndex_pos
    have hpos : 0 < (M ^ M.primitiveIndex) j v := hprim.pow_primitiveIndex_pos j v
    rw [show M.primitiveIndex = (M.primitiveIndex - 1) + 1 by omega, pow_succ,
      Matrix.mul_apply] at hpos
    have hzero : (∑ x : Fin n, (M ^ (M.primitiveIndex - 1)) j x * M x v) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [M, hvj]
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  have hpos1 : ∀ u : Fin n, 0 < (M ^ 1) u j := fun u ↦ by simp [M]
  have hj : M.IsIndexPrimitive j := ⟨hM_nn, 1, Nat.one_pos, hpos1⟩
  exact ⟨M, hM_nn, hnot_prim, hj,
    le_antisymm (Matrix.indexPrimitiveDegree_le_of_forall_pos hj Nat.one_pos hpos1)
      hj.indexPrimitiveDegree_pos⟩

/-- `nonPrimMatrixExponentSet n` is bounded above by `2 ^ n - 1`. -/
theorem bddAbove_nonPrimMatrixExponentSet (n : ℕ) :
    BddAbove (nonPrimMatrixExponentSet n) := by
  refine ⟨2 ^ n - 1, ?_⟩
  rintro k ⟨M, -, -, j, hj, rfl⟩
  have hj' : (Hypermatrix.ofMatrix M).IsIndexPrimitive j :=
    (Matrix.isIndexPrimitive_ofMatrix_iff M j).mpr hj
  rw [← Matrix.indexPrimitiveDegree_ofMatrix M j]
  simpa [Fintype.card_fin] using hj'.indexPrimitiveDegree_le_two_pow_sub_one (by decide : 1 ≤ 2)

/-- For `2 ≤ n`, `maxNonPrimMatrixExponent n` is the greatest element of
`nonPrimMatrixExponentSet n`. -/
theorem isGreatest_nonPrimMatrixExponentSet {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest (nonPrimMatrixExponentSet n) (maxNonPrimMatrixExponent n) := by
  have hne : (nonPrimMatrixExponentSet n).Nonempty := ⟨1, by
    rw [nonPrimMatrixExponentSet_eq_iUnion]
    exact Set.mem_iUnion.mpr
      ⟨⟨0, by omega⟩, one_mem_nonPrimMatrixExponentAtSet hn ⟨0, by omega⟩⟩⟩
  have hbdd := bddAbove_nonPrimMatrixExponentSet n
  rw [maxNonPrimMatrixExponent_def]
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hk ↦ le_csSup hbdd hk⟩

/-! ### Section 2: Extremal matrix `M_2` and exact bound for `3 ≤ n` -/

/-- Extremal `n × n` nonnegative non-primitive matrix `M_2`: top-left `(n - 1) × (n - 1)` block
is `(Matrix.wielandtMatrix (n - 1))ᵀ`, entry `(n - 1, n - 2)` is `1`, and all other entries in
row `n - 1` and column `n - 1` vanish. -/
def extremalNonPrimMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if hi : i.val < n - 1 then
      if hj : j.val < n - 1 then Matrix.wielandtMatrix (n - 1) ⟨j.val, hj⟩ ⟨i.val, hi⟩ else 0
    else if j.val + 2 = n then 1 else 0

/-- Definitional expansion of `extremalNonPrimMatrix`. -/
theorem extremalNonPrimMatrix_def (n : ℕ) :
    extremalNonPrimMatrix n = Matrix.of fun i j : Fin n ↦
      if hi : i.val < n - 1 then
        if hj : j.val < n - 1 then Matrix.wielandtMatrix (n - 1) ⟨j.val, hj⟩ ⟨i.val, hi⟩ else 0
      else if j.val + 2 = n then 1 else 0 := by
  rfl

/-- Pointwise entry evaluation of `extremalNonPrimMatrix`. -/
@[simp, grind =]
theorem extremalNonPrimMatrix_apply (n : ℕ) (i j : Fin n) :
    extremalNonPrimMatrix n i j =
      if hi : i.val < n - 1 then
        if hj : j.val < n - 1 then Matrix.wielandtMatrix (n - 1) ⟨j.val, hj⟩ ⟨i.val, hi⟩ else 0
      else if j.val + 2 = n then 1 else 0 := by
  rfl

/-- Every entry of `extremalNonPrimMatrix n` is nonnegative. -/
theorem extremalNonPrimMatrix_nonneg {n : ℕ} (i j : Fin n) :
    0 ≤ extremalNonPrimMatrix n i j := by
  rw [extremalNonPrimMatrix_apply]
  split_ifs with hi hj
  exacts [Matrix.wielandtMatrix_nonneg (n - 1) ⟨j.val, hj⟩ ⟨i.val, hi⟩,
    le_rfl, zero_le_one, le_rfl]

private lemma extremalNonPrimMatrix_pow_blocks {n : ℕ} (hn : 3 ≤ n) :
    ∀ {k : ℕ}, 1 ≤ k →
      (∀ i : Fin n, (extremalNonPrimMatrix n ^ k) i ⟨n - 1, by omega⟩ = 0) ∧
      (∀ (i j : Fin n) (hi : i.val < n - 1) (hj : j.val < n - 1),
        (extremalNonPrimMatrix n ^ k) i j =
          (Matrix.wielandtMatrix (n - 1) ^ k) ⟨j.val, hj⟩ ⟨i.val, hi⟩) ∧
      (∀ (j : Fin n) (hj : j.val < n - 1),
        (extremalNonPrimMatrix n ^ k) ⟨n - 1, by omega⟩ j =
          (Matrix.wielandtMatrix (n - 1) ^ (k - 1)) ⟨j.val, hj⟩ ⟨n - 2, by omega⟩) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨fun i ↦ ?_, fun i j hi hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [pow_one, extremalNonPrimMatrix_apply]
      have hne : (⟨n - 1, by omega⟩ : Fin n).val + 2 ≠ n := by dsimp; omega
      simp [hne]
    · rw [pow_one, pow_one, extremalNonPrimMatrix_apply]
      simp [hi, hj]
    · rw [pow_one, Nat.sub_self, pow_zero, extremalNonPrimMatrix_apply, Matrix.one_apply]
      have heq : (⟨j.val, hj⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ ↔ j.val + 2 = n := by
        rw [Fin.ext_iff]
        dsimp
        omega
      simp [heq]
  | succ k _ ih =>
    obtain ⟨ih_last, ih_top, -⟩ := ih
    refine ⟨fun i ↦ ?_, fun i j hi hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by rw [ih_last x, mul_zero]
    · rw [pow_succ', Matrix.mul_apply, pow_succ, Matrix.mul_apply]
      have hord : (n - 1) + 1 = n := by omega
      rw [← Equiv.sum_comp (finCongr hord), Fin.sum_univ_castSucc]
      have hzero : extremalNonPrimMatrix n i (finCongr hord (Fin.last (n - 1))) = 0 := by
        rw [extremalNonPrimMatrix_apply]
        simp [hi]
      rw [hzero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change extremalNonPrimMatrix n i ⟨y.val, by omega⟩ *
          (extremalNonPrimMatrix n ^ k) ⟨y.val, by omega⟩ j = _
      rw [extremalNonPrimMatrix_apply]
      simp only [hi, y.isLt, ↓reduceDIte, ih_top ⟨y.val, by omega⟩ j y.isLt hj, mul_comm]
    · rw [pow_succ', Matrix.mul_apply, Nat.add_sub_cancel,
        Finset.sum_eq_single (⟨n - 2, by omega⟩ : Fin n)]
      · rw [extremalNonPrimMatrix_apply]
        have hnot : ¬ (⟨n - 1, by omega⟩ : Fin n).val < n - 1 := by simp
        have h2 : (⟨n - 2, by omega⟩ : Fin n).val + 2 = n := by dsimp; omega
        simp only [hnot, ↓reduceDIte, h2, ↓reduceIte, one_mul]
        exact ih_top ⟨n - 2, by omega⟩ j (by dsimp; omega) hj
      · intro x _ hx_ne
        rw [extremalNonPrimMatrix_apply]
        have hx2 : x.val + 2 ≠ n := fun h ↦ hx_ne (Fin.ext (by dsimp; omega))
        simp [hx2]
      · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For `3 ≤ n`, `extremalNonPrimMatrix n` is not primitive. -/
theorem not_isPrimitive_extremalNonPrimMatrix {n : ℕ} (hn : 3 ≤ n) :
    ¬ (extremalNonPrimMatrix n).IsPrimitive := by
  rintro ⟨-, k, hk, hpos⟩
  have hzero := (extremalNonPrimMatrix_pow_blocks hn hk).1 ⟨0, by omega⟩
  exact absurd (hzero ▸ hpos ⟨0, by omega⟩ ⟨n - 1, by omega⟩) (lt_irrefl 0)

private lemma extremalNonPrimMatrix_pow_col_pos {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    0 < (extremalNonPrimMatrix n ^ ((n - 2) ^ 2 + 2)) u ⟨n - 2, by omega⟩ := by
  set K := (n - 2) ^ 2 + 2
  have hW_prim := Matrix.isPrimitive_wielandtMatrix (by omega : 2 ≤ n - 1)
  have hW_exp : (Matrix.wielandtMatrix (n - 1)).primitiveIndex = (n - 2) ^ 2 + 1 := by
    simpa [show n - 1 - 1 = n - 2 by omega] using
      primitiveIndex_wielandtMatrix_eq (n := n - 1) (by omega)
  obtain ⟨-, htop, hbot⟩ := extremalNonPrimMatrix_pow_blocks hn (by dsimp [K]; omega : 1 ≤ K)
  by_cases hu : u.val < n - 1
  · rw [htop u ⟨n - 2, by omega⟩ hu (by dsimp; omega)]
    exact hW_prim.pow_pos_of_primitiveIndex_le (by omega) ⟨n - 2, by omega⟩ ⟨u.val, hu⟩
  · rw [show u = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
      hbot ⟨n - 2, by omega⟩ (by dsimp; omega)]
    exact hW_prim.pow_pos_of_primitiveIndex_le (by omega) ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩

/-- For `3 ≤ n`, `extremalNonPrimMatrix n` is `(n - 2)`-primitive. -/
theorem isIndexPrimitive_extremalNonPrimMatrix {n : ℕ} (hn : 3 ≤ n) :
    (extremalNonPrimMatrix n).IsIndexPrimitive ⟨n - 2, by omega⟩ :=
  ⟨extremalNonPrimMatrix_nonneg, (n - 2) ^ 2 + 2, by omega,
    extremalNonPrimMatrix_pow_col_pos hn⟩

/-- For `3 ≤ n`, `(extremalNonPrimMatrix n).indexPrimitiveDegree ⟨n - 2, _⟩ = (n - 2) ^ 2 + 2`. -/
theorem indexPrimitiveDegree_extremalNonPrimMatrix {n : ℕ} (hn : 3 ≤ n) :
    (extremalNonPrimMatrix n).indexPrimitiveDegree ⟨n - 2, by omega⟩ = (n - 2) ^ 2 + 2 := by
  have hj := isIndexPrimitive_extremalNonPrimMatrix hn
  apply le_antisymm
  · exact Matrix.indexPrimitiveDegree_le_of_forall_pos hj (by omega)
      (extremalNonPrimMatrix_pow_col_pos hn)
  · by_contra hlt
    set k := (extremalNonPrimMatrix n).indexPrimitiveDegree ⟨n - 2, by omega⟩
    have hk_pos : 0 < k := hj.indexPrimitiveDegree_pos
    have hk_col : ∀ u : Fin n, 0 < (extremalNonPrimMatrix n ^ k) u ⟨n - 2, by omega⟩ :=
      hj.pow_indexPrimitiveDegree_pos
    have h_ofM_nn : (Hypermatrix.ofMatrix (extremalNonPrimMatrix n)).IsNonneg :=
      (Hypermatrix.isNonneg_ofMatrix_iff _).mpr extremalNonPrimMatrix_nonneg
    have h_univ_k :
        Hypermatrix.reachSet (Hypermatrix.ofMatrix (extremalNonPrimMatrix n)) k
          ⟨n - 2, by omega⟩ = Finset.univ := by
      rw [(Hypermatrix.isMajorizationSupported_two _).reachSet_eq (le_refl 2) h_ofM_nn hk_pos
        ⟨n - 2, by omega⟩, Hypermatrix.majorizationMatrix_ofMatrix]
      exact Finset.eq_univ_iff_forall.mpr fun u ↦
        (Matrix.mem_reachSet_iff _ k ⟨n - 2, by omega⟩ u).mpr (hk_col u)
    have h_univ_pred := Hypermatrix.reachSet_eq_univ_of_le (by decide : 1 ≤ 2) hk_pos h_univ_k
      (by omega : k ≤ (n - 2) ^ 2 + 1)
    have hmem_pred :
        (⟨n - 1, by omega⟩ : Fin n) ∈
          (extremalNonPrimMatrix n).reachSet ((n - 2) ^ 2 + 1) ⟨n - 2, by omega⟩ := by
      rw [← Hypermatrix.majorizationMatrix_ofMatrix (extremalNonPrimMatrix n),
        ← (Hypermatrix.isMajorizationSupported_two _).reachSet_eq (le_refl 2) h_ofM_nn
          (Nat.succ_pos _) ⟨n - 2, by omega⟩, h_univ_pred]
      exact Finset.mem_univ _
    have hpos_last :
        0 < (extremalNonPrimMatrix n ^ ((n - 2) ^ 2 + 1)) ⟨n - 1, by omega⟩
          ⟨n - 2, by omega⟩ :=
      (Matrix.mem_reachSet_iff _ _ _ _).mp hmem_pred
    rw [(extremalNonPrimMatrix_pow_blocks hn (by omega : 1 ≤ (n - 2) ^ 2 + 1)).2.2
      ⟨n - 2, by omega⟩ (by dsimp; omega), Nat.add_sub_cancel] at hpos_last
    have hzero :
        (Matrix.wielandtMatrix (n - 1) ^ ((n - 2) ^ 2)) ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩ =
          0 := by
      simpa [show n - 1 - 1 = n - 2 by omega] using
        Matrix.wielandtMatrix_pow_sq_sub_one_apply_last (n := n - 1) (by omega : 2 ≤ n - 1)
    rw [hzero] at hpos_last
    exact lt_irrefl 0 hpos_last

private lemma exists_walk_vertices_of_pow_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ u v, 0 ≤ M u v) :
    ∀ {t : ℕ} {u v : Fin n}, 0 < (M ^ t) u v →
      ∃ f : Fin (t + 1) → Fin n, f 0 = u ∧ f (Fin.last t) = v ∧
        ∀ i : Fin t, 0 < M (f i.castSucc) (f i.succ)
  | 0, u, _, hpos => by
    rw [pow_zero, Matrix.one_apply] at hpos
    split_ifs at hpos with huv
    exacts [⟨fun _ ↦ u, rfl, huv, fun i ↦ Fin.elim0 i⟩, absurd hpos (lt_irrefl 0)]
  | t + 1, u, v, hpos => by
    rw [pow_succ, Matrix.mul_apply] at hpos
    obtain ⟨w, -, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have h1 := lt_of_le_of_ne (Matrix.pow_apply_nonneg hM t u w) (left_ne_zero_of_mul hmul).symm
    have h2 := lt_of_le_of_ne (hM w v) (right_ne_zero_of_mul hmul).symm
    obtain ⟨g, hg0, hglast, hstep⟩ := exists_walk_vertices_of_pow_pos hM h1
    refine ⟨Fin.snoc g v, by simpa using hg0, by simp, fun i ↦ Fin.lastCases ?_ (fun r ↦ ?_) i⟩
    · simpa [Fin.snoc_castSucc, Fin.snoc_last, hglast] using h2
    · simpa [Fin.snoc_castSucc, ← Fin.castSucc_succ] using hstep r

private lemma pow_pos_of_walk_vertices {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ u v, 0 ≤ M u v) :
    ∀ {t : ℕ} (f : Fin (t + 1) → Fin n),
      (∀ i : Fin t, 0 < M (f i.castSucc) (f i.succ)) → 0 < (M ^ t) (f 0) (f (Fin.last t))
  | 0, _, _ => by simp
  | t + 1, f, hstep => by
    have ih := pow_pos_of_walk_vertices hM (Fin.init f) fun i ↦ by
      simpa [Fin.init, Fin.castSucc_succ] using hstep i.castSucc
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM t _ x) (hM x _))
      ⟨f (Fin.last t).castSucc, Finset.mem_univ _,
        mul_pos (by simpa [Fin.init] using ih) (hstep (Fin.last t))⟩

/-- Upper bound on the `j`-primitive degree of any nonnegative non-primitive `j`-primitive
`n × n` matrix for `3 ≤ n`: `M.indexPrimitiveDegree j ≤ (n - 2) ^ 2 + 2`. -/
theorem nonPrim_matrix_indexPrimitiveDegree_le {n : ℕ} (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hnot_prim : ¬ M.IsPrimitive) {j : Fin n}
    (hj : M.IsIndexPrimitive j) :
    M.indexPrimitiveDegree j ≤ (n - 2) ^ 2 + 2 := by
  classical
  have hM_nn : ∀ u v : Fin n, 0 ≤ M u v := hj.1
  set K := M.indexPrimitiveDegree j
  have hK_pos : 0 < K := hj.indexPrimitiveDegree_pos
  have hK_col : ∀ u : Fin n, 0 < (M ^ K) u j := hj.pow_indexPrimitiveDegree_pos
  let V₁ : Finset (Fin n) := Finset.univ.filter fun v ↦ ∃ t : ℕ, 0 < (M ^ t) j v
  have hj_mem : j ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, 0, by simp⟩
  have hV₁_closed : ∀ {x y : Fin n} (r : ℕ), x ∈ V₁ → 0 < (M ^ r) x y → y ∈ V₁ := by
    intro x y r hx hxy
    obtain ⟨t, htx⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, t + r, ?_⟩
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn t j z)
        (Matrix.pow_apply_nonneg hM_nn r z y))
      ⟨x, Finset.mem_univ x, mul_pos htx hxy⟩
  have hV₁_ne_univ : V₁ ≠ Finset.univ := fun huniv ↦ by
    have hMirr : M.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_exists_pow_pos hM_nn]
      intro u v
      obtain ⟨t, htv⟩ := (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ v)).2
      refine ⟨K + t, by omega, ?_⟩
      rw [pow_add, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn K u z)
          (Matrix.pow_apply_nonneg hM_nn t z v))
        ⟨j, Finset.mem_univ j, mul_pos (hK_col u) htv⟩
    exact hnot_prim
      ((matrix_isPrimitive_fin_iff_isIrreducible_and_exists_isIndexPrimitive (by omega) M).mpr
        ⟨hMirr, j, hj⟩)
  set s := V₁.card
  have hs1 : 1 ≤ s := Finset.one_le_card.mpr ⟨j, hj_mem⟩
  have hs_ub : s ≤ n - 1 := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hV₁_ne_univ)
    rw [Finset.card_fin] at hlt
    omega
  let M₁ : Matrix V₁ V₁ ℝ := M.submatrix Subtype.val Subtype.val
  have hM₁_nn : ∀ x y : V₁, 0 ≤ M₁ x y := fun x y ↦ hM_nn x.1 y.1
  have hM₁_pow : ∀ (r : ℕ) (x y : V₁), (M₁ ^ r) x y = (M ^ r) x.1 y.1 := fun r ↦ by
    induction r with
    | zero =>
      intro x y
      rcases eq_or_ne x y with rfl | hne
      · simp
      · have hne_val : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
        simp [hne, hne_val]
    | succ r ih =>
      intro x y
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      simp_rw [ih]
      change (∑ z : V₁, (M ^ r) x.1 z.1 * M z.1 y.1) = _
      rw [Finset.sum_coe_sort V₁ (fun z ↦ (M ^ r) x.1 z * M z y.1)]
      exact Finset.sum_subset (Finset.subset_univ V₁) fun z _ hz ↦ by
        have hnp : ¬ 0 < (M ^ r) x.1 z := fun hp ↦ hz (hV₁_closed r x.2 hp)
        rw [le_antisymm (not_lt.mp hnp) (Matrix.pow_apply_nonneg hM_nn r x.1 z), zero_mul]
  have hstep_in_V₁ : ∀ x ∈ V₁, ∃ y ∈ V₁, 0 < M x y := fun x hx ↦ by
    have hposK : 0 < (M ^ K) x j := hK_col x
    rw [show K = 1 + (K - 1) by omega, pow_add, pow_one, Matrix.mul_apply] at hposK
    obtain ⟨y, -, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hposK.ne'
    have hxy := lt_of_le_of_ne (hM_nn x y) (left_ne_zero_of_mul hmul).symm
    exact ⟨y, hV₁_closed 1 hx (by simpa using hxy), hxy⟩
  have hwalk_in_V₁ : ∀ (m : ℕ) {x : Fin n}, x ∈ V₁ → ∃ y ∈ V₁, 0 < (M ^ m) x y := fun m ↦ by
    induction m with
    | zero => exact fun hx ↦ ⟨_, hx, by simp⟩
    | succ m ih =>
      intro x hx
      obtain ⟨w, hw, hxw⟩ := ih hx
      obtain ⟨y, hy, hwy⟩ := hstep_in_V₁ w hw
      refine ⟨y, hy, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn m x z) (hM_nn z y))
        ⟨w, Finset.mem_univ w, mul_pos hxw hwy⟩
  have hreach_ns : ∀ u : Fin n, ∃ w ∈ V₁, 0 < (M ^ (n - s)) u w := fun u ↦ by
    have hex : ∃ t : ℕ, ∃ v ∈ V₁, 0 < (M ^ t) u v := ⟨K, j, hj_mem, hK_col u⟩
    set d := Nat.find hex
    obtain ⟨v, hv_mem, huv⟩ := Nat.find_spec hex
    have hd_le : d ≤ n - s := by
      obtain ⟨f, hf0, hflast, hfstep⟩ := exists_walk_vertices_of_pow_pos hM_nn huv
      have hmaps : Set.MapsTo (fun i : Fin d ↦ f i.castSucc)
          ↑(Finset.univ : Finset (Fin d)) ↑(Finset.univ \ V₁) := by
        intro i _
        rw [Finset.mem_coe, Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
        let g : Fin (i.val + 1) → Fin n := fun r ↦ f ⟨r.val, by omega⟩
        have hg_pos := pow_pos_of_walk_vertices hM_nn g fun r ↦ hfstep ⟨r.val, by omega⟩
        have hg0 : g 0 = u := hf0
        have hgl : g (Fin.last i.val) = f i.castSucc := rfl
        rw [hg0, hgl] at hg_pos
        have hmin := Nat.find_min' hex ⟨f i.castSucc, hmem, hg_pos⟩
        omega
      have hinj :
          Set.InjOn (fun i : Fin d ↦ f i.castSucc) ↑(Finset.univ : Finset (Fin d)) := by
        intro a ha b hb hab
        by_contra hne
        wlog hlt : a.val < b.val generalizing a b
        · exact this hb ha hab.symm (Ne.symm hne)
            (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (Fin.val_ne_of_ne hne)))
        set len := d - (b.val - a.val)
        let g : Fin (len + 1) → Fin n := fun r ↦
          if r.val ≤ a.val then f ⟨r.val, by omega⟩ else f ⟨r.val + (b.val - a.val), by omega⟩
        have hg_step : ∀ r : Fin len, 0 < M (g r.castSucc) (g r.succ) := fun r ↦ by
          by_cases hr : r.val < a.val
          · let r' : Fin d := ⟨r.val, by omega⟩
            have heq1 : g r.castSucc = f r'.castSucc := by dsimp [g]; simp [hr.le]; rfl
            have heq2 : g r.succ = f r'.succ := by dsimp [g]; simp [hr]; rfl
            rw [heq1, heq2]
            exact hfstep r'
          · by_cases hra : r.val = a.val
            · have hr2 : ¬ r.val + 1 ≤ a.val := by omega
              have heq1 : g r.castSucc = f b.castSucc := by
                dsimp [g]
                simp only [hra, le_rfl, ↓reduceIte]
                exact hab
              have heq2 : g r.succ = f b.succ := by
                dsimp [g]
                simp only [hr2, ↓reduceIte]
                exact congrArg f (Fin.ext (by dsimp; omega))
              rw [heq1, heq2]
              exact hfstep b
            · have hr1 : ¬ r.val ≤ a.val := by omega
              have hr2 : ¬ r.val + 1 ≤ a.val := by omega
              let r' : Fin d := ⟨r.val + (b.val - a.val), by omega⟩
              have heq1 : g r.castSucc = f r'.castSucc := by
                dsimp [g]
                simp only [hr1, ↓reduceIte]
                rfl
              have heq2 : g r.succ = f r'.succ := by
                dsimp [g]
                simp only [hr2, ↓reduceIte]
                exact congrArg f (Fin.ext (by dsimp [r']; omega))
              rw [heq1, heq2]
              exact hfstep r'
        have hg0 : g 0 = u := by simp [g, hf0]
        have hglast : g (Fin.last len) = v := by
          have hnot : ¬ len ≤ a.val := by dsimp [len]; omega
          dsimp [g]
          simp only [hnot, ↓reduceIte]
          rw [show (⟨len + (b.val - a.val), _⟩ : Fin (d + 1)) = Fin.last d from
            Fin.ext (by dsimp [len]; omega)]
          exact hflast
        have hg_pos := pow_pos_of_walk_vertices hM_nn g hg_step
        rw [hg0, hglast] at hg_pos
        have hmin := Nat.find_min' hex ⟨v, hv_mem, hg_pos⟩
        omega
      have hcard := Finset.card_le_card_of_injOn (fun i : Fin d ↦ f i.castSucc) hmaps hinj
      rw [Finset.card_fin, Finset.card_sdiff_of_subset (Finset.subset_univ V₁), Finset.card_fin]
        at hcard
      exact hcard
    obtain ⟨w, hw_mem, hvw⟩ := hwalk_in_V₁ (n - s - d) hv_mem
    refine ⟨w, hw_mem, ?_⟩
    rw [show n - s = d + (n - s - d) by omega, pow_add, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn d u z)
        (Matrix.pow_apply_nonneg hM_nn _ z w))
      ⟨v, Finset.mem_univ v, mul_pos huv hvw⟩
  rcases eq_or_lt_of_le hs1 with hs_eq1 | hs2
  · have hV₁_eq : V₁ = {j} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj_mem, fun x hx ↦ Finset.card_le_one.mp (by omega : V₁.card ≤ 1) x hx j hj_mem⟩
    have hcol : ∀ u : Fin n, 0 < (M ^ (n - 1)) u j := fun u ↦ by
      obtain ⟨w, hw_mem, huw⟩ := hreach_ns u
      obtain rfl : w = j := Finset.mem_singleton.mp (hV₁_eq ▸ hw_mem)
      simpa [← hs_eq1] using huw
    refine (Matrix.indexPrimitiveDegree_le_of_forall_pos hj (by omega) hcol).trans ?_
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
    nlinarith
  · let j₁ : V₁ := ⟨j, hj_mem⟩
    have hne_V₁ : Nonempty V₁ := ⟨j₁⟩
    have hM₁_primAt : M₁.IsIndexPrimitive j₁ :=
      ⟨hM₁_nn, K, hK_pos, fun x ↦ by rw [hM₁_pow K x j₁]; exact hK_col x.1⟩
    have hM₁_irr : M₁.IsIrreducible := by
      rw [Matrix.isIrreducible_iff_exists_pow_pos hM₁_nn]
      intro x y
      obtain ⟨t, hty⟩ := (Finset.mem_filter.mp y.2).2
      refine ⟨K + t, by omega, ?_⟩
      rw [hM₁_pow (K + t) x y, pow_add, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn K x.1 z)
          (Matrix.pow_apply_nonneg hM_nn t z y.1))
        ⟨j, Finset.mem_univ j, mul_pos (hK_col x.1) hty⟩
    have hM₁_prim : M₁.IsPrimitive :=
      (Matrix.isPrimitive_iff_isIrreducible_and_exists_isIndexPrimitive M₁).mpr
        ⟨hM₁_irr, j₁, hM₁_primAt⟩
    set L := (s - 1) ^ 2 + 1
    have hL_pos : ∀ w : V₁, 0 < (M ^ L) w.1 j := fun w ↦ by
      rw [← hM₁_pow L w j₁]
      exact hM₁_prim.pow_pos_of_primitiveIndex_le
        (by simpa [L, Fintype.card_coe] using hM₁_prim.primitiveIndex_le_sq_sub_one_add_one) w j₁
    have hcol : ∀ u : Fin n, 0 < (M ^ ((n - s) + L)) u j := fun u ↦ by
      obtain ⟨w, hw_mem, huw⟩ := hreach_ns u
      rw [pow_add, Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hM_nn (n - s) u z)
          (Matrix.pow_apply_nonneg hM_nn L z j))
        ⟨w, Finset.mem_univ w, mul_pos huw (hL_pos ⟨w, hw_mem⟩)⟩
    refine (Matrix.indexPrimitiveDegree_le_of_forall_pos hj (by dsimp [L]; omega) hcol).trans ?_
    dsimp only [L]
    zify [show s ≤ n by omega, show 1 ≤ s by omega, show 1 ≤ n by omega, show 2 ≤ n by omega]
      at hs2 hs_ub hn ⊢
    nlinarith

/-- Exact maximal `j`-primitive exponent over `n × n` nonnegative non-primitive real matrices for
`3 ≤ n`: `maxNonPrimMatrixExponent n = (n - 2) ^ 2 + 2`. -/
theorem maxNonPrimMatrixExponent_eq {n : ℕ} (hn : 3 ≤ n) :
    maxNonPrimMatrixExponent n = (n - 2) ^ 2 + 2 := by
  have hgt := isGreatest_nonPrimMatrixExponentSet (by omega : 2 ≤ n)
  have hmem : (n - 2) ^ 2 + 2 ∈ nonPrimMatrixExponentSet n :=
    ⟨extremalNonPrimMatrix n, extremalNonPrimMatrix_nonneg,
      not_isPrimitive_extremalNonPrimMatrix hn, ⟨n - 2, by omega⟩,
      isIndexPrimitive_extremalNonPrimMatrix hn, indexPrimitiveDegree_extremalNonPrimMatrix hn⟩
  refine le_antisymm ?_ (hgt.2 hmem)
  obtain ⟨M, -, hnp, j, hj, hdeg⟩ := hgt.1
  rw [← hdeg]
  exact nonPrim_matrix_indexPrimitiveDegree_le hn hnp hj

end Papers.arxiv_1408_3457
