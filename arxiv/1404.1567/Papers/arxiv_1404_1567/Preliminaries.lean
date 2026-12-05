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

public import PaperLib.LinearAlgebra.NonnegativeTensor.DegreeBound

/-!
# Exponent Sets and Preliminaries for Nonnegative Primitive Tensors (`arXiv:1404.1567v1`)

Formalization (under standard Lean axioms) of Section 1 (introductory definitions and the
Yuan–He–You upper bound with low-dimensional sharpness) and Section 2 (preliminaries on
hypermatrices, Shao's general product, primitivity, associated reversed digraphs, and
$j$-primitivity) of Zilong He, Pingzhi Yuan, and Lihua You, *On the exponent set of nonnegative
primitive tensors* (`main.tex`, `arXiv:1404.1567v1`), built over
`PaperLib.LinearAlgebra.NonnegativeTensor`.

## Main declarations

All paper-specific declarations live in `namespace Papers.arxiv_1404_1567`:

* **Matrix and hypermatrix exponent sets (`Section 1`)**:
  `matrix_isLeast_primitiveIndex`, `matrixExponentSet`, `matrixExponentSet_def`,
  `mem_matrixExponentSet_iff`, `matrixExponentSet_subset_Icc`, `exponentSet`, `exponentSet_def`,
  `mem_exponentSet_iff`, `exponentSet_two_eq_matrixExponentSet`.
* **`IsLeast` characterizations of primitive and $j$-primitive degrees (`Section 2`)**:
  `isLeast_primitiveDegree_changMap`, `isLeast_primitiveDegree_isEssentiallyPositive_shaoPow`,
  `isLeast_primitiveDegree_majorizationMatrix_shaoPow_pos`,
  `isLeast_indexPrimitiveDegree_majorizationMatrix_shaoPow_pos`.
* **Associated reversed digraph and out-degree properties (`Section 2`)**:
  `supportDigraph_reverse_adj_iff_ne_zero`, `outDegree_and_outNeighborSet_of_isPrimitive`,
  `outNeighborSet_and_outDegree_allOnesTensor_fin_one`.
* **Upper bound and $n \in \{1, 2\}$ sharpness (`Section 1`)**:
  `exponentSet_subset_Icc`, `one_mem_exponentSet`, `one_mem_exponentSet_one`,
  `sq_sub_one_add_one_mem_exponentSet_one`, `exponentSet_one_eq_Icc`, `wielandtFinTwo`,
  `isNonneg_wielandtFinTwo`, `majorizationMatrix_wielandtFinTwo`, `isPrimitive_wielandtFinTwo`,
  `primitiveDegree_wielandtFinTwo`, `two_mem_exponentSet_two`,
  `sq_sub_one_add_one_mem_exponentSet_two`, `exponentSet_two_dim_eq_Icc`.

## Source correspondence

Coverage of `main.tex` lines 80–203:
* Section 1 (`lines 81–90`, primitive matrices, $\gamma(A)$, $E_n$, and Wielandt's inclusion
  $E_n \subseteq [1, (n - 1)^2 + 1]^o$): `Matrix.IsPrimitive`, `Matrix.primitiveIndex`,
  `matrix_isLeast_primitiveIndex`, `matrixExponentSet`, `matrixExponentSet_subset_Icc`.
* Section 1, Theorem 1.1 (`lines 105–107`) and $E(m, n)$ (`lines 111–114`):
  `Hypermatrix.IsPrimitive.primitiveDegree_le_sq_sub_one_add_one`, `exponentSet`,
  `exponentSet_two_eq_matrixExponentSet`, `exponentSet_subset_Icc`,
  `sq_sub_one_add_one_mem_exponentSet_one`, `sq_sub_one_add_one_mem_exponentSet_two`
  (complementing the $n \ge 3$ Wielandt hypermatrix construction in `WielandtTensor`).
* Section 2 (`lines 126–132`, hypermatrices, majorization matrix $M(\mathbb{A})$, Shao's general
  product, and associativity): `Hypermatrix`, `Hypermatrix.majorizationMatrix`,
  `Hypermatrix.generalMulTensor`, `Hypermatrix.generalMulTensor_assoc`.
* Section 2, Definition 2.1 (`lines 136–138`): `Hypermatrix.changMap`, `Hypermatrix.IsPrimitive`,
  `Hypermatrix.primitiveDegree`, `isLeast_primitiveDegree_changMap`.
* Section 2, Proposition 2.2 (`lines 141–144`):
  `Hypermatrix.isPrimitive_iff_exists_shaoPow_isEssentiallyPositive`,
  `isLeast_primitiveDegree_isEssentiallyPositive_shaoPow`.
* Section 2, Proposition 2.3 (`lines 148–150`):
  `Hypermatrix.isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos`,
  `isLeast_primitiveDegree_majorizationMatrix_shaoPow_pos`.
* Section 2, Definition 2.4 and associated reversed digraph (`lines 167–179`): `Digraph.reverse`,
  `Matrix.supportDigraph`, `Matrix.supportDigraph_transpose`,
  `supportDigraph_reverse_adj_iff_ne_zero`.
* Section 2, Proposition 2.5 (`lines 183–190`): `Hypermatrix.IsPrimitive.one_le_outDegree`,
  `Hypermatrix.IsPrimitive.outNeighborSet_ne_singleton`,
  `Hypermatrix.IsPrimitive.exists_two_le_outDegree`, `outDegree_and_outNeighborSet_of_isPrimitive`
  (with explicit dimension hypothesis $n \ge 2$), and
  `outNeighborSet_and_outDegree_allOnesTensor_fin_one` ($n = 1$ boundary case).
* Section 2, Definition 2.6 and Proposition 2.7 (`lines 195–202`): `Hypermatrix.IsIndexPrimitive`,
  `Hypermatrix.indexPrimitiveDegree`,
  `isLeast_indexPrimitiveDegree_majorizationMatrix_shaoPow_pos`,
  `Hypermatrix.primitiveDegree_eq_sup_indexPrimitiveDegree`.
-/

public section

namespace Papers.arxiv_1404_1567

section MatrixExponentSet

/-- For a primitive square real matrix `A` on a finite index type `V`, `A.primitiveIndex` is
the least positive integer `k` such that `A ^ k` is entrywise strictly positive. -/
theorem matrix_isLeast_primitiveIndex {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsPrimitive) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ i j : V, 0 < (A ^ k) i j} A.primitiveIndex :=
  ⟨⟨hA.primitiveIndex_pos, hA.pow_primitiveIndex_pos⟩,
    fun _ ⟨hk, hpos⟩ ↦ Matrix.primitiveIndex_le hk hpos⟩

/-- The primitive exponent set $E_n$ of $n \times n$ nonnegative primitive real matrices. -/
@[expose] def matrixExponentSet (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveIndex = k}

/-- Definitional unfolding of `matrixExponentSet`. -/
theorem matrixExponentSet_def (n : ℕ) :
    matrixExponentSet n =
      {k : ℕ | ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveIndex = k} :=
  rfl

/-- Membership characterization for `matrixExponentSet`. -/
@[simp, grind =]
theorem mem_matrixExponentSet_iff {n k : ℕ} :
    k ∈ matrixExponentSet n ↔
      ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveIndex = k :=
  Iff.rfl

/-- Every primitive exponent in `matrixExponentSet n` (`1 ≤ n`) belongs to the integer interval
`Set.Icc 1 ((n - 1) ^ 2 + 1)`. -/
theorem matrixExponentSet_subset_Icc {n : ℕ} (hn : 1 ≤ n) :
    matrixExponentSet n ⊆ Set.Icc 1 ((n - 1) ^ 2 + 1) := by
  rintro k ⟨A, hA, rfl⟩
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine Set.mem_Icc.mpr ⟨hA.primitiveIndex_pos, ?_⟩
  simpa using hA.primitiveIndex_le_sq_sub_one_add_one

end MatrixExponentSet

section ReversedSupportDigraph

/-- For an entrywise nonnegative real matrix `M`, there is an arc from `j` to `i` in the reversed
support digraph `M.supportDigraph.reverse` if and only if `M i j ≠ 0`. -/
theorem supportDigraph_reverse_adj_iff_ne_zero {V : Type*} {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (j i : V) :
    M.supportDigraph.reverse.Adj j i ↔ M i j ≠ 0 := by
  rw [Digraph.reverse_adj, Matrix.supportDigraph_adj]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hM i j) hne.symm⟩

end ReversedSupportDigraph

section HypermatrixPreliminaries

open Hypermatrix

section ExponentSetBridge

/-- The primitive degree (exponent) set $E(m, n)$ of order-$m$, dimension-$n$ nonnegative
primitive real hypermatrices. -/
@[expose] def exponentSet (m n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveDegree = k}

/-- Definitional unfolding of `exponentSet`. -/
theorem exponentSet_def (m n : ℕ) :
    exponentSet m n =
      {k : ℕ | ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveDegree = k} :=
  rfl

/-- Membership characterization for `exponentSet`. -/
@[simp, grind =]
theorem mem_exponentSet_iff {m n k : ℕ} :
    k ∈ exponentSet m n ↔
      ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveDegree = k :=
  Iff.rfl

/-- For order `m = 2`, the hypermatrix exponent set `exponentSet 2 n` coincides with the matrix
exponent set `matrixExponentSet n`. -/
theorem exponentSet_two_eq_matrixExponentSet (n : ℕ) :
    exponentSet 2 n = matrixExponentSet n := by
  ext k
  simp only [mem_exponentSet_iff, mem_matrixExponentSet_iff]
  constructor
  · rintro ⟨A, hA, hk⟩
    let M : Matrix (Fin n) (Fin n) ℝ := A.majorizationMatrix
    have hMA : ofMatrix M = A := ofMatrix_majorizationMatrix A
    refine ⟨M, (ofMatrix_isPrimitive_iff M).mp (hMA ▸ hA), ?_⟩
    rw [← ofMatrix_primitiveDegree (majorizationMatrix_nonneg_of_isNonneg hA.1), hMA, hk]
  · rintro ⟨M, hM, hk⟩
    exact ⟨ofMatrix M, (ofMatrix_isPrimitive_iff M).mpr hM,
      (ofMatrix_primitiveDegree hM.nonneg).trans hk⟩

end ExponentSetBridge

section IsLeastCharacterizations

variable {m : ℕ} {V : Type*} [Fintype V]

/-- For a primitive hypermatrix `A`, `A.primitiveDegree` is the least positive integer `r` such
that the `r`-th iterate `(changMap A)^[r] x` is entrywise strictly positive for every nonzero
entrywise nonnegative vector `x : V → ℝ`. -/
theorem isLeast_primitiveDegree_changMap {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    IsLeast
      {r : ℕ | 0 < r ∧ ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < (changMap A)^[r] x i}
      A.primitiveDegree :=
  ⟨⟨hA.primitiveDegree_pos, fun _ hx hne i ↦ hA.changMap_iterate_primitiveDegree_pos hx hne i⟩,
    fun _ ⟨hr, hpos⟩ ↦ primitiveDegree_le_of_changMap_iterate_pos hr hpos⟩

/-- For a primitive order-`m` (`2 ≤ m`) hypermatrix `A`, `A.primitiveDegree` is the least positive
integer `r` whose Shao power `shaoPow A r` is essentially positive. -/
theorem isLeast_primitiveDegree_isEssentiallyPositive_shaoPow (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    IsLeast {r : ℕ | 0 < r ∧ (shaoPow A r).IsEssentiallyPositive} A.primitiveDegree :=
  ⟨⟨hA.primitiveDegree_pos, hA.isEssentiallyPositive_shaoPow_primitiveDegree hm⟩,
    fun _ ⟨hr, hEP⟩ ↦ primitiveDegree_le_of_isEssentiallyPositive_shaoPow hm hA.1 hr hEP⟩

/-- For a primitive order-`m` (`2 ≤ m`) hypermatrix `A`, `A.primitiveDegree` is the least positive
integer `r` such that the majorization matrix of `shaoPow A r` is entrywise strictly positive. -/
theorem isLeast_primitiveDegree_majorizationMatrix_shaoPow_pos (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    IsLeast {r : ℕ | 0 < r ∧ ∀ u j : V, 0 < (shaoPow A r).majorizationMatrix u j}
      A.primitiveDegree :=
  ⟨⟨hA.primitiveDegree_pos, hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm⟩,
    fun _ ⟨hr, hM⟩ ↦ primitiveDegree_le_of_majorizationMatrix_shaoPow_pos hm hA.1 hr hM⟩

/-- For an index-`j` primitive hypermatrix `A`, `A.indexPrimitiveDegree j` is the least positive
integer `k` such that column `j` of `(shaoPow A k).majorizationMatrix` is entrywise strictly
positive. -/
theorem isLeast_indexPrimitiveDegree_majorizationMatrix_shaoPow_pos
    {A : Hypermatrix m V ℝ} {j : V} (hj : A.IsIndexPrimitive j) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ u : V, 0 < (shaoPow A k).majorizationMatrix u j}
      (A.indexPrimitiveDegree j) :=
  ⟨⟨indexPrimitiveDegree_pos_of_isIndexPrimitive hj,
    majorizationMatrix_shaoPow_indexPrimitiveDegree_pos hj⟩,
    fun _ ⟨hk, hpos⟩ ↦ indexPrimitiveDegree_le_of_forall_pos hj hk hpos⟩

end IsLeastCharacterizations

section DigraphAndAllOnes

/-- For a primitive order-`m` (`2 ≤ m`) hypermatrix `A` on `Fin n` (`2 ≤ n`), in the reversed
support digraph `(A.majorizationMatrix).supportDigraph.reverse`, every vertex `j` has out-degree
at least `1` and out-neighborhood distinct from `{j}`, and at least one vertex has out-degree at
least `2`. -/
theorem outDegree_and_outNeighborSet_of_isPrimitive {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) :
    (∀ j : Fin n,
      1 ≤ (A.majorizationMatrix.supportDigraph.reverse).outDegree j ∧
        (A.majorizationMatrix.supportDigraph.reverse).outNeighborSet j ≠ {j}) ∧
      ∃ j : Fin n, 2 ≤ (A.majorizationMatrix.supportDigraph.reverse).outDegree j := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  exact ⟨fun j ↦ ⟨hA.one_le_outDegree hm j, hA.outNeighborSet_ne_singleton hm hcard j⟩,
    hA.exists_two_le_outDegree hm hcard⟩

/-- Boundary behavior on `Fin 1`: for `2 ≤ m`, `allOnesTensor m (Fin 1)` is primitive, while in
the reversed support digraph of its majorization matrix the unique vertex `0` has out-neighborhood
`{0}` and out-degree `1`. -/
theorem outNeighborSet_and_outDegree_allOnesTensor_fin_one {m : ℕ} (hm : 2 ≤ m) :
    (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ).IsPrimitive ∧
      (((allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ).majorizationMatrix).supportDigraph
        |>.reverse).outNeighborSet 0 = {0} ∧
      (((allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ).majorizationMatrix).supportDigraph
        |>.reverse).outDegree 0 = 1 := by
  have hset :
      (((allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ).majorizationMatrix).supportDigraph
        |>.reverse).outNeighborSet 0 = {0} := by
    ext u
    rw [Digraph.mem_outNeighborSet_iff, Digraph.reverse_adj, Matrix.supportDigraph_adj,
      majorizationMatrix_apply, allOnesTensor_apply, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ Subsingleton.elim u 0, fun _ ↦ zero_lt_one⟩
  refine ⟨isPrimitive_allOnesTensor hm, hset, ?_⟩
  rw [Digraph.outDegree_def, hset, Set.ncard_singleton]

end DigraphAndAllOnes

section UpperBoundAndLowDimSharpness

/-- Every primitive degree in `exponentSet m n` (`2 ≤ m`, `1 ≤ n`) belongs to the integer interval
`Set.Icc 1 ((n - 1) ^ 2 + 1)`. -/
theorem exponentSet_subset_Icc {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    exponentSet m n ⊆ Set.Icc 1 ((n - 1) ^ 2 + 1) := by
  rintro k ⟨A, hA, rfl⟩
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine Set.mem_Icc.mpr ⟨hA.primitiveDegree_pos, ?_⟩
  simpa using hA.primitiveDegree_le_sq_sub_one_add_one hm

/-- For every `2 ≤ m` and `n : ℕ`, `1` belongs to `exponentSet m n`. -/
theorem one_mem_exponentSet {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    1 ∈ exponentSet m n :=
  ⟨allOnesTensor m (Fin n), isPrimitive_allOnesTensor hm, primitiveDegree_allOnesTensor hm⟩

/-- For `2 ≤ m` and `n = 1`, `1` belongs to `exponentSet m 1`. -/
theorem one_mem_exponentSet_one {m : ℕ} (hm : 2 ≤ m) :
    1 ∈ exponentSet m 1 :=
  one_mem_exponentSet hm 1

/-- Sharpness of `(n - 1) ^ 2 + 1` at `n = 1`: `(1 - 1) ^ 2 + 1` belongs to `exponentSet m 1` for
every `2 ≤ m`. -/
theorem sq_sub_one_add_one_mem_exponentSet_one {m : ℕ} (hm : 2 ≤ m) :
    (1 - 1) ^ 2 + 1 ∈ exponentSet m 1 := by
  simpa using one_mem_exponentSet_one hm

/-- For `2 ≤ m`, the `1`-dimensional primitive degree set `exponentSet m 1` equals
`Set.Icc 1 1`. -/
theorem exponentSet_one_eq_Icc {m : ℕ} (hm : 2 ≤ m) :
    exponentSet m 1 = Set.Icc 1 1 := by
  refine Set.Subset.antisymm (by simpa using exponentSet_subset_Icc hm le_rfl) ?_
  rintro k hk
  obtain rfl : k = 1 := by
    rw [Set.mem_Icc] at hk
    omega
  exact one_mem_exponentSet_one hm

/-- Order-`m` Wielandt hypermatrix on `Fin 2` whose majorization matrix (when `2 ≤ m`) has `(0, 0)`
entry `0` and remaining entries `1`, and whose off-majorization entries vanish. -/
@[expose] def wielandtFinTwo (m : ℕ) : Hypermatrix m (Fin 2) ℝ := fun idx ↦
  if h : 2 ≤ m then
    if (∀ p : Fin m, p.1 ≠ 0 → idx p = idx ⟨1, h⟩) ∧ (idx ⟨0, by omega⟩ ≠ 0 ∨ idx ⟨1, h⟩ ≠ 0)
    then 1 else 0
  else 0

/-- Definitional unfolding of `wielandtFinTwo`. -/
theorem wielandtFinTwo_def (m : ℕ) :
    wielandtFinTwo m = fun idx ↦
      if h : 2 ≤ m then
        if (∀ p : Fin m, p.1 ≠ 0 → idx p = idx ⟨1, h⟩) ∧ (idx ⟨0, by omega⟩ ≠ 0 ∨ idx ⟨1, h⟩ ≠ 0)
        then 1 else 0
      else 0 :=
  rfl

/-- Coordinate evaluation of `wielandtFinTwo`. -/
@[simp, grind =]
theorem wielandtFinTwo_apply (m : ℕ) (idx : Fin m → Fin 2) :
    wielandtFinTwo m idx =
      if h : 2 ≤ m then
        if (∀ p : Fin m, p.1 ≠ 0 → idx p = idx ⟨1, h⟩) ∧ (idx ⟨0, by omega⟩ ≠ 0 ∨ idx ⟨1, h⟩ ≠ 0)
        then 1 else 0
      else 0 :=
  rfl

/-- `wielandtFinTwo m` is entrywise nonnegative for every `m : ℕ`. -/
theorem isNonneg_wielandtFinTwo (m : ℕ) : (wielandtFinTwo m).IsNonneg := by
  rw [isNonneg_iff]
  intro idx
  rw [wielandtFinTwo_apply]
  split_ifs <;> norm_num

/-- For `2 ≤ m`, the majorization matrix of `wielandtFinTwo m` has `(0, 0)` entry `0` and all
other entries equal to `1`. -/
theorem majorizationMatrix_wielandtFinTwo {m : ℕ} (hm : 2 ≤ m) :
    (wielandtFinTwo m).majorizationMatrix =
      Matrix.of fun i j : Fin 2 ↦ if i ≠ 0 ∨ j ≠ 0 then (1 : ℝ) else 0 := by
  ext i j
  rw [majorizationMatrix_apply, wielandtFinTwo_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [hm]

/-- For `2 ≤ m`, `wielandtFinTwo m` is primitive. -/
theorem isPrimitive_wielandtFinTwo {m : ℕ} (hm : 2 ≤ m) :
    (wielandtFinTwo m).IsPrimitive := by
  refine isPrimitive_of_isPrimitive_majorizationMatrix hm (isNonneg_wielandtFinTwo m) ?_
  rw [majorizationMatrix_wielandtFinTwo hm]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, 2, by omega, fun i j ↦ ?_⟩
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]

/-- For `2 ≤ m`, `wielandtFinTwo m` attains primitive degree `2 = (2 - 1) ^ 2 + 1`. -/
theorem primitiveDegree_wielandtFinTwo {m : ℕ} (hm : 2 ≤ m) :
    (wielandtFinTwo m).primitiveDegree = 2 := by
  have hprim := isPrimitive_wielandtFinTwo hm
  have hpos : 0 < (wielandtFinTwo m).primitiveDegree := hprim.primitiveDegree_pos
  have hle : (wielandtFinTwo m).primitiveDegree ≤ 2 := by
    simpa using hprim.primitiveDegree_le_sq_sub_one_add_one hm
  have hne1 : (wielandtFinTwo m).primitiveDegree ≠ 1 := by
    intro h1
    have hm00 := hprim.majorizationMatrix_shaoPow_primitiveDegree_pos hm 0 0
    rw [h1, majorizationMatrix_shaoPow_one (by omega), majorizationMatrix_wielandtFinTwo hm]
      at hm00
    simp at hm00
  omega

/-- For `2 ≤ m` and `n = 2`, `2` belongs to `exponentSet m 2`. -/
theorem two_mem_exponentSet_two {m : ℕ} (hm : 2 ≤ m) :
    2 ∈ exponentSet m 2 :=
  ⟨wielandtFinTwo m, isPrimitive_wielandtFinTwo hm, primitiveDegree_wielandtFinTwo hm⟩

/-- Sharpness of `(n - 1) ^ 2 + 1` at `n = 2`: `(2 - 1) ^ 2 + 1` belongs to `exponentSet m 2` for
every `2 ≤ m`. -/
theorem sq_sub_one_add_one_mem_exponentSet_two {m : ℕ} (hm : 2 ≤ m) :
    (2 - 1) ^ 2 + 1 ∈ exponentSet m 2 := by
  simpa using two_mem_exponentSet_two hm

/-- For `2 ≤ m`, the `2`-dimensional primitive degree set `exponentSet m 2` equals
`Set.Icc 1 2`. -/
theorem exponentSet_two_dim_eq_Icc {m : ℕ} (hm : 2 ≤ m) :
    exponentSet m 2 = Set.Icc 1 2 := by
  refine Set.Subset.antisymm (exponentSet_subset_Icc hm (by decide)) ?_
  rintro k hk
  rw [Set.mem_Icc] at hk
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · exact one_mem_exponentSet hm 2
  · exact two_mem_exponentSet_two hm

end UpperBoundAndLowDimSharpness

end HypermatrixPreliminaries

end Papers.arxiv_1404_1567
