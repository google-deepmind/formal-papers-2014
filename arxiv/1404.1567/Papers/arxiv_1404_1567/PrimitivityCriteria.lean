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
# Necessary and Sufficient Conditions for Nonnegative Tensors to be Primitive

Lean 4 formalization of Section 3 of Zilong He, Pingzhi Yuan, and Lihua You, *On the exponent set
of nonnegative primitive tensors* (`arXiv:1404.1567v1`, `main.tex`,
lines 204–312), characterizing primitivity, $j$-primitivity, $\gamma(\mathcal{A})$, and
$\gamma_j(\mathcal{A})$ in terms of reachability sets $S_k(\mathcal{A}, j)$, iterated basis
contractions $x_j^{(k)} = (\mathcal{A} \cdot)^k e_j$, and their positive-support sets
$T_k(\mathcal{A}, j)$.

## Main declarations

All paper-specific declarations live in `namespace Papers.arxiv_1404_1567`:

* `reachSet_one_eq_filter_majorizationMatrix_pos`,
  `reachSet_eq_filter_majorizationMatrix_shaoPow_pos`, `mem_reachSet_succ_iff`,
  `reachSet_succ_eq_filter`: explicit `Finset` characterizations and one-step multi-index
  recurrence for $S_k(\mathcal{A}, j)$.
* `reachSet_eq_univ_of_isLeast`, `isLeast_indexPrimitiveDegree_reachSet_eq_univ`: eventual
  stabilization of $S_l(\mathcal{A}, j) = V$ from the least full-reachability step and the
  `IsLeast` characterization of $\gamma_j(\mathcal{A})$.
* `basisIterVec`, `basisIterVec_zero`, `basisIterVec_succ`, `basisIterVec_eq_contract_iterate`,
  `basisIterVec_nonneg`, `basisIterVec_one_apply`, `basisIterVec_succ_apply`: iterated basis
  contraction vectors $x_j^{(k)}$ and their majorization and coordinate formulas.
* `posSupportIterSet`, `posSupportIterSet_def`, `mem_posSupportIterSet_iff`,
  `reachSet_one_eq_posSupportIterSet_one`, `mem_posSupportIterSet_succ_iff`,
  `reachSet_eq_posSupportIterSet`: positive-support sets $T_k(\mathcal{A}, j)$ and the identity
  $S_k(\mathcal{A}, j) = T_k(\mathcal{A}, j)$.
* `isIndexPrimitive_iff_exists_basisIterVec_pos`, `isLeast_indexPrimitiveDegree_basisIterVec_pos`:
  characterization of $j$-primitivity and $\gamma_j(\mathcal{A})$ via strict positivity of
  $x_j^{(k)}$.
* `isPrimitive_iff_exists_forall_basisIterVec_pos`,
  `isLeast_primitiveDegree_forall_basisIterVec_pos`,
  `exists_forall_basisIterVec_pos_iff_forall_exists`,
  `isPrimitive_iff_and_isLeast_and_le_sq_sub_one_add_one`: characterization of primitivity and
  $\gamma(\mathcal{A})$ via simultaneous strict positivity of $x_j^{(k)}$, quantifier-order
  equivalence across $j \in V$, and the sharp upper bound $\gamma(\mathcal{A}) \le (|V| - 1)^2 + 1$.

## Source correspondence

Coverage of Section 3 (`lines 204–312`) of `main.tex`:
* Definition of $S_k(\mathcal{A}, j)$ and
  $S_1(\mathcal{A}, j) = N^+_{\overleftarrow{D(M(\mathcal{A}))}}(j)$ (`lines 207–211`):
  `Hypermatrix.reachSet`, `reachSet_eq_filter_majorizationMatrix_shaoPow_pos`,
  `reachSet_one_eq_filter_majorizationMatrix_pos`,
  `Hypermatrix.outNeighborSet_majorizationMatrix_supportDigraph_reverse`.
* Equation (3.1) (`line 214`): `Hypermatrix.majorizationMatrix_shaoPow_succ`.
* Equation (3.2) and membership recurrence (`lines 216–218`):
  `mem_reachSet_succ_iff`, `reachSet_succ_eq_filter`.
* Lemma 3.1(i)–(ii) (`lines 221–269`): `Hypermatrix.reachSet_eq_reachSet_of_eq`,
  `Hypermatrix.reachSet_eq_univ_of_le`, `reachSet_eq_univ_of_isLeast`.
* Remark 3.2 (`lines 271–273`): `Hypermatrix.isIndexPrimitive_iff_exists_reachSet_eq_univ`,
  `isLeast_indexPrimitiveDegree_reachSet_eq_univ`.
* Iterated basis vectors $x_j^{(k)}$, support sets $T_k(\mathcal{A}, j)$, and
  $S_k(\mathcal{A}, j) = T_k(\mathcal{A}, j)$ (`lines 275–287`):
  `basisIterVec`, `basisIterVec_one_apply`, `basisIterVec_succ_apply`, `posSupportIterSet`,
  `reachSet_one_eq_posSupportIterSet_one`, `mem_posSupportIterSet_succ_iff`,
  `reachSet_eq_posSupportIterSet`.
* Theorem 3.3 (`lines 288–290`): `isIndexPrimitive_iff_exists_basisIterVec_pos`,
  `isLeast_indexPrimitiveDegree_basisIterVec_pos`.
* Theorem 3.4 and proof equivalence chain (`lines 293–311`):
  `isPrimitive_iff_exists_forall_basisIterVec_pos`,
  `isLeast_primitiveDegree_forall_basisIterVec_pos`,
  `exists_forall_basisIterVec_pos_iff_forall_exists`,
  `isPrimitive_iff_and_isLeast_and_le_sq_sub_one_add_one`.
-/

public section

namespace Papers.arxiv_1404_1567

open Hypermatrix

/-! ### Reachability-set filter characterizations, stabilization, and $j$-primitive degree -/

section ReachSetCriteria

variable {m : ℕ} {V : Type*} [Fintype V]

/-- For `1 ≤ m`, the first reachability set `reachSet A 1 j` equals the `Finset` of indices `u : V`
satisfying `0 < A.majorizationMatrix u j`. -/
theorem reachSet_one_eq_filter_majorizationMatrix_pos (hm : 1 ≤ m) (A : Hypermatrix m V ℝ)
    (j : V) :
    reachSet A 1 j = by
      classical
      exact Finset.univ.filter fun u ↦ 0 < A.majorizationMatrix u j := by
  ext u
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ u), mem_reachSet_one_iff hm]

/-- For `1 ≤ m`, a nonnegative hypermatrix `A`, and `1 ≤ k`, the `k`-th reachability set
`reachSet A k j` equals the `Finset` of indices `u : V` with
`0 < (shaoPow A k).majorizationMatrix u j`. -/
theorem reachSet_eq_filter_majorizationMatrix_shaoPow_pos (hm : 1 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) {k : ℕ} (hk : 1 ≤ k) (j : V) :
    reachSet A k j = by
      classical
      exact Finset.univ.filter fun u ↦ 0 < (shaoPow A k).majorizationMatrix u j := by
  ext u
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ u),
    mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm hA hk]

/-- For `1 ≤ m`, `u ∈ reachSet A (k + 1) j` if and only if there exists a tail multi-index
`t : Fin (m - 1) → V` with entries in `reachSet A k j` such that
`0 < A (Fin.cons u t ∘ Fin.cast _)`. -/
theorem mem_reachSet_succ_iff (hm : 1 ≤ m) (A : Hypermatrix m V ℝ) (k : ℕ) (u j : V) :
    u ∈ reachSet A (k + 1) j ↔
      ∃ t : Fin (m - 1) → V, (∀ p, t p ∈ reachSet A k j) ∧
        0 < A (Fin.cons u t ∘ Fin.cast (by omega)) := by
  rw [reachSet_succ, mem_supportStep_iff_cons hm]

/-- Explicit `Finset` recurrence for `reachSet A (k + 1) j` when `1 ≤ m`: `reachSet A (k + 1) j`
filters `Finset.univ` by existence of `t : Fin (m - 1) → V` in `reachSet A k j` with
`0 < A (Fin.cons u t ∘ Fin.cast _)`. -/
theorem reachSet_succ_eq_filter (hm : 1 ≤ m) (A : Hypermatrix m V ℝ) (k : ℕ) (j : V) :
    reachSet A (k + 1) j = by
      classical
      exact Finset.univ.filter fun u ↦
        ∃ t : Fin (m - 1) → V, (∀ p, t p ∈ reachSet A k j) ∧
          0 < A (Fin.cons u t ∘ Fin.cast (by omega)) := by
  classical
  ext u
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ u), mem_reachSet_succ_iff hm]

/-- If `k` is the least positive integer satisfying `reachSet A k j = Finset.univ` (`1 ≤ m`), then
`reachSet A l j = Finset.univ` for every `l ≥ k`. -/
theorem reachSet_eq_univ_of_isLeast (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} {j : V} {k : ℕ}
    (hk : IsLeast {r : ℕ | 0 < r ∧ reachSet A r j = Finset.univ} k) {l : ℕ} (hkl : k ≤ l) :
    reachSet A l j = Finset.univ :=
  reachSet_eq_univ_of_le hm hk.1.1 hk.1.2 hkl

/-- For `1 ≤ m` and a `j`-primitive hypermatrix `A`, `A.indexPrimitiveDegree j` is the least
positive integer `k` satisfying `reachSet A k j = Finset.univ`. -/
theorem isLeast_indexPrimitiveDegree_reachSet_eq_univ (hm : 1 ≤ m)
    {A : Hypermatrix m V ℝ} {j : V} (hj : A.IsIndexPrimitive j) :
    IsLeast {k : ℕ | 0 < k ∧ reachSet A k j = Finset.univ} (A.indexPrimitiveDegree j) :=
  ⟨⟨indexPrimitiveDegree_pos_of_isIndexPrimitive hj, reachSet_indexPrimitiveDegree hm hj⟩,
    fun _ hk ↦ indexPrimitiveDegree_le_of_reachSet_eq_univ hm hj hk.1 hk.2⟩

end ReachSetCriteria

/-! ### Iterated basis contractions $x_j^{(k)}$, positive-support sets $T_k(\mathcal{A}, j)$,
and primitivity criteria -/

section BasisIterVecAndPrimitivity

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-th iterated contraction `x_j^{(k)}` of `A : Hypermatrix m V ℝ` starting from the `j`-th
standard basis vector `Pi.single j 1`, defined recursively by `x_j^{(0)} = e_j` and
`x_j^{(k + 1)} = contract A x_j^{(k)}`. -/
@[expose] noncomputable def basisIterVec (A : Hypermatrix m V ℝ) (j : V) : ℕ → (V → ℝ)
  | 0 => Pi.single j 1
  | k + 1 => contract A (basisIterVec A j k)

/-- Definitional recursion formula for `basisIterVec`. -/
theorem basisIterVec_def (A : Hypermatrix m V ℝ) (j : V) :
    basisIterVec A j = Nat.rec (Pi.single j 1) fun _ prev ↦ contract A prev := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (contract A) ih

/-- Base step `basisIterVec A j 0 = Pi.single j 1`. -/
@[simp, grind =]
theorem basisIterVec_zero (A : Hypermatrix m V ℝ) (j : V) :
    basisIterVec A j 0 = Pi.single j 1 :=
  rfl

/-- Successor step `basisIterVec A j (k + 1) = contract A (basisIterVec A j k)`. -/
@[simp, grind =]
theorem basisIterVec_succ (A : Hypermatrix m V ℝ) (j : V) (k : ℕ) :
    basisIterVec A j (k + 1) = contract A (basisIterVec A j k) :=
  rfl

/-- `basisIterVec A j k` agrees with the `k`-fold iterate `(contract A)^[k] (Pi.single j 1)`. -/
theorem basisIterVec_eq_contract_iterate (A : Hypermatrix m V ℝ) (j : V) (k : ℕ) :
    basisIterVec A j k = (contract A)^[k] (Pi.single j 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [basisIterVec_succ, ih, Function.iterate_succ_apply']

/-- For a nonnegative hypermatrix `A`, every coordinate of `basisIterVec A j k` is nonnegative. -/
theorem basisIterVec_nonneg {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (j : V) (k : ℕ) (u : V) :
    0 ≤ basisIterVec A j k u := by
  rw [basisIterVec_eq_contract_iterate]
  refine contract_iterate_nonneg hA (fun i ↦ ?_) k u
  by_cases hij : i = j <;> simp [hij]

/-- The `u`-th entry of the first basis iterate `basisIterVec A j 1` equals the `(u, j)`-entry of
the majorization matrix `A.majorizationMatrix`. -/
theorem basisIterVec_one_apply (hm : 1 ≤ m) (A : Hypermatrix m V ℝ) (j u : V) :
    (basisIterVec A j 1) u = A.majorizationMatrix u j := by
  rw [basisIterVec_succ, basisIterVec_zero, contract_single_one hm]

/-- Coordinate recurrence for `basisIterVec A j (k + 1) u` when `1 ≤ m`. -/
theorem basisIterVec_succ_apply (hm : 1 ≤ m) (A : Hypermatrix m V ℝ) (j : V) (k : ℕ) (u : V) :
    basisIterVec A j (k + 1) u =
      ∑ t : Fin (m - 1) → V,
        A (Fin.cons u t ∘ Fin.cast (by omega)) * ∏ p : Fin (m - 1), basisIterVec A j k (t p) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [contract_apply_succ]

/-- The positive-support set `T_k(A, j) = {u : V | 0 < basisIterVec A j k u}` of the `k`-th
iterated basis vector `basisIterVec A j k`. -/
@[expose] noncomputable def posSupportIterSet (A : Hypermatrix m V ℝ) (k : ℕ) (j : V) :
    Finset V := by
  classical exact Finset.univ.filter fun u ↦ 0 < basisIterVec A j k u

/-- Definitional unfolding of `posSupportIterSet`. -/
theorem posSupportIterSet_def (A : Hypermatrix m V ℝ) (k : ℕ) (j : V) :
    posSupportIterSet A k j =
      by classical exact Finset.univ.filter fun u ↦ 0 < basisIterVec A j k u :=
  rfl

/-- Membership characterization for `posSupportIterSet`. -/
@[simp, grind =]
theorem mem_posSupportIterSet_iff (A : Hypermatrix m V ℝ) (k : ℕ) (j u : V) :
    u ∈ posSupportIterSet A k j ↔ 0 < basisIterVec A j k u := by
  classical simp [posSupportIterSet]

/-- For `1 ≤ m`, the first reachability set `reachSet A 1 j` coincides with the first
positive-support set `posSupportIterSet A 1 j`. -/
theorem reachSet_one_eq_posSupportIterSet_one (hm : 1 ≤ m) (A : Hypermatrix m V ℝ) (j : V) :
    reachSet A 1 j = posSupportIterSet A 1 j := by
  ext u
  rw [mem_reachSet_one_iff hm, mem_posSupportIterSet_iff, basisIterVec_one_apply hm]

/-- For `1 ≤ m` and a nonnegative hypermatrix `A`, `reachSet A k j` equals `posSupportIterSet A k j`
for all `k : ℕ` and `j : V`. -/
theorem reachSet_eq_posSupportIterSet (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (k : ℕ) (j : V) :
    reachSet A k j = posSupportIterSet A k j := by
  ext u
  rw [mem_reachSet_iff_contract_iterate_pos hm hA, mem_posSupportIterSet_iff,
    basisIterVec_eq_contract_iterate]

/-- For `1 ≤ m` and a nonnegative hypermatrix `A`, `u ∈ posSupportIterSet A (k + 1) j` if and only
if there exists `t : Fin (m - 1) → V` in `posSupportIterSet A k j` with
`0 < A (Fin.cons u t ∘ Fin.cast _)`. -/
theorem mem_posSupportIterSet_succ_iff (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (k : ℕ) (j u : V) :
    u ∈ posSupportIterSet A (k + 1) j ↔
      ∃ t : Fin (m - 1) → V, (∀ p, t p ∈ posSupportIterSet A k j) ∧
        0 < A (Fin.cons u t ∘ Fin.cast (by omega)) := by
  simp only [← reachSet_eq_posSupportIterSet hm hA, mem_reachSet_succ_iff hm]

/-- For `1 ≤ m` and a nonnegative hypermatrix `A`, `A` is `j`-primitive if and only if some
positive iterate `basisIterVec A j k` (`k > 0`) is entrywise strictly positive. -/
theorem isIndexPrimitive_iff_exists_basisIterVec_pos (hm : 1 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) (j : V) :
    A.IsIndexPrimitive j ↔ ∃ k : ℕ, 0 < k ∧ ∀ u : V, 0 < basisIterVec A j k u := by
  rw [isIndexPrimitive_iff_exists_contract_iterate_pos hm]
  simp only [basisIterVec_eq_contract_iterate]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA, h⟩⟩

/-- For `1 ≤ m` and a `j`-primitive hypermatrix `A`, `A.indexPrimitiveDegree j` is the least
positive integer `k` for which `basisIterVec A j k` is entrywise strictly positive. -/
theorem isLeast_indexPrimitiveDegree_basisIterVec_pos (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} {j : V}
    (hj : A.IsIndexPrimitive j) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ u : V, 0 < basisIterVec A j k u} (A.indexPrimitiveDegree j) := by
  have hA : A.IsNonneg := ((isIndexPrimitive_iff A j).mp hj).1
  have hset : {k : ℕ | 0 < k ∧ ∀ u : V, 0 < basisIterVec A j k u} =
      {k : ℕ | 0 < k ∧ reachSet A k j = Finset.univ} := by
    ext k
    simp [reachSet_eq_posSupportIterSet hm hA, Finset.eq_univ_iff_forall]
  rw [hset]
  exact isLeast_indexPrimitiveDegree_reachSet_eq_univ hm hj

/-- For `2 ≤ m` and a nonnegative hypermatrix `A`, `A` is primitive if and only if there exists
`k > 0` such that `basisIterVec A j k` is entrywise strictly positive for every `j : V`. -/
theorem isPrimitive_iff_exists_forall_basisIterVec_pos (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) :
    A.IsPrimitive ↔ ∃ k : ℕ, 0 < k ∧ ∀ j u : V, 0 < basisIterVec A j k u := by
  rw [isPrimitive_iff_forall_contract_iterate_pos hm]
  simp only [basisIterVec_eq_contract_iterate]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA, h⟩⟩

/-- For `2 ≤ m` and a primitive hypermatrix `A`, `A.primitiveDegree` is the least positive integer
`k` such that `basisIterVec A j k` is entrywise strictly positive for every `j : V`. -/
theorem isLeast_primitiveDegree_forall_basisIterVec_pos (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsPrimitive) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ j u : V, 0 < basisIterVec A j k u} A.primitiveDegree := by
  refine ⟨⟨hA.primitiveDegree_pos, fun j u ↦ ?_⟩, fun k hk ↦ ?_⟩
  · rw [basisIterVec_eq_contract_iterate, ← contract_shaoPow (by omega) A,
      contract_single_one (Nat.succ_pos _) (shaoPow A A.primitiveDegree) j u]
    exact hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j
  · refine primitiveDegree_le_of_majorizationMatrix_shaoPow_pos hm hA.1 hk.1 fun u j ↦ ?_
    rw [← contract_single_one (Nat.succ_pos _) (shaoPow A k) j u,
      contract_shaoPow (by omega), ← basisIterVec_eq_contract_iterate]
    exact hk.2 j u

/-- For `2 ≤ m` and a nonnegative hypermatrix `A` on nonempty `V`, existence of a uniform positive
step `k > 0` making `basisIterVec A j k` strictly positive for all `j : V` is equivalent to
pointwise existence for each `j : V` of a positive step `k > 0` making `basisIterVec A j k`
strictly positive. -/
theorem exists_forall_basisIterVec_pos_iff_forall_exists [Nonempty V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) :
    (∃ k : ℕ, 0 < k ∧ ∀ j u : V, 0 < basisIterVec A j k u) ↔
      ∀ j : V, ∃ k : ℕ, 0 < k ∧ ∀ u : V, 0 < basisIterVec A j k u := by
  constructor
  · rintro ⟨k, hk, hpos⟩ j
    exact ⟨k, hk, hpos j⟩
  · intro hall
    have hidx : ∀ j : V, A.IsIndexPrimitive j := fun j ↦
      (isIndexPrimitive_iff_exists_basisIterVec_pos (by omega) hA j).mpr (hall j)
    have hprim : A.IsPrimitive := (isPrimitive_iff_forall_isIndexPrimitive hm).mpr hidx
    have hsup := primitiveDegree_eq_sup_indexPrimitiveDegree hm hprim
    refine ⟨Finset.univ.sup A.indexPrimitiveDegree, ?_, ?_⟩
    · rw [← hsup]
      exact hprim.primitiveDegree_pos
    · rw [← hsup]
      exact (isLeast_primitiveDegree_forall_basisIterVec_pos hm hprim).1.2

/-- Complete primitivity criterion and degree bound for a nonnegative order-`m` (`2 ≤ m`)
hypermatrix `A` on nonempty finite `V`: `A` is primitive iff some positive iterate
`basisIterVec A j k` (`k > 0`) is strictly positive for all `j, u : V`, and when `A` is primitive,
`A.primitiveDegree` is the least such `k` and satisfies
`A.primitiveDegree ≤ (Fintype.card V - 1) ^ 2 + 1`. -/
theorem isPrimitive_iff_and_isLeast_and_le_sq_sub_one_add_one [Nonempty V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) :
    (A.IsPrimitive ↔ ∃ k : ℕ, 0 < k ∧ ∀ j u : V, 0 < basisIterVec A j k u) ∧
      (A.IsPrimitive →
        IsLeast {k : ℕ | 0 < k ∧ ∀ j u : V, 0 < basisIterVec A j k u} A.primitiveDegree ∧
          A.primitiveDegree ≤ (Fintype.card V - 1) ^ 2 + 1) :=
  ⟨isPrimitive_iff_exists_forall_basisIterVec_pos hm hA, fun hprim ↦
    ⟨isLeast_primitiveDegree_forall_basisIterVec_pos hm hprim,
      hprim.primitiveDegree_le_sq_sub_one_add_one hm⟩⟩

end BasisIterVecAndPrimitivity

end Papers.arxiv_1404_1567
