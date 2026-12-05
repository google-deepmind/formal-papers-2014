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
# Wielandt Tensor Constructions and Intermediate Primitive Degrees

Formalization of the majorization-supported tensor theory, the Wielandt matrix $M_1$ and base
tensor $\mathbb{A}_0$, and the family of modified primitive tensors $\mathbb{A}_k$ realizing every
primitive degree $n + k$ ($1 \le k \le n^2 - 3n + 2$) from Section 4 of Zilong He, Pingzhi Yuan,
and Lihua You, *On the exponent set of nonnegative primitive tensors*, `arXiv:1404.1567v1`:

1. **Matrix reachability and majorization-supported hypermatrices**:
   finset walk characterization `matrix_reachSet_eq_filter_nonempty_arrowWalk`, reachability set
   coincidence `reachSet_eq_matrix_reachSet_majorizationMatrix`, and degree preservation
   `primitiveDegree_eq_majorizationMatrix_primitiveIndex` and
   `primitiveDegree_ofMajorizationMatrix`.
2. **Coprime linear forms and the Wielandt base tensor $\mathbb{A}_0$**:
   non-existence of nonnegative integral solutions to $ax + by = ab - a - b$ for coprime positive
   integers (`coprime_not_exists_nat_mul_add_mul_eq_mul_sub_add` and
   `coprime_not_exists_mul_add_mul_eq_mul_sub_add`), exact reachability characterization of
   `Matrix.wielandtMatrix` (`mem_reachSet_wielandtMatrix_iff`), critical step
   $k = n^2 - 3n + 2$ (`reachSet_wielandtMatrix_sq_sub_three_mul_add_two`), `wielandtBaseTensor`,
   index primitive degree $\gamma_{n-1}(\mathbb{A}_0) = n^2 - 3n + 3$
   (`indexPrimitiveDegree_wielandtBaseTensor_sub_two`), primitivity and full degree
   $\gamma(\mathbb{A}_0) = \gamma(M_1) = (n - 1)^2 + 1$, and cardinality bounds
   $2 \le |S_k(\mathbb{A}_0, n - 1)| \le n - 1$.
3. **Modified Wielandt tensors $\mathbb{A}_k$ and realization of $n + k$**:
   `wielandtModifiedTensor`, preservation of `majorizationMatrix` and primitivity, pairwise
   distinctness of $S_1(\mathbb{A}_0, n - 1), \ldots, S_k(\mathbb{A}_0, n - 1)$
   (`injOn_reachSet_wielandtBaseTensor`), agreement of reachability sets up to step $k$, one-step
   saturation at $k + 1$, and $\gamma(\mathbb{A}_k) = \gamma_n(\mathbb{A}_k) = n + k$
   (`primitiveDegree_wielandtModifiedTensor` and
   `indexPrimitiveDegree_wielandtModifiedTensor_last`).

## Main declarations

All paper-specific declarations live in `namespace Papers.arxiv_1404_1567`:

* `matrix_reachSet_eq_filter_nonempty_arrowWalk`
* `reachSet_eq_matrix_reachSet_majorizationMatrix`,
  `primitiveDegree_eq_majorizationMatrix_primitiveIndex_of_isPrimitive`,
  `primitiveDegree_eq_majorizationMatrix_primitiveIndex`,
  `isPrimitive_ofMajorizationMatrix_iff`, `primitiveDegree_ofMajorizationMatrix`
* `coprime_not_exists_nat_mul_add_mul_eq_mul_sub_add`,
  `coprime_not_exists_mul_add_mul_eq_mul_sub_add`
* `wielandtBaseTensor`, `mem_reachSet_wielandtMatrix_iff`,
  `reachSet_wielandtMatrix_sq_sub_three_mul_add_two`,
  `isEmpty_arrowWalk_wielandtMatrix_sq_sub_three_mul_add_two`,
  `indexPrimitiveDegree_wielandtBaseTensor_sub_two`, `wielandtMatrix_primitiveIndex`,
  `isPrimitive_wielandtBaseTensor`, `primitiveDegree_wielandtBaseTensor`,
  `two_le_card_reachSet_wielandtBaseTensor`, `card_reachSet_wielandtBaseTensor_le_sub_one`
* `wielandtModifiedTensor`, `isNonneg_wielandtModifiedTensor`,
  `majorizationMatrix_wielandtModifiedTensor`, `isPrimitive_wielandtModifiedTensor`,
  `reachSet_wielandtBaseTensor_ssubset_univ`, `injOn_reachSet_wielandtBaseTensor`,
  `reachSet_wielandtModifiedTensor_eq_wielandtBaseTensor`,
  `reachSet_wielandtModifiedTensor_add_one`, `indexPrimitiveDegree_wielandtModifiedTensor_last`,
  `primitiveDegree_wielandtModifiedTensor`

## Source correspondence

* Proposition 4.1 -> `Matrix.mem_reachSet_iff_nonempty_arrowWalk` (in
  `PaperLib.LinearAlgebra.NonnegativeTensor.DegreeBound`) and
  `matrix_reachSet_eq_filter_nonempty_arrowWalk`.
* Lemma 4.2 and Equation (4.1) -> `reachSet_eq_matrix_reachSet_majorizationMatrix`.
* Lemma 4.3 -> `primitiveDegree_eq_majorizationMatrix_primitiveIndex_of_isPrimitive`,
  `primitiveDegree_eq_majorizationMatrix_primitiveIndex`, `primitiveDegree_ofMajorizationMatrix`.
* Section 4 ($M_1$ and $\mathbb{A}_0$, lines 367–410) -> `Matrix.wielandtMatrix`,
  `Matrix.isPrimitive_wielandtMatrix` (in
  `PaperLib.LinearAlgebra.NonnegativeTensor.WielandtMatrix`), `wielandtBaseTensor`,
  `wielandtMatrix_primitiveIndex`, `isPrimitive_wielandtBaseTensor`,
  `primitiveDegree_wielandtBaseTensor`.
* Proposition 4.4 -> `coprime_not_exists_nat_mul_add_mul_eq_mul_sub_add`,
  `coprime_not_exists_mul_add_mul_eq_mul_sub_add`.
* Proposition 4.5 -> `indexPrimitiveDegree_wielandtBaseTensor_sub_two`.
* Remark 4.6 -> `reachSet_wielandtMatrix_sq_sub_three_mul_add_two`,
  `isEmpty_arrowWalk_wielandtMatrix_sq_sub_three_mul_add_two`,
  `reachSet_wielandtBaseTensor_sq_sub_three_mul_add_two`.
* Section 4 cardinality bounds (lines 476–477) ->
  `card_reachSet_mono_of_majorizationMatrix_eq_wielandtMatrix`,
  `two_le_card_reachSet_wielandtBaseTensor`, `card_reachSet_wielandtBaseTensor_le_sub_one`.
* Proposition 4.7 -> `Hypermatrix.isPrimitive_of_isPrimitive_majorizationMatrix` (in
  `PaperLib.LinearAlgebra.NonnegativeTensor.Reachability`).
* Proposition 4.8 (where $\mathbb{A}$ in $S_k(\mathbb{A}, n - 1)$ on line 488 denotes the base
  tensor $\mathbb{A}_0$) -> `wielandtModifiedTensor`, `isNonneg_wielandtModifiedTensor`,
  `majorizationMatrix_wielandtModifiedTensor_eq_wielandtBaseTensor`,
  `majorizationMatrix_wielandtModifiedTensor`, `isPrimitive_wielandtModifiedTensor`.
* Proposition 4.9 -> `reachSet_wielandtBaseTensor_ssubset_univ`,
  `injOn_reachSet_wielandtBaseTensor`.
* Theorem 4.10 -> `reachSet_wielandtModifiedTensor_eq_wielandtBaseTensor`,
  `reachSet_wielandtModifiedTensor_add_one`, `indexPrimitiveDegree_wielandtModifiedTensor_sub_two`,
  `indexPrimitiveDegree_wielandtModifiedTensor_last`, `primitiveDegree_wielandtModifiedTensor`.
-/

public section

namespace Papers.arxiv_1404_1567

/-! ### Section 1: Matrix reachability finset form and majorization-supported hypermatrices -/

section ReachSetFilter

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For an entrywise nonnegative square matrix `A`, the `k`-step reachability set `A.reachSet k j`
is the finset of vertices `u` reachable from `j` by a directed walk of length `k` in the reversed
support digraph `A.supportDigraph.reverse`. -/
theorem matrix_reachSet_eq_filter_nonempty_arrowWalk {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (k : ℕ) (j : V)
    [DecidablePred fun u : V ↦
      Nonempty {p : TauCeti.ArrowWalk A.supportDigraph.reverse.AdjHom j u // p.length = k}] :
    A.reachSet k j = Finset.univ.filter fun u ↦
      Nonempty {p : TauCeti.ArrowWalk A.supportDigraph.reverse.AdjHom j u // p.length = k} := by
  ext u
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ u)]
  exact mem_reachSet_iff_nonempty_arrowWalk hA k j u

end ReachSetFilter

section MajorizationSupportedTheory

open Hypermatrix

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- For a nonnegative majorization-supported order-`m` (`2 ≤ m`) hypermatrix `A`, the `k`-step
reachability set `A.reachSet k j` (`1 ≤ k`) coincides with `(A.majorizationMatrix).reachSet k j`. -/
theorem reachSet_eq_matrix_reachSet_majorizationMatrix (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonneg) (hsupp : A.IsMajorizationSupported) {k : ℕ} (hk : 1 ≤ k) (j : V) :
    A.reachSet k j = A.majorizationMatrix.reachSet k j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction d with
  | zero =>
    ext u
    rw [Nat.zero_add, mem_reachSet_one_iff (by omega), Matrix.mem_reachSet_iff, pow_one]
  | succ d ih =>
    ext u
    rw [reachSet_succ, mem_supportStep_iff, Matrix.mem_reachSet_iff, pow_succ', Matrix.mul_apply]
    have hM_nn : ∀ x y : V, 0 ≤ A.majorizationMatrix x y :=
      majorizationMatrix_nonneg_of_isNonneg hA
    rw [Finset.sum_pos_iff_of_nonneg fun v _ ↦
      mul_nonneg (hM_nn u v) (Matrix.pow_apply_nonneg hM_nn (d + 1) v j)]
    constructor
    · rintro ⟨idx, h0, hrest, hpos⟩
      let p₁ : Fin m := ⟨1, by omega⟩
      have hconst : ∀ p : Fin m, p.1 ≠ 0 → idx p = idx p₁ := fun p hp ↦ by
        by_contra hne
        exact absurd (hsupp idx ⟨p, p₁, hp, by simp [p₁], hne⟩) (ne_of_gt hpos)
      have hidx_eq : idx = majorizationIdx m u (idx p₁) := by
        ext p
        by_cases hp : p.1 = 0
        · have hp0 : p = ⟨0, by omega⟩ := Fin.ext hp
          simp [hp0, majorizationIdx_apply, h0 (by omega)]
        · simp [majorizationIdx_apply, hp, hconst p hp]
      have huv : 0 < A.majorizationMatrix u (idx p₁) := by
        rw [majorizationMatrix_apply, ← hidx_eq]
        exact hpos
      have hv_mem : idx p₁ ∈ A.majorizationMatrix.reachSet (d + 1) j :=
        ih ▸ hrest p₁ (by simp [p₁])
      rw [Matrix.mem_reachSet_iff] at hv_mem
      exact ⟨idx p₁, Finset.mem_univ _, mul_pos huv hv_mem⟩
    · rintro ⟨v, _, hmul⟩
      have huv : 0 < A.majorizationMatrix u v :=
        pos_of_mul_pos_left hmul (Matrix.pow_apply_nonneg hM_nn (d + 1) v j)
      have hv_mem : v ∈ A.reachSet (d + 1) j := by
        rw [ih, Matrix.mem_reachSet_iff]
        exact pos_of_mul_pos_right hmul (hM_nn u v)
      refine ⟨majorizationIdx m u v, fun _ ↦ rfl,
        fun p hp ↦ by simpa [majorizationIdx_apply, hp] using hv_mem, ?_⟩
      rwa [majorizationMatrix_apply] at huv

/-- If a primitive order-`m` (`2 ≤ m`) hypermatrix `A` on finite `V` is majorization-supported and
its majorization matrix `A.majorizationMatrix` is primitive, then
`A.primitiveDegree = A.majorizationMatrix.primitiveIndex`. -/
theorem primitiveDegree_eq_majorizationMatrix_primitiveIndex_of_isPrimitive
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hprim : A.IsPrimitive)
    (hsupp : A.IsMajorizationSupported) (hM : Matrix.IsPrimitive A.majorizationMatrix) :
    A.primitiveDegree = A.majorizationMatrix.primitiveIndex := by
  have hA : A.IsNonneg := hprim.1
  have hk₁ : 0 < A.primitiveDegree := hprim.primitiveDegree_pos
  have hk₂ : 0 < A.majorizationMatrix.primitiveIndex := hM.primitiveIndex_pos
  apply le_antisymm
  · refine primitiveDegree_le_of_majorizationMatrix_shaoPow_pos hm hA hk₂ fun u j ↦ ?_
    rw [← mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by omega) hA hk₂,
      reachSet_eq_matrix_reachSet_majorizationMatrix hm hA hsupp hk₂, Matrix.mem_reachSet_iff]
    exact hM.pow_primitiveIndex_pos u j
  · refine Matrix.primitiveIndex_le hk₁ fun u j ↦ ?_
    rw [← Matrix.mem_reachSet_iff,
      ← reachSet_eq_matrix_reachSet_majorizationMatrix hm hA hsupp hk₁,
      mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by omega) hA hk₁]
    exact hprim.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j

/-- For a nonnegative majorization-supported order-`m` (`2 ≤ m`) hypermatrix `A` on finite `V`
whose majorization matrix is primitive, `A` is primitive and its primitive degree equals
`A.majorizationMatrix.primitiveIndex`. -/
theorem primitiveDegree_eq_majorizationMatrix_primitiveIndex (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (hsupp : A.IsMajorizationSupported)
    (hM : Matrix.IsPrimitive A.majorizationMatrix) :
    A.primitiveDegree = A.majorizationMatrix.primitiveIndex :=
  primitiveDegree_eq_majorizationMatrix_primitiveIndex_of_isPrimitive hm
    (isPrimitive_of_isPrimitive_majorizationMatrix hm hA hM) hsupp hM

/-- For `2 ≤ m`, the canonical lift `ofMajorizationMatrix m M` is primitive iff `M` is
primitive. -/
theorem isPrimitive_ofMajorizationMatrix_iff {m : ℕ} (hm : 2 ≤ m) (M : Matrix V V ℝ) :
    (ofMajorizationMatrix m M).IsPrimitive ↔ M.IsPrimitive := by
  refine ⟨fun hT ↦ ?_, fun hM ↦ ?_⟩
  · have hT_nn := hT.1
    let k := (ofMajorizationMatrix m M).primitiveDegree
    have hk : 0 < k := hT.primitiveDegree_pos
    refine ⟨(isNonneg_ofMajorizationMatrix_iff hm M).mp hT_nn, k, hk, fun u j ↦ ?_⟩
    have hmem : u ∈ (ofMajorizationMatrix m M).majorizationMatrix.reachSet k j := by
      rw [← reachSet_eq_matrix_reachSet_majorizationMatrix hm hT_nn
        (isMajorizationSupported_ofMajorizationMatrix m M) hk,
        mem_reachSet_iff_majorizationMatrix_shaoPow_pos (by omega) hT_nn hk]
      exact hT.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j
    rwa [majorizationMatrix_ofMajorizationMatrix hm M, Matrix.mem_reachSet_iff] at hmem
  · refine isPrimitive_of_isPrimitive_majorizationMatrix hm
      ((isNonneg_ofMajorizationMatrix_iff hm M).mpr hM.nonneg) ?_
    rwa [majorizationMatrix_ofMajorizationMatrix hm M]

/-- For `2 ≤ m` and an entrywise nonnegative square matrix `M`, the primitive degree of
`ofMajorizationMatrix m M` equals `M.primitiveIndex`. -/
theorem primitiveDegree_ofMajorizationMatrix {m : ℕ} (hm : 2 ≤ m) {M : Matrix V V ℝ}
    (hM_nn : ∀ i j : V, 0 ≤ M i j) :
    (ofMajorizationMatrix m M).primitiveDegree = M.primitiveIndex := by
  by_cases hM : M.IsPrimitive
  · have hT := (isPrimitive_ofMajorizationMatrix_iff hm M).mpr hM
    have hM' : Matrix.IsPrimitive (ofMajorizationMatrix m M).majorizationMatrix := by
      rwa [majorizationMatrix_ofMajorizationMatrix hm M]
    rw [primitiveDegree_eq_majorizationMatrix_primitiveIndex_of_isPrimitive hm hT
      (isMajorizationSupported_ofMajorizationMatrix m M) hM',
      majorizationMatrix_ofMajorizationMatrix hm M]
  · have hT_np : ¬ (ofMajorizationMatrix m M).IsPrimitive :=
      mt (isPrimitive_ofMajorizationMatrix_iff hm M).mp hM
    rw [primitiveDegree_eq_zero_of_isNonneg_of_not_isPrimitive
      ((isNonneg_ofMajorizationMatrix_iff hm M).mpr hM_nn) hT_np,
      Matrix.primitiveIndex_eq_zero_of_nonneg_of_not_isPrimitive hM_nn hM]

end MajorizationSupportedTheory

/-! ### Section 2: Frobenius non-representability at `ab - a - b` -/

section FrobeniusNonRepresentability

/-- For coprime positive integers `a` and `b`, the equation `a * x + b * y = a * b - a - b` has no
nonnegative integer solutions `(x, y)`. -/
theorem coprime_not_exists_nat_mul_add_mul_eq_mul_sub_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    ¬ ∃ x y : ℕ, (a : ℤ) * x + (b : ℤ) * y = (a : ℤ) * b - a - b := by
  rintro ⟨x, y, hxy⟩
  have hab_pos : 0 < (a : ℤ) * b := Int.mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  refine hcop.mul_add_mul_ne_mul (Nat.succ_ne_zero x) (Nat.succ_ne_zero y) ?_
  zify
  linarith

/-- Natural-number corollary: for coprime `a, b` satisfying `a + b ≤ a * b`, the equation
`a * x + b * y = a * b - (a + b)` has no solutions `(x, y)` in `ℕ`. -/
theorem coprime_not_exists_mul_add_mul_eq_mul_sub_add {a b : ℕ} (hab : a + b ≤ a * b)
    (hcop : Nat.Coprime a b) :
    ¬ ∃ x y : ℕ, a * x + b * y = a * b - (a + b) := by
  rintro ⟨x, y, hxy⟩
  refine hcop.mul_add_mul_ne_mul (Nat.succ_ne_zero x) (Nat.succ_ne_zero y) ?_
  calc (x + 1) * a + (y + 1) * b = (a * x + b * y) + (a + b) := by ring
    _ = a * b := by rw [hxy, Nat.sub_add_cancel hab]

end FrobeniusNonRepresentability

/-! ### Section 3: Wielandt matrix `M_1`, base tensor `A_0`, and exact reachability analysis -/

section WielandtMatrixReachability

open Matrix

private lemma wielandtMatrix_pos_iff {n : ℕ} (i j : Fin n) :
    0 < wielandtMatrix n i j ↔
      ((i : ℕ) = 0 ∧ ((j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1)) ∨ (i : ℕ) = (j : ℕ) + 1 := by
  rw [wielandtMatrix_apply]; split_ifs with h <;> simp [h]

private lemma wielandtMatrix_pos_of_pos_val {n : ℕ} {u v : Fin n} (hu : u.1 ≠ 0) :
    0 < wielandtMatrix n u v ↔ v = ⟨u.1 - 1, by have := u.2; omega⟩ := by
  rw [wielandtMatrix_pos_iff, Fin.ext_iff]; dsimp; omega

private lemma mem_reachSet_succ_wielandtMatrix_iff {n : ℕ} (k : ℕ) (j u : Fin n) :
    u ∈ (wielandtMatrix n).reachSet (k + 1) j ↔
      ∃ v : Fin n, 0 < wielandtMatrix n u v ∧ v ∈ (wielandtMatrix n).reachSet k j := by
  rw [mem_reachSet_iff, pow_succ', Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg fun v _ ↦
    mul_nonneg (wielandtMatrix_nonneg n u v)
      (Matrix.pow_apply_nonneg (wielandtMatrix_nonneg n) k v j)]
  refine ⟨fun ⟨v, _, hmul⟩ ↦ ⟨v,
      pos_of_mul_pos_left hmul (Matrix.pow_apply_nonneg (wielandtMatrix_nonneg n) k v j), ?_⟩,
    fun ⟨v, huv, hv⟩ ↦ ⟨v, Finset.mem_univ v, mul_pos huv ((mem_reachSet_iff _ _ _ _).mp hv)⟩⟩
  rw [mem_reachSet_iff]
  exact pos_of_mul_pos_right hmul (wielandtMatrix_nonneg n u v)

/-- Exact arithmetic characterization of `u ∈ (wielandtMatrix n).reachSet k ⟨n - 2, _⟩` (`3 ≤ n`)
in terms of nonnegative integer combinations of the cycle lengths `n` and `n - 1`. -/
theorem mem_reachSet_wielandtMatrix_iff {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (u : Fin n) :
    u ∈ (wielandtMatrix n).reachSet k ⟨n - 2, by omega⟩ ↔
      if u.1 = n - 2 then
        ∃ a b : ℕ, k = n * a + (n - 1) * b
      else if u.1 = n - 1 then
        ∃ a b : ℕ, k = 1 + n * a + (n - 1) * b
      else
        (∃ a b : ℕ, k = (u.1 + 1) + n * a + (n - 1) * b) ∨
          (∃ a b : ℕ, k = (u.1 + 2) + n * a + (n - 1) * b) := by
  induction k generalizing u with
  | zero =>
    rw [mem_reachSet_iff, pow_zero, Matrix.one_apply]
    by_cases hu_eq : u = ⟨n - 2, by omega⟩
    · subst hu_eq; simp only [↓reduceIte, zero_lt_one, true_iff]; exact ⟨0, 0, by simp⟩
    · have hu_val : u.1 ≠ n - 2 := fun h ↦ hu_eq (Fin.ext h)
      simp only [hu_eq, ↓reduceIte, lt_irrefl, hu_val, false_iff]
      split_ifs
      · rintro ⟨a, b, hab⟩; omega
      · rintro (⟨a, b, hab⟩ | ⟨a, b, hab⟩) <;> omega
  | succ k ih =>
    rw [mem_reachSet_succ_wielandtMatrix_iff]
    split_ifs with hu_sub2 hu_last
    · have hu0 : u.1 ≠ 0 := by omega
      simp_rw [wielandtMatrix_pos_of_pos_val hu0, exists_eq_left, ih]
      have hv_ne2 : (⟨u.1 - 1, by have := u.2; omega⟩ : Fin n).1 ≠ n - 2 := by dsimp; omega
      have hv_ne1 : (⟨u.1 - 1, by have := u.2; omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      simp only [hv_ne2, hv_ne1, ↓reduceIte]
      constructor
      · rintro (⟨a, b, hab⟩ | ⟨a, b, hab⟩)
        · exact ⟨a, b + 1, by
            calc k + 1 = (n - 1) + n * a + (n - 1) * b := by omega
              _ = n * a + (n - 1) * (b + 1) := by ring⟩
        · exact ⟨a + 1, b, by
            calc k + 1 = n + n * a + (n - 1) * b := by omega
              _ = n * (a + 1) + (n - 1) * b := by ring⟩
      · rintro ⟨a, b, hab⟩
        rcases a with _ | a'
        · rcases b with _ | b'
          · simp at hab
          · have hb' : (n - 1) * (b' + 1) = (n - 1) + (n - 1) * b' := by ring
            exact Or.inl ⟨0, b', by omega⟩
        · have ha' : n * (a' + 1) = n + n * a' := by ring
          exact Or.inr ⟨a', b, by omega⟩
    · have hu0 : u.1 ≠ 0 := by omega
      simp_rw [wielandtMatrix_pos_of_pos_val hu0, exists_eq_left, ih]
      have hv_eq2 : (⟨u.1 - 1, by have := u.2; omega⟩ : Fin n).1 = n - 2 := by dsimp; omega
      split_ifs with h
      · constructor <;> rintro ⟨a, b, hab⟩ <;> exact ⟨a, b, by omega⟩
      · exact absurd hv_eq2 h
    · by_cases hu0 : u.1 = 0
      · rw [hu0]
        constructor
        · rintro ⟨v, huv, hv⟩
          rw [wielandtMatrix_pos_iff] at huv
          have hv_or : v = ⟨n - 2, by omega⟩ ∨ v = ⟨n - 1, by omega⟩ := by
            rcases huv with ⟨-, h | h⟩ | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
            · omega
          rcases hv_or with rfl | rfl
          · rw [ih] at hv; simp only [↓reduceIte] at hv
            obtain ⟨a, b, rfl⟩ := hv; exact Or.inl ⟨a, b, by omega⟩
          · rw [ih] at hv
            have hne : (⟨n - 1, by omega⟩ : Fin n).1 ≠ n - 2 := by dsimp; omega
            simp only [hne, ↓reduceIte] at hv
            obtain ⟨a, b, rfl⟩ := hv; exact Or.inr ⟨a, b, by omega⟩
        · rintro (⟨a, b, hab⟩ | ⟨a, b, hab⟩)
          · refine ⟨⟨n - 2, by omega⟩, (wielandtMatrix_pos_iff _ _).mpr (Or.inl ⟨hu0, Or.inl rfl⟩),
              ?_⟩
            rw [ih]; simp only [↓reduceIte]; exact ⟨a, b, by omega⟩
          · refine ⟨⟨n - 1, by omega⟩, (wielandtMatrix_pos_iff _ _).mpr (Or.inl ⟨hu0, Or.inr rfl⟩),
              ?_⟩
            rw [ih]
            have hne : (⟨n - 1, by omega⟩ : Fin n).1 ≠ n - 2 := by dsimp; omega
            simp only [hne, ↓reduceIte]; exact ⟨a, b, by omega⟩
      · simp_rw [wielandtMatrix_pos_of_pos_val hu0, exists_eq_left, ih]
        have hv_ne2 : (⟨u.1 - 1, by have := u.2; omega⟩ : Fin n).1 ≠ n - 2 := by
          have := u.2; dsimp; omega
        have hv_ne1 : (⟨u.1 - 1, by have := u.2; omega⟩ : Fin n).1 ≠ n - 1 := by
          have := u.2; dsimp; omega
        simp only [hv_ne2, hv_ne1, ↓reduceIte]
        constructor <;> rintro (⟨a, b, hab⟩ | ⟨a, b, hab⟩)
        · exact Or.inl ⟨a, b, by omega⟩
        · exact Or.inr ⟨a, b, by omega⟩
        · exact Or.inl ⟨a, b, by omega⟩
        · exact Or.inr ⟨a, b, by omega⟩

private lemma coprime_self_sub_one {n : ℕ} (hn : 1 ≤ n) : Nat.Coprime n (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp

/-- At step `k = n ^ 2 - 3 * n + 2` (`3 ≤ n`), `(wielandtMatrix n).reachSet k ⟨n - 2, _⟩` equals
every vertex of `Fin n` except `⟨n - 1, _⟩`. -/
theorem reachSet_wielandtMatrix_sq_sub_three_mul_add_two {n : ℕ} (hn : 3 ≤ n) :
    (wielandtMatrix n).reachSet (n ^ 2 - 3 * n + 2) ⟨n - 2, by omega⟩ =
      Finset.univ.erase ⟨n - 1, by omega⟩ := by
  have h3n : 3 * n ≤ n ^ 2 := by nlinarith
  ext u
  rw [mem_reachSet_wielandtMatrix_iff hn, Finset.mem_erase, and_iff_left (Finset.mem_univ u),
    ne_eq, Fin.ext_iff]
  dsimp
  split_ifs with hu_sub2 hu_last
  · simp only [show u.1 ≠ n - 1 by omega, not_false_eq_true, iff_true]
    exact ⟨0, n - 2, by zify [h3n, show 1 ≤ n by omega, show 2 ≤ n by omega]; ring⟩
  · simp only [hu_last, not_true_eq_false, iff_false]
    rintro ⟨a, b, hab⟩
    have hcop : Nat.Coprime n (n - 1) := coprime_self_sub_one (by omega)
    refine coprime_not_exists_nat_mul_add_mul_eq_mul_sub_add (by omega) (by omega) hcop
      ⟨a, b, ?_⟩
    have hab_z : ((n ^ 2 - 3 * n + 2 : ℕ) : ℤ) =
        1 + (n : ℤ) * a + ((n - 1 : ℕ) : ℤ) * b := by exact_mod_cast hab
    have htarget : ((n ^ 2 - 3 * n + 2 : ℕ) : ℤ) - 1 =
        (n : ℤ) * ((n - 1 : ℕ) : ℤ) - (n : ℤ) - ((n - 1 : ℕ) : ℤ) := by
      zify [h3n, show 1 ≤ n by omega]; ring
    linarith
  · simp only [hu_last, not_false_eq_true, iff_true]
    have hu_le : u.1 + 3 ≤ n := by have := u.2; omega
    exact Or.inr ⟨n - (u.1 + 3), u.1, by zify [h3n, hu_le, show 1 ≤ n by omega]; ring⟩

/-- For `3 ≤ n`, there is no directed walk of length `n ^ 2 - 3 * n + 2` from `⟨n - 2, _⟩` to
`⟨n - 1, _⟩` in `(wielandtMatrix n).supportDigraph.reverse`. -/
theorem isEmpty_arrowWalk_wielandtMatrix_sq_sub_three_mul_add_two {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty {p : TauCeti.ArrowWalk (wielandtMatrix n).supportDigraph.reverse.AdjHom
      ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ // p.length = n ^ 2 - 3 * n + 2} := by
  rw [← not_nonempty_iff,
    ← mem_reachSet_iff_nonempty_arrowWalk (wielandtMatrix_nonneg n) (n ^ 2 - 3 * n + 2)
      ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩,
    reachSet_wielandtMatrix_sq_sub_three_mul_add_two hn]
  simp

/-- At step `k = n ^ 2 - 3 * n + 3` (`3 ≤ n`), `(wielandtMatrix n).reachSet k ⟨n - 2, _⟩` is all
of `Finset.univ`. -/
theorem reachSet_wielandtMatrix_sq_sub_three_mul_add_three {n : ℕ} (hn : 3 ≤ n) :
    (wielandtMatrix n).reachSet (n ^ 2 - 3 * n + 3) ⟨n - 2, by omega⟩ = Finset.univ := by
  ext u
  simp only [Finset.mem_univ, iff_true]
  rw [show n ^ 2 - 3 * n + 3 = (n ^ 2 - 3 * n + 2) + 1 from rfl,
    mem_reachSet_succ_wielandtMatrix_iff, reachSet_wielandtMatrix_sq_sub_three_mul_add_two hn]
  by_cases hu0 : u.1 = 0
  · refine ⟨⟨n - 2, by omega⟩, (wielandtMatrix_pos_iff _ _).mpr (Or.inl ⟨hu0, Or.inl rfl⟩), ?_⟩
    rw [Finset.mem_erase, ne_eq, Fin.ext_iff]; dsimp; exact ⟨by omega, Finset.mem_univ _⟩
  · refine ⟨⟨u.1 - 1, by have := u.2; omega⟩, (wielandtMatrix_pos_iff _ _).mpr
      (Or.inr (by dsimp; omega)), ?_⟩
    rw [Finset.mem_erase, ne_eq, Fin.ext_iff]
    have := u.2; dsimp; exact ⟨by omega, Finset.mem_univ _⟩

end WielandtMatrixReachability

section WielandtCycleShift

open Hypermatrix

/-- For any order-`m` (`1 ≤ m`) hypermatrix `B` on `Fin n` (`3 ≤ n`) with
`B.majorizationMatrix = Matrix.wielandtMatrix n`, the `1`-step reachability set from `⟨n - 1, _⟩`
is `{⟨0, _⟩}`. -/
theorem reachSet_one_of_majorizationMatrix_eq_wielandtMatrix_last {m n : ℕ} (hm : 1 ≤ m)
    (hn : 3 ≤ n) {B : Hypermatrix m (Fin n) ℝ}
    (hM : B.majorizationMatrix = Matrix.wielandtMatrix n) :
    B.reachSet 1 ⟨n - 1, by omega⟩ = {⟨0, by omega⟩} := by
  ext u
  rw [mem_reachSet_one_iff hm, hM, Matrix.wielandtMatrix_apply, Finset.mem_singleton, Fin.ext_iff]
  have := u.2; dsimp at *
  split_ifs with h <;> simp only [zero_lt_one, lt_irrefl, true_iff, false_iff] <;> omega

/-- For any order-`m` (`1 ≤ m`) hypermatrix `B` on `Fin n` (`3 ≤ n`) with
`B.majorizationMatrix = Matrix.wielandtMatrix n` and `j.1 < n - 2`, the `1`-step reachability set
from `j` is `{⟨j.1 + 1, _⟩}`. -/
theorem reachSet_one_of_majorizationMatrix_eq_wielandtMatrix_of_lt {m n : ℕ} (hm : 1 ≤ m)
    (hn : 3 ≤ n) {B : Hypermatrix m (Fin n) ℝ}
    (hM : B.majorizationMatrix = Matrix.wielandtMatrix n) {j : Fin n} (hj : j.1 < n - 2) :
    B.reachSet 1 j = {⟨j.1 + 1, by omega⟩} := by
  ext u
  rw [mem_reachSet_one_iff hm, hM, Matrix.wielandtMatrix_apply, Finset.mem_singleton, Fin.ext_iff]
  have := u.2; dsimp at *
  split_ifs with h <;> simp only [zero_lt_one, lt_irrefl, true_iff, false_iff] <;> omega

/-- For any order-`m` (`1 ≤ m`) hypermatrix `B` on `Fin n` (`3 ≤ n`) with
`B.majorizationMatrix = Matrix.wielandtMatrix n`, the `1`-step reachability set from `⟨n - 2, _⟩`
is `{⟨0, _⟩, ⟨n - 1, _⟩}`. -/
theorem reachSet_one_of_majorizationMatrix_eq_wielandtMatrix_sub_two {m n : ℕ} (hm : 1 ≤ m)
    (hn : 3 ≤ n) {B : Hypermatrix m (Fin n) ℝ}
    (hM : B.majorizationMatrix = Matrix.wielandtMatrix n) :
    B.reachSet 1 ⟨n - 2, by omega⟩ = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
  ext u
  rw [mem_reachSet_one_iff hm, hM, Matrix.wielandtMatrix_apply, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
  have := u.2; dsimp at *
  split_ifs with h <;> simp only [zero_lt_one, lt_irrefl, true_iff, false_iff] <;> omega

private lemma reachSet_singleton_along_cycle {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    {B : Hypermatrix m (Fin n) ℝ} (hM : B.majorizationMatrix = Matrix.wielandtMatrix n)
    {j : Fin n} {t : ℕ} (ht : t ≤ n - 2 - j.1) :
    B.reachSet t j = {⟨j.1 + t, by omega⟩} := by
  induction t generalizing j with
  | zero => rw [reachSet_zero]; simp
  | succ t ih =>
    have h1 : B.reachSet 1 j = B.reachSet 0 ⟨j.1 + 1, by omega⟩ := by
      rw [reachSet_one_of_majorizationMatrix_eq_wielandtMatrix_of_lt hm hn hM (by omega),
        reachSet_zero]
    have hshift := reachSet_eq_reachSet_of_eq h1 t
    rw [Nat.zero_add, show 1 + t = t + 1 by omega] at hshift
    rw [hshift, ih (j := ⟨j.1 + 1, by omega⟩) (by dsimp; omega)]
    congr 1; ext; dsimp; omega

/-- Cycle-shift identity for `j.1 ≤ n - 2`: `B.reachSet (n - 1 - j.1) j` coincides with
`B.reachSet 1 ⟨n - 2, _⟩` whenever `B.majorizationMatrix = Matrix.wielandtMatrix n`. -/
theorem reachSet_sub_of_majorizationMatrix_eq_wielandtMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    {B : Hypermatrix m (Fin n) ℝ} (hM : B.majorizationMatrix = Matrix.wielandtMatrix n)
    {j : Fin n} (hj : j.1 ≤ n - 2) :
    B.reachSet (n - 1 - j.1) j = B.reachSet 1 ⟨n - 2, by omega⟩ := by
  rw [show n - 1 - j.1 = (n - 2 - j.1) + 1 by omega, reachSet_succ,
    reachSet_singleton_along_cycle hm hn hM (le_refl _)]
  have htarget : (⟨j.1 + (n - 2 - j.1), by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := by
    ext; dsimp; omega
  rw [htarget, ← reachSet_zero B ⟨n - 2, by omega⟩, ← reachSet_succ]

/-- Full-cycle shift identity from `⟨n - 1, _⟩`: `B.reachSet n ⟨n - 1, _⟩` coincides with
`B.reachSet 1 ⟨n - 2, _⟩` whenever `B.majorizationMatrix = Matrix.wielandtMatrix n`. -/
theorem reachSet_last_of_majorizationMatrix_eq_wielandtMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    {B : Hypermatrix m (Fin n) ℝ} (hM : B.majorizationMatrix = Matrix.wielandtMatrix n) :
    B.reachSet n ⟨n - 1, by omega⟩ = B.reachSet 1 ⟨n - 2, by omega⟩ := by
  have h1 : B.reachSet 1 ⟨n - 1, by omega⟩ = B.reachSet 0 ⟨0, by omega⟩ := by
    rw [reachSet_one_of_majorizationMatrix_eq_wielandtMatrix_last hm hn hM, reachSet_zero]
  have hstep := reachSet_eq_reachSet_of_eq h1 (n - 1)
  rw [show 1 + (n - 1) = n by omega, Nat.zero_add] at hstep
  rw [hstep]
  exact reachSet_sub_of_majorizationMatrix_eq_wielandtMatrix hm hn hM
    (j := ⟨0, by omega⟩) (Nat.zero_le _)

private lemma indexPrimitiveDegree_of_cycle_shift {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {B : Hypermatrix m (Fin n) ℝ} (hM : B.majorizationMatrix = Matrix.wielandtMatrix n)
    (hj₀ : B.IsIndexPrimitive ⟨n - 2, by omega⟩) {j : Fin n} {d : ℕ} (hd : 1 ≤ d)
    (hshift : B.reachSet d j = B.reachSet 1 ⟨n - 2, by omega⟩)
    (hsingle : ∀ t : ℕ, 1 ≤ t → t < d → ∃ v : Fin n, B.reachSet t j = {v}) :
    B.IsIndexPrimitive j ∧
      B.indexPrimitiveDegree j = (d - 1) + B.indexPrimitiveDegree ⟨n - 2, by omega⟩ := by
  have hm1 : 1 ≤ m := by omega
  let γ₀ := B.indexPrimitiveDegree ⟨n - 2, by omega⟩
  have hγ₀_pos : 0 < γ₀ := indexPrimitiveDegree_pos_of_isIndexPrimitive hj₀
  have hγ₀_full : B.reachSet γ₀ ⟨n - 2, by omega⟩ = Finset.univ :=
    reachSet_indexPrimitiveDegree hm1 hj₀
  have hγ₀_ne1 : γ₀ ≠ 1 := fun h1 ↦ by
    have hmem : (⟨1, by omega⟩ : Fin n) ∈ B.reachSet 1 ⟨n - 2, by omega⟩ :=
      (h1 ▸ hγ₀_full) ▸ Finset.mem_univ _
    rw [reachSet_one_of_majorizationMatrix_eq_wielandtMatrix_sub_two hm1 hn hM] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem; omega
  have hγ₀_ge2 : 2 ≤ γ₀ := by omega
  have htarget_full : B.reachSet ((d - 1) + γ₀) j = Finset.univ := by
    have hstep := reachSet_eq_reachSet_of_eq hshift (γ₀ - 1)
    rw [show d + (γ₀ - 1) = (d - 1) + γ₀ by omega, show 1 + (γ₀ - 1) = γ₀ by omega] at hstep
    exact hstep.trans hγ₀_full
  have hj_prim : B.IsIndexPrimitive j :=
    (isIndexPrimitive_iff_exists_reachSet_eq_univ hm1 j).mpr
      ⟨hj₀.1, (d - 1) + γ₀, by omega, htarget_full⟩
  refine ⟨hj_prim, le_antisymm
    (indexPrimitiveDegree_le_of_reachSet_eq_univ hm1 hj_prim (by omega) htarget_full) ?_⟩
  by_contra hlt; push Not at hlt
  let t := B.indexPrimitiveDegree j
  have ht_pos : 1 ≤ t := indexPrimitiveDegree_pos_of_isIndexPrimitive hj_prim
  have ht_full : B.reachSet t j = Finset.univ := reachSet_indexPrimitiveDegree hm1 hj_prim
  by_cases ht_lt : t < d
  · obtain ⟨v, hv⟩ := hsingle t ht_pos ht_lt
    have hc := congrArg Finset.card (hv.symm.trans ht_full)
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega
  · have hstep := reachSet_eq_reachSet_of_eq hshift (t - d)
    rw [show d + (t - d) = t by omega] at hstep
    have hle_γ₀ := indexPrimitiveDegree_le_of_reachSet_eq_univ hm1 hj₀ (by omega)
      (hstep.symm.trans ht_full)
    change γ₀ ≤ 1 + (t - d) at hle_γ₀
    change t < (d - 1) + γ₀ at hlt
    omega

private lemma indexPrimitiveDegree_of_majorizationMatrix_eq_wielandtMatrix_last {m n : ℕ}
    (hm : 2 ≤ m) (hn : 3 ≤ n) {B : Hypermatrix m (Fin n) ℝ}
    (hM : B.majorizationMatrix = Matrix.wielandtMatrix n)
    (hj₀ : B.IsIndexPrimitive ⟨n - 2, by omega⟩) :
    B.IsIndexPrimitive ⟨n - 1, by omega⟩ ∧
      B.indexPrimitiveDegree ⟨n - 1, by omega⟩ =
        (n - 1) + B.indexPrimitiveDegree ⟨n - 2, by omega⟩ := by
  refine indexPrimitiveDegree_of_cycle_shift hm hn hM hj₀ (d := n) (by omega)
    (reachSet_last_of_majorizationMatrix_eq_wielandtMatrix (by omega) hn hM) fun t ht1 htn ↦ ?_
  have h1 : B.reachSet 1 ⟨n - 1, by omega⟩ = B.reachSet 0 ⟨0, by omega⟩ := by
    rw [reachSet_one_of_majorizationMatrix_eq_wielandtMatrix_last (by omega) hn hM, reachSet_zero]
  have hstep := reachSet_eq_reachSet_of_eq h1 (t - 1)
  rw [show 1 + (t - 1) = t by omega, Nat.zero_add,
    reachSet_singleton_along_cycle (by omega) hn hM (j := ⟨0, by omega⟩) (by dsimp; omega)] at hstep
  exact ⟨_, hstep⟩

private lemma isPrimitive_and_primitiveDegree_of_majorizationMatrix_eq_wielandtMatrix {m n : ℕ}
    (hm : 2 ≤ m) (hn : 3 ≤ n) {B : Hypermatrix m (Fin n) ℝ}
    (hM : B.majorizationMatrix = Matrix.wielandtMatrix n)
    (hj₀ : B.IsIndexPrimitive ⟨n - 2, by omega⟩) :
    B.IsPrimitive ∧
      B.primitiveDegree = (n - 1) + B.indexPrimitiveDegree ⟨n - 2, by omega⟩ := by
  have hle_case : ∀ {j : Fin n}, j.1 ≤ n - 2 →
      B.IsIndexPrimitive j ∧
        B.indexPrimitiveDegree j = (n - 2 - j.1) + B.indexPrimitiveDegree ⟨n - 2, by omega⟩ := by
    intro j hj
    have hd : (n - 1 - j.1) - 1 = n - 2 - j.1 := by omega
    simpa [hd] using indexPrimitiveDegree_of_cycle_shift hm hn hM hj₀ (d := n - 1 - j.1) (by omega)
      (reachSet_sub_of_majorizationMatrix_eq_wielandtMatrix (by omega) hn hM hj)
      fun t _ htd ↦ ⟨_, reachSet_singleton_along_cycle (by omega) hn hM (by omega)⟩
  have hlast_case := indexPrimitiveDegree_of_majorizationMatrix_eq_wielandtMatrix_last hm hn hM hj₀
  have hall : ∀ j : Fin n, B.IsIndexPrimitive j := fun j ↦ by
    by_cases hj : j.1 ≤ n - 2
    · exact (hle_case hj).1
    · have := j.2
      have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hj_eq ▸ hlast_case.1
  have hprim : B.IsPrimitive := (isPrimitive_iff_forall_isIndexPrimitive hm).mpr hall
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨hprim, ?_⟩
  rw [primitiveDegree_eq_sup_indexPrimitiveDegree hm hprim]
  refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
  · by_cases hj : j.1 ≤ n - 2
    · rw [(hle_case hj).2]; omega
    · have := j.2; rw [Fin.ext (by dsimp; omega : j.1 = (⟨n - 1, by omega⟩ : Fin n).1),
        hlast_case.2]
  · rw [← hlast_case.2]
    exact Finset.le_sup (f := B.indexPrimitiveDegree)
      (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))

private lemma card_le_card_supportStep_of_wielandtMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    {B : Hypermatrix m (Fin n) ℝ} (hM : B.majorizationMatrix = Matrix.wielandtMatrix n)
    (S : Finset (Fin n)) :
    S.card ≤ (supportStep B S).card := by
  let rot : Fin n → Fin n := fun v ↦ ⟨(v.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hrot_inj : Function.Injective rot := by
    intro v₁ v₂ heq
    have hval := congrArg Fin.val heq; have := v₁.2; have := v₂.2; dsimp [rot] at hval; ext
    by_cases h1 : v₁.1 < n - 1 <;> by_cases h2 : v₂.1 < n - 1
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), show v₂.1 + 1 = n by omega, Nat.mod_self] at hval; omega
    · rw [show v₁.1 + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · omega
  have hsub : S.image rot ⊆ supportStep B S := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hv_lt_n := v.2
    have hpos : 0 < B.majorizationMatrix (rot v) v := by
      rw [hM, Matrix.wielandtMatrix_apply]
      by_cases hv_lt : v.1 < n - 1
      · simp [show (rot v).1 = v.1 + 1 from Nat.mod_eq_of_lt (by omega)]
      · have hmod : (rot v).1 = 0 := by
          dsimp [rot]; rw [show v.1 + 1 = n by omega, Nat.mod_self]
        simp [hmod, show v.1 = n - 1 by omega]
    have h1 : rot v ∈ B.reachSet 1 v := (mem_reachSet_one_iff hm B (rot v) v).mpr hpos
    rw [reachSet_succ, reachSet_zero] at h1
    exact supportStep_mono (Finset.singleton_subset_iff.mpr hv) h1
  calc S.card = (S.image rot).card := (Finset.card_image_of_injective S hrot_inj).symm
    _ ≤ (supportStep B S).card := Finset.card_le_card hsub

/-- Reachability cardinality monotonicity: for any order-`m` (`1 ≤ m`) hypermatrix `B` on `Fin n`
(`3 ≤ n`) with `B.majorizationMatrix = Matrix.wielandtMatrix n`, `(B.reachSet l j).card ≤
(B.reachSet k j).card` whenever `l ≤ k`. -/
theorem card_reachSet_mono_of_majorizationMatrix_eq_wielandtMatrix {m n : ℕ} (hm : 1 ≤ m)
    (hn : 3 ≤ n) {B : Hypermatrix m (Fin n) ℝ}
    (hM : B.majorizationMatrix = Matrix.wielandtMatrix n) {l k : ℕ} (hlk : l ≤ k) (j : Fin n) :
    (B.reachSet l j).card ≤ (B.reachSet k j).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk; clear hlk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, reachSet_succ]
    exact ih.trans (card_le_card_supportStep_of_wielandtMatrix hm hn hM _)

end WielandtCycleShift

section WielandtBaseTensor

open Hypermatrix

/-- The order-`m`, dimension-`n` Wielandt base tensor `A_0`, obtained by lifting
`Matrix.wielandtMatrix n` via `ofMajorizationMatrix m`. -/
@[expose] noncomputable def wielandtBaseTensor (m n : ℕ) : Hypermatrix m (Fin n) ℝ :=
  ofMajorizationMatrix m (Matrix.wielandtMatrix n)

/-- Definitional unfolding of `wielandtBaseTensor`. -/
theorem wielandtBaseTensor_def (m n : ℕ) :
    wielandtBaseTensor m n = ofMajorizationMatrix m (Matrix.wielandtMatrix n) := rfl

/-- Coordinate evaluation of `wielandtBaseTensor`. -/
@[simp, grind =]
theorem wielandtBaseTensor_apply (m n : ℕ) (idx : Fin m → Fin n) :
    wielandtBaseTensor m n idx = ofMajorizationMatrix m (Matrix.wielandtMatrix n) idx := rfl

/-- For `2 ≤ m`, the majorization matrix of `wielandtBaseTensor m n` is
`Matrix.wielandtMatrix n`. -/
@[simp]
theorem majorizationMatrix_wielandtBaseTensor {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (wielandtBaseTensor m n).majorizationMatrix = Matrix.wielandtMatrix n :=
  majorizationMatrix_ofMajorizationMatrix hm (Matrix.wielandtMatrix n)

/-- Every Wielandt base tensor `wielandtBaseTensor m n` is majorization-supported. -/
theorem isMajorizationSupported_wielandtBaseTensor (m n : ℕ) :
    (wielandtBaseTensor m n).IsMajorizationSupported :=
  isMajorizationSupported_ofMajorizationMatrix m (Matrix.wielandtMatrix n)

/-- For `2 ≤ m`, `wielandtBaseTensor m n` is entrywise nonnegative. -/
theorem isNonneg_wielandtBaseTensor {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (wielandtBaseTensor m n).IsNonneg :=
  (isNonneg_ofMajorizationMatrix_iff hm (Matrix.wielandtMatrix n)).mpr
    (Matrix.wielandtMatrix_nonneg n)

/-- For `2 ≤ m` and `1 ≤ k`, the reachability sets of `wielandtBaseTensor m n` and
`Matrix.wielandtMatrix n` coincide at every vertex `j : Fin n`. -/
theorem reachSet_wielandtBaseTensor_eq_reachSet_wielandtMatrix {m n : ℕ} (hm : 2 ≤ m)
    {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    (wielandtBaseTensor m n).reachSet k j = (Matrix.wielandtMatrix n).reachSet k j := by
  rw [reachSet_eq_matrix_reachSet_majorizationMatrix hm (isNonneg_wielandtBaseTensor hm n)
    (isMajorizationSupported_wielandtBaseTensor m n) hk j,
    majorizationMatrix_wielandtBaseTensor hm n]

/-- At `k = n ^ 2 - 3 * n + 2` (`2 ≤ m`, `3 ≤ n`), `(wielandtBaseTensor m n).reachSet k ⟨n - 2, _⟩`
equals `Finset.univ.erase ⟨n - 1, _⟩`. -/
theorem reachSet_wielandtBaseTensor_sq_sub_three_mul_add_two {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (wielandtBaseTensor m n).reachSet (n ^ 2 - 3 * n + 2) ⟨n - 2, by omega⟩ =
      Finset.univ.erase ⟨n - 1, by omega⟩ := by
  rw [reachSet_wielandtBaseTensor_eq_reachSet_wielandtMatrix hm (by nlinarith),
    reachSet_wielandtMatrix_sq_sub_three_mul_add_two hn]

/-- For `2 ≤ m` and `3 ≤ n`, `wielandtBaseTensor m n` is `⟨n - 2, _⟩`-primitive. -/
theorem isIndexPrimitive_wielandtBaseTensor_sub_two {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (wielandtBaseTensor m n).IsIndexPrimitive ⟨n - 2, by omega⟩ := by
  refine (isIndexPrimitive_iff_exists_reachSet_eq_univ (by omega) _).mpr
    ⟨isNonneg_wielandtBaseTensor hm n, n ^ 2 - 3 * n + 3, by omega, ?_⟩
  rw [reachSet_wielandtBaseTensor_eq_reachSet_wielandtMatrix hm (by omega),
    reachSet_wielandtMatrix_sq_sub_three_mul_add_three hn]

/-- For `2 ≤ m` and `3 ≤ n`, the `⟨n - 2, _⟩`-primitive degree of `wielandtBaseTensor m n`
(corresponding to vertex `n - 1` in `1`-based indexing) equals `n ^ 2 - 3 * n + 3`. -/
theorem indexPrimitiveDegree_wielandtBaseTensor_sub_two {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (wielandtBaseTensor m n).indexPrimitiveDegree ⟨n - 2, by omega⟩ = n ^ 2 - 3 * n + 3 := by
  have hj₀ := isIndexPrimitive_wielandtBaseTensor_sub_two hm hn
  have hfull3 :
      (wielandtBaseTensor m n).reachSet (n ^ 2 - 3 * n + 3) ⟨n - 2, by omega⟩ = Finset.univ := by
    rw [reachSet_wielandtBaseTensor_eq_reachSet_wielandtMatrix hm (by omega),
      reachSet_wielandtMatrix_sq_sub_three_mul_add_three hn]
  refine le_antisymm (indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hj₀ (by omega) hfull3)
    ?_
  by_contra hlt; push Not at hlt
  have hfull2 :
      (wielandtBaseTensor m n).reachSet (n ^ 2 - 3 * n + 2) ⟨n - 2, by omega⟩ = Finset.univ :=
    reachSet_eq_univ_of_le (by omega) (indexPrimitiveDegree_pos_of_isIndexPrimitive hj₀)
      (reachSet_indexPrimitiveDegree (by omega) hj₀) (by omega)
  rw [reachSet_wielandtBaseTensor_sq_sub_three_mul_add_two hm hn] at hfull2
  exact (Finset.mem_erase.mp (hfull2.symm ▸ Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))).1 rfl

/-- For `2 ≤ m` and `3 ≤ n`, `wielandtBaseTensor m n` is primitive. -/
theorem isPrimitive_wielandtBaseTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (wielandtBaseTensor m n).IsPrimitive :=
  (isPrimitive_and_primitiveDegree_of_majorizationMatrix_eq_wielandtMatrix hm hn
    (majorizationMatrix_wielandtBaseTensor hm n)
    (isIndexPrimitive_wielandtBaseTensor_sub_two hm hn)).1

/-- For `2 ≤ m` and `3 ≤ n`, the primitive degree of `wielandtBaseTensor m n` equals
`(n - 1) ^ 2 + 1`. -/
theorem primitiveDegree_wielandtBaseTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (wielandtBaseTensor m n).primitiveDegree = (n - 1) ^ 2 + 1 := by
  rw [(isPrimitive_and_primitiveDegree_of_majorizationMatrix_eq_wielandtMatrix hm hn
    (majorizationMatrix_wielandtBaseTensor hm n)
    (isIndexPrimitive_wielandtBaseTensor_sub_two hm hn)).2,
    indexPrimitiveDegree_wielandtBaseTensor_sub_two hm hn]
  have h3n : 3 * n ≤ n ^ 2 := by nlinarith
  zify [h3n, show 1 ≤ n by omega]; ring

/-- Lower cardinality bound `2 ≤ |S_k(A_0, n - 1)|` for `2 ≤ m`, `3 ≤ n`, and `1 ≤ k`. -/
theorem two_le_card_reachSet_wielandtBaseTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) {k : ℕ}
    (hk1 : 1 ≤ k) :
    2 ≤ ((wielandtBaseTensor m n).reachSet k ⟨n - 2, by omega⟩).card := by
  have hmono := card_reachSet_mono_of_majorizationMatrix_eq_wielandtMatrix (by omega) hn
    (majorizationMatrix_wielandtBaseTensor hm n) hk1 ⟨n - 2, by omega⟩
  have hcard1 : ((wielandtBaseTensor m n).reachSet 1 ⟨n - 2, by omega⟩).card = 2 := by
    rw [reachSet_one_of_majorizationMatrix_eq_wielandtMatrix_sub_two (by omega) hn
      (majorizationMatrix_wielandtBaseTensor hm n)]
    exact Finset.card_pair (by rw [ne_eq, Fin.ext_iff]; dsimp; omega)
  omega

/-- Upper cardinality bound `|S_k(A_0, n - 1)| ≤ n - 1` for `2 ≤ m`, `3 ≤ n`, and
`k ≤ n ^ 2 - 3 * n + 2`. -/
theorem card_reachSet_wielandtBaseTensor_le_sub_one {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) {k : ℕ}
    (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    ((wielandtBaseTensor m n).reachSet k ⟨n - 2, by omega⟩).card ≤ n - 1 := by
  have hmono := card_reachSet_mono_of_majorizationMatrix_eq_wielandtMatrix (by omega) hn
    (majorizationMatrix_wielandtBaseTensor hm n) hk2 ⟨n - 2, by omega⟩
  have hcard_top :
      ((wielandtBaseTensor m n).reachSet (n ^ 2 - 3 * n + 2) ⟨n - 2, by omega⟩).card = n - 1 := by
    rw [reachSet_wielandtBaseTensor_sq_sub_three_mul_add_two hm hn,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

end WielandtBaseTensor

section WielandtMatrixIndex

open Matrix

/-- For `2 ≤ n`, the primitive index of `wielandtMatrix n` equals `(n - 1) ^ 2 + 1`. -/
theorem wielandtMatrix_primitiveIndex {n : ℕ} (hn : 2 ≤ n) :
    (wielandtMatrix n).primitiveIndex = (n - 1) ^ 2 + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simpa using primitiveIndex_wielandtMatrix_two
  · rw [← primitiveDegree_ofMajorizationMatrix (by decide : 2 ≤ 2) (wielandtMatrix_nonneg n)]
    exact primitiveDegree_wielandtBaseTensor (by decide) hn3

end WielandtMatrixIndex

/-! ### Section 4: Modified Wielandt tensors `A_k` and primitive degree `n + k` -/

section WielandtModifiedTensor

open Hypermatrix

/-- The modified order-`m`, dimension-`n` Wielandt tensor `A_k`, whose entry at `idx` is `1` when
the set of positive-mode coordinates `{idx_2, ..., idx_m}` equals
`(wielandtBaseTensor m n).reachSet k ⟨n - 2, _⟩` (`3 ≤ n`), and `wielandtBaseTensor m n idx`
otherwise. -/
@[expose] noncomputable def wielandtModifiedTensor (m n k : ℕ) : Hypermatrix m (Fin n) ℝ :=
  fun idx ↦ if h : 3 ≤ n then
    if (Finset.univ.filter fun p : Fin m ↦ p.1 ≠ 0).image idx =
        (wielandtBaseTensor m n).reachSet k ⟨n - 2, by omega⟩ then 1
    else wielandtBaseTensor m n idx else 0

/-- Definitional unfolding of `wielandtModifiedTensor`. -/
theorem wielandtModifiedTensor_def (m n k : ℕ) :
    wielandtModifiedTensor m n k = fun idx ↦ if h : 3 ≤ n then
      if (Finset.univ.filter fun p : Fin m ↦ p.1 ≠ 0).image idx =
          (wielandtBaseTensor m n).reachSet k ⟨n - 2, by omega⟩ then 1
      else wielandtBaseTensor m n idx else 0 := rfl

/-- Coordinate evaluation of `wielandtModifiedTensor`. -/
@[simp, grind =]
theorem wielandtModifiedTensor_apply (m n k : ℕ) (idx : Fin m → Fin n) :
    wielandtModifiedTensor m n k idx = if h : 3 ≤ n then
      if (Finset.univ.filter fun p : Fin m ↦ p.1 ≠ 0).image idx =
          (wielandtBaseTensor m n).reachSet k ⟨n - 2, by omega⟩ then 1
      else wielandtBaseTensor m n idx else 0 := rfl

/-- Every modified Wielandt tensor `wielandtModifiedTensor m n k` is entrywise nonnegative. -/
theorem isNonneg_wielandtModifiedTensor (m n k : ℕ) :
    (wielandtModifiedTensor m n k).IsNonneg := by
  rw [isNonneg_iff]; intro idx; rw [wielandtModifiedTensor_apply]
  split_ifs with hn hset
  · exact zero_le_one
  · by_cases hm : 2 ≤ m
    · exact (isNonneg_iff _).mp (isNonneg_wielandtBaseTensor hm n) idx
    · classical
      rw [wielandtBaseTensor_def, ofMajorizationMatrix_apply]
      split_ifs <;> [omega; exact le_rfl; exact le_rfl; exact le_rfl]
  · exact le_rfl

/-- For `3 ≤ n ≤ m` and `1 ≤ k ≤ n ^ 2 - 3 * n + 2`, `wielandtModifiedTensor m n k` has the same
majorization matrix as `wielandtBaseTensor m n`. -/
theorem majorizationMatrix_wielandtModifiedTensor_eq_wielandtBaseTensor {m n k : ℕ}
    (hn : 3 ≤ n) (hm : n ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    (wielandtModifiedTensor m n k).majorizationMatrix =
      (wielandtBaseTensor m n).majorizationMatrix := by
  ext u j
  rw [majorizationMatrix_apply, majorizationMatrix_apply, wielandtModifiedTensor_apply]
  let idx : Fin m → Fin n := majorizationIdx m u j
  have hsub : (Finset.univ.filter fun p : Fin m ↦ p.1 ≠ 0).image idx ⊆ {j} := fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    simp [idx, majorizationIdx_apply, (Finset.mem_filter.mp hp).2]
  have hcard_le : ((Finset.univ.filter fun p : Fin m ↦ p.1 ≠ 0).image idx).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  have hcard_ge := two_le_card_reachSet_wielandtBaseTensor (m := m) (by omega) hn hk1
  have hcard_upper := card_reachSet_wielandtBaseTensor_le_sub_one (m := m) (by omega) hn hk2
  have hne : (Finset.univ.filter fun p : Fin m ↦ p.1 ≠ 0).image idx ≠
      (wielandtBaseTensor m n).reachSet k ⟨n - 2, by omega⟩ := fun heq ↦ by
    have hc := congrArg Finset.card heq; omega
  simp [hn, hne, idx]

/-- For `3 ≤ n ≤ m` and `1 ≤ k ≤ n ^ 2 - 3 * n + 2`, the majorization matrix of
`wielandtModifiedTensor m n k` is `Matrix.wielandtMatrix n`. -/
theorem majorizationMatrix_wielandtModifiedTensor {m n k : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    (wielandtModifiedTensor m n k).majorizationMatrix = Matrix.wielandtMatrix n := by
  rw [majorizationMatrix_wielandtModifiedTensor_eq_wielandtBaseTensor hn hm hk1 hk2,
    majorizationMatrix_wielandtBaseTensor (by omega) n]

/-- For `3 ≤ n ≤ m` and `1 ≤ k ≤ n ^ 2 - 3 * n + 2`, `wielandtModifiedTensor m n k` is
primitive. -/
theorem isPrimitive_wielandtModifiedTensor {m n k : ℕ} (hn : 3 ≤ n) (hm : n ≤ m) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    (wielandtModifiedTensor m n k).IsPrimitive := by
  refine isPrimitive_of_isPrimitive_majorizationMatrix (by omega)
    (isNonneg_wielandtModifiedTensor m n k) ?_
  rw [majorizationMatrix_wielandtModifiedTensor hn hm hk1 hk2]
  exact Matrix.isPrimitive_wielandtMatrix (by omega)

/-- For `2 ≤ m`, `3 ≤ n`, and `k ≤ n ^ 2 - 3 * n + 2`, every reachability set
`(wielandtBaseTensor m n).reachSet p ⟨n - 2, _⟩` with `p ∈ Finset.Icc 1 k` is a strict subset of
`Finset.univ`. -/
theorem reachSet_wielandtBaseTensor_ssubset_univ {m n k : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    ∀ p ∈ Finset.Icc 1 k,
      (wielandtBaseTensor m n).reachSet p ⟨n - 2, by omega⟩ ⊂ Finset.univ := by
  intro p hp
  have hcard :=
    card_reachSet_wielandtBaseTensor_le_sub_one hm hn ((Finset.mem_Icc.mp hp).2.trans hk2)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
  rw [heq, Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- For `2 ≤ m`, `3 ≤ n`, and `k ≤ n ^ 2 - 3 * n + 2`, the reachability sets
`p ↦ (wielandtBaseTensor m n).reachSet p ⟨n - 2, _⟩` are pairwise distinct on `Set.Icc 1 k`. -/
theorem injOn_reachSet_wielandtBaseTensor {m n k : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    Set.InjOn (fun p ↦ (wielandtBaseTensor m n).reachSet p ⟨n - 2, by omega⟩) (Set.Icc 1 k) := by
  have hlt_ne : ∀ {p q : ℕ}, 1 ≤ p → p < q → q ≤ n ^ 2 - 3 * n + 2 →
      (wielandtBaseTensor m n).reachSet p ⟨n - 2, by omega⟩ ≠
        (wielandtBaseTensor m n).reachSet q ⟨n - 2, by omega⟩ := by
    intro p q _ hpq hq heq
    let K := n ^ 2 - 3 * n + 2
    have hshift := reachSet_eq_reachSet_of_eq heq (K - p)
    rw [show p + (K - p) = K by omega] at hshift
    have hj₀ := isIndexPrimitive_wielandtBaseTensor_sub_two hm hn
    have hfull_K1 : (wielandtBaseTensor m n).reachSet (K + 1) ⟨n - 2, by omega⟩ = Finset.univ := by
      rw [show K + 1 = (wielandtBaseTensor m n).indexPrimitiveDegree ⟨n - 2, by omega⟩ from
        (indexPrimitiveDegree_wielandtBaseTensor_sub_two hm hn).symm]
      exact reachSet_indexPrimitiveDegree (by omega) hj₀
    have hfull_q :
        (wielandtBaseTensor m n).reachSet (q + (K - p)) ⟨n - 2, by omega⟩ = Finset.univ :=
      reachSet_eq_univ_of_le (by omega) (by omega) hfull_K1 (by omega)
    rw [hfull_q, reachSet_wielandtBaseTensor_sq_sub_three_mul_add_two hm hn] at hshift
    exact (Finset.mem_erase.mp (hshift.symm ▸ Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))).1 rfl
  intro p hp q hq heq
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact absurd heq (hlt_ne hp.1 hlt (hq.2.trans hk2))
  · rfl
  · exact absurd heq.symm (hlt_ne hq.1 hgt (hp.2.trans hk2))

/-- For `3 ≤ n ≤ m`, `k ≤ n ^ 2 - 3 * n + 2`, and `1 ≤ t ≤ k`, the `t`-step reachability sets of
`wielandtModifiedTensor m n k` and `wielandtBaseTensor m n` from `⟨n - 2, _⟩` agree. -/
theorem reachSet_wielandtModifiedTensor_eq_wielandtBaseTensor {m n k : ℕ} (hn : 3 ≤ n)
    (hm : n ≤ m) (hk2 : k ≤ n ^ 2 - 3 * n + 2) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ k) :
    (wielandtModifiedTensor m n k).reachSet t ⟨n - 2, by omega⟩ =
      (wielandtBaseTensor m n).reachSet t ⟨n - 2, by omega⟩ := by
  have hm2 : 2 ≤ m := by omega
  have hk1 : 1 ≤ k := ht1.trans ht2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht1; clear ht1
  induction d with
  | zero =>
    ext u
    rw [Nat.zero_add, mem_reachSet_one_iff (by omega), mem_reachSet_one_iff (by omega),
      majorizationMatrix_wielandtModifiedTensor_eq_wielandtBaseTensor hn hm hk1 hk2]
  | succ d ih =>
    have hd_lt : d + 1 < k := by omega
    rw [reachSet_succ (wielandtModifiedTensor m n k), reachSet_succ (wielandtBaseTensor m n),
      ih (by omega)]
    let S_l := (wielandtBaseTensor m n).reachSet (d + 1) ⟨n - 2, by omega⟩
    let S_k := (wielandtBaseTensor m n).reachSet k ⟨n - 2, by omega⟩
    have hnot_eq_on_Sl : ∀ idx : Fin m → Fin n, (∀ p : Fin m, p.1 ≠ 0 → idx p ∈ S_l) →
        wielandtModifiedTensor m n k idx = wielandtBaseTensor m n idx := fun idx hrest ↦ by
      have hne_img' : (Finset.univ.filter fun p : Fin m ↦ p.1 ≠ 0).image idx ≠ S_k := fun himg ↦ by
        have hsub : S_k ⊆ S_l := himg ▸ fun x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hrest p (Finset.mem_filter.mp hp).2
        have hcard_le := card_reachSet_mono_of_majorizationMatrix_eq_wielandtMatrix (by omega) hn
          (majorizationMatrix_wielandtBaseTensor hm2 n) (le_of_lt hd_lt) ⟨n - 2, by omega⟩
        have hk_eq : k = d + 1 := injOn_reachSet_wielandtBaseTensor hm2 hn hk2 ⟨hk1, le_rfl⟩
          ⟨by omega, le_of_lt hd_lt⟩ (Finset.eq_of_subset_of_card_le hsub hcard_le)
        omega
      rw [wielandtModifiedTensor_apply]; simp [hn, S_k, hne_img']
    ext u; rw [mem_supportStep_iff, mem_supportStep_iff]
    constructor <;> rintro ⟨idx, h0, hrest, hpos⟩ <;> refine ⟨idx, h0, hrest, ?_⟩
    · rwa [← hnot_eq_on_Sl idx hrest]
    · rwa [hnot_eq_on_Sl idx hrest]

private lemma exists_tail_image_eq_of_card_le {m : ℕ} {V : Type*} [DecidableEq V] (hm : 1 ≤ m)
    {S : Finset V} (hS_ne : S.Nonempty) (hcard : S.card ≤ m - 1) (u : V) :
    ∃ idx : Fin m → V, idx ⟨0, hm⟩ = u ∧
      (Finset.univ.filter fun p : Fin m ↦ p.1 ≠ 0).image idx = S := by
  let e := S.equivFin
  obtain ⟨s₀, hs₀⟩ := hS_ne
  let idx : Fin m → V := fun p ↦
    if p.1 = 0 then u else if h : p.1 - 1 < S.card then (e.symm ⟨p.1 - 1, h⟩).1 else s₀
  refine ⟨idx, by simp [idx], Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    dsimp [idx]; split_ifs with hz hlt
    · exact absurd hz (Finset.mem_filter.mp hp).2
    · exact (e.symm ⟨p.1 - 1, hlt⟩).2
    · exact hs₀
  · intro x hx
    let q : Fin S.card := e ⟨x, hx⟩
    let p : Fin m := ⟨q.1 + 1, by omega⟩
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simp [p]⟩, ?_⟩
    have hlt : p.1 - 1 < S.card := by dsimp [p]; exact q.2
    have hidx : idx p = (e.symm ⟨p.1 - 1, hlt⟩).1 := by simp [idx, p]
    have hq_eq : (⟨p.1 - 1, hlt⟩ : Fin S.card) = q := by ext; simp [p]
    rw [hidx]; simp [hq_eq, q]

/-- At step `k + 1` (`3 ≤ n ≤ m`, `1 ≤ k ≤ n ^ 2 - 3 * n + 2`), the reachability set of
`wielandtModifiedTensor m n k` from `⟨n - 2, _⟩` saturates all of `Finset.univ`. -/
theorem reachSet_wielandtModifiedTensor_add_one {m n k : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    (wielandtModifiedTensor m n k).reachSet (k + 1) ⟨n - 2, by omega⟩ = Finset.univ := by
  have hm2 : 2 ≤ m := by omega
  rw [reachSet_succ, reachSet_wielandtModifiedTensor_eq_wielandtBaseTensor hn hm hk2 hk1 le_rfl]
  let S_k := (wielandtBaseTensor m n).reachSet k ⟨n - 2, by omega⟩
  have hcard_ge : 2 ≤ S_k.card := two_le_card_reachSet_wielandtBaseTensor hm2 hn hk1
  have hcard_le_n : S_k.card ≤ n - 1 := card_reachSet_wielandtBaseTensor_le_sub_one hm2 hn hk2
  ext u
  simp only [Finset.mem_univ, iff_true]; rw [mem_supportStep_iff]
  obtain ⟨idx_u, h0_u, himg_u⟩ :=
    exists_tail_image_eq_of_card_le (m := m) (by omega) (Finset.card_pos.mp (by omega))
      (S := S_k) (by omega) u
  refine ⟨idx_u, fun _ ↦ h0_u, fun p hp ↦ ?_, ?_⟩
  · have : idx_u p ∈ S_k := by
      rw [← himg_u]
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩
    exact this
  · rw [wielandtModifiedTensor_apply]; simp [hn, S_k, himg_u]

/-- For `3 ≤ n ≤ m` and `1 ≤ k ≤ n ^ 2 - 3 * n + 2`, the `⟨n - 2, _⟩`-primitive degree of
`wielandtModifiedTensor m n k` equals `k + 1`. -/
theorem indexPrimitiveDegree_wielandtModifiedTensor_sub_two {m n k : ℕ} (hn : 3 ≤ n)
    (hm : n ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    (wielandtModifiedTensor m n k).indexPrimitiveDegree ⟨n - 2, by omega⟩ = k + 1 := by
  have hprim := isPrimitive_wielandtModifiedTensor hn hm hk1 hk2
  have hj₀ := (isPrimitive_iff_forall_isIndexPrimitive (by omega)).mp hprim ⟨n - 2, by omega⟩
  refine le_antisymm (indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega) hj₀ (by omega)
    (reachSet_wielandtModifiedTensor_add_one hn hm hk1 hk2)) ?_
  by_contra hlt; push Not at hlt
  let t := (wielandtModifiedTensor m n k).indexPrimitiveDegree ⟨n - 2, by omega⟩
  have ht_pos : 1 ≤ t := indexPrimitiveDegree_pos_of_isIndexPrimitive hj₀
  have ht_le : t ≤ k := by omega
  have ht_full := reachSet_indexPrimitiveDegree (by omega) hj₀
  rw [reachSet_wielandtModifiedTensor_eq_wielandtBaseTensor hn hm hk2 ht_pos ht_le] at ht_full
  exact (reachSet_wielandtBaseTensor_ssubset_univ (m := m) (by omega) hn hk2 t
    (Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩)).ne ht_full

/-- For `3 ≤ n ≤ m` and `1 ≤ k ≤ n ^ 2 - 3 * n + 2`, the `⟨n - 1, _⟩`-primitive degree of
`wielandtModifiedTensor m n k` (corresponding to vertex `n` in `1`-based indexing) is `n + k`. -/
theorem indexPrimitiveDegree_wielandtModifiedTensor_last {m n k : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    (wielandtModifiedTensor m n k).indexPrimitiveDegree ⟨n - 1, by omega⟩ = n + k := by
  have hprim := isPrimitive_wielandtModifiedTensor hn hm hk1 hk2
  have hj₀ := (isPrimitive_iff_forall_isIndexPrimitive (by omega)).mp hprim ⟨n - 2, by omega⟩
  rw [(indexPrimitiveDegree_of_majorizationMatrix_eq_wielandtMatrix_last (by omega) hn
    (majorizationMatrix_wielandtModifiedTensor hn hm hk1 hk2) hj₀).2,
    indexPrimitiveDegree_wielandtModifiedTensor_sub_two hn hm hk1 hk2]
  omega

/-- For `3 ≤ n ≤ m` and `1 ≤ k ≤ n ^ 2 - 3 * n + 2`, the primitive degree of
`wielandtModifiedTensor m n k` equals `n + k`. -/
theorem primitiveDegree_wielandtModifiedTensor {m n k : ℕ} (hn : 3 ≤ n) (hm : n ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n ^ 2 - 3 * n + 2) :
    (wielandtModifiedTensor m n k).primitiveDegree = n + k := by
  have hprim := isPrimitive_wielandtModifiedTensor hn hm hk1 hk2
  have hj₀ := (isPrimitive_iff_forall_isIndexPrimitive (by omega)).mp hprim ⟨n - 2, by omega⟩
  rw [(isPrimitive_and_primitiveDegree_of_majorizationMatrix_eq_wielandtMatrix (by omega) hn
    (majorizationMatrix_wielandtModifiedTensor hn hm hk1 hk2) hj₀).2,
    indexPrimitiveDegree_wielandtModifiedTensor_sub_two hn hm hk1 hk2]
  omega

end WielandtModifiedTensor

end Papers.arxiv_1404_1567
