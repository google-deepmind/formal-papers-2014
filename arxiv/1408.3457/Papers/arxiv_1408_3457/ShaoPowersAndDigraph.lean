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

public import Papers.arxiv_1408_3457.ModularIntervalsAndSmallExp
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Shao Tensor Powers, Primitivity, Wielandt Bound, and Reversed Digraphs

Formalization of Sections 1 and 2 (Definitions 1.1–1.7, Propositions 1.4–1.8, Conjecture 1.9,
Theorem 1.10, Definitions 2.1 and 2.5, and Propositions 2.2–2.9) of Pingzhi Yuan, Zilong He,
and Lihua You, *New result and some open problems on the primitive degree of nonnegative tensors*
(`arXiv:1408.3457v1`), proved under standard Lean axioms on
canonical `Hypermatrix`, `Matrix`, `Digraph`, and `TauCeti.ArrowWalk` carriers:

1. Shao's general tensor product on `Fin n`, matrix multiplication compatibility, associativity
   up to `Hypermatrix.castOrder`, and specialization at order `k = 1` to vector contraction.
2. Three-way equivalence for essential positivity (`majorizationMatrix`, basis vectors, and
   nonnegative nonzero vectors), Chang–Pearson–Zhang and Shao primitivity characterizations, and
   zero-nonzero pattern invariance (`Hypermatrix.zeroPattern`).
3. The sharp `(n - 1)^2 + 1` primitive degree upper bound and tightness via `allOnesTensor` at
   `n = 1` and `Hypermatrix.ofMajorizationMatrix m (Matrix.wielandtMatrix n)` for `2 ≤ n`, the
   quadratic polynomial `(X - 1)^2 + 1` resolving Shao's conjecture, and exponent-set inclusions.
4. Columnwise `j`-primitivity (`γ_j`), `γ(𝒜) = max_j γ_j(𝒜)`, reachability support recurrences,
   reversed digraph walk characterizations via `Matrix.supportDigraph.reverse` and
   `TauCeti.ArrowWalk`, and majorization-matrix primitivity and degree inheritance.

## Main declarations

* `Papers.arxiv_1408_3457.generalMulTensor_castOrder_cons_fin`,
  `Papers.arxiv_1408_3457.majorizationMatrix_generalMulTensor_ofMatrix`,
  `Papers.arxiv_1408_3457.generalMulTensor_ofMatrix_fin`,
  `Papers.arxiv_1408_3457.shaoPow_two_ofMatrix_fin`,
  `Papers.arxiv_1408_3457.generalMulTensor_assoc_fin`,
  `Papers.arxiv_1408_3457.generalMulTensor_castOrder_assoc_fin`,
  `Papers.arxiv_1408_3457.generalMulTensor_one_right_fin`,
  `Papers.arxiv_1408_3457.generalMulTensor_castOrder_one_right_fin`
* `Papers.arxiv_1408_3457.essentiallyPositive_fin_iff_majorization_and_basis`,
  `Papers.arxiv_1408_3457.isPrimitive_fin_iff_changMap_and_isLeast`,
  `Papers.arxiv_1408_3457.isPrimitive_fin_iff_essentiallyPositive_pow`,
  `Papers.arxiv_1408_3457.supportStep_zeroPattern_fin_eq`,
  `Papers.arxiv_1408_3457.reachSet_zeroPattern_fin_eq`,
  `Papers.arxiv_1408_3457.isPrimitive_zeroPattern_fin_iff`,
  `Papers.arxiv_1408_3457.primitiveDegree_zeroPattern_fin`,
  `Papers.arxiv_1408_3457.isPrimitive_fin_iff_majorizationMatrix_pow_pos`
* `Papers.arxiv_1408_3457.primitiveDegree_le_wielandt_fin`,
  `Papers.arxiv_1408_3457.exists_primitiveDegree_eq_wielandt_fin`,
  `Papers.arxiv_1408_3457.wielandtPolynomial`,
  `Papers.arxiv_1408_3457.wielandtPolynomial_def`,
  `Papers.arxiv_1408_3457.eval_wielandtPolynomial`,
  `Papers.arxiv_1408_3457.primitiveDegree_int_le_eval_wielandtPolynomial`,
  `Papers.arxiv_1408_3457.exists_polynomial_bound_primitiveDegree`,
  `Papers.arxiv_1408_3457.exponentSet_subset_Icc`,
  `Papers.arxiv_1408_3457.matrix_primitiveIndex_le_wielandt_fin`,
  `Papers.arxiv_1408_3457.exists_matrix_primitiveIndex_eq_wielandt_fin`,
  `Papers.arxiv_1408_3457.matrixExponentSet_subset_Icc`
* `Papers.arxiv_1408_3457.isIndexPrimitive_fin_iff_and_isLeast`,
  `Papers.arxiv_1408_3457.primitiveDegree_fin_eq_sup'_indexPrimitiveDegree`,
  `Papers.arxiv_1408_3457.coe_reachSet_fin`,
  `Papers.arxiv_1408_3457.majorizationMatrix_shaoPow_fin_succ`,
  `Papers.arxiv_1408_3457.mem_reachSet_fin_succ_iff`,
  `Papers.arxiv_1408_3457.reachSet_fin_add_of_eq`,
  `Papers.arxiv_1408_3457.reachSet_fin_eq_univ_of_le`,
  `Papers.arxiv_1408_3457.isLeast_reachSet_fin_eq_univ`,
  `Papers.arxiv_1408_3457.reachSet_fin_properties`
* `Papers.arxiv_1408_3457.digraph_reverse_adj_iff`,
  `Papers.arxiv_1408_3457.matrix_supportDigraph_reverse_adj_iff`,
  `Papers.arxiv_1408_3457.matrix_supportDigraph_transpose_eq_reverse`,
  `Papers.arxiv_1408_3457.coe_matrix_reachSet_fin`,
  `Papers.arxiv_1408_3457.mem_matrix_reachSet_fin_iff_arrowWalk`,
  `Papers.arxiv_1408_3457.matrix_reachSet_fin_eq_setOf_arrowWalk`,
  `Papers.arxiv_1408_3457.reachSet_fin_eq_majorizationMatrix_of_isMajorizationSupported`,
  `Papers.arxiv_1408_3457.isPrimitive_fin_of_majorizationMatrix`,
  `Papers.arxiv_1408_3457.primitiveDegree_fin_eq_majorizationMatrix`

## Source correspondence

* `arXiv:1408.3457v1`:
  * Section 1 (Definitions 1.1–1.7, Propositions 1.4–1.8, Conjecture 1.9, Theorem 1.10, and
    exponent-set inclusions) -> Sections 1–3 below.
  * Section 2 (Definitions 2.1 and 2.5, Propositions 2.2–2.9, excluding Propositions 2.10–2.12
    which cover `𝔸_0`) -> Sections 4–5 below.
-/

public section

namespace Papers.arxiv_1408_3457

open scoped Matrix

/-! ### Section 1: Shao's general tensor product and vector contraction on `Fin n` -/

/-- Entry formula for Shao's general product on `Fin n`: for `2 ≤ m`, `1 ≤ k`,
`A : Hypermatrix m (Fin n) ℝ`, and `B : Hypermatrix k (Fin n) ℝ`, the `(i, t)`-entry of the
general product has order `(m - 1) * (k - 1) + 1` and sums `A (i, α) * ∏ s, B (α s, t_s)` over
all `α : Fin (m - 1) → Fin n`. -/
theorem generalMulTensor_castOrder_cons_fin {m k n : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (A : Hypermatrix m (Fin n) ℝ) (B : Hypermatrix k (Fin n) ℝ) (i : Fin n)
    (t : Fin ((m - 1) * (k - 1)) → Fin n) :
    Hypermatrix.generalMulTensor
        (Hypermatrix.castOrder (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm A)
        (Hypermatrix.castOrder (Nat.sub_add_cancel hk).symm B) (Fin.cons i t) =
      ∑ α : Fin (m - 1) → Fin n,
        A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm) *
          ∏ s : Fin (m - 1),
            B (Fin.cons (α s) (fun l : Fin (k - 1) ↦ t (finProdFinEquiv (s, l))) ∘
              Fin.cast (Nat.sub_add_cancel hk).symm) := by
  rw [Hypermatrix.generalMulTensor_cons, Hypermatrix.generalMul_def]
  simp only [Hypermatrix.castOrder_apply]

/-- The majorization matrix of the general product of order-`2` hypermatrices `ofMatrix M` and
`ofMatrix N` equals the matrix product `M * N`. -/
theorem majorizationMatrix_generalMulTensor_ofMatrix {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) ℝ) :
    Hypermatrix.majorizationMatrix
        (Hypermatrix.generalMulTensor (Hypermatrix.ofMatrix M) (Hypermatrix.ofMatrix N)) =
      M * N := by
  ext i j
  rw [Hypermatrix.majorizationMatrix_generalMulTensor, Hypermatrix.contract_ofMatrix,
    Hypermatrix.majorizationMatrix_ofMatrix]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Shao's general product of `ofMatrix M` and `ofMatrix N` on `Fin n` equals `ofMatrix (M * N)`. -/
theorem generalMulTensor_ofMatrix_fin {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    Hypermatrix.generalMulTensor (Hypermatrix.ofMatrix M) (Hypermatrix.ofMatrix N) =
      Hypermatrix.ofMatrix (M * N) := by
  rw [← Hypermatrix.ofMatrix_majorizationMatrix
    (Hypermatrix.generalMulTensor (Hypermatrix.ofMatrix M) (Hypermatrix.ofMatrix N)),
    majorizationMatrix_generalMulTensor_ofMatrix]

/-- For an order-`2` hypermatrix `ofMatrix M` on `Fin n`, the majorization matrix of its `k`-th
Shao power `shaoPow (ofMatrix M) k` equals the matrix power `M ^ k`. -/
theorem shaoPow_two_ofMatrix_fin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Hypermatrix.majorizationMatrix (Hypermatrix.shaoPow (Hypermatrix.ofMatrix M) k) = M ^ k :=
  Hypermatrix.majorizationMatrix_shaoPow_ofMatrix M k

/-- Associativity of Shao's general product on `Fin n`: `(A B) C = A (B C)` up to
`Hypermatrix.castOrder`. -/
theorem generalMulTensor_assoc_fin {d p q n : ℕ} (A : Hypermatrix (d + 1) (Fin n) ℝ)
    (B : Hypermatrix (p + 1) (Fin n) ℝ) (C : Hypermatrix (q + 1) (Fin n) ℝ) :
    Hypermatrix.castOrder (by rw [Nat.mul_assoc])
        (Hypermatrix.generalMulTensor (Hypermatrix.generalMulTensor A B) C) =
      Hypermatrix.generalMulTensor A (Hypermatrix.generalMulTensor B C) :=
  Hypermatrix.generalMulTensor_assoc A B C

/-- Order-cast associativity of Shao's general product on `Fin n` for `2 ≤ m`, `1 ≤ k`, and
`1 ≤ l`. -/
theorem generalMulTensor_castOrder_assoc_fin {m k l n : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hl : 1 ≤ l) (A : Hypermatrix m (Fin n) ℝ) (B : Hypermatrix k (Fin n) ℝ)
    (C : Hypermatrix l (Fin n) ℝ) :
    Hypermatrix.castOrder (by rw [Nat.mul_assoc])
        (Hypermatrix.generalMulTensor
          (Hypermatrix.generalMulTensor
            (Hypermatrix.castOrder (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm A)
            (Hypermatrix.castOrder (Nat.sub_add_cancel hk).symm B))
          (Hypermatrix.castOrder (Nat.sub_add_cancel hl).symm C)) =
      Hypermatrix.generalMulTensor
        (Hypermatrix.castOrder (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm A)
        (Hypermatrix.generalMulTensor
          (Hypermatrix.castOrder (Nat.sub_add_cancel hk).symm B)
          (Hypermatrix.castOrder (Nat.sub_add_cancel hl).symm C)) :=
  Hypermatrix.generalMulTensor_assoc _ _ _

/-- Vector-contraction specialization (`k = 1`) on `Fin n`: `generalMulTensor A B` agrees with
`contract A (fun i ↦ B (fun _ ↦ i))` and expands over `Fin d → Fin n`. -/
theorem generalMulTensor_one_right_fin {d n : ℕ} (A : Hypermatrix (d + 1) (Fin n) ℝ)
    (B : Hypermatrix 1 (Fin n) ℝ) (idx : Fin 1 → Fin n) :
    Hypermatrix.generalMulTensor A B idx =
        Hypermatrix.contract A (fun i ↦ B (fun _ ↦ i)) (idx 0) ∧
      Hypermatrix.contract A (fun i ↦ B (fun _ ↦ i)) (idx 0) =
        ∑ α : Fin d → Fin n,
          A (Fin.cons (idx 0) α) * ∏ s : Fin d, B (fun _ ↦ α s) := by
  have hB : B = Hypermatrix.vecToTensor (fun i ↦ B (fun _ ↦ i)) := by
    funext m
    rw [Hypermatrix.vecToTensor_apply]
    exact congrArg B (funext fun u ↦ by fin_cases u; rfl)
  refine ⟨?_, Hypermatrix.contract_apply_succ A (fun i ↦ B (fun _ ↦ i)) (idx 0)⟩
  rw [Hypermatrix.generalMulTensor_apply]
  conv_lhs => rw [hB]
  exact Hypermatrix.generalMul_vecToTensor A (fun i ↦ B (fun _ ↦ i)) (idx 0) _

/-- Order-`m` (`2 ≤ m`) vector-contraction specialization (`k = 1`) on `Fin n`. -/
theorem generalMulTensor_castOrder_one_right_fin {m n : ℕ} (hm : 2 ≤ m)
    (A : Hypermatrix m (Fin n) ℝ) (B : Hypermatrix 1 (Fin n) ℝ) (i : Fin n) :
    Hypermatrix.generalMulTensor
          (Hypermatrix.castOrder (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm A)
          B (fun _ ↦ i) =
        Hypermatrix.contract A (fun j ↦ B (fun _ ↦ j)) i ∧
      Hypermatrix.contract A (fun j ↦ B (fun _ ↦ j)) i =
        ∑ α : Fin (m - 1) → Fin n,
          A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm) *
            ∏ s : Fin (m - 1), B (fun _ ↦ α s) := by
  set hord : m = (m - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm
  obtain ⟨h1, h2⟩ := generalMulTensor_one_right_fin (Hypermatrix.castOrder hord A) B (fun _ ↦ i)
  rw [Hypermatrix.contract_castOrder] at h1 h2
  simp only [Hypermatrix.castOrder_apply] at h2
  exact ⟨h1, h2⟩

/-! ### Section 2: Essential positivity, zero-nonzero patterns, and primitivity -/

/-- Three-way equivalence for essential positivity on `Hypermatrix m (Fin n) ℝ` (`2 ≤ m`,
`A.IsNonneg`): positivity of `majorizationMatrix A`, positivity of basis contractions
`contract A (Pi.single j 1)`, positivity of `contract A x` for all nonnegative nonzero `x`, and
`A.IsEssentiallyPositive` are all equivalent. -/
theorem essentiallyPositive_fin_iff_majorization_and_basis {m n : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsNonneg) :
    ((∀ i j : Fin n, 0 < A.majorizationMatrix i j) ↔
      (∀ j i : Fin n, 0 < A.contract (Pi.single j 1) i)) ∧
    ((∀ j i : Fin n, 0 < A.contract (Pi.single j 1) i) ↔
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i : Fin n, 0 < A.contract x i)) ∧
    ((∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i : Fin n, 0 < A.contract x i) ↔
      A.IsEssentiallyPositive) := by
  have hmaj := Hypermatrix.forall_majorizationMatrix_pos_iff_forall_contract_single_pos hm A
  have hbas := Hypermatrix.isEssentiallyPositive_iff_contract_single_pos hm A
  have hcs : (∀ j i : Fin n, 0 < A.contract (Pi.single j 1) i) ↔ A.IsEssentiallyPositive := by
    rw [hbas, and_iff_right hA]
  have hep : (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i : Fin n, 0 < A.contract x i) ↔
      A.IsEssentiallyPositive := by
    rw [Hypermatrix.isEssentiallyPositive_iff, and_iff_right hA]
  exact ⟨hmaj, hcs.trans hep.symm, hep⟩

/-- Chang–Pearson–Zhang homogeneous-map characterization of primitivity and least-exponent property
of `A.primitiveDegree` on `Hypermatrix m (Fin n) ℝ`. -/
theorem isPrimitive_fin_iff_changMap_and_isLeast {m n : ℕ}
    (A : Hypermatrix m (Fin n) ℝ) :
    (A.IsPrimitive ↔
      A.IsNonneg ∧ ∃ r > 0, ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
        ∀ i : Fin n, 0 < (Hypermatrix.changMap A)^[r] x i) ∧
    (A.IsPrimitive →
      IsLeast
        {r : ℕ | 0 < r ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
          ∀ i : Fin n, 0 < (Hypermatrix.changMap A)^[r] x i}
        A.primitiveDegree) := by
  refine ⟨Hypermatrix.isPrimitive_iff A, fun hA ↦ ?_⟩
  exact ⟨⟨hA.primitiveDegree_pos, fun x hx hne i ↦
    hA.changMap_iterate_primitiveDegree_pos hx hne i⟩,
    fun _ hr ↦ Hypermatrix.primitiveDegree_le_of_changMap_iterate_pos hr.1 hr.2⟩

/-- Shao's essential-positivity characterization of primitivity on `Hypermatrix m (Fin n) ℝ`
(`2 ≤ m`): `A` is primitive iff `A` is nonnegative and some positive Shao power `shaoPow A r` is
essentially positive, and `A.primitiveDegree` is the least such `r`. -/
theorem isPrimitive_fin_iff_essentiallyPositive_pow {m n : ℕ} (hm : 2 ≤ m)
    (A : Hypermatrix m (Fin n) ℝ) :
    (A.IsPrimitive ↔
      A.IsNonneg ∧ ∃ r > 0, (Hypermatrix.shaoPow A r).IsEssentiallyPositive) ∧
    (A.IsPrimitive →
      IsLeast {r : ℕ | 0 < r ∧ (Hypermatrix.shaoPow A r).IsEssentiallyPositive}
        A.primitiveDegree) := by
  refine ⟨Hypermatrix.isPrimitive_iff_exists_shaoPow_isEssentiallyPositive hm A, fun hA ↦ ?_⟩
  exact ⟨⟨hA.primitiveDegree_pos, hA.isEssentiallyPositive_shaoPow_primitiveDegree hm⟩,
    fun _ hr ↦ Hypermatrix.primitiveDegree_le_of_isEssentiallyPositive_shaoPow hm hA.1 hr.1 hr.2⟩

/-- Replacing a nonnegative hypermatrix `A` on `Fin n` by its zero-nonzero pattern `zeroPattern A`
leaves `supportStep` unchanged. -/
theorem supportStep_zeroPattern_fin_eq {m n : ℕ} {A : Hypermatrix m (Fin n) ℝ}
    (hA : A.IsNonneg) (S : Finset (Fin n)) :
    Hypermatrix.supportStep (Hypermatrix.zeroPattern A : Hypermatrix m (Fin n) ℝ) S =
      Hypermatrix.supportStep A S := by
  ext u
  rw [Hypermatrix.mem_supportStep_iff, Hypermatrix.mem_supportStep_iff]
  refine exists_congr fun idx ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Hypermatrix.zeroPattern_apply]
  by_cases h0 : A idx = 0
  · simp [h0]
  · simp [h0, lt_of_le_of_ne (hA idx) (Ne.symm h0)]

/-- Replacing a nonnegative hypermatrix `A` on `Fin n` by `zeroPattern A` preserves every
reachability set `reachSet A k j`. -/
theorem reachSet_zeroPattern_fin_eq {m n : ℕ} {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsNonneg)
    (k : ℕ) (j : Fin n) :
    Hypermatrix.reachSet (Hypermatrix.zeroPattern A : Hypermatrix m (Fin n) ℝ) k j =
      Hypermatrix.reachSet A k j := by
  rw [Hypermatrix.reachSet_def, Hypermatrix.reachSet_def,
    show Hypermatrix.supportStep (Hypermatrix.zeroPattern A : Hypermatrix m (Fin n) ℝ) =
        Hypermatrix.supportStep A from funext (supportStep_zeroPattern_fin_eq hA)]

/-- A nonnegative order-`m` (`2 ≤ m`) hypermatrix `A` on `Fin n` is primitive iff
`zeroPattern A` is primitive. -/
theorem isPrimitive_zeroPattern_fin_iff {m n : ℕ} (hm : 2 ≤ m) {A : Hypermatrix m (Fin n) ℝ}
    (hA : A.IsNonneg) :
    (Hypermatrix.zeroPattern A : Hypermatrix m (Fin n) ℝ).IsPrimitive ↔ A.IsPrimitive :=
  Hypermatrix.isPrimitive_zeroPattern_iff hm hA

/-- For a nonnegative order-`m` (`2 ≤ m`) hypermatrix `A` on `Fin n`, `zeroPattern A` has the
same `primitiveDegree` as `A`. -/
theorem primitiveDegree_zeroPattern_fin {m n : ℕ} (hm : 2 ≤ m) {A : Hypermatrix m (Fin n) ℝ}
    (hA : A.IsNonneg) :
    (Hypermatrix.zeroPattern A : Hypermatrix m (Fin n) ℝ).primitiveDegree = A.primitiveDegree :=
  Hypermatrix.primitiveDegree_zeroPattern hm hA

/-- Majorization-matrix characterization of primitivity on `Hypermatrix m (Fin n) ℝ` (`2 ≤ m`):
`A` is primitive iff `A` is nonnegative and some positive Shao power `shaoPow A r` has strictly
positive majorization matrix, and `A.primitiveDegree` is the least such `r`. -/
theorem isPrimitive_fin_iff_majorizationMatrix_pow_pos {m n : ℕ} (hm : 2 ≤ m)
    (A : Hypermatrix m (Fin n) ℝ) :
    (A.IsPrimitive ↔
      A.IsNonneg ∧ ∃ r > 0,
        ∀ i j : Fin n, 0 < (Hypermatrix.shaoPow A r).majorizationMatrix i j) ∧
    (A.IsPrimitive →
      IsLeast
        {r : ℕ | 0 < r ∧
          ∀ i j : Fin n, 0 < (Hypermatrix.shaoPow A r).majorizationMatrix i j}
        A.primitiveDegree) := by
  refine ⟨Hypermatrix.isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos hm A, fun hA ↦ ?_⟩
  exact ⟨⟨hA.primitiveDegree_pos, fun i j ↦
    hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm i j⟩,
    fun _ hr ↦ Hypermatrix.primitiveDegree_le_of_majorizationMatrix_shaoPow_pos hm hA.1 hr.1 hr.2⟩

/-! ### Section 3: Wielandt's sharp bound, Shao's polynomial conjecture, and exponent sets -/

/-- **Yuan–He–You upper bound on `Fin n`**: for `2 ≤ m`, `1 ≤ n`, and every primitive
`A : Hypermatrix m (Fin n) ℝ`, `A.primitiveDegree ≤ (n - 1) ^ 2 + 1`. -/
theorem primitiveDegree_le_wielandt_fin {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) :
    A.primitiveDegree ≤ (n - 1) ^ 2 + 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using hA.primitiveDegree_le_sq_sub_one_add_one hm

/-- **Tightness of the `(n - 1)^2 + 1` bound on `Fin n`**: for every `2 ≤ m` and `1 ≤ n`, there
exists a primitive hypermatrix `A : Hypermatrix m (Fin n) ℝ` attaining
`A.primitiveDegree = (n - 1) ^ 2 + 1` (using `allOnesTensor m (Fin 1)` for `n = 1` and
`ofMajorizationMatrix m (Matrix.wielandtMatrix n)` for `2 ≤ n`). -/
theorem exists_primitiveDegree_eq_wielandt_fin {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveDegree = (n - 1) ^ 2 + 1 := by
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · obtain rfl : n = 1 := hn1.symm
    exact ⟨Hypermatrix.allOnesTensor m (Fin 1), Hypermatrix.isPrimitive_allOnesTensor hm,
      by simp [Hypermatrix.primitiveDegree_allOnesTensor hm]⟩
  · let A : Hypermatrix m (Fin n) ℝ :=
      Hypermatrix.ofMajorizationMatrix m (Matrix.wielandtMatrix n)
    have hA_nn : A.IsNonneg :=
      (Hypermatrix.isNonneg_ofMajorizationMatrix_iff hm _).mpr (Matrix.wielandtMatrix_nonneg n)
    have hA_supp : A.IsMajorizationSupported :=
      Hypermatrix.isMajorizationSupported_ofMajorizationMatrix m (Matrix.wielandtMatrix n)
    have hM_eq : A.majorizationMatrix = Matrix.wielandtMatrix n :=
      Hypermatrix.majorizationMatrix_ofMajorizationMatrix hm (Matrix.wielandtMatrix n)
    have hM_prim : (Matrix.wielandtMatrix n).IsPrimitive := Matrix.isPrimitive_wielandtMatrix hn2
    have hA_prim : A.IsPrimitive :=
      Hypermatrix.isPrimitive_of_isPrimitive_majorizationMatrix hm hA_nn (hM_eq ▸ hM_prim)
    have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hle : (Matrix.wielandtMatrix n).primitiveIndex ≤ (n - 1) ^ 2 + 1 := by
      simpa [Fintype.card_fin] using hM_prim.primitiveIndex_le_sq_sub_one_add_one
    have hge : (n - 1) ^ 2 + 1 ≤ (Matrix.wielandtMatrix n).primitiveIndex :=
      Matrix.wielandtBound_le_primitiveIndex_wielandtMatrix hn2
    refine ⟨A, hA_prim, ?_⟩
    rw [hA_supp.primitiveDegree_eq_majorizationMatrix hm hA_nn, hM_eq]
    exact le_antisymm hle hge

/-- The quadratic Wielandt polynomial `(X - 1)^2 + 1` over `ℤ`, bounding primitive degrees across
all orders `2 ≤ m`. -/
noncomputable def wielandtPolynomial : Polynomial ℤ :=
  (Polynomial.X - 1) ^ 2 + 1

/-- Definitional expansion of `wielandtPolynomial`. -/
theorem wielandtPolynomial_def : wielandtPolynomial = (Polynomial.X - 1) ^ 2 + 1 := by
  rfl

/-- Evaluation formula for `wielandtPolynomial`. -/
@[simp, grind =]
theorem eval_wielandtPolynomial (x : ℤ) :
    wielandtPolynomial.eval x = (x - 1) ^ 2 + 1 := by
  rw [wielandtPolynomial_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]

/-- Every primitive `A : Hypermatrix m (Fin n) ℝ` (`2 ≤ m`, `1 ≤ n`) satisfies
`(A.primitiveDegree : ℤ) ≤ wielandtPolynomial.eval (n : ℤ)`. -/
theorem primitiveDegree_int_le_eval_wielandtPolynomial {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) :
    (A.primitiveDegree : ℤ) ≤ wielandtPolynomial.eval (n : ℤ) := by
  have hle : (A.primitiveDegree : ℤ) ≤ (((n - 1) ^ 2 + 1 : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (primitiveDegree_le_wielandt_fin hm hn hA)
  rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one,
    ← eval_wielandtPolynomial] at hle

/-- **Resolution of Shao's polynomial-bound conjecture**: for every fixed order `m ≥ 2`, there
exists an integer polynomial `f` (`(X - 1)^2 + 1`) such that `(A.primitiveDegree : ℤ) ≤ f.eval n`
for every dimension `n ≥ 1` and every primitive `A : Hypermatrix m (Fin n) ℝ`. -/
theorem exists_polynomial_bound_primitiveDegree (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : Polynomial ℤ, ∀ n : ℕ, 1 ≤ n →
      ∀ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive →
        (A.primitiveDegree : ℤ) ≤ f.eval (n : ℤ) :=
  ⟨wielandtPolynomial, fun _ hn _ hA ↦
    primitiveDegree_int_le_eval_wielandtPolynomial hm hn hA⟩

/-- For `2 ≤ m` and `1 ≤ n`, `exponentSet m n ⊆ Set.Icc 1 ((n - 1) ^ 2 + 1)`. -/
theorem exponentSet_subset_Icc {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    exponentSet m n ⊆ Set.Icc 1 ((n - 1) ^ 2 + 1) := by
  rintro k hk
  rw [mem_exponentSet] at hk
  rcases hk with ⟨A, hA, rfl⟩
  exact ⟨hA.primitiveDegree_pos, primitiveDegree_le_wielandt_fin hm hn hA⟩

/-- **Wielandt's upper bound on `Fin n`**: for `1 ≤ n` and every primitive
`A : Matrix (Fin n) (Fin n) ℝ`, `A.primitiveIndex ≤ (n - 1) ^ 2 + 1`. -/
theorem matrix_primitiveIndex_le_wielandt_fin {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsPrimitive) :
    A.primitiveIndex ≤ (n - 1) ^ 2 + 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using hA.primitiveIndex_le_sq_sub_one_add_one

/-- **Tightness of Wielandt's matrix bound on `Fin n`**: for every `1 ≤ n`, there exists a
primitive matrix `A : Matrix (Fin n) (Fin n) ℝ` with `A.primitiveIndex = (n - 1) ^ 2 + 1`. -/
theorem exists_matrix_primitiveIndex_eq_wielandt_fin {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveIndex = (n - 1) ^ 2 + 1 := by
  obtain ⟨B, hB, hdeg⟩ := exists_primitiveDegree_eq_wielandt_fin (le_refl 2) hn
  rw [← Hypermatrix.ofMatrix_majorizationMatrix B] at hB hdeg
  have hM : B.majorizationMatrix.IsPrimitive :=
    (Hypermatrix.ofMatrix_isPrimitive_iff B.majorizationMatrix).mp hB
  exact ⟨B.majorizationMatrix, hM,
    (Hypermatrix.ofMatrix_primitiveDegree hM.nonneg).symm.trans hdeg⟩

/-- For `1 ≤ n`, `matrixExponentSet n ⊆ Set.Icc 1 ((n - 1) ^ 2 + 1)`. -/
theorem matrixExponentSet_subset_Icc {n : ℕ} (hn : 1 ≤ n) :
    matrixExponentSet n ⊆ Set.Icc 1 ((n - 1) ^ 2 + 1) := by
  rw [← exponentSet_two_eq_matrixExponentSet]
  exact exponentSet_subset_Icc (le_refl 2) hn

/-! ### Section 4: Columnwise `j`-primitivity and reachability support recurrences -/

/-- Columnwise `j`-primitivity characterization and least-exponent property of
`A.indexPrimitiveDegree j` on `Hypermatrix m (Fin n) ℝ`. -/
theorem isIndexPrimitive_fin_iff_and_isLeast {m n : ℕ}
    (A : Hypermatrix m (Fin n) ℝ) (j : Fin n) :
    (A.IsIndexPrimitive j ↔
      A.IsNonneg ∧ ∃ k > 0,
        ∀ u : Fin n, 0 < (Hypermatrix.shaoPow A k).majorizationMatrix u j) ∧
    (A.IsIndexPrimitive j →
      IsLeast
        {k : ℕ | 0 < k ∧
          ∀ u : Fin n, 0 < (Hypermatrix.shaoPow A k).majorizationMatrix u j}
        (A.indexPrimitiveDegree j)) := by
  refine ⟨Hypermatrix.isIndexPrimitive_iff A j, fun hA ↦ ?_⟩
  exact ⟨⟨Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hA,
    Hypermatrix.majorizationMatrix_shaoPow_indexPrimitiveDegree_pos hA⟩,
    fun _ hk ↦ Hypermatrix.indexPrimitiveDegree_le_of_forall_pos hA hk.1 hk.2⟩

/-- **Columnwise maximum formula for `primitiveDegree` on `Fin n`**: for `2 ≤ m`, `1 ≤ n`, and
primitive `A : Hypermatrix m (Fin n) ℝ`, `A.primitiveDegree` equals the `Finset.sup'` maximum of
`A.indexPrimitiveDegree j` over `j : Fin n`. -/
theorem primitiveDegree_fin_eq_sup'_indexPrimitiveDegree {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) :
    A.primitiveDegree =
      (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j ↦ A.indexPrimitiveDegree j) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Hypermatrix.primitiveDegree_eq_sup_indexPrimitiveDegree hm hA,
    Finset.sup'_eq_sup ⟨⟨0, hn⟩, Finset.mem_univ _⟩]

/-- Set-level presentation of `Hypermatrix.reachSet A k j` (`1 ≤ m`, `A.IsNonneg`) on `Fin n` as
`{u : Fin n | 0 < (Hypermatrix.shaoPow A k).majorizationMatrix u j}`. -/
theorem coe_reachSet_fin {m n : ℕ} (hm : 1 ≤ m) {A : Hypermatrix m (Fin n) ℝ}
    (hA : A.IsNonneg) (k : ℕ) (j : Fin n) :
    (Hypermatrix.reachSet A k j : Set (Fin n)) =
      {u : Fin n | 0 < (Hypermatrix.shaoPow A k).majorizationMatrix u j} := by
  ext u
  rw [Finset.mem_coe, Set.mem_ofPred_eq]
  cases k with
  | zero =>
    rw [Hypermatrix.reachSet_zero, Finset.mem_singleton]
    change u = j ↔ 0 < Hypermatrix.majorizationMatrix (m := 2) (Hypermatrix.shaoPow A 0) u j
    rw [Hypermatrix.shaoPow_zero, Hypermatrix.majorizationMatrix_unitTensor (by decide),
      Matrix.one_apply]
    split_ifs with h <;> simp [h]
  | succ k =>
    exact Hypermatrix.mem_reachSet_iff_majorizationMatrix_shaoPow_pos hm hA (Nat.succ_pos k) u j

/-- Explicit multi-index expansion for `(Hypermatrix.shaoPow A (k + 1)).majorizationMatrix u j` on
`Hypermatrix m (Fin n) ℝ` (`2 ≤ m`). -/
theorem majorizationMatrix_shaoPow_fin_succ {m n : ℕ} (hm : 2 ≤ m)
    (A : Hypermatrix m (Fin n) ℝ) (k : ℕ) (u j : Fin n) :
    (Hypermatrix.shaoPow A (k + 1)).majorizationMatrix u j =
      ∑ α : Fin (m - 1) → Fin n,
        A (Fin.cons u α ∘ Fin.cast (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm) *
          ∏ s : Fin (m - 1), (Hypermatrix.shaoPow A k).majorizationMatrix (α s) j := by
  set hord : m = (m - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm
  rw [Hypermatrix.majorizationMatrix_shaoPow_succ (Nat.one_le_of_lt hm),
    ← Hypermatrix.contract_castOrder hord A, Hypermatrix.contract_apply_succ]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [Hypermatrix.castOrder_apply]

/-- **Explicit support recurrence on `Fin n`**: for `2 ≤ m` and `A : Hypermatrix m (Fin n) ℝ`,
`u ∈ Hypermatrix.reachSet A (k + 1) j` iff there exists a tail `α : Fin (m - 1) → Fin n` with
every `α s ∈ Hypermatrix.reachSet A k j` and strictly positive `(u, α)`-entry in `A`. -/
theorem mem_reachSet_fin_succ_iff {m n k : ℕ} (hm : 2 ≤ m)
    (A : Hypermatrix m (Fin n) ℝ) (j u : Fin n) :
    u ∈ Hypermatrix.reachSet A (k + 1) j ↔
      ∃ α : Fin (m - 1) → Fin n,
        (∀ s : Fin (m - 1), α s ∈ Hypermatrix.reachSet A k j) ∧
          0 < A (Fin.cons u α ∘ Fin.cast (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm) := by
  rw [Hypermatrix.reachSet_succ, Hypermatrix.mem_supportStep_iff_cons (Nat.one_le_of_lt hm)]

/-- **Shift invariance of reachability sets on `Fin n`**: if `reachSet A k i = reachSet A l j`,
then `reachSet A (k + r) i = reachSet A (l + r) j` for every `r : ℕ`. -/
theorem reachSet_fin_add_of_eq {m n : ℕ} (A : Hypermatrix m (Fin n) ℝ) {k l : ℕ}
    {i j : Fin n} (h : Hypermatrix.reachSet A k i = Hypermatrix.reachSet A l j) (r : ℕ) :
    Hypermatrix.reachSet A (k + r) i = Hypermatrix.reachSet A (l + r) j :=
  Hypermatrix.reachSet_eq_reachSet_of_eq h r

/-- **Absorptive stabilization of reachability sets on `Fin n`**: for `2 ≤ m` and `1 ≤ k`, if
`reachSet A k j = Finset.univ`, then `reachSet A l j = Finset.univ` for all `l ≥ k`. -/
theorem reachSet_fin_eq_univ_of_le {m n k : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m (Fin n) ℝ)
    (hk : 1 ≤ k) {j : Fin n} (h : Hypermatrix.reachSet A k j = Finset.univ)
    {l : ℕ} (hkl : k ≤ l) :
    Hypermatrix.reachSet A l j = Finset.univ :=
  Hypermatrix.reachSet_eq_univ_of_le (Nat.one_le_of_lt hm) hk h hkl

/-- **Least full-support characterization of `indexPrimitiveDegree` on `Fin n`**: for `2 ≤ m`,
when `A` is `j`-primitive, `A.indexPrimitiveDegree j` is the least `k > 0` with
`Hypermatrix.reachSet A k j = Finset.univ`. -/
theorem isLeast_reachSet_fin_eq_univ {m n : ℕ} (hm : 2 ≤ m) {A : Hypermatrix m (Fin n) ℝ}
    {j : Fin n} (hA : A.IsIndexPrimitive j) :
    IsLeast {k : ℕ | 0 < k ∧ Hypermatrix.reachSet A k j = Finset.univ}
      (A.indexPrimitiveDegree j) := by
  have hm1 : 1 ≤ m := Nat.one_le_of_lt hm
  exact ⟨⟨Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hA,
    Hypermatrix.reachSet_indexPrimitiveDegree hm1 hA⟩,
    fun _ hk ↦ Hypermatrix.indexPrimitiveDegree_le_of_reachSet_eq_univ hm1 hA hk.1 hk.2⟩

/-- Combined structural properties of `Hypermatrix.reachSet` on `Hypermatrix m (Fin n) ℝ`
(`2 ≤ m`): (i) shift invariance, (ii) absorptive stabilization above the least full-support
exponent, and (iii) identification of `A.indexPrimitiveDegree j` as that least positive exponent
when `A` is `j`-primitive. -/
theorem reachSet_fin_properties {m n : ℕ} (hm : 2 ≤ m) (A : Hypermatrix m (Fin n) ℝ) :
    (∀ {k l : ℕ} {i j : Fin n},
      Hypermatrix.reachSet A k i = Hypermatrix.reachSet A l j →
        ∀ r : ℕ, Hypermatrix.reachSet A (k + r) i = Hypermatrix.reachSet A (l + r) j) ∧
    (∀ {j : Fin n} {k l : ℕ},
      IsLeast {t : ℕ | 0 < t ∧ Hypermatrix.reachSet A t j = Finset.univ} k →
        k ≤ l → Hypermatrix.reachSet A l j = Finset.univ) ∧
    (∀ j : Fin n, A.IsIndexPrimitive j →
      IsLeast {k : ℕ | 0 < k ∧ Hypermatrix.reachSet A k j = Finset.univ}
        (A.indexPrimitiveDegree j)) :=
  ⟨fun h r ↦ reachSet_fin_add_of_eq A h r,
   fun hk hkl ↦ reachSet_fin_eq_univ_of_le hm A hk.1.1 hk.1.2 hkl,
   fun _ hAj ↦ isLeast_reachSet_fin_eq_univ hm hAj⟩

/-! ### Section 5: Canonical reversed digraph walks and majorization inheritance -/

/-- Reversing a digraph flips every arc: `D.reverse.Adj j i ↔ D.Adj i j`. -/
theorem digraph_reverse_adj_iff {V : Type*} (D : Digraph V) (j i : V) :
    D.reverse.Adj j i ↔ D.Adj i j :=
  Digraph.reverse_adj D j i

/-- There is a directed arc from `j` to `i` in `A.supportDigraph.reverse` iff `0 < A i j`. -/
theorem matrix_supportDigraph_reverse_adj_iff {V R : Type*} [Zero R] [LT R]
    (A : Matrix V V R) (j i : V) :
    A.supportDigraph.reverse.Adj j i ↔ 0 < A i j := by
  rw [Digraph.reverse_adj, Matrix.supportDigraph_adj]

/-- The support digraph of `Aᵀ` equals `A.supportDigraph.reverse`. -/
theorem matrix_supportDigraph_transpose_eq_reverse {V R : Type*} [Zero R] [LT R]
    (A : Matrix V V R) :
    Aᵀ.supportDigraph = A.supportDigraph.reverse :=
  Matrix.supportDigraph_transpose A

/-- Set-level presentation of `A.reachSet k j` on `Fin n` as `{u : Fin n | 0 < (A ^ k) u j}`. -/
@[simp]
theorem coe_matrix_reachSet_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (j : Fin n) :
    (A.reachSet k j : Set (Fin n)) = {u : Fin n | 0 < (A ^ k) u j} := by
  ext u
  simp

/-- Membership in `A.reachSet k j` for a nonnegative `n × n` matrix `A` is equivalent to the
existence of a length-`k` directed walk (`TauCeti.ArrowWalk`) from `j` to `u` in
`A.supportDigraph.reverse`. -/
theorem mem_matrix_reachSet_fin_iff_arrowWalk {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (j : Fin n) (k : ℕ) (u : Fin n) :
    u ∈ A.reachSet k j ↔
      Nonempty {p : TauCeti.ArrowWalk A.supportDigraph.reverse.AdjHom j u // p.length = k} :=
  Matrix.mem_reachSet_iff_nonempty_arrowWalk hA k j u

/-- **Reversed-digraph walk characterization of `A.reachSet k j`**: for an entrywise nonnegative
matrix `A : Matrix (Fin n) (Fin n) ℝ`, `A.reachSet k j` equals the set of vertices `u : Fin n`
reachable from `j` by a length-`k` `TauCeti.ArrowWalk` in `A.supportDigraph.reverse`. -/
theorem matrix_reachSet_fin_eq_setOf_arrowWalk {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (j : Fin n) (k : ℕ) :
    (A.reachSet k j : Set (Fin n)) =
      {u : Fin n |
        Nonempty {p : TauCeti.ArrowWalk A.supportDigraph.reverse.AdjHom j u // p.length = k}} := by
  ext u
  rw [Finset.mem_coe, Set.mem_ofPred_eq]
  exact mem_matrix_reachSet_fin_iff_arrowWalk hA j k u

/-- **Equality of reachability sets under majorization support**: for `2 ≤ m`, `1 ≤ k`, and a
nonnegative majorization-supported `A : Hypermatrix m (Fin n) ℝ`,
`Hypermatrix.reachSet A k j = A.majorizationMatrix.reachSet k j`. -/
theorem reachSet_fin_eq_majorizationMatrix_of_isMajorizationSupported {m n k : ℕ} (hm : 2 ≤ m)
    (hk : 1 ≤ k) {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsNonneg)
    (hmaj : A.IsMajorizationSupported) (j : Fin n) :
    Hypermatrix.reachSet A k j = A.majorizationMatrix.reachSet k j :=
  hmaj.reachSet_eq hm hA hk j

/-- **Majorization primitivity inheritance on `Fin n`**: for `2 ≤ m` and a nonnegative
`A : Hypermatrix m (Fin n) ℝ`, if `A.majorizationMatrix` is primitive, then `A` is primitive. -/
theorem isPrimitive_fin_of_majorizationMatrix {m n : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsNonneg) (hM : A.majorizationMatrix.IsPrimitive) :
    A.IsPrimitive :=
  Hypermatrix.isPrimitive_of_isPrimitive_majorizationMatrix hm hA hM

/-- **Majorization degree equality on `Fin n`**: for `2 ≤ m` and a nonnegative
majorization-supported `A : Hypermatrix m (Fin n) ℝ`,
`A.primitiveDegree = A.majorizationMatrix.primitiveIndex`. -/
theorem primitiveDegree_fin_eq_majorizationMatrix {m n : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsNonneg) (hmaj : A.IsMajorizationSupported) :
    A.primitiveDegree = A.majorizationMatrix.primitiveIndex :=
  hmaj.primitiveDegree_eq_majorizationMatrix hm hA

end Papers.arxiv_1408_3457
