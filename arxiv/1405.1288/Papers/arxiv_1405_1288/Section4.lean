module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Lihua You,
   "Some remarks on P, P_0, B and B_0 tensors", arXiv:1405.1288v1,
   https://arxiv.org/abs/1405.1288v1. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.StructuredTensor.BTensor

/-!
# Section 4: Decomposition of $B$ and $B_0$ Tensors

Formalization of Section 4 of Pingzhi Yuan and Lihua You, *Some remarks on $P$, $P_0$, $B$ and $B_0$
tensors* (`arXiv:1405.1288v1`).

## Main declarations

* `Papers.arxiv_1405_1288.principalSubtensorFinset`,
  `Papers.arxiv_1405_1288.isPrincipalSubtensor_principalSubtensorFinset`,
  `Papers.arxiv_1405_1288.principalSubtensorFinset_singleton`: principal sub-tensors `A_r^J`
  indexed by an order-preserving `Finset (Fin n)` subset `J`.
* `Papers.arxiv_1405_1288.eq41_homogForm`, `Papers.arxiv_1405_1288.eq41_isPosSemidef`:
  homogeneous form formula and positive semidefiniteness of even-order partially all-one tensors.
* `Papers.arxiv_1405_1288.isPosOffDiagSymmetric_iff_delta`,
  `Papers.arxiv_1405_1288.thm43_b0`, `Papers.arxiv_1405_1288.thm43_b`: the Yuan–You structural
  decomposition of $B_0$- and $B$-tensors under positive-off-diagonal mode-permutation symmetry.
* `Papers.arxiv_1405_1288.order3PosOffDiagBase`,
  `Papers.arxiv_1405_1288.order3PosOffDiagWitness`,
  `Papers.arxiv_1405_1288.order3PosOffDiagWitness_decomp`: concrete order-3 non-symmetric
  positive-off-diagonal-symmetric $B$-tensor witness and its Yuan–You decomposition.
* `Papers.arxiv_1405_1288.cor44_b0`, `Papers.arxiv_1405_1288.cor44_b`: Corollary 4.4
  (Song–Qi Theorem 4) showing even-order symmetric $B_0$- and $B$-tensors are $P_0$- / $P$-tensors
  and positive semidefinite / positive definite.

## Source correspondence

* `BPtensor20140516.tex` (`arXiv:1405.1288v1`), Section 4:
  - Definition 4.1 -> `CubicTensor.principalSubtensor`, `CubicTensor.IsPrincipalSubtensor`,
    `principalSubtensorFinset`, `isPrincipalSubtensor_principalSubtensorFinset`,
    `principalSubtensorFinset_singleton`
  - Definition 4.2 -> `CubicTensor.partiallyAllOne`, `CubicTensor.allOne`
  - Eq. (4.1) -> `eq41_homogForm`, `eq41_isPosSemidef`
  - Theorem 4.3 (Eq. (4.2)) -> `isPosOffDiagSymmetric_iff_delta`, `thm43_b0`, `thm43_b`,
    `order3PosOffDiagWitness_decomp`
  - Corollary 4.4 (lines 524–540; citing Song–Qi Theorem 4) -> `cor44_b0`, `cor44_b`
-/

@[expose] public section

namespace Papers.arxiv_1405_1288

section PrincipalSubtensorAndPartiallyAllOne
variable {m n : ℕ}

/-- Principal sub-tensor `A_r^J` of `A : CubicTensor m n R` indexed by `J : Finset (Fin n)` in
increasing order (`r = J.card`). -/
def principalSubtensorFinset {R : Type*} (A : CubicTensor m n R) (J : Finset (Fin n)) :
    CubicTensor m J.card R :=
  A.principalSubtensor (fun k : Fin J.card ↦ (J.orderIsoOfFin rfl k).1)

/-- Definitional expansion of `principalSubtensorFinset`. -/
theorem principalSubtensorFinset_def {R : Type*} (A : CubicTensor m n R) (J : Finset (Fin n)) :
    principalSubtensorFinset A J =
      A.principalSubtensor (fun k : Fin J.card ↦ (J.orderIsoOfFin rfl k).1) := rfl

/-- Entry evaluation of `principalSubtensorFinset`. -/
@[simp, grind =] theorem principalSubtensorFinset_apply {R : Type*} (A : CubicTensor m n R)
    (J : Finset (Fin n)) (idx : Fin m → Fin J.card) :
    principalSubtensorFinset A J idx =
      A (fun l ↦ (J.orderIsoOfFin rfl (idx l)).1) := rfl

/-- `principalSubtensorFinset A J` is a principal sub-tensor of `A` in the sense of
`CubicTensor.IsPrincipalSubtensor`. -/
theorem isPrincipalSubtensor_principalSubtensorFinset {R : Type*} (A : CubicTensor m n R)
    (J : Finset (Fin n)) : (principalSubtensorFinset A J).IsPrincipalSubtensor A := by
  refine ⟨⟨fun k ↦ (J.orderIsoOfFin rfl k).1, fun a b hab ↦ ?_⟩, rfl⟩
  exact (J.orderIsoOfFin rfl).injective (Subtype.ext hab)

/-- When `J = {i}` is a singleton (`|J| = 1`), every entry of `principalSubtensorFinset A {i}`
equals the diagonal entry `A (fun _ ↦ i)`. -/
theorem principalSubtensorFinset_singleton {R : Type*} (A : CubicTensor m n R) (i : Fin n)
    (idx : Fin m → Fin ({i} : Finset (Fin n)).card) :
    principalSubtensorFinset A {i} idx = A (fun _ ↦ i) := by
  rw [principalSubtensorFinset_apply]
  congr 1
  funext l
  exact Finset.mem_singleton.mp (({i} : Finset (Fin n)).orderIsoOfFin rfl (idx l)).2

/-- Homogeneous form identity (4.1) for a partially all-one tensor:
`(partiallyAllOne m J).homogForm x = (∑ j ∈ J, x j) ^ m`. -/
theorem eq41_homogForm (J : Finset (Fin n)) (x : Fin n → ℝ) :
    (CubicTensor.partiallyAllOne m J : CubicTensor m n ℝ).homogForm x = (∑ j ∈ J, x j) ^ m :=
  CubicTensor.homogForm_partiallyAllOne J x

/-- Every even-order partially all-one tensor is positive semidefinite. -/
theorem eq41_isPosSemidef (he : Even m) (J : Finset (Fin n)) :
    (CubicTensor.partiallyAllOne m J : CubicTensor m n ℝ).IsPosSemidef :=
  CubicTensor.isPosSemidef_partiallyAllOne he J

end PrincipalSubtensorAndPartiallyAllOne

section Theorem43AndCorollary
variable {m n : ℕ}

/-- Equivalence between `CubicTensor.IsPosOffDiagSymmetric` and invariance under mode permutations
whenever `0 < A idx` and `δ(idx) = 0` (`¬ ∀ j k, idx j = idx k`). -/
theorem isPosOffDiagSymmetric_iff_delta (A : CubicTensor m n ℝ) :
    A.IsPosOffDiagSymmetric ↔
      ∀ (π : Equiv.Perm (Fin m)) (idx : Fin m → Fin n),
        0 < A idx → ¬ (∀ j k : Fin m, idx j = idx k) → A (idx ∘ π) = A idx := by
  simp only [CubicTensor.isPosOffDiagSymmetric_def, not_forall]

/-- Every positive-off-diagonal-symmetric $B_0$-tensor of order `0 < m` is either a weakly
diagonally dominant $Z$-tensor itself, or decomposes as
`M + ∑ k : Fin s, h k • partiallyAllOne m (J k)` with `0 < s`, `0 < h k`, nonempty strictly
nested supports `J : Fin s → Finset (Fin n)` (`StrictAnti J`), and `M` a weakly diagonally
dominant $Z$-tensor. -/
theorem thm43_b0 (hm : 0 < m) {A : CubicTensor m n ℝ} (hpos : A.IsPosOffDiagSymmetric)
    (hB0 : A.IsB0Tensor) :
    (A.IsZTensor ∧ A.IsDiagDominant) ∨
      ∃ (s : ℕ) (h : Fin s → ℝ) (J : Fin s → Finset (Fin n)) (M : CubicTensor m n ℝ),
        0 < s ∧ (∀ k, 0 < h k) ∧ (∀ k, (J k).Nonempty) ∧ StrictAnti J ∧
        M.IsZTensor ∧ M.IsDiagDominant ∧
        A = M + ∑ k : Fin s, h k • CubicTensor.partiallyAllOne m (J k) :=
  hpos.decomp_of_isB0Tensor hm hB0

/-- Every positive-off-diagonal-symmetric $B$-tensor of order `0 < m` is either a strictly
diagonally dominant $Z$-tensor itself, or decomposes as
`M + ∑ k : Fin s, h k • partiallyAllOne m (J k)` with `0 < s`, `0 < h k`, nonempty strictly
nested supports `J : Fin s → Finset (Fin n)` (`StrictAnti J`), and `M` a strictly diagonally
dominant $Z$-tensor. -/
theorem thm43_b (hm : 0 < m) {A : CubicTensor m n ℝ} (hpos : A.IsPosOffDiagSymmetric)
    (hB : A.IsBTensor) :
    (A.IsZTensor ∧ A.IsStrictlyDiagDominant) ∨
      ∃ (s : ℕ) (h : Fin s → ℝ) (J : Fin s → Finset (Fin n)) (M : CubicTensor m n ℝ),
        0 < s ∧ (∀ k, 0 < h k) ∧ (∀ k, (J k).Nonempty) ∧ StrictAnti J ∧
        M.IsZTensor ∧ M.IsStrictlyDiagDominant ∧
        A = M + ∑ k : Fin s, h k • CubicTensor.partiallyAllOne m (J k) :=
  hpos.decomp_of_isBTensor hm hB

/-- Every even-order (`0 < m`) symmetric $B_0$-tensor is a $P_0$-tensor and positive
semidefinite. -/
theorem cor44_b0 (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hS : A.IsSymmetric)
    (hB0 : A.IsB0Tensor) : A.IsP0Tensor ∧ A.IsPosSemidef :=
  ⟨hS.isP0Tensor_of_isB0Tensor he hm hB0, hS.isPosSemidef_of_isB0Tensor he hm hB0⟩

/-- Every even-order (`0 < m`) symmetric $B$-tensor is a $P$-tensor and positive definite. -/
theorem cor44_b (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hS : A.IsSymmetric)
    (hB : A.IsBTensor) : A.IsPTensor ∧ A.IsPosDef :=
  ⟨hS.isPTensor_of_isBTensor he hm hB, hS.isPosDef_of_isBTensor he hm hB⟩

end Theorem43AndCorollary

section Order3Witness

/-- Base strictly diagonally dominant non-symmetric $Z$-tensor in `CubicTensor 3 3 ℝ`:
diagonal entries `(6, 7, 3)`, entry `![1, 2, 0] = -1`, and all other entries `0`. -/
def order3PosOffDiagBase : CubicTensor 3 3 ℝ := fun idx ↦
  if idx = ![0, 0, 0] then 6
  else if idx = ![1, 1, 1] then 7
  else if idx = ![2, 2, 2] then 3
  else if idx = ![1, 2, 0] then -1
  else 0

/-- Definitional expansion of `order3PosOffDiagBase`. -/
theorem order3PosOffDiagBase_def :
    order3PosOffDiagBase = fun idx ↦
      if idx = ![0, 0, 0] then 6
      else if idx = ![1, 1, 1] then 7
      else if idx = ![2, 2, 2] then 3
      else if idx = ![1, 2, 0] then -1
      else 0 := rfl

/-- Entry evaluation of `order3PosOffDiagBase`. -/
@[simp, grind =] theorem order3PosOffDiagBase_apply (idx : Fin 3 → Fin 3) :
    order3PosOffDiagBase idx =
      if idx = ![0, 0, 0] then 6
      else if idx = ![1, 1, 1] then 7
      else if idx = ![2, 2, 2] then 3
      else if idx = ![1, 2, 0] then -1
      else 0 := rfl

/-- Explicit order-3, dimension-3 non-symmetric positive-off-diagonal-symmetric $B$-tensor
`order3PosOffDiagBase + partiallyAllOne 3 {0, 1}`. -/
def order3PosOffDiagWitness : CubicTensor 3 3 ℝ :=
  order3PosOffDiagBase + CubicTensor.partiallyAllOne 3 ({0, 1} : Finset (Fin 3))

/-- Definitional expansion of `order3PosOffDiagWitness`. -/
theorem order3PosOffDiagWitness_def :
    order3PosOffDiagWitness =
      order3PosOffDiagBase + CubicTensor.partiallyAllOne 3 ({0, 1} : Finset (Fin 3)) := rfl

/-- Entry evaluation of `order3PosOffDiagWitness`. -/
@[simp, grind =] theorem order3PosOffDiagWitness_apply (idx : Fin 3 → Fin 3) :
    order3PosOffDiagWitness idx =
      order3PosOffDiagBase idx +
        (CubicTensor.partiallyAllOne 3 ({0, 1} : Finset (Fin 3)) : CubicTensor 3 3 ℝ) idx := rfl

private lemma order3PosOffDiagBase_nonpos_of_ne_const {idx : Fin 3 → Fin 3}
    (hne : ∃ j k : Fin 3, idx j ≠ idx k) : order3PosOffDiagBase idx ≤ 0 := by
  rcases hne with ⟨j, k, hjk⟩
  have hn0 : idx ≠ ![0, 0, 0] := fun h ↦ hjk (by subst h; fin_cases j <;> fin_cases k <;> rfl)
  have hn1 : idx ≠ ![1, 1, 1] := fun h ↦ hjk (by subst h; fin_cases j <;> fin_cases k <;> rfl)
  have hn2 : idx ≠ ![2, 2, 2] := fun h ↦ hjk (by subst h; fin_cases j <;> fin_cases k <;> rfl)
  simp only [order3PosOffDiagBase_apply, hn0, hn1, hn2, ↓reduceIte]
  split_ifs <;> norm_num

/-- `order3PosOffDiagWitness` is not symmetric (`![1, 2, 0]` vs `![2, 1, 0]`). -/
theorem not_isSymmetric_order3PosOffDiagWitness : ¬ order3PosOffDiagWitness.IsSymmetric := by
  intro h
  have heq := h (Equiv.swap (0 : Fin 3) 1) ![1, 2, 0]
  have hcomp : (![1, 2, 0] ∘ Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3) = ![2, 1, 0] := by
    funext k; fin_cases k <;> rfl
  rw [hcomp] at heq
  have h210 : order3PosOffDiagWitness ![2, 1, 0] = 0 := by
    simp only [order3PosOffDiagWitness_apply, order3PosOffDiagBase_apply,
      CubicTensor.partiallyAllOne_apply]
    have ha : (![2, 1, 0] : Fin 3 → Fin 3) ≠ ![0, 0, 0] := fun e ↦ by
      have h0 := congrFun e 0; norm_num at h0
    have hb : (![2, 1, 0] : Fin 3 → Fin 3) ≠ ![1, 1, 1] := fun e ↦ by
      have h0 := congrFun e 0; norm_num at h0
    have hc : (![2, 1, 0] : Fin 3 → Fin 3) ≠ ![2, 2, 2] := fun e ↦ by
      have h1 := congrFun e 1; norm_num at h1
    have hd : (![2, 1, 0] : Fin 3 → Fin 3) ≠ ![1, 2, 0] := fun e ↦ by
      have h0 := congrFun e 0; norm_num at h0
    have he : ¬ ∀ k : Fin 3, (![2, 1, 0] : Fin 3 → Fin 3) k ∈ ({0, 1} : Finset (Fin 3)) :=
      fun hall ↦ by have h0 := hall 0; simp at h0
    simp only [ha, hb, hc, hd, he, ↓reduceIte, add_zero]
  have h120 : order3PosOffDiagWitness ![1, 2, 0] = -1 := by
    simp only [order3PosOffDiagWitness_apply, order3PosOffDiagBase_apply,
      CubicTensor.partiallyAllOne_apply]
    have ha : (![1, 2, 0] : Fin 3 → Fin 3) ≠ ![0, 0, 0] := fun e ↦ by
      have h0 := congrFun e 0; norm_num at h0
    have hb : (![1, 2, 0] : Fin 3 → Fin 3) ≠ ![1, 1, 1] := fun e ↦ by
      have h1 := congrFun e 1; norm_num at h1
    have hc : (![1, 2, 0] : Fin 3 → Fin 3) ≠ ![2, 2, 2] := fun e ↦ by
      have h0 := congrFun e 0; norm_num at h0
    have he : ¬ ∀ k : Fin 3, (![1, 2, 0] : Fin 3 → Fin 3) k ∈ ({0, 1} : Finset (Fin 3)) :=
      fun hall ↦ by have h1 := hall 1; simp at h1
    simp only [ha, hb, hc, he, ↓reduceIte, add_zero]
  rw [h210, h120] at heq
  norm_num at heq

private lemma order3PosOffDiagBase_eq_zero_of_mem {idx : Fin 3 → Fin 3}
    (hmem : ∀ k : Fin 3, idx k ∈ ({0, 1} : Finset (Fin 3)))
    (hne : ∃ j k : Fin 3, idx j ≠ idx k) : order3PosOffDiagBase idx = 0 := by
  rcases hne with ⟨j, k, hjk⟩
  have hnot120 : idx ≠ ![1, 2, 0] := fun h ↦ by have h1 := hmem 1; rw [h] at h1; simp at h1
  have hn0 : idx ≠ ![0, 0, 0] := fun h ↦ hjk (by subst h; fin_cases j <;> fin_cases k <;> rfl)
  have hn1 : idx ≠ ![1, 1, 1] := fun h ↦ hjk (by subst h; fin_cases j <;> fin_cases k <;> rfl)
  have hn2 : idx ≠ ![2, 2, 2] := fun h ↦ hjk (by subst h; fin_cases j <;> fin_cases k <;> rfl)
  simp [order3PosOffDiagBase_apply, hn0, hn1, hn2, hnot120]

/-- `order3PosOffDiagWitness` satisfies positive-off-diagonal symmetry. -/
theorem isPosOffDiagSymmetric_order3PosOffDiagWitness :
    order3PosOffDiagWitness.IsPosOffDiagSymmetric := by
  intro π idx hpos hne
  have hbase_le : order3PosOffDiagBase idx ≤ 0 := order3PosOffDiagBase_nonpos_of_ne_const hne
  have hE_pos :
      0 < (CubicTensor.partiallyAllOne 3 ({0, 1} : Finset (Fin 3)) : CubicTensor 3 3 ℝ) idx := by
    rw [order3PosOffDiagWitness_apply] at hpos
    linarith
  have hmem : ∀ k : Fin 3, idx k ∈ ({0, 1} : Finset (Fin 3)) := by
    by_contra hnot
    simp only [CubicTensor.partiallyAllOne_apply, hnot, ↓reduceIte] at hE_pos
    exact lt_irrefl 0 hE_pos
  have hmem_perm : ∀ k : Fin 3, (idx ∘ π) k ∈ ({0, 1} : Finset (Fin 3)) := fun k ↦ hmem (π k)
  have hne_perm : ∃ j k : Fin 3, (idx ∘ π) j ≠ (idx ∘ π) k := by
    rcases hne with ⟨j, k, hjk⟩
    exact ⟨π.symm j, π.symm k, by simpa using hjk⟩
  rw [order3PosOffDiagWitness_apply, order3PosOffDiagWitness_apply,
    order3PosOffDiagBase_eq_zero_of_mem hmem hne,
    order3PosOffDiagBase_eq_zero_of_mem hmem_perm hne_perm,
    CubicTensor.isSymmetric_partiallyAllOne 3 ({0, 1} : Finset (Fin 3)) π idx]

/-- `order3PosOffDiagBase` is a $Z$-tensor. -/
theorem isZTensor_order3PosOffDiagBase : order3PosOffDiagBase.IsZTensor :=
  fun _ hne ↦ order3PosOffDiagBase_nonpos_of_ne_const hne

private lemma offDiagRowAbsSum_order3PosOffDiagBase (i : Fin 3) :
    order3PosOffDiagBase.offDiagRowAbsSum i = if i = 1 then 1 else 0 := by
  rw [CubicTensor.offDiagRowAbsSum_apply_of_pos (by decide : 0 < 3)]
  have hex : ∀ idx : Fin 3 → Fin 3,
      (if idx ⟨0, by decide⟩ = i ∧ idx ≠ (fun _ ↦ i) then |order3PosOffDiagBase idx| else 0) =
        if i = 1 ∧ idx = ![1, 2, 0] then (1 : ℝ) else 0 := by
    intro idx
    by_cases h120 : idx = ![1, 2, 0]
    · subst h120
      fin_cases i
      · simp
      · have hne : (![1, 2, 0] : Fin 3 → Fin 3) ≠ fun _ ↦ 1 := fun h ↦ by
          have h2 := congrFun h 2; norm_num at h2
        have ha : (![1, 2, 0] : Fin 3 → Fin 3) ≠ ![0, 0, 0] := fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0
        have hb : (![1, 2, 0] : Fin 3 → Fin 3) ≠ ![1, 1, 1] := fun e ↦ by
          have h1 := congrFun e 1; norm_num at h1
        have hc : (![1, 2, 0] : Fin 3 → Fin 3) ≠ ![2, 2, 2] := fun e ↦ by
          have h0 := congrFun e 0; norm_num at h0
        simp [hne, order3PosOffDiagBase_apply, ha, hb, hc]
      · simp
    · simp only [h120, and_false, ↓reduceIte]
      split_ifs with hc
      · have hne : ∃ j k : Fin 3, idx j ≠ idx k := by
          by_contra hall; push Not at hall
          exact hc.2 (funext fun j ↦ (hall j ⟨0, by decide⟩).trans hc.1)
        rcases hne with ⟨j, k, hjk⟩
        have hn0 : idx ≠ ![0, 0, 0] := fun h ↦ hjk (by subst h; fin_cases j <;> fin_cases k <;> rfl)
        have hn1 : idx ≠ ![1, 1, 1] := fun h ↦ hjk (by subst h; fin_cases j <;> fin_cases k <;> rfl)
        have hn2 : idx ≠ ![2, 2, 2] := fun h ↦ hjk (by subst h; fin_cases j <;> fin_cases k <;> rfl)
        simp [order3PosOffDiagBase_apply, hn0, hn1, hn2, h120]
      · rfl
  simp_rw [hex]
  fin_cases i <;> simp

/-- `order3PosOffDiagBase` is strictly diagonally dominant. -/
theorem isStrictlyDiagDominant_order3PosOffDiagBase :
    order3PosOffDiagBase.IsStrictlyDiagDominant := by
  intro i
  rw [offDiagRowAbsSum_order3PosOffDiagBase]
  fin_cases i
  · have h0 : (fun _ : Fin 3 ↦ (0 : Fin 3)) = ![0, 0, 0] := by
      funext k; fin_cases k <;> rfl
    simp [order3PosOffDiagBase_apply, h0]
  · have h1 : (fun _ : Fin 3 ↦ (1 : Fin 3)) = ![1, 1, 1] := by
      funext k; fin_cases k <;> rfl
    have h10 : (![1, 1, 1] : Fin 3 → Fin 3) ≠ ![0, 0, 0] := fun e ↦ by
      have h := congrFun e 0; norm_num at h
    simp [order3PosOffDiagBase_apply, h1, h10]
  · have h2 : (fun _ : Fin 3 ↦ (2 : Fin 3)) = ![2, 2, 2] := by
      funext k; fin_cases k <;> rfl
    have h20 : (![2, 2, 2] : Fin 3 → Fin 3) ≠ ![0, 0, 0] := fun e ↦ by
      have h := congrFun e 0; norm_num at h
    have h21 : (![2, 2, 2] : Fin 3 → Fin 3) ≠ ![1, 1, 1] := fun e ↦ by
      have h := congrFun e 0; norm_num at h
    simp [order3PosOffDiagBase_apply, h2, h20, h21]

/-- `order3PosOffDiagWitness` is an order-3 $B$-tensor. -/
theorem isBTensor_order3PosOffDiagWitness : order3PosOffDiagWitness.IsBTensor := by
  have hrow_base (i : Fin 3) : order3PosOffDiagBase.rowSum i =
      if i = 0 then 6 else if i = 1 then 6 else 3 := by
    rw [CubicTensor.rowSum_eq_diag_sub_offDiagRowAbsSum_of_isZTensor (by decide : 0 < 3)
      isZTensor_order3PosOffDiagBase i, offDiagRowAbsSum_order3PosOffDiagBase]
    fin_cases i
    · have h0 : (fun _ : Fin 3 ↦ (0 : Fin 3)) = ![0, 0, 0] := by
        funext k; fin_cases k <;> rfl
      simp [order3PosOffDiagBase_apply, h0]
    · have h1 : (fun _ : Fin 3 ↦ (1 : Fin 3)) = ![1, 1, 1] := by
        funext k; fin_cases k <;> rfl
      have h10 : (![1, 1, 1] : Fin 3 → Fin 3) ≠ ![0, 0, 0] := fun e ↦ by
        have h := congrFun e 0; norm_num at h
      simp [order3PosOffDiagBase_apply, h1, h10]; norm_num
    · have h2 : (fun _ : Fin 3 ↦ (2 : Fin 3)) = ![2, 2, 2] := by
        funext k; fin_cases k <;> rfl
      have h20 : (![2, 2, 2] : Fin 3 → Fin 3) ≠ ![0, 0, 0] := fun e ↦ by
        have h := congrFun e 0; norm_num at h
      have h21 : (![2, 2, 2] : Fin 3 → Fin 3) ≠ ![1, 1, 1] := fun e ↦ by
        have h := congrFun e 0; norm_num at h
      simp [order3PosOffDiagBase_apply, h2, h20, h21]
  have hrow_w (i : Fin 3) : order3PosOffDiagWitness.rowSum i =
      if i = 0 then 10 else if i = 1 then 10 else 3 := by
    rw [order3PosOffDiagWitness_def, CubicTensor.rowSum_add, hrow_base,
      CubicTensor.rowSum_partiallyAllOne (by decide : 0 < 3)]
    fin_cases i <;> simp <;> norm_num
  intro i
  rw [hrow_w i]
  refine ⟨by fin_cases i <;> norm_num, fun _ idx h0 hne ↦ ?_⟩
  have hbase_le : order3PosOffDiagBase idx ≤ 0 :=
    isZTensor_order3PosOffDiagBase.apply_le_zero_of_ne_const h0 hne
  have hE_le :
      (CubicTensor.partiallyAllOne 3 ({0, 1} : Finset (Fin 3)) : CubicTensor 3 3 ℝ) idx ≤
        if i = 2 then 0 else 1 := by
    rw [CubicTensor.partiallyAllOne_apply]
    split_ifs with hc hi2
    · subst hi2; have h0mem := hc ⟨0, by decide⟩; rw [h0] at h0mem; simp at h0mem
    · exact le_refl 1
    · exact le_refl 0
    · exact zero_le_one
  have hle : order3PosOffDiagWitness idx ≤ if i = 2 then 0 else 1 := by
    rw [order3PosOffDiagWitness_apply]; linarith
  fin_cases i <;> norm_num at hle ⊢ <;> linarith

/-- Explicit Yuan–You decomposition of the order-3 non-symmetric $B$-tensor
`order3PosOffDiagWitness`. -/
theorem order3PosOffDiagWitness_decomp :
    order3PosOffDiagBase.IsZTensor ∧
      order3PosOffDiagBase.IsStrictlyDiagDominant ∧
      order3PosOffDiagWitness.IsPosOffDiagSymmetric ∧
      order3PosOffDiagWitness.IsBTensor ∧
      ¬ order3PosOffDiagWitness.IsSymmetric ∧
      order3PosOffDiagWitness =
        order3PosOffDiagBase +
          (1 : ℝ) • CubicTensor.partiallyAllOne 3 ({0, 1} : Finset (Fin 3)) :=
  ⟨isZTensor_order3PosOffDiagBase, isStrictlyDiagDominant_order3PosOffDiagBase,
    isPosOffDiagSymmetric_order3PosOffDiagWitness, isBTensor_order3PosOffDiagWitness,
    not_isSymmetric_order3PosOffDiagWitness, by rw [order3PosOffDiagWitness_def, one_smul]⟩

end Order3Witness

end Papers.arxiv_1405_1288
