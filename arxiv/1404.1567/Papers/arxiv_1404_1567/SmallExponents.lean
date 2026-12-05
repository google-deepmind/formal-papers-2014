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
# Primitive Matrices Realizing Small Exponents

Explicit construction of an `n × n` nonnegative primitive `{0, 1}`-matrix realizing primitive
index `t` for every `1 ≤ t ≤ n`, supplying the matrix existence witness used in Case 1 of the
exponent-set theorem of Zilong He, Pingzhi Yuan, and Lihua You, *On the exponent set of
nonnegative primitive tensors* (`arXiv:1404.1567v1`).

For `n, t : ℕ`, `Papers.arxiv_1404_1567.smallExponentMatrix n t` places `1` on the subdiagonal
shift entries `(j + 1, j)` for columns `j < t - 1` and fills every column `j ≥ t - 1` with `1`s:
* When `t = 1`, every column satisfies `0 ≤ j`, yielding the all-ones matrix of primitive index `1`.
* When `2 ≤ t ≤ n`, column `j ≤ t - 1` advances deterministically along `j ↦ j + 1` for
  `t - 1 - j` steps until reaching `t - 1`, from which one step reaches all of `Fin n` and stays
  equal to `Finset.univ`, while starting at `0` avoids `0` for all `1 ≤ k < t`.

## Main declarations

All paper-specific declarations live in `namespace Papers.arxiv_1404_1567`:

* `smallExponentMatrix`, `smallExponentMatrix_def`, `smallExponentMatrix_apply`,
  `smallExponentMatrix_nonneg`: explicit `n × n` `{0, 1}`-matrix realizing primitive index `t` for
  `1 ≤ t ≤ n`.
* `isPrimitive_smallExponentMatrix`: `(smallExponentMatrix n t).IsPrimitive` when `1 ≤ t` and
  `t ≤ n`.
* `primitiveIndex_smallExponentMatrix`: `(smallExponentMatrix n t).primitiveIndex = t` when
  `1 ≤ t` and `t ≤ n`.
* `exists_isPrimitive_primitiveIndex_eq`: existence of a primitive `n × n` real matrix of
  primitive index `t` for every `1 ≤ t ≤ n`.

## Source correspondence

* `main.tex` (`arXiv:1404.1567v1`), Section 4, Proof of Theorem 1.2,
  Case 1 (`1 ≤ t ≤ n`, lines 578–580) -> `smallExponentMatrix`, `isPrimitive_smallExponentMatrix`,
  `primitiveIndex_smallExponentMatrix`, `exists_isPrimitive_primitiveIndex_eq`.
-/

public section

namespace Papers.arxiv_1404_1567

open Matrix

/-- Explicit `n × n` `{0, 1}`-matrix with shift entries `(j + 1, j)` on columns `j < t - 1` and
all-ones columns on `j ≥ t - 1`, realizing primitive index `t` whenever `1 ≤ t ≤ n`. -/
@[expose] def smallExponentMatrix (n t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if (j.1 < t - 1 ∧ i.1 = j.1 + 1) ∨ t - 1 ≤ j.1 then (1 : ℝ) else 0

/-- Definitional unfolding of `smallExponentMatrix`. -/
theorem smallExponentMatrix_def (n t : ℕ) :
    smallExponentMatrix n t =
      Matrix.of fun i j : Fin n ↦
        if (j.1 < t - 1 ∧ i.1 = j.1 + 1) ∨ t - 1 ≤ j.1 then (1 : ℝ) else 0 :=
  rfl

/-- Entry evaluation of `smallExponentMatrix`. -/
@[simp, grind =]
theorem smallExponentMatrix_apply (n t : ℕ) (i j : Fin n) :
    smallExponentMatrix n t i j =
      if (j.1 < t - 1 ∧ i.1 = j.1 + 1) ∨ t - 1 ≤ j.1 then (1 : ℝ) else 0 :=
  rfl

/-- Every entry of `smallExponentMatrix n t` is nonnegative. -/
theorem smallExponentMatrix_nonneg (n t : ℕ) (i j : Fin n) :
    0 ≤ smallExponentMatrix n t i j := by
  rw [smallExponentMatrix_apply]
  split_ifs <;> norm_num

private lemma smallExponentMatrix_pos_iff {n t : ℕ} {i j : Fin n} :
    0 < smallExponentMatrix n t i j ↔ (j.1 < t - 1 ∧ i.1 = j.1 + 1) ∨ t - 1 ≤ j.1 := by
  rw [smallExponentMatrix_apply]
  split_ifs with h
  · exact iff_of_true zero_lt_one h
  · exact iff_of_false (lt_irrefl 0) h

private lemma reachSet_zero_eq_singleton {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    A.reachSet 0 j = {j} := by
  ext u
  rw [mem_reachSet_iff, pow_zero, Matrix.one_apply, Finset.mem_singleton]
  by_cases h : u = j <;> simp [h]

private lemma mem_matrix_reachSet_succ_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (j u : Fin n) :
    u ∈ A.reachSet (k + 1) j ↔ ∃ v ∈ A.reachSet k j, 0 < A u v := by
  rw [mem_reachSet_iff, pow_succ', Matrix.mul_apply]
  have hnn : ∀ v ∈ (Finset.univ : Finset (Fin n)), 0 ≤ A u v * (A ^ k) v j := fun v _ ↦
    mul_nonneg (hA u v) (Matrix.pow_apply_nonneg hA k v j)
  rw [Finset.sum_pos_iff_of_nonneg hnn]
  constructor
  · rintro ⟨v, -, hv⟩
    exact ⟨v, (mem_reachSet_iff A k j v).mpr (pos_of_mul_pos_right hv (hA u v)),
      pos_of_mul_pos_left hv (Matrix.pow_apply_nonneg hA k v j)⟩
  · rintro ⟨v, hv, huv⟩
    exact ⟨v, Finset.mem_univ v, mul_pos huv ((mem_reachSet_iff A k j v).mp hv)⟩

private lemma reachSet_smallExponentMatrix_shift {n t : ℕ} (htn : t ≤ n) (j : Fin n) :
    ∀ {k : ℕ} (hk : j.1 + k ≤ t - 1),
      (smallExponentMatrix n t).reachSet k j = {⟨j.1 + k, by omega⟩}
  | 0, _ => by
    rw [reachSet_zero_eq_singleton]
    congr 1
  | k + 1, hk => by
    have hk' : j.1 + k ≤ t - 1 := by omega
    ext u
    rw [mem_matrix_reachSet_succ_iff (smallExponentMatrix_nonneg n t),
      reachSet_smallExponentMatrix_shift htn j hk', Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨v, hv, hpos⟩
      rw [Finset.mem_singleton] at hv
      subst hv
      rw [smallExponentMatrix_pos_iff] at hpos
      change (j.1 + k < t - 1 ∧ u.1 = j.1 + k + 1) ∨ t - 1 ≤ j.1 + k at hpos
      change u.1 = j.1 + (k + 1)
      omega
    · intro hu
      refine ⟨⟨j.1 + k, by omega⟩, Finset.mem_singleton_self _,
        smallExponentMatrix_pos_iff.mpr (Or.inl ?_)⟩
      change j.1 + k < t - 1 ∧ u.1 = j.1 + k + 1
      change u.1 = j.1 + (k + 1) at hu
      omega

private lemma reachSet_smallExponentMatrix_succ_eq_univ_of_mem {n t : ℕ} {j v : Fin n} {k : ℕ}
    (hv : v ∈ (smallExponentMatrix n t).reachSet k j) (hvt : t - 1 ≤ v.1) :
    (smallExponentMatrix n t).reachSet (k + 1) j = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun u ↦
    (mem_matrix_reachSet_succ_iff (smallExponentMatrix_nonneg n t) k j u).mpr
      ⟨v, hv, smallExponentMatrix_pos_iff.mpr (Or.inr hvt)⟩

private lemma reachSet_smallExponentMatrix_eq_univ_of_le {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    {j : Fin n} {m k : ℕ} (hm : (smallExponentMatrix n t).reachSet m j = Finset.univ)
    (hmk : m ≤ k) :
    (smallExponentMatrix n t).reachSet k j = Finset.univ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    let w : Fin n := ⟨t - 1, by omega⟩
    have hw : w ∈ (smallExponentMatrix n t).reachSet (m + d) j := by
      rw [ih]
      exact Finset.mem_univ w
    simpa [Nat.add_assoc] using reachSet_smallExponentMatrix_succ_eq_univ_of_mem hw le_rfl

private lemma reachSet_smallExponentMatrix_eq_univ {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (j : Fin n) :
    (smallExponentMatrix n t).reachSet t j = Finset.univ := by
  by_cases hj : j.1 ≤ t - 1
  · let d : ℕ := t - 1 - j.1
    have hd_shift : (smallExponentMatrix n t).reachSet d j = {⟨j.1 + d, by omega⟩} :=
      reachSet_smallExponentMatrix_shift htn j (by omega)
    let v : Fin n := ⟨j.1 + d, by omega⟩
    have hv : v ∈ (smallExponentMatrix n t).reachSet d j := by
      rw [hd_shift]
      exact Finset.mem_singleton_self v
    have hsucc : (smallExponentMatrix n t).reachSet (d + 1) j = Finset.univ :=
      reachSet_smallExponentMatrix_succ_eq_univ_of_mem hv (by change t - 1 ≤ j.1 + d; omega)
    exact reachSet_smallExponentMatrix_eq_univ_of_le ht1 htn hsucc (by omega)
  · have hj0 : j ∈ (smallExponentMatrix n t).reachSet 0 j := by
      rw [reachSet_zero_eq_singleton]
      exact Finset.mem_singleton_self j
    have h1 : (smallExponentMatrix n t).reachSet 1 j = Finset.univ :=
      reachSet_smallExponentMatrix_succ_eq_univ_of_mem hj0 (by omega)
    exact reachSet_smallExponentMatrix_eq_univ_of_le ht1 htn h1 ht1

/-- Whenever `1 ≤ t` and `t ≤ n`, the `n × n` matrix `smallExponentMatrix n t` is entrywise
nonnegative and primitive. -/
theorem isPrimitive_smallExponentMatrix {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    (smallExponentMatrix n t).IsPrimitive := by
  refine ⟨smallExponentMatrix_nonneg n t, t, by omega, fun i j ↦ ?_⟩
  rw [← mem_reachSet_iff, reachSet_smallExponentMatrix_eq_univ ht1 htn j]
  exact Finset.mem_univ i

/-- Whenever `1 ≤ t` and `t ≤ n`, the primitive index of `smallExponentMatrix n t` is equal
to `t`. -/
theorem primitiveIndex_smallExponentMatrix {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    (smallExponentMatrix n t).primitiveIndex = t := by
  have hprim : (smallExponentMatrix n t).IsPrimitive := isPrimitive_smallExponentMatrix ht1 htn
  apply le_antisymm
  · refine primitiveIndex_le (by omega) fun i j ↦ ?_
    rw [← mem_reachSet_iff, reachSet_smallExponentMatrix_eq_univ ht1 htn j]
    exact Finset.mem_univ i
  · by_contra hlt
    let k : ℕ := (smallExponentMatrix n t).primitiveIndex
    have hk_pos : 0 < k := hprim.primitiveIndex_pos
    have hk_le : k ≤ t - 1 := by dsimp [k] at *; omega
    let z : Fin n := ⟨0, by omega⟩
    have hz_le : z.1 + k ≤ t - 1 := by change 0 + k ≤ t - 1; omega
    have hz_mem : z ∈ (smallExponentMatrix n t).reachSet k z :=
      (mem_reachSet_iff (smallExponentMatrix n t) k z z).mpr (hprim.pow_primitiveIndex_pos z z)
    rw [reachSet_smallExponentMatrix_shift htn z hz_le, Finset.mem_singleton, Fin.ext_iff] at hz_mem
    change 0 = 0 + k at hz_mem
    omega

/-- For every `n, t : ℕ` with `1 ≤ t` and `t ≤ n`, there exists a primitive `n × n` real matrix
whose primitive index equals `t`. -/
theorem exists_isPrimitive_primitiveIndex_eq {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveIndex = t :=
  ⟨smallExponentMatrix n t, isPrimitive_smallExponentMatrix ht1 htn,
    primitiveIndex_smallExponentMatrix ht1 htn⟩

end Papers.arxiv_1404_1567
