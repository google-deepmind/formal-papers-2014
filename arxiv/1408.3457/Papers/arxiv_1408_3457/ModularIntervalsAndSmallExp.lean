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

public import PaperLib.LinearAlgebra.NonnegativeTensor.OrderLifting

import Mathlib.Tactic.Ring

/-!
# Exponent Sets, Modular Intervals, and Small-Exponent Primitive Matrices

Foundations for the exponent-set characterization of nonnegative primitive hypermatrices in
`arXiv:1408.3457v1`, proved under standard Lean axioms:

1. Exponent sets `exponentSet m n` (`E(m, n)`) and `matrixExponentSet n` (`E_n`), and the
   order-`2` identification `E(2, n) = E_n`.
2. Canonical `1`-based modular residue indexing `resIdx n a : Fin n` (representing `|a|_n` in
   `{1, ..., n}` with `0 ≡ n`) and the columnwise maximum degree formula
   `primitiveDegree_eq_sup_resIdx`.
3. Cyclic intervals `cyclicInterval n start len` on `Fin n`, cardinality and full-coverage
   formulas, interval uniqueness, the two-arc containment lemma, and cyclic `+1 (mod n)` shifts.
4. Explicit `n × n` primitive matrices `smallExpMatrix n t` with `primitiveIndex = t` for
   `1 ≤ t ≤ n`, yielding `{1, ..., n} ⊆ exponentSet m n` for `2 ≤ m`.

## Main declarations

* `Papers.arxiv_1408_3457.exponentSet`, `Papers.arxiv_1408_3457.matrixExponentSet`,
  `Papers.arxiv_1408_3457.exponentSet_two_eq_matrixExponentSet`
* `Papers.arxiv_1408_3457.resIdx`, `Papers.arxiv_1408_3457.primitiveDegree_eq_sup_resIdx`
* `Papers.arxiv_1408_3457.cyclicInterval`,
  `Papers.arxiv_1408_3457.cyclicInterval_eq_cyclicInterval_iff`,
  `Papers.arxiv_1408_3457.cyclicInterval_arc_subset_of_mem`,
  `Papers.arxiv_1408_3457.image_shiftSucc_cyclicInterval`
* `Papers.arxiv_1408_3457.smallExpMatrix`,
  `Papers.arxiv_1408_3457.primitiveIndex_smallExpMatrix`,
  `Papers.arxiv_1408_3457.smallExpMatrix_mem_matrixExponentSet`,
  `Papers.arxiv_1408_3457.mem_exponentSet_of_le_dim`

## Source correspondence

* `arXiv:1408.3457v1`:
  * Section 1 (`E(m, n)`, `E_n`, `E(2, n) = E_n`) -> `exponentSet`, `matrixExponentSet`,
    `exponentSet_two_eq_matrixExponentSet`.
  * Section 2 (`\label{rem211}`, `|a|_n`) -> `resIdx`,
    `primitiveDegree_eq_sup_resIdx`, `cyclicInterval`, `cyclicInterval_arc_subset_of_mem`,
    `image_shiftSucc_cyclicInterval`.
  * Section 3, Case 1 of `\label{thm34}` (`A_t` for `1 ≤ t ≤ n`) -> `smallExpMatrix`,
    `isPrimitive_smallExpMatrix`, `primitiveIndex_smallExpMatrix`,
    `smallExpMatrix_mem_matrixExponentSet`, `mem_exponentSet_of_le_dim`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_1408_3457

/-! ### Section 1: Exponent sets `E(m, n)` and `E_n` -/

/-- The exponent set `E(m, n)` of primitive degrees of order-`m` dimension-`n` real
hypermatrices. -/
def exponentSet (m n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveDegree = k}

/-- Definitional expansion of `exponentSet`. -/
theorem exponentSet_def (m n : ℕ) :
    exponentSet m n =
      {k : ℕ | ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveDegree = k} := by
  rfl

@[simp, grind =]
theorem mem_exponentSet {m n k : ℕ} :
    k ∈ exponentSet m n ↔
      ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveDegree = k := by
  rw [exponentSet_def, Set.mem_ofPred_eq]

/-- The exponent set `E_n` of primitive indices of `n × n` real matrices. -/
def matrixExponentSet (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℝ, M.IsPrimitive ∧ M.primitiveIndex = k}

/-- Definitional expansion of `matrixExponentSet`. -/
theorem matrixExponentSet_def (n : ℕ) :
    matrixExponentSet n =
      {k : ℕ | ∃ M : Matrix (Fin n) (Fin n) ℝ, M.IsPrimitive ∧ M.primitiveIndex = k} := by
  rfl

@[simp, grind =]
theorem mem_matrixExponentSet {n k : ℕ} :
    k ∈ matrixExponentSet n ↔
      ∃ M : Matrix (Fin n) (Fin n) ℝ, M.IsPrimitive ∧ M.primitiveIndex = k := by
  rw [matrixExponentSet_def, Set.mem_ofPred_eq]

/-- Order-`2` hypermatrix primitive degrees coincide with matrix primitive indices:
`E(2, n) = E_n`. -/
theorem exponentSet_two_eq_matrixExponentSet (n : ℕ) :
    exponentSet 2 n = matrixExponentSet n := by
  ext k
  rw [mem_exponentSet, mem_matrixExponentSet]
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [← Hypermatrix.ofMatrix_majorizationMatrix A] at hA ⊢
    have hM : A.majorizationMatrix.IsPrimitive :=
      (Hypermatrix.ofMatrix_isPrimitive_iff A.majorizationMatrix).mp hA
    exact ⟨A.majorizationMatrix, hM,
      (Hypermatrix.ofMatrix_primitiveDegree hM.nonneg).symm⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨Hypermatrix.ofMatrix M, (Hypermatrix.ofMatrix_isPrimitive_iff M).mpr hM,
      Hypermatrix.ofMatrix_primitiveDegree hM.nonneg⟩

/-! ### Section 2: Modular residue indexing `|a|_n` and cyclic intervals on `Fin n` -/

/-- Canonical `0`-based index on `Fin n` representing the `1`-based residue `|a|_n ∈ {1, ..., n}`
(sending `1` to `0`, ..., `n - 1` to `n - 2`, and `0 ≡ n` to `n - 1`). -/
def resIdx (n : ℕ) [NeZero n] (a : ℤ) : Fin n :=
  ⟨((a - 1) % (n : ℤ)).toNat, by
    have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have h1 := Int.emod_nonneg (a - 1) hn.ne'
    have h2 := Int.emod_lt_of_pos (a - 1) hn
    omega⟩

/-- Definitional expansion of `resIdx`. -/
theorem resIdx_def (n : ℕ) [NeZero n] (a : ℤ) :
    resIdx n a = ⟨((a - 1) % (n : ℤ)).toNat, by
      have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have h1 := Int.emod_nonneg (a - 1) hn.ne'
      have h2 := Int.emod_lt_of_pos (a - 1) hn
      omega⟩ := by
  rfl

@[simp, grind =]
theorem val_resIdx (n : ℕ) [NeZero n] (a : ℤ) :
    (resIdx n a).val = ((a - 1) % (n : ℤ)).toNat := by
  rfl

/-- For `1 ≤ a ≤ n`, `(resIdx n a).val = (a - 1).toNat`. -/
theorem val_resIdx_of_mem_Icc {n : ℕ} [NeZero n] {a : ℤ} (ha₁ : 1 ≤ a) (han : a ≤ n) :
    (resIdx n a).val = (a - 1).toNat := by
  rw [val_resIdx, Int.emod_eq_of_lt (by omega) (by omega)]

/-- `resIdx n a = resIdx n b` if and only if `a ≡ b [ZMOD n]`. -/
theorem resIdx_eq_iff_modEq {n : ℕ} [NeZero n] (a b : ℤ) :
    resIdx n a = resIdx n b ↔ a ≡ b [ZMOD (n : ℤ)] := by
  have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [Fin.ext_iff, val_resIdx, val_resIdx]
  have ha := Int.emod_nonneg (a - 1) hn.ne'
  have hb := Int.emod_nonneg (b - 1) hn.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by
    have hmod : (a - 1) % (n : ℤ) = (b - 1) % (n : ℤ) := h.sub_right 1
    rw [hmod]⟩
  have hsub : a - 1 ≡ b - 1 [ZMOD (n : ℤ)] :=
    (by omega : (a - 1) % (n : ℤ) = (b - 1) % (n : ℤ))
  simpa using hsub.add_right 1

/-- Congruence in the integer argument is preserved by `resIdx n`. -/
theorem resIdx_congr {n : ℕ} [NeZero n] {a b : ℤ} (h : a ≡ b [ZMOD (n : ℤ)]) :
    resIdx n a = resIdx n b :=
  (resIdx_eq_iff_modEq a b).mpr h

@[simp]
theorem resIdx_add_natCast (n : ℕ) [NeZero n] (a : ℤ) :
    resIdx n (a + n) = resIdx n a :=
  resIdx_congr (by simp [Int.ModEq])

@[simp]
theorem resIdx_sub_natCast (n : ℕ) [NeZero n] (a : ℤ) :
    resIdx n (a - n) = resIdx n a :=
  resIdx_congr (by simp [Int.ModEq])

/-- Convention `0 ≡ n (mod n)`: `resIdx n 0 = resIdx n n`. -/
theorem resIdx_zero_eq_resIdx_natCast (n : ℕ) [NeZero n] :
    resIdx n 0 = resIdx n (n : ℤ) := by
  simpa using (resIdx_add_natCast n 0).symm

/-- `resIdx n 0` sits at the last coordinate `n - 1` of `Fin n`. -/
theorem val_resIdx_zero (n : ℕ) [NeZero n] : (resIdx n 0).val = n - 1 := by
  have hn : 1 ≤ n := NeZero.pos n
  rw [resIdx_zero_eq_resIdx_natCast, val_resIdx_of_mem_Icc (by omega) le_rfl]
  omega

/-- For `2 ≤ n`, `resIdx n (n - 1)` sits at coordinate `n - 2` of `Fin n`. -/
theorem val_resIdx_pred_natCast {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (resIdx n ((n : ℤ) - 1)).val = n - 2 := by
  rw [val_resIdx_of_mem_Icc (by omega) (by omega)]
  omega

/-- `resIdx n 1` sits at coordinate `0` of `Fin n`. -/
theorem val_resIdx_one (n : ℕ) [NeZero n] : (resIdx n 1).val = 0 := by
  simp

/-- `resIdx n : ℤ → Fin n` is surjective. -/
theorem resIdx_surjective (n : ℕ) [NeZero n] : Function.Surjective (resIdx n) := fun u ↦
  ⟨(u.val : ℤ) + 1, Fin.ext (by rw [val_resIdx_of_mem_Icc (by omega) (by omega)]; omega)⟩

/-- The image of `Finset.range n` under `j ↦ resIdx n (j : ℤ)` is all of `Fin n`. -/
theorem image_range_resIdx (n : ℕ) [NeZero n] :
    (Finset.range n).image (fun j : ℕ ↦ resIdx n (j : ℤ)) = Finset.univ := by
  ext u
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
  by_cases hu : u.val + 1 = n
  · exact ⟨0, NeZero.pos n, Fin.ext (by rw [Nat.cast_zero, val_resIdx_zero]; omega)⟩
  · exact ⟨u.val + 1, by omega,
      Fin.ext (by rw [val_resIdx_of_mem_Icc (by omega) (by omega)]; omega)⟩

/-- Columnwise maximum over modular indices: for `2 ≤ m` and `NeZero n`, the primitive degree
of a primitive hypermatrix `A` equals the supremum of `A.indexPrimitiveDegree (resIdx n j)`
over `0 ≤ j < n`. -/
theorem primitiveDegree_eq_sup_resIdx {m n : ℕ} [NeZero n] (hm : 2 ≤ m)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) :
    A.primitiveDegree =
      (Finset.range n).sup fun j : ℕ ↦ A.indexPrimitiveDegree (resIdx n (j : ℤ)) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [Hypermatrix.primitiveDegree_eq_sup_indexPrimitiveDegree hm hA,
    ← image_range_resIdx n, Finset.sup_image]
  rfl

/-- Cyclic interval `{start, start + 1, ..., start + len - 1} (mod n)` in `Fin n`. -/
def cyclicInterval (n : ℕ) [NeZero n] (start : ℤ) (len : ℕ) : Finset (Fin n) :=
  (Finset.range len).image fun i : ℕ ↦ resIdx n (start + (i : ℤ))

/-- Definitional expansion of `cyclicInterval`. -/
theorem cyclicInterval_def (n : ℕ) [NeZero n] (start : ℤ) (len : ℕ) :
    cyclicInterval n start len =
      (Finset.range len).image fun i : ℕ ↦ resIdx n (start + (i : ℤ)) := by
  rfl

@[simp, grind =]
theorem mem_cyclicInterval {n : ℕ} [NeZero n] {start : ℤ} {len : ℕ} {u : Fin n} :
    u ∈ cyclicInterval n start len ↔ ∃ i < len, resIdx n (start + (i : ℤ)) = u := by
  rw [cyclicInterval_def, Finset.mem_image]
  simp only [Finset.mem_range]

/-- Congruence in the start parameter preserves `cyclicInterval`. -/
theorem cyclicInterval_congr {n : ℕ} [NeZero n] {s₁ s₂ : ℤ} (h : s₁ ≡ s₂ [ZMOD (n : ℤ)])
    (len : ℕ) : cyclicInterval n s₁ len = cyclicInterval n s₂ len := by
  simp only [cyclicInterval_def]
  exact Finset.image_congr fun i _ ↦ resIdx_congr (h.add_right _)

/-- When `len ≤ n`, `resIdx n x ∈ cyclicInterval n start len` iff the modular offset
`((x - start) % n).toNat` is strictly less than `len`. -/
theorem mem_cyclicInterval_resIdx_iff {n : ℕ} [NeZero n] {start x : ℤ} {len : ℕ}
    (hlen : len ≤ n) :
    resIdx n x ∈ cyclicInterval n start len ↔ ((x - start) % (n : ℤ)).toNat < len := by
  have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmod_nn := Int.emod_nonneg (x - start) hn.ne'
  have hmod_lt := Int.emod_lt_of_pos (x - start) hn
  rw [mem_cyclicInterval]
  constructor
  · rintro ⟨i, hi, heq⟩
    rw [resIdx_eq_iff_modEq] at heq
    have h1 : (i : ℤ) ≡ x - start [ZMOD (n : ℤ)] := by
      simpa [add_sub_cancel_left] using heq.sub_right start
    have h2 : (i : ℤ) % (n : ℤ) = (x - start) % (n : ℤ) := h1
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
    omega
  · refine fun hlt ↦ ⟨((x - start) % (n : ℤ)).toNat, hlt, resIdx_congr ?_⟩
    rw [Int.toNat_of_nonneg hmod_nn]
    simpa [add_sub_cancel] using (Int.mod_modEq (x - start) n).add_left start

/-- A cyclic interval of length `len ≤ n` has exact cardinality `len`. -/
theorem card_cyclicInterval_of_le {n : ℕ} [NeZero n] (start : ℤ) {len : ℕ} (hlen : len ≤ n) :
    (cyclicInterval n start len).card = len := by
  rw [cyclicInterval_def, Finset.card_image_of_injOn]
  · exact Finset.card_range len
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have h1 : (i : ℤ) ≡ (j : ℤ) [ZMOD (n : ℤ)] := by
    simpa [add_sub_cancel_left] using ((resIdx_eq_iff_modEq _ _).mp heq).sub_left start
  have h2 : (i : ℤ) % (n : ℤ) = (j : ℤ) % (n : ℤ) := h1
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h2
  omega

/-- A cyclic interval of length `n ≤ len` covers all of `Fin n`. -/
theorem cyclicInterval_eq_univ_of_le {n : ℕ} [NeZero n] (start : ℤ) {len : ℕ} (hlen : n ≤ len) :
    cyclicInterval n start len = Finset.univ := by
  ext u
  simp only [mem_cyclicInterval, Finset.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := resIdx_surjective n u
  have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmod_nn := Int.emod_nonneg (x - start) hn.ne'
  have hmod_lt := Int.emod_lt_of_pos (x - start) hn
  refine ⟨((x - start) % (n : ℤ)).toNat, by omega, resIdx_congr ?_⟩
  rw [Int.toNat_of_nonneg hmod_nn]
  simpa [add_sub_cancel] using (Int.mod_modEq (x - start) n).add_left start

/-- Extension formula for increasing the length of a cyclic interval by `1`. -/
theorem cyclicInterval_succ_eq_insert (n : ℕ) [NeZero n] (start : ℤ) (len : ℕ) :
    cyclicInterval n start (len + 1) =
      insert (resIdx n (start + (len : ℤ))) (cyclicInterval n start len) := by
  rw [cyclicInterval_def, Finset.range_add_one, Finset.image_insert, ← cyclicInterval_def]

/-- Cyclic interval of length `2` starting at `start`. -/
theorem cyclicInterval_two (n : ℕ) [NeZero n] (start : ℤ) :
    cyclicInterval n start 2 = {resIdx n start, resIdx n (start + 1)} := by
  ext u
  rw [mem_cyclicInterval, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [left; right] <;> simp
  · rintro (rfl | rfl)
    exacts [⟨0, by omega, by simp⟩, ⟨1, by omega, by simp⟩]

/-- Cyclic interval uniqueness: for `1 ≤ len < n`, two cyclic intervals of length `len` agree
if and only if their starting indices are congruent modulo `n`. -/
theorem cyclicInterval_eq_cyclicInterval_iff {n : ℕ} [NeZero n] {s₁ s₂ : ℤ} {len : ℕ}
    (h1 : 1 ≤ len) (h2 : len < n) :
    cyclicInterval n s₁ len = cyclicInterval n s₂ len ↔ s₁ ≡ s₂ [ZMOD (n : ℤ)] := by
  refine ⟨fun heq ↦ ?_, fun hmod ↦ cyclicInterval_congr hmod len⟩
  have h0 : resIdx n s₁ ∈ cyclicInterval n s₂ len :=
    heq ▸ mem_cyclicInterval.mpr ⟨0, h1, by simp⟩
  rcases mem_cyclicInterval.mp h0 with ⟨i, hi, his₁⟩
  by_cases hi0 : i = 0
  · subst hi0
    rw [Nat.cast_zero, add_zero, resIdx_eq_iff_modEq] at his₁
    exact his₁.symm
  · have hpred : resIdx n (s₁ - 1) ∈ cyclicInterval n s₂ len := by
      refine mem_cyclicInterval.mpr ⟨i - 1, by omega, resIdx_congr ?_⟩
      have hsub := ((resIdx_eq_iff_modEq _ _).mp his₁).sub_right 1
      rwa [show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega, ← add_sub_assoc]
    rw [← heq, mem_cyclicInterval_resIdx_iff h2.le] at hpred
    have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hmod : ((s₁ - 1) - s₁) % (n : ℤ) = (n : ℤ) - 1 := by
      rw [show (s₁ - 1) - s₁ = ((n : ℤ) - 1) + (n : ℤ) * (-1) by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod] at hpred
    omega

/-- Two-arc lemma on `Fin n`: if `len ≤ n` and both `resIdx n a` and `resIdx n b` lie in
`cyclicInterval n start len`, then either the forward arc from `a` to `b` or the forward arc
from `b` to `a` is contained in `cyclicInterval n start len`. -/
theorem cyclicInterval_arc_subset_of_mem {n : ℕ} [NeZero n] {start a b : ℤ} {len : ℕ}
    (hlen : len ≤ n) (ha : resIdx n a ∈ cyclicInterval n start len)
    (hb : resIdx n b ∈ cyclicInterval n start len) :
    cyclicInterval n a (((b - a) % (n : ℤ)).toNat + 1) ⊆ cyclicInterval n start len ∨
      cyclicInterval n b (((a - b) % (n : ℤ)).toNat + 1) ⊆ cyclicInterval n start len := by
  have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [mem_cyclicInterval_resIdx_iff hlen] at ha hb
  set da : ℕ := ((a - start) % (n : ℤ)).toNat
  set db : ℕ := ((b - start) % (n : ℤ)).toNat
  have ha_mod : a ≡ start + (da : ℤ) [ZMOD (n : ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
    simpa [add_sub_cancel] using (Int.mod_modEq (a - start) n).symm.add_left start
  have hb_mod : b ≡ start + (db : ℤ) [ZMOD (n : ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
    simpa [add_sub_cancel] using (Int.mod_modEq (b - start) n).symm.add_left start
  have sub_arc : ∀ {x y : ℤ} {dx dy : ℕ}, dy < len → dx ≤ dy →
      x ≡ start + (dx : ℤ) [ZMOD (n : ℤ)] → y ≡ start + (dy : ℤ) [ZMOD (n : ℤ)] →
      cyclicInterval n x (((y - x) % (n : ℤ)).toNat + 1) ⊆ cyclicInterval n start len := by
    intro x y dx dy hdy hle hx hy u hu
    rcases mem_cyclicInterval.mp hu with ⟨i, hi, rfl⟩
    have hyx_mod : y - x ≡ ((dy - dx : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
      have hsub := hy.sub hx
      rwa [show start + (dy : ℤ) - (start + (dx : ℤ)) = (dy : ℤ) - (dx : ℤ) by ring,
        ← show ((dy - dx : ℕ) : ℤ) = (dy : ℤ) - (dx : ℤ) by omega] at hsub
    have hyx_eq : (y - x) % (n : ℤ) = ((dy - dx : ℕ) : ℤ) := by
      have h1 : (y - x) % (n : ℤ) = ((dy - dx : ℕ) : ℤ) % (n : ℤ) := hyx_mod
      rwa [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)] at h1
    have hto : ((y - x) % (n : ℤ)).toNat = dy - dx := by rw [hyx_eq, Int.toNat_natCast]
    refine mem_cyclicInterval.mpr ⟨dx + i, by omega, resIdx_congr ?_⟩
    have hadd := hx.symm.add_right (i : ℤ)
    rwa [add_assoc, ← Nat.cast_add] at hadd
  rcases le_total da db with hle | hle
  · exact Or.inl (sub_arc hb hle ha_mod hb_mod)
  · exact Or.inr (sub_arc ha hle hb_mod ha_mod)

private lemma shiftSucc_resIdx (n : ℕ) [NeZero n] (x : ℤ) :
    (⟨((resIdx n x).val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = resIdx n (x + 1) := by
  have hn : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1 : 0 ≤ (x - 1) % (n : ℤ) := Int.emod_nonneg _ hn.ne'
  have h2 : (x - 1) % (n : ℤ) < n := Int.emod_lt_of_pos _ hn
  set k : ℕ := ((x - 1) % (n : ℤ)).toNat
  have hmod_eq : x - 1 ≡ (k : ℤ) [ZMOD (n : ℤ)] := by
    rw [Int.toNat_of_nonneg h1]
    exact (Int.mod_modEq (x - 1) n).symm
  have hx_mod : x + 1 ≡ ((k + 2 : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
    have hadd := hmod_eq.add_right 2
    rw [← show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
      show x - 1 + 2 = x + 1 by ring] at hadd
    exact hadd
  rw [resIdx_congr hx_mod]
  apply Fin.ext
  rw [val_resIdx]
  dsimp only
  rw [val_resIdx]
  change (k + 1) % n = (((((k + 2 : ℕ) : ℤ) - 1) % (n : ℤ)).toNat)
  rw [show (((k + 2 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by omega]
  by_cases hlast : k + 1 = n
  · rw [hlast, Nat.mod_self, Int.emod_self, Int.toNat_zero]
  · have hlt : k + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- Shifting a cyclic interval forward by `+1 (mod n)` increments its starting index by `1`. -/
theorem image_shiftSucc_cyclicInterval (n : ℕ) [NeZero n] (start : ℤ) (len : ℕ) :
    (cyclicInterval n start len).image
        (fun v : Fin n ↦ ⟨(v.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) =
      cyclicInterval n (start + 1) len := by
  rw [cyclicInterval_def, Finset.image_image, cyclicInterval_def]
  exact Finset.image_congr fun i _ ↦ by
    dsimp only [Function.comp_apply]
    rw [shiftSucc_resIdx, add_right_comm]

/-! ### Section 3: Small-exponent primitive matrices `A_t` (`1 ≤ t ≤ n`) -/

/-- Explicit `n × n` nonnegative primitive matrix `A_t` of primitive index `t` for
`1 ≤ t ≤ n`: all-ones when `t ≤ 1`, and for `2 ≤ t`, row `0` is all `1`s, row `i` (`1 ≤ i < t`)
has `1` only at column `i - 1`, and row `i` (`t ≤ i`) has `1` only at column `t - 2`. -/
def smallExpMatrix (n t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if t ≤ 1 then 1 else if i.val = 0 then 1
    else if i.val < t then (if j.val + 1 = i.val then 1 else 0)
    else (if j.val + 2 = t then 1 else 0)

/-- Definitional expansion of `smallExpMatrix`. -/
theorem smallExpMatrix_def (n t : ℕ) :
    smallExpMatrix n t = Matrix.of fun i j : Fin n ↦
      if t ≤ 1 then 1 else if i.val = 0 then 1
      else if i.val < t then (if j.val + 1 = i.val then 1 else 0)
      else (if j.val + 2 = t then 1 else 0) := by
  rfl

@[simp, grind =]
theorem smallExpMatrix_apply (n t : ℕ) (i j : Fin n) :
    smallExpMatrix n t i j =
      if t ≤ 1 then 1 else if i.val = 0 then 1
      else if i.val < t then (if j.val + 1 = i.val then 1 else 0)
      else (if j.val + 2 = t then 1 else 0) := by
  rfl

/-- Every entry of `smallExpMatrix n t` is nonnegative. -/
theorem smallExpMatrix_nonneg (n t : ℕ) (i j : Fin n) : 0 ≤ smallExpMatrix n t i j := by
  rw [smallExpMatrix_apply]
  split_ifs <;> norm_num

private lemma smallExpMatrix_pow_unique_path {n t : ℕ} (ht2 : 2 ≤ t) (htn : t ≤ n) :
    ∀ k : ℕ, ∀ {a : ℕ} (ha : a < t), k ≤ a → ∀ (v : Fin n),
      (0 < ((smallExpMatrix n t ^ k) ⟨a, by omega⟩ v) ↔ v.val = a - k)
  | 0, a, ha, _, v => by
    rw [pow_zero, Matrix.one_apply, Nat.sub_zero]
    have heq : (⟨a, by omega⟩ : Fin n) = v ↔ v.val = a := by
      rw [Fin.ext_iff]
      simp [eq_comm]
    simp only [heq]
    split_ifs with h <;> simp [h]
  | k + 1, a, ha, hak, v => by
    have ih := smallExpMatrix_pow_unique_path ht2 htn k ha (by omega)
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun w _ ↦ mul_nonneg
      (Matrix.pow_apply_nonneg (smallExpMatrix_nonneg n t) k _ _) (smallExpMatrix_nonneg n t _ _))]
    constructor
    · rintro ⟨w, -, hw⟩
      have hpow_nn := Matrix.pow_apply_nonneg (smallExpMatrix_nonneg n t) k ⟨a, by omega⟩ w
      have hent_nn := smallExpMatrix_nonneg n t w v
      have h1 : 0 < (smallExpMatrix n t ^ k) ⟨a, by omega⟩ w := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) hpow_nn, zero_mul] at hw
        exact lt_irrefl 0 hw
      have h2 : 0 < smallExpMatrix n t w v := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) hent_nn, mul_zero] at hw
        exact lt_irrefl 0 hw
      have hw_val : w.val = a - k := (ih w).mp h1
      rw [smallExpMatrix_apply] at h2
      split_ifs at h2 <;> first | omega | exact absurd h2 (lt_irrefl 0)
    · intro hv
      refine ⟨⟨a - k, by omega⟩, Finset.mem_univ _, mul_pos ((ih _).mpr rfl) ?_⟩
      rw [smallExpMatrix_apply]
      simp [show ¬ t ≤ 1 by omega, show (⟨a - k, by omega⟩ : Fin n).val ≠ 0 by dsimp; omega,
        show (⟨a - k, by omega⟩ : Fin n).val < t by dsimp; omega,
        show v.val + 1 = (⟨a - k, by omega⟩ : Fin n).val by dsimp; omega]

private lemma smallExpMatrix_pow_zero_row_pos {n t : ℕ} (ht2 : 2 ≤ t) (hn0 : 0 < n) :
    ∀ s : ℕ, 0 < (smallExpMatrix n t ^ (s + 1)) ⟨0, hn0⟩ ⟨0, hn0⟩ ∧
      ∀ j : Fin n, 0 < (smallExpMatrix n t ^ (s + 1)) ⟨0, hn0⟩ j
  | 0 => by
    rw [Nat.zero_add, pow_one]
    refine ⟨?_, fun _ ↦ ?_⟩ <;> simp [smallExpMatrix_apply, show ¬ t ≤ 1 by omega]
  | s + 1 => by
    have ih := smallExpMatrix_pow_zero_row_pos ht2 hn0 s
    have hnonneg := smallExpMatrix_nonneg n t
    have hstep : ∀ j : Fin n, 0 < (smallExpMatrix n t ^ (s + 1 + 1)) ⟨0, hn0⟩ j := fun j ↦ by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnonneg _ _ _)
        (hnonneg _ _)) ⟨⟨0, hn0⟩, Finset.mem_univ _, mul_pos ih.1 (by
          simp [smallExpMatrix_apply, show ¬ t ≤ 1 by omega])⟩
    exact ⟨hstep ⟨0, hn0⟩, hstep⟩

private lemma smallExpMatrix_pow_pos {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) (i j : Fin n) :
    0 < (smallExpMatrix n t ^ t) i j := by
  by_cases htle : t ≤ 1
  · have ht_eq : t = 1 := by omega
    subst ht_eq
    rw [pow_one, smallExpMatrix_apply]
    simp only [le_rfl, ↓reduceIte]
    exact zero_lt_one
  · have ht2 : 2 ≤ t := by omega
    have hn0 : 0 < n := by omega
    have hnonneg := smallExpMatrix_nonneg n t
    by_cases hi0 : i.val = 0
    · have h0 := (smallExpMatrix_pow_zero_row_pos ht2 hn0 (t - 1)).2 j
      rw [show t - 1 + 1 = t by omega] at h0
      rwa [show i = ⟨0, hn0⟩ from Fin.ext hi0]
    · by_cases hit : i.val < t
      · have h1 :=
          (smallExpMatrix_pow_unique_path ht2 htn i.val hit le_rfl ⟨0, hn0⟩).mpr (by simp)
        have h2 := (smallExpMatrix_pow_zero_row_pos ht2 hn0 (t - i.val - 1)).2 j
        rw [show t - i.val - 1 + 1 = t - i.val by omega] at h2
        have hmul : 0 < (smallExpMatrix n t ^ (i.val + (t - i.val))) i j := by
          rw [pow_add, Matrix.mul_apply]
          exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnonneg _ _ _)
            (Matrix.pow_apply_nonneg hnonneg _ _ _)) ⟨⟨0, hn0⟩, Finset.mem_univ _, mul_pos h1 h2⟩
        rwa [show i.val + (t - i.val) = t by omega] at hmul
      · have h1 : 0 < smallExpMatrix n t i ⟨t - 2, by omega⟩ := by
          rw [smallExpMatrix_apply]
          simp [htle, hi0, hit, show t - 2 + 2 = t by omega]
        have h2 :=
          (smallExpMatrix_pow_unique_path ht2 htn (t - 2) (by omega) le_rfl ⟨0, hn0⟩).mpr (by simp)
        have h3 : 0 < smallExpMatrix n t ⟨0, hn0⟩ j := by
          rw [smallExpMatrix_apply]
          simp [htle]
        have h12 : 0 < (smallExpMatrix n t ^ (1 + (t - 2))) i ⟨0, hn0⟩ := by
          rw [pow_add, pow_one, Matrix.mul_apply]
          exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (hnonneg _ _)
            (Matrix.pow_apply_nonneg hnonneg _ _ _))
            ⟨⟨t - 2, by omega⟩, Finset.mem_univ _, mul_pos h1 h2⟩
        have hmul : 0 < (smallExpMatrix n t ^ ((1 + (t - 2)) + 1)) i j := by
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnonneg _ _ _)
            (hnonneg _ _)) ⟨⟨0, hn0⟩, Finset.mem_univ _, mul_pos h12 h3⟩
        rwa [show (1 + (t - 2)) + 1 = t by omega] at hmul

/-- For `t ≤ n`, `smallExpMatrix n t` is primitive. -/
theorem isPrimitive_smallExpMatrix {n t : ℕ} (htn : t ≤ n) :
    (smallExpMatrix n t).IsPrimitive := by
  by_cases ht1 : t ≤ 1
  · refine ⟨smallExpMatrix_nonneg n t, 1, Nat.one_pos, fun i j ↦ ?_⟩
    rw [pow_one, smallExpMatrix_apply]
    simp only [ht1, ↓reduceIte]
    exact zero_lt_one
  · exact ⟨smallExpMatrix_nonneg n t, t, by omega, smallExpMatrix_pow_pos (by omega) htn⟩

/-- For `1 ≤ t ≤ n`, `(smallExpMatrix n t).primitiveIndex = t`. -/
theorem primitiveIndex_smallExpMatrix {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    (smallExpMatrix n t).primitiveIndex = t := by
  rw [Matrix.primitiveIndex_eq_iff (isPrimitive_smallExpMatrix htn) ht1]
  refine ⟨smallExpMatrix_pow_pos ht1 htn, fun l hl0 hlt ↦
    ⟨⟨t - 1, by omega⟩, ⟨t - 1, by omega⟩, ?_⟩⟩
  have hnn :=
    Matrix.pow_apply_nonneg (smallExpMatrix_nonneg n t) l ⟨t - 1, by omega⟩ ⟨t - 1, by omega⟩
  have hnot : ¬ 0 < (smallExpMatrix n t ^ l) ⟨t - 1, by omega⟩ ⟨t - 1, by omega⟩ := by
    rw [smallExpMatrix_pow_unique_path (by omega) htn l (by omega) (by omega)]
    dsimp only
    omega
  exact le_antisymm (not_lt.mp hnot) hnn

/-- Every `t` with `1 ≤ t ≤ n` belongs to the matrix exponent set `matrixExponentSet n`. -/
theorem smallExpMatrix_mem_matrixExponentSet {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    t ∈ matrixExponentSet n :=
  ⟨smallExpMatrix n t, isPrimitive_smallExpMatrix htn, primitiveIndex_smallExpMatrix ht1 htn⟩

/-- For `2 ≤ m` and `1 ≤ t ≤ n`, `t ∈ exponentSet m n` via the majorization-supported lift of
`smallExpMatrix n t`. -/
theorem mem_exponentSet_of_le_dim {m n t : ℕ} (hm : 2 ≤ m) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    t ∈ exponentSet m n := by
  let B : Hypermatrix m (Fin n) ℝ := Hypermatrix.ofMajorizationMatrix m (smallExpMatrix n t)
  have hB_nn : B.IsNonneg :=
    (Hypermatrix.isNonneg_ofMajorizationMatrix_iff hm _).mpr (smallExpMatrix_nonneg n t)
  have hB_maj : B.IsMajorizationSupported :=
    Hypermatrix.isMajorizationSupported_ofMajorizationMatrix m (smallExpMatrix n t)
  have hM : B.majorizationMatrix.IsPrimitive := by
    rw [show B.majorizationMatrix = smallExpMatrix n t from
      Hypermatrix.majorizationMatrix_ofMajorizationMatrix hm (smallExpMatrix n t)]
    exact isPrimitive_smallExpMatrix htn
  refine ⟨B, Hypermatrix.isPrimitive_of_isPrimitive_majorizationMatrix hm hB_nn hM, ?_⟩
  rw [hB_maj.primitiveDegree_eq_majorizationMatrix hm hB_nn,
    Hypermatrix.majorizationMatrix_ofMajorizationMatrix hm (smallExpMatrix n t),
    primitiveIndex_smallExpMatrix ht1 htn]

end Papers.arxiv_1408_3457
