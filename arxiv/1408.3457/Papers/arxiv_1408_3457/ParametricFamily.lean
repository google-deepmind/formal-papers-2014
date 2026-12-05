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

import Mathlib.Tactic.Ring

/-!
# Parametric Primitive Hypermatrix Family `𝔸_k` and Its Exact Degrees

Formalization of `arXiv:1408.3457v1` Section 3 and the non-majorization-supported property from
Section 4
(`arXiv:1408.3457`), proved under standard Lean axioms on `Hypermatrix`, `Matrix`,
`baseTensor`, `resIdx`, and `cyclicInterval`:

1. Construction and basic API of `familyTensor m n k` (`𝔸_k`), its majorization matrix
   `Matrix.wielandtMatrix n`, nonnegativity, primitivity, and failure of majorization support for
   `3 ≤ m`, `2 ≤ n`, `1 ≤ k ≤ n^2 - 3n + 2`.
2. Exact one-step reachability formulas `Hypermatrix.supportStep (familyTensor m n k) S` when
   `{r - q - 1, r} (mod n)` is or is not contained in `S`.
3. Agreement of reachability sets `Hypermatrix.reachSet (familyTensor m n k) t j =
   Hypermatrix.reachSet (baseTensor m n) t j` for `1 ≤ t ≤ k` at `j = n - 1` and `0 ≤ j ≤ n -
   2`, plus the column-shift
   identity for `familyTensor`.
4. Exact columnwise primitive degrees `γ_j(𝔸_k) = k + n - j` (`0 ≤ j ≤ n - 1`) and primitive
   degree `γ(𝔸_k) = k + n`.

## Main declarations

* `familyTensor`, `familyTensor_def`, `familyTensor_zero_order`, `familyTensor_zero_param`,
  `familyTensor_of_lt_two`, `familyTensor_two_order`, `familyTensor_cons`,
  `familyTensor_cons_of_decomp`, `familyTensor_cons_of_const`, `majorizationMatrix_familyTensor`,
  `isNonneg_familyTensor`, `isPrimitive_familyTensor`, `not_isMajorizationSupported_familyTensor`
* `supportStep_baseTensor_subset_familyTensor`, `supportStep_familyTensor_of_not_subset_of_decomp`,
  `supportStep_familyTensor_of_not_subset`, `supportStep_familyTensor_of_subset_of_decomp`,
  `supportStep_familyTensor_of_subset`
* `reachSet_familyTensor_pred_of_decomp`, `reachSet_familyTensor_pred`,
  `reachSet_familyTensor_small`, `reachSet_familyTensor_shift`,
  `reachSet_familyTensor_of_le_of_decomp`, `reachSet_familyTensor_of_le`
* `isIndexPrimitive_familyTensor`, `reachSet_familyTensor_pred_succ_eq_univ`,
  `indexPrimitiveDegree_familyTensor_pred`, `indexPrimitiveDegree_familyTensor`,
  `primitiveDegree_familyTensor`

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_1408_3457

/-! ### Section 1: Arithmetic, cyclic-interval, and support-step helpers -/

private lemma le_mul_pred_iff_quad_int {n k : ℕ} (hn : 2 ≤ n) :
    k ≤ (n - 1) * (n - 2) ↔ (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2 := by
  have hcast : (((n - 1) * (n - 2) : ℕ) : ℤ) = (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hn]; ring
  omega

private lemma three_le_and_le_mul_of_quad_int {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) :
    3 ≤ n ∧ k ≤ (n - 1) * (n - 2) := by
  have hk_mul : k ≤ (n - 1) * (n - 2) := (le_mul_pred_iff_quad_int hn).mpr hk_ub
  refine ⟨?_, hk_mul⟩
  by_contra hlt
  obtain rfl : n = 2 := by omega
  omega

private lemma qr_div_mod_of_eq {n k q r : ℕ} (hq_eq : k = (n - 1) * q + r)
    (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    (k - 1) / (n - 1) = q ∧ (k - 1) % (n - 1) + 1 = r := by
  have hr_lt : r - 1 < n - 1 := by omega
  have hk1 : k - 1 = (r - 1) + (n - 1) * q := by omega
  refine ⟨?_, ?_⟩
  · rw [hk1, mul_comm (n - 1) q, Nat.add_mul_div_right _ _ (by omega : 0 < n - 1),
      Nat.div_eq_of_lt hr_lt, zero_add]
  · rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]; omega

private lemma qr_decomp_canonical {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hk_ub : k ≤ (n - 1) * (n - 2)) :
    k = (n - 1) * ((k - 1) / (n - 1)) + ((k - 1) % (n - 1) + 1) ∧
      1 ≤ (k - 1) % (n - 1) + 1 ∧ (k - 1) % (n - 1) + 1 ≤ n - 1 ∧
      (k - 1) / (n - 1) ≤ n - 3 := by
  have hdiv := Nat.div_add_mod (k - 1) (n - 1)
  have hmod := Nat.mod_lt (k - 1) (by omega : 0 < n - 1)
  have hq := Nat.lt_of_mul_lt_mul_left (a := n - 1)
    (by omega : (n - 1) * ((k - 1) / (n - 1)) < (n - 1) * (n - 2))
  omega

private lemma q_le_sub_three_of_decomp {n k q r : ℕ} (hn : 3 ≤ n)
    (hk_ub : k ≤ (n - 1) * (n - 2)) (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r) :
    q ≤ n - 3 := by
  have hq := Nat.lt_of_mul_lt_mul_left (a := n - 1)
    (by omega : (n - 1) * q < (n - 1) * (n - 2))
  omega

private lemma resIdx_sub_sub_one_ne {n q r : ℕ} [NeZero n] (hn : 3 ≤ n) (hq : q ≤ n - 3) :
    resIdx n ((r : ℤ) - (q : ℤ) - 1) ≠ resIdx n (r : ℤ) := by
  intro heq
  rw [resIdx_eq_iff_modEq] at heq
  have hmod : (0 : ℤ) ≡ (q : ℤ) + 1 [ZMOD (n : ℤ)] := by
    have hsub := heq.sub_right ((r : ℤ) - (q : ℤ) - 1)
    rwa [sub_self, show (r : ℤ) - ((r : ℤ) - (q : ℤ) - 1) = (q : ℤ) + 1 by ring] at hsub
  have hrem : (0 : ℤ) % (n : ℤ) = ((q : ℤ) + 1) % (n : ℤ) := hmod
  rw [Int.zero_emod, Int.emod_eq_of_lt (by omega) (by omega)] at hrem
  omega

private lemma sdiff_cyclicInterval_subset_shift {n q r : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hq : q ≤ n - 3) :
    Finset.univ \ cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2) ⊆
      cyclicInterval n ((r : ℤ) + 1) (n - q) := by
  intro u hu
  rw [Finset.mem_sdiff] at hu
  obtain ⟨x, rfl⟩ := resIdx_surjective n u
  have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr (by omega)
  have hnot := hu.2
  rw [mem_cyclicInterval_resIdx_iff (by omega : q + 2 ≤ n)] at hnot
  set d : ℕ := ((x - ((r : ℤ) - (q : ℤ))) % (n : ℤ)).toNat
  have hd_nn := Int.emod_nonneg (x - ((r : ℤ) - (q : ℤ))) hn_pos.ne'
  have hd_lt := Int.emod_lt_of_pos (x - ((r : ℤ) - (q : ℤ))) hn_pos
  have hd_ge : q + 2 ≤ d := not_lt.mp hnot
  have hx_mod : x ≡ (r : ℤ) - (q : ℤ) + (d : ℤ) [ZMOD (n : ℤ)] := by
    rw [Int.toNat_of_nonneg hd_nn]
    simpa [add_sub_cancel] using
      (Int.mod_modEq (x - ((r : ℤ) - (q : ℤ))) n).symm.add_left ((r : ℤ) - (q : ℤ))
  refine mem_cyclicInterval.mpr ⟨d - (q + 1), by omega, resIdx_congr ?_⟩
  rw [show ((d - (q + 1) : ℕ) : ℤ) = (d : ℤ) - ((q : ℤ) + 1) by omega,
    show (r : ℤ) + 1 + ((d : ℤ) - ((q : ℤ) + 1)) = (r : ℤ) - (q : ℤ) + (d : ℤ) by ring]
  exact hx_mod.symm

private lemma mem_supportStep_succ_fin {d n : ℕ} (A : Hypermatrix (d + 1) (Fin n) ℝ)
    (S : Finset (Fin n)) (u : Fin n) :
    u ∈ Hypermatrix.supportStep A S ↔
      ∃ α : Fin d → Fin n, (∀ p : Fin d, α p ∈ S) ∧ 0 < A (Fin.cons u α) := by
  simpa using Hypermatrix.mem_supportStep_iff_cons (Nat.succ_pos d) A S u

private lemma isMajorizationSupported_cons_eq_zero {d : ℕ} {V R : Type*} [Zero R]
    {A : Hypermatrix (d + 1) V R} (hA : A.IsMajorizationSupported) (i : V) (α : Fin d → V)
    (hnot : ¬ ∀ s t : Fin d, α s = α t) : A (Fin.cons i α) = 0 := by
  by_contra hne
  apply hnot
  intro s t
  by_contra hst
  exact hne ((Hypermatrix.isMajorizationSupported_iff A).mp hA (Fin.cons i α)
    ⟨s.succ, t.succ, by simp, by simp, by simpa⟩)

/-! ### Section 2: Parametric family `𝔸_k` and one-step support operators -/

/-- Yuan–He–You parametric tensor family `𝔸_k` of order `m` and dimension `n`: coincides with
`baseTensor m n` in degenerate regimes (`m = 0`, `n < 2`, or `k = 0`) and on constant-tail
multi-indices, and for `m = d + 1`, `2 ≤ n`, `1 ≤ k` (`q := (k - 1) / (n - 1)`,
`r := (k - 1) % (n - 1) + 1`), assigns `1` to `(i, α)` when
`i ∉ cyclicInterval n (r - q) (q + 2)` and the image of `α` equals
`{resIdx n (r - q - 1), resIdx n r}`, and `0` otherwise. -/
noncomputable def familyTensor : (m n k : ℕ) → Hypermatrix m (Fin n) ℝ
  | 0, n, _ => baseTensor 0 n
  | d + 1, n, k => by
    classical
    exact if hn : 2 ≤ n then
      if 1 ≤ k then
        have : NeZero n := ⟨by omega⟩
        let q : ℕ := (k - 1) / (n - 1)
        let r : ℕ := (k - 1) % (n - 1) + 1
        fun idx ↦
          if ∀ s t : Fin d, Fin.tail idx s = Fin.tail idx t then
            baseTensor (d + 1) n idx
          else if idx 0 ∉ cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2) ∧
              (Finset.univ : Finset (Fin d)).image (Fin.tail idx) =
                {resIdx n ((r : ℤ) - (q : ℤ) - 1), resIdx n (r : ℤ)} then
            1
          else 0
      else baseTensor (d + 1) n
    else baseTensor (d + 1) n

/-- Definitional expansion of `familyTensor`. -/
theorem familyTensor_def (m n k : ℕ) :
    familyTensor m n k = match m with
      | 0 => baseTensor 0 n
      | d + 1 => by
        classical
        exact if hn : 2 ≤ n then
          if 1 ≤ k then
            have : NeZero n := ⟨by omega⟩
            let q : ℕ := (k - 1) / (n - 1)
            let r : ℕ := (k - 1) % (n - 1) + 1
            fun idx ↦
              if ∀ s t : Fin d, Fin.tail idx s = Fin.tail idx t then
                baseTensor (d + 1) n idx
              else if idx 0 ∉ cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2) ∧
                  (Finset.univ : Finset (Fin d)).image (Fin.tail idx) =
                    {resIdx n ((r : ℤ) - (q : ℤ) - 1), resIdx n (r : ℤ)} then
                1
              else 0
          else baseTensor (d + 1) n
        else baseTensor (d + 1) n := by
  cases m <;> rfl

/-- At order `0`, `familyTensor 0 n k` coincides with `baseTensor 0 n`. -/
@[simp, grind =] theorem familyTensor_zero_order (n k : ℕ) :
    familyTensor 0 n k = baseTensor 0 n := by
  rw [familyTensor_def]

/-- At parameter `k = 0`, `familyTensor m n 0` coincides with `baseTensor m n`. -/
@[simp, grind =] theorem familyTensor_zero_param (m n : ℕ) :
    familyTensor m n 0 = baseTensor m n := by
  cases m with
  | zero => rw [familyTensor_zero_order]
  | succ d =>
    rw [familyTensor_def]
    split_ifs with hn hk <;> first | omega | rfl

/-- When `n < 2`, `familyTensor m n k` coincides with `baseTensor m n`. -/
theorem familyTensor_of_lt_two {m n : ℕ} (hn : n < 2) (k : ℕ) :
    familyTensor m n k = baseTensor m n := by
  cases m with
  | zero => rw [familyTensor_zero_order]
  | succ d => rw [familyTensor_def]; simp [show ¬ 2 ≤ n by omega]

/-- At order `2`, every tail `α : Fin 1 → Fin n` is constant, so `familyTensor 2 n k` coincides
with `baseTensor 2 n` for all `n, k`. -/
@[simp, grind =] theorem familyTensor_two_order (n k : ℕ) :
    familyTensor 2 n k = baseTensor 2 n := by
  rw [familyTensor_def]
  dsimp only
  split_ifs
  · funext idx
    simp
  · rfl
  · rfl

/-- Entry formula for `familyTensor (d + 1) n k` at `Fin.cons i α` for `2 ≤ n` and `1 ≤ k`. -/
theorem familyTensor_cons {d n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k) (i : Fin n)
    (α : Fin d → Fin n) :
    familyTensor (d + 1) n k (Fin.cons i α) =
      if ∀ s t : Fin d, α s = α t then
        baseTensor (d + 1) n (Fin.cons i α)
      else if i ∉ cyclicInterval n
            ((((k - 1) % (n - 1) + 1 : ℕ) : ℤ) - (((k - 1) / (n - 1) : ℕ) : ℤ))
            ((k - 1) / (n - 1) + 2) ∧
          (Finset.univ : Finset (Fin d)).image α =
            {resIdx n ((((k - 1) % (n - 1) + 1 : ℕ) : ℤ) -
                (((k - 1) / (n - 1) : ℕ) : ℤ) - 1),
             resIdx n (((k - 1) % (n - 1) + 1 : ℕ) : ℤ)} then
        1
      else 0 := by
  rw [familyTensor_def]
  simp only [hn, ↓reduceDIte, hk, ↓reduceIte, Fin.tail_cons, Fin.cons_zero]

/-- Explicit `(q, r)`-decomposition entry formula for `familyTensor (d + 1) n k` at
`Fin.cons i α` when `k = (n - 1) * q + r` with `1 ≤ r ≤ n - 1`. -/
theorem familyTensor_cons_of_decomp {d n k q r : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) (i : Fin n)
    (α : Fin d → Fin n) :
    familyTensor (d + 1) n k (Fin.cons i α) =
      if ∀ s t : Fin d, α s = α t then
        baseTensor (d + 1) n (Fin.cons i α)
      else if i ∉ cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2) ∧
          (Finset.univ : Finset (Fin d)).image α =
            {resIdx n ((r : ℤ) - (q : ℤ) - 1), resIdx n (r : ℤ)} then
        1
      else 0 := by
  obtain ⟨hq, hr⟩ := qr_div_mod_of_eq hq_eq hr1 hr2
  rw [familyTensor_cons hn hk, hq, hr]

/-- On any multi-index with constant tail, `familyTensor (d + 1) n k` agrees with
`baseTensor (d + 1) n`. -/
theorem familyTensor_cons_of_const {d n k : ℕ} (i : Fin n) {α : Fin d → Fin n}
    (hα : ∀ s t : Fin d, α s = α t) :
    familyTensor (d + 1) n k (Fin.cons i α) = baseTensor (d + 1) n (Fin.cons i α) := by
  by_cases hn : 2 ≤ n
  · by_cases hk : 1 ≤ k
    · have : NeZero n := ⟨by omega⟩
      rw [familyTensor_cons hn hk]
      split_ifs
      rfl
    · rw [show k = 0 by omega, familyTensor_zero_param]
  · rw [familyTensor_of_lt_two (by omega)]

/-- For `2 ≤ m`, Pearson's majorization matrix of `familyTensor m n k` equals
`Matrix.wielandtMatrix n`. -/
theorem majorizationMatrix_familyTensor {m : ℕ} (hm : 2 ≤ m) (n k : ℕ) :
    (familyTensor m n k).majorizationMatrix = Matrix.wielandtMatrix n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [← majorizationMatrix_baseTensor (by omega : 2 ≤ d + 2)]
  ext i j
  rw [Hypermatrix.majorizationMatrix_succ_apply, Hypermatrix.majorizationMatrix_succ_apply]
  exact familyTensor_cons_of_const i fun _ _ ↦ rfl

/-- `familyTensor m n k` is entrywise nonnegative for all `m, n, k`. -/
theorem isNonneg_familyTensor (m n k : ℕ) : (familyTensor m n k).IsNonneg := by
  cases m with
  | zero => exact isNonneg_baseTensor 0 n
  | succ d =>
    by_cases hn : 2 ≤ n
    · by_cases hk : 1 ≤ k
      · have : NeZero n := ⟨by omega⟩
        intro idx
        rw [← Fin.cons_self_tail idx, familyTensor_cons hn hk]
        split_ifs
        · exact isNonneg_baseTensor (d + 1) n _
        · exact zero_le_one
        · exact le_rfl
      · rw [show k = 0 by omega, familyTensor_zero_param]; exact isNonneg_baseTensor (d + 1) n
    · rw [familyTensor_of_lt_two (by omega)]; exact isNonneg_baseTensor (d + 1) n

/-- For `2 ≤ m` and `2 ≤ n`, `familyTensor m n k` is primitive for every `k : ℕ`. -/
theorem isPrimitive_familyTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) :
    (familyTensor m n k).IsPrimitive := by
  refine Hypermatrix.isPrimitive_of_isPrimitive_majorizationMatrix hm
    (isNonneg_familyTensor m n k) ?_
  rw [majorizationMatrix_familyTensor hm]
  exact Matrix.isPrimitive_wielandtMatrix hn

/-- For `2 ≤ m`, `Hypermatrix.supportStep (baseTensor m n) S` is contained in
`Hypermatrix.supportStep (familyTensor m n k) S`. -/
theorem supportStep_baseTensor_subset_familyTensor {m : ℕ} (hm : 2 ≤ m) (n k : ℕ)
    (S : Finset (Fin n)) :
    Hypermatrix.supportStep (baseTensor m n) S ⊆
      Hypermatrix.supportStep (familyTensor m n k) S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro u hu
  rw [mem_supportStep_baseTensor (by omega : 2 ≤ d + 2)] at hu
  rcases hu with ⟨v, hv, hpos⟩
  rw [mem_supportStep_succ_fin]
  refine ⟨fun _ ↦ v, fun _ ↦ hv, ?_⟩
  rw [familyTensor_cons_of_const u (fun _ _ ↦ rfl),
    ← Hypermatrix.majorizationMatrix_succ_apply (baseTensor (d + 2) n) u v,
    majorizationMatrix_baseTensor (by omega : 2 ≤ d + 2)]
  exact hpos

private lemma supportStep_familyTensor_subset_union_of_decomp {m n k q r : ℕ} [NeZero n]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 1 ≤ k) (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r)
    (hr2 : r ≤ n - 1) (S : Finset (Fin n)) :
    Hypermatrix.supportStep (familyTensor m n k) S ⊆
      Hypermatrix.supportStep (baseTensor m n) S ∪
        (Finset.univ \ cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro u hu
  rw [mem_supportStep_succ_fin] at hu
  rcases hu with ⟨α, hα, hpos⟩
  rw [familyTensor_cons_of_decomp hn hk hq_eq hr1 hr2] at hpos
  split_ifs at hpos with hconst hcond
  · exact Finset.mem_union_left _ ((mem_supportStep_succ_fin _ _ _).mpr ⟨α, hα, hpos⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hcond.1⟩)
  · exact absurd hpos (lt_irrefl 0)

/-- Explicit `(q, r)` support-step identity when `{r - q - 1, r} (mod n) ⊈ S`: for `2 ≤ m`,
`2 ≤ n`, and `k = (n - 1) * q + r` (`1 ≤ r ≤ n - 1`), `supportStep` of `familyTensor m n k`
on `S` coincides with `supportStep (baseTensor m n) S`. -/
theorem supportStep_familyTensor_of_not_subset_of_decomp {m n k q r : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1)
    {S : Finset (Fin n)} (hnot : ¬ {resIdx n ((r : ℤ) - (q : ℤ) - 1), resIdx n (r : ℤ)} ⊆ S) :
    Hypermatrix.supportStep (familyTensor m n k) S =
      Hypermatrix.supportStep (baseTensor m n) S := by
  refine Finset.Subset.antisymm ?_ (supportStep_baseTensor_subset_familyTensor hm n k S)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro u hu
  rw [mem_supportStep_succ_fin] at hu
  rcases hu with ⟨α, hα, hpos⟩
  rw [familyTensor_cons_of_decomp hn hk hq_eq hr1 hr2] at hpos
  split_ifs at hpos with hconst hcond
  · exact (mem_supportStep_succ_fin _ _ _).mpr ⟨α, hα, hpos⟩
  · exfalso
    apply hnot
    rw [← hcond.2]
    rintro v hv
    rcases Finset.mem_image.mp hv with ⟨s, -, rfl⟩
    exact hα s
  · exact absurd hpos (lt_irrefl 0)

/-- When `{r - q - 1, r} (mod n) ⊈ S` (`q := (k - 1) / (n - 1)`, `r := (k - 1) % (n - 1) + 1`),
`supportStep (familyTensor m n k) S` equals `supportStep (baseTensor m n) S`. -/
theorem supportStep_familyTensor_of_not_subset {m n k : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) {S : Finset (Fin n)}
    (hnot : ¬ {resIdx n ((((k - 1) % (n - 1) + 1 : ℕ) : ℤ) -
        (((k - 1) / (n - 1) : ℕ) : ℤ) - 1),
      resIdx n (((k - 1) % (n - 1) + 1 : ℕ) : ℤ)} ⊆ S) :
    Hypermatrix.supportStep (familyTensor m n k) S =
      Hypermatrix.supportStep (baseTensor m n) S := by
  have hdiv := Nat.div_add_mod (k - 1) (n - 1)
  have hmod := Nat.mod_lt (k - 1) (by omega : 0 < n - 1)
  exact supportStep_familyTensor_of_not_subset_of_decomp hm hn hk (by omega) (by omega)
    (by omega) hnot

private def twoElemTail {n : ℕ} (d : ℕ) (a b : Fin n) : Fin (d + 2) → Fin n :=
  fun s ↦ if s.val = 0 then a else b

private lemma twoElemTail_mem_pair {n : ℕ} (d : ℕ) (a b : Fin n) (s : Fin (d + 2)) :
    twoElemTail d a b s ∈ ({a, b} : Finset (Fin n)) := by
  dsimp [twoElemTail]; split_ifs <;> simp

private lemma twoElemTail_not_const {n : ℕ} (d : ℕ) {a b : Fin n} (hne : a ≠ b) :
    ¬ (∀ s t : Fin (d + 2), twoElemTail d a b s = twoElemTail d a b t) := fun hall ↦
  hne (by simpa [twoElemTail] using hall 0 1)

private lemma familyTensor_cons_twoElemTail {d n k q r : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1)
    (hne : resIdx n ((r : ℤ) - (q : ℤ) - 1) ≠ resIdx n (r : ℤ)) {u : Fin n}
    (hu : u ∉ cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2)) :
    familyTensor (d + 3) n k
      (Fin.cons u (twoElemTail d (resIdx n ((r : ℤ) - (q : ℤ) - 1)) (resIdx n (r : ℤ)))) =
      1 := by
  have hnot_const := twoElemTail_not_const d hne
  have himg : (Finset.univ : Finset (Fin (d + 2))).image
      (twoElemTail d (resIdx n ((r : ℤ) - (q : ℤ) - 1)) (resIdx n (r : ℤ))) =
      {resIdx n ((r : ℤ) - (q : ℤ) - 1), resIdx n (r : ℤ)} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ twoElemTail_mem_pair d _ _ s, fun hv ↦
      (Finset.mem_insert.mp hv).elim (fun hv ↦ ⟨0, by simp [twoElemTail, hv]⟩)
        (fun hv ↦ ⟨1, by simp [twoElemTail, Finset.mem_singleton.mp hv]⟩)⟩
  rw [familyTensor_cons_of_decomp hn hk hq_eq hr1 hr2]
  simp only [hnot_const, ↓reduceIte, hu, not_false_eq_true, himg, and_self]

/-- Explicit `(q, r)` support-step identity when `{r - q - 1, r} (mod n) ⊆ S`: for `3 ≤ m`,
`2 ≤ n`, `1 ≤ k ≤ n^2 - 3n + 2`, and `k = (n - 1) * q + r` (`1 ≤ r ≤ n - 1`),
`supportStep (familyTensor m n k) S` adjoins `Finset.univ \ cyclicInterval n (r - q) (q + 2)` to
`supportStep (baseTensor m n) S`. -/
theorem supportStep_familyTensor_of_subset_of_decomp {m n k q r : ℕ} [NeZero n] (hm : 3 ≤ m)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2)
    (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) {S : Finset (Fin n)}
    (hsub : {resIdx n ((r : ℤ) - (q : ℤ) - 1), resIdx n (r : ℤ)} ⊆ S) :
    Hypermatrix.supportStep (familyTensor m n k) S =
      Hypermatrix.supportStep (baseTensor m n) S ∪
        (Finset.univ \ cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2)) := by
  obtain ⟨hn3, hk_mul⟩ := three_le_and_le_mul_of_quad_int hn hk hk_ub
  have hq_le : q ≤ n - 3 := q_le_sub_three_of_decomp hn3 hk_mul hq_eq hr1
  have hne := resIdx_sub_sub_one_ne (r := r) hn3 hq_le
  refine Finset.Subset.antisymm
    (supportStep_familyTensor_subset_union_of_decomp (by omega) hn hk hq_eq hr1 hr2 S) ?_
  rw [Finset.union_subset_iff]
  refine ⟨supportStep_baseTensor_subset_familyTensor (by omega) n k S, fun u hu ↦ ?_⟩
  rw [Finset.mem_sdiff] at hu
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [mem_supportStep_succ_fin]
  refine ⟨twoElemTail d _ _, fun s ↦ hsub (twoElemTail_mem_pair d _ _ s), ?_⟩
  rw [familyTensor_cons_twoElemTail hn hk hq_eq hr1 hr2 hne hu.2]
  exact zero_lt_one

/-- When `3 ≤ m`, `2 ≤ n`, `1 ≤ k ≤ n^2 - 3n + 2`, and `{r - q - 1, r} (mod n) ⊆ S`
(`q := (k - 1) / (n - 1)`, `r := (k - 1) % (n - 1) + 1`), `supportStep (familyTensor m n k) S`
equals `supportStep (baseTensor m n) S ∪ (Finset.univ \ cyclicInterval n (r - q) (q + 2))`. -/
theorem supportStep_familyTensor_of_subset {m n k : ℕ} [NeZero n] (hm : 3 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) {S : Finset (Fin n)}
    (hsub : {resIdx n ((((k - 1) % (n - 1) + 1 : ℕ) : ℤ) -
        (((k - 1) / (n - 1) : ℕ) : ℤ) - 1),
      resIdx n (((k - 1) % (n - 1) + 1 : ℕ) : ℤ)} ⊆ S) :
    Hypermatrix.supportStep (familyTensor m n k) S =
      Hypermatrix.supportStep (baseTensor m n) S ∪
        (Finset.univ \ cyclicInterval n
          ((((k - 1) % (n - 1) + 1 : ℕ) : ℤ) - (((k - 1) / (n - 1) : ℕ) : ℤ))
          ((k - 1) / (n - 1) + 2)) := by
  obtain ⟨hn3, hk_mul⟩ := three_le_and_le_mul_of_quad_int hn hk hk_ub
  obtain ⟨hk_eq, hr1, hr2, -⟩ := qr_decomp_canonical hn3 hk hk_mul
  exact supportStep_familyTensor_of_subset_of_decomp hm hn hk hk_ub hk_eq hr1 hr2 hsub

/-- For `3 ≤ m`, `2 ≤ n`, and `1 ≤ k ≤ n^2 - 3n + 2`, `familyTensor m n k` is not
majorization-supported. -/
theorem not_isMajorizationSupported_familyTensor {m n k : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) :
    ¬ (familyTensor m n k).IsMajorizationSupported := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hn3, hk_mul⟩ := three_le_and_le_mul_of_quad_int hn hk hk_ub
  obtain ⟨hk_eq, hr1, hr2, hq_le⟩ := qr_decomp_canonical hn3 hk hk_mul
  set q : ℕ := (k - 1) / (n - 1)
  set r : ℕ := (k - 1) % (n - 1) + 1
  have hne := resIdx_sub_sub_one_ne (r := r) hn3 hq_le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro hmaj
  let i₀ : Fin n := resIdx n ((r : ℤ) + 2)
  have hi₀_not : i₀ ∉ cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2) := by
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) + 2 := by positivity
    have hq_lt : (q : ℤ) + 2 < (n : ℤ) := by exact_mod_cast (by omega : q + 2 < n)
    rw [mem_cyclicInterval_resIdx_iff (by omega : q + 2 ≤ n),
      show ((r : ℤ) + 2) - ((r : ℤ) - (q : ℤ)) = (q : ℤ) + 2 by ring,
      Int.emod_eq_of_lt hq_nn hq_lt, show ((q : ℤ) + 2).toNat = q + 2 by omega]
    exact lt_irrefl (q + 2)
  have hzero := isMajorizationSupported_cons_eq_zero hmaj i₀ (twoElemTail d _ _)
    (twoElemTail_not_const d hne)
  rw [familyTensor_cons_twoElemTail hn hk hk_eq hr1 hr2 hne hi₀_not] at hzero
  exact one_ne_zero hzero

/-! ### Section 3: Reachability set agreements and column shifts -/

/-- Column `n - 1` reachability set agreement (`(q, r)` form): for `2 ≤ m`, `2 ≤ n`,
`1 ≤ k ≤ n^2 - 3n + 2` written as `k = (n - 1) * q + r` (`1 ≤ r ≤ n - 1`), and `1 ≤ t ≤ k`,
`S_t(𝔸_k, n - 1) = S_t(𝔸_0, n - 1)`. -/
theorem reachSet_familyTensor_pred_of_decomp {m n k q r t : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2)
    (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) (ht1 : 1 ≤ t) (ht2 : t ≤ k) :
    Hypermatrix.reachSet (familyTensor m n k) t (resIdx n ((n : ℤ) - 1)) =
      Hypermatrix.reachSet (baseTensor m n) t (resIdx n ((n : ℤ) - 1)) := by
  obtain ⟨hn3, hk_mul⟩ := three_le_and_le_mul_of_quad_int hn hk hk_ub
  have hq_le : q ≤ n - 3 := q_le_sub_three_of_decomp hn3 hk_mul hq_eq hr1
  induction t, ht1 using Nat.le_induction with
  | base =>
    ext u
    rw [Hypermatrix.mem_reachSet_one_iff (by omega), Hypermatrix.mem_reachSet_one_iff (by omega),
      majorizationMatrix_familyTensor hm, majorizationMatrix_baseTensor hm]
  | succ t ht1' ih =>
    have iht := ih (by omega)
    rw [Hypermatrix.reachSet_succ, Hypermatrix.reachSet_succ, iht]
    set St := Hypermatrix.reachSet (baseTensor m n) t (resIdx n ((n : ℤ) - 1))
    by_cases hsub : {resIdx n ((r : ℤ) - (q : ℤ) - 1), resIdx n (r : ℤ)} ⊆ St
    · refine Finset.Subset.antisymm ?_ (supportStep_baseTensor_subset_familyTensor hm n k St)
      refine (supportStep_familyTensor_subset_union_of_decomp hm hn hk hq_eq hr1 hr2 St).trans ?_
      rw [Finset.union_subset_iff]
      refine ⟨Finset.Subset.rfl, (sdiff_cyclicInterval_subset_shift hn3 hq_le).trans ?_⟩
      obtain ⟨ht_eq, hrt1, hrt2, hqt_le⟩ := qr_decomp_canonical hn3 ht1' (by omega)
      have ht_ub : (t : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2 :=
        (le_mul_pred_iff_quad_int hn).mp (by omega)
      have hSt_eq : St = cyclicInterval n
          ((((t - 1) % (n - 1) + 1 : ℕ) : ℤ) - (((t - 1) / (n - 1) : ℕ) : ℤ) - 1)
          ((t - 1) / (n - 1) + 2) :=
        reachSet_baseTensor_pred hm hn ht1' ht_ub ht_eq hrt1 hrt2
      have ha_mem : resIdx n ((r : ℤ) - (q : ℤ) - 1) ∈ St := hsub (by simp)
      have hb_mem : resIdx n (r : ℤ) ∈ St := hsub (by simp)
      rw [hSt_eq] at ha_mem hb_mem
      have harc := cyclicInterval_arc_subset_of_mem (by omega : (t - 1) / (n - 1) + 2 ≤ n)
        ha_mem hb_mem
      rw [← hSt_eq] at harc
      rcases harc with harc1 | harc2
      · exfalso
        have hba : (((r : ℤ) - ((r : ℤ) - (q : ℤ) - 1)) % (n : ℤ)).toNat + 1 = q + 2 := by
          rw [show (r : ℤ) - ((r : ℤ) - (q : ℤ) - 1) = (q : ℤ) + 1 by ring,
            Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        rw [hba, ← reachSet_baseTensor_pred (m := m) hm hn hk hk_ub hq_eq hr1 hr2] at harc1
        have hcard_k := card_reachSet_baseTensor_pred (m := m) hm hn hk hk_ub hq_eq hr1 hr2
        have hcard_t : St.card = (t - 1) / (n - 1) + 2 :=
          card_reachSet_baseTensor_pred hm hn ht1' ht_ub ht_eq hrt1 hrt2
        have hqt_le_q : (t - 1) / (n - 1) ≤ q := by
          rw [← (qr_div_mod_of_eq hq_eq hr1 hr2).1]
          exact Nat.div_le_div_right (by omega)
        have hSk_eq_St :
            Hypermatrix.reachSet (baseTensor m n) k (resIdx n ((n : ℤ) - 1)) = St :=
          Finset.eq_of_subset_of_card_le harc1 (by omega)
        have htk := injOn_reachSet_baseTensor_pred (m := m) hm hn hk_ub
          ⟨hk, le_rfl⟩ ⟨ht1', by omega⟩ hSk_eq_St
        omega
      · have hab : ((((r : ℤ) - (q : ℤ) - 1) - (r : ℤ)) % (n : ℤ)).toNat + 1 = n - q := by
          rw [show ((r : ℤ) - (q : ℤ) - 1) - (r : ℤ) =
              ((n : ℤ) - (q : ℤ) - 1) + (n : ℤ) * (-1) by ring,
            Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        rw [hab] at harc2
        intro v hv
        rcases mem_cyclicInterval.mp hv with ⟨i, hi, rfl⟩
        have hprev : resIdx n ((r : ℤ) + (i : ℤ)) ∈ St :=
          harc2 (mem_cyclicInterval.mpr ⟨i, hi, rfl⟩)
        simpa [add_right_comm] using mem_supportStep_baseTensor_resIdx hm hn hprev
    · rw [supportStep_familyTensor_of_not_subset_of_decomp hm hn hk hq_eq hr1 hr2 hsub]

/-- Column `n - 1` reachability set agreement: for `2 ≤ m`, `2 ≤ n`, `1 ≤ k ≤ n^2 - 3n + 2`,
and `1 ≤ t ≤ k`, `Hypermatrix.reachSet (familyTensor m n k) t (resIdx n ((n : ℤ) - 1))` equals
`Hypermatrix.reachSet (baseTensor m n) t (resIdx n ((n : ℤ) - 1))`. -/
theorem reachSet_familyTensor_pred {m n k t : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) (ht1 : 1 ≤ t)
    (ht2 : t ≤ k) :
    Hypermatrix.reachSet (familyTensor m n k) t (resIdx n ((n : ℤ) - 1)) =
      Hypermatrix.reachSet (baseTensor m n) t (resIdx n ((n : ℤ) - 1)) := by
  obtain ⟨hn3, hk_mul⟩ := three_le_and_le_mul_of_quad_int hn hk hk_ub
  obtain ⟨hk_eq, hr1, hr2, -⟩ := qr_decomp_canonical hn3 hk hk_mul
  exact reachSet_familyTensor_pred_of_decomp hm hn hk hk_ub hk_eq hr1 hr2 ht1 ht2

private lemma reachSet_small_of_majorizationMatrix_eq {m n j d : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hn : 2 ≤ n) {A : Hypermatrix m (Fin n) ℝ}
    (hM : A.majorizationMatrix = Matrix.wielandtMatrix n) (hj : j ≤ n - 2) (hd1 : 1 ≤ d)
    (hd2 : d ≤ n - 1 - j) :
    Hypermatrix.reachSet A d (resIdx n (j : ℤ)) = {resIdx n ((j : ℤ) + (d : ℤ))} := by
  have hsingle : ∀ v : Fin n,
      Hypermatrix.supportStep A {v} = Hypermatrix.supportStep (baseTensor m n) {v} := fun v ↦ by
    have hA_one : Hypermatrix.supportStep A {v} = Hypermatrix.reachSet A 1 v := by
      rw [Hypermatrix.reachSet_succ, Hypermatrix.reachSet_zero]
    have hB_one : Hypermatrix.supportStep (baseTensor m n) {v} =
        Hypermatrix.reachSet (baseTensor m n) 1 v := by
      rw [Hypermatrix.reachSet_succ, Hypermatrix.reachSet_zero]
    rw [hA_one, hB_one]
    ext u
    rw [Hypermatrix.mem_reachSet_one_iff (by omega), Hypermatrix.mem_reachSet_one_iff (by omega),
      hM, majorizationMatrix_baseTensor hm]
  induction d, hd1 using Nat.le_induction with
  | base =>
    rw [Hypermatrix.reachSet_succ, Hypermatrix.reachSet_zero, hsingle,
      supportStep_baseTensor_singleton_of_lt hm hn hj, Nat.cast_one]
  | succ d _ ih =>
    rw [Hypermatrix.reachSet_succ, ih (by omega), hsingle,
      show resIdx n ((j : ℤ) + (d : ℤ)) = resIdx n ((j + d : ℕ) : ℤ) by rw [Nat.cast_add],
      supportStep_baseTensor_singleton_of_lt hm hn (by omega), Nat.cast_add, Nat.cast_add,
      Nat.cast_one, add_assoc]

/-- For `2 ≤ m`, `2 ≤ n`, `0 ≤ j ≤ n - 2`, and `1 ≤ d ≤ n - 1 - j`, the `d`-step reachability
set of `familyTensor m n k` at column `j` is the singleton `{resIdx n (j + d)}`. -/
theorem reachSet_familyTensor_small {m n k j d : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hj : j ≤ n - 2) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1 - j) :
    Hypermatrix.reachSet (familyTensor m n k) d (resIdx n (j : ℤ)) =
      {resIdx n ((j : ℤ) + (d : ℤ))} :=
  reachSet_small_of_majorizationMatrix_eq hm hn (majorizationMatrix_familyTensor hm n k) hj hd1
    hd2

/-- Column-shift identity for `familyTensor`: for `2 ≤ m`, `2 ≤ n`, `1 ≤ t`, `0 ≤ j ≤ n - 2`,
and any `k : ℕ`, `S_{t + (n - 1 - j)}(𝔸_k, j) = S_t(𝔸_k, n - 1)`. -/
theorem reachSet_familyTensor_shift {m n k t j : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ht : 1 ≤ t) (hj : j ≤ n - 2) :
    Hypermatrix.reachSet (familyTensor m n k) (t + (n - 1 - j)) (resIdx n (j : ℤ)) =
      Hypermatrix.reachSet (familyTensor m n k) t (resIdx n ((n : ℤ) - 1)) := by
  have hnj : Hypermatrix.reachSet (familyTensor m n k) (n - j) (resIdx n (j : ℤ)) =
      Hypermatrix.reachSet (familyTensor m n k) 1 (resIdx n ((n : ℤ) - 1)) := by
    rw [show n - j = (n - 1 - j) + 1 by omega, Hypermatrix.reachSet_succ,
      reachSet_familyTensor_small hm hn hj (by omega) le_rfl, Hypermatrix.reachSet_succ,
      Hypermatrix.reachSet_zero]
    rw [show ((j : ℤ) + ((n - 1 - j : ℕ) : ℤ)) = (n : ℤ) - 1 by omega]
  have hadd := Hypermatrix.reachSet_eq_reachSet_of_eq hnj (t - 1)
  rwa [show (n - j) + (t - 1) = t + (n - 1 - j) by omega,
    show 1 + (t - 1) = t by omega] at hadd

/-- Reachability set agreement at columns `0 ≤ j ≤ n - 2` (`(q, r)` form): for `2 ≤ m`,
`2 ≤ n`, `1 ≤ k ≤ n^2 - 3n + 2` written as `k = (n - 1) * q + r` (`1 ≤ r ≤ n - 1`), `1 ≤ t ≤ k`,
and `j ≤ n - 2`, `S_t(𝔸_k, j) = S_t(𝔸_0, j)`. -/
theorem reachSet_familyTensor_of_le_of_decomp {m n k q r t j : ℕ} [NeZero n] (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2)
    (hq_eq : k = (n - 1) * q + r) (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) (ht1 : 1 ≤ t) (ht2 : t ≤ k)
    (hj : j ≤ n - 2) :
    Hypermatrix.reachSet (familyTensor m n k) t (resIdx n (j : ℤ)) =
      Hypermatrix.reachSet (baseTensor m n) t (resIdx n (j : ℤ)) := by
  by_cases hsmall : t ≤ n - 1 - j
  · rw [reachSet_familyTensor_small hm hn hj ht1 hsmall,
      reachSet_small_of_majorizationMatrix_eq hm hn (majorizationMatrix_baseTensor hm) hj ht1
        hsmall]
  · set u : ℕ := t - (n - 1 - j)
    have hu1 : 1 ≤ u := by omega
    rw [show t = u + (n - 1 - j) by omega, reachSet_familyTensor_shift hm hn hu1 hj,
      reachSet_baseTensor_shift hm hn hu1 hj,
      reachSet_familyTensor_pred_of_decomp hm hn hk hk_ub hq_eq hr1 hr2 hu1 (by omega)]

/-- Reachability set agreement at columns `0 ≤ j ≤ n - 2`: for `2 ≤ m`, `2 ≤ n`,
`1 ≤ k ≤ n^2 - 3n + 2`, `1 ≤ t ≤ k`, and `j ≤ n - 2`,
`Hypermatrix.reachSet (familyTensor m n k) t (resIdx n (j : ℤ))` equals
`Hypermatrix.reachSet (baseTensor m n) t (resIdx n (j : ℤ))`. -/
theorem reachSet_familyTensor_of_le {m n k t j : ℕ} [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) (ht1 : 1 ≤ t)
    (ht2 : t ≤ k) (hj : j ≤ n - 2) :
    Hypermatrix.reachSet (familyTensor m n k) t (resIdx n (j : ℤ)) =
      Hypermatrix.reachSet (baseTensor m n) t (resIdx n (j : ℤ)) := by
  obtain ⟨hn3, hk_mul⟩ := three_le_and_le_mul_of_quad_int hn hk hk_ub
  obtain ⟨hk_eq, hr1, hr2, -⟩ := qr_decomp_canonical hn3 hk hk_mul
  exact reachSet_familyTensor_of_le_of_decomp hm hn hk hk_ub hk_eq hr1 hr2 ht1 ht2 hj

/-! ### Section 4: Exact columnwise and global primitive degrees of `𝔸_k` -/

/-- For `2 ≤ m`, `2 ≤ n`, `k : ℕ`, and every `u : Fin n`, `familyTensor m n k` is
`u`-index-primitive. -/
theorem isIndexPrimitive_familyTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k : ℕ) (u : Fin n) :
    (familyTensor m n k).IsIndexPrimitive u :=
  (Hypermatrix.isPrimitive_iff_forall_isIndexPrimitive hm).mp (isPrimitive_familyTensor hm hn k) u

/-- At step `k + 1`, column `n - 1` of `familyTensor m n k` (`3 ≤ m`, `2 ≤ n`,
`1 ≤ k ≤ n^2 - 3n + 2`) reaches all of `Fin n`. -/
theorem reachSet_familyTensor_pred_succ_eq_univ {m n k : ℕ} [NeZero n] (hm : 3 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) :
    Hypermatrix.reachSet (familyTensor m n k) (k + 1) (resIdx n ((n : ℤ) - 1)) =
      Finset.univ := by
  obtain ⟨hn3, hk_mul⟩ := three_le_and_le_mul_of_quad_int hn hk hk_ub
  obtain ⟨hk_eq, hr1, hr2, -⟩ := qr_decomp_canonical hn3 hk hk_mul
  set q : ℕ := (k - 1) / (n - 1)
  set r : ℕ := (k - 1) % (n - 1) + 1
  have hSk := reachSet_baseTensor_pred (m := m) (by omega) hn hk hk_ub hk_eq hr1 hr2
  have hsub : {resIdx n ((r : ℤ) - (q : ℤ) - 1), resIdx n (r : ℤ)} ⊆
      Hypermatrix.reachSet (baseTensor m n) k (resIdx n ((n : ℤ) - 1)) := by
    rw [hSk]
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_cyclicInterval.mpr ⟨0, Nat.succ_pos _, by simp⟩
    · refine mem_cyclicInterval.mpr ⟨q + 1, lt_add_one (q + 1), congrArg (resIdx n) ?_⟩
      push_cast; ring
  rw [Hypermatrix.reachSet_succ,
    reachSet_familyTensor_pred (by omega) hn hk hk_ub hk le_rfl,
    supportStep_familyTensor_of_subset hm hn hk hk_ub hsub, hSk,
    supportStep_baseTensor_eq (by omega) hn, image_shiftSucc_cyclicInterval,
    sub_add_cancel ((r : ℤ) - (q : ℤ)) 1]
  refine Finset.eq_univ_iff_forall.mpr fun u ↦ ?_
  by_cases hu : u ∈ cyclicInterval n ((r : ℤ) - (q : ℤ)) (q + 2)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)

/-- Exact `(n - 1)`-primitive degree of `familyTensor m n k` (`3 ≤ m`, `2 ≤ n`,
`1 ≤ k ≤ n^2 - 3n + 2`): `γ_{n - 1}(𝔸_k) = k + 1`. -/
theorem indexPrimitiveDegree_familyTensor_pred {m n k : ℕ} [NeZero n] (hm : 3 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) :
    (familyTensor m n k).indexPrimitiveDegree (resIdx n ((n : ℤ) - 1)) = k + 1 := by
  have hj := isIndexPrimitive_familyTensor (m := m) (by omega) hn k (resIdx n ((n : ℤ) - 1))
  apply le_antisymm
  · exact Hypermatrix.indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega : 1 ≤ m) hj
      (Nat.succ_pos k) (reachSet_familyTensor_pred_succ_eq_univ hm hn hk hk_ub)
  · by_contra hlt
    have hpos := Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hj
    have huniv := Hypermatrix.reachSet_indexPrimitiveDegree (by omega : 1 ≤ m) hj
    rw [reachSet_familyTensor_pred (by omega) hn hk hk_ub hpos (by omega)] at huniv
    exact (reachSet_baseTensor_pred_ssubset_univ (m := m) (by omega) hn hpos
      (by omega)).ne huniv

/-- Exact columnwise primitive degrees of `familyTensor`: for `3 ≤ m`, `2 ≤ n`,
`1 ≤ k ≤ n^2 - 3n + 2`, and `0 ≤ j ≤ n - 1`, `γ_j(𝔸_k) = k + n - j`. -/
theorem indexPrimitiveDegree_familyTensor {m n k j : ℕ} [NeZero n] (hm : 3 ≤ m) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) (hj : j ≤ n - 1) :
    (familyTensor m n k).indexPrimitiveDegree (resIdx n (j : ℤ)) = k + n - j := by
  by_cases hj_last : j = n - 1
  · subst hj_last
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      indexPrimitiveDegree_familyTensor_pred hm hn hk hk_ub]
    omega
  · have hj_le : j ≤ n - 2 := by omega
    have hprim := isIndexPrimitive_familyTensor (m := m) (by omega) hn k (resIdx n (j : ℤ))
    apply le_antisymm
    · refine Hypermatrix.indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega : 1 ≤ m) hprim
        (by omega : 0 < k + n - j) ?_
      rw [show k + n - j = (k + 1) + (n - 1 - j) by omega,
        reachSet_familyTensor_shift (by omega) hn (Nat.succ_pos k) hj_le]
      exact reachSet_familyTensor_pred_succ_eq_univ hm hn hk hk_ub
    · by_contra hlt
      set t := (familyTensor m n k).indexPrimitiveDegree (resIdx n (j : ℤ))
      have ht_pos : 0 < t := Hypermatrix.indexPrimitiveDegree_pos_of_isIndexPrimitive hprim
      have ht_univ :
          Hypermatrix.reachSet (familyTensor m n k) t (resIdx n (j : ℤ)) = Finset.univ :=
        Hypermatrix.reachSet_indexPrimitiveDegree (by omega : 1 ≤ m) hprim
      by_cases hsmall : t ≤ n - 1 - j
      · have hc := congrArg Finset.card ht_univ
        rw [reachSet_familyTensor_small (by omega) hn hj_le ht_pos hsmall,
          Finset.card_singleton, Finset.card_fin] at hc
        omega
      · set u : ℕ := t - (n - 1 - j)
        have hu_pos : 1 ≤ u := by omega
        rw [show t = u + (n - 1 - j) by omega,
          reachSet_familyTensor_shift (by omega) hn hu_pos hj_le] at ht_univ
        have hpred := isIndexPrimitive_familyTensor (m := m) (by omega) hn k
          (resIdx n ((n : ℤ) - 1))
        have hu_le := Hypermatrix.indexPrimitiveDegree_le_of_reachSet_eq_univ (by omega : 1 ≤ m)
          hpred hu_pos ht_univ
        rw [indexPrimitiveDegree_familyTensor_pred hm hn hk hk_ub] at hu_le
        omega

/-- Exact primitive degree of `familyTensor`: for `3 ≤ m`, `2 ≤ n`, and
`1 ≤ k ≤ n^2 - 3n + 2`, `(familyTensor m n k).primitiveDegree = k + n`. -/
theorem primitiveDegree_familyTensor {m n k : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hk_ub : (k : ℤ) ≤ (n : ℤ) ^ 2 - 3 * (n : ℤ) + 2) :
    (familyTensor m n k).primitiveDegree = k + n := by
  have : NeZero n := ⟨by omega⟩
  rw [primitiveDegree_eq_sup_resIdx (by omega) (isPrimitive_familyTensor (by omega) hn k)]
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) ?_
  · rw [Finset.mem_range] at hj
    rw [indexPrimitiveDegree_familyTensor hm hn hk hk_ub (by omega)]
    omega
  · have h0 := Finset.le_sup
      (f := fun j : ℕ ↦ (familyTensor m n k).indexPrimitiveDegree (resIdx n (j : ℤ)))
      (Finset.mem_range.mpr (by omega : 0 < n))
    have hval0 := indexPrimitiveDegree_familyTensor (j := 0) hm hn hk hk_ub (by omega)
    rw [Nat.cast_zero, Nat.sub_zero] at hval0
    exact hval0 ▸ h0

end Papers.arxiv_1408_3457
