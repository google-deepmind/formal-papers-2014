module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Lihua You,
   "Some remarks on P, P_0, B and B_0 tensors", arXiv:1405.1288v3,
   https://arxiv.org/abs/1405.1288v3. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.StructuredTensor.Dominance

/-!
# Section 2: Remarks on $P$- and $P_0$-Tensors

Formalization of Section 2 of Pingzhi Yuan and Lihua You, *Some remarks on $P$, $P_0$, $B$ and $B_0$
tensors* (`arXiv:1405.1288v3`).

## Main declarations

* `Papers.arxiv_1405_1288.prop21`, `Papers.arxiv_1405_1288.prop21_not_exists`:
  nonexistence of odd-order $P$-tensors in positive dimension `0 < n`.
* `Papers.arxiv_1405_1288.cor22_symm`, `Papers.arxiv_1405_1288.cor22_nonSymm`:
  nonexistence of symmetric and non-symmetric odd-order $P$-tensors in positive dimension `0 < n`.
* `Papers.arxiv_1405_1288.prop23EvenDimTensor`, `Papers.arxiv_1405_1288.prop23OddDimTensor`:
  explicit non-symmetric $P_0$-tensor constructions in even dimension `2 * k` (`2 ≤ m`, `1 ≤ k`)
  and odd dimension `2 * k + 1` (`3 ≤ m`, `1 ≤ k`), with `_def` / `_apply` APIs, non-vanishing,
  non-symmetry, and `IsP0Tensor` proofs.
* `Papers.arxiv_1405_1288.prop23`, `Papers.arxiv_1405_1288.prop23_forall`: existence of
  odd-order nonzero non-symmetric $P_0$-tensors (for all odd `m ≥ 3` and `n ≥ 2`).
* `Papers.arxiv_1405_1288.rem24_even_dim`, `Papers.arxiv_1405_1288.rem24_four_le`,
  `Papers.arxiv_1405_1288.rem24`: existence of even-order nonzero non-symmetric $P_0$-tensors
  via the same constructions.

## Source correspondence

* `BPtensor20140516.tex` (`arXiv:1405.1288v3`), Section 2:
  - Proposition 2.1 -> `prop21`, `prop21_not_exists`
  - Corollary 2.2 -> `cor22_symm`, `cor22_nonSymm`
  - Proposition 2.3 -> `prop23EvenDimTensor`, `prop23OddDimTensor`, `prop23`, `prop23_forall`
  - Remark 2.4 -> `rem24_even_dim`, `rem24_four_le`, `rem24`
-/

@[expose] public section

namespace Papers.arxiv_1405_1288

/-! ### Private combinatorial and sign-selection helpers -/

private lemma ite_true_eq {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_false_eq {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma card_erase_one {m : ℕ} (hm : 0 < m) :
    (Finset.univ.erase (⟨0, hm⟩ : Fin m)).card = m - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma card_erase_two {m : ℕ} (hm : 2 ≤ m) :
    ((Finset.univ.erase (⟨0, Nat.zero_lt_two.trans_le hm⟩ : Fin m)).erase ⟨1, hm⟩).card =
      m - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne Nat.one_ne_zero,
    Finset.mem_univ _⟩), card_erase_one (Nat.zero_lt_two.trans_le hm)]
  omega

private lemma card_erase_three {m : ℕ} (hm : 3 ≤ m) :
    (((Finset.univ.erase (⟨0, (by decide : 0 < 3).trans_le hm⟩ : Fin m)).erase
      ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩).erase ⟨2, hm⟩).card = m - 3 := by
  have h1 : (⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩ : Fin m) ≠
      ⟨0, (by decide : 0 < 3).trans_le hm⟩ := Fin.ne_of_val_ne (by simp)
  have h20 : (⟨2, hm⟩ : Fin m) ≠ ⟨0, (by decide : 0 < 3).trans_le hm⟩ :=
    Fin.ne_of_val_ne (by simp)
  have h21 : (⟨2, hm⟩ : Fin m) ≠ ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩ :=
    Fin.ne_of_val_ne (by simp)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h21,
    Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩),
    card_erase_one ((by decide : 0 < 3).trans_le hm)]
  omega

private lemma prod_erase_one_const {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (c : ℝ)
    (hc : ∀ l : Fin m, l.val ≠ 0 → f l = c) :
    ∏ l ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), f l = c ^ (m - 1) := by
  have hconst : ∀ l ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), f l = c := fun l hl ↦
    hc l fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_erase_one hm]

private lemma prod_erase_two_const {m : ℕ} (hm : 2 ≤ m) (f : Fin m → ℝ) (c : ℝ)
    (hc : ∀ l : Fin m, l.val ≠ 0 → l.val ≠ 1 → f l = c) :
    ∏ l ∈ Finset.univ.erase (⟨0, Nat.zero_lt_two.trans_le hm⟩ : Fin m), f l =
      f ⟨1, hm⟩ * c ^ (m - 2) := by
  have h0 : 0 < m := Nat.zero_lt_two.trans_le hm
  have h1mem : (⟨1, hm⟩ : Fin m) ∈ Finset.univ.erase ⟨0, h0⟩ :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne Nat.one_ne_zero, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase ⟨0, h0⟩) f h1mem]
  have hconst : ∀ l ∈ (Finset.univ.erase ⟨0, h0⟩).erase ⟨1, hm⟩, f l = c := fun l hl ↦
    hc l (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Fin.ext h))
      (fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h))
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_erase_two hm]

private lemma prod_erase_three_const {m : ℕ} (hm : 3 ≤ m) (f : Fin m → ℝ) (c : ℝ)
    (hc : ∀ l : Fin m, l.val ≠ 0 → l.val ≠ 1 → l.val ≠ 2 → f l = c) :
    ∏ l ∈ Finset.univ.erase (⟨0, (by decide : 0 < 3).trans_le hm⟩ : Fin m), f l =
      f ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩ * (f ⟨2, hm⟩ * c ^ (m - 3)) := by
  have h0 : 0 < m := (by decide : 0 < 3).trans_le hm
  let k0 : Fin m := ⟨0, h0⟩
  let k1 : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩
  let k2 : Fin m := ⟨2, hm⟩
  have h1mem : k1 ∈ Finset.univ.erase k0 :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [k0, k1]), Finset.mem_univ _⟩
  have h2mem : k2 ∈ (Finset.univ.erase k0).erase k1 :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [k1, k2]),
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [k0, k2]), Finset.mem_univ _⟩⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase k0) f h1mem,
    ← Finset.mul_prod_erase ((Finset.univ.erase k0).erase k1) f h2mem]
  have hconst : ∀ l ∈ ((Finset.univ.erase k0).erase k1).erase k2, f l = c := fun l hl ↦
    hc l (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp hl).2).2).1 (Fin.ext h))
      (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Fin.ext h))
      (fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h))
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_erase_three hm]

private lemma vecContract_eq_of_unique {m n : ℕ} (hm : 0 < m) (A : CubicTensor m n ℝ)
    (x : Fin n → ℝ) (j : Fin n) (idx₀ : Fin m → Fin n) (c : ℝ)
    (h0 : idx₀ ⟨0, hm⟩ = j) (hc : A idx₀ = c)
    (hzero : ∀ idx : Fin m → Fin n, idx ⟨0, hm⟩ = j → idx ≠ idx₀ → A idx = 0) :
    A.vecContract x j = c * ∏ l ∈ Finset.univ.erase ⟨0, hm⟩, x (idx₀ l) := by
  rw [CubicTensor.vecContract_apply_of_pos hm, Finset.sum_eq_single idx₀]
  · simp [h0, hc]
  · intro idx _ hne
    split_ifs with hj
    · rw [hzero idx hj hne, zero_mul]
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ idx₀) h

private lemma exists_pair_p0_branch {m n : ℕ} (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (i₁ i₂ : Fin n) {p : ℕ} (hp : 0 < p) (hne : x i₁ ≠ 0 ∨ x i₂ ≠ 0)
    (h1 : x i₁ * A.vecContract x i₁ = x i₁ ^ p * x i₂)
    (h2 : x i₂ * A.vecContract x i₂ = -2 * (x i₁ ^ p * x i₂)) :
    ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i * A.vecContract x i := by
  by_cases ha : x i₁ = 0
  · have hb : x i₂ ≠ 0 := hne.resolve_left (not_not.mpr ha)
    refine ⟨i₂, hb, ?_⟩
    rw [h2, ha, zero_pow hp.ne', zero_mul, mul_zero]
  · by_cases hsign : 0 ≤ x i₁ ^ p * x i₂
    · exact ⟨i₁, ha, h1 ▸ hsign⟩
    · have hb : x i₂ ≠ 0 := fun hb0 ↦ hsign (by simp [hb0])
      refine ⟨i₂, hb, ?_⟩
      rw [h2]
      linarith

private lemma exists_triple_p0_branch {m n : ℕ} (A : CubicTensor m n ℝ) (x : Fin n → ℝ)
    (i₁ i₂ i₃ : Fin n) {p : ℕ} (hp : 0 < p) (hne : x i₁ ≠ 0 ∨ x i₂ ≠ 0 ∨ x i₃ ≠ 0)
    (h1 : x i₁ * A.vecContract x i₁ = x i₁ ^ p * x i₂ * x i₃)
    (h2 : x i₂ * A.vecContract x i₂ = -2 * (x i₁ ^ p * x i₂ * x i₃))
    (h3 : x i₃ * A.vecContract x i₃ = 4 * (x i₁ ^ p * x i₂ * x i₃)) :
    ∃ i : Fin n, x i ≠ 0 ∧ 0 ≤ x i * A.vecContract x i := by
  by_cases ha : x i₁ = 0
  · have hbc : x i₂ ≠ 0 ∨ x i₃ ≠ 0 := hne.resolve_left (not_not.mpr ha)
    rcases hbc with hb | hc
    · refine ⟨i₂, hb, ?_⟩
      rw [h2, ha, zero_pow hp.ne', zero_mul, zero_mul, mul_zero]
    · refine ⟨i₃, hc, ?_⟩
      rw [h3, ha, zero_pow hp.ne', zero_mul, zero_mul, mul_zero]
  · by_cases hsign : 0 ≤ x i₁ ^ p * x i₂ * x i₃
    · exact ⟨i₁, ha, h1 ▸ hsign⟩
    · have hb : x i₂ ≠ 0 := fun hb0 ↦ hsign (by simp [hb0])
      refine ⟨i₂, hb, ?_⟩
      rw [h2]
      linarith

/-! ### Nonexistence of odd-order P-tensors -/

section OddOrderPTensor
variable {m n : ℕ}

/-- No odd-order real cubic tensor in positive dimension `0 < n` is a $P$-tensor. -/
theorem prop21 (ho : Odd m) (hn : 0 < n) (A : CubicTensor m n ℝ) : ¬ A.IsPTensor :=
  CubicTensor.not_isPTensor_of_odd ho hn A

/-- Existential form: no odd-order $P$-tensor exists in positive dimension `0 < n`. -/
theorem prop21_not_exists (ho : Odd m) (hn : 0 < n) : ¬ ∃ A : CubicTensor m n ℝ, A.IsPTensor :=
  fun ⟨A, hA⟩ ↦ prop21 ho hn A hA

/-- There does not exist an odd-order symmetric $P$-tensor in positive dimension `0 < n`. -/
theorem cor22_symm (ho : Odd m) (hn : 0 < n) :
    ¬ ∃ A : CubicTensor m n ℝ, A.IsSymmetric ∧ A.IsPTensor :=
  fun ⟨A, _, hA⟩ ↦ prop21 ho hn A hA

/-- There does not exist an odd-order non-symmetric $P$-tensor in positive dimension `0 < n`. -/
theorem cor22_nonSymm (ho : Odd m) (hn : 0 < n) :
    ¬ ∃ A : CubicTensor m n ℝ, ¬ A.IsSymmetric ∧ A.IsPTensor :=
  fun ⟨A, _, hA⟩ ↦ prop21 ho hn A hA

end OddOrderPTensor

/-! ### Explicit nonzero non-symmetric P₀-tensor constructions -/

section Prop23Constructions

/-- Explicit even-dimensional (`n = 2 * k`) nonzero non-symmetric $P_0$-tensor of order `m ≥ 2`:
for each `r < k`, the entry at `(r, k + r, r, ..., r)` is `1`, the entry at `(k + r, r, ..., r)` is
`-2`, and all other entries are `0` (zero tensor when `m < 2`). -/
def prop23EvenDimTensor (m k : ℕ) : CubicTensor m (2 * k) ℝ :=
  fun idx ↦
    if hm : 2 ≤ m then
      if (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val < k then
        if ∀ l : Fin m, (idx l).val = if l.val = 1 then
            k + (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
          else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
        then 1 else 0
      else
        if ∀ l : Fin m, (idx l).val = if l.val = 0 then
            (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
          else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val - k
        then -2 else 0
    else 0

/-- Definitional expansion of `prop23EvenDimTensor`. -/
theorem prop23EvenDimTensor_def (m k : ℕ) :
    prop23EvenDimTensor m k = fun idx ↦
      if hm : 2 ≤ m then
        if (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val < k then
          if ∀ l : Fin m, (idx l).val = if l.val = 1 then
              k + (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
            else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
          then 1 else 0
        else
          if ∀ l : Fin m, (idx l).val = if l.val = 0 then
              (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
            else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val - k
          then -2 else 0
      else 0 := rfl

/-- Entry evaluation of `prop23EvenDimTensor`. -/
@[simp, grind =] theorem prop23EvenDimTensor_apply (m k : ℕ) (idx : Fin m → Fin (2 * k)) :
    prop23EvenDimTensor m k idx =
      if hm : 2 ≤ m then
        if (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val < k then
          if ∀ l : Fin m, (idx l).val = if l.val = 1 then
              k + (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
            else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
          then 1 else 0
        else
          if ∀ l : Fin m, (idx l).val = if l.val = 0 then
              (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
            else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val - k
          then -2 else 0
      else 0 := rfl

private lemma prop23EvenDimTensor_apply_of_lt {m k : ℕ} (hm : 2 ≤ m)
    (idx : Fin m → Fin (2 * k)) (hlt : (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val < k) :
    prop23EvenDimTensor m k idx =
      if ∀ l : Fin m, (idx l).val = if l.val = 1 then
          k + (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
        else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
      then 1 else 0 := by
  rw [prop23EvenDimTensor_apply]
  simp only [hm, ↓reduceDIte, hlt, ↓reduceIte]

private lemma prop23EvenDimTensor_apply_of_ge {m k : ℕ} (hm : 2 ≤ m)
    (idx : Fin m → Fin (2 * k)) (hge : k ≤ (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val) :
    prop23EvenDimTensor m k idx =
      if ∀ l : Fin m, (idx l).val = if l.val = 0 then
          (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
        else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val - k
      then -2 else 0 := by
  have hnlt : ¬ (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val < k := Nat.not_lt.mpr hge
  rw [prop23EvenDimTensor_apply]
  simp only [hm, ↓reduceDIte, hnlt, ↓reduceIte]

/-- For `2 ≤ m` and `1 ≤ k`, `prop23EvenDimTensor m k` is nonzero. -/
theorem prop23EvenDimTensor_ne_zero {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    prop23EvenDimTensor m k ≠ 0 := by
  intro h0
  let idx : Fin m → Fin (2 * k) := fun l ↦ if l.val = 1 then ⟨k, by omega⟩ else ⟨0, by omega⟩
  have hval := congrFun h0 idx
  have hlt : (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val < k := by simp [idx]; omega
  have hcond : ∀ l : Fin m, (idx l).val = if l.val = 1 then
      k + (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
    else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val := fun l ↦ by
    by_cases hl : l.val = 1 <;> simp [idx, hl]
  rw [prop23EvenDimTensor_apply_of_lt hm idx hlt, ite_true_eq _ _ hcond, Pi.zero_apply] at hval
  norm_num at hval

/-- For `2 ≤ m` and `1 ≤ k`, `prop23EvenDimTensor m k` is not symmetric. -/
theorem not_isSymmetric_prop23EvenDimTensor {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ¬ (prop23EvenDimTensor m k).IsSymmetric := by
  intro hsymm
  let idx : Fin m → Fin (2 * k) := fun l ↦ if l.val = 1 then ⟨k, by omega⟩ else ⟨0, by omega⟩
  let π : Equiv.Perm (Fin m) := Equiv.swap ⟨0, Nat.zero_lt_two.trans_le hm⟩ ⟨1, hm⟩
  have heq := hsymm π idx
  have hlt : (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val < k := by simp [idx]; omega
  have hcond1 : ∀ l : Fin m, (idx l).val = if l.val = 1 then
      k + (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
    else (idx ⟨0, Nat.zero_lt_two.trans_le hm⟩).val := fun l ↦ by
    by_cases hl : l.val = 1 <;> simp [idx, hl]
  have h0_swap : (idx ∘ π) ⟨0, Nat.zero_lt_two.trans_le hm⟩ = ⟨k, by omega⟩ := by
    simp [idx, π]
  have hge : k ≤ ((idx ∘ π) ⟨0, Nat.zero_lt_two.trans_le hm⟩).val := by rw [h0_swap]
  have hcond2 : ∀ l : Fin m, ((idx ∘ π) l).val = if l.val = 0 then
      ((idx ∘ π) ⟨0, Nat.zero_lt_two.trans_le hm⟩).val
    else ((idx ∘ π) ⟨0, Nat.zero_lt_two.trans_le hm⟩).val - k := fun l ↦ by
    rw [h0_swap]; simp only [Function.comp_apply, Nat.sub_self]
    by_cases hl0 : l = ⟨0, Nat.zero_lt_two.trans_le hm⟩
    · subst hl0; simp [idx, π]
    · by_cases hl1 : l = ⟨1, hm⟩
      · subst hl1; simp [idx, π]
      · have hπl : π l = l := Equiv.swap_apply_of_ne_of_ne hl0 hl1
        have hlv0 : l.val ≠ 0 := fun h ↦ hl0 (Fin.ext h)
        have hlv1 : l.val ≠ 1 := fun h ↦ hl1 (Fin.ext h)
        simp [idx, hπl, hlv0, hlv1]
  rw [prop23EvenDimTensor_apply_of_ge hm (idx ∘ π) hge, ite_true_eq _ _ hcond2,
    prop23EvenDimTensor_apply_of_lt hm idx hlt, ite_true_eq _ _ hcond1] at heq
  norm_num at heq

private lemma vecContract_prop23EvenDimTensor_lt {m k : ℕ} (hm : 2 ≤ m)
    (x : Fin (2 * k) → ℝ) {j : Fin (2 * k)} (hj : j.val < k) :
    x j * (prop23EvenDimTensor m k).vecContract x j =
      x j ^ (m - 1) * x ⟨k + j.val, by omega⟩ := by
  have h0 : 0 < m := Nat.zero_lt_two.trans_le hm
  let idx₀ : Fin m → Fin (2 * k) :=
    fun l ↦ if l.val = 1 then ⟨k + j.val, by omega⟩ else j
  have hidx0 : idx₀ ⟨0, h0⟩ = j := by simp [idx₀]
  have hA0 : prop23EvenDimTensor m k idx₀ = 1 := by
    have hlt : (idx₀ ⟨0, h0⟩).val < k := by simpa [hidx0] using hj
    have hcond : ∀ l : Fin m, (idx₀ l).val = if l.val = 1 then
        k + (idx₀ ⟨0, h0⟩).val else (idx₀ ⟨0, h0⟩).val := fun l ↦ by
      rw [hidx0]; by_cases hl : l.val = 1 <;> simp [idx₀, hl]
    rw [prop23EvenDimTensor_apply_of_lt hm idx₀ hlt, ite_true_eq _ _ hcond]
  have hzero : ∀ idx : Fin m → Fin (2 * k), idx ⟨0, h0⟩ = j → idx ≠ idx₀ →
      prop23EvenDimTensor m k idx = 0 := by
    intro idx hid hne
    have hlt : (idx ⟨0, h0⟩).val < k := by simpa [hid] using hj
    rw [prop23EvenDimTensor_apply_of_lt hm idx hlt]
    split_ifs with hcond
    · exfalso; apply hne; funext l; apply Fin.ext
      have hl := hcond l
      rw [hid] at hl
      dsimp only [idx₀]; split_ifs at hl ⊢ <;> exact hl
    · rfl
  rw [vecContract_eq_of_unique h0 (prop23EvenDimTensor m k) x j idx₀ 1 hidx0 hA0 hzero, one_mul,
    prod_erase_two_const hm (fun l ↦ x (idx₀ l)) (x j) fun l _ hl1 ↦ by simp [idx₀, hl1]]
  have hid1 : idx₀ ⟨1, hm⟩ = ⟨k + j.val, by omega⟩ := by simp [idx₀]
  rw [hid1]
  calc x j * (x ⟨k + j.val, by omega⟩ * x j ^ (m - 2))
      = (x j * x j ^ (m - 2)) * x ⟨k + j.val, by omega⟩ := by ring
    _ = x j ^ (m - 1) * x ⟨k + j.val, by omega⟩ := by
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]

private lemma vecContract_prop23EvenDimTensor_ge {m k : ℕ} (hm : 2 ≤ m)
    (x : Fin (2 * k) → ℝ) {j : Fin (2 * k)} (hj : k ≤ j.val) :
    x j * (prop23EvenDimTensor m k).vecContract x j =
      -2 * (x ⟨j.val - k, by omega⟩ ^ (m - 1) * x j) := by
  have h0 : 0 < m := Nat.zero_lt_two.trans_le hm
  let idx₀ : Fin m → Fin (2 * k) :=
    fun l ↦ if l.val = 0 then j else ⟨j.val - k, by omega⟩
  have hidx0 : idx₀ ⟨0, h0⟩ = j := by simp [idx₀]
  have hA0 : prop23EvenDimTensor m k idx₀ = -2 := by
    have hge : k ≤ (idx₀ ⟨0, h0⟩).val := by rw [hidx0]; exact hj
    have hcond : ∀ l : Fin m, (idx₀ l).val = if l.val = 0 then (idx₀ ⟨0, h0⟩).val
        else (idx₀ ⟨0, h0⟩).val - k := fun l ↦ by
      rw [hidx0]; by_cases hl : l.val = 0 <;> simp [idx₀, hl]
    rw [prop23EvenDimTensor_apply_of_ge hm idx₀ hge, ite_true_eq _ _ hcond]
  have hzero : ∀ idx : Fin m → Fin (2 * k), idx ⟨0, h0⟩ = j → idx ≠ idx₀ →
      prop23EvenDimTensor m k idx = 0 := by
    intro idx hid hne
    have hge : k ≤ (idx ⟨0, h0⟩).val := by rw [hid]; exact hj
    rw [prop23EvenDimTensor_apply_of_ge hm idx hge]
    split_ifs with hcond
    · exfalso; apply hne; funext l; apply Fin.ext
      have hl := hcond l
      rw [hid] at hl
      dsimp only [idx₀]; split_ifs at hl ⊢ <;> exact hl
    · rfl
  rw [vecContract_eq_of_unique h0 (prop23EvenDimTensor m k) x j idx₀ (-2) hidx0 hA0 hzero,
    prod_erase_one_const h0 (fun l ↦ x (idx₀ l)) (x ⟨j.val - k, by omega⟩)
      fun l hl0 ↦ by simp [idx₀, hl0]]
  ring

/-- For every order `2 ≤ m` (even or odd) and every `1 ≤ k`, `prop23EvenDimTensor m k` is a
$P_0$-tensor. -/
theorem isP0Tensor_prop23EvenDimTensor {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (prop23EvenDimTensor m k).IsP0Tensor := by
  rw [CubicTensor.isP0Tensor_iff]
  intro x hx
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hx
  by_cases hjlt : j.val < k
  · let i₁ : Fin (2 * k) := j
    let i₂ : Fin (2 * k) := ⟨k + j.val, by omega⟩
    have h1 : x i₁ * (prop23EvenDimTensor m k).vecContract x i₁ = x i₁ ^ (m - 1) * x i₂ :=
      vecContract_prop23EvenDimTensor_lt hm x hjlt
    have h2 : x i₂ * (prop23EvenDimTensor m k).vecContract x i₂ =
        -2 * (x i₁ ^ (m - 1) * x i₂) := by
      have hi2_ge : k ≤ i₂.val := by simp [i₂]
      have heq : (⟨i₂.val - k, by omega⟩ : Fin (2 * k)) = i₁ :=
        Fin.ext (by simp [i₁, i₂])
      simpa [heq] using vecContract_prop23EvenDimTensor_ge hm x hi2_ge
    exact exists_pair_p0_branch (prop23EvenDimTensor m k) x i₁ i₂ (by omega) (Or.inl hj) h1 h2
  · have hjge : k ≤ j.val := Nat.le_of_not_lt hjlt
    let i₁ : Fin (2 * k) := ⟨j.val - k, by omega⟩
    let i₂ : Fin (2 * k) := j
    have hi1_lt : i₁.val < k := by dsimp [i₁]; omega
    have h1 : x i₁ * (prop23EvenDimTensor m k).vecContract x i₁ = x i₁ ^ (m - 1) * x i₂ := by
      have heq : (⟨k + i₁.val, by omega⟩ : Fin (2 * k)) = i₂ :=
        Fin.ext (by dsimp [i₁, i₂]; omega)
      simpa [heq] using vecContract_prop23EvenDimTensor_lt hm x hi1_lt
    have h2 : x i₂ * (prop23EvenDimTensor m k).vecContract x i₂ =
        -2 * (x i₁ ^ (m - 1) * x i₂) :=
      vecContract_prop23EvenDimTensor_ge hm x hjge
    exact exists_pair_p0_branch (prop23EvenDimTensor m k) x i₁ i₂ (by omega) (Or.inr hj) h1 h2

/-- Explicit odd-dimensional (`n = 2 * k + 1`) nonzero non-symmetric $P_0$-tensor of order
`m ≥ 3`: for `r < k - 1`, `a_{r, k+r, r, ..., r} = 1` and `a_{k+r, r, r, ..., r} = -2`;
additionally `a_{k-1, 2k-1, 2k, k-1, ..., k-1} = 1`, `a_{2k-1, 2k, k-1, ..., k-1} = -2`,
`a_{2k, 2k-1, k-1, ..., k-1} = 4`, and all other entries are `0` (zero tensor when `m < 3` or
`k = 0`). -/
def prop23OddDimTensor (m k : ℕ) : CubicTensor m (2 * k + 1) ℝ :=
  fun idx ↦
    if hm : 3 ≤ m then
      if 1 ≤ k then
        if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1 then
          if ∀ l : Fin m, (idx l).val = if l.val = 1 then
              k + (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
            else (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
          then 1 else 0
        else if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = k - 1 then
          if ∀ l : Fin m, (idx l).val = if l.val = 1 then 2 * k - 1
            else if l.val = 2 then 2 * k else k - 1
          then 1 else 0
        else if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < 2 * k - 1 then
          if ∀ l : Fin m, (idx l).val = if l.val = 0 then
              (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
            else (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val - k
          then -2 else 0
        else if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = 2 * k - 1 then
          if ∀ l : Fin m, (idx l).val = if l.val = 0 then 2 * k - 1
            else if l.val = 1 then 2 * k else k - 1
          then -2 else 0
        else
          if ∀ l : Fin m, (idx l).val = if l.val = 0 then 2 * k
            else if l.val = 1 then 2 * k - 1 else k - 1
          then 4 else 0
      else 0
    else 0

/-- Definitional expansion of `prop23OddDimTensor`. -/
theorem prop23OddDimTensor_def (m k : ℕ) :
    prop23OddDimTensor m k = fun idx ↦
      if hm : 3 ≤ m then
        if 1 ≤ k then
          if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1 then
            if ∀ l : Fin m, (idx l).val = if l.val = 1 then
                k + (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
              else (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
            then 1 else 0
          else if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = k - 1 then
            if ∀ l : Fin m, (idx l).val = if l.val = 1 then 2 * k - 1
              else if l.val = 2 then 2 * k else k - 1
            then 1 else 0
          else if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < 2 * k - 1 then
            if ∀ l : Fin m, (idx l).val = if l.val = 0 then
                (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
              else (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val - k
            then -2 else 0
          else if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = 2 * k - 1 then
            if ∀ l : Fin m, (idx l).val = if l.val = 0 then 2 * k - 1
              else if l.val = 1 then 2 * k else k - 1
            then -2 else 0
          else
            if ∀ l : Fin m, (idx l).val = if l.val = 0 then 2 * k
              else if l.val = 1 then 2 * k - 1 else k - 1
            then 4 else 0
        else 0
      else 0 := rfl

/-- Entry evaluation of `prop23OddDimTensor`. -/
@[simp, grind =] theorem prop23OddDimTensor_apply (m k : ℕ)
    (idx : Fin m → Fin (2 * k + 1)) :
    prop23OddDimTensor m k idx =
      if hm : 3 ≤ m then
        if 1 ≤ k then
          if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1 then
            if ∀ l : Fin m, (idx l).val = if l.val = 1 then
                k + (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
              else (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
            then 1 else 0
          else if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = k - 1 then
            if ∀ l : Fin m, (idx l).val = if l.val = 1 then 2 * k - 1
              else if l.val = 2 then 2 * k else k - 1
            then 1 else 0
          else if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < 2 * k - 1 then
            if ∀ l : Fin m, (idx l).val = if l.val = 0 then
                (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
              else (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val - k
            then -2 else 0
          else if (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = 2 * k - 1 then
            if ∀ l : Fin m, (idx l).val = if l.val = 0 then 2 * k - 1
              else if l.val = 1 then 2 * k else k - 1
            then -2 else 0
          else
            if ∀ l : Fin m, (idx l).val = if l.val = 0 then 2 * k
              else if l.val = 1 then 2 * k - 1 else k - 1
            then 4 else 0
        else 0
      else 0 := rfl

private lemma prop23OddDimTensor_apply_of_lt {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (idx : Fin m → Fin (2 * k + 1))
    (h0 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1) :
    prop23OddDimTensor m k idx =
      if ∀ l : Fin m, (idx l).val = if l.val = 1 then
          k + (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
        else (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
      then 1 else 0 := by
  rw [prop23OddDimTensor_apply]
  simp only [hm, ↓reduceDIte, hk, ↓reduceIte, h0]

private lemma prop23OddDimTensor_apply_of_k_sub_one {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (idx : Fin m → Fin (2 * k + 1))
    (h0 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = k - 1) :
    prop23OddDimTensor m k idx =
      if ∀ l : Fin m, (idx l).val = if l.val = 1 then 2 * k - 1
        else if l.val = 2 then 2 * k else k - 1
      then 1 else 0 := by
  have hn1 : ¬ (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1 := by omega
  rw [prop23OddDimTensor_apply]
  simp only [hm, ↓reduceDIte, hk, ↓reduceIte, hn1]
  simp only [h0, ↓reduceIte]

private lemma prop23OddDimTensor_apply_of_mid {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (idx : Fin m → Fin (2 * k + 1))
    (hlo : k ≤ (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val)
    (hhi : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < 2 * k - 1) :
    prop23OddDimTensor m k idx =
      if ∀ l : Fin m, (idx l).val = if l.val = 0 then
          (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
        else (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val - k
      then -2 else 0 := by
  have hn1 : ¬ (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1 := by omega
  have hn2 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val ≠ k - 1 := by omega
  rw [prop23OddDimTensor_apply]
  simp only [hm, ↓reduceDIte, hk, ↓reduceIte, hn1, hn2, hhi]

private lemma prop23OddDimTensor_apply_of_two_k_sub_one {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (idx : Fin m → Fin (2 * k + 1))
    (h0 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = 2 * k - 1) :
    prop23OddDimTensor m k idx =
      if ∀ l : Fin m, (idx l).val = if l.val = 0 then 2 * k - 1
        else if l.val = 1 then 2 * k else k - 1
      then -2 else 0 := by
  have hn1 : ¬ (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1 := by omega
  have hn2 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val ≠ k - 1 := by omega
  have hn3 : ¬ (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < 2 * k - 1 := by omega
  rw [prop23OddDimTensor_apply]
  simp only [hm, ↓reduceDIte, hk, ↓reduceIte, hn1, hn2, hn3]
  simp only [h0, ↓reduceIte]

private lemma prop23OddDimTensor_apply_of_two_k {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (idx : Fin m → Fin (2 * k + 1))
    (h0 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = 2 * k) :
    prop23OddDimTensor m k idx =
      if ∀ l : Fin m, (idx l).val = if l.val = 0 then 2 * k
        else if l.val = 1 then 2 * k - 1 else k - 1
      then 4 else 0 := by
  have hn1 : ¬ (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1 := by omega
  have hn2 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val ≠ k - 1 := by omega
  have hn3 : ¬ (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < 2 * k - 1 := by omega
  have hn4 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val ≠ 2 * k - 1 := by omega
  rw [prop23OddDimTensor_apply]
  simp only [hm, ↓reduceDIte, hk, ↓reduceIte, hn1, hn2, hn3, hn4]

/-- For `3 ≤ m` and `1 ≤ k`, `prop23OddDimTensor m k` is nonzero. -/
theorem prop23OddDimTensor_ne_zero {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) :
    prop23OddDimTensor m k ≠ 0 := by
  intro h0
  let idx : Fin m → Fin (2 * k + 1) := fun l ↦
    if l.val = 1 then ⟨2 * k - 1, by omega⟩
    else if l.val = 2 then ⟨2 * k, by omega⟩
    else ⟨k - 1, by omega⟩
  have hval := congrFun h0 idx
  have heq : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = k - 1 := by simp [idx]
  have hcond : ∀ l : Fin m, (idx l).val = if l.val = 1 then 2 * k - 1
      else if l.val = 2 then 2 * k else k - 1 := fun l ↦ by
    by_cases h1 : l.val = 1
    · simp [idx, h1]
    · by_cases h2 : l.val = 2 <;> simp [idx, h1, h2]
  rw [prop23OddDimTensor_apply_of_k_sub_one hm hk idx heq, ite_true_eq _ _ hcond,
    Pi.zero_apply] at hval
  norm_num at hval

/-- For `3 ≤ m` and `1 ≤ k`, `prop23OddDimTensor m k` is not symmetric. -/
theorem not_isSymmetric_prop23OddDimTensor {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) :
    ¬ (prop23OddDimTensor m k).IsSymmetric := by
  intro hsymm
  let idx : Fin m → Fin (2 * k + 1) := fun l ↦
    if l.val = 1 then ⟨2 * k - 1, by omega⟩
    else if l.val = 2 then ⟨2 * k, by omega⟩
    else ⟨k - 1, by omega⟩
  let k0 : Fin m := ⟨0, (by decide : 0 < 3).trans_le hm⟩
  let k1 : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩
  let k2 : Fin m := ⟨2, hm⟩
  let π : Equiv.Perm (Fin m) := Equiv.swap k1 k2
  have heq := hsymm π idx
  have heq0 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = k - 1 := by simp [idx]
  have hcond1 : ∀ l : Fin m, (idx l).val = if l.val = 1 then 2 * k - 1
      else if l.val = 2 then 2 * k else k - 1 := fun l ↦ by
    by_cases h1 : l.val = 1
    · simp [idx, h1]
    · by_cases h2 : l.val = 2 <;> simp [idx, h1, h2]
  have heq0' : ((idx ∘ π) ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = k - 1 := by
    have hk01 : k0 ≠ k1 := Fin.ne_of_val_ne (by simp [k0, k1])
    have hk02 : k0 ≠ k2 := Fin.ne_of_val_ne (by simp [k0, k2])
    change (idx (π k0)).val = k - 1
    rw [Equiv.swap_apply_of_ne_of_ne hk01 hk02]
    simp [idx, k0]
  have hnot : ¬ ∀ l : Fin m, ((idx ∘ π) l).val = if l.val = 1 then 2 * k - 1
      else if l.val = 2 then 2 * k else k - 1 := by
    intro h
    have h1 := h k1
    simp only [Function.comp_apply, π, Equiv.swap_apply_left, k1, k2, idx, Fin.val_mk,
      (by decide : (2 : ℕ) ≠ 1), ↓reduceIte] at h1
    omega
  rw [prop23OddDimTensor_apply_of_k_sub_one hm hk (idx ∘ π) heq0', ite_false_eq _ _ hnot,
    prop23OddDimTensor_apply_of_k_sub_one hm hk idx heq0, ite_true_eq _ _ hcond1] at heq
  norm_num at heq

private lemma vecContract_prop23OddDimTensor_lt {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (x : Fin (2 * k + 1) → ℝ) {j : Fin (2 * k + 1)} (hj : j.val < k - 1) :
    x j * (prop23OddDimTensor m k).vecContract x j =
      x j ^ (m - 1) * x ⟨k + j.val, by omega⟩ := by
  have h0 : 0 < m := (by decide : 0 < 3).trans_le hm
  have hm2 : 2 ≤ m := by omega
  let idx₀ : Fin m → Fin (2 * k + 1) :=
    fun l ↦ if l.val = 1 then ⟨k + j.val, by omega⟩ else j
  have hidx0 : idx₀ ⟨0, h0⟩ = j := by simp [idx₀]
  have hA0 : prop23OddDimTensor m k idx₀ = 1 := by
    have hlt : (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1 := by
      simpa [hidx0] using hj
    have hcond : ∀ l : Fin m, (idx₀ l).val = if l.val = 1 then
        k + (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
      else (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val := fun l ↦ by
      change (idx₀ l).val = if l.val = 1 then k + (idx₀ ⟨0, h0⟩).val else (idx₀ ⟨0, h0⟩).val
      rw [hidx0]; by_cases hl : l.val = 1 <;> simp [idx₀, hl]
    rw [prop23OddDimTensor_apply_of_lt hm hk idx₀ hlt, ite_true_eq _ _ hcond]
  have hzero : ∀ idx : Fin m → Fin (2 * k + 1), idx ⟨0, h0⟩ = j → idx ≠ idx₀ →
      prop23OddDimTensor m k idx = 0 := by
    intro idx hid hne
    have hlt : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < k - 1 := by
      change (idx ⟨0, h0⟩).val < k - 1; rw [hid]; exact hj
    rw [prop23OddDimTensor_apply_of_lt hm hk idx hlt]
    split_ifs with hcond
    · exfalso; apply hne; funext l; apply Fin.ext
      have hl := hcond l
      change (idx l).val = if l.val = 1 then k + (idx ⟨0, h0⟩).val else (idx ⟨0, h0⟩).val at hl
      rw [hid] at hl
      dsimp only [idx₀]; split_ifs at hl ⊢ <;> exact hl
    · rfl
  rw [vecContract_eq_of_unique h0 (prop23OddDimTensor m k) x j idx₀ 1 hidx0 hA0 hzero, one_mul,
    prod_erase_two_const hm2 (fun l ↦ x (idx₀ l)) (x j) fun l _ hl1 ↦ by simp [idx₀, hl1]]
  have hid1 : idx₀ ⟨1, hm2⟩ = ⟨k + j.val, by omega⟩ := by simp [idx₀]
  rw [hid1]
  calc x j * (x ⟨k + j.val, by omega⟩ * x j ^ (m - 2))
      = (x j * x j ^ (m - 2)) * x ⟨k + j.val, by omega⟩ := by ring
    _ = x j ^ (m - 1) * x ⟨k + j.val, by omega⟩ := by
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]

private lemma vecContract_prop23OddDimTensor_mid {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (x : Fin (2 * k + 1) → ℝ) {j : Fin (2 * k + 1)} (hj1 : k ≤ j.val)
    (hj2 : j.val < 2 * k - 1) :
    x j * (prop23OddDimTensor m k).vecContract x j =
      -2 * (x ⟨j.val - k, by omega⟩ ^ (m - 1) * x j) := by
  have h0 : 0 < m := (by decide : 0 < 3).trans_le hm
  let idx₀ : Fin m → Fin (2 * k + 1) :=
    fun l ↦ if l.val = 0 then j else ⟨j.val - k, by omega⟩
  have hidx0 : idx₀ ⟨0, h0⟩ = j := by simp [idx₀]
  have hA0 : prop23OddDimTensor m k idx₀ = -2 := by
    have hlo : k ≤ (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val := by
      change k ≤ (idx₀ ⟨0, h0⟩).val; rw [hidx0]; exact hj1
    have hhi : (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < 2 * k - 1 := by
      change (idx₀ ⟨0, h0⟩).val < 2 * k - 1; rw [hidx0]; exact hj2
    have hcond : ∀ l : Fin m, (idx₀ l).val = if l.val = 0 then
        (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val
      else (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val - k := fun l ↦ by
      change (idx₀ l).val = if l.val = 0 then (idx₀ ⟨0, h0⟩).val else (idx₀ ⟨0, h0⟩).val - k
      rw [hidx0]; by_cases hl : l.val = 0 <;> simp [idx₀, hl]
    rw [prop23OddDimTensor_apply_of_mid hm hk idx₀ hlo hhi, ite_true_eq _ _ hcond]
  have hzero : ∀ idx : Fin m → Fin (2 * k + 1), idx ⟨0, h0⟩ = j → idx ≠ idx₀ →
      prop23OddDimTensor m k idx = 0 := by
    intro idx hid hne
    have hlo : k ≤ (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val := by
      change k ≤ (idx ⟨0, h0⟩).val; rw [hid]; exact hj1
    have hhi : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val < 2 * k - 1 := by
      change (idx ⟨0, h0⟩).val < 2 * k - 1; rw [hid]; exact hj2
    rw [prop23OddDimTensor_apply_of_mid hm hk idx hlo hhi]
    split_ifs with hcond
    · exfalso; apply hne; funext l; apply Fin.ext
      have hl := hcond l
      change (idx l).val = if l.val = 0 then (idx ⟨0, h0⟩).val else (idx ⟨0, h0⟩).val - k at hl
      rw [hid] at hl
      dsimp only [idx₀]; split_ifs at hl ⊢ <;> exact hl
    · rfl
  rw [vecContract_eq_of_unique h0 (prop23OddDimTensor m k) x j idx₀ (-2) hidx0 hA0 hzero,
    prod_erase_one_const h0 (fun l ↦ x (idx₀ l)) (x ⟨j.val - k, by omega⟩)
      fun l hl0 ↦ by simp [idx₀, hl0]]
  ring

private lemma vecContract_prop23OddDimTensor_k_sub_one {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (x : Fin (2 * k + 1) → ℝ) :
    x ⟨k - 1, by omega⟩ * (prop23OddDimTensor m k).vecContract x ⟨k - 1, by omega⟩ =
      x ⟨k - 1, by omega⟩ ^ (m - 2) * x ⟨2 * k - 1, by omega⟩ * x ⟨2 * k, by omega⟩ := by
  have h0 : 0 < m := (by decide : 0 < 3).trans_le hm
  let k0 : Fin m := ⟨0, h0⟩
  let k1 : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩
  let k2 : Fin m := ⟨2, hm⟩
  let j : Fin (2 * k + 1) := ⟨k - 1, by omega⟩
  let idx₀ : Fin m → Fin (2 * k + 1) := fun l ↦
    if l.val = 1 then ⟨2 * k - 1, by omega⟩
    else if l.val = 2 then ⟨2 * k, by omega⟩
    else ⟨k - 1, by omega⟩
  have hidx0 : idx₀ k0 = j := by simp [idx₀, k0, j]
  have hA0 : prop23OddDimTensor m k idx₀ = 1 := by
    have heq : (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = k - 1 := by
      change (idx₀ k0).val = k - 1; rw [hidx0]
    have hcond : ∀ l : Fin m, (idx₀ l).val = if l.val = 1 then 2 * k - 1
        else if l.val = 2 then 2 * k else k - 1 := fun l ↦ by
      by_cases h1 : l.val = 1
      · simp [idx₀, h1]
      · by_cases h2 : l.val = 2 <;> simp [idx₀, h1, h2]
    rw [prop23OddDimTensor_apply_of_k_sub_one hm hk idx₀ heq, ite_true_eq _ _ hcond]
  have hzero : ∀ idx : Fin m → Fin (2 * k + 1), idx k0 = j → idx ≠ idx₀ →
      prop23OddDimTensor m k idx = 0 := by
    intro idx hid hne
    have heq : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = k - 1 := by
      change (idx k0).val = k - 1; rw [hid]
    rw [prop23OddDimTensor_apply_of_k_sub_one hm hk idx heq]
    split_ifs with hcond
    · exfalso; apply hne; funext l; apply Fin.ext
      have hl := hcond l
      dsimp only [idx₀]; split_ifs at hl ⊢ <;> exact hl
    · rfl
  rw [vecContract_eq_of_unique h0 (prop23OddDimTensor m k) x j idx₀ 1 hidx0 hA0 hzero, one_mul,
    prod_erase_three_const hm (fun l ↦ x (idx₀ l)) (x j)
      fun l _ hl1 hl2 ↦ by simp [idx₀, hl1, hl2, j]]
  have hid1 : idx₀ k1 = ⟨2 * k - 1, by omega⟩ := by simp [idx₀, k1]
  have hid2 : idx₀ k2 = ⟨2 * k, by omega⟩ := by simp [idx₀, k2]
  change x j * (x (idx₀ k1) * (x (idx₀ k2) * x j ^ (m - 3))) = _
  rw [hid1, hid2]
  calc x j * (x ⟨2 * k - 1, by omega⟩ * (x ⟨2 * k, by omega⟩ * x j ^ (m - 3)))
      = (x j * x j ^ (m - 3)) * x ⟨2 * k - 1, by omega⟩ * x ⟨2 * k, by omega⟩ := by ring
    _ = x j ^ (m - 2) * x ⟨2 * k - 1, by omega⟩ * x ⟨2 * k, by omega⟩ := by
        rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]

private lemma vecContract_prop23OddDimTensor_two_k_sub_one {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (x : Fin (2 * k + 1) → ℝ) :
    x ⟨2 * k - 1, by omega⟩ * (prop23OddDimTensor m k).vecContract x ⟨2 * k - 1, by omega⟩ =
      -2 * (x ⟨k - 1, by omega⟩ ^ (m - 2) * x ⟨2 * k - 1, by omega⟩ * x ⟨2 * k, by omega⟩) := by
  have h0 : 0 < m := (by decide : 0 < 3).trans_le hm
  have hm2 : 2 ≤ m := by omega
  let k0 : Fin m := ⟨0, h0⟩
  let j : Fin (2 * k + 1) := ⟨2 * k - 1, by omega⟩
  let idx₀ : Fin m → Fin (2 * k + 1) := fun l ↦
    if l.val = 0 then ⟨2 * k - 1, by omega⟩
    else if l.val = 1 then ⟨2 * k, by omega⟩
    else ⟨k - 1, by omega⟩
  have hidx0 : idx₀ k0 = j := by simp [idx₀, k0, j]
  have hA0 : prop23OddDimTensor m k idx₀ = -2 := by
    have heq4 : (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = 2 * k - 1 := by
      change (idx₀ k0).val = 2 * k - 1; rw [hidx0]
    have hcond : ∀ l : Fin m, (idx₀ l).val = if l.val = 0 then 2 * k - 1
        else if l.val = 1 then 2 * k else k - 1 := fun l ↦ by
      by_cases h0l : l.val = 0
      · simp [idx₀, h0l]
      · by_cases h1l : l.val = 1 <;> simp [idx₀, h0l, h1l]
    rw [prop23OddDimTensor_apply_of_two_k_sub_one hm hk idx₀ heq4, ite_true_eq _ _ hcond]
  have hzero : ∀ idx : Fin m → Fin (2 * k + 1), idx k0 = j → idx ≠ idx₀ →
      prop23OddDimTensor m k idx = 0 := by
    intro idx hid hne
    have heq4 : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = 2 * k - 1 := by
      change (idx k0).val = 2 * k - 1; rw [hid]
    rw [prop23OddDimTensor_apply_of_two_k_sub_one hm hk idx heq4]
    split_ifs with hcond
    · exfalso; apply hne; funext l; apply Fin.ext
      have hl := hcond l
      dsimp only [idx₀]; split_ifs at hl ⊢ <;> exact hl
    · rfl
  rw [vecContract_eq_of_unique h0 (prop23OddDimTensor m k) x j idx₀ (-2) hidx0 hA0 hzero,
    prod_erase_two_const hm2 (fun l ↦ x (idx₀ l)) (x ⟨k - 1, by omega⟩)
      fun l hl0 hl1 ↦ by simp [idx₀, hl0, hl1]]
  have hid1 : idx₀ ⟨1, hm2⟩ = ⟨2 * k, by omega⟩ := by simp [idx₀]
  rw [hid1]
  ring

private lemma vecContract_prop23OddDimTensor_two_k {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (x : Fin (2 * k + 1) → ℝ) :
    x ⟨2 * k, by omega⟩ * (prop23OddDimTensor m k).vecContract x ⟨2 * k, by omega⟩ =
      4 * (x ⟨k - 1, by omega⟩ ^ (m - 2) * x ⟨2 * k - 1, by omega⟩ * x ⟨2 * k, by omega⟩) := by
  have h0 : 0 < m := (by decide : 0 < 3).trans_le hm
  have hm2 : 2 ≤ m := by omega
  let k0 : Fin m := ⟨0, h0⟩
  let j : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
  let idx₀ : Fin m → Fin (2 * k + 1) := fun l ↦
    if l.val = 0 then ⟨2 * k, by omega⟩
    else if l.val = 1 then ⟨2 * k - 1, by omega⟩
    else ⟨k - 1, by omega⟩
  have hidx0 : idx₀ k0 = j := by simp [idx₀, k0, j]
  have hA0 : prop23OddDimTensor m k idx₀ = 4 := by
    have heq : (idx₀ ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = 2 * k := by
      change (idx₀ k0).val = 2 * k; rw [hidx0]
    have hcond : ∀ l : Fin m, (idx₀ l).val = if l.val = 0 then 2 * k
        else if l.val = 1 then 2 * k - 1 else k - 1 := fun l ↦ by
      by_cases h0l : l.val = 0
      · simp [idx₀, h0l]
      · by_cases h1l : l.val = 1 <;> simp [idx₀, h0l, h1l]
    rw [prop23OddDimTensor_apply_of_two_k hm hk idx₀ heq, ite_true_eq _ _ hcond]
  have hzero : ∀ idx : Fin m → Fin (2 * k + 1), idx k0 = j → idx ≠ idx₀ →
      prop23OddDimTensor m k idx = 0 := by
    intro idx hid hne
    have heq : (idx ⟨0, (by decide : 0 < 3).trans_le hm⟩).val = 2 * k := by
      change (idx k0).val = 2 * k; rw [hid]
    rw [prop23OddDimTensor_apply_of_two_k hm hk idx heq]
    split_ifs with hcond
    · exfalso; apply hne; funext l; apply Fin.ext
      have hl := hcond l
      dsimp only [idx₀]; split_ifs at hl ⊢ <;> exact hl
    · rfl
  rw [vecContract_eq_of_unique h0 (prop23OddDimTensor m k) x j idx₀ 4 hidx0 hA0 hzero,
    prod_erase_two_const hm2 (fun l ↦ x (idx₀ l)) (x ⟨k - 1, by omega⟩)
      fun l hl0 hl1 ↦ by simp [idx₀, hl0, hl1]]
  have hid1 : idx₀ ⟨1, hm2⟩ = ⟨2 * k - 1, by omega⟩ := by simp [idx₀]
  rw [hid1]
  ring

/-- For every order `3 ≤ m` (even or odd) and every `1 ≤ k`, `prop23OddDimTensor m k` is a
$P_0$-tensor. -/
theorem isP0Tensor_prop23OddDimTensor {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k) :
    (prop23OddDimTensor m k).IsP0Tensor := by
  rw [CubicTensor.isP0Tensor_iff]
  intro x hx
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hx
  by_cases hj1 : j.val < k - 1
  · let i₁ : Fin (2 * k + 1) := j
    let i₂ : Fin (2 * k + 1) := ⟨k + j.val, by omega⟩
    have h1 : x i₁ * (prop23OddDimTensor m k).vecContract x i₁ = x i₁ ^ (m - 1) * x i₂ :=
      vecContract_prop23OddDimTensor_lt hm hk x hj1
    have h2 : x i₂ * (prop23OddDimTensor m k).vecContract x i₂ =
        -2 * (x i₁ ^ (m - 1) * x i₂) := by
      have heq : (⟨i₂.val - k, by omega⟩ : Fin (2 * k + 1)) = i₁ :=
        Fin.ext (by simp [i₁, i₂])
      simpa [heq] using
        vecContract_prop23OddDimTensor_mid hm hk x (j := i₂) (by simp [i₂]) (by simp [i₂]; omega)
    exact exists_pair_p0_branch (prop23OddDimTensor m k) x i₁ i₂ (by omega) (Or.inl hj) h1 h2
  · by_cases hj2 : k ≤ j.val ∧ j.val < 2 * k - 1
    · let i₁ : Fin (2 * k + 1) := ⟨j.val - k, by omega⟩
      let i₂ : Fin (2 * k + 1) := j
      have hi1_lt : i₁.val < k - 1 := by dsimp [i₁]; omega
      have h1 : x i₁ * (prop23OddDimTensor m k).vecContract x i₁ = x i₁ ^ (m - 1) * x i₂ := by
        have heq : (⟨k + i₁.val, by omega⟩ : Fin (2 * k + 1)) = i₂ :=
          Fin.ext (by dsimp [i₁, i₂]; omega)
        simpa [heq] using vecContract_prop23OddDimTensor_lt hm hk x hi1_lt
      have h2 : x i₂ * (prop23OddDimTensor m k).vecContract x i₂ =
          -2 * (x i₁ ^ (m - 1) * x i₂) :=
        vecContract_prop23OddDimTensor_mid hm hk x hj2.1 hj2.2
      exact exists_pair_p0_branch (prop23OddDimTensor m k) x i₁ i₂ (by omega) (Or.inr hj) h1 h2
    · let i₁ : Fin (2 * k + 1) := ⟨k - 1, by omega⟩
      let i₂ : Fin (2 * k + 1) := ⟨2 * k - 1, by omega⟩
      let i₃ : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
      have hmem : j = i₁ ∨ j = i₂ ∨ j = i₃ := by
        have hjlt := j.isLt
        rcases (by omega : j.val = k - 1 ∨ j.val = 2 * k - 1 ∨ j.val = 2 * k) with
          h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have hne : x i₁ ≠ 0 ∨ x i₂ ≠ 0 ∨ x i₃ ≠ 0 := by
        rcases hmem with h | h | h
        · exact Or.inl (h ▸ hj)
        · exact Or.inr (Or.inl (h ▸ hj))
        · exact Or.inr (Or.inr (h ▸ hj))
      exact exists_triple_p0_branch (prop23OddDimTensor m k) x i₁ i₂ i₃ (by omega) hne
        (vecContract_prop23OddDimTensor_k_sub_one hm hk x)
        (vecContract_prop23OddDimTensor_two_k_sub_one hm hk x)
        (vecContract_prop23OddDimTensor_two_k hm hk x)

end Prop23Constructions

/-! ### Existence of odd-order and even-order nonzero non-symmetric P₀-tensors -/

section ExistenceResults

/-- For every odd order `3 ≤ m` and dimension `2 ≤ n`, there exists a nonzero non-symmetric
$P_0$-tensor. -/
theorem prop23_forall (m n : ℕ) (ho : Odd m) (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ∃ A : CubicTensor m n ℝ, A ≠ 0 ∧ ¬ A.IsSymmetric ∧ A.IsP0Tensor := by
  rcases ho with ⟨r, rfl⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hnk : n = 2 * k := by omega
    subst hnk
    have hk1 : 1 ≤ k := by omega
    exact ⟨prop23EvenDimTensor (2 * r + 1) k, prop23EvenDimTensor_ne_zero (by omega) hk1,
      not_isSymmetric_prop23EvenDimTensor (by omega) hk1,
      isP0Tensor_prop23EvenDimTensor (by omega) hk1⟩
  · have hnk : n = 2 * k + 1 := by omega
    subst hnk
    have hk1 : 1 ≤ k := by omega
    exact ⟨prop23OddDimTensor (2 * r + 1) k, prop23OddDimTensor_ne_zero (by omega) hk1,
      not_isSymmetric_prop23OddDimTensor (by omega) hk1,
      isP0Tensor_prop23OddDimTensor (by omega) hk1⟩

/-- There exists an odd-order nonzero non-symmetric $P_0$-tensor. -/
theorem prop23 :
    ∃ (m n : ℕ) (A : CubicTensor m n ℝ), Odd m ∧ A ≠ 0 ∧ ¬ A.IsSymmetric ∧ A.IsP0Tensor := by
  obtain ⟨A, hnz, hns, hp0⟩ := prop23_forall 3 2 (by decide) (le_refl 3) (le_refl 2)
  exact ⟨3, 2, A, by decide, hnz, hns, hp0⟩

/-- For every even order `2 ≤ m` and even dimension `2 ≤ n`, there exists a nonzero non-symmetric
$P_0$-tensor. -/
theorem rem24_even_dim (m n : ℕ) (he : Even m) (hm : 2 ≤ m) (hen : Even n) (hn : 2 ≤ n) :
    ∃ A : CubicTensor m n ℝ, A ≠ 0 ∧ ¬ A.IsSymmetric ∧ A.IsP0Tensor := by
  rcases he with ⟨r, rfl⟩
  rcases hen with ⟨k, hk⟩
  have hnk : n = 2 * k := by omega
  subst hnk
  have hk1 : 1 ≤ k := by omega
  exact ⟨prop23EvenDimTensor (r + r) k, prop23EvenDimTensor_ne_zero hm hk1,
    not_isSymmetric_prop23EvenDimTensor hm hk1, isP0Tensor_prop23EvenDimTensor hm hk1⟩

/-- For every even order `4 ≤ m` and dimension `2 ≤ n`, there exists a nonzero non-symmetric
$P_0$-tensor. -/
theorem rem24_four_le (m n : ℕ) (he : Even m) (hm : 4 ≤ m) (hn : 2 ≤ n) :
    ∃ A : CubicTensor m n ℝ, A ≠ 0 ∧ ¬ A.IsSymmetric ∧ A.IsP0Tensor := by
  rcases he with ⟨r, rfl⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hnk : n = 2 * k := by omega
    subst hnk
    have hk1 : 1 ≤ k := by omega
    exact ⟨prop23EvenDimTensor (r + r) k, prop23EvenDimTensor_ne_zero (by omega) hk1,
      not_isSymmetric_prop23EvenDimTensor (by omega) hk1,
      isP0Tensor_prop23EvenDimTensor (by omega) hk1⟩
  · have hnk : n = 2 * k + 1 := by omega
    subst hnk
    have hk1 : 1 ≤ k := by omega
    exact ⟨prop23OddDimTensor (r + r) k, prop23OddDimTensor_ne_zero (by omega) hk1,
      not_isSymmetric_prop23OddDimTensor (by omega) hk1,
      isP0Tensor_prop23OddDimTensor (by omega) hk1⟩

/-- There exists an even-order (`0 < m`) nonzero non-symmetric $P_0$-tensor. -/
theorem rem24 :
    ∃ (m n : ℕ) (A : CubicTensor m n ℝ),
      Even m ∧ 0 < m ∧ A ≠ 0 ∧ ¬ A.IsSymmetric ∧ A.IsP0Tensor := by
  obtain ⟨A, hnz, hns, hp0⟩ := rem24_even_dim 2 2 (by decide) (le_refl 2) (by decide) (le_refl 2)
  exact ⟨2, 2, A, by decide, by decide, hnz, hns, hp0⟩

end ExistenceResults

end Papers.arxiv_1405_1288
