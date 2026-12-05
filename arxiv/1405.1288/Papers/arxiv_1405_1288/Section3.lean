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
# Section 3: Relationship Between $B$ ($B_0$) and $P$ ($P_0$) Tensors

Formalization of Section 3 of Pingzhi Yuan and Lihua You, *Some remarks on $P$, $P_0$, $B$ and $B_0$
tensors* (`arXiv:1405.1288v1`).

## Main declarations

* `Papers.arxiv_1405_1288.prop31Tensor`: explicit family of even-order (`4 ≤ m`, `3 ≤ n`)
  non-symmetric tensors parameterized by `h` and `b`, yielding non-symmetric $B$-tensors
  (`b = -1 / 2`) and $B_0$-tensors (`b = -1`) that fail to be $P_0$-tensors (and hence $P$-tensors)
  for sufficiently large `h`.
* `Papers.arxiv_1405_1288.prop31_b`, `Papers.arxiv_1405_1288.prop31_b0`: for every even
  `4 ≤ m` and `3 ≤ n`, there exists a non-symmetric $B$-tensor (resp. $B_0$-tensor) that is
  neither a $P_0$-tensor nor a $P$-tensor.
* `Papers.arxiv_1405_1288.rem32_order_two_b`, `Papers.arxiv_1405_1288.rem32_order_two_b0`,
  `Papers.arxiv_1405_1288.rem32_three_le`: contrast between order `m = 2` (every $B$/$B_0$
  matrix is a $P$/$P_0$ tensor) and orders `m ≥ 3` (where $B$-tensors need not be $P_0$-tensors
  for either parity).
* `Papers.arxiv_1405_1288.thm33_b`, `Papers.arxiv_1405_1288.thm33_b0`: Theorem 3.3
  (Song–Qi Theorem 8) equivalences for $Z$-tensors
  (`IsBTensor ↔ ∀ i, 0 < rowSum i ↔ IsStrictlyDiagDominant`, and similarly for $B_0$-tensors).
* `Papers.arxiv_1405_1288.thm34_b`, `Papers.arxiv_1405_1288.thm34_b0`: even-order (`0 < m`)
  (strictly) diagonally dominant tensors are $P$-tensors ($P_0$-tensors).
* `Papers.arxiv_1405_1288.cor35_weak`, `Papers.arxiv_1405_1288.cor35_strict`: Corollary 3.5
  (Song–Qi Theorem 3) showing even-order (`0 < m`) symmetric (strictly) diagonally dominant
  tensors are positive semidefinite (positive definite).
* `Papers.arxiv_1405_1288.thm36_b`, `Papers.arxiv_1405_1288.thm36_b0`: even-order (`0 < m`)
  $Z$-tensors that are $B$-tensors ($B_0$-tensors) are $P$-tensors ($P_0$-tensors).
* `Papers.arxiv_1405_1288.rem37Tensor`, `Papers.arxiv_1405_1288.rem37`,
  `Papers.arxiv_1405_1288.rem37_b_not_isPosDef`: explicit family (`2 ≤ m`, `2 ≤ n`) of
  $Z$-tensors that are $B$-tensors (and $P$-tensors for even `m`) yet fail to be positive definite
  (or positive semidefinite) for sufficiently large parameter `b`.

## Source correspondence

* `BPtensor20140516.tex` (`arXiv:1405.1288v1`), Section 3:
  - Proposition 3.1 -> `prop31Tensor`, `prop31_b`, `prop31_b0`
  - Remark 3.2 -> `rem32_order_two_b`, `rem32_order_two_b0`, `rem32_three_le`
  - Theorem 3.3 (citing Song–Qi Theorem 8) -> `thm33_b`, `thm33_b0`
  - Theorem 3.4 -> `thm34_b`, `thm34_b0`
  - Corollary 3.5 (citing Song–Qi Theorem 3) -> `cor35_weak`, `cor35_strict`
  - Theorem 3.6 -> `thm36_b`, `thm36_b0`
  - Remark 3.7 (lines 367–378) -> `rem37Tensor`, `rem37`, `rem37_b_not_isPosDef`
-/

@[expose] public section

namespace Papers.arxiv_1405_1288

/-! ### Private combinatorial helpers -/

private lemma sum_ite_head_mul_prod_eq_sum_pow {m n : ℕ} (hm : 0 < m) (i : Fin n)
    (x : Fin n → ℝ) :
    (∑ idx : Fin m → Fin n,
        if idx ⟨0, hm⟩ = i then ∏ l ∈ Finset.univ.erase ⟨0, hm⟩, x (idx l) else 0) =
      (∑ j : Fin n, x j) ^ (m - 1) := by
  classical
  let f : Fin m → Fin n → ℝ := fun k j ↦
    if k = ⟨0, hm⟩ then (if j = i then 1 else 0) else x j
  have hp := Fintype.prod_sum f
  have hrhs : ∏ k : Fin m, ∑ j : Fin n, f k j = (∑ j : Fin n, x j) ^ (m - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hm⟩)]
    have h0 : ∑ j : Fin n, f ⟨0, hm⟩ j = 1 := by simp [f]
    have hrest : ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, ∑ j : Fin n, f k j =
        (∑ j : Fin n, x j) ^ (m - 1) := by
      have hterm : ∀ k ∈ Finset.univ.erase ⟨0, hm⟩, ∑ j : Fin n, f k j = ∑ j : Fin n, x j :=
        fun k hk ↦ by simp [f, Finset.ne_of_mem_erase hk]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [h0, one_mul, hrest]
  rw [hrhs] at hp
  rw [hp]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ f k (idx k)) (Finset.mem_univ ⟨0, hm⟩)]
  by_cases h0 : idx ⟨0, hm⟩ = i
  · have hterm : ∀ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) = f k (idx k) :=
      fun k hk ↦ by simp [f, Finset.ne_of_mem_erase hk]
    simp only [h0, f, ↓reduceIte, one_mul]
    exact Finset.prod_congr rfl hterm
  · simp [f, h0]

private lemma sum_ite_head_eq_pow {m n : ℕ} (hm : 0 < m) (i : Fin n) :
    (∑ idx : Fin m → Fin n, if idx ⟨0, hm⟩ = i then (1 : ℝ) else 0) = (n : ℝ) ^ (m - 1) := by
  simpa using sum_ite_head_mul_prod_eq_sum_pow hm i (fun _ ↦ 1)

private lemma prod_erase_const {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (c : ℝ)
    (hc : ∀ l : Fin m, l.val ≠ 0 → f l = c) :
    ∏ l ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), f l = c ^ (m - 1) := by
  have hconst : ∀ l ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), f l = c := fun l hl ↦
    hc l fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
  rw [Finset.prod_congr rfl hconst, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma prod_erase_three_const {m : ℕ} (hm : 4 ≤ m) (f : Fin m → ℝ) (c : ℝ)
    (hc : ∀ l : Fin m, 3 ≤ l.val → f l = c) :
    ∏ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), f l =
      f ⟨1, by omega⟩ * (f ⟨2, by omega⟩ * c ^ (m - 3)) := by
  have h0 : 0 < m := by omega
  let k0 : Fin m := ⟨0, h0⟩
  let k1 : Fin m := ⟨1, by omega⟩
  let k2 : Fin m := ⟨2, by omega⟩
  have h1mem : k1 ∈ Finset.univ.erase k0 :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [k0, k1]), Finset.mem_univ _⟩
  have h2mem : k2 ∈ (Finset.univ.erase k0).erase k1 :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [k1, k2]),
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [k0, k2]), Finset.mem_univ _⟩⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase k0) f h1mem,
    ← Finset.mul_prod_erase ((Finset.univ.erase k0).erase k1) f h2mem]
  have hconst : ∀ l ∈ ((Finset.univ.erase k0).erase k1).erase k2, f l = c := fun l hl ↦ by
    have hl2 : l ≠ k2 := (Finset.mem_erase.mp hl).1
    have hl1 : l ≠ k1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    have hl0 : l ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp hl).2).2).1
    have hv0 : l.val ≠ 0 := fun h ↦ hl0 (Fin.ext h)
    have hv1 : l.val ≠ 1 := fun h ↦ hl1 (Fin.ext h)
    have hv2 : l.val ≠ 2 := fun h ↦ hl2 (Fin.ext h)
    exact hc l (by omega)
  have hcard : (((Finset.univ.erase k0).erase k1).erase k2).card = m - 3 := by
    rw [Finset.card_erase_of_mem h2mem, Finset.card_erase_of_mem h1mem,
      Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
    omega
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard]

/-! ### Non-symmetric $B$ ($B_0$) tensors need not be $P$ ($P_0$) tensors for order ≥ 4 -/

section Prop31

/-- Explicit family of even-order (`4 ≤ m`, `3 ≤ n`) non-symmetric tensors parameterized by `h`
and `b`: `a_{0,...,0} = h + 1`, `a_{0,i_2,...,i_m} = h` for other entries in row `0`,
`a_{i,...,i} = 1` and `a_{i,0,0,i,...,i} = b` for `i ≠ 0`, and `0` elsewhere (zero when
`m < 4` or `n < 3`). -/
def prop31Tensor (m n : ℕ) (h b : ℝ) : CubicTensor m n ℝ :=
  fun idx ↦
    if hm : 4 ≤ m then
      if hn : 3 ≤ n then
        if idx ⟨0, by omega⟩ = ⟨0, by omega⟩ then
          if idx = (fun _ ↦ ⟨0, by omega⟩) then h + 1 else h
        else if idx = (fun _ ↦ idx ⟨0, by omega⟩) then 1
        else if idx ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧ idx ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
            ∀ l : Fin m, 3 ≤ l.val → idx l = idx ⟨0, by omega⟩ then b
        else 0
      else 0
    else 0

/-- Definitional expansion of `prop31Tensor`. -/
theorem prop31Tensor_def (m n : ℕ) (h b : ℝ) :
    prop31Tensor m n h b = fun idx ↦
      if hm : 4 ≤ m then
        if hn : 3 ≤ n then
          if idx ⟨0, by omega⟩ = ⟨0, by omega⟩ then
            if idx = (fun _ ↦ ⟨0, by omega⟩) then h + 1 else h
          else if idx = (fun _ ↦ idx ⟨0, by omega⟩) then 1
          else if idx ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧ idx ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
              ∀ l : Fin m, 3 ≤ l.val → idx l = idx ⟨0, by omega⟩ then b
          else 0
        else 0
      else 0 := rfl

/-- Entry evaluation of `prop31Tensor`. -/
@[simp, grind =] theorem prop31Tensor_apply (m n : ℕ) (h b : ℝ) (idx : Fin m → Fin n) :
    prop31Tensor m n h b idx =
      if hm : 4 ≤ m then
        if hn : 3 ≤ n then
          if idx ⟨0, by omega⟩ = ⟨0, by omega⟩ then
            if idx = (fun _ ↦ ⟨0, by omega⟩) then h + 1 else h
          else if idx = (fun _ ↦ idx ⟨0, by omega⟩) then 1
          else if idx ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧ idx ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
              ∀ l : Fin m, 3 ≤ l.val → idx l = idx ⟨0, by omega⟩ then b
          else 0
        else 0
      else 0 := rfl

private lemma prop31Tensor_apply_of_ge {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) (h b : ℝ)
    (idx : Fin m → Fin n) :
    prop31Tensor m n h b idx =
      if idx ⟨0, by omega⟩ = ⟨0, by omega⟩ then
        if idx = (fun _ ↦ ⟨0, by omega⟩) then h + 1 else h
      else if idx = (fun _ ↦ idx ⟨0, by omega⟩) then 1
      else if idx ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧ idx ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
          ∀ l : Fin m, 3 ≤ l.val → idx l = idx ⟨0, by omega⟩ then b
      else 0 := by
  rw [prop31Tensor_apply]
  simp only [hm, hn, ↓reduceDIte]

private noncomputable def prop31OffIdx {m n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin m → Fin n :=
  fun l ↦ if l.val = 1 ∨ l.val = 2 then ⟨0, by omega⟩ else i

private lemma prop31OffIdx_ne_const {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) {i : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) : prop31OffIdx (m := m) hn i ≠ fun _ ↦ i := by
  intro heq
  have h1 := congrFun heq ⟨1, by omega⟩
  simp only [prop31OffIdx] at h1
  norm_num at h1
  exact hi h1.symm

private lemma prop31_row_ne_zero_decomp {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) (h b : ℝ)
    {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) {idx : Fin m → Fin n}
    (h0 : idx ⟨0, by omega⟩ = i) :
    prop31Tensor m n h b idx =
      (if idx = (fun _ ↦ i) then (1 : ℝ) else 0) +
        (if idx = prop31OffIdx hn i then b else 0) := by
  have hine : idx ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by rw [h0]; exact hi
  have hcond : (idx ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧ idx ⟨2, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ l : Fin m, 3 ≤ l.val → idx l = i) ↔ idx = prop31OffIdx hn i := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      funext l
      rcases (by omega : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ 3 ≤ l.val) with hl | hl | hl | hl
      · have he : l = ⟨0, by omega⟩ := Fin.ext hl
        rw [he, h0]; simp [prop31OffIdx]
      · have he : l = ⟨1, by omega⟩ := Fin.ext hl
        rw [he, h1]; simp [prop31OffIdx]
      · have he : l = ⟨2, by omega⟩ := Fin.ext hl
        rw [he, h2]; simp [prop31OffIdx]
      · have hne12 : ¬ (l.val = 1 ∨ l.val = 2) := by omega
        simp only [prop31OffIdx, hne12, ↓reduceIte]
        exact h3 l hl
    · intro heq
      subst heq
      refine ⟨by simp [prop31OffIdx], by simp [prop31OffIdx], fun l hl ↦ ?_⟩
      have hne12 : ¬ (l.val = 1 ∨ l.val = 2) := by omega
      simp [prop31OffIdx, hne12]
  rw [prop31Tensor_apply_of_ge hm hn, ite_eq_right_iff.mpr (fun he ↦ absurd he hine)]
  simp only [h0]
  simp_rw [hcond]
  by_cases hd : idx = (fun _ ↦ i)
  · subst hd
    have hne : (fun _ : Fin m ↦ i) ≠ prop31OffIdx hn i := (prop31OffIdx_ne_const hm hn hi).symm
    simp [hne]
  · simp [hd]

/-- When `4 ≤ m`, `3 ≤ n`, and `h ≠ 0`, `prop31Tensor m n h b` is not symmetric. -/
theorem not_isSymmetric_prop31Tensor {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) {h : ℝ} (hh : h ≠ 0)
    (b : ℝ) : ¬ (prop31Tensor m n h b).IsSymmetric := by
  intro hsymm
  let k0 : Fin m := ⟨0, by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  let k2 : Fin m := ⟨2, by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi10 : i1 ≠ i0 := Fin.ne_of_val_ne (by simp [i1, i0])
  let idx : Fin m → Fin n := fun l ↦ if l.val = 0 then i0 else i1
  let π : Equiv.Perm (Fin m) := Equiv.swap k0 k1
  have heq := hsymm π idx
  have hl : prop31Tensor m n h b idx = h := by
    have h0 : idx ⟨0, by omega⟩ = i0 := by simp [idx]
    have hne : idx ≠ fun _ ↦ i0 := fun e ↦ by
      have h1 := congrFun e k1
      simp only [idx, k1, Nat.one_ne_zero, ↓reduceIte] at h1
      exact hi10 h1
    rw [prop31Tensor_apply_of_ge hm hn]
    simp [h0, i0, hne]
  have hr : prop31Tensor m n h b (idx ∘ π) = 0 := by
    have hpi0 : (idx ∘ π) ⟨0, by omega⟩ = i1 := by
      change idx (π k0) = i1
      simp [π, idx, k1]
    have h0 : (idx ∘ π) ⟨0, by omega⟩ ≠ i0 := by rw [hpi0]; exact hi10
    have hne : idx ∘ π ≠ fun _ ↦ (idx ∘ π) ⟨0, by omega⟩ := fun e ↦ by
      have h1 := congrFun e k1
      have hk1eq : (idx ∘ π) k1 = i0 := by
        change idx (π k1) = i0
        simp [π, idx, k0]
      rw [hk1eq, hpi0] at h1
      exact hi10 h1.symm
    have h2 : (idx ∘ π) ⟨2, by omega⟩ = i1 := by
      have hk20 : k2 ≠ k0 := Fin.ne_of_val_ne (by simp [k2, k0])
      have hk21 : k2 ≠ k1 := Fin.ne_of_val_ne (by simp [k2, k1])
      change idx (π k2) = i1
      rw [Equiv.swap_apply_of_ne_of_ne hk20 hk21]
      simp [idx, k2]
    have h2ne : (idx ∘ π) ⟨2, by omega⟩ ≠ i0 := by rw [h2]; exact hi10
    rw [prop31Tensor_apply_of_ge hm hn]
    simp only [i0, h0, hne, h2ne, ↓reduceIte, false_and, and_false]
  rw [hl, hr] at heq
  exact hh heq.symm

private lemma rowSum_prop31Tensor_zero {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) (h b : ℝ) :
    (prop31Tensor m n h b).rowSum ⟨0, by omega⟩ = 1 + (n : ℝ) ^ (m - 1) * h := by
  have hm0 : 0 < m := by omega
  rw [CubicTensor.rowSum_apply_of_pos hm0]
  have hterm (idx : Fin m → Fin n) :
      (if idx ⟨0, hm0⟩ = ⟨0, by omega⟩ then prop31Tensor m n h b idx else 0) =
        (if idx = (fun _ ↦ ⟨0, by omega⟩) then (1 : ℝ) else 0) +
          h * (if idx ⟨0, hm0⟩ = ⟨0, by omega⟩ then (1 : ℝ) else 0) := by
    by_cases h0 : idx ⟨0, hm0⟩ = ⟨0, by omega⟩
    · rw [prop31Tensor_apply_of_ge hm hn]
      simp only [h0, ↓reduceIte]
      split_ifs <;> ring
    · have hne : idx ≠ fun _ ↦ ⟨0, by omega⟩ := fun e ↦ h0 (by simp [e])
      simp [h0, hne]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ]
  simp only [↓reduceIte, sum_ite_head_eq_pow hm0]
  ring

private lemma rowSum_prop31Tensor_ne_zero {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) (h b : ℝ)
    {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) :
    (prop31Tensor m n h b).rowSum i = 1 + b := by
  have hm0 : 0 < m := by omega
  rw [CubicTensor.rowSum_apply_of_pos hm0]
  have hterm (idx : Fin m → Fin n) :
      (if idx ⟨0, hm0⟩ = i then prop31Tensor m n h b idx else 0) =
        (if idx = (fun _ ↦ i) then (1 : ℝ) else 0) +
          (if idx = prop31OffIdx hn i then b else 0) := by
    by_cases h0 : idx ⟨0, hm0⟩ = i
    · have h0' : idx ⟨0, by omega⟩ = i := h0
      simp only [h0, ↓reduceIte, prop31_row_ne_zero_decomp hm hn h b hi h0']
    · have hne1 : idx ≠ fun _ ↦ i := fun e ↦ h0 (by simp [e])
      have hne2 : idx ≠ prop31OffIdx hn i := fun e ↦ h0 (by simp [e, prop31OffIdx])
      simp [h0, hne1, hne2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- For `4 ≤ m`, `3 ≤ n`, and `0 < h`, `prop31Tensor m n h (-1 / 2)` is a $B$-tensor. -/
theorem isBTensor_prop31Tensor_neg_half {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) {h : ℝ}
    (hh : 0 < h) : (prop31Tensor m n h (-1 / 2)).IsBTensor := by
  intro i
  have hpow : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    rw [rowSum_prop31Tensor_zero hm hn]
    have hrpos : 0 < 1 + (n : ℝ) ^ (m - 1) * h := by positivity
    refine ⟨hrpos, fun hm0 idx h0 hne ↦ ?_⟩
    rw [prop31Tensor_apply_of_ge hm hn]
    simp only [h0, hne, ↓reduceIte, add_div, mul_div_cancel_left₀ h hpow.ne', lt_add_iff_pos_left]
    exact div_pos zero_lt_one hpow
  · rw [rowSum_prop31Tensor_ne_zero hm hn h (-1 / 2) hi]
    refine ⟨by norm_num, fun hm0 idx h0 hne ↦ ?_⟩
    rw [prop31_row_ne_zero_decomp hm hn h (-1 / 2) hi h0]
    simp only [hne, ↓reduceIte, zero_add]
    have hdiv : 0 < (1 + (-1 / 2 : ℝ)) / (n : ℝ) ^ (m - 1) := div_pos (by norm_num) hpow
    split_ifs <;> linarith

/-- For `4 ≤ m`, `3 ≤ n`, and `0 ≤ h`, `prop31Tensor m n h (-1)` is a $B_0$-tensor. -/
theorem isB0Tensor_prop31Tensor_neg_one {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) {h : ℝ}
    (hh : 0 ≤ h) : (prop31Tensor m n h (-1)).IsB0Tensor := by
  intro i
  have hpow : 0 < (n : ℝ) ^ (m - 1) := pow_pos (Nat.cast_pos.mpr i.pos) _
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    rw [rowSum_prop31Tensor_zero hm hn]
    have hrnn : 0 ≤ 1 + (n : ℝ) ^ (m - 1) * h := by positivity
    refine ⟨hrnn, fun hm0 idx h0 hne ↦ ?_⟩
    rw [prop31Tensor_apply_of_ge hm hn]
    simp only [h0, hne, ↓reduceIte, add_div, mul_div_cancel_left₀ h hpow.ne',
      le_add_iff_nonneg_left]
    exact div_nonneg zero_le_one hpow.le
  · rw [rowSum_prop31Tensor_ne_zero hm hn h (-1) hi]
    refine ⟨by norm_num, fun hm0 idx h0 hne ↦ ?_⟩
    rw [prop31_row_ne_zero_decomp hm hn h (-1) hi h0]
    simp only [hne, ↓reduceIte, zero_add]
    split_ifs <;> norm_num

private lemma vecContract_prop31Tensor_zero {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) (h b : ℝ)
    (x : Fin n → ℝ) :
    (prop31Tensor m n h b).vecContract x ⟨0, by omega⟩ =
      x ⟨0, by omega⟩ ^ (m - 1) + h * (∑ j : Fin n, x j) ^ (m - 1) := by
  have hm0 : 0 < m := by omega
  rw [CubicTensor.vecContract_apply_of_pos hm0]
  have hterm (idx : Fin m → Fin n) :
      (if idx ⟨0, hm0⟩ = ⟨0, by omega⟩ then
          prop31Tensor m n h b idx * ∏ l ∈ Finset.univ.erase ⟨0, hm0⟩, x (idx l) else 0) =
        (if idx = (fun _ ↦ ⟨0, by omega⟩) then
            ∏ l ∈ Finset.univ.erase ⟨0, hm0⟩, x (idx l) else 0) +
          h * (if idx ⟨0, hm0⟩ = ⟨0, by omega⟩ then
            ∏ l ∈ Finset.univ.erase ⟨0, hm0⟩, x (idx l) else 0) := by
    by_cases h0 : idx ⟨0, hm0⟩ = ⟨0, by omega⟩
    · rw [prop31Tensor_apply_of_ge hm hn]
      simp only [h0, ↓reduceIte]
      split_ifs <;> ring
    · have hne : idx ≠ fun _ ↦ ⟨0, by omega⟩ := fun e ↦ h0 (by simp [e])
      simp [h0, hne]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ]
  simp only [↓reduceIte, sum_ite_head_mul_prod_eq_sum_pow hm0]
  simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma vecContract_prop31Tensor_ne_zero {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n) (h b : ℝ)
    {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) (x : Fin n → ℝ) :
    (prop31Tensor m n h b).vecContract x i =
      x i ^ (m - 1) + b * x ⟨0, by omega⟩ ^ 2 * x i ^ (m - 3) := by
  have hm0 : 0 < m := by omega
  rw [CubicTensor.vecContract_apply_of_pos hm0]
  have hterm (idx : Fin m → Fin n) :
      (if idx ⟨0, hm0⟩ = i then
          prop31Tensor m n h b idx * ∏ l ∈ Finset.univ.erase ⟨0, hm0⟩, x (idx l) else 0) =
        (if idx = (fun _ ↦ i) then
            ∏ l ∈ Finset.univ.erase ⟨0, hm0⟩, x (idx l) else 0) +
          (if idx = prop31OffIdx hn i then
            b * ∏ l ∈ Finset.univ.erase ⟨0, hm0⟩, x (idx l) else 0) := by
    by_cases h0 : idx ⟨0, hm0⟩ = i
    · have h0' : idx ⟨0, by omega⟩ = i := h0
      simp only [h0, ↓reduceIte, prop31_row_ne_zero_decomp hm hn h b hi h0', add_mul]
      congr 1 <;> split_ifs <;> simp
    · have hne1 : idx ≠ fun _ ↦ i := fun e ↦ h0 (by simp [e])
      have hne2 : idx ≠ prop31OffIdx hn i := fun e ↦ h0 (by simp [e, prop31OffIdx])
      simp [h0, hne1, hne2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  have hprod1 : ∏ _l ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x i = x i ^ (m - 1) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hprod2 : ∏ l ∈ Finset.univ.erase (⟨0, hm0⟩ : Fin m), x (prop31OffIdx hn i l) =
      x ⟨0, by omega⟩ ^ 2 * x i ^ (m - 3) := by
    have her : Finset.univ.erase (⟨0, hm0⟩ : Fin m) =
        Finset.univ.erase (⟨0, by omega⟩ : Fin m) := by
      congr 1
    rw [her, prod_erase_three_const hm (fun l ↦ x (prop31OffIdx hn i l)) (x i)
      fun l hl ↦ by
        have hne12 : ¬ (l.val = 1 ∨ l.val = 2) := by omega
        simp [prop31OffIdx, hne12]]
    simp only [prop31OffIdx]
    norm_num
    ring
  rw [hprod1, hprod2]
  ring

/-- When `m ≥ 4` is even, `n ≥ 3`, `h > (3 / (2 * n - 5)) ^ (m - 1)`, and `b ≤ -1 / 2`,
`prop31Tensor m n h b` is not a $P_0$-tensor (nor a $P$-tensor). -/
theorem not_isP0Tensor_prop31Tensor {m n : ℕ} (he : Even m) (hm : 4 ≤ m) (hn : 3 ≤ n)
    {h b : ℝ} (hh : (3 / (2 * (n : ℝ) - 5)) ^ (m - 1) < h) (hb : b ≤ -1 / 2) :
    ¬ (prop31Tensor m n h b).IsP0Tensor := by
  intro hP0
  let i0 : Fin n := ⟨0, by omega⟩
  let x : Fin n → ℝ := fun i ↦ if i = i0 then -3 else 2
  have hx : x ≠ 0 := fun h0 ↦ by
    have hx0 := congrFun h0 i0
    norm_num [x] at hx0
  obtain ⟨i, _, hi⟩ := hP0 x hx
  by_cases hi0 : i = i0
  · subst hi0
    rw [vecContract_prop31Tensor_zero hm hn h b x] at hi
    have hsum : ∑ j : Fin n, x j = 2 * (n : ℝ) - 5 := by
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i0)]
      have hrest : ∑ j ∈ Finset.univ.erase i0, x j = ((n : ℝ) - 1) * 2 := by
        have hterm : ∀ j ∈ Finset.univ.erase i0, x j = 2 := fun j hj ↦ by
          simp [x, Finset.ne_of_mem_erase hj]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hx0 : x i0 = -3 := by simp [x]
      rw [hx0, hrest]
      ring
    have hx0 : x i0 = -3 := by simp [x]
    have hden_pos : 0 < 2 * (n : ℝ) - 5 := by
      have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hpow_pos : 0 < (2 * (n : ℝ) - 5) ^ (m - 1) := pow_pos hden_pos _
    have hmul : (3 : ℝ) ^ (m - 1) < h * (2 * (n : ℝ) - 5) ^ (m - 1) := by
      rw [div_pow] at hh
      rwa [div_lt_iff₀ hpow_pos] at hh
    have heven_neg3 : (-3 : ℝ) ^ m = 3 ^ m := by
      rw [show (-3 : ℝ) = (-1 : ℝ) * 3 by ring, mul_pow, he.neg_one_pow, one_mul]
    have hpow_m : (3 : ℝ) ^ m = 3 * 3 ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hx0, hsum] at hi
    have hexp : (-3 : ℝ) * ((-3 : ℝ) ^ (m - 1) + h * (2 * (n : ℝ) - 5) ^ (m - 1)) =
        (-3 : ℝ) ^ m - 3 * (h * (2 * (n : ℝ) - 5) ^ (m - 1)) := by
      rw [mul_add, ← mul_assoc, mul_comm (-3 : ℝ) ((-3 : ℝ) ^ (m - 1)), ← pow_succ,
        Nat.sub_add_cancel (by omega)]
      ring
    rw [hexp, heven_neg3, hpow_m] at hi
    linarith
  · rw [vecContract_prop31Tensor_ne_zero hm hn h b hi0 x] at hi
    have hxi : x i = 2 := by simp [x, hi0]
    have hx0 : x i0 = -3 := by simp [x]
    rw [hxi, hx0] at hi
    have hpow_pos : 0 < (2 : ℝ) ^ (m - 2) := by positivity
    have h1 : (2 : ℝ) ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have h2 : (2 : ℝ) ^ (m - 2) = 2 * 2 ^ (m - 3) := by
      rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]
    have hpow_id : (2 : ℝ) * ((2 : ℝ) ^ (m - 1) + b * (-3) ^ 2 * 2 ^ (m - 3)) =
        2 ^ (m - 2) * (4 + 9 * b) := by
      rw [h1, show (2 : ℝ) * (2 * 2 ^ (m - 2) + b * (-3) ^ 2 * 2 ^ (m - 3)) =
        4 * 2 ^ (m - 2) + 9 * b * (2 * 2 ^ (m - 3)) by ring, ← h2]
      ring
    rw [hpow_id] at hi
    have hneg : 4 + 9 * b < 0 := by linarith
    have hprod_neg : (2 : ℝ) ^ (m - 2) * (4 + 9 * b) < 0 := mul_neg_of_pos_of_neg hpow_pos hneg
    linarith

/-- For every even order `4 ≤ m` and dimension `3 ≤ n`, there exists a non-symmetric $B$-tensor
that is neither a $P_0$-tensor nor a $P$-tensor. -/
theorem prop31_b {m n : ℕ} (he : Even m) (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∃ A : CubicTensor m n ℝ,
      ¬ A.IsSymmetric ∧ A.IsBTensor ∧ ¬ A.IsP0Tensor ∧ ¬ A.IsPTensor := by
  let h : ℝ := (3 / (2 * (n : ℝ) - 5)) ^ (m - 1) + 1
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hden : 0 < 2 * (n : ℝ) - 5 := by linarith
  have hh_pos : 0 < h := by positivity
  have hh_gt : (3 / (2 * (n : ℝ) - 5)) ^ (m - 1) < h := by linarith
  have hnp0 : ¬ (prop31Tensor m n h (-1 / 2)).IsP0Tensor :=
    not_isP0Tensor_prop31Tensor he hm hn hh_gt (le_refl _)
  exact ⟨prop31Tensor m n h (-1 / 2), not_isSymmetric_prop31Tensor hm hn hh_pos.ne' _,
    isBTensor_prop31Tensor_neg_half hm hn hh_pos, hnp0, fun hP ↦ hnp0 hP.isP0Tensor⟩

/-- For every even order `4 ≤ m` and dimension `3 ≤ n`, there exists a non-symmetric $B_0$-tensor
that is neither a $P_0$-tensor nor a $P$-tensor. -/
theorem prop31_b0 {m n : ℕ} (he : Even m) (hm : 4 ≤ m) (hn : 3 ≤ n) :
    ∃ A : CubicTensor m n ℝ,
      ¬ A.IsSymmetric ∧ A.IsB0Tensor ∧ ¬ A.IsP0Tensor ∧ ¬ A.IsPTensor := by
  let h : ℝ := (3 / (2 * (n : ℝ) - 5)) ^ (m - 1) + 1
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hden : 0 < 2 * (n : ℝ) - 5 := by linarith
  have hh_pos : 0 < h := by positivity
  have hh_gt : (3 / (2 * (n : ℝ) - 5)) ^ (m - 1) < h := by linarith
  have hnp0 : ¬ (prop31Tensor m n h (-1)).IsP0Tensor :=
    not_isP0Tensor_prop31Tensor he hm hn hh_gt (by norm_num)
  exact ⟨prop31Tensor m n h (-1), not_isSymmetric_prop31Tensor hm hn hh_pos.ne' _,
    isB0Tensor_prop31Tensor_neg_one hm hn hh_pos.le, hnp0, fun hP ↦ hnp0 hP.isP0Tensor⟩

end Prop31

/-! ### Relationship between $B$ ($B_0$) and $P$ ($P_0$) tensors across orders -/

section Remark32AndTheorems33To36
variable {m n : ℕ}

/-- Every order-2 $B$-tensor is a $P$-tensor. -/
theorem rem32_order_two_b {A : CubicTensor 2 n ℝ} (hB : A.IsBTensor) : A.IsPTensor :=
  hB.isPTensor_two

/-- Every order-2 $B_0$-tensor is a $P_0$-tensor. -/
theorem rem32_order_two_b0 {A : CubicTensor 2 n ℝ} (hB0 : A.IsB0Tensor) : A.IsP0Tensor :=
  hB0.isP0Tensor_two

/-- For every order `3 ≤ m` (odd or even) and every dimension `3 ≤ n`, there exists a $B$-tensor
(hence also a $B_0$-tensor) that is neither a $P_0$-tensor nor a $P$-tensor, showing separation
from the `m = 2` matrix case. -/
theorem rem32_three_le (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ A : CubicTensor m n ℝ, A.IsBTensor ∧ A.IsB0Tensor ∧ ¬ A.IsP0Tensor ∧ ¬ A.IsPTensor := by
  rcases Nat.even_or_odd m with he | ho
  · have hm4 : 4 ≤ m := by obtain ⟨k, rfl⟩ := he; omega
    obtain ⟨A, _, hB, hnp0, hnP⟩ := prop31_b he hm4 hn
    exact ⟨A, hB, hB.isB0Tensor, hnp0, hnP⟩
  · have hn0 : 0 < n := by omega
    have hnp0 : ¬ (CubicTensor.identity m n : CubicTensor m n ℝ).IsP0Tensor := by
      intro hP0
      let x : Fin n → ℝ := Pi.single ⟨0, hn0⟩ (-1)
      have hx : x ≠ 0 := fun h ↦ by
        have h0 := congrFun h ⟨0, hn0⟩
        norm_num [x] at h0
      obtain ⟨i, hi0, hi⟩ := hP0 x hx
      have hi_eq : i = ⟨0, hn0⟩ := by
        by_contra hne
        exact hi0 (by simp [x, Pi.single_eq_of_ne hne])
      subst hi_eq
      rw [CubicTensor.vecContract_identity ho.pos] at hi
      simp only [x, Pi.single_eq_same, CubicTensor.powVec_apply] at hi
      rw [← pow_succ', Nat.sub_add_cancel ho.pos, ho.neg_one_pow] at hi
      norm_num at hi
    exact ⟨CubicTensor.identity m n, CubicTensor.isBTensor_identity ho.pos,
      CubicTensor.isB0Tensor_identity, hnp0, fun hP ↦ hnp0 hP.isP0Tensor⟩

/-- For a $Z$-tensor `A` of order `0 < m`, `A.IsBTensor`, `∀ i, 0 < A.rowSum i`, and
`A.IsStrictlyDiagDominant` are pairwise equivalent. -/
theorem thm33_b (hm : 0 < m) {A : CubicTensor m n ℝ} (hZ : A.IsZTensor) :
    (A.IsBTensor ↔ ∀ i : Fin n, 0 < A.rowSum i) ∧
      ((∀ i : Fin n, 0 < A.rowSum i) ↔ A.IsStrictlyDiagDominant) := by
  have h1 := hZ.isBTensor_iff_forall_rowSum_pos hm
  have h2 := hZ.isBTensor_iff_isStrictlyDiagDominant hm
  exact ⟨h1, h1.symm.trans h2⟩

/-- For a $Z$-tensor `A` of order `0 < m`, `A.IsB0Tensor`, `∀ i, 0 ≤ A.rowSum i`, and
`A.IsDiagDominant` are pairwise equivalent. -/
theorem thm33_b0 (hm : 0 < m) {A : CubicTensor m n ℝ} (hZ : A.IsZTensor) :
    (A.IsB0Tensor ↔ ∀ i : Fin n, 0 ≤ A.rowSum i) ∧
      ((∀ i : Fin n, 0 ≤ A.rowSum i) ↔ A.IsDiagDominant) := by
  have h1 := hZ.isB0Tensor_iff_forall_rowSum_nonneg hm
  have h2 := hZ.isB0Tensor_iff_isDiagDominant hm
  exact ⟨h1, h1.symm.trans h2⟩

/-- Every even-order (`0 < m`) strictly diagonally dominant tensor is a $P$-tensor. -/
theorem thm34_b (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hdom : A.IsStrictlyDiagDominant) : A.IsPTensor :=
  hdom.isPTensor he hm

/-- Every even-order (`0 < m`) weakly diagonally dominant tensor is a $P_0$-tensor. -/
theorem thm34_b0 (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ}
    (hdom : A.IsDiagDominant) : A.IsP0Tensor :=
  hdom.isP0Tensor he hm

/-- Every even-order (`0 < m`) symmetric weakly diagonally dominant tensor is positive
semidefinite. -/
theorem cor35_weak (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hS : A.IsSymmetric)
    (hdom : A.IsDiagDominant) : A.IsPosSemidef :=
  hdom.isPosSemidef_of_isSymmetric he hm hS

/-- Every even-order (`0 < m`) symmetric strictly diagonally dominant tensor is positive
definite. -/
theorem cor35_strict (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hS : A.IsSymmetric)
    (hdom : A.IsStrictlyDiagDominant) : A.IsPosDef :=
  hdom.isPosDef_of_isSymmetric he hm hS

/-- Every even-order (`0 < m`) $Z$-tensor that is also a $B$-tensor is a $P$-tensor. -/
theorem thm36_b (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hZ : A.IsZTensor)
    (hB : A.IsBTensor) : A.IsPTensor :=
  hZ.isPTensor_of_isBTensor he hm hB

/-- Every even-order (`0 < m`) $Z$-tensor that is also a $B_0$-tensor is a $P_0$-tensor. -/
theorem thm36_b0 (he : Even m) (hm : 0 < m) {A : CubicTensor m n ℝ} (hZ : A.IsZTensor)
    (hB0 : A.IsB0Tensor) : A.IsP0Tensor :=
  hZ.isP0Tensor_of_isB0Tensor he hm hB0

end Remark32AndTheorems33To36

/-! ### Unlabeled Remark at end of Section 3: Z + B implies P, not positive definite -/

section EndOfSection3Remark

/-- Explicit tensor family from the remark at the end of Section 3 (`2 ≤ m`, `2 ≤ n`):
`a_{0,...,0} = b + 1`, `a_{0,1,...,1} = -b`, `a_{i,...,i} = 1` for `i ≠ 0`, and `0` elsewhere
(zero when `m < 2` or `n < 2`). -/
def rem37Tensor (m n : ℕ) (b : ℝ) : CubicTensor m n ℝ :=
  fun idx ↦
    if hm : 2 ≤ m then
      if hn : 2 ≤ n then
        if idx = (fun _ ↦ ⟨0, by omega⟩) then b + 1
        else if idx ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
            ∀ l : Fin m, l.val ≠ 0 → idx l = ⟨1, by omega⟩ then -b
        else if idx = (fun _ ↦ idx ⟨0, by omega⟩) then 1
        else 0
      else 0
    else 0

/-- Definitional expansion of `rem37Tensor`. -/
theorem rem37Tensor_def (m n : ℕ) (b : ℝ) :
    rem37Tensor m n b = fun idx ↦
      if hm : 2 ≤ m then
        if hn : 2 ≤ n then
          if idx = (fun _ ↦ ⟨0, by omega⟩) then b + 1
          else if idx ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
              ∀ l : Fin m, l.val ≠ 0 → idx l = ⟨1, by omega⟩ then -b
          else if idx = (fun _ ↦ idx ⟨0, by omega⟩) then 1
          else 0
        else 0
      else 0 := rfl

/-- Entry evaluation of `rem37Tensor`. -/
@[simp, grind =] theorem rem37Tensor_apply (m n : ℕ) (b : ℝ) (idx : Fin m → Fin n) :
    rem37Tensor m n b idx =
      if hm : 2 ≤ m then
        if hn : 2 ≤ n then
          if idx = (fun _ ↦ ⟨0, by omega⟩) then b + 1
          else if idx ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
              ∀ l : Fin m, l.val ≠ 0 → idx l = ⟨1, by omega⟩ then -b
          else if idx = (fun _ ↦ idx ⟨0, by omega⟩) then 1
          else 0
        else 0
      else 0 := rfl

private def rem37OffIdx {m n : ℕ} (hn : 2 ≤ n) : Fin m → Fin n :=
  fun l ↦ if l.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩

private lemma rem37Tensor_decomp {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (b : ℝ)
    (idx : Fin m → Fin n) :
    rem37Tensor m n b idx =
      (if idx = (fun _ ↦ idx ⟨0, by omega⟩) then (1 : ℝ) else 0) +
        (if idx = (fun _ ↦ ⟨0, by omega⟩) then b else 0) +
        (if idx = rem37OffIdx hn then -b else 0) := by
  have hcond : (idx ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      ∀ l : Fin m, l.val ≠ 0 → idx l = ⟨1, by omega⟩) ↔ idx = rem37OffIdx hn := by
    constructor
    · rintro ⟨h0, hrest⟩
      funext l
      by_cases hl : l.val = 0
      · have he : l = ⟨0, by omega⟩ := Fin.ext hl
        rw [he, h0]; simp [rem37OffIdx]
      · simp [rem37OffIdx, hl, hrest l hl]
    · intro heq
      subst heq
      exact ⟨by simp [rem37OffIdx], fun l hl ↦ by simp [rem37OffIdx, hl]⟩
  have hne_0_off : (fun _ : Fin m ↦ (⟨0, by omega⟩ : Fin n)) ≠ rem37OffIdx hn := by
    intro heq
    have h1 := congrFun heq ⟨1, by omega⟩
    simp only [rem37OffIdx, Nat.one_ne_zero, ↓reduceIte, Fin.ext_iff] at h1
    omega
  have hne_diag_off : idx = rem37OffIdx hn → idx ≠ (fun _ ↦ idx ⟨0, by omega⟩) := by
    rintro rfl heq
    have h1 := congrFun heq ⟨1, by omega⟩
    simp only [rem37OffIdx, Nat.one_ne_zero, ↓reduceIte, Fin.ext_iff] at h1
  rw [rem37Tensor_apply]
  simp only [hm, hn, ↓reduceDIte]
  by_cases h0 : idx = (fun _ ↦ ⟨0, by omega⟩)
  · have hdiag : idx = (fun _ ↦ idx ⟨0, by omega⟩) := by simp [h0]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hdiag h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd (h0.symm.trans h) hne_0_off)]
    ring
  · by_cases hoff : idx = rem37OffIdx hn
    · have hnd := hne_diag_off hoff
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mpr hoff) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnd),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hoff h)]
      ring
    · have hncond : ¬ (idx ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
          ∀ l : Fin m, l.val ≠ 0 → idx l = ⟨1, by omega⟩) := fun h ↦ hoff (hcond.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hncond),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hoff),
        add_zero, add_zero]

/-- For `2 ≤ m`, `2 ≤ n`, and `0 ≤ b`, `rem37Tensor m n b` is a $Z$-tensor. -/
theorem isZTensor_rem37Tensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    (rem37Tensor m n b).IsZTensor := by
  intro idx ⟨j, k, hjk⟩
  have hn0 : idx ≠ (fun _ ↦ ⟨0, by omega⟩) :=
    fun e ↦ hjk ((congrFun e j).trans (congrFun e k).symm)
  have hnd : idx ≠ (fun _ ↦ idx ⟨0, by omega⟩) :=
    fun e ↦ hjk ((congrFun e j).trans (congrFun e k).symm)
  rw [rem37Tensor_decomp hm hn b idx,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnd),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), zero_add, zero_add]
  split_ifs <;> linarith

/-- For `2 ≤ m`, `2 ≤ n`, and `0 < b`, `rem37Tensor m n b` is strictly diagonally dominant. -/
theorem isStrictlyDiagDominant_rem37Tensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {b : ℝ}
    (hb : 0 < b) : (rem37Tensor m n b).IsStrictlyDiagDominant := by
  have hm0 : 0 < m := by omega
  intro i
  rw [CubicTensor.offDiagRowAbsSum_apply_of_pos hm0]
  have hterm (idx : Fin m → Fin n) :
      (if idx ⟨0, hm0⟩ = i ∧ idx ≠ (fun _ ↦ i) then |rem37Tensor m n b idx| else 0) =
        if i = ⟨0, by omega⟩ ∧ idx = rem37OffIdx hn then b else 0 := by
    by_cases hc : idx ⟨0, hm0⟩ = i ∧ idx ≠ (fun _ ↦ i)
    · have hnd : idx ≠ (fun _ ↦ idx ⟨0, by omega⟩) := fun e ↦ hc.2 (by simpa [hc.1] using e)
      have hn0 : idx ≠ (fun _ ↦ ⟨0, by omega⟩) := fun e ↦ by
        apply hc.2; funext l; have h1 := congrFun e l; have h2 := congrFun e ⟨0, hm0⟩
        rw [h1, ← h2, hc.1]
      rw [rem37Tensor_decomp hm hn b idx]
      have hnd' : ¬ idx = (fun _ ↦ idx ⟨0, by omega⟩) := hnd
      have hn0' : ¬ idx = (fun _ ↦ ⟨0, by omega⟩) := hn0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), ite_eq_right_iff.mpr (fun h ↦ absurd h hnd'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hn0'), zero_add, zero_add]
      by_cases hoff : idx = rem37OffIdx hn
      · subst hoff
        have hi0 : i = ⟨0, by omega⟩ := by simpa [rem37OffIdx] using hc.1.symm
        simp [hi0, abs_of_pos hb]
      · simp [hoff]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
      by_cases hi0 : i = ⟨0, by omega⟩ ∧ idx = rem37OffIdx hn
      · exfalso; apply hc
        refine ⟨by simp [hi0.1, hi0.2, rem37OffIdx], fun e ↦ ?_⟩
        have h1 := congrFun e ⟨1, by omega⟩
        have h0 := congrFun e ⟨0, hm0⟩
        rw [hi0.2] at h1 h0
        simp only [rem37OffIdx, Nat.one_ne_zero, ↓reduceIte, Fin.ext_iff] at h1 h0
        omega
      · simp [hi0]
  simp_rw [hterm]
  by_cases hi : i = ⟨0, by omega⟩
  · subst hi
    simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [rem37Tensor_decomp hm hn b (fun _ ↦ ⟨0, by omega⟩)]
    have hne : (fun _ : Fin m ↦ (⟨0, by omega⟩ : Fin n)) ≠ rem37OffIdx hn := by
      intro e; have h1 := congrFun e ⟨1, by omega⟩
      simp only [rem37OffIdx, Nat.one_ne_zero, ↓reduceIte, Fin.ext_iff] at h1
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
    linarith
  · simp only [hi, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [rem37Tensor_decomp hm hn b (fun _ ↦ i)]
    have hn0 : (fun _ : Fin m ↦ i) ≠ (fun _ ↦ ⟨0, by omega⟩) :=
      fun e ↦ hi (congrFun e ⟨0, hm0⟩)
    have hne : (fun _ : Fin m ↦ i) ≠ rem37OffIdx hn :=
      fun e ↦ hi (by simpa [rem37OffIdx] using congrFun e ⟨0, hm0⟩)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero, add_zero]
    exact zero_lt_one

/-- Exact homogeneous form formula for `rem37Tensor m n b` (`2 ≤ m`, `2 ≤ n`). -/
theorem homogForm_rem37Tensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (b : ℝ) (x : Fin n → ℝ) :
    (rem37Tensor m n b).homogForm x =
      (∑ i : Fin n, x i ^ m) + b * x ⟨0, by omega⟩ ^ m -
        b * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ ^ (m - 1) := by
  have hm0 : 0 < m := by omega
  rw [CubicTensor.homogForm_def]
  have hterm (idx : Fin m → Fin n) :
      rem37Tensor m n b idx * ∏ k : Fin m, x (idx k) =
        (if idx = (fun _ ↦ idx ⟨0, by omega⟩) then ∏ k : Fin m, x (idx k) else 0) +
          (if idx = (fun _ ↦ ⟨0, by omega⟩) then b * ∏ k : Fin m, x (idx k) else 0) +
          (if idx = rem37OffIdx hn then (-b) * ∏ k : Fin m, x (idx k) else 0) := by
    rw [rem37Tensor_decomp hm hn b idx, add_mul, add_mul]
    simp only [ite_mul, zero_mul, one_mul]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  have hdiag :
      (∑ idx : Fin m → Fin n,
          if idx = (fun _ ↦ idx ⟨0, by omega⟩) then ∏ k : Fin m, x (idx k) else 0) =
        ∑ i : Fin n, x i ^ m := by
    have hbij :
        (∑ idx : Fin m → Fin n,
            if idx = (fun _ ↦ idx ⟨0, by omega⟩) then ∏ k : Fin m, x (idx k) else 0) =
          ∑ i : Fin n, ∏ _k : Fin m, x i := by
      have hterm_diag (idx : Fin m → Fin n) :
          (if idx = (fun _ ↦ idx ⟨0, by omega⟩) then ∏ k : Fin m, x (idx k) else 0) =
            ∑ i : Fin n, if idx = (fun _ ↦ i) then ∏ _k : Fin m, x i else 0 := by
        by_cases hc : idx = (fun _ ↦ idx ⟨0, by omega⟩)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), Finset.sum_eq_single (idx ⟨0, by omega⟩)]
          · simp only [← hc, ↓reduceIte]
            exact Finset.prod_congr rfl fun k _ ↦ by rw [hc]
          · intro i _ hi
            have hne : idx ≠ fun _ ↦ i := fun e ↦ hi (by simp [e])
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
          refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
          have hne : idx ≠ fun _ ↦ i := fun e ↦ hc (by simp [e])
          simp [hne]
      simp_rw [hterm_diag]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hbij]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.prod_const, Finset.card_univ]
  have hoff_prod : ∏ k : Fin m, x (rem37OffIdx hn k) =
      x ⟨0, by omega⟩ * x ⟨1, by omega⟩ ^ (m - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hm0⟩),
      prod_erase_const hm0 (fun k ↦ x (rem37OffIdx hn k)) (x ⟨1, by omega⟩)
        fun l hl ↦ by simp [rem37OffIdx, hl]]
    simp [rem37OffIdx]
  rw [hdiag, hoff_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- For every order `2 ≤ m` (odd or even) and dimension `2 ≤ n`, there exists a $Z$-tensor that
is also a $B$-tensor yet is not positive definite (nor even positive semidefinite). -/
theorem rem37_b_not_isPosDef {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ A : CubicTensor m n ℝ, A.IsZTensor ∧ A.IsBTensor ∧ ¬ A.IsPosDef ∧ ¬ A.IsPosSemidef := by
  have hm0 : 0 < m := by omega
  have hden_pos : 0 < (2 : ℝ) ^ (m - 1) - 1 := by
    have hm1 : 1 ≤ m - 1 := by omega
    have h2 : (2 : ℕ) ≤ 2 ^ (m - 1) := Nat.le_self_pow (by omega) 2
    have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by exact_mod_cast h2
    linarith
  have hnum_pos : 0 < 1 + ((n : ℝ) - 1) * (2 : ℝ) ^ m := by
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hp : 0 ≤ (2 : ℝ) ^ m := by positivity
    nlinarith
  let b : ℝ := (1 + ((n : ℝ) - 1) * 2 ^ m) / ((2 : ℝ) ^ (m - 1) - 1) + 1
  have hb_pos : 0 < b := add_pos (div_pos hnum_pos hden_pos) zero_lt_one
  let A : CubicTensor m n ℝ := rem37Tensor m n b
  have hZ : A.IsZTensor := isZTensor_rem37Tensor hm hn hb_pos.le
  have hdom : A.IsStrictlyDiagDominant := isStrictlyDiagDominant_rem37Tensor hm hn hb_pos
  have hB : A.IsBTensor := (hZ.isBTensor_iff_isStrictlyDiagDominant hm0).mpr hdom
  let i0 : Fin n := ⟨0, by omega⟩
  let x : Fin n → ℝ := fun i ↦ if i = i0 then 1 else 2
  have hneg : A.homogForm x < 0 := by
    rw [homogForm_rem37Tensor hm hn b x]
    have hsum : ∑ i : Fin n, x i ^ m = 1 + ((n : ℝ) - 1) * 2 ^ m := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ m) (Finset.mem_univ i0)]
      have hrest : ∑ i ∈ Finset.univ.erase i0, x i ^ m = ((n : ℝ) - 1) * 2 ^ m := by
        have hterm : ∀ i ∈ Finset.univ.erase i0, x i ^ m = 2 ^ m := fun i hi ↦ by
          simp [x, Finset.ne_of_mem_erase hi]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hx0 : x i0 = 1 := by simp [x]
      rw [hx0, one_pow, hrest]
    have hx0 : x ⟨0, by omega⟩ = 1 := by simp [x, i0]
    have hx1 : x ⟨1, by omega⟩ = 2 := by
      have h10 : (⟨1, by omega⟩ : Fin n) ≠ i0 := Fin.ne_of_val_ne (by simp [i0])
      simp [x, h10]
    rw [hsum, hx0, hx1, one_pow, mul_one]
    have hgt : 1 + ((n : ℝ) - 1) * 2 ^ m < b * ((2 : ℝ) ^ (m - 1) - 1) := by
      have hlt : (1 + ((n : ℝ) - 1) * 2 ^ m) / ((2 : ℝ) ^ (m - 1) - 1) < b := by
        dsimp [b]; linarith
      rwa [div_lt_iff₀ hden_pos] at hlt
    linarith
  have hnpsd : ¬ A.IsPosSemidef := fun hpsd ↦ not_lt_of_ge (hpsd x) hneg
  exact ⟨A, hZ, hB, fun hpd ↦ hnpsd (hpd.isPosSemidef hm0), hnpsd⟩

/-- For every even order `2 ≤ m` and dimension `2 ≤ n`, there exists a $Z$-tensor that is both
a $B$-tensor and a $P$-tensor yet is not positive definite (nor even positive semidefinite). -/
theorem rem37 {m n : ℕ} (he : Even m) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ A : CubicTensor m n ℝ,
      A.IsZTensor ∧ A.IsBTensor ∧ A.IsPTensor ∧ ¬ A.IsPosDef ∧ ¬ A.IsPosSemidef := by
  obtain ⟨A, hZ, hB, hnpd, hnpsd⟩ := rem37_b_not_isPosDef hm hn
  exact ⟨A, hZ, hB, thm36_b he (by omega) hZ hB, hnpd, hnpsd⟩

end EndOfSection3Remark

end Papers.arxiv_1405_1288
