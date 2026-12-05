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

public import PaperLib.LinearAlgebra.NonnegativeTensor.StrongPrimitivity
public import Papers.arxiv_1408_3457.BaseTensor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Strong Primitivity, Tail Positivity, and Degree-`4` Separation on `Fin n`

Formalization of Shao's strong primitivity and strongly primitive degree `η(𝒜)` from Section 4
of Pingzhi Yuan, Zilong He, and Lihua You, *New result and some open problems on the primitive
degree of nonnegative tensors* (`arXiv:1408.3457v1`), proved under standard Lean axioms on
canonical `Hypermatrix` and `Matrix` carriers:

1. Definition-level characterization of `Hypermatrix.IsStronglyPrimitive` and
   `Hypermatrix.strongPrimitiveDegree` on `Fin n`, implication to `Hypermatrix.IsPrimitive` with
   `γ(𝒜) ≤ η(𝒜)`, and equivalence with `Matrix.IsPrimitive` and `Matrix.primitiveIndex` at `m = 2`.
2. Necessary tail positivity (`∀ α, ∃ i, 0 < A (Fin.cons i α)`) for strongly primitive
   hypermatrices on `Fin n`, and strict non-equivalence between primitivity and strong primitivity
   for all orders `3 ≤ m` and dimensions `2 ≤ n` via `baseTensor m n`.
3. Exact entrywise positivity analysis of the iterated Shao powers `𝒜^2`, `𝒜^3`, and `𝒜^k`
   (`4 ≤ k`) of the `3 × 3 × 3` tensor `exampleFourFifteenTensor` with five zero entries, proving
   `η(𝒜) = 4`.

## Main declarations

* `Papers.arxiv_1408_3457.isStronglyPrimitive_fin_iff_and_isLeast`,
  `Papers.arxiv_1408_3457.isPrimitive_and_le_of_isStronglyPrimitive_fin`,
  `Papers.arxiv_1408_3457.isStronglyPrimitive_ofMatrix_fin_iff_and_eq`:
  definition-level characterization of `Hypermatrix.IsStronglyPrimitive` and
  `Hypermatrix.strongPrimitiveDegree` on `Fin n`, comparison `γ(𝒜) ≤ η(𝒜)`, and equivalence with
  matrix primitivity at `m = 2`.
* `Papers.arxiv_1408_3457.exists_pos_cons_fin`,
  `Papers.arxiv_1408_3457.exists_pos_cons_of_isStronglyPrimitive_fin`,
  `Papers.arxiv_1408_3457.not_isStronglyPrimitive_baseTensor`,
  `Papers.arxiv_1408_3457.exists_isPrimitive_not_isStronglyPrimitive_fin`:
  tail positivity for strongly primitive hypermatrices on `Fin n` and separation of primitivity
  from strong primitivity for all `3 ≤ m` and `2 ≤ n` via `baseTensor`.
* `Papers.arxiv_1408_3457.exampleFourFifteenTensor`,
  `Papers.arxiv_1408_3457.exampleFourFifteenTensor_def`,
  `Papers.arxiv_1408_3457.exampleFourFifteenTensor_apply`,
  `Papers.arxiv_1408_3457.isNonneg_exampleFourFifteenTensor`,
  `Papers.arxiv_1408_3457.exampleFourFifteenTensor_eq_zero_iff`,
  `Papers.arxiv_1408_3457.shaoPow_exampleFourFifteenTensor_two_pos_iff`,
  `Papers.arxiv_1408_3457.shaoPow_exampleFourFifteenTensor_three_pos_iff`,
  `Papers.arxiv_1408_3457.shaoPow_exampleFourFifteenTensor_pos_of_four_le`,
  `Papers.arxiv_1408_3457.isStronglyPrimitive_exampleFourFifteenTensor`,
  `Papers.arxiv_1408_3457.strongPrimitiveDegree_exampleFourFifteenTensor`:
  exact positivity of `Hypermatrix.shaoPow exampleFourFifteenTensor k` and `η(𝒜) = 4`.

## Source correspondence

* `arXiv:1408.3457v1`, Section 4:
  * `\label{defn413}` & remarks (lines 1075–1087) ->
    `isStronglyPrimitive_fin_iff_and_isLeast`, `isPrimitive_and_le_of_isStronglyPrimitive_fin`,
    `isStronglyPrimitive_ofMatrix_fin_iff_and_eq`, `not_isStronglyPrimitive_baseTensor`,
    `exists_isPrimitive_not_isStronglyPrimitive_fin`.
  * `\label{pro414}` & `\label{eq42}` (lines 1089–1101) ->
    `exists_pos_cons_fin`, `exists_pos_cons_of_isStronglyPrimitive_fin`.
  * `\label{ex415}` (lines 1103–1142) ->
    `exampleFourFifteenTensor`, `exampleFourFifteenTensor_def`, `exampleFourFifteenTensor_apply`,
    `isNonneg_exampleFourFifteenTensor`, `exampleFourFifteenTensor_eq_zero_iff`,
    `shaoPow_exampleFourFifteenTensor_two_pos_iff`,
    `shaoPow_exampleFourFifteenTensor_three_pos_iff`,
    `shaoPow_exampleFourFifteenTensor_pos_of_four_le`,
    `isStronglyPrimitive_exampleFourFifteenTensor`,
    `strongPrimitiveDegree_exampleFourFifteenTensor`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_1408_3457

/-! ### Section 1: Strong primitivity, matrix equivalence, and separation on `Fin n` -/

/-- Shao's strong-primitivity characterization and least-exponent property of
`A.strongPrimitiveDegree` on `Hypermatrix m (Fin n) ℝ`. -/
theorem isStronglyPrimitive_fin_iff_and_isLeast {m n : ℕ} (A : Hypermatrix m (Fin n) ℝ) :
    (A.IsStronglyPrimitive ↔
      A.IsNonneg ∧ ∃ k > 0, ∀ idx : Fin ((m - 1) ^ k + 1) → Fin n,
        0 < Hypermatrix.shaoPow A k idx) ∧
    (A.IsStronglyPrimitive →
      IsLeast
        {k : ℕ | 0 < k ∧ ∀ idx : Fin ((m - 1) ^ k + 1) → Fin n,
          0 < Hypermatrix.shaoPow A k idx}
        A.strongPrimitiveDegree) :=
  ⟨Hypermatrix.isStronglyPrimitive_iff A, fun hA ↦ hA.isLeast_strongPrimitiveDegree⟩

/-- Every strongly primitive real hypermatrix `A : Hypermatrix m (Fin n) ℝ` of order `2 ≤ m` is
primitive and satisfies `A.primitiveDegree ≤ A.strongPrimitiveDegree`. -/
theorem isPrimitive_and_le_of_isStronglyPrimitive_fin {m n : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsStronglyPrimitive) :
    A.IsPrimitive ∧ A.primitiveDegree ≤ A.strongPrimitiveDegree :=
  ⟨hA.isPrimitive hm, hA.primitiveDegree_le_strongPrimitiveDegree hm⟩

/-- In the matrix case (`m = 2`), for a nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ`,
`Hypermatrix.ofMatrix A` is strongly primitive if and only if `A` is primitive, and
`(Hypermatrix.ofMatrix A).strongPrimitiveDegree = A.primitiveIndex`. -/
theorem isStronglyPrimitive_ofMatrix_fin_iff_and_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    ((Hypermatrix.ofMatrix A).IsStronglyPrimitive ↔ A.IsPrimitive) ∧
      (Hypermatrix.ofMatrix A).strongPrimitiveDegree = A.primitiveIndex :=
  ⟨Hypermatrix.isStronglyPrimitive_ofMatrix_iff A, Hypermatrix.strongPrimitiveDegree_ofMatrix hA⟩

/-! ### Section 2: Necessary tail positivity and separation for `3 ≤ m` -/

/-- For `1 ≤ d` and any strongly primitive hypermatrix `A : Hypermatrix (d + 1) (Fin n) ℝ`, every
tail `α : Fin d → Fin n` admits some head index `i : Fin n` with `0 < A (Fin.cons i α)`. -/
theorem exists_pos_cons_fin {d n : ℕ} (hd : 1 ≤ d) {A : Hypermatrix (d + 1) (Fin n) ℝ}
    (hA : A.IsStronglyPrimitive) (α : Fin d → Fin n) :
    ∃ i : Fin n, 0 < A (Fin.cons i α) :=
  hA.exists_pos_cons hd α

/-- **Tail positivity for strongly primitive hypermatrices on `Fin n`**: for `2 ≤ m` and any
strongly primitive `A : Hypermatrix m (Fin n) ℝ`, every tail `α : Fin (m - 1) → Fin n` admits some
head index `i : Fin n` such that the `(i, α)`-entry of `A` is strictly positive. -/
theorem exists_pos_cons_of_isStronglyPrimitive_fin {m n : ℕ} (hm : 2 ≤ m)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsStronglyPrimitive) (α : Fin (m - 1) → Fin n) :
    ∃ i : Fin n,
      0 < A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel (Nat.one_le_of_lt hm)).symm) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using hA.exists_pos_cons (Nat.succ_pos d) α

/-- For every order `3 ≤ m` and dimension `2 ≤ n`, the majorization-supported base hypermatrix
`baseTensor m n` is not strongly primitive. -/
theorem not_isStronglyPrimitive_baseTensor {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ¬ (baseTensor m n).IsStronglyPrimitive := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  intro hstrong
  let α : Fin (d + 2) → Fin n := fun s ↦ if s.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  obtain ⟨i, hi⟩ := hstrong.exists_pos_cons (d := d + 2) (by omega) α
  have hzero : baseTensor (d + 3) n (Fin.cons i α) = 0 :=
    (Hypermatrix.isMajorizationSupported_iff _).mp (isMajorizationSupported_baseTensor (d + 3) n)
      (Fin.cons i α)
      ⟨(⟨0, by omega⟩ : Fin (d + 2)).succ, (⟨1, by omega⟩ : Fin (d + 2)).succ,
        Nat.succ_ne_zero _, Nat.succ_ne_zero _, fun heq ↦ by
          have hv := congrArg Fin.val heq
          change (if (0 : ℕ) = 0 then 0 else 1) = (if (1 : ℕ) = 0 then 0 else 1) at hv
          simp at hv⟩
  rw [hzero] at hi
  exact lt_irrefl 0 hi

/-- For every order `3 ≤ m` and dimension `2 ≤ n`, there exists a primitive real hypermatrix
`A : Hypermatrix m (Fin n) ℝ` that is not strongly primitive. -/
theorem exists_isPrimitive_not_isStronglyPrimitive_fin {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ ¬ A.IsStronglyPrimitive :=
  ⟨baseTensor m n, isPrimitive_baseTensor (by omega) hn, not_isStronglyPrimitive_baseTensor hm hn⟩

/-! ### Section 3: Order-`3` dimension-`3` tensor with strongly primitive degree `4` -/

/-- Order-`3` dimension-`3` nonnegative hypermatrix equal to `0` on the five `0`-based triples
`![0, 0, 0]`, `![1, 1, 1]`, `![2, 2, 2]`, `![1, 2, 2]`, `![2, 0, 0]` (corresponding to `1`-based
`a_{111}, a_{222}, a_{333}, a_{233}, a_{311}`) and `1` on all other triples. -/
def exampleFourFifteenTensor : Hypermatrix 3 (Fin 3) ℝ :=
  fun idx ↦
    if (idx 0, idx 1, idx 2) = (0, 0, 0) ∨ (idx 0, idx 1, idx 2) = (1, 1, 1) ∨
        (idx 0, idx 1, idx 2) = (2, 2, 2) ∨ (idx 0, idx 1, idx 2) = (1, 2, 2) ∨
        (idx 0, idx 1, idx 2) = (2, 0, 0) then 0 else 1

/-- Definitional expansion of `exampleFourFifteenTensor`. -/
theorem exampleFourFifteenTensor_def :
    exampleFourFifteenTensor = fun idx ↦
      if (idx 0, idx 1, idx 2) = (0, 0, 0) ∨ (idx 0, idx 1, idx 2) = (1, 1, 1) ∨
          (idx 0, idx 1, idx 2) = (2, 2, 2) ∨ (idx 0, idx 1, idx 2) = (1, 2, 2) ∨
          (idx 0, idx 1, idx 2) = (2, 0, 0) then 0 else 1 := by
  rfl

/-- Pointwise evaluation formula for `exampleFourFifteenTensor`. -/
@[simp, grind =] theorem exampleFourFifteenTensor_apply (idx : Fin 3 → Fin 3) :
    exampleFourFifteenTensor idx =
      if (idx 0, idx 1, idx 2) = (0, 0, 0) ∨ (idx 0, idx 1, idx 2) = (1, 1, 1) ∨
          (idx 0, idx 1, idx 2) = (2, 2, 2) ∨ (idx 0, idx 1, idx 2) = (1, 2, 2) ∨
          (idx 0, idx 1, idx 2) = (2, 0, 0) then 0 else 1 := by
  rfl

/-- `exampleFourFifteenTensor` is entrywise nonnegative. -/
theorem isNonneg_exampleFourFifteenTensor : exampleFourFifteenTensor.IsNonneg := fun idx ↦ by
  rw [exampleFourFifteenTensor_apply]
  split_ifs <;> norm_num

private lemma fin3_eq_vec3_iff (idx : Fin 3 → Fin 3) (a b c : Fin 3) :
    idx = ![a, b, c] ↔ (idx 0, idx 1, idx 2) = (a, b, c) := by
  constructor
  · rintro rfl
    rfl
  · intro h
    funext s
    fin_cases s
    · exact congrArg Prod.fst h
    · exact congrArg (Prod.fst ∘ Prod.snd) h
    · exact congrArg (Prod.snd ∘ Prod.snd) h

/-- `exampleFourFifteenTensor` vanishes precisely on `![0, 0, 0]`, `![1, 1, 1]`, `![2, 2, 2]`,
`![1, 2, 2]`, and `![2, 0, 0]`. -/
theorem exampleFourFifteenTensor_eq_zero_iff (idx : Fin 3 → Fin 3) :
    exampleFourFifteenTensor idx = 0 ↔
      idx = ![0, 0, 0] ∨ idx = ![1, 1, 1] ∨ idx = ![2, 2, 2] ∨
        idx = ![1, 2, 2] ∨ idx = ![2, 0, 0] := by
  rw [exampleFourFifteenTensor_apply]
  simp only [fin3_eq_vec3_iff]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 one_ne_zero, fun h' ↦ absurd h' h⟩

private lemma exampleFourFifteenTensor_pos_of_ne {u v : Fin 3} (huv : u ≠ v) (i : Fin 3) :
    0 < exampleFourFifteenTensor ![i, u, v] := by
  rw [exampleFourFifteenTensor_apply]
  split_ifs with h
  · exfalso
    rcases h with h | h | h | h | h <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Prod.mk.injEq] at h
        exact huv (h.2.1.trans h.2.2.symm)
  · exact zero_lt_one

private noncomputable def pairStep (S₁ S₂ : Finset (Fin 3)) : Finset (Fin 3) :=
  by classical exact Finset.univ.filter fun i ↦
    ∃ u ∈ S₁, ∃ v ∈ S₂, 0 < exampleFourFifteenTensor ![i, u, v]

private lemma mem_pairStep {S₁ S₂ : Finset (Fin 3)} {i : Fin 3} :
    i ∈ pairStep S₁ S₂ ↔ ∃ u ∈ S₁, ∃ v ∈ S₂, 0 < exampleFourFifteenTensor ![i, u, v] := by
  classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

private lemma exists_mem_ne_of_one_lt_card {S : Finset (Fin 3)} (hS : 1 < S.card) (v : Fin 3) :
    ∃ u ∈ S, u ≠ v := by
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hS
  by_cases hav : a = v
  · exact ⟨b, hb, fun hbv ↦ hab (hav.trans hbv.symm)⟩
  · exact ⟨a, ha, hav⟩

private lemma pairStep_eq_univ_of_exists_ne {S₁ S₂ : Finset (Fin 3)}
    (h : ∃ u ∈ S₁, ∃ v ∈ S₂, u ≠ v) :
    pairStep S₁ S₂ = Finset.univ := by
  rcases h with ⟨u, hu, v, hv, huv⟩
  exact Finset.eq_univ_iff_forall.mpr fun i ↦
    mem_pairStep.mpr ⟨u, hu, v, hv, exampleFourFifteenTensor_pos_of_ne huv i⟩

private lemma pairStep_eq_univ_of_one_lt_card_left {S₁ S₂ : Finset (Fin 3)}
    (hS₁ : 1 < S₁.card) (hS₂ : S₂.Nonempty) :
    pairStep S₁ S₂ = Finset.univ := by
  rcases hS₂ with ⟨v, hv⟩
  obtain ⟨u, hu, huv⟩ := exists_mem_ne_of_one_lt_card hS₁ v
  exact pairStep_eq_univ_of_exists_ne ⟨u, hu, v, hv, huv⟩

private lemma pairStep_eq_univ_of_one_lt_card_right {S₁ S₂ : Finset (Fin 3)}
    (hS₁ : S₁.Nonempty) (hS₂ : 1 < S₂.card) :
    pairStep S₁ S₂ = Finset.univ := by
  rcases hS₁ with ⟨u, hu⟩
  obtain ⟨v, hv, hvu⟩ := exists_mem_ne_of_one_lt_card hS₂ u
  exact pairStep_eq_univ_of_exists_ne ⟨u, hu, v, hv, hvu.symm⟩

private lemma pairStep_singleton_ne {u v : Fin 3} (huv : u ≠ v) :
    pairStep {u} {v} = Finset.univ :=
  pairStep_eq_univ_of_exists_ne
    ⟨u, Finset.mem_singleton_self u, v, Finset.mem_singleton_self v, huv⟩

private lemma pairStep_zero_zero : pairStep {0} {0} = {1} := by
  ext i
  fin_cases i <;> simp [mem_pairStep]

private lemma pairStep_one_one : pairStep {1} {1} = {0, 2} := by
  ext i
  fin_cases i <;> simp [mem_pairStep]

private lemma pairStep_two_two : pairStep {2} {2} = {0} := by
  ext i
  fin_cases i <;> simp [mem_pairStep]

private noncomputable def colSupp (r : ℕ) (α : Fin (2 ^ r) → Fin 3) : Finset (Fin 3) :=
  by classical exact Finset.univ.filter fun i ↦
    0 < Hypermatrix.shaoPow exampleFourFifteenTensor r (Fin.cons i α)

private lemma mem_colSupp {r : ℕ} {α : Fin (2 ^ r) → Fin 3} {i : Fin 3} :
    i ∈ colSupp r α ↔ 0 < Hypermatrix.shaoPow exampleFourFifteenTensor r (Fin.cons i α) := by
  classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

private def leftHalf {r : ℕ} (α : Fin (2 ^ (r + 1)) → Fin 3) : Fin (2 ^ r) → Fin 3 :=
  fun l ↦ α (Fin.cast (pow_succ' 2 r).symm (finProdFinEquiv ((0 : Fin 2), l)))

private def rightHalf {r : ℕ} (α : Fin (2 ^ (r + 1)) → Fin 3) : Fin (2 ^ r) → Fin 3 :=
  fun l ↦ α (Fin.cast (pow_succ' 2 r).symm (finProdFinEquiv ((1 : Fin 2), l)))

private lemma eq_iff_leftHalf_and_rightHalf {r : ℕ} (α β : Fin (2 ^ (r + 1)) → Fin 3) :
    α = β ↔ leftHalf α = leftHalf β ∧ rightHalf α = rightHalf β := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun t ↦ ?_⟩
  set p := finProdFinEquiv.symm (Fin.cast (pow_succ' 2 r) t)
  have ht : t = Fin.cast (pow_succ' 2 r).symm (finProdFinEquiv p) := by
    have hp : finProdFinEquiv p = Fin.cast (pow_succ' 2 r) t :=
      finProdFinEquiv.apply_symm_apply _
    rw [hp]
    rfl
  rcases p with ⟨j, l⟩
  rw [ht]
  fin_cases j
  · exact congrFun h0 l
  · exact congrFun h1 l

private lemma mul_three_pos_iff_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 < a * (b * c) ↔ 0 < a ∧ 0 < b ∧ 0 < c := by
  constructor
  · intro h
    have ha_pos : 0 < a := lt_of_le_of_ne ha (left_ne_zero_of_mul h.ne').symm
    have hbc_ne : b * c ≠ 0 := right_ne_zero_of_mul h.ne'
    exact ⟨ha_pos, lt_of_le_of_ne hb (left_ne_zero_of_mul hbc_ne).symm,
      lt_of_le_of_ne hc (right_ne_zero_of_mul hbc_ne).symm⟩
  · rintro ⟨ha', hb', hc'⟩
    exact mul_pos ha' (mul_pos hb' hc')

private lemma shaoPow_exampleFourFifteen_swap {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (idx : Fin ((3 - 1) ^ k₁ + 1) → Fin 3) :
    Hypermatrix.shaoPow exampleFourFifteenTensor k₁ idx =
      Hypermatrix.shaoPow exampleFourFifteenTensor k₂
        (idx ∘ Fin.cast (congrArg (fun k ↦ (3 - 1) ^ k + 1) hk.symm)) := by
  subst hk
  rfl

private lemma shaoPow_exampleFourFifteen_one_eq :
    Hypermatrix.shaoPow exampleFourFifteenTensor 1 = exampleFourFifteenTensor := by
  rw [Hypermatrix.shaoPow_one (by decide : 1 ≤ 3)]
  rfl

private lemma colSupp_succ (r : ℕ) (α : Fin (2 ^ (r + 1)) → Fin 3) :
    colSupp (r + 1) α = pairStep (colSupp r (leftHalf α)) (colSupp r (rightHalf α)) := by
  ext i
  rw [mem_colSupp, mem_pairStep]
  rw [shaoPow_exampleFourFifteen_swap (Nat.add_comm r 1),
    Hypermatrix.shaoPow_add (by decide : 1 ≤ 3) exampleFourFifteenTensor 1 r,
    Hypermatrix.castOrder_apply]
  have hcons :
      ((Fin.cons i α ∘ Fin.cast (congrArg (fun k ↦ (3 - 1) ^ k + 1) (Nat.add_comm r 1).symm)) ∘
        Fin.cast (by simp [Nat.pow_add])) =
        Fin.cons i (α ∘ Fin.cast (pow_succ' 2 r).symm) := by
    funext s
    cases s using Fin.cases with
    | zero => rfl
    | succ t => rfl
  rw [hcons, Hypermatrix.generalMulTensor_cons, Hypermatrix.generalMul_def]
  have h1 : ∀ m : Fin 2 → Fin 3,
      Hypermatrix.shaoPow exampleFourFifteenTensor 1 (Fin.cons i m) =
        exampleFourFifteenTensor ![i, m 0, m 1] := fun m ↦ by
    rw [shaoPow_exampleFourFifteen_one_eq]
    congr 1
    funext s
    fin_cases s <;> rfl
  simp_rw [h1]
  have hpow_nn := isNonneg_exampleFourFifteenTensor.shaoPow r
  have hprod (m : Fin ((3 - 1) ^ 1) → Fin 3) :
      (∏ j : Fin ((3 - 1) ^ 1),
        Hypermatrix.shaoPow exampleFourFifteenTensor r
          (Fin.cons (m j) fun l ↦
            (α ∘ Fin.cast (pow_succ' 2 r).symm) (finProdFinEquiv (j, l)))) =
        Hypermatrix.shaoPow exampleFourFifteenTensor r (Fin.cons (m 0) (leftHalf α)) *
          Hypermatrix.shaoPow exampleFourFifteenTensor r (Fin.cons (m 1) (rightHalf α)) :=
    Fin.prod_univ_two _
  rw [Finset.sum_pos_iff_of_nonneg (fun m _ ↦ mul_nonneg (isNonneg_exampleFourFifteenTensor _)
    (Finset.prod_nonneg fun j _ ↦ hpow_nn _))]
  constructor
  · rintro ⟨m, -, hpos⟩
    rw [hprod] at hpos
    obtain ⟨ha, hb, hc⟩ := (mul_three_pos_iff_of_nonneg
      (isNonneg_exampleFourFifteenTensor _) (hpow_nn _) (hpow_nn _)).mp hpos
    exact ⟨m 0, mem_colSupp.mpr hb, m 1, mem_colSupp.mpr hc, ha⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨![u, v], Finset.mem_univ _, ?_⟩
    rw [hprod]
    exact mul_pos huv (mul_pos (mem_colSupp.mp hu) (mem_colSupp.mp hv))

private lemma colSupp_zero (α : Fin (2 ^ 0) → Fin 3) : colSupp 0 α = {α 0} := by
  ext i
  rw [mem_colSupp, Finset.mem_singleton, Hypermatrix.shaoPow_zero,
    Hypermatrix.unitTensor_apply_of_pos (r := 2) (by decide)]
  have hall : (∀ j : Fin 2,
      (Fin.cons i α : Fin 2 → Fin 3) j = (Fin.cons i α : Fin 2 → Fin 3) ⟨0, by decide⟩) ↔
      i = α 0 := by
    rw [Fin.forall_fin_two]
    simp [eq_comm]
  change (0 < if (∀ j : Fin 2,
      (Fin.cons i α : Fin 2 → Fin 3) j = (Fin.cons i α : Fin 2 → Fin 3) ⟨0, by decide⟩)
    then (1 : ℝ) else 0) ↔ i = α 0
  simp only [hall]
  split_ifs with h <;> simp [h]

private lemma colSupp_one_eq_pairStep (α : Fin (2 ^ 1) → Fin 3) :
    colSupp 1 α = pairStep {α 0} {α 1} := by
  rw [colSupp_succ 0 α, colSupp_zero, colSupp_zero]
  rfl

private lemma colSupp_one_zero_zero : colSupp 1 ![0, 0] = {1} := by
  rw [colSupp_one_eq_pairStep]
  exact pairStep_zero_zero

private lemma colSupp_one_one_one : colSupp 1 ![1, 1] = {0, 2} := by
  rw [colSupp_one_eq_pairStep]
  exact pairStep_one_one

private lemma colSupp_one_two_two : colSupp 1 ![2, 2] = {0} := by
  rw [colSupp_one_eq_pairStep]
  exact pairStep_two_two

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

private lemma colSupp_one_one_lt_card {α : Fin (2 ^ 1) → Fin 3} (h0 : α ≠ ![0, 0])
    (h2 : α ≠ ![2, 2]) :
    1 < (colSupp 1 α).card := by
  by_cases hne : α 0 ≠ α 1
  · rw [colSupp_one_eq_pairStep, pairStep_singleton_ne hne]
    decide
  · push Not at hne
    have hα : α = ![α 0, α 0] := by
      funext s; fin_cases s <;> simp [hne]
    rcases fin3_cases (α 0) with ha0 | ha1 | ha2
    · exact absurd (by simpa [ha0] using hα) h0
    · have h11 : α = ![1, 1] := by simpa [ha1] using hα
      rw [h11, colSupp_one_one_one]
      decide
    · exact absurd (by simpa [ha2] using hα) h2

private lemma colSupp_one_nonempty (α : Fin (2 ^ 1) → Fin 3) : (colSupp 1 α).Nonempty := by
  by_cases h0 : α = ![0, 0]
  · rw [h0, colSupp_one_zero_zero]; exact Finset.singleton_nonempty 1
  · by_cases h2 : α = ![2, 2]
    · rw [h2, colSupp_one_two_two]; exact Finset.singleton_nonempty 0
    · exact Finset.card_pos.mp (Nat.lt_trans Nat.zero_lt_one (colSupp_one_one_lt_card h0 h2))

private lemma colSupp_two_twos : colSupp 2 ![2, 2, 2, 2] = {1} := by
  have hl : leftHalf (r := 1) ![2, 2, 2, 2] = ![2, 2] := by funext l; fin_cases l <;> rfl
  have hr : rightHalf (r := 1) ![2, 2, 2, 2] = ![2, 2] := by funext l; fin_cases l <;> rfl
  rw [colSupp_succ 1, hl, hr, colSupp_one_two_two, pairStep_zero_zero]

private lemma colSupp_two_zeros : colSupp 2 ![0, 0, 0, 0] = {0, 2} := by
  have hl : leftHalf (r := 1) ![0, 0, 0, 0] = ![0, 0] := by funext l; fin_cases l <;> rfl
  have hr : rightHalf (r := 1) ![0, 0, 0, 0] = ![0, 0] := by funext l; fin_cases l <;> rfl
  rw [colSupp_succ 1, hl, hr, colSupp_one_zero_zero, pairStep_one_one]

private lemma colSupp_two_eq_univ {α : Fin (2 ^ 2) → Fin 3} (h2 : α ≠ ![2, 2, 2, 2])
    (h0 : α ≠ ![0, 0, 0, 0]) :
    colSupp 2 α = Finset.univ := by
  rw [colSupp_succ 1]
  set β₁ := leftHalf (r := 1) α
  set β₂ := rightHalf (r := 1) α
  by_cases hβ₁_0 : β₁ = ![0, 0]
  · by_cases hβ₂_0 : β₂ = ![0, 0]
    · exfalso
      apply h0
      rw [eq_iff_leftHalf_and_rightHalf (r := 1)]
      exact ⟨hβ₁_0.trans (by funext l; fin_cases l <;> rfl),
        hβ₂_0.trans (by funext l; fin_cases l <;> rfl)⟩
    · by_cases hβ₂_2 : β₂ = ![2, 2]
      · rw [hβ₁_0, hβ₂_2, colSupp_one_zero_zero, colSupp_one_two_two]
        exact pairStep_singleton_ne (by decide)
      · exact pairStep_eq_univ_of_one_lt_card_right (colSupp_one_nonempty β₁)
          (colSupp_one_one_lt_card hβ₂_0 hβ₂_2)
  · by_cases hβ₁_2 : β₁ = ![2, 2]
    · by_cases hβ₂_2 : β₂ = ![2, 2]
      · exfalso
        apply h2
        rw [eq_iff_leftHalf_and_rightHalf (r := 1)]
        exact ⟨hβ₁_2.trans (by funext l; fin_cases l <;> rfl),
          hβ₂_2.trans (by funext l; fin_cases l <;> rfl)⟩
      · by_cases hβ₂_0 : β₂ = ![0, 0]
        · rw [hβ₁_2, hβ₂_0, colSupp_one_two_two, colSupp_one_zero_zero]
          exact pairStep_singleton_ne (by decide)
        · exact pairStep_eq_univ_of_one_lt_card_right (colSupp_one_nonempty β₁)
            (colSupp_one_one_lt_card hβ₂_0 hβ₂_2)
    · exact pairStep_eq_univ_of_one_lt_card_left
        (colSupp_one_one_lt_card hβ₁_0 hβ₁_2) (colSupp_one_nonempty β₂)

private lemma cons_eq_cons_iff {d : ℕ} {i j : Fin 3} {α β : Fin d → Fin 3} :
    (Fin.cons i α : Fin (d + 1) → Fin 3) = Fin.cons j β ↔ i = j ∧ α = β :=
  ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrArg Fin.tail h⟩,
   fun ⟨hi, hα⟩ ↦ by rw [hi, hα]⟩

private lemma fin3_mem_one_iff (x : Fin 3) :
    x ∈ ({1} : Finset (Fin 3)) ↔ x ≠ 0 ∧ x ≠ 2 := by
  fin_cases x <;> decide

private lemma fin3_mem_zero_two_iff (x : Fin 3) :
    x ∈ ({0, 2} : Finset (Fin 3)) ↔ x ≠ 1 := by
  fin_cases x <;> decide

/-- **Exact positivity of the second Shao power of `exampleFourFifteenTensor`**: an entry of
`Hypermatrix.shaoPow exampleFourFifteenTensor 2` (order `5`, dimension `3`) is strictly positive
if and only if its multi-index is distinct from `![0, 2, 2, 2, 2]`, `![1, 0, 0, 0, 0]`, and
`![2, 2, 2, 2, 2]` (corresponding to `1`-based `a_{13333}, a_{21111}, a_{33333}`). -/
theorem shaoPow_exampleFourFifteenTensor_two_pos_iff
    (idx : Fin ((3 - 1) ^ 2 + 1) → Fin 3) :
    0 < Hypermatrix.shaoPow exampleFourFifteenTensor 2 idx ↔
      idx ≠ ![0, 2, 2, 2, 2] ∧ idx ≠ ![1, 0, 0, 0, 0] ∧ idx ≠ ![2, 2, 2, 2, 2] := by
  rw [← Fin.cons_self_tail idx, ← mem_colSupp]
  set i : Fin 3 := idx 0
  set α : Fin (2 ^ 2) → Fin 3 := Fin.tail idx
  have hc02 : (![0, 2, 2, 2, 2] : Fin 5 → Fin 3) = Fin.cons 0 ![2, 2, 2, 2] := rfl
  have hc10 : (![1, 0, 0, 0, 0] : Fin 5 → Fin 3) = Fin.cons 1 ![0, 0, 0, 0] := rfl
  have hc22 : (![2, 2, 2, 2, 2] : Fin 5 → Fin 3) = Fin.cons 2 ![2, 2, 2, 2] := rfl
  rw [hc02, hc10, hc22, ne_eq, ne_eq, ne_eq, cons_eq_cons_iff, cons_eq_cons_iff, cons_eq_cons_iff]
  by_cases h2 : α = ![2, 2, 2, 2]
  · have h20 : (![2, 2, 2, 2] : Fin 4 → Fin 3) ≠ ![0, 0, 0, 0] := fun h ↦ by
      have := congrFun h 0; norm_num at this
    rw [h2, colSupp_two_twos, fin3_mem_one_iff]
    simp [h20]
  · by_cases h0 : α = ![0, 0, 0, 0]
    · have h02 : (![0, 0, 0, 0] : Fin 4 → Fin 3) ≠ ![2, 2, 2, 2] := fun h ↦ by
        have := congrFun h 0; norm_num at this
      rw [h0, colSupp_two_zeros, fin3_mem_zero_two_iff]
      simp [h02]
    · rw [colSupp_two_eq_univ h2 h0]
      simp [h2, h0]

private lemma const_two_fin4_eq : (fun _ : Fin (2 ^ 2) ↦ (2 : Fin 3)) = ![2, 2, 2, 2] := by
  funext s; fin_cases s <;> rfl

private lemma colSupp_two_one_lt_card {α : Fin (2 ^ 2) → Fin 3} (h2 : α ≠ fun _ ↦ 2) :
    1 < (colSupp 2 α).card := by
  have h2' : α ≠ ![2, 2, 2, 2] := fun h ↦ h2 (h.trans const_two_fin4_eq.symm)
  by_cases h0 : α = ![0, 0, 0, 0]
  · rw [h0, colSupp_two_zeros]; decide
  · rw [colSupp_two_eq_univ h2' h0]; decide

private lemma colSupp_two_nonempty (α : Fin (2 ^ 2) → Fin 3) : (colSupp 2 α).Nonempty := by
  by_cases h2 : α = fun _ ↦ 2
  · rw [h2, const_two_fin4_eq, colSupp_two_twos]; exact Finset.singleton_nonempty 1
  · exact Finset.card_pos.mp (Nat.lt_trans Nat.zero_lt_one (colSupp_two_one_lt_card h2))

private lemma colSupp_three_const_two : colSupp 3 (fun _ ↦ 2) = {0, 2} := by
  rw [colSupp_succ 2]
  change pairStep (colSupp 2 (fun _ ↦ 2)) (colSupp 2 (fun _ ↦ 2)) = {0, 2}
  rw [const_two_fin4_eq, colSupp_two_twos, pairStep_one_one]

private lemma colSupp_three_eq_univ {α : Fin (2 ^ 3) → Fin 3} (h : α ≠ fun _ ↦ 2) :
    colSupp 3 α = Finset.univ := by
  rw [colSupp_succ 2]
  by_cases hl : leftHalf (r := 2) α = fun _ ↦ 2
  · have hr : rightHalf (r := 2) α ≠ fun _ ↦ 2 := fun hr ↦
      h ((eq_iff_leftHalf_and_rightHalf (r := 2) α (fun _ ↦ 2)).mpr ⟨hl, hr⟩)
    exact pairStep_eq_univ_of_one_lt_card_right (colSupp_two_nonempty _)
      (colSupp_two_one_lt_card hr)
  · exact pairStep_eq_univ_of_one_lt_card_left (colSupp_two_one_lt_card hl)
      (colSupp_two_nonempty _)

/-- **Exact positivity of the third Shao power of `exampleFourFifteenTensor`**: an entry of
`Hypermatrix.shaoPow exampleFourFifteenTensor 3` (order `9`, dimension `3`) is strictly positive
if and only if its multi-index is distinct from `Fin.cons 1 (fun _ ↦ 2)` (corresponding to
`1`-based `a_{233333333}^{(3)}`). -/
theorem shaoPow_exampleFourFifteenTensor_three_pos_iff
    (idx : Fin ((3 - 1) ^ 3 + 1) → Fin 3) :
    0 < Hypermatrix.shaoPow exampleFourFifteenTensor 3 idx ↔ idx ≠ Fin.cons 1 (fun _ ↦ 2) := by
  rw [← Fin.cons_self_tail idx, ← mem_colSupp, ne_eq, cons_eq_cons_iff]
  set i : Fin 3 := idx 0
  set α : Fin (2 ^ 3) → Fin 3 := Fin.tail idx
  by_cases h : α = fun _ ↦ 2
  · rw [h, colSupp_three_const_two, fin3_mem_zero_two_iff]
    simp
  · rw [colSupp_three_eq_univ h]
    exact ⟨fun _ ⟨_, h'⟩ ↦ h h', fun _ ↦ Finset.mem_univ i⟩

private lemma colSupp_three_one_lt_card (α : Fin (2 ^ 3) → Fin 3) : 1 < (colSupp 3 α).card := by
  by_cases h : α = fun _ ↦ 2
  · rw [h, colSupp_three_const_two]; decide
  · rw [colSupp_three_eq_univ h]; decide

private lemma colSupp_four_eq_univ (α : Fin (2 ^ 4) → Fin 3) : colSupp 4 α = Finset.univ := by
  rw [colSupp_succ 3]
  have hcard := colSupp_three_one_lt_card (rightHalf (r := 3) α)
  exact pairStep_eq_univ_of_one_lt_card_left (colSupp_three_one_lt_card (leftHalf (r := 3) α))
    (Finset.card_pos.mp (Nat.lt_trans Nat.zero_lt_one hcard))

private lemma shaoPow_exampleFourFifteenTensor_four_pos
    (idx : Fin ((3 - 1) ^ 4 + 1) → Fin 3) :
    0 < Hypermatrix.shaoPow exampleFourFifteenTensor 4 idx := by
  rw [← Fin.cons_self_tail idx, ← mem_colSupp, colSupp_four_eq_univ]
  exact Finset.mem_univ _

/-- For every exponent `4 ≤ k`, every entry of `Hypermatrix.shaoPow exampleFourFifteenTensor k` is
strictly positive. -/
theorem shaoPow_exampleFourFifteenTensor_pos_of_four_le {k : ℕ} (hk : 4 ≤ k)
    (idx : Fin ((3 - 1) ^ k + 1) → Fin 3) :
    0 < Hypermatrix.shaoPow exampleFourFifteenTensor k idx := by
  have huniv : ∀ m ≥ 4, ∀ α : Fin (2 ^ m) → Fin 3, colSupp m α = Finset.univ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact colSupp_four_eq_univ
    | succ m _ ih =>
      intro α
      rw [colSupp_succ m, ih (leftHalf α), ih (rightHalf α)]
      exact pairStep_eq_univ_of_one_lt_card_left (by decide) Finset.univ_nonempty
  rw [← Fin.cons_self_tail idx, ← mem_colSupp, huniv k hk (Fin.tail idx)]
  exact Finset.mem_univ _

/-- `exampleFourFifteenTensor` is strongly primitive. -/
theorem isStronglyPrimitive_exampleFourFifteenTensor :
    exampleFourFifteenTensor.IsStronglyPrimitive :=
  ⟨isNonneg_exampleFourFifteenTensor, 4, by decide, shaoPow_exampleFourFifteenTensor_four_pos⟩

/-- `exampleFourFifteenTensor` has strongly primitive degree `4`. -/
theorem strongPrimitiveDegree_exampleFourFifteenTensor :
    exampleFourFifteenTensor.strongPrimitiveDegree = 4 := by
  have hsp := isStronglyPrimitive_exampleFourFifteenTensor
  have hle : exampleFourFifteenTensor.strongPrimitiveDegree ≤ 4 :=
    hsp.isLeast_strongPrimitiveDegree.2 ⟨by decide, shaoPow_exampleFourFifteenTensor_four_pos⟩
  have hpos : 0 < exampleFourFifteenTensor.strongPrimitiveDegree := hsp.strongPrimitiveDegree_pos
  have hpow := hsp.isLeast_strongPrimitiveDegree.1.2
  by_contra hne
  rcases (by omega : exampleFourFifteenTensor.strongPrimitiveDegree = 1 ∨
      exampleFourFifteenTensor.strongPrimitiveDegree = 2 ∨
      exampleFourFifteenTensor.strongPrimitiveDegree = 3) with h1 | h2 | h3
  · rw [h1, Hypermatrix.shaoPow_one (by decide : 1 ≤ 3)] at hpow
    have h0 := hpow (fun _ ↦ 0)
    rw [Hypermatrix.castOrder_apply, exampleFourFifteenTensor_apply] at h0
    norm_num at h0
  · rw [h2] at hpow
    exact ((shaoPow_exampleFourFifteenTensor_two_pos_iff ![0, 2, 2, 2, 2]).mp
      (hpow ![0, 2, 2, 2, 2])).1 rfl
  · rw [h3] at hpow
    exact (shaoPow_exampleFourFifteenTensor_three_pos_iff (Fin.cons 1 (fun _ ↦ 2))).mp
      (hpow (Fin.cons 1 (fun _ ↦ 2))) rfl

end Papers.arxiv_1408_3457
