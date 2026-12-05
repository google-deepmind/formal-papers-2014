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

import Mathlib.Tactic.FinCases

/-!
# Irreducibility, Matrix Primitivity Characterization, and the Conjecture Counterexample

Section 4 of `arXiv:1408.3457v1`
(`arXiv:1408.3457`), together with full positive and negative resolution of the
irreducibility-and-index-primitivity conjecture, proved under standard Lean axioms:

1. Finite-subset characterizations `isReducible_fin_iff` and `isIrreducible_fin_forall_iff`, and
   the order-`2` matrix bridge `isIrreducible_ofMatrix_fin_iff`.
2. Matrix characterization
   `matrix_isPrimitive_fin_iff_isIrreducible_and_exists_isIndexPrimitive` (`1 ≤ n`).
3. Predicate `IrreduciblePrimitiveAtEquiv`, unconditional forward implication
   `isIrreducible_and_exists_isIndexPrimitive_of_isPrimitive_fin`, positive cases
   `irreduciblePrimitiveAtEquiv_two` (`m = 2`, `2 ≤ n`) and `irreduciblePrimitiveAtEquiv_dim_two`
   (`n = 2`, `2 ≤ m`), and counterexample `irreducibleNotPrimWitness` proving
   `¬ IrreduciblePrimitiveAtEquiv 3 3`.

## Source correspondence

* `arXiv:1408.3457v1`, Section 4:
  * `\label{defn43}` -> `isReducible_fin_iff`, `isIrreducible_fin_forall_iff`,
    `isIrreducible_ofMatrix_fin_iff`.
  * `\label{pro44}` -> `matrix_isPrimitive_fin_iff_isIrreducible_and_exists_isIndexPrimitive`.
  * `\label{con45}` -> `IrreduciblePrimitiveAtEquiv`,
    `isIrreducible_and_exists_isIndexPrimitive_of_isPrimitive_fin`,
    `irreduciblePrimitiveAtEquiv_two`, `irreduciblePrimitiveAtEquiv_dim_two`,
    `irreducibleNotPrimWitness`, `not_irreduciblePrimitiveAtEquiv_three_three`.

## Formalization Notes

None (`\label{con45}` is posed as an open conjecture in `arXiv:1408.3457v1` and shown here to
hold for `m = 2` and `n = 2` while failing at `(m, n) = (3, 3)`).
-/

public section

namespace Papers.arxiv_1408_3457

/-! ### Section 1: Chang–Pearson–Zhang reducibility and matrix primitivity on `Fin n` -/

/-- Chang–Pearson–Zhang reducibility on `Hypermatrix m (Fin n) ℝ` (`1 ≤ m`) over nonempty proper
finite index subsets `I : Finset (Fin n)`. -/
theorem isReducible_fin_iff {m n : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m (Fin n) ℝ) :
    A.IsReducible ↔ ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧
      ∀ i ∈ I, ∀ α : Fin (m - 1) → Fin n, (∀ s, α s ∉ I) →
        A (Fin.cons i α ∘ Fin.cast (by omega)) = 0 := by
  rw [Hypermatrix.isReducible_iff]
  constructor
  · rintro ⟨hr, S, ⟨i₀, hi₀⟩, hS_univ, hzero⟩
    classical
    let I : Finset (Fin n) := Finset.univ.filter (· ∈ S)
    refine ⟨I, ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩, fun heq ↦
      hS_univ (Set.eq_univ_iff_forall.mpr fun u ↦
        (Finset.mem_filter.mp (heq ▸ Finset.mem_univ u)).2), fun i hi α hα ↦ ?_⟩
    refine hzero (Fin.cons i α ∘ Fin.cast (by omega)) ?_ fun k hk ↦ ?_
    · have hc : Fin.cast (by omega : m = m - 1 + 1) ⟨0, hr⟩ = 0 := Fin.ext rfl
      simp only [Function.comp_apply, hc, Fin.cons_zero]
      exact (Finset.mem_filter.mp hi).2
    · have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
      let p : Fin (m - 1) := ⟨k.1 - 1, by omega⟩
      have hkp : Fin.cast (by omega : m = m - 1 + 1) k = p.succ :=
        Fin.ext (by simp [p]; omega)
      simp only [Function.comp_apply, hkp, Fin.cons_succ]
      exact fun hpS ↦ hα p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpS⟩)
  · rintro ⟨I, hI_ne, hI_univ, hzero⟩
    refine ⟨hm, (I : Set (Fin n)), Finset.coe_nonempty.mpr hI_ne,
      fun heq ↦ hI_univ (Finset.coe_eq_univ.mp heq), fun idx h0 hrest ↦ ?_⟩
    let α : Fin (m - 1) → Fin n := fun s ↦ idx (Fin.cast (by omega : m - 1 + 1 = m) s.succ)
    have hcons : Fin.cons (idx ⟨0, hm⟩) α ∘ Fin.cast (by omega : m = m - 1 + 1) = idx := by
      ext q
      by_cases hq : q.1 = 0
      · obtain rfl : q = ⟨0, hm⟩ := Fin.ext hq
        have hc : Fin.cast (by omega : m = m - 1 + 1) ⟨0, hm⟩ = 0 := Fin.ext rfl
        simp only [Function.comp_apply, hc, Fin.cons_zero]
      · let p : Fin (m - 1) := ⟨q.1 - 1, by omega⟩
        have hqp : Fin.cast (by omega : m = m - 1 + 1) q = p.succ :=
          Fin.ext (by simp [p]; omega)
        have hpq : Fin.cast (by omega : m - 1 + 1 = m) p.succ = q :=
          Fin.ext (by simp [p]; omega)
        simp only [Function.comp_apply, hqp, Fin.cons_succ, α, hpq]
    rw [← hcons]
    refine hzero (idx ⟨0, hm⟩) h0 α fun s ↦ hrest _ fun heq ↦ by
      have hval := congrArg Fin.val heq; simp at hval

/-- Universal characterization of Chang–Pearson–Zhang irreducibility on `Hypermatrix m (Fin n) ℝ`
(`1 ≤ m`) over nonempty proper `I : Finset (Fin n)`. -/
theorem isIrreducible_fin_forall_iff {m n : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m (Fin n) ℝ) :
    A.IsIrreducible ↔ ∀ I : Finset (Fin n), I.Nonempty → I ≠ Finset.univ →
      ∃ i ∈ I, ∃ α : Fin (m - 1) → Fin n,
        (∀ s, α s ∉ I) ∧ A (Fin.cons i α ∘ Fin.cast (by omega)) ≠ 0 := by
  rw [Hypermatrix.isIrreducible_iff, isReducible_fin_iff hm]
  push Not
  rfl

/-- For `2 ≤ n` and `A ≥ 0`, `(Hypermatrix.ofMatrix A).IsIrreducible ↔ A.IsIrreducible`. -/
theorem isIrreducible_ofMatrix_fin_iff {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    (Hypermatrix.ofMatrix A).IsIrreducible ↔ A.IsIrreducible := by
  have _ : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  exact Hypermatrix.isIrreducible_ofMatrix_iff hA

/-- For `1 ≤ n`, `A : Matrix (Fin n) (Fin n) ℝ` is primitive if and only if `A` is irreducible and
`j`-primitive for some `j : Fin n`. -/
theorem matrix_isPrimitive_fin_iff_isIrreducible_and_exists_isIndexPrimitive {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsPrimitive ↔ A.IsIrreducible ∧ ∃ j : Fin n, A.IsIndexPrimitive j := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Matrix.isPrimitive_iff_isIrreducible_and_exists_isIndexPrimitive A

/-! ### Section 2: Conjecture equivalence predicate and positive cases `m = 2`, `n = 2` -/

/-- Equivalence predicate asserting that every nonnegative `A : Hypermatrix m (Fin n) ℝ` is
primitive if and only if `A` is irreducible and `j`-primitive for some `j : Fin n`. Holds for
`m = 2` (`2 ≤ n`) and `n = 2` (`2 ≤ m`), and fails at `(m, n) = (3, 3)`. -/
def IrreduciblePrimitiveAtEquiv (m n : ℕ) : Prop :=
  ∀ A : Hypermatrix m (Fin n) ℝ, A.IsNonneg →
    (A.IsPrimitive ↔ A.IsIrreducible ∧ ∃ j : Fin n, A.IsIndexPrimitive j)

/-- Definitional expansion of `IrreduciblePrimitiveAtEquiv`. -/
theorem irreduciblePrimitiveAtEquiv_def (m n : ℕ) :
    IrreduciblePrimitiveAtEquiv m n =
      ∀ A : Hypermatrix m (Fin n) ℝ, A.IsNonneg →
        (A.IsPrimitive ↔ A.IsIrreducible ∧ ∃ j : Fin n, A.IsIndexPrimitive j) := by
  rfl

/-- Logical equivalence unfolding `IrreduciblePrimitiveAtEquiv`. -/
@[simp, grind =]
theorem irreduciblePrimitiveAtEquiv_iff (m n : ℕ) :
    IrreduciblePrimitiveAtEquiv m n ↔
      ∀ A : Hypermatrix m (Fin n) ℝ, A.IsNonneg →
        (A.IsPrimitive ↔ A.IsIrreducible ∧ ∃ j : Fin n, A.IsIndexPrimitive j) := by
  rfl

/-- Unconditional forward direction: for `2 ≤ m` and `1 ≤ n`, every primitive
`A : Hypermatrix m (Fin n) ℝ` is irreducible and `j`-primitive for some `j : Fin n`. -/
theorem isIrreducible_and_exists_isIndexPrimitive_of_isPrimitive_fin {m n : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) :
    A.IsIrreducible ∧ ∃ j : Fin n, A.IsIndexPrimitive j :=
  ⟨hA.isIrreducible hm, ⟨0, hn⟩,
    (Hypermatrix.isPrimitive_iff_forall_isIndexPrimitive hm).mp hA ⟨0, hn⟩⟩

/-- Positive case `m = 2`: `IrreduciblePrimitiveAtEquiv 2 n` holds for `2 ≤ n`. -/
theorem irreduciblePrimitiveAtEquiv_two {n : ℕ} (hn : 2 ≤ n) :
    IrreduciblePrimitiveAtEquiv 2 n := by
  intro A hA
  rw [← Hypermatrix.ofMatrix_majorizationMatrix A] at hA ⊢
  have hM : ∀ i j : Fin n, 0 ≤ A.majorizationMatrix i j :=
    (Hypermatrix.isNonneg_ofMatrix_iff A.majorizationMatrix).mp hA
  rw [Hypermatrix.ofMatrix_isPrimitive_iff, isIrreducible_ofMatrix_fin_iff hn hM,
    matrix_isPrimitive_fin_iff_isIrreducible_and_exists_isIndexPrimitive (by omega)]
  exact and_congr_right fun _ ↦
    exists_congr fun j ↦ (Matrix.isIndexPrimitive_ofMatrix_iff A.majorizationMatrix j).symm

private lemma iterate_supportStep_mono {m n : ℕ} (A : Hypermatrix m (Fin n) ℝ)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂) (k : ℕ) :
    (Hypermatrix.supportStep A)^[k] S₁ ⊆ (Hypermatrix.supportStep A)^[k] S₂ := by
  induction k with
  | zero => exact hS
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Hypermatrix.supportStep_mono ih

/-- Positive case `n = 2`: `IrreduciblePrimitiveAtEquiv m 2` holds for all `2 ≤ m`. -/
theorem irreduciblePrimitiveAtEquiv_dim_two {m : ℕ} (hm : 2 ≤ m) :
    IrreduciblePrimitiveAtEquiv m 2 := by
  intro A hA
  refine ⟨fun hprim ↦
    isIrreducible_and_exists_isIndexPrimitive_of_isPrimitive_fin hm (by decide) hprim, ?_⟩
  rintro ⟨hirr, j, hj⟩
  rw [Hypermatrix.isPrimitive_iff_forall_isIndexPrimitive hm]
  intro u
  by_cases huj : u = j
  · exact huj ▸ hj
  · have hI_univ : ({j} : Finset (Fin 2)) ≠ Finset.univ := fun heq ↦
      huj (Finset.mem_singleton.mp (heq ▸ Finset.mem_univ u))
    obtain ⟨i, hi, α, hα, hne0⟩ := (isIrreducible_fin_forall_iff (by omega) A).mp hirr {j}
      (Finset.singleton_nonempty j) hI_univ
    obtain rfl : i = j := Finset.mem_singleton.mp hi
    have hα_const : α = fun _ ↦ u := funext fun s ↦ by
      have hs : (α s).val ≠ i.val := Fin.val_ne_of_ne (Finset.notMem_singleton.mp (hα s))
      have hui : u.val ≠ i.val := Fin.val_ne_of_ne huj
      exact Fin.ext (by omega)
    have hpos : 0 < A (Fin.cons i (fun _ : Fin (m - 1) ↦ u) ∘ Fin.cast (by omega)) := by
      rw [hα_const] at hne0
      exact lt_of_le_of_ne (hA _) (Ne.symm hne0)
    have hi_step : i ∈ Hypermatrix.supportStep A {u} :=
      (Hypermatrix.mem_supportStep_iff_cons (by omega) A {u} i).mpr
        ⟨fun _ ↦ u, fun _ ↦ Finset.mem_singleton_self u, hpos⟩
    set K := A.indexPrimitiveDegree i
    have hK_univ : (Hypermatrix.supportStep A)^[K] {i} = Finset.univ := by
      rw [← Hypermatrix.reachSet_def]
      exact Hypermatrix.reachSet_indexPrimitiveDegree (by omega) hj
    have hsub : Finset.univ ⊆ Hypermatrix.reachSet A (K + 1) u := by
      rw [Hypermatrix.reachSet_def, Function.iterate_succ_apply, ← hK_univ]
      exact iterate_supportStep_mono A (Finset.singleton_subset_iff.mpr hi_step) K
    exact (Hypermatrix.isIndexPrimitive_iff_exists_reachSet_eq_univ (by omega) u).mpr
      ⟨hA, K + 1, Nat.succ_pos K, Finset.Subset.antisymm (Finset.subset_univ _) hsub⟩

/-! ### Section 3: Order-`3` dimension-`3` counterexample -/

/-- Explicit order-`3` dimension-`3` irreducible `0`-primitive non-primitive hypermatrix: entries
equal `1` at `![0,0,0], ![1,0,0], ![2,0,0], ![2,1,1], ![1,2,2], ![0,1,2]` and `0` elsewhere. -/
def irreducibleNotPrimWitness : Hypermatrix 3 (Fin 3) ℝ := fun idx ↦
  if (idx 0, idx 1, idx 2) = (0, 0, 0) ∨ (idx 0, idx 1, idx 2) = (1, 0, 0) ∨
      (idx 0, idx 1, idx 2) = (2, 0, 0) ∨ (idx 0, idx 1, idx 2) = (2, 1, 1) ∨
      (idx 0, idx 1, idx 2) = (1, 2, 2) ∨ (idx 0, idx 1, idx 2) = (0, 1, 2) then 1 else 0

/-- Definitional expansion of `irreducibleNotPrimWitness`. -/
theorem irreducibleNotPrimWitness_def :
    irreducibleNotPrimWitness = fun idx ↦
      if (idx 0, idx 1, idx 2) = (0, 0, 0) ∨ (idx 0, idx 1, idx 2) = (1, 0, 0) ∨
          (idx 0, idx 1, idx 2) = (2, 0, 0) ∨ (idx 0, idx 1, idx 2) = (2, 1, 1) ∨
          (idx 0, idx 1, idx 2) = (1, 2, 2) ∨ (idx 0, idx 1, idx 2) = (0, 1, 2)
      then 1 else 0 := by
  rfl

/-- Pointwise evaluation formula for `irreducibleNotPrimWitness`. -/
@[simp, grind =]
theorem irreducibleNotPrimWitness_apply (idx : Fin 3 → Fin 3) :
    irreducibleNotPrimWitness idx =
      if (idx 0, idx 1, idx 2) = (0, 0, 0) ∨ (idx 0, idx 1, idx 2) = (1, 0, 0) ∨
          (idx 0, idx 1, idx 2) = (2, 0, 0) ∨ (idx 0, idx 1, idx 2) = (2, 1, 1) ∨
          (idx 0, idx 1, idx 2) = (1, 2, 2) ∨ (idx 0, idx 1, idx 2) = (0, 1, 2)
      then 1 else 0 := by
  rfl

/-- `irreducibleNotPrimWitness` is entrywise nonnegative. -/
theorem isNonneg_irreducibleNotPrimWitness : irreducibleNotPrimWitness.IsNonneg := fun idx ↦ by
  rw [irreducibleNotPrimWitness_apply]
  split_ifs <;> norm_num

/-- `irreducibleNotPrimWitness` is Chang–Pearson–Zhang irreducible. -/
theorem isIrreducible_irreducibleNotPrimWitness : irreducibleNotPrimWitness.IsIrreducible := by
  rw [isIrreducible_fin_forall_iff (by decide : 1 ≤ 3)]
  intro I hI_ne hI_univ
  by_cases h1 : (1 : Fin 3) ∈ I
  · by_cases h2 : (2 : Fin 3) ∈ I
    · have h0 : (0 : Fin 3) ∉ I := fun h0 ↦ hI_univ <| Finset.eq_univ_iff_forall.mpr fun x ↦ by
        fin_cases x <;> assumption
      exact ⟨1, h1, ![0, 0], fun s ↦ by fin_cases s <;> simpa using h0,
        by simp [irreducibleNotPrimWitness_apply]⟩
    · exact ⟨1, h1, ![2, 2], fun s ↦ by fin_cases s <;> simpa using h2,
        by simp [irreducibleNotPrimWitness_apply]⟩
  · by_cases h2 : (2 : Fin 3) ∈ I
    · exact ⟨2, h2, ![1, 1], fun s ↦ by fin_cases s <;> simpa using h1,
        by simp [irreducibleNotPrimWitness_apply]⟩
    · have h0 : (0 : Fin 3) ∈ I := by
        obtain ⟨x, hx⟩ := hI_ne
        fin_cases x <;> simp_all
      exact ⟨0, h0, ![1, 2], fun s ↦ by fin_cases s <;> [simpa using h1; simpa using h2],
        by simp [irreducibleNotPrimWitness_apply]⟩

/-- `irreducibleNotPrimWitness` is `0`-primitive. -/
theorem isIndexPrimitive_irreducibleNotPrimWitness :
    irreducibleNotPrimWitness.IsIndexPrimitive 0 := by
  refine (Hypermatrix.isIndexPrimitive_iff_exists_reachSet_eq_univ (by decide : 1 ≤ 3) 0).mpr
    ⟨isNonneg_irreducibleNotPrimWitness, 1, Nat.one_pos,
      Finset.eq_univ_iff_forall.mpr fun u ↦ ?_⟩
  rw [Hypermatrix.mem_reachSet_one_iff (by decide : 1 ≤ 3),
    Hypermatrix.majorizationMatrix_apply, irreducibleNotPrimWitness_apply]
  fin_cases u <;> simp [Hypermatrix.majorizationIdx_apply]

/-- `irreducibleNotPrimWitness` is not primitive (`reachSet` at `1` alternates `{2}`, `{1}`). -/
theorem not_isPrimitive_irreducibleNotPrimWitness :
    ¬ irreducibleNotPrimWitness.IsPrimitive := by
  have hstep1 : Hypermatrix.supportStep irreducibleNotPrimWitness {1} = {2} := by
    ext u
    rw [Hypermatrix.mem_supportStep_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨idx, h0, hrest, hpos⟩
      have h0' : idx 0 = u := h0 (by decide)
      have h1 : idx 1 = 1 := Finset.mem_singleton.mp (hrest 1 (by decide))
      have h2 : idx 2 = 1 := Finset.mem_singleton.mp (hrest 2 (by decide))
      rw [irreducibleNotPrimWitness_apply, h0', h1, h2] at hpos
      fin_cases u <;> simp_all
    · rintro rfl
      refine ⟨![2, 1, 1], fun _ ↦ rfl, fun p hp ↦ ?_, by simp [irreducibleNotPrimWitness_apply]⟩
      fin_cases p <;> simp_all
  have hstep2 : Hypermatrix.supportStep irreducibleNotPrimWitness {2} = {1} := by
    ext u
    rw [Hypermatrix.mem_supportStep_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨idx, h0, hrest, hpos⟩
      have h0' : idx 0 = u := h0 (by decide)
      have h1 : idx 1 = 2 := Finset.mem_singleton.mp (hrest 1 (by decide))
      have h2 : idx 2 = 2 := Finset.mem_singleton.mp (hrest 2 (by decide))
      rw [irreducibleNotPrimWitness_apply, h0', h1, h2] at hpos
      fin_cases u <;> simp_all
    · rintro rfl
      refine ⟨![1, 2, 2], fun _ ↦ rfl, fun p hp ↦ ?_, by simp [irreducibleNotPrimWitness_apply]⟩
      fin_cases p <;> simp_all
  have halt : ∀ k : ℕ, (Hypermatrix.supportStep irreducibleNotPrimWitness)^[k] {1} = {1} ∨
      (Hypermatrix.supportStep irreducibleNotPrimWitness)^[k] {1} = {2} := fun k ↦ by
    induction k with
    | zero => exact Or.inl rfl
    | succ _ ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h]
      exacts [Or.inr hstep1, Or.inl hstep2]
  intro hprim
  have h1 : irreducibleNotPrimWitness.IsIndexPrimitive 1 :=
    (Hypermatrix.isPrimitive_iff_forall_isIndexPrimitive (by decide : 2 ≤ 3)).mp hprim 1
  obtain ⟨-, k, -, hk_univ⟩ :=
    (Hypermatrix.isIndexPrimitive_iff_exists_reachSet_eq_univ (by decide : 1 ≤ 3) 1).mp h1
  rw [Hypermatrix.reachSet_def] at hk_univ
  rcases halt k with h | h <;>
    exact absurd (hk_univ ▸ Finset.mem_univ (0 : Fin 3)) (by rw [h]; decide)

/-- Failure of `IrreduciblePrimitiveAtEquiv` at `(m, n) = (3, 3)`:
`¬ IrreduciblePrimitiveAtEquiv 3 3`. -/
theorem not_irreduciblePrimitiveAtEquiv_three_three :
    ¬ IrreduciblePrimitiveAtEquiv 3 3 := fun h ↦
  not_isPrimitive_irreducibleNotPrimWitness <|
    (h irreducibleNotPrimWitness isNonneg_irreducibleNotPrimWitness).mpr
      ⟨isIrreducible_irreducibleNotPrimWitness, 0, isIndexPrimitive_irreducibleNotPrimWitness⟩

end Papers.arxiv_1408_3457
