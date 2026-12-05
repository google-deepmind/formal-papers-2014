module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Felipe Gonçalves Fonseca, "Graded
   polynomial identities and central polynomials of matrices over an infinite integral domain",
   arXiv:1403.4201, https://arxiv.org/abs/1403.4201, DOI:
   https://doi.org/10.1007/s12215-014-0174-6. Original paper copyright (c) 2014 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1403_4201.SilvaReduction
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Section 8 (Part 1): Complete Sequences, Cyclic Polynomials, and $V_1$ (`arXiv:1403.4201v1`)

This module formalizes the first part of Section 8 (`main.tex:948-1065, 1096-1127`) of Luís Felipe
Gonçalves Fonseca, *Graded polynomial identities and central polynomials of matrices over an
infinite integral domain* (`arXiv:1403.4201v1`):

1. **Cyclic subgroup bijection and canonical $\mathbb{Z}_n$-grading helpers**:
   `cyclicShiftFinEquivCyclicPermSubgroup` (`Fin n ≃ cyclicPermSubgroup n` for `[NeZero n]`) and
   matrix product evaluation formulas for `zmodCanonicalGrading`.
2. **Definition 8.1 (`IsCompleteSeq`, `main.tex:960-969`)**: complete sequences
   $\gamma : \mathrm{Fin}\; n \to \mathbb{Z}_n$, equivalence with bijective partial sums, and
   cyclic shift invariance (`isCompleteSeq_comp_cyclicShiftFin`).
3. **Lemma 8.2 (`\label{felipe14.4}`, `main.tex:974-982`)**: characterization of complete
   sequences via closed cycles of matrix units `Matrix.single (i t) (j t) 1` in
   `zmodCanonicalGrading` (`isCompleteSeq_iff_exists_single`).
4. **Lemma 8.3 (`\label{felipe14.5}`, `main.tex:987-996`)**: the cyclic complete polynomial
   `cyclicCompletePoly`, centrality (`cyclicCompletePoly_mem_gradedCentralSpace`), and
   non-identity (`cyclicCompletePoly_not_mem_gradedTIdeal`).
5. **Lemma 8.4 (`\label{felipe14.6}`, `main.tex:998-1044`)**: factoring a neutral word whose
   `tupleIndexSeq` hits every index of `Fin n` into non-empty subwords whose degrees form a
   complete sequence (`exists_completeSeq_split_of_range_eq_univ`).
6. **Lemma 8.5 (`\label{felipe16.9}`, `main.tex:1048-1056`)**: distinct translates of a proper
   nonempty subset of `ZMod p` (`finset_image_add_ne_of_ne`).
7. **Lemma 8.6 (`\label{felipe15.49}`, `main.tex:1060-1064`)**: centrality of $z_1^2$ and
   $z_1^2 z_2^2$ for $z_1, z_2 \in K\langle X \rangle_1$ in $M_2(K)$
   (`sq_mem_gradedCentralSpace_zmodTwo`, `sq_mul_sq_mem_gradedCentralSpace_zmodTwo`).
8. **Lemma 8.8 (`\label{felipe15.5}`, `main.tex:1096-1119`) and Definition 8.9
   (`\label{felipe16}`, `main.tex:1121-1126`)**:
   literal-statement counterexample `felipe15_5_literal_false`, non-vacuity
   `standingHypotheses_zp_inhabited`, repaired theorem `prod_pow_prime_mem_gradedCentralSpace`,
   `zpCentralMonomialGenSet`, `zpSpaceV1`, and `zpSpaceV1_le_gradedCentralSpace`.
-/

public section

namespace Papers.arxiv_1403_4201

open FreeAlgebra GradedAlgebra

/-! ### 1. Helpers for `zmodCanonicalGrading` and `Fin n ≃ cyclicPermSubgroup n` -/

section ZModAndCyclicHelpers

/-- Canonical representative in `Fin n` of an element of `ZMod n` when `[NeZero n]`. -/
def zmodFin {n : ℕ} [NeZero n] (z : ZMod n) : Fin n :=
  ⟨z.val, ZMod.val_lt z⟩

/-- Definitional expansion of `zmodFin`. -/
theorem zmodFin_def {n : ℕ} [NeZero n] (z : ZMod n) :
    zmodFin z = ⟨z.val, ZMod.val_lt z⟩ := by rfl

/-- Casting the underlying natural number of `zmodFin z` back to `ZMod n` recovers `z`. -/
@[simp]
theorem zmodFin_coe {n : ℕ} [NeZero n] (z : ZMod n) :
    ((zmodFin z).1 : ZMod n) = z :=
  ZMod.natCast_zmod_val z

/-- Applying `zmodFin` to `(i.1 : ZMod n)` recovers `i : Fin n`. -/
@[simp]
theorem zmodFin_natCast_coe {n : ℕ} [NeZero n] (i : Fin n) :
    zmodFin (i.1 : ZMod n) = i := by
  ext
  simp [zmodFin_def, ZMod.val_natCast, Nat.mod_eq_of_lt i.2]

/-- Injectivity of `zmodFin` on `ZMod n`. -/
theorem zmodFin_injective {n : ℕ} [NeZero n] :
    Function.Injective (zmodFin (n := n)) := by
  intro a b h
  simpa using congr_arg (fun i : Fin n ↦ (i.1 : ZMod n)) h

/-- Two elements `i, j : Fin n` are equal if and only if `(i.1 : ZMod n) = (j.1 : ZMod n)`. -/
theorem fin_eq_iff_natCast_zmod_eq {n : ℕ} [NeZero n] (i j : Fin n) :
    i = j ↔ (i.1 : ZMod n) = (j.1 : ZMod n) :=
  ⟨fun h ↦ by subst h; rfl, fun h ↦ by simpa using congr_arg (zmodFin (n := n)) h⟩

/-- For `zmodCanonicalTuple n` (`[NeZero n]`), every index `k` lies in `singleIndexSet _ h`. -/
@[simp]
theorem singleIndexSet_zmodCanonicalTuple (n : ℕ) [NeZero n] (h : Multiplicative (ZMod n)) :
    singleIndexSet (zmodCanonicalTuple n) h = Set.univ := by
  ext k
  simp only [Set.mem_univ, iff_true, mem_singleIndexSet_iff]
  refine ⟨zmodFin ((k.1 : ZMod n) + Multiplicative.toAdd h), ?_⟩
  apply Multiplicative.toAdd.injective
  rw [zmodCanonicalTuple_def, zmodCanonicalTuple_def, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd,
    zmodFin_coe]

/-- Next-index formula for `zmodCanonicalTuple n`: `s_g^k` represents `k + g` in `ZMod n`. -/
theorem singleNextIndex_zmodCanonicalTuple_coe {n : ℕ} [NeZero n] (g : ZMod n) (k : Fin n) :
    ((singleNextIndex (zmodCanonicalTuple n) (Multiplicative.ofAdd g) k).1 : ZMod n) =
      (k.1 : ZMod n) + g := by
  have hk : k ∈ singleIndexSet (zmodCanonicalTuple n) (Multiplicative.ofAdd g) := by simp
  have h := congr_arg Multiplicative.toAdd (gbar_singleNextIndex hk)
  simpa [zmodCanonicalTuple_def] using h

/-- For `zmodCanonicalTuple n` (`[NeZero n]`), `tupleIndexSet _ l = Set.univ` for every list. -/
@[simp]
theorem tupleIndexSet_zmodCanonicalTuple (n : ℕ) [NeZero n]
    (l : List (Multiplicative (ZMod n))) :
    tupleIndexSet (zmodCanonicalTuple n) l = Set.univ := by
  ext k
  simp only [Set.mem_univ, iff_true, mem_tupleIndexSet_iff]
  intro i _
  refine ⟨zmodFin ((k.1 : ZMod n) + Multiplicative.toAdd (l.take i).prod), ?_⟩
  apply Multiplicative.toAdd.injective
  rw [zmodCanonicalTuple_def, zmodCanonicalTuple_def, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd,
    zmodFin_coe]

/-- Sequence formula for `tupleIndexSeq` under `zmodCanonicalTuple n`: at step `i`, the index
represents `k + ∑_{r < i} l[r]` in `ZMod n`. -/
theorem tupleIndexSeq_zmodCanonicalTuple_coe {n : ℕ} [NeZero n]
    (l : List (Multiplicative (ZMod n))) (k : Fin n) (i : ℕ) :
    ((tupleIndexSeq (zmodCanonicalTuple n) l k i).1 : ZMod n) =
      (k.1 : ZMod n) + Multiplicative.toAdd (l.take i).prod := by
  rw [tupleIndexSeq_def]
  have h := singleNextIndex_zmodCanonicalTuple_coe (n := n)
    (Multiplicative.toAdd (l.take i).prod) k
  rwa [ofAdd_toAdd] at h

/-- Entrywise formula for a product of homogeneous matrices in `zmodCanonicalGrading K K n`. -/
theorem zmodCanonicalGrading_list_prod_apply {K : Type*} [CommRing K] {n : ℕ} [NeZero n]
    (l : List (Matrix (Fin n) (Fin n) K × ZMod n))
    (hl : ∀ p ∈ l, p.1 ∈ zmodCanonicalGrading K K n
      (Additive.ofMul (Multiplicative.ofAdd p.2)))
    (a b : Fin n) :
    ((l.map Prod.fst).prod) a b =
      if (b.1 : ZMod n) = (a.1 : ZMod n) + (l.map Prod.snd).sum then
        ∏ r : Fin l.length,
          (l.get r).1
            (zmodFin ((a.1 : ZMod n) + ((l.take r.1).map Prod.snd).sum))
            (zmodFin ((a.1 : ZMod n) + ((l.take (r.1 + 1)).map Prod.snd).sum))
      else 0 := by
  induction l generalizing a b with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, add_zero, Matrix.one_apply,
      List.length_nil, Finset.univ_eq_empty, Finset.prod_empty]
    by_cases hab : a = b
    · have hzb : (b.1 : ZMod n) = (a.1 : ZMod n) := by subst hab; rfl
      rw [ite_eq_left hab, ite_eq_left hzb]
    · have hzb : (b.1 : ZMod n) ≠ (a.1 : ZMod n) := fun h ↦
        hab ((fin_eq_iff_natCast_zmod_eq a b).mpr h.symm)
      rw [ite_eq_right hab, ite_eq_right hzb]
  | cons p l ih =>
    have hp : p.1 ∈ zmodCanonicalGrading K K n (Additive.ofMul (Multiplicative.ofAdd p.2)) :=
      hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, q.1 ∈ zmodCanonicalGrading K K n
        (Additive.ofMul (Multiplicative.ofAdd q.2)) :=
      fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    let c : Fin n := zmodFin ((a.1 : ZMod n) + p.2)
    have hc : (c.1 : ZMod n) = (a.1 : ZMod n) + p.2 := zmodFin_coe _
    rw [Finset.sum_eq_single c]
    · rw [ih hl' c b]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hcond : ((b.1 : ZMod n) = (c.1 : ZMod n) + (l.map Prod.snd).sum) ↔
          ((b.1 : ZMod n) = (a.1 : ZMod n) + (p.2 + (l.map Prod.snd).sum)) := by
        rw [hc, add_assoc]
      by_cases hcb : (b.1 : ZMod n) = (c.1 : ZMod n) + (l.map Prod.snd).sum
      · have hab : (b.1 : ZMod n) = (a.1 : ZMod n) + (p.2 + (l.map Prod.snd).sum) :=
          hcond.mp hcb
        rw [ite_eq_left hcb, ite_eq_left hab, Fin.prod_univ_succ]
        congr 1
        · simp [c]
        · refine Finset.prod_congr rfl fun r _ ↦ ?_
          simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ,
            List.take_succ_cons, List.map_cons, List.sum_cons]
          rw [hc, add_assoc, add_assoc]
      · have hab : ¬((b.1 : ZMod n) = (a.1 : ZMod n) + (p.2 + (l.map Prod.snd).sum)) :=
          fun h ↦ hcb (hcond.mpr h)
        rw [ite_eq_right hcb, mul_zero, ite_eq_right hab]
    · intro j _ hjc
      have hjne : (j.1 : ZMod n) ≠ (a.1 : ZMod n) + p.2 := fun heq ↦
        hjc (by rw [fin_eq_iff_natCast_zmod_eq, heq, hc])
      have hp0 : p.1 a j = 0 := by
        rw [mem_elementaryGrading_iff] at hp
        apply hp a j
        intro hdeg
        apply hjne
        have h1 := congr_arg Multiplicative.toAdd hdeg
        simp only [zmodCanonicalTuple_def, toAdd_mul, toAdd_inv, toAdd_ofAdd, toMul_ofMul] at h1
        rw [← h1]
        ring
      rw [hp0, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- Cyclic shift permutations depend only on `t % n`. -/
theorem cyclicShiftFin_mod (t n : ℕ) :
    cyclicShiftFin (n := n) (t % n) = cyclicShiftFin t := by
  ext i; simp [Nat.add_mod_mod]

/-- On `Fin n`, `cyclicShiftFin` is injective on representatives in `Fin n`. -/
theorem cyclicShiftFin_injOn {n : ℕ} {s t : Fin n}
    (h : cyclicShiftFin (n := n) s.1 = cyclicShiftFin (n := n) t.1) : s = t := by
  have h0 := congr_arg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨0, s.pos⟩) h
  ext
  simpa [cyclicShiftFin_apply_coe, Nat.mod_eq_of_lt s.2, Nat.mod_eq_of_lt t.2] using
    congr_arg Fin.val h0

/-- The $n$-th power of the standard $n$-cycle generator is `1`. -/
theorem cyclicGeneratorPerm_pow_self (n : ℕ) :
    (cyclicGeneratorPerm n) ^ n = 1 := by
  rw [cyclicGeneratorPerm_pow, ← cyclicShiftFin_mod, Nat.mod_self, cyclicShiftFin_zero]

/-- An element of `Equiv.Perm (Fin n)` lies in `cyclicPermSubgroup n` iff it equals
`cyclicShiftFin t.1` for some `t : Fin n` (`[NeZero n]`). -/
theorem mem_cyclicPermSubgroup_iff {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)} :
    σ ∈ cyclicPermSubgroup n ↔ ∃ t : Fin n, cyclicShiftFin t.1 = σ := by
  constructor
  · intro hσ
    rw [cyclicPermSubgroup_def, Subgroup.mem_zpowers_iff] at hσ
    rcases hσ with ⟨k, rfl⟩
    have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
    have hmod_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn)
    have hmod_lt : (k % (n : ℤ)).toNat < n := by
      have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k hn
      omega
    refine ⟨⟨(k % (n : ℤ)).toNat, hmod_lt⟩, ?_⟩
    rw [← cyclicGeneratorPerm_pow]
    have hk : k = ((k % (n : ℤ)).toNat : ℤ) + (n : ℤ) * (k / (n : ℤ)) := by
      rw [Int.toNat_of_nonneg hmod_nonneg]
      exact (Int.emod_add_mul_ediv k n).symm
    conv_rhs => rw [hk, zpow_add, zpow_mul, zpow_natCast, zpow_natCast,
      cyclicGeneratorPerm_pow_self, one_zpow, mul_one]
  · rintro ⟨t, rfl⟩
    exact cyclicShiftFin_mem_cyclicPermSubgroup t.1

/-- Explicit equivalence `Fin n ≃ cyclicPermSubgroup n` (`t ↦ cyclicShiftFin t.1`) when
`[NeZero n]`. -/
def cyclicShiftFinEquivCyclicPermSubgroup (n : ℕ) [NeZero n] :
    Fin n ≃ cyclicPermSubgroup n where
  toFun t := ⟨cyclicShiftFin t.1, cyclicShiftFin_mem_cyclicPermSubgroup t.1⟩
  invFun σ := σ.1 0
  left_inv t := by ext; simp [Nat.mod_eq_of_lt t.2]
  right_inv σ := by
    rcases (mem_cyclicPermSubgroup_iff.mp σ.2) with ⟨t, ht⟩
    apply Subtype.ext
    have ht0 : σ.1 0 = t := by
      rw [← ht]; ext; simp [Nat.mod_eq_of_lt t.2]
    dsimp only
    rw [ht0, ht]

/-- Forward action of `cyclicShiftFinEquivCyclicPermSubgroup`. -/
@[simp]
theorem cyclicShiftFinEquivCyclicPermSubgroup_apply {n : ℕ} [NeZero n] (t : Fin n) :
    (cyclicShiftFinEquivCyclicPermSubgroup n t : Equiv.Perm (Fin n)) = cyclicShiftFin t.1 := by
  rfl

/-- Inverse action of `cyclicShiftFinEquivCyclicPermSubgroup`. -/
@[simp]
theorem cyclicShiftFinEquivCyclicPermSubgroup_symm_apply {n : ℕ} [NeZero n]
    (σ : cyclicPermSubgroup n) :
    (cyclicShiftFinEquivCyclicPermSubgroup n).symm σ = σ.1 0 := by rfl

private lemma sum_Iio_lt_eq_sum_fin {M : Type*} [AddCommMonoid M] {n r : ℕ} (hr : r ≤ n)
    (f : Fin n → M) (hr_lt : r < n) :
    ∑ i ∈ Finset.Iio (⟨r, hr_lt⟩ : Fin n), f i =
      ∑ j : Fin r, f ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ := by
  let e : Fin r ≃ {i : Fin n // i ∈ Finset.Iio (⟨r, hr_lt⟩ : Fin n)} :=
    { toFun := fun j ↦ ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩, Finset.mem_Iio.mpr j.2⟩
      invFun := fun i ↦ ⟨i.1.1, Fin.lt_def.mp (Finset.mem_Iio.mp i.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort (Finset.Iio (⟨r, hr_lt⟩ : Fin n))]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

private lemma sum_Iic_le_eq_sum_fin {M : Type*} [AddCommMonoid M] {n : ℕ} (j : Fin n)
    (f : Fin n → M) :
    ∑ i ∈ Finset.Iic j, f i =
      ∑ t : Fin (j.1 + 1), f ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.succ_le_of_lt j.2)⟩ := by
  let e : Fin (j.1 + 1) ≃ {i : Fin n // i ∈ Finset.Iic j} :=
    { toFun := fun t ↦ ⟨⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.succ_le_of_lt j.2)⟩,
        Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp t.2))⟩
      invFun := fun i ↦ ⟨i.1.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp i.2))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort (Finset.Iic j)]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

private lemma finset_Iio_succ {n k : ℕ} (hk : k + 1 < n) :
    Finset.Iio (⟨k + 1, hk⟩ : Fin n) =
      insert ⟨k, Nat.lt_of_succ_lt hk⟩ (Finset.Iio ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  ext r
  simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def]
  exact ⟨fun hr ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr).elim Or.inr fun h ↦ Or.inl (Fin.ext h),
    fun h ↦ h.elim (fun h ↦ h ▸ Nat.lt_succ_self k) fun h ↦ Nat.lt_trans h (Nat.lt_succ_self k)⟩

private lemma finset_Iic_last {n : ℕ} (k : Fin n) (hk : k.1 + 1 = n) :
    Finset.Iic k = Finset.univ := by
  ext r; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega

end ZModAndCyclicHelpers

/-! ### 2. Definition 8.1: Complete sequences (`main.tex:960-969`) -/

section CompleteSeq

/-- Definition 8.1 (`main.tex:960-969`): A sequence $\gamma : \mathrm{Fin}\; n \to \mathbb{Z}_n$
is a **complete sequence** if $\sum_{i} \gamma_i = 0$ and the partial sums
$\{\gamma_0, \gamma_0 + \gamma_1, \dots, \gamma_0 + \dots + \gamma_{n-1}\}$ cover all of
$\mathbb{Z}_n$. -/
def IsCompleteSeq {n : ℕ} (γ : Fin n → ZMod n) : Prop :=
  (∑ i : Fin n, γ i = 0) ∧
    Set.range (fun k : Fin n ↦ ∑ i ∈ Finset.Iic k, γ i) = Set.univ

/-- Definitional expansion of `IsCompleteSeq`. -/
theorem isCompleteSeq_def {n : ℕ} (γ : Fin n → ZMod n) :
    IsCompleteSeq γ =
      ((∑ i : Fin n, γ i = 0) ∧
        Set.range (fun k : Fin n ↦ ∑ i ∈ Finset.Iic k, γ i) = Set.univ) := by rfl

/-- Characterization of `IsCompleteSeq` via surjectivity of partial sums. -/
theorem isCompleteSeq_iff_surjective {n : ℕ} {γ : Fin n → ZMod n} :
    IsCompleteSeq γ ↔
      (∑ i : Fin n, γ i = 0) ∧
        Function.Surjective (fun k : Fin n ↦ ∑ i ∈ Finset.Iic k, γ i) := by
  rw [isCompleteSeq_def, Set.range_eq_univ]

/-- For `[NeZero n]`, `IsCompleteSeq γ` holds iff the total sum is `0` and the partial sums map
bijectively from `Fin n` to `ZMod n`. -/
theorem isCompleteSeq_iff_bijective {n : ℕ} [NeZero n] {γ : Fin n → ZMod n} :
    IsCompleteSeq γ ↔
      (∑ i : Fin n, γ i = 0) ∧
        Function.Bijective (fun k : Fin n ↦ ∑ i ∈ Finset.Iic k, γ i) := by
  rw [isCompleteSeq_iff_surjective]
  refine and_congr_right fun _ ↦ ?_
  have hcard : Fintype.card (Fin n) = Fintype.card (ZMod n) := by simp [ZMod.card]
  rw [Fintype.bijective_iff_surjective_and_card, and_iff_left hcard]

/-- Total sum of a complete sequence is zero. -/
theorem IsCompleteSeq.sum_eq_zero {n : ℕ} {γ : Fin n → ZMod n} (hγ : IsCompleteSeq γ) :
    ∑ i : Fin n, γ i = 0 := hγ.1

/-- Partial sums of a complete sequence are surjective onto `ZMod n`. -/
theorem IsCompleteSeq.surjective {n : ℕ} {γ : Fin n → ZMod n} (hγ : IsCompleteSeq γ) :
    Function.Surjective (fun k : Fin n ↦ ∑ i ∈ Finset.Iic k, γ i) :=
  (isCompleteSeq_iff_surjective.mp hγ).2

/-- Partial sums of a complete sequence are bijective when `[NeZero n]`. -/
theorem IsCompleteSeq.bijective {n : ℕ} [NeZero n] {γ : Fin n → ZMod n} (hγ : IsCompleteSeq γ) :
    Function.Bijective (fun k : Fin n ↦ ∑ i ∈ Finset.Iic k, γ i) :=
  (isCompleteSeq_iff_bijective.mp hγ).2

/-- Strict prefix sum $P(r) = \sum_{s < r} \gamma_s$ of a sequence $\gamma$. -/
def completePrefixSum {n : ℕ} (γ : Fin n → ZMod n) (r : Fin n) : ZMod n :=
  ∑ s ∈ Finset.Iio r, γ s

/-- Definitional expansion of `completePrefixSum`. -/
theorem completePrefixSum_def {n : ℕ} (γ : Fin n → ZMod n) (r : Fin n) :
    completePrefixSum γ r = ∑ s ∈ Finset.Iio r, γ s := by rfl

/-- At `r = 0`, `completePrefixSum γ 0 = 0`. -/
@[simp]
theorem completePrefixSum_zero {n : ℕ} [NeZero n] (γ : Fin n → ZMod n) :
    completePrefixSum γ 0 = 0 := by
  rw [completePrefixSum_def]
  exact Finset.sum_eq_zero fun s hs ↦ absurd (Finset.mem_Iio.mp hs) (Fin.not_lt_zero s)

/-- Relation between `completePrefixSum` and `Finset.Iic` partial sums: shifting `k` forward by
`cyclicShiftFin 1` takes `completePrefixSum` to `Finset.Iic` when `∑ i, γ i = 0`. -/
theorem completePrefixSum_cyclicShiftFin_one {n : ℕ} [NeZero n] {γ : Fin n → ZMod n}
    (hsum : ∑ i : Fin n, γ i = 0) (k : Fin n) :
    completePrefixSum γ (cyclicShiftFin 1 k) = ∑ i ∈ Finset.Iic k, γ i := by
  by_cases hk : k.1 + 1 < n
  · have hstep : cyclicShiftFin 1 k = ⟨k.1 + 1, hk⟩ := by ext; simp [Nat.mod_eq_of_lt hk]
    rw [completePrefixSum_def, hstep]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]
    omega
  · have hshift0 : cyclicShiftFin 1 k = 0 := by ext; simp [show k.1 + 1 = n by omega]
    rw [hshift0, completePrefixSum_zero, finset_Iic_last k (by omega), hsum]

/-- Difference formula `completePrefixSum γ (cyclicShiftFin 1 r) - completePrefixSum γ r = γ r`
when `∑ i, γ i = 0`. -/
theorem completePrefixSum_cyclicShiftFin_one_sub {n : ℕ} [NeZero n] {γ : Fin n → ZMod n}
    (hsum : ∑ i : Fin n, γ i = 0) (r : Fin n) :
    completePrefixSum γ (cyclicShiftFin 1 r) - completePrefixSum γ r = γ r := by
  rw [completePrefixSum_cyclicShiftFin_one hsum r, completePrefixSum_def]
  have hsplit : Finset.Iic r = insert r (Finset.Iio r) := by
    ext i; simp [Finset.mem_Iic, le_iff_eq_or_lt]
  rw [hsplit, Finset.sum_insert Finset.notMem_Iio_self, add_sub_cancel_right]

/-- Prefix sums of a cyclic shift `γ ∘ cyclicShiftFin t.1` satisfy
`∑ i ∈ Finset.Iio r, γ (cyclicShiftFin t.1 i) = P (cyclicShiftFin t.1 r) - P t` when total
sum is zero. -/
theorem sum_Iio_comp_cyclicShiftFin {n : ℕ} [NeZero n] {γ : Fin n → ZMod n}
    (hsum : ∑ i : Fin n, γ i = 0) (t r : Fin n) :
    (∑ i ∈ Finset.Iio r, γ (cyclicShiftFin t.1 i)) =
      completePrefixSum γ (cyclicShiftFin t.1 r) - completePrefixSum γ t := by
  have haux : ∀ (k : ℕ) (hk : k < n),
      (∑ i ∈ Finset.Iio (⟨k, hk⟩ : Fin n), γ (cyclicShiftFin t.1 i)) =
        completePrefixSum γ (cyclicShiftFin t.1 ⟨k, hk⟩) - completePrefixSum γ t := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : cyclicShiftFin t.1 (0 : Fin n) = t := by ext; simp [Nat.mod_eq_of_lt t.2]
      rw [show (⟨0, hk⟩ : Fin n) = 0 from rfl, h0, sub_self]
      exact Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hstep : cyclicShiftFin t.1 ⟨k + 1, hk⟩ =
          cyclicShiftFin 1 (cyclicShiftFin t.1 ⟨k, hk'⟩) := by
        ext; simp only [cyclicShiftFin_apply_coe]; rw [Nat.mod_add_mod]; congr 1; omega
      rw [finset_Iio_succ hk, Finset.sum_insert Finset.notMem_Iio_self, ih hk', hstep,
        ← completePrefixSum_cyclicShiftFin_one_sub hsum (cyclicShiftFin t.1 ⟨k, hk'⟩)]
      ring
  exact haux r.1 r.2

/-- For a complete sequence $\gamma$ with `[NeZero n]`, `completePrefixSum γ` is bijective. -/
theorem IsCompleteSeq.completePrefixSum_bijective {n : ℕ} [NeZero n] {γ : Fin n → ZMod n}
    (hγ : IsCompleteSeq γ) :
    Function.Bijective (completePrefixSum γ) := by
  have heq : completePrefixSum γ ∘ (cyclicShiftFin (n := n) 1) =
      fun k : Fin n ↦ ∑ i ∈ Finset.Iic k, γ i := by
    ext k; exact completePrefixSum_cyclicShiftFin_one hγ.sum_eq_zero k
  have hcomp : Function.Bijective (completePrefixSum γ ∘ (cyclicShiftFin (n := n) 1)) := by
    rw [heq]; exact hγ.bijective
  exact (Function.Bijective.of_comp_iff (completePrefixSum γ)
    (Equiv.bijective (cyclicShiftFin (n := n) 1))).mp hcomp

private lemma isCompleteSeq_step {n : ℕ} {γ : Fin n → ZMod n} (hγ : IsCompleteSeq γ) :
    IsCompleteSeq (γ ∘ cyclicShiftFin 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have h0 : (0 : ZMod 0) ∈ Set.range (fun k : Fin 0 ↦ ∑ i ∈ Finset.Iic k, γ i) := by
      rw [hγ.2]; trivial
    exact h0.elim fun k _ ↦ k.elim0
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have hsum1 : ∑ i : Fin n, (γ ∘ cyclicShiftFin 1) i = 0 :=
      (Equiv.sum_comp (cyclicShiftFin (n := n) 1) γ).trans hγ.sum_eq_zero
    rw [isCompleteSeq_iff_surjective]
    refine ⟨hsum1, ?_⟩
    let t₀ : Fin n := ⟨1 % n, Nat.mod_lt 1 hn⟩
    have ht₀ : cyclicShiftFin (n := n) t₀.1 = cyclicShiftFin 1 := cyclicShiftFin_mod 1 n
    let ψ : Fin n → ZMod n := fun k ↦
      completePrefixSum γ (cyclicShiftFin 1 (cyclicShiftFin 1 k)) - completePrefixSum γ t₀
    have hψ_eq : (fun k : Fin n ↦ ∑ i ∈ Finset.Iic k, (γ ∘ cyclicShiftFin 1) i) = ψ := by
      ext k
      rw [← completePrefixSum_cyclicShiftFin_one hsum1 k, completePrefixSum_def]
      have hs := sum_Iio_comp_cyclicShiftFin hγ.sum_eq_zero t₀ (cyclicShiftFin 1 k)
      simpa [ht₀, ψ] using hs
    have hψ_surj : Function.Surjective ψ :=
      ((Equiv.subRight (completePrefixSum γ t₀)).surjective).comp
        (hγ.completePrefixSum_bijective.surjective.comp
          ((Equiv.surjective _).comp (Equiv.surjective _)))
    rwa [hψ_eq]

/-- Cyclic shift invariance of complete sequences: if $\gamma$ is a complete sequence, then
$\gamma \circ \mathrm{cyclicShiftFin}\; t$ is also a complete sequence. -/
theorem isCompleteSeq_comp_cyclicShiftFin {n : ℕ} {γ : Fin n → ZMod n}
    (hγ : IsCompleteSeq γ) (t : ℕ) :
    IsCompleteSeq (γ ∘ cyclicShiftFin t) := by
  induction t generalizing γ with
  | zero => simpa [cyclicShiftFin_zero] using hγ
  | succ t ih =>
    have hcomp : γ ∘ cyclicShiftFin (t + 1) = (γ ∘ cyclicShiftFin 1) ∘ cyclicShiftFin t := by
      ext i
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, cyclicShiftFin_add,
        Equiv.Perm.mul_apply]
    rw [hcomp]
    exact ih (isCompleteSeq_step hγ)

/-- Complete sequences are invariant under cyclic shifts `cyclicShiftFin t`. -/
theorem isCompleteSeq_comp_cyclicShiftFin_iff {n : ℕ} {γ : Fin n → ZMod n} (t : ℕ) :
    IsCompleteSeq (γ ∘ cyclicShiftFin t) ↔ IsCompleteSeq γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isCompleteSeq_comp_cyclicShiftFin h t⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcomp : γ = (γ ∘ cyclicShiftFin t) := by ext i; exact i.elim0
    rwa [hcomp]
  · have hinv : (γ ∘ cyclicShiftFin t) ∘ cyclicShiftFin (n - t % n) = γ := by
      ext i
      rw [Function.comp_apply, Function.comp_apply, ← Equiv.Perm.mul_apply,
        ← cyclicShiftFin_add, Nat.add_comm, ← cyclicShiftFin_mod, ← Nat.mod_add_mod,
        Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt t hn)), Nat.mod_self, cyclicShiftFin_zero]
      rfl
    rw [← hinv]
    exact isCompleteSeq_comp_cyclicShiftFin h (n - t % n)

end CompleteSeq

/-! ### 3. Lemma 8.2: Matrix-unit characterization of complete sequences -/

section Lemma82

/-- **Lemma 8.2 (`\label{felipe14.4}`, `main.tex:974-982`)**:
For `[NeZero n]` and `[Nontrivial K]`, a sequence $(\gamma_0, \dots, \gamma_{n-1})$ of elements
of $\mathbb{Z}_n$ is a complete sequence if and only if there exist indices
$i, j : \mathrm{Fin}\; n \to \mathrm{Fin}\; n$ such that each matrix unit $e_{i_t, j_t}$ lies in
$M_n(K)_{\gamma_t}$, $i_{t+1} = j_t$ for all $t + 1 < n$, $i$ is surjective onto $\widehat{n}$,
and $i_0 = j_{n-1}$. -/
theorem isCompleteSeq_iff_exists_single {K : Type*} [CommRing K] [Nontrivial K]
    {n : ℕ} [NeZero n] (γ : Fin n → ZMod n) :
    IsCompleteSeq γ ↔
      ∃ i j : Fin n → Fin n,
        (∀ t : Fin n, Matrix.single (i t) (j t) (1 : K) ∈
          zmodCanonicalGrading K K n (Additive.ofMul (Multiplicative.ofAdd (γ t)))) ∧
        (∀ (t : Fin n) (ht : t.1 + 1 < n), i ⟨t.1 + 1, ht⟩ = j t) ∧
        Function.Surjective i ∧
        i 0 = j ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  constructor
  · intro hγ
    refine ⟨fun t ↦ zmodFin (completePrefixSum γ t),
      fun t ↦ zmodFin (completePrefixSum γ t + γ t), ?_, ?_, ?_, ?_⟩
    · intro t
      have hdeg : (zmodCanonicalTuple n (zmodFin (completePrefixSum γ t)))⁻¹ *
          zmodCanonicalTuple n (zmodFin (completePrefixSum γ t + γ t)) =
          Multiplicative.ofAdd (γ t) := by
        apply Multiplicative.toAdd.injective
        simp [zmodCanonicalTuple_def]
      rw [← hdeg]
      exact single_mem_elementaryGrading (zmodCanonicalTuple n) _ _ (1 : K)
    · intro t ht
      have hstep : cyclicShiftFin 1 t = ⟨t.1 + 1, ht⟩ := by ext; simp [Nat.mod_eq_of_lt ht]
      have hsum_step : completePrefixSum γ ⟨t.1 + 1, ht⟩ = completePrefixSum γ t + γ t := by
        rw [← hstep, ← completePrefixSum_cyclicShiftFin_one_sub hγ.sum_eq_zero t]
        ring
      dsimp only
      rw [hsum_step]
    · intro b
      obtain ⟨t, ht⟩ := hγ.completePrefixSum_bijective.surjective (b.1 : ZMod n)
      exact ⟨t, by dsimp only; rw [ht, zmodFin_natCast_coe]⟩
    · have hlast : completePrefixSum γ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ +
          γ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 0 := by
        have hstep : cyclicShiftFin 1 ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 0 := by
          ext; simp [Nat.sub_add_cancel (NeZero.pos n)]
        have hdiff := completePrefixSum_cyclicShiftFin_one_sub hγ.sum_eq_zero
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
        rw [hstep, completePrefixSum_zero, zero_sub] at hdiff
        rw [← hdiff]
        ring
      dsimp only
      rw [hlast, completePrefixSum_zero]
  · rintro ⟨i, j, hmem, hchain, hsurj, hclose⟩
    have hstep : ∀ t : Fin n, ((j t).1 : ZMod n) = ((i t).1 : ZMod n) + γ t := by
      intro t
      have hm := (single_mem_elementaryGrading_iff (zmodCanonicalTuple n) (i t) (j t)
        (Additive.ofMul (Multiplicative.ofAdd (γ t))) (1 : K)).mp (hmem t)
      by_contra hne
      apply one_ne_zero (α := K) (hm fun heq ↦ hne ?_)
      have h1 := congr_arg Multiplicative.toAdd heq
      simp only [zmodCanonicalTuple_def, toAdd_mul, toAdd_inv, toAdd_ofAdd, toMul_ofMul] at h1
      rw [← h1]
      ring
    have hprefix : ∀ (k : ℕ) (hk : k < n),
        ((i ⟨k, hk⟩).1 : ZMod n) = ((i 0).1 : ZMod n) + completePrefixSum γ ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [show (⟨0, hk⟩ : Fin n) = 0 from rfl, completePrefixSum_zero, add_zero]
      | succ k ih =>
        intro hk
        have hk' : k < n := Nat.lt_of_succ_lt hk
        rw [hchain ⟨k, hk'⟩ hk, hstep ⟨k, hk'⟩, ih hk', completePrefixSum_def,
          completePrefixSum_def, finset_Iio_succ hk, Finset.sum_insert Finset.notMem_Iio_self]
        ring
    have hsum : ∑ r : Fin n, γ r = 0 := by
      let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      have h1 : ((i 0).1 : ZMod n) =
          ((i 0).1 : ZMod n) + (γ last + completePrefixSum γ last) := by
        calc ((i 0).1 : ZMod n)
          _ = ((j last).1 : ZMod n) := by rw [hclose]
          _ = ((i last).1 : ZMod n) + γ last := hstep last
          _ = ((i 0).1 : ZMod n) + completePrefixSum γ last + γ last := by
              rw [hprefix (n - 1) last.2]
          _ = ((i 0).1 : ZMod n) + (γ last + completePrefixSum γ last) := by ring
      have hsplit : Finset.Iic last = insert last (Finset.Iio last) := by
        ext r; simp [Finset.mem_Iic, le_iff_eq_or_lt]
      rw [← finset_Iic_last last (Nat.sub_add_cancel (NeZero.pos n)), hsplit,
        Finset.sum_insert Finset.notMem_Iio_self]
      change γ last + completePrefixSum γ last = 0
      exact (add_left_cancel (a := ((i 0).1 : ZMod n)) (by rw [add_zero]; exact h1)).symm
    rw [isCompleteSeq_iff_surjective]
    refine ⟨hsum, fun z ↦ ?_⟩
    obtain ⟨t, ht⟩ := hsurj (zmodFin (z + (i 0).1))
    have ht' : completePrefixSum γ t = z := by
      have hp := hprefix t.1 t.2
      rw [show (⟨t.1, t.2⟩ : Fin n) = t from rfl, ht, zmodFin_coe] at hp
      exact (add_left_cancel (by rw [← hp, add_comm] :
        ((i 0).1 : ZMod n) + z = ((i 0).1 : ZMod n) + completePrefixSum γ t)).symm
    let k := (cyclicShiftFin (n := n) 1).symm t
    refine ⟨k, ?_⟩
    dsimp only
    rw [← completePrefixSum_cyclicShiftFin_one hsum k, Equiv.apply_symm_apply, ht']

end Lemma82

/-! ### 4. Lemma 8.3: The cyclic complete polynomial -/

section CyclicCompletePoly

/-- **Lemma 8.3 (`\label{felipe14.5}`, `main.tex:987-996`)**: The $\mathbb{Z}_n$-graded
multilinear polynomial $\sum_{\sigma \in H_n} x_{\sigma(1)}\cdots x_{\sigma(n)}$ associated with
variables `x : Fin n → X` and degree tuple `γ : Fin n → ZMod n`. -/
noncomputable def cyclicCompletePoly (K : Type*) {X : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → X) (γ : Fin n → ZMod n) : FreeAlgebra K (X × Multiplicative (ZMod n)) :=
  (@Finset.univ (cyclicPermSubgroup n) (Fintype.ofFinite _)).sum fun σ ↦
    ((List.finRange n).map fun i ↦
      FreeAlgebra.ι K (x (σ.1 i), Multiplicative.ofAdd (γ (σ.1 i)))).prod

private lemma cyclicCompletePoly_eq_sum_subtype {K X : Type*} [CommRing K] {n : ℕ}
    [Fintype (cyclicPermSubgroup n)] (x : Fin n → X) (γ : Fin n → ZMod n) :
    cyclicCompletePoly K x γ =
      ∑ σ : cyclicPermSubgroup n,
        ((List.finRange n).map fun i ↦
          FreeAlgebra.ι K (x (σ.1 i), Multiplicative.ofAdd (γ (σ.1 i)))).prod := by
  dsimp only [cyclicCompletePoly]
  exact Finset.sum_congr (by ext σ; simp) fun _ _ ↦ rfl

/-- Expansion of `cyclicCompletePoly` as a cyclic-shift sum over `t : Fin n` when `[NeZero n]`.
-/
theorem cyclicCompletePoly_eq_sum_fin {K X : Type*} [CommRing K] {n : ℕ} [NeZero n]
    (x : Fin n → X) (γ : Fin n → ZMod n) :
    cyclicCompletePoly K x γ =
      ∑ t : Fin n,
        ((List.finRange n).map fun i ↦
          FreeAlgebra.ι K (x (cyclicShiftFin t.1 i),
            Multiplicative.ofAdd (γ (cyclicShiftFin t.1 i)))).prod := by
  classical
  rw [cyclicCompletePoly_eq_sum_subtype]
  exact (Fintype.sum_equiv (cyclicShiftFinEquivCyclicPermSubgroup n) _ _ fun _ ↦ rfl).symm

/-- When `∑ i : Fin n, γ i = 0`, `cyclicCompletePoly K x γ` is homogeneous of degree `0` in
`FreeAlgebra.gradedGrading K X (Multiplicative (ZMod n))`. -/
theorem cyclicCompletePoly_mem_gradedGrading {K X : Type*} [CommRing K] {n : ℕ}
    {x : Fin n → X} {γ : Fin n → ZMod n} (hsum : ∑ i : Fin n, γ i = 0) :
    cyclicCompletePoly K x γ ∈
      FreeAlgebra.gradedGrading K X (Multiplicative (ZMod n)) 0 := by
  classical
  rw [cyclicCompletePoly_eq_sum_subtype]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  have hmem := FreeAlgebra.list_prod_map_ι_mem_gradedGrading (R := K) (X := X)
    (G := Multiplicative (ZMod n))
    ((List.finRange n).map fun i ↦ (x (σ.1 i), Multiplicative.ofAdd (γ (σ.1 i))))
  have hdeg :
      Additive.ofMul (FreeMonoid.gradedWordDeg (Multiplicative (ZMod n))
        (FreeMonoid.ofList ((List.finRange n).map fun i ↦
          (x (σ.1 i), Multiplicative.ofAdd (γ (σ.1 i)))))) = 0 := by
    rw [FreeMonoid.gradedWordDeg_ofList, List.map_map]
    change Additive.ofMul (((List.finRange n).map fun i ↦
      Multiplicative.ofAdd (γ (σ.1 i))).prod) = 0
    rw [← Fin.prod_univ_def, ← ofAdd_sum, Equiv.sum_comp σ.1 γ, hsum]
    rfl
  rw [List.map_map] at hmem
  rwa [hdeg] at hmem

/-- When `[NeZero n]`, `cyclicCompletePoly K x γ` has zero constant term. -/
theorem evalZeroAlgHom_cyclicCompletePoly {K X : Type*} [CommRing K] {n : ℕ} [NeZero n]
    (x : Fin n → X) (γ : Fin n → ZMod n) :
    evalZeroAlgHom K (cyclicCompletePoly K x γ) = 0 := by
  rw [cyclicCompletePoly_eq_sum_fin, map_sum, Finset.sum_eq_zero]
  intro t _
  let w : FreeMonoid (X × Multiplicative (ZMod n)) :=
    FreeMonoid.ofList ((List.finRange n).map fun i ↦
      (x (cyclicShiftFin t.1 i), Multiplicative.ofAdd (γ (cyclicShiftFin t.1 i))))
  have hw1 : w ≠ 1 := fun hw ↦ by
    have hlen := congr_arg (fun u : FreeMonoid (X × Multiplicative (ZMod n)) ↦ u.toList.length) hw
    simp [w, NeZero.ne n] at hlen
  have hpoly : ((List.finRange n).map fun i ↦
      FreeAlgebra.ι K (x (cyclicShiftFin t.1 i),
        Multiplicative.ofAdd (γ (cyclicShiftFin t.1 i)))).prod = wordToPoly K w := by
    rw [wordToPoly_def, FreeMonoid.toList_ofList, List.map_map]
    rfl
  rw [hpoly]
  exact evalZeroAlgHom_wordToPoly_of_ne_one hw1

/-- Entrywise evaluation of `cyclicCompletePoly K x γ` under any graded valuation
`v : X × Multiplicative (ZMod n) → Matrix (Fin n) (Fin n) K` when `[NeZero n]` and
`IsCompleteSeq γ`. -/
theorem lift_cyclicCompletePoly_apply {K X : Type*} [CommRing K] {n : ℕ} [NeZero n]
    {x : Fin n → X} {γ : Fin n → ZMod n} (hγ : IsCompleteSeq γ)
    {v : X × Multiplicative (ZMod n) → Matrix (Fin n) (Fin n) K}
    (hv : IsGradedValuation (zmodCanonicalGrading K K n) v) (a b : Fin n) :
    FreeAlgebra.lift K v (cyclicCompletePoly K x γ) a b =
      if a = b then
        ∑ c : ZMod n, ∏ u : Fin n,
          v (x u, Multiplicative.ofAdd (γ u))
            (zmodFin (c + completePrefixSum γ u))
            (zmodFin (c + completePrefixSum γ u + γ u))
      else 0 := by
  rw [cyclicCompletePoly_eq_sum_fin, map_sum, Matrix.sum_apply]
  have hterm : ∀ t : Fin n,
      (FreeAlgebra.lift K v ((List.finRange n).map fun i ↦
        FreeAlgebra.ι K (x (cyclicShiftFin t.1 i),
          Multiplicative.ofAdd (γ (cyclicShiftFin t.1 i)))).prod) a b =
        if a = b then
          ∏ u : Fin n,
            v (x u, Multiplicative.ofAdd (γ u))
              (zmodFin (((a.1 : ZMod n) - completePrefixSum γ t) + completePrefixSum γ u))
              (zmodFin (((a.1 : ZMod n) - completePrefixSum γ t) + completePrefixSum γ u + γ u))
        else 0 := by
    intro t
    let σ := cyclicShiftFin (n := n) t.1
    let l : List (Matrix (Fin n) (Fin n) K × ZMod n) :=
      (List.finRange n).map fun i ↦ (v (x (σ i), Multiplicative.ofAdd (γ (σ i))), γ (σ i))
    have hl : ∀ p ∈ l, p.1 ∈ zmodCanonicalGrading K K n
        (Additive.ofMul (Multiplicative.ofAdd p.2)) := by
      rintro p hp
      simp only [l, List.mem_map, List.mem_finRange, true_and] at hp
      rcases hp with ⟨i, rfl⟩
      exact hv (x (σ i)) (Multiplicative.ofAdd (γ (σ i)))
    have hmap : FreeAlgebra.lift K v ((List.finRange n).map fun i ↦
        FreeAlgebra.ι K (x (σ i), Multiplicative.ofAdd (γ (σ i)))).prod =
        (l.map Prod.fst).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      congr 2; ext i; simp
    rw [hmap, zmodCanonicalGrading_list_prod_apply l hl a b]
    have hsum_l : (l.map Prod.snd).sum = 0 := by
      rw [List.map_map]
      change ((List.finRange n).map fun i ↦ γ (σ i)).sum = 0
      rw [← Fin.sum_univ_def]
      exact (Equiv.sum_comp σ γ).trans hγ.sum_eq_zero
    rw [hsum_l, add_zero]
    by_cases hab : a = b
    · have hzab : (b.1 : ZMod n) = (a.1 : ZMod n) := by subst hab; rfl
      rw [ite_eq_left hzab, ite_eq_left hab]
      have hlen : l.length = n := by simp [l]
      have hprod_len : (∏ r : Fin l.length,
          (l.get r).1
            (zmodFin ((a.1 : ZMod n) + ((l.take r.1).map Prod.snd).sum))
            (zmodFin ((a.1 : ZMod n) + ((l.take (r.1 + 1)).map Prod.snd).sum))) =
          ∏ r : Fin n,
            v (x (σ r), Multiplicative.ofAdd (γ (σ r)))
              (zmodFin (((a.1 : ZMod n) - completePrefixSum γ t) +
                completePrefixSum γ (σ r)))
              (zmodFin (((a.1 : ZMod n) - completePrefixSum γ t) +
                completePrefixSum γ (σ r) + γ (σ r))) := by
        refine Fintype.prod_equiv (finCongr hlen) _ _ fun r ↦ ?_
        have hr_lt : r.1 < n := Nat.lt_of_lt_of_eq r.2 hlen
        have htake1 : ((l.take r.1).map Prod.snd).sum =
            completePrefixSum γ (σ ((finCongr hlen) r)) - completePrefixSum γ t := by
          have hslice : (l.take r.1).map Prod.snd =
              ((List.finRange n).take r.1).map (fun i ↦ γ (σ i)) := by
            simp [l, List.map_take]; rfl
          rw [hslice, ← sum_Iio_comp_cyclicShiftFin hγ.sum_eq_zero t ((finCongr hlen) r),
            show (finCongr hlen) r = ⟨r.1, hr_lt⟩ from rfl,
            sum_Iio_lt_eq_sum_fin (Nat.le_of_lt hr_lt)]
          have hfin_range : (List.finRange n).take r.1 =
              List.ofFn fun j : Fin r.1 ↦ ⟨j.1, Nat.lt_trans j.2 hr_lt⟩ := by
            apply List.ext_getElem <;> simp [Nat.le_of_lt hr_lt]
          rw [hfin_range, List.map_ofFn, List.ofFn_eq_map, ← Fin.sum_univ_def]
          rfl
        have htake2 : ((l.take (r.1 + 1)).map Prod.snd).sum =
            completePrefixSum γ (σ ((finCongr hlen) r)) - completePrefixSum γ t +
              γ (σ ((finCongr hlen) r)) := by
          rw [List.take_add_one, List.map_append, List.sum_append, htake1]
          simp [l, hr_lt]
          rfl
        have hlget : (l.get r).1 = v (x (σ ((finCongr hlen) r)),
            Multiplicative.ofAdd (γ (σ ((finCongr hlen) r)))) := by
          simp [l]; rfl
        rw [hlget, htake1, htake2]
        exact congr_arg₂ (v _) (congr_arg zmodFin (by ring)) (congr_arg zmodFin (by ring))
      rw [hprod_len]
      exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    · have hzab : (b.1 : ZMod n) ≠ (a.1 : ZMod n) := fun h ↦
        hab ((fin_eq_iff_natCast_zmod_eq a b).mpr h.symm)
      rw [ite_eq_right hzab, ite_eq_right hab]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
  by_cases hab : a = b
  · rw [ite_eq_left hab]
    simp only [ite_eq_left hab]
    let φ : Fin n → ZMod n := fun t ↦ (a.1 : ZMod n) - completePrefixSum γ t
    have hφ_bij : Function.Bijective φ :=
      (Equiv.subLeft (a.1 : ZMod n)).bijective.comp hγ.completePrefixSum_bijective
    exact Fintype.sum_equiv (Equiv.ofBijective φ hφ_bij) _ _ fun _ ↦ rfl
  · rw [ite_eq_right hab, Finset.sum_eq_zero]
    intro t _
    rw [ite_eq_right hab]

/-- **Lemma 8.3 (`\label{felipe14.5}`, `main.tex:987-996`) — Centrality**:
When `[NeZero n]` and `IsCompleteSeq γ`, `cyclicCompletePoly K x γ` is a $\mathbb{Z}_n$-graded
central polynomial of $M_n(K)$. -/
theorem cyclicCompletePoly_mem_gradedCentralSpace {K X : Type*} [CommRing K] {n : ℕ} [NeZero n]
    (x : Fin n → X) {γ : Fin n → ZMod n} (hγ : IsCompleteSeq γ) :
    cyclicCompletePoly K x γ ∈
      gradedCentralSpace K X (zmodCanonicalGrading K K n) := by
  rw [mem_gradedCentralSpace_iff, satisfiesGradedCentralPoly_iff]
  refine ⟨evalZeroAlgHom_cyclicCompletePoly x γ, fun v hv ↦ ?_⟩
  rw [mem_center_matrix_iff_isScalarDiagMatrix, isScalarDiagMatrix_def]
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · rw [lift_cyclicCompletePoly_apply hγ hv i j, ite_eq_right hij]
  · rw [lift_cyclicCompletePoly_apply hγ hv i i, lift_cyclicCompletePoly_apply hγ hv j j,
      ite_eq_left rfl, ite_eq_left rfl]

/-- **Lemma 8.3 (`\label{felipe14.5}`, `main.tex:987-996`) — Non-identity**:
When `[Nontrivial K]`, `[NeZero n]`, `IsCompleteSeq γ`, and the graded variables
`i ↦ (x i, Multiplicative.ofAdd (γ i))` are pairwise distinct, `cyclicCompletePoly K x γ` is
not a $\mathbb{Z}_n$-graded polynomial identity of $M_n(K)$. -/
theorem cyclicCompletePoly_not_mem_gradedTIdeal {K X : Type*} [CommRing K] [Nontrivial K]
    {n : ℕ} [NeZero n] {x : Fin n → X} {γ : Fin n → ZMod n} (hγ : IsCompleteSeq γ)
    (hinj : Function.Injective (fun i : Fin n ↦ (x i, Multiplicative.ofAdd (γ i)))) :
    cyclicCompletePoly K x γ ∉
      gradedTIdeal K X (zmodCanonicalGrading K K n) := by
  rw [mem_gradedTIdeal_iff, satisfiesGradedPoly_iff]
  intro hsat
  let idx : Fin n → X × Multiplicative (ZMod n) := fun u ↦ (x u, Multiplicative.ofAdd (γ u))
  let val : Fin n → Matrix (Fin n) (Fin n) K := fun u ↦
    Matrix.single (zmodFin (completePrefixSum γ u))
      (zmodFin (completePrefixSum γ u + γ u)) (1 : K)
  have hval : ∀ u : Fin n, val u ∈ zmodCanonicalGrading K K n (Additive.ofMul (idx u).2) := by
    intro u
    have hdeg : (zmodCanonicalTuple n (zmodFin (completePrefixSum γ u)))⁻¹ *
        zmodCanonicalTuple n (zmodFin (completePrefixSum γ u + γ u)) = (idx u).2 := by
      apply Multiplicative.toAdd.injective
      simp [zmodCanonicalTuple_def, idx]
    rw [← hdeg]
    exact single_mem_elementaryGrading (zmodCanonicalTuple n) _ _ (1 : K)
  obtain ⟨v, hv, hveq⟩ := GradedAlgebra.exists_isGradedValuation_of_injective hinj val hval
  have h0 := congr_fun (congr_fun (hsat v hv) 0) 0
  rw [lift_cyclicCompletePoly_apply hγ hv 0 0, ite_eq_left rfl, Matrix.zero_apply] at h0
  rw [Finset.sum_eq_single (0 : ZMod n)] at h0
  · have hprod1 : (∏ u : Fin n,
        v (x u, Multiplicative.ofAdd (γ u))
          (zmodFin (0 + completePrefixSum γ u))
          (zmodFin (0 + completePrefixSum γ u + γ u))) = 1 := by
      refine Finset.prod_eq_one fun u _ ↦ ?_
      change v (idx u) (zmodFin (0 + completePrefixSum γ u))
        (zmodFin (0 + completePrefixSum γ u + γ u)) = 1
      rw [hveq u, zero_add]
      simp [val]
    rw [hprod1] at h0
    exact one_ne_zero h0
  · intro c _ hc0
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin n)) ?_
    change v (idx 0) (zmodFin (c + completePrefixSum γ 0))
      (zmodFin (c + completePrefixSum γ 0 + γ 0)) = 0
    rw [hveq 0, completePrefixSum_zero, add_zero]
    have hne : zmodFin (n := n) 0 ≠ zmodFin c := fun heq ↦
      hc0 (zmodFin_injective heq).symm
    simp [val, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

end CyclicCompletePoly

/-! ### 5. Lemma 8.4: Complete-sequence factorization -/

section Lemma84

private lemma flatten_slice_take {α : Type*} (L : List α) (cut : ℕ → ℕ)
    (h0 : cut 0 = 0) (hmono : ∀ {a b : ℕ}, a ≤ b → cut a ≤ cut b) :
    ∀ k : ℕ,
      (List.ofFn fun t : Fin k ↦ (L.take (cut (t.1 + 1))).drop (cut t.1)).flatten =
        L.take (cut k) := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hle : cut k ≤ cut (k + 1) := hmono (Nat.le_succ k)
    have htake : L.take (cut k) = (L.take (cut (k + 1))).take (cut k) := by
      rw [List.take_take, Nat.min_eq_left hle]
    conv_lhs => rw [htake]
    exact List.take_append_drop (cut k) (L.take (cut (k + 1)))

/-- **Lemma 8.4 (`\label{felipe14.6}`, `main.tex:998-1044`)**:
If `[NeZero n]`, $w \neq 1$ has $\mathbb{Z}_n$-degree $0$, and for some $k \in \widehat{n}$ the
sequence `tupleIndexSeq (zmodCanonicalTuple n) (wordDegTuple w) k` attains all values of
$\widehat{n}$, then $w$ factors into $n$ non-empty subwords $w = m_0 m_1 \cdots m_{n-1}$ whose
$\mathbb{Z}_n$-degrees form a complete sequence. -/
theorem exists_completeSeq_split_of_range_eq_univ {X : Type*} {n : ℕ} [NeZero n]
    {w : FreeMonoid (X × Multiplicative (ZMod n))} (hw : w ≠ 1)
    (hwdeg : FreeMonoid.gradedWordDeg (Multiplicative (ZMod n)) w = 1)
    {k : Fin n}
    (hrange : Set.range (fun r : Fin w.toList.length ↦
      tupleIndexSeq (zmodCanonicalTuple n) (wordDegTuple w) k r.1) = Set.univ) :
    ∃ m : Fin n → FreeMonoid (X × Multiplicative (ZMod n)),
      (∀ i, m i ≠ 1) ∧
      w = (List.ofFn m).prod ∧
      IsCompleteSeq (fun i ↦ Multiplicative.toAdd
        (FreeMonoid.gradedWordDeg (Multiplicative (ZMod n)) (m i))) := by
  classical
  let q := w.toList.length
  have hq : 0 < q := by
    by_contra h0
    exact hw (FreeMonoid.ext (List.eq_nil_of_length_eq_zero (by omega)))
  let s : Fin q → Fin n := fun r ↦
    tupleIndexSeq (zmodCanonicalTuple n) (wordDegTuple w) k r.1
  have hs0 : s ⟨0, hq⟩ = k := by
    simp [s, tupleIndexSeq_zero (injective_zmodCanonicalTuple n)]
  have hpick : ∀ b : Fin n, ∃ r : Fin q, s r = b := fun b ↦ by
    have hb : b ∈ Set.range s := by rw [hrange]; trivial
    exact hb
  choose pick hpick_spec using hpick
  let R : Finset (Fin q) := insert ⟨0, hq⟩ ((Finset.univ.erase k).image pick)
  have h0not : (⟨0, hq⟩ : Fin q) ∉ (Finset.univ.erase k).image pick := by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
    intro b hbk hb0
    apply hbk
    rw [← hpick_spec b, hb0, hs0]
  have hinj : Set.InjOn pick (Finset.univ.erase k) := fun b₁ _ b₂ _ hb ↦ by
    rw [← hpick_spec b₁, ← hpick_spec b₂, hb]
  have hRcard : R.card = n := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hn : 0 < n := NeZero.pos n
    omega
  let rSeq : Fin n ↪o Fin q := R.orderEmbOfFin hRcard
  have hrSeq0 : rSeq 0 = ⟨0, hq⟩ := by
    have hmem : (⟨0, hq⟩ : Fin q) ∈ Set.range rSeq := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_self _ _
    rcases hmem with ⟨j, hj⟩
    have hj0 : j = 0 := by
      by_contra hne
      have hlt' : rSeq 0 < rSeq j := rSeq.strictMono
        (Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)))
      rw [hj] at hlt'
      exact Nat.not_lt_zero _ (Fin.lt_def.mp hlt')
    rwa [hj0] at hj
  let cut : ℕ → ℕ := fun t ↦ if ht : t < n then (rSeq ⟨t, ht⟩).1 else q
  have hcut0 : cut 0 = 0 := by simp [cut, NeZero.pos n, hrSeq0]
  have hcut_n : cut n = q := by simp [cut]
  have hcut_lt : ∀ t : ℕ, t < n → cut t < cut (t + 1) := by
    intro t ht
    by_cases ht1 : t + 1 < n
    · simp only [cut, ht, ht1, ↓reduceDIte]
      exact rSeq.strictMono (by simp [Fin.lt_def])
    · simp only [cut, ht, ht1, ↓reduceDIte]
      exact (rSeq ⟨t, ht⟩).2
  have hcut_mono : ∀ {a b : ℕ}, a ≤ b → cut a ≤ cut b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_trans (ih (Nat.le_add_right a d)) ?_
      by_cases had : a + d < n
      · exact Nat.le_of_lt (hcut_lt (a + d) had)
      · have h1 : ¬ a + (d + 1) < n := by omega
        simp only [cut, had, h1, ↓reduceDIte, le_rfl]
  let m : Fin n → FreeMonoid (X × Multiplicative (ZMod n)) := fun t ↦
    FreeMonoid.ofList ((w.toList.take (cut (t.1 + 1))).drop (cut t.1))
  refine ⟨m, ?_, ?_, ?_⟩
  · intro t hm1
    have hlen := congr_arg
      (fun u : FreeMonoid (X × Multiplicative (ZMod n)) ↦ u.toList.length) hm1
    have hcut_le : cut (t.1 + 1) ≤ q := by
      simpa [hcut_n] using hcut_mono (Nat.succ_le_of_lt t.2)
    have hlen' : ((w.toList.take (cut (t.1 + 1))).drop (cut t.1)).length =
        cut (t.1 + 1) - cut t.1 := by
      rw [List.length_drop, List.length_take, Nat.min_eq_left hcut_le]
    have hlt := hcut_lt t.1 t.2
    simp only [m, FreeMonoid.toList_one, List.length_nil] at hlen
    omega
  · apply FreeMonoid.ext
    rw [FreeMonoid.toList_prod, List.map_ofFn]
    have hflat := flatten_slice_take w.toList cut hcut0 hcut_mono n
    rw [hcut_n, List.take_length] at hflat
    exact hflat.symm
  · let γ : Fin n → ZMod n := fun i ↦
      Multiplicative.toAdd (FreeMonoid.gradedWordDeg (Multiplicative (ZMod n)) (m i))
    have hsum_prefix : ∀ j : Fin n,
        ∑ i ∈ Finset.Iic j, γ i = Multiplicative.toAdd
          (FreeMonoid.gradedWordDeg (Multiplicative (ZMod n))
            (FreeMonoid.ofList (w.toList.take (cut (j.1 + 1))))) := by
      intro j
      have hslice_eq := flatten_slice_take w.toList cut hcut0 hcut_mono (j.1 + 1)
      rw [sum_Iic_le_eq_sum_fin j γ, ← hslice_eq, FreeMonoid.gradedWordDeg_ofList,
        List.map_flatten, List.prod_flatten, List.map_ofFn, List.ofFn_eq_map, List.map_map,
        ← Fin.prod_univ_def, toAdd_prod]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [γ, m, FreeMonoid.gradedWordDeg_ofList]
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    have hIic_last : Finset.Iic last = Finset.univ :=
      finset_Iic_last last (Nat.sub_add_cancel (NeZero.pos n))
    have hsum : ∑ i : Fin n, γ i = 0 := by
      rw [← hIic_last, hsum_prefix last]
      have hlast_eq : cut (last.1 + 1) = q := by
        rw [Nat.sub_add_cancel (NeZero.pos n), hcut_n]
      rw [hlast_eq, List.take_length, FreeMonoid.ofList_toList, hwdeg]
      rfl
    rw [isCompleteSeq_iff_surjective]
    refine ⟨hsum, fun z ↦ ?_⟩
    let target : Fin n := zmodFin ((k.1 : ZMod n) + z)
    have htarget_mem : ∃ u : Fin n, s (rSeq u) = target := by
      by_cases htk : target = k
      · exact ⟨0, by rw [hrSeq0, hs0, htk]⟩
      · have hmem : pick target ∈ Set.range rSeq := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem pick (Finset.mem_erase.mpr ⟨htk, Finset.mem_univ _⟩))
        rcases hmem with ⟨u, hu⟩
        exact ⟨u, by rw [hu, hpick_spec target]⟩
    rcases htarget_mem with ⟨u, hu⟩
    have hsu : ((s (rSeq u)).1 : ZMod n) = (k.1 : ZMod n) + z := by rw [hu, zmodFin_coe]
    have hseq_u : ((s (rSeq u)).1 : ZMod n) =
        (k.1 : ZMod n) + Multiplicative.toAdd
          (FreeMonoid.gradedWordDeg (Multiplicative (ZMod n))
            (FreeMonoid.ofList (w.toList.take (rSeq u).1))) := by
      simp only [s, tupleIndexSeq_zmodCanonicalTuple_coe, wordDegTuple_def, ← List.map_take]
      rw [← FreeMonoid.gradedWordDeg_ofList]
    by_cases hu0 : u = 0
    · subst hu0
      rw [hrSeq0] at hseq_u hsu
      have hz0 : z = 0 := by
        have h0' : (k.1 : ZMod n) + 0 = (k.1 : ZMod n) + z := by
          simpa using hseq_u.symm.trans hsu
        exact (add_left_cancel h0').symm
      refine ⟨last, ?_⟩
      dsimp only
      rw [hIic_last, hsum, hz0]
    · have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu0)
      let j : Fin n := ⟨u.1 - 1, by omega⟩
      have hcut_u : cut (j.1 + 1) = (rSeq u).1 := by
        have hjn : j.1 + 1 < n := by dsimp [j]; omega
        simp only [cut, hjn, ↓reduceDIte]
        exact congr_arg Fin.val (congr_arg rSeq (Fin.ext (Nat.sub_add_cancel hu_pos)))
      refine ⟨j, ?_⟩
      dsimp only
      rw [hsum_prefix j, hcut_u]
      exact add_left_cancel (hseq_u.symm.trans hsu)

end Lemma84

/-! ### 6. Lemma 8.5: Distinct translates in `ZMod p` -/

section Lemma85

/-- **Lemma 8.5 (`\label{felipe16.9}`, `main.tex:1048-1056`)**:
For prime $p$ (`[Fact p.Prime]`), if $A \subseteq \mathbb{Z}_p$ is nonempty and $A \neq
\mathbb{Z}_p$, then $A + i \neq A + j$ for any distinct $i \neq j \in \mathbb{Z}_p$. -/
theorem finset_image_add_ne_of_ne {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA_ne : A.Nonempty) (hA_ne_univ : A ≠ Finset.univ) {i j : ZMod p} (hij : i ≠ j) :
    A.image (· + i) ≠ A.image (· + j) := by
  intro heq
  let d : ZMod p := j - i
  have hd : d ≠ 0 := sub_ne_zero.mpr hij.symm
  have hshift : A.image (· + d) = A := by
    have h1 := congr_arg (fun S : Finset (ZMod p) ↦ S.image (· - i)) heq
    simp only [Finset.image_image, Function.comp_def, add_sub_cancel_right] at h1
    have hid : A.image (fun x : ZMod p ↦ x) = A := by simp
    rw [hid] at h1
    have hcomp : (fun x : ZMod p ↦ x + j - i) = (fun x ↦ x + d) := by
      ext x; simp only [d]; ring
    rw [hcomp] at h1
    exact h1.symm
  have hmul : ∀ (m : ℕ) {a : ZMod p}, a ∈ A → a + (m : ZMod p) * d ∈ A := by
    intro m
    induction m with
    | zero => intro a ha; simpa using ha
    | succ m ih =>
      intro a ha
      have h1 : a + ((m + 1 : ℕ) : ZMod p) * d = (a + (m : ZMod p) * d) + d := by
        push_cast; ring
      rw [h1, ← hshift]
      exact Finset.mem_image_of_mem (· + d) (ih ha)
  rcases hA_ne with ⟨a₀, ha₀⟩
  apply hA_ne_univ
  rw [Finset.eq_univ_iff_forall]
  intro x
  let m : ℕ := ((x - a₀) * d⁻¹).val
  have hm : a₀ + (m : ZMod p) * d = x := by
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one, add_sub_cancel]
  rw [← hm]
  exact hmul m ha₀

end Lemma85

/-! ### 7. Lemma 8.6: $\mathbb{Z}_2$-graded central monomials -/

section Lemma86

/-- **Lemma 8.6 (`\label{felipe15.49}`, `main.tex:1060-1064`) — First polynomial**:
For any $z \in K\langle X \rangle_1$ in the $\mathbb{Z}_2$-grading, $z^2 \in
C_{\mathbb{Z}_2}(M_2(K))$. -/
theorem sq_mem_gradedCentralSpace_zmodTwo {K X : Type*} [CommRing K]
    {z : FreeAlgebra K (X × Multiplicative (ZMod 2))}
    (hz : z ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))) :
    z ^ 2 ∈ gradedCentralSpace K X (zmodCanonicalGrading K K 2) := by
  rw [mem_gradedCentralSpace_iff, satisfiesGradedCentralPoly_iff]
  have h0 : evalZeroAlgHom K (z ^ 2) = 0 := by
    have hne : (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) :
        Additive (Multiplicative (ZMod 2))) ≠ 0 := fun h ↦ by
      have h1 := congr_arg (fun a ↦ Multiplicative.toAdd (Additive.toMul a)) h
      simp at h1
    rw [map_pow, evalZeroAlgHom_eq_zero_of_mem_gradedGrading_ne_zero hne hz, zero_pow two_ne_zero]
  refine ⟨h0, fun v hv ↦ ?_⟩
  rw [mem_center_matrix_iff_isScalarDiagMatrix, map_pow, isScalarDiagMatrix_def]
  have hA : FreeAlgebra.lift K v z ∈ zmodCanonicalGrading K K 2
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))) :=
    GradedAlgebra.lift_mem_of_mem_gradedGrading hv hz
  rw [mem_elementaryGrading_iff] at hA
  have hA00 : FreeAlgebra.lift K v z 0 0 = 0 := hA 0 0 fun h ↦ by
    have h1 := congr_arg Multiplicative.toAdd h; simp [zmodCanonicalTuple_def] at h1
  have hA11 : FreeAlgebra.lift K v z 1 1 = 0 := hA 1 1 fun h ↦ by
    have h1 := congr_arg Multiplicative.toAdd h; simp [zmodCanonicalTuple_def] at h1
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hA00, hA11]
    · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hA00, hA11]
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hA00, hA11, mul_comm]

/-- **Lemma 8.6 (`\label{felipe15.49}`, `main.tex:1060-1064`) — Second polynomial**:
For any $z_1, z_2 \in K\langle X \rangle_1$ in the $\mathbb{Z}_2$-grading, $z_1^2 z_2^2 \in
C_{\mathbb{Z}_2}(M_2(K))$. -/
theorem sq_mul_sq_mem_gradedCentralSpace_zmodTwo {K X : Type*} [CommRing K]
    {z₁ z₂ : FreeAlgebra K (X × Multiplicative (ZMod 2))}
    (hz₁ : z₁ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))))
    (hz₂ : z₂ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)))) :
    z₁ ^ 2 * z₂ ^ 2 ∈ gradedCentralSpace K X (zmodCanonicalGrading K K 2) := by
  rw [mem_gradedCentralSpace_iff]
  exact (mem_gradedCentralSpace_iff.mp (sq_mem_gradedCentralSpace_zmodTwo hz₁)).mul
    (mem_gradedCentralSpace_iff.mp (sq_mem_gradedCentralSpace_zmodTwo hz₂))

end Lemma86

/-! ### 8. Lemma 8.8 and Definition 8.9 -/

section Lemma88AndDefinition89

/-- **Counterexample to literal Lemma 8.8 (`main.tex:1096-1101`)**:
Over arbitrary `{K X : Type*} [CommRing K] [IsDomain K] [Infinite X]` (in particular over every
infinite integral domain, witnessed at `(ℤ, ℕ, 3)` by `standingHypotheses_zp_inhabited`), the
literal statement of Lemma 8.8 is false because it omits the hypothesis $\alpha(x_i) \neq 0$
(implicitly assumed at `main.tex:1115` when asserting $\langle \alpha(x_1) \rangle = \mathbb{Z}_p$).
Witnessed by $p = 3$, $l = 1$, and $x_0 = (y_0, 1)$ evaluated at `Matrix.single 0 0 1`. -/
theorem felipe15_5_literal_false {K X : Type*} [CommRing K] [IsDomain K] [Infinite X] :
    ∃ (p l : ℕ), Fact p.Prime ∧ 2 < p ∧ 1 ≤ l ∧ l ≤ p - 1 ∧
      ∃ x : Fin l → X × Multiplicative (ZMod p),
        (∀ i j, i ≠ j → x i ≠ x j) ∧
        (∀ i j, i ≠ j → (x i).2 ≠ (x j).2) ∧
        ((List.finRange l).map fun i ↦ FreeAlgebra.ι K (x i) ^ p).prod ∉
          gradedCentralSpace K X (zmodCanonicalGrading K K p) := by
  obtain ⟨x₀⟩ := Infinite.nonempty (α := X)
  refine ⟨3, 1, ⟨Nat.prime_three⟩, by norm_num, le_rfl, by norm_num, fun _ ↦ (x₀, 1),
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
  intro hmem
  rw [mem_gradedCentralSpace_iff, satisfiesGradedCentralPoly_iff] at hmem
  let v : X × Multiplicative (ZMod 3) → Matrix (Fin 3) (Fin 3) K :=
    fun p ↦ if p.2 = 1 then Matrix.single 0 0 (1 : K) else 0
  have hv : IsGradedValuation (zmodCanonicalGrading K K 3) v := by
    intro y g
    dsimp [v]
    split_ifs with hg
    · subst hg
      have hdeg : (zmodCanonicalTuple 3 0)⁻¹ * zmodCanonicalTuple 3 0 = 1 := by simp
      rw [← hdeg]
      exact single_mem_elementaryGrading (zmodCanonicalTuple 3) 0 0 (1 : K)
    · exact Submodule.zero_mem _
  have hcent := hmem.2 v hv
  rw [mem_center_matrix_iff_isScalarDiagMatrix, isScalarDiagMatrix_def] at hcent
  have hpow : FreeAlgebra.lift K v
      (((List.finRange 1).map fun _ : Fin 1 ↦
        FreeAlgebra.ι K (x₀, (1 : Multiplicative (ZMod 3))) ^ 3).prod) =
      Matrix.single 0 0 (1 : K) := by
    have hfr : (List.finRange 1) = [0] := rfl
    rw [hfr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_pow,
      FreeAlgebra.lift_ι_apply]
    simp only [v, ↓reduceIte]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hpow] at hcent
  have h01 := hcent.2 0 1
  simp at h01

/-- Non-vacuity witness showing that `(ℤ, ℕ, 3)` satisfies all standing hypotheses of Section 8
(`CommRing K`, `IsDomain K`, `Infinite K`, `Infinite X`, `Fact p.Prime`, and `2 < p`). -/
theorem standingHypotheses_zp_inhabited :
    Nonempty (CommRing ℤ) ∧ IsDomain ℤ ∧ Infinite ℤ ∧ Infinite ℕ ∧ Fact (Nat.Prime 3) ∧ 2 < 3 :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance, inferInstance, ⟨Nat.prime_three⟩, by norm_num⟩

/-- Single-variable case of repaired Lemma 8.8: for any prime `p` (`[Fact p.Prime]`) and any
variable `(x, g)` of non-neutral degree `g ≠ 1`, `FreeAlgebra.ι K (x, g) ^ p` is a
$\mathbb{Z}_p$-graded central polynomial of $M_p(K)$. -/
theorem ι_pow_prime_mem_gradedCentralSpace {K X : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    (x : X) {g : Multiplicative (ZMod p)} (hg : g ≠ 1) :
    FreeAlgebra.ι K (x, g) ^ p ∈ gradedCentralSpace K X (zmodCanonicalGrading K K p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  rw [mem_gradedCentralSpace_iff, satisfiesGradedCentralPoly_iff]
  refine ⟨by rw [map_pow, evalZeroAlgHom_ι, zero_pow (NeZero.ne p)], fun v hv ↦ ?_⟩
  rw [mem_center_matrix_iff_isScalarDiagMatrix, map_pow, FreeAlgebra.lift_ι_apply,
    isScalarDiagMatrix_def]
  let M : Matrix (Fin p) (Fin p) K := v (x, g)
  let d : ZMod p := Multiplicative.toAdd g
  have hd : d ≠ 0 := fun hd0 ↦ hg (Multiplicative.toAdd.injective hd0)
  let l : List (Matrix (Fin p) (Fin p) K × ZMod p) := List.replicate p (M, d)
  have hl : ∀ q ∈ l, q.1 ∈ zmodCanonicalGrading K K p
      (Additive.ofMul (Multiplicative.ofAdd q.2)) := by
    intro q hq
    rcases List.mem_replicate.mp hq with ⟨_, rfl⟩
    exact hv x g
  have hpow : M ^ p = (l.map Prod.fst).prod := by
    simp [l, List.map_replicate, List.prod_replicate]
  have hsum_l : (l.map Prod.snd).sum = 0 := by
    simp [l, List.map_replicate, List.sum_replicate]
  have hdiag : ∀ a : Fin p,
      (M ^ p) a a = ∏ z : ZMod p, M (zmodFin z) (zmodFin (z + d)) := by
    intro a
    rw [hpow, zmodCanonicalGrading_list_prod_apply l hl a a, hsum_l, add_zero, ite_eq_left rfl]
    have hlen : l.length = p := List.length_replicate
    let φ : Fin p → ZMod p := fun r ↦ (a.1 : ZMod p) + (r.1 : ZMod p) * d
    have hφ_bij : Function.Bijective φ := by
      have hinj : Function.Injective φ := fun r₁ r₂ hr ↦ by
        have hmul : ((r₁.1 : ZMod p) - (r₂.1 : ZMod p)) * d = 0 := by
          rw [sub_mul, sub_eq_zero]
          exact add_left_cancel hr
        exact (fin_eq_iff_natCast_zmod_eq r₁ r₂).mpr
          (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd))
      exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by simp [ZMod.card]⟩
    calc
      (∏ r : Fin l.length,
          (l.get r).1
            (zmodFin ((a.1 : ZMod p) + ((l.take r.1).map Prod.snd).sum))
            (zmodFin ((a.1 : ZMod p) + ((l.take (r.1 + 1)).map Prod.snd).sum))) =
        ∏ r : Fin p, M (zmodFin (φ r)) (zmodFin (φ r + d)) := by
          refine Fintype.prod_equiv (finCongr hlen) _ _ fun r ↦ ?_
          have hr_lt : r.1 < p := Nat.lt_of_lt_of_eq r.2 hlen
          have hlget : (l.get r).1 = M := by simp [l]
          have htake1 : ((l.take r.1).map Prod.snd).sum = (r.1 : ZMod p) * d := by
            simp [l, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hr_lt),
              List.map_replicate, List.sum_replicate]
          have htake2 : ((l.take (r.1 + 1)).map Prod.snd).sum = (r.1 : ZMod p) * d + d := by
            simp [l, List.take_replicate, Nat.min_eq_left hr_lt, List.map_replicate,
              List.sum_replicate]
            ring
          rw [hlget, htake1, htake2]
          have harg1 : (a.1 : ZMod p) + (r.1 : ZMod p) * d = φ ((finCongr hlen) r) := rfl
          have harg2 : (a.1 : ZMod p) + ((r.1 : ZMod p) * d + d) =
              φ ((finCongr hlen) r) + d := by
            dsimp [φ]; ring
          rw [harg1, harg2]
      _ = ∏ z : ZMod p, M (zmodFin z) (zmodFin (z + d)) :=
        Fintype.prod_equiv (Equiv.ofBijective φ hφ_bij) _ _ fun _ ↦ rfl
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · have hzij : (j.1 : ZMod p) ≠ (i.1 : ZMod p) := fun h ↦
      hij ((fin_eq_iff_natCast_zmod_eq i j).mpr h.symm)
    rw [hpow, zmodCanonicalGrading_list_prod_apply l hl i j, hsum_l, add_zero, ite_eq_right hzij]
  · rw [hdiag i, hdiag j]

/-- **Repaired Lemma 8.8 (`\label{felipe15.5}`, `main.tex:1096-1119`)**:
For prime $p > 2$, $1 \le l \le p - 1$, and variables $x_1, \dots, x_l$ of pairwise distinct
**non-zero** $\mathbb{Z}_p$-degrees (`∀ i, (x i).2 ≠ 1`), the monomial $x_1^p \cdots x_l^p$ is a
$\mathbb{Z}_p$-graded central polynomial of $M_p(K)$. -/
theorem prod_pow_prime_mem_gradedCentralSpace {K X : Type*} [CommRing K] {p : ℕ} [Fact p.Prime]
    (_hp : 2 < p) {l : ℕ} (hl1 : 1 ≤ l) (_hlp : l ≤ p - 1)
    (x : Fin l → X × Multiplicative (ZMod p))
    (hx0 : ∀ i, (x i).2 ≠ 1) (_hx_inj : ∀ i j, i ≠ j → (x i).2 ≠ (x j).2) :
    ((List.finRange l).map fun i ↦ FreeAlgebra.ι K (x i) ^ p).prod ∈
      gradedCentralSpace K X (zmodCanonicalGrading K K p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  clear hl1 _hlp
  induction m with
  | zero =>
    have hfr : (List.finRange 1) = [0] := rfl
    rw [hfr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ι_pow_prime_mem_gradedCentralSpace (x 0).1 (hx0 0)
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have hhead := ι_pow_prime_mem_gradedCentralSpace (K := K) (x 0).1 (hx0 0)
    have htail := ih (fun i ↦ x i.succ) (fun i ↦ hx0 i.succ)
      (fun i j hij ↦ _hx_inj i.succ j.succ ((Fin.succ_injective _).ne hij))
    rw [mem_gradedCentralSpace_iff] at hhead htail ⊢
    exact hhead.mul htail

/-- General $T_G$-space inclusion criterion: if every generator in $S \subseteq K\langle X
\rangle$ is homogeneous and lies in $C_G(A)$, then $\langle S \rangle^{T_G} \le C_G(A)$ over
any commutative ring $K$. -/
theorem gradedTSpaceSpan_le_gradedCentralSpace_of_homogeneous
    {K X G A : Type*} [CommRing K] [DecidableEq G] [Monoid G] [Ring A] [Algebra K A]
    {𝒜 : Additive G → Submodule K A} [SetLike.GradedMonoid 𝒜]
    {S : Set (FreeAlgebra K (X × G))}
    (hS : ∀ f ∈ S, f ∈ gradedCentralSpace K X 𝒜 ∧
      ∃ g : Additive G, f ∈ FreeAlgebra.gradedGrading K X G g) :
    gradedTSpaceSpan K S ≤ gradedCentralSpace K X 𝒜 := by
  classical
  let V₀ : Submodule K (FreeAlgebra K (X × G)) :=
    { carrier := {f | ∀ g : Additive G,
        (DirectSum.decompose (FreeAlgebra.gradedGrading K X G) f g :
          FreeAlgebra K (X × G)) ∈ gradedCentralSpace K X 𝒜}
      zero_mem' := fun g ↦ by simp
      add_mem' := fun {a b} ha hb g ↦ by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact Submodule.add_mem _ (ha g) (hb g)
      smul_mem' := fun c {a} ha g ↦ by
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
        exact Submodule.smul_mem _ c (ha g) }
  have hV₀_le : V₀ ≤ gradedCentralSpace K X 𝒜 := by
    intro f hf
    rw [← DirectSum.sum_support_decompose (FreeAlgebra.gradedGrading K X G) f]
    exact Submodule.sum_mem _ fun g _ ↦ hf g
  have hV₀_tspace : IsGradedTSpace V₀ := by
    rw [isGradedTSpace_iff]
    refine ⟨fun g f hf h ↦ ?_, fun φ hφ f hf g ↦ ?_⟩
    · by_cases hhg : h = g
      · subst hhg
        rw [DirectSum.decompose_of_mem_same (FreeAlgebra.gradedGrading K X G) (SetLike.coe_mem _)]
        exact hf h
      · rw [DirectSum.decompose_of_mem_ne (FreeAlgebra.gradedGrading K X G)
          (SetLike.coe_mem _) (Ne.symm hhg)]
        exact Submodule.zero_mem _
    · rw [← map_directSumDecompose (FreeAlgebra.gradedGrading K X G)
        (FreeAlgebra.gradedGrading K X G) φ, mem_gradedCentralSpace_iff]
      exact SatisfiesGradedCentralPoly.comp_gradedAlgHom φ hφ
        (mem_gradedCentralSpace_iff.mp (hf g))
  have hS_sub : S ⊆ (V₀ : Set (FreeAlgebra K (X × G))) := by
    intro f hf g
    rcases hS f hf with ⟨_, g₀, hf_hom⟩
    by_cases hgg : g = g₀
    · subst hgg
      rwa [DirectSum.decompose_of_mem_same (FreeAlgebra.gradedGrading K X G) hf_hom]
    · rw [DirectSum.decompose_of_mem_ne (FreeAlgebra.gradedGrading K X G) hf_hom (Ne.symm hgg)]
      exact Submodule.zero_mem _
  exact le_trans ((gradedTSpaceSpan_le_iff hV₀_tspace).mpr hS_sub) hV₀_le

/-- **Definition 8.9 (`\label{felipe16}`, `main.tex:1121-1126`)**:
The generating set $V_1$ of $\mathbb{Z}_p$-graded central polynomials:
- for $p = 2$, $z_1^2$ and $z_1^2 z_2^2$ with $z_1, z_2 \in K\langle X \rangle_1$
  (Lemma 8.6);
- for $p > 2$, the repaired monomials $x_1^p \cdots x_l^p$ of Lemma 8.8
  with $1 \le l \le p - 1$, $\alpha(x_i) \neq 0$, and pairwise distinct $\alpha(x_i)$. -/
def zpCentralMonomialGenSet (K X : Type*) [CommRing K] (p : ℕ) :
    Set (FreeAlgebra K (X × Multiplicative (ZMod p))) :=
  if p = 2 then
    {f | (∃ z₁ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod p))), f = z₁ ^ 2) ∨
      (∃ z₁ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod p))),
      ∃ z₂ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod p))), f = z₁ ^ 2 * z₂ ^ 2)}
  else
    {f | ∃ (l : ℕ) (x : Fin l → X × Multiplicative (ZMod p)),
      2 < p ∧ 1 ≤ l ∧ l ≤ p - 1 ∧
      (∀ i, (x i).2 ≠ 1) ∧
      (∀ i j, i ≠ j → (x i).2 ≠ (x j).2) ∧
      f = ((List.finRange l).map fun i ↦ FreeAlgebra.ι K (x i) ^ p).prod}

/-- Definitional expansion of `zpCentralMonomialGenSet`. -/
theorem zpCentralMonomialGenSet_def (K X : Type*) [CommRing K] (p : ℕ) :
    zpCentralMonomialGenSet K X p =
      if p = 2 then
        {f | (∃ z₁ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
            (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod p))), f = z₁ ^ 2) ∨
          (∃ z₁ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
            (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod p))),
          ∃ z₂ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p))
            (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod p))), f = z₁ ^ 2 * z₂ ^ 2)}
      else
        {f | ∃ (l : ℕ) (x : Fin l → X × Multiplicative (ZMod p)),
          2 < p ∧ 1 ≤ l ∧ l ≤ p - 1 ∧
          (∀ i, (x i).2 ≠ 1) ∧
          (∀ i j, i ≠ j → (x i).2 ≠ (x j).2) ∧
          f = ((List.finRange l).map fun i ↦ FreeAlgebra.ι K (x i) ^ p).prod} := by rfl

/-- Membership characterization for `zpCentralMonomialGenSet` when $p = 2$. -/
theorem mem_zpCentralMonomialGenSet_two_iff {K X : Type*} [CommRing K]
    {f : FreeAlgebra K (X × Multiplicative (ZMod 2))} :
    f ∈ zpCentralMonomialGenSet K X 2 ↔
      (∃ z₁ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))), f = z₁ ^ 2) ∨
      (∃ z₁ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))),
      ∃ z₂ ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))), f = z₁ ^ 2 * z₂ ^ 2) := by
  rw [zpCentralMonomialGenSet_def, ite_eq_left rfl]
  rfl

/-- Membership characterization for `zpCentralMonomialGenSet` when $p > 2$. -/
theorem mem_zpCentralMonomialGenSet_of_gt_two_iff {K X : Type*} [CommRing K] {p : ℕ}
    (hp : 2 < p) {f : FreeAlgebra K (X × Multiplicative (ZMod p))} :
    f ∈ zpCentralMonomialGenSet K X p ↔
      ∃ (l : ℕ) (x : Fin l → X × Multiplicative (ZMod p)),
        1 ≤ l ∧ l ≤ p - 1 ∧
        (∀ i, (x i).2 ≠ 1) ∧
        (∀ i j, i ≠ j → (x i).2 ≠ (x j).2) ∧
        f = ((List.finRange l).map fun i ↦ FreeAlgebra.ι K (x i) ^ p).prod := by
  rw [zpCentralMonomialGenSet_def, ite_eq_right (by omega : p ≠ 2)]
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨l, x, _, h⟩ ↦ ⟨l, x, h⟩, fun ⟨l, x, h⟩ ↦ ⟨l, x, hp, h⟩⟩

/-- Definition 8.9 (`\label{felipe16}`, `main.tex:1121-1126`): The $T_{\mathbb{Z}_p}$-graded
space $\langle V_1 \rangle^{T_{\mathbb{Z}_p}}$ generated by `zpCentralMonomialGenSet K X p`. -/
def zpSpaceV1 (K X : Type*) [CommRing K] (p : ℕ) :
    Submodule K (FreeAlgebra K (X × Multiplicative (ZMod p))) :=
  gradedTSpaceSpan K (zpCentralMonomialGenSet K X p)

/-- Definitional expansion of `zpSpaceV1`. -/
theorem zpSpaceV1_def (K X : Type*) [CommRing K] (p : ℕ) :
    zpSpaceV1 K X p = gradedTSpaceSpan K (zpCentralMonomialGenSet K X p) := by rfl

/-- Every polynomial in the $T_{\mathbb{Z}_p}$-space `zpSpaceV1 K X p` is a
$\mathbb{Z}_p$-graded central polynomial of $M_p(K)$ (Lemmas 8.6 and 8.8). -/
theorem zpSpaceV1_le_gradedCentralSpace {K X : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] :
    zpSpaceV1 K X p ≤ gradedCentralSpace K X (zmodCanonicalGrading K K p) := by
  rw [zpSpaceV1_def]
  refine gradedTSpaceSpan_le_gradedCentralSpace_of_homogeneous fun f hf ↦ ?_
  by_cases hp : p = 2
  · subst hp
    have hdeg2 : (0 : Additive (Multiplicative (ZMod 2))) =
        Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) +
        Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2)) := by
      apply Additive.toMul.injective
      apply Multiplicative.toAdd.injective
      simp only [toMul_zero, toAdd_one, toMul_add, toAdd_mul, toMul_ofMul, toAdd_ofAdd]
      rfl
    have hzsq : ∀ z ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2))
        (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 2))),
        z ^ 2 ∈ FreeAlgebra.gradedGrading K X (Multiplicative (ZMod 2)) 0 := by
      intro z hz
      rw [pow_two, hdeg2]
      exact SetLike.GradedMul.mul_mem hz hz
    rw [mem_zpCentralMonomialGenSet_two_iff] at hf
    rcases hf with ⟨z₁, hz₁, rfl⟩ | ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    · exact ⟨sq_mem_gradedCentralSpace_zmodTwo hz₁, 0, hzsq z₁ hz₁⟩
    · exact ⟨sq_mul_sq_mem_gradedCentralSpace_zmodTwo hz₁ hz₂, 0, by
        simpa using SetLike.GradedMul.mul_mem (hzsq z₁ hz₁) (hzsq z₂ hz₂)⟩
  · have hp2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
    rw [mem_zpCentralMonomialGenSet_of_gt_two_iff hp2] at hf
    rcases hf with ⟨l, x, hl1, hlp, hx0, hxinj, rfl⟩
    refine ⟨prod_pow_prime_mem_gradedCentralSpace hp2 hl1 hlp x hx0 hxinj, 0, ?_⟩
    have hpow0 : ∀ i : Fin l, FreeAlgebra.ι K (x i) ^ p ∈
        FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p)) 0 := fun i ↦ by
      have hi := FreeAlgebra.ι_mem_gradedGrading (R := K) (x i).1 (x i).2
      have hdeg : p • Additive.ofMul (x i).2 = 0 := by
        apply Additive.toMul.injective
        apply Multiplicative.toAdd.injective
        simp
      simpa [hdeg] using SetLike.pow_mem_graded p hi
    have hlist : ∀ L : List (Fin l),
        (L.map fun i ↦ FreeAlgebra.ι K (x i) ^ p).prod ∈
          FreeAlgebra.gradedGrading K X (Multiplicative (ZMod p)) 0 := by
      intro L
      induction L with
      | nil => simpa using SetLike.one_mem_graded _
      | cons i L ih =>
        rw [List.map_cons, List.prod_cons, ← add_zero (0 : Additive (Multiplicative (ZMod p)))]
        exact SetLike.GradedMul.mul_mem (hpow0 i) ih
    exact hlist (List.finRange l)

end Lemma88AndDefinition89

end Papers.arxiv_1403_4201
