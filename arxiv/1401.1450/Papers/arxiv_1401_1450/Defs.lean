module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Fernando C. Carrión L, "A Recursive
   Algorithmic Approach to the Finding of Permutations for the Combination of Any Two Sets",
   arXiv:1401.1450, https://arxiv.org/abs/1401.1450. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Basic

import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

/-!
# Definitions for Two-Set Shuffle Enumeration (`arXiv:1401.1450`)

This module defines the combinatorial objects, bitmask encodings, recursive shift-and-subtract
enumeration algorithms, depth tracking, and storage formulas for Diego Fernando C. Carrión L.'s
preprint *"A Recursive Algorithmic Approach to the Finding of Permutations for the Combination of
Any Two Sets"* (`arXiv:1401.1450`).

## Main definitions

* `Papers.arxiv_1401_1450.shuffleCount`: the binomial shuffle count `(x + y)! / (x! * y!)`.
* `Papers.arxiv_1401_1450.ValidCode`: natural numbers `< 2 ^ (a + b)` with Hamming weight `b`,
  together with explicit equivalences to `Cslib.BitString.weightLayer (a + b) b`,
  `TauCeti.TypeAHeckeAlgebra.ShuffleMask b a`, and `IsInterleaving u v`.
* `Papers.arxiv_1401_1450.shiftTrace`, `Papers.arxiv_1401_1450.subtractTrace`,
  `Papers.arxiv_1401_1450.shuffleCodes`: the prose-faithful recursive shift-and-subtract
  algorithm (`v ← v <<< 1` in `subtract`) matching Section 2.2 and Figures 4–9.
* `Papers.arxiv_1401_1450.shiftFor`, `Papers.arxiv_1401_1450.subtractFor`: the bounded
  `ForAll`-loop representation from `Algorithm 1` (`main.tex:172-196`).
* `Papers.arxiv_1401_1450.literalShiftTrace`, `Papers.arxiv_1401_1450.literalSubtractTrace`,
  `Papers.arxiv_1401_1450.literalShuffleCodes`: the literal pseudocode of `Algorithm 1` with
  `v ← (v <<< 1) + 1` at `main.tex:193` (for documenting and disproving that transcription slip).
* `Papers.arxiv_1401_1450.shiftDepthTrace`, `Papers.arxiv_1401_1450.shuffleDepthTrace`:
  depth-annotated traces recording tree-edge distance and call-stack nesting depth.
* `Papers.arxiv_1401_1450.wordBytes`, `Papers.arxiv_1401_1450.storageBytes`,
  `Papers.arxiv_1401_1450.storageBits`: the Section 2.3 storage size functions (`main.tex:256`).
-/

public section

namespace Papers.arxiv_1401_1450

open Finset Cslib Cslib.BitString TauCeti.TypeAHeckeAlgebra

/-! ### 1. Combinatorial counts and canonical shuffle-mask equivalences -/

/-- The shuffle product size `g(x, y) = (x + y)! / (x! * y!)` from Section 1 (`main.tex:38`). -/
@[expose] def shuffleCount (x y : ℕ) : ℕ :=
  (x + y).factorial / (x.factorial * y.factorial)

/-- `x! * y!` divides `(x + y)!`. -/
theorem factorial_mul_factorial_dvd_factorial_add (x y : ℕ) :
    x.factorial * y.factorial ∣ (x + y).factorial := by
  simpa [Nat.add_sub_cancel_left] using
    (Nat.factorial_mul_factorial_dvd_factorial (n := x + y) (k := x) (Nat.le_add_right x y))

/-- The factorial formula `(x + y)! / (x! * y!)` equals `(x + y).choose x`. -/
theorem shuffleCount_eq_choose (x y : ℕ) : shuffleCount x y = (x + y).choose x := by
  rw [shuffleCount]
  rw [Nat.choose_eq_factorial_div_factorial (Nat.le_add_right x y), Nat.add_sub_cancel_left]

/-- The factorial formula `(x + y)! / (x! * y!)` equals `(x + y).choose y`. -/
theorem shuffleCount_eq_choose_right (x y : ℕ) : shuffleCount x y = (x + y).choose y := by
  rw [shuffleCount_eq_choose, ← Nat.choose_symm_add]

/-- Symmetry of the shuffle count `g(x, y) = g(y, x)`. -/
theorem shuffleCount_comm (x y : ℕ) : shuffleCount x y = shuffleCount y x := by
  rw [shuffleCount_eq_choose, shuffleCount_eq_choose_right, Nat.add_comm]

/-- A natural number `n` is a valid `(a, b)`-bitmask (`main.tex:91`) when `n < 2 ^ (a + b)` and its
binary expansion has Hamming weight `b` (i.e., `b` ones and `a` zeros in `a + b` bits). -/
@[expose] def ValidCode (a b n : ℕ) : Prop :=
  n < 2 ^ (a + b) ∧ n.bitIndices.length = b

instance instDecidableValidCode (a b n : ℕ) : Decidable (ValidCode a b n) :=
  inferInstanceAs (Decidable (n < 2 ^ (a + b) ∧ n.bitIndices.length = b))

/-- Characterizing `ValidCode` by bit-bound and bit-index count. -/
theorem validCode_iff {a b n : ℕ} :
    ValidCode a b n ↔ n < 2 ^ (a + b) ∧ n.bitIndices.length = b :=
  Iff.rfl

private theorem card_equivBitIndices (n : ℕ) :
    (Finset.equivBitIndices n).card = n.bitIndices.length := by
  have hsub : Finset.equivBitIndices n = n.bitIndices.toFinset := by
    apply Finset.equivBitIndices.symm.injective
    rw [Finset.equivBitIndices.symm_apply_apply]
    change n = ∑ i ∈ n.bitIndices.toFinset, 2 ^ i
    exact (Finset.sum_toFinset_bitIndices_two_pow n).symm
  rw [hsub, List.toFinset_card_of_nodup n.bitIndices_nodup]

private theorem mem_equivBitIndices_iff {n k : ℕ} :
    k ∈ Finset.equivBitIndices n ↔ n.testBit k = true := by
  rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices]

private theorem equivBitIndices_subset_range_of_lt {w n : ℕ} (hn : n < 2 ^ w) :
    Finset.equivBitIndices n ⊆ Finset.range w := by
  intro k hk
  rw [Finset.mem_range]
  by_contra hnk
  have hlt : n < 2 ^ k :=
    hn.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_of_not_lt hnk))
  have hfalse : n.testBit k = false := Nat.testBit_lt_two_pow hlt
  have htrue : n.testBit k = true := mem_equivBitIndices_iff.mp hk
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- The number of `true` bits of `n < 2 ^ w` in `Fin w` equals `n.bitIndices.length`. -/
theorem weight_equivFin_symm {w n : ℕ} (hn : n < 2 ^ w) :
    weight ((equivFin w).symm ⟨n, hn⟩) = n.bitIndices.length := by
  rw [weight, ← card_equivBitIndices n]
  refine Finset.card_nbij (fun i : Fin w => i.val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      equivFin_symm_apply] at hi
    exact mem_equivBitIndices_iff.mpr hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro k hk
    have hkr : k < w := Finset.mem_range.mp (equivBitIndices_subset_range_of_lt hn hk)
    refine ⟨⟨k, hkr⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, equivFin_symm_apply]
    exact mem_equivBitIndices_iff.mp hk

/-- Equivalence between valid `(a, b)` bitmask integers and the constant-weight layer
`Cslib.BitString.weightLayer (a + b) b`. -/
def validCodeEquivWeightLayer (a b : ℕ) :
    {n : ℕ // ValidCode a b n} ≃ ↥(weightLayer (a + b) b) where
  toFun p := ⟨(equivFin (a + b)).symm ⟨p.1, p.2.1⟩, by
    rw [mem_weightLayer, weight_equivFin_symm p.2.1]
    exact p.2.2⟩
  invFun x := ⟨(equivFin (a + b) x.1).val, (equivFin (a + b) x.1).isLt, by
    have hx := x.2
    rw [mem_weightLayer] at hx
    have h := weight_equivFin_symm (equivFin (a + b) x.1).isLt
    simpa only [Fin.eta, Equiv.symm_apply_apply, hx] using h.symm⟩
  left_inv p := by
    ext
    simp
  right_inv x := by
    ext i
    simp [testBit_equivFin]

/-- Equivalence between `Cslib.BitString.weightLayer (a + b) b` and
`TauCeti.TypeAHeckeAlgebra.ShuffleMask b a`. -/
def weightLayerEquivShuffleMask (a b : ℕ) :
    ↥(weightLayer (a + b) b) ≃ ShuffleMask b a where
  toFun x := ⟨Finset.univ.filter (fun i : Fin (b + a) => x.1 (i.cast (Nat.add_comm b a)) = true),
    by
      have hcard : #{i : Fin (b + a) | x.1 (i.cast (Nat.add_comm b a)) = true} = weight x.1 := by
        rw [weight]
        refine Finset.card_nbij (fun i : Fin (b + a) => i.cast (Nat.add_comm b a)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          refine ⟨j.cast (Nat.add_comm a b), ?_, Fin.ext rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
      exact hcard.trans (mem_weightLayer.mp x.2)⟩
  invFun S := ⟨fun j => decide (j.cast (Nat.add_comm a b) ∈ S.1), by
    rw [mem_weightLayer, weight]
    have hcard :
        #{j : Fin (a + b) | decide (j.cast (Nat.add_comm a b) ∈ S.1) = true} = #S.1 := by
      refine Finset.card_nbij (fun j : Fin (a + b) => j.cast (Nat.add_comm a b)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq] at hj
        exact hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        refine ⟨i.cast (Nat.add_comm b a), ?_, Fin.ext rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq]
        exact hi
    exact hcard.trans S.2⟩
  left_inv x := by
    ext j
    simp
  right_inv S := by
    ext i
    simp

/-- Equivalence between valid `(a, b)` bitmask integers and `ShuffleMask b a`. -/
def validCodeEquivShuffleMask (a b : ℕ) : {n : ℕ // ValidCode a b n} ≃ ShuffleMask b a :=
  (validCodeEquivWeightLayer a b).trans (weightLayerEquivShuffleMask a b)

/-- `w : List (α ⊕ β)` is an interleaving (two-set shuffle) of `u : List α` and `v : List β` when
projecting onto the `α` and `β` components recovers `u` and `v` in order. -/
@[expose] def IsInterleaving {α β : Type*} (u : List α) (v : List β) (w : List (α ⊕ β)) : Prop :=
  w.filterMap (Sum.elim some (fun _ => none)) = u ∧
    w.filterMap (Sum.elim (fun _ => none) some) = v

/-- Decode a list of selector bits (`false` picks the next element of `u`, `true` picks the next
element of `v`) into a list of `α ⊕ β`. -/
@[expose] def interleaveByBits {α β : Type*} :
    List Bool → List α → List β → List (α ⊕ β)
  | [], _, _ => []
  | false :: bs, a :: u, v => Sum.inl a :: interleaveByBits bs u v
  | false :: bs, [], v => interleaveByBits bs [] v
  | true :: bs, u, b :: v => Sum.inr b :: interleaveByBits bs u v
  | true :: bs, u, [] => interleaveByBits bs u []

private theorem filterMap_interleaveByBits {α β : Type*}
    (bs : List Bool) (u : List α) (v : List β)
    (hfalse : bs.count false = u.length) (htrue : bs.count true = v.length) :
    IsInterleaving u v (interleaveByBits bs u v) := by
  induction bs generalizing u v with
  | nil =>
    simp only [List.count_nil] at hfalse htrue
    rw [List.eq_nil_of_length_eq_zero hfalse.symm, List.eq_nil_of_length_eq_zero htrue.symm]
    exact ⟨rfl, rfl⟩
  | cons c bs ih =>
    cases c with
    | false =>
      rw [List.count_cons] at hfalse htrue
      change bs.count false + 1 = u.length at hfalse
      change bs.count true + 0 = v.length at htrue
      cases u with
      | nil => simp at hfalse
      | cons a u' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hfalse
        obtain ⟨h1, h2⟩ := ih u' v hfalse (by omega)
        exact ⟨by dsimp only [interleaveByBits, List.filterMap]; exact congrArg (a :: ·) h1,
          by dsimp only [interleaveByBits, List.filterMap]; exact h2⟩
    | true =>
      rw [List.count_cons] at hfalse htrue
      change bs.count false + 0 = u.length at hfalse
      change bs.count true + 1 = v.length at htrue
      cases v with
      | nil => simp at htrue
      | cons b v' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at htrue
        obtain ⟨h1, h2⟩ := ih u v' (by omega) htrue
        exact ⟨by dsimp only [interleaveByBits, List.filterMap]; exact h1,
          by dsimp only [interleaveByBits, List.filterMap]; exact congrArg (b :: ·) h2⟩

private theorem map_tag_interleaveByBits {α β : Type*}
    (bs : List Bool) (u : List α) (v : List β)
    (hfalse : bs.count false = u.length) (htrue : bs.count true = v.length) :
    (interleaveByBits bs u v).map (Sum.elim (fun _ => false) (fun _ => true)) = bs := by
  induction bs generalizing u v with
  | nil => rfl
  | cons c bs ih =>
    cases c with
    | false =>
      rw [List.count_cons] at hfalse htrue
      change bs.count false + 1 = u.length at hfalse
      change bs.count true + 0 = v.length at htrue
      cases u with
      | nil => simp at hfalse
      | cons a u' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hfalse
        simpa [interleaveByBits] using ih u' v hfalse (by omega)
    | true =>
      rw [List.count_cons] at hfalse htrue
      change bs.count false + 0 = u.length at hfalse
      change bs.count true + 1 = v.length at htrue
      cases v with
      | nil => simp at htrue
      | cons b v' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at htrue
        simpa [interleaveByBits] using ih u v' (by omega) htrue

private theorem count_tag_left {α β : Type*} (w : List (α ⊕ β)) :
    (w.map (Sum.elim (fun _ => false) (fun _ => true))).count false =
      (w.filterMap (Sum.elim some (fun _ => none))).length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl a => simp [ih]
    | inr b =>
      rw [List.map_cons, Sum.elim_inr, List.count_cons]
      dsimp only [List.filterMap]
      change (w.map (Sum.elim (fun _ => false) (fun _ => true))).count false + 0 = _
      simpa using ih

private theorem count_tag_right {α β : Type*} (w : List (α ⊕ β)) :
    (w.map (Sum.elim (fun _ => false) (fun _ => true))).count true =
      (w.filterMap (Sum.elim (fun _ => none) some)).length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl a =>
      rw [List.map_cons, Sum.elim_inl, List.count_cons]
      dsimp only [List.filterMap]
      change (w.map (Sum.elim (fun _ => false) (fun _ => true))).count true + 0 = _
      simpa using ih
    | inr b => simp [ih]

private theorem interleaveByBits_map_tag {α β : Type*} (w : List (α ⊕ β)) :
    interleaveByBits (w.map (Sum.elim (fun _ => false) (fun _ => true)))
      (w.filterMap (Sum.elim some (fun _ => none)))
      (w.filterMap (Sum.elim (fun _ => none) some)) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl a =>
      simp only [List.map_cons, Sum.elim_inl, List.filterMap_cons, interleaveByBits]
      exact congrArg (Sum.inl a :: ·) ih
    | inr b =>
      simp only [List.map_cons, Sum.elim_inr, List.filterMap_cons, interleaveByBits]
      exact congrArg (Sum.inr b :: ·) ih

private theorem count_false_add_count_true (l : List Bool) :
    l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    cases b
    · change l.count false + 1 + (l.count true + 0) = l.length + 1
      omega
    · change l.count false + 0 + (l.count true + 1) = l.length + 1
      omega

private theorem count_false_ofFn {n : ℕ} (x : BitString n) :
    (List.ofFn x).count false = n - weight x := by
  have hsum := count_false_add_count_true (List.ofFn x)
  rw [List.length_ofFn, count_true_ofFn] at hsum
  omega

private theorem interleaveByBits_eq_of_isInterleaving {α β : Type*}
    {u : List α} {v : List β} {w : List (α ⊕ β)} (hw : IsInterleaving u v w) :
    interleaveByBits (w.map (Sum.elim (fun _ => false) (fun _ => true))) u v = w := by
  rcases hw with ⟨h1, h2⟩
  subst h1
  subst h2
  exact interleaveByBits_map_tag w

/-- Equivalence between interleavings of `u : List α` and `v : List β` and the constant-weight
layer `Cslib.BitString.weightLayer (u.length + v.length) v.length`. -/
def interleavingEquivWeightLayer {α β : Type*} (u : List α) (v : List β) :
    {w : List (α ⊕ β) // IsInterleaving u v w} ≃
      ↥(weightLayer (u.length + v.length) v.length) where
  toFun w :=
    let bs := w.1.map (Sum.elim (fun _ => false) (fun _ => true))
    have hlen : bs.length = u.length + v.length := by
      have hsum := count_false_add_count_true bs
      have hf : bs.count false = u.length := by
        simpa [bs, count_tag_left] using congrArg List.length w.2.1
      have ht : bs.count true = v.length := by
        simpa [bs, count_tag_right] using congrArg List.length w.2.2
      omega
    ⟨fun i => bs[i.val]'(by omega), by
      rw [mem_weightLayer, ← count_true_ofFn]
      have hof : (List.ofFn fun i : Fin (u.length + v.length) => bs[i.val]'(by omega)) = bs :=
        List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
      rw [hof]
      simpa [bs, count_tag_right] using congrArg List.length w.2.2⟩
  invFun x :=
    ⟨interleaveByBits (List.ofFn x.1) u v, by
      refine filterMap_interleaveByBits (List.ofFn x.1) u v ?_ ?_
      · rw [count_false_ofFn, mem_weightLayer.mp x.2]
        omega
      · rw [count_true_ofFn, mem_weightLayer.mp x.2]⟩
  left_inv w := by
    ext1
    dsimp only
    have hlen :
        (w.1.map (Sum.elim (fun _ => false) (fun _ => true))).length = u.length + v.length := by
      have hf : (w.1.map (Sum.elim (fun _ => false) (fun _ => true))).count false = u.length := by
        simpa [count_tag_left] using congrArg List.length w.2.1
      have ht : (w.1.map (Sum.elim (fun _ => false) (fun _ => true))).count true = v.length := by
        simpa [count_tag_right] using congrArg List.length w.2.2
      have hsum := count_false_add_count_true
        (w.1.map (Sum.elim (fun _ => false) (fun _ => true)))
      omega
    have hof : List.ofFn (fun i : Fin (u.length + v.length) =>
        (w.1.map (Sum.elim (fun _ => false) (fun _ => true)))[i.val]'(by omega)) =
        w.1.map (Sum.elim (fun _ => false) (fun _ => true)) :=
      List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
    rw [hof]
    exact interleaveByBits_eq_of_isInterleaving w.2
  right_inv x := by
    ext i
    have hx : weight x.1 = v.length := mem_weightLayer.mp x.2
    have hf : (List.ofFn x.1).count false = u.length := by
      rw [count_false_ofFn, hx]
      omega
    have ht : (List.ofFn x.1).count true = v.length := by
      rw [count_true_ofFn, hx]
    have hmap := map_tag_interleaveByBits (List.ofFn x.1) u v hf ht
    have hlen : (List.map (Sum.elim (fun _ => false) (fun _ => true))
        (interleaveByBits (List.ofFn x.1) u v)).length = u.length + v.length := by
      rw [hmap, List.length_ofFn]
    have hget := congrArg (·[i.val]?) hmap
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp),
      Option.some.injEq] at hget
    simpa using hget

/-- Decoding via `interleavingEquivWeightLayer.symm` produces `interleaveByBits`. -/
@[simp] theorem interleavingEquivWeightLayer_symm_apply {α β : Type*} (u : List α) (v : List β)
    (x : ↥(weightLayer (u.length + v.length) v.length)) :
    ((interleavingEquivWeightLayer u v).symm x).1 = interleaveByBits (List.ofFn x.1) u v := by
  simp [interleavingEquivWeightLayer]

/-- The number of interleavings of two lists `u` and `v` equals `shuffleCount u.length v.length`. -/
theorem card_interleaving_eq_shuffleCount {α β : Type*} (u : List α) (v : List β) :
    Nat.card {w : List (α ⊕ β) // IsInterleaving u v w} =
      shuffleCount u.length v.length := by
  rw [Nat.card_congr (interleavingEquivWeightLayer u v), Nat.card_eq_fintype_card,
    Fintype.card_coe, card_weightLayer, shuffleCount_eq_choose_right]

/-! ### 2. The recursive shift-and-subtract algorithm (`Algorithm 1`, Section 2.2) -/

mutual
  /-- Prose-faithful `shift` procedure (`main.tex:102-111, 172-183`) emitting shift permutations
  and recursively invoking `subtractTrace` after each shift (`v' = (v <<< 1) + 1`). -/
  @[expose] def shiftTrace (a b p v i j : ℕ) : List ℕ :=
    if i < a then
      let p' := p <<< 1
      let i' := i + 1
      let v' := (v <<< 1) + 1
      p' :: (subtractTrace a b p' v' i' j ++ shiftTrace a b p' v' i' j)
    else []
  termination_by (a - i) + (b - 1 - j)

  /-- Prose-faithful `subtract` procedure (`main.tex:111-143`, repaired from `main.tex:193` with
  `v' = v <<< 1`) emitting subtraction permutations and recursively invoking `shiftTrace`. -/
  @[expose] def subtractTrace (a b p v i j : ℕ) : List ℕ :=
    if j < b - 1 then
      let p' := p - v
      let j' := j + 1
      let v' := v <<< 1
      p' :: (shiftTrace a b p' v' i j' ++ subtractTrace a b p' v' i j')
    else []
  termination_by (a - i) + (b - 1 - j)
end

/-- Complete list of binary permutations produced by the prose-faithful shift-and-subtract algorithm
from the initial code `2 ^ b - 1` (`main.tex:100, 170`). -/
@[expose] def shuffleCodes (a b : ℕ) : List ℕ :=
  (2 ^ b - 1) :: shiftTrace a b (2 ^ b - 1) 0 0 0

/-- `2 ^ b - 1` is always the initial code in `shuffleCodes a b`. -/
theorem two_pow_sub_one_mem_shuffleCodes (a b : ℕ) : 2 ^ b - 1 ∈ shuffleCodes a b := by
  rw [shuffleCodes]
  exact List.mem_cons_self

/-- Membership characterization of `shuffleCodes a b` in terms of its recursive tail
`shiftTrace a b (2 ^ b - 1) 0 0 0`. -/
theorem mem_shuffleCodes_cons_iff {a b x : ℕ} :
    x ∈ shuffleCodes a b ↔ x = 2 ^ b - 1 ∨ x ∈ shiftTrace a b (2 ^ b - 1) 0 0 0 := by
  rw [shuffleCodes, List.mem_cons]

/-- Non-duplication characterization of `shuffleCodes a b` in terms of its head `2 ^ b - 1` and
recursive tail `shiftTrace a b (2 ^ b - 1) 0 0 0`. -/
theorem nodup_shuffleCodes_cons_iff {a b : ℕ} :
    (shuffleCodes a b).Nodup ↔
      (2 ^ b - 1) ∉ shiftTrace a b (2 ^ b - 1) 0 0 0 ∧
        (shiftTrace a b (2 ^ b - 1) 0 0 0).Nodup := by
  rw [shuffleCodes, List.nodup_cons]

mutual
  /-- Bounded `ForAll`-loop version of `shift` matching `Algorithm 1` (`main.tex:173-183`). -/
  @[expose] def shiftFor (a b p v i j : ℕ) : ℕ → List ℕ
    | 0 => []
    | k + 1 =>
      if i ≥ a then []
      else
        let p' := p <<< 1
        let i' := i + 1
        let v' := (v <<< 1) + 1
        p' :: (subtractFor a b p' v' i' j (b - 1) ++ shiftFor a b p' v' i' j k)
  termination_by (a - i) + (b - 1 - j)

  /-- Bounded `ForAll`-loop version of `subtract` matching `Algorithm 1` (`main.tex:186-196`),
  with the prose-faithful update `v' = v <<< 1`. -/
  @[expose] def subtractFor (a b p v i j : ℕ) : ℕ → List ℕ
    | 0 => []
    | k + 1 =>
      if j ≥ b - 1 then []
      else
        let p' := p - v
        let j' := j + 1
        let v' := v <<< 1
        p' :: (shiftFor a b p' v' i j' a ++ subtractFor a b p' v' i j' k)
  termination_by (a - i) + (b - 1 - j)
end

private theorem shiftFor_and_subtractFor_eq (a b : ℕ) :
    ∀ n p v i j k, (a - i) + (b - 1 - j) = n →
      (a - i ≤ k → shiftFor a b p v i j k = shiftTrace a b p v i j) ∧
      (b - 1 - j ≤ k → subtractFor a b p v i j k = subtractTrace a b p v i j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v i j k hlen
    constructor
    · intro hk
      cases k with
      | zero =>
        have hia : ¬ i < a := by omega
        rw [shiftFor, shiftTrace]
        simp only [hia, ↓reduceIte]
      | succ k =>
        by_cases hia : i < a
        · have hnot : ¬ a ≤ i := by omega
          rw [shiftFor, shiftTrace]
          simp only [hnot, hia, ↓reduceIte]
          have hsub := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
            (p <<< 1) ((v <<< 1) + 1) (i + 1) j (b - 1) rfl).2 (by omega)
          have hsh := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
            (p <<< 1) ((v <<< 1) + 1) (i + 1) j k rfl).1 (by omega)
          rw [hsub, hsh]
        · have hge : a ≤ i := by omega
          rw [shiftFor, shiftTrace]
          simp only [hge, hia, ↓reduceIte]
    · intro hk
      cases k with
      | zero =>
        have hjb : ¬ j < b - 1 := by omega
        rw [subtractFor, subtractTrace]
        simp only [hjb, ↓reduceIte]
      | succ k =>
        by_cases hjb : j < b - 1
        · have hnot : ¬ b - 1 ≤ j := by omega
          rw [subtractFor, subtractTrace]
          simp only [hnot, hjb, ↓reduceIte]
          have hsh := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
            (p - v) (v <<< 1) i (j + 1) a rfl).1 (by omega)
          have hsub := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
            (p - v) (v <<< 1) i (j + 1) k rfl).2 (by omega)
          rw [hsh, hsub]
        · have hge : b - 1 ≤ j := by omega
          rw [subtractFor, subtractTrace]
          simp only [hge, hjb, ↓reduceIte]

/-- The `ForAll |A|` loop version of `shift` (`Algorithm 1`, `main.tex:172-183`) produces the exact
same sequence as `shiftTrace`. -/
theorem shiftFor_eq_shiftTrace (a b p v i j k : ℕ) (hk : a - i ≤ k) :
    shiftFor a b p v i j k = shiftTrace a b p v i j :=
  (shiftFor_and_subtractFor_eq a b _ p v i j k rfl).1 hk

/-- The `ForAll |B| - 1` loop version of `subtract` (`Algorithm 1`, `main.tex:185-196`, repaired
with `v' = v <<< 1`) produces the exact same sequence as `subtractTrace`. -/
theorem subtractFor_eq_subtractTrace (a b p v i j k : ℕ) (hk : b - 1 - j ≤ k) :
    subtractFor a b p v i j k = subtractTrace a b p v i j :=
  (shiftFor_and_subtractFor_eq a b _ p v i j k rfl).2 hk

/-! ### 3. Literal `Algorithm 1` (`main.tex:193`) and depth/storage definitions -/

mutual
  /-- Literal `shift` procedure from `Algorithm 1` (`main.tex:172-183`) calling
  `literalSubtractTrace`. -/
  @[expose] def literalShiftTrace (a b p v i j : ℕ) : List ℕ :=
    if i < a then
      let p' := p <<< 1
      let i' := i + 1
      let v' := (v <<< 1) + 1
      p' :: (literalSubtractTrace a b p' v' i' j ++ literalShiftTrace a b p' v' i' j)
    else []
  termination_by (a - i) + (b - 1 - j)

  /-- Literal `subtract` procedure from `Algorithm 1` (`main.tex:185-196`), which erroneously sets
  `v' = (v <<< 1) + 1` at `main.tex:193` instead of `v <<< 1`. -/
  @[expose] def literalSubtractTrace (a b p v i j : ℕ) : List ℕ :=
    if j < b - 1 then
      let p' := p - v
      let j' := j + 1
      let v' := (v <<< 1) + 1
      p' :: (literalShiftTrace a b p' v' i j' ++ literalSubtractTrace a b p' v' i j')
    else []
  termination_by (a - i) + (b - 1 - j)
end

/-- Output list of the literal `Algorithm 1` pseudocode with the `main.tex:193` update
`v ← (v <<< 1) + 1` inside `subtract`. -/
@[expose] def literalShuffleCodes (a b : ℕ) : List ℕ :=
  (2 ^ b - 1) :: literalShiftTrace a b (2 ^ b - 1) 0 0 0

/-- Congruence between `literalShuffleCodes a b` and `shuffleCodes a b` from equality of their
recursive shift traces. -/
theorem literalShuffleCodes_eq_shuffleCodes_of_trace {a b : ℕ}
    (h : literalShiftTrace a b (2 ^ b - 1) 0 0 0 = shiftTrace a b (2 ^ b - 1) 0 0 0) :
    literalShuffleCodes a b = shuffleCodes a b := by
  rw [literalShuffleCodes, shuffleCodes, h]

/-- Structurally recursive fuel-bounded evaluator for `shiftTrace`/`subtractTrace` (kernel-reducible
by `decide`). -/
@[expose] def shiftSubtractRun (a b : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _, _, _ => []
  | fuel + 1, true, p, v, i, j =>
    if i < a then
      let p' := p <<< 1
      let v' := (v <<< 1) + 1
      p' :: (shiftSubtractRun a b fuel false p' v' (i + 1) j ++
        shiftSubtractRun a b fuel true p' v' (i + 1) j)
    else []
  | fuel + 1, false, p, v, i, j =>
    if j < b - 1 then
      let p' := p - v
      let v' := v <<< 1
      p' :: (shiftSubtractRun a b fuel true p' v' i (j + 1) ++
        shiftSubtractRun a b fuel false p' v' i (j + 1))
    else []

/-- Structurally recursive fuel-bounded evaluator for `literalShiftTrace`/`literalSubtractTrace`
(kernel-reducible by `decide`). -/
@[expose] def literalShiftSubtractRun (a b : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _, _, _ => []
  | fuel + 1, true, p, v, i, j =>
    if i < a then
      let p' := p <<< 1
      let v' := (v <<< 1) + 1
      p' :: (literalShiftSubtractRun a b fuel false p' v' (i + 1) j ++
        literalShiftSubtractRun a b fuel true p' v' (i + 1) j)
    else []
  | fuel + 1, false, p, v, i, j =>
    if j < b - 1 then
      let p' := p - v
      let v' := (v <<< 1) + 1
      p' :: (literalShiftSubtractRun a b fuel true p' v' i (j + 1) ++
        literalShiftSubtractRun a b fuel false p' v' i (j + 1))
    else []

private theorem shiftTrace_and_subtractTrace_eq_run (a b : ℕ) :
    ∀ fuel p v i j, (a - i) + (b - 1 - j) ≤ fuel →
      shiftTrace a b p v i j = shiftSubtractRun a b fuel true p v i j ∧
      subtractTrace a b p v i j = shiftSubtractRun a b fuel false p v i j := by
  intro fuel
  induction fuel with
  | zero =>
    intro p v i j hle
    have hia : ¬ i < a := by omega
    have hjb : ¬ j < b - 1 := by omega
    rw [shiftTrace, subtractTrace, shiftSubtractRun, shiftSubtractRun]
    simp only [hia, hjb, ↓reduceIte, and_self]
  | succ fuel ih =>
    intro p v i j hle
    constructor
    · by_cases hia : i < a
      · rw [shiftTrace, shiftSubtractRun]
        simp only [hia, ↓reduceIte]
        have h1 := (ih (p <<< 1) ((v <<< 1) + 1) (i + 1) j (by omega)).2
        have h2 := (ih (p <<< 1) ((v <<< 1) + 1) (i + 1) j (by omega)).1
        rw [h1, h2]
      · rw [shiftTrace, shiftSubtractRun]
        simp only [hia, ↓reduceIte]
    · by_cases hjb : j < b - 1
      · rw [subtractTrace, shiftSubtractRun]
        simp only [hjb, ↓reduceIte]
        have h1 := (ih (p - v) (v <<< 1) i (j + 1) (by omega)).1
        have h2 := (ih (p - v) (v <<< 1) i (j + 1) (by omega)).2
        rw [h1, h2]
      · rw [subtractTrace, shiftSubtractRun]
        simp only [hjb, ↓reduceIte]

private theorem literalShiftTrace_and_subtractTrace_eq_run (a b : ℕ) :
    ∀ fuel p v i j, (a - i) + (b - 1 - j) ≤ fuel →
      literalShiftTrace a b p v i j = literalShiftSubtractRun a b fuel true p v i j ∧
      literalSubtractTrace a b p v i j = literalShiftSubtractRun a b fuel false p v i j := by
  intro fuel
  induction fuel with
  | zero =>
    intro p v i j hle
    have hia : ¬ i < a := by omega
    have hjb : ¬ j < b - 1 := by omega
    rw [literalShiftTrace, literalSubtractTrace, literalShiftSubtractRun, literalShiftSubtractRun]
    simp only [hia, hjb, ↓reduceIte, and_self]
  | succ fuel ih =>
    intro p v i j hle
    constructor
    · by_cases hia : i < a
      · rw [literalShiftTrace, literalShiftSubtractRun]
        simp only [hia, ↓reduceIte]
        have h1 := (ih (p <<< 1) ((v <<< 1) + 1) (i + 1) j (by omega)).2
        have h2 := (ih (p <<< 1) ((v <<< 1) + 1) (i + 1) j (by omega)).1
        rw [h1, h2]
      · rw [literalShiftTrace, literalShiftSubtractRun]
        simp only [hia, ↓reduceIte]
    · by_cases hjb : j < b - 1
      · rw [literalSubtractTrace, literalShiftSubtractRun]
        simp only [hjb, ↓reduceIte]
        have h1 := (ih (p - v) ((v <<< 1) + 1) i (j + 1) (by omega)).1
        have h2 := (ih (p - v) ((v <<< 1) + 1) i (j + 1) (by omega)).2
        rw [h1, h2]
      · rw [literalSubtractTrace, literalShiftSubtractRun]
        simp only [hjb, ↓reduceIte]

/-- Kernel-computable formula for `shuffleCodes a b`. -/
theorem shuffleCodes_eq_run (a b : ℕ) :
    shuffleCodes a b =
      (2 ^ b - 1) :: shiftSubtractRun a b (a + b) true (2 ^ b - 1) 0 0 0 := by
  rw [shuffleCodes,
    (shiftTrace_and_subtractTrace_eq_run a b (a + b) (2 ^ b - 1) 0 0 0 (by omega)).1]

/-- Kernel-computable formula for `literalShuffleCodes a b`. -/
theorem literalShuffleCodes_eq_run (a b : ℕ) :
    literalShuffleCodes a b =
      (2 ^ b - 1) :: literalShiftSubtractRun a b (a + b) true (2 ^ b - 1) 0 0 0 := by
  rw [literalShuffleCodes,
    (literalShiftTrace_and_subtractTrace_eq_run a b (a + b) (2 ^ b - 1) 0 0 0 (by omega)).1]

/-- Depth-annotated output record: generated binary code, tree-edge depth (`i + j`), and
mutual-recursion stack nesting depth (`stackDepth`). -/
@[ext] structure TraceEntry where
  /-- Generated binary code. -/
  code : ℕ
  /-- Total atomic operations (`shift` + `subtract`) from the initial code `2 ^ b - 1`. -/
  edgeDepth : ℕ
  /-- Mutual-recursion stack nesting depth of the call emitting `code`. -/
  stackDepth : ℕ
  deriving DecidableEq, Repr

mutual
  /-- Depth-annotated version of `shiftTrace` recording both `edgeDepth` and `stackDepth`. -/
  @[expose] def shiftDepthTrace (a b p v i j stackDepth : ℕ) : List TraceEntry :=
    if i < a then
      let p' := p <<< 1
      let i' := i + 1
      let v' := (v <<< 1) + 1
      ⟨p', i' + j, stackDepth⟩ ::
        (subtractDepthTrace a b p' v' i' j (stackDepth + 1) ++
          shiftDepthTrace a b p' v' i' j stackDepth)
    else []
  termination_by (a - i) + (b - 1 - j)

  /-- Depth-annotated version of `subtractTrace` recording both `edgeDepth` and `stackDepth`. -/
  @[expose] def subtractDepthTrace (a b p v i j stackDepth : ℕ) : List TraceEntry :=
    if j < b - 1 then
      let p' := p - v
      let j' := j + 1
      let v' := v <<< 1
      ⟨p', i + j', stackDepth⟩ ::
        (shiftDepthTrace a b p' v' i j' (stackDepth + 1) ++
          subtractDepthTrace a b p' v' i j' stackDepth)
    else []
  termination_by (a - i) + (b - 1 - j)
end

/-- Complete depth-annotated trace starting from `2 ^ b - 1` at depth `0`. -/
@[expose] def shuffleDepthTrace (a b : ℕ) : List TraceEntry :=
  ⟨2 ^ b - 1, 0, 0⟩ :: shiftDepthTrace a b (2 ^ b - 1) 0 0 0 1

/-- Membership characterization of `shuffleDepthTrace a b` in terms of the root entry
`⟨2 ^ b - 1, 0, 0⟩` and recursive trace `shiftDepthTrace`. -/
theorem mem_shuffleDepthTrace_cons_iff {a b : ℕ} {e : TraceEntry} :
    e ∈ shuffleDepthTrace a b ↔
      e = ⟨2 ^ b - 1, 0, 0⟩ ∨ e ∈ shiftDepthTrace a b (2 ^ b - 1) 0 0 0 1 := by
  rw [shuffleDepthTrace, List.mem_cons]

private theorem map_code_shift_and_subtractDepthTrace (a b : ℕ) :
    ∀ n p v i j sd, (a - i) + (b - 1 - j) = n →
      (shiftDepthTrace a b p v i j sd).map TraceEntry.code = shiftTrace a b p v i j ∧
      (subtractDepthTrace a b p v i j sd).map TraceEntry.code = subtractTrace a b p v i j := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v i j sd hlen
    constructor
    · by_cases hia : i < a
      · rw [shiftDepthTrace, shiftTrace]
        simp only [hia, ↓reduceIte]
        have h1 := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
          (p <<< 1) ((v <<< 1) + 1) (i + 1) j (sd + 1) rfl).2
        have h2 := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
          (p <<< 1) ((v <<< 1) + 1) (i + 1) j sd rfl).1
        simp only [List.map_cons, List.map_append, h1, h2]
      · rw [shiftDepthTrace, shiftTrace]
        simp only [hia, ↓reduceIte, List.map_nil]
    · by_cases hjb : j < b - 1
      · rw [subtractDepthTrace, subtractTrace]
        simp only [hjb, ↓reduceIte]
        have h1 := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
          (p - v) (v <<< 1) i (j + 1) (sd + 1) rfl).1
        have h2 := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
          (p - v) (v <<< 1) i (j + 1) sd rfl).2
        simp only [List.map_cons, List.map_append, h1, h2]
      · rw [subtractDepthTrace, subtractTrace]
        simp only [hjb, ↓reduceIte, List.map_nil]

/-- Projecting `.code` from `shuffleDepthTrace a b` recovers `shuffleCodes a b`. -/
theorem map_code_shuffleDepthTrace (a b : ℕ) :
    (shuffleDepthTrace a b).map TraceEntry.code = shuffleCodes a b := by
  rw [shuffleDepthTrace, List.map_cons, shuffleCodes,
    (map_code_shift_and_subtractDepthTrace a b _ (2 ^ b - 1) 0 0 0 1 rfl).1]

/-- Number of bytes needed for a power-of-two machine word holding `n` bits:
`⌈2 ^ ⌈log₂ n⌉ / 8⌉` (`main.tex:256`). -/
@[expose] def wordBytes (n : ℕ) : ℕ :=
  (2 ^ Nat.clog 2 n) ⌈/⌉ 8

/-- Storage formula `f(x, y)` in bytes from Section 2.3 (`main.tex:256`). -/
@[expose] def storageBytes (x y : ℕ) : ℕ :=
  shuffleCount x y * wordBytes (x + y)

/-- Total bits `g(x, y) * 2 ^ ⌈log₂ (x + y)⌉` (for diagnosing the factor-of-8 discrepancy in
`main.tex:255`). -/
@[expose] def storageBits (x y : ℕ) : ℕ :=
  shuffleCount x y * 2 ^ Nat.clog 2 (x + y)

/-- `wordBytes n` equals `⌈(2 ^ ⌈log₂ n⌉ : ℝ) / 8⌉₊`. -/
theorem wordBytes_eq_ceil_real (n : ℕ) :
    wordBytes n = ⌈((2 ^ Nat.clog 2 n : ℕ) : ℝ) / 8⌉₊ := by
  rw [wordBytes]
  simpa using (Nat.ceil_div_eq_ceilDiv (2 ^ Nat.clog 2 n) (b := 8) (by norm_num)).symm

/-- Evaluates `wordBytes n` from a known binary ceiling logarithm `Nat.clog 2 n = k`. -/
theorem wordBytes_eq_of_clog {n k : ℕ} (hk : Nat.clog 2 n = k) :
    wordBytes n = (2 ^ k) ⌈/⌉ 8 := by
  rw [wordBytes, hk]

/-- Evaluates `storageBytes x y` from known shuffle count and binary ceiling logarithm. -/
theorem storageBytes_eq_of_count_and_clog {x y c k : ℕ}
    (hc : shuffleCount x y = c) (hk : Nat.clog 2 (x + y) = k) :
    storageBytes x y = c * ((2 ^ k) ⌈/⌉ 8) := by
  rw [storageBytes, wordBytes, hc, hk]

/-- Evaluates `storageBits x y` from known shuffle count and binary ceiling logarithm. -/
theorem storageBits_eq_of_count_and_clog {x y c k : ℕ}
    (hc : shuffleCount x y = c) (hk : Nat.clog 2 (x + y) = k) :
    storageBits x y = c * 2 ^ k := by
  rw [storageBits, hc, hk]

/-- `2 ^ Nat.clog 2 n` is the smallest power of two at least `n`. -/
theorem le_two_pow_clog_and_minimal {n k : ℕ} (hnk : n ≤ 2 ^ k) :
    n ≤ 2 ^ Nat.clog 2 n ∧ Nat.clog 2 n ≤ k :=
  ⟨Nat.le_pow_clog (by norm_num) n, Nat.clog_le_of_le_pow hnk⟩

end Papers.arxiv_1401_1450
