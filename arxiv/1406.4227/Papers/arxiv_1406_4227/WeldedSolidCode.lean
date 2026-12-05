module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil P Michnicki, "3-d topological quantum
   memory with a power-law energy barrier", arXiv:1406.4227, https://arxiv.org/abs/1406.4227,
   DOI: https://doi.org/10.1103/PhysRevLett.113.130501. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1406_4227.WeldedSolidCSS

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stabilizer Classification, Logical Dimension, and Exact Distances of $\mathcal{W}(G, N)$

This module proves the constructive 4-step sweeping classification
`mem_generatedBy_weldedHZ_iff`, showing that a vector $z \in \ker h_X$ lies in the $Z$-stabilizer
row space if and only if its vertex flux vanishes on every weld surface $W_v$, and deduces exact
parameters $k = 1$ (`finrank ℂ codeSubspace = 2`), $d_Z = |V| + |E|(N - 3)$, $d_X = N^2$, and
$d_{\min} = \min(|V| + |E|(N - 3), N^2)$ (`main.tex:105-149`).
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped Matrix

namespace Papers.arxiv_1406_4227

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_add_cancel_left (a b : ZMod 2) : a + (a + b) = b := by revert a b; decide

private lemma zmod2_eq_iff_add_eq_zero (a b : ZMod 2) : a = b ↔ a + b = 0 := by revert a b; decide

private lemma zmod2_ne_iff_add_eq_one (a b : ZMod 2) : a ≠ b ↔ a + b = 1 := by revert a b; decide

private lemma ite_true_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_false_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

private lemma dite_true_eq {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : ¬ P → α}
    (h : P) : (if hp : P then a hp else b hp) = a h := by simp [h]

private lemma dite_false_eq {P : Prop} [Decidable P] {α : Type*} {a : P → α} {b : ¬ P → α}
    (h : ¬ P) : (if hp : P then a hp else b hp) = b h := by simp [h]


/-- Telescoping sum in `ZMod 2`: `∑ k : Fin m, (f k.castSucc + f k.succ) = f 0 + f (Fin.last m)`. -/
private lemma zmod2_telescope : ∀ {m : ℕ} (f : Fin (m + 1) → ZMod 2),
    (∑ k : Fin m, (f k.castSucc + f k.succ)) = f 0 + f (Fin.last m)
  | 0, f => by simp [zmod2_add_self]
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcs]
    rw [zmod2_telescope (fun i : Fin (m + 1) ↦ f i.castSucc)]
    change f 0 + f (Fin.last m).castSucc + (f (Fin.last m).castSucc + f (Fin.last (m + 1))) =
      f 0 + f (Fin.last (m + 1))
    rw [add_assoc, zmod2_add_cancel_left]

/-- Rough-boundary divergence sum in `ZMod 2` vanishes identically. -/
private lemma zmod2_sum_adj_pair {N : ℕ} (g : Fin (N - 1) → ZMod 2) :
    (∑ i : Fin N,
      ((if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0) +
       (if h : i.val + 1 < N then g ⟨i.val, by omega⟩ else 0))) = 0 := by
  rw [Finset.sum_add_distrib]
  have hL : (∑ i : Fin N, if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0) =
      ∑ t : Fin (N - 1), g t := by
    cases N with
    | zero => simp
    | succ M =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
        Nat.succ_pos, Nat.add_sub_cancel]
      rfl
  have hR : (∑ i : Fin N, if h : i.val + 1 < N then g ⟨i.val, by omega⟩ else 0) =
      ∑ t : Fin (N - 1), g t := by
    cases N with
    | zero => simp
    | succ M =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, Fin.is_lt, ↓reduceDIte,
        Fin.val_last, lt_self_iff_false, add_zero]
      rfl
  rw [hL, hR, zmod2_add_self]

/-- Prefix rough-boundary divergence sum telescopes to the single cut edge `g i₀`. -/
private lemma zmod2_sum_adj_prefix {N : ℕ} (g : Fin (N - 1) → ZMod 2) (i₀ : Fin (N - 1)) :
    (∑ i : Fin N, if i.val ≤ i₀.val then
      (if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val + 1 < N then g ⟨i.val, by omega⟩ else 0)
    else 0) = g i₀ := by
  have hi0 := i₀.isLt
  have hN : 0 < N := by omega
  have hstep : ∀ k (hk : k < N - 1),
      (∑ i : Fin N, if i.val ≤ k then
        (if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0) +
        (if h : i.val + 1 < N then g ⟨i.val, by omega⟩ else 0)
      else 0) = g ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Finset.sum_eq_single ⟨0, hN⟩]
      · have h1 : (0 : ℕ) + 1 < N := by omega
        simp [h1]
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        exact ite_false_eq (by omega)
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ k ih =>
      intro hk
      have hk' : k < N - 1 := by omega
      have hsplit : ∀ i : Fin N,
          (if i.val ≤ k + 1 then
            (if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0) +
            (if h : i.val + 1 < N then g ⟨i.val, by omega⟩ else 0)
          else 0) =
          (if i.val ≤ k then
            (if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0) +
            (if h : i.val + 1 < N then g ⟨i.val, by omega⟩ else 0)
          else 0) +
          (if i.val = k + 1 then
            (if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0) +
            (if h : i.val + 1 < N then g ⟨i.val, by omega⟩ else 0)
          else 0) := by
        intro i
        by_cases h1 : i.val ≤ k
        · have h2 : i.val ≤ k + 1 := by omega
          have h3 : i.val ≠ k + 1 := by omega
          rw [ite_true_eq h2, ite_true_eq h1, ite_false_eq h3, add_zero]
        · by_cases h2 : i.val = k + 1
          · have h3 : i.val ≤ k + 1 := by omega
            rw [ite_true_eq h3, ite_false_eq h1, ite_true_eq h2, zero_add]
          · have h3 : ¬ i.val ≤ k + 1 := by omega
            rw [ite_false_eq h3, ite_false_eq h1, ite_false_eq h2, zero_add]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ih hk']
      rw [Finset.sum_eq_single ⟨k + 1, by omega⟩]
      · simp only [ite_true, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        have hlt : k + 1 + 1 < N := by omega
        rw [dite_true_eq hlt, zmod2_add_cancel_left]
      · intro i _ hi
        have hne : i.val ≠ k + 1 := fun h ↦ hi (Fin.ext h)
        exact ite_false_eq hne
      · intro h; exact (h (Finset.mem_univ _)).elim
  exact hstep i₀.val i₀.isLt

/-- Suffix-sum cancellation identity in `ZMod 2` (used in Steps 1 and 4 of the sweeping proof). -/
private lemma zmod2_suffix_diff {N : ℕ} (f : Fin N → ZMod 2) (i : Fin N) :
    (if 0 < i.val then ∑ t : Fin N, if i.val - 1 < t.val then f t else 0 else 0) +
    (if i.val + 1 < N then ∑ t : Fin N, if i.val < t.val then f t else 0 else 0) =
      if i.val = 0 then (∑ t : Fin N, f t) + f i else f i := by
  by_cases h0 : i.val = 0
  · rw [ite_false_eq (by omega), zero_add, ite_true_eq h0]
    have hR : (if i.val + 1 < N then ∑ t : Fin N, if i.val < t.val then f t else 0 else 0) =
        ∑ t : Fin N, if i.val < t.val then f t else 0 := by
      by_cases hlt : i.val + 1 < N
      · exact ite_true_eq hlt
      · rw [ite_false_eq hlt]
        symm; refine Finset.sum_eq_zero fun t _ ↦ ite_false_eq (by omega)
    rw [hR]
    have hsum : (∑ t : Fin N, f t) = f i + ∑ t : Fin N, if i.val < t.val then f t else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext t
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      constructor
      · intro hne; have : t.val ≠ i.val := fun hv ↦ hne (Fin.ext hv); omega
      · intro hlt heq; subst heq; omega
    rw [hsum, add_comm (f i), add_assoc, zmod2_add_self, add_zero]
  · have hpos : 0 < i.val := by omega
    rw [ite_true_eq hpos, ite_false_eq h0]
    have hR : (if i.val + 1 < N then ∑ t : Fin N, if i.val < t.val then f t else 0 else 0) =
        ∑ t : Fin N, if i.val < t.val then f t else 0 := by
      by_cases hlt : i.val + 1 < N
      · exact ite_true_eq hlt
      · rw [ite_false_eq hlt]
        symm; refine Finset.sum_eq_zero fun t _ ↦ ite_false_eq (by omega)
    rw [hR, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i]
    · rw [ite_true_eq (by omega), ite_false_eq (by omega), add_zero]
    · intro t _ ht
      have hne : t.val ≠ i.val := fun hv ↦ ht (Fin.ext hv)
      by_cases hgt : i.val < t.val
      · rw [ite_true_eq (by omega), ite_true_eq hgt, zmod2_add_self]
      · rw [ite_false_eq (by omega), ite_false_eq hgt, add_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Prefix-sum cancellation identity in `ZMod 2` (used in Step 2 of the sweeping proof). -/
private lemma zmod2_prefix_diff {M : ℕ} (f : Fin M → ZMod 2) (m : Fin M) :
    (if 0 < m.val then ∑ r : Fin M, if r.val ≤ m.val - 1 then f r else 0 else 0) +
    (∑ r : Fin M, if r.val ≤ m.val then f r else 0) = f m := by
  by_cases h0 : m.val = 0
  · rw [ite_false_eq (by omega), zero_add]
    rw [Finset.sum_eq_single m]
    · exact ite_true_eq (le_refl _)
    · intro r _ hr
      have hne : r.val ≠ 0 := fun hv ↦ hr (Fin.ext (hv.trans h0.symm))
      exact ite_false_eq (by omega)
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hpos : 0 < m.val := by omega
    rw [ite_true_eq hpos, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single m]
    · rw [ite_false_eq (by omega), ite_true_eq (le_refl _), zero_add]
    · intro r _ hr
      have hne : r.val ≠ m.val := fun hv ↦ hr (Fin.ext hv)
      by_cases hlt : r.val < m.val
      · rw [ite_true_eq (by omega), ite_true_eq (by omega), zmod2_add_self]
      · rw [ite_false_eq (by omega), ite_false_eq (by omega), add_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma zmod2_ite_or_succ {a b : ℕ} (x : ZMod 2) :
    (if a = b ∨ a = b + 1 then x else 0) =
      (if b + 1 = a then x else 0) + (if b = a then x else 0) := by
  by_cases h1 : b + 1 = a
  · rw [ite_true_eq h1, ite_true_eq (.inr h1.symm), ite_false_eq (by omega), add_zero]
  · by_cases h2 : b = a
    · rw [ite_false_eq h1, ite_true_eq h2, ite_true_eq (.inl h2.symm), zero_add]
    · rw [ite_false_eq h1, ite_false_eq h2, ite_false_eq (by omega), add_zero]


section WeldedSolidCode

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma weldedHX_mulVec_vecMul_weldedHZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (c : WeldedZCheck V E N → ZMod 2) :
    weldedHX G N hN *ᵥ (c ᵥ* weldedHZ G N hN) = 0 := by
  have hmem : c ᵥ* weldedHZ G N hN ∈ (weldedHZ G N hN).generatedBy :=
    Matrix.mem_generatedBy_iff.mpr ⟨c, rfl⟩
  exact Matrix.mem_checkedBy_iff.mp
    ((Matrix.generatedBy_le_checkedBy_iff.mpr (weldedHX_mul_transpose_weldedHZ G N hN)) hmem)

/-- Step 1 of the 4-step sweep: clear all `.weld` qubits via `.weldX` and `.weldY`. -/
private lemma sweep_step1_weld (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {z : WeldedQubit V E N → ZMod 2} (hz : weldedHX G N hN *ᵥ z = 0)
    (hflux : ∀ v : V, vertexFlux G N v z = 0) :
    ∃ c₁ : WeldedZCheck V E N → ZMod 2,
      weldedHX G N hN *ᵥ (z + c₁ ᵥ* weldedHZ G N hN) = 0 ∧
      ∀ v (i j : Fin N), (z + c₁ ᵥ* weldedHZ G N hN) (.weld v i j) = 0 := by
  let H := weldedHZ G N hN
  let c₁ : WeldedZCheck V E N → ZMod 2 := fun
    | .weldX v i j => ∑ t : Fin N, if i.val < t.val then z (.weld v t j) else 0
    | .weldY v i j =>
      if i.val = 0 then
        ∑ s : Fin N, if j.val < s.val then ∑ t : Fin N, z (.weld v t s) else 0
      else 0
    | _ => 0
  refine ⟨c₁, ?_, ?_⟩
  · rw [Matrix.mulVec_add, hz, weldedHX_mulVec_vecMul_weldedHZ, add_zero]
  · intro v i j
    change z (.weld v i j) + (c₁ ᵥ* H) (.weld v i j) = 0
    rw [Matrix.vecMul, dotProduct, sum_weldedZCheck]
    have h0a : (∑ e : E, ∑ i' : Fin (N - 1), ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
        c₁ (.horiz e i' j' k') * H (.horiz e i' j' k') (.weld v i j)) = 0 := by simp [c₁]
    have h0b : (∑ e : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 3),
        c₁ (.intXZ e i' j' k') * H (.intXZ e i' j' k') (.weld v i j)) = 0 := by simp [c₁]
    have h0c : (∑ e : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 3),
        c₁ (.intYZ e i' j' k') * H (.intYZ e i' j' k') (.weld v i j)) = 0 := by simp [c₁]
    have hWX : (∑ v' : V, ∑ i' : Fin (N - 1), ∑ j' : Fin N,
        c₁ (.weldX v' i' j') * H (.weldX v' i' j') (.weld v i j)) =
        if i.val = 0 then (∑ t : Fin N, z (.weld v t j)) + z (.weld v i j)
        else z (.weld v i j) := by
      simp only [H, weldedHZ_weldX_weld, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single v]
      · have hsp : ∀ i' : Fin (N - 1),
            (∑ j' : Fin N, if v = v ∧ j = j' ∧ (i.val = i'.val ∨ i.val = i'.val + 1)
              then c₁ (.weldX v i' j') else 0) =
            (if i'.val + 1 = i.val then c₁ (.weldX v i' j) else 0) +
            (if i'.val = i.val then c₁ (.weldX v i' j) else 0) := by
          intro i'
          rw [Finset.sum_eq_single j]
          · simp only [true_and]; exact zmod2_ite_or_succ _
          · intro j' _ hj'; simp [Ne.symm hj']
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
        have hL : (∑ i' : Fin (N - 1), if i'.val + 1 = i.val then c₁ (.weldX v i' j) else 0) =
            if 0 < i.val then ∑ t : Fin N, if i.val - 1 < t.val then z (.weld v t j) else 0
            else 0 := by
          by_cases hpos : 0 < i.val
          · rw [ite_true_eq hpos, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
            · simp [c₁, show i.val - 1 + 1 = i.val by omega]
            · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext (by dsimp only; omega))
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [ite_false_eq hpos]
            refine Finset.sum_eq_zero fun i' _ ↦ ite_false_eq (by omega)
        have hR : (∑ i' : Fin (N - 1), if i'.val = i.val then c₁ (.weldX v i' j) else 0) =
            if i.val + 1 < N then ∑ t : Fin N, if i.val < t.val then z (.weld v t j) else 0
            else 0 := by
          by_cases hlt : i.val + 1 < N
          · rw [ite_true_eq hlt, Finset.sum_eq_single ⟨i.val, by omega⟩]
            · simp [c₁]
            · intro i' _ hi'; exact ite_false_eq fun h ↦ hi' (Fin.ext h)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [ite_false_eq hlt]
            refine Finset.sum_eq_zero fun i' _ ↦ ite_false_eq (by omega)
        rw [hL, hR]
        exact zmod2_suffix_diff (fun t ↦ z (.weld v t j)) i
      · intro v' _ hv'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hv']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hWY : (∑ v' : V, ∑ i' : Fin N, ∑ j' : Fin (N - 1),
        c₁ (.weldY v' i' j') * H (.weldY v' i' j') (.weld v i j)) =
        if i.val = 0 then ∑ t : Fin N, z (.weld v t j) else 0 := by
      simp only [H, weldedHZ_weldY_weld, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single i]
        · by_cases hi0 : i.val = 0
          · rw [ite_true_eq hi0]
            have hsp : ∀ j' : Fin (N - 1),
                (if v = v ∧ i = i ∧ (j.val = j'.val ∨ j.val = j'.val + 1)
                  then c₁ (.weldY v i j') else 0) =
                (if j'.val + 1 = j.val then c₁ (.weldY v i j') else 0) +
                (if j'.val = j.val then c₁ (.weldY v i j') else 0) := by
              intro j'
              simp only [true_and]; exact zmod2_ite_or_succ _
            rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
            let colSum : Fin N → ZMod 2 := fun s ↦ ∑ t : Fin N, z (.weld v t s)
            have hL : (∑ j' : Fin (N - 1), if j'.val + 1 = j.val then c₁ (.weldY v i j') else 0) =
                if 0 < j.val then ∑ s : Fin N, if j.val - 1 < s.val then colSum s else 0
                else 0 := by
              by_cases hpos : 0 < j.val
              · rw [ite_true_eq hpos, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
                · simp [c₁, hi0, colSum, show j.val - 1 + 1 = j.val by omega]
                · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext (by dsimp only; omega))
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [ite_false_eq hpos]
                refine Finset.sum_eq_zero fun j' _ ↦ ite_false_eq (by omega)
            have hR : (∑ j' : Fin (N - 1), if j'.val = j.val then c₁ (.weldY v i j') else 0) =
                if j.val + 1 < N then ∑ s : Fin N, if j.val < s.val then colSum s else 0
                else 0 := by
              by_cases hlt : j.val + 1 < N
              · rw [ite_true_eq hlt, Finset.sum_eq_single ⟨j.val, by omega⟩]
                · simp [c₁, hi0, colSum]
                · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext h)
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [ite_false_eq hlt]
                refine Finset.sum_eq_zero fun j' _ ↦ ite_false_eq (by omega)
            rw [hL, hR, zmod2_suffix_diff colSum j]
            have htot : (∑ s : Fin N, colSum s) = 0 := by
              simp only [colSum]; rw [Finset.sum_comm]; exact hflux v
            rw [htot, zero_add, ite_self]
          · rw [ite_false_eq hi0]
            refine Finset.sum_eq_zero fun j' _ ↦ by simp [c₁, hi0]
        · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro v' _ hv'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hv']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h0a, h0b, h0c, hWX, hWY]
    by_cases hi0 : i.val = 0
    · rw [ite_true_eq hi0, ite_true_eq hi0]
      have h1 : ∀ a b : ZMod 2, a + (0 + 0 + 0 + (b + a) + b) = (a + a) + (b + b) :=
        fun _ _ ↦ by ring
      rw [h1, zmod2_add_self, zmod2_add_self, add_zero]
    · rw [ite_false_eq hi0, ite_false_eq hi0]
      have h1 : ∀ a : ZMod 2, a + (0 + 0 + 0 + a + 0) = a + a := fun _ ↦ by ring
      rw [h1, zmod2_add_self]

/-- Step 2 of the 4-step sweep: push all `.bulkX` and `.bulkY` qubits to the top interior layer. -/
private lemma sweep_step2_push_bulk (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {z₁ : WeldedQubit V E N → ZMod 2} (hz₁_ker : weldedHX G N hN *ᵥ z₁ = 0)
    (hz₁_weld : ∀ v (i j : Fin N), z₁ (.weld v i j) = 0) :
    ∃ c₂ : WeldedZCheck V E N → ZMod 2,
      let z₂ := z₁ + c₂ ᵥ* weldedHZ G N hN
      weldedHX G N hN *ᵥ z₂ = 0 ∧
      (∀ v (i j : Fin N), z₂ (.weld v i j) = 0) ∧
      (∀ e (i : Fin (N - 1)) (j : Fin N) (m : Fin (N - 2)),
        m.val < N - 3 → z₂ (.bulkX e i j m) = 0) ∧
      (∀ e (i : Fin N) (j : Fin (N - 1)) (m : Fin (N - 2)),
        m.val < N - 3 → z₂ (.bulkY e i j m) = 0) := by
  let H := weldedHZ G N hN
  let c₂ : WeldedZCheck V E N → ZMod 2 := fun
    | .intXZ e i j k => ∑ m : Fin (N - 2), if m.val ≤ k.val then z₁ (.bulkX e i j m) else 0
    | .intYZ e i j k => ∑ m : Fin (N - 2), if m.val ≤ k.val then z₁ (.bulkY e i j m) else 0
    | _ => 0
  refine ⟨c₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_add, hz₁_ker, weldedHX_mulVec_vecMul_weldedHZ, add_zero]
  · intro v i j
    change z₁ (.weld v i j) + (c₂ ᵥ* H) (.weld v i j) = 0
    rw [hz₁_weld, zero_add, Matrix.vecMul, dotProduct, sum_weldedZCheck]
    simp [c₂, H, weldedHZ_intXZ_weld, weldedHZ_intYZ_weld]
  · intro e i j m hm
    change z₁ (.bulkX e i j m) + (c₂ ᵥ* H) (.bulkX e i j m) = 0
    rw [Matrix.vecMul, dotProduct, sum_weldedZCheck]
    have h0a : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
        c₂ (.horiz e' i' j' k') * H (.horiz e' i' j' k') (.bulkX e i j m)) = 0 := by simp [c₂]
    have h0c : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 3),
        c₂ (.intYZ e' i' j' k') * H (.intYZ e' i' j' k') (.bulkX e i j m)) = 0 := by
      simp [H, weldedHZ_intYZ_bulkX]
    have h0d : (∑ v' : V, ∑ i' : Fin (N - 1), ∑ j' : Fin N,
        c₂ (.weldX v' i' j') * H (.weldX v' i' j') (.bulkX e i j m)) = 0 := by simp [c₂]
    have h0e : (∑ v' : V, ∑ i' : Fin N, ∑ j' : Fin (N - 1),
        c₂ (.weldY v' i' j') * H (.weldY v' i' j') (.bulkX e i j m)) = 0 := by simp [c₂]
    have hIX : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 3),
        c₂ (.intXZ e' i' j' k') * H (.intXZ e' i' j' k') (.bulkX e i j m)) =
        z₁ (.bulkX e i j m) := by
      simp only [H, weldedHZ_intXZ_bulkX, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single e]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · have hsp : ∀ k' : Fin (N - 3),
                (if e = e ∧ i = i ∧ j = j ∧ (m.val = k'.val ∨ m.val = k'.val + 1)
                  then c₂ (.intXZ e i j k') else 0) =
                (if k'.val + 1 = m.val then c₂ (.intXZ e i j k') else 0) +
                (if k'.val = m.val then c₂ (.intXZ e i j k') else 0) := by
              intro k'
              simp only [true_and]; exact zmod2_ite_or_succ _
            rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
            have hL : (∑ k' : Fin (N - 3), if k'.val + 1 = m.val then c₂ (.intXZ e i j k') else 0) =
                if 0 < m.val then
                  ∑ r : Fin (N - 2), if r.val ≤ m.val - 1 then z₁ (.bulkX e i j r) else 0
                else 0 := by
              by_cases hpos : 0 < m.val
              · rw [ite_true_eq hpos, Finset.sum_eq_single ⟨m.val - 1, by omega⟩]
                · simp [c₂, show m.val - 1 + 1 = m.val by omega]
                · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext (by dsimp only; omega))
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [ite_false_eq hpos]
                refine Finset.sum_eq_zero fun k' _ ↦ ite_false_eq (by omega)
            have hR : (∑ k' : Fin (N - 3), if k'.val = m.val then c₂ (.intXZ e i j k') else 0) =
                ∑ r : Fin (N - 2), if r.val ≤ m.val then z₁ (.bulkX e i j r) else 0 := by
              rw [Finset.sum_eq_single ⟨m.val, hm⟩]
              · simp [c₂]
              · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h)
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hL, hR]
            exact zmod2_prefix_diff (fun r ↦ z₁ (.bulkX e i j r)) m
          · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hj']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm he']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h0a, hIX, h0c, h0d, h0e]; simp [zmod2_add_self]
  · intro e i j m hm
    change z₁ (.bulkY e i j m) + (c₂ ᵥ* H) (.bulkY e i j m) = 0
    rw [Matrix.vecMul, dotProduct, sum_weldedZCheck]
    have h0a : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
        c₂ (.horiz e' i' j' k') * H (.horiz e' i' j' k') (.bulkY e i j m)) = 0 := by simp [c₂]
    have h0b : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 3),
        c₂ (.intXZ e' i' j' k') * H (.intXZ e' i' j' k') (.bulkY e i j m)) = 0 := by
      simp [H, weldedHZ_intXZ_bulkY]
    have h0d : (∑ v' : V, ∑ i' : Fin (N - 1), ∑ j' : Fin N,
        c₂ (.weldX v' i' j') * H (.weldX v' i' j') (.bulkY e i j m)) = 0 := by simp [c₂]
    have h0e : (∑ v' : V, ∑ i' : Fin N, ∑ j' : Fin (N - 1),
        c₂ (.weldY v' i' j') * H (.weldY v' i' j') (.bulkY e i j m)) = 0 := by simp [c₂]
    have hIY : (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 3),
        c₂ (.intYZ e' i' j' k') * H (.intYZ e' i' j' k') (.bulkY e i j m)) =
        z₁ (.bulkY e i j m) := by
      simp only [H, weldedHZ_intYZ_bulkY, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single e]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · have hsp : ∀ k' : Fin (N - 3),
                (if e = e ∧ i = i ∧ j = j ∧ (m.val = k'.val ∨ m.val = k'.val + 1)
                  then c₂ (.intYZ e i j k') else 0) =
                (if k'.val + 1 = m.val then c₂ (.intYZ e i j k') else 0) +
                (if k'.val = m.val then c₂ (.intYZ e i j k') else 0) := by
              intro k'
              simp only [true_and]; exact zmod2_ite_or_succ _
            rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
            have hL : (∑ k' : Fin (N - 3), if k'.val + 1 = m.val then c₂ (.intYZ e i j k') else 0) =
                if 0 < m.val then
                  ∑ r : Fin (N - 2), if r.val ≤ m.val - 1 then z₁ (.bulkY e i j r) else 0
                else 0 := by
              by_cases hpos : 0 < m.val
              · rw [ite_true_eq hpos, Finset.sum_eq_single ⟨m.val - 1, by omega⟩]
                · simp [c₂, show m.val - 1 + 1 = m.val by omega]
                · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext (by dsimp only; omega))
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [ite_false_eq hpos]
                refine Finset.sum_eq_zero fun k' _ ↦ ite_false_eq (by omega)
            have hR : (∑ k' : Fin (N - 3), if k'.val = m.val then c₂ (.intYZ e i j k') else 0) =
                ∑ r : Fin (N - 2), if r.val ≤ m.val then z₁ (.bulkY e i j r) else 0 := by
              rw [Finset.sum_eq_single ⟨m.val, hm⟩]
              · simp [c₂]
              · intro k' _ hk'; exact ite_false_eq fun h ↦ hk' (Fin.ext h)
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hL, hR]
            exact zmod2_prefix_diff (fun r ↦ z₁ (.bulkY e i j r)) m
          · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hj']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm he']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h0a, h0b, hIY, h0d, h0e]; simp [zmod2_add_self]

/-- Step 3 of the 4-step sweep: `X`-stars for `k < N - 3` force every `.bulkZ` entry to `0`. -/
private lemma sweep_step3_bulkZ_zero (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {z₂ : WeldedQubit V E N → ZMod 2} (hz₂_ker : weldedHX G N hN *ᵥ z₂ = 0)
    (hz₂_weld : ∀ v (i j : Fin N), z₂ (.weld v i j) = 0)
    (hz₂_bulkX_lt : ∀ e (i : Fin (N - 1)) (j : Fin N) (m : Fin (N - 2)),
      m.val < N - 3 → z₂ (.bulkX e i j m) = 0)
    (hz₂_bulkY_lt : ∀ e (i : Fin N) (j : Fin (N - 1)) (m : Fin (N - 2)),
      m.val < N - 3 → z₂ (.bulkY e i j m) = 0) :
    ∀ e (i j : Fin N) (k : Fin (N - 3)), z₂ (.bulkZ e i j k) = 0 := by
  intro e i j k
  have hind : ∀ m (hm : m < N - 3), z₂ (.bulkZ e i j ⟨m, hm⟩) = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hs := congrFun hz₂_ker ⟨e, i, j, ⟨0, by omega⟩⟩
      rw [weldedHX_mulVec_apply, Pi.zero_apply] at hs
      have hlow : z₂ (zEdgeQubit G N hN e i j ⟨0, by omega⟩) = 0 := by
        rw [zEdgeQubit_zero]; exact hz₂_weld _ _ _
      have hhi : zEdgeQubit G N hN e i j ⟨1, by omega⟩ = .bulkZ e i j ⟨0, hm⟩ :=
        zEdgeQubit_interior G N hN e i j ⟨0, hm⟩
      have hX1 : (if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j ⟨0, by omega⟩)
          else 0) = 0 := by split_ifs <;> [exact hz₂_bulkX_lt _ _ _ _ hm; rfl]
      have hX2 : (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j ⟨0, by omega⟩)
          else 0) = 0 := by split_ifs <;> [exact hz₂_bulkX_lt _ _ _ _ hm; rfl]
      have hY1 : (if h : 0 < j.val then z₂ (.bulkY e i ⟨j.val - 1, by omega⟩ ⟨0, by omega⟩)
          else 0) = 0 := by split_ifs <;> [exact hz₂_bulkY_lt _ _ _ _ hm; rfl]
      have hY2 : (if h : j.val + 1 < N then z₂ (.bulkY e i ⟨j.val, by omega⟩ ⟨0, by omega⟩)
          else 0) = 0 := by split_ifs <;> [exact hz₂_bulkY_lt _ _ _ _ hm; rfl]
      rw [hlow, hhi, hX1, hX2, hY1, hY2] at hs
      simpa using hs
    | succ m ih =>
      intro hm
      have hm' : m < N - 3 := by omega
      have hs := congrFun hz₂_ker ⟨e, i, j, ⟨m + 1, by omega⟩⟩
      rw [weldedHX_mulVec_apply, Pi.zero_apply] at hs
      have hlow : z₂ (zEdgeQubit G N hN e i j ⟨m + 1, by omega⟩) = 0 := by
        rw [zEdgeQubit_interior G N hN e i j ⟨m, hm'⟩]; exact ih hm'
      have hhi : zEdgeQubit G N hN e i j ⟨m + 1 + 1, by omega⟩ = .bulkZ e i j ⟨m + 1, hm⟩ :=
        zEdgeQubit_interior G N hN e i j ⟨m + 1, hm⟩
      have hX1 : (if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j ⟨m + 1, by omega⟩)
          else 0) = 0 := by split_ifs <;> [exact hz₂_bulkX_lt _ _ _ _ hm; rfl]
      have hX2 : (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j ⟨m + 1, by omega⟩)
          else 0) = 0 := by split_ifs <;> [exact hz₂_bulkX_lt _ _ _ _ hm; rfl]
      have hY1 : (if h : 0 < j.val then z₂ (.bulkY e i ⟨j.val - 1, by omega⟩ ⟨m + 1, by omega⟩)
          else 0) = 0 := by split_ifs <;> [exact hz₂_bulkY_lt _ _ _ _ hm; rfl]
      have hY2 : (if h : j.val + 1 < N then z₂ (.bulkY e i ⟨j.val, by omega⟩ ⟨m + 1, by omega⟩)
          else 0) = 0 := by split_ifs <;> [exact hz₂_bulkY_lt _ _ _ _ hm; rfl]
      rw [hlow, hhi, hX1, hX2, hY1, hY2] at hs
      simpa using hs
  exact hind k.val k.isLt

/-- Step 4 of the 4-step sweep: clear the remaining 2D cycle on layer `N - 3` via `.horiz`. -/
private lemma sweep_step4_top_layer (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {z₂ : WeldedQubit V E N → ZMod 2} (hz₂_ker : weldedHX G N hN *ᵥ z₂ = 0)
    (hz₂_weld : ∀ v (i j : Fin N), z₂ (.weld v i j) = 0)
    (hz₂_bulkX_lt : ∀ e (i : Fin (N - 1)) (j : Fin N) (m : Fin (N - 2)),
      m.val < N - 3 → z₂ (.bulkX e i j m) = 0)
    (hz₂_bulkY_lt : ∀ e (i : Fin N) (j : Fin (N - 1)) (m : Fin (N - 2)),
      m.val < N - 3 → z₂ (.bulkY e i j m) = 0)
    (hz₂_bulkZ : ∀ e (i j : Fin N) (k : Fin (N - 3)), z₂ (.bulkZ e i j k) = 0) :
    ∃ c₃ : WeldedZCheck V E N → ZMod 2, z₂ + c₃ ᵥ* weldedHZ G N hN = 0 := by
  let H := weldedHZ G N hN
  let k_top : Fin (N - 2) := ⟨N - 3, by omega⟩
  have hz₂_top_div : ∀ e (i j : Fin N),
      ((if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j k_top) else 0) +
       (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j k_top) else 0)) +
      ((if h : 0 < j.val then z₂ (.bulkY e i ⟨j.val - 1, by omega⟩ k_top) else 0) +
       (if h : j.val + 1 < N then z₂ (.bulkY e i ⟨j.val, by omega⟩ k_top) else 0)) = 0 := by
    intro e i j
    have hs := congrFun hz₂_ker ⟨e, i, j, k_top⟩
    rw [weldedHX_mulVec_apply, Pi.zero_apply] at hs
    have hz₂_zEdge : ∀ t : Fin (N - 1), z₂ (zEdgeQubit G N hN e i j t) = 0 := by
      intro t
      by_cases h0 : t.val = 0
      · rw [show t = ⟨0, by omega⟩ from Fin.ext h0, zEdgeQubit_zero]; exact hz₂_weld _ _ _
      · by_cases htop : t.val = N - 2
        · rw [show t = ⟨N - 2, by omega⟩ from Fin.ext htop, zEdgeQubit_last]; exact hz₂_weld _ _ _
        · rw [show t = ⟨(t.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp only; omega),
            zEdgeQubit_interior G N hN e i j ⟨t.val - 1, by omega⟩]
          exact hz₂_bulkZ _ _ _ _
    rw [hz₂_zEdge, hz₂_zEdge, zero_add, zero_add] at hs
    have hre : ∀ a b c d : ZMod 2, (a + b) + (c + d) = a + b + c + d := fun _ _ _ _ ↦ by ring
    rw [hre]; exact hs
  have hz₂_bulkX_colsum : ∀ e (i₀ : Fin (N - 1)),
      (∑ j : Fin N, z₂ (.bulkX e i₀ j k_top)) = 0 := by
    intro e i₀
    have hsum : (∑ i : Fin N, if i.val ≤ i₀.val then
        ∑ j : Fin N,
          (((if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j k_top) else 0) +
            (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j k_top) else 0)) +
           ((if h : 0 < j.val then z₂ (.bulkY e i ⟨j.val - 1, by omega⟩ k_top) else 0) +
            (if h : j.val + 1 < N then z₂ (.bulkY e i ⟨j.val, by omega⟩ k_top) else 0)))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hle : i.val ≤ i₀.val
      · rw [ite_true_eq hle]
        exact Finset.sum_eq_zero fun j _ ↦ hz₂_top_div e i j
      · exact ite_false_eq hle
    have hdropY : ∀ i : Fin N,
        (∑ j : Fin N,
          (((if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j k_top) else 0) +
            (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j k_top) else 0)) +
           ((if h : 0 < j.val then z₂ (.bulkY e i ⟨j.val - 1, by omega⟩ k_top) else 0) +
            (if h : j.val + 1 < N then z₂ (.bulkY e i ⟨j.val, by omega⟩ k_top) else 0)))) =
        ∑ j : Fin N,
          ((if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j k_top) else 0) +
           (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j k_top) else 0)) := by
      intro i
      rw [Finset.sum_add_distrib, zmod2_sum_adj_pair (fun j' ↦ z₂ (.bulkY e i j' k_top)), add_zero]
    simp_rw [hdropY] at hsum
    have hpush : (∑ i : Fin N, if i.val ≤ i₀.val then
        ∑ j : Fin N,
          ((if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j k_top) else 0) +
           (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j k_top) else 0))
        else 0) =
        ∑ j : Fin N, ∑ i : Fin N, if i.val ≤ i₀.val then
          ((if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j k_top) else 0) +
           (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j k_top) else 0))
        else 0 := by
      have hif : ∀ i : Fin N,
          (if i.val ≤ i₀.val then
            ∑ j : Fin N,
              ((if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j k_top) else 0) +
               (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j k_top) else 0))
          else 0) =
          ∑ j : Fin N, if i.val ≤ i₀.val then
            ((if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j k_top) else 0) +
             (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j k_top) else 0))
          else 0 := fun i ↦ by by_cases h : i.val ≤ i₀.val <;> simp [h]
      simp_rw [hif]
      exact Finset.sum_comm
    rw [hpush] at hsum
    have htele : ∀ j : Fin N,
        (∑ i : Fin N, if i.val ≤ i₀.val then
          ((if h : 0 < i.val then z₂ (.bulkX e ⟨i.val - 1, by omega⟩ j k_top) else 0) +
           (if h : i.val + 1 < N then z₂ (.bulkX e ⟨i.val, by omega⟩ j k_top) else 0))
        else 0) = z₂ (.bulkX e i₀ j k_top) :=
      fun j ↦ zmod2_sum_adj_prefix (fun i' ↦ z₂ (.bulkX e i' j k_top)) i₀
    simp_rw [htele] at hsum
    exact hsum
  let c₃ : WeldedZCheck V E N → ZMod 2 := fun
    | .horiz e i j k =>
      if k = k_top then ∑ s : Fin N, if j.val < s.val then z₂ (.bulkX e i s k_top) else 0 else 0
    | _ => 0
  let z₃ : WeldedQubit V E N → ZMod 2 := z₂ + c₃ ᵥ* H
  have hz₃_ker : weldedHX G N hN *ᵥ z₃ = 0 := by
    rw [Matrix.mulVec_add, hz₂_ker, weldedHX_mulVec_vecMul_weldedHZ, add_zero]
  have hz₃_weld : ∀ v (i j : Fin N), z₃ (.weld v i j) = 0 := by
    intro v i j
    change z₂ (.weld v i j) + (c₃ ᵥ* H) (.weld v i j) = 0
    rw [hz₂_weld, zero_add, Matrix.vecMul, dotProduct, sum_weldedZCheck]
    simp [c₃, H, weldedHZ_horiz_weld]
  have hz₃_bulkZ : ∀ e (i j : Fin N) (k : Fin (N - 3)), z₃ (.bulkZ e i j k) = 0 := by
    intro e i j k
    change z₂ (.bulkZ e i j k) + (c₃ ᵥ* H) (.bulkZ e i j k) = 0
    rw [hz₂_bulkZ, zero_add, Matrix.vecMul, dotProduct, sum_weldedZCheck]
    simp [c₃, H, weldedHZ_horiz_bulkZ]
  have hz₃_bulkX : ∀ e (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 2)),
      z₃ (.bulkX e i j k) = 0 := by
    intro e i j k
    change z₂ (.bulkX e i j k) + (c₃ ᵥ* H) (.bulkX e i j k) = 0
    rw [Matrix.vecMul, dotProduct, sum_weldedZCheck]
    have hrest :
        (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin N, ∑ k' : Fin (N - 3),
          c₃ (.intXZ e' i' j' k') * H (.intXZ e' i' j' k') (.bulkX e i j k)) = 0 ∧
        (∑ e' : E, ∑ i' : Fin N, ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 3),
          c₃ (.intYZ e' i' j' k') * H (.intYZ e' i' j' k') (.bulkX e i j k)) = 0 ∧
        (∑ v' : V, ∑ i' : Fin (N - 1), ∑ j' : Fin N,
          c₃ (.weldX v' i' j') * H (.weldX v' i' j') (.bulkX e i j k)) = 0 ∧
        (∑ v' : V, ∑ i' : Fin N, ∑ j' : Fin (N - 1),
          c₃ (.weldY v' i' j') * H (.weldY v' i' j') (.bulkX e i j k)) = 0 := by
      refine ⟨by simp [c₃], by simp [c₃], by simp [c₃], by simp [c₃]⟩
    rw [hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2]
    by_cases hkt : k = k_top
    · subst hkt
      have hH_sum : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
          c₃ (.horiz e' i' j' k') * H (.horiz e' i' j' k') (.bulkX e i j k_top)) =
          z₂ (.bulkX e i j k_top) := by
        simp only [H, weldedHZ_horiz_bulkX, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single e]
        · rw [Finset.sum_eq_single i]
          · have hsp : ∀ j' : Fin (N - 1),
                (∑ k' : Fin (N - 2),
                  if e = e ∧ i = i ∧ k_top = k' ∧ (j.val = j'.val ∨ j.val = j'.val + 1)
                  then c₃ (.horiz e i j' k') else 0) =
                (if j'.val + 1 = j.val then c₃ (.horiz e i j' k_top) else 0) +
                (if j'.val = j.val then c₃ (.horiz e i j' k_top) else 0) := by
              intro j'
              rw [Finset.sum_eq_single k_top]
              · simp only [true_and]; exact zmod2_ite_or_succ _
              · intro k' _ hk'; simp [Ne.symm hk']
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [Finset.sum_congr rfl fun _ _ ↦ hsp _, Finset.sum_add_distrib]
            have hL : (∑ j' : Fin (N - 1),
                if j'.val + 1 = j.val then c₃ (.horiz e i j' k_top) else 0) =
                if 0 < j.val then ∑ s : Fin N, if j.val - 1 < s.val then z₂ (.bulkX e i s k_top)
                else 0 else 0 := by
              by_cases hpos : 0 < j.val
              · rw [ite_true_eq hpos, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
                · simp [c₃, show j.val - 1 + 1 = j.val by omega]
                · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext (by dsimp only; omega))
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [ite_false_eq hpos]
                refine Finset.sum_eq_zero fun j' _ ↦ ite_false_eq (by omega)
            have hR : (∑ j' : Fin (N - 1),
                if j'.val = j.val then c₃ (.horiz e i j' k_top) else 0) =
                if j.val + 1 < N then ∑ s : Fin N, if j.val < s.val then z₂ (.bulkX e i s k_top)
                else 0 else 0 := by
              by_cases hlt : j.val + 1 < N
              · rw [ite_true_eq hlt, Finset.sum_eq_single ⟨j.val, by omega⟩]
                · simp [c₃]
                · intro j' _ hj'; exact ite_false_eq fun h ↦ hj' (Fin.ext h)
                · intro h; exact (h (Finset.mem_univ _)).elim
              · rw [ite_false_eq hlt]
                refine Finset.sum_eq_zero fun j' _ ↦ ite_false_eq (by omega)
            rw [hL, hR, zmod2_suffix_diff (fun s ↦ z₂ (.bulkX e i s k_top)) j,
              hz₂_bulkX_colsum e i, zero_add, ite_self]
          · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi']
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro e' _ he'; refine Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm he']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hH_sum]; simp [zmod2_add_self]
    · have hlt : k.val < N - 3 := by
        have hklt := k.isLt; have hne : k.val ≠ N - 3 := fun hv ↦ hkt (Fin.ext hv); omega
      rw [hz₂_bulkX_lt e i j k hlt]
      have hH0 : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
          c₃ (.horiz e' i' j' k') * H (.horiz e' i' j' k') (.bulkX e i j k)) = 0 := by
        refine Finset.sum_eq_zero fun e' _ ↦ Finset.sum_eq_zero fun i' _ ↦
          Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
        by_cases hk' : k' = k_top
        · subst hk'; simp [H, weldedHZ_horiz_bulkX, hkt]
        · simp [c₃, hk']
      rw [hH0]; simp
  have hz₃_bulkY : ∀ e (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 2)),
      z₃ (.bulkY e i j k) = 0 := by
    intro e i j k
    have hz₃_zEdge : ∀ (j' : Fin N) (t : Fin (N - 1)), z₃ (zEdgeQubit G N hN e i j' t) = 0 := by
      intro j' t
      by_cases h0 : t.val = 0
      · rw [show t = ⟨0, by omega⟩ from Fin.ext h0, zEdgeQubit_zero]; exact hz₃_weld _ _ _
      · by_cases htop : t.val = N - 2
        · rw [show t = ⟨N - 2, by omega⟩ from Fin.ext htop, zEdgeQubit_last]; exact hz₃_weld _ _ _
        · rw [show t = ⟨(t.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp only; omega),
            zEdgeQubit_interior G N hN e i j' ⟨t.val - 1, by omega⟩]
          exact hz₃_bulkZ _ _ _ _
    by_cases hkt : k = k_top
    · subst hkt
      have hind : ∀ m (hm : m < N - 1), z₃ (.bulkY e i ⟨m, hm⟩ k_top) = 0 := by
        intro m
        induction m with
        | zero =>
          intro hm
          have hs := congrFun hz₃_ker ⟨e, i, ⟨0, by omega⟩, k_top⟩
          rw [weldedHX_mulVec_apply, Pi.zero_apply] at hs
          have hX1 : (if h : 0 < i.val then z₃ (.bulkX e ⟨i.val - 1, by omega⟩ ⟨0, by omega⟩ k_top)
              else 0) = 0 := by split_ifs <;> [exact hz₃_bulkX _ _ _ _; rfl]
          have hX2 : (if h : i.val + 1 < N then z₃ (.bulkX e ⟨i.val, by omega⟩ ⟨0, by omega⟩ k_top)
              else 0) = 0 := by split_ifs <;> [exact hz₃_bulkX _ _ _ _; rfl]
          rw [hz₃_zEdge, hz₃_zEdge, hX1, hX2] at hs
          simp only [lt_self_iff_false, ↓reduceDIte, show (0 : ℕ) + 1 < N by omega,
            add_zero, zero_add] at hs
          exact hs
        | succ m ih =>
          intro hm
          let jm : Fin N := ⟨m + 1, by omega⟩
          have hs := congrFun hz₃_ker ⟨e, i, jm, k_top⟩
          rw [weldedHX_mulVec_apply, Pi.zero_apply] at hs
          have hX1 : (if h : 0 < i.val then z₃ (.bulkX e ⟨i.val - 1, by omega⟩ jm k_top)
              else 0) = 0 := by split_ifs <;> [exact hz₃_bulkX _ _ _ _; rfl]
          have hX2 : (if h : i.val + 1 < N then z₃ (.bulkX e ⟨i.val, by omega⟩ jm k_top)
              else 0) = 0 := by split_ifs <;> [exact hz₃_bulkX _ _ _ _; rfl]
          rw [hz₃_zEdge, hz₃_zEdge, hX1, hX2] at hs
          have hlt : jm.val + 1 < N := by dsimp only [jm]; omega
          have hpos : 0 < jm.val := by dsimp only [jm]; omega
          have hprev : z₃ (.bulkY e i ⟨jm.val - 1, by omega⟩ k_top) = 0 := by
            have heq : (⟨jm.val - 1, by omega⟩ : Fin (N - 1)) = ⟨m, by omega⟩ :=
              Fin.ext (by dsimp only [jm]; omega)
            rw [heq]; exact ih (by omega)
          have hcur : (⟨jm.val, by omega⟩ : Fin (N - 1)) = ⟨m + 1, hm⟩ := Fin.ext rfl
          rw [dite_true_eq hpos, dite_true_eq hlt, hprev, hcur] at hs
          simpa using hs
      exact hind j.val j.isLt
    · change z₂ (.bulkY e i j k) + (c₃ ᵥ* H) (.bulkY e i j k) = 0
      have hlt : k.val < N - 3 := by
        have hklt := k.isLt; have hne : k.val ≠ N - 3 := fun hv ↦ hkt (Fin.ext hv); omega
      rw [hz₂_bulkY_lt e i j k hlt, zero_add, Matrix.vecMul, dotProduct, sum_weldedZCheck]
      have hH0 : (∑ e' : E, ∑ i' : Fin (N - 1), ∑ j' : Fin (N - 1), ∑ k' : Fin (N - 2),
          c₃ (.horiz e' i' j' k') * H (.horiz e' i' j' k') (.bulkY e i j k)) = 0 := by
        refine Finset.sum_eq_zero fun e' _ ↦ Finset.sum_eq_zero fun i' _ ↦
          Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
        by_cases hk' : k' = k_top
        · subst hk'; simp [H, weldedHZ_horiz_bulkY, hkt]
        · simp [c₃, hk']
      rw [hH0]; simp [c₃]
  refine ⟨c₃, ?_⟩
  ext q
  cases q with
  | weld v i j => exact hz₃_weld v i j
  | bulkZ e i j k => exact hz₃_bulkZ e i j k
  | bulkX e i j k => exact hz₃_bulkX e i j k
  | bulkY e i j k => exact hz₃_bulkY e i j k

/-- **Closed-Form 4-Step Sweeping Theorem**: Every $z \in \ker(\mathrm{weldedHX})$ with zero
vertex flux on every weld surface $W_v$ lies in the $Z$-stabilizer row space
`(weldedHZ G N hN).generatedBy`. -/
theorem mem_generatedBy_weldedHZ_of_ker_hX_of_flux_zero (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {z : WeldedQubit V E N → ZMod 2} (hz : weldedHX G N hN *ᵥ z = 0)
    (hflux : ∀ v : V, vertexFlux G N v z = 0) :
    z ∈ (weldedHZ G N hN).generatedBy := by
  obtain ⟨c₁, hz₁_ker, hz₁_weld⟩ := sweep_step1_weld G N hN hz hflux
  obtain ⟨c₂, hz₂_ker, hz₂_weld, hz₂_bX, hz₂_bY⟩ := sweep_step2_push_bulk G N hN hz₁_ker hz₁_weld
  have hz₂_bZ := sweep_step3_bulkZ_zero G N hN hz₂_ker hz₂_weld hz₂_bX hz₂_bY
  obtain ⟨c₃, hz₃_zero⟩ := sweep_step4_top_layer G N hN hz₂_ker hz₂_weld hz₂_bX hz₂_bY hz₂_bZ
  refine Matrix.mem_generatedBy_iff.mpr ⟨c₁ + c₂ + c₃, ?_⟩
  ext q
  have hq := congrFun hz₃_zero q
  simp only [Pi.add_apply, Pi.zero_apply] at hq
  rw [Matrix.add_vecMul, Matrix.add_vecMul]
  simp only [Pi.add_apply]
  have hstep : ∀ a b : ZMod 2, a + b = 0 → b = a := fun a b h ↦
    ((zmod2_eq_iff_add_eq_zero b a).mpr (by rw [add_comm]; exact h))
  exact hstep _ _ (by rw [← hq]; ring)

/-- Exact classification of $Z$-stabilizers inside $\ker(\mathrm{weldedHX})$:
`z ∈ (weldedHZ G N hN).generatedBy ↔ ∀ v, vertexFlux G N v z = 0`. -/
theorem mem_generatedBy_weldedHZ_iff (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {z : WeldedQubit V E N → ZMod 2} (hz : weldedHX G N hN *ᵥ z = 0) :
    z ∈ (weldedHZ G N hN).generatedBy ↔ ∀ v : V, vertexFlux G N v z = 0 := by
  constructor
  · intro hmem v
    obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp hmem
    have hdot : logicalX G N v ⬝ᵥ (c ᵥ* weldedHZ G N hN) = 0 := by
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, logicalX_mem_ker_hZ, dotProduct_zero]
    have hflux_eq : vertexFlux G N v (c ᵥ* weldedHZ G N hN) =
        logicalX G N v ⬝ᵥ (c ᵥ* weldedHZ G N hN) := by
      rw [dotProduct, sum_weldedQubit]
      have hW : (∑ v' : V, ∑ i' : Fin N, ∑ j' : Fin N,
          logicalX G N v (.weld v' i' j') * (c ᵥ* weldedHZ G N hN) (.weld v' i' j')) =
          vertexFlux G N v (c ᵥ* weldedHZ G N hN) := by
        simp only [logicalX_weld, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single v]
        · simp [vertexFlux_eq]
        · intro v' _ hv'; refine Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by simp [hv']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hW]; simp [logicalX_bulkZ, logicalX_bulkX, logicalX_bulkY]
    rw [hflux_eq, hdot]
  · exact mem_generatedBy_weldedHZ_of_ker_hX_of_flux_zero G N hN hz

/-! ### 5. Exact Code Parameters: $k = 1$, $d_Z = |V| + |E|(N - 3)$, $d_X = N^2$ -/

/-- Every connected graph-welded solid code $\mathcal{W}(G, N)$ encodes exactly $k = 1$ logical
qubit (`main.tex:110, 120, 134`). -/
theorem numLogicalQubits_weldedSolidCSS (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    (weldedSolidCSS G N hN).toStabilizerCode.numLogicalQubits = 1 := by
  let C := weldedSolidCSS G N hN
  have hCX : C.hX = weldedHX G N hN := hX_weldedSolidCSS G N hN
  have hCZ : C.hZ = weldedHZ G N hN := hZ_weldedSolidCSS G N hN
  let v₀ : V := G.nonempty_V.some
  let i₀ : Fin N := ⟨0, by omega⟩
  let fluxMap : C.hX.checkedBy →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z ↦ vertexFlux G N v₀ z.1
      map_add' := fun z₁ z₂ ↦ vertexFlux_add G N v₀ z₁.1 z₂.1
      map_smul' := fun r z ↦ by
        rcases zmod2_cases r with rfl | rfl
        · simp [vertexFlux_zero]
        · simp }
  have hrange : LinearMap.range fluxMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have h1 : (1 : ZMod 2) ∈ LinearMap.range fluxMap :=
      ⟨⟨logicalZ G N i₀ i₀, Matrix.mem_checkedBy_iff.mpr (by
          rw [hCX]; exact logicalZ_mem_ker_hX G N hN i₀ i₀)⟩,
       vertexFlux_logicalZ G N v₀ i₀ i₀⟩
    rcases zmod2_cases r with rfl | rfl
    · exact Submodule.zero_mem _
    · exact h1
  have hker_finrank : Module.finrank (ZMod 2) (LinearMap.ker fluxMap) = C.hZ.rank := by
    have hle : C.hZ.generatedBy ≤ C.hX.checkedBy := Matrix.generatedBy_le_checkedBy_iff.mpr C.orth
    let e : LinearMap.ker fluxMap ≃ₗ[ZMod 2] C.hZ.generatedBy :=
      { toFun := fun z ↦ ⟨z.1.1, by
          have hz : weldedHX G N hN *ᵥ z.1.1 = 0 := by
            rw [← hCX]; exact Matrix.mem_checkedBy_iff.mp z.1.2
          rw [hCZ, mem_generatedBy_weldedHZ_iff G N hN hz]
          intro v
          rw [vertexFlux_const_of_ker_hX G N hN hz v v₀]
          exact LinearMap.mem_ker.mp z.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun z ↦ ⟨⟨z.1, hle z.2⟩, by
          rw [LinearMap.mem_ker]
          have hz : weldedHX G N hN *ᵥ z.1 = 0 := by
            rw [← hCX]; exact Matrix.mem_checkedBy_iff.mp (hle z.2)
          have hzgen : z.1 ∈ (weldedHZ G N hN).generatedBy := by rw [← hCZ]; exact z.2
          exact (mem_generatedBy_weldedHZ_iff G N hN hz).mp hzgen v₀⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Matrix.finrank_generatedBy]
  have hrn := LinearMap.finrank_range_add_finrank_ker fluxMap
  rw [hrange, finrank_top, Module.finrank_self, hker_finrank, Matrix.finrank_checkedBy] at hrn
  rw [C.numLogicalQubits_toStabilizerCode]
  omega

/-- Ground-state (code-subspace) dimension of $\mathcal{W}(G, N)$ is $2^1 = 2$. -/
theorem finrank_codeSubspace_weldedSolidCSS (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    Module.finrank ℂ (weldedSolidCSS G N hN).toStabilizerCode.codeSubspace = 2 := by
  rw [(weldedSolidCSS G N hN).toStabilizerCode.finrank_codeSubspace,
    numLogicalQubits_weldedSolidCSS]
  norm_num

/-- Helper: every vector orthogonal to `H.checkedBy` lies in `H.generatedBy`. -/
private lemma mem_generatedBy_of_forall_checkedBy_dotProduct_eq_zero {ρ ι : Type*}
    [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2))
    {x : ι → ZMod 2} (hx : ∀ z ∈ H.checkedBy, x ⬝ᵥ z = 0) :
    x ∈ H.generatedBy := by
  classical
  let eval : (ι → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) H.checkedBy :=
    { toFun := fun y ↦
        { toFun := fun z ↦ y ⬝ᵥ z.1
          map_add' := fun z₁ z₂ ↦ dotProduct_add y z₁.1 z₂.1
          map_smul' := fun r z ↦ by simp [dotProduct_smul] }
      map_add' := fun y₁ y₂ ↦ by ext z; exact add_dotProduct y₁ y₂ z.1
      map_smul' := fun r y ↦ by ext z; simp [smul_dotProduct] }
  have hle : H.generatedBy ≤ LinearMap.ker eval := by
    intro y hy
    rw [LinearMap.mem_ker]
    ext z
    obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    change (c ᵥ* H) ⬝ᵥ z.1 = 0
    rw [← Matrix.dotProduct_mulVec, Matrix.mem_checkedBy_iff.mp z.2, dotProduct_zero]
  have hsurj : Function.Surjective eval := by
    intro φ
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl H.checkedBy
    let P := Submodule.projectionOnto H.checkedBy K hK
    let φ' : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp P
    refine ⟨fun q ↦ φ' (Pi.single q 1), ?_⟩
    ext z
    change (fun q ↦ φ' (Pi.single q 1)) ⬝ᵥ z.1 = φ z
    have hdecomp : z.1 = ∑ q : ι, z.1 q • Pi.single q (1 : ZMod 2) := by
      ext q'; simp [Pi.single_apply]
    have hphi : φ' z.1 = ∑ q : ι, φ' (Pi.single q 1) * z.1 q := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [dotProduct, ← hphi]
    change φ (P z.1) = φ z
    dsimp only [P]
    rw [Submodule.projectionOnto_apply_left hK]
  have hrange : LinearMap.range eval = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker eval
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, Matrix.finrank_checkedBy,
    Module.finrank_pi] at hrn
  have hrk_le : H.rank ≤ Fintype.card ι := by
    rw [← Matrix.finrank_generatedBy]
    have h := Submodule.finrank_le H.generatedBy
    simpa [Module.finrank_pi] using h
  have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker eval) =
      Module.finrank (ZMod 2) H.generatedBy := by
    rw [Matrix.finrank_generatedBy]; omega
  have heq : H.generatedBy = LinearMap.ker eval := Submodule.eq_of_le_of_finrank_eq hle hker_eq.symm
  rw [heq, LinearMap.mem_ker]
  ext z
  exact hx z.1 z.2

/-- Every nontrivial $X$-logical operator `x ∈ ker weldedHZ \ rowSpan weldedHX` anticommutes with
every canonical $Z$-logical string `logicalZ i j`. -/
theorem dotProduct_logicalZ_eq_one_of_nontrivial_X (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {x : WeldedQubit V E N → ZMod 2}
    (hker : weldedHZ G N hN *ᵥ x = 0) (hnot : x ∉ (weldedHX G N hN).generatedBy) (i j : Fin N) :
    x ⬝ᵥ logicalZ G N i j = 1 := by
  rcases zmod2_cases (x ⬝ᵥ logicalZ G N i j) with h0 | h1
  · exfalso; apply hnot
    refine mem_generatedBy_of_forall_checkedBy_dotProduct_eq_zero (weldedHX G N hN) fun z hz ↦ ?_
    have hzker := Matrix.mem_checkedBy_iff.mp hz
    let v₀ : V := G.nonempty_V.some
    let c : ZMod 2 := vertexFlux G N v₀ z
    let z' : WeldedQubit V E N → ZMod 2 := z + c • logicalZ G N i j
    have hz'_ker : weldedHX G N hN *ᵥ z' = 0 := by
      rw [Matrix.mulVec_add, hzker, Matrix.mulVec_smul, logicalZ_mem_ker_hX, smul_zero, add_zero]
    have hz'_flux : ∀ v : V, vertexFlux G N v z' = 0 := by
      intro v
      rw [vertexFlux_const_of_ker_hX G N hN hz'_ker v v₀]
      change vertexFlux G N v₀ (z + c • logicalZ G N i j) = 0
      rw [vertexFlux_add]
      rcases zmod2_cases c with hc | hc
      · simp [hc, vertexFlux_zero, c] at *
      · simp [hc, vertexFlux_logicalZ, c, zmod2_add_self]
    have hz'_gen : z' ∈ (weldedHZ G N hN).generatedBy :=
      mem_generatedBy_weldedHZ_of_ker_hX_of_flux_zero G N hN hz'_ker hz'_flux
    obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hz'_gen
    have hdot' : x ⬝ᵥ z' = 0 := by
      rw [← ha, dotProduct_comm, ← Matrix.dotProduct_mulVec, hker, dotProduct_zero]
    have hdot_exp : x ⬝ᵥ z' = x ⬝ᵥ z + c * (x ⬝ᵥ logicalZ G N i j) := by
      change x ⬝ᵥ (z + c • logicalZ G N i j) = _
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [h0, mul_zero, add_zero] at hdot_exp
    rw [← hdot_exp, hdot']
  · exact h1

/-- Exact $Z$-logical distance `distX` of $\mathcal{W}(G, N)$:
$d_Z = |V| + |E|(N - 3)$ (`main.tex:110, 120, 134`). -/
theorem distX_weldedSolidCSS (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    (weldedSolidCSS G N hN).distX = Fintype.card V + Fintype.card E * (N - 3) := by
  rw [CSSCode.distX_def, hX_weldedSolidCSS, hZ_weldedSolidCSS]
  let i₀ : Fin N := ⟨0, by omega⟩
  have hnot : logicalZ G N i₀ i₀ ∉ (weldedHZ G N hN).generatedBy := by
    intro hmem
    have h0 := (mem_generatedBy_weldedHZ_iff G N hN (logicalZ_mem_ker_hX G N hN i₀ i₀)).mp
      hmem G.nonempty_V.some
    rw [vertexFlux_logicalZ] at h0
    exact absurd h0 (by decide)
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨logicalZ G N i₀ i₀, logicalZ_mem_ker_hX G N hN i₀ i₀, hnot,
      hammingNorm_logicalZ G N i₀ i₀⟩
  · refine le_csInf ⟨_, logicalZ G N i₀ i₀, logicalZ_mem_ker_hX G N hN i₀ i₀, hnot,
      hammingNorm_logicalZ G N i₀ i₀⟩ ?_
    rintro w ⟨z, hker, hznot, rfl⟩
    have hflux1 : ∀ v : V, vertexFlux G N v z = 1 := by
      intro v
      rcases zmod2_cases (vertexFlux G N v z) with h0 | h1
      · exfalso; apply hznot
        refine mem_generatedBy_weldedHZ_of_ker_hX_of_flux_zero G N hN hker fun u ↦ ?_
        rw [vertexFlux_const_of_ker_hX G N hN hker u v, h0]
      · exact h1
    have hweld_ex : ∀ v : V, ∃ ij : Fin N × Fin N, z (.weld v ij.1 ij.2) ≠ 0 := by
      intro v
      by_contra hall; push Not at hall
      have h0 : vertexFlux G N v z = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hall (i, j)
      rw [hflux1 v] at h0; exact absurd h0 (by decide)
    have hbulk_ex : ∀ p : E × Fin (N - 3),
        ∃ ij : Fin N × Fin N, z (.bulkZ p.1 ij.1 ij.2 p.2) ≠ 0 := by
      intro ⟨e, k⟩
      by_contra hall; push Not at hall
      have h0 : (∑ i : Fin N, ∑ j : Fin N, z (.bulkZ e i j k)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hall (i, j)
      rw [sum_bulkZ_layer_eq_vertexFlux G N hN hker e k, hflux1 (G.src e)] at h0
      exact absurd h0 (by decide)
    let f : V ⊕ (E × Fin (N - 3)) → WeldedQubit V E N := fun
      | .inl v => .weld v (hweld_ex v).choose.1 (hweld_ex v).choose.2
      | .inr p => .bulkZ p.1 (hbulk_ex p).choose.1 (hbulk_ex p).choose.2 p.2
    have hmem : ∀ a, f a ∈ Finset.univ.filter fun q : WeldedQubit V E N ↦ z q ≠ 0 := by
      rintro (v | p)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hweld_ex v).choose_spec⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbulk_ex p).choose_spec⟩
    have hinj : Function.Injective f := by
      rintro (v₁ | ⟨e₁, k₁⟩) (v₂ | ⟨e₂, k₂⟩) h
      · simp only [f, WeldedQubit.weld.injEq] at h; rw [h.1]
      · simp [f] at h
      · simp [f] at h
      · simp only [f, WeldedQubit.bulkZ.injEq] at h; rw [h.1, h.2.2.2]
    have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) f (fun a _ ↦ hmem a)
      (fun a _ b _ h ↦ hinj h)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
    exact hcard

/-- Exact $X$-logical distance `distZ` of $\mathcal{W}(G, N)$:
$d_X = N^2$ (`main.tex:110, 120, 138`). -/
theorem distZ_weldedSolidCSS (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    (weldedSolidCSS G N hN).distZ = N ^ 2 := by
  rw [CSSCode.distZ_def, hX_weldedSolidCSS, hZ_weldedSolidCSS]
  let v₀ : V := G.nonempty_V.some
  let i₀ : Fin N := ⟨0, by omega⟩
  have hnot : logicalX G N v₀ ∉ (weldedHX G N hN).generatedBy := by
    intro hmem
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hmem
    have hdot : logicalX G N v₀ ⬝ᵥ logicalZ G N i₀ i₀ = 0 := by
      rw [← hc, ← Matrix.dotProduct_mulVec, logicalZ_mem_ker_hX, dotProduct_zero]
    rw [dotProduct_logicalX_logicalZ] at hdot
    exact absurd hdot (by decide)
  have hwtX : hammingNorm (logicalX G N v₀) = N ^ 2 := hammingNorm_logicalX G N v₀
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨logicalX G N v₀, logicalX_mem_ker_hZ G N hN v₀, hnot, hwtX⟩
  · refine le_csInf ⟨_, logicalX G N v₀, logicalX_mem_ker_hZ G N hN v₀, hnot, hwtX⟩ ?_
    rintro w ⟨x, hker, hxnot, rfl⟩
    have hex : ∀ ij : Fin N × Fin N, ∃ q : WeldedQubit V E N,
        logicalZ G N ij.1 ij.2 q ≠ 0 ∧ x q ≠ 0 := by
      intro ⟨i, j⟩
      have hdot := dotProduct_logicalZ_eq_one_of_nontrivial_X G N hN hker hxnot i j
      by_contra hall; push Not at hall
      have h0 : x ⬝ᵥ logicalZ G N i j = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hq : logicalZ G N i j q = 0
        · simp [hq]
        · simp [hall q hq]
      rw [hdot] at h0; exact absurd h0 (by decide)
    let f : Fin N × Fin N → WeldedQubit V E N := fun ij ↦ (hex ij).choose
    have hmem : ∀ ij, f ij ∈ Finset.univ.filter fun q : WeldedQubit V E N ↦ x q ≠ 0 :=
      fun ij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex ij).choose_spec.2⟩
    have hinj : Function.Injective f := by
      intro ij₁ ij₂ heq
      have h1 : logicalZ G N ij₁.1 ij₁.2 (f ij₁) ≠ 0 := (hex ij₁).choose_spec.1
      have h2 : logicalZ G N ij₂.1 ij₂.2 (f ij₂) ≠ 0 := (hex ij₂).choose_spec.1
      rw [← heq] at h2
      cases hf : f ij₁ with
      | weld v i j =>
        rw [hf] at h1 h2
        have h1' : i = ij₁.1 ∧ j = ij₁.2 := by by_contra hc; simp [logicalZ_weld, hc] at h1
        have h2' : i = ij₂.1 ∧ j = ij₂.2 := by by_contra hc; simp [logicalZ_weld, hc] at h2
        exact Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2)
      | bulkZ e i j k =>
        rw [hf] at h1 h2
        have h1' : i = ij₁.1 ∧ j = ij₁.2 := by by_contra hc; simp [logicalZ_bulkZ, hc] at h1
        have h2' : i = ij₂.1 ∧ j = ij₂.2 := by by_contra hc; simp [logicalZ_bulkZ, hc] at h2
        exact Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2)
      | bulkX _ _ _ _ => rw [hf] at h1; simp [logicalZ_bulkX] at h1
      | bulkY _ _ _ _ => rw [hf] at h1; simp [logicalZ_bulkY] at h1
    have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) f (fun a _ ↦ hmem a)
      (fun a _ b _ h ↦ hinj h)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hcard
    exact hcard

/-- Exact minimum code distance of $\mathcal{W}(G, N)$:
$d_{\min} = \min(|V| + |E|(N - 3), N^2)$. -/
theorem minDist_weldedSolidCSS (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    (weldedSolidCSS G N hN).toStabilizerCode.minDist =
      min (Fintype.card V + Fintype.card E * (N - 3)) (N ^ 2) := by
  have hk : 0 < (weldedSolidCSS G N hN).toStabilizerCode.numLogicalQubits := by
    rw [numLogicalQubits_weldedSolidCSS]; omega
  rw [(weldedSolidCSS G N hN).minDist_toStabilizerCode hk,
    distX_weldedSolidCSS, distZ_weldedSolidCSS]

end WeldedSolidCode

end Papers.arxiv_1406_4227
