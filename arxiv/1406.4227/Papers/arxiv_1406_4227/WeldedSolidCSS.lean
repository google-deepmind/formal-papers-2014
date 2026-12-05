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

public import Papers.arxiv_1406_4227.WeldedSolidDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CSS Orthogonality, Logical Operators, and Vertex Flux of $\mathcal{W}(G, N)$

This module proves CSS orthogonality `weldedHX * weldedHZᵀ = 0`, packages the unified graph-welded
solid code `weldedSolidCSS` on `InformationTheory.Coding.CSSCode`, defines canonical logical
operators `logicalZ` and `logicalX` and the weld-surface flux `vertexFlux`, and establishes exact
telescoping syndrome-to-flux identities (`main.tex:105-149`).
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

private lemma zmod2_adj_indicator {N : ℕ} (a : Fin N) (i : Fin (N - 1)) (P : Prop)
    [Decidable P] :
    (if h : 0 < a.val then
      if (⟨a.val - 1, by omega⟩ : Fin (N - 1)) = i ∧ P then (1 : ZMod 2) else 0 else 0) +
    (if h : a.val + 1 < N then
      if (⟨a.val, by omega⟩ : Fin (N - 1)) = i ∧ P then (1 : ZMod 2) else 0 else 0) =
    if (a.val = i.val ∨ a.val = i.val + 1) ∧ P then 1 else 0 := by
  by_cases hP : P
  · simp only [hP, and_true]
    have hA : (if h : 0 < a.val then
        if (⟨a.val - 1, by omega⟩ : Fin (N - 1)) = i then (1 : ZMod 2) else 0 else 0) =
        if a.val = i.val + 1 then 1 else 0 := by
      split_ifs <;> simp_all [Fin.ext_iff]; omega
    have hB : (if h : a.val + 1 < N then
        if (⟨a.val, by omega⟩ : Fin (N - 1)) = i then (1 : ZMod 2) else 0 else 0) =
        if a.val = i.val then 1 else 0 := by
      split_ifs <;> simp_all [Fin.ext_iff]; omega
    rw [hA, hB]
    by_cases h1 : a.val = i.val + 1 <;> by_cases h2 : a.val = i.val <;> simp [h1, h2]
  · simp [hP]

section WeldedSolidCSS

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma zEdgeQubit_cases (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e : E) (i j : Fin N) (t : Fin (N - 1)) :
    (t.val = 0 ∧ zEdgeQubit G N hN e i j t = .weld (G.src e) i j) ∨
    (t.val = N - 2 ∧ zEdgeQubit G N hN e i j t = .weld (G.dst e) i j) ∨
    (∃ (h0 : t.val ≠ 0) (htop : t.val ≠ N - 2),
      zEdgeQubit G N hN e i j t = .bulkZ e i j ⟨t.val - 1, by omega⟩) := by
  by_cases h0 : t.val = 0
  · exact .inl ⟨h0, zEdgeQubit_of_val_eq_zero G N hN e i j h0⟩
  · by_cases htop : t.val = N - 2
    · exact .inr (.inl ⟨htop, zEdgeQubit_of_val_eq_last G N hN e i j htop⟩)
    · exact .inr (.inr ⟨h0, htop, zEdgeQubit_of_interior G N hN e i j h0 htop⟩)

private lemma orth_horiz (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (s : WeldedXCheck E N) (e : E) (i j : Fin (N - 1)) (k : Fin (N - 2)) :
    (weldedHX G N hN *ᵥ (weldedHZ G N hN (.horiz e i j k))) s = 0 := by
  rw [weldedHX_mulVec_apply]
  have hz0 : ∀ t : Fin (N - 1),
      weldedHZ G N hN (.horiz e i j k) (zEdgeQubit G N hN s.edge s.i s.j t) = 0 := fun t ↦ by
    rcases zEdgeQubit_cases G N hN s.edge s.i s.j t with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, _, hq⟩ <;>
      rw [hq] <;> rfl
  rw [hz0, hz0, zero_add, zero_add]
  simp only [weldedHZ_horiz_bulkX, weldedHZ_horiz_bulkY]
  by_cases he : s.edge = e ∧ s.k = k
  · obtain ⟨rfl, rfl⟩ := he
    simp only [true_and]
    have hX := zmod2_adj_indicator s.i i (s.j.val = j.val ∨ s.j.val = j.val + 1)
    have hY := zmod2_adj_indicator s.j j (s.i.val = i.val ∨ s.i.val = i.val + 1)
    have hre : ∀ a b c d : ZMod 2, a + b + c + d = (a + b) + (c + d) := fun _ _ _ _ ↦ by ring
    rw [hre, hX, hY]
    by_cases hi : s.i.val = i.val ∨ s.i.val = i.val + 1 <;>
      by_cases hj : s.j.val = j.val ∨ s.j.val = j.val + 1 <;>
      simp [hi, hj, zmod2_add_self]
  · have hne : s.edge ≠ e ∨ s.k ≠ k := by tauto
    rcases hne with h | h <;> simp [h]

private lemma weldedHZ_intXZ_zEdge_zero (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e e' : E) (i : Fin (N - 1)) (i' j j' : Fin N) (k : Fin (N - 3)) (t : Fin (N - 1))
    (h : e' ≠ e ∨ j' ≠ j ∨ t.val ≠ k.val + 1) :
    weldedHZ G N hN (.intXZ e i j k) (zEdgeQubit G N hN e' i' j' t) = 0 := by
  rcases zEdgeQubit_cases G N hN e' i' j' t with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨h0, _, hq⟩
  · rw [hq]; rfl
  · rw [hq]; rfl
  · rw [hq, weldedHZ_intXZ_bulkZ]
    rcases h with he | hj | ht
    · simp [he]
    · simp [hj]
    · have hk : (⟨t.val - 1, by omega⟩ : Fin (N - 3)) ≠ k := fun hc ↦
        ht (by have := congrArg Fin.val hc; dsimp only at this; omega)
      simp [hk]

private lemma orth_intXZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (s : WeldedXCheck E N) (e : E) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 3)) :
    (weldedHX G N hN *ᵥ (weldedHZ G N hN (.intXZ e i j k))) s = 0 := by
  rw [weldedHX_mulVec_apply]
  have hY1 : (if h : 0 < s.j.val then
      weldedHZ G N hN (.intXZ e i j k) (.bulkY s.edge s.i ⟨s.j.val - 1, by omega⟩ s.k)
      else 0) = 0 := by split_ifs <;> rfl
  have hY2 : (if h : s.j.val + 1 < N then
      weldedHZ G N hN (.intXZ e i j k) (.bulkY s.edge s.i ⟨s.j.val, by omega⟩ s.k)
      else 0) = 0 := by split_ifs <;> rfl
  rw [hY1, hY2, add_zero, add_zero]
  by_cases hej : s.edge = e ∧ s.j = j
  · obtain ⟨rfl, rfl⟩ := hej
    have hZ : weldedHZ G N hN (.intXZ s.edge i s.j k)
          (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩) +
        weldedHZ G N hN (.intXZ s.edge i s.j k)
          (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩) =
        if (s.i.val = i.val ∨ s.i.val = i.val + 1) ∧ (s.k.val = k.val ∨ s.k.val = k.val + 1)
          then 1 else 0 := by
      by_cases hk1 : s.k.val = k.val + 1
      · have hlow : zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩ =
            .bulkZ s.edge s.i s.j k := by
          have := zEdgeQubit_interior G N hN s.edge s.i s.j k
          convert this using 2; exact Fin.ext hk1
        have hhi := weldedHZ_intXZ_zEdge_zero G N hN s.edge s.edge i s.i s.j s.j k
          ⟨s.k.val + 1, by omega⟩ (.inr (.inr (by dsimp only; omega)))
        rw [hlow, hhi, add_zero, weldedHZ_intXZ_bulkZ]; simp [hk1]
      · by_cases hk2 : s.k.val = k.val
        · have hhi : zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩ =
              .bulkZ s.edge s.i s.j k := by
            have := zEdgeQubit_interior G N hN s.edge s.i s.j k
            convert this using 2; exact Fin.ext (by dsimp only; omega)
          have hlow := weldedHZ_intXZ_zEdge_zero G N hN s.edge s.edge i s.i s.j s.j k
            ⟨s.k.val, by omega⟩ (.inr (.inr (by dsimp only; omega)))
          rw [hlow, hhi, zero_add, weldedHZ_intXZ_bulkZ]; simp [hk2]
        · have hlow := weldedHZ_intXZ_zEdge_zero G N hN s.edge s.edge i s.i s.j s.j k
            ⟨s.k.val, by omega⟩ (.inr (.inr (by dsimp only; omega)))
          have hhi := weldedHZ_intXZ_zEdge_zero G N hN s.edge s.edge i s.i s.j s.j k
            ⟨s.k.val + 1, by omega⟩ (.inr (.inr (by dsimp only; omega)))
          rw [hlow, hhi, add_zero, ite_false_eq (by tauto)]
    have hX : (if h : 0 < s.i.val then
          weldedHZ G N hN (.intXZ s.edge i s.j k)
            (.bulkX s.edge ⟨s.i.val - 1, by omega⟩ s.j s.k) else 0) +
        (if h : s.i.val + 1 < N then
          weldedHZ G N hN (.intXZ s.edge i s.j k)
            (.bulkX s.edge ⟨s.i.val, by omega⟩ s.j s.k) else 0) =
        if (s.i.val = i.val ∨ s.i.val = i.val + 1) ∧ (s.k.val = k.val ∨ s.k.val = k.val + 1)
          then 1 else 0 := by
      simp only [weldedHZ_intXZ_bulkX, true_and]
      exact zmod2_adj_indicator s.i i (s.k.val = k.val ∨ s.k.val = k.val + 1)
    have hre : ∀ a b c d : ZMod 2, a + b + c + d = (a + b) + (c + d) := fun _ _ _ _ ↦ by ring
    rw [hre, hZ, hX, zmod2_add_self]
  · have hne : s.edge ≠ e ∨ s.j ≠ j := by tauto
    have hlow := weldedHZ_intXZ_zEdge_zero G N hN e s.edge i s.i j s.j k ⟨s.k.val, by omega⟩
      (hne.imp id Or.inl)
    have hhi := weldedHZ_intXZ_zEdge_zero G N hN e s.edge i s.i j s.j k ⟨s.k.val + 1, by omega⟩
      (hne.imp id Or.inl)
    have hx1 : (if h : 0 < s.i.val then weldedHZ G N hN (.intXZ e i j k)
        (.bulkX s.edge ⟨s.i.val - 1, by omega⟩ s.j s.k) else 0) = 0 := by
      split_ifs
      · rcases hne with h | h <;> simp [weldedHZ_intXZ_bulkX, h]
      · rfl
    have hx2 : (if h : s.i.val + 1 < N then weldedHZ G N hN (.intXZ e i j k)
        (.bulkX s.edge ⟨s.i.val, by omega⟩ s.j s.k) else 0) = 0 := by
      split_ifs
      · rcases hne with h | h <;> simp [weldedHZ_intXZ_bulkX, h]
      · rfl
    rw [hlow, hhi, hx1, hx2]; simp

private lemma weldedHZ_intYZ_zEdge_zero (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (e e' : E) (i i' : Fin N) (j : Fin (N - 1)) (j' : Fin N) (k : Fin (N - 3))
    (t : Fin (N - 1)) (h : e' ≠ e ∨ i' ≠ i ∨ t.val ≠ k.val + 1) :
    weldedHZ G N hN (.intYZ e i j k) (zEdgeQubit G N hN e' i' j' t) = 0 := by
  rcases zEdgeQubit_cases G N hN e' i' j' t with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨h0, _, hq⟩
  · rw [hq]; rfl
  · rw [hq]; rfl
  · rw [hq, weldedHZ_intYZ_bulkZ]
    rcases h with he | hi | ht
    · simp [he]
    · simp [hi]
    · have hk : (⟨t.val - 1, by omega⟩ : Fin (N - 3)) ≠ k := fun hc ↦
        ht (by have := congrArg Fin.val hc; dsimp only at this; omega)
      simp [hk]

private lemma orth_intYZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (s : WeldedXCheck E N) (e : E) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 3)) :
    (weldedHX G N hN *ᵥ (weldedHZ G N hN (.intYZ e i j k))) s = 0 := by
  rw [weldedHX_mulVec_apply]
  have hX1 : (if h : 0 < s.i.val then
      weldedHZ G N hN (.intYZ e i j k) (.bulkX s.edge ⟨s.i.val - 1, by omega⟩ s.j s.k)
      else 0) = 0 := by split_ifs <;> rfl
  have hX2 : (if h : s.i.val + 1 < N then
      weldedHZ G N hN (.intYZ e i j k) (.bulkX s.edge ⟨s.i.val, by omega⟩ s.j s.k)
      else 0) = 0 := by split_ifs <;> rfl
  rw [hX1, hX2, add_zero, add_zero]
  by_cases hei : s.edge = e ∧ s.i = i
  · obtain ⟨rfl, rfl⟩ := hei
    have hZ : weldedHZ G N hN (.intYZ s.edge s.i j k)
          (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩) +
        weldedHZ G N hN (.intYZ s.edge s.i j k)
          (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩) =
        if (s.j.val = j.val ∨ s.j.val = j.val + 1) ∧ (s.k.val = k.val ∨ s.k.val = k.val + 1)
          then 1 else 0 := by
      by_cases hk1 : s.k.val = k.val + 1
      · have hlow : zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩ =
            .bulkZ s.edge s.i s.j k := by
          have := zEdgeQubit_interior G N hN s.edge s.i s.j k
          convert this using 2; exact Fin.ext hk1
        have hhi := weldedHZ_intYZ_zEdge_zero G N hN s.edge s.edge s.i s.i j s.j k
          ⟨s.k.val + 1, by omega⟩ (.inr (.inr (by dsimp only; omega)))
        rw [hlow, hhi, add_zero, weldedHZ_intYZ_bulkZ]; simp [hk1]
      · by_cases hk2 : s.k.val = k.val
        · have hhi : zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩ =
              .bulkZ s.edge s.i s.j k := by
            have := zEdgeQubit_interior G N hN s.edge s.i s.j k
            convert this using 2; exact Fin.ext (by dsimp only; omega)
          have hlow := weldedHZ_intYZ_zEdge_zero G N hN s.edge s.edge s.i s.i j s.j k
            ⟨s.k.val, by omega⟩ (.inr (.inr (by dsimp only; omega)))
          rw [hlow, hhi, zero_add, weldedHZ_intYZ_bulkZ]; simp [hk2]
        · have hlow := weldedHZ_intYZ_zEdge_zero G N hN s.edge s.edge s.i s.i j s.j k
            ⟨s.k.val, by omega⟩ (.inr (.inr (by dsimp only; omega)))
          have hhi := weldedHZ_intYZ_zEdge_zero G N hN s.edge s.edge s.i s.i j s.j k
            ⟨s.k.val + 1, by omega⟩ (.inr (.inr (by dsimp only; omega)))
          rw [hlow, hhi, add_zero, ite_false_eq (by tauto)]
    have hY : (if h : 0 < s.j.val then
          weldedHZ G N hN (.intYZ s.edge s.i j k)
            (.bulkY s.edge s.i ⟨s.j.val - 1, by omega⟩ s.k) else 0) +
        (if h : s.j.val + 1 < N then
          weldedHZ G N hN (.intYZ s.edge s.i j k)
            (.bulkY s.edge s.i ⟨s.j.val, by omega⟩ s.k) else 0) =
        if (s.j.val = j.val ∨ s.j.val = j.val + 1) ∧ (s.k.val = k.val ∨ s.k.val = k.val + 1)
          then 1 else 0 := by
      simp only [weldedHZ_intYZ_bulkY, true_and]
      exact zmod2_adj_indicator s.j j (s.k.val = k.val ∨ s.k.val = k.val + 1)
    have hre : ∀ a b c d : ZMod 2, a + b + c + d = (a + b) + (c + d) := fun _ _ _ _ ↦ by ring
    rw [hre, hZ, hY, zmod2_add_self]
  · have hne : s.edge ≠ e ∨ s.i ≠ i := by tauto
    have hlow := weldedHZ_intYZ_zEdge_zero G N hN e s.edge i s.i j s.j k ⟨s.k.val, by omega⟩
      (hne.imp id Or.inl)
    have hhi := weldedHZ_intYZ_zEdge_zero G N hN e s.edge i s.i j s.j k ⟨s.k.val + 1, by omega⟩
      (hne.imp id Or.inl)
    have hy1 : (if h : 0 < s.j.val then weldedHZ G N hN (.intYZ e i j k)
        (.bulkY s.edge s.i ⟨s.j.val - 1, by omega⟩ s.k) else 0) = 0 := by
      split_ifs
      · rcases hne with h | h <;> simp [weldedHZ_intYZ_bulkY, h]
      · rfl
    have hy2 : (if h : s.j.val + 1 < N then weldedHZ G N hN (.intYZ e i j k)
        (.bulkY s.edge s.i ⟨s.j.val, by omega⟩ s.k) else 0) = 0 := by
      split_ifs
      · rcases hne with h | h <;> simp [weldedHZ_intYZ_bulkY, h]
      · rfl
    rw [hlow, hhi, hy1, hy2]; simp

private lemma weldedHZ_weldX_zEdge_zero (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (e : E) (i : Fin (N - 1)) (i' j j' : Fin N) (t : Fin (N - 1))
    (h : j' ≠ j ∨ (t.val = 0 → G.src e ≠ v) ∧ (t.val = N - 2 → G.dst e ≠ v)) :
    weldedHZ G N hN (.weldX v i j) (zEdgeQubit G N hN e i' j' t) = 0 := by
  rcases zEdgeQubit_cases G N hN e i' j' t with ⟨h0, hq⟩ | ⟨htop, hq⟩ | ⟨_, _, hq⟩
  · rw [hq, weldedHZ_weldX_weld]; rcases h with hj | ⟨hs, _⟩
    · simp [hj]
    · simp [hs h0]
  · rw [hq, weldedHZ_weldX_weld]; rcases h with hj | ⟨_, hd⟩
    · simp [hj]
    · simp [hd htop]
  · rw [hq]; rfl

private lemma orth_weldX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (s : WeldedXCheck E N) (v : V) (i : Fin (N - 1)) (j : Fin N) :
    (weldedHX G N hN *ᵥ (weldedHZ G N hN (.weldX v i j))) s = 0 := by
  rw [weldedHX_mulVec_apply]
  have hY1 : (if h : 0 < s.j.val then
      weldedHZ G N hN (.weldX v i j) (.bulkY s.edge s.i ⟨s.j.val - 1, by omega⟩ s.k)
      else 0) = 0 := by split_ifs <;> rfl
  have hY2 : (if h : s.j.val + 1 < N then
      weldedHZ G N hN (.weldX v i j) (.bulkY s.edge s.i ⟨s.j.val, by omega⟩ s.k)
      else 0) = 0 := by split_ifs <;> rfl
  rw [hY1, hY2, add_zero, add_zero]
  by_cases hj : s.j = j
  · subst hj
    have hZ : weldedHZ G N hN (.weldX v i s.j)
          (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩) +
        weldedHZ G N hN (.weldX v i s.j)
          (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩) =
        if (s.i.val = i.val ∨ s.i.val = i.val + 1) ∧
          ((G.src s.edge = v ∧ s.k.val = 0) ∨ (G.dst s.edge = v ∧ s.k.val = N - 3))
        then 1 else 0 := by
      by_cases hsrc : G.src s.edge = v
      · have hdst : G.dst s.edge ≠ v := by rw [← hsrc]; exact (G.ne_endpoints s.edge).symm
        have hhi := weldedHZ_weldX_zEdge_zero G N hN v s.edge i s.i s.j s.j ⟨s.k.val + 1, by omega⟩
          (.inr ⟨fun h ↦ by dsimp only at h; omega, fun _ ↦ hdst⟩)
        rw [hhi, add_zero]
        by_cases hk0 : s.k.val = 0
        · have hlow : zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩ =
              .weld v s.i s.j := by
            rw [← hsrc, show (⟨s.k.val, by omega⟩ : Fin (N - 1)) = ⟨0, by omega⟩ from Fin.ext hk0]
            exact zEdgeQubit_zero G N hN s.edge s.i s.j
          rw [hlow, weldedHZ_weldX_weld]; simp [hsrc, hk0]
        · have hlow := weldedHZ_weldX_zEdge_zero G N hN v s.edge i s.i s.j s.j
            ⟨s.k.val, by omega⟩ (.inr ⟨fun h ↦ by dsimp only at h; omega, fun _ ↦ hdst⟩)
          rw [hlow, ite_false_eq (by tauto)]
      · by_cases hdst : G.dst s.edge = v
        · have hlow := weldedHZ_weldX_zEdge_zero G N hN v s.edge i s.i s.j s.j ⟨s.k.val, by omega⟩
            (.inr ⟨fun _ ↦ hsrc, fun h ↦ by dsimp only at h; omega⟩)
          rw [hlow, zero_add]
          by_cases hkt : s.k.val = N - 3
          · have hhi : zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩ =
                .weld v s.i s.j := by
              rw [← hdst, show (⟨s.k.val + 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ from
                Fin.ext (by dsimp only; omega)]
              exact zEdgeQubit_last G N hN s.edge s.i s.j
            rw [hhi, weldedHZ_weldX_weld]; simp [hsrc, hdst, hkt]
          · have hhi := weldedHZ_weldX_zEdge_zero G N hN v s.edge i s.i s.j s.j
              ⟨s.k.val + 1, by omega⟩ (.inr ⟨fun _ ↦ hsrc, fun h ↦ by dsimp only at h; omega⟩)
            rw [hhi, ite_false_eq (by tauto)]
        · have hlow := weldedHZ_weldX_zEdge_zero G N hN v s.edge i s.i s.j s.j ⟨s.k.val, by omega⟩
            (.inr ⟨fun _ ↦ hsrc, fun _ ↦ hdst⟩)
          have hhi := weldedHZ_weldX_zEdge_zero G N hN v s.edge i s.i s.j s.j
            ⟨s.k.val + 1, by omega⟩ (.inr ⟨fun _ ↦ hsrc, fun _ ↦ hdst⟩)
          rw [hlow, hhi, add_zero, ite_false_eq (by tauto)]
    have hX : (if h : 0 < s.i.val then
          weldedHZ G N hN (.weldX v i s.j)
            (.bulkX s.edge ⟨s.i.val - 1, by omega⟩ s.j s.k) else 0) +
        (if h : s.i.val + 1 < N then
          weldedHZ G N hN (.weldX v i s.j)
            (.bulkX s.edge ⟨s.i.val, by omega⟩ s.j s.k) else 0) =
        if (s.i.val = i.val ∨ s.i.val = i.val + 1) ∧
          ((G.src s.edge = v ∧ s.k.val = 0) ∨ (G.dst s.edge = v ∧ s.k.val = N - 3))
        then 1 else 0 := by
      simp only [weldedHZ_weldX_bulkX, true_and]
      exact zmod2_adj_indicator s.i i
        ((G.src s.edge = v ∧ s.k.val = 0) ∨ (G.dst s.edge = v ∧ s.k.val = N - 3))
    have hre : ∀ a b c d : ZMod 2, a + b + c + d = (a + b) + (c + d) := fun _ _ _ _ ↦ by ring
    rw [hre, hZ, hX, zmod2_add_self]
  · have hlow := weldedHZ_weldX_zEdge_zero G N hN v s.edge i s.i j s.j ⟨s.k.val, by omega⟩ (.inl hj)
    have hhi := weldedHZ_weldX_zEdge_zero G N hN v s.edge i s.i j s.j
      ⟨s.k.val + 1, by omega⟩ (.inl hj)
    have hx1 : (if h : 0 < s.i.val then weldedHZ G N hN (.weldX v i j)
        (.bulkX s.edge ⟨s.i.val - 1, by omega⟩ s.j s.k) else 0) = 0 := by
      split_ifs
      · simp [weldedHZ_weldX_bulkX, hj]
      · rfl
    have hx2 : (if h : s.i.val + 1 < N then weldedHZ G N hN (.weldX v i j)
        (.bulkX s.edge ⟨s.i.val, by omega⟩ s.j s.k) else 0) = 0 := by
      split_ifs
      · simp [weldedHZ_weldX_bulkX, hj]
      · rfl
    rw [hlow, hhi, hx1, hx2]; simp

private lemma weldedHZ_weldY_zEdge_zero (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (v : V) (e : E) (i i' : Fin N) (j : Fin (N - 1)) (j' : Fin N) (t : Fin (N - 1))
    (h : i' ≠ i ∨ (t.val = 0 → G.src e ≠ v) ∧ (t.val = N - 2 → G.dst e ≠ v)) :
    weldedHZ G N hN (.weldY v i j) (zEdgeQubit G N hN e i' j' t) = 0 := by
  rcases zEdgeQubit_cases G N hN e i' j' t with ⟨h0, hq⟩ | ⟨htop, hq⟩ | ⟨_, _, hq⟩
  · rw [hq, weldedHZ_weldY_weld]; rcases h with hi | ⟨hs, _⟩
    · simp [hi]
    · simp [hs h0]
  · rw [hq, weldedHZ_weldY_weld]; rcases h with hi | ⟨_, hd⟩
    · simp [hi]
    · simp [hd htop]
  · rw [hq]; rfl

private lemma orth_weldY (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (s : WeldedXCheck E N) (v : V) (i : Fin N) (j : Fin (N - 1)) :
    (weldedHX G N hN *ᵥ (weldedHZ G N hN (.weldY v i j))) s = 0 := by
  rw [weldedHX_mulVec_apply]
  have hX1 : (if h : 0 < s.i.val then
      weldedHZ G N hN (.weldY v i j) (.bulkX s.edge ⟨s.i.val - 1, by omega⟩ s.j s.k)
      else 0) = 0 := by split_ifs <;> rfl
  have hX2 : (if h : s.i.val + 1 < N then
      weldedHZ G N hN (.weldY v i j) (.bulkX s.edge ⟨s.i.val, by omega⟩ s.j s.k)
      else 0) = 0 := by split_ifs <;> rfl
  rw [hX1, hX2, add_zero, add_zero]
  by_cases hi : s.i = i
  · subst hi
    have hZ : weldedHZ G N hN (.weldY v s.i j)
          (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩) +
        weldedHZ G N hN (.weldY v s.i j)
          (zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩) =
        if (s.j.val = j.val ∨ s.j.val = j.val + 1) ∧
          ((G.src s.edge = v ∧ s.k.val = 0) ∨ (G.dst s.edge = v ∧ s.k.val = N - 3))
        then 1 else 0 := by
      by_cases hsrc : G.src s.edge = v
      · have hdst : G.dst s.edge ≠ v := by rw [← hsrc]; exact (G.ne_endpoints s.edge).symm
        have hhi := weldedHZ_weldY_zEdge_zero G N hN v s.edge s.i s.i j s.j ⟨s.k.val + 1, by omega⟩
          (.inr ⟨fun h ↦ by dsimp only at h; omega, fun _ ↦ hdst⟩)
        rw [hhi, add_zero]
        by_cases hk0 : s.k.val = 0
        · have hlow : zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val, by omega⟩ =
              .weld v s.i s.j := by
            rw [← hsrc, show (⟨s.k.val, by omega⟩ : Fin (N - 1)) = ⟨0, by omega⟩ from Fin.ext hk0]
            exact zEdgeQubit_zero G N hN s.edge s.i s.j
          rw [hlow, weldedHZ_weldY_weld]; simp [hsrc, hk0]
        · have hlow := weldedHZ_weldY_zEdge_zero G N hN v s.edge s.i s.i j s.j
            ⟨s.k.val, by omega⟩ (.inr ⟨fun h ↦ by dsimp only at h; omega, fun _ ↦ hdst⟩)
          rw [hlow, ite_false_eq (by tauto)]
      · by_cases hdst : G.dst s.edge = v
        · have hlow := weldedHZ_weldY_zEdge_zero G N hN v s.edge s.i s.i j s.j ⟨s.k.val, by omega⟩
            (.inr ⟨fun _ ↦ hsrc, fun h ↦ by dsimp only at h; omega⟩)
          rw [hlow, zero_add]
          by_cases hkt : s.k.val = N - 3
          · have hhi : zEdgeQubit G N hN s.edge s.i s.j ⟨s.k.val + 1, by omega⟩ =
                .weld v s.i s.j := by
              rw [← hdst, show (⟨s.k.val + 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ from
                Fin.ext (by dsimp only; omega)]
              exact zEdgeQubit_last G N hN s.edge s.i s.j
            rw [hhi, weldedHZ_weldY_weld]; simp [hsrc, hdst, hkt]
          · have hhi := weldedHZ_weldY_zEdge_zero G N hN v s.edge s.i s.i j s.j
              ⟨s.k.val + 1, by omega⟩ (.inr ⟨fun _ ↦ hsrc, fun h ↦ by dsimp only at h; omega⟩)
            rw [hhi, ite_false_eq (by tauto)]
        · have hlow := weldedHZ_weldY_zEdge_zero G N hN v s.edge s.i s.i j s.j ⟨s.k.val, by omega⟩
            (.inr ⟨fun _ ↦ hsrc, fun _ ↦ hdst⟩)
          have hhi := weldedHZ_weldY_zEdge_zero G N hN v s.edge s.i s.i j s.j
            ⟨s.k.val + 1, by omega⟩ (.inr ⟨fun _ ↦ hsrc, fun _ ↦ hdst⟩)
          rw [hlow, hhi, add_zero, ite_false_eq (by tauto)]
    have hY : (if h : 0 < s.j.val then
          weldedHZ G N hN (.weldY v s.i j)
            (.bulkY s.edge s.i ⟨s.j.val - 1, by omega⟩ s.k) else 0) +
        (if h : s.j.val + 1 < N then
          weldedHZ G N hN (.weldY v s.i j)
            (.bulkY s.edge s.i ⟨s.j.val, by omega⟩ s.k) else 0) =
        if (s.j.val = j.val ∨ s.j.val = j.val + 1) ∧
          ((G.src s.edge = v ∧ s.k.val = 0) ∨ (G.dst s.edge = v ∧ s.k.val = N - 3))
        then 1 else 0 := by
      simp only [weldedHZ_weldY_bulkY, true_and]
      exact zmod2_adj_indicator s.j j
        ((G.src s.edge = v ∧ s.k.val = 0) ∨ (G.dst s.edge = v ∧ s.k.val = N - 3))
    have hre : ∀ a b c d : ZMod 2, a + b + c + d = (a + b) + (c + d) := fun _ _ _ _ ↦ by ring
    rw [hre, hZ, hY, zmod2_add_self]
  · have hlow := weldedHZ_weldY_zEdge_zero G N hN v s.edge i s.i j s.j ⟨s.k.val, by omega⟩ (.inl hi)
    have hhi := weldedHZ_weldY_zEdge_zero G N hN v s.edge i s.i j s.j
      ⟨s.k.val + 1, by omega⟩ (.inl hi)
    have hy1 : (if h : 0 < s.j.val then weldedHZ G N hN (.weldY v i j)
        (.bulkY s.edge s.i ⟨s.j.val - 1, by omega⟩ s.k) else 0) = 0 := by
      split_ifs
      · simp [weldedHZ_weldY_bulkY, hi]
      · rfl
    have hy2 : (if h : s.j.val + 1 < N then weldedHZ G N hN (.weldY v i j)
        (.bulkY s.edge s.i ⟨s.j.val, by omega⟩ s.k) else 0) = 0 := by
      split_ifs
      · simp [weldedHZ_weldY_bulkY, hi]
      · rfl
    rw [hlow, hhi, hy1, hy2]; simp

/-- CSS orthogonality `weldedHX * weldedHZᵀ = 0` for every oriented graph `G` and `N ≥ 3`. -/
theorem weldedHX_mul_transpose_weldedHZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    weldedHX G N hN * (weldedHZ G N hN).transpose = 0 := by
  ext s c
  change (weldedHX G N hN *ᵥ (weldedHZ G N hN c)) s = 0
  cases c with
  | horiz e i j k => exact orth_horiz G N hN s e i j k
  | intXZ e i j k => exact orth_intXZ G N hN s e i j k
  | intYZ e i j k => exact orth_intYZ G N hN s e i j k
  | weldX v i j => exact orth_weldX G N hN s v i j
  | weldY v i j => exact orth_weldY G N hN s v i j

/-- The unified graph-welded solid CSS code $\mathcal{W}(G, N)$ (`main.tex:105-149`). -/
def weldedSolidCSS (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    CSSCode (WeldedXCheck E N) (WeldedZCheck V E N) (WeldedQubit V E N) where
  hX := weldedHX G N hN
  hZ := weldedHZ G N hN
  orth := weldedHX_mul_transpose_weldedHZ G N hN

theorem hX_weldedSolidCSS (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    (weldedSolidCSS G N hN).hX = weldedHX G N hN := by rfl

theorem hZ_weldedSolidCSS (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) :
    (weldedSolidCSS G N hN).hZ = weldedHZ G N hN := by rfl

/-! ### 4. Canonical Logical Operators, Vertex Flux, and 4-Step Sweeping Classification -/

/-- Canonical $Z$-logical operator $\bar{Z}(i, j)$ supported on `.weld v i j` for all $v \in V$
and `.bulkZ e i j k` for all $e \in E, k \in \mathrm{Fin}(N - 3)$ (`main.tex:110, 120, 134`). -/
@[expose] def logicalZ (_G : OrientedGraph V E) (N : ℕ) (i j : Fin N) : WeldedQubit V E N → ZMod 2
  | .weld _ i' j' => if i' = i ∧ j' = j then 1 else 0
  | .bulkZ _ i' j' _ => if i' = i ∧ j' = j then 1 else 0
  | .bulkX _ _ _ _ => 0
  | .bulkY _ _ _ _ => 0

theorem logicalZ_weld (G : OrientedGraph V E) (N : ℕ) (i j : Fin N)
    (v : V) (i' j' : Fin N) :
    logicalZ G N i j (.weld v i' j') = if i' = i ∧ j' = j then 1 else 0 := by rfl

theorem logicalZ_bulkZ (G : OrientedGraph V E) (N : ℕ) (i j : Fin N)
    (e : E) (i' j' : Fin N) (k : Fin (N - 3)) :
    logicalZ G N i j (.bulkZ e i' j' k) = if i' = i ∧ j' = j then 1 else 0 := by rfl

theorem logicalZ_bulkX (G : OrientedGraph V E) (N : ℕ) (i j : Fin N)
    (e : E) (i' : Fin (N - 1)) (j' : Fin N) (k : Fin (N - 2)) :
    logicalZ G N i j (.bulkX e i' j' k) = 0 := by rfl

theorem logicalZ_bulkY (G : OrientedGraph V E) (N : ℕ) (i j : Fin N)
    (e : E) (i' : Fin N) (j' : Fin (N - 1)) (k : Fin (N - 2)) :
    logicalZ G N i j (.bulkY e i' j' k) = 0 := by rfl

/-- Canonical $X$-logical operator $\bar{X}(v)$ supported on the $N \times N$ weld surface $W_v$
(`main.tex:110, 138`). -/
@[expose] def logicalX (_G : OrientedGraph V E) (N : ℕ) (v : V) : WeldedQubit V E N → ZMod 2
  | .weld v' _ _ => if v' = v then 1 else 0
  | .bulkZ _ _ _ _ => 0
  | .bulkX _ _ _ _ => 0
  | .bulkY _ _ _ _ => 0

theorem logicalX_weld (G : OrientedGraph V E) (N : ℕ) (v v' : V) (i j : Fin N) :
    logicalX G N v (.weld v' i j) = if v' = v then 1 else 0 := by rfl

theorem logicalX_bulkZ (G : OrientedGraph V E) (N : ℕ) (v : V)
    (e : E) (i j : Fin N) (k : Fin (N - 3)) :
    logicalX G N v (.bulkZ e i j k) = 0 := by rfl

theorem logicalX_bulkX (G : OrientedGraph V E) (N : ℕ) (v : V)
    (e : E) (i : Fin (N - 1)) (j : Fin N) (k : Fin (N - 2)) :
    logicalX G N v (.bulkX e i j k) = 0 := by rfl

theorem logicalX_bulkY (G : OrientedGraph V E) (N : ℕ) (v : V)
    (e : E) (i : Fin N) (j : Fin (N - 1)) (k : Fin (N - 2)) :
    logicalX G N v (.bulkY e i j k) = 0 := by rfl

/-- Total $Z$-parity (flux) of `z` on the weld surface $W_v$:
$\Phi_v(z) = \sum_{i, j} z(\mathrm{weld}(v, i, j)) \in \mathbb{Z}_2$. -/
@[expose] def vertexFlux (_G : OrientedGraph V E) (N : ℕ) (v : V)
    (z : WeldedQubit V E N → ZMod 2) : ZMod 2 :=
  ∑ i : Fin N, ∑ j : Fin N, z (.weld v i j)

theorem vertexFlux_eq (G : OrientedGraph V E) (N : ℕ) (v : V) (z : WeldedQubit V E N → ZMod 2) :
    vertexFlux G N v z = ∑ i : Fin N, ∑ j : Fin N, z (.weld v i j) := by rfl

theorem vertexFlux_zero (G : OrientedGraph V E) (N : ℕ) (v : V) :
    vertexFlux G N v 0 = 0 := by
  simp [vertexFlux]

theorem vertexFlux_add (G : OrientedGraph V E) (N : ℕ) (v : V)
    (z₁ z₂ : WeldedQubit V E N → ZMod 2) :
    vertexFlux G N v (z₁ + z₂) = vertexFlux G N v z₁ + vertexFlux G N v z₂ := by
  simp only [vertexFlux, Pi.add_apply, Finset.sum_add_distrib]

theorem vertexFlux_logicalZ (G : OrientedGraph V E) (N : ℕ) (v : V) (i j : Fin N) :
    vertexFlux G N v (logicalZ G N i j) = 1 := by
  simp only [vertexFlux, logicalZ]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem logicalZ_mem_ker_hX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) (i j : Fin N) :
    weldedHX G N hN *ᵥ logicalZ G N i j = 0 := by
  ext ⟨e, i', j', k⟩
  rw [weldedHX_mulVec_apply]
  have hZval : ∀ t : Fin (N - 1),
      logicalZ G N i j (zEdgeQubit G N hN e i' j' t) = if i' = i ∧ j' = j then 1 else 0 := by
    intro t
    rcases zEdgeQubit_cases G N hN e i' j' t with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, _, hq⟩ <;>
      rw [hq] <;> rfl
  rw [hZval, hZval]
  simp [logicalZ, zmod2_add_self]

theorem logicalX_mem_ker_hZ (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N) (v : V) :
    weldedHZ G N hN *ᵥ logicalX G N v = 0 := by
  ext c
  cases c with
  | horiz e i j k => rw [weldedHZ_mulVec_horiz]; simp [logicalX]
  | intXZ e i j k => rw [weldedHZ_mulVec_intXZ]; simp [logicalX]
  | intYZ e i j k => rw [weldedHZ_mulVec_intYZ]; simp [logicalX]
  | weldX v' i j => rw [weldedHZ_mulVec_weldX]; simp [logicalX, zmod2_add_self]
  | weldY v' i j => rw [weldedHZ_mulVec_weldY]; simp [logicalX, zmod2_add_self]

theorem dotProduct_logicalX_logicalZ (G : OrientedGraph V E) (N : ℕ) (v : V) (i j : Fin N) :
    logicalX G N v ⬝ᵥ logicalZ G N i j = 1 := by
  rw [dotProduct, sum_weldedQubit]
  have hW : (∑ v' : V, ∑ i' : Fin N, ∑ j' : Fin N,
      logicalX G N v (.weld v' i' j') * logicalZ G N i j (.weld v' i' j')) = 1 := by
    simp only [logicalX, logicalZ]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i' _ hi'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro v' _ hv'; refine Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hv']
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hW]
  simp [logicalX]

theorem hammingNorm_logicalZ (G : OrientedGraph V E) (N : ℕ) (i j : Fin N) :
    hammingNorm (logicalZ G N i j) = Fintype.card V + Fintype.card E * (N - 3) := by
  rw [hammingNorm]
  let S := Finset.univ.filter fun q : WeldedQubit V E N ↦ logicalZ G N i j q ≠ 0
  have hbij : S.card = (Fintype.card V + Fintype.card E * (N - 3)) := by
    have hcard : S.card = Fintype.card (V ⊕ (E × Fin (N - 3))) := by
      refine Finset.card_bij (fun q _ ↦ match q with
        | .weld v _ _ => .inl v
        | .bulkZ e _ _ k => .inr (e, k)
        | .bulkX _ _ _ _ => .inl G.nonempty_V.some
        | .bulkY _ _ _ _ => .inl G.nonempty_V.some) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ h₁ q₂ h₂ heq
        have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        cases q₁ <;> cases q₂ <;> simp [logicalZ] at h1 h2 heq
        · simp [heq, h1.1, h2.1, h1.2, h2.2]
        · simp [heq.1, heq.2, h1.1, h2.1, h1.2, h2.2]
      · rintro (v | ⟨e, k⟩) _
        · exact ⟨.weld v i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [logicalZ]⟩, rfl⟩
        · exact ⟨.bulkZ e i j k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [logicalZ]⟩, rfl⟩
    rw [hcard, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact hbij

theorem hammingNorm_logicalX (G : OrientedGraph V E) (N : ℕ) (v : V) :
    hammingNorm (logicalX G N v) = N ^ 2 := by
  cases N with
  | zero =>
    rw [hammingNorm]
    have hempty : (Finset.univ.filter fun q : WeldedQubit V E 0 ↦ logicalX G 0 v q ≠ 0) = ∅ := by
      ext q; cases q with
      | weld _ i _ => exact Fin.elim0 i
      | bulkZ _ i _ _ => exact Fin.elim0 i
      | bulkX _ _ j _ => exact Fin.elim0 j
      | bulkY _ i _ _ => exact Fin.elim0 i
    simp [hempty]
  | succ M =>
    rw [hammingNorm]
    let i₀ : Fin (M + 1) := ⟨0, Nat.succ_pos M⟩
    let S := Finset.univ.filter fun q : WeldedQubit V E (M + 1) ↦ logicalX G (M + 1) v q ≠ 0
    have hcard : S.card = Fintype.card (Fin (M + 1) × Fin (M + 1)) := by
      refine Finset.card_bij (fun q _ ↦ match q with
        | .weld _ i j => (i, j)
        | _ => (i₀, i₀)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ h₁ q₂ h₂ heq
        have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        cases q₁ <;> cases q₂ <;> simp [logicalX] at h1 h2 heq
        simp [h1, h2, heq.1, heq.2]
      · rintro ⟨i, j⟩ _
        exact ⟨.weld v i j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [logicalX]⟩, rfl⟩
    rw [hcard, Fintype.card_prod, Fintype.card_fin, sq]

/-- Exact telescoping identity: summing all $X$-star syndromes inside solid $e$ equals
`vertexFlux (G.src e) z + vertexFlux (G.dst e) z`. -/
theorem sum_weldedHX_edge_eq_flux_add (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    (z : WeldedQubit V E N → ZMod 2) (e : E) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 2), (weldedHX G N hN *ᵥ z) ⟨e, i, j, k⟩) =
      vertexFlux G N (G.src e) z + vertexFlux G N (G.dst e) z := by
  simp_rw [weldedHX_mulVec_apply]
  -- Split into z-part, x-part, and y-part.
  have hrew : ∀ (i j : Fin N) (k : Fin (N - 2)),
      z (zEdgeQubit G N hN e i j ⟨k.val, by omega⟩) +
      z (zEdgeQubit G N hN e i j ⟨k.val + 1, by omega⟩) +
      (if h : 0 < i.val then z (.bulkX e ⟨i.val - 1, by omega⟩ j k) else 0) +
      (if h : i.val + 1 < N then z (.bulkX e ⟨i.val, by omega⟩ j k) else 0) +
      (if h : 0 < j.val then z (.bulkY e i ⟨j.val - 1, by omega⟩ k) else 0) +
      (if h : j.val + 1 < N then z (.bulkY e i ⟨j.val, by omega⟩ k) else 0) =
      (z (zEdgeQubit G N hN e i j ⟨k.val, by omega⟩) +
       z (zEdgeQubit G N hN e i j ⟨k.val + 1, by omega⟩)) +
      ((if h : 0 < i.val then z (.bulkX e ⟨i.val - 1, by omega⟩ j k) else 0) +
       (if h : i.val + 1 < N then z (.bulkX e ⟨i.val, by omega⟩ j k) else 0)) +
      ((if h : 0 < j.val then z (.bulkY e i ⟨j.val - 1, by omega⟩ k) else 0) +
       (if h : j.val + 1 < N then z (.bulkY e i ⟨j.val, by omega⟩ k) else 0)) :=
    fun _ _ _ ↦ by ring
  have h3sum : ∀ f g h : Fin N → Fin N → Fin (N - 2) → ZMod 2,
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 2), (f i j k + g i j k + h i j k)) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 2), f i j k) +
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 2), g i j k) +
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 2), h i j k) := fun _ _ _ ↦ by
    simp only [Finset.sum_add_distrib]
  simp_rw [hrew]
  rw [h3sum]
  have hZ : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 2),
      (z (zEdgeQubit G N hN e i j ⟨k.val, by omega⟩) +
       z (zEdgeQubit G N hN e i j ⟨k.val + 1, by omega⟩))) =
      vertexFlux G N (G.src e) z + vertexFlux G N (G.dst e) z := by
    simp only [vertexFlux, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    let f : Fin (N - 2 + 1) → ZMod 2 := fun t ↦
      z (zEdgeQubit G N hN e i j ⟨t.val, by omega⟩)
    have htele := zmod2_telescope f
    have hlhs : (∑ k : Fin (N - 2),
        (z (zEdgeQubit G N hN e i j ⟨k.val, by omega⟩) +
         z (zEdgeQubit G N hN e i j ⟨k.val + 1, by omega⟩))) =
        ∑ k : Fin (N - 2), (f k.castSucc + f k.succ) := rfl
    rw [hlhs, htele]
    simp only [f, Fin.val_zero, Fin.val_last]
    rw [zEdgeQubit_zero, zEdgeQubit_last]
  have hX : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 2),
      ((if h : 0 < i.val then z (.bulkX e ⟨i.val - 1, by omega⟩ j k) else 0) +
       (if h : i.val + 1 < N then z (.bulkX e ⟨i.val, by omega⟩ j k) else 0))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact zmod2_sum_adj_pair (fun i' ↦ z (.bulkX e i' j k))
  have hY : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin (N - 2),
      ((if h : 0 < j.val then z (.bulkY e i ⟨j.val - 1, by omega⟩ k) else 0) +
       (if h : j.val + 1 < N then z (.bulkY e i ⟨j.val, by omega⟩ k) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact zmod2_sum_adj_pair (fun j' ↦ z (.bulkY e i j' k))
  rw [hZ, hX, hY, add_zero, add_zero]

/-- For any $z \in \ker h_X$, the weld-surface flux `vertexFlux v z` is constant across all
vertices `v : V` of the connected graph `G`. -/
theorem vertexFlux_const_of_ker_hX (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {z : WeldedQubit V E N → ZMod 2} (hz : weldedHX G N hN *ᵥ z = 0) (u v : V) :
    vertexFlux G N u z = vertexFlux G N v z := by
  refine G.const_of_eq_endpoints (fun w ↦ vertexFlux G N w z) (fun e ↦ ?_) u v
  have hsum := sum_weldedHX_edge_eq_flux_add G N hN z e
  rw [hz] at hsum
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
  exact (zmod2_eq_iff_add_eq_zero _ _).mpr hsum.symm

/-- For any $z \in \ker h_X$ and any interior $z$-layer `k : Fin (N - 3)`, the total $Z$-parity
on layer `k` of solid `e` equals `vertexFlux (G.src e) z`. -/
theorem sum_bulkZ_layer_eq_vertexFlux (G : OrientedGraph V E) (N : ℕ) (hN : 3 ≤ N)
    {z : WeldedQubit V E N → ZMod 2} (hz : weldedHX G N hN *ᵥ z = 0)
    (e : E) (k : Fin (N - 3)) :
    (∑ i : Fin N, ∑ j : Fin N, z (.bulkZ e i j k)) = vertexFlux G N (G.src e) z := by
  have h2sum : ∀ f g h : Fin N → Fin N → ZMod 2,
      (∑ i : Fin N, ∑ j : Fin N, (f i j + g i j + h i j)) =
      (∑ i : Fin N, ∑ j : Fin N, f i j) + (∑ i : Fin N, ∑ j : Fin N, g i j) +
      (∑ i : Fin N, ∑ j : Fin N, h i j) := fun _ _ _ ↦ by
    simp only [Finset.sum_add_distrib]
  have hstep : ∀ m (hm : m < N - 3),
      (∑ i : Fin N, ∑ j : Fin N, z (.bulkZ e i j ⟨m, hm⟩)) = vertexFlux G N (G.src e) z := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (∑ i : Fin N, ∑ j : Fin N, (weldedHX G N hN *ᵥ z) ⟨e, i, j, ⟨0, by omega⟩⟩) = 0 :=
        by rw [hz]; simp
      simp_rw [weldedHX_mulVec_apply] at h0
      have hrew : ∀ i j : Fin N,
          z (zEdgeQubit G N hN e i j ⟨0, by omega⟩) +
          z (zEdgeQubit G N hN e i j ⟨1, by omega⟩) +
          (if h : 0 < i.val then z (.bulkX e ⟨i.val - 1, by omega⟩ j ⟨0, by omega⟩) else 0) +
          (if h : i.val + 1 < N then z (.bulkX e ⟨i.val, by omega⟩ j ⟨0, by omega⟩) else 0) +
          (if h : 0 < j.val then z (.bulkY e i ⟨j.val - 1, by omega⟩ ⟨0, by omega⟩) else 0) +
          (if h : j.val + 1 < N then z (.bulkY e i ⟨j.val, by omega⟩ ⟨0, by omega⟩) else 0) =
          (z (.weld (G.src e) i j) + z (.bulkZ e i j ⟨0, hm⟩)) +
          ((if h : 0 < i.val then z (.bulkX e ⟨i.val - 1, by omega⟩ j ⟨0, by omega⟩) else 0) +
           (if h : i.val + 1 < N then z (.bulkX e ⟨i.val, by omega⟩ j ⟨0, by omega⟩) else 0)) +
          ((if h : 0 < j.val then z (.bulkY e i ⟨j.val - 1, by omega⟩ ⟨0, by omega⟩) else 0) +
           (if h : j.val + 1 < N then z (.bulkY e i ⟨j.val, by omega⟩ ⟨0, by omega⟩) else 0)) := by
        intro i j
        rw [zEdgeQubit_zero, show zEdgeQubit G N hN e i j ⟨1, by omega⟩ = .bulkZ e i j ⟨0, hm⟩ from
          zEdgeQubit_interior G N hN e i j ⟨0, hm⟩]
        ring
      simp_rw [hrew] at h0
      rw [h2sum] at h0
      have hX : (∑ i : Fin N, ∑ j : Fin N,
          ((if h : 0 < i.val then z (.bulkX e ⟨i.val - 1, by omega⟩ j ⟨0, by omega⟩) else 0) +
           (if h : i.val + 1 < N then z (.bulkX e ⟨i.val, by omega⟩ j ⟨0, by omega⟩) else 0))) =
          0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦
          zmod2_sum_adj_pair (fun i' ↦ z (.bulkX e i' j ⟨0, by omega⟩))
      have hY : (∑ i : Fin N, ∑ j : Fin N,
          ((if h : 0 < j.val then z (.bulkY e i ⟨j.val - 1, by omega⟩ ⟨0, by omega⟩) else 0) +
           (if h : j.val + 1 < N then z (.bulkY e i ⟨j.val, by omega⟩ ⟨0, by omega⟩) else 0))) =
          0 := Finset.sum_eq_zero fun i _ ↦
        zmod2_sum_adj_pair (fun j' ↦ z (.bulkY e i j' ⟨0, by omega⟩))
      rw [hX, hY, add_zero, add_zero] at h0
      simp_rw [Finset.sum_add_distrib] at h0
      exact ((zmod2_eq_iff_add_eq_zero _ _).mpr h0).symm
    | succ m ih =>
      intro hm
      have hm' : m < N - 3 := by omega
      have h0 : (∑ i : Fin N, ∑ j : Fin N,
          (weldedHX G N hN *ᵥ z) ⟨e, i, j, ⟨m + 1, by omega⟩⟩) = 0 := by rw [hz]; simp
      simp_rw [weldedHX_mulVec_apply] at h0
      have hrew : ∀ i j : Fin N,
          z (zEdgeQubit G N hN e i j ⟨m + 1, by omega⟩) +
          z (zEdgeQubit G N hN e i j ⟨m + 1 + 1, by omega⟩) +
          (if h : 0 < i.val then z (.bulkX e ⟨i.val - 1, by omega⟩ j ⟨m + 1, by omega⟩) else 0) +
          (if h : i.val + 1 < N then z (.bulkX e ⟨i.val, by omega⟩ j ⟨m + 1, by omega⟩) else 0) +
          (if h : 0 < j.val then z (.bulkY e i ⟨j.val - 1, by omega⟩ ⟨m + 1, by omega⟩) else 0) +
          (if h : j.val + 1 < N then z (.bulkY e i ⟨j.val, by omega⟩ ⟨m + 1, by omega⟩) else 0) =
          (z (.bulkZ e i j ⟨m, hm'⟩) + z (.bulkZ e i j ⟨m + 1, hm⟩)) +
          ((if h : 0 < i.val then z (.bulkX e ⟨i.val - 1, by omega⟩ j ⟨m + 1, by omega⟩) else 0) +
           (if h : i.val + 1 < N then z (.bulkX e ⟨i.val, by omega⟩ j ⟨m + 1, by omega⟩) else 0)) +
          ((if h : 0 < j.val then z (.bulkY e i ⟨j.val - 1, by omega⟩ ⟨m + 1, by omega⟩) else 0) +
           (if h : j.val + 1 < N then
             z (.bulkY e i ⟨j.val, by omega⟩ ⟨m + 1, by omega⟩) else 0)) := by
        intro i j
        rw [show zEdgeQubit G N hN e i j ⟨m + 1, by omega⟩ = .bulkZ e i j ⟨m, hm'⟩ from
          zEdgeQubit_interior G N hN e i j ⟨m, hm'⟩]
        rw [show zEdgeQubit G N hN e i j ⟨m + 1 + 1, by omega⟩ = .bulkZ e i j ⟨m + 1, hm⟩ from
          zEdgeQubit_interior G N hN e i j ⟨m + 1, hm⟩]
        ring
      simp_rw [hrew] at h0
      rw [h2sum] at h0
      have hX : (∑ i : Fin N, ∑ j : Fin N,
          ((if h : 0 < i.val then z (.bulkX e ⟨i.val - 1, by omega⟩ j ⟨m + 1, by omega⟩) else 0) +
           (if h : i.val + 1 < N then z (.bulkX e ⟨i.val, by omega⟩ j ⟨m + 1, by omega⟩) else 0))) =
          0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ ↦
          zmod2_sum_adj_pair (fun i' ↦ z (.bulkX e i' j ⟨m + 1, by omega⟩))
      have hY : (∑ i : Fin N, ∑ j : Fin N,
          ((if h : 0 < j.val then z (.bulkY e i ⟨j.val - 1, by omega⟩ ⟨m + 1, by omega⟩) else 0) +
           (if h : j.val + 1 < N then
             z (.bulkY e i ⟨j.val, by omega⟩ ⟨m + 1, by omega⟩) else 0))) =
          0 := Finset.sum_eq_zero fun i _ ↦
        zmod2_sum_adj_pair (fun j' ↦ z (.bulkY e i j' ⟨m + 1, by omega⟩))
      rw [hX, hY, add_zero, add_zero] at h0
      simp_rw [Finset.sum_add_distrib] at h0
      exact (((zmod2_eq_iff_add_eq_zero _ _).mpr h0).symm).trans (ih hm')
  exact hstep k.val k.isLt

end WeldedSolidCSS

end Papers.arxiv_1406_4227
