module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Cameron, "Kinser inequalities and
   related matroids", arXiv:1401.0500 (v1), https://arxiv.org/abs/1401.0500. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_0500.KinserFiveDualSetup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Chapter 5 & Chapter 4: `Kin(5)^- ∈ \mathcal{K}_5^*` and `\mathcal{K}_5 ≠ \mathcal{K}_5^*`

This module completes Chapter 5 (`final2.tex:1010-1886`) and the Chapter 4 duality-separation
theorem (`final2.tex:933-935`) of Amanda Cameron's *"Kinser inequalities and related matroids"*
inside `namespace Papers.«arxiv-1401.0500»` under standard Lean axioms, building on
`Papers.«arxiv-1401.0500».KinserFiveDualSetup`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function
open scoped Matroid

/-! ### Section 4: Cases 1–4 (`final2.tex:1010-1885`) -/

section Cases1To4

private lemma perm_split {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1) (m : Fin 5) :
    m = 0 ∨ m = 1 ∨ m = i ∨ m = j ∨ m = k := by
  have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
  rcases m with ⟨m, hm⟩; simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega

private lemma ncard_eq_sum_perm (S : Set E5) {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1) :
    S.ncard = (S ∩ V5 0).ncard + (S ∩ V5 1).ncard +
      (S ∩ V5 i).ncard + (S ∩ V5 j).ncard + (S ∩ V5 k).ncard := by
  rw [ncard_eq_sum_blockCard, Fin.sum_univ_five]
  have hfin : ∀ x : Fin 5, 2 ≤ x.1 → x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases hfin i hi with rfl | rfl | rfl <;> rcases hfin j hj with rfl | rfl | rfl <;>
    rcases hfin k hk with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | omega

private lemma v5_union_234_eq_perm {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1) :
    V5 2 ∪ V5 3 ∪ V5 4 = V5 i ∪ V5 j ∪ V5 k := by
  ext x; simp only [Set.mem_union, mem_V5_iff]
  have := perm_split hij hik hjk hi hj hk x.1; have := x.1.2
  have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
  simp only [Fin.ext_iff] at *; omega

private lemma compl_v1_union_eq_perm {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1) :
    (V5 1 ∪ V5 i)ᶜ = V5 0 ∪ V5 j ∪ V5 k := by
  ext x; simp only [Set.mem_compl_iff, Set.mem_union, mem_V5_iff]
  have := perm_split hij hik hjk hi hj hk x.1; have := x.1.2
  have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
  simp only [Fin.ext_iff] at *; omega

private lemma exists_perm234_of_three {A B C : Set E5}
    (h : ∀ m : Fin 5, 2 ≤ m.1 →
      (V5 1 ∪ V5 m)ᶜ = A ∨ (V5 1 ∪ V5 m)ᶜ = B ∨ (V5 1 ∪ V5 m)ᶜ = C) :
    ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 2 ≤ i.1 ∧ 2 ≤ j.1 ∧ 2 ≤ k.1 ∧
      (V5 1 ∪ V5 i)ᶜ = A ∧ (V5 1 ∪ V5 j)ᶜ = B ∧ (V5 1 ∪ V5 k)ᶜ = C := by
  have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  have n23 := compl_v1_union_ne (j₁ := 2) (j₂ := 3) (by decide) (by decide) (by decide)
  have n24 := compl_v1_union_ne (j₁ := 2) (j₂ := 4) (by decide) (by decide) (by decide)
  have n34 := compl_v1_union_ne (j₁ := 3) (j₂ := 4) (by decide) (by decide) (by decide)
  rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4
  all_goals first
    | exact absurd (h2.trans h3.symm) n23
    | exact absurd (h2.trans h4.symm) n24
    | exact absurd (h3.trans h4.symm) n34
    | (refine ⟨_, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ‹_›, ‹_›, ‹_›⟩ <;> decide)

private lemma compl_v1_ne_two_opts {A B : Set E5}
    (h : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = A ∨ (V5 1 ∪ V5 m)ᶜ = B) : False := by
  have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  have n23 := compl_v1_union_ne (j₁ := 2) (j₂ := 3) (by decide) (by decide) (by decide)
  have n24 := compl_v1_union_ne (j₁ := 2) (j₂ := 4) (by decide) (by decide) (by decide)
  have n34 := compl_v1_union_ne (j₁ := 3) (j₂ := 4) (by decide) (by decide) (by decide)
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  all_goals first
    | exact absurd (h2.trans h3.symm) n23
    | exact absurd (h2.trans h4.symm) n24
    | exact absurd (h3.trans h4.symm) n34

private lemma mem_four_imp_mem_three {A B C D : Set E5}
    (h : ∀ m : Fin 5, 2 ≤ m.1 →
      (V5 1 ∪ V5 m)ᶜ = A ∨ (V5 1 ∪ V5 m)ᶜ = B ∨
      (V5 1 ∪ V5 m)ᶜ = C ∨ (V5 1 ∪ V5 m)ᶜ = D) :
    (∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = A ∨ (V5 1 ∪ V5 m)ᶜ = B ∨ (V5 1 ∪ V5 m)ᶜ = C) ∨
    (∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = A ∨ (V5 1 ∪ V5 m)ᶜ = B ∨ (V5 1 ∪ V5 m)ᶜ = D) ∨
    (∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = C ∨ (V5 1 ∪ V5 m)ᶜ = B ∨ (V5 1 ∪ V5 m)ᶜ = D) ∨
    (∀ m : Fin 5, 2 ≤ m.1 →
      (V5 1 ∪ V5 m)ᶜ = A ∨ (V5 1 ∪ V5 m)ᶜ = C ∨ (V5 1 ∪ V5 m)ᶜ = D) := by
  by_cases hD : ∃ mD : Fin 5, 2 ≤ mD.1 ∧ (V5 1 ∪ V5 mD)ᶜ = D
  · obtain ⟨mD, hmD, eqD⟩ := hD
    by_cases hC : ∃ mC : Fin 5, 2 ≤ mC.1 ∧ (V5 1 ∪ V5 mC)ᶜ = C
    · obtain ⟨mC, hmC, eqC⟩ := hC
      by_cases hA : ∃ mA : Fin 5, 2 ≤ mA.1 ∧ (V5 1 ∪ V5 mA)ᶜ = A
      · obtain ⟨mA, hmA, eqA⟩ := hA
        by_cases hmCD : mC = mD
        · refine Or.inr (Or.inl fun m hm ↦ ?_)
          rcases h m hm with h' | h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr (h'.trans (eqC.symm.trans (hmCD ▸ eqD))))
          · exact Or.inr (Or.inr h')
        · by_cases hmAD : mA = mD
          · refine Or.inr (Or.inr (Or.inl fun m hm ↦ ?_))
            rcases h m hm with h' | h' | h' | h'
            · exact Or.inr (Or.inr (h'.trans (eqA.symm.trans (hmAD ▸ eqD))))
            · exact Or.inr (Or.inl h')
            · exact Or.inl h'
            · exact Or.inr (Or.inr h')
          · by_cases hmAC : mA = mC
            · refine Or.inr (Or.inl fun m hm ↦ ?_)
              rcases h m hm with h' | h' | h' | h'
              · exact Or.inl h'
              · exact Or.inr (Or.inl h')
              · exact Or.inl (h'.trans (eqC.symm.trans (hmAC ▸ eqA)))
              · exact Or.inr (Or.inr h')
            · refine Or.inr (Or.inr (Or.inr fun m hm ↦ ?_))
              have hfin : ∀ x : Fin 5, 2 ≤ x.1 → x = 2 ∨ x = 3 ∨ x = 4 := by decide
              have hm3 : m = mA ∨ m = mC ∨ m = mD := by
                rcases hfin m hm with rfl | rfl | rfl <;>
                  rcases hfin mA hmA with rfl | rfl | rfl <;>
                  rcases hfin mC hmC with rfl | rfl | rfl <;>
                  rcases hfin mD hmD with rfl | rfl | rfl <;>
                  first | exact absurd rfl hmCD | exact absurd rfl hmAD |
                    exact absurd rfl hmAC | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                    exact Or.inr (Or.inr rfl)
              rcases hm3 with rfl | rfl | rfl
              · exact Or.inl eqA
              · exact Or.inr (Or.inl eqC)
              · exact Or.inr (Or.inr eqD)
      · push Not at hA
        refine Or.inr (Or.inr (Or.inl fun m hm ↦ ?_))
        rcases h m hm with h' | h' | h' | h'
        exacts [(hA m hm h').elim, Or.inr (Or.inl h'), Or.inl h', Or.inr (Or.inr h')]
    · push Not at hC
      refine Or.inr (Or.inl fun m hm ↦ ?_)
      rcases h m hm with h' | h' | h' | h'
      exacts [Or.inl h', Or.inr (Or.inl h'), (hC m hm h').elim, Or.inr (Or.inr h')]
  · push Not at hD
    refine Or.inl fun m hm ↦ ?_
    rcases h m hm with h' | h' | h' | h'
    exacts [Or.inl h', Or.inr (Or.inl h'), Or.inr (Or.inr h'), (hD m hm h').elim]

private lemma V5_ncard_of_ne_one {m : Fin 5} (hm : m ≠ 1) : (V5 m).ncard = 3 := by
  have hm1 : m.1 ≠ 1 := fun h1 ↦ hm (Fin.ext h1)
  rw [V5_ncard m, ite_eq_right_iff.mpr fun h ↦ (hm1 h).elim]

private lemma ne_zero_of_two_le {m : Fin 5} (hm : 2 ≤ m.1) : m ≠ 0 :=
  Fin.ne_of_val_ne (by omega)

private lemma ne_one_of_two_le {m : Fin 5} (hm : 2 ≤ m.1) : m ≠ 1 :=
  Fin.ne_of_val_ne (by omega)

private lemma bc_ge_three {S : Set E5} {m : Fin 5} (hm : m ≠ 1) (h : V5 m ⊆ S) :
    3 ≤ (S ∩ V5 m).ncard := by
  rw [Set.inter_eq_right.mpr h, V5_ncard_of_ne_one hm]

private lemma bc_ge_two {S : Set E5} (h : V5 1 ⊆ S) : 2 ≤ (S ∩ V5 1).ncard := by
  rw [Set.inter_eq_right.mpr h, V5_ncard 1]; norm_num

private lemma bc_mono {A B : Set E5} (h : A ⊆ B) (m : Fin 5) :
    (A ∩ V5 m).ncard ≤ (B ∩ V5 m).ncard :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h) (Set.toFinite _)

private lemma MR5_dual_rk_le_eight_of_sub {S : Set E5} {m : Fin 5} (hm : 2 ≤ m.1)
    (hsub : S ⊆ (V5 1 ∪ V5 m)ᶜ) : MR5✶.rk S ≤ 8 :=
  (MR5✶.rk_mono hsub).trans_eq (MR5_dual_rk_compl_v1_union_eq_eight hm)

private lemma rk9_of_miss {S : Set E5} {i j k m : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1)
    (h0 : m = 0 ∨ V5 0 ⊆ S) (h1 : m = 1 ∨ V5 1 ⊆ S) (hi' : m = i ∨ V5 i ⊆ S)
    (hj' : m = j ∨ V5 j ⊆ S) (hk' : m = k ∨ V5 k ⊆ S) : MR5✶.rk S = 9 := by
  apply MR5_dual_rk_eq_nine_of_ten_le
  rw [ncard_eq_sum_perm S hij hik hjk hi hj hk]
  have b0 : (if m = 0 then 0 else 3) ≤ (S ∩ V5 0).ncard := by
    split_ifs with h
    · exact Nat.zero_le _
    · exact bc_ge_three (by decide) (h0.resolve_left h)
  have b1 : (if m = 1 then 0 else 2) ≤ (S ∩ V5 1).ncard := by
    split_ifs with h
    · exact Nat.zero_le _
    · exact bc_ge_two (h1.resolve_left h)
  have bi : (if m = i then 0 else 3) ≤ (S ∩ V5 i).ncard := by
    split_ifs with h
    · exact Nat.zero_le _
    · exact bc_ge_three (ne_one_of_two_le hi) (hi'.resolve_left h)
  have bj : (if m = j then 0 else 3) ≤ (S ∩ V5 j).ncard := by
    split_ifs with h
    · exact Nat.zero_le _
    · exact bc_ge_three (ne_one_of_two_le hj) (hj'.resolve_left h)
  have bk : (if m = k then 0 else 3) ≤ (S ∩ V5 k).ncard := by
    split_ifs with h
    · exact Nat.zero_le _
    · exact bc_ge_three (ne_one_of_two_le hk) (hk'.resolve_left h)
  have hsum : 10 ≤ (if m = 0 then 0 else 3) + (if m = 1 then 0 else 2) +
      (if m = i then 0 else 3) + (if m = j then 0 else 3) + (if m = k then 0 else 3) := by
    rcases perm_split hij hik hjk hi hj hk m with rfl | rfl | rfl | rfl | rfl <;>
      simp [hij, hij.symm, hik, hik.symm, hjk, hjk.symm,
        ne_zero_of_two_le hi, (ne_zero_of_two_le hi).symm,
        ne_zero_of_two_le hj, (ne_zero_of_two_le hj).symm,
        ne_zero_of_two_le hk, (ne_zero_of_two_le hk).symm,
        ne_one_of_two_le hi, (ne_one_of_two_le hi).symm,
        ne_one_of_two_le hj, (ne_one_of_two_le hj).symm,
        ne_one_of_two_le hk, (ne_one_of_two_le hk).symm]
  omega

private lemma rk_le_six_of_pair {S : Set E5} {a b : Fin 5} (ha : a ≠ 1) (hb : b ≠ 1)
    (h : S ⊆ V5 a ∪ V5 b) : MR5✶.rk S ≤ 6 := by
  have hu := Set.ncard_union_le (V5 a) (V5 b)
  rw [V5_ncard_of_ne_one ha, V5_ncard_of_ne_one hb] at hu
  exact (MR5_dual_rk_le_ncard S).trans ((Set.ncard_le_ncard h (Set.toFinite _)).trans (by omega))

private lemma rk_le_three_of_single {S : Set E5} {a : Fin 5} (ha : a ≠ 1) (h : S ⊆ V5 a) :
    MR5✶.rk S ≤ 3 :=
  (MR5_dual_rk_le_ncard S).trans
    ((Set.ncard_le_ncard h (Set.toFinite _)).trans (by rw [V5_ncard_of_ne_one ha]))

private lemma rk_le_six_add_of_sub3 {S : Set E5} (a b c : Fin 5) (h : S ⊆ V5 a ∪ V5 b ∪ V5 c)
    (ha : a ≠ 1) (hb : b ≠ 1) : MR5✶.rk S ≤ 6 + (S ∩ V5 c).ncard := by
  have hsplit : S ⊆ (V5 a ∪ V5 b) ∪ (S ∩ V5 c) := fun x hx ↦ by
    rcases h hx with (h' | h') | h'
    exacts [Or.inl (Or.inl h'), Or.inl (Or.inr h'), Or.inr ⟨hx, h'⟩]
  have hu := Set.ncard_union_le (V5 a ∪ V5 b) (S ∩ V5 c)
  have hu2 := Set.ncard_union_le (V5 a) (V5 b)
  rw [V5_ncard_of_ne_one ha, V5_ncard_of_ne_one hb] at hu2
  exact (MR5_dual_rk_le_ncard S).trans ((Set.ncard_le_ncard hsplit (Set.toFinite _)).trans
    (by omega))

private lemma bc_le_three {S : Set E5} {a : Fin 5} (ha : a.1 ≠ 1) : (S ∩ V5 a).ncard ≤ 3 := by
  have h := blockCard_le S a; simpa [ha] using h

private lemma rk_le_of_v1_sub {S : Set E5} {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1) :
    MR5✶.rk S ≤ min 9 ((S ∩ V5 0).ncard + 2 +
      (S ∩ V5 i).ncard + (S ∩ V5 j).ncard + (S ∩ V5 k).ncard) := by
  have h1 := MR5_dual_rk_le_nine S; have h2 := MR5_dual_rk_le_ncard S; have h3 := blockCard_le S 1
  simp only [Fin.val_one, ↓reduceIte] at h3
  rw [ncard_eq_sum_perm S hij hik hjk hi hj hk] at h2; omega

private lemma rk_ge_of_blocks {S : Set E5} {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1) {a0 a1 ai aj ak : ℕ}
    (h0 : a0 ≤ (S ∩ V5 0).ncard) (h1 : a1 ≤ (S ∩ V5 1).ncard)
    (hi' : ai ≤ (S ∩ V5 i).ncard) (hj' : aj ≤ (S ∩ V5 j).ncard)
    (hk' : ak ≤ (S ∩ V5 k).ncard) :
    min (a0 + a1 + ai + aj + ak) 10 - 1 ≤ MR5✶.rk S := by
  have hge := MR5_dual_rk_ge_of_subset (Set.Subset.refl S)
  rw [ncard_eq_sum_perm S hij hik hjk hi hj hk] at hge; omega

private lemma rk_ge_x0_x2_blocks {X : Fin 5 → Set E5} {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1)
    (h2 : V5 1 ⊆ X 2) (h0j : V5 j ⊆ X 0) (h0k : V5 k ⊆ X 0) :
    min ((X 2 ∩ V5 0).ncard + 2 + (X 2 ∩ V5 i).ncard + 3 + 3) 10 - 1 ≤ MR5✶.rk (X 0 ∪ X 2) :=
  rk_ge_of_blocks hij hik hjk hi hj hk (S := X 0 ∪ X 2) (bc_mono Set.subset_union_right 0)
    (bc_ge_two (h2.trans Set.subset_union_right)) (bc_mono Set.subset_union_right i)
    (bc_ge_three (ne_one_of_two_le hj) (h0j.trans Set.subset_union_left))
    (bc_ge_three (ne_one_of_two_le hk) (h0k.trans Set.subset_union_left))

private lemma rk_ge_x1_x2_blocks {X : Fin 5 → Set E5} {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1)
    (h2 : V5 1 ⊆ X 2) (h1i : V5 i ⊆ X 1) {ak : ℕ}
    (hak : ak ≤ ((X 1 ∪ X 2) ∩ V5 k).ncard) :
    min ((X 2 ∩ V5 0).ncard + 2 + 3 + (X 2 ∩ V5 j).ncard + ak) 10 - 1 ≤ MR5✶.rk (X 1 ∪ X 2) :=
  rk_ge_of_blocks hij hik hjk hi hj hk (S := X 1 ∪ X 2) (bc_mono Set.subset_union_right 0)
    (bc_ge_two (h2.trans Set.subset_union_right))
    (bc_ge_three (ne_one_of_two_le hi) (h1i.trans Set.subset_union_left))
    (bc_mono Set.subset_union_right j) hak

private lemma bc_le_three_perm {S : Set E5} {i j k : Fin 5} (hi : 2 ≤ i.1) (hj : 2 ≤ j.1)
    (hk : 2 ≤ k.1) :
    (S ∩ V5 0).ncard ≤ 3 ∧ (S ∩ V5 i).ncard ≤ 3 ∧ (S ∩ V5 j).ncard ≤ 3 ∧
      (S ∩ V5 k).ncard ≤ 3 :=
  ⟨bc_le_three (by decide : (0 : Fin 5).1 ≠ 1), bc_le_three (by omega),
   bc_le_three (by omega), bc_le_three (by omega)⟩

private lemma subcase1_1 {X : Fin 5 → Set E5} {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1)
    (h2 : V5 1 ⊆ X 2) (h01 : X 0 ∪ X 1 = V5 2 ∪ V5 3 ∪ V5 4)
    (h04 : X 0 ∪ X 4 = (V5 1 ∪ V5 i)ᶜ) (h14 : X 1 ∪ X 4 = (V5 1 ∪ V5 j)ᶜ)
    (h13 : X 1 ∪ X 3 = (V5 1 ∪ V5 k)ᶜ) :
    MR5✶.kinserLHS 5 X ≤ MR5✶.kinserRHS 5 X := by
  have h01p : X 0 ∪ X 1 = V5 i ∪ V5 j ∪ V5 k :=
    h01.trans (v5_union_234_eq_perm hij hik hjk hi hj hk)
  have h04p : X 0 ∪ X 4 = V5 0 ∪ V5 j ∪ V5 k :=
    h04.trans (compl_v1_union_eq_perm hij hik hjk hi hj hk)
  have h14p : X 1 ∪ X 4 = V5 0 ∪ V5 i ∪ V5 k :=
    h14.trans (compl_v1_union_eq_perm hij.symm hjk hik hj hi hk)
  have h13p : X 1 ∪ X 3 = V5 0 ∪ V5 i ∪ V5 j :=
    h13.trans (compl_v1_union_eq_perm hik.symm hjk.symm hij hk hi hj)
  have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
  have hX1 : X 1 = V5 i := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h01p x; have hb := Set.ext_iff.mp h04p x
    have hc := Set.ext_iff.mp h14p x; have hd := Set.ext_iff.mp h13p x
    simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hb hc hd ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := ha.mp (Or.inr h); have := hc.mp (Or.inl h); have := hd.mp (Or.inl h); omega
    · rcases ha.mpr (Or.inl (Or.inl h)) with hx0 | hx1
      · have := hb.mp (Or.inl hx0); omega
      · exact hx1
  have hX0 : X 0 = V5 j ∪ V5 k := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h01p x; have hb := Set.ext_iff.mp h04p x
    rw [hX1] at ha; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hb ⊢
    exact ⟨fun h ↦ by have := ha.mp (Or.inl h); have := hb.mp (Or.inl h); omega,
      fun h ↦ by rcases ha.mpr (by tauto) with hx0 | hxi <;> [exact hx0; omega]⟩
  have hX4 : X 4 = V5 0 ∪ V5 k := Set.ext fun x ↦ by
    have hb := Set.ext_iff.mp h04p x; have hc := Set.ext_iff.mp h14p x
    rw [hX1] at hc; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hb hc ⊢
    exact ⟨fun h ↦ by have := hb.mp (Or.inr h); have := hc.mp (Or.inr h); omega,
      fun h ↦ by rcases hc.mpr (by tauto) with hxi | hx4 <;> [omega; exact hx4]⟩
  have hX3_sub : X 3 ⊆ V5 0 ∪ V5 j ∪ V5 i := fun x hx ↦ by
    rcases (h13p ▸ Set.subset_union_right : X 3 ⊆ V5 0 ∪ V5 i ∪ V5 j) hx with (h | h) | h
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  have hX3_sup : V5 0 ∪ V5 j ⊆ X 3 := fun x hx ↦ by
    have hd := (Set.ext_iff.mp h13p x).mpr (hx.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr)
    rw [hX1] at hd; rcases hd with hxi | hx3
    · simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hx hxi; omega
    · exact hx3
  have hi1 := ne_one_of_two_le hi; have hj1 := ne_one_of_two_le hj; have hk1 := ne_one_of_two_le hk
  have h0j : V5 j ⊆ X 0 := hX0 ▸ Set.subset_union_left
  have h0k : V5 k ⊆ X 0 := hX0 ▸ Set.subset_union_right
  have h1i : V5 i ⊆ X 1 := hX1.symm.subset
  have h30 : V5 0 ⊆ X 3 := Set.subset_union_left.trans hX3_sup
  have h3j : V5 j ⊆ X 3 := Set.subset_union_right.trans hX3_sup
  have h40 : V5 0 ⊆ X 4 := hX4 ▸ Set.subset_union_left
  have h4k : V5 k ⊆ X 4 := hX4 ▸ Set.subset_union_right
  let rg := fun S {a0 a1 ai aj ak} h0 h1 hi' hj' hk' ↦
    rk_ge_of_blocks hij hik hjk hi hj hk (S := S) (a0 := a0) (a1 := a1) (ai := ai) (aj := aj)
      (ak := ak) h0 h1 hi' hj' hk'
  have l_x2 := rk_le_of_v1_sub hij hik hjk hi hj hk (S := X 2)
  have l_x3a : MR5✶.rk (X 3) ≤ 8 := MR5_dual_rk_le_eight_of_sub hk (h13 ▸ Set.subset_union_right)
  have l_x3b := rk_le_six_add_of_sub3 0 j i hX3_sub (by decide) hj1
  have l_x4 := rk_le_six_of_pair (by decide) hk1 hX4.subset
  have l_01 : MR5✶.rk (X 0 ∪ X 1) = 9 := h01 ▸ MR5_dual_rk_compl_v01_eq_nine
  have l_024 : MR5✶.rk (X 0 ∪ X 2 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := i)
    (Or.inr (h40.trans Set.subset_union_right))
    (Or.inr ((h2.trans Set.subset_union_right).trans Set.subset_union_left)) (Or.inl rfl)
    (Or.inr ((h0j.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr (h4k.trans Set.subset_union_right))
  have l_123 : MR5✶.rk (X 1 ∪ X 2 ∪ X 3) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := k)
    (Or.inr (h30.trans Set.subset_union_right))
    (Or.inr ((h2.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr ((h1i.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr (h3j.trans Set.subset_union_right)) (Or.inl rfl)
  have l_134 : MR5✶.rk (X 1 ∪ X 3 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := 1)
    (Or.inr (h40.trans Set.subset_union_right)) (Or.inl rfl)
    (Or.inr ((h1i.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr ((h3j.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr (h4k.trans Set.subset_union_right))
  have r_02 := rk_ge_x0_x2_blocks hij hik hjk hi hj hk h2 h0j h0k
  have r_04 : MR5✶.rk (X 0 ∪ X 4) = 8 := h04 ▸ MR5_dual_rk_compl_v1_union_eq_eight hi
  have r_12 := rk_ge_x1_x2_blocks hij hik hjk hi hj hk h2 h1i (bc_mono Set.subset_union_right k)
  have r_13 := rg (X 1 ∪ X 3) (bc_ge_three (by decide) (h30.trans Set.subset_union_right))
    (Nat.zero_le _) (bc_ge_three hi1 (h1i.trans Set.subset_union_left))
    (bc_ge_three hj1 (h3j.trans Set.subset_union_right)) (Nat.zero_le _)
  have r_14 : MR5✶.rk (X 1 ∪ X 4) = 8 := h14 ▸ MR5_dual_rk_compl_v1_union_eq_eight hj
  have r_23a := rg (X 2 ∪ X 3) (bc_ge_three (by decide) (h30.trans Set.subset_union_right))
    (bc_ge_two (h2.trans Set.subset_union_left)) (bc_mono Set.subset_union_left i)
    (bc_ge_three hj1 (h3j.trans Set.subset_union_right)) (bc_mono Set.subset_union_left k)
  have r_23b := rg (X 2 ∪ X 3) (bc_ge_three (by decide) (h30.trans Set.subset_union_right))
    (bc_ge_two (h2.trans Set.subset_union_left)) (bc_mono Set.subset_union_right i)
    (bc_ge_three hj1 (h3j.trans Set.subset_union_right)) (bc_mono Set.subset_union_left k)
  have r_34 := rg (X 3 ∪ X 4) (bc_ge_three (by decide) (h30.trans Set.subset_union_left))
    (Nat.zero_le _) (bc_mono Set.subset_union_left i)
    (bc_ge_three hj1 (h3j.trans Set.subset_union_left))
    (bc_ge_three hk1 (h4k.trans Set.subset_union_right))
  obtain ⟨_, _, _, _⟩ := bc_le_three_perm hi hj hk (S := X 2)
  have _ := bc_le_three (S := X 3) (a := i) (by omega)
  have _ := MR5✶.rk_mono (Set.subset_union_right : X 2 ⊆ X 0 ∪ X 2)
  rw [kinserLHS_five_eq, kinserRHS_five_eq]; omega

private lemma subcase1_2 {X : Fin 5 → Set E5} {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1)
    (h2 : V5 1 ⊆ X 2) (h01 : X 0 ∪ X 1 = V5 2 ∪ V5 3 ∪ V5 4)
    (h04 : X 0 ∪ X 4 = (V5 1 ∪ V5 i)ᶜ) (h14 : X 1 ∪ X 4 = (V5 1 ∪ V5 j)ᶜ)
    (h34 : X 3 ∪ X 4 = (V5 1 ∪ V5 k)ᶜ) :
    MR5✶.kinserLHS 5 X ≤ MR5✶.kinserRHS 5 X := by
  have h01p : X 0 ∪ X 1 = V5 i ∪ V5 j ∪ V5 k :=
    h01.trans (v5_union_234_eq_perm hij hik hjk hi hj hk)
  have h04p : X 0 ∪ X 4 = V5 0 ∪ V5 j ∪ V5 k :=
    h04.trans (compl_v1_union_eq_perm hij hik hjk hi hj hk)
  have h14p : X 1 ∪ X 4 = V5 0 ∪ V5 i ∪ V5 k :=
    h14.trans (compl_v1_union_eq_perm hij.symm hjk hik hj hi hk)
  have h34p : X 3 ∪ X 4 = V5 0 ∪ V5 i ∪ V5 j :=
    h34.trans (compl_v1_union_eq_perm hik.symm hjk.symm hij hk hi hj)
  have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
  have hX4 : X 4 = V5 0 := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h04p x; have hb := Set.ext_iff.mp h14p x
    have hc := Set.ext_iff.mp h34p x; have hd := Set.ext_iff.mp h01p x
    simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hb hc hd ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := ha.mp (Or.inr h); have := hb.mp (Or.inr h); have := hc.mp (Or.inr h); omega
    · rcases ha.mpr (Or.inl (Or.inl h)) with hx0 | hx4
      · have := hd.mp (Or.inl hx0); omega
      · exact hx4
  have hX0 : X 0 = V5 j ∪ V5 k := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h04p x; have hd := Set.ext_iff.mp h01p x
    rw [hX4] at ha; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hd ⊢
    exact ⟨fun h ↦ by have := ha.mp (Or.inl h); have := hd.mp (Or.inl h); omega,
      fun h ↦ by rcases ha.mpr (by tauto) with hx0 | hx4 <;> [exact hx0; omega]⟩
  have hX1 : X 1 = V5 i ∪ V5 k := Set.ext fun x ↦ by
    have hb := Set.ext_iff.mp h14p x; have hd := Set.ext_iff.mp h01p x
    rw [hX4] at hb; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hb hd ⊢
    exact ⟨fun h ↦ by have := hb.mp (Or.inl h); have := hd.mp (Or.inr h); omega,
      fun h ↦ by rcases hb.mpr (by tauto) with hx1 | hx4 <;> [exact hx1; omega]⟩
  have hX3_sub : X 3 ⊆ V5 i ∪ V5 j ∪ V5 0 := fun x hx ↦ by
    rcases (h34p ▸ Set.subset_union_left : X 3 ⊆ V5 0 ∪ V5 i ∪ V5 j) hx with (h | h) | h
    exacts [Or.inr h, Or.inl (Or.inl h), Or.inl (Or.inr h)]
  have hX3_sup : V5 i ∪ V5 j ⊆ X 3 := fun x hx ↦ by
    have hc := (Set.ext_iff.mp h34p x).mpr (hx.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr)
    rw [hX4] at hc; rcases hc with hx3 | h0'
    · exact hx3
    · simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hx h0'; omega
  have hi1 := ne_one_of_two_le hi; have hj1 := ne_one_of_two_le hj; have hk1 := ne_one_of_two_le hk
  have h0j : V5 j ⊆ X 0 := hX0 ▸ Set.subset_union_left
  have h0k : V5 k ⊆ X 0 := hX0 ▸ Set.subset_union_right
  have h1i : V5 i ⊆ X 1 := hX1 ▸ Set.subset_union_left
  have h1k : V5 k ⊆ X 1 := hX1 ▸ Set.subset_union_right
  have h3i : V5 i ⊆ X 3 := Set.subset_union_left.trans hX3_sup
  have h3j : V5 j ⊆ X 3 := Set.subset_union_right.trans hX3_sup
  have h40 : V5 0 ⊆ X 4 := hX4.symm.subset
  let rg := fun S {a0 a1 ai aj ak} h0 h1 hi' hj' hk' ↦
    rk_ge_of_blocks hij hik hjk hi hj hk (S := S) (a0 := a0) (a1 := a1) (ai := ai) (aj := aj)
      (ak := ak) h0 h1 hi' hj' hk'
  have l_x2 := rk_le_of_v1_sub hij hik hjk hi hj hk (S := X 2)
  have l_x3a : MR5✶.rk (X 3) ≤ 8 := MR5_dual_rk_le_eight_of_sub hk (h34 ▸ Set.subset_union_left)
  have l_x3b := rk_le_six_add_of_sub3 i j 0 hX3_sub hi1 hj1
  have l_x4 := rk_le_three_of_single (by decide) hX4.subset
  have l_01 : MR5✶.rk (X 0 ∪ X 1) = 9 := h01 ▸ MR5_dual_rk_compl_v01_eq_nine
  have l_024 : MR5✶.rk (X 0 ∪ X 2 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := i)
    (Or.inr (h40.trans Set.subset_union_right))
    (Or.inr ((h2.trans Set.subset_union_right).trans Set.subset_union_left)) (Or.inl rfl)
    (Or.inr ((h0j.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr ((h0k.trans Set.subset_union_left).trans Set.subset_union_left))
  have l_123 : MR5✶.rk (X 1 ∪ X 2 ∪ X 3) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := 0)
    (Or.inl rfl) (Or.inr ((h2.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr ((h1i.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr (h3j.trans Set.subset_union_right))
    (Or.inr ((h1k.trans Set.subset_union_left).trans Set.subset_union_left))
  have l_134 : MR5✶.rk (X 1 ∪ X 3 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := 1)
    (Or.inr (h40.trans Set.subset_union_right)) (Or.inl rfl)
    (Or.inr ((h1i.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr ((h3j.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr ((h1k.trans Set.subset_union_left).trans Set.subset_union_left))
  have r_02 := rk_ge_x0_x2_blocks hij hik hjk hi hj hk h2 h0j h0k
  have r_04 : MR5✶.rk (X 0 ∪ X 4) = 8 := h04 ▸ MR5_dual_rk_compl_v1_union_eq_eight hi
  have r_12 := rk_ge_x1_x2_blocks hij hik hjk hi hj hk h2 h1i
    (bc_ge_three hk1 (h1k.trans Set.subset_union_left))
  have r_13 := rg (X 1 ∪ X 3) (Nat.zero_le _) (Nat.zero_le _)
    (bc_ge_three hi1 (h1i.trans Set.subset_union_left))
    (bc_ge_three hj1 (h3j.trans Set.subset_union_right))
    (bc_ge_three hk1 (h1k.trans Set.subset_union_left))
  have r_14 : MR5✶.rk (X 1 ∪ X 4) = 8 := h14 ▸ MR5_dual_rk_compl_v1_union_eq_eight hj
  have r_23a := rg (X 2 ∪ X 3) (bc_mono Set.subset_union_left 0)
    (bc_ge_two (h2.trans Set.subset_union_left))
    (bc_ge_three hi1 (h3i.trans Set.subset_union_right))
    (bc_ge_three hj1 (h3j.trans Set.subset_union_right)) (bc_mono Set.subset_union_left k)
  have r_23b := rg (X 2 ∪ X 3) (bc_mono Set.subset_union_right 0)
    (bc_ge_two (h2.trans Set.subset_union_left))
    (bc_ge_three hi1 (h3i.trans Set.subset_union_right))
    (bc_ge_three hj1 (h3j.trans Set.subset_union_right)) (bc_mono Set.subset_union_left k)
  have r_34 : MR5✶.rk (X 3 ∪ X 4) = 8 := h34 ▸ MR5_dual_rk_compl_v1_union_eq_eight hk
  obtain ⟨_, _, _, _⟩ := bc_le_three_perm hi hj hk (S := X 2)
  have _ := bc_le_three (S := X 3) (by decide : (0 : Fin 5).1 ≠ 1)
  have _ := MR5✶.rk_mono (Set.subset_union_right : X 2 ⊆ X 0 ∪ X 2)
  have _ := MR5✶.rk_mono (Set.subset_union_right : X 3 ⊆ X 2 ∪ X 3)
  rw [kinserLHS_five_eq, kinserRHS_five_eq]; omega

private lemma subcase1_3 {X : Fin 5 → Set E5} {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1)
    (h2 : V5 1 ⊆ X 2) (h01 : X 0 ∪ X 1 = V5 2 ∪ V5 3 ∪ V5 4)
    (h13 : X 1 ∪ X 3 = (V5 1 ∪ V5 i)ᶜ) (h14 : X 1 ∪ X 4 = (V5 1 ∪ V5 j)ᶜ)
    (h34 : X 3 ∪ X 4 = (V5 1 ∪ V5 k)ᶜ) :
    MR5✶.kinserLHS 5 X ≤ MR5✶.kinserRHS 5 X := by
  have h01p : X 0 ∪ X 1 = V5 i ∪ V5 j ∪ V5 k :=
    h01.trans (v5_union_234_eq_perm hij hik hjk hi hj hk)
  have h13p : X 1 ∪ X 3 = V5 0 ∪ V5 j ∪ V5 k :=
    h13.trans (compl_v1_union_eq_perm hij hik hjk hi hj hk)
  have h14p : X 1 ∪ X 4 = V5 0 ∪ V5 i ∪ V5 k :=
    h14.trans (compl_v1_union_eq_perm hij.symm hjk hik hj hi hk)
  have h34p : X 3 ∪ X 4 = V5 0 ∪ V5 i ∪ V5 j :=
    h34.trans (compl_v1_union_eq_perm hik.symm hjk.symm hij hk hi hj)
  have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
  have hX1 : X 1 = V5 k := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h01p x; have hb := Set.ext_iff.mp h13p x
    have hc := Set.ext_iff.mp h14p x; have hd := Set.ext_iff.mp h34p x
    simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hb hc hd ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := ha.mp (Or.inr h); have := hb.mp (Or.inl h); have := hc.mp (Or.inl h); omega
    · rcases hb.mpr (Or.inr h) with hx1 | hx3
      · exact hx1
      · have := hd.mp (Or.inl hx3); omega
  have hX3 : X 3 = V5 0 ∪ V5 j := Set.ext fun x ↦ by
    have hb := Set.ext_iff.mp h13p x; have hd := Set.ext_iff.mp h34p x
    rw [hX1] at hb; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hb hd ⊢
    exact ⟨fun h ↦ by have := hb.mp (Or.inr h); have := hd.mp (Or.inl h); omega,
      fun h ↦ by rcases hb.mpr (by tauto) with hxk | hx3 <;> [omega; exact hx3]⟩
  have hX4 : X 4 = V5 0 ∪ V5 i := Set.ext fun x ↦ by
    have hc := Set.ext_iff.mp h14p x; have hd := Set.ext_iff.mp h34p x
    rw [hX1] at hc; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hc hd ⊢
    exact ⟨fun h ↦ by have := hc.mp (Or.inr h); have := hd.mp (Or.inr h); omega,
      fun h ↦ by rcases hc.mpr (by tauto) with hxk | hx4 <;> [omega; exact hx4]⟩
  have hX0_sup : V5 i ∪ V5 j ⊆ X 0 := fun x hx ↦ by
    have ha := (Set.ext_iff.mp h01p x).mpr (hx.elim (fun h ↦ Or.inl (Or.inl h))
      (fun h ↦ Or.inl (Or.inr h)))
    rw [hX1] at ha; rcases ha with hx0 | hxk
    · exact hx0
    · simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hx hxk; omega
  have hi1 := ne_one_of_two_le hi; have hj1 := ne_one_of_two_le hj; have hk1 := ne_one_of_two_le hk
  have h0i : V5 i ⊆ X 0 := Set.subset_union_left.trans hX0_sup
  have h0j : V5 j ⊆ X 0 := Set.subset_union_right.trans hX0_sup
  have h1k : V5 k ⊆ X 1 := hX1.symm.subset
  have h30 : V5 0 ⊆ X 3 := hX3 ▸ Set.subset_union_left
  have h3j : V5 j ⊆ X 3 := hX3 ▸ Set.subset_union_right
  have h40 : V5 0 ⊆ X 4 := hX4 ▸ Set.subset_union_left
  have h4i : V5 i ⊆ X 4 := hX4 ▸ Set.subset_union_right
  let rg := fun S {a0 a1 ai aj ak} h0 h1 hi' hj' hk' ↦
    rk_ge_of_blocks hij hik hjk hi hj hk (S := S) (a0 := a0) (a1 := a1) (ai := ai) (aj := aj)
      (ak := ak) h0 h1 hi' hj' hk'
  have l_x2 := rk_le_of_v1_sub hij hik hjk hi hj hk (S := X 2)
  have l_x3 := rk_le_six_of_pair (by decide) hj1 hX3.subset
  have l_x4 := rk_le_six_of_pair (by decide) hi1 hX4.subset
  have l_01 : MR5✶.rk (X 0 ∪ X 1) = 9 := h01 ▸ MR5_dual_rk_compl_v01_eq_nine
  have l_024 : MR5✶.rk (X 0 ∪ X 2 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := k)
    (Or.inr (h40.trans Set.subset_union_right))
    (Or.inr ((h2.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr ((h0i.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr ((h0j.trans Set.subset_union_left).trans Set.subset_union_left)) (Or.inl rfl)
  have l_123 : MR5✶.rk (X 1 ∪ X 2 ∪ X 3) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := i)
    (Or.inr (h30.trans Set.subset_union_right))
    (Or.inr ((h2.trans Set.subset_union_right).trans Set.subset_union_left)) (Or.inl rfl)
    (Or.inr (h3j.trans Set.subset_union_right))
    (Or.inr ((h1k.trans Set.subset_union_left).trans Set.subset_union_left))
  have l_134 : MR5✶.rk (X 1 ∪ X 3 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := 1)
    (Or.inr (h40.trans Set.subset_union_right)) (Or.inl rfl)
    (Or.inr (h4i.trans Set.subset_union_right))
    (Or.inr ((h3j.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr ((h1k.trans Set.subset_union_left).trans Set.subset_union_left))
  have r_02a := rg (X 0 ∪ X 2) (bc_mono Set.subset_union_right 0)
    (bc_ge_two (h2.trans Set.subset_union_right))
    (bc_ge_three hi1 (h0i.trans Set.subset_union_left))
    (bc_ge_three hj1 (h0j.trans Set.subset_union_left)) (bc_mono Set.subset_union_right k)
  have r_04 := rg (X 0 ∪ X 4) (bc_ge_three (by decide) (h40.trans Set.subset_union_right))
    (Nat.zero_le _) (bc_ge_three hi1 (h0i.trans Set.subset_union_left))
    (bc_ge_three hj1 (h0j.trans Set.subset_union_left)) (Nat.zero_le _)
  have r_12 := rg (X 1 ∪ X 2) (bc_mono Set.subset_union_right 0)
    (bc_ge_two (h2.trans Set.subset_union_right)) (bc_mono Set.subset_union_right i)
    (bc_mono Set.subset_union_right j) (bc_ge_three hk1 (h1k.trans Set.subset_union_left))
  have r_13 : MR5✶.rk (X 1 ∪ X 3) = 8 := h13 ▸ MR5_dual_rk_compl_v1_union_eq_eight hi
  have r_14 : MR5✶.rk (X 1 ∪ X 4) = 8 := h14 ▸ MR5_dual_rk_compl_v1_union_eq_eight hj
  have r_23 := rg (X 2 ∪ X 3) (bc_ge_three (by decide) (h30.trans Set.subset_union_right))
    (bc_ge_two (h2.trans Set.subset_union_left)) (bc_mono Set.subset_union_left i)
    (bc_ge_three hj1 (h3j.trans Set.subset_union_right)) (bc_mono Set.subset_union_left k)
  have r_34 : MR5✶.rk (X 3 ∪ X 4) = 8 := h34 ▸ MR5_dual_rk_compl_v1_union_eq_eight hk
  have _ := bc_le_three (S := X 2) (by decide : (0 : Fin 5).1 ≠ 1)
  have _ := bc_le_three (S := X 2) (a := i) (by omega)
  have _ := bc_le_three (S := X 2) (a := j) (by omega)
  have _ := bc_le_three (S := X 2) (a := k) (by omega)
  have _ := MR5✶.rk_mono (Set.subset_union_right : X 2 ⊆ X 0 ∪ X 2)
  rw [kinserLHS_five_eq, kinserRHS_five_eq]; omega

private lemma subcase1_4 {X : Fin 5 → Set E5} {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1)
    (h2 : V5 1 ⊆ X 2) (h01 : X 0 ∪ X 1 = V5 2 ∪ V5 3 ∪ V5 4)
    (h04 : X 0 ∪ X 4 = (V5 1 ∪ V5 i)ᶜ) (h13 : X 1 ∪ X 3 = (V5 1 ∪ V5 j)ᶜ)
    (h34 : X 3 ∪ X 4 = (V5 1 ∪ V5 k)ᶜ) :
    MR5✶.kinserLHS 5 X ≤ MR5✶.kinserRHS 5 X := by
  have h01p : X 0 ∪ X 1 = V5 i ∪ V5 j ∪ V5 k :=
    h01.trans (v5_union_234_eq_perm hij hik hjk hi hj hk)
  have h04p : X 0 ∪ X 4 = V5 0 ∪ V5 j ∪ V5 k :=
    h04.trans (compl_v1_union_eq_perm hij hik hjk hi hj hk)
  have h13p : X 1 ∪ X 3 = V5 0 ∪ V5 i ∪ V5 k :=
    h13.trans (compl_v1_union_eq_perm hij.symm hjk hik hj hi hk)
  have h34p : X 3 ∪ X 4 = V5 0 ∪ V5 i ∪ V5 j :=
    h34.trans (compl_v1_union_eq_perm hik.symm hjk.symm hij hk hi hj)
  have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
  have hX0 : X 0 = V5 j ∪ V5 k := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h01p x; have hb := Set.ext_iff.mp h04p x
    have hc := Set.ext_iff.mp h13p x; have hd := Set.ext_iff.mp h34p x
    simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hb hc hd ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := ha.mp (Or.inl h); have := hb.mp (Or.inl h); omega
    · rcases h with hj' | hk'
      · rcases ha.mpr (Or.inl (Or.inr hj')) with hx0 | hx1
        · exact hx0
        · have := hc.mp (Or.inl hx1); omega
      · rcases hb.mpr (Or.inr hk') with hx0 | hx4
        · exact hx0
        · have := hd.mp (Or.inr hx4); omega
  have hX1 : X 1 = V5 i ∪ V5 k := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h01p x; have hc := Set.ext_iff.mp h13p x
    have hd := Set.ext_iff.mp h34p x
    rw [hX0] at ha; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hc hd ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := ha.mp (Or.inr h); have := hc.mp (Or.inl h); omega
    · rcases h with hi' | hk'
      · rcases ha.mpr (Or.inl (Or.inl hi')) with hx0 | hx1 <;> [omega; exact hx1]
      · rcases hc.mpr (Or.inr hk') with hx1 | hx3
        · exact hx1
        · have := hd.mp (Or.inl hx3); omega
  have hX3 : X 3 = V5 0 ∪ V5 i := Set.ext fun x ↦ by
    have hc := Set.ext_iff.mp h13p x; have hd := Set.ext_iff.mp h34p x
    rw [hX1] at hc; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hc hd ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := hc.mp (Or.inr h); have := hd.mp (Or.inl h); omega
    · rcases h with h0' | hi'
      · rcases hc.mpr (Or.inl (Or.inl h0')) with hx1 | hx3 <;> [omega; exact hx3]
      · rcases hd.mpr (Or.inl (Or.inr hi')) with hx3 | hx4
        · exact hx3
        · have := (Set.ext_iff.mp h04p x).mp (Or.inr hx4)
          simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at this; omega
  have hX4 : X 4 = V5 0 ∪ V5 j := Set.ext fun x ↦ by
    have hb := Set.ext_iff.mp h04p x; have hd := Set.ext_iff.mp h34p x
    rw [hX0] at hb; rw [hX3] at hd
    simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hb hd ⊢
    exact ⟨fun h ↦ by have := hb.mp (Or.inr h); have := hd.mp (Or.inr h); omega,
      fun h ↦ h.elim
        (fun h0 ↦ (hb.mpr (Or.inl (Or.inl h0))).elim (fun hx0 ↦ by omega) id)
        (fun hj' ↦ (hd.mpr (Or.inr hj')).elim (fun hx3 ↦ by omega) id)⟩
  have hi1 := ne_one_of_two_le hi; have hj1 := ne_one_of_two_le hj; have hk1 := ne_one_of_two_le hk
  have h0j : V5 j ⊆ X 0 := hX0 ▸ Set.subset_union_left
  have h0k : V5 k ⊆ X 0 := hX0 ▸ Set.subset_union_right
  have h1i : V5 i ⊆ X 1 := hX1 ▸ Set.subset_union_left
  have h1k : V5 k ⊆ X 1 := hX1 ▸ Set.subset_union_right
  have h30 : V5 0 ⊆ X 3 := hX3 ▸ Set.subset_union_left
  have h3i : V5 i ⊆ X 3 := hX3 ▸ Set.subset_union_right
  have h40 : V5 0 ⊆ X 4 := hX4 ▸ Set.subset_union_left
  have h4j : V5 j ⊆ X 4 := hX4 ▸ Set.subset_union_right
  let rg := fun S {a0 a1 ai aj ak} h0 h1 hi' hj' hk' ↦
    rk_ge_of_blocks hij hik hjk hi hj hk (S := S) (a0 := a0) (a1 := a1) (ai := ai) (aj := aj)
      (ak := ak) h0 h1 hi' hj' hk'
  have l_x2 := rk_le_of_v1_sub hij hik hjk hi hj hk (S := X 2)
  have l_x3 := rk_le_six_of_pair (by decide) hi1 hX3.subset
  have l_x4 := rk_le_six_of_pair (by decide) hj1 hX4.subset
  have l_01 : MR5✶.rk (X 0 ∪ X 1) = 9 := h01 ▸ MR5_dual_rk_compl_v01_eq_nine
  have l_024 : MR5✶.rk (X 0 ∪ X 2 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := i)
    (Or.inr (h40.trans Set.subset_union_right))
    (Or.inr ((h2.trans Set.subset_union_right).trans Set.subset_union_left)) (Or.inl rfl)
    (Or.inr (h4j.trans Set.subset_union_right))
    (Or.inr ((h0k.trans Set.subset_union_left).trans Set.subset_union_left))
  have l_123 : MR5✶.rk (X 1 ∪ X 2 ∪ X 3) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := j)
    (Or.inr (h30.trans Set.subset_union_right))
    (Or.inr ((h2.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr (h3i.trans Set.subset_union_right)) (Or.inl rfl)
    (Or.inr ((h1k.trans Set.subset_union_left).trans Set.subset_union_left))
  have l_134 : MR5✶.rk (X 1 ∪ X 3 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := 1)
    (Or.inr (h40.trans Set.subset_union_right)) (Or.inl rfl)
    (Or.inr ((h1i.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr (h4j.trans Set.subset_union_right))
    (Or.inr ((h1k.trans Set.subset_union_left).trans Set.subset_union_left))
  have r_02 := rk_ge_x0_x2_blocks hij hik hjk hi hj hk h2 h0j h0k
  have r_04 : MR5✶.rk (X 0 ∪ X 4) = 8 := h04 ▸ MR5_dual_rk_compl_v1_union_eq_eight hi
  have r_12 := rk_ge_x1_x2_blocks hij hik hjk hi hj hk h2 h1i
    (bc_ge_three hk1 (h1k.trans Set.subset_union_left))
  have r_13 : MR5✶.rk (X 1 ∪ X 3) = 8 := h13 ▸ MR5_dual_rk_compl_v1_union_eq_eight hj
  have r_14 : MR5✶.rk (X 1 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := 1)
    (Or.inr (h40.trans Set.subset_union_right)) (Or.inl rfl)
    (Or.inr (h1i.trans Set.subset_union_left)) (Or.inr (h4j.trans Set.subset_union_right))
    (Or.inr (h1k.trans Set.subset_union_left))
  have r_23 := rg (X 2 ∪ X 3) (bc_ge_three (by decide) (h30.trans Set.subset_union_right))
    (bc_ge_two (h2.trans Set.subset_union_left))
    (bc_ge_three hi1 (h3i.trans Set.subset_union_right))
    (bc_mono Set.subset_union_left j) (bc_mono Set.subset_union_left k)
  have r_34 : MR5✶.rk (X 3 ∪ X 4) = 8 := h34 ▸ MR5_dual_rk_compl_v1_union_eq_eight hk
  obtain ⟨_, _, _, _⟩ := bc_le_three_perm hi hj hk (S := X 2)
  have _ := MR5✶.rk_mono (Set.subset_union_right : X 2 ⊆ X 0 ∪ X 2)
  rw [kinserLHS_five_eq, kinserRHS_five_eq]; omega

private lemma subcase2_1 {X : Fin 5 → Set E5} {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1)
    (h3 : V5 1 ⊆ X 3) (h01 : X 0 ∪ X 1 = V5 2 ∪ V5 3 ∪ V5 4)
    (h02 : X 0 ∪ X 2 = (V5 1 ∪ V5 i)ᶜ) (h12 : X 1 ∪ X 2 = (V5 1 ∪ V5 j)ᶜ)
    (h14 : X 1 ∪ X 4 = (V5 1 ∪ V5 k)ᶜ) :
    MR5✶.kinserLHS 5 X ≤ MR5✶.kinserRHS 5 X := by
  have h01p : X 0 ∪ X 1 = V5 i ∪ V5 j ∪ V5 k :=
    h01.trans (v5_union_234_eq_perm hij hik hjk hi hj hk)
  have h02p : X 0 ∪ X 2 = V5 0 ∪ V5 j ∪ V5 k :=
    h02.trans (compl_v1_union_eq_perm hij hik hjk hi hj hk)
  have h12p : X 1 ∪ X 2 = V5 0 ∪ V5 i ∪ V5 k :=
    h12.trans (compl_v1_union_eq_perm hij.symm hjk hik hj hi hk)
  have h14p : X 1 ∪ X 4 = V5 0 ∪ V5 i ∪ V5 j :=
    h14.trans (compl_v1_union_eq_perm hik.symm hjk.symm hij hk hi hj)
  have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
  have hX1 : X 1 = V5 i := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h01p x; have hb := Set.ext_iff.mp h02p x
    have hc := Set.ext_iff.mp h12p x; have hd := Set.ext_iff.mp h14p x
    simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hb hc hd ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := ha.mp (Or.inr h); have := hc.mp (Or.inl h); have := hd.mp (Or.inl h); omega
    · rcases ha.mpr (Or.inl (Or.inl h)) with hx0 | hx1
      · have := hb.mp (Or.inl hx0); omega
      · exact hx1
  have hX0 : X 0 = V5 j ∪ V5 k := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h01p x; have hb := Set.ext_iff.mp h02p x
    rw [hX1] at ha; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hb ⊢
    exact ⟨fun h ↦ by have := ha.mp (Or.inl h); have := hb.mp (Or.inl h); omega,
      fun h ↦ by rcases ha.mpr (by tauto) with hx0 | hxi <;> [exact hx0; omega]⟩
  have hX2 : X 2 = V5 0 ∪ V5 k := Set.ext fun x ↦ by
    have hb := Set.ext_iff.mp h02p x; have hc := Set.ext_iff.mp h12p x
    rw [hX1] at hc; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hb hc ⊢
    exact ⟨fun h ↦ by have := hb.mp (Or.inr h); have := hc.mp (Or.inr h); omega,
      fun h ↦ by rcases hc.mpr (by tauto) with hxi | hx2 <;> [omega; exact hx2]⟩
  have hX4_sub : X 4 ⊆ V5 0 ∪ V5 j ∪ V5 i := fun x hx ↦ by
    rcases (h14p ▸ Set.subset_union_right : X 4 ⊆ V5 0 ∪ V5 i ∪ V5 j) hx with (h | h) | h
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  have hX4_sup : V5 0 ∪ V5 j ⊆ X 4 := fun x hx ↦ by
    have hd := (Set.ext_iff.mp h14p x).mpr (hx.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr)
    rw [hX1] at hd; rcases hd with hxi | hx4
    · simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hx hxi; omega
    · exact hx4
  have h024_eq : X 0 ∪ X 2 ∪ X 4 = X 0 ∪ X 4 := by
    have h2sub : X 2 ⊆ X 0 ∪ X 4 := hX2.subset.trans fun x hx ↦ hx.elim
      (fun h ↦ Or.inr (hX4_sup (Or.inl h))) (fun h ↦ Or.inl (hX0 ▸ Or.inr h))
    exact Set.Subset.antisymm (Set.union_subset (Set.union_subset Set.subset_union_left h2sub)
      Set.subset_union_right) (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
      Set.subset_union_right)
  have hi1 := ne_one_of_two_le hi; have hj1 := ne_one_of_two_le hj; have hk1 := ne_one_of_two_le hk
  have h0j : V5 j ⊆ X 0 := hX0 ▸ Set.subset_union_left
  have h0k : V5 k ⊆ X 0 := hX0 ▸ Set.subset_union_right
  have h1i : V5 i ⊆ X 1 := hX1.symm.subset
  have h20 : V5 0 ⊆ X 2 := hX2 ▸ Set.subset_union_left
  have h2k : V5 k ⊆ X 2 := hX2 ▸ Set.subset_union_right
  have h40 : V5 0 ⊆ X 4 := Set.subset_union_left.trans hX4_sup
  have h4j : V5 j ⊆ X 4 := Set.subset_union_right.trans hX4_sup
  let rg := fun S {a0 a1 ai aj ak} h0 h1 hi' hj' hk' ↦
    rk_ge_of_blocks hij hik hjk hi hj hk (S := S) (a0 := a0) (a1 := a1) (ai := ai) (aj := aj)
      (ak := ak) h0 h1 hi' hj' hk'
  have l_x2 := rk_le_six_of_pair (by decide) hk1 hX2.subset
  have l_x3 := rk_le_of_v1_sub hij hik hjk hi hj hk (S := X 3)
  have l_x4a : MR5✶.rk (X 4) ≤ 8 := MR5_dual_rk_le_eight_of_sub hk (h14 ▸ Set.subset_union_right)
  have l_x4b := rk_le_six_add_of_sub3 0 j i hX4_sub (by decide) hj1
  have l_01 : MR5✶.rk (X 0 ∪ X 1) = 9 := h01 ▸ MR5_dual_rk_compl_v01_eq_nine
  have l_024 : MR5✶.rk (X 0 ∪ X 2 ∪ X 4) = MR5✶.rk (X 0 ∪ X 4) := congrArg MR5✶.rk h024_eq
  have l_123 : MR5✶.rk (X 1 ∪ X 2 ∪ X 3) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := j)
    (Or.inr (h20.trans (Set.subset_union_right.trans Set.subset_union_left)))
    (Or.inr (h3.trans Set.subset_union_right))
    (Or.inr ((h1i.trans Set.subset_union_left).trans Set.subset_union_left)) (Or.inl rfl)
    (Or.inr ((h2k.trans Set.subset_union_right).trans Set.subset_union_left))
  have l_134 : MR5✶.rk (X 1 ∪ X 3 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := k)
    (Or.inr (h40.trans Set.subset_union_right))
    (Or.inr ((h3.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr ((h1i.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr (h4j.trans Set.subset_union_right)) (Or.inl rfl)
  have r_02 : MR5✶.rk (X 0 ∪ X 2) = 8 := h02 ▸ MR5_dual_rk_compl_v1_union_eq_eight hi
  have r_12 : MR5✶.rk (X 1 ∪ X 2) = 8 := h12 ▸ MR5_dual_rk_compl_v1_union_eq_eight hj
  have r_13 := rg (X 1 ∪ X 3) (bc_mono Set.subset_union_right 0)
    (bc_ge_two (h3.trans Set.subset_union_right))
    (bc_ge_three hi1 (h1i.trans Set.subset_union_left))
    (bc_mono Set.subset_union_right j) (bc_mono Set.subset_union_right k)
  have r_14 : MR5✶.rk (X 1 ∪ X 4) = 8 := h14 ▸ MR5_dual_rk_compl_v1_union_eq_eight hk
  have r_23 := rg (X 2 ∪ X 3) (bc_ge_three (by decide) (h20.trans Set.subset_union_left))
    (bc_ge_two (h3.trans Set.subset_union_right)) (bc_mono Set.subset_union_right i)
    (bc_mono Set.subset_union_right j) (bc_ge_three hk1 (h2k.trans Set.subset_union_left))
  have r_34a := rg (X 3 ∪ X 4) (bc_ge_three (by decide) (h40.trans Set.subset_union_right))
    (bc_ge_two (h3.trans Set.subset_union_left)) (bc_mono Set.subset_union_left i)
    (bc_ge_three hj1 (h4j.trans Set.subset_union_right)) (bc_mono Set.subset_union_left k)
  have r_34b := rg (X 3 ∪ X 4) (bc_ge_three (by decide) (h40.trans Set.subset_union_right))
    (bc_ge_two (h3.trans Set.subset_union_left)) (bc_mono Set.subset_union_right i)
    (bc_ge_three hj1 (h4j.trans Set.subset_union_right)) (bc_mono Set.subset_union_left k)
  have _ := bc_le_three (S := X 3) (by decide : (0 : Fin 5).1 ≠ 1)
  have _ := bc_le_three (S := X 3) (a := i) (by omega)
  have _ := bc_le_three (S := X 3) (a := j) (by omega)
  have _ := bc_le_three (S := X 3) (a := k) (by omega)
  have _ := bc_le_three (S := X 4) (a := i) (by omega)
  have _ := MR5✶.rk_mono (Set.subset_union_right : X 3 ⊆ X 1 ∪ X 3)
  have _ := MR5✶.rk_mono (Set.subset_union_left : X 3 ⊆ X 3 ∪ X 4)
  rw [kinserLHS_five_eq, kinserRHS_five_eq]; omega

private lemma subcase2_2 {X : Fin 5 → Set E5} {i j k : Fin 5}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 2 ≤ i.1) (hj : 2 ≤ j.1) (hk : 2 ≤ k.1)
    (h3 : V5 1 ⊆ X 3) (h01 : X 0 ∪ X 1 = V5 2 ∪ V5 3 ∪ V5 4)
    (h02 : X 0 ∪ X 2 = (V5 1 ∪ V5 i)ᶜ) (h04 : X 0 ∪ X 4 = (V5 1 ∪ V5 j)ᶜ)
    (h12 : X 1 ∪ X 2 = (V5 1 ∪ V5 k)ᶜ) :
    MR5✶.kinserLHS 5 X ≤ MR5✶.kinserRHS 5 X := by
  have h01p : X 0 ∪ X 1 = V5 i ∪ V5 j ∪ V5 k :=
    h01.trans (v5_union_234_eq_perm hij hik hjk hi hj hk)
  have h02p : X 0 ∪ X 2 = V5 0 ∪ V5 j ∪ V5 k :=
    h02.trans (compl_v1_union_eq_perm hij hik hjk hi hj hk)
  have h04p : X 0 ∪ X 4 = V5 0 ∪ V5 i ∪ V5 k :=
    h04.trans (compl_v1_union_eq_perm hij.symm hjk hik hj hi hk)
  have h12p : X 1 ∪ X 2 = V5 0 ∪ V5 i ∪ V5 j :=
    h12.trans (compl_v1_union_eq_perm hik.symm hjk.symm hij hk hi hj)
  have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
  have hX0 : X 0 = V5 k := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h01p x; have hb := Set.ext_iff.mp h02p x
    have hc := Set.ext_iff.mp h04p x; have hd := Set.ext_iff.mp h12p x
    simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hb hc hd ⊢
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := ha.mp (Or.inl h); have := hb.mp (Or.inl h); have := hc.mp (Or.inl h); omega
    · rcases ha.mpr (Or.inr h) with hx0 | hx1
      · exact hx0
      · have := hd.mp (Or.inl hx1); omega
  have hX1 : X 1 = V5 i ∪ V5 j := Set.ext fun x ↦ by
    have ha := Set.ext_iff.mp h01p x; have hd := Set.ext_iff.mp h12p x
    rw [hX0] at ha; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at ha hd ⊢
    exact ⟨fun h ↦ by have := ha.mp (Or.inr h); have := hd.mp (Or.inl h); omega,
      fun h ↦ by rcases ha.mpr (by tauto) with hxk | hx1 <;> [omega; exact hx1]⟩
  have hX2 : X 2 = V5 0 ∪ V5 j := Set.ext fun x ↦ by
    have hb := Set.ext_iff.mp h02p x; have hd := Set.ext_iff.mp h12p x
    rw [hX0] at hb; simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hb hd ⊢
    exact ⟨fun h ↦ by have := hb.mp (Or.inr h); have := hd.mp (Or.inr h); omega,
      fun h ↦ by rcases hb.mpr (by tauto) with hxk | hx2 <;> [omega; exact hx2]⟩
  have hX4_sub : X 4 ⊆ V5 0 ∪ V5 i ∪ V5 k := h04p ▸ Set.subset_union_right
  have hX4_sup : V5 0 ∪ V5 i ⊆ X 4 := fun x hx ↦ by
    have hc := (Set.ext_iff.mp h04p x).mpr (hx.elim (fun h ↦ Or.inl (Or.inl h))
      (fun h ↦ Or.inl (Or.inr h)))
    rw [hX0] at hc; rcases hc with hxk | hx4
    · simp only [Set.mem_union, mem_V5_iff, Fin.ext_iff] at hx hxk; omega
    · exact hx4
  have hi1 := ne_one_of_two_le hi; have hj1 := ne_one_of_two_le hj; have hk1 := ne_one_of_two_le hk
  have h0k : V5 k ⊆ X 0 := hX0.symm.subset
  have h1i : V5 i ⊆ X 1 := hX1 ▸ Set.subset_union_left
  have h1j : V5 j ⊆ X 1 := hX1 ▸ Set.subset_union_right
  have h20 : V5 0 ⊆ X 2 := hX2 ▸ Set.subset_union_left
  have h2j : V5 j ⊆ X 2 := hX2 ▸ Set.subset_union_right
  have h40 : V5 0 ⊆ X 4 := Set.subset_union_left.trans hX4_sup
  have h4i : V5 i ⊆ X 4 := Set.subset_union_right.trans hX4_sup
  let rg := fun S {a0 a1 ai aj ak} h0 h1 hi' hj' hk' ↦
    rk_ge_of_blocks hij hik hjk hi hj hk (S := S) (a0 := a0) (a1 := a1) (ai := ai) (aj := aj)
      (ak := ak) h0 h1 hi' hj' hk'
  have l_x2 := rk_le_six_of_pair (by decide) hj1 hX2.subset
  have l_x3 := rk_le_of_v1_sub hij hik hjk hi hj hk (S := X 3)
  have l_x4a : MR5✶.rk (X 4) ≤ 8 := MR5_dual_rk_le_eight_of_sub hj (h04 ▸ Set.subset_union_right)
  have l_x4b := rk_le_six_add_of_sub3 0 i k hX4_sub (by decide) hi1
  have l_01 : MR5✶.rk (X 0 ∪ X 1) = 9 := h01 ▸ MR5_dual_rk_compl_v01_eq_nine
  have l_024 : MR5✶.rk (X 0 ∪ X 2 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := 1)
    (Or.inr (h40.trans Set.subset_union_right)) (Or.inl rfl)
    (Or.inr (h4i.trans Set.subset_union_right))
    (Or.inr ((h2j.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr ((h0k.trans Set.subset_union_left).trans Set.subset_union_left))
  have l_123 : MR5✶.rk (X 1 ∪ X 2 ∪ X 3) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := k)
    (Or.inr ((h20.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr (h3.trans Set.subset_union_right))
    (Or.inr ((h1i.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr ((h1j.trans Set.subset_union_left).trans Set.subset_union_left)) (Or.inl rfl)
  have l_134 : MR5✶.rk (X 1 ∪ X 3 ∪ X 4) = 9 := rk9_of_miss hij hik hjk hi hj hk (m := k)
    (Or.inr (h40.trans Set.subset_union_right))
    (Or.inr ((h3.trans Set.subset_union_right).trans Set.subset_union_left))
    (Or.inr ((h1i.trans Set.subset_union_left).trans Set.subset_union_left))
    (Or.inr ((h1j.trans Set.subset_union_left).trans Set.subset_union_left)) (Or.inl rfl)
  have r_02 : MR5✶.rk (X 0 ∪ X 2) = 8 := h02 ▸ MR5_dual_rk_compl_v1_union_eq_eight hi
  have r_04 : MR5✶.rk (X 0 ∪ X 4) = 8 := h04 ▸ MR5_dual_rk_compl_v1_union_eq_eight hj
  have r_12 : MR5✶.rk (X 1 ∪ X 2) = 8 := h12 ▸ MR5_dual_rk_compl_v1_union_eq_eight hk
  have r_13 := rg (X 1 ∪ X 3) (bc_mono Set.subset_union_right 0)
    (bc_ge_two (h3.trans Set.subset_union_right))
    (bc_ge_three hi1 (h1i.trans Set.subset_union_left))
    (bc_ge_three hj1 (h1j.trans Set.subset_union_left)) (bc_mono Set.subset_union_right k)
  have r_14 := rg (X 1 ∪ X 4) (bc_ge_three (by decide) (h40.trans Set.subset_union_right))
    (Nat.zero_le _) (bc_ge_three hi1 (h1i.trans Set.subset_union_left))
    (bc_ge_three hj1 (h1j.trans Set.subset_union_left)) (bc_mono Set.subset_union_right k)
  have r_23 := rg (X 2 ∪ X 3) (bc_ge_three (by decide) (h20.trans Set.subset_union_left))
    (bc_ge_two (h3.trans Set.subset_union_right)) (bc_mono Set.subset_union_right i)
    (bc_ge_three hj1 (h2j.trans Set.subset_union_left)) (bc_mono Set.subset_union_right k)
  have r_34a := rg (X 3 ∪ X 4) (bc_ge_three (by decide) (h40.trans Set.subset_union_right))
    (bc_ge_two (h3.trans Set.subset_union_left))
    (bc_ge_three hi1 (h4i.trans Set.subset_union_right))
    (bc_mono Set.subset_union_left j) (bc_mono Set.subset_union_left k)
  have r_34b := rg (X 3 ∪ X 4) (bc_ge_three (by decide) (h40.trans Set.subset_union_right))
    (bc_ge_two (h3.trans Set.subset_union_left))
    (bc_ge_three hi1 (h4i.trans Set.subset_union_right))
    (bc_mono Set.subset_union_left j) (bc_mono Set.subset_union_right k)
  have _ := bc_le_three (S := X 3) (by decide : (0 : Fin 5).1 ≠ 1)
  have _ := bc_le_three (S := X 3) (a := i) (by omega)
  have _ := bc_le_three (S := X 3) (a := j) (by omega)
  have _ := bc_le_three (S := X 3) (a := k) (by omega)
  have _ := bc_le_three (S := X 4) (a := k) (by omega)
  have _ := MR5✶.rk_mono (Set.subset_union_right : X 3 ⊆ X 2 ∪ X 3)
  have _ := MR5✶.rk_mono (Set.subset_union_left : X 3 ⊆ X 3 ∪ X 4)
  rw [kinserLHS_five_eq, kinserRHS_five_eq]; omega

private lemma not_compl_of_v1_sub {m : Fin 5} {A B : Set E5} (h : V5 1 ⊆ A) :
    (V5 1 ∪ V5 m)ᶜ ≠ A ∪ B := fun heq ↦ by
  obtain ⟨x, hx⟩ := V5_nonempty 1
  exact (heq ▸ Or.inl (h hx) : x ∈ (V5 1 ∪ V5 m)ᶜ) (Or.inl hx)

private lemma not_compl_of_sub_234 {m : Fin 5} (hm : 2 ≤ m.1) {A B : Set E5}
    (hA : A ⊆ V5 2 ∪ V5 3 ∪ V5 4) (hB : B ⊆ V5 2 ∪ V5 3 ∪ V5 4) :
    (V5 1 ∪ V5 m)ᶜ ≠ A ∪ B := fun heq ↦ by
  obtain ⟨x, hx⟩ := V5_nonempty 0
  have hx_mem : x ∈ (V5 1 ∪ V5 m)ᶜ := by
    rintro (h1 | hm')
    · exact absurd ((mem_V5_iff.mp hx).symm.trans (mem_V5_iff.mp h1)) (by decide)
    · have := (mem_V5_iff.mp hm').symm.trans (mem_V5_iff.mp hx); omega
  rcases Set.union_subset hA hB (heq ▸ hx_mem) with (h | h) | h <;>
    exact absurd ((mem_V5_iff.mp hx).symm.trans (mem_V5_iff.mp h)) (by decide)

private lemma not_v234_eq_of_v1_sub {A : Set E5} (h : V5 1 ⊆ A) : V5 2 ∪ V5 3 ∪ V5 4 ≠ A :=
  fun heq ↦ by
    obtain ⟨x, hx⟩ := V5_nonempty 1
    rcases heq ▸ h hx with (h' | h') | h' <;>
      exact absurd ((mem_V5_iff.mp hx).symm.trans (mem_V5_iff.mp h')) (by decide)

private lemma case1_contradiction {X : Fin 5 → Set E5} (hflat : ∀ i, MR5✶.IsFlat (X i))
    (hbad : MR5✶.kinserRHS 5 X < MR5✶.kinserLHS 5 X) (h2 : V5 1 ⊆ X 2) : False := by
  obtain ⟨hlhs, hrhs, _⟩ := badFlatFamily_props hflat hbad
  have h01 : X 0 ∪ X 1 = V5 2 ∪ V5 3 ∪ V5 4 := by
    rcases hlhs with h | h | h | h
    · exact h.symm
    · exact (not_v234_eq_of_v1_sub ((h2.trans Set.subset_union_right).trans Set.subset_union_left)
        h).elim
    · exact (not_v234_eq_of_v1_sub ((h2.trans Set.subset_union_right).trans Set.subset_union_left)
        h).elim
    · exfalso
      have h1sub : X 1 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
        (Set.subset_union_left.trans Set.subset_union_left).trans h.symm.subset
      have h3sub : X 3 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
        (Set.subset_union_right.trans Set.subset_union_left).trans h.symm.subset
      have h4sub : X 4 ⊆ V5 2 ∪ V5 3 ∪ V5 4 := Set.subset_union_right.trans h.symm.subset
      have h2opt : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = X 0 ∪ X 4 := fun m hm ↦ by
        rcases hrhs m hm with h' | h' | h' | h' | h' | h' | h'
        · exact absurd (Set.union_comm (X 0) (X 2) ▸ h') (not_compl_of_v1_sub h2)
        · exact h'
        · exact absurd (Set.union_comm (X 1) (X 2) ▸ h') (not_compl_of_v1_sub h2)
        · exact absurd h' (not_compl_of_sub_234 hm h1sub h3sub)
        · exact absurd h' (not_compl_of_sub_234 hm h1sub h4sub)
        · exact absurd h' (not_compl_of_v1_sub h2)
        · exact absurd h' (not_compl_of_sub_234 hm h3sub h4sub)
      exact compl_v1_ne_two_opts (B := X 0 ∪ X 4) fun m hm ↦ Or.inl (h2opt m hm)
  have h4 : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = X 0 ∪ X 4 ∨ (V5 1 ∪ V5 m)ᶜ = X 1 ∪ X 4 ∨
      (V5 1 ∪ V5 m)ᶜ = X 1 ∪ X 3 ∨ (V5 1 ∪ V5 m)ᶜ = X 3 ∪ X 4 := fun m hm ↦ by
    rcases hrhs m hm with h' | h' | h' | h' | h' | h' | h'
    · exact absurd (Set.union_comm (X 0) (X 2) ▸ h') (not_compl_of_v1_sub h2)
    · exact Or.inl h'
    · exact absurd (Set.union_comm (X 1) (X 2) ▸ h') (not_compl_of_v1_sub h2)
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inl h')
    · exact absurd h' (not_compl_of_v1_sub h2)
    · exact Or.inr (Or.inr (Or.inr h'))
  rcases mem_four_imp_mem_three h4 with h' | h' | h' | h'
  · obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk, h04, h14, h13⟩ := exists_perm234_of_three h'
    have := subcase1_1 hij hik hjk hi hj hk h2 h01 h04.symm h14.symm h13.symm; omega
  · obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk, h04, h14, h34⟩ := exists_perm234_of_three h'
    have := subcase1_2 hij hik hjk hi hj hk h2 h01 h04.symm h14.symm h34.symm; omega
  · obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk, h13, h14, h34⟩ := exists_perm234_of_three h'
    have := subcase1_3 hij hik hjk hi hj hk h2 h01 h13.symm h14.symm h34.symm; omega
  · obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk, h04, h13, h34⟩ := exists_perm234_of_three h'
    have := subcase1_4 hij hik hjk hi hj hk h2 h01 h04.symm h13.symm h34.symm; omega

private lemma case2_contradiction {X : Fin 5 → Set E5} (hflat : ∀ i, MR5✶.IsFlat (X i))
    (hbad : MR5✶.kinserRHS 5 X < MR5✶.kinserLHS 5 X) (h3 : V5 1 ⊆ X 3) : False := by
  obtain ⟨hlhs, hrhs, _⟩ := badFlatFamily_props hflat hbad
  have h01 : X 0 ∪ X 1 = V5 2 ∪ V5 3 ∪ V5 4 := by
    rcases hlhs with h | h | h | h
    · exact h.symm
    · exfalso
      have h0sub : X 0 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
        (Set.subset_union_left.trans Set.subset_union_left).trans h.symm.subset
      have h2sub : X 2 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
        (Set.subset_union_right.trans Set.subset_union_left).trans h.symm.subset
      have h4sub : X 4 ⊆ V5 2 ∪ V5 3 ∪ V5 4 := Set.subset_union_right.trans h.symm.subset
      have h2opt : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = X 1 ∪ X 2 ∨ (V5 1 ∪ V5 m)ᶜ = X 1 ∪ X 4 :=
        fun m hm ↦ by
          rcases hrhs m hm with h' | h' | h' | h' | h' | h' | h'
          · exact absurd h' (not_compl_of_sub_234 hm h0sub h2sub)
          · exact absurd h' (not_compl_of_sub_234 hm h0sub h4sub)
          · exact Or.inl h'
          · exact absurd (Set.union_comm (X 1) (X 3) ▸ h') (not_compl_of_v1_sub h3)
          · exact Or.inr h'
          · exact absurd (Set.union_comm (X 2) (X 3) ▸ h') (not_compl_of_v1_sub h3)
          · exact absurd h' (not_compl_of_v1_sub h3)
      exact compl_v1_ne_two_opts h2opt
    · exact (not_v234_eq_of_v1_sub (h3.trans Set.subset_union_right) h).elim
    · exact (not_v234_eq_of_v1_sub ((h3.trans Set.subset_union_right).trans Set.subset_union_left)
        h).elim
  have h4 : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = X 0 ∪ X 2 ∨ (V5 1 ∪ V5 m)ᶜ = X 1 ∪ X 2 ∨
      (V5 1 ∪ V5 m)ᶜ = X 1 ∪ X 4 ∨ (V5 1 ∪ V5 m)ᶜ = X 0 ∪ X 4 := fun m hm ↦ by
    rcases hrhs m hm with h' | h' | h' | h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr h'))
    · exact Or.inr (Or.inl h')
    · exact absurd (Set.union_comm (X 1) (X 3) ▸ h') (not_compl_of_v1_sub h3)
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact absurd (Set.union_comm (X 2) (X 3) ▸ h') (not_compl_of_v1_sub h3)
    · exact absurd h' (not_compl_of_v1_sub h3)
  rcases mem_four_imp_mem_three h4 with h' | h' | h' | h'
  · obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk, h02, h12, h14⟩ := exists_perm234_of_three h'
    have := subcase2_1 hij hik hjk hi hj hk h3 h01 h02.symm h12.symm h14.symm; omega
  · obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk, h02, h12, h04⟩ := exists_perm234_of_three h'
    have := subcase2_2 hik hij hjk.symm hi hk hj h3 h01 h02.symm h04.symm h12.symm; omega
  · have h'' : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = swap24Fam X 0 ∪ swap24Fam X 2 ∨
        (V5 1 ∪ V5 m)ᶜ = swap24Fam X 1 ∪ swap24Fam X 2 ∨
        (V5 1 ∪ V5 m)ᶜ = swap24Fam X 1 ∪ swap24Fam X 4 := fun m hm ↦ by
      rcases h' m hm with a | a | a; exacts [Or.inr (Or.inl a), Or.inr (Or.inr a), Or.inl a]
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk, h02, h12, h14⟩ := exists_perm234_of_three h''
    have := subcase2_1 (X := swap24Fam X) hij hik hjk hi hj hk h3 h01 h02.symm h12.symm h14.symm
    have hbad' := swap24Fam_bad hbad; omega
  · have h'' : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = swap24Fam X 0 ∪ swap24Fam X 2 ∨
        (V5 1 ∪ V5 m)ᶜ = swap24Fam X 0 ∪ swap24Fam X 4 ∨
        (V5 1 ∪ V5 m)ᶜ = swap24Fam X 1 ∪ swap24Fam X 2 := fun m hm ↦ by
      rcases h' m hm with a | a | a; exacts [Or.inr (Or.inl a), Or.inr (Or.inr a), Or.inl a]
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk, h02, h04, h12⟩ := exists_perm234_of_three h''
    have := subcase2_2 (X := swap24Fam X) hij hik hjk hi hj hk h3 h01 h02.symm h04.symm h12.symm
    have hbad' := swap24Fam_bad hbad; omega

private lemma case3_contradiction {X : Fin 5 → Set E5} (hflat : ∀ i, MR5✶.IsFlat (X i))
    (hbad : MR5✶.kinserRHS 5 X < MR5✶.kinserLHS 5 X) (h1 : V5 1 ⊆ X 1) : False := by
  obtain ⟨hlhs, hrhs, _⟩ := badFlatFamily_props hflat hbad
  have h024 : V5 2 ∪ V5 3 ∪ V5 4 = X 0 ∪ X 2 ∪ X 4 := by
    rcases hlhs with h | h | h | h
    · exact (not_v234_eq_of_v1_sub (h1.trans Set.subset_union_right) h).elim
    · exact h
    · exact (not_v234_eq_of_v1_sub ((h1.trans Set.subset_union_left).trans Set.subset_union_left)
        h).elim
    · exact (not_v234_eq_of_v1_sub ((h1.trans Set.subset_union_left).trans Set.subset_union_left)
        h).elim
  have h0sub : X 0 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
    (Set.subset_union_left.trans Set.subset_union_left).trans h024.symm.subset
  have h2sub : X 2 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
    (Set.subset_union_right.trans Set.subset_union_left).trans h024.symm.subset
  have h4sub : X 4 ⊆ V5 2 ∪ V5 3 ∪ V5 4 := Set.subset_union_right.trans h024.symm.subset
  have h2opt : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = X 2 ∪ X 3 ∨ (V5 1 ∪ V5 m)ᶜ = X 3 ∪ X 4 :=
    fun m hm ↦ by
      rcases hrhs m hm with h' | h' | h' | h' | h' | h' | h'
      · exact absurd h' (not_compl_of_sub_234 hm h0sub h2sub)
      · exact absurd h' (not_compl_of_sub_234 hm h0sub h4sub)
      · exact absurd h' (not_compl_of_v1_sub h1)
      · exact absurd h' (not_compl_of_v1_sub h1)
      · exact absurd h' (not_compl_of_v1_sub h1)
      · exact Or.inl h'
      · exact Or.inr h'
  exact compl_v1_ne_two_opts h2opt

private lemma case4_contradiction {X : Fin 5 → Set E5} (hflat : ∀ i, MR5✶.IsFlat (X i))
    (hbad : MR5✶.kinserRHS 5 X < MR5✶.kinserLHS 5 X) (h0 : V5 1 ⊆ X 0) : False := by
  obtain ⟨hlhs, hrhs, _⟩ := badFlatFamily_props hflat hbad
  rcases hlhs with h | h | h | h
  · exact not_v234_eq_of_v1_sub (h0.trans Set.subset_union_left) h
  · exact not_v234_eq_of_v1_sub ((h0.trans Set.subset_union_left).trans Set.subset_union_left) h
  · have h1sub : X 1 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
      (Set.subset_union_left.trans Set.subset_union_left).trans h.symm.subset
    have h2sub : X 2 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
      (Set.subset_union_right.trans Set.subset_union_left).trans h.symm.subset
    have h3sub : X 3 ⊆ V5 2 ∪ V5 3 ∪ V5 4 := Set.subset_union_right.trans h.symm.subset
    have h2opt : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = X 1 ∪ X 4 ∨ (V5 1 ∪ V5 m)ᶜ = X 3 ∪ X 4 :=
      fun m hm ↦ by
        rcases hrhs m hm with h' | h' | h' | h' | h' | h' | h'
        exacts [absurd h' (not_compl_of_v1_sub h0), absurd h' (not_compl_of_v1_sub h0),
          absurd h' (not_compl_of_sub_234 hm h1sub h2sub),
          absurd h' (not_compl_of_sub_234 hm h1sub h3sub), Or.inl h',
          absurd h' (not_compl_of_sub_234 hm h2sub h3sub), Or.inr h']
    exact compl_v1_ne_two_opts h2opt
  · have h1sub : X 1 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
      (Set.subset_union_left.trans Set.subset_union_left).trans h.symm.subset
    have h3sub : X 3 ⊆ V5 2 ∪ V5 3 ∪ V5 4 :=
      (Set.subset_union_right.trans Set.subset_union_left).trans h.symm.subset
    have h4sub : X 4 ⊆ V5 2 ∪ V5 3 ∪ V5 4 := Set.subset_union_right.trans h.symm.subset
    have h2opt : ∀ m : Fin 5, 2 ≤ m.1 → (V5 1 ∪ V5 m)ᶜ = X 1 ∪ X 2 ∨ (V5 1 ∪ V5 m)ᶜ = X 2 ∪ X 3 :=
      fun m hm ↦ by
        rcases hrhs m hm with h' | h' | h' | h' | h' | h' | h'
        exacts [absurd h' (not_compl_of_v1_sub h0), absurd h' (not_compl_of_v1_sub h0), Or.inl h',
          absurd h' (not_compl_of_sub_234 hm h1sub h3sub),
          absurd h' (not_compl_of_sub_234 hm h1sub h4sub), Or.inr h',
          absurd h' (not_compl_of_sub_234 hm h3sub h4sub)]
    exact compl_v1_ne_two_opts h2opt

end Cases1To4

/-! ### Section 5: Main Theorems (`Kin(5)^- ∈ \mathcal{K}_5^*` and Separation) -/

section MainTheorems

/-- Chapter 5 main theorem (`final2.tex:956-958`, proof `L960-1886`): `Kin(5)^-` belongs to the
dual Kinser class `\mathcal{K}_5^*`. -/
theorem kinserFive_dual_mem : (Matroid.kinserMatroidRelax 5).IsInDualKinserClass 5 := by
  rw [Matroid.isInDualKinserClass_iff]
  change MR5✶.IsInKinserClass 5
  by_contra hnot
  obtain ⟨X₀, hX₀⟩ := (not_isInKinserClass_iff_exists_isBadFamily MR5✶ (by decide)).mp hnot
  obtain ⟨_, _, hbad₀⟩ := (isBadFamily_def MR5✶ 5 X₀).mp hX₀
  obtain ⟨X, hflat, _, hbad⟩ := exists_badFamily_isFlat MR5✶ (by decide : 4 ≤ 5) hbad₀
  obtain ⟨v₀, hv₀⟩ := exists_v1_subset_badFlat hflat hbad
  fin_cases v₀
  · exact case4_contradiction hflat hbad hv₀
  · exact case3_contradiction hflat hbad hv₀
  · exact case1_contradiction hflat hbad hv₀
  · exact case2_contradiction hflat hbad hv₀
  · exact case1_contradiction (swap24Fam_flat hflat) (swap24Fam_bad hbad) hv₀

/-- Chapter 4 theorem (`final2.tex:933-935`): `Kin(5)^-` witnesses `\mathcal{K}_5 ≠ \mathcal{K}_5^*`
by belonging to `\mathcal{K}_5^* \ \mathcal{K}_5`. -/
theorem kinserFive_ne_dual :
    (Matroid.kinserMatroidRelax 5).IsInDualKinserClass 5 ∧
      ¬ (Matroid.kinserMatroidRelax 5).IsInKinserClass 5 :=
  ⟨kinserFive_dual_mem, kinserMatroidRelax_not_isInKinserClass (by decide)⟩

private noncomputable def mapEquivIso {α β : Type*} (M : Matroid α) (f : α ≃ β) :
    M.Iso (M.mapEquiv f) :=
  let g : M.E ≃ (M.mapEquiv f).E :=
    { toFun := fun x ↦ ⟨f x.1, by rw [Matroid.mapEquiv_ground_eq]; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨f.symm y.1, by
        obtain ⟨a, ha, haeq⟩ := Set.mem_of_mem_of_subset y.2
          (Matroid.mapEquiv_ground_eq M f).subset
        rw [← haeq, f.symm_apply_apply]; exact ha⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1) }
  Matroid.Iso.ofForallIndep g fun I ↦ by
    rw [Matroid.mapEquiv_indep_iff]
    have himg : f.symm '' ((↑) '' (g '' I) : Set β) = ((↑) '' I : Set α) := by
      ext a
      constructor
      · rintro ⟨_, ⟨_, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hxI, (f.symm_apply_apply x.1).symm⟩
      · rintro ⟨x, hxI, rfl⟩; exact ⟨f x.1, ⟨g x, ⟨x, hxI, rfl⟩, rfl⟩, f.symm_apply_apply x.1⟩
    rw [himg]

universe u

/-- Chapter 4 theorem (`final2.tex:933-935`): finite matroids in `\mathcal{K}_5` are not closed
under duality (`\mathcal{K}_5 ≠ \mathcal{K}_5^*`). -/
theorem not_isDualClosedClass_finiteKinserFive :
    ¬ Matroid.IsDualClosedClass.{u}
      (fun {γ} (M : Matroid γ) ↦ M.Finite ∧ M.IsInKinserClass 5) := by
  intro hclosed
  let M₀ := (Matroid.kinserMatroidRelax 5)✶
  let N : Matroid (ULift.{u, 0} (Matroid.kinserElem 5)) := M₀.mapEquiv Equiv.ulift.symm
  have hNfin : N.Finite := ⟨Set.toFinite _⟩
  have hNkin : N.IsInKinserClass 5 :=
    (mapEquivIso M₀ Equiv.ulift.symm).isInKinserClass_iff 5 |>.mp
      ((Matroid.isInDualKinserClass_iff _ 5).mp kinserFive_dual_mem)
  have hNd_kin : N✶.IsInKinserClass 5 :=
    ((Matroid.isDualClosedClass_def _).mp hclosed hNfin ⟨hNfin, hNkin⟩).2
  have hNd_eq : N✶ = (Matroid.kinserMatroidRelax 5).mapEquiv Equiv.ulift.symm := by
    dsimp [N, M₀]; rw [← Matroid.mapEquiv_dual, Matroid.dual_dual]
  exact kinserFive_ne_dual.2
    ((mapEquivIso (Matroid.kinserMatroidRelax 5) Equiv.ulift.symm).isInKinserClass_iff 5 |>.mpr
      (hNd_eq ▸ hNd_kin))

end MainTheorems

end Papers.arxiv_1401_0500
