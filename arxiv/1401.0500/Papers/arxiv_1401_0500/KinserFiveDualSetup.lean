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

public import Papers.arxiv_1401_0500.KinserClasses
public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Chapter 5 Setup: Rank Identities, Free-Extension Contractions, and Localization

This module sets up the structural preliminaries for Chapter 5 (`final2.tex:954-1009`) and the
Chapter 4 duality-separation theorem (`final2.tex:933-935`) of Amanda Cameron's *"Kinser
inequalities and related matroids"* inside `namespace Papers.«arxiv-1401.0500»` under standard Lean
axioms.

## Contents

- **Rank and dual rank characterization of `Kin(5)^-`**: rank-4 hyperplane characterization
  for `Matroid.kinserMatroidRelax 5` and dual rank-nullity identity
  `kinserFiveRelax_dual_rk_add_five` (`r^*(S) + 5 = |S| + r(Sᶜ)`).
- **Free-extension representability of contractions (`final2.tex:967-1002`)**: for `e ∈ V_1`,
  `kinserFiveRelax_contractElem_isRepresentableOver` proves
  `(Kin(5)^- ／ {e}).IsRepresentableOver ℚ` by three iterated
  `Matroid.IsRepresentableOver.freeExtend` from `(Kin(5) ／ {e}) ＼ V_0`.
- **Bad-family localization (`final2.tex:961-1007`)**: tightening `V_2 ∪ V_3 ∪ V_4`
  (`V_3 ∪ V_4 ∪ V_5` in the paper's 1-based notation), relaxing `(V_1 ∪ V_j)ᶜ` (`j = 2, 3, 4`),
  forcing `V_1 ⊆ X v₀` (`V_2 ⊆ X_i`), and symmetry reduction `v₀ = 4 ↔ v₀ = 2`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function
open scoped Matroid

/-! ### Section 1: Block Partition and Exact Rank Formulas for `Kin(5)^-` -/

section KinserFiveRank

/-- Helper declaration `E5` for `Kin(5)^-` dual analysis. -/
abbrev E5 : Type := Matroid.kinserElem 5

private noncomputable abbrev M5 : Matroid E5 := Matroid.kinserMatroid 5

/-- Helper declaration `MR5` for `Kin(5)^-` dual analysis. -/
noncomputable abbrev MR5 : Matroid E5 := Matroid.kinserMatroidRelax 5

/-- Helper declaration `V5` for `Kin(5)^-` dual analysis. -/
abbrev V5 (i : Fin 5) : Set E5 := Matroid.kinserPart 5 i

/-- Helper declaration `mem_V5_iff` for `Kin(5)^-` dual analysis. -/
theorem mem_V5_iff {i : Fin 5} {x : E5} : x ∈ V5 i ↔ x.1 = i := by
  dsimp [V5]; rw [Matroid.kinserPart_def]; rfl

private lemma V5_disjoint {i j : Fin 5} (hij : i ≠ j) : Disjoint (V5 i) (V5 j) :=
  Set.disjoint_left.mpr fun _ hxi hxj ↦
    hij ((mem_V5_iff.mp hxi).symm.trans (mem_V5_iff.mp hxj))

/-- Helper declaration `V5_ncard` for `Kin(5)^-` dual analysis. -/
theorem V5_ncard (i : Fin 5) : (V5 i).ncard = if i.1 = 1 then 2 else 3 := by
  let e : Fin (if i.1 = 1 then 2 else 5 - 2) ≃ V5 i :=
    { toFun := fun k ↦ ⟨⟨i, k⟩, mem_V5_iff.mpr rfl⟩
      invFun := fun ⟨x, hx⟩ ↦ (mem_V5_iff.mp hx) ▸ x.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ by
        have hx' := mem_V5_iff.mp hx; subst hx'; rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]

/-- Helper declaration `V5_nonempty` for `Kin(5)^-` dual analysis. -/
theorem V5_nonempty (i : Fin 5) : (V5 i).Nonempty :=
  ⟨⟨i, ⟨0, by split_ifs <;> omega⟩⟩, mem_V5_iff.mpr rfl⟩

private lemma E5_ncard : (Set.univ : Set E5).ncard = 14 := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  change Fintype.card (Σ i : Fin 5, Fin (if i.1 = 1 then 2 else 5 - 2)) = 14
  rw [Fintype.card_sigma]; decide

private lemma MR5_eq_relax : MR5 = M5.relax (V5 0 ∪ V5 1) := by
  dsimp [MR5, M5, V5]; rw [Matroid.kinserMatroidRelax_def]
  split_ifs with h
  · rw [show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, show (⟨1, by omega⟩ : Fin 5) = 1 from rfl]
  · omega

private lemma M5_isCHP_01 : M5.IsCircuitHyperplane (V5 0 ∪ V5 1) := by
  have h := Matroid.kinserMatroid_isCircuitHyperplane_pair (r := 5) (by omega)
    (i := (0 : Fin 5)) (by decide)
  rw [show (⟨1, by omega⟩ : Fin 5) = 1 from rfl] at h
  exact Set.union_comm _ _ ▸ h

private lemma MR5_rankFinite : MR5.RankFinite :=
  MR5_eq_relax ▸ M5_isCHP_01.relax_rankFinite

private lemma MR5_rank : MR5.rank = 5 := by
  rw [MR5_eq_relax, M5_isCHP_01.relax_rank]
  exact Matroid.kinserMatroid_rank (r := 5) (by omega)

private lemma MR5_dual_rank : MR5✶.rank = 9 := by
  have hsum := MR5.rank_add_dual_rank
  have hE : MR5.E.ncard = 14 := by rw [Matroid.kinserMatroidRelax_ground]; exact E5_ncard
  rw [MR5_rank] at hsum; omega

private lemma MR5_loopless : MR5.Loopless :=
  MR5_eq_relax ▸ M5_isCHP_01.relax_loopless

/-- Helper declaration `ncard_eq_sum_blockCard` for `Kin(5)^-` dual analysis. -/
theorem ncard_eq_sum_blockCard (S : Set E5) :
    S.ncard = ∑ i : Fin 5, (S ∩ V5 i).ncard := by
  have hd : ∀ {a b : Fin 5}, a ≠ b → Disjoint (S ∩ V5 a) (S ∩ V5 b) := fun hab ↦
    (V5_disjoint hab).mono Set.inter_subset_right Set.inter_subset_right
  have hS : S = (S ∩ V5 0 ∪ S ∩ V5 1) ∪ (S ∩ V5 2 ∪ (S ∩ V5 3 ∪ S ∩ V5 4)) := by
    ext x; obtain ⟨i, hi⟩ : ∃ i : Fin 5, x.1 = i := ⟨x.1, rfl⟩
    simp only [Set.mem_union, Set.mem_inter_iff, mem_V5_iff]; fin_cases i <;> simp [hi]
  have hd01 : Disjoint (S ∩ V5 0) (S ∩ V5 1) := hd (by decide)
  have hd34 : Disjoint (S ∩ V5 3) (S ∩ V5 4) := hd (by decide)
  have hd2 : Disjoint (S ∩ V5 2) (S ∩ V5 3 ∪ S ∩ V5 4) :=
    Set.disjoint_union_right.mpr ⟨hd (by decide), hd (by decide)⟩
  have hdL : Disjoint (S ∩ V5 0 ∪ S ∩ V5 1) (S ∩ V5 2 ∪ (S ∩ V5 3 ∪ S ∩ V5 4)) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨hd (by decide),
      Set.disjoint_union_right.mpr ⟨hd (by decide), hd (by decide)⟩⟩,
      Set.disjoint_union_right.mpr ⟨hd (by decide),
        Set.disjoint_union_right.mpr ⟨hd (by decide), hd (by decide)⟩⟩⟩
  nth_rw 1 [hS]
  rw [Set.ncard_union_eq hdL (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd01 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd34 (Set.toFinite _) (Set.toFinite _), Fin.sum_univ_five]
  omega

/-- Helper declaration `blockCard_le` for `Kin(5)^-` dual analysis. -/
theorem blockCard_le (S : Set E5) (i : Fin 5) :
    (S ∩ V5 i).ncard ≤ if i.1 = 1 then 2 else 3 := by
  rw [← V5_ncard i]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)

private lemma kinserCycleNext5 (k : Fin 5) (hk : k ∈ Matroid.kinserCycle 5) :
    Matroid.kinserCycleNext 5 k =
      if k.1 = 0 then ⟨2, by omega⟩
      else if k.1 = 2 then ⟨3, by omega⟩
      else if k.1 = 3 then ⟨4, by omega⟩ else ⟨0, by omega⟩ := by
  rw [Matroid.kinserCycle_def] at hk; rw [Matroid.kinserCycleNext_def]; fin_cases k <;> simp_all

private lemma M5_indep_of_le_four {I : Set E5} (hcard : I.ncard ≤ 4) : M5.Indep I := by
  dsimp [M5]; rw [Matroid.kinserMatroid_indep_iff (by omega)]; exact ⟨by omega, fun h ↦ by omega⟩

private lemma M5_indep_five_of_three_blocks {I : Set E5} (hcard : I.ncard = 5)
    {x₁ x₂ x₃ : E5} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) (hx₃ : x₃ ∈ I)
    (h12 : x₁.1 ≠ x₂.1) (h13 : x₁.1 ≠ x₃.1) (h23 : x₂.1 ≠ x₃.1) : M5.Indep I := by
  dsimp [M5]; rw [Matroid.kinserMatroid_indep_iff (by omega)]
  have kill : ∀ {a b : Fin 5}, (∀ x ∈ I, x.1 = a ∨ x.1 = b) → False := fun hm ↦ by
    rcases hm x₁ hx₁ with e1 | e1 <;> rcases hm x₂ hx₂ with e2 | e2 <;>
      rcases hm x₃ hx₃ with e3 | e3 <;> first
        | exact h12 (e1.trans e2.symm) | exact h13 (e1.trans e3.symm)
        | exact h23 (e2.trans e3.symm)
  refine ⟨by omega, fun _ ↦ ⟨fun k _ hsub ↦ kill fun x hx ↦
      (hsub hx).elim (fun h ↦ Or.inl (mem_V5_iff.mp h)) (fun h ↦ Or.inr (mem_V5_iff.mp h)),
    fun k _ heq ↦ kill fun x hx ↦ (heq ▸ hx : x ∈ Matroid.kinserPart 5 ⟨1, by omega⟩ ∪
      Matroid.kinserPart 5 k).elim (fun h ↦ Or.inl (mem_V5_iff.mp h))
      (fun h ↦ Or.inr (mem_V5_iff.mp h))⟩⟩

private lemma MR5_rk_eq_four_of_hyperplane {S : Set E5} (h5 : 5 ≤ S.ncard)
    (hH : S ⊆ V5 0 ∪ V5 2 ∨ S ⊆ V5 2 ∪ V5 3 ∨ S ⊆ V5 3 ∪ V5 4 ∨ S ⊆ V5 4 ∪ V5 0 ∨
      S ⊆ V5 1 ∪ V5 2 ∨ S ⊆ V5 1 ∪ V5 3 ∨ S ⊆ V5 1 ∪ V5 4) : MR5.rk S = 4 := by
  have _ := MR5_rankFinite
  obtain ⟨I4, hI4S, hI4c⟩ := Set.exists_subset_card_eq (by omega : 4 ≤ S.ncard)
  have hI4_ind : MR5.Indep I4 :=
    MR5_eq_relax ▸ M5_isCHP_01.relax_indep_iff.mpr (Or.inl (M5_indep_of_le_four hI4c.le))
  have hge4 : 4 ≤ MR5.rk S := hI4c ▸ hI4_ind.rk_eq_ncard ▸ MR5.rk_mono hI4S
  have hle5 : MR5.rk S ≤ 5 := (MR5.rk_le_rank S).trans_eq MR5_rank
  by_contra hne
  have hrk5 : MR5.rk S = 5 := by omega
  obtain ⟨B, hB⟩ := MR5.exists_isBasis' S
  have hBc : B.ncard = 5 := by rw [← hB.rk_eq_ncard, hrk5]
  have hB_ind := hB.indep
  rw [MR5_eq_relax, M5_isCHP_01.relax_indep_iff] at hB_ind
  rcases hB_ind with hBM | hB01
  · dsimp [M5] at hBM; rw [Matroid.kinserMatroid_indep_iff (by omega)] at hBM
    obtain ⟨hc1, hc2⟩ := hBM.2 hBc
    have hmem : ∀ {k : Fin 5}, k.1 ≠ 1 → k ∈ Matroid.kinserCycle 5 := fun hk ↦ by
      rw [Matroid.kinserCycle_def]; exact hk
    have hkill1 : ∀ (k : Fin 5), k.1 ≠ 1 → S ⊆ V5 1 ∪ V5 k → False := fun k hk hsub ↦ by
      have hcard : (V5 1 ∪ V5 k).ncard = 5 := by
        rw [Set.ncard_union_eq (V5_disjoint (fun h ↦ hk (congrArg Fin.val h).symm))
          (Set.toFinite _) (Set.toFinite _), V5_ncard 1, V5_ncard k]; simp [hk]
      exact hc2 k (hmem hk) (Set.eq_of_subset_of_ncard_le (hB.subset.trans hsub)
        (by change (V5 1 ∪ V5 k).ncard ≤ B.ncard; rw [hcard, hBc]) (Set.toFinite _))
    have hkillC : ∀ (k : Fin 5), k.1 ≠ 1 →
        S ⊆ V5 k ∪ V5 (Matroid.kinserCycleNext 5 k) → False :=
      fun k hk hsub ↦ hc1 k (hmem hk) (hB.subset.trans hsub)
    rcases hH with h | h | h | h | h | h | h
    · exact hkillC 0 (by decide) (by rwa [kinserCycleNext5 0 (hmem (by decide))])
    · exact hkillC 2 (by decide) (by rwa [kinserCycleNext5 2 (hmem (by decide))])
    · exact hkillC 3 (by decide) (by rwa [kinserCycleNext5 3 (hmem (by decide))])
    · exact hkillC 4 (by decide) (by rwa [kinserCycleNext5 4 (hmem (by decide))])
    · exact hkill1 2 (by decide) h
    · exact hkill1 3 (by decide) h
    · exact hkill1 4 (by decide) h
  · obtain ⟨x₀, hx₀⟩ := V5_nonempty 0; obtain ⟨x₁, hx₁⟩ := V5_nonempty 1
    have hS0 : x₀ ∈ S := hB.subset (hB01 ▸ Or.inl hx₀)
    have hS1 : x₁ ∈ S := hB.subset (hB01 ▸ Or.inr hx₁)
    have hk : ∀ {z : E5} {a b : Fin 5}, z ∈ S → z.1 ≠ a → z.1 ≠ b → ¬ S ⊆ V5 a ∪ V5 b :=
      fun hzS ha hb hsub ↦ (hsub hzS).elim (fun h ↦ ha (mem_V5_iff.mp h))
        (fun h ↦ hb (mem_V5_iff.mp h))
    have hz0 : x₀.1 = 0 := mem_V5_iff.mp hx₀; have hz1 : x₁.1 = 1 := mem_V5_iff.mp hx₁
    rcases hH with h | h | h | h | h | h | h <;> first
      | exact hk hS1 (by rw [hz1]; decide) (by rw [hz1]; decide) h
      | exact hk hS0 (by rw [hz0]; decide) (by rw [hz0]; decide) h

/-- Dual rank identity for `Kin(5)^-` (`final2.tex:246-249`, `1124`): `r^*(S) + 5 = |S| + r(Sᶜ)`
and `r^*(S) = 9 - (|Sᶜ| - r(Sᶜ))` for every `S ⊆ E(Kin(5)^-)`. -/
theorem kinserFiveRelax_dual_rk_add_five (S : Set (Matroid.kinserElem 5)) :
    (Matroid.kinserMatroidRelax 5)✶.rk S + 5 =
      S.ncard + (Matroid.kinserMatroidRelax 5).rk Sᶜ := by
  have hsub : S ⊆ (Matroid.kinserMatroidRelax 5).E := by
    rw [Matroid.kinserMatroidRelax_ground]; exact Set.subset_univ _
  have h := (Matroid.kinserMatroidRelax 5).dual_rk_add_rank hsub
  rw [Matroid.kinserMatroidRelax_ground, ← Set.compl_eq_univ_sdiff, add_comm _ S.ncard] at h
  change MR5✶.rk S + MR5.rank = S.ncard + MR5.rk Sᶜ at h; rwa [MR5_rank] at h

/-- Helper declaration `MR5_dual_rk_le_nine` for `Kin(5)^-` dual analysis. -/
theorem MR5_dual_rk_le_nine (S : Set E5) : MR5✶.rk S ≤ 9 :=
  (MR5✶.rk_le_rank S).trans_eq MR5_dual_rank

/-- Helper declaration `MR5_dual_rk_compl_v01_eq_nine` for `Kin(5)^-` dual analysis. -/
theorem MR5_dual_rk_compl_v01_eq_nine : MR5✶.rk (V5 2 ∪ V5 3 ∪ V5 4) = 9 := by
  have hc : (V5 2 ∪ V5 3 ∪ V5 4)ᶜ = V5 0 ∪ V5 1 := by
    ext x; obtain ⟨i, hi⟩ : ∃ i : Fin 5, x.1 = i := ⟨x.1, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_union, mem_V5_iff]; fin_cases i <;> simp [hi]
  have hcard : (V5 2 ∪ V5 3 ∪ V5 4).ncard = 9 := by
    rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨V5_disjoint (by decide),
        V5_disjoint (by decide)⟩) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq (V5_disjoint (by decide)) (Set.toFinite _) (Set.toFinite _),
      V5_ncard 2, V5_ncard 3, V5_ncard 4]; norm_num
  have hrk : MR5.rk (V5 0 ∪ V5 1) = 5 := by
    rw [MR5_eq_relax, M5_isCHP_01.relax_isBase.indep.rk_eq_ncard,
      Set.ncard_union_eq (V5_disjoint (by decide)) (Set.toFinite _) (Set.toFinite _),
      V5_ncard 0, V5_ncard 1]; norm_num
  have h := kinserFiveRelax_dual_rk_add_five (V5 2 ∪ V5 3 ∪ V5 4)
  change MR5✶.rk _ + 5 = _ + MR5.rk _ at h; rw [hc, hcard, hrk] at h; omega

private lemma MR5_dual_not_isFlat_v234 : ¬ MR5✶.IsFlat (V5 2 ∪ V5 3 ∪ V5 4) := by
  intro hf; have _ := MR5_rankFinite
  have hsp : MR5✶.Spanning (V5 2 ∪ V5 3 ∪ V5 4) := by
    rw [spanning_iff_rk_eq_rank _ (by simp [Matroid.kinserMatroidRelax_ground])]
    exact MR5_dual_rk_compl_v01_eq_nine.trans MR5_dual_rank.symm
  have heq : V5 2 ∪ V5 3 ∪ V5 4 = (Set.univ : Set E5) :=
    hf.closure.symm.trans (hsp.closure_eq.trans (by simp [Matroid.kinserMatroidRelax_ground]))
  obtain ⟨x, hx⟩ := V5_nonempty 0
  rcases heq ▸ Set.mem_univ x with (h | h) | h <;>
    exact absurd ((mem_V5_iff.mp hx).symm.trans (mem_V5_iff.mp h)) (by decide)

private lemma ncard_add_compl_ncard (S : Set E5) : S.ncard + Sᶜ.ncard = 14 := by
  rw [← E5_ncard, ← Set.union_compl_self S,
    Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _)]

/-- Helper declaration `MR5_dual_rk_le_ncard` for `Kin(5)^-` dual analysis. -/
theorem MR5_dual_rk_le_ncard (S : Set E5) : MR5✶.rk S ≤ S.ncard := by
  have h := kinserFiveRelax_dual_rk_add_five S
  change MR5✶.rk S + 5 = S.ncard + MR5.rk Sᶜ at h
  have := (MR5.rk_le_rank Sᶜ).trans_eq MR5_rank; omega

/-- Helper declaration `MR5_dual_rk_eq_nine_of_ten_le` for `Kin(5)^-` dual analysis. -/
theorem MR5_dual_rk_eq_nine_of_ten_le {S : Set E5} (h10 : 10 ≤ S.ncard) : MR5✶.rk S = 9 := by
  have hcompl := ncard_add_compl_ncard S
  have hind : MR5.Indep Sᶜ :=
    MR5_eq_relax ▸ M5_isCHP_01.relax_indep_iff.mpr (Or.inl (M5_indep_of_le_four (by omega)))
  have h := kinserFiveRelax_dual_rk_add_five S
  change MR5✶.rk S + 5 = S.ncard + MR5.rk Sᶜ at h; rw [hind.rk_eq_ncard] at h; omega

/-- Helper declaration `MR5_dual_rk_ge_of_subset` for `Kin(5)^-` dual analysis. -/
theorem MR5_dual_rk_ge_of_subset {A S : Set E5} (hAS : A ⊆ S) :
    min A.ncard 10 - 1 ≤ MR5✶.rk S := by
  by_cases h10 : 10 ≤ A.ncard
  · rw [MR5_dual_rk_eq_nine_of_ten_le (h10.trans (Set.ncard_le_ncard hAS (Set.toFinite _)))]
    omega
  · have hcA := ncard_add_compl_ncard A
    obtain ⟨I, hIA, hIc⟩ := Set.exists_subset_card_eq (by omega : 4 ≤ Aᶜ.ncard)
    have hind : MR5.Indep I :=
      MR5_eq_relax ▸ M5_isCHP_01.relax_indep_iff.mpr (Or.inl (M5_indep_of_le_four hIc.le))
    have hrk4 : 4 ≤ MR5.rk Aᶜ := hIc ▸ hind.rk_eq_ncard ▸ MR5.rk_mono hIA
    have h := kinserFiveRelax_dual_rk_add_five A
    change MR5✶.rk A + 5 = A.ncard + MR5.rk Aᶜ at h
    have := MR5✶.rk_mono hAS; omega

/-- Helper declaration `MR5_dual_rk_compl_v1_union_eq_eight` for `Kin(5)^-` dual analysis. -/
theorem MR5_dual_rk_compl_v1_union_eq_eight {j : Fin 5} (hj : 2 ≤ j.1) :
    MR5✶.rk (V5 1 ∪ V5 j)ᶜ = 8 := by
  have h1j : (1 : Fin 5) ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  have hcard5 : (V5 1 ∪ V5 j).ncard = 5 := by
    rw [Set.ncard_union_eq (V5_disjoint h1j) (Set.toFinite _) (Set.toFinite _),
      V5_ncard 1, V5_ncard j]; split_ifs with h <;> omega
  have hcompl := ncard_add_compl_ncard (V5 1 ∪ V5 j)
  have hH : (V5 1 ∪ V5 j) ⊆ V5 1 ∪ V5 2 ∨ (V5 1 ∪ V5 j) ⊆ V5 1 ∪ V5 3 ∨
      (V5 1 ∪ V5 j) ⊆ V5 1 ∪ V5 4 := by fin_cases j <;> simp at hj ⊢
  have hrk4 : MR5.rk (V5 1 ∪ V5 j) = 4 :=
    MR5_rk_eq_four_of_hyperplane hcard5.ge (Or.inr (Or.inr (Or.inr (Or.inr hH))))
  have h := kinserFiveRelax_dual_rk_add_five (V5 1 ∪ V5 j)ᶜ
  change MR5✶.rk _ + 5 = _ + MR5.rk _ at h; rw [compl_compl, hrk4] at h; omega

end KinserFiveRank

/-! ### Section 2: Free-Extension Representability of `Kin(5)^- ／ {e}` (`final2.tex:967-1002`) -/

section ContractionRepresentability

private lemma M5_indep_singleton (e : E5) : M5.Indep {e} :=
  M5_indep_of_le_four (by simp)

private lemma MR5_indep_singleton (e : E5) : MR5.Indep {e} :=
  MR5_eq_relax ▸ M5_isCHP_01.relax_indep_iff.mpr (Or.inl (M5_indep_singleton e))

/-- Characterization of independent sets in `(Kin(5)^- ／ {e})` for `e ∈ V_1`: `I` is independent
iff `e ∉ I`, `(I \ V_0)` is independent in `(Kin(5) ／ {e}) ＼ V_0`, and `|I| ≤ 4`. -/
theorem kinserFiveRelax_contractElem_indep_iff {e : Matroid.kinserElem 5}
    (he : e ∈ Matroid.kinserPart 5 1) (I : Set (Matroid.kinserElem 5)) :
    ((Matroid.kinserMatroidRelax 5) ／ {e}).Indep I ↔
      e ∉ I ∧ (((Matroid.kinserMatroid 5) ／ {e}) ＼ Matroid.kinserPart 5 0).Indep
        (I \ Matroid.kinserPart 5 0) ∧ I.ncard ≤ 4 := by
  change (MR5 ／ {e}).Indep I ↔ e ∉ I ∧ ((M5 ／ {e}) ＼ V5 0).Indep (I \ V5 0) ∧ I.ncard ≤ 4
  have heV1 : e ∈ V5 1 := he
  rw [(MR5_indep_singleton e).contract_indep_iff, Matroid.delete_indep_iff,
    (M5_indep_singleton e).contract_indep_iff, Set.disjoint_singleton_right,
    Set.disjoint_singleton_right, Set.union_singleton, Set.union_singleton]
  constructor
  · rintro ⟨heI, hMR⟩
    rcases (MR5_eq_relax ▸ M5_isCHP_01.relax_indep_iff).mp hMR with hM | heq01
    · have hle5 : (insert e I).ncard ≤ 5 := by
        dsimp [M5] at hM; exact ((Matroid.kinserMatroid_indep_iff (r := 5) (by omega) _).mp hM).1
      rw [Set.ncard_insert_of_notMem heI (Set.toFinite _)] at hle5
      exact ⟨heI, ⟨⟨fun h ↦ heI h.1, hM.subset (Set.insert_subset_insert Set.sdiff_subset)⟩,
        Set.disjoint_sdiff_left⟩, by omega⟩
    · have hcard5 : (insert e I).ncard = 5 := by
        rw [heq01, Set.ncard_union_eq (V5_disjoint (by decide)) (Set.toFinite _) (Set.toFinite _),
          V5_ncard 0, V5_ncard 1]; norm_num
      rw [Set.ncard_insert_of_notMem heI (Set.toFinite _)] at hcard5
      have hsub1 : insert e (I \ V5 0) ⊆ V5 1 := Set.insert_subset heV1 fun x ⟨hxI, hx0⟩ ↦
        (heq01 ▸ Set.mem_insert_of_mem e hxI).elim (fun h ↦ (hx0 h).elim) id
      have hle4 : (insert e (I \ V5 0)).ncard ≤ 4 :=
        (Set.ncard_le_ncard hsub1 (Set.toFinite _)).trans (by rw [V5_ncard 1]; norm_num)
      exact ⟨heI, ⟨⟨fun h ↦ heI h.1, M5_indep_of_le_four hle4⟩, Set.disjoint_sdiff_left⟩,
        by omega⟩
  · rintro ⟨heI, ⟨⟨_, hM_sub⟩, _⟩, hcard4⟩
    refine ⟨heI, MR5_eq_relax ▸ M5_isCHP_01.relax_indep_iff.mpr ?_⟩
    by_cases hlt : I.ncard ≤ 3
    · exact Or.inl (M5_indep_of_le_four
        (by rw [Set.ncard_insert_of_notMem heI (Set.toFinite _)]; omega))
    · have hcard5 : (insert e I).ncard = 5 := by
        rw [Set.ncard_insert_of_notMem heI (Set.toFinite _)]; omega
      by_cases heq01 : insert e I = V5 0 ∪ V5 1
      · exact Or.inr heq01
      · left; dsimp [M5]; rw [Matroid.kinserMatroid_indep_iff (by omega)]
        refine ⟨hcard5.le, fun _ ↦ ⟨fun k hk hsub ↦ ?_, fun k hk heqk ↦ ?_⟩⟩
        · have he1 : e.1 = 1 := mem_V5_iff.mp heV1
          have hek := hsub (Set.mem_insert e I)
          rw [Matroid.kinserCycle_def] at hk
          rcases hek with h1 | h2
          · rw [Matroid.kinserPart_def] at h1; exact hk (h1.symm ▸ he1 ▸ rfl)
          · have hnxt := kinserCycleNext5 k (by rw [Matroid.kinserCycle_def]; exact hk)
            rw [Matroid.kinserPart_def] at h2; fin_cases k <;> simp_all
        · by_cases hk0 : k = 0
          · rw [hk0, show Matroid.kinserPart 5 ⟨1, by omega⟩ = V5 1 from rfl,
              show Matroid.kinserPart 5 0 = V5 0 from rfl, Set.union_comm] at heqk
            exact heq01 heqk
          · have hdisj0 : Disjoint I (V5 0) := Set.disjoint_left.mpr fun x hxI hx0 ↦
              (heqk ▸ Set.mem_insert_of_mem e hxI : x ∈ Matroid.kinserPart 5 ⟨1, by omega⟩ ∪
                Matroid.kinserPart 5 k).elim
                (fun hx1 ↦ absurd ((mem_V5_iff.mp hx0).symm.trans (mem_V5_iff.mp hx1)) (by simp))
                (fun hxk ↦ hk0 ((mem_V5_iff.mp hx0).symm.trans (mem_V5_iff.mp hxk)).symm)
            rw [hdisj0.sdiff_eq_left] at hM_sub; dsimp [M5] at hM_sub
            exact ((Matroid.kinserMatroid_indep_iff (r := 5) (by omega) _).mp
              hM_sub).2 hcard5 |>.2 k hk heqk

private lemma N0_rank_eq_four {e : E5} (he : e ∈ V5 1) : ((M5 ／ {e}) ＼ V5 0).rank = 4 := by
  have hcon_rk : (M5 ／ {e}).rank = 4 := by
    have hadd := M5.contract_rk_add_rk_eq {e} (Set.univ \ {e})
    have huniv : (Set.univ \ {e}) ∪ {e} = (Set.univ : Set E5) := by
      ext x; by_cases hx : x = e <;> simp [hx]
    have hrk_e : M5.rk {e} = 1 := by rw [(M5_indep_singleton e).rk_eq_ncard, Set.ncard_singleton]
    have hrk_u : M5.rk Set.univ = 5 := by
      rw [← Matroid.kinserMatroid_ground 5, M5.rk_ground]
      exact Matroid.kinserMatroid_rank (by omega)
    have hcg : (M5 ／ {e}).E = Set.univ \ {e} := by
      rw [Matroid.contract_ground, Matroid.kinserMatroid_ground]
    rw [huniv, hrk_u, hrk_e, ← hcg, (M5 ／ {e}).rk_ground] at hadd; omega
  have hle : ((M5 ／ {e}) ＼ V5 0).rank ≤ 4 := by
    rw [← ((M5 ／ {e}) ＼ V5 0).rk_ground, Matroid.delete_rk_eq]
    exact ((M5 ／ {e}).rk_le_rank _).trans hcon_rk.le
  let g : Fin 4 → E5 := ![⟨2, ⟨0, by simp⟩⟩, ⟨2, ⟨1, by simp⟩⟩,
    ⟨3, ⟨0, by simp⟩⟩, ⟨4, ⟨0, by simp⟩⟩]
  let J : Set E5 := Set.range g
  have hg : Injective g := by decide
  have hJcard : J.ncard = 4 := by rw [Set.ncard_range_of_injective hg, Nat.card_fin]
  have hdisj0 : Disjoint J (V5 0) := Set.disjoint_left.mpr fun _ ⟨t, ht⟩ hz0 ↦ by
    subst ht; fin_cases t <;> exact absurd (mem_V5_iff.mp hz0) (by decide)
  have he1 : e.1 = 1 := mem_V5_iff.mp he
  have heJ : e ∉ J := fun ⟨t, ht⟩ ↦ by
    subst ht; fin_cases t <;> exact absurd he1 (by decide)
  have hJins : (insert e J).ncard = 5 := by
    rw [Set.ncard_insert_of_notMem heJ (Set.toFinite _), hJcard]
  have hM5_ins : M5.Indep (insert e J) :=
    M5_indep_five_of_three_blocks hJins (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ ⟨0, rfl⟩) (Set.mem_insert_of_mem _ ⟨2, rfl⟩)
      (by rw [he1]; decide) (by rw [he1]; decide) (by decide)
  have hN0_ind : ((M5 ／ {e}) ＼ V5 0).Indep J := by
    rw [Matroid.delete_indep_iff, (M5_indep_singleton e).contract_indep_iff,
      Set.disjoint_singleton_right, Set.union_singleton]
    exact ⟨⟨heJ, hM5_ins⟩, hdisj0⟩
  have hge : 4 ≤ ((M5 ／ {e}) ＼ V5 0).rank := by
    have h := ((M5 ／ {e}) ＼ V5 0).rk_le_rank J
    rwa [hN0_ind.rk_eq_ncard, hJcard] at h
  omega

private lemma encard_preimage_some_le {α : Type*} (I : Set (Option α)) :
    (Option.some ⁻¹' I).encard ≤ I.encard :=
  ((Option.some_injective α).encard_image _).symm.trans_le
    (Set.encard_le_encard (Set.image_preimage_subset Option.some I))

private lemma three_freeExtend_indep_iff {α : Type*} (N : Matroid α) [N.Finite]
    (hr : N.rank = 4) (J : Set (Option (Option (Option α)))) :
    N.freeExtend.freeExtend.freeExtend.Indep J ↔
      J ⊆ N.freeExtend.freeExtend.freeExtend.E ∧
        N.Indep (Option.some ⁻¹' (Option.some ⁻¹' (Option.some ⁻¹' J))) ∧ J.encard ≤ 4 := by
  have hr1 : N.freeExtend.rank = 4 := (Matroid.freeExtend_rank N).trans hr
  have hr2 : N.freeExtend.freeExtend.rank = 4 := (Matroid.freeExtend_rank N.freeExtend).trans hr1
  have he0 : N.eRank = 4 := by rw [← N.cast_rank_eq, hr]; simp
  have he1 : N.freeExtend.eRank = 4 := by rw [← N.freeExtend.cast_rank_eq, hr1]; simp
  have he2 : N.freeExtend.freeExtend.eRank = 4 := by
    rw [← N.freeExtend.freeExtend.cast_rank_eq, hr2]; simp
  rw [Matroid.freeExtend_indep_iff, Matroid.freeExtend_indep_iff, Matroid.freeExtend_indep_iff,
    he0, he1, he2, ← Matroid.freeExtend_ground N.freeExtend.freeExtend]
  refine ⟨fun ⟨hJE, ⟨_, ⟨_, hN, _⟩, _⟩, hcard⟩ ↦ ⟨hJE, hN, hcard⟩, fun ⟨hJE, hN, hcard⟩ ↦ ?_⟩
  have hpre1 : Option.some ⁻¹' J ⊆ insert none (Option.some '' N.freeExtend.E) := fun x hx ↦ by
    have hx' := hJE hx; rw [Matroid.freeExtend_ground] at hx'
    rcases hx' with h0 | ⟨y, hy, hyx⟩
    · cases h0
    · cases hyx; exact hy
  have hpre2 : Option.some ⁻¹' (Option.some ⁻¹' J) ⊆ insert none (Option.some '' N.E) :=
    fun x hx ↦ by
      rcases hpre1 hx with h0 | ⟨y, hy, hyx⟩
      · cases h0
      · cases hyx; exact hy
  have hc1 := (encard_preimage_some_le J).trans hcard
  exact ⟨hJE, ⟨hpre1, ⟨hpre2, hN, (encard_preimage_some_le _).trans hc1⟩, hc1⟩, hcard⟩

/-- `final2.tex:967-1002`: for `e ∈ V_1`, the contraction `Kin(5)^- ／ {e}` is representable over
`ℚ`, realized by three iterated free extensions `Matroid.freeExtend` from `(Kin(5) ／ {e}) ＼ V_0`. -/
theorem kinserFiveRelax_contractElem_isRepresentableOver {e : Matroid.kinserElem 5}
    (he : e ∈ Matroid.kinserPart 5 1) :
    ((Matroid.kinserMatroidRelax 5) ／ {e}).IsRepresentableOver ℚ := by
  let N₀ := (M5 ／ {e}) ＼ V5 0
  let N₃ := N₀.freeExtend.freeExtend.freeExtend
  have heV1 : e ∈ V5 1 := he
  have he_ne0 : e.1 ≠ 0 := fun h ↦ by have he1 := mem_V5_iff.mp heV1; simp [h] at he1
  have hN0_fin : N₀.Finite := ⟨Set.toFinite _⟩
  have hN0_rk : N₀.rank = 4 := N0_rank_eq_four heV1
  have hN3_rep : N₃.IsRepresentableOver ℚ :=
    ((Matroid.kinserMatroid_isRepresentableOver (K := ℚ) 5).minor
      (Matroid.contract_delete_isMinor M5 {e} (V5 0))).freeExtend.freeExtend.freeExtend
  let a₀ : E5 := ⟨(0 : Fin 5), ⟨0, by simp⟩⟩
  let a₁ : E5 := ⟨(0 : Fin 5), ⟨1, by simp⟩⟩
  let a₂ : E5 := ⟨(0 : Fin 5), ⟨2, by simp⟩⟩
  let φ : E5 → Option (Option (Option E5)) := fun x ↦
    if x.1 = 0 then
      if (x.2 : ℕ) = 0 then none else if (x.2 : ℕ) = 1 then some none else some (some none)
    else some (some (some x))
  let ψ : Option (Option (Option E5)) → E5
    | none => a₀ | some none => a₁ | some (some none) => a₂ | some (some (some x)) => x
  have hN0E : N₀.E = (Set.univ \ {e}) \ V5 0 := by
    simp [N₀, Matroid.delete_ground, Matroid.contract_ground, Matroid.kinserMatroid_ground]
  have hN3E : ∀ y : Option (Option (Option E5)), y ∈ N₃.E ↔
      y = none ∨ y = some none ∨ y = some (some none) ∨ ∃ a ∈ N₀.E, y = some (some (some a)) := by
    intro y; simp only [N₃, Matroid.freeExtend_ground, Set.mem_insert_iff, Set.mem_image]
    exact ⟨by rintro (rfl | ⟨_, (rfl | ⟨_, (rfl | ⟨a, ha, rfl⟩), rfl⟩), rfl⟩)
        <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl));
          exact Or.inr (Or.inr (Or.inr ⟨a, ha, rfl⟩))],
      by rintro (rfl | rfl | rfl | ⟨a, ha, rfl⟩)
        <;> [exact Or.inl rfl; exact Or.inr ⟨none, Or.inl rfl, rfl⟩;
          exact Or.inr ⟨some none, Or.inr ⟨none, Or.inl rfl, rfl⟩, rfl⟩;
          exact Or.inr ⟨some (some a), Or.inr ⟨some a, Or.inr ⟨a, ha, rfl⟩, rfl⟩, rfl⟩]⟩
  have hCE : (MR5 ／ {e}).E = Set.univ \ {e} := by
    rw [Matroid.contract_ground, Matroid.kinserMatroidRelax_ground]
  have hφ_mem : ∀ x ∈ (MR5 ／ {e}).E, φ x ∈ N₃.E := fun ⟨i, k⟩ hx ↦ by
    rw [hCE] at hx; rw [hN3E]
    by_cases hi : i = 0
    · subst hi; change Fin 3 at k
      fin_cases k <;>
        [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))]
    · simp only [φ, hi, ↓reduceIte]
      exact Or.inr (Or.inr (Or.inr ⟨⟨i, k⟩, hN0E ▸ ⟨hx, fun h0 ↦ hi (mem_V5_iff.mp h0)⟩, rfl⟩))
  have hψ_mem : ∀ y ∈ N₃.E, ψ y ∈ (MR5 ／ {e}).E := fun y hy ↦ by
    rw [hCE]; rw [hN3E] at hy
    rcases hy with rfl | rfl | rfl | ⟨a, ha, rfl⟩
    · exact ⟨Set.mem_univ _, fun h ↦ he_ne0 (congrArg Sigma.fst h).symm⟩
    · exact ⟨Set.mem_univ _, fun h ↦ he_ne0 (congrArg Sigma.fst h).symm⟩
    · exact ⟨Set.mem_univ _, fun h ↦ he_ne0 (congrArg Sigma.fst h).symm⟩
    · exact (hN0E ▸ ha).1
  have hψφ : ∀ x : E5, ψ (φ x) = x := fun ⟨i, k⟩ ↦ by
    by_cases hi : i = 0
    · subst hi; change Fin 3 at k; fin_cases k <;> rfl
    · dsimp [φ, ψ]; rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
  have hφψ : ∀ y ∈ N₃.E, φ (ψ y) = y := fun y hy ↦ by
    rw [hN3E] at hy; rcases hy with rfl | rfl | rfl | ⟨a, ha, rfl⟩
    exacts [rfl, rfl, rfl, by
      have ha0 : a.1 ≠ 0 := fun h ↦ (hN0E ▸ ha).2 (mem_V5_iff.mpr h)
      simp [φ, ψ, ha0]]
  let f : (MR5 ／ {e}).E ≃ N₃.E :=
    ⟨fun x ↦ ⟨φ x.1, hφ_mem x.1 x.2⟩, fun y ↦ ⟨ψ y.1, hψ_mem y.1 y.2⟩,
      fun x ↦ Subtype.ext (hψφ x.1), fun y ↦ Subtype.ext (hφψ y.1 y.2)⟩
  have hiso : (MR5 ／ {e}).Iso N₃ := Matroid.Iso.ofForallIndep f fun I ↦ by
    let S : Set E5 := Subtype.val '' I
    let T : Set (Option (Option (Option E5))) := Subtype.val '' (f '' I)
    have hST_eq : T = φ '' S := Set.ext fun _ ↦
      ⟨by rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hxI, rfl⟩, rfl⟩,
       by rintro ⟨a, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨f x, ⟨x, hxI, rfl⟩, rfl⟩⟩
    have hcard_eq : T.ncard = S.ncard := by
      rw [hST_eq, Set.ncard_image_of_injective S (Function.LeftInverse.injective hψφ)]
    have henc_eq : T.encard ≤ 4 ↔ S.ncard ≤ 4 := by
      rw [← (Set.toFinite T).cast_ncard_eq, hcard_eq]; exact Nat.cast_le
    have hpre_eq : Option.some ⁻¹' (Option.some ⁻¹' (Option.some ⁻¹' T)) = S \ V5 0 := by
      ext a
      rw [hST_eq, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, Set.mem_sdiff, mem_V5_iff]
      refine ⟨?_, fun ⟨haS, ha0⟩ ↦ ⟨a, haS, by simp [φ, ha0]⟩⟩
      rintro ⟨⟨i, k⟩, hxS, hφx⟩
      by_cases hi : i = 0
      · subst hi; change Fin 3 at k; fin_cases k <;> simp [φ] at hφx
      · simp only [φ, hi, ↓reduceIte, Option.some.injEq] at hφx; cases hφx; exact ⟨hxS, hi⟩
    have heS : e ∉ S := fun ⟨x', _, hx'⟩ ↦ (Set.mem_of_mem_of_subset x'.2 hCE.subset).2 hx'
    have hT_sub : T ⊆ N₃.E := fun y ⟨x, _, hy⟩ ↦ hy ▸ x.2
    rw [three_freeExtend_indep_iff N₀ hN0_rk T, and_iff_right hT_sub, hpre_eq, henc_eq]
    change (MR5 ／ {e}).Indep S ↔ N₀.Indep (S \ V5 0) ∧ S.ncard ≤ 4
    rw [kinserFiveRelax_contractElem_indep_iff heV1 S]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨heS, h⟩⟩
  exact hiso.isRepresentableOver_iff.mpr hN3_rep

/-- `final2.tex:967-1002`: for `e ∈ V_1`, `(Kin(5)^-)^* ＼ {e}` lies in `\mathcal{K}_5`. -/
theorem kinserFiveRelaxDual_deleteElem_isInKinserClass {e : Matroid.kinserElem 5}
    (he : e ∈ Matroid.kinserPart 5 1) :
    ((Matroid.kinserMatroidRelax 5)✶ ＼ {e}).IsInKinserClass 5 := by
  rw [← Matroid.dual_contract]
  exact matroid_isRepresentableOver_isInKinserClass
    (kinserFiveRelax_contractElem_isRepresentableOver he).dual (by omega)

end ContractionRepresentability

/-! ### Section 3: Bad-Family Localization and Symmetry (`final2.tex:961-1007`) -/

section BadFamilyLocalization

/-- Helper declaration `kinserLHS_five_eq` for `Kin(5)^-` dual analysis. -/
theorem kinserLHS_five_eq {α : Type*} (M : Matroid α) (X : Fin 5 → Set α) :
    M.kinserLHS 5 X = M.rk (X 2) + M.rk (X 3) + M.rk (X 4) + M.rk (X 0 ∪ X 1) +
      M.rk (X 0 ∪ X 2 ∪ X 4) + M.rk (X 1 ∪ X 2 ∪ X 3) + M.rk (X 1 ∪ X 3 ∪ X 4) := by
  rw [Matroid.kinserLHS_def M (by omega)]
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  have h0 : (⟨0, by omega⟩ : Fin 5) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 5) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 5) = 2 := rfl
  have h4 : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
  simp only [h0, h1, h2, h4]
  norm_num
  omega

/-- Helper declaration `kinserRHS_five_eq` for `Kin(5)^-` dual analysis. -/
theorem kinserRHS_five_eq {α : Type*} (M : Matroid α) (X : Fin 5 → Set α) :
    M.kinserRHS 5 X = M.rk (X 0 ∪ X 2) + M.rk (X 0 ∪ X 4) + M.rk (X 1 ∪ X 2) +
      M.rk (X 1 ∪ X 3) + M.rk (X 1 ∪ X 4) + M.rk (X 2 ∪ X 3) + M.rk (X 3 ∪ X 4) := by
  rw [Matroid.kinserRHS_def M (by omega)]
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  have h0 : (⟨0, by omega⟩ : Fin 5) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 5) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 5) = 2 := rfl
  have h4 : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
  simp only [h0, h1, h2, h4]
  norm_num
  omega

private lemma relax_rk_eq_self_of_ne {α : Type*} {M : Matroid α} [M.RankFinite]
    {H S : Set α} (hH : M.IsCircuitHyperplane H) (hSE : S ⊆ M.E) (hne : S ≠ H) :
    (M.relax H).rk S = M.rk S := by
  have _ : (M.relax H).RankFinite := hH.relax_rankFinite
  have hle_rel : M.rk S ≤ (M.relax H).rk S := by
    obtain ⟨I, hI⟩ := M.exists_isBasis S hSE
    have hI' : (M.relax H).Indep I := hH.relax_indep_iff.mpr (Or.inl hI.indep)
    exact hI.rk_eq_ncard ▸ hI'.rk_eq_ncard ▸ (M.relax H).rk_mono hI.subset
  refine le_antisymm ?_ hle_rel
  by_cases hHS : H ⊆ S
  · obtain ⟨x, hxS, hxH⟩ := Set.exists_of_ssubset (ssubset_of_subset_of_ne hHS hne.symm)
    have hsp : M.Spanning S := by
      rw [Matroid.spanning_iff_closure_eq hSE]
      exact (M.closure_subset_ground S).antisymm <|
        (hH.isHyperplane.closure_insert_eq_ground ⟨hSE hxS, hxH⟩).symm.subset.trans
          (M.closure_mono (Set.insert_subset hxS hHS))
    have hM_rk : M.rk S = M.rank := (spanning_iff_rk_eq_rank M hSE).mp hsp
    exact ((M.relax H).rk_le_rank S).trans_eq (hH.relax_rank.trans hM_rk.symm)
  · obtain ⟨I, hI⟩ := (M.relax H).exists_isBasis S (Matroid.relax_ground M H ▸ hSE)
    have hIM : M.Indep I := (hH.relax_indep_iff.mp hI.indep).resolve_right
      fun heq ↦ hHS (heq ▸ hI.subset)
    exact hI.rk_eq_ncard ▸ hIM.rk_eq_ncard ▸ M.rk_mono hI.subset

private lemma relax_rk_le {α : Type*} {M : Matroid α} [M.RankFinite]
    {H S : Set α} (hH : M.IsCircuitHyperplane H) (hSE : S ⊆ M.E) :
    M.rk S ≤ (M.relax H).rk S := by
  by_cases hSH : S = H
  · subst hSH
    have _ : (M.relax S).RankFinite := hH.relax_rankFinite
    have h1 := isCircuitHyperplane_rk_add_one hH
    have h2 := (relax_rank_properties hH).2.2
    omega
  · exact (relax_rk_eq_self_of_ne hH hSE hSH).ge

private lemma compl_v01_eq : (V5 0 ∪ V5 1)ᶜ = V5 2 ∪ V5 3 ∪ V5 4 := by
  ext x
  obtain ⟨i, hi⟩ : ∃ i : Fin 5, x.1 = i := ⟨x.1, rfl⟩
  simp only [Set.mem_compl_iff, Set.mem_union, mem_V5_iff]
  fin_cases i <;> simp [hi]

/-- Helper declaration `compl_v1_union_ne` for `Kin(5)^-` dual analysis. -/
theorem compl_v1_union_ne {j₁ j₂ : Fin 5} (hj₁ : 2 ≤ j₁.1) (_hj₂ : 2 ≤ j₂.1)
    (hne : j₁ ≠ j₂) : (V5 1 ∪ V5 j₁)ᶜ ≠ (V5 1 ∪ V5 j₂)ᶜ := by
  intro heq
  obtain ⟨y, hy⟩ := V5_nonempty j₁
  have hy2 : y ∈ (V5 1 ∪ V5 j₂)ᶜ := by
    rintro (h1 | h2)
    · have : (1 : Fin 5) = j₁ := (mem_V5_iff.mp h1).symm.trans (mem_V5_iff.mp hy)
      omega
    · exact hne ((mem_V5_iff.mp hy).symm.trans (mem_V5_iff.mp h2))
  rw [← heq] at hy2
  exact hy2 (Or.inr hy)

private lemma kinserLHS_five_mono {M₁ M₂ : Matroid E5} {X : Fin 5 → Set E5}
    (h : ∀ S, M₁.rk S ≤ M₂.rk S) : M₁.kinserLHS 5 X ≤ M₂.kinserLHS 5 X := by
  rw [kinserLHS_five_eq, kinserLHS_five_eq]
  have := h (X 2); have := h (X 3); have := h (X 4); have := h (X 0 ∪ X 1)
  have := h (X 0 ∪ X 2 ∪ X 4); have := h (X 1 ∪ X 2 ∪ X 3); have := h (X 1 ∪ X 3 ∪ X 4)
  omega

private lemma kinserRHS_five_mono {M₁ M₂ : Matroid E5} {X : Fin 5 → Set E5}
    (h : ∀ S, M₁.rk S ≤ M₂.rk S) : M₁.kinserRHS 5 X ≤ M₂.kinserRHS 5 X := by
  rw [kinserRHS_five_eq, kinserRHS_five_eq]
  have := h (X 0 ∪ X 2); have := h (X 0 ∪ X 4); have := h (X 1 ∪ X 2); have := h (X 1 ∪ X 3)
  have := h (X 1 ∪ X 4); have := h (X 2 ∪ X 3); have := h (X 3 ∪ X 4)
  omega

/-- Helper declaration `badFlatFamily_props` for `Kin(5)^-` dual analysis. -/
theorem badFlatFamily_props {X : Fin 5 → Set E5} (hflat : ∀ i, MR5✶.IsFlat (X i))
    (hbad : MR5✶.kinserRHS 5 X < MR5✶.kinserLHS 5 X) :
    (V5 2 ∪ V5 3 ∪ V5 4 = X 0 ∪ X 1 ∨ V5 2 ∪ V5 3 ∪ V5 4 = X 0 ∪ X 2 ∪ X 4 ∨
        V5 2 ∪ V5 3 ∪ V5 4 = X 1 ∪ X 2 ∪ X 3 ∨ V5 2 ∪ V5 3 ∪ V5 4 = X 1 ∪ X 3 ∪ X 4) ∧
      (∀ j : Fin 5, 2 ≤ j.1 →
        (V5 1 ∪ V5 j)ᶜ = X 0 ∪ X 2 ∨ (V5 1 ∪ V5 j)ᶜ = X 0 ∪ X 4 ∨
          (V5 1 ∪ V5 j)ᶜ = X 1 ∪ X 2 ∨ (V5 1 ∪ V5 j)ᶜ = X 1 ∪ X 3 ∨
          (V5 1 ∪ V5 j)ᶜ = X 1 ∪ X 4 ∨ (V5 1 ∪ V5 j)ᶜ = X 2 ∪ X 3 ∨
          (V5 1 ∪ V5 j)ᶜ = X 3 ∪ X 4) ∧
      (∀ e ∈ V5 1, ∃ v : Fin 5, e ∈ X v) := by
  have hE01 : M5.E \ (V5 0 ∪ V5 1) = V5 2 ∪ V5 3 ∪ V5 4 := by
    rw [Matroid.kinserMatroid_ground, ← Set.compl_eq_univ_sdiff, compl_v01_eq]
  have hM5d_eq : MR5✶ = M5✶.relax (V5 2 ∪ V5 3 ∪ V5 4) := by
    rw [MR5_eq_relax, M5_isCHP_01.relax_dual, hE01]
  have hchp234 : M5✶.IsCircuitHyperplane (V5 2 ∪ V5 3 ∪ V5 4) := hE01 ▸ M5_isCHP_01.compl_dual
  have hM5d_ineq : M5✶.kinserLHS 5 X ≤ M5✶.kinserRHS 5 X :=
    ((Matroid.isInKinserClass_iff M5✶ 5).mp (matroid_isRepresentableOver_isInKinserClass
      (Matroid.kinserMatroid_isRepresentableOver (K := ℚ) 5).dual (by omega))).2 X
  have hRHS_le : M5✶.kinserRHS 5 X ≤ MR5✶.kinserRHS 5 X := kinserRHS_five_mono fun S ↦
    hM5d_eq ▸ relax_rk_le hchp234 (by simp [Matroid.kinserMatroid_ground])
  have hlhs_lt : M5✶.kinserLHS 5 X < MR5✶.kinserLHS 5 X := by omega
  have hlhs_hit : V5 2 ∪ V5 3 ∪ V5 4 = X 0 ∪ X 1 ∨ V5 2 ∪ V5 3 ∪ V5 4 = X 0 ∪ X 2 ∪ X 4 ∨
      V5 2 ∪ V5 3 ∪ V5 4 = X 1 ∪ X 2 ∪ X 3 ∨ V5 2 ∪ V5 3 ∪ V5 4 = X 1 ∪ X 3 ∪ X 4 := by
    by_contra hno
    have hneq : ∀ S : Set E5, S ≠ V5 2 ∪ V5 3 ∪ V5 4 → MR5✶.rk S = M5✶.rk S := fun S hne ↦
      hM5d_eq ▸ relax_rk_eq_self_of_ne hchp234 (by simp [Matroid.kinserMatroid_ground]) hne
    rw [kinserLHS_five_eq, kinserLHS_five_eq,
      hneq _ fun h ↦ MR5_dual_not_isFlat_v234 (h ▸ hflat 2),
      hneq _ fun h ↦ MR5_dual_not_isFlat_v234 (h ▸ hflat 3),
      hneq _ fun h ↦ MR5_dual_not_isFlat_v234 (h ▸ hflat 4),
      hneq _ fun h ↦ hno (Or.inl h.symm), hneq _ fun h ↦ hno (Or.inr (Or.inl h.symm)),
      hneq _ fun h ↦ hno (Or.inr (Or.inr (Or.inl h.symm))),
      hneq _ fun h ↦ hno (Or.inr (Or.inr (Or.inr h.symm)))] at hlhs_lt
    omega
  refine ⟨hlhs_hit, fun j hj ↦ ?_, fun e heV1 ↦ ?_⟩
  · have hj0 : j.1 ≠ 0 := by omega
    have hj1 : j.1 ≠ 1 := by omega
    let H : Set E5 := V5 1 ∪ V5 j
    have hchp : MR5.IsCircuitHyperplane H :=
      Matroid.kinserMatroidRelax_isCircuitHyperplane_pair (by omega) hj0 hj1
    have hE : MR5.E \ H = Hᶜ := by rw [Matroid.kinserMatroidRelax_ground, ← Set.compl_eq_univ_sdiff]
    have hchp_d : MR5✶.IsCircuitHyperplane Hᶜ := hE ▸ hchp.compl_dual
    have hMD_eq : (Matroid.kinserMatroidDoubleRelax 5 j)✶ = MR5✶.relax Hᶜ := by
      have hMD : Matroid.kinserMatroidDoubleRelax 5 j = MR5.relax H := by
        dsimp [MR5, H, V5]; rw [Matroid.kinserMatroidDoubleRelax_def]; split_ifs <;> [rfl; omega]
      rw [hMD, hchp.relax_dual, hE]
    have hMD_ineq : (MR5✶.relax Hᶜ).kinserLHS 5 X ≤ (MR5✶.relax Hᶜ).kinserRHS 5 X :=
      ((Matroid.isInKinserClass_iff _ 5).mp (hMD_eq ▸
        matroid_isRepresentableOver_isInKinserClass
          (Matroid.kinserMatroidDoubleRelax_isRepresentableOver (K := ℚ)
            (by omega) hj0 hj1).dual (by omega))).2 X
    have hLHS_le : MR5✶.kinserLHS 5 X ≤ (MR5✶.relax Hᶜ).kinserLHS 5 X := kinserLHS_five_mono fun S ↦
      relax_rk_le hchp_d (by simp [Matroid.kinserMatroidRelax_ground])
    have hrhs_lt : MR5✶.kinserRHS 5 X < (MR5✶.relax Hᶜ).kinserRHS 5 X := by omega
    by_contra hno
    have hneq : ∀ S : Set E5, S ≠ Hᶜ → (MR5✶.relax Hᶜ).rk S = MR5✶.rk S := fun S hne ↦
      relax_rk_eq_self_of_ne hchp_d (by simp [Matroid.kinserMatroidRelax_ground]) hne
    rw [kinserRHS_five_eq, kinserRHS_five_eq,
      hneq _ fun h ↦ hno (Or.inl h.symm), hneq _ fun h ↦ hno (Or.inr (Or.inl h.symm)),
      hneq _ fun h ↦ hno (Or.inr (Or.inr (Or.inl h.symm))),
      hneq _ fun h ↦ hno (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))),
      hneq _ fun h ↦ hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))),
      hneq _ fun h ↦ hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))),
      hneq _ fun h ↦ hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))))] at hrhs_lt
    omega
  · by_contra hno; push Not at hno
    have hineq := ((Matroid.isInKinserClass_iff (MR5✶ ＼ {e}) 5).mp
      (kinserFiveRelaxDual_deleteElem_isInKinserClass heV1)).2 X
    have hrk : ∀ S : Set E5, e ∉ S → (MR5✶ ＼ {e}).rk S = MR5✶.rk S := fun S heS ↦ by
      rw [MR5✶.delete_rk_eq, Set.sdiff_singleton_eq_self heS]
    have hrk2 : ∀ a b : Fin 5, (MR5✶ ＼ {e}).rk (X a ∪ X b) = MR5✶.rk (X a ∪ X b) :=
      fun a b ↦ hrk _ (fun h ↦ h.elim (hno a) (hno b))
    have hrk3 : ∀ a b c : Fin 5, (MR5✶ ＼ {e}).rk (X a ∪ X b ∪ X c) = MR5✶.rk (X a ∪ X b ∪ X c) :=
      fun a b c ↦ hrk _ (by rintro ((h | h) | h) <;> exact hno _ h)
    rw [kinserLHS_five_eq, kinserRHS_five_eq] at hineq hbad
    rw [hrk _ (hno 2), hrk _ (hno 3), hrk _ (hno 4), hrk2 0 1, hrk3 0 2 4, hrk3 1 2 3,
      hrk3 1 3 4, hrk2 0 2, hrk2 0 4, hrk2 1 2, hrk2 1 3, hrk2 1 4, hrk2 2 3, hrk2 3 4] at hineq
    omega

/-- Helper declaration `exists_v1_subset_badFlat` for `Kin(5)^-` dual analysis. -/
theorem exists_v1_subset_badFlat {X : Fin 5 → Set E5} (hflat : ∀ i, MR5✶.IsFlat (X i))
    (hbad : MR5✶.kinserRHS 5 X < MR5✶.kinserLHS 5 X) : ∃ v₀ : Fin 5, V5 1 ⊆ X v₀ := by
  obtain ⟨hlhs, hrhs, hv1⟩ := badFlatFamily_props hflat hbad
  let e₀ : E5 := ⟨1, ⟨0, by simp⟩⟩
  let e₁ : E5 := ⟨1, ⟨1, by simp⟩⟩
  obtain ⟨u, hu⟩ := hv1 e₀ (mem_V5_iff.mpr rfl)
  obtain ⟨w, hw⟩ := hv1 e₁ (mem_V5_iff.mpr rfl)
  by_cases huw : u = w
  · refine ⟨u, fun x hx ↦ ?_⟩
    rcases x with ⟨i, k⟩
    have hi1 : i = 1 := mem_V5_iff.mp hx; subst hi1; change Fin 2 at k
    fin_cases k <;> [exact hu; exact huw ▸ hw]
  · exfalso
    let edges5 : List (Fin 5 × Fin 5) :=
      [(0, 2), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4)]
    let lhsList : List (List (Fin 5)) := [[0, 1], [0, 2, 4], [1, 2, 3], [1, 3, 4]]
    have hcheck : ∀ (u' w' : Fin 5), u' ≠ w' → ∀ T ∈ lhsList, u' ∉ T → w' ∉ T →
        (edges5.filter fun p ↦ p.1 ≠ u' ∧ p.2 ≠ u' ∧ p.1 ≠ w' ∧ p.2 ≠ w' ∧
          !(p.1 ∈ T && p.2 ∈ T)).length < 3 := by decide
    have hedge_of_lhs : ∀ (T : List (Fin 5)), T ∈ lhsList →
        (∀ t ∈ T, X t ⊆ V5 2 ∪ V5 3 ∪ V5 4) → False := by
      intro T hT hTsub
      have havoidT : ∀ t ∈ T, t ≠ u ∧ t ≠ w := fun t ht ↦
        ⟨fun htu ↦ by rcases hTsub t ht (htu ▸ hu) with (h | h) | h <;>
            exact absurd (mem_V5_iff.mp h) (by decide),
         fun htw ↦ by rcases hTsub t ht (htw ▸ hw) with (h | h) | h <;>
            exact absurd (mem_V5_iff.mp h) (by decide)⟩
      let pickEdge : Fin 5 → Fin 5 × Fin 5 := fun j ↦
        if (V5 1 ∪ V5 j)ᶜ = X 0 ∪ X 2 then (0, 2)
        else if (V5 1 ∪ V5 j)ᶜ = X 0 ∪ X 4 then (0, 4)
        else if (V5 1 ∪ V5 j)ᶜ = X 1 ∪ X 2 then (1, 2)
        else if (V5 1 ∪ V5 j)ᶜ = X 1 ∪ X 3 then (1, 3)
        else if (V5 1 ∪ V5 j)ᶜ = X 1 ∪ X 4 then (1, 4)
        else if (V5 1 ∪ V5 j)ᶜ = X 2 ∪ X 3 then (2, 3) else (3, 4)
      have hpick_eq : ∀ j : Fin 5, 2 ≤ j.1 →
          (V5 1 ∪ V5 j)ᶜ = X (pickEdge j).1 ∪ X (pickEdge j).2 ∧ pickEdge j ∈ edges5 := by
        intro j hj; have h := hrhs j hj; dsimp [pickEdge]
        split_ifs with h1 h2 h3 h4 h5 h6
        · exact ⟨h1, by simp [edges5]⟩
        · exact ⟨h2, by simp [edges5]⟩
        · exact ⟨h3, by simp [edges5]⟩
        · exact ⟨h4, by simp [edges5]⟩
        · exact ⟨h5, by simp [edges5]⟩
        · exact ⟨h6, by simp [edges5]⟩
        · rcases h with h | h | h | h | h | h | h <;>
            first | contradiction | exact ⟨h, by simp [edges5]⟩
      have hgood : ∀ j : Fin 5, 2 ≤ j.1 →
          (pickEdge j).1 ≠ u ∧ (pickEdge j).2 ≠ u ∧ (pickEdge j).1 ≠ w ∧ (pickEdge j).2 ≠ w ∧
            !((pickEdge j).1 ∈ T && (pickEdge j).2 ∈ T) = true := by
        intro j hj; obtain ⟨heq, _⟩ := hpick_eq j hj
        have he0_not : e₀ ∉ X (pickEdge j).1 ∪ X (pickEdge j).2 := by
          rw [← heq]; exact fun hmem ↦ hmem (Or.inl (mem_V5_iff.mpr rfl))
        have he1_not : e₁ ∉ X (pickEdge j).1 ∪ X (pickEdge j).2 := by
          rw [← heq]; exact fun hmem ↦ hmem (Or.inl (mem_V5_iff.mpr rfl))
        obtain ⟨x₀, hx₀⟩ := V5_nonempty 0
        have hx₀_mem : x₀ ∈ X (pickEdge j).1 ∪ X (pickEdge j).2 := by
          rw [← heq]; rintro (h1 | hj')
          · exact absurd (mem_V5_iff.mp h1 ▸ mem_V5_iff.mp hx₀) (by decide)
          · have := (mem_V5_iff.mp hj').symm.trans (mem_V5_iff.mp hx₀); omega
        have hnotT : ¬ ((pickEdge j).1 ∈ T ∧ (pickEdge j).2 ∈ T) := fun ⟨h1, h2⟩ ↦ by
          rcases Set.union_subset (hTsub _ h1) (hTsub _ h2) hx₀_mem with (h | h) | h <;>
            exact absurd (mem_V5_iff.mp h ▸ mem_V5_iff.mp hx₀) (by decide)
        refine ⟨fun h ↦ he0_not (Or.inl (h ▸ hu)), fun h ↦ he0_not (Or.inr (h ▸ hu)),
          fun h ↦ he1_not (Or.inl (h ▸ hw)), fun h ↦ he1_not (Or.inr (h ▸ hw)), by simp [hnotT]⟩
      let L : List (Fin 5 × Fin 5) := [pickEdge 2, pickEdge 3, pickEdge 4]
      have hnodup : L.Nodup := by
        have hne : ∀ {a b : Fin 5}, 2 ≤ a.1 → 2 ≤ b.1 → a ≠ b → pickEdge a ≠ pickEdge b :=
          fun ha hb hab h ↦ compl_v1_union_ne ha hb hab
            ((hpick_eq _ ha).1.trans (h ▸ (hpick_eq _ hb).1.symm))
        simp [L, hne (by decide) (by decide) (by decide : (2 : Fin 5) ≠ 3),
          hne (by decide) (by decide) (by decide : (2 : Fin 5) ≠ 4),
          hne (by decide) (by decide) (by decide : (3 : Fin 5) ≠ 4)]
      have hsub : L ⊆ edges5.filter fun p ↦ p.1 ≠ u ∧ p.2 ≠ u ∧ p.1 ≠ w ∧ p.2 ≠ w ∧
          !(p.1 ∈ T && p.2 ∈ T) := fun p hp ↦ by
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
          exact List.mem_filter.mpr ⟨(hpick_eq _ (by decide)).2, by simpa using hgood _ (by decide)⟩
      have hle : L.length ≤ (edges5.filter fun p ↦ p.1 ≠ u ∧ p.2 ≠ u ∧ p.1 ≠ w ∧ p.2 ≠ w ∧
          !(p.1 ∈ T && p.2 ∈ T)).length := by
        rw [← List.toFinset_card_of_nodup hnodup]
        exact (Finset.card_le_card fun _ hx ↦
          List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))).trans (List.toFinset_card_le _)
      have hc := hcheck u w huw T hT (fun h ↦ (havoidT u h).1 rfl) (fun h ↦ (havoidT w h).2 rfl)
      simp only [L, List.length_cons, List.length_nil] at hle; omega
    rcases hlhs with h | h | h | h
    · exact hedge_of_lhs [0, 1] (by simp [lhsList]) fun t ht ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> rw [h]; exacts [Set.subset_union_left, Set.subset_union_right]
    · exact hedge_of_lhs [0, 2, 4] (by simp [lhsList]) fun t ht ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> rw [h]
        exacts [Set.subset_union_left.trans Set.subset_union_left,
          Set.subset_union_right.trans Set.subset_union_left, Set.subset_union_right]
    · exact hedge_of_lhs [1, 2, 3] (by simp [lhsList]) fun t ht ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> rw [h]
        exacts [Set.subset_union_left.trans Set.subset_union_left,
          Set.subset_union_right.trans Set.subset_union_left, Set.subset_union_right]
    · exact hedge_of_lhs [1, 3, 4] (by simp [lhsList]) fun t ht ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> rw [h]
        exacts [Set.subset_union_left.trans Set.subset_union_left,
          Set.subset_union_right.trans Set.subset_union_left, Set.subset_union_right]

/-- Helper declaration `swap24Fam` for `Kin(5)^-` dual analysis. -/
abbrev swap24Fam (X : Fin 5 → Set E5) : Fin 5 → Set E5 :=
  ![X 0, X 1, X 4, X 3, X 2]

/-- Helper declaration `swap24Fam_flat` for `Kin(5)^-` dual analysis. -/
theorem swap24Fam_flat {X : Fin 5 → Set E5} (hflat : ∀ i, MR5✶.IsFlat (X i)) :
    ∀ i, MR5✶.IsFlat (swap24Fam X i) := fun i ↦ by
  fin_cases i <;> exact hflat _

private lemma swap24Fam_lhs (X : Fin 5 → Set E5) :
    MR5✶.kinserLHS 5 (swap24Fam X) = MR5✶.kinserLHS 5 X := by
  rw [kinserLHS_five_eq, kinserLHS_five_eq]
  simp only [swap24Fam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : X 0 ∪ X 4 ∪ X 2 = X 0 ∪ X 2 ∪ X 4 := by tauto_set
  have h2 : X 1 ∪ X 4 ∪ X 3 = X 1 ∪ X 3 ∪ X 4 := by tauto_set
  have h3 : X 1 ∪ X 3 ∪ X 2 = X 1 ∪ X 2 ∪ X 3 := by tauto_set
  rw [h1, h2, h3]
  omega

private lemma swap24Fam_rhs (X : Fin 5 → Set E5) :
    MR5✶.kinserRHS 5 (swap24Fam X) = MR5✶.kinserRHS 5 X := by
  rw [kinserRHS_five_eq, kinserRHS_five_eq]
  simp only [swap24Fam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Set.union_comm (X 4) (X 3), Set.union_comm (X 3) (X 2)]
  omega

/-- Helper declaration `swap24Fam_bad` for `Kin(5)^-` dual analysis. -/
theorem swap24Fam_bad {X : Fin 5 → Set E5} (hbad : MR5✶.kinserRHS 5 X < MR5✶.kinserLHS 5 X) :
    MR5✶.kinserRHS 5 (swap24Fam X) < MR5✶.kinserLHS 5 (swap24Fam X) := by
  rwa [swap24Fam_lhs, swap24Fam_rhs]

end BadFamilyLocalization

end Papers.arxiv_1401_0500
