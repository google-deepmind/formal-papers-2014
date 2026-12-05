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

public import Papers.arxiv_1401_0500.ExcludedMinorsDoubleRelax
public import Papers.arxiv_1401_0500.ExcludedMinorsContract

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Chapter 7 & Chapter 1 Main Theorems: Proper Minors, `\mathcal{K}_n`, and MNW

This module completes Chapter 7 and Chapter 1 of Amanda Cameron's *"Kinser inequalities and
related matroids"* (`final2.tex:146-150, 1932-1936, 1944-1947, 2051-2062`) inside
`namespace Papers.«arxiv-1401.0500»` unconditionally under standard Lean axioms, building on
`ExcludedMinorsDoubleRelax` (Lemma 7.7) and `ExcludedMinorsContract` (`N' ／ {e}`, `N' ／ {f}`):

- `ch7_proper_minors_representable`, `ch7_isExcludedMinor_kinserSucc`,
  `ch7_isExcludedMinor_representable`: every proper minor of `N'` is `K`-representable, making
  `N'` an excluded minor for both `\mathcal{K}_{n+1}` and `K`-representability.
- `ch7_isInKinserClass_n`: proves `N' ∈ \mathcal{K}_n` via the `G'` graph-cycle contradiction on
  the `n - 1` representable double relaxations from Lemma 7.7 and the tightened representable
  matroid `N`.
- `excludedMinor_kinserSucc_of_representable`, `excludedMinor_kinserSucc_of_representable_ulift`:
  Theorem 7.3 (`final2.tex:1944-1947`).
- `mnw_excludedMinor_of_representable`, `mnw_excludedMinor_of_representable_ulift`,
  `infinite_excludedMinors_representable`: Theorems 1.5 and 7.1
  (`final2.tex:146-150, 1932-1934`) and its infinite-family strengthening.
- `excludedMinor_kinserSucc_witness`: unconditional non-vacuity witness at `K = ℚ`, `n = 5`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function Submodule
open scoped Matroid

/-! ### Private Relaxation-Rank and Minor Helpers -/

section Helpers

variable {α : Type*}

private lemma ch7_relax_rk_eq_self_of_ne {M : Matroid α} [M.RankFinite] {H S : Set α}
    (hH : M.IsCircuitHyperplane H) (hSE : S ⊆ M.E) (hne : S ≠ H) :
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

private lemma ch7_relax_rk_le {M : Matroid α} [M.RankFinite] {H S : Set α}
    (hH : M.IsCircuitHyperplane H) (hSE : S ⊆ M.E) :
    M.rk S ≤ (M.relax H).rk S := by
  by_cases hSH : S = H
  · subst hSH
    have _ : (M.relax S).RankFinite := hH.relax_rankFinite
    have h1 := isCircuitHyperplane_rk_add_one hH
    have h2 := (relax_rank_properties hH).2.2
    omega
  · exact (ch7_relax_rk_eq_self_of_ne hH hSE hSH).ge

private lemma ch7_exists_rhs_adj_of_lt {M N : Matroid α} {m : ℕ} (hm : 4 ≤ m)
    {X : Fin m → Set α} {H : Set α} (hneq : ∀ S, N.rk S ≠ M.rk S → S = H)
    (hlt : M.kinserRHS m X < N.kinserRHS m X) :
    ∃ a b : Fin m, (kinserGraph m).Adj a b ∧ X a ∪ X b = H := by
  rw [Matroid.kinserRHS_def M hm, Matroid.kinserRHS_def N hm] at hlt
  by_contra hno
  push Not at hno
  have heq : ∀ a b : Fin m, (kinserGraph m).Adj a b → N.rk (X a ∪ X b) = M.rk (X a ∪ X b) :=
    fun a b hab ↦ by_contra fun hne ↦ hno a b hab (hneq _ hne)
  have h02 := heq ⟨0, by omega⟩ ⟨2, by omega⟩
    ((kinserGraph_adj_iff m _ _).mpr ⟨hm, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩)
  have h0m := heq ⟨0, by omega⟩ ⟨m - 1, by omega⟩
    ((kinserGraph_adj_iff m _ _).mpr ⟨hm, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
  have hs1 : (∑ i : Fin m with 2 ≤ i.1, N.rk (X ⟨1, by omega⟩ ∪ X i)) =
      ∑ i : Fin m with 2 ≤ i.1, M.rk (X ⟨1, by omega⟩ ∪ X i) :=
    Finset.sum_congr rfl fun i hi ↦ heq _ _ ((kinserGraph_adj_iff m _ _).mpr
      ⟨hm, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, (Finset.mem_filter.mp hi).2⟩)))⟩)
  have hs2 : (∑ i : Fin m with 3 ≤ i.1, N.rk (X ⟨i.1 - 1, by omega⟩ ∪ X i)) =
      ∑ i : Fin m with 3 ≤ i.1, M.rk (X ⟨i.1 - 1, by omega⟩ ∪ X i) :=
    Finset.sum_congr rfl fun i hi ↦ heq _ _ ((kinserGraph_adj_iff m _ _).mpr
      ⟨hm, Or.inl (Or.inr (Or.inr (Or.inr
        ⟨by dsimp; have := (Finset.mem_filter.mp hi).2; omega,
         by dsimp; have := (Finset.mem_filter.mp hi).2; omega⟩)))⟩)
  omega

private lemma ch7_exists_lhs_index_inter_of_lt {M N : Matroid α} {m : ℕ} (hm : 4 ≤ m)
    {X : Fin m → Set α} {H T : Set α} (hTne : T.Nonempty) (hTH : T ⊆ H)
    (hneq : ∀ S, N.rk S ≠ M.rk S → S = H) (hlt : M.kinserLHS m X < N.kinserLHS m X) :
    ∃ v : Fin m, (X v ∩ T).Nonempty := by
  rw [Matroid.kinserLHS_def M hm, Matroid.kinserLHS_def N hm] at hlt
  by_contra hno
  have hdisj : ∀ v : Fin m, ∀ t ∈ T, t ∉ X v := fun v t ht htv ↦ hno ⟨v, ⟨t, htv, ht⟩⟩
  have hS_ne : ∀ S : Set α, (∀ t ∈ T, t ∉ S) → N.rk S = M.rk S := fun S hS ↦ by_contra fun hne ↦ by
    obtain ⟨t, htT⟩ := hTne
    exact hS t htT ((hneq S hne) ▸ hTH htT)
  have hs2 : (∑ i : Fin m with 2 ≤ i.1, N.rk (X i)) = ∑ i : Fin m with 2 ≤ i.1, M.rk (X i) :=
    Finset.sum_congr rfl fun i _ ↦ hS_ne _ (hdisj i)
  have h01 := hS_ne (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩)
    fun t ht hmem ↦ hmem.elim (hdisj _ t ht) (hdisj _ t ht)
  have h02m := hS_ne (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩ ∪ X ⟨m - 1, by omega⟩)
    fun t ht hmem ↦ by rcases hmem with (h | h) | h <;> exact hdisj _ t ht h
  have hs3 : (∑ i : Fin m with 3 ≤ i.1, N.rk (X ⟨1, by omega⟩ ∪ X ⟨i.1 - 1, by omega⟩ ∪ X i)) =
      ∑ i : Fin m with 3 ≤ i.1, M.rk (X ⟨1, by omega⟩ ∪ X ⟨i.1 - 1, by omega⟩ ∪ X i) :=
    Finset.sum_congr rfl fun i _ ↦ hS_ne _ fun t ht hmem ↦ by
      rcases hmem with (h | h) | h <;> exact hdisj _ t ht h
  omega

private lemma ch7_exists_single_elem_minor {N M' : Matroid α} (hminor : M' ≤m N) (hne : M' ≠ N) :
    ∃ x ∈ N.E, M' ≤m (N ／ {x}) ∨ M' ≤m (N ＼ {x}) := by
  obtain ⟨C, D, hC, hD, -, rfl⟩ := hminor.exists_eq_contract_delete_disjoint
  by_cases hCne : C.Nonempty
  · obtain ⟨x, hxC⟩ := hCne
    have hsplit : {x} ∪ (C \ {x}) = C :=
      Set.singleton_union.trans (Set.insert_sdiff_self_of_mem hxC)
    refine ⟨x, hC hxC, Or.inl ?_⟩
    rw [← hsplit, ← Matroid.contract_contract]
    exact Matroid.contract_delete_isMinor (N ／ {x}) (C \ {x}) D
  · rw [Set.not_nonempty_iff_eq_empty] at hCne
    subst hCne
    rw [Matroid.contract_empty] at hne ⊢
    by_cases hDne : D.Nonempty
    · obtain ⟨x, hxD⟩ := hDne
      have hsplit : {x} ∪ (D \ {x}) = D :=
        Set.singleton_union.trans (Set.insert_sdiff_self_of_mem hxD)
      refine ⟨x, hD hxD, Or.inr ?_⟩
      rw [← hsplit, ← Matroid.delete_delete]
      simpa only [Matroid.contract_empty] using
        Matroid.contract_delete_isMinor (N ＼ {x}) ∅ (D \ {x})
    · rw [Set.not_nonempty_iff_eq_empty] at hDne
      subst hDne
      exact absurd (Matroid.delete_empty N) hne

private noncomputable def ch7MapEquivIso {α β : Type*} (M : Matroid α) (f : α ≃ β) :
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

private lemma ch7_fin_filter_pos_card {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1).card = n - 1 := by
  have heq : (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1) =
      Finset.univ.erase (⟨0, by omega⟩ : Fin n) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true]
    change 1 ≤ j.1 ↔ j.1 ≠ 0
    omega
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

universe u_g u_d in
private lemma ch7_isIso_finite_iff {γ : Type u_g} {δ : Type u_d}
    {P : Matroid γ} {Q : Matroid δ} (h : P.IsIso Q) : P.Finite ↔ Q.Finite := by
  obtain ⟨e⟩ := h
  constructor <;> intro hF
  · exact ⟨Set.finite_coe_iff.mp ((Equiv.finite_iff e.toEquiv).mp
      (Set.finite_coe_iff.mpr hF.ground_finite))⟩
  · exact ⟨Set.finite_coe_iff.mp ((Equiv.finite_iff e.toEquiv).mpr
      (Set.finite_coe_iff.mpr hF.ground_finite))⟩

universe u_g u_d in
private lemma ch7_isExcludedMinor_of_iso {γ : Type u_g} {δ : Type u_d}
    (C₁ : ∀ {α : Type u_g}, Matroid α → Prop)
    (C₂ : ∀ {β : Type u_d}, Matroid β → Prop)
    {M : Matroid γ} [M.Finite] {N : Matroid δ}
    (hC_iso : ∀ {α : Type u_g} {β : Type u_d} {P : Matroid α} {Q : Matroid β},
      P.IsIso Q → (C₁ P ↔ C₂ Q))
    (e : M.Iso N) (hM : Matroid.IsExcludedMinorOf C₁ M) :
    Matroid.IsExcludedMinorOf C₂ N := by
  rw [Matroid.isExcludedMinorOf_def] at hM ⊢
  refine ⟨fun hCN ↦ hM.1 ((hC_iso ⟨e⟩).mpr hCN), fun N' hN'N hN'ne ↦ ?_⟩
  obtain ⟨M', hM'M, ⟨e'⟩⟩ := (e.symm.hasIsoMinor_iff_left).mp ⟨N', hN'N, ⟨Matroid.Iso.refl N'⟩⟩
  have hM'ne : M' ≠ M := fun heq ↦ by
    subst heq
    have hE_eq : N'.E = N.E := by
      by_contra hEne
      have hss : N'.E ⊂ N.E := ssubset_of_subset_of_ne hN'N.subset hEne
      have hNfin : N.E.Finite := ((ch7_isIso_finite_iff ⟨e⟩).mp inferInstance).ground_finite
      have hlt : N'.E.ncard < N.E.ncard := Set.ncard_lt_ncard hss hNfin
      have hcard_eq : N'.E.ncard = N.E.ncard :=
        Set.ncard_congr' (e'.toEquiv.symm.trans e.toEquiv)
      omega
    exact hN'ne (hN'N.eq_of_ground_subset hE_eq.ge).symm
  exact (hC_iso ⟨e'⟩).mp (hM.2 hM'M hM'ne)

end Helpers

/-! ### Proper Minors & Excluded-Minor Proofs (`final2.tex:2051-2062`) -/

section ProperMinorsAndKinser

/-- Every proper minor `M' ≤m N'` (`M' ≠ N'`) of the Chapter 7 construction `N'` is
`K`-representable (`final2.tex:2051-2060`). -/
theorem ch7_proper_minors_representable {K : Type*} [Field K] [Infinite K] {n r : ℕ}
    (hn : 5 ≤ n) (hnr : n ≤ r)
    {M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))}
    (hH1_hyp : M₁.IsHyperplane (Set.range Sum.inr))
    (hH0_ind : M₁.Indep (Set.range Sum.inl)) (hH1_ind : M₁.Indep (Set.range Sum.inr))
    {S_M P₀ P₁ : Submodule K (Fin (r + 1) → K)}
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → (Fin (r + 1) → K)}
    (hMwM : M₁ = Matroid.vectorMatroid K wM Set.univ)
    (hwM_mem : Set.range wM ⊆ S_M)
    (hfin_SM : Module.finrank K ↥S_M = r) (hspan_SM : span K (Set.range wM) = S_M)
    (hP0 : P₀ = span K (wM '' Set.range Sum.inl))
    (hP1 : P₁ = span K (wM '' Set.range Sum.inr))
    (hfin_P0 : Module.finrank K ↥P₀ = r - 1) (hfin_P1 : Module.finrank K ↥P₁ = r - 1)
    (hsup_eq : P₀ ⊔ P₁ = S_M)
    (hfin_Q : Module.finrank K ↥(P₀ ⊓ P₁) = r - 2)
    (hP0_not : ∀ j, wM (Sum.inr j) ∉ P₀) (hP1_not : ∀ j, wM (Sum.inl j) ∉ P₁)
    {G : Fin n ⊕ Fin (r - n + 1) → (Fin (r + 1) → K)} (hG_li : LinearIndependent K G)
    (hG_span : span K (Set.range G) = ⊤)
    (hG_P0 : span K (G '' ch7ComplPair n r ⟨0, by omega⟩) = P₀)
    (hG_P1 : span K (G '' ch7ComplPair n r ⟨n - 1, by omega⟩) = P₁)
    (hG_Q : ∀ b : Fin (r - n + 1), IsFreeIn (P₀ ⊓ P₁)
      (Set.range wM ∪ (fun j ↦ G (Sum.inr j)) '' {j : Fin (r - n + 1) | j < b})
      (G (Sum.inr b)))
    (havoid0 : ∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
      wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k))
    (havoid1 : ∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
      wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k))
    {y : Fin ((n - 2) * (r - 1)) → (Fin (r + 1) → K)} {p p' e_vec f_vec : Fin (r + 1) → K}
    (hy : ∀ q : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨q.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) q})
        (y (ch7LexEquiv n r (by omega) q)))
    (hp : IsFreeIn (span K (G '' Set.range Sum.inr))
      (Set.range wM ∪ Set.range G ∪ Set.range y) p)
    (hp' : IsFreeIn (⊤ : Submodule K (Fin (r + 1) → K))
      (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)) p')
    (he_vec : IsFreeIn (span K {p, p'})
      (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y))) e_vec)
    (hf_vec : IsFreeIn (span K {p, p'})
      (insert e_vec (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)))) f_vec) :
    let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
    let N := Matroid.vectorMatroid K w Set.univ
    let H₀ef := excludedMinorPart n r ⟨0, by omega⟩ ∪ {excludedMinorE n r, excludedMinorF n r}
    let N' := N.relax H₀ef
    ∀ M' : Matroid (ExcludedMinorElem n r), M' ≤m N' → M' ≠ N' → M'.IsRepresentableOver K := by
  dsimp only
  set w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  set N := Matroid.vectorMatroid K w Set.univ
  set e := excludedMinorE n r
  set f := excludedMinorF n r
  set H₀ef := excludedMinorPart n r ⟨0, by omega⟩ ∪ {e, f}
  set N' := N.relax H₀ef
  obtain ⟨hN_rep, _, -, hCH, -, -, -, -, -⟩ :=
    ch7_base_properties hn hnr hH0_ind hH1_ind hMwM hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1
      hsup_eq hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1 hy hp hp' he_vec
      hf_vec
  have hH₀_CH : N.IsCircuitHyperplane H₀ef := hCH ⟨0, by omega⟩
  have h2ch : ∀ {i : Fin n} (hi0 : i.1 ≠ 0),
      let Hᵢef := excludedMinorPart n r i ∪ {e, f}
      N'.IsCircuitHyperplane Hᵢef ∧ (N'.relax Hᵢef).IsRepresentableOver K := fun {i} hi0 ↦
    ch7_two_ch_representable hn hnr hH0_ind hH1_ind hMwM hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1
      hsup_eq hfin_Q hP0_not hP1_not hG_li hG_span hG_P0 hG_P1 hG_Q havoid0 havoid1 hy hp hp'
      he_vec hf_vec hi0
  have hdel : ∀ x : ExcludedMinorElem n r, (N' ＼ {x}).IsRepresentableOver K := by
    intro x
    rcases x with ⟨k, j⟩ | ⟨_ | _⟩
    · by_cases hk0 : k.1 = 0
      · have hxH0 : Sum.inl (k, j) ∈ H₀ef :=
          Or.inl (mem_excludedMinorPart_iff.mpr ⟨j, by simp [Fin.ext_iff, hk0]⟩)
        rw [show N' ＼ {Sum.inl (k, j)} = N ＼ {Sum.inl (k, j)} from
          hH₀_CH.relax_deleteElem_of_mem hxH0]
        exact hN_rep.minor (by simpa using Matroid.contract_delete_isMinor N ∅ {Sum.inl (k, j)})
      · obtain ⟨hCHk, hrepk⟩ := h2ch hk0
        have hxHk : Sum.inl (k, j) ∈ excludedMinorPart n r k ∪ {e, f} :=
          Or.inl (mem_excludedMinorPart_iff.mpr ⟨j, rfl⟩)
        rw [show N' ＼ {Sum.inl (k, j)} =
            (N'.relax (excludedMinorPart n r k ∪ {e, f})) ＼ {Sum.inl (k, j)} from
          (hCHk.relax_deleteElem_of_mem hxHk).symm]
        exact hrepk.minor (by simpa using Matroid.contract_delete_isMinor _ ∅ {Sum.inl (k, j)})
    · have heH0 : e ∈ H₀ef := Or.inr (Or.inl rfl)
      rw [show (Sum.inr false : ExcludedMinorElem n r) = e from
        (excludedMinorE_def n r).symm]
      rw [show N' ＼ {e} = N ＼ {e} from hH₀_CH.relax_deleteElem_of_mem heH0]
      exact hN_rep.minor (by simpa using Matroid.contract_delete_isMinor N ∅ {e})
    · have hfH0 : f ∈ H₀ef := Or.inr (Or.inr rfl)
      rw [show (Sum.inr true : ExcludedMinorElem n r) = f from
        (excludedMinorF_def n r).symm]
      rw [show N' ＼ {f} = N ＼ {f} from hH₀_CH.relax_deleteElem_of_mem hfH0]
      exact hN_rep.minor (by simpa using Matroid.contract_delete_isMinor N ∅ {f})
  have hcon : ∀ x : ExcludedMinorElem n r, (N' ／ {x}).IsRepresentableOver K := by
    intro x
    rcases x with ⟨k, j⟩ | ⟨_ | _⟩
    · have hex_l : ∃ l : Fin n, l.1 ≠ 0 ∧ l ≠ k := by
        by_cases hk1 : k.1 = 1
        · exact ⟨⟨2, by omega⟩, by simp, fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨1, by omega⟩, by simp, fun h ↦ hk1 (congrArg Fin.val h).symm⟩
      obtain ⟨l, hl0, hlk⟩ := hex_l
      obtain ⟨hCHl, hrepl⟩ := h2ch hl0
      have hxN' : Sum.inl (k, j) ∈ N'.E := by
        rw [Matroid.relax_ground, Matroid.vectorMatroid_ground]
        trivial
      have hx_not_Hl : Sum.inl (k, j) ∉ excludedMinorPart n r l ∪ {e, f} := by
        rintro (hpart | (h1 | h2))
        · obtain ⟨j', hj'⟩ := mem_excludedMinorPart_iff.mp hpart
          exact hlk (congrArg (fun p : Fin n × Fin (r - 1) ↦ p.1) (Sum.inl.inj hj')).symm
        · have h1' : Sum.inl (k, j) = excludedMinorE n r := h1
          exact excludedMinorE_notMem_nonEF n r
            (h1' ▸ mem_excludedMinorNonEF_iff.mpr ⟨(k, j), rfl⟩)
        · have h2' : Sum.inl (k, j) = excludedMinorF n r := h2
          exact excludedMinorF_notMem_nonEF n r
            (h2' ▸ mem_excludedMinorNonEF_iff.mpr ⟨(k, j), rfl⟩)
      rw [show N' ／ {Sum.inl (k, j)} =
          (N'.relax (excludedMinorPart n r l ∪ {e, f})) ／ {Sum.inl (k, j)} from
        (hCHl.relax_contractElem_of_notMem ⟨hxN', hx_not_Hl⟩).symm]
      exact hrepl.minor (by simpa using Matroid.contract_delete_isMinor _ {Sum.inl (k, j)} ∅)
    · rw [show (Sum.inr false : ExcludedMinorElem n r) = e from
        (excludedMinorE_def n r).symm]
      exact ch7_contract_e_isRepresentableOver hn hnr hH1_hyp hH0_ind hH1_ind hMwM hwM_mem
        hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1 hsup_eq hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1
        hG_Q havoid0 havoid1 hy hp hp' he_vec hf_vec
    · rw [show (Sum.inr true : ExcludedMinorElem n r) = f from
        (excludedMinorF_def n r).symm]
      exact ch7_contract_f_isRepresentableOver hn hnr hH1_hyp hH0_ind hH1_ind hMwM hwM_mem
        hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1 hsup_eq hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1
        hG_Q havoid0 havoid1 hy hp hp' he_vec hf_vec
  intro M' hminor hne
  obtain ⟨x, _, hcon_or_del⟩ := ch7_exists_single_elem_minor hminor hne
  rcases hcon_or_del with hmc | hmd
  · exact (hcon x).minor hmc
  · exact (hdel x).minor hmd

/-- `N'` belongs to the `n`-th Kinser class `\mathcal{K}_n` (`final2.tex:1946`), proved via the
`G'` cycle contradiction on the `n - 1` double relaxations from Lemma 7.7 and the tightened
representable matroid `N`. -/
theorem ch7_isInKinserClass_n {K : Type*} [Field K] [Infinite K] {n r : ℕ}
    (hn : 5 ≤ n) (hnr : n ≤ r)
    {M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))}
    (hH0_ind : M₁.Indep (Set.range Sum.inl)) (hH1_ind : M₁.Indep (Set.range Sum.inr))
    {S_M P₀ P₁ : Submodule K (Fin (r + 1) → K)}
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → (Fin (r + 1) → K)}
    (hMwM : M₁ = Matroid.vectorMatroid K wM Set.univ)
    (hfin_SM : Module.finrank K ↥S_M = r) (hspan_SM : span K (Set.range wM) = S_M)
    (hP0 : P₀ = span K (wM '' Set.range Sum.inl))
    (hP1 : P₁ = span K (wM '' Set.range Sum.inr))
    (hfin_P0 : Module.finrank K ↥P₀ = r - 1) (hfin_P1 : Module.finrank K ↥P₁ = r - 1)
    (hsup_eq : P₀ ⊔ P₁ = S_M)
    (hfin_Q : Module.finrank K ↥(P₀ ⊓ P₁) = r - 2)
    (hP0_not : ∀ j, wM (Sum.inr j) ∉ P₀) (hP1_not : ∀ j, wM (Sum.inl j) ∉ P₁)
    {G : Fin n ⊕ Fin (r - n + 1) → (Fin (r + 1) → K)} (hG_li : LinearIndependent K G)
    (hG_span : span K (Set.range G) = ⊤)
    (hG_P0 : span K (G '' ch7ComplPair n r ⟨0, by omega⟩) = P₀)
    (hG_P1 : span K (G '' ch7ComplPair n r ⟨n - 1, by omega⟩) = P₁)
    (hG_Q : ∀ b : Fin (r - n + 1), IsFreeIn (P₀ ⊓ P₁)
      (Set.range wM ∪ (fun j ↦ G (Sum.inr j)) '' {j : Fin (r - n + 1) | j < b})
      (G (Sum.inr b)))
    (havoid0 : ∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
      wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k))
    (havoid1 : ∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
      wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k))
    {y : Fin ((n - 2) * (r - 1)) → (Fin (r + 1) → K)} {p p' e_vec f_vec : Fin (r + 1) → K}
    (hy : ∀ q : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨q.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) q})
        (y (ch7LexEquiv n r (by omega) q)))
    (hp : IsFreeIn (span K (G '' Set.range Sum.inr))
      (Set.range wM ∪ Set.range G ∪ Set.range y) p)
    (hp' : IsFreeIn (⊤ : Submodule K (Fin (r + 1) → K))
      (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)) p')
    (he_vec : IsFreeIn (span K {p, p'})
      (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y))) e_vec)
    (hf_vec : IsFreeIn (span K {p, p'})
      (insert e_vec (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)))) f_vec) :
    let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
    let N := Matroid.vectorMatroid K w Set.univ
    let H₀ef := excludedMinorPart n r ⟨0, by omega⟩ ∪ {excludedMinorE n r, excludedMinorF n r}
    let N' := N.relax H₀ef
    N'.IsInKinserClass n := by
  classical
  dsimp only
  have hr : 5 ≤ r := le_trans hn hnr
  set w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  set N := Matroid.vectorMatroid K w Set.univ
  set e := excludedMinorE n r
  set f := excludedMinorF n r
  let H : Fin n → Set (ExcludedMinorElem n r) := fun k ↦ excludedMinorPart n r k
  set H₀ef := H ⟨0, by omega⟩ ∪ {e, f}
  set N' := N.relax H₀ef
  obtain ⟨hN_rep, _, -, hCH, -, -, -, -, -⟩ :=
    ch7_base_properties hn hnr hH0_ind hH1_ind hMwM hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1
      hsup_eq hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1 hy hp hp' he_vec
      hf_vec
  have hH₀_CH : N.IsCircuitHyperplane H₀ef := hCH ⟨0, by omega⟩
  have _ : N'.RankFinite := hH₀_CH.relax_rankFinite
  have hNE : N.E = Set.univ := Matroid.vectorMatroid_ground K w Set.univ
  have hN'E : N'.E = Set.univ := (Matroid.relax_ground N H₀ef).trans hNE
  by_contra hnot
  obtain ⟨X, hbad⟩ := (not_isInKinserClass_iff_exists_isBadFamily N' (by omega)).mp hnot
  obtain ⟨_, _, hbad⟩ := (isBadFamily_def N' n X).mp hbad
  have hN_ineq : N.kinserLHS n X ≤ N.kinserRHS n X :=
    ((Matroid.isInKinserClass_iff N n).mp
      (matroid_isRepresentableOver_isInKinserClass hN_rep (by omega))).2 X
  have hN'_ge_N : ∀ S, N.rk S ≤ N'.rk S := fun S ↦
    ch7_relax_rk_le hH₀_CH (hNE ▸ Set.subset_univ S)
  have hRHS_N_le : N.kinserRHS n X ≤ N'.kinserRHS n X := by
    rw [Matroid.kinserRHS_def N (by omega), Matroid.kinserRHS_def N' (by omega)]
    exact add_le_add (add_le_add (add_le_add (hN'_ge_N _) (hN'_ge_N _))
      (Finset.sum_le_sum fun _ _ ↦ hN'_ge_N _)) (Finset.sum_le_sum fun _ _ ↦ hN'_ge_N _)
  obtain ⟨v₀, x₀, hx₀X, hx₀H0⟩ := ch7_exists_lhs_index_inter_of_lt (by omega)
    (excludedMinorPart_nonempty (by omega) ⟨0, by omega⟩) Set.subset_union_left
    (fun S hneq ↦ by_contra fun hne ↦
      hneq (ch7_relax_rk_eq_self_of_ne hH₀_CH (hNE ▸ Set.subset_univ S) hne))
    (show N.kinserLHS n X < N'.kinserLHS n X by omega)
  have hedge_j : ∀ j : Fin n, 1 ≤ j.1 →
      ∃ a b : Fin n, (kinserGraph n).Adj a b ∧ X a ∪ X b = H j ∪ {e, f} := by
    intro j hj
    obtain ⟨hCHj, hrepj⟩ := ch7_two_ch_representable hn hnr hH0_ind hH1_ind hMwM hfin_SM hspan_SM
      hP0 hP1 hfin_P0 hfin_P1 hsup_eq hfin_Q hP0_not hP1_not hG_li hG_span hG_P0 hG_P1 hG_Q
      havoid0 havoid1 hy hp hp' he_vec hf_vec (by omega : j.1 ≠ 0)
    let N'' := N'.relax (H j ∪ {e, f})
    have _ : N''.RankFinite := hCHj.relax_rankFinite
    have hN''_ineq : N''.kinserLHS n X ≤ N''.kinserRHS n X :=
      ((Matroid.isInKinserClass_iff N'' n).mp
        (matroid_isRepresentableOver_isInKinserClass hrepj (by omega))).2 X
    have hN''_ge_N' : ∀ S, N'.rk S ≤ N''.rk S := fun S ↦
      ch7_relax_rk_le hCHj (by rw [hN'E]; exact Set.subset_univ S)
    have hLHS_N'_le : N'.kinserLHS n X ≤ N''.kinserLHS n X := by
      rw [Matroid.kinserLHS_def N' (by omega), Matroid.kinserLHS_def N'' (by omega)]
      exact add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun _ _ ↦ hN''_ge_N' _)
        (hN''_ge_N' _)) (hN''_ge_N' _)) (Finset.sum_le_sum fun _ _ ↦ hN''_ge_N' _)
    exact ch7_exists_rhs_adj_of_lt (by omega)
      (fun S hneq ↦ by_contra fun hne ↦
        hneq (ch7_relax_rk_eq_self_of_ne hCHj (by rw [hN'E]; exact Set.subset_univ S) hne))
      (show N'.kinserRHS n X < N''.kinserRHS n X by omega)
  choose ea eb hG_adj hG_union using hedge_j
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1
  have hx0_out : ∀ {j : Fin n}, 1 ≤ j.1 → x₀ ∉ H j ∪ {e, f} := fun {j} hj hx ↦ by
    rcases hx with hj' | (rfl | rfl)
    · have hj0 : j ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hdisj : Disjoint (excludedMinorPart n r ⟨0, by omega⟩) (excludedMinorPart n r j) :=
        excludedMinorPart_disjoint hj0.symm
      exact Set.disjoint_left.mp hdisj hx₀H0 hj'
    · exact excludedMinorE_notMem_nonEF n r (excludedMinorPart_subset_nonEF n r _ hx₀H0)
    · exact excludedMinorF_notMem_nonEF n r (excludedMinorPart_subset_nonEF n r _ hx₀H0)
  have hno_v0 : ∀ j (hj : j ∈ J), ea j (Finset.mem_filter.mp hj).2 ≠ v₀ ∧
      eb j (Finset.mem_filter.mp hj).2 ≠ v₀ := fun j hj ↦
    let hj1 := (Finset.mem_filter.mp hj).2
    ⟨fun h ↦ hx0_out hj1 (hG_union j hj1 ▸ Or.inl (h ▸ hx₀X)),
     fun h ↦ hx0_out hj1 (hG_union j hj1 ▸ Or.inr (h ▸ hx₀X))⟩
  let V' := {v : Fin n // v ≠ v₀}
  let mkE : ∀ j ∈ J, Sym2 V' := fun j hj ↦
    s(⟨ea j (Finset.mem_filter.mp hj).2, (hno_v0 j hj).1⟩,
      ⟨eb j (Finset.mem_filter.mp hj).2, (hno_v0 j hj).2⟩)
  let E' : Finset (Sym2 V') := J.attach.image fun j ↦ mkE j.1 j.2
  let G' : SimpleGraph V' :=
    { Adj := fun u v ↦ u ≠ v ∧ s(u, v) ∈ E'
      symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hG'_edge : ∀ e' ∈ E', ¬ e'.IsDiag := fun e' he' ↦ by
    obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp he'
    rw [Sym2.mk_isDiag_iff]
    exact fun heq ↦ (hG_adj j (Finset.mem_filter.mp hj).2).ne (congrArg Subtype.val heq)
  have hG'_edgeSet : G'.edgeSet = (E' : Set (Sym2 V')) := by
    ext e'; induction e' using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, G']
      exact ⟨fun ⟨_, h⟩ ↦ h,
        fun h ↦ ⟨fun heq ↦ hG'_edge s(u, v) h (Sym2.mk_isDiag_iff.mpr heq), h⟩⟩
  have hmkE_inj : ∀ j₁ (hj₁ : j₁ ∈ J) j₂ (hj₂ : j₂ ∈ J), mkE j₁ hj₁ = mkE j₂ hj₂ → j₁ = j₂ :=
    fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have hunion : H j₁ ∪ {e, f} = H j₂ ∪ {e, f} := by
        rw [← hG_union j₁ (Finset.mem_filter.mp hj₁).2,
          ← hG_union j₂ (Finset.mem_filter.mp hj₂).2]
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [Subtype.mk.injEq] at ha hb; rw [ha, hb]
        · rw [Subtype.mk.injEq] at ha hb; rw [ha, hb, Set.union_comm]
      obtain ⟨y', hy'⟩ := excludedMinorPart_nonempty (n := n) (r := r) (by omega) j₁
      rcases (hunion ▸ Or.inl hy' : y' ∈ H j₂ ∪ {e, f}) with hy2 | (rfl | rfl)
      · by_contra hne
        exact Set.disjoint_left.mp (excludedMinorPart_disjoint (n := n) (r := r) hne) hy' hy2
      · exact absurd hy' (excludedMinorE_notMem_part n r j₁)
      · exact absurd hy' (excludedMinorF_notMem_part n r j₁)
  have hE'_card : E'.card = n - 1 := by
    rw [Finset.card_image_of_injOn fun j₁ _ j₂ _ h ↦ Subtype.ext (hmkE_inj j₁.1 j₁.2 j₂.1 j₂.2 h),
      Finset.card_attach]
    exact ch7_fin_filter_pos_card (by omega)
  have hV'_card : Nat.card V' = n - 1 := by
    rw [Nat.card_eq_fintype_card, show Fintype.card V' = (Finset.univ.erase v₀).card from
      Fintype.card_of_subtype (Finset.univ.erase v₀) fun x ↦ by simp,
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
  have hV'_pos : 0 < Nat.card V' := by rw [hV'_card]; omega
  have _ : Nonempty V' := (Nat.card_pos_iff.mp hV'_pos).1
  have hle_edge : Nat.card V' ≤ G'.edgeSet.ncard := by
    rw [hG'_edgeSet, Set.ncard_coe_finset, hE'_card, hV'_card]
  obtain ⟨v, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le hle_edge
  have hlen : 3 ≤ c.length := hc.three_le_length
  rcases c with _ | ⟨h01, c1⟩; · simp at hlen
  rcases c1 with _ | ⟨h12, c2⟩; · simp at hlen
  rcases c2 with _ | ⟨h23, c3⟩; · simp at hlen
  rename_i b d e_v
  have hnodup := hc.isTrail.edges_nodup
  simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
  obtain ⟨⟨j₁, hj₁⟩, _, hj₁_eq⟩ := Finset.mem_image.mp h01.2
  obtain ⟨⟨j₂, hj₂⟩, _, hj₂_eq⟩ := Finset.mem_image.mp h12.2
  obtain ⟨⟨j₃, hj₃⟩, _, hj₃_eq⟩ := Finset.mem_image.mp h23.2
  have hj12 : j₁ ≠ j₂ := fun h ↦ hnodup.1.1 (hj₁_eq.symm.trans (hj₂_eq.symm ▸ by subst h; rfl))
  have hj23 : j₂ ≠ j₃ := fun h ↦ hnodup.2.1.1 (hj₂_eq.symm.trans (hj₃_eq.symm ▸ by subst h; rfl))
  have hunion_edge : ∀ {u w' : V'} {j : Fin n} (hj : j ∈ J),
      mkE j hj = s(u, w') → X u.1 ∪ X w'.1 = H j ∪ {e, f} := fun {u w' j} hj heq ↦ by
    rcases u with ⟨u, hu⟩; rcases w' with ⟨w', hw'⟩
    rw [← hG_union j (Finset.mem_filter.mp hj).2]
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Subtype.mk.injEq] at ha hb; rw [ha, hb]
    · rw [Subtype.mk.injEq] at ha hb; rw [ha, hb, Set.union_comm]
  have hsub_mid : ∀ {x y' z : V'} {ja jb : Fin n}, ja ≠ jb →
      X x.1 ∪ X y'.1 = H ja ∪ {e, f} → X y'.1 ∪ X z.1 = H jb ∪ {e, f} → X y'.1 ⊆ {e, f} :=
    fun {_ _ _ ja jb} hne hxy hyz t hx ↦ (hxy ▸ Or.inr hx : t ∈ H ja ∪ {e, f}).elim
      (fun ha ↦ (hyz ▸ Or.inl hx : t ∈ H jb ∪ {e, f}).elim
        (fun hb ↦ (Set.disjoint_left.mp
          (excludedMinorPart_disjoint (n := n) (r := r) hne) ha hb).elim) id)
      id
  obtain ⟨y', hy'⟩ := excludedMinorPart_nonempty (n := n) (r := r) (by omega) j₂
  have hy'_in_ef : y' ∈ ({e, f} : Set (ExcludedMinorElem n r)) :=
    Set.union_subset
      (hsub_mid hj12 (hunion_edge hj₁ hj₁_eq) (hunion_edge hj₂ hj₂_eq))
      (hsub_mid hj23 (hunion_edge hj₂ hj₂_eq) (hunion_edge hj₃ hj₃_eq))
      ((hunion_edge hj₂ hj₂_eq).symm ▸ Or.inl hy')
  rcases hy'_in_ef with rfl | rfl
  · exact excludedMinorE_notMem_part n r j₂ hy'
  · exact excludedMinorF_notMem_part n r j₂ hy'

end ProperMinorsAndKinser

/-! ### Main Theorems of Chapter 7 and Chapter 1 (`final2.tex:146-150, 1932-1947`) -/

section MainTheorems

private noncomputable def finCardEquiv {α : Type*} [Fintype α] : α ≃ Fin (Fintype.card α) :=
  Fintype.equivFin α

/-- **Chapter 7 Main Theorem** (`final2.tex:1944-1947`): for any integer `n ≥ 5`, any infinite
field `K`, and any finite `K`-representable matroid `M`, there exists a finite matroid `N'`
containing `M` as an isomorphic minor such that `N' ∈ \mathcal{K}_n` and `N'` is an excluded minor
for `\mathcal{K}_{n+1}` (as well as for `K`-representability). -/
theorem excludedMinor_kinserSucc_of_representable {K α : Type*} [Field K] [Infinite K]
    {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) {n : ℕ} (hn : 5 ≤ n) :
    ∃ (m : ℕ) (N' : Matroid (Fin m)),
      N'.Finite ∧
      N'.HasIsoMinor M ∧
      N'.IsInKinserClass n ∧
      Matroid.IsExcludedMinorOf
        (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsInKinserClass (n + 1)) N' ∧
      Matroid.IsExcludedMinorOf
        (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K) N' := by
  obtain ⟨r, M₁, hr_ge, hM₁_fin, hrankM₁, hrepM₁, hH0_hyp, hH1_hyp, hH0_ind, hH1_ind, hHasMinor⟩ :=
    exists_partition_two_indep_hyperplanes_hasIsoMinor hM n
  have hnr : n ≤ r := le_trans (le_max_left n 3) hr_ge
  obtain ⟨S_M, P₀, P₁, wM, G, y, p, p', e_vec, f_vec, hMwM, hwM_mem, hfin_SM, hspan_SM,
      hP0, hP1, _, _, hfin_P0, hfin_P1, hsup_eq, hfin_Q, hP0_not, hP1_not,
      hG_li, hG_span, _, _, hG_P0, hG_P1, havoid0, havoid1, hG_Q,
      hy, hp, hp', he_vec, hf_vec⟩ :=
    exists_ch7Vectors hn hnr hrankM₁ hrepM₁ hH0_hyp hH1_hyp hH0_ind hH1_ind
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let N := Matroid.vectorMatroid K w Set.univ
  let H₀ef := excludedMinorPart n r ⟨0, by omega⟩ ∪ {excludedMinorE n r, excludedMinorF n r}
  let N₀ := N.relax H₀ef
  obtain ⟨_, hN_fin, _, _, _, _, hN₀_not_kin, _, hN₀_has_M1⟩ :=
    ch7_base_properties hn hnr hH0_ind hH1_ind hMwM hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1
      hsup_eq hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1 hy hp hp' he_vec
      hf_vec
  have _ : N.Finite := hN_fin
  have hN₀_fin : N₀.Finite := ⟨(Matroid.relax_ground N H₀ef).symm ▸ hN_fin.ground_finite⟩
  have hN₀_kin : N₀.IsInKinserClass n :=
    ch7_isInKinserClass_n hn hnr hH0_ind hH1_ind hMwM hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1
      hsup_eq hfin_Q hP0_not hP1_not hG_li hG_span hG_P0 hG_P1 hG_Q havoid0 havoid1 hy hp hp'
      he_vec hf_vec
  have hN₀_proper_rep : ∀ Q : Matroid (ExcludedMinorElem n r),
      Q ≤m N₀ → Q ≠ N₀ → Q.IsRepresentableOver K :=
    ch7_proper_minors_representable hn hnr hH1_hyp hH0_ind hH1_ind hMwM hwM_mem hfin_SM hspan_SM
      hP0 hP1 hfin_P0 hfin_P1 hsup_eq hfin_Q hP0_not hP1_not hG_li hG_span hG_P0 hG_P1 hG_Q
      havoid0 havoid1 hy hp hp' he_vec hf_vec
  have hN₀_excl_kin : Matroid.IsExcludedMinorOf
      (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsInKinserClass (n + 1)) N₀ := by
    rw [Matroid.isExcludedMinorOf_def]
    refine ⟨fun h ↦ hN₀_not_kin h.2, fun Q hQN hQne ↦ ?_⟩
    have _ : Q.Finite := ⟨hN₀_fin.ground_finite.subset hQN.subset⟩
    exact ⟨‹_›, matroid_isRepresentableOver_isInKinserClass (hN₀_proper_rep Q hQN hQne)
      (by omega)⟩
  have hN₀_excl_rep : Matroid.IsExcludedMinorOf
      (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K) N₀ := by
    rw [Matroid.isExcludedMinorOf_def]
    refine ⟨fun h ↦ hN₀_not_kin (matroid_isRepresentableOver_isInKinserClass h.2 (by omega)),
      fun Q hQN hQne ↦ ⟨⟨hN₀_fin.ground_finite.subset hQN.subset⟩, hN₀_proper_rep Q hQN hQne⟩⟩
  let eqv := finCardEquiv (α := ExcludedMinorElem n r)
  let N' := N₀.mapEquiv eqv
  let iso : N₀.Iso N' := ch7MapEquivIso N₀ eqv
  have _ : N'.Finite := ⟨Set.toFinite _⟩
  refine ⟨Fintype.card (ExcludedMinorElem n r), N', ‹_›, ?_, ?_, ?_, ?_⟩
  · exact (iso.hasIsoMinor_iff_left).mp (hN₀_has_M1.trans hHasMinor)
  · exact (iso.isInKinserClass_iff n).mp hN₀_kin
  · exact ch7_isExcludedMinor_of_iso
      (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsInKinserClass (n + 1))
      (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsInKinserClass (n + 1))
      (fun {γ δ P Q} ePQ ↦ ⟨fun ⟨hPfin, hPK⟩ ↦ ⟨(ch7_isIso_finite_iff ePQ).mp hPfin,
          (ePQ.isInKinserClass_iff (n + 1)).mp hPK⟩,
        fun ⟨hQfin, hQK⟩ ↦ ⟨(ch7_isIso_finite_iff ePQ).mpr hQfin,
          (ePQ.isInKinserClass_iff (n + 1)).mpr hQK⟩⟩)
      iso hN₀_excl_kin
  · exact ch7_isExcludedMinor_of_iso
      (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K)
      (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K)
      (fun {γ δ P Q} ePQ ↦ ⟨fun ⟨hPfin, hPrep⟩ ↦ ⟨(ch7_isIso_finite_iff ePQ).mp hPfin,
          ePQ.isRepresentableOver_iff.mp hPrep⟩,
        fun ⟨hQfin, hQrep⟩ ↦ ⟨(ch7_isIso_finite_iff ePQ).mpr hQfin,
          ePQ.isRepresentableOver_iff.mpr hQrep⟩⟩)
      iso hN₀_excl_rep

universe u

/-- Same-universe (`ULift.{u}`) variant of `excludedMinor_kinserSucc_of_representable`. -/
theorem excludedMinor_kinserSucc_of_representable_ulift {K : Type*} {α : Type u}
    [Field K] [Infinite K] {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K)
    {n : ℕ} (hn : 5 ≤ n) :
    ∃ (m : ℕ) (N' : Matroid (ULift.{u, 0} (Fin m))),
      N'.Finite ∧
      N'.HasIsoMinor M ∧
      N'.IsInKinserClass n ∧
      Matroid.IsExcludedMinorOf.{u}
        (fun {γ : Type u} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsInKinserClass (n + 1)) N' ∧
      Matroid.IsExcludedMinorOf.{u}
        (fun {γ : Type u} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K) N' := by
  obtain ⟨m, N₀, hN₀_fin, hMinor, hKin, hExclKin, hExclRep⟩ :=
    excludedMinor_kinserSucc_of_representable hM hn
  let N' : Matroid (ULift.{u, 0} (Fin m)) := N₀.mapEquiv Equiv.ulift.symm
  let iso : N₀.Iso N' := ch7MapEquivIso N₀ Equiv.ulift.symm
  have _ : N'.Finite := ⟨Set.toFinite _⟩
  refine ⟨m, N', ‹_›, (iso.hasIsoMinor_iff_left).mp hMinor, (iso.isInKinserClass_iff n).mp hKin,
    ?_, ?_⟩
  · exact ch7_isExcludedMinor_of_iso
      (fun {γ : Type} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsInKinserClass (n + 1))
      (fun {γ : Type u} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsInKinserClass (n + 1))
      (fun {γ δ P Q} ePQ ↦ ⟨fun ⟨hPfin, hPK⟩ ↦ ⟨(ch7_isIso_finite_iff ePQ).mp hPfin,
          (ePQ.isInKinserClass_iff (n + 1)).mp hPK⟩,
        fun ⟨hQfin, hQK⟩ ↦ ⟨(ch7_isIso_finite_iff ePQ).mpr hQfin,
          (ePQ.isInKinserClass_iff (n + 1)).mpr hQK⟩⟩)
      iso hExclKin
  · exact ch7_isExcludedMinor_of_iso
      (fun {γ : Type} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K)
      (fun {γ : Type u} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K)
      (fun {γ δ P Q} ePQ ↦ ⟨fun ⟨hPfin, hPrep⟩ ↦ ⟨(ch7_isIso_finite_iff ePQ).mp hPfin,
          ePQ.isRepresentableOver_iff.mp hPrep⟩,
        fun ⟨hQfin, hQrep⟩ ↦ ⟨(ch7_isIso_finite_iff ePQ).mpr hQfin,
          ePQ.isRepresentableOver_iff.mpr hQrep⟩⟩)
      iso hExclRep

/-- **Mayhew–Newman–Whittle Theorem** (Theorems 1.5 and 7.1, `final2.tex:146-148, 1932-1934`): for
any infinite field `K` and any finite `K`-representable matroid `M`, there exists an excluded minor
`N'` for `K`-representability containing `M` as an isomorphic minor. -/
theorem mnw_excludedMinor_of_representable {K α : Type*} [Field K] [Infinite K]
    {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    ∃ (m : ℕ) (N' : Matroid (Fin m)),
      N'.Finite ∧
      N'.HasIsoMinor M ∧
      Matroid.IsExcludedMinorOf
        (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K) N' := by
  obtain ⟨m, N', hfin, hmin, -, -, hexcl⟩ :=
    excludedMinor_kinserSucc_of_representable hM (n := 5) le_rfl
  exact ⟨m, N', hfin, hmin, hexcl⟩

/-- Same-universe (`ULift.{u}`) variant of `mnw_excludedMinor_of_representable`. -/
theorem mnw_excludedMinor_of_representable_ulift {K : Type*} {α : Type u}
    [Field K] [Infinite K] {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    ∃ (m : ℕ) (N' : Matroid (ULift.{u, 0} (Fin m))),
      N'.Finite ∧
      N'.HasIsoMinor M ∧
      Matroid.IsExcludedMinorOf.{u}
        (fun {γ : Type u} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K) N' := by
  obtain ⟨m, N', hfin, hmin, -, -, hexcl⟩ :=
    excludedMinor_kinserSucc_of_representable_ulift hM (n := 5) le_rfl
  exact ⟨m, N', hfin, hmin, hexcl⟩

/-- **Chapter 1 Infinite Excluded-Minors Strengthening** (`final2.tex:150`): over any infinite
field `K`, every finite `K`-representable matroid `M` is contained as an isomorphic minor in
infinitely many pairwise non-isomorphic excluded minors for `K`-representability, one in each
layer `\mathcal{K}_{k+5} \ \mathcal{K}_{k+6}`. -/
theorem infinite_excludedMinors_representable {K α : Type*} [Field K] [Infinite K]
    {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    ∃ f : ℕ → Σ m : ℕ, Matroid (Fin m),
      (∀ k : ℕ, (f k).2.Finite ∧ (f k).2.HasIsoMinor M ∧
        (f k).2.IsInKinserClass (k + 5) ∧ ¬ (f k).2.IsInKinserClass (k + 6) ∧
        Matroid.IsExcludedMinorOf
          (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K) (f k).2) ∧
      (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → ¬ (f k₁).2.IsIso (f k₂).2) := by
  have hex : ∀ k : ℕ, ∃ p : Σ m : ℕ, Matroid (Fin m),
      p.2.Finite ∧ p.2.HasIsoMinor M ∧
      p.2.IsInKinserClass (k + 5) ∧ ¬ p.2.IsInKinserClass (k + 6) ∧
      Matroid.IsExcludedMinorOf
        (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver K) p.2 := by
    intro k
    obtain ⟨m, N', hfin, hmin, hkin, hexcl_kin, hexcl_rep⟩ :=
      excludedMinor_kinserSucc_of_representable hM (n := k + 5) (by omega)
    exact ⟨⟨m, N'⟩, hfin, hmin, hkin, fun h ↦ hexcl_kin.1 ⟨hfin, h⟩, hexcl_rep⟩
  choose f hf using hex
  refine ⟨f, hf, fun k₁ k₂ hne hiso ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk2 : (f k₂).2.IsInKinserClass (k₁ + 6) :=
      isInKinserClass_of_le (by omega) (by omega) (hf k₂).2.2.1
    exact (hf k₁).2.2.2.1 ((hiso.isInKinserClass_iff (k₁ + 6)).mpr hk2)
  · have hk1 : (f k₁).2.IsInKinserClass (k₂ + 6) :=
      isInKinserClass_of_le (by omega) (by omega) (hf k₁).2.2.1
    exact (hf k₂).2.2.2.1 ((hiso.symm.isInKinserClass_iff (k₂ + 6)).mpr hk1)

/-- Unconditional non-vacuity witness for the Chapter 7 main theorem at `K = ℚ`, `n = 5`, and
`M = Matroid.freeOn (Set.univ : Set (Fin 3))`. -/
theorem excludedMinor_kinserSucc_witness :
    ∃ (m : ℕ) (N' : Matroid (Fin m)),
      N'.Finite ∧
      N'.HasIsoMinor (Matroid.freeOn (Set.univ : Set (Fin 3))) ∧
      N'.IsInKinserClass 5 ∧
      Matroid.IsExcludedMinorOf
        (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsInKinserClass 6) N' ∧
      Matroid.IsExcludedMinorOf
        (fun {γ} (Q : Matroid γ) ↦ Q.Finite ∧ Q.IsRepresentableOver ℚ) N' := by
  have hrep : (Matroid.freeOn (Set.univ : Set (Fin 3))).IsRepresentableOver ℚ := by
    have heq : Matroid.freeOn (Set.univ : Set (Fin 3)) =
        Matroid.vectorMatroid ℚ (Pi.single · (1 : ℚ) : Fin 3 → (Fin 3 → ℚ)) Set.univ := by
      refine Matroid.ext_indep (by simp) fun I hI ↦ ?_
      rw [Matroid.vectorMatroid_indep_iff_linearIndepOn]
      have hfree : (Matroid.freeOn (Set.univ : Set (Fin 3))).Indep I :=
        Matroid.freeOn_indep_iff.mpr (by simp)
      have hIu : I ⊆ Set.univ := Set.subset_univ I
      rw [iff_true_intro hfree, iff_true_intro hIu, true_and, true_iff]
      exact (Pi.linearIndependent_single_one (Fin 3) ℚ).comp Subtype.val Subtype.coe_injective
    rw [heq]
    exact Matroid.vectorMatroid_isRepresentableOver ℚ _ Set.univ
  exact excludedMinor_kinserSucc_of_representable hrep (n := 5) le_rfl

end MainTheorems

end Papers.arxiv_1401_0500
