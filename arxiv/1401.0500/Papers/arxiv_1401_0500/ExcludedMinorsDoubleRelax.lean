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

public import Papers.arxiv_1401_0500.ExcludedMinorsProps

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Chapter 7 Double-Relaxation Lemma (Lemma 7.7)

This module proves Lemma 7.7 (`final2.tex:2019-2050`) of Amanda Cameron's *"Kinser
inequalities and related matroids"* inside `namespace Papers.«arxiv-1401.0500»` unconditionally
under standard Lean axioms: for every `i : Fin n` with `i.1 ≠ 0`, `H_i ∪ {e, f}` is a
circuit–hyperplane of `N' = N.relax (H_0 ∪ {e, f})` whose relaxation `N'.relax (H_i ∪ {e, f})`
remains `K`-representable via the alternative free placement of `p` and `p'`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function Submodule
open scoped Matroid

/-! ### Lemma 7.7: Double-Relaxation Representability (`final2.tex:2019-2050`) -/

section TwoCircuitHyperplanes

private lemma ch7_relax_hi_isCircuitHyperplane {n r : ℕ}
    {N : Matroid (ExcludedMinorElem n r)} [N.RankFinite] (hNE : N.E = Set.univ)
    (hN_rank : N.rank = r + 1) {H₀ef Hᵢef : Set (ExcludedMinorElem n r)}
    (hH₀_CH : N.IsCircuitHyperplane H₀ef) (hHᵢ_CH : N.IsCircuitHyperplane Hᵢef)
    (hH_ne : Hᵢef ≠ H₀ef) :
    (N.relax H₀ef).IsCircuitHyperplane Hᵢef := by
  let N' := N.relax H₀ef
  have hdep : ¬ N'.Indep Hᵢef := by
    rw [hH₀_CH.relax_indep_iff]
    exact not_or.mpr ⟨hHᵢ_CH.isCircuit.not_indep, hH_ne⟩
  have hprop : ∀ S ⊂ Hᵢef, N'.Indep S := fun S hSH ↦
    hH₀_CH.relax_indep_iff.mpr (Or.inl (hHᵢ_CH.isCircuit.ssubset_indep hSH))
  have hcirc : N'.IsCircuit Hᵢef :=
    Matroid.isCircuit_iff_forall_ssubset.mpr
      ⟨⟨hdep, Matroid.relax_ground N H₀ef ▸ hNE ▸ Set.subset_univ _⟩, hprop⟩
  have _ : N'.RankFinite := hH₀_CH.relax_rankFinite
  have hflat : N'.IsFlat Hᵢef := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Set.Subset.antisymm (fun g hg ↦ ?_)
      (N'.subset_closure Hᵢef (Matroid.relax_ground N H₀ef ▸ hNE ▸ Set.subset_univ _))
    by_contra hgH
    have hcard_Hi : Hᵢef.ncard = r + 1 := by
      rw [Matroid.IsCircuitHyperplane.ncard_eq_rank hHᵢ_CH, hN_rank]
    have hcard_H0 : H₀ef.ncard = r + 1 := by
      rw [Matroid.IsCircuitHyperplane.ncard_eq_rank hH₀_CH, hN_rank]
    have hne_ins : insert g Hᵢef ≠ H₀ef := fun heq ↦ by
      have hc := Set.ncard_insert_of_notMem hgH (Set.toFinite Hᵢef)
      rw [heq, hcard_H0, hcard_Hi] at hc; omega
    have hrk1 : N'.rk (insert g Hᵢef) = N'.rk Hᵢef :=
      (N'.mem_closure_iff_rk_insert_eq (N'.isRkFinite_set _)
        (by rw [Matroid.relax_ground, hNE]; trivial)).mp hg
    rw [ch7_relax_rk_eq_of_ne hH₀_CH (hNE ▸ Set.subset_univ _) hne_ins,
      ch7_relax_rk_eq_of_ne hH₀_CH (hNE ▸ Set.subset_univ _) hH_ne] at hrk1
    have hgN : g ∈ N.closure Hᵢef :=
      (N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set _) (hNE ▸ Set.mem_univ _)).mpr hrk1
    exact hgH (hHᵢ_CH.isFlat.closure ▸ hgN)
  have hrk : N'.rk Hᵢef + 1 = N'.rank := by
    rw [ch7_relax_rk_eq_of_ne hH₀_CH (hNE ▸ Set.subset_univ _) hH_ne, hH₀_CH.relax_rank,
      isCircuitHyperplane_rk_add_one hHᵢ_CH]
  exact ⟨hcirc, Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflat, hrk⟩⟩

private lemma ch7_doubleRelax_notMem_span {K : Type*} [Field K] {n r : ℕ}
    (hn : 5 ≤ n) (hnr : n ≤ r)
    {G : Fin n ⊕ Fin (r - n + 1) → (Fin (r + 1) → K)} (hG_li : LinearIndependent K G)
    (hG_span : span K (Set.range G) = ⊤)
    {i : Fin n}
    {F₀ : Set (Fin (r + 1) → K)}
    {p_L p'_L e_L f_L : Fin (r + 1) → K}
    (hp_L : IsFreeIn (span K (G '' (Set.range Sum.inr ∪
      Sum.inl '' {k : Fin n | 1 ≤ k.1 ∧ k.1 ≤ i.1}))) F₀ p_L)
    (hp'_L : IsFreeIn (span K (G '' (Set.range Sum.inr ∪
      Sum.inl '' {k : Fin n | i.1 < k.1 ∨ k.1 = 0}))) (insert p_L F₀) p'_L)
    (he_L : IsFreeIn (span K {p_L, p'_L}) (insert p'_L (insert p_L F₀)) e_L)
    (hf_L : IsFreeIn (span K {p_L, p'_L}) (insert e_L (insert p'_L (insert p_L F₀))) f_L)
    {w_L : ExcludedMinorElem n r → (Fin (r + 1) → K)}
    (hw_e : w_L (excludedMinorE n r) = e_L) (hw_f : w_L (excludedMinorF n r) = f_L)
    (hwL_nonEF_sub : ∀ x ∈ excludedMinorNonEF n r, w_L x ∈ F₀) :
    let Pidx : Set (Fin n ⊕ Fin (r - n + 1)) :=
      Set.range Sum.inr ∪ Sum.inl '' {k : Fin n | 1 ≤ k.1 ∧ k.1 ≤ i.1}
    let Qidx : Set (Fin n ⊕ Fin (r - n + 1)) :=
      Set.range Sum.inr ∪ Sum.inl '' {k : Fin n | i.1 < k.1 ∨ k.1 = 0}
    span K (G '' Pidx) ⊔ span K (G '' Qidx) = ⊤ ∧
      e_L ∈ span K {p_L, p'_L} ∧
      e_L ∉ span K {p_L} ∧
      Module.finrank K ↥(span K ({p_L, p'_L} : Set (Fin (r + 1) → K))) = 2 ∧
      (∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ excludedMinorNonEF n r →
        (LinearIndepOn K w_L (insert (excludedMinorE n r) A₀) ↔
          LinearIndepOn K w_L A₀ ∧ A₀.ncard ≤ r) ∧
        (LinearIndepOn K w_L (insert (excludedMinorF n r) A₀) ↔
          LinearIndepOn K w_L A₀ ∧ A₀.ncard ≤ r)) := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let V := Fin (r + 1) → K
  have hfinV : Module.finrank K V = r + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let Pidx : Set (Fin n ⊕ Fin (r - n + 1)) :=
    Set.range Sum.inr ∪ Sum.inl '' {k : Fin n | 1 ≤ k.1 ∧ k.1 ≤ i.1}
  let Qidx : Set (Fin n ⊕ Fin (r - n + 1)) :=
    Set.range Sum.inr ∪ Sum.inl '' {k : Fin n | i.1 < k.1 ∨ k.1 = 0}
  let S_P : Submodule K V := span K (G '' Pidx)
  let S_Q : Submodule K V := span K (G '' Qidx)
  have hPQ_top : S_P ⊔ S_Q = ⊤ := by
    rw [← Submodule.span_union, ← Set.image_union]
    refine Submodule.eq_top_of_finrank_eq ?_
    have huniv : Pidx ∪ Qidx = Set.univ := by
      ext (k | b)
      · by_cases hk0 : k.1 = 0
        · exact iff_of_true (Or.inr (Or.inr ⟨k, Or.inr hk0, rfl⟩)) trivial
        · by_cases hki : k.1 ≤ i.1
          · exact iff_of_true (Or.inl (Or.inr ⟨k, ⟨by omega, hki⟩, rfl⟩)) trivial
          · exact iff_of_true (Or.inr (Or.inr ⟨k, Or.inl (by omega), rfl⟩)) trivial
      · exact iff_of_true (Or.inl (Or.inl ⟨b, rfl⟩)) trivial
    rw [huniv, Set.image_univ, hG_span, finrank_top]
  have hp_L_ne : p_L ≠ 0 := fun hp0 ↦ by
    have hSP_pos : 0 < Module.finrank K ↥S_P := by
      have hsub : span K (G '' Set.range Sum.inr) ≤ S_P :=
        span_mono (Set.image_mono Set.subset_union_left)
      have hli : LinearIndependent K (fun b : Fin (r - n + 1) ↦ G (Sum.inr b)) :=
        hG_li.comp Sum.inr Sum.inr_injective
      have heq : G '' Set.range Sum.inr = Set.range fun b : Fin (r - n + 1) ↦ G (Sum.inr b) := by
        ext v; simp [eq_comm]
      have h1 : 0 < Module.finrank K ↥(span K (G '' Set.range Sum.inr)) := by
        rw [heq, finrank_span_eq_card hli, Fintype.card_fin]; omega
      exact lt_of_lt_of_le h1 (Submodule.finrank_mono hsub)
    have hle : S_P ≤ span K (∅ : Set V) :=
      hp_L.le_span_of_mem_span (A := ∅) (Set.empty_subset _) (hp0 ▸ Submodule.zero_mem _)
    have hfr := Submodule.finrank_mono hle
    rw [span_empty, finrank_bot] at hfr
    omega
  have hp'_L_not_p : p'_L ∉ span K {p_L} := fun hmem ↦ by
    have hle : S_Q ≤ span K ({p_L} : Set V) :=
      hp'_L.le_span_of_mem_span (A := {p_L}) (Set.singleton_subset_iff.mpr (Or.inl rfl)) hmem
    have hSQ_ge2 : 2 ≤ Module.finrank K ↥S_Q := by
      let b0 : Fin n ⊕ Fin (r - n + 1) := Sum.inl ⟨0, by omega⟩
      let b1 : Fin n ⊕ Fin (r - n + 1) := Sum.inr ⟨0, by omega⟩
      have hsub : span K ({G b0, G b1} : Set V) ≤ S_Q := by
        refine span_le.mpr ?_
        rintro _ (rfl | rfl)
        · exact subset_span ⟨b0, Or.inr ⟨⟨0, by omega⟩, Or.inr rfl, rfl⟩, rfl⟩
        · exact subset_span ⟨b1, Or.inl ⟨⟨0, by omega⟩, rfl⟩, rfl⟩
      have hli2 : LinearIndependent K ![G b0, G b1] := by
        have hcomp : ![G b0, G b1] = G ∘ ![b0, b1] := funext fun j ↦ by fin_cases j <;> rfl
        rw [hcomp]
        exact hG_li.comp ![b0, b1] fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all
      have hrange : ({G b0, G b1} : Set V) = Set.range ![G b0, G b1] := by
        ext v; simp [or_comm]
      have hfr1 := Submodule.finrank_mono hsub
      rw [hrange, finrank_span_eq_card hli2, Fintype.card_fin] at hfr1
      exact hfr1
    have hfr := Submodule.finrank_mono hle
    have h1 : Module.finrank K ↥(span K ({p_L} : Set V)) ≤ 1 :=
      finrank_span_singleton_le_one K p_L
    omega
  have hfin_pp' : Module.finrank K ↥(span K ({p_L, p'_L} : Set V)) = 2 := by
    have hli2 : LinearIndependent K ![p_L, p'_L] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hc1 : c 1 = 0 := by_contra fun hc1 ↦ hp'_L_not_p <| by
        have hsum : c 0 • p_L + c 1 • p'_L = 0 := by simpa [Fin.sum_univ_two] using hc
        have h1 : p'_L = (-(c 1)⁻¹ * c 0) • p_L := by
          have : c 1 • p'_L = (-c 0) • p_L := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
          calc p'_L = (c 1)⁻¹ • (c 1 • p'_L) := by
                rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
            _ = (c 1)⁻¹ • ((-c 0) • p_L) := congrArg _ this
            _ = (-(c 1)⁻¹ * c 0) • p_L := by rw [smul_smul]; ring_nf
        rw [h1]; exact Submodule.smul_mem _ _ (subset_span rfl)
      have hc0 : c 0 = 0 := by_contra fun hc0 ↦ hp_L_ne <| by
        have hsum : c 0 • p_L = 0 := by simpa [Fin.sum_univ_two, hc1] using hc
        exact (smul_eq_zero.mp hsum).resolve_left hc0
      fin_cases j <;> [exact hc0; exact hc1]
    have hrange : ({p_L, p'_L} : Set V) = Set.range ![p_L, p'_L] := by
      ext v; simp [or_comm]
    rw [hrange, finrank_span_eq_card hli2, Fintype.card_fin]
  have he_not_p : e_L ∉ span K {p_L} := fun hmem ↦ by
    have hle := he_L.le_span_of_mem_span (A := {p_L})
      (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl))) hmem
    have hfr := Submodule.finrank_mono hle
    have h1 := finrank_span_singleton_le_one K p_L
    rw [hfin_pp'] at hfr; omega
  have hnot_span : ∀ A₀ : Set (ExcludedMinorElem n r),
      A₀ ⊆ excludedMinorNonEF n r → A₀.ncard ≤ r →
      e_L ∉ span K (w_L '' A₀) ∧ f_L ∉ span K (w_L '' A₀) := by
    intro A₀ hA₀ hcard
    have hA₀_sub : w_L '' A₀ ⊆ F₀ := by
      rintro _ ⟨z, hz, rfl⟩; exact hwL_nonEF_sub z (hA₀ hz)
    have htop_not : ¬ (⊤ : Submodule K V) ≤ span K (w_L '' A₀) := fun htop ↦ by
      have hfr1 := Submodule.finrank_mono htop
      have hfr2 := finrank_span_le_card_subset K w_L (Set.toFinite A₀)
      have hle := (hfr1.trans hfr2).trans hcard
      rw [finrank_top, hfinV] at hle
      omega
    have hpp_not : ¬ span K ({p_L, p'_L} : Set V) ≤ span K (w_L '' A₀) := fun hpp ↦ htop_not <| by
      have hp'_in : p'_L ∈ span K (w_L '' A₀) := hpp (subset_span (Or.inr rfl))
      have hp_in : p_L ∈ span K (w_L '' A₀) := hpp (subset_span (Or.inl rfl))
      have hSQ_ins := hp'_L.le_span_of_mem_span (Set.insert_subset_insert hA₀_sub)
        (span_mono (Set.subset_insert p_L _) hp'_in)
      have hSQ : S_Q ≤ span K (w_L '' A₀) :=
        hSQ_ins.trans (span_le.mpr (Set.insert_subset_iff.mpr ⟨hp_in, subset_span⟩))
      have hSP := hp_L.le_span_of_mem_span hA₀_sub hp_in
      rw [← hPQ_top]
      exact sup_le hSP hSQ
    refine ⟨fun he_mem ↦ hpp_not ?_, fun hf_mem ↦ hpp_not ?_⟩
    · exact he_L.le_span_of_mem_span
        (hA₀_sub.trans ((Set.subset_insert p_L F₀).trans (Set.subset_insert p'_L _))) he_mem
    · exact hf_L.le_span_of_mem_span
        (hA₀_sub.trans ((Set.subset_insert p_L F₀).trans
          ((Set.subset_insert p'_L _).trans (Set.subset_insert e_L _)))) hf_mem
  have hli_ins : ∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ excludedMinorNonEF n r →
      (LinearIndepOn K w_L (insert (excludedMinorE n r) A₀) ↔
        LinearIndepOn K w_L A₀ ∧ A₀.ncard ≤ r) ∧
      (LinearIndepOn K w_L (insert (excludedMinorF n r) A₀) ↔
        LinearIndepOn K w_L A₀ ∧ A₀.ncard ≤ r) := by
    intro A₀ hA₀
    let e := excludedMinorE n r
    let f := excludedMinorF n r
    have he_not : e ∉ A₀ := fun h ↦ excludedMinorE_notMem_nonEF n r (hA₀ h)
    have hf_not : f ∉ A₀ := fun h ↦ excludedMinorF_notMem_nonEF n r (hA₀ h)
    have hli_card_le : ∀ S : Set (ExcludedMinorElem n r), LinearIndepOn K w_L S → S.ncard ≤ r + 1 :=
      fun S hS ↦ by
        let _ : Fintype S := (Set.toFinite S).fintype
        have heq : w_L '' S = Set.range fun z : S ↦ w_L z.1 := Set.image_eq_range w_L S
        have h1 : S.ncard = Module.finrank K ↥(span K (w_L '' S)) := by
          rw [heq, finrank_span_eq_card hS, ← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
        have h2 := Submodule.finrank_le (span K (w_L '' S))
        rw [hfinV] at h2; omega
    constructor
    · rw [linearIndepOn_insert he_not, hw_e]
      refine ⟨fun ⟨hli, hnot⟩ ↦ ⟨hli, ?_⟩, fun ⟨hli, hcard⟩ ↦
        ⟨hli, (hnot_span A₀ hA₀ hcard).1⟩⟩
      have hcard_ins := hli_card_le (insert e A₀)
        ((linearIndepOn_insert he_not).mpr ⟨hli, hw_e ▸ hnot⟩)
      rw [Set.ncard_insert_of_notMem he_not (Set.toFinite A₀)] at hcard_ins
      omega
    · rw [linearIndepOn_insert hf_not, hw_f]
      refine ⟨fun ⟨hli, hnot⟩ ↦ ⟨hli, ?_⟩, fun ⟨hli, hcard⟩ ↦
        ⟨hli, (hnot_span A₀ hA₀ hcard).2⟩⟩
      have hcard_ins := hli_card_le (insert f A₀)
        ((linearIndepOn_insert hf_not).mpr ⟨hli, hw_f ▸ hnot⟩)
      rw [Set.ncard_insert_of_notMem hf_not (Set.toFinite A₀)] at hcard_ins
      omega
  exact ⟨hPQ_top, he_L.mem, he_not_p, hfin_pp', hli_ins⟩

private lemma ch7_doubleRelax_notMem_span_insert_e {K : Type*} [Field K] {n r : ℕ}
    (hn : 5 ≤ n) (hnr : n ≤ r)
    {P₀ P₁ : Submodule K (Fin (r + 1) → K)}
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → (Fin (r + 1) → K)}
    (hP0 : P₀ = span K (wM '' Set.range Sum.inl))
    (hP1 : P₁ = span K (wM '' Set.range Sum.inr))
    (hfin_P0 : Module.finrank K ↥P₀ = r - 1) (hfin_P1 : Module.finrank K ↥P₁ = r - 1)
    (hfin_Q : Module.finrank K ↥(P₀ ⊓ P₁) = r - 2)
    (hP0_not : ∀ j, wM (Sum.inr j) ∉ P₀) (hP1_not : ∀ j, wM (Sum.inl j) ∉ P₁)
    {G : Fin n ⊕ Fin (r - n + 1) → (Fin (r + 1) → K)} (hG_li : LinearIndependent K G)
    (hG_Q : ∀ b : Fin (r - n + 1), IsFreeIn (P₀ ⊓ P₁)
      (Set.range wM ∪ (fun j ↦ G (Sum.inr j)) '' {j : Fin (r - n + 1) | j < b})
      (G (Sum.inr b)))
    (havoid0 : ∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
      wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k))
    (havoid1 : ∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
      wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k))
    {y : Fin ((n - 2) * (r - 1)) → (Fin (r + 1) → K)} {e_vec f_vec : Fin (r + 1) → K}
    (hy : ∀ q : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨q.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) q})
        (y (ch7LexEquiv n r (by omega) q)))
    {i : Fin n} (hi0 : i.1 ≠ 0)
    {p_L p'_L e_L f_L : Fin (r + 1) → K}
    (hp_L : IsFreeIn (span K (G '' (Set.range Sum.inr ∪
      Sum.inl '' {k : Fin n | 1 ≤ k.1 ∧ k.1 ≤ i.1})))
      (Set.range wM ∪ Set.range G ∪ Set.range y) p_L)
    (hp'_L : IsFreeIn (span K (G '' (Set.range Sum.inr ∪
      Sum.inl '' {k : Fin n | i.1 < k.1 ∨ k.1 = 0})))
      (insert p_L (Set.range wM ∪ Set.range G ∪ Set.range y)) p'_L)
    (hf_L : IsFreeIn (span K {p_L, p'_L})
      (insert e_L (insert p'_L (insert p_L (Set.range wM ∪ Set.range G ∪ Set.range y)))) f_L)
    (hPQ_top : span K (G '' (Set.range Sum.inr ∪
      Sum.inl '' {k : Fin n | 1 ≤ k.1 ∧ k.1 ≤ i.1})) ⊔
      span K (G '' (Set.range Sum.inr ∪
        Sum.inl '' {k : Fin n | i.1 < k.1 ∨ k.1 = 0})) = ⊤)
    (hfin_pp' : Module.finrank K ↥(span K ({p_L, p'_L} : Set (Fin (r + 1) → K))) = 2)
    {w_L : ExcludedMinorElem n r → (Fin (r + 1) → K)}
    (hw_part : ∀ k : Fin n,
      span K (w_L '' excludedMinorPart n r k) = span K (G '' ch7ComplPair n r k))
    (hwL_nonEF : ∀ x ∈ excludedMinorNonEF n r,
      w_L x = ch7VecFromSeq hn (by omega) wM y e_vec f_vec x)
    (hwL_nonEF_sub : ∀ x ∈ excludedMinorNonEF n r,
      w_L x ∈ Set.range wM ∪ Set.range G ∪ Set.range y)
    {A₀ : Set (ExcludedMinorElem n r)} (hA₀_sub : A₀ ⊆ excludedMinorNonEF n r)
    (hcard_le : A₀.ncard ≤ r - 1)
    (hcase : (∀ k : Fin n, A₀ ≠ excludedMinorPart n r k) ∨
      A₀ = excludedMinorPart n r ⟨0, by omega⟩ ∨ A₀ = excludedMinorPart n r i) :
    f_L ∉ span K (insert e_L (w_L '' A₀)) := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let V := Fin (r + 1) → K
  have hfinV : Module.finrank K V = r + 1 := Module.finrank_fin_fun K
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let F₀ : Set V := Set.range wM ∪ Set.range G ∪ Set.range y
  let Pidx : Set (Fin n ⊕ Fin (r - n + 1)) :=
    Set.range Sum.inr ∪ Sum.inl '' {k : Fin n | 1 ≤ k.1 ∧ k.1 ≤ i.1}
  let Qidx : Set (Fin n ⊕ Fin (r - n + 1)) :=
    Set.range Sum.inr ∪ Sum.inl '' {k : Fin n | i.1 < k.1 ∨ k.1 = 0}
  let S_P : Submodule K V := span K (G '' Pidx)
  let S_Q : Submodule K V := span K (G '' Qidx)
  intro hf_mem
  have hsub_ins : insert e_L (w_L '' A₀) ⊆ insert e_L (insert p'_L (insert p_L F₀)) := by
    rintro _ (rfl | ⟨z, hz, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (hwL_nonEF_sub z (hA₀_sub hz))))
  have hpp'_le : span K ({p_L, p'_L} : Set V) ≤ span K (insert e_L (w_L '' A₀)) :=
    hf_L.le_span_of_mem_span hsub_ins hf_mem
  let W := span K (w_L '' A₀)
  let PP := span K ({p_L, p'_L} : Set V)
  have hinter_ne : PP ⊓ W ≠ ⊥ := by
    intro hbot
    let f_q : ↥PP →ₗ[K] (V ⧸ W) := W.mkQ.comp PP.subtype
    have hker : LinearMap.ker f_q = ⊥ := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, eq_bot_iff]
      rintro ⟨v, hv⟩ hmem
      change v ∈ W at hmem
      have hv0 : v ∈ (⊥ : Submodule K V) := hbot ▸ ⟨hv, hmem⟩
      exact Subtype.ext ((Submodule.mem_bot K).mp hv0)
    have hrange_le : LinearMap.range f_q ≤ span K ({W.mkQ e_L} : Set (V ⧸ W)) := by
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      have hv_mem : v ∈ span K (insert e_L (w_L '' A₀)) := hpp'_le hv
      rw [span_insert, Submodule.mem_sup] at hv_mem
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hv_mem
      rw [Submodule.mem_span_singleton] at hu₁
      obtain ⟨c, rfl⟩ := hu₁
      change W.mkQ (c • e_L + u₂) ∈ _
      have hu₂_zero : W.mkQ u₂ = 0 := (Submodule.mkQ_apply W u₂).trans
        ((Submodule.Quotient.mk_eq_zero W).mpr hu₂)
      rw [map_add, map_smul, hu₂_zero, add_zero]
      exact Submodule.smul_mem _ c (subset_span rfl)
    have hfr1 : 2 = Module.finrank K (LinearMap.range f_q) :=
      hfin_pp'.symm.trans
        (LinearEquiv.ofInjective f_q (LinearMap.ker_eq_bot.mp hker)).finrank_eq
    have hfr2 : Module.finrank K (LinearMap.range f_q) ≤
        Module.finrank K ↥(span K ({W.mkQ e_L} : Set (V ⧸ W))) :=
      Submodule.finrank_mono hrange_le
    have hfr3 : Module.finrank K ↥(span K ({W.mkQ e_L} : Set (V ⧸ W))) ≤ 1 :=
      finrank_span_singleton_le_one K (W.mkQ e_L)
    omega
  obtain ⟨v, ⟨hv_pp, hv_W⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter_ne
  change v ∈ span K ({p_L, p'_L} : Set V) at hv_pp
  rw [Submodule.mem_span_pair] at hv_pp
  obtain ⟨c, d, hcd⟩ := hv_pp
  have hA₀_subF : w_L '' A₀ ⊆ F₀ := by
    rintro _ ⟨z, hz, rfl⟩; exact hwL_nonEF_sub z (hA₀_sub hz)
  have hA₀_img : w_L '' A₀ = w '' A₀ :=
    Set.image_congr fun z hz ↦ hwL_nonEF z (hA₀_sub hz)
  have hW_eq : W = span K (w '' A₀) := by dsimp [W]; rw [hA₀_img]
  have hSP_contra : S_P ≤ W → False := fun hSP_le ↦ by
    have hSX_le : span K (G '' Set.range Sum.inr) ≤ span K (w '' A₀) :=
      (span_mono (Set.image_mono Set.subset_union_left)).trans (hW_eq ▸ hSP_le)
    obtain ⟨k, hk⟩ := ch7_span_X_le_implies_part hn hnr hP0 hP1 hfin_P0 hfin_P1 hfin_Q
      hP0_not hP1_not hG_li hG_Q havoid0 havoid1 hy hA₀_sub hcard_le hSX_le
    rcases hcase with hnone | h0 | hi
    · exact hnone k hk
    · have hk0 : k = ⟨0, by omega⟩ := by
        by_contra hkne
        obtain ⟨g, hg⟩ := excludedMinorPart_nonempty (by omega : 2 ≤ r) k
        exact Set.disjoint_left.mp (excludedMinorPart_disjoint hkne) hg (h0 ▸ hk ▸ hg)
      subst hk0
      have hsub : Pidx ⊆ ch7ComplPair n r ⟨0, by omega⟩ := by
        rw [← span_image_le_iff_of_linearIndependent hG_li, ← hw_part ⟨0, by omega⟩, ← hk]
        exact hSP_le
      have h1_in : Sum.inl ⟨1, by omega⟩ ∈ ch7ComplPair n r ⟨0, by omega⟩ :=
        hsub (Or.inr ⟨⟨1, by omega⟩, ⟨le_rfl, show 1 ≤ i.1 by omega⟩, rfl⟩)
      exact (mem_ch7ComplPair_iff.mp h1_in).2 (congrArg Sum.inl (Fin.ext (by
        rw [ch7Next_val]; change 1 = (0 + 1) % n; rw [Nat.mod_eq_of_lt (by omega)])))
    · have hki : k = i := by
        by_contra hkne
        obtain ⟨g, hg⟩ := excludedMinorPart_nonempty (by omega : 2 ≤ r) k
        exact Set.disjoint_left.mp (excludedMinorPart_disjoint hkne) hg (hi ▸ hk ▸ hg)
      subst hki
      have hsub : Pidx ⊆ ch7ComplPair n r k := by
        rw [← span_image_le_iff_of_linearIndependent hG_li, ← hw_part k, ← hk]
        exact hSP_le
      have hi_in : Sum.inl k ∈ ch7ComplPair n r k :=
        hsub (Or.inr ⟨k, ⟨by omega, le_rfl⟩, rfl⟩)
      exact (mem_ch7ComplPair_iff.mp hi_in).1 rfl
  have hSQ_contra : S_Q ≤ W → False := fun hSQ_le ↦ by
    have hSX_le : span K (G '' Set.range Sum.inr) ≤ span K (w '' A₀) :=
      (span_mono (Set.image_mono Set.subset_union_left)).trans (hW_eq ▸ hSQ_le)
    obtain ⟨k, hk⟩ := ch7_span_X_le_implies_part hn hnr hP0 hP1 hfin_P0 hfin_P1 hfin_Q
      hP0_not hP1_not hG_li hG_Q havoid0 havoid1 hy hA₀_sub hcard_le hSX_le
    rcases hcase with hnone | h0 | hi
    · exact hnone k hk
    · have hk0 : k = ⟨0, by omega⟩ := by
        by_contra hkne
        obtain ⟨g, hg⟩ := excludedMinorPart_nonempty (by omega : 2 ≤ r) k
        exact Set.disjoint_left.mp (excludedMinorPart_disjoint hkne) hg (h0 ▸ hk ▸ hg)
      subst hk0
      have hsub : Qidx ⊆ ch7ComplPair n r ⟨0, by omega⟩ := by
        rw [← span_image_le_iff_of_linearIndependent hG_li, ← hw_part ⟨0, by omega⟩, ← hk]
        exact hSQ_le
      have h0_in : Sum.inl ⟨0, by omega⟩ ∈ ch7ComplPair n r ⟨0, by omega⟩ :=
        hsub (Or.inr ⟨⟨0, by omega⟩, Or.inr rfl, rfl⟩)
      exact (mem_ch7ComplPair_iff.mp h0_in).1 rfl
    · have hki : k = i := by
        by_contra hkne
        obtain ⟨g, hg⟩ := excludedMinorPart_nonempty (by omega : 2 ≤ r) k
        exact Set.disjoint_left.mp (excludedMinorPart_disjoint hkne) hg (hi ▸ hk ▸ hg)
      subst hki
      have hsub : Qidx ⊆ ch7ComplPair n r k := by
        rw [← span_image_le_iff_of_linearIndependent hG_li, ← hw_part k, ← hk]
        exact hSQ_le
      have hnext_mem : k.1 < (ch7Next k).1 ∨ (ch7Next k).1 = 0 := by
        rw [ch7Next_val]
        by_cases hin : k.1 + 1 < n
        · exact Or.inl (by rw [Nat.mod_eq_of_lt hin]; omega)
        · have : k.1 + 1 = n := by omega
          exact Or.inr (by rw [this, Nat.mod_self])
      have hn_in : Sum.inl (ch7Next k) ∈ ch7ComplPair n r k :=
        hsub (Or.inr ⟨ch7Next k, hnext_mem, rfl⟩)
      exact (mem_ch7ComplPair_iff.mp hn_in).2 rfl
  by_cases hd : d = 0
  · subst hd
    rw [zero_smul, add_zero] at hcd
    have hc : c ≠ 0 := fun hc0 ↦ hv_ne (by rw [← hcd, hc0, zero_smul])
    have hp_W : p_L ∈ W := by
      have h1 : p_L = c⁻¹ • v := by rw [← hcd, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h1]; exact W.smul_mem _ hv_W
    exact hSP_contra (hp_L.le_span_of_mem_span hA₀_subF hp_W)
  · have hp'_mem : p'_L ∈ span K (insert p_L (w_L '' A₀)) := by
      have h1 : d • p'_L = v - c • p_L := by rw [← hcd, add_sub_cancel_left]
      have hp'_eq : p'_L = d⁻¹ • (v - c • p_L) := by
        calc p'_L = d⁻¹ • (d • p'_L) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
          _ = d⁻¹ • (v - c • p_L) := congrArg _ h1
      rw [hp'_eq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (span_mono (Set.subset_insert p_L _) hv_W)
        (Submodule.smul_mem _ c (subset_span (Set.mem_insert p_L _))))
    have hsub_pF : insert p_L (w_L '' A₀) ⊆ insert p_L F₀ := by
      rintro _ (rfl | hv)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hA₀_subF hv)
    have hSQ_le := hp'_L.le_span_of_mem_span hsub_pF hp'_mem
    by_cases hSQ_W : S_Q ≤ W
    · exact hSQ_contra hSQ_W
    · obtain ⟨q₀, hq₀_SQ, hq₀_nW⟩ := IsConcreteLE.not_le_iff_exists.mp hSQ_W
      have hq₀_sup : q₀ ∈ W ⊔ K ∙ p_L := by
        rw [sup_comm, ← span_insert]; exact hSQ_le hq₀_SQ
      rw [Submodule.mem_sup] at hq₀_sup
      obtain ⟨u, huW, v', hv', huq⟩ := hq₀_sup
      rw [Submodule.mem_span_singleton] at hv'
      obtain ⟨α, rfl⟩ := hv'
      have hα : α ≠ 0 := fun h0 ↦ hq₀_nW (by
        rw [← huq, h0, zero_smul, add_zero]; exact huW)
      have hp_sup : p_L ∈ W ⊔ S_Q := by
        have h1 : α • p_L = q₀ - u := eq_sub_of_add_eq' huq
        have h2 : p_L = α⁻¹ • (q₀ - u) := by
          calc p_L = α⁻¹ • (α • p_L) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
            _ = α⁻¹ • (q₀ - u) := congrArg _ h1
        rw [h2]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem_sup_right hq₀_SQ) (mem_sup_left huW))
      have hWSQ_eq : W ⊔ S_Q = span K (w_L '' A₀ ∪ G '' Qidx) := by
        dsimp [W, S_Q]; rw [Submodule.span_union]
      have hsub_F0 : w_L '' A₀ ∪ G '' Qidx ⊆ F₀ := by
        rintro _ (hv | ⟨u, _, rfl⟩)
        · exact hA₀_subF hv
        · exact Or.inl (Or.inr ⟨u, rfl⟩)
      have hSP_le : S_P ≤ W ⊔ S_Q :=
        hWSQ_eq ▸ hp_L.le_span_of_mem_span hsub_F0 (hWSQ_eq ▸ hp_sup)
      have htop_le : (⊤ : Submodule K V) ≤ W ⊔ S_Q :=
        hPQ_top ▸ sup_le hSP_le le_sup_right
      let g_q : ↥S_Q →ₗ[K] (V ⧸ W) := W.mkQ.comp S_Q.subtype
      have hker_iso : ↥(LinearMap.ker g_q) ≃ₗ[K] ↥(W ⊓ S_Q) :=
        { toFun := fun x ↦ ⟨x.1.1, (Submodule.Quotient.mk_eq_zero W).mp x.2, x.1.2⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, (Submodule.Quotient.mk_eq_zero W).mpr y.2.1⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      have hrange_le : LinearMap.range g_q ≤ span K ({W.mkQ p_L} : Set (V ⧸ W)) := by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        have hx_mem : x ∈ W ⊔ K ∙ p_L := by rw [sup_comm, ← span_insert]; exact hSQ_le hx
        rw [Submodule.mem_sup] at hx_mem
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hx_mem
        rw [Submodule.mem_span_singleton] at hu₂
        obtain ⟨c, rfl⟩ := hu₂
        change W.mkQ (u₁ + c • p_L) ∈ _
        have hu₁_zero : W.mkQ u₁ = 0 := (Submodule.mkQ_apply W u₁).trans
          ((Submodule.Quotient.mk_eq_zero W).mpr hu₁)
        rw [map_add, map_smul, hu₁_zero, zero_add]
        exact Submodule.smul_mem _ c (subset_span rfl)
      have hrk_sum := LinearMap.finrank_range_add_finrank_ker g_q
      have hfr_ker : Module.finrank K ↥(LinearMap.ker g_q) = Module.finrank K ↥(W ⊓ S_Q) :=
        hker_iso.finrank_eq
      have hfr_range : Module.finrank K ↥(LinearMap.range g_q) ≤ 1 :=
        (Submodule.finrank_mono hrange_le).trans (finrank_span_singleton_le_one K (W.mkQ p_L))
      have hsup_sum := Submodule.finrank_sup_add_finrank_inf_eq W S_Q
      have hW_fin : Module.finrank K ↥W ≤ r - 1 :=
        (finrank_span_le_card_subset K w_L (Set.toFinite A₀)).trans hcard_le
      have htop_fr : r + 1 ≤ Module.finrank K ↥(W ⊔ S_Q) := by
        have h1 := Submodule.finrank_mono htop_le
        rwa [finrank_top, hfinV] at h1
      have hSQ_le_inf : Module.finrank K ↥S_Q ≤ 1 + Module.finrank K ↥(W ⊓ S_Q) := by
        rw [← hrk_sum, hfr_ker]; exact Nat.add_le_add_right hfr_range _
      have hsup_eq_sum : Module.finrank K ↥(W ⊔ S_Q) + Module.finrank K ↥(W ⊓ S_Q) ≤
          Module.finrank K ↥W + (1 + Module.finrank K ↥(W ⊓ S_Q)) :=
        hsup_sum.le.trans (Nat.add_le_add_left hSQ_le_inf _)
      have hWSQ_le : Module.finrank K ↥(W ⊔ S_Q) ≤ Module.finrank K ↥W + 1 :=
        Nat.le_of_add_le_add_right (hsup_eq_sum.trans_eq (by ac_rfl))
      omega

private lemma ch7_doubleRelax_hwL_props {K : Type*} {n r : ℕ}
    (hn : 5 ≤ n) (hnr : n ≤ r)
    (wM : Fin (r - 1) ⊕ Fin (r - 1) → (Fin (r + 1) → K))
    (G : Fin n ⊕ Fin (r - n + 1) → (Fin (r + 1) → K))
    (y : Fin ((n - 2) * (r - 1)) → (Fin (r + 1) → K))
    (e_vec f_vec e_L f_L : Fin (r + 1) → K) :
    let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
    let w_L := ch7VecFromSeq hn (by omega) wM y e_L f_L
    let F₀ : Set (Fin (r + 1) → K) := Set.range wM ∪ Set.range G ∪ Set.range y
    (∀ x ∈ excludedMinorNonEF n r, w_L x = w x) ∧
      (∀ x ∈ excludedMinorNonEF n r, w_L x ∈ F₀) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases nonEF_mem_decompose hn (by omega) hx with ⟨u, rfl⟩ | ⟨q, rfl⟩
    · exact (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_L f_L u).trans
        (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec u).symm
    · exact (ch7VecFromSeq_mid hn (by omega) wM y e_L f_L q).trans
        (ch7VecFromSeq_mid hn (by omega) wM y e_vec f_vec q).symm
  · rcases nonEF_mem_decompose hn (by omega) hx with ⟨u, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl (Or.inl ⟨u, (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_L f_L u).symm⟩)
    · exact Or.inr ⟨ch7LexEquiv n r (by omega) q,
        (ch7VecFromSeq_mid hn (by omega) wM y e_L f_L q).symm⟩

private lemma ch7_doubleRelax_union_ef_iff {K : Type*} [Field K] {n r : ℕ}
    (hn : 5 ≤ n) (hnr : n ≤ r)
    {M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))}
    (hH0_ind : M₁.Indep (Set.range Sum.inl)) (hH1_ind : M₁.Indep (Set.range Sum.inr))
    {P₀ P₁ : Submodule K (Fin (r + 1) → K)}
    {wM : Fin (r - 1) ⊕ Fin (r - 1) → (Fin (r + 1) → K)}
    (hMwM : M₁ = Matroid.vectorMatroid K wM Set.univ)
    (hP0 : P₀ = span K (wM '' Set.range Sum.inl))
    (hP1 : P₁ = span K (wM '' Set.range Sum.inr))
    (hfin_P0 : Module.finrank K ↥P₀ = r - 1) (hfin_P1 : Module.finrank K ↥P₁ = r - 1)
    (hfin_Q : Module.finrank K ↥(P₀ ⊓ P₁) = r - 2)
    (hP0_not : ∀ j, wM (Sum.inr j) ∉ P₀) (hP1_not : ∀ j, wM (Sum.inl j) ∉ P₁)
    {G : Fin n ⊕ Fin (r - n + 1) → (Fin (r + 1) → K)} (hG_li : LinearIndependent K G)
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
      (insert e_vec (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)))) f_vec)
    {i : Fin n} (hi0 : i.1 ≠ 0)
    {p_L p'_L e_L f_L : Fin (r + 1) → K}
    (hp_L : IsFreeIn (span K (G '' (Set.range Sum.inr ∪
      Sum.inl '' {k : Fin n | 1 ≤ k.1 ∧ k.1 ≤ i.1})))
      (Set.range wM ∪ Set.range G ∪ Set.range y) p_L)
    (hp'_L : IsFreeIn (span K (G '' (Set.range Sum.inr ∪
      Sum.inl '' {k : Fin n | i.1 < k.1 ∨ k.1 = 0})))
      (insert p_L (Set.range wM ∪ Set.range G ∪ Set.range y)) p'_L)
    (he_L : IsFreeIn (span K {p_L, p'_L})
      (insert p'_L (insert p_L (Set.range wM ∪ Set.range G ∪ Set.range y))) e_L)
    (hf_L : IsFreeIn (span K {p_L, p'_L})
      (insert e_L (insert p'_L (insert p_L (Set.range wM ∪ Set.range G ∪ Set.range y)))) f_L)
    (hPQ_top : span K (G '' (Set.range Sum.inr ∪
      Sum.inl '' {k : Fin n | 1 ≤ k.1 ∧ k.1 ≤ i.1})) ⊔
      span K (G '' (Set.range Sum.inr ∪
        Sum.inl '' {k : Fin n | i.1 < k.1 ∨ k.1 = 0})) = ⊤)
    (he_not_p : e_L ∉ span K {p_L})
    (hfin_pp' : Module.finrank K ↥(span K ({p_L, p'_L} : Set (Fin (r + 1) → K))) = 2)
    (hli_ins : ∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ excludedMinorNonEF n r →
      (LinearIndepOn K (ch7VecFromSeq hn (by omega) wM y e_L f_L)
          (insert (excludedMinorE n r) A₀) ↔
        LinearIndepOn K (ch7VecFromSeq hn (by omega) wM y e_L f_L) A₀ ∧ A₀.ncard ≤ r) ∧
      (LinearIndepOn K (ch7VecFromSeq hn (by omega) wM y e_L f_L)
          (insert (excludedMinorF n r) A₀) ↔
        LinearIndepOn K (ch7VecFromSeq hn (by omega) wM y e_L f_L) A₀ ∧ A₀.ncard ≤ r))
    {A₀ : Set (ExcludedMinorElem n r)} (hA₀_sub : A₀ ⊆ excludedMinorNonEF n r) :
    let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
    let w_L := ch7VecFromSeq hn (by omega) wM y e_L f_L
    LinearIndepOn K w_L (A₀ ∪ {excludedMinorE n r, excludedMinorF n r}) ↔
      (LinearIndepOn K w (A₀ ∪ {excludedMinorE n r, excludedMinorF n r}) ∨
        A₀ = excludedMinorPart n r ⟨0, by omega⟩) ∨
      A₀ = excludedMinorPart n r i := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let V := Fin (r + 1) → K
  have hfinV : Module.finrank K V = r + 1 := Module.finrank_fin_fun K
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let w_L := ch7VecFromSeq hn (by omega) wM y e_L f_L
  let e := excludedMinorE n r
  let f := excludedMinorF n r
  obtain ⟨hwL_nonEF, hwL_nonEF_sub⟩ :=
    ch7_doubleRelax_hwL_props hn hnr wM G y e_vec f_vec e_L f_L
  have hw_eq_wL : LinearIndepOn K w A₀ ↔ LinearIndepOn K w_L A₀ :=
    linearIndepOn_congr fun z hz ↦ (hwL_nonEF z (hA₀_sub hz)).symm
  have hpart_L := ch7_part_linearIndependent_and_span hn hnr hH0_ind hH1_ind hMwM hG_li
    (hP0 ▸ hG_P0) (hP1 ▸ hG_P1) (e_vec := e_L) (f_vec := f_L) hy
  have hN_ef := ch7_indep_nonEF_union_ef_iff hn hnr hfinV hH0_ind hH1_ind hMwM hP0 hP1
    hfin_P0 hfin_P1 hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1
    hy hp hp' he_vec hf_vec hA₀_sub
  change LinearIndepOn K w (A₀ ∪ {e, f}) ↔
    LinearIndepOn K w A₀ ∧ A₀.ncard ≤ r - 1 ∧ ∀ k : Fin n, A₀ ≠ excludedMinorPart n r k at hN_ef
  change LinearIndepOn K w_L (A₀ ∪ {e, f}) ↔
    (LinearIndepOn K w (A₀ ∪ {e, f}) ∨ A₀ = excludedMinorPart n r ⟨0, by omega⟩) ∨
      A₀ = excludedMinorPart n r i
  rw [hN_ef, hw_eq_wL]
  have he_not : e ∉ A₀ := fun h ↦ excludedMinorE_notMem_nonEF n r (hA₀_sub h)
  have hf_not : f ∉ A₀ := fun h ↦ excludedMinorF_notMem_nonEF n r (hA₀_sub h)
  have hef_ne : f ≠ e := (excludedMinorE_ne_F n r).symm
  have hf_not_ins : f ∉ insert e A₀ := by simp [hf_not, hef_ne]
  have hset_eq : A₀ ∪ {e, f} = insert f (insert e A₀) := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (Or.inr ∘ Or.inr) (·.elim (Or.inr ∘ Or.inl) Or.inl),
      fun h ↦ h.elim (Or.inr ∘ Or.inr) (·.elim (Or.inr ∘ Or.inl) Or.inl)⟩
  have he_val : w_L e = e_L := ch7VecFromSeq_e hn (by omega) wM y e_L f_L
  have hf_val : w_L f = f_L := ch7VecFromSeq_f hn (by omega) wM y e_L f_L
  rw [hset_eq, linearIndepOn_insert hf_not_ins, hf_val]
  constructor
  · rintro ⟨hli_eA, hf_not_span⟩
    have hli_A := ((hli_ins A₀ hA₀_sub).1).mp hli_eA
    have hcard_le : A₀.ncard ≤ r - 1 := by
      let _ : Fintype ↑(insert f (insert e A₀)) := (Set.toFinite _).fintype
      have hli_ef : LinearIndepOn K w_L (insert f (insert e A₀)) :=
        (linearIndepOn_insert hf_not_ins).mpr ⟨hli_eA, hf_val ▸ hf_not_span⟩
      have heq : w_L '' insert f (insert e A₀) =
          Set.range fun z : ↑(insert f (insert e A₀)) ↦ w_L z.1 :=
        Set.image_eq_range w_L _
      have hfr1 : (insert f (insert e A₀)).ncard =
          Module.finrank K ↥(span K (w_L '' insert f (insert e A₀))) := by
        rw [heq, finrank_span_eq_card hli_ef, ← Nat.card_coe_set_eq _,
          Nat.card_eq_fintype_card]
      have hfr2 := Submodule.finrank_le (span K (w_L '' insert f (insert e A₀)))
      rw [hfinV] at hfr2
      rw [Set.ncard_insert_of_notMem hf_not_ins (Set.toFinite _),
        Set.ncard_insert_of_notMem he_not (Set.toFinite A₀)] at hfr1
      omega
    by_cases h0 : A₀ = excludedMinorPart n r ⟨0, by omega⟩
    · exact Or.inl (Or.inr h0)
    · by_cases hi : A₀ = excludedMinorPart n r i
      · exact Or.inr hi
      · refine Or.inl (Or.inl ⟨hli_A.1, hcard_le, fun k hk ↦ ?_⟩)
        have hk0 : k ≠ ⟨0, by omega⟩ := fun h ↦ h0 (hk.trans (by rw [h]))
        have hk0_val : k.1 ≠ 0 := fun hv ↦ hk0 (Fin.ext hv)
        have hki : k ≠ i := fun h ↦ hi (hk.trans (by rw [h]))
        exfalso
        apply hf_not_span
        rw [Set.image_insert_eq, he_val, hk]
        have hHk_span : span K (w_L '' excludedMinorPart n r k) =
            span K (G '' ch7ComplPair n r k) := (hpart_L k).2
        have hp_or_p' : p_L ∈ span K (w_L '' excludedMinorPart n r k) ∨
            p'_L ∈ span K (w_L '' excludedMinorPart n r k) := by
          by_cases hlt : k.1 < i.1
          · refine Or.inr (hHk_span ▸ (span_mono (Set.image_mono ?_)) hp'_L.mem)
            rintro _ (⟨b, rfl⟩ | ⟨m, hm, rfl⟩)
            · exact mem_ch7ComplPair_iff.mpr ⟨by simp, by simp⟩
            · refine mem_ch7ComplPair_iff.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · have hmk : m = k := by cases h; rfl
                have hval : m.1 = k.1 := congrArg Fin.val hmk
                rcases hm with hik | hm0 <;> omega
              · have hmk : m = ch7Next k := by cases h; rfl
                have hval : m.1 = (ch7Next k).1 := congrArg Fin.val hmk
                rw [ch7Next_val] at hval
                have hk1 : k.1 + 1 < n := by omega
                rw [Nat.mod_eq_of_lt hk1] at hval
                rcases hm with hik | hm0 <;> omega
          · refine Or.inl (hHk_span ▸ (span_mono (Set.image_mono ?_)) hp_L.mem)
            have hgt : i.1 < k.1 := lt_of_le_of_ne (not_lt.mp hlt)
              (fun h ↦ hki (Fin.ext h.symm))
            rintro _ (⟨b, rfl⟩ | ⟨m, hm, rfl⟩)
            · exact mem_ch7ComplPair_iff.mpr ⟨by simp, by simp⟩
            · refine mem_ch7ComplPair_iff.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · have hmk : m = k := by cases h; rfl
                have hval : m.1 = k.1 := congrArg Fin.val hmk
                have hm1 : 1 ≤ m.1 := hm.1
                have hm2 : m.1 ≤ i.1 := hm.2
                omega
              · have hmk : m = ch7Next k := by cases h; rfl
                have hval : m.1 = (ch7Next k).1 := congrArg Fin.val hmk
                rw [ch7Next_val] at hval
                have hm1 : 1 ≤ m.1 := hm.1
                have hm2 : m.1 ≤ i.1 := hm.2
                by_cases hkn : k.1 + 1 < n
                · rw [Nat.mod_eq_of_lt hkn] at hval; omega
                · have : k.1 + 1 = n := by omega
                  rw [this, Nat.mod_self] at hval; omega
        rcases hp_or_p' with hp_in | hp'_in
        · have hp'_in_ins : p'_L ∈ span K (insert e_L (w_L '' excludedMinorPart n r k)) := by
            have he_pp' : e_L ∈ span K ({p_L, p'_L} : Set V) := he_L.mem
            rw [Submodule.mem_span_pair] at he_pp'
            obtain ⟨c, d, hcd⟩ := he_pp'
            have hd : d ≠ 0 := by
              rintro rfl; apply he_not_p
              rw [← hcd, zero_smul, add_zero]
              exact Submodule.smul_mem _ c (subset_span rfl)
            have hp'_eq : p'_L = d⁻¹ • (e_L - c • p_L) := by
              have h1 : d • p'_L = e_L - c • p_L := by rw [← hcd, add_sub_cancel_left]
              calc p'_L = d⁻¹ • (d • p'_L) := by
                    rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
                _ = d⁻¹ • (e_L - c • p_L) := congrArg _ h1
            rw [hp'_eq]
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (subset_span (Or.inl rfl))
              (Submodule.smul_mem _ _ (span_mono (Set.subset_insert _ _) hp_in)))
          exact (span_le.mpr (Set.insert_subset (span_mono (Set.subset_insert _ _) hp_in)
            (Set.singleton_subset_iff.mpr hp'_in_ins))) hf_L.mem
        · have hp_in_ins : p_L ∈ span K (insert e_L (w_L '' excludedMinorPart n r k)) := by
            have he_pp' : e_L ∈ span K ({p_L, p'_L} : Set V) := he_L.mem
            rw [Submodule.mem_span_pair] at he_pp'
            obtain ⟨c, d, hcd⟩ := he_pp'
            have hc : c ≠ 0 := by
              rintro rfl
              have hle := he_L.le_span_of_mem_span (A := {p'_L})
                (Set.singleton_subset_iff.mpr (Or.inl rfl))
                (by rw [← hcd, zero_smul, zero_add]; exact Submodule.smul_mem _ d (subset_span rfl))
              have hfr := Submodule.finrank_mono hle
              have h1 := finrank_span_singleton_le_one K p'_L
              rw [hfin_pp'] at hfr; omega
            have hp_eq : p_L = c⁻¹ • (e_L - d • p'_L) := by
              have h1 : c • p_L = e_L - d • p'_L := eq_sub_of_add_eq hcd
              calc p_L = c⁻¹ • (c • p_L) := by
                    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
                _ = c⁻¹ • (e_L - d • p'_L) := congrArg _ h1
            rw [hp_eq]
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (subset_span (Or.inl rfl))
              (Submodule.smul_mem _ _ (span_mono (Set.subset_insert _ _) hp'_in)))
          exact (span_le.mpr (Set.insert_subset hp_in_ins
            (Set.singleton_subset_iff.mpr (span_mono (Set.subset_insert _ _) hp'_in))))
            hf_L.mem
  · intro hright
    have hbasics : LinearIndepOn K w_L A₀ ∧ A₀.ncard ≤ r - 1 ∧
        ((∀ k : Fin n, A₀ ≠ excludedMinorPart n r k) ∨
          A₀ = excludedMinorPart n r ⟨0, by omega⟩ ∨ A₀ = excludedMinorPart n r i) := by
      rcases hright with (⟨h1, h2, h3⟩ | h0) | hi
      · exact ⟨h1, h2, Or.inl h3⟩
      · refine ⟨?_, by rw [h0, excludedMinorPart_ncard], Or.inr (Or.inl h0)⟩
        rw [h0]
        let g0 : ↑(excludedMinorPart n r ⟨0, by omega⟩) → Fin (r - 1) :=
          fun z ↦ (mem_excludedMinorPart_iff.mp z.2).choose
        have hg0_inj : Injective g0 := fun a b h ↦ Subtype.ext <| by
          have ha := (mem_excludedMinorPart_iff.mp a.2).choose_spec
          have hb := (mem_excludedMinorPart_iff.mp b.2).choose_spec
          calc a.1 = Sum.inl (⟨0, by omega⟩, g0 a) := ha
            _ = Sum.inl (⟨0, by omega⟩, g0 b) := by rw [h]
            _ = b.1 := hb.symm
        have hcomp0 : (fun z : ↑(excludedMinorPart n r ⟨0, by omega⟩) ↦ w_L z.1) =
            (fun j : Fin (r - 1) ↦ w_L (Sum.inl (⟨0, by omega⟩, j))) ∘ g0 := funext fun z ↦
          congrArg w_L (mem_excludedMinorPart_iff.mp z.2).choose_spec
        change LinearIndependent K (fun z : ↑(excludedMinorPart n r ⟨0, by omega⟩) ↦ w_L z.1)
        rw [hcomp0]
        exact (hpart_L ⟨0, by omega⟩).1.comp g0 hg0_inj
      · refine ⟨?_, by rw [hi, excludedMinorPart_ncard], Or.inr (Or.inr hi)⟩
        rw [hi]
        let gi : ↑(excludedMinorPart n r i) → Fin (r - 1) :=
          fun z ↦ (mem_excludedMinorPart_iff.mp z.2).choose
        have hgi_inj : Injective gi := fun a b h ↦ Subtype.ext <| by
          have ha := (mem_excludedMinorPart_iff.mp a.2).choose_spec
          have hb := (mem_excludedMinorPart_iff.mp b.2).choose_spec
          calc a.1 = Sum.inl (i, gi a) := ha
            _ = Sum.inl (i, gi b) := by rw [h]
            _ = b.1 := hb.symm
        have hcompi : (fun z : ↑(excludedMinorPart n r i) ↦ w_L z.1) =
            (fun j : Fin (r - 1) ↦ w_L (Sum.inl (i, j))) ∘ gi := funext fun z ↦
          congrArg w_L (mem_excludedMinorPart_iff.mp z.2).choose_spec
        change LinearIndependent K (fun z : ↑(excludedMinorPart n r i) ↦ w_L z.1)
        rw [hcompi]
        exact (hpart_L i).1.comp gi hgi_inj
    rcases hbasics with ⟨hli_A, hcard_le, hcase⟩
    refine ⟨((hli_ins A₀ hA₀_sub).1).mpr ⟨hli_A, by omega⟩, ?_⟩
    rw [Set.image_insert_eq, he_val]
    exact ch7_doubleRelax_notMem_span_insert_e hn hnr hP0 hP1 hfin_P0 hfin_P1 hfin_Q
      hP0_not hP1_not hG_li hG_Q havoid0 havoid1 hy hi0 hp_L hp'_L hf_L hPQ_top hfin_pp'
      (fun k ↦ (hpart_L k).2) hwL_nonEF hwL_nonEF_sub hA₀_sub hcard_le hcase

/-- Lemma 7.7 (`final2.tex:2019-2050`): for every `i : Fin n` with `i.1 ≠ 0`,
`H_i ∪ {e, f}` is a circuit–hyperplane of `N' = N.relax (H_0 ∪ {e, f})`, and relaxing
`H_i ∪ {e, f}` in `N'` yields a `K`-representable matroid. -/
theorem ch7_two_ch_representable {K : Type*} [Field K] [Infinite K] {n r : ℕ}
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
      (insert e_vec (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)))) f_vec)
    {i : Fin n} (hi0 : i.1 ≠ 0) :
    let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
    let N := Matroid.vectorMatroid K w Set.univ
    let H₀ef := excludedMinorPart n r ⟨0, by omega⟩ ∪ {excludedMinorE n r, excludedMinorF n r}
    let N' := N.relax H₀ef
    let Hᵢef := excludedMinorPart n r i ∪ {excludedMinorE n r, excludedMinorF n r}
    N'.IsCircuitHyperplane Hᵢef ∧ (N'.relax Hᵢef).IsRepresentableOver K := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let V := Fin (r + 1) → K
  have hfinV : Module.finrank K V = r + 1 := Module.finrank_fin_fun K
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let N := Matroid.vectorMatroid K w Set.univ
  let e := excludedMinorE n r
  let f := excludedMinorF n r
  let H₀ef := excludedMinorPart n r ⟨0, by omega⟩ ∪ {e, f}
  let N' := N.relax H₀ef
  let Hᵢef := excludedMinorPart n r i ∪ {e, f}
  let F₀ : Set V := Set.range wM ∪ Set.range G ∪ Set.range y
  have hF0_fin : F₀.Finite :=
    ((Set.finite_range wM).union (Set.finite_range G)).union (Set.finite_range y)
  obtain ⟨hN_rep, hN_fin, hN_rank, hCH, _, _, _, _, _⟩ :=
    ch7_base_properties hn hnr hH0_ind hH1_ind hMwM hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1
      hsup_eq hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1 hy hp hp' he_vec
      hf_vec
  have hH₀_CH : N.IsCircuitHyperplane H₀ef := hCH ⟨0, by omega⟩
  have hHᵢ_CH : N.IsCircuitHyperplane Hᵢef := hCH i
  have hi_ne_0 : i ≠ ⟨0, by omega⟩ := ne_of_apply_ne Fin.val hi0
  have hH_ne : Hᵢef ≠ H₀ef := fun h ↦ by
    obtain ⟨g, hg⟩ := excludedMinorPart_nonempty (by omega : 2 ≤ r) i
    have hg0 : g ∈ H₀ef := h ▸ Or.inl hg
    rcases hg0 with h1 | rfl | rfl
    · exact Set.disjoint_left.mp (excludedMinorPart_disjoint hi_ne_0) hg h1
    · exact excludedMinorE_notMem_part n r i hg
    · exact excludedMinorF_notMem_part n r i hg
  have hN'_CH : N'.IsCircuitHyperplane Hᵢef :=
    ch7_relax_hi_isCircuitHyperplane rfl hN_rank hH₀_CH hHᵢ_CH hH_ne
  refine ⟨hN'_CH, ?_⟩
  let Pidx : Set (Fin n ⊕ Fin (r - n + 1)) :=
    Set.range Sum.inr ∪ Sum.inl '' {k : Fin n | 1 ≤ k.1 ∧ k.1 ≤ i.1}
  let Qidx : Set (Fin n ⊕ Fin (r - n + 1)) :=
    Set.range Sum.inr ∪ Sum.inl '' {k : Fin n | i.1 < k.1 ∨ k.1 = 0}
  obtain ⟨p_L, hp_L⟩ := exists_isFreeIn (span K (G '' Pidx)) hF0_fin
  obtain ⟨p'_L, hp'_L⟩ := exists_isFreeIn (span K (G '' Qidx)) (hF0_fin.insert p_L)
  obtain ⟨e_L, he_L⟩ := exists_isFreeIn (span K {p_L, p'_L}) ((hF0_fin.insert p_L).insert p'_L)
  obtain ⟨f_L, hf_L⟩ := exists_isFreeIn (span K {p_L, p'_L})
    (((hF0_fin.insert p_L).insert p'_L).insert e_L)
  let w_L := ch7VecFromSeq hn (by omega) wM y e_L f_L
  let L := Matroid.vectorMatroid K w_L Set.univ
  obtain ⟨hwL_nonEF, hwL_nonEF_sub⟩ :=
    ch7_doubleRelax_hwL_props hn hnr wM G y e_vec f_vec e_L f_L
  obtain ⟨hPQ_top, _, he_not_p, hfin_pp', hli_ins⟩ :=
    ch7_doubleRelax_notMem_span hn hnr hG_li hG_span hp_L hp'_L he_L hf_L
      (ch7VecFromSeq_e hn (by omega) wM y e_L f_L)
      (ch7VecFromSeq_f hn (by omega) wM y e_L f_L) hwL_nonEF_sub
  have hL_eq : L = N'.relax Hᵢef := by
    refine Matroid.ext_indep (by rw [Matroid.relax_ground, Matroid.relax_ground]; rfl) fun I _ ↦ ?_
    rw [hN'_CH.relax_indep_iff, hH₀_CH.relax_indep_iff]
    let A₀ := I \ {e, f}
    have hA₀_sub : A₀ ⊆ excludedMinorNonEF n r := fun z ⟨_, hz⟩ ↦ by
      have hu : z ∈ excludedMinorNonEF n r ∪ {e, f} := by
        rw [excludedMinorNonEF_union_ef]; trivial
      exact hu.resolve_right hz
    have hw_eq_wL : LinearIndepOn K w A₀ ↔ LinearIndepOn K w_L A₀ :=
      linearIndepOn_congr fun z hz ↦ (hwL_nonEF z (hA₀_sub hz)).symm
    by_cases heI : e ∈ I <;> by_cases hfI : f ∈ I
    · have hI_eq : I = A₀ ∪ {e, f} := by
        ext z
        constructor
        · intro hz
          by_cases hze : z = e
          · exact Or.inr (Or.inl hze)
          · by_cases hzf : z = f
            · exact Or.inr (Or.inr hzf)
            · exact Or.inl ⟨hz, fun h ↦ h.elim hze hzf⟩
        · intro h
          rcases h with hz | hze | hzf
          · exact hz.1
          · exact hze ▸ heI
          · exact hzf ▸ hfI
      have hEq_part : ∀ k : Fin n, I = excludedMinorPart n r k ∪ {e, f} ↔
          A₀ = excludedMinorPart n r k := fun k ↦ by
        constructor
        · intro h
          ext z
          constructor
          · rintro ⟨hzI, hznef⟩
            have hz1 : z ∈ excludedMinorPart n r k ∪ {e, f} := h ▸ hzI
            exact hz1.resolve_right hznef
          · intro hzk
            have hznef : z ∉ ({e, f} : Set (ExcludedMinorElem n r)) := by
              rintro (rfl | rfl)
              · exact excludedMinorE_notMem_part n r k hzk
              · exact excludedMinorF_notMem_part n r k hzk
            exact ⟨h.symm ▸ Or.inl hzk, hznef⟩
        · intro h; rw [hI_eq, h]
      have hL_ind : L.Indep I ↔ LinearIndepOn K w_L (A₀ ∪ {e, f}) := by
        rw [hI_eq]
        exact (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w_L)
          (E := Set.univ) (I := A₀ ∪ {e, f})).trans (and_iff_right (Set.subset_univ _))
      have hN_ind : N.Indep I ↔ LinearIndepOn K w (A₀ ∪ {e, f}) := by
        rw [hI_eq]
        exact (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w)
          (E := Set.univ) (I := A₀ ∪ {e, f})).trans (and_iff_right (Set.subset_univ _))
      rw [hL_ind, hN_ind, hEq_part ⟨0, by omega⟩, hEq_part i]
      exact ch7_doubleRelax_union_ef_iff hn hnr hH0_ind hH1_ind hMwM hP0 hP1 hfin_P0 hfin_P1
        hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1 hy hp hp' he_vec
        hf_vec hi0 hp_L hp'_L he_L hf_L hPQ_top he_not_p hfin_pp' hli_ins hA₀_sub
    · have hI_eq : I = insert e A₀ := by
        ext z
        refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (· ▸ heI) (·.1)⟩
        by_cases hze : z = e
        · exact Or.inl hze
        · exact Or.inr ⟨hz, fun h ↦ h.elim hze fun hzf ↦ hfI (hzf ▸ hz)⟩
      have hne_0 : I ≠ H₀ef := fun h ↦ hfI (h ▸ Or.inr (Or.inr rfl))
      have hne_i : I ≠ Hᵢef := fun h ↦ hfI (h ▸ Or.inr (Or.inr rfl))
      have hL_ind : L.Indep I ↔ LinearIndepOn K w_L (insert e A₀) := by
        rw [hI_eq]
        exact (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w_L)
          (E := Set.univ) (I := insert e A₀)).trans (and_iff_right (Set.subset_univ _))
      have hN_ind : N.Indep I ↔ LinearIndepOn K w (insert e A₀) := by
        rw [hI_eq]
        exact (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w)
          (E := Set.univ) (I := insert e A₀)).trans (and_iff_right (Set.subset_univ _))
      have he_ins := ((ch7_e_f_notMem_span_nonEF hn hnr hfinV hG_li hp hp' he_vec
        hf_vec).2.2.2.2.2.2.2.2 A₀ hA₀_sub).1
      change LinearIndepOn K w (insert e A₀) ↔ LinearIndepOn K w A₀ ∧ A₀.ncard ≤ r at he_ins
      rw [or_iff_left hne_i, or_iff_left hne_0, hL_ind, hN_ind, ((hli_ins A₀ hA₀_sub).1),
        he_ins, hw_eq_wL]
    · have hI_eq : I = insert f A₀ := by
        ext z
        refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (· ▸ hfI) (·.1)⟩
        by_cases hzf : z = f
        · exact Or.inl hzf
        · exact Or.inr ⟨hz, fun h ↦ h.elim (fun hze ↦ heI (hze ▸ hz)) hzf⟩
      have hne_0 : I ≠ H₀ef := fun h ↦ heI (h ▸ Or.inr (Or.inl rfl))
      have hne_i : I ≠ Hᵢef := fun h ↦ heI (h ▸ Or.inr (Or.inl rfl))
      have hL_ind : L.Indep I ↔ LinearIndepOn K w_L (insert f A₀) := by
        rw [hI_eq]
        exact (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w_L)
          (E := Set.univ) (I := insert f A₀)).trans (and_iff_right (Set.subset_univ _))
      have hN_ind : N.Indep I ↔ LinearIndepOn K w (insert f A₀) := by
        rw [hI_eq]
        exact (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w)
          (E := Set.univ) (I := insert f A₀)).trans (and_iff_right (Set.subset_univ _))
      have hf_ins := ((ch7_e_f_notMem_span_nonEF hn hnr hfinV hG_li hp hp' he_vec
        hf_vec).2.2.2.2.2.2.2.2 A₀ hA₀_sub).2
      change LinearIndepOn K w (insert f A₀) ↔ LinearIndepOn K w A₀ ∧ A₀.ncard ≤ r at hf_ins
      rw [or_iff_left hne_i, or_iff_left hne_0, hL_ind, hN_ind, ((hli_ins A₀ hA₀_sub).2),
        hf_ins, hw_eq_wL]
    · have hI_eq : I = A₀ := by
        ext z
        exact ⟨fun hz ↦ ⟨hz, fun h ↦ h.elim (fun hze ↦ heI (hze ▸ hz))
          (fun hzf ↦ hfI (hzf ▸ hz))⟩, (·.1)⟩
      have hne_0 : I ≠ H₀ef := fun h ↦ heI (h ▸ Or.inr (Or.inl rfl))
      have hne_i : I ≠ Hᵢef := fun h ↦ heI (h ▸ Or.inr (Or.inl rfl))
      have hL_ind : L.Indep I ↔ LinearIndepOn K w_L A₀ := by
        rw [hI_eq]
        exact (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w_L)
          (E := Set.univ) (I := A₀)).trans (and_iff_right (Set.subset_univ _))
      have hN_ind : N.Indep I ↔ LinearIndepOn K w A₀ := by
        rw [hI_eq]
        exact (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w)
          (E := Set.univ) (I := A₀)).trans (and_iff_right (Set.subset_univ _))
      rw [or_iff_left hne_i, or_iff_left hne_0, hL_ind, hN_ind, hw_eq_wL]
  rw [← hL_eq]
  exact Matroid.vectorMatroid_isRepresentableOver K w_L Set.univ

end TwoCircuitHyperplanes

end Papers.arxiv_1401_0500
