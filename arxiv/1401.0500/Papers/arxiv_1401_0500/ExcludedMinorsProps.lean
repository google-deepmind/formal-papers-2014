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

public import Papers.arxiv_1401_0500.ExcludedMinorsBase

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Chapter 7 Base Properties and Vector Existence

This module establishes the core structural properties (`ch7_base_properties`) and vector
existence (`exists_ch7Vectors`) for the Chapter 7 excluded-minor construction `N` and its
relaxation `N' = N.relax (H_0 ∪ {e, f})` from Amanda Cameron's *"Kinser inequalities and related
matroids"* (`final2.tex:1949-2017`) inside `namespace Papers.«arxiv-1401.0500»`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function Submodule
open scoped Matroid

/-! ### Base Construction `N`, Circuit–Hyperplanes, and `N' ∉ \mathcal{K}_{n+1}` -/

section BaseProps

/-- Main properties of the base Chapter 7 construction `N` and `N' = N.relax (H_0 ∪ {e, f})`:
`K`-representability and rank `r + 1` of `N` (`final2.tex:1959`), circuit–hyperplanicity of every
`H_i ∪ {e, f}` (`final2.tex:1965`), clonality of `e, f`, failure of `\mathcal{K}_{n+1}` for `N'`
(`final2.tex:1978-2017`), and minor containment of `M₁`. -/
theorem ch7_base_properties {K : Type*} [Field K] {n r : ℕ} (hn : 5 ≤ n) (hnr : n ≤ r)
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
    (hy : ∀ p : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨p.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) p})
        (y (ch7LexEquiv n r (by omega) p)))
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
    N.IsRepresentableOver K ∧
      N.Finite ∧
      N.rank = r + 1 ∧
      (∀ i : Fin n,
        N.IsCircuitHyperplane
          (excludedMinorPart n r i ∪ {excludedMinorE n r, excludedMinorF n r})) ∧
      N.mapEquiv (Equiv.swap (excludedMinorE n r) (excludedMinorF n r)) = N ∧
      N'.mapEquiv (Equiv.swap (excludedMinorE n r) (excludedMinorF n r)) = N' ∧
      ¬ N'.IsInKinserClass (n + 1) ∧
      N.HasIsoMinor M₁ ∧
      N'.HasIsoMinor M₁ := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let V := Fin (r + 1) → K
  have hfinV : Module.finrank K V = r + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let N := Matroid.vectorMatroid K w Set.univ
  let e := excludedMinorE n r
  let f := excludedMinorF n r
  let H₀ef := excludedMinorPart n r ⟨0, by omega⟩ ∪ {e, f}
  let N' := N.relax H₀ef
  let F₀ : Set V := Set.range wM ∪ Set.range G ∪ Set.range y
  have hw_nonEF_sub : ∀ x ∈ excludedMinorNonEF n r, w x ∈ F₀ := by
    intro x hx
    rcases nonEF_mem_decompose hn (by omega) hx with ⟨u, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl (Or.inl ⟨u, (ch7Vec_ch7EmbedM1 hn (by omega) wM y e_vec f_vec u).symm⟩)
    · exact Or.inr ⟨ch7LexEquiv n r (by omega) q,
        (ch7VecFromSeq_mid hn (by omega) wM y e_vec f_vec q).symm⟩
  obtain ⟨_, _, _, _, _, _, hspan_ef, hnot_span, hli_ins⟩ :=
    ch7_e_f_notMem_span_nonEF hn hnr hfinV hG_li hp hp' he_vec hf_vec
  have hpart := ch7_part_linearIndependent_and_span hn hnr hH0_ind hH1_ind hMwM hG_li
    (hP0 ▸ hG_P0) (hP1 ▸ hG_P1) (e_vec := e_vec) (f_vec := f_vec) hy
  have hp'_not_SM : p' ∉ S_M := fun hmem ↦ by
    have hsub : Set.range wM ⊆ insert p F₀ :=
      fun _ hv ↦ Set.mem_insert_of_mem _ (Or.inl (Or.inl hv))
    have hle := hp'.le_span_of_mem_span hsub (hspan_SM.symm ▸ hmem)
    have hfr := Submodule.finrank_mono hle
    rw [finrank_top, hfinV, hspan_SM, hfin_SM] at hfr; omega
  have he_not_SM : e_vec ∉ S_M := fun hmem ↦ hp'_not_SM <| by
    have hsub : Set.range wM ⊆ insert p' (insert p F₀) :=
      fun _ hv ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl (Or.inl hv)))
    have hle := he_vec.le_span_of_mem_span hsub (hspan_SM.symm ▸ hmem)
    rw [hspan_SM] at hle
    exact hle (subset_span (Or.inr rfl))
  have hspan_w_top : span K (Set.range w) = ⊤ := by
    have hSM_le : S_M ≤ span K (Set.range w) := by
      rw [← hsup_eq, ← hG_P0, ← hG_P1,
        ← (hpart ⟨0, by omega⟩).2, ← (hpart ⟨n - 1, by omega⟩).2]
      exact sup_le (span_mono (Set.image_subset_range _ _))
        (span_mono (Set.image_subset_range _ _))
    have he_in : e_vec ∈ span K (Set.range w) :=
      subset_span ⟨e, ch7VecFromSeq_e hn (by omega) wM y e_vec f_vec⟩
    have hlt : S_M < span K (Set.range w) := lt_of_le_of_ne hSM_le fun heq ↦
      he_not_SM (heq ▸ he_in)
    have hfr_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have hfr_le : Module.finrank K ↥(span K (Set.range w)) ≤ Module.finrank K V :=
      Submodule.finrank_le _
    rw [hfin_SM] at hfr_lt
    rw [hfinV] at hfr_le
    exact Submodule.eq_top_of_finrank_eq
      (by rw [show Module.finrank K (Fin (r + 1) → K) = r + 1 from hfinV]; omega)
  have hN_rep : N.IsRepresentableOver K := Matroid.vectorMatroid_isRepresentableOver K w Set.univ
  have hN_fin : N.Finite := ⟨Set.finite_univ⟩
  have hN_rank : N.rank = r + 1 := by
    rw [Matroid.vectorMatroid_rank_eq_finrank, Set.image_univ, hspan_w_top, finrank_top, hfinV]
  have hCH : ∀ i : Fin n, N.IsCircuitHyperplane (excludedMinorPart n r i ∪ {e, f}) := by
    intro i
    let H := excludedMinorPart n r i ∪ {e, f}
    have hHi_sub := excludedMinorPart_subset_nonEF n r i
    have hHi_li : LinearIndepOn K w (excludedMinorPart n r i) := by
      let φ : ↑(excludedMinorPart n r i) → Fin (r - 1) := fun z ↦
        (mem_excludedMinorPart_iff.mp z.2).choose
      have hφ_eq : ∀ z : ↑(excludedMinorPart n r i), Sum.inl (i, φ z) = z.1 := fun z ↦
        ((mem_excludedMinorPart_iff.mp z.2).choose_spec).symm
      have hφ_inj : Injective φ := fun a b h ↦ Subtype.ext <| by
        rw [← hφ_eq a, ← hφ_eq b, h]
      have hcomp : (fun z : ↑(excludedMinorPart n r i) ↦ w z.1) =
          (fun j : Fin (r - 1) ↦ w (Sum.inl (i, j))) ∘ φ := funext fun z ↦ by
        change w z.1 = w (Sum.inl (i, φ z))
        rw [hφ_eq z]
      change LinearIndependent K (fun z : ↑(excludedMinorPart n r i) ↦ w z.1)
      rw [hcomp]
      exact (hpart i).1.comp φ hφ_inj
    have hH_dep : ¬ N.Indep H := fun h ↦ by
      rw [Matroid.vectorMatroid_indep_iff_linearIndepOn] at h
      have h1 := (ch7_indep_nonEF_union_ef_iff hn hnr hfinV hH0_ind hH1_ind hMwM hP0 hP1
        hfin_P0 hfin_P1 hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1
        hy hp hp' he_vec hf_vec hHi_sub).mp h.2
      exact h1.2.2 i rfl
    have hH_prop : ∀ S ⊂ H, N.Indep S := fun S hSH ↦ by
      obtain ⟨z, hzH, hzS⟩ := Set.exists_of_ssubset hSH
      rw [Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _)]
      rcases hzH with hzHi | hzef
      · have hS_sub : S ⊆ (excludedMinorPart n r i \ {z}) ∪ {e, f} := fun u hu ↦ by
          rcases hSH.subset hu with huH | huef
          · exact Or.inl ⟨huH, fun h ↦ hzS (h ▸ hu)⟩
          · exact Or.inr huef
        refine LinearIndepOn.mono ?_ hS_sub
        refine (ch7_indep_nonEF_union_ef_iff hn hnr hfinV hH0_ind hH1_ind hMwM hP0 hP1
          hfin_P0 hfin_P1 hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1
          hy hp hp' he_vec hf_vec (Set.sdiff_subset.trans hHi_sub)).mpr
          ⟨hHi_li.mono Set.sdiff_subset, ?_, ?_⟩
        · have hlt := Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hzHi) (Set.toFinite _)
          rw [excludedMinorPart_ncard] at hlt; omega
        · intro k hk
          have hlt := Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hzHi) (Set.toFinite _)
          rw [hk, excludedMinorPart_ncard, excludedMinorPart_ncard] at hlt; omega
      · rcases hzef with rfl | rfl
        · have hS_sub : S ⊆ insert f (excludedMinorPart n r i) := fun u hu ↦ by
            rcases hSH.subset hu with huH | hue | huf
            · exact Or.inr huH
            · exact absurd (hue ▸ hu) hzS
            · exact Or.inl huf
          refine LinearIndepOn.mono ?_ hS_sub
          exact ((hli_ins _ hHi_sub).2).mpr ⟨hHi_li, by rw [excludedMinorPart_ncard]; omega⟩
        · have hS_sub : S ⊆ insert e (excludedMinorPart n r i) := fun u hu ↦ by
            rcases hSH.subset hu with huH | hue | huf
            · exact Or.inr huH
            · exact Or.inl hue
            · exact absurd (huf ▸ hu) hzS
          refine LinearIndepOn.mono ?_ hS_sub
          exact ((hli_ins _ hHi_sub).1).mpr ⟨hHi_li, by rw [excludedMinorPart_ncard]; omega⟩
    have hH_circ : N.IsCircuit H :=
      Matroid.isCircuit_iff_forall_ssubset.mpr ⟨⟨hH_dep, Set.subset_univ _⟩, hH_prop⟩
    have hH_flat : N.IsFlat H := by
      rw [Matroid.isFlat_iff_closure_eq]
      refine Set.Subset.antisymm (fun g hg ↦ ?_) (N.subset_closure H (Set.subset_univ _))
      rw [Matroid.mem_vectorMatroid_closure_iff, and_iff_right (Set.mem_univ _), Set.inter_univ]
        at hg
      by_contra hgH
      have hg_nonEF : g ∈ excludedMinorNonEF n r := by
        have hg_mem : g ∈ excludedMinorNonEF n r ∪ {e, f} := by
          rw [excludedMinorNonEF_union_ef]; trivial
        rcases hg_mem with h1 | h2 | h3
        · exact h1
        · exact absurd (Or.inr (Or.inl h2)) hgH
        · exact absurd (Or.inr (Or.inr h3)) hgH
      obtain ⟨⟨j, a⟩, hja⟩ := mem_excludedMinorNonEF_iff.mp hg_nonEF
      have hgj : g ∈ excludedMinorPart n r j := mem_excludedMinorPart_iff.mpr ⟨a, hja.symm⟩
      have hji : j ≠ i := fun heq ↦ hgH (Or.inl (heq ▸ hgj))
      have hspanH_le : span K (w '' H) ≤ span K (G '' ch7ComplPair n r i) ⊔ K ∙ p' := by
        refine span_le.mpr ?_
        rintro _ ⟨z, hz | hzef, rfl⟩
        · exact mem_sup_left ((hpart i).2 ▸ subset_span ⟨z, hz, rfl⟩)
        · have hpp'_le : span K ({p, p'} : Set V) ≤
              span K (G '' ch7ComplPair n r i) ⊔ K ∙ p' := by
            refine span_le.mpr ?_
            rintro x (hx | hx)
            · rw [hx]
              exact mem_sup_left ((span_mono (Set.image_mono
                (range_inr_subset_ch7ComplPair n r i))) hp.mem)
            · rw [hx]
              exact mem_sup_right (mem_span_singleton_self p')
          rcases hzef with rfl | rfl
          · dsimp only [w, e]
            rw [ch7VecFromSeq_e]
            exact hpp'_le he_vec.mem
          · dsimp only [w, f]
            rw [ch7VecFromSeq_f]
            exact hpp'_le hf_vec.mem
      have hwg_sup := hspanH_le hg
      rw [Submodule.mem_sup] at hwg_sup
      obtain ⟨u, hu, v, hv, huv⟩ := hwg_sup
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      by_cases hc : c = 0
      · rw [hc, zero_smul, add_zero] at huv
        rw [huv] at hu
        exact ch7_mem_part_notMem_other_span hn hnr hG_li havoid0 havoid1
          (e_vec := e_vec) (f_vec := f_vec) hy hji hgj hu
      · have hp'_mem : p' ∈ span K (insert (w g) (w '' excludedMinorPart n r i)) := by
          have h1 : c • p' = w g - u := eq_sub_of_add_eq' huv
          have hp'_eq : p' = c⁻¹ • (w g - u) := by
            calc p' = c⁻¹ • (c • p') := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
              _ = c⁻¹ • (w g - u) := congrArg _ h1
          rw [hp'_eq, ← (hpart i).2] at *
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (subset_span (Or.inl rfl))
            (span_mono (Set.subset_insert _ _) hu))
        have hsub_F : insert (w g) (w '' excludedMinorPart n r i) ⊆ insert p F₀ := by
          rintro _ (rfl | ⟨z, hz, rfl⟩)
          · exact Set.mem_insert_of_mem _ (hw_nonEF_sub g hg_nonEF)
          · exact Set.mem_insert_of_mem _ (hw_nonEF_sub z (hHi_sub hz))
        have htop_le := hp'.le_span_of_mem_span hsub_F hp'_mem
        have hfr := Submodule.finrank_mono htop_le
        have hcard_ins : Module.finrank K ↥(span K (insert (w g) (w '' excludedMinorPart n r i))) ≤
            r := by
          have h1 := finrank_span_le_ncard (R := K)
            (insert (w g) (w '' excludedMinorPart n r i)) (Set.toFinite _)
          have h2 := Set.ncard_insert_le (w g) (w '' excludedMinorPart n r i)
          have h3 := Set.ncard_image_le (f := w) (Set.toFinite (excludedMinorPart n r i))
          rw [excludedMinorPart_ncard] at h3
          omega
        rw [finrank_top, hfinV] at hfr; omega
    have hrk_H : N.rk H + 1 = N.rank := by
      have hHe_ind : N.Indep (insert e (excludedMinorPart n r i)) := by
        rw [Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _)]
        exact ((hli_ins _ hHi_sub).1).mpr ⟨hHi_li, by rw [excludedMinorPart_ncard]; omega⟩
      have hHe_sub : insert e (excludedMinorPart n r i) ⊆ H :=
        Set.insert_subset_iff.mpr ⟨Or.inr (Or.inl rfl), Set.subset_union_left⟩
      have hge : r ≤ N.rk H := by
        have h1 := N.rk_mono hHe_sub
        rw [hHe_ind.rk_eq_ncard, Set.ncard_insert_of_notMem (excludedMinorE_notMem_part n r i)
          (Set.toFinite _), excludedMinorPart_ncard] at h1
        omega
      have hlt : N.rk H < N.rank := by
        rw [hN_rank]
        have hle := N.rk_mono (Subset.rfl : H ⊆ H)
        rw [Matroid.vectorMatroid_rk_eq_finrank, Set.inter_univ]
        have hspanH_le : span K (w '' H) ≤ span K (G '' ch7ComplPair n r i) ⊔ K ∙ p' := by
          refine span_le.mpr ?_
          rintro _ ⟨z, hz | hzef, rfl⟩
          · exact mem_sup_left ((hpart i).2 ▸ subset_span ⟨z, hz, rfl⟩)
          · have hpp'_le : span K ({p, p'} : Set V) ≤
                span K (G '' ch7ComplPair n r i) ⊔ K ∙ p' := by
              refine span_le.mpr ?_
              rintro x (hx | hx)
              · rw [hx]
                exact mem_sup_left ((span_mono (Set.image_mono
                  (range_inr_subset_ch7ComplPair n r i))) hp.mem)
              · rw [hx]
                exact mem_sup_right (mem_span_singleton_self p')
            rcases hzef with rfl | rfl
            · dsimp only [w, e]
              rw [ch7VecFromSeq_e]
              exact hpp'_le he_vec.mem
            · dsimp only [w, f]
              rw [ch7VecFromSeq_f]
              exact hpp'_le hf_vec.mem
        have hfr1 := Submodule.finrank_mono hspanH_le
        have hfr2 := Submodule.finrank_sup_add_finrank_inf_eq
          (span K (G '' ch7ComplPair n r i)) (K ∙ p')
        have hfr3 := ch7_finrank_complPair hn hnr hG_li i
        have hfr4 := finrank_span_singleton_le_one K p'
        omega
      rw [hN_rank]; omega
    exact ⟨hH_circ, Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hH_flat, hrk_H⟩⟩
  let σ : Equiv.Perm (ExcludedMinorElem n r) := Equiv.swap e f
  have hN_swap : N.mapEquiv σ = N := by
    refine Matroid.ext_indep (by rw [Matroid.mapEquiv_ground_eq]; simp [N]) fun I _ ↦ ?_
    have himg : σ.symm '' I = σ '' I := by
      have hsymm : σ.symm = σ := Equiv.symm_swap e f
      rw [hsymm]
    rw [Matroid.mapEquiv_indep_iff, himg]
    let A₀ := I \ {e, f}
    have hA₀_sub : A₀ ⊆ excludedMinorNonEF n r := fun z ⟨_, hz⟩ ↦ by
      have hu : z ∈ excludedMinorNonEF n r ∪ {e, f} := by
        rw [excludedMinorNonEF_union_ef]; trivial
      exact hu.resolve_right hz
    have hσ_A₀ : σ '' A₀ = A₀ := by
      ext z; simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxe : x ≠ e := fun h ↦ hx.2 (Or.inl h)
        have hxf : x ≠ f := fun h ↦ hx.2 (Or.inr h)
        rwa [Equiv.swap_apply_of_ne_of_ne hxe hxf]
      · intro hz
        have hze : z ≠ e := fun h ↦ hz.2 (Or.inl h)
        have hzf : z ≠ f := fun h ↦ hz.2 (Or.inr h)
        exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hze hzf⟩
    by_cases heI : e ∈ I <;> by_cases hfI : f ∈ I
    · have hI_eq : σ '' I = I := by
        ext z; simp only [Set.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          by_cases hxe : x = e
          · subst hxe; simpa [σ] using hfI
          · by_cases hxf : x = f
            · subst hxf; simpa [σ] using heI
            · rwa [Equiv.swap_apply_of_ne_of_ne hxe hxf]
        · intro hz
          refine ⟨σ z, ?_, Equiv.swap_apply_self _ _ _⟩
          by_cases hze : z = e
          · subst hze; simpa [σ] using hfI
          · by_cases hzf : z = f
            · subst hzf; simpa [σ] using heI
            · rwa [Equiv.swap_apply_of_ne_of_ne hze hzf]
      rw [hI_eq]
    · have hI_eq : I = insert e A₀ := by
        ext z; simp only [Set.mem_insert_iff, A₀, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (· ▸ heI) (·.1)⟩
        by_cases hze : z = e
        · exact Or.inl hze
        · exact Or.inr ⟨hz, fun h ↦ h.elim hze fun hzf ↦ hfI (hzf ▸ hz)⟩
      have hσI_eq : σ '' I = insert f A₀ := by
        rw [hI_eq, Set.image_insert_eq, hσ_A₀]; simp [σ]
      rw [hσI_eq, hI_eq, Matroid.vectorMatroid_indep_iff_linearIndepOn,
        Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _),
        and_iff_right (Set.subset_univ _)]
      exact ((hli_ins A₀ hA₀_sub).2).trans ((hli_ins A₀ hA₀_sub).1).symm
    · have hI_eq : I = insert f A₀ := by
        ext z; simp only [Set.mem_insert_iff, A₀, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (· ▸ hfI) (·.1)⟩
        by_cases hzf : z = f
        · exact Or.inl hzf
        · exact Or.inr ⟨hz, fun h ↦ h.elim (fun hze ↦ heI (hze ▸ hz)) hzf⟩
      have hσI_eq : σ '' I = insert e A₀ := by
        rw [hI_eq, Set.image_insert_eq, hσ_A₀]; simp [σ]
      rw [hσI_eq, hI_eq, Matroid.vectorMatroid_indep_iff_linearIndepOn,
        Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _),
        and_iff_right (Set.subset_univ _)]
      exact ((hli_ins A₀ hA₀_sub).1).trans ((hli_ins A₀ hA₀_sub).2).symm
    · have hI_eq : σ '' I = I := by
        ext z; simp only [Set.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hxe : x ≠ e := fun h ↦ heI (h ▸ hx)
          have hxf : x ≠ f := fun h ↦ hfI (h ▸ hx)
          rwa [Equiv.swap_apply_of_ne_of_ne hxe hxf]
        · intro hz
          have hze : z ≠ e := fun h ↦ heI (h ▸ hz)
          have hzf : z ≠ f := fun h ↦ hfI (h ▸ hz)
          exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hze hzf⟩
      rw [hI_eq]
  have hH₀_CH := hCH ⟨0, by omega⟩
  have hσ_H₀ : σ '' H₀ef = H₀ef := by
    ext z
    simp only [Set.mem_image, H₀ef, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | rfl | rfl, rfl⟩
      · have hxe : x ≠ e := fun h ↦ excludedMinorE_notMem_part n r ⟨0, by omega⟩ (h ▸ hx)
        have hxf : x ≠ f := fun h ↦ excludedMinorF_notMem_part n r ⟨0, by omega⟩ (h ▸ hx)
        rw [Equiv.swap_apply_of_ne_of_ne hxe hxf]; exact Or.inl hx
      · exact Or.inr (Or.inr (by simp [σ]))
      · exact Or.inr (Or.inl (by simp [σ]))
    · rintro (hz | rfl | rfl)
      · have hze : z ≠ e := fun h ↦ excludedMinorE_notMem_part n r ⟨0, by omega⟩ (h ▸ hz)
        have hzf : z ≠ f := fun h ↦ excludedMinorF_notMem_part n r ⟨0, by omega⟩ (h ▸ hz)
        exact ⟨z, Or.inl hz, Equiv.swap_apply_of_ne_of_ne hze hzf⟩
      · exact ⟨f, Or.inr (Or.inr rfl), by simp [σ]⟩
      · exact ⟨e, Or.inr (Or.inl rfl), by simp [σ]⟩
  have hN'_swap : N'.mapEquiv σ = N' := by
    refine Matroid.ext_indep (by rw [Matroid.mapEquiv_ground_eq]; simp [N', N]) fun I _ ↦ ?_
    have himg : σ.symm '' I = σ '' I := by
      have hsymm : σ.symm = σ := Equiv.symm_swap e f
      rw [hsymm]
    rw [Matroid.mapEquiv_indep_iff, himg, hH₀_CH.relax_indep_iff, hH₀_CH.relax_indep_iff]
    have hN_ind : N.Indep (σ '' I) ↔ N.Indep I := by
      have h := eq_iff_iff.mp
        (congrArg (fun M : Matroid (ExcludedMinorElem n r) ↦ M.Indep I) hN_swap)
      rwa [Matroid.mapEquiv_indep_iff, himg] at h
    have hEq_iff : σ '' I = H₀ef ↔ I = H₀ef := by
      constructor
      · intro h
        calc I = σ '' (σ '' I) := by
              ext z; simp [σ]
          _ = σ '' H₀ef := by rw [h]
          _ = H₀ef := hσ_H₀
      · intro h; rw [h, hσ_H₀]
    rw [hN_ind, hEq_iff]
  have hN'_not_kin : ¬ N'.IsInKinserClass (n + 1) := by
    intro hkin
    let X : Fin (n + 1) → Set (ExcludedMinorElem n r) := fun i ↦
      if hi0 : i.1 = 0 then excludedMinorPart n r ⟨0, by omega⟩
      else if hi1 : i.1 = 1 then {e, f}
      else excludedMinorPart n r ⟨i.1 - 1, by omega⟩
    have hineq := ((Matroid.isInKinserClass_iff N' (n + 1)).mp hkin).2 X
    rw [Matroid.kinserLHS_def N' (by omega), Matroid.kinserRHS_def N' (by omega)] at hineq
    have hrk_part : ∀ k : Fin n, N.rk (excludedMinorPart n r k) = r - 1 := fun k ↦ by
      rw [Matroid.vectorMatroid_rk_eq_finrank, Set.inter_univ, (hpart k).2,
        ch7_finrank_complPair hn hnr hG_li k]
    have hrk_pair : ∀ j k : Fin n, j ≠ k →
        N.rk (excludedMinorPart n r j ∪ excludedMinorPart n r k) =
          if k = ch7Next j ∨ j = ch7Next k then r else r + 1 := fun j k hjk ↦ by
      rw [Matroid.vectorMatroid_rk_eq_finrank, Set.inter_univ, Set.image_union,
        Submodule.span_union, (hpart j).2, (hpart k).2, ← Submodule.span_union, ← Set.image_union]
      have heq : G '' (ch7ComplPair n r j ∪ ch7ComplPair n r k) =
          Set.range fun u : ↑(ch7ComplPair n r j ∪ ch7ComplPair n r k) ↦ G u.1 :=
        Set.image_eq_range G _
      have hli := (hG_li.linearIndepOn (ch7ComplPair n r j ∪ ch7ComplPair n r k)).linearIndepOn_id
      rw [heq, finrank_span_set_eq_ncard hli, ← heq,
        Set.ncard_image_of_injective _ hG_li.injective]
      split_ifs with hcon
      · exact ch7ComplPair_union_ncard_consec (by omega) hnr hcon
      · push Not at hcon
        rw [ch7ComplPair_union_eq_univ hjk (Ne.symm hcon.1) (Ne.symm hcon.2), Set.ncard_univ,
          Nat.card_sum, Nat.card_fin, Nat.card_fin]
        omega
    have hrk_N'_ne : ∀ S : Set (ExcludedMinorElem n r), S ≠ H₀ef → N'.rk S = N.rk S :=
      fun S hne ↦ ch7_relax_rk_eq_of_ne hH₀_CH (Set.subset_univ _) hne
    have hX0_eq : X ⟨0, by omega⟩ = excludedMinorPart n r ⟨0, by omega⟩ := by simp [X]
    have hX1_eq : X ⟨1, by omega⟩ = {e, f} := by simp [X]
    have hXi_eq : ∀ i : Fin (n + 1), 2 ≤ i.1 →
        X i = excludedMinorPart n r ⟨i.1 - 1, by omega⟩ := fun i hi ↦ by
      dsimp [X]
      split_ifs <;> first | omega | rfl
    have hX01_rk : N'.rk (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩) = r + 1 := by
      rw [hX0_eq, hX1_eq]
      change N'.rk H₀ef = r + 1
      rw [hH₀_CH.relax_isBase.indep.rk_eq_ncard, hH₀_CH.relax_isBase.ncard_eq_rank,
        hH₀_CH.relax_rank, hN_rank]
    have hpart_ne_H₀ef : ∀ k : Fin n, excludedMinorPart n r k ≠ H₀ef := fun k h ↦ by
      have he_mem : e ∈ H₀ef := Or.inr (Or.inl rfl)
      rw [← h] at he_mem
      exact excludedMinorE_notMem_part n r k he_mem
    have hpair_ne_H₀ef : ∀ j k : Fin n,
        excludedMinorPart n r j ∪ excludedMinorPart n r k ≠ H₀ef := fun j k h ↦ by
      have he_mem : e ∈ H₀ef := Or.inr (Or.inl rfl)
      rw [← h] at he_mem
      rcases he_mem with h1 | h2
      · exact excludedMinorE_notMem_part n r j h1
      · exact excludedMinorE_notMem_part n r k h2
    have hCH_rk : ∀ k : Fin n, N.rk (excludedMinorPart n r k ∪ {e, f}) = r := fun k ↦ by
      have h := isCircuitHyperplane_rk_add_one (hCH k)
      rw [hN_rank] at h; omega
    have hX_sing : ∀ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 2 ≤ i.1),
        N'.rk (X i) = r - 1 := fun i hi ↦ by
      have hi2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
      rw [hXi_eq i hi2, hrk_N'_ne _ (hpart_ne_H₀ef _), hrk_part]
    have hX02n : N'.rk (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩ ∪ X ⟨n, by omega⟩) = r + 1 := by
      rw [hX0_eq, hXi_eq ⟨2, by omega⟩ (by dsimp; omega), hXi_eq ⟨n, by omega⟩ (by dsimp; omega)]
      have hj1 : (⟨(⟨2, by omega⟩ : Fin (n + 1)).1 - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext rfl
      have hjn : (⟨(⟨n, by omega⟩ : Fin (n + 1)).1 - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext rfl
      rw [hj1, hjn]
      have hne : excludedMinorPart n r ⟨0, by omega⟩ ∪
          excludedMinorPart n r ⟨1, by omega⟩ ∪
          excludedMinorPart n r ⟨n - 1, by omega⟩ ≠ H₀ef := fun h ↦ by
        have he_mem : e ∈ H₀ef := Or.inr (Or.inl rfl)
        rw [← h] at he_mem
        rcases he_mem with (h1 | h2) | h3
        · exact excludedMinorE_notMem_part n r _ h1
        · exact excludedMinorE_notMem_part n r _ h2
        · exact excludedMinorE_notMem_part n r _ h3
      rw [hrk_N'_ne _ hne]
      have hge : r + 1 ≤ N.rk (excludedMinorPart n r ⟨0, by omega⟩ ∪
          excludedMinorPart n r ⟨1, by omega⟩ ∪ excludedMinorPart n r ⟨n - 1, by omega⟩) := by
        have hsub : excludedMinorPart n r ⟨1, by omega⟩ ∪
            excludedMinorPart n r ⟨n - 1, by omega⟩ ⊆
            excludedMinorPart n r ⟨0, by omega⟩ ∪
              excludedMinorPart n r ⟨1, by omega⟩ ∪
              excludedMinorPart n r ⟨n - 1, by omega⟩ := fun z hz ↦
          hz.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
        have h1 := N.rk_mono hsub
        have hne1n : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
          ne_of_apply_ne Fin.val (by dsimp; omega)
        have hnc1 : (⟨n - 1, by omega⟩ : Fin n) ≠ ch7Next ⟨1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; rw [ch7Next_val] at hv
          dsimp at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hnc2 : (⟨1, by omega⟩ : Fin n) ≠ ch7Next ⟨n - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; rw [ch7Next_val] at hv
          dsimp at hv; rw [show n - 1 + 1 = n by omega, Nat.mod_self] at hv; omega
        have hrk1n := hrk_pair ⟨1, by omega⟩ ⟨n - 1, by omega⟩ hne1n
        rw [ite_eq_right (fun h ↦ h.elim hnc1 hnc2)] at hrk1n
        omega
      have hle := N.rk_le_rank (excludedMinorPart n r ⟨0, by omega⟩ ∪
        excludedMinorPart n r ⟨1, by omega⟩ ∪ excludedMinorPart n r ⟨n - 1, by omega⟩)
      rw [hN_rank] at hle; omega
    have hX3_lhs : ∀ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 3 ≤ i.1),
        N'.rk (X ⟨1, by omega⟩ ∪ X ⟨i.1 - 1, by omega⟩ ∪ X i) = r + 1 := fun i hi ↦ by
      have hi3 : 3 ≤ i.1 := (Finset.mem_filter.mp hi).2
      rw [hX1_eq, hXi_eq ⟨i.1 - 1, by omega⟩ (by dsimp; omega), hXi_eq i (by omega)]
      let j : Fin n := ⟨i.1 - 2, by omega⟩
      let k : Fin n := ⟨i.1 - 1, by omega⟩
      have hj_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (n + 1)).1 - 1, by omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp [j]; omega)
      have hk_eq : (⟨i.1 - 1, by omega⟩ : Fin n) = k := rfl
      rw [hj_eq, hk_eq]
      have hjk : j ≠ k := ne_of_apply_ne Fin.val (by dsimp [j, k]; omega)
      have hne_H₀ : {e, f} ∪ excludedMinorPart n r j ∪ excludedMinorPart n r k ≠ H₀ef :=
        fun h ↦ by
          obtain ⟨g, hg⟩ := excludedMinorPart_nonempty (by omega : 2 ≤ r) k
          have hg_mem : g ∈ H₀ef := h ▸ Or.inr hg
          rcases hg_mem with hg0 | hgef
          · exact (Set.disjoint_left.mp (excludedMinorPart_disjoint
              (ne_of_apply_ne Fin.val (by dsimp [k]; omega) : k ≠ ⟨0, by omega⟩))) hg hg0
          · rcases hgef with rfl | rfl
            · exact excludedMinorE_notMem_part n r k hg
            · exact excludedMinorF_notMem_part n r k hg
      rw [hrk_N'_ne _ hne_H₀]
      have hHj_CH := hCH j
      obtain ⟨g, hg⟩ := excludedMinorPart_nonempty (by omega : 2 ≤ r) k
      have hg_not : g ∉ excludedMinorPart n r j ∪ {e, f} := fun h ↦ by
        rcases h with h1 | rfl | rfl
        · exact Set.disjoint_left.mp (excludedMinorPart_disjoint hjk) h1 hg
        · exact excludedMinorE_notMem_part n r k hg
        · exact excludedMinorF_notMem_part n r k hg
      have hg_ncl : g ∉ N.closure (excludedMinorPart n r j ∪ {e, f}) := fun h ↦
        hg_not (hHj_CH.isFlat.closure ▸ h)
      have hrk_ins : N.rk (insert g (excludedMinorPart n r j ∪ {e, f})) = r + 1 := by
        have hne_rk : N.rk (insert g (excludedMinorPart n r j ∪ {e, f})) ≠
            N.rk (excludedMinorPart n r j ∪ {e, f}) := fun heq ↦
          hg_ncl ((N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set _) (Set.mem_univ _)).mpr heq)
        have h1 := N.rk_mono (Set.subset_insert g (excludedMinorPart n r j ∪ {e, f}))
        have h2 := hCH_rk j
        have h3 := N.rk_le_rank (insert g (excludedMinorPart n r j ∪ {e, f}))
        rw [hN_rank] at h3; omega
      have hsub : insert g (excludedMinorPart n r j ∪ {e, f}) ⊆
          {e, f} ∪ excludedMinorPart n r j ∪ excludedMinorPart n r k := by
        rintro z (rfl | hz | hzef)
        · exact Or.inr hg
        · exact Or.inl (Or.inr hz)
        · exact Or.inl (Or.inl hzef)
      have hge := hrk_ins ▸ N.rk_mono hsub
      have hle := N.rk_le_rank ({e, f} ∪ excludedMinorPart n r j ∪ excludedMinorPart n r k)
      rw [hN_rank] at hle; omega
    have hX02_rhs : N'.rk (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩) = r := by
      rw [hX0_eq, hXi_eq ⟨2, by omega⟩ (by dsimp; omega)]
      have hj1 : (⟨(⟨2, by omega⟩ : Fin (n + 1)).1 - 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext rfl
      rw [hj1, hrk_N'_ne _ (hpair_ne_H₀ef _ _),
        hrk_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (ne_of_apply_ne Fin.val (by dsimp; omega))]
      exact ite_eq_left (Or.inl (Fin.ext (by
        rw [ch7Next_val]; dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm)))
    have hX0n_rhs : N'.rk (X ⟨0, by omega⟩ ∪ X ⟨n, by omega⟩) = r := by
      rw [hX0_eq, hXi_eq ⟨n, by omega⟩ (by dsimp; omega)]
      have hjn : (⟨(⟨n, by omega⟩ : Fin (n + 1)).1 - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext rfl
      rw [hjn, hrk_N'_ne _ (hpair_ne_H₀ef _ _),
        hrk_pair ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (ne_of_apply_ne Fin.val (by dsimp; omega))]
      exact ite_eq_left (Or.inr (Fin.ext (by
        rw [ch7Next_val]; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])))
    have hX1i_rhs : ∀ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 2 ≤ i.1),
        N'.rk (X ⟨1, by omega⟩ ∪ X i) = r := fun i hi ↦ by
      have hi2 : 2 ≤ i.1 := (Finset.mem_filter.mp hi).2
      rw [hX1_eq, hXi_eq i hi2]
      let k : Fin n := ⟨i.1 - 1, by omega⟩
      have hk0 : k ≠ ⟨0, by omega⟩ := ne_of_apply_ne Fin.val (by dsimp [k]; omega)
      have hne_H₀ : {e, f} ∪ excludedMinorPart n r k ≠ H₀ef := fun h ↦ by
        obtain ⟨g, hg⟩ := excludedMinorPart_nonempty (by omega : 2 ≤ r) k
        have hg_mem : g ∈ H₀ef := h ▸ Or.inr hg
        rcases hg_mem with hg0 | hgef
        · exact (Set.disjoint_left.mp (excludedMinorPart_disjoint hk0)) hg hg0
        · rcases hgef with rfl | rfl
          · exact excludedMinorE_notMem_part n r k hg
          · exact excludedMinorF_notMem_part n r k hg
      rw [hrk_N'_ne _ hne_H₀, Set.union_comm]
      exact hCH_rk k
    have hX_consec_rhs : ∀ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ 3 ≤ i.1),
        N'.rk (X ⟨i.1 - 1, by omega⟩ ∪ X i) = r := fun i hi ↦ by
      have hi3 : 3 ≤ i.1 := (Finset.mem_filter.mp hi).2
      rw [hXi_eq ⟨i.1 - 1, by omega⟩ (by dsimp; omega), hXi_eq i (by omega)]
      have hj_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (n + 1)).1 - 1, by omega⟩ : Fin n) =
          ⟨i.1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_eq, hrk_N'_ne _ (hpair_ne_H₀ef _ _),
        hrk_pair ⟨i.1 - 2, by omega⟩ ⟨i.1 - 1, by omega⟩ (ne_of_apply_ne Fin.val (by dsimp; omega))]
      exact ite_eq_left (Or.inl (Fin.ext (by
        rw [ch7Next_val]; dsimp
        rw [show i.1 - 2 + 1 = i.1 - 1 by omega, Nat.mod_eq_of_lt (by omega)])))
    have hfc2 : (Finset.univ.filter (fun i : Fin (n + 1) ↦ 2 ≤ i.1)).card = n - 1 := by
      have hbij : Finset.univ.filter (fun i : Fin (n + 1) ↦ 2 ≤ i.1) =
          Finset.univ.image (fun j : Fin (n - 1) ↦ ⟨j.1 + 2, by omega⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨⟨i.1 - 2, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨j, hj⟩ ↦ hj ▸ by simp⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦
        Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))), Finset.card_univ, Fintype.card_fin]
    have hfc3 : (Finset.univ.filter (fun i : Fin (n + 1) ↦ 3 ≤ i.1)).card = n - 2 := by
      have hbij : Finset.univ.filter (fun i : Fin (n + 1) ↦ 3 ≤ i.1) =
          Finset.univ.image (fun j : Fin (n - 2) ↦ ⟨j.1 + 3, by omega⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨⟨i.1 - 3, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨j, hj⟩ ↦ hj ▸ by simp⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦
        Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))), Finset.card_univ, Fintype.card_fin]
    simp only [Nat.add_sub_cancel] at hineq
    rw [Finset.sum_congr rfl hX_sing, Finset.sum_congr rfl hX3_lhs,
      Finset.sum_congr rfl hX1i_rhs, Finset.sum_congr rfl hX_consec_rhs,
      Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hfc2, hfc3, hX01_rk, hX02n, hX02_rhs, hX0n_rhs] at hineq
    zify [show 1 ≤ r by omega, show 1 ≤ n by omega, show 2 ≤ n by omega] at hineq
    linarith
  let emb := ch7EmbedM1 n r (by omega)
  let R : Set (ExcludedMinorElem n r) := Set.range emb
  have hR_sub : R ⊆ excludedMinorNonEF n r := by
    change Set.range (ch7EmbedM1 n r (by omega)) ⊆ excludedMinorNonEF n r
    rw [ch7EmbedM1_range n r (by omega)]
    exact Set.union_subset (excludedMinorPart_subset_nonEF _ _ _)
      (excludedMinorPart_subset_nonEF _ _ _)
  have hM1_iso_restrict : ∀ Q : Matroid (ExcludedMinorElem n r),
      Q.E = Set.univ → (∀ I ⊆ R, Q.Indep I ↔ N.Indep I) → Q.HasIsoMinor M₁ := by
    intro Q hQE hQI
    have hminor : Q ↾ R ≤m Q := by
      obtain ⟨D, -, hD⟩ :=
        (Matroid.restrict_isRestriction Q R (hQE ▸ Set.subset_univ R)).exists_eq_delete
      simpa [hD] using Matroid.contract_delete_isMinor Q ∅ D
    refine ⟨Q ↾ R, hminor, ⟨?_⟩⟩
    have hME : M₁.E = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      rcases x with a | b
      · exact hH0_ind.subset_ground ⟨a, rfl⟩
      · exact hH1_ind.subset_ground ⟨b, rfl⟩
    have hQRE : (Q ↾ R).E = R := by simp [R, Matroid.restrict_ground_eq]
    have hmemR : ∀ {z : ExcludedMinorElem n r}, z ∈ (Q ↾ R).E → z ∈ R := fun h ↦ by
      rwa [hQRE] at h
    have hmemQR : ∀ {z : ExcludedMinorElem n r}, z ∈ R → z ∈ (Q ↾ R).E := fun h ↦ by
      rwa [← hQRE] at h
    have hmemM1 : ∀ {u : Fin (r - 1) ⊕ Fin (r - 1)}, u ∈ M₁.E := fun {u} ↦ by
      rw [hME]; trivial
    let embR : (Fin (r - 1) ⊕ Fin (r - 1)) ≃ R := Equiv.ofInjective emb emb.injective
    let eqv : (Q ↾ R).E ≃ M₁.E :=
      { toFun := fun x ↦ ⟨embR.symm ⟨x.1, hmemR x.2⟩, hmemM1⟩
        invFun := fun u ↦ ⟨(embR u.1).1, hmemQR (embR u.1).2⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          change (embR (embR.symm ⟨x, hmemR hx⟩)).1 = x
          rw [embR.apply_symm_apply]
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext <| by
          change embR.symm ⟨(embR u).1, hmemR (hmemQR (embR u).2)⟩ = u
          exact embR.symm_apply_apply u }
    refine Matroid.Iso.ofForallIndep eqv fun I ↦ ?_
    have hI_R : (Subtype.val '' I : Set (ExcludedMinorElem n r)) ⊆ R := by
      rintro _ ⟨x, _, rfl⟩; exact hmemR x.2
    have hcard_SM : ∀ J : Set (ExcludedMinorElem n r), J ⊆ R →
        LinearIndepOn K w J → J.ncard ≤ r := fun J hJR hJ ↦ by
      have hsub_SM : w '' J ⊆ S_M := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨u, rfl⟩ := hJR hz
        dsimp only [w, emb]
        rw [ch7Vec_ch7EmbedM1, ← hspan_SM]
        exact subset_span ⟨u, rfl⟩
      let _ : Fintype J := (Set.toFinite J).fintype
      have heq : w '' J = Set.range fun z : J ↦ w z.1 := Set.image_eq_range w J
      have h1 : J.ncard = Module.finrank K ↥(span K (w '' J)) := by
        rw [heq, finrank_span_eq_card hJ, ← Nat.card_coe_set_eq _, Nat.card_eq_fintype_card]
      have h2 := Submodule.finrank_mono (span_le.mpr hsub_SM)
      rw [hfin_SM] at h2; omega
    have hcard_M1 : ∀ J : Set (Fin (r - 1) ⊕ Fin (r - 1)), M₁.Indep J → J.ncard ≤ r :=
      fun J hJ ↦ by
        rw [hMwM, Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _)]
          at hJ
        let _ : Fintype J := (Set.toFinite J).fintype
        have heq : wM '' J = Set.range fun z : J ↦ wM z.1 := Set.image_eq_range wM J
        have h1 : J.ncard = Module.finrank K ↥(span K (wM '' J)) := by
          rw [heq, finrank_span_eq_card hJ, ← Nat.card_coe_set_eq _, Nat.card_eq_fintype_card]
        have hsub_M1 : wM '' J ⊆ S_M := by
          rintro _ ⟨u, _, rfl⟩; rw [← hspan_SM]; exact subset_span ⟨u, rfl⟩
        have h2 := Submodule.finrank_mono (span_le.mpr hsub_M1)
        rw [hfin_SM] at h2; omega
    have hpull : ch7PullM1 n r (by omega) (Subtype.val '' I) =
        Subtype.val '' (eqv '' I) := by
      ext u
      simp only [mem_ch7PullM1_iff, Set.mem_image]
      constructor
      · rintro ⟨x, hxI, hxu⟩
        refine ⟨eqv x, ⟨x, hxI, rfl⟩, ?_⟩
        change embR.symm ⟨x.1, hmemR x.2⟩ = u
        apply embR.injective
        apply Subtype.ext
        exact (congrArg Subtype.val (embR.apply_symm_apply ⟨x.1, hmemR x.2⟩)).trans hxu
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
        refine ⟨x, hxI, ?_⟩
        change x.1 = emb (embR.symm ⟨x.1, hmemR x.2⟩)
        exact (congrArg Subtype.val (embR.apply_symm_apply ⟨x.1, hmemR x.2⟩)).symm
    rw [Matroid.restrict_indep_iff, and_iff_left hI_R, hQI _ hI_R,
      Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _)]
    constructor
    · intro hli
      have hcard := hcard_SM _ hI_R hli
      rw [← hpull]
      exact (ch7_nonEF_indep_of_ncard_le hn hnr hMwM hG_li havoid0 havoid1 hy
        (hI_R.trans hR_sub) hcard).mp hli
    · intro hM1
      have hcard' := hcard_M1 _ hM1
      rw [← hpull] at hM1
      have himg : emb '' ch7PullM1 n r (by omega) (Subtype.val '' I) = Subtype.val '' I := by
        ext z; simp only [Set.mem_image, mem_ch7PullM1_iff]
        exact ⟨fun ⟨u, hu, hzu⟩ ↦ hzu ▸ hu, fun hz ↦ by
          obtain ⟨u, rfl⟩ := hI_R hz; exact ⟨u, hz, rfl⟩⟩
      have hcardI : (Subtype.val '' I : Set _).ncard ≤ r := by
        have hnc := Set.ncard_image_of_injective (ch7PullM1 n r (by omega) (Subtype.val '' I))
          emb.injective
        rw [himg] at hnc
        rw [hnc, hpull]
        exact hcard'
      exact (ch7_nonEF_indep_of_ncard_le hn hnr hMwM hG_li havoid0 havoid1 hy
        (hI_R.trans hR_sub) hcardI).mpr hM1
  refine ⟨hN_rep, hN_fin, hN_rank, hCH, hN_swap, hN'_swap, hN'_not_kin,
    hM1_iso_restrict N rfl (fun _ _ ↦ Iff.rfl),
    hM1_iso_restrict N' (Matroid.relax_ground N H₀ef) fun I hIR ↦ ?_⟩
  rw [hH₀_CH.relax_indep_iff, or_iff_left]
  intro heq
  have he_mem : e ∈ excludedMinorPart n r ⟨0, by omega⟩ ∪ {e, f} := Or.inr (Or.inl rfl)
  rw [← heq] at he_mem
  exact excludedMinorE_notMem_nonEF n r (hR_sub (hIR he_mem))

/-- Existence of all Chapter 7 placement vectors `wM, G, y, p, p', e_vec, f_vec` over any
infinite field `K` and rank-`r` matroid `M₁` partitioned into two independent hyperplanes. -/
theorem exists_ch7Vectors {K : Type*} [Field K] [Infinite K] {n r : ℕ} (hn : 5 ≤ n) (hnr : n ≤ r)
    {M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))} [M₁.Finite]
    (hrank : M₁.rank = r) (hrep : M₁.IsRepresentableOver K)
    (hH0_hyp : M₁.IsHyperplane (Set.range Sum.inl))
    (hH1_hyp : M₁.IsHyperplane (Set.range Sum.inr))
    (hH0_ind : M₁.Indep (Set.range Sum.inl))
    (hH1_ind : M₁.Indep (Set.range Sum.inr)) :
    ∃ (S_M P₀ P₁ : Submodule K (Fin (r + 1) → K))
      (wM : Fin (r - 1) ⊕ Fin (r - 1) → (Fin (r + 1) → K))
      (G : Fin n ⊕ Fin (r - n + 1) → (Fin (r + 1) → K))
      (y : Fin ((n - 2) * (r - 1)) → (Fin (r + 1) → K))
      (p p' e_vec f_vec : Fin (r + 1) → K),
      M₁ = Matroid.vectorMatroid K wM Set.univ ∧
      Set.range wM ⊆ S_M ∧
      Module.finrank K ↥S_M = r ∧
      span K (Set.range wM) = S_M ∧
      P₀ = span K (wM '' Set.range Sum.inl) ∧
      P₁ = span K (wM '' Set.range Sum.inr) ∧
      P₀ ≤ S_M ∧ P₁ ≤ S_M ∧
      Module.finrank K ↥P₀ = r - 1 ∧
      Module.finrank K ↥P₁ = r - 1 ∧
      P₀ ⊔ P₁ = S_M ∧
      Module.finrank K ↥(P₀ ⊓ P₁) = r - 2 ∧
      (∀ j, wM (Sum.inr j) ∉ P₀) ∧
      (∀ j, wM (Sum.inl j) ∉ P₁) ∧
      LinearIndependent K G ∧
      span K (Set.range G) = ⊤ ∧
      G (Sum.inl ⟨0, by omega⟩) ∉ S_M ∧
      (∀ u, u ≠ Sum.inl ⟨0, by omega⟩ → G u ∈ S_M) ∧
      span K (G '' ch7ComplPair n r ⟨0, by omega⟩) = P₀ ∧
      span K (G '' ch7ComplPair n r ⟨n - 1, by omega⟩) = P₁ ∧
      (∀ (a : Fin (r - 1)) (k : Fin n), k.1 ≠ 0 →
        wM (Sum.inl a) ∉ span K (G '' ch7ComplPair n r k)) ∧
      (∀ (b : Fin (r - 1)) (k : Fin n), k.1 ≠ n - 1 →
        wM (Sum.inr b) ∉ span K (G '' ch7ComplPair n r k)) ∧
      (∀ b : Fin (r - n + 1), IsFreeIn (P₀ ⊓ P₁)
        (Set.range wM ∪ (fun j ↦ G (Sum.inr j)) '' {j : Fin (r - n + 1) | j < b})
        (G (Sum.inr b))) ∧
      (∀ q : Fin (n - 2) × Fin (r - 1),
        IsFreeIn (span K (G '' ch7ComplPair n r ⟨q.1.1 + 1, by omega⟩))
          (Set.range wM ∪ Set.range G ∪
            y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) q})
          (y (ch7LexEquiv n r (by omega) q))) ∧
      IsFreeIn (span K (G '' Set.range Sum.inr))
        (Set.range wM ∪ Set.range G ∪ Set.range y) p ∧
      IsFreeIn (⊤ : Submodule K (Fin (r + 1) → K))
        (insert p (Set.range wM ∪ Set.range G ∪ Set.range y)) p' ∧
      IsFreeIn (span K {p, p'})
        (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y))) e_vec ∧
      IsFreeIn (span K {p, p'})
        (insert e_vec (insert p' (insert p (Set.range wM ∪ Set.range G ∪ Set.range y))))
        f_vec := by
  have hr : 5 ≤ r := le_trans hn hnr
  obtain ⟨S_M, P₀, P₁, wM, hMwM, hwM_mem, hfin_SM, hspan_SM, hP0, hP1, hP0_le, hP1_le,
      hfin_P0, hfin_P1, hsup_eq, hfin_Q, hP0_not, hP1_not⟩ :=
    ch7_embed_M1 hr hrank hrep hH0_hyp hH1_hyp hH0_ind hH1_ind
  obtain ⟨G, hG_li, hG_span, hG_P0, hG_P1, havoid0, havoid1, hG_Q⟩ :=
    guide_basis_props hn hnr hfin_SM hspan_SM hP0 hP1 hP0_le hP1_le
      hfin_P0 hfin_P1 hfin_Q hP0_not hP1_not
  have hG_mem_SM : ∀ u, u ≠ Sum.inl ⟨0, by omega⟩ → G u ∈ S_M := fun u hu ↦ by
    have hu_in : u ∈ ch7ComplPair n r ⟨0, by omega⟩ ∪ ch7ComplPair n r ⟨n - 1, by omega⟩ := by
      by_contra hnot
      simp only [Set.mem_union, mem_ch7ComplPair_iff, not_or, not_and, not_not] at hnot
      rcases hnot with ⟨h1, h2⟩
      by_cases hu0 : u = Sum.inl ⟨0, by omega⟩
      · exact hu hu0
      · have hu1 := h1 hu0
        have hnext0 : ch7Next (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
          Fin.ext (by rw [ch7Next_val]; dsimp; exact Nat.mod_eq_of_lt (by omega))
        have hnextn : ch7Next (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext (by rw [ch7Next_val]; dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])
        have hne1 : u ≠ Sum.inl ⟨n - 1, by omega⟩ := fun heq ↦ by
          rw [heq, hnext0] at hu1
          have hv := congrArg Fin.val (Sum.inl.inj hu1)
          dsimp at hv; omega
        have h3 := h2 hne1
        rw [hnextn] at h3
        exact hu h3
    rcases hu_in with h1 | h2
    · exact hP0_le (hG_P0 ▸ subset_span ⟨u, h1, rfl⟩)
    · exact hP1_le (hG_P1 ▸ subset_span ⟨u, h2, rfl⟩)
  have hG0_not_SM : G (Sum.inl ⟨0, by omega⟩) ∉ S_M := fun hmem ↦ by
    have hsub : Set.range G ⊆ S_M := by
      rintro _ ⟨u, rfl⟩
      by_cases hu : u = Sum.inl ⟨0, by omega⟩
      · exact hu ▸ hmem
      · exact hG_mem_SM u hu
    have hle : (⊤ : Submodule K (Fin (r + 1) → K)) ≤ S_M := hG_span ▸ span_le.mpr hsub
    have hfr := Submodule.finrank_mono hle
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hfin_SM] at hfr
    omega
  let F₀_base : Set (Fin (r + 1) → K) := Set.range wM ∪ Set.range G
  have hF0_fin : F₀_base.Finite := (Set.finite_range wM).union (Set.finite_range G)
  let S_seq : Fin ((n - 2) * (r - 1)) → Submodule K (Fin (r + 1) → K) := fun m ↦
    span K (G '' ch7ComplPair n r ⟨((ch7LexEquiv n r (by omega)).symm m).1.1 + 1, by omega⟩)
  obtain ⟨y, hy0⟩ := exists_free_seq hF0_fin ((n - 2) * (r - 1)) S_seq
  have hy : ∀ q : Fin (n - 2) × Fin (r - 1),
      IsFreeIn (span K (G '' ch7ComplPair n r ⟨q.1.1 + 1, by omega⟩))
        (Set.range wM ∪ Set.range G ∪
          y '' {m : Fin ((n - 2) * (r - 1)) | m < ch7LexEquiv n r (by omega) q})
        (y (ch7LexEquiv n r (by omega) q)) := fun q ↦ by
    have h := hy0 (ch7LexEquiv n r (by omega) q)
    simpa [S_seq, F₀_base] using h
  let F₀ : Set (Fin (r + 1) → K) := Set.range wM ∪ Set.range G ∪ Set.range y
  have hF0'_fin : F₀.Finite := hF0_fin.union (Set.finite_range y)
  obtain ⟨p, hp⟩ := exists_isFreeIn (span K (G '' Set.range Sum.inr)) hF0'_fin
  obtain ⟨p', hp'⟩ := exists_isFreeIn (⊤ : Submodule K (Fin (r + 1) → K)) (hF0'_fin.insert p)
  obtain ⟨e_vec, he_vec⟩ := exists_isFreeIn (span K {p, p'}) ((hF0'_fin.insert p).insert p')
  obtain ⟨f_vec, hf_vec⟩ := exists_isFreeIn (span K {p, p'})
    (((hF0'_fin.insert p).insert p').insert e_vec)
  exact ⟨S_M, P₀, P₁, wM, G, y, p, p', e_vec, f_vec, hMwM, hwM_mem, hfin_SM, hspan_SM,
    hP0, hP1, hP0_le, hP1_le, hfin_P0, hfin_P1, hsup_eq, hfin_Q, hP0_not, hP1_not,
    hG_li, hG_span, hG0_not_SM, hG_mem_SM, hG_P0, hG_P1, havoid0, havoid1, hG_Q,
    hy, hp, hp', he_vec, hf_vec⟩

end BaseProps

end Papers.arxiv_1401_0500

