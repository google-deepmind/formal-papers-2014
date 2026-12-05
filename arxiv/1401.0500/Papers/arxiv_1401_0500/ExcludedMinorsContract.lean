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

/-!
# Chapter 7 Contraction Representability (`N' ／ {e}` and `N' ／ {f}`)

This module proves representability of `N' ／ {e}` and `N' ／ {f}` (`final2.tex:2057-2059`) in
Amanda Cameron's *"Kinser inequalities and related matroids"* inside
`namespace Papers.«arxiv-1401.0500»` unconditionally under standard Lean axioms, constructing an
explicit rank-`r` vector realization of `N' ／ {e}` via Steinitz exchange on sequential free
placements (without assuming `H_0` is freely placed in `S_M`) and transferring to `N' ／ {f}` via
clonality of `{e, f}`.
-/

public section

namespace Papers.arxiv_1401_0500

open Set Function Submodule
open scoped Matroid

/-! ### Steinitz-Exchange Helpers for Sequential Free Placement -/

section SteinitzHelpers

private lemma free_seq_notMem_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {r : ℕ} (hr : 2 ≤ r) (hfinV : Module.finrank K V = r)
    {F₀ : Set V} {y : Fin (r - 2) → V}
    (hy : ∀ j : Fin (r - 2), IsFreeIn (⊤ : Submodule K V) (F₀ ∪ y '' {i | i < j}) (y j))
    {B : Set V} (hB_sub : B ⊆ F₀) (hB_fin : B.Finite)
    {S : Finset (Fin (r - 2))} {j_miss : Fin (r - 2)} (hj_not : j_miss ∉ S)
    (hcard : B.ncard + S.card ≤ r - 1) :
    y j_miss ∉ span K (B ∪ y '' (S : Set (Fin (r - 2)))) := by
  classical
  have haux : ∀ m : ℕ, ∀ T : Finset (Fin (r - 2)),
      (T.filter fun j ↦ j_miss < j).card = m → j_miss ∉ T → B.ncard + T.card ≤ r - 1 →
      y j_miss ∉ span K (B ∪ y '' (T : Set (Fin (r - 2)))) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro T hm hj_nT hcardT hmem
      let Tgt := T.filter fun j ↦ j_miss < j
      by_cases hgt : Tgt = ∅
      · have hsub : B ∪ y '' (T : Set (Fin (r - 2))) ⊆ F₀ ∪ y '' {i | i < j_miss} := by
          rintro _ (hvB | ⟨j, hjT, rfl⟩)
          · exact Or.inl (hB_sub hvB)
          · have hnotlt : ¬ j_miss < j := fun hlt ↦ by
              have hmem_gt : j ∈ Tgt := Finset.mem_filter.mpr ⟨hjT, hlt⟩
              rw [hgt] at hmem_gt
              exact Finset.notMem_empty j hmem_gt
            have hjne : j ≠ j_miss := fun h ↦ hj_nT (h ▸ hjT)
            exact Or.inr ⟨j, lt_of_le_of_ne (not_lt.mp hnotlt) hjne, rfl⟩
        have htop_le := (hy j_miss).le_span_of_mem_span hsub hmem
        have hfr := Submodule.finrank_mono htop_le
        have hfr_le : Module.finrank K ↥(span K (B ∪ y '' (T : Set (Fin (r - 2))))) ≤
            B.ncard + T.card := by
          have h1 := finrank_span_le_ncard (R := K) (B ∪ y '' (T : Set (Fin (r - 2))))
            (hB_fin.union ((Set.toFinite _).image y))
          have h2 := Set.ncard_union_le B (y '' (T : Set (Fin (r - 2))))
          have h3 := Set.ncard_image_le (f := y) (Set.toFinite (T : Set (Fin (r - 2))))
          rw [Set.ncard_coe_finset] at h3
          omega
        rw [finrank_top, hfinV] at hfr
        omega
      · obtain ⟨j_max, hj_gt, hj_max⟩ := Finset.exists_max_image Tgt (fun j ↦ j.1)
          (Finset.nonempty_iff_ne_empty.mpr hgt)
        have hj_mem : j_max ∈ T := (Finset.mem_filter.mp hj_gt).1
        have hj_lt : j_miss < j_max := (Finset.mem_filter.mp hj_gt).2
        let T' := T.erase j_max
        have hT'_sub : T' ⊆ T := Finset.erase_subset j_max T
        have hj_nT' : j_miss ∉ T' := fun h ↦ hj_nT (hT'_sub h)
        have hm' : (T'.filter fun j ↦ j_miss < j).card < m := by
          rw [← hm]
          have hfilt_eq : T'.filter (fun j ↦ j_miss < j) = Tgt.erase j_max := by
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, T', Tgt]; tauto
          rw [hfilt_eq]
          exact Finset.card_erase_lt_of_mem hj_gt
        have hT'_card : T'.card + 1 = T.card := Finset.card_erase_add_one hj_mem
        have hcardT' : B.ncard + T'.card ≤ r - 1 := by omega
        have hnot_T' : y j_miss ∉ span K (B ∪ y '' (T' : Set (Fin (r - 2)))) :=
          ih _ hm' T' rfl hj_nT' hcardT'
        have heq_ins : B ∪ y '' (T : Set (Fin (r - 2))) =
            insert (y j_max) (B ∪ y '' (T' : Set (Fin (r - 2)))) := by
          have hT_eq : (T : Set (Fin (r - 2))) = insert j_max (T' : Set (Fin (r - 2))) := by
            rw [← Finset.coe_insert, Finset.insert_erase hj_mem]
          rw [hT_eq, Set.image_insert_eq, Set.union_insert]
        rw [heq_ins] at hmem
        have hjmax_mem := mem_span_insert_exchange hmem hnot_T'
        have hsub_max : insert (y j_miss) (B ∪ y '' (T' : Set (Fin (r - 2)))) ⊆
            F₀ ∪ y '' {i | i < j_max} := by
          rintro _ (rfl | hvB | ⟨j, hjT', rfl⟩)
          · exact Or.inr ⟨j_miss, hj_lt, rfl⟩
          · exact Or.inl (hB_sub hvB)
          · have hjT : j ∈ T := hT'_sub hjT'
            have hj_ne : j ≠ j_max := (Finset.mem_erase.mp hjT').1
            by_cases hjm : j_miss < j
            · have hj_gt' : j ∈ Tgt := Finset.mem_filter.mpr ⟨hjT, hjm⟩
              exact Or.inr ⟨j, lt_of_le_of_ne (hj_max j hj_gt') (Fin.val_ne_of_ne hj_ne), rfl⟩
            · exact Or.inr ⟨j, lt_of_le_of_lt (not_lt.mp hjm) hj_lt, rfl⟩
        have htop_le := (hy j_max).le_span_of_mem_span hsub_max hjmax_mem
        have hfr := Submodule.finrank_mono htop_le
        have hfr_le : Module.finrank K
            ↥(span K (insert (y j_miss) (B ∪ y '' (T' : Set (Fin (r - 2)))))) ≤
            1 + B.ncard + T'.card := by
          have h1 := finrank_span_le_ncard (R := K)
            (insert (y j_miss) (B ∪ y '' (T' : Set (Fin (r - 2)))))
            ((hB_fin.union ((Set.toFinite _).image y)).insert (y j_miss))
          have h2 := Set.ncard_insert_le (y j_miss) (B ∪ y '' (T' : Set (Fin (r - 2))))
          have h3 := Set.ncard_union_le B (y '' (T' : Set (Fin (r - 2))))
          have h4 := Set.ncard_image_le (f := y) (Set.toFinite (T' : Set (Fin (r - 2))))
          rw [Set.ncard_coe_finset] at h4
          omega
        have hc_eq : T'.card + 1 = T.card := Finset.card_erase_add_one hj_mem
        rw [finrank_top, hfinV] at hfr
        omega
  exact haux _ S rfl hj_not hcard

private lemma free_seq_avoid_elt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {r : ℕ} (hr : 2 ≤ r) (hfinV : Module.finrank K V = r)
    {F₀ : Set V} {y : Fin (r - 2) → V}
    (hy : ∀ j : Fin (r - 2), IsFreeIn (⊤ : Submodule K V) (F₀ ∪ y '' {i | i < j}) (y j))
    {q : V} (hqF : q ∈ F₀)
    {B : Set V} (hB_sub : B ⊆ F₀) (hB_fin : B.Finite) (hq_not : q ∉ span K B)
    {S : Finset (Fin (r - 2))} (hcard : B.ncard + S.card ≤ r - 1) :
    q ∉ span K (B ∪ y '' (S : Set (Fin (r - 2)))) := by
  classical
  have haux : ∀ m : ℕ, ∀ T : Finset (Fin (r - 2)), T.card = m → B.ncard + T.card ≤ r - 1 →
      q ∉ span K (B ∪ y '' (T : Set (Fin (r - 2)))) := by
    intro m
    induction m with
    | zero =>
      intro T hm _ hmem
      have hT : T = ∅ := Finset.card_eq_zero.mp hm
      subst hT
      simp only [Finset.coe_empty, Set.image_empty, Set.union_empty] at hmem
      exact hq_not hmem
    | succ m ih =>
      intro T hm hcardT hmem
      obtain ⟨j_max, hj_mem, hj_max⟩ := Finset.exists_max_image T (fun j ↦ j.1)
        (Finset.card_pos.mp (by omega))
      let T' := T.erase j_max
      have hT'_card : T'.card + 1 = T.card := Finset.card_erase_add_one hj_mem
      have hm' : T'.card = m := by omega
      have hnot_T' : q ∉ span K (B ∪ y '' (T' : Set (Fin (r - 2)))) :=
        ih T' hm' (by omega)
      have heq_ins : B ∪ y '' (T : Set (Fin (r - 2))) =
          insert (y j_max) (B ∪ y '' (T' : Set (Fin (r - 2)))) := by
        have hT_eq : (T : Set (Fin (r - 2))) = insert j_max (T' : Set (Fin (r - 2))) := by
          rw [← Finset.coe_insert, Finset.insert_erase hj_mem]
        rw [hT_eq, Set.image_insert_eq, Set.union_insert]
      rw [heq_ins] at hmem
      have hjmax_mem := mem_span_insert_exchange hmem hnot_T'
      have hsub_max : insert q (B ∪ y '' (T' : Set (Fin (r - 2)))) ⊆
          F₀ ∪ y '' {i | i < j_max} := by
        rintro _ (rfl | hvB | ⟨j, hjT', rfl⟩)
        · exact Or.inl hqF
        · exact Or.inl (hB_sub hvB)
        · have hjT : j ∈ T := Finset.erase_subset _ _ hjT'
          have hj_ne : j ≠ j_max := (Finset.mem_erase.mp hjT').1
          exact Or.inr ⟨j, lt_of_le_of_ne (hj_max j hjT) (Fin.val_ne_of_ne hj_ne), rfl⟩
      have htop_le := (hy j_max).le_span_of_mem_span hsub_max hjmax_mem
      have hfr := Submodule.finrank_mono htop_le
      have hfr_le : Module.finrank K
          ↥(span K (insert q (B ∪ y '' (T' : Set (Fin (r - 2)))))) ≤ 1 + B.ncard + T'.card := by
        have h1 := finrank_span_le_ncard (R := K)
          (insert q (B ∪ y '' (T' : Set (Fin (r - 2)))))
          ((hB_fin.union ((Set.toFinite _).image y)).insert q)
        have h2 := Set.ncard_insert_le q (B ∪ y '' (T' : Set (Fin (r - 2))))
        have h3 := Set.ncard_union_le B (y '' (T' : Set (Fin (r - 2))))
        have h4 := Set.ncard_image_le (f := y) (Set.toFinite (T' : Set (Fin (r - 2))))
        rw [Set.ncard_coe_finset] at h4
        omega
      rw [finrank_top, hfinV] at hfr
      omega
  exact haux S.card S rfl hcard

end SteinitzHelpers

/-! ### Contraction Representability: `N' ／ {e}` and `N' ／ {f}` (`final2.tex:2057-2059`) -/

section ContractionRepresentability

private lemma exists_ch7ContractY {K V : Type*} [Field K] [Infinite K] [AddCommGroup V]
    [Module K V] {r : ℕ} (hr : 2 ≤ r) {F₀ : Set V} (hF₀ : F₀.Finite)
    (q_f : V) (m : ℕ) :
    ∃ yFam : Fin m → Fin (r - 1) → V, ∀ k : Fin m,
      let F_prev := insert q_f F₀ ∪ ⋃ (k' : Fin m) (_ : k' < k), Set.range (yFam k')
      (∀ j : Fin (r - 2),
        IsFreeIn (⊤ : Submodule K V)
          (F_prev ∪ (fun t : Fin (r - 2) ↦ yFam k ⟨t.1, by omega⟩) '' {i | i < j})
          (yFam k ⟨j.1, by omega⟩)) ∧
      IsFreeIn (span K (insert q_f ((fun t : Fin (r - 2) ↦ yFam k ⟨t.1, by omega⟩) '' Set.univ)))
        (F_prev ∪ Set.range (fun t : Fin (r - 2) ↦ yFam k ⟨t.1, by omega⟩))
        (yFam k ⟨r - 2, by omega⟩) := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, fun k ↦ k.elim0⟩
  | succ m ih =>
    obtain ⟨y₀, hy₀⟩ := ih
    let F_top : Set V := insert q_f F₀ ∪ ⋃ k' : Fin m, Set.range (y₀ k')
    have hF_top : F_top.Finite :=
      (hF₀.insert q_f).union (Set.finite_iUnion fun k' ↦ Set.finite_range (y₀ k'))
    obtain ⟨y_init, hy_init⟩ := exists_free_seq hF_top (r - 2) (fun _ ↦ (⊤ : Submodule K V))
    have hF_last : (F_top ∪ Set.range y_init).Finite := hF_top.union (Set.finite_range y_init)
    obtain ⟨y_last, hy_last⟩ := exists_isFreeIn (span K (insert q_f (Set.range y_init))) hF_last
    let y_cur : Fin (r - 1) → V := fun t ↦
      if ht : t.1 < r - 2 then y_init ⟨t.1, ht⟩ else y_last
    have hy_cur_lt : (fun t : Fin (r - 2) ↦ y_cur ⟨t.1, by omega⟩) = y_init :=
      funext fun t ↦ by simp [y_cur, t.2]
    have hy_cur_last : y_cur ⟨r - 2, by omega⟩ = y_last := by simp [y_cur]
    refine ⟨Fin.snoc y₀ y_cur, fun k ↦ ?_⟩
    by_cases hk : k = Fin.last m
    · subst hk
      have hF_eq : (insert q_f F₀ ∪ ⋃ (k' : Fin (m + 1)) (_ : k' < Fin.last m),
          Set.range (Fin.snoc (α := fun _ ↦ Fin (r - 1) → V) y₀ y_cur k')) = F_top := by
        congr 1
        ext v
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨k', hk', a, rfl⟩
          have hk'm : k'.1 < m := hk'
          have h1 : k' = (⟨k'.1, hk'm⟩ : Fin m).castSucc := Fin.ext rfl
          have hcast : Fin.snoc (α := fun _ ↦ Fin (r - 1) → V) y₀ y_cur k' =
              y₀ ⟨k'.1, hk'm⟩ := by
            simpa only [Fin.snoc_castSucc] using
              congrArg (Fin.snoc (α := fun _ ↦ Fin (r - 1) → V) y₀ y_cur) h1
          exact ⟨⟨k'.1, hk'm⟩, a, (congrFun hcast a).symm⟩
        · rintro ⟨k', a, rfl⟩
          exact ⟨k'.castSucc, Fin.castSucc_lt_last k', a, by simp⟩
      have hsnoc : Fin.snoc (α := fun _ ↦ Fin (r - 1) → V) y₀ y_cur (Fin.last m) = y_cur :=
        Fin.snoc_last _ _
      have hcur_j : ∀ j : Fin (r - 2), y_cur ⟨j.1, by omega⟩ = y_init j := fun j ↦ by
        simp [y_cur, j.2]
      rw [hF_eq, hsnoc]
      simp_rw [hcur_j, hy_cur_last]
      refine ⟨hy_init, ?_⟩
      simpa only [Set.image_univ] using hy_last
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      have hF_eq : (insert q_f F₀ ∪ ⋃ (k' : Fin (m + 1)) (_ : k' < i.castSucc),
          Set.range (Fin.snoc (α := fun _ ↦ Fin (r - 1) → V) y₀ y_cur k')) =
          (insert q_f F₀ ∪ ⋃ (k' : Fin m) (_ : k' < i), Set.range (y₀ k')) := by
        congr 1
        ext v
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨k', hk', a, rfl⟩
          have hk'm : k'.1 < i.1 := hk'
          have hk'_lt : k'.1 < m := lt_trans hk'm i.isLt
          have h1 : k' = (⟨k'.1, hk'_lt⟩ : Fin m).castSucc := Fin.ext rfl
          have hcast : Fin.snoc (α := fun _ ↦ Fin (r - 1) → V) y₀ y_cur k' =
              y₀ ⟨k'.1, hk'_lt⟩ := by
            simpa only [Fin.snoc_castSucc] using
              congrArg (Fin.snoc (α := fun _ ↦ Fin (r - 1) → V) y₀ y_cur) h1
          exact ⟨⟨k'.1, hk'_lt⟩, hk'm, a, (congrFun hcast a).symm⟩
        · rintro ⟨k', hk', a, rfl⟩
          exact ⟨k'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hk', a, by simp⟩
      simpa only [hF_eq, Fin.snoc_castSucc] using hy₀ i

private lemma ch7ContractQ_mid_part_image {W : Type*} {n r : ℕ} (hr : 2 ≤ r)
    (q : ExcludedMinorElem n r → W) (yFam : Fin (n - 2) → Fin (r - 1) → W)
    (k : Fin (n - 2))
    (hq_mid : ∀ j : Fin (r - 1), q (Sum.inl (⟨k.1 + 1, by omega⟩, j)) = yFam k j) :
    q '' excludedMinorPart n r ⟨k.1 + 1, by omega⟩ =
      insert (yFam k ⟨r - 2, by omega⟩)
        ((fun t : Fin (r - 2) ↦ yFam k ⟨t.1, by omega⟩) '' Set.univ) := by
  ext v
  simp only [Set.mem_image, mem_excludedMinorPart_iff, Set.mem_insert_iff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    by_cases hj : j.1 < r - 2
    · right
      refine ⟨⟨j.1, hj⟩, ?_⟩
      have hjeq : (⟨j.1, by omega⟩ : Fin (r - 1)) = j := Fin.ext rfl
      rw [hjeq, hq_mid j]
    · left
      have hjlt := j.isLt
      have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hjeq, hq_mid ⟨r - 2, by omega⟩]
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨_, ⟨⟨r - 2, by omega⟩, rfl⟩, hq_mid ⟨r - 2, by omega⟩⟩
    · exact ⟨_, ⟨⟨j.1, by omega⟩, rfl⟩, hq_mid ⟨j.1, by omega⟩⟩

private def ch7ContractMidPref (n r : ℕ) (hn : 5 ≤ n) (m : ℕ) : Set (ExcludedMinorElem n r) :=
  Set.range (ch7EmbedM1 n r (by omega)) ∪
    {x | ∃ (k : Fin (n - 2)) (j : Fin (r - 1)),
      k.1 < m ∧ Sum.inl (⟨k.1 + 1, by omega⟩, j) = x}

private lemma ch7ContractQ_decom {W : Type*} {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r)
    {m : ℕ} (hm : m < n - 2) (q : ExcludedMinorElem n r → W) (y_k : Fin (r - 1) → W)
    (hq_k1 : ∀ j : Fin (r - 1), q (Sum.inl (⟨m + 1, by omega⟩, j)) = y_k j)
    (A₀ : Set (ExcludedMinorElem n r)) [DecidablePred (· ∈ A₀)]
    (hA₀ : A₀ ⊆ ch7ContractMidPref n r hn (m + 1)) :
    let k1 : Fin n := ⟨m + 1, by omega⟩
    let B₀ := A₀ \ excludedMinorPart n r k1
    let S := Finset.univ.filter fun j : Fin (r - 2) ↦
      Sum.inl (k1, (⟨j.1, by omega⟩ : Fin (r - 1))) ∈ A₀
    let hasLast := Sum.inl (k1, (⟨r - 2, by omega⟩ : Fin (r - 1))) ∈ A₀
    let y_init : Fin (r - 2) → W := fun t ↦ y_k ⟨t.1, by omega⟩
    let y_last : W := y_k ⟨r - 2, by omega⟩
    B₀ ⊆ ch7ContractMidPref n r hn m ∧
    ch7PullM1 n r (by omega) B₀ = ch7PullM1 n r (by omega) A₀ ∧
    q '' (A₀ ∩ excludedMinorPart n r k1) =
      (if hasLast then insert y_last (y_init '' (S : Set (Fin (r - 2))))
      else y_init '' (S : Set (Fin (r - 2)))) ∧
    A₀.ncard = B₀.ncard + S.card + (if hasLast then 1 else 0) := by
  let k1 : Fin n := ⟨m + 1, by omega⟩
  let B₀ := A₀ \ excludedMinorPart n r k1
  let S := Finset.univ.filter fun j : Fin (r - 2) ↦
    Sum.inl (k1, (⟨j.1, by omega⟩ : Fin (r - 1))) ∈ A₀
  let hasLast := Sum.inl (k1, (⟨r - 2, by omega⟩ : Fin (r - 1))) ∈ A₀
  let y_init : Fin (r - 2) → W := fun t ↦ y_k ⟨t.1, by omega⟩
  let y_last : W := y_k ⟨r - 2, by omega⟩
  have hB₀_sub : B₀ ⊆ ch7ContractMidPref n r hn m := fun z ⟨hzA, hznHk⟩ ↦ by
    rcases hA₀ hzA with h1 | ⟨k', j, hk', rfl⟩
    · exact Or.inl h1
    · have hk'_ne : k'.1 ≠ m := fun heq ↦
        hznHk (mem_excludedMinorPart_iff.mpr ⟨j, by
          change Sum.inl (⟨k'.1 + 1, by omega⟩, j) = Sum.inl (k1, j)
          simp [k1, heq]⟩)
      exact Or.inr ⟨k', j, lt_of_le_of_ne (Nat.lt_succ_iff.mp hk') hk'_ne, rfl⟩
  have hpull_eq : ch7PullM1 n r (by omega) B₀ = ch7PullM1 n r (by omega) A₀ := by
    ext u
    simp only [mem_ch7PullM1_iff, B₀, Set.mem_sdiff]
    refine ⟨(·.1), fun hu ↦ ⟨hu, fun hmem ↦ ?_⟩⟩
    obtain ⟨j, hj⟩ := mem_excludedMinorPart_iff.mp hmem
    rcases u with a | b
    · rw [ch7EmbedM1_inl] at hj
      have hv := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.1.1) (Sum.inl.inj hj)
      dsimp [k1] at hv; omega
    · rw [ch7EmbedM1_inr] at hj
      have hv := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.1.1) (Sum.inl.inj hj)
      dsimp [k1] at hv; omega
  have heq_part : q '' (A₀ ∩ excludedMinorPart n r k1) =
      (if hasLast then insert y_last (y_init '' (S : Set (Fin (r - 2))))
      else y_init '' (S : Set (Fin (r - 2)))) := by
    split_ifs with hl
    · ext v; simp only [Set.mem_image, Set.mem_inter_iff, mem_excludedMinorPart_iff,
        Set.mem_insert_iff, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨hzA, j, rfl⟩, rfl⟩
        by_cases hj : j.1 < r - 2
        · right; exact ⟨⟨j.1, hj⟩, hzA, (hq_k1 ⟨j.1, by omega⟩).symm⟩
        · have hjlt := j.isLt
          have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          left; rw [hjeq]; exact hq_k1 ⟨r - 2, by omega⟩
      · rintro (rfl | ⟨j, hjA, rfl⟩)
        · exact ⟨_, ⟨hl, ⟨r - 2, by omega⟩, rfl⟩, hq_k1 ⟨r - 2, by omega⟩⟩
        · exact ⟨_, ⟨hjA, ⟨j.1, by omega⟩, rfl⟩, hq_k1 ⟨j.1, by omega⟩⟩
    · ext v; simp only [Set.mem_image, Set.mem_inter_iff, mem_excludedMinorPart_iff,
        Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨hzA, j, rfl⟩, rfl⟩
        by_cases hj : j.1 < r - 2
        · exact ⟨⟨j.1, hj⟩, hzA, (hq_k1 ⟨j.1, by omega⟩).symm⟩
        · have hjlt := j.isLt
          have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq] at hzA; exact absurd hzA hl
      · rintro ⟨j, hjA, rfl⟩
        exact ⟨_, ⟨hjA, ⟨j.1, by omega⟩, rfl⟩, hq_k1 ⟨j.1, by omega⟩⟩
  have hcard_eq : A₀.ncard = B₀.ncard + S.card + (if hasLast then 1 else 0) := by
    let f_S : Fin (r - 2) → ExcludedMinorElem n r := fun j ↦ Sum.inl (k1, ⟨j.1, by omega⟩)
    have hf_S_inj : Injective f_S := fun a b h ↦ by
      have h1 := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.2.1) (Sum.inl.inj h)
      exact Fin.ext h1
    have hA_part : A₀ ∩ excludedMinorPart n r k1 =
        if hasLast then insert (Sum.inl (k1, ⟨r - 2, by omega⟩)) (f_S '' (S : Set _))
        else f_S '' (S : Set _) := by
      split_ifs with hl
      · ext z; simp only [Set.mem_inter_iff, mem_excludedMinorPart_iff, Set.mem_insert_iff,
          Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzA, j, rfl⟩
          by_cases hj : j.1 < r - 2
          · right; exact ⟨⟨j.1, hj⟩, hzA, rfl⟩
          · have hjlt := j.isLt
            have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            left; rw [hjeq]
        · rintro (rfl | ⟨j, hjA, rfl⟩)
          · exact ⟨hl, ⟨r - 2, by omega⟩, rfl⟩
          · exact ⟨hjA, ⟨j.1, by omega⟩, rfl⟩
      · ext z; simp only [Set.mem_inter_iff, mem_excludedMinorPart_iff, Set.mem_image,
          Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzA, j, rfl⟩
          by_cases hj : j.1 < r - 2
          · exact ⟨⟨j.1, hj⟩, hzA, rfl⟩
          · have hjlt := j.isLt
            have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hjeq] at hzA; exact absurd hzA hl
        · rintro ⟨j, hjA, rfl⟩
          exact ⟨hjA, ⟨j.1, by omega⟩, rfl⟩
    have hlast_not : Sum.inl (k1, ⟨r - 2, by omega⟩) ∉ f_S '' (S : Set (Fin (r - 2))) := by
      rintro ⟨j, _, h⟩
      have h1 := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.2.1) (Sum.inl.inj h)
      dsimp [f_S] at h1; omega
    have hpart_card : (A₀ ∩ excludedMinorPart n r k1).ncard =
        S.card + (if hasLast then 1 else 0) := by
      rw [hA_part]
      split_ifs
      · rw [Set.ncard_insert_of_notMem hlast_not (Set.toFinite _),
          Set.ncard_image_of_injective _ hf_S_inj, Set.ncard_coe_finset]
      · rw [Set.ncard_image_of_injective _ hf_S_inj, Set.ncard_coe_finset]; omega
    have hdisj : Disjoint B₀ (A₀ ∩ excludedMinorPart n r k1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hu : B₀ ∪ (A₀ ∩ excludedMinorPart n r k1) = A₀ := Set.sdiff_union_inter A₀ _
    rw [← hu, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hpart_card]
    omega
  exact ⟨hB₀_sub, hpull_eq, heq_part, hcard_eq⟩

private lemma ch7ContractQ_step_qf {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] {n r : ℕ} (hn : 5 ≤ n) (hr : 5 ≤ r) (hfinW : Module.finrank K W = r)
    {m : ℕ} (hm : m < n - 2) (q : ExcludedMinorElem n r → W) (q_f : W) (F_prev : Set W)
    (hqf_Fprev : q_f ∈ F_prev) (y_k : Fin (r - 1) → W)
    (hy_init : ∀ j : Fin (r - 2),
      IsFreeIn (⊤ : Submodule K W)
        (F_prev ∪ (fun t : Fin (r - 2) ↦ y_k ⟨t.1, by omega⟩) '' {i | i < j})
        (y_k ⟨j.1, by omega⟩))
    (hy_last :
      IsFreeIn (span K (insert q_f ((fun t : Fin (r - 2) ↦ y_k ⟨t.1, by omega⟩) '' Set.univ)))
        (F_prev ∪ Set.range (fun t : Fin (r - 2) ↦ y_k ⟨t.1, by omega⟩))
        (y_k ⟨r - 2, by omega⟩))
    (hF_prev_sub : ∀ A : Set (ExcludedMinorElem n r),
      A ⊆ ch7ContractMidPref n r hn m → q '' A ⊆ F_prev)
    (ih2 : ∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ ch7ContractMidPref n r hn m →
      A₀.ncard ≤ r - 1 → q_f ∈ span K (q '' A₀) →
      A₀ = excludedMinorPart n r ⟨n - 1, by omega⟩ ∨
        ∃ k' : Fin (n - 2), k'.1 < m ∧ A₀ = excludedMinorPart n r ⟨k'.1 + 1, by omega⟩)
    (hq_k1 : ∀ j : Fin (r - 1), q (Sum.inl (⟨m + 1, by omega⟩, j)) = y_k j)
    {A₀ : Set (ExcludedMinorElem n r)} (hA₀ : A₀ ⊆ ch7ContractMidPref n r hn (m + 1))
    (hcard : A₀.ncard ≤ r - 1) (hmem : q_f ∈ span K (q '' A₀)) :
    A₀ = excludedMinorPart n r ⟨n - 1, by omega⟩ ∨
      ∃ k' : Fin (n - 2), k'.1 < m + 1 ∧ A₀ = excludedMinorPart n r ⟨k'.1 + 1, by omega⟩ := by
  classical
  let k : Fin (n - 2) := ⟨m, hm⟩
  let k1 : Fin n := ⟨m + 1, by omega⟩
  let y_init : Fin (r - 2) → W := fun t ↦ y_k ⟨t.1, by omega⟩
  let y_last : W := y_k ⟨r - 2, by omega⟩
  obtain ⟨hB₀_sub, _, heq_part, hcard_eq⟩ :=
    ch7ContractQ_decom hn (by omega) hm q y_k hq_k1 A₀ hA₀
  let B₀ := A₀ \ excludedMinorPart n r k1
  let S := Finset.univ.filter fun j : Fin (r - 2) ↦
    Sum.inl (k1, (⟨j.1, by omega⟩ : Fin (r - 1))) ∈ A₀
  let hasLast := Sum.inl (k1, (⟨r - 2, by omega⟩ : Fin (r - 1))) ∈ A₀
  change q '' (A₀ ∩ excludedMinorPart n r k1) =
    (if hasLast then insert y_last (y_init '' (S : Set (Fin (r - 2))))
    else y_init '' (S : Set (Fin (r - 2)))) at heq_part
  change A₀.ncard = B₀.ncard + S.card + (if hasLast then 1 else 0) at hcard_eq
  have hB₀_img : q '' B₀ ⊆ F_prev := hF_prev_sub B₀ hB₀_sub
  have hA₀_split : q '' A₀ = q '' B₀ ∪ q '' (A₀ ∩ excludedMinorPart n r k1) := by
    rw [← Set.image_union, Set.sdiff_union_inter]
  rw [hA₀_split, heq_part] at hmem
  by_cases hl : hasLast
  · have hite : (if hasLast then insert y_last (y_init '' (S : Set (Fin (r - 2))))
        else y_init '' (S : Set (Fin (r - 2)))) =
        insert y_last (y_init '' (S : Set (Fin (r - 2)))) := by
      simp only [hl, ↓reduceIte]
    have hite_c : (if hasLast then 1 else 0) = 1 := by
      simp only [hl, ↓reduceIte]
    rw [hite, Set.union_insert] at hmem
    rw [hite_c] at hcard_eq
    have hB₀_card : B₀.ncard + S.card ≤ r - 2 := by omega
    have hqf_not_B : q_f ∉ span K (q '' B₀) := fun hq_B ↦ by
      rcases ih2 B₀ hB₀_sub (by omega) hq_B with hpart | ⟨k', _, hpart⟩ <;>
        (have hc := congrArg Set.ncard hpart; rw [excludedMinorPart_ncard] at hc; omega)
    have hcard_BS : (q '' B₀).ncard + S.card ≤ r - 1 := by
      have h1 := Set.ncard_image_le (f := q) (Set.toFinite B₀)
      omega
    have hqf_not_BS : q_f ∉ span K (q '' B₀ ∪ y_init '' (S : Set (Fin (r - 2)))) :=
      free_seq_avoid_elt (by omega) hfinW hy_init hqf_Fprev hB₀_img
        (Set.toFinite _) hqf_not_B hcard_BS
    have hylast_mem := mem_span_insert_exchange hmem hqf_not_BS
    have hsub_last : insert q_f (q '' B₀ ∪ y_init '' (S : Set (Fin (r - 2)))) ⊆
        F_prev ∪ Set.range y_init := by
      rintro _ (rfl | hv | ⟨j, _, rfl⟩)
      · exact Or.inl hqf_Fprev
      · exact Or.inl (hB₀_img hv)
      · exact Or.inr ⟨j, rfl⟩
    have hT_le := hy_last.le_span_of_mem_span hsub_last hylast_mem
    by_cases hSuniv : S = Finset.univ
    · have hSu : S.card = r - 2 := by rw [hSuniv, Finset.card_univ, Fintype.card_fin]
      have hB₀_empty : B₀ = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite B₀)).mp (by omega)
      refine Or.inr ⟨k, Nat.lt_succ_self m, ?_⟩
      ext z
      constructor
      · intro hzA
        by_contra hzk
        have hmem_B : z ∈ B₀ := ⟨hzA, hzk⟩
        rw [hB₀_empty] at hmem_B
        exact hmem_B
      · intro hzk
        obtain ⟨j, rfl⟩ := mem_excludedMinorPart_iff.mp hzk
        by_cases hj : j.1 < r - 2
        · have hjS : (⟨j.1, hj⟩ : Fin (r - 2)) ∈ S := by
            rw [hSuniv]; exact Finset.mem_univ _
          exact (Finset.mem_filter.mp hjS).2
        · have hjlt := j.isLt
          have hj_eq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]; exact hl
    · obtain ⟨j_miss, hj_nS⟩ : ∃ j_miss : Fin (r - 2), j_miss ∉ S := by
        by_contra hall
        push Not at hall
        exact hSuniv (Finset.eq_univ_iff_forall.mpr hall)
      have hj_mem : y_init j_miss ∈
          span K (insert q_f (q '' B₀) ∪ y_init '' (S : Set (Fin (r - 2)))) := by
        have h1 : insert q_f (q '' B₀) ∪ y_init '' (S : Set (Fin (r - 2))) =
            insert q_f (q '' B₀ ∪ y_init '' (S : Set (Fin (r - 2)))) := by
          ext v; simp [or_assoc]
        rw [h1]
        exact hT_le (subset_span (Or.inr ⟨j_miss, Set.mem_univ _, rfl⟩))
      have hB'_sub : insert q_f (q '' B₀) ⊆ F_prev := Set.insert_subset hqf_Fprev hB₀_img
      have hcard'_le : (insert q_f (q '' B₀)).ncard + S.card ≤ r - 1 := by
        have h1 := Set.ncard_insert_le q_f (q '' B₀)
        have h2 := Set.ncard_image_le (f := q) (Set.toFinite B₀)
        omega
      exact absurd hj_mem (free_seq_notMem_span (by omega) hfinW hy_init hB'_sub
        (Set.toFinite _) hj_nS hcard'_le)
  · have hite : (if hasLast then insert y_last (y_init '' (S : Set (Fin (r - 2))))
        else y_init '' (S : Set (Fin (r - 2)))) =
        y_init '' (S : Set (Fin (r - 2))) := by
      simp only [hl, ↓reduceIte]
    have hite_c : (if hasLast then 1 else 0) = 0 := by
      simp only [hl, ↓reduceIte]
    rw [hite] at hmem
    rw [hite_c] at hcard_eq
    by_cases hSe : S = ∅
    · have hB₀_eq : A₀ = B₀ := by
        ext z
        refine ⟨fun hzA ↦ ⟨hzA, fun hzk ↦ ?_⟩, (·.1)⟩
        obtain ⟨j, rfl⟩ := mem_excludedMinorPart_iff.mp hzk
        by_cases hj : j.1 < r - 2
        · have hjS : (⟨j.1, hj⟩ : Fin (r - 2)) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA⟩
          rw [hSe] at hjS
          exact Finset.notMem_empty _ hjS
        · have hjlt := j.isLt
          have hj_eq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq] at hzA; exact hl hzA
      have hqf_B : q_f ∈ span K (q '' B₀) := by
        have h1 : S = ∅ := hSe
        have h2 : (S : Set (Fin (r - 2))) = ∅ := by rw [h1, Finset.coe_empty]
        rwa [h2, Set.image_empty, Set.union_empty] at hmem
      rcases ih2 B₀ hB₀_sub (by omega) hqf_B with hpart | ⟨k', hk', hpart⟩
      · exact Or.inl (hB₀_eq.trans hpart)
      · exact Or.inr ⟨k', Nat.lt_succ_of_lt hk', hB₀_eq.trans hpart⟩
    · have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSe)
      have hB₀_card : B₀.ncard ≤ r - 2 := by omega
      have hqf_not_B : q_f ∉ span K (q '' B₀) := fun hq_B ↦ by
        rcases ih2 B₀ hB₀_sub (by omega) hq_B with hpart | ⟨k', _, hpart⟩ <;>
          (have hc := congrArg Set.ncard hpart; rw [excludedMinorPart_ncard] at hc; omega)
      have hcard_BS : (q '' B₀).ncard + S.card ≤ r - 1 := by
        have h1 := Set.ncard_image_le (f := q) (Set.toFinite B₀)
        omega
      exact absurd hmem (free_seq_avoid_elt (by omega) hfinW hy_init
        hqf_Fprev hB₀_img (Set.toFinite _) hqf_not_B hcard_BS)

private lemma ch7ContractQ_indep_and_span {K W : Type*} [Field K] [Infinite K]
    [AddCommGroup W] [Module K W] [Module.Finite K W] {n r : ℕ}
    (hn : 5 ≤ n) (hr : 5 ≤ r) (hfinW : Module.finrank K W = r)
    {M₁ : Matroid (Fin (r - 1) ⊕ Fin (r - 1))}
    (hH1_hyp : M₁.IsHyperplane (Set.range Sum.inr))
    (hH1_ind : M₁.Indep (Set.range Sum.inr))
    {wM' : Fin (r - 1) ⊕ Fin (r - 1) → W}
    (hMwM' : M₁ = Matroid.vectorMatroid K wM' Set.univ) :
    ∃ (q_f : W) (q : ExcludedMinorElem n r → W),
      q (excludedMinorF n r) = q_f ∧
      (∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ excludedMinorNonEF n r → A₀.ncard ≤ r →
        (LinearIndepOn K q A₀ ↔ M₁.Indep (ch7PullM1 n r (by omega) A₀))) ∧
      (∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ excludedMinorNonEF n r → A₀.ncard ≤ r - 1 →
        (q_f ∈ span K (q '' A₀) ↔
          A₀ = excludedMinorPart n r ⟨n - 1, by omega⟩ ∨
            ∃ k : Fin (n - 2), A₀ = excludedMinorPart n r ⟨k.1 + 1, by omega⟩)) := by
  classical
  let P'₁ : Submodule K W := span K (wM' '' Set.range Sum.inr)
  have hfin_P'1 : Module.finrank K ↥P'₁ = r - 1 := by
    have hli : LinearIndepOn K wM' (Set.range Sum.inr) := by
      have h1 := hH1_ind
      rw [hMwM', Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _)]
        at h1
      exact h1
    let gInr : Fin (r - 1) → ↑(Set.range (Sum.inr : Fin (r - 1) → Fin (r - 1) ⊕ Fin (r - 1))) :=
      fun j ↦ ⟨Sum.inr j, j, rfl⟩
    have hgInr_inj : Injective gInr := fun a b h ↦ Sum.inr.inj (congrArg Subtype.val h)
    have hli' : LinearIndependent K (fun j : Fin (r - 1) ↦ wM' (Sum.inr j)) :=
      hli.comp gInr hgInr_inj
    have hP1_eq : P'₁ = span K (Set.range fun j : Fin (r - 1) ↦ wM' (Sum.inr j)) := by
      dsimp [P'₁]; rw [← Set.range_comp]; rfl
    rw [hP1_eq, finrank_span_eq_card hli', Fintype.card_fin]
  obtain ⟨q_f, hqf⟩ := exists_isFreeIn P'₁ (Set.finite_range wM')
  have hqf_ne : q_f ≠ 0 := fun hq0 ↦ by
    have hle := hqf.le_span_of_mem_span (A := ∅) (Set.empty_subset _) (hq0 ▸ Submodule.zero_mem _)
    have hfr := Submodule.finrank_mono hle
    rw [span_empty, finrank_bot, hfin_P'1] at hfr
    omega
  have hqf_mem_span_wM' : ∀ J' : Set (Fin (r - 1) ⊕ Fin (r - 1)), J'.ncard ≤ r - 1 →
      q_f ∈ span K (wM' '' J') → J' = Set.range Sum.inr := by
    intro J' hJ'card hmem
    have hP1_le := hqf.le_span_of_mem_span (Set.image_subset_range _ _) hmem
    have hfr_eq : Module.finrank K ↥(span K (wM' '' J')) = r - 1 := by
      have h1 := Submodule.finrank_mono hP1_le
      have h2 := finrank_span_le_card_subset K wM' (Set.toFinite J')
      rw [hfin_P'1] at h1
      omega
    have hspan_eq : span K (wM' '' J') = P'₁ :=
      Submodule.eq_of_le_of_finrank_eq hP1_le (by rw [hfin_P'1, hfr_eq]) |>.symm
    have hJ'_sub : J' ⊆ Set.range Sum.inr := fun u hu ↦ by
      have hu_mem : wM' u ∈ P'₁ := hspan_eq ▸ subset_span ⟨u, hu, rfl⟩
      have hu_cl : u ∈ M₁.closure (Set.range Sum.inr) := by
        rw [hMwM', Matroid.mem_vectorMatroid_closure_iff, and_iff_right (Set.mem_univ _),
          Set.inter_univ]
        exact hu_mem
      exact hH1_hyp.isFlat.closure ▸ hu_cl
    have hJ'_ge : (Set.range (Sum.inr : Fin (r - 1) → Fin (r - 1) ⊕ Fin (r - 1))).ncard ≤
        J'.ncard := by
      have h2 := finrank_span_le_card_subset K wM' (Set.toFinite J')
      rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
      omega
    exact Set.eq_of_subset_of_ncard_le hJ'_sub hJ'_ge (Set.toFinite _)
  obtain ⟨yFam, hyFam⟩ :=
    exists_ch7ContractY (K := K) (by omega : 2 ≤ r) (Set.finite_range wM') q_f (n - 2)
  let q : ExcludedMinorElem n r → W
    | Sum.inl (k, j) =>
      if hk0 : k.1 = 0 then wM' (Sum.inl j)
      else if hkl : k.1 = n - 1 then wM' (Sum.inr j)
      else yFam ⟨k.1 - 1, by omega⟩ j
    | Sum.inr false => 0
    | Sum.inr true => q_f
  have hq_emb : ∀ u : Fin (r - 1) ⊕ Fin (r - 1), q (ch7EmbedM1 n r (by omega) u) = wM' u := by
    rintro (a | b)
    · rw [ch7EmbedM1_inl]; simp [q]
    · rw [ch7EmbedM1_inr]; simp [q, show n - 1 ≠ 0 by omega]
  have hq_f_val : q (excludedMinorF n r) = q_f := by simp [q, excludedMinorF_def]
  have hq_mid_val : ∀ (k : Fin (n - 2)) (j : Fin (r - 1)),
      q (Sum.inl (⟨k.1 + 1, by omega⟩, j)) = yFam k j := fun k j ↦ by
    have hk1 : k.1 + 1 ≠ 0 := by omega
    have hkl : k.1 + 1 ≠ n - 1 := by have := k.2; omega
    dsimp [q]
    split_ifs <;> first | contradiction | rfl
  let emb := ch7EmbedM1 n r (by omega)
  let midPref : ℕ → Set (ExcludedMinorElem n r) := ch7ContractMidPref n r hn
  have hpref_sub_nonEF : ∀ m, midPref m ⊆ excludedMinorNonEF n r := fun m x hx ↦ by
    rcases hx with ⟨u, rfl⟩ | ⟨k, j, _, rfl⟩
    · rcases u with a | b
      · rw [ch7EmbedM1_inl]; exact mem_excludedMinorNonEF_iff.mpr ⟨_, rfl⟩
      · rw [ch7EmbedM1_inr]; exact mem_excludedMinorNonEF_iff.mpr ⟨_, rfl⟩
    · exact mem_excludedMinorNonEF_iff.mpr ⟨_, rfl⟩
  have hpref_full : midPref (n - 2) = excludedMinorNonEF n r := by
    ext x; refine ⟨fun h ↦ hpref_sub_nonEF (n - 2) h, fun hx ↦ ?_⟩
    rcases nonEF_mem_decompose hn (by omega) hx with h1 | ⟨⟨k, j⟩, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨k, j, k.2, (midPartElem_apply n r hn (k, j)).symm⟩
  have hF_prev_sub : ∀ (m : ℕ) (hm : m < n - 2) (A : Set (ExcludedMinorElem n r)),
      A ⊆ midPref m →
      q '' A ⊆ insert q_f (Set.range wM') ∪
        ⋃ (k' : Fin (n - 2)) (_ : k' < ⟨m, hm⟩), Set.range (yFam k') := by
    rintro m hm A hA v ⟨z, hzA, rfl⟩
    rcases hA hzA with ⟨u, rfl⟩ | ⟨k', j, hk'm, rfl⟩
    · exact Or.inl (Or.inr ⟨u, (hq_emb u).symm⟩)
    · rw [hq_mid_val k' j]
      exact Or.inr (Set.mem_iUnion.mpr ⟨k', Set.mem_iUnion.mpr ⟨hk'm, j, rfl⟩⟩)
  have hclaim : ∀ m ≤ n - 2,
      (∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ midPref m → A₀.ncard ≤ r →
        (LinearIndepOn K q A₀ ↔ M₁.Indep (ch7PullM1 n r (by omega) A₀))) ∧
      (∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ midPref m → A₀.ncard ≤ r - 1 →
        q_f ∈ span K (q '' A₀) →
        A₀ = excludedMinorPart n r ⟨n - 1, by omega⟩ ∨
          ∃ k : Fin (n - 2), k.1 < m ∧ A₀ = excludedMinorPart n r ⟨k.1 + 1, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hzero : midPref 0 = Set.range emb := by
        ext x
        exact ⟨fun h ↦ h.elim id (fun ⟨_, _, hlt, _⟩ ↦ (Nat.not_lt_zero _ hlt).elim), Or.inl⟩
      have hpull_eq : ∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ Set.range emb →
          emb '' ch7PullM1 n r (by omega) A₀ = A₀ := fun A₀ hA₀ ↦ by
        ext x; simp only [Set.mem_image, mem_ch7PullM1_iff]
        exact ⟨fun ⟨u, hu, hxu⟩ ↦ hxu ▸ hu, fun hx ↦ by
          obtain ⟨u, rfl⟩ := hA₀ hx; exact ⟨u, hx, rfl⟩⟩
      have hq_img : ∀ A₀ : Set (ExcludedMinorElem n r), A₀ ⊆ Set.range emb →
          q '' A₀ = wM' '' ch7PullM1 n r (by omega) A₀ := fun A₀ hA₀ ↦ by
        ext v; simp only [Set.mem_image, mem_ch7PullM1_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨u, rfl⟩ := hA₀ hx
          exact ⟨u, hx, (hq_emb u).symm⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨emb u, hu, hq_emb u⟩
      constructor
      · intro A₀ hA₀ _
        rw [hzero] at hA₀
        rw [hMwM', Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _)]
        let ePull : ↑(ch7PullM1 n r (by omega) A₀) ≃ ↑A₀ :=
          { toFun := fun u ↦ ⟨emb u.1, mem_ch7PullM1_iff.mp u.2⟩
            invFun := fun x ↦ ⟨(hA₀ x.2).choose,
              mem_ch7PullM1_iff.mpr (by rw [(hA₀ x.2).choose_spec]; exact x.2)⟩
            left_inv := fun u ↦
              Subtype.ext (emb.injective (hA₀ (mem_ch7PullM1_iff.mp u.2)).choose_spec)
            right_inv := fun x ↦ Subtype.ext (hA₀ x.2).choose_spec }
        have hcomp : (fun x : ↑A₀ ↦ q x.1) =
            (fun z : ↑(ch7PullM1 n r (by omega) A₀) ↦ wM' z.1) ∘ ePull.symm :=
          funext fun x ↦ by
            have h2 := (hA₀ x.2).choose_spec
            change q x.1 = wM' (hA₀ x.2).choose
            rw [← hq_emb (hA₀ x.2).choose]
            exact congrArg q h2.symm
        change LinearIndependent K (fun x : ↑A₀ ↦ q x.1) ↔
            LinearIndependent K (fun z : ↑(ch7PullM1 n r (by omega) A₀) ↦ wM' z.1)
        rw [hcomp]
        exact linearIndependent_equiv ePull.symm
      · intro A₀ hA₀ hcard hmem
        rw [hzero] at hA₀
        rw [hq_img A₀ hA₀] at hmem
        have hpull_card : (ch7PullM1 n r (by omega) A₀).ncard ≤ r - 1 := by
          have hnc := Set.ncard_image_of_injective (ch7PullM1 n r (by omega) A₀) emb.injective
          rw [hpull_eq A₀ hA₀] at hnc
          omega
        have hpull_eq_inr := hqf_mem_span_wM' _ hpull_card hmem
        refine Or.inl ?_
        rw [← hpull_eq A₀ hA₀, hpull_eq_inr]
        exact ch7EmbedM1_image_inr n r (by omega)
    | succ m ih =>
      intro hm_succ
      have hm : m < n - 2 := hm_succ
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hm)
      let k : Fin (n - 2) := ⟨m, hm⟩
      let k1 : Fin n := ⟨m + 1, by omega⟩
      let F_prev :=
        insert q_f (Set.range wM') ∪ ⋃ (k' : Fin (n - 2)) (_ : k' < k), Set.range (yFam k')
      let y_init : Fin (r - 2) → W := fun t ↦ yFam k ⟨t.1, by omega⟩
      let y_last : W := yFam k ⟨r - 2, by omega⟩
      have hy_init := (hyFam k).1
      have hy_last := (hyFam k).2
      have hq_k1 : ∀ j : Fin (r - 1), q (Sum.inl (k1, j)) = yFam k j := fun j ↦
        hq_mid_val k j
      have hdecom := ch7ContractQ_decom hn (by omega) hm q (yFam k) hq_k1
      refine ⟨fun A₀ hA₀ hcard ↦ ?_, fun A₀ hA₀ hcard hmem ↦ ?_⟩
      · obtain ⟨hB₀_sub, hpull_eq, _, hcard_eq⟩ := hdecom A₀ hA₀
        let B₀ := A₀ \ excludedMinorPart n r k1
        let S := Finset.univ.filter fun j : Fin (r - 2) ↦
          Sum.inl (k1, (⟨j.1, by omega⟩ : Fin (r - 1))) ∈ A₀
        let hasLast := Sum.inl (k1, (⟨r - 2, by omega⟩ : Fin (r - 1))) ∈ A₀
        have hB₀_card_le : B₀.ncard ≤ r := by
          change A₀.ncard = B₀.ncard + S.card + (if hasLast then 1 else 0) at hcard_eq
          omega
        have hB₀_img : q '' B₀ ⊆ F_prev := hF_prev_sub m hm B₀ hB₀_sub
        constructor
        · intro hli
          rw [← hpull_eq]
          exact (ih1 B₀ hB₀_sub hB₀_card_le).mp (hli.mono Set.sdiff_subset)
        · intro hM1
          rw [← hpull_eq] at hM1
          have hli_B₀ : LinearIndepOn K q B₀ := (ih1 B₀ hB₀_sub hB₀_card_le).mpr hM1
          let f_S : Fin (r - 2) → ExcludedMinorElem n r := fun j ↦
            Sum.inl (k1, ⟨j.1, by omega⟩)
          have hBS_eq : ∀ T : Finset (Fin (r - 2)), T ⊆ S →
              LinearIndepOn K q (B₀ ∪ f_S '' (T : Set (Fin (r - 2)))) := by
            intro T hTS
            induction T using Finset.strongInduction with
            | H T ihT =>
              by_cases hTe : T = ∅
              · subst hTe; simpa using hli_B₀
              · obtain ⟨j_max, hj_mem, hj_max⟩ := Finset.exists_max_image T (fun j ↦ j.1)
                  (Finset.nonempty_iff_ne_empty.mpr hTe)
                let T' := T.erase j_max
                have hT'_card : T'.card + 1 = T.card := Finset.card_erase_add_one hj_mem
                have hli_T' := ihT T' (Finset.erase_ssubset hj_mem)
                  ((Finset.erase_subset _ _).trans hTS)
                have hx_not : f_S j_max ∉ B₀ ∪ f_S '' (T' : Set (Fin (r - 2))) := by
                  rintro (hB | ⟨j, hjT', heq⟩)
                  · exact hB.2 (mem_excludedMinorPart_iff.mpr ⟨_, rfl⟩)
                  · have h1 := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.2.1) (Sum.inl.inj heq)
                    exact (Finset.mem_erase.mp hjT').1 (Fin.ext (by dsimp [f_S] at h1; exact h1))
                have hT_eq : (T : Set (Fin (r - 2))) = insert j_max (T' : Set (Fin (r - 2))) := by
                  rw [← Finset.coe_insert, Finset.insert_erase hj_mem]
                rw [hT_eq, Set.image_insert_eq, Set.union_insert, linearIndepOn_insert hx_not]
                refine ⟨hli_T', fun hmem ↦ ?_⟩
                have hsub_F : q '' (B₀ ∪ f_S '' (T' : Set (Fin (r - 2)))) ⊆
                    F_prev ∪ y_init '' {i | i < j_max} := by
                  rintro _ ⟨z, hz | ⟨j, hjT', rfl⟩, rfl⟩
                  · exact Or.inl (hB₀_img ⟨z, hz, rfl⟩)
                  · have hj_ne : j ≠ j_max := (Finset.mem_erase.mp hjT').1
                    have hj_T : j ∈ T := Finset.erase_subset _ _ hjT'
                    refine Or.inr ⟨j, lt_of_le_of_ne (hj_max j hj_T) (Fin.val_ne_of_ne hj_ne),
                      (hq_k1 ⟨j.1, by omega⟩).symm⟩
                have hq_val : q (f_S j_max) = yFam k ⟨j_max.1, by omega⟩ :=
                  hq_k1 ⟨j_max.1, by omega⟩
                have htop_le := (hy_init j_max).le_span_of_mem_span hsub_F (hq_val ▸ hmem)
                have hfr := Submodule.finrank_mono htop_le
                have hfr_le : Module.finrank K
                    ↥(span K (q '' (B₀ ∪ f_S '' (T' : Set (Fin (r - 2)))))) ≤
                    B₀.ncard + T'.card := by
                  have h1 := finrank_span_le_card_subset K q
                    (Set.toFinite (B₀ ∪ f_S '' (T' : Set (Fin (r - 2)))))
                  have h2 := Set.ncard_union_le B₀ (f_S '' (T' : Set (Fin (r - 2))))
                  have h3 := Set.ncard_image_le (f := f_S) (Set.toFinite (T' : Set (Fin (r - 2))))
                  rw [Set.ncard_coe_finset] at h3
                  omega
                have hc1 : T'.card + 1 ≤ S.card := by
                  have h2 := Finset.card_le_card hTS
                  omega
                have hle_top := hfr.trans hfr_le
                rw [finrank_top, show Module.finrank K W = r from hfinW] at hle_top
                change A₀.ncard = B₀.ncard + S.card + (if hasLast then 1 else 0) at hcard_eq
                omega
          have hli_BS := hBS_eq S Finset.Subset.rfl
          let x_last : ExcludedMinorElem n r := Sum.inl (k1, ⟨r - 2, by omega⟩)
          have hA₀_sub_union : A₀ ⊆ B₀ ∪ f_S '' (S : Set (Fin (r - 2))) ∪ {x_last} := by
            intro z hzA
            by_cases hzk : z ∈ excludedMinorPart n r k1
            · obtain ⟨j, rfl⟩ := mem_excludedMinorPart_iff.mp hzk
              by_cases hj : j.1 < r - 2
              · exact Or.inl (Or.inr ⟨⟨j.1, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA⟩,
                rfl⟩)
              · have hjlt := j.isLt
                have hjeq : j = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hjeq]
                exact Or.inr rfl
            · exact Or.inl (Or.inl ⟨hzA, hzk⟩)
          have hBS_sub_A₀ : B₀ ∪ f_S '' (S : Set (Fin (r - 2))) ⊆ A₀ := by
            rintro z (⟨hzA, _⟩ | ⟨j, hjS, rfl⟩)
            · exact hzA
            · exact (Finset.mem_filter.mp hjS).2
          by_cases hl : hasLast
          · have hA₀_eq : A₀ = insert x_last (B₀ ∪ f_S '' (S : Set (Fin (r - 2)))) := by
              refine Set.Subset.antisymm ?_ (Set.insert_subset hl hBS_sub_A₀)
              intro z hzA
              rcases hA₀_sub_union hzA with h1 | h2
              · exact Or.inr h1
              · exact Or.inl h2
            have hx_not : x_last ∉ B₀ ∪ f_S '' (S : Set (Fin (r - 2))) := by
              rintro (hB | ⟨j, _, h⟩)
              · exact hB.2 (mem_excludedMinorPart_iff.mpr ⟨_, rfl⟩)
              · have h1 := congrArg (fun p : Fin n × Fin (r - 1) ↦ p.2.1) (Sum.inl.inj h)
                dsimp [f_S, x_last] at h1; omega
            rw [hA₀_eq, linearIndepOn_insert hx_not]
            refine ⟨hli_BS, fun hmem ↦ ?_⟩
            have hBS_img : q '' (B₀ ∪ f_S '' (S : Set (Fin (r - 2)))) =
                q '' B₀ ∪ y_init '' (S : Set (Fin (r - 2))) := by
              rw [Set.image_union]; congr 1
              ext v; simp only [Set.mem_image, Finset.mem_coe]
              constructor
              · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
                exact ⟨j, hj, (hq_k1 ⟨j.1, by omega⟩).symm⟩
              · rintro ⟨j, hj, rfl⟩
                exact ⟨f_S j, ⟨j, hj, rfl⟩, hq_k1 ⟨j.1, by omega⟩⟩
            have hsub_last : q '' (B₀ ∪ f_S '' (S : Set (Fin (r - 2)))) ⊆
                F_prev ∪ Set.range y_init := by
              rw [hBS_img]
              rintro _ (hv | ⟨j, _, rfl⟩)
              · exact Or.inl (hB₀_img hv)
              · exact Or.inr ⟨j, rfl⟩
            have hq_last : q x_last = y_last := hq_k1 ⟨r - 2, by omega⟩
            rw [hq_last] at hmem
            have hT_le := hy_last.le_span_of_mem_span hsub_last hmem
            rw [hBS_img] at hT_le
            change A₀.ncard = B₀.ncard + S.card + (if hasLast then 1 else 0) at hcard_eq
            have hcard_B_S : B₀.ncard + S.card ≤ r - 1 := by
              have hite_c : (if hasLast then 1 else 0) = 1 := by
                simp only [hl, ↓reduceIte]
              rw [hite_c] at hcard_eq
              omega
            have hcard_le : (q '' B₀).ncard + S.card ≤ r - 1 := by
              have h1 := Set.ncard_image_le (f := q) (Set.toFinite B₀)
              omega
            by_cases hSuniv : S = Finset.univ
            · have hB₀_card : B₀.ncard ≤ 1 := by
                have hSu : S.card = r - 2 := by rw [hSuniv, Finset.card_univ, Fintype.card_fin]
                omega
              have hqf_not_B : q_f ∉ span K (q '' B₀) := fun hq_B ↦ by
                rcases ih2 B₀ hB₀_sub (by omega) hq_B with hpart | ⟨k', _, hpart⟩ <;>
                  (have hc := congrArg Set.ncard hpart; rw [excludedMinorPart_ncard] at hc; omega)
              have hqf_mem : q_f ∈ span K (q '' B₀ ∪ y_init '' (S : Set (Fin (r - 2)))) :=
                hT_le (subset_span (Or.inl rfl))
              exact free_seq_avoid_elt (by omega) hfinW hy_init (Or.inl (Set.mem_insert _ _))
                hB₀_img (Set.toFinite _) hqf_not_B hcard_le hqf_mem
            · obtain ⟨j_miss, hj_nS⟩ : ∃ j_miss : Fin (r - 2), j_miss ∉ S := by
                by_contra hall
                push Not at hall
                exact hSuniv (Finset.eq_univ_iff_forall.mpr hall)
              have hj_mem : y_init j_miss ∈ span K (q '' B₀ ∪ y_init '' (S : Set (Fin (r - 2)))) :=
                hT_le (subset_span (Or.inr ⟨j_miss, Set.mem_univ _, rfl⟩))
              exact free_seq_notMem_span (by omega) hfinW hy_init hB₀_img (Set.toFinite _) hj_nS
                hcard_le hj_mem
          · have hA₀_eq : A₀ = B₀ ∪ f_S '' (S : Set (Fin (r - 2))) := by
              refine Set.Subset.antisymm (fun z hzA ↦ ?_) hBS_sub_A₀
              rcases hA₀_sub_union hzA with h1 | h2
              · exact h1
              · rw [Set.mem_singleton_iff] at h2
                exact absurd (by change x_last ∈ A₀; rwa [← h2]) hl
            exact hA₀_eq ▸ hli_BS
      · exact ch7ContractQ_step_qf hn hr hfinW hm q q_f F_prev (Or.inl (Set.mem_insert _ _))
          (yFam k) hy_init hy_last (hF_prev_sub m hm) ih2 hq_k1 hA₀ hcard hmem
  obtain ⟨hclaim1, hclaim2⟩ := hclaim (n - 2) le_rfl
  rw [hpref_full] at hclaim1 hclaim2
  refine ⟨q_f, q, hq_f_val, hclaim1, fun A₀ hA₀ hcard ↦ ⟨fun hmem ↦ ?_, fun hor ↦ ?_⟩⟩
  · rcases hclaim2 A₀ hA₀ hcard hmem with h1 | ⟨k, _, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨k, h2⟩
  · rcases hor with rfl | ⟨k, rfl⟩
    · have himg : q '' excludedMinorPart n r ⟨n - 1, by omega⟩ = wM' '' Set.range Sum.inr := by
        rw [← ch7EmbedM1_image_inr n r (by omega), Set.image_image]
        exact Set.image_congr fun u _ ↦ hq_emb u
      rw [himg]
      exact hqf.mem
    · let y_init : Fin (r - 2) → W := fun t ↦ yFam k ⟨t.1, by omega⟩
      let y_last : W := yFam k ⟨r - 2, by omega⟩
      have himg : q '' excludedMinorPart n r ⟨k.1 + 1, by omega⟩ =
          insert y_last (y_init '' Set.univ) :=
        ch7ContractQ_mid_part_image (by omega) q yFam k (hq_mid_val k)
      rw [himg]
      have hqf_not : q_f ∉ span K (y_init '' Set.univ) := by
        have h0 := free_seq_avoid_elt (by omega : 2 ≤ r) hfinW (hyFam k).1
          (Or.inl (Set.mem_insert _ _)) (Set.empty_subset _) Set.finite_empty
          (by simpa [span_empty] using hqf_ne) (S := Finset.univ)
          (by simp; omega)
        simpa using h0
      have hy_last_not : y_last ∉ span K (y_init '' Set.univ) := fun hmem ↦ by
        have hsub : y_init '' Set.univ ⊆
            (insert q_f (Set.range wM') ∪
              ⋃ (k' : Fin (n - 2)) (_ : k' < k), Set.range (yFam k')) ∪
              Set.range (fun t : Fin (r - 2) ↦ yFam k ⟨t.1, by omega⟩) := by
          rintro _ ⟨j, _, rfl⟩; exact Or.inr ⟨j, rfl⟩
        have hle := (hyFam k).2.le_span_of_mem_span hsub hmem
        exact hqf_not (hle (subset_span (Or.inl rfl)))
      have hylast_in : y_last ∈ span K (insert q_f (y_init '' Set.univ)) := by
        simpa only [Set.image_univ] using (hyFam k).2.mem
      exact mem_span_insert_exchange hylast_in hy_last_not

/-- Contraction representability (`final2.tex:2059`): `(N' ／ {e}).IsRepresentableOver K` holds
unconditionally over any infinite field `K` (without assuming `H_0` is freely placed in `S_M`). -/
theorem ch7_contract_e_isRepresentableOver {K : Type*} [Field K] [Infinite K] {n r : ℕ}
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
    (N' ／ {excludedMinorE n r}).IsRepresentableOver K := by
  classical
  have hr : 5 ≤ r := le_trans hn hnr
  let V := Fin (r + 1) → K
  have hfinV : Module.finrank K V = r + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let W := Fin r → K
  have hfinW : Module.finrank K W = r := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let N := Matroid.vectorMatroid K w Set.univ
  let e := excludedMinorE n r
  let f := excludedMinorF n r
  let H₀ef := excludedMinorPart n r ⟨0, by omega⟩ ∪ {e, f}
  let N' := N.relax H₀ef
  obtain ⟨_, _, _, hCH, _, _, _, _, _⟩ :=
    ch7_base_properties hn hnr hH0_ind hH1_ind hMwM hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1
      hsup_eq hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1 hy hp hp' he_vec
      hf_vec
  have hH₀_CH : N.IsCircuitHyperplane H₀ef := hCH ⟨0, by omega⟩
  have he_nl : N'.IsNonloop e := by
    rw [← Matroid.indep_singleton, hH₀_CH.relax_indep_iff]
    refine Or.inl ?_
    rw [Matroid.vectorMatroid_indep_iff_linearIndepOn, and_iff_right (Set.subset_univ _)]
    have he_ins := ((ch7_e_f_notMem_span_nonEF hn hnr hfinV hG_li hp hp' he_vec
      hf_vec).2.2.2.2.2.2.2.2 ∅ (Set.empty_subset _)).1
    exact (he_ins.mpr ⟨linearIndepOn_empty K w, by simp⟩).mono (by simp [e])
  let eSM : ↥S_M ≃ₗ[K] W :=
    LinearEquiv.ofFinrankEq ↥S_M W (by rw [hfin_SM, hfinW])
  let wM' : Fin (r - 1) ⊕ Fin (r - 1) → W := fun u ↦ eSM ⟨wM u, hwM_mem ⟨u, rfl⟩⟩
  have hMwM' : M₁ = Matroid.vectorMatroid K wM' Set.univ := by
    rw [hMwM]
    refine Matroid.ext_indep rfl fun I _ ↦ ?_
    rw [Matroid.vectorMatroid_indep_iff_linearIndepOn,
      Matroid.vectorMatroid_indep_iff_linearIndepOn]
    refine and_congr_right fun _ ↦ ?_
    let wM_sub : Fin (r - 1) ⊕ Fin (r - 1) → ↥S_M := fun u ↦ ⟨wM u, hwM_mem ⟨u, rfl⟩⟩
    change LinearIndependent K (S_M.subtype ∘ fun x : I ↦ wM_sub x.1) ↔
      LinearIndependent K (eSM.toLinearMap ∘ fun x : I ↦ wM_sub x.1)
    rw [LinearMap.linearIndependent_iff S_M.subtype (Submodule.ker_subtype S_M),
      LinearMap.linearIndependent_iff eSM.toLinearMap (LinearEquiv.ker eSM)]
  obtain ⟨q_f, q, hq_f_val, hclaim1, hqf_mem_part_iff⟩ :=
    ch7ContractQ_indep_and_span hn hr hfinW hH1_hyp hH1_ind hMwM'
  have hpart0 := ch7_part_linearIndependent_and_span hn hnr hH0_ind hH1_ind hMwM hG_li
    (hP0 ▸ hG_P0) (hP1 ▸ hG_P1) (e_vec := e_vec) (f_vec := f_vec) hy ⟨0, by omega⟩
  have hpart0_li : LinearIndepOn K w (excludedMinorPart n r ⟨0, by omega⟩) := by
    let gPart : ↑(excludedMinorPart n r ⟨0, by omega⟩) ≃ Fin (r - 1) :=
      { toFun := fun z ↦ (mem_excludedMinorPart_iff.mp z.2).choose
        invFun := fun j ↦ ⟨Sum.inl (⟨0, by omega⟩, j), mem_excludedMinorPart_iff.mpr ⟨j, rfl⟩⟩
        left_inv := fun z ↦ Subtype.ext ((mem_excludedMinorPart_iff.mp z.2).choose_spec).symm
        right_inv := fun j ↦ by
          have hj : (Sum.inl (⟨0, by omega⟩, j) : ExcludedMinorElem n r) ∈
              excludedMinorPart n r ⟨0, by omega⟩ :=
            mem_excludedMinorPart_iff.mpr ⟨j, rfl⟩
          exact (Prod.mk.inj (Sum.inl.inj (mem_excludedMinorPart_iff.mp hj).choose_spec)).2.symm }
    have hcomp : (fun z : ↑(excludedMinorPart n r ⟨0, by omega⟩) ↦ w z.1) =
        (fun j : Fin (r - 1) ↦ w (Sum.inl (⟨0, by omega⟩, j))) ∘ gPart := funext fun z ↦ by
      have hzeq := (mem_excludedMinorPart_iff.mp z.2).choose_spec
      exact congrArg w hzeq
    change LinearIndependent K (fun z : ↑(excludedMinorPart n r ⟨0, by omega⟩) ↦ w z.1)
    rw [hcomp]
    exact linearIndependent_equiv gPart |>.mpr hpart0.1
  have hq_card_le : ∀ S : Set (ExcludedMinorElem n r), LinearIndepOn K q S → S.ncard ≤ r :=
    fun S hS ↦ by
      let _ : Fintype S := (Set.toFinite S).fintype
      have heq : q '' S = Set.range fun z : S ↦ q z.1 := Set.image_eq_range q S
      have h1 : S.ncard = Module.finrank K ↥(span K (q '' S)) := by
        rw [heq, finrank_span_eq_card hS, ← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
      have h2 := Submodule.finrank_le (span K (q '' S))
      rw [hfinW] at h2; omega
  have hcon_eq : N' ／ {e} = Matroid.vectorMatroid K q {e}ᶜ := by
    refine Matroid.ext_indep ?_ fun I hI ↦ ?_
    · rw [Matroid.contract_ground, Matroid.relax_ground, Matroid.vectorMatroid_ground,
        Matroid.vectorMatroid_ground]
      exact (Set.compl_eq_univ_sdiff {e}).symm
    · have heI : e ∉ I := by
        rw [Matroid.contract_ground, Matroid.relax_ground, Matroid.vectorMatroid_ground] at hI
        exact fun h ↦ (hI h).2 rfl
      have hI_compl : I ⊆ {e}ᶜ := Set.subset_compl_singleton_iff.mpr heI
      have hq_ind : (Matroid.vectorMatroid K q {e}ᶜ).Indep I ↔ LinearIndepOn K q I :=
        (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := q)
          (E := {e}ᶜ) (I := I)).trans (and_iff_right hI_compl)
      rw [he_nl.contractElem_indep_iff, and_iff_right heI, hH₀_CH.relax_indep_iff, hq_ind]
      have hsub_nonEF : I \ {f} ⊆ excludedMinorNonEF n r := fun z ⟨hzI, hzf⟩ ↦ by
        have hze : z ≠ e := fun h ↦ heI (h ▸ hzI)
        have hu : z ∈ excludedMinorNonEF n r ∪ {e, f} := by
          rw [excludedMinorNonEF_union_ef]; trivial
        exact hu.resolve_right (by rintro (rfl | rfl) <;> contradiction)
      by_cases hfI : f ∈ I
      · let A₀ := I \ {f}
        have hsub_A0 : A₀ ⊆ excludedMinorNonEF n r := hsub_nonEF
        have hf_not : f ∉ A₀ := fun h ↦ h.2 rfl
        have he_not : e ∉ A₀ := fun h ↦ heI h.1
        have hI_ins : I = insert f A₀ := by
          ext z; simp only [Set.mem_insert_iff, A₀, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun hz ↦ if hzf : z = f then Or.inl hzf else Or.inr ⟨hz, hzf⟩,
            fun h ↦ h.elim (· ▸ hfI) (·.1)⟩
        have heI_union : insert e I = A₀ ∪ {e, f} := by
          ext z; simp only [Set.mem_insert_iff, hI_ins, Set.mem_union, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun hz ↦ Or.inr (Or.inl hz))
            (·.elim (fun hz ↦ Or.inr (Or.inr hz)) Or.inl),
            fun h ↦ h.elim (fun hz ↦ Or.inr (Or.inr hz))
              (·.elim Or.inl (fun hz ↦ Or.inr (Or.inl hz)))⟩
        have heq_H0 : insert e I = H₀ef ↔ A₀ = excludedMinorPart n r ⟨0, by omega⟩ := by
          rw [heI_union]
          refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
          ext z; constructor
          · intro hzA
            have hz1 : z ∈ H₀ef := h ▸ Or.inl hzA
            rcases hz1 with hz0 | rfl | rfl
            · exact hz0
            · exact absurd hzA he_not
            · exact absurd hzA hf_not
          · intro hz0
            have hz1 : z ∈ A₀ ∪ {e, f} := h.symm ▸ Or.inl hz0
            rcases hz1 with hzA | rfl | rfl
            · exact hzA
            · exact absurd hz0 (excludedMinorE_notMem_part n r ⟨0, by omega⟩)
            · exact absurd hz0 (excludedMinorF_notMem_part n r ⟨0, by omega⟩)
        have hN_ind : N.Indep (insert e I) ↔ LinearIndepOn K w (A₀ ∪ {e, f}) := by
          rw [heI_union]
          exact (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w)
            (E := Set.univ) (I := A₀ ∪ {e, f})).trans (and_iff_right (Set.subset_univ _))
        have hN_ef := ch7_indep_nonEF_union_ef_iff hn hnr hfinV hH0_ind hH1_ind hMwM hP0 hP1
          hfin_P0 hfin_P1 hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1
          hy hp hp' he_vec hf_vec hsub_A0
        change LinearIndepOn K w (A₀ ∪ {e, f}) ↔ _ at hN_ef
        have hq_ins : LinearIndepOn K q I ↔ LinearIndepOn K q A₀ ∧ q_f ∉ span K (q '' A₀) := by
          conv_lhs => rw [hI_ins]
          rw [linearIndepOn_insert hf_not, hq_f_val]
        rw [heq_H0, hN_ind, hN_ef, hq_ins]
        constructor
        · rintro (⟨hli_w, hcard, hne⟩ | h0)
          · have hli_w' : LinearIndepOn K w A₀ := hli_w
            have hcard' : A₀.ncard ≤ r - 1 := hcard
            have hM1 : M₁.Indep (ch7PullM1 n r (by omega) A₀) :=
              (ch7_nonEF_indep_of_ncard_le hn hnr hMwM hG_li havoid0 havoid1 hy hsub_A0
                (by omega)).mp hli_w'
            have hli_q : LinearIndepOn K q A₀ := (hclaim1 A₀ hsub_A0 (by omega)).mpr hM1
            refine ⟨hli_q, fun hmem ↦ ?_⟩
            rcases (hqf_mem_part_iff A₀ hsub_A0 hcard').mp hmem with h1 | ⟨k, h2⟩
            · exact hne ⟨n - 1, by omega⟩ h1
            · exact hne ⟨k.1 + 1, by omega⟩ h2
          · have h0' : A₀ = excludedMinorPart n r ⟨0, by omega⟩ := h0
            have hcard0 : (excludedMinorPart n r ⟨0, by omega⟩).ncard ≤ r - 1 := by
              rw [excludedMinorPart_ncard]
            have hsub0 : excludedMinorPart n r ⟨0, by omega⟩ ⊆ excludedMinorNonEF n r :=
              excludedMinorPart_subset_nonEF n r ⟨0, by omega⟩
            have hM1 : M₁.Indep (ch7PullM1 n r (by omega) (excludedMinorPart n r ⟨0, by omega⟩)) :=
              (ch7_nonEF_indep_of_ncard_le hn hnr hMwM hG_li havoid0 havoid1 hy hsub0
                (by omega)).mp hpart0_li
            refine ⟨h0'.symm ▸ (hclaim1 _ hsub0 (by omega)).mpr hM1, fun hmem ↦ ?_⟩
            rw [h0'] at hmem
            rcases (hqf_mem_part_iff _ hsub0 hcard0).mp hmem with h1 | ⟨k, h2⟩
            · obtain ⟨g, hg⟩ :=
                excludedMinorPart_nonempty (n := n) (by omega : 2 ≤ r) ⟨0, by omega⟩
              have hg' : g ∈ excludedMinorPart n r ⟨n - 1, by omega⟩ := h1 ▸ hg
              exact Set.disjoint_left.mp
                (excludedMinorPart_disjoint (show (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ by
                  simp [Fin.ext_iff]; omega)) hg hg'
            · obtain ⟨g, hg⟩ :=
                excludedMinorPart_nonempty (n := n) (by omega : 2 ≤ r) ⟨0, by omega⟩
              have hg' : g ∈ excludedMinorPart n r ⟨k.1 + 1, by omega⟩ := h2 ▸ hg
              exact Set.disjoint_left.mp
                (excludedMinorPart_disjoint (show (⟨0, by omega⟩ : Fin n) ≠ ⟨k.1 + 1, by omega⟩ by
                  simp [Fin.ext_iff])) hg hg'
        · rintro ⟨hli_q, hqf_not⟩
          have hcard_ins : (insert f A₀).ncard ≤ r := hq_card_le (insert f A₀)
            ((linearIndepOn_insert hf_not).mpr ⟨hli_q, hq_f_val ▸ hqf_not⟩)
          rw [Set.ncard_insert_of_notMem hf_not (Set.toFinite A₀)] at hcard_ins
          have hcard : A₀.ncard ≤ r - 1 := by omega
          have hM1 : M₁.Indep (ch7PullM1 n r (by omega) A₀) :=
            (hclaim1 A₀ hsub_A0 (by omega)).mp hli_q
          have hli_w : LinearIndepOn K w A₀ :=
            (ch7_nonEF_indep_of_ncard_le hn hnr hMwM hG_li havoid0 havoid1 hy hsub_A0
              (by omega)).mpr hM1
          by_cases h0 : A₀ = excludedMinorPart n r ⟨0, by omega⟩
          · exact Or.inr h0
          · refine Or.inl ⟨hli_w, hcard, fun k hk ↦ ?_⟩
            have hkA : A₀ = excludedMinorPart n r k := hk
            by_cases hk0 : k.1 = 0
            · exact h0 (hkA.trans (congrArg (excludedMinorPart n r) (Fin.ext hk0)))
            · by_cases hkn : k.1 = n - 1
              · exact hqf_not ((hqf_mem_part_iff A₀ hsub_A0 hcard).mpr
                  (Or.inl (hkA.trans (congrArg (excludedMinorPart n r) (Fin.ext hkn)))))
              · exact hqf_not ((hqf_mem_part_iff A₀ hsub_A0 hcard).mpr
                  (Or.inr ⟨⟨k.1 - 1, by omega⟩,
                    hkA.trans (congrArg (excludedMinorPart n r) (Fin.ext (by dsimp; omega)))⟩))
      · have hI_eq : I = I \ {f} := (Set.sdiff_singleton_eq_self hfI).symm
        have hI_nonEF : I ⊆ excludedMinorNonEF n r := hI_eq ▸ hsub_nonEF
        have hne_H0 : insert e I ≠ H₀ef := fun h ↦ by
          have hf_in : f ∈ insert e I := h ▸ Or.inr (Or.inr rfl)
          rcases hf_in with hfe | hf_mem
          · exact excludedMinorE_ne_F n r hfe.symm
          · exact hfI hf_mem
        have hN_ind : N.Indep (insert e I) ↔ LinearIndepOn K w (insert e I) :=
          (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K) (v := w)
            (E := Set.univ) (I := insert e I)).trans (and_iff_right (Set.subset_univ _))
        have he_ins := ((ch7_e_f_notMem_span_nonEF hn hnr hfinV hG_li hp hp' he_vec
          hf_vec).2.2.2.2.2.2.2.2 I hI_nonEF).1
        change LinearIndepOn K w (insert e I) ↔ LinearIndepOn K w I ∧ I.ncard ≤ r at he_ins
        rw [or_iff_left hne_H0, hN_ind, he_ins]
        constructor
        · rintro ⟨hli_w, hcard⟩
          exact (hclaim1 I hI_nonEF hcard).mpr
            ((ch7_nonEF_indep_of_ncard_le hn hnr hMwM hG_li havoid0 havoid1 hy
              hI_nonEF hcard).mp hli_w)
        · intro hli_q
          have hcard := hq_card_le I hli_q
          exact ⟨(ch7_nonEF_indep_of_ncard_le hn hnr hMwM hG_li havoid0 havoid1 hy
            hI_nonEF hcard).mpr ((hclaim1 I hI_nonEF hcard).mp hli_q), hcard⟩
  change (N' ／ {e}).IsRepresentableOver K
  rw [hcon_eq]
  exact Matroid.vectorMatroid_isRepresentableOver K q {e}ᶜ

/-- Contraction representability (`final2.tex:2057`): `(N' ／ {f}).IsRepresentableOver K` follows
from `ch7_contract_e_isRepresentableOver` by clonality of `{e, f}`. -/
theorem ch7_contract_f_isRepresentableOver {K : Type*} [Field K] [Infinite K] {n r : ℕ}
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
    (N' ／ {excludedMinorF n r}).IsRepresentableOver K := by
  let w := ch7VecFromSeq hn (by omega) wM y e_vec f_vec
  let N := Matroid.vectorMatroid K w Set.univ
  let e := excludedMinorE n r
  let f := excludedMinorF n r
  let H₀ef := excludedMinorPart n r ⟨0, by omega⟩ ∪ {e, f}
  let N' := N.relax H₀ef
  obtain ⟨_, _, _, _, _, hN'_swap, _, _, _⟩ :=
    ch7_base_properties hn hnr hH0_ind hH1_ind hMwM hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1
      hsup_eq hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1 hG_Q havoid0 havoid1 hy hp hp' he_vec
      hf_vec
  have hcon_e := ch7_contract_e_isRepresentableOver hn hnr hH1_hyp hH0_ind hH1_ind hMwM hwM_mem
    hfin_SM hspan_SM hP0 hP1 hfin_P0 hfin_P1 hsup_eq hfin_Q hP0_not hP1_not hG_li hG_P0 hG_P1
    hG_Q havoid0 havoid1 hy hp hp' he_vec hf_vec
  have hmap : (N' ／ {e}).mapEquiv (Equiv.swap e f) = N' ／ {f} := by
    rw [Matroid.mapEquiv_contract, hN'_swap, Set.image_singleton, Equiv.swap_apply_left]
  exact ((Matroid.Iso.ofEquiv hmap).isRepresentableOver_iff).mp hcon_e

end ContractionRepresentability

end Papers.arxiv_1401_0500
