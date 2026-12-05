module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kartzow, "The field of the Reals
   and the Random Graph are not Finite-Word Ordinal-Automatic", arXiv:1410.5197,
   https://arxiv.org/abs/1410.5197. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1410_5197.GrowthRateHi

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Ordinal-Automatic Indistinguishability Reduction to Support Neighborhoods

Completes Proposition `prop:RelativeGrowthsOrdinalAutomatic` (`main.tex:686-1038`): given a finite
automaton relation family `Φ` on `Q` and finite parameter set `E ⊆ Γ^{(α)}`, every word
`v ∈ Γ^{(α)}` is `E`-`Φ`-indistinguishable from some `w ∈ Γ^{(α)}` whose support lies inside
`U_K(supp(E), α)` (`K = growthK Q ι`).

## Main results

- `exists_step_down_supp_outside_U`: inductive step combining Case 1 (`step_case1_large_coeff_gap`),
  Subcase 2.1 (countable cofinality of `ordTrunc β K`), and Subcase 2.2 (uncountable cofinality).
- `exists_indistinguishable_supp_subset_U`: Proposition `prop:RelativeGrowthsOrdinalAutomatic`.
- `exists_maximalFree_supp_subset_U`: existence of a maximal `E`-`Φ`-free set inside
  `U_K(supp(E), α)`.
-/

namespace Papers.arxiv_1410_5197

open Ordinal Set

universe u v w

public section

/-! ### Full Inductive Step (`main.tex:745-1037`) -/

/-- One inductive step for Proposition `prop:RelativeGrowthsOrdinalAutomatic`: if
`badSet v U` is nonempty (where `K = growthK Q ι` and `U = U_K(supp(E), α)`), there exists
`w ~_E^Φ v` that either strictly decreases `(badSet · U).card` or preserves its cardinality while
strictly lowering `min(badSet · U)`. -/
theorem exists_step_down_supp_outside_U {α : Ordinal.{u}} {Q : Type w} {Γ : Type v} {ι : Type*}
    [Fintype Q] [Fintype ι] [Nonempty ι] [Inhabited Γ]
    (Φ : AutomatonRelFamily Q Γ ι) (E : Finset (FinOrdinalWord α Γ))
    (v : FinOrdinalWord α Γ)
    (hbad : (badSet v (ordNbhdSet (growthK Q ι) (wordSetSupp E : Set Ordinal.{u}) α)).Nonempty) :
    let K := growthK Q ι
    let U := ordNbhdSet K (wordSetSupp E : Set Ordinal.{u}) α
    ∃ w : FinOrdinalWord α Γ,
      Indistinguishable (Φ.toRelSpecs α) (E : Set _) v w ∧
      ((badSet w U).card < (badSet v U).card ∨
        ((badSet w U).card = (badSet v U).card ∧
          ∃ h : (badSet w U).Nonempty, (badSet w U).min' h < (badSet v U).min' hbad)) := by
  classical
  set K := growthK Q ι
  set U := ordNbhdSet K (wordSetSupp E : Set Ordinal.{u}) α
  set badV := badSet v U
  set β := badV.min' hbad
  have hβ_mem : β ∈ badV := Finset.min'_mem badV hbad
  have hβ_supp : β ∈ v.supp := (mem_badSet_iff.mp hβ_mem).1
  have hβ_notU : β ∉ U := (mem_badSet_iff.mp hβ_mem).2
  have hβ_lt_α : β < α := v.lt_of_mem_supp hβ_supp
  have hβ_min : ∀ ξ ∈ v.supp, ξ < β → ξ ∈ U := by
    intro ξ hξ hlt
    by_contra hnotU
    exact not_lt_of_ge (Finset.min'_le badV ξ (mem_badSet_iff.mpr ⟨hξ, hnotU⟩)) hlt
  have hQK : Fintype.card Q ≤ K := card_le_growthK_of_nonempty Q ι
  have hK1 : 1 ≤ K := (two_le_growthK Q ι).trans' (by omega)
  by_cases hcase1 : ∃ n ≤ K, K - 1 ≤ ordCoeff β n ∧
      ∀ η ∈ (wordSetSupp E : Set Ordinal.{u}) ∪ {α},
        ¬ (hiPrefix β K n + Ordinal.omega0 ^ (n : Ordinal.{u}) *
              ((ordCoeff β n + 1 - K : ℕ) : Ordinal.{u}) ≤ η ∧
          η < hiPrefix β K n + Ordinal.omega0 ^ ((n + 1 : ℕ) : Ordinal.{u}))
  · obtain ⟨n, hnK, hbn, hgap_empty⟩ := hcase1
    exact step_case1_large_coeff_gap Φ E v hbad hnK hbn hgap_empty
  · -- **CASE 2** (`main.tex:793-1037`): First deduce `∀ i ≤ K, ordCoeff β i ≤ K - 1`.
    have hb_small : ∀ i ≤ K, ordCoeff β i ≤ K - 1 := by
      by_contra hnot
      push Not at hnot
      let S := (Finset.range (K + 1)).filter (fun i => K - 1 < ordCoeff β i)
      have hSne : S.Nonempty := by
        obtain ⟨i, hiK, hgt⟩ := hnot
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hiK), hgt⟩⟩
      set i := S.min' hSne
      have himem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp himem.1)
      have hbi_gt : K - 1 < ordCoeff β i := himem.2
      have hbi_ge : K ≤ ordCoeff β i := by omega
      have hlt_small : ∀ j < i, ordCoeff β j ≤ K - 1 := by
        intro j hji
        by_contra hgt
        have hjmem : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hji.le.trans hiK)), not_le.mp hgt⟩
        exact not_lt_of_ge (Finset.min'_le S j hjmem) hji
      -- Since Case 1 failed at `i`, there is `η ∈ supp(E) ∪ {α}` in `[ε₁(i), ε₂(i))`.
      have hnonempty : ∃ η ∈ (wordSetSupp E : Set Ordinal.{u}) ∪ {α},
          hiPrefix β K i + Ordinal.omega0 ^ (i : Ordinal.{u}) *
            ((ordCoeff β i + 1 - K : ℕ) : Ordinal.{u}) ≤ η ∧
          η < hiPrefix β K i + Ordinal.omega0 ^ ((i + 1 : ℕ) : Ordinal.{u}) := by
        by_contra hall
        push Not at hall
        exact hcase1 ⟨i, hiK, by omega, fun η hη ⟨h1, h2⟩ => not_lt_of_ge (hall η hη h1) h2⟩
      obtain ⟨η, hη, hη1, hη2⟩ := hnonempty
      obtain ⟨htr_η, hhi_η⟩ :=
        ordTrunc_and_hi_coeffs_of_mem_Ico hiK ((ord_le_add_right _ _).trans hη1) hη2
      have hci_ge : ordCoeff β i + 1 - K ≤ ordCoeff η i :=
        ordCoeff_ge_of_hiPrefix_add_le hiK hη1 hη2
      -- Hence `β ∈ ordNbhd K η ∩ Iio α ⊆ U`, contradiction!
      apply hβ_notU
      refine mem_ordNbhdSet_iff.mpr ⟨⟨η, ?_, ?_⟩, hβ_lt_α⟩
      · rcases hη with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · rw [mem_ordNbhd_iff]
        by_cases hβη : β = η
        · exact Or.inl hβη
        · right; left
          let D := (Finset.range (K + 1)).filter (fun j => ordCoeff β j ≠ ordCoeff η j)
          have hDne : D.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hβη
            rw [← ordTrunc_add_ordPoly β K, ← ordTrunc_add_ordPoly η K, htr_η]
            congr 1
            rw [ordPoly_eq_iff]
            intro j hj
            by_contra hne
            have : j ∈ D := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hne⟩
            rw [hempty] at this; exact Finset.notMem_empty _ this
          let k := D.max' hDne
          have hkmem := Finset.mem_filter.mp (Finset.max'_mem D hDne)
          have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmem.1)
          have hki : k ≤ i := by
            by_contra hgt
            exact hkmem.2 (hhi_η k (not_le.mp hgt) hkK).symm
          refine ⟨htr_η.symm, k, hkK, hkmem.2, fun j hjk hjK => ?_, ?_, fun j hjk => ?_⟩
          · by_contra hne
            have hjmem : j ∈ D := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjK), hne⟩
            exact not_lt_of_ge (Finset.le_max' D j hjmem) hjk
          · rcases eq_or_lt_of_le hki with hkeq | hlt
            · rw [hkeq]; omega
            · exact (hlt_small k hlt).trans (by omega)
          · exact (hlt_small j (hjk.trans_le hki)).trans (by omega)
    -- Therefore `ordTrunc β K ≠ ordTrunc η K + ω₁ · c` for all `η ∈ supp(E) ∪ {0, α}` and `c ≤ K`.
    have hβ_ne : ∀ η ∈ (wordSetSupp E : Set Ordinal.{u}) ∪ {0, α}, ∀ c ≤ K,
        ordTrunc β K ≠ ordTrunc η K + Ordinal.omega.{u} 1 * c := by
      intro η hη c hcK heq
      apply hβ_notU
      refine mem_ordNbhdSet_iff.mpr ⟨⟨η, hη, ?_⟩, hβ_lt_α⟩
      rw [mem_ordNbhd_iff]
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · simp only [Nat.cast_zero, mul_zero, add_zero] at heq
        by_cases hβη : β = η
        · exact Or.inl hβη
        · right; left
          let D := (Finset.range (K + 1)).filter (fun j => ordCoeff β j ≠ ordCoeff η j)
          have hDne : D.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hβη
            rw [← ordTrunc_add_ordPoly β K, ← ordTrunc_add_ordPoly η K, heq]
            congr 1; rw [ordPoly_eq_iff]; intro j hj
            by_contra hne
            have : j ∈ D := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hne⟩
            rw [hempty] at this; exact Finset.notMem_empty _ this
          let k := D.max' hDne
          have hkmem := Finset.mem_filter.mp (Finset.max'_mem D hDne)
          have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmem.1)
          refine ⟨heq, k, hkK, hkmem.2, fun j hjk hjK => ?_,
            (hb_small k hkK).trans (by omega),
            fun j hjk => (hb_small j (hjk.le.trans hkK)).trans (by omega)⟩
          by_contra hne
          have hjmem : j ∈ D := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjK), hne⟩
          exact not_lt_of_ge (Finset.le_max' D j hjmem) hjk
      · exact Or.inr (Or.inr ⟨c, hcpos, hcK, heq,
          fun i hi => (hb_small i hi).trans (by omega)⟩)
    have hβtr_ne0 : ordTrunc β K ≠ 0 := by
      have h := hβ_ne 0 (Or.inr (Or.inl rfl)) 0 (Nat.zero_le K)
      simpa [ordTrunc_zero] using h
    have hβtr_pos : (0 : Ordinal.{u}) < ordTrunc β K :=
      lt_of_le_of_ne zero_le hβtr_ne0.symm
    have hβtr_lim : Order.IsSuccLimit (ordTrunc β K) := by
      obtain ⟨q, hq⟩ := ordTrunc_dvd β K
      have hqne : q ≠ 0 := fun h0 => hβtr_ne0 (by rw [hq, h0, mul_zero])
      have hqpos : (0 : Ordinal.{u}) < q := lt_of_le_of_ne zero_le hqne.symm
      rw [hq]
      have h1 : Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) =
          Ordinal.omega0 ^ (K : Ordinal.{u}) * Ordinal.omega0 := by
        rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
      have hωlim : Order.IsSuccLimit (Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u})) := by
        rw [h1]
        exact Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)
          Ordinal.isSuccLimit_omega0
      exact Ordinal.isSuccLimit_mul_left hωlim hqpos
    -- Common `δ = min((wordSetSupp E ∪ {α}) ∩ [β, ∞))` and `δ' = max(v.supp ∩ δ_{\sim K}) + 1`.
    let Sδ := (insert α (wordSetSupp E)).filter (β ≤ ·)
    have hSδ_ne : Sδ.Nonempty :=
      ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hβ_lt_α.le⟩⟩
    let δ := Sδ.min' hSδ_ne
    have hδ_mem : δ ∈ insert α (wordSetSupp E) :=
      (Finset.mem_filter.mp (Finset.min'_mem Sδ hSδ_ne)).1
    have hβ_le_δ : β ≤ δ := (Finset.mem_filter.mp (Finset.min'_mem Sδ hSδ_ne)).2
    have hδ_le_α : δ ≤ α :=
      Finset.min'_le Sδ α (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hβ_lt_α.le⟩)
    have hδ_in_set : δ ∈ (wordSetSupp E : Set Ordinal.{u}) ∪ {0, α} := by
      rcases Finset.mem_insert.mp hδ_mem with hδeq | hE
      · rw [hδeq]; exact Or.inr (Or.inr rfl)
      · exact Or.inl hE
    have hβtr_lt_δtr : ordTrunc β K < ordTrunc δ K := by
      apply lt_of_le_of_ne (ordTrunc_mono hβ_le_δ K)
      have h := hβ_ne δ hδ_in_set 0 (Nat.zero_le K)
      simpa using h
    have hβ_lt_δtr : β < ordTrunc δ K := by
      have h1 := ordTrunc_lt_of_lt_of_dvd hβtr_lt_δtr (ordTrunc_dvd δ K)
      rw [ordTrunc_ordTrunc] at h1
      exact (lt_ordTrunc_add_omegaPow β K).trans_le h1
    have hδtr_le_α : ordTrunc δ K ≤ α := (ordTrunc_le δ K).trans hδ_le_α
    have hδtr_lim : Order.IsSuccLimit (ordTrunc δ K) := by
      obtain ⟨q, hq⟩ := ordTrunc_dvd δ K
      have hqpos : (0 : Ordinal.{u}) < q := by
        by_contra h0
        have hq0 : q = 0 := le_antisymm (not_lt.mp h0) zero_le
        exact not_lt_of_ge zero_le
          (by rw [hq, hq0, mul_zero] at hβtr_lt_δtr; exact hβtr_pos.trans hβtr_lt_δtr)
      rw [hq]
      have h1 : Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) =
          Ordinal.omega0 ^ (K : Ordinal.{u}) * Ordinal.omega0 := by
        rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
      exact Ordinal.isSuccLimit_mul_left
        (h1 ▸ Ordinal.isSuccLimit_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)
          Ordinal.isSuccLimit_omega0) hqpos
    let Sδ' := v.supp.filter (· < ordTrunc δ K)
    have hSδ'_ne : Sδ'.Nonempty := ⟨β, Finset.mem_filter.mpr ⟨hβ_supp, hβ_lt_δtr⟩⟩
    let δ' := Sδ'.max' hSδ'_ne + 1
    have hβ_lt_δ' : β < δ' :=
      Order.lt_succ_of_le (Finset.le_max' Sδ' β (Finset.mem_filter.mpr ⟨hβ_supp, hβ_lt_δtr⟩))
    have hβtr_le_δ' : ordTrunc β K ≤ δ' := (ordTrunc_le β K).trans hβ_lt_δ'.le
    have hδ'_lt_δtr : δ' < ordTrunc δ K := by
      dsimp only [δ']
      rw [← Order.succ_eq_add_one]
      exact hδtr_lim.succ_lt (Finset.mem_filter.mp (Finset.max'_mem Sδ' hSδ'_ne)).2
    have hv_gap2 : ∀ ξ ∈ v.supp, ¬ (δ' ≤ ξ ∧ ξ < ordTrunc δ K) := by
      rintro ξ hξ ⟨h1, h2⟩
      have hle := Finset.le_max' Sδ' ξ (Finset.mem_filter.mpr ⟨hξ, h2⟩)
      exact not_lt_of_ge hle (lt_of_lt_of_le (Order.lt_succ _) h1)
    -- Every `η ∈ wordSetSupp E` is either `< ordTrunc β K` or `≥ δ`.
    have hE_split : ∀ η ∈ wordSetSupp E, η < ordTrunc β K ∨ δ ≤ η := by
      intro η hη
      by_cases h1 : η < ordTrunc β K
      · exact Or.inl h1
      · right
        have hge : ordTrunc β K ≤ η := not_lt.mp h1
        have hβ_le_η : β ≤ η := by
          by_contra hlt
          have hηβ : η < β := not_le.mp hlt
          have htr_eq : ordTrunc η K = ordTrunc β K :=
            le_antisymm (ordTrunc_mono hηβ.le K)
              (by rw [← ordTrunc_ordTrunc β K]; exact ordTrunc_mono hge K)
          have h := hβ_ne η (Or.inl hη) 0 (Nat.zero_le K)
          simp only [Nat.cast_zero, mul_zero, add_zero] at h
          exact h htr_eq.symm
        exact Finset.min'_le Sδ η (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hη, hβ_le_η⟩)
    -- Branch on cofinality of `ordTrunc β K`!
    by_cases hcof : HasCountableCofinality (ordTrunc β K)
    · -- **SUBCASE 2.1**: `ordTrunc β K` has countable cofinality (`main.tex:824-889`).
      let Sγ := (wordSetSupp E ∪ v.supp).filter (· < ordTrunc β K)
      let γ : Ordinal.{u} := if h : Sγ.Nonempty then Sγ.max' h + 1 else 0
      have hγ_lt_βtr : γ < ordTrunc β K := by
        dsimp only [γ]; split_ifs with hne
        · rw [← Order.succ_eq_add_one]
          exact hβtr_lim.succ_lt (Finset.mem_filter.mp (Finset.max'_mem Sγ hne)).2
        · exact hβtr_pos
      have hE_gap_γ : ∀ η ∈ wordSetSupp E, η < γ ∨ δ ≤ η := by
        intro η hη
        rcases hE_split η hη with hlt | hge
        · left
          have hmem : η ∈ Sγ := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hη, hlt⟩
          have hne : Sγ.Nonempty := ⟨η, hmem⟩
          dsimp only [γ]; simp only [hne, ↓reduceDIte]
          exact Order.lt_succ_of_le (Finset.le_max' Sγ η hmem)
        · exact Or.inr hge
      have hE_empty : ∀ e ∈ (E : Set (FinOrdinalWord α Γ)), ∀ ξ ∈ e.supp,
          ¬ (γ ≤ ξ ∧ ξ < ordTrunc δ K) := by
        rintro e he ξ hξ ⟨h1, h2⟩
        rcases hE_gap_γ ξ (mem_wordSetSupp_iff.mpr ⟨e, he, hξ⟩) with hlt | hge
        · exact not_lt_of_ge h1 hlt
        · exact not_lt_of_ge ((ordTrunc_le δ K).trans hge) h2
      have hv_gap1 : ∀ ξ ∈ v.supp, ¬ (γ ≤ ξ ∧ ξ < ordTrunc β K) := by
        rintro ξ hξ ⟨h1, h2⟩
        have hmem : ξ ∈ Sγ := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hξ, h2⟩
        have hne : Sγ.Nonempty := ⟨ξ, hmem⟩
        dsimp only [γ] at h1; simp only [hne, ↓reduceDIte] at h1
        exact not_lt_of_ge (Finset.le_max' Sγ ξ hmem) (lt_of_lt_of_le (Order.lt_succ _) h1)
      set gap := Ordinal.omega0 ^ (K : Ordinal.{u})
      have hγ_gap_lt : γ + gap < ordTrunc β K := by
        have h2 : ordTrunc γ K + Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) ≤ ordTrunc β K :=
          ordTrunc_lt_of_lt_of_dvd hγ_lt_βtr (ordTrunc_dvd β K)
        have hgap_lt : gap < Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
          (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
            (by exact_mod_cast Nat.lt_succ_self K)
        have hsum_lt : γ % Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) + gap <
            Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
          Ordinal.isPrincipal_add_omega0_opow _
            (Ordinal.mod_lt γ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)) hgap_lt
        have hlt3 : γ + gap < ordTrunc γ K + Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) := by
          conv_lhs => rw [← ordTrunc_add_mod γ K]
          rw [add_assoc]; exact add_lt_add_right hsum_lt _
        exact hlt3.trans_le h2
      have hfit_lt : γ + gap + (δ' - ordTrunc β K) < ordTrunc δ K := by
        have h1 : γ + gap + (δ' - ordTrunc β K) ≤ ordTrunc β K + (δ' - ordTrunc β K) :=
          add_le_add_left hγ_gap_lt.le _
        rw [Ordinal.add_sub_cancel_of_le hβtr_le_δ'] at h1
        exact h1.trans_lt hδ'_lt_δtr
      let w := spliceGapWord v hγ_lt_βtr.le hβtr_le_δ' hδ'_lt_δtr.le hδtr_le_α hfit_lt.le
      have hmat1 : ∀ (i : ι) (q p : Q),
          (Φ.aut i).HasRun q (constWord (ordTrunc β K - γ) default) p ↔
          (Φ.aut i).HasRun q (constWord gap default) p := by
        intro i q p
        obtain ⟨η₁, hη₁1, hsub⟩ := sub_of_lt_mult_omegaPow hγ_lt_βtr (ordTrunc_dvd β K)
        have hcc1 : HasCountableCofinality η₁ := by
          apply hasCountableCofinality_of_omegaPow_mul (m := K)
          rw [← hsub, hasCountableCofinality_iff, cof_sub_of_lt hγ_lt_βtr]
          exact hasCountableCofinality_iff.mp hcof
        have hsub' : ordTrunc β K - γ = gap * (Ordinal.omega0 * η₁) := by
          rw [hsub]; dsimp only [gap]
          rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one, mul_assoc]
        have h1ge : (1 : Ordinal.{u}) ≤ Ordinal.omega0 * η₁ :=
          Ordinal.one_lt_omega0.le.trans ((mul_one _).symm.trans_le (mul_le_mul_right hη₁1 _))
        have hc := (Φ.aut i).hasRun_congr hsub' q p (constWord (ordTrunc β K - γ) default)
          (constWord (gap * (Ordinal.omega0 * η₁)) default)
          (fun _ _ _ => by rw [constWord_apply, constWord_apply])
        rw [hc]
        exact (pumpingLemma_countable (Φ.aut i) hQK h1ge
          (hasCountableCofinality_omega_mul hcc1) q p default).symm
      have hmat2 : ∀ (i : ι) (q p : Q),
          (Φ.aut i).HasRun q (constWord (ordTrunc δ K - δ') default) p ↔
          (Φ.aut i).HasRun q
            (constWord (ordTrunc δ K - (γ + gap + (δ' - ordTrunc β K))) default) p :=
        fun i q p => blank_run_equiv_same_cof_mult (Φ.aut i) hQK hδ'_lt_δtr hfit_lt
          (ordTrunc_dvd δ K) q p default
      have hind := spliceGapWord_indistinguishable Φ (E : Set _) v hγ_lt_βtr.le hβtr_le_δ'
        hδ'_lt_δtr.le hδtr_le_α hfit_lt.le hE_empty hv_gap1 hv_gap2 hmat1 hmat2
      -- Map `badV` to `badW` via `ψ`.
      let ψ : Ordinal.{u} → Ordinal.{u} := fun ζ =>
        if ordTrunc β K ≤ ζ ∧ ζ < δ' then γ + gap + (ζ - ordTrunc β K) else ζ
      have hbadW_sub : ∀ ξ ∈ badSet w U, ∃ ζ ∈ badV, ψ ζ = ξ := by
        intro ξ hξ
        have hξw := (mem_badSet_iff.mp hξ).1
        have hξnotU := (mem_badSet_iff.mp hξ).2
        rcases (mem_supp_spliceGapWord_iff v hγ_lt_βtr.le hβtr_le_δ' hδ'_lt_δtr.le hδtr_le_α
          hfit_lt.le).mp hξw with ⟨h1, hξv⟩ | ⟨ζ, hζv, hζ1, hζ2, rfl⟩ | ⟨h4, hξv⟩
        · exact absurd (hβ_min ξ hξv (h1.trans (hγ_lt_βtr.trans_le (ordTrunc_le β K)))) hξnotU
        · refine ⟨ζ, mem_badSet_iff.mpr ⟨hζv, fun hζU => hξnotU ?_⟩, by simp [ψ, hζ1, hζ2]⟩
          exact shift_mem_ordNbhdSet_of_ge_betaTrunc
            ((ordTrunc_le γ K).trans (ord_le_add_right _ _)) hγ_gap_lt hβ_ne hE_gap_γ hζU
            hζ1 (hζ2.trans hδ'_lt_δtr) hδ_le_α
        · refine ⟨ξ, mem_badSet_iff.mpr ⟨hξv, hξnotU⟩, ?_⟩
          have hnot : ¬ (ordTrunc β K ≤ ξ ∧ ξ < δ') := fun h =>
            not_lt_of_ge (hδ'_lt_δtr.le.trans h4) h.2
          simp [ψ, hnot]
      have hcard_le : (badSet w U).card ≤ badV.card := by
        have hsub : badSet w U ⊆ badV.image ψ := fun ξ hξ => by
          obtain ⟨ζ, hζ, rfl⟩ := hbadW_sub ξ hξ
          exact Finset.mem_image_of_mem ψ hζ
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hψβ_eq : ψ β = γ + gap + (β - ordTrunc β K) := by
        simp [ψ, ordTrunc_le β K, hβ_lt_δ']
      have hψβ_lt : ψ β < β := by
        rw [hψβ_eq]
        have hlt1 : γ + gap + (β - ordTrunc β K) <
            ordTrunc γ K + Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) := by
          have h1 : γ + gap < ordTrunc γ K + Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) := by
            have hgap_lt : gap < Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
              (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
                (by exact_mod_cast Nat.lt_succ_self K)
            conv_lhs => rw [← ordTrunc_add_mod γ K]
            rw [add_assoc]
            exact add_lt_add_right (Ordinal.isPrincipal_add_omega0_opow _
              (Ordinal.mod_lt γ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)) hgap_lt) _
          have h2 : β - ordTrunc β K < Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) := by
            have h := ordTrunc_add_ordPoly β K
            have hsub : β - ordTrunc β K = ordPoly (ordCoeff β) K :=
              add_left_cancel (by rw [Ordinal.add_sub_cancel_of_le (ordTrunc_le β K), h])
            rw [hsub]; exact ordPoly_lt _ K
          have h3 : (γ + gap) - ordTrunc γ K < Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
            lt_of_add_lt_add_left (by
              rw [Ordinal.add_sub_cancel_of_le ((ordTrunc_le γ K).trans (ord_le_add_right _ _))]
              exact h1)
          have h4 : γ + gap + (β - ordTrunc β K) =
              ordTrunc γ K + (((γ + gap) - ordTrunc γ K) + (β - ordTrunc β K)) := by
            rw [← add_assoc,
              Ordinal.add_sub_cancel_of_le ((ordTrunc_le γ K).trans (ord_le_add_right _ _))]
          rw [h4]
          exact add_lt_add_right (Ordinal.isPrincipal_add_omega0_opow _ h3 h2) _
        exact (hlt1.trans_le (ordTrunc_lt_of_lt_of_dvd hγ_lt_βtr (ordTrunc_dvd β K))).trans_le
          (ordTrunc_le β K)
      have hψβ_supp : ψ β ∈ w.supp := by
        rw [mem_supp_spliceGapWord_iff]
        exact Or.inr (Or.inl ⟨β, hβ_supp, ordTrunc_le β K, hβ_lt_δ', hψβ_eq⟩)
      refine ⟨w, hind, ?_⟩
      rcases eq_or_lt_of_le hcard_le with hcard_eq | hcard_lt
      · by_cases hψβ_U : ψ β ∈ U
        · left
          have hsub : badSet w U ⊆ (badV.erase β).image ψ := by
            intro ξ hξ
            obtain ⟨ζ, hζ, rfl⟩ := hbadW_sub ξ hξ
            have hζne : ζ ≠ β := fun h => (mem_badSet_iff.mp hξ).2 (h ▸ hψβ_U)
            exact Finset.mem_image_of_mem ψ (Finset.mem_erase.mpr ⟨hζne, hζ⟩)
          calc (badSet w U).card
              ≤ ((badV.erase β).image ψ).card := Finset.card_le_card hsub
            _ ≤ (badV.erase β).card := Finset.card_image_le
            _ < badV.card := Finset.card_erase_lt_of_mem hβ_mem
        · right
          have hmem : ψ β ∈ badSet w U := mem_badSet_iff.mpr ⟨hψβ_supp, hψβ_U⟩
          exact ⟨hcard_eq, ⟨ψ β, hmem⟩, (Finset.min'_le _ _ hmem).trans_lt hψβ_lt⟩
      · exact Or.inl hcard_lt
    · -- **SUBCASE 2.2**: `ordTrunc β K` has UNCOUNTABLE cofinality (`main.tex:890-1037`).
      have hunc : HasUncountableCofinality (ordTrunc β K) :=
        hasUncountableCofinality_iff_not_countable.mpr hcof
      let SγE := (wordSetSupp E).filter (· < ordTrunc β K)
      let γ : Ordinal.{u} := if h : SγE.Nonempty then SγE.max' h + 1 else 0
      have hγ_lt_βtr : γ < ordTrunc β K := by
        dsimp only [γ]; split_ifs with hne
        · rw [← Order.succ_eq_add_one]
          exact hβtr_lim.succ_lt (Finset.mem_filter.mp (Finset.max'_mem SγE hne)).2
        · exact hβtr_pos
      -- Show `ordTrunc γ K = ordTrunc η₀ K` for some `η₀ ∈ supp(E) ∪ {0}`.
      have hγ_tr_src : ∃ η₀ ∈ (wordSetSupp E : Set Ordinal.{u}) ∪ {0, α},
          ordTrunc γ K = ordTrunc η₀ K := by
        dsimp only [γ]; split_ifs with hne
        · refine ⟨SγE.max' hne, Or.inl (Finset.mem_filter.mp (Finset.max'_mem SγE hne)).1,
            ordTrunc_succ _ K⟩
        · exact ⟨0, Or.inr (Or.inl rfl), rfl⟩
      obtain ⟨η₀, hη₀, hγtr_eq⟩ := hγ_tr_src
      have hE_gap_γ : ∀ η ∈ wordSetSupp E, η < γ ∨ δ ≤ η := by
        intro η hη
        rcases hE_split η hη with hlt | hge
        · left
          have hmem : η ∈ SγE := Finset.mem_filter.mpr ⟨hη, hlt⟩
          have hne : SγE.Nonempty := ⟨η, hmem⟩
          dsimp only [γ]; simp only [hne, ↓reduceDIte]
          exact Order.lt_succ_of_le (Finset.le_max' SγE η hmem)
        · exact Or.inr hge
      -- Show `ordTrunc γ K + ω₁ · (K + 1) ≤ ordTrunc β K`.
      have hγtr_K1_le : ordTrunc γ K + Ordinal.omega.{u} 1 * ((K + 1 : ℕ) : Ordinal.{u}) ≤
          ordTrunc β K := by
        have hlt : ordTrunc γ K < ordTrunc β K := (ordTrunc_le γ K).trans_lt hγ_lt_βtr
        have hsub_unc : HasUncountableCofinality (ordTrunc β K - ordTrunc γ K) := by
          rw [hasUncountableCofinality_iff, cof_sub_of_lt hlt]
          exact hasUncountableCofinality_iff.mp hunc
        obtain ⟨q, hq⟩ := omega1_dvd_of_uncountable_cof hsub_unc
        have hq_ge : ((K + 1 : ℕ) : Ordinal.{u}) ≤ q := by
          by_contra hlt'
          obtain ⟨c, hc⟩ :=
            Ordinal.lt_omega0.mp ((not_le.mp hlt').trans (Ordinal.natCast_lt_omega0 (K + 1)))
          have hcK : c ≤ K := Nat.lt_succ_iff.mp (by exact_mod_cast (hc ▸ not_le.mp hlt'))
          have heq : ordTrunc β K = ordTrunc η₀ K + Ordinal.omega.{u} 1 * c := by
            rw [← hγtr_eq, ← hc, ← hq, Ordinal.add_sub_cancel_of_le hlt.le]
          exact hβ_ne η₀ hη₀ c hcK heq
        have hle := add_le_add_right (mul_le_mul_right hq_ge (Ordinal.omega.{u} 1)) (ordTrunc γ K)
        rwa [← hq, Ordinal.add_sub_cancel_of_le hlt.le] at hle
      have hγtr_K_lt : ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) < ordTrunc β K := by
        have h1 : Ordinal.omega.{u} 1 * (K : Ordinal.{u}) <
            Ordinal.omega.{u} 1 * ((K + 1 : ℕ) : Ordinal.{u}) :=
          mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self K)
            (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one)
        exact (add_lt_add_right h1 _).trans_le hγtr_K1_le
      -- Preparatory step: produce `v₁` with `v ~_E^Φ v₁`, same `bad` set, and all
      -- `supp(E ∪ {v₁}) ∩ β_{\sim K}` strictly below `ordTrunc γ K + ω₁ · K`.
      have hprep : ∃ v₁ : FinOrdinalWord α Γ,
          Indistinguishable (Φ.toRelSpecs α) (E : Set _) v v₁ ∧
          badSet v₁ U = badV ∧
          (∀ ξ ∈ v₁.supp, ordTrunc β K ≤ ξ ↔ ξ ∈ v.supp ∧ ordTrunc β K ≤ ξ) ∧
          ∀ ξ ∈ wordSetSupp E ∪ v₁.supp, ξ < ordTrunc β K →
            ξ + 1 < ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) := by
        let Sγ' := (wordSetSupp E ∪ v.supp).filter (· < ordTrunc β K)
        let γ' : Ordinal.{u} := if h : Sγ'.Nonempty then Sγ'.max' h + 1 else 0
        have hγ'_lt_K1 :
            γ' < ordTrunc γ K + Ordinal.omega.{u} 1 * ((K + 1 : ℕ) : Ordinal.{u}) := by
          have hω1_pos : (0 : Ordinal.{u}) < Ordinal.omega.{u} 1 :=
            Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one
          have hω1_lim : Order.IsSuccLimit
              (ordTrunc γ K + Ordinal.omega.{u} 1 * ((K + 1 : ℕ) : Ordinal.{u})) := by
            have hlim1 : Order.IsSuccLimit (Ordinal.omega.{u} 1) :=
              Ordinal.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans
                (hasUncountableCofinality_iff.mp hasUncountableCofinality_omega1))
            have hlim2 :
                Order.IsSuccLimit (Ordinal.omega.{u} 1 * ((K + 1 : ℕ) : Ordinal.{u})) :=
              Ordinal.isSuccLimit_mul_left hlim1 (by exact_mod_cast Nat.succ_pos K)
            exact Ordinal.isSuccLimit_add _ hlim2
          dsimp only [γ']; split_ifs with hne
          · rw [← Order.succ_eq_add_one]
            apply hω1_lim.succ_lt
            have hm := Finset.mem_filter.mp (Finset.max'_mem Sγ' hne)
            set x := Sγ'.max' hne
            have hx_lt_K1 :
                x < ordTrunc γ K + Ordinal.omega.{u} 1 * ((K + 1 : ℕ) : Ordinal.{u}) := by
              rcases Finset.mem_union.mp hm.1 with hxE | hxv
              · have hx_lt_γ : x < γ := (hE_gap_γ x hxE).resolve_right fun hge =>
                  not_lt_of_ge ((ordTrunc_le β K).trans (hβ_le_δ.trans hge)) hm.2
                calc x < γ := hx_lt_γ
                  _ < ordTrunc γ K + Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
                      lt_ordTrunc_add_omegaPow γ K
                  _ < ordTrunc γ K + Ordinal.omega.{u} 1 :=
                      add_lt_add_right (omegaPow_lt_omega1 (K + 1)) _
                  _ = ordTrunc γ K + Ordinal.omega.{u} 1 * 1 := by rw [mul_one]
                  _ ≤ ordTrunc γ K + Ordinal.omega.{u} 1 * ((K + 1 : ℕ) : Ordinal.{u}) :=
                      add_le_add_right (mul_le_mul_right (by exact_mod_cast Nat.succ_pos K) _) _
              · have hxU : x ∈ U := hβ_min x hxv (hm.2.trans_le (ordTrunc_le β K))
                obtain ⟨⟨η, hη, hxη⟩, _⟩ := mem_ordNbhdSet_iff.mp hxU
                have hηtr_le : ordTrunc η K ≤ ordTrunc γ K := by
                  rcases hη with hηE | (hη0 | hηα)
                  · rcases hE_gap_γ η hηE with hlt | hge
                    · exact ordTrunc_mono hlt.le K
                    · exfalso
                      have hxtr_lt : ordTrunc x K < ordTrunc η K :=
                        ((ordTrunc_le x K).trans_lt hm.2).trans_le
                          (hβtr_lt_δtr.le.trans (ordTrunc_mono hge K))
                      rcases mem_ordNbhd_iff.mp hxη with rfl | ⟨htr, _⟩ | ⟨c, _, _, htr, _⟩
                      · exact lt_irrefl _ hxtr_lt
                      · exact hxtr_lt.ne htr
                      · exact not_lt_of_ge (htr ▸ ord_le_add_right _ _) hxtr_lt
                  · rw [hη0, ordTrunc_zero]; exact zero_le
                  · exfalso
                    rw [Set.mem_singleton_iff] at hηα
                    rw [hηα] at hxη
                    have hxtr_lt : ordTrunc x K < ordTrunc α K :=
                      ((ordTrunc_le x K).trans_lt hm.2).trans_le
                        (hβtr_lt_δtr.le.trans (ordTrunc_mono hδ_le_α K))
                    rcases mem_ordNbhd_iff.mp hxη with hxeq | ⟨htr, _⟩ | ⟨c, _, _, htr, _⟩
                    · rw [hxeq] at hxtr_lt; exact lt_irrefl _ hxtr_lt
                    · exact hxtr_lt.ne htr
                    · exact not_lt_of_ge (htr ▸ ord_le_add_right _ _) hxtr_lt
                have hxtr_le :
                    ordTrunc x K ≤ ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) := by
                  rcases mem_ordNbhd_iff.mp hxη with rfl | ⟨htr, _⟩ | ⟨c, _, hcK, htr, _⟩
                  · exact hηtr_le.trans (ord_le_add_right _ _)
                  · exact (htr ▸ hηtr_le).trans (ord_le_add_right _ _)
                  · rw [htr]
                    exact add_le_add hηtr_le (mul_le_mul_right (by exact_mod_cast hcK) _)
                calc x < ordTrunc x K + Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
                      lt_ordTrunc_add_omegaPow x K
                  _ < ordTrunc x K + Ordinal.omega.{u} 1 :=
                      add_lt_add_right (omegaPow_lt_omega1 (K + 1)) _
                  _ ≤ ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) +
                        Ordinal.omega.{u} 1 := add_le_add_left hxtr_le _
                  _ = ordTrunc γ K + Ordinal.omega.{u} 1 * ((K + 1 : ℕ) : Ordinal.{u}) := by
                      rw [add_assoc, Nat.cast_add, Nat.cast_one, mul_add_one]
            exact hx_lt_K1
          · have hpos : (0 : Ordinal.{u}) < ((K + 1 : ℕ) : Ordinal.{u}) := by
              exact_mod_cast Nat.succ_pos K
            exact lt_of_lt_of_le
              (by simpa [mul_zero] using mul_lt_mul_of_pos_left hpos hω1_pos)
              (ord_le_add_left _ _)
        by_cases hγ'_small : γ' < ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u})
        · refine ⟨v, indistinguishable_refl _ _ v, rfl,
            fun ξ hξ => ⟨fun h => ⟨hξ, h⟩, fun h => h.2⟩, fun ξ hξ hlt => ?_⟩
          have hmem : ξ ∈ Sγ' := Finset.mem_filter.mpr ⟨hξ, hlt⟩
          have hne : Sγ'.Nonempty := ⟨ξ, hmem⟩
          have hle : ξ + 1 ≤ γ' := by
            dsimp only [γ']; simp only [hne, ↓reduceDIte]
            exact add_le_add_left (Finset.le_max' Sγ' ξ hmem) 1
          exact hle.trans_lt hγ'_small
        · -- `ordTrunc γ K + ω₁ · K ≤ γ' < ordTrunc γ K + ω₁ · (K + 1) ≤ ordTrunc β K`.
          have hγ'_ge_K : ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) ≤ γ' :=
            not_lt.mp hγ'_small
          have hγ'_lt_βtr : γ' < ordTrunc β K := hγ'_lt_K1.trans_le hγtr_K1_le
          have hγ_le_add : ∀ c : ℕ, 1 ≤ c →
              γ + Ordinal.omega.{u} 1 * (c : Ordinal.{u}) =
                ordTrunc γ K + Ordinal.omega.{u} 1 * (c : Ordinal.{u}) := by
            intro c hc
            conv_lhs => rw [← ordTrunc_add_mod γ K]
            rw [add_assoc, omega1_add_eq_of_lt
              ((Ordinal.mod_lt γ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)).trans
                (omegaPow_lt_omega1 (K + 1))) hc]
          have hγ_le_pos : ∀ c : ℕ, 1 ≤ c →
              γ ≤ ordTrunc γ K + Ordinal.omega.{u} 1 * (c : Ordinal.{u}) := fun c hc => by
            rw [← hγ_le_add c hc]; exact ord_le_add_right _ _
          have hpos_le_γ' : ∀ c : ℕ, c ≤ K →
              ordTrunc γ K + Ordinal.omega.{u} 1 * (c : Ordinal.{u}) ≤ γ' := fun c hc =>
            (add_le_add_right (mul_le_mul_right (by exact_mod_cast hc) _) _).trans hγ'_ge_K
          -- Pigeonhole on `Fin K` via `k ↦ k.1 + 1 ∈ {1, ..., K}` (size `K > 2^{|Q|^2 · |ι|}`).
          let segP (idx : ι) (c : Fin K) :
              Iio (ordTrunc γ K + Ordinal.omega.{u} 1 * ((c.1 + 1 : ℕ) : Ordinal.{u}) - γ) →
                (Fin (Φ.paramArity idx + 1) → Γ) :=
            fun ξ => Fin.cons (sliceWord v.toFun γ
              (ordTrunc γ K + Ordinal.omega.{u} 1 * ((c.1 + 1 : ℕ) : Ordinal.{u}))
              (hγ_le_pos (c.1 + 1) (Nat.succ_pos _))
              ((hpos_le_γ' (c.1 + 1) c.2).trans
                (hγ'_lt_βtr.le.trans ((ordTrunc_le β K).trans hβ_lt_α.le)))
              ξ) default
          let sigP : Fin K → (ι → Q × Q → Bool) := fun c idx p =>
            decide ((Φ.aut idx).HasRun p.1 (segP idx c) p.2)
          have hcard_lt : Fintype.card (ι → Q × Q → Bool) < Fintype.card (Fin K) := by
            simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, K]
            rw [growthK_eq]
            exact Nat.lt_succ_self _
          obtain ⟨c₁, c₂, hne, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt sigP hcard_lt
          have hex : ∃ (i₁ j₁ : ℕ) (_ : 1 ≤ i₁) (_ : i₁ < j₁) (_ : j₁ ≤ K),
              ∀ (idx : ι) (q p : Q),
                (Φ.aut idx).HasRun q
                  (fun ξ : Iio (ordTrunc γ K + Ordinal.omega.{u} 1 * (j₁ : Ordinal.{u}) - γ) =>
                    Fin.cons (sliceWord v.toFun γ
                      (ordTrunc γ K + Ordinal.omega.{u} 1 * (j₁ : Ordinal.{u}))
                      (hγ_le_pos j₁ (by omega))
                      ((hpos_le_γ' j₁ (by omega)).trans
                        (hγ'_lt_βtr.le.trans ((ordTrunc_le β K).trans hβ_lt_α.le)))
                      ξ) default) p ↔
                (Φ.aut idx).HasRun q
                  (fun ξ : Iio (ordTrunc γ K + Ordinal.omega.{u} 1 * (i₁ : Ordinal.{u}) - γ) =>
                    Fin.cons (sliceWord v.toFun γ
                      (ordTrunc γ K + Ordinal.omega.{u} 1 * (i₁ : Ordinal.{u}))
                      (hγ_le_pos i₁ (by omega))
                      ((hpos_le_γ' i₁ (by omega)).trans
                        (hγ'_lt_βtr.le.trans ((ordTrunc_le β K).trans hβ_lt_α.le)))
                      ξ) default) p := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · refine ⟨c₁.1 + 1, c₂.1 + 1, Nat.succ_pos _, Nat.succ_lt_succ hlt, c₂.2,
                fun idx q p => ?_⟩
              have h := congrFun (congrFun hsig idx) (q, p)
              simpa [sigP, segP] using h.symm
            · refine ⟨c₂.1 + 1, c₁.1 + 1, Nat.succ_pos _, Nat.succ_lt_succ hgt, c₁.2,
                fun idx q p => ?_⟩
              have h := congrFun (congrFun hsig idx) (q, p)
              simpa [sigP, segP] using h
          obtain ⟨i₁, j₁, hi1, hij, hjK, hseg⟩ := hex
          set a := ordTrunc γ K + Ordinal.omega.{u} 1 * (i₁ : Ordinal.{u})
          set b := ordTrunc γ K + Ordinal.omega.{u} 1 * (j₁ : Ordinal.{u})
          have hab : a ≤ b := add_le_add_right (mul_le_mul_right (by exact_mod_cast hij.le) _) _
          have hbc : b ≤ γ' := hpos_le_γ' j₁ hjK
          -- Compute `a + 0 + (γ' - b) < ordTrunc γ K + ω₁ · K`.
          have hγ'_lt_add1 : γ' < (ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u})) +
              Ordinal.omega.{u} 1 * ((0 + 1 : ℕ) : Ordinal.{u}) := by
            have heq : (ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u})) +
                Ordinal.omega.{u} 1 * ((0 + 1 : ℕ) : Ordinal.{u}) =
                ordTrunc γ K + Ordinal.omega.{u} 1 * ((K + 1 : ℕ) : Ordinal.{u}) := by
              rw [zero_add, Nat.cast_one, mul_one, add_assoc]
              congr 1; rw [Nat.cast_add, Nat.cast_one, mul_add_one]
            rw [heq]; exact hγ'_lt_K1
          obtain ⟨c_γ', r_γ', hc_γ', hr_γ', hγ'_decomp⟩ :=
            exists_omega1_decomp hγ'_ge_K hγ'_lt_add1
          have hc_γ'_0 : c_γ' = 0 := by omega
          subst hc_γ'_0
          simp only [Nat.cast_zero, mul_zero, add_zero] at hγ'_decomp
          have hsub_γ' : γ' - b = Ordinal.omega.{u} 1 * ((K - j₁ : ℕ) : Ordinal.{u}) + r_γ' := by
            apply add_left_cancel (a := b)
            have hKeq : j₁ + (K - j₁) = K := by omega
            calc b + (γ' - b) = γ' := Ordinal.add_sub_cancel_of_le hbc
              _ = ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) + r_γ' := hγ'_decomp
              _ = ordTrunc γ K + Ordinal.omega.{u} 1 * ((j₁ + (K - j₁) : ℕ) : Ordinal.{u}) +
                    r_γ' := by rw [hKeq]
              _ = b + (Ordinal.omega.{u} 1 * ((K - j₁ : ℕ) : Ordinal.{u}) + r_γ') := by
                    dsimp only [b]; simp only [Nat.cast_add, mul_add, add_assoc]
          have hfit_lt_K :
              a + 0 + (γ' - b) < ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) := by
            rw [add_zero, hsub_γ']
            dsimp only [a]
            rw [← add_assoc, add_assoc (ordTrunc γ K), ← mul_add, ← Nat.cast_add]
            calc ordTrunc γ K + Ordinal.omega.{u} 1 * ((i₁ + (K - j₁) : ℕ) : Ordinal.{u}) + r_γ'
                < ordTrunc γ K + Ordinal.omega.{u} 1 * ((i₁ + (K - j₁) : ℕ) : Ordinal.{u}) +
                    Ordinal.omega.{u} 1 := add_lt_add_right hr_γ' _
              _ = ordTrunc γ K +
                    Ordinal.omega.{u} 1 * ((i₁ + (K - j₁) + 1 : ℕ) : Ordinal.{u}) := by
                  rw [add_assoc]; congr 1
                  conv_rhs => rw [Nat.cast_add, Nat.cast_one, mul_add_one]
              _ ≤ ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) :=
                  add_le_add_right (mul_le_mul_right
                    (by exact_mod_cast (by omega : i₁ + (K - j₁) + 1 ≤ K)) _) _
          have hfit_lt_βtr : a + 0 + (γ' - b) < ordTrunc β K := hfit_lt_K.trans hγtr_K_lt
          have hE_empty' : ∀ e ∈ (E : Set (FinOrdinalWord α Γ)), ∀ ξ ∈ e.supp,
              ¬ (γ ≤ ξ ∧ ξ < ordTrunc β K) := by
            rintro e he ξ hξ ⟨h1, h2⟩
            rcases hE_gap_γ ξ (mem_wordSetSupp_iff.mpr ⟨e, he, hξ⟩) with hlt | hge
            · exact not_lt_of_ge h1 hlt
            · exact not_lt_of_ge ((ordTrunc_le β K).trans (hβ_le_δ.trans hge)) h2
          have hv_gap2' : ∀ ξ ∈ v.supp, ¬ (γ' ≤ ξ ∧ ξ < ordTrunc β K) := by
            rintro ξ hξ ⟨h1, h2⟩
            have hmem : ξ ∈ Sγ' := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hξ, h2⟩
            have hne : Sγ'.Nonempty := ⟨ξ, hmem⟩
            dsimp only [γ'] at h1; simp only [hne, ↓reduceDIte] at h1
            exact not_lt_of_ge (Finset.le_max' Sγ' ξ hmem) (lt_of_lt_of_le (Order.lt_succ _) h1)
          have hmat2' : ∀ (idx : ι) (q p : Q),
              (Φ.aut idx).HasRun q (constWord (ordTrunc β K - γ') default) p ↔
              (Φ.aut idx).HasRun q (constWord (ordTrunc β K - (a + 0 + (γ' - b))) default) p :=
            fun idx q p => blank_run_equiv_same_cof_mult (Φ.aut idx) hQK hγ'_lt_βtr hfit_lt_βtr
              (ordTrunc_dvd β K) q p default
          let v₁ := spliceGapWord v hab hbc hγ'_lt_βtr.le
            ((ordTrunc_le β K).trans hβ_lt_α.le) hfit_lt_βtr.le
          have hind₁ := spliceGapWord_zero_indistinguishable Φ (E : Set _) v
            (hγ_le_pos i₁ hi1) hab hbc hγ'_lt_βtr.le ((ordTrunc_le β K).trans hβ_lt_α.le)
            hfit_lt_βtr.le hE_empty' hv_gap2' hseg hmat2'
          -- Every `ξ ∈ v₁.supp` below `ordTrunc β K` is in `U` and `< ordTrunc γ K + ω₁ · K`!
          have hv₁_lt_U : ∀ ξ ∈ v₁.supp, ξ < ordTrunc β K →
              ξ ∈ U ∧ ξ + 1 < ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) := by
            intro ξ hξ hlt_β
            have hω1_lim_K :
                Order.IsSuccLimit (ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u})) :=
              Ordinal.isSuccLimit_add _ (Ordinal.isSuccLimit_mul_left
                (Ordinal.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans
                  (hasUncountableCofinality_iff.mp hasUncountableCofinality_omega1)))
                (by exact_mod_cast hK1))
            rcases (mem_supp_spliceGapWord_iff v hab hbc hγ'_lt_βtr.le
              ((ordTrunc_le β K).trans hβ_lt_α.le) hfit_lt_βtr.le).mp hξ with
              ⟨h1, hξv⟩ | ⟨ζ, hζv, hζ1, hζ2, rfl⟩ | ⟨h4, _⟩
            · refine ⟨hβ_min ξ hξv (hlt_β.trans_le (ordTrunc_le β K)), ?_⟩
              rw [← Order.succ_eq_add_one]
              apply hω1_lim_K.succ_lt
              exact h1.trans_le
                (add_le_add_right (mul_le_mul_right (by exact_mod_cast (by omega : i₁ ≤ K)) _) _)
            · have hζU : ζ ∈ U := hβ_min ζ hζv ((hζ2.trans hγ'_lt_βtr).trans_le (ordTrunc_le β K))
              have hnew_lt_K :
                  a + 0 + (ζ - b) < ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) := by
                have hτ : ζ - b < γ' - b :=
                  lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hζ1,
                    Ordinal.add_sub_cancel_of_le hbc]; exact hζ2)
                exact (add_lt_add_right hτ (a + 0)).trans hfit_lt_K
              refine ⟨?_, ?_⟩
              · -- Show `a + 0 + (ζ - b) ∈ U`.
                obtain ⟨⟨η, hη, hζη⟩, _⟩ := mem_ordNbhdSet_iff.mp hζU
                have hηtr_le : ordTrunc η K ≤ ordTrunc γ K := by
                  rcases hη with hηE | (hη0 | hηα)
                  · rcases hE_gap_γ η hηE with hlt | hge
                    · exact ordTrunc_mono hlt.le K
                    · exfalso
                      have hζtr_lt : ordTrunc ζ K < ordTrunc η K :=
                        ((ordTrunc_le ζ K).trans_lt (hζ2.trans hγ'_lt_βtr)).trans_le
                          (hβtr_lt_δtr.le.trans (ordTrunc_mono hge K))
                      rcases mem_ordNbhd_iff.mp hζη with rfl | ⟨htr, _⟩ | ⟨c, _, _, htr, _⟩
                      · exact lt_irrefl _ hζtr_lt
                      · exact hζtr_lt.ne htr
                      · exact not_lt_of_ge (htr ▸ ord_le_add_right _ _) hζtr_lt
                  · rw [hη0, ordTrunc_zero]; exact zero_le
                  · exfalso
                    rw [Set.mem_singleton_iff] at hηα
                    rw [hηα] at hζη
                    have hζtr_lt : ordTrunc ζ K < ordTrunc α K :=
                      ((ordTrunc_le ζ K).trans_lt (hζ2.trans hγ'_lt_βtr)).trans_le
                        (hβtr_lt_δtr.le.trans (ordTrunc_mono hδ_le_α K))
                    rcases mem_ordNbhd_iff.mp hζη with rfl | ⟨htr, _⟩ | ⟨c, _, _, htr, _⟩
                    · exact lt_irrefl _ hζtr_lt
                    · exact hζtr_lt.ne htr
                    · exact not_lt_of_ge (htr ▸ ord_le_add_right _ _) hζtr_lt
                have hζ_gt_η : ordTrunc η K < ordTrunc ζ K := by
                  have hpos_j1 : (0 : Ordinal.{u}) < (j₁ : Ordinal.{u}) := by
                    exact_mod_cast (by omega : 0 < j₁)
                  have h1 : ordTrunc η K < b := by
                    dsimp only [b]
                    exact hηtr_le.trans_lt (lt_add_of_pos_right _ (by
                      simpa [mul_zero] using mul_lt_mul_of_pos_left hpos_j1
                        (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one)))
                  have hb_dvd : Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) ∣ b := by
                    obtain ⟨q₁, hq₁⟩ := ordTrunc_dvd γ K
                    obtain ⟨q₂, hq₂⟩ := omegaPow_dvd_omega1.{u} (K + 1)
                    exact ⟨q₁ + q₂ * (j₁ : Ordinal.{u}), by
                      dsimp only [b]; rw [mul_add, ← hq₁, ← mul_assoc, ← hq₂]⟩
                  have hb_tr : ordTrunc b K = b := ordTrunc_of_dvd hb_dvd
                  exact h1.trans_le (hb_tr ▸ ordTrunc_mono hζ1 K)
                have hclause3 : ∃ c : ℕ, 1 ≤ c ∧ c ≤ K ∧
                    ordTrunc ζ K = ordTrunc η K + Ordinal.omega.{u} 1 * c ∧
                    ∀ i ≤ K, ordCoeff ζ i ≤ K := by
                  rcases mem_ordNbhd_iff.mp hζη with rfl | ⟨htr, _⟩ | h3
                  · exact absurd hζ_gt_η (lt_irrefl _)
                  · exact absurd htr hζ_gt_η.ne'
                  · exact h3
                obtain ⟨c, hc1, hcK, hζtr_eq, hζcoeff⟩ := hclause3
                have hγtr_lt_c :
                    ordTrunc γ K < ordTrunc η K + Ordinal.omega.{u} 1 * (c : Ordinal.{u}) := by
                  have hpos_j1 : (0 : Ordinal.{u}) < (j₁ : Ordinal.{u}) := by
                    exact_mod_cast (by omega : 0 < j₁)
                  have h1 : ordTrunc γ K < b := by
                    dsimp only [b]; exact lt_add_of_pos_right _ (by
                      simpa [mul_zero] using mul_lt_mul_of_pos_left hpos_j1
                        (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one))
                  have hb_dvd : Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) ∣ b := by
                    obtain ⟨q₁, hq₁⟩ := ordTrunc_dvd γ K
                    obtain ⟨q₂, hq₂⟩ := omegaPow_dvd_omega1.{u} (K + 1)
                    exact ⟨q₁ + q₂ * (j₁ : Ordinal.{u}), by
                      dsimp only [b]; rw [mul_add, ← hq₁, ← mul_assoc, ← hq₂]⟩
                  exact h1.trans_le (hζtr_eq ▸ (ordTrunc_of_dvd hb_dvd ▸ ordTrunc_mono hζ1 K))
                obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hc1)
                obtain ⟨c_γ, ρ_γ, hc_γ_le, hρ_γ_lt, hγ_decomp⟩ :=
                  exists_omega1_decomp hηtr_le hγtr_lt_c
                have hb_eq :
                    b = ordTrunc η K + Ordinal.omega.{u} 1 * ((c_γ + j₁ : ℕ) : Ordinal.{u}) := by
                  dsimp only [b]; rw [hγ_decomp, add_assoc (ordTrunc η K + _),
                    omega1_add_eq_of_lt hρ_γ_lt (by omega), add_assoc, ← mul_add, ← Nat.cast_add]
                have ha_eq :
                    a = ordTrunc η K + Ordinal.omega.{u} 1 * ((c_γ + i₁ : ℕ) : Ordinal.{u}) := by
                  dsimp only [a]; rw [hγ_decomp, add_assoc (ordTrunc η K + _),
                    omega1_add_eq_of_lt hρ_γ_lt hi1, add_assoc, ← mul_add, ← Nat.cast_add]
                have hcj_le : c_γ + j₁ ≤ c' + 1 := by
                  by_contra hgt
                  have hlt_c : c' + 1 < c_γ + j₁ := not_le.mp hgt
                  have hζ_lt_b : ζ < b := by
                    rw [← ordTrunc_add_ordPoly ζ K, hζtr_eq, hb_eq]
                    calc ordTrunc η K + Ordinal.omega.{u} 1 * ((c' + 1 : ℕ) : Ordinal.{u}) +
                            ordPoly (ordCoeff ζ) K
                        < ordTrunc η K + Ordinal.omega.{u} 1 * ((c' + 1 : ℕ) : Ordinal.{u}) +
                            Ordinal.omega.{u} 1 :=
                          add_lt_add_right ((ordPoly_lt _ K).trans (omegaPow_lt_omega1 (K + 1))) _
                      _ = ordTrunc η K + Ordinal.omega.{u} 1 * ((c' + 2 : ℕ) : Ordinal.{u}) := by
                          rw [add_assoc, show (c' + 2 : ℕ) = (c' + 1) + 1 from rfl]; congr 1
                          conv_rhs => rw [Nat.cast_add, Nat.cast_one, mul_add_one]
                      _ ≤ ordTrunc η K + Ordinal.omega.{u} 1 * ((c_γ + j₁ : ℕ) : Ordinal.{u}) :=
                          add_le_add_right
                            (mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt hlt_c) _) _
                  exact not_lt_of_ge hζ1 hζ_lt_b
                have hsub_ζ : ζ - b =
                    Ordinal.omega.{u} 1 * ((c' + 1 - (c_γ + j₁) : ℕ) : Ordinal.{u}) +
                      ordPoly (ordCoeff ζ) K := by
                  apply add_left_cancel (a := b)
                  have hc_eq : c_γ + j₁ + (c' + 1 - (c_γ + j₁)) = c' + 1 := by omega
                  calc b + (ζ - b) = ζ := Ordinal.add_sub_cancel_of_le hζ1
                    _ = ordTrunc ζ K + ordPoly (ordCoeff ζ) K := (ordTrunc_add_ordPoly ζ K).symm
                    _ = ordTrunc η K + Ordinal.omega.{u} 1 * ((c' + 1 : ℕ) : Ordinal.{u}) +
                          ordPoly (ordCoeff ζ) K := by rw [hζtr_eq]
                    _ = ordTrunc η K +
                          Ordinal.omega.{u} 1 *
                            ((c_γ + j₁ + (c' + 1 - (c_γ + j₁)) : ℕ) : Ordinal.{u}) +
                          ordPoly (ordCoeff ζ) K := by rw [hc_eq]
                    _ = b + (Ordinal.omega.{u} 1 * ((c' + 1 - (c_γ + j₁) : ℕ) : Ordinal.{u}) +
                          ordPoly (ordCoeff ζ) K) := by
                          rw [hb_eq]; simp only [Nat.cast_add, mul_add, add_assoc]
                set cnew := c_γ + i₁ + (c' + 1 - (c_γ + j₁))
                have hnew_eq : a + 0 + (ζ - b) =
                    (ordTrunc η K + Ordinal.omega.{u} 1 * (cnew : Ordinal.{u})) +
                      ordPoly (ordCoeff ζ) K := by
                  rw [add_zero, hsub_ζ, ha_eq, ← add_assoc, add_assoc (ordTrunc η K), ← mul_add,
                    ← Nat.cast_add]
                obtain ⟨q₁, hq₁⟩ := ordTrunc_dvd η K
                obtain ⟨q₂, hq₂⟩ := omegaPow_dvd_omega1.{u} (K + 1)
                have hbase : ordTrunc η K + Ordinal.omega.{u} 1 * (cnew : Ordinal.{u}) =
                    Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) *
                      (q₁ + q₂ * (cnew : Ordinal.{u})) := by
                  rw [mul_add, ← hq₁, ← mul_assoc, ← hq₂]
                refine mem_ordNbhdSet_iff.mpr ⟨⟨η, hη, ?_⟩,
                  hnew_lt_K.trans (hγtr_K_lt.trans ((ordTrunc_le β K).trans_lt hβ_lt_α))⟩
                rw [mem_ordNbhd_iff]
                refine Or.inr (Or.inr ⟨cnew, by omega, by omega, ?_, ?_⟩)
                · rw [hnew_eq, hbase, ordTrunc_add_lt (ordPoly_lt _ K)]
                · intro idx hidx
                  rw [hnew_eq, hbase, ordCoeff_of_decomp hidx]; exact hζcoeff idx hidx
              · rw [← Order.succ_eq_add_one]; exact hω1_lim_K.succ_lt hnew_lt_K
            · exact absurd hlt_β (not_lt_of_ge h4)
          -- Verify `v₁.supp` matches `v.supp` on `[ordTrunc β K, α)`!
          have hv₁_ge : ∀ ξ, ordTrunc β K ≤ ξ → (ξ ∈ v₁.supp ↔ ξ ∈ v.supp) := by
            intro ξ hξ
            rw [mem_supp_spliceGapWord_iff]
            constructor
            · rintro (⟨h1, _⟩ | ⟨ζ, _, hζ1, hζ2, rfl⟩ | ⟨_, hv⟩)
              · exact absurd h1 (not_lt_of_ge (((hab.trans hbc).trans hγ'_lt_βtr.le).trans hξ))
              · exact absurd hξ (not_le.mpr ((add_lt_add_right
                  (lt_of_add_lt_add_left (by rw [Ordinal.add_sub_cancel_of_le hζ1,
                    Ordinal.add_sub_cancel_of_le hbc]; exact hζ2)) (a + 0)).trans hfit_lt_βtr))
              · exact hv
            · intro hv; exact Or.inr (Or.inr ⟨hξ, hv⟩)
          have hbad_eq : badSet v₁ U = badV := by
            ext ξ; simp only [mem_badSet_iff, badV]
            by_cases hlt : ξ < ordTrunc β K
            · constructor
              · rintro ⟨h1, h2⟩; exact absurd (hv₁_lt_U ξ h1 hlt).1 h2
              · rintro ⟨h1, h2⟩; exact absurd (hβ_min ξ h1 (hlt.trans_le (ordTrunc_le β K))) h2
            · have hge : ordTrunc β K ≤ ξ := not_lt.mp hlt
              rw [hv₁_ge ξ hge]
          refine ⟨v₁, hind₁, hbad_eq,
            fun ξ hξ => ⟨fun h => ⟨(hv₁_ge ξ h).mp hξ, h⟩, fun h => h.2⟩,
            fun ξ hξ hlt => ?_⟩
          rcases Finset.mem_union.mp hξ with hξE | hξv₁
          · have hω1_lim_K :
                Order.IsSuccLimit (ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u})) :=
              Ordinal.isSuccLimit_add _ (Ordinal.isSuccLimit_mul_left
                (Ordinal.one_lt_cof_iff.mp (Cardinal.one_lt_aleph0.trans
                  (hasUncountableCofinality_iff.mp hasUncountableCofinality_omega1)))
                (by exact_mod_cast hK1))
            rw [← Order.succ_eq_add_one]
            apply hω1_lim_K.succ_lt
            have hξ_lt_γ : ξ < γ := (hE_gap_γ ξ hξE).resolve_right fun hge =>
              not_lt_of_ge ((ordTrunc_le β K).trans (hβ_le_δ.trans hge)) hlt
            calc ξ < γ := hξ_lt_γ
              _ < ordTrunc γ K + Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) :=
                  lt_ordTrunc_add_omegaPow γ K
              _ < ordTrunc γ K + Ordinal.omega.{u} 1 :=
                  add_lt_add_right (omegaPow_lt_omega1 (K + 1)) _
              _ = ordTrunc γ K + Ordinal.omega.{u} 1 * 1 := by rw [mul_one]
              _ ≤ ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) :=
                  add_le_add_right (mul_le_mul_right (by exact_mod_cast hK1) _) _
          · exact (hv₁_lt_U ξ hξv₁ hlt).2
      -- Now run the main uncountable-cofinality splice on `v₁` (`main.tex:980-1036`)!
      obtain ⟨v₁, hind₁, hbad₁, _, hv₁_lt_K⟩ := hprep
      let Sγ₁ := (wordSetSupp E ∪ v₁.supp).filter (· < ordTrunc β K)
      let γ₁' : Ordinal.{u} := if h : Sγ₁.Nonempty then Sγ₁.max' h + 1 else 0
      have hγ₁'_lt_K : γ₁' < ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) := by
        dsimp only [γ₁']; split_ifs with hne
        · have hm := Finset.mem_filter.mp (Finset.max'_mem Sγ₁ hne)
          exact hv₁_lt_K _ hm.1 hm.2
        · have hpos_K : (0 : Ordinal.{u}) < (K : Ordinal.{u}) := by exact_mod_cast hK1
          have hmul_pos : (0 : Ordinal.{u}) < Ordinal.omega.{u} 1 * (K : Ordinal.{u}) := by
            simpa [mul_zero] using mul_lt_mul_of_pos_left hpos_K
              (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one)
          exact lt_of_lt_of_le hmul_pos (ord_le_add_left _ _)
      have hγ₁'_add_o1 : γ₁' + Ordinal.omega.{u} 1 ≤
          ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) := by
        by_cases hge : ordTrunc γ K ≤ γ₁'
        · obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hK1)
          have hγ₁'_lt_K' :
              γ₁' < ordTrunc γ K + Ordinal.omega.{u} 1 * ((K' + 1 : ℕ) : Ordinal.{u}) := by
            rw [← Nat.succ_eq_add_one, ← hK']; exact hγ₁'_lt_K
          obtain ⟨c₀, r₀, hc₀, hr₀, hdecomp⟩ := exists_omega1_decomp hge hγ₁'_lt_K'
          rw [hdecomp, add_assoc (ordTrunc γ K + _),
            add_eq_of_uncountable_cof hasUncountableCofinality_omega1 hr₀,
            add_assoc, ← mul_add_one]
          have hle : ((c₀ + 1 : ℕ) : Ordinal.{u}) ≤ (K : Ordinal.{u}) := by
            exact_mod_cast (by omega : c₀ + 1 ≤ K)
          simpa [Nat.cast_add, Nat.cast_one] using
            add_le_add_right (mul_le_mul_right hle (Ordinal.omega.{u} 1)) (ordTrunc γ K)
        · have hlt : γ₁' < ordTrunc γ K := not_le.mp hge
          calc γ₁' + Ordinal.omega.{u} 1
              ≤ ordTrunc γ K + Ordinal.omega.{u} 1 := add_le_add_left hlt.le _
            _ = ordTrunc γ K + Ordinal.omega.{u} 1 * 1 := by rw [mul_one]
            _ ≤ ordTrunc γ K + Ordinal.omega.{u} 1 * (K : Ordinal.{u}) :=
                add_le_add_right (mul_le_mul_right (by exact_mod_cast hK1) _) _
      have hγ₁'_lt_βtr : γ₁' < ordTrunc β K :=
        (ord_le_add_right γ₁' (Ordinal.omega.{u} 1)).trans_lt (hγ₁'_add_o1.trans_lt hγtr_K_lt)
      have hβ_in_v₁ : β ∈ v₁.supp := by
        have hm : β ∈ badSet v₁ U := hbad₁.symm ▸ hβ_mem
        exact (mem_badSet_iff.mp hm).1
      let Sδ₁' := v₁.supp.filter (· < ordTrunc δ K)
      have hSδ₁'_ne : Sδ₁'.Nonempty := ⟨β, Finset.mem_filter.mpr ⟨hβ_in_v₁, hβ_lt_δtr⟩⟩
      let δ₁' := Sδ₁'.max' hSδ₁'_ne + 1
      have hβ_lt_δ₁' : β < δ₁' :=
        Order.lt_succ_of_le (Finset.le_max' Sδ₁' β (Finset.mem_filter.mpr ⟨hβ_in_v₁, hβ_lt_δtr⟩))
      have hβtr_le_δ₁' : ordTrunc β K ≤ δ₁' := (ordTrunc_le β K).trans hβ_lt_δ₁'.le
      have hδ₁'_lt_δtr : δ₁' < ordTrunc δ K := by
        dsimp only [δ₁']
        rw [← Order.succ_eq_add_one]
        exact hδtr_lim.succ_lt (Finset.mem_filter.mp (Finset.max'_mem Sδ₁' hSδ₁'_ne)).2
      have hfit_lt : γ₁' + Ordinal.omega.{u} 1 + (δ₁' - ordTrunc β K) < ordTrunc δ K := by
        have h1 : γ₁' + Ordinal.omega.{u} 1 + (δ₁' - ordTrunc β K) ≤
            ordTrunc β K + (δ₁' - ordTrunc β K) :=
          add_le_add_left (hγ₁'_add_o1.trans_lt hγtr_K_lt).le _
        rw [Ordinal.add_sub_cancel_of_le hβtr_le_δ₁'] at h1
        exact h1.trans_lt hδ₁'_lt_δtr
      have hE_empty₁ : ∀ e ∈ (E : Set (FinOrdinalWord α Γ)), ∀ ξ ∈ e.supp,
          ¬ (γ₁' ≤ ξ ∧ ξ < ordTrunc δ K) := by
        rintro e he ξ hξ ⟨h1, h2⟩
        rcases hE_split ξ (mem_wordSetSupp_iff.mpr ⟨e, he, hξ⟩) with hlt | hge
        · have hmem : ξ ∈ Sγ₁ :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ (mem_wordSetSupp_iff.mpr ⟨e, he, hξ⟩), hlt⟩
          have hne : Sγ₁.Nonempty := ⟨ξ, hmem⟩
          dsimp only [γ₁'] at h1; simp only [hne, ↓reduceDIte] at h1
          exact not_lt_of_ge (Finset.le_max' Sγ₁ ξ hmem) (lt_of_lt_of_le (Order.lt_succ _) h1)
        · exact not_lt_of_ge ((ordTrunc_le δ K).trans hge) h2
      have hv₁_gap1 : ∀ ξ ∈ v₁.supp, ¬ (γ₁' ≤ ξ ∧ ξ < ordTrunc β K) := by
        rintro ξ hξ ⟨h1, h2⟩
        have hmem : ξ ∈ Sγ₁ := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hξ, h2⟩
        have hne : Sγ₁.Nonempty := ⟨ξ, hmem⟩
        dsimp only [γ₁'] at h1; simp only [hne, ↓reduceDIte] at h1
        exact not_lt_of_ge (Finset.le_max' Sγ₁ ξ hmem) (lt_of_lt_of_le (Order.lt_succ _) h1)
      have hv₁_gap2 : ∀ ξ ∈ v₁.supp, ¬ (δ₁' ≤ ξ ∧ ξ < ordTrunc δ K) := by
        rintro ξ hξ ⟨h1, h2⟩
        have hle := Finset.le_max' Sδ₁' ξ (Finset.mem_filter.mpr ⟨hξ, h2⟩)
        exact not_lt_of_ge hle (lt_of_lt_of_le (Order.lt_succ _) h1)
      have hmat1 : ∀ (i : ι) (q p : Q),
          (Φ.aut i).HasRun q (constWord (ordTrunc β K - γ₁') default) p ↔
          (Φ.aut i).HasRun q (constWord (Ordinal.omega.{u} 1) default) p := fun i q p => by
        have hsub_unc : HasUncountableCofinality (ordTrunc β K - γ₁') := by
          rw [hasUncountableCofinality_iff, cof_sub_of_lt hγ₁'_lt_βtr]
          exact hasUncountableCofinality_iff.mp hunc
        exact (pumpingLemma_uncountable (Φ.aut i) hsub_unc q p default).symm
      have hmat2 : ∀ (i : ι) (q p : Q),
          (Φ.aut i).HasRun q (constWord (ordTrunc δ K - δ₁') default) p ↔
          (Φ.aut i).HasRun q (constWord (ordTrunc δ K - (γ₁' + Ordinal.omega.{u} 1 +
            (δ₁' - ordTrunc β K))) default) p :=
        fun i q p => blank_run_equiv_same_cof_mult (Φ.aut i) hQK hδ₁'_lt_δtr hfit_lt
          (ordTrunc_dvd δ K) q p default
      let w := spliceGapWord v₁ hγ₁'_lt_βtr.le hβtr_le_δ₁' hδ₁'_lt_δtr.le hδtr_le_α hfit_lt.le
      have hind₂ := spliceGapWord_indistinguishable Φ (E : Set _) v₁ hγ₁'_lt_βtr.le hβtr_le_δ₁'
        hδ₁'_lt_δtr.le hδtr_le_α hfit_lt.le hE_empty₁ hv₁_gap1 hv₁_gap2 hmat1 hmat2
      -- Show `γ₁' + ω₁ + (β - ordTrunc β K) ∈ U`!
      have hβ'_mem_U : γ₁' + Ordinal.omega.{u} 1 + (β - ordTrunc β K) ∈ U := by
        have hγ_le_γ₁' : γ ≤ γ₁' := by
          dsimp only [γ]; split_ifs with hne
          · have hm := Finset.mem_filter.mp (Finset.max'_mem SγE hne)
            have hm1 : SγE.max' hne ∈ Sγ₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hm.1, hm.2⟩
            have hne1 : Sγ₁.Nonempty := ⟨_, hm1⟩
            dsimp only [γ₁']; simp only [hne1, ↓reduceDIte]
            exact add_le_add_left (Finset.le_max' Sγ₁ _ hm1) 1
          · exact zero_le
        obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hK1)
        have hγ₁'_lt_K' :
            γ₁' < ordTrunc γ K + Ordinal.omega.{u} 1 * ((K' + 1 : ℕ) : Ordinal.{u}) := by
          rw [← Nat.succ_eq_add_one, ← hK']; exact hγ₁'_lt_K
        obtain ⟨c₀, r₀, hc₀, hr₀, hdecomp⟩ :=
          exists_omega1_decomp ((ordTrunc_le γ K).trans hγ_le_γ₁') hγ₁'_lt_K'
        have hβ'_eq : γ₁' + Ordinal.omega.{u} 1 + (β - ordTrunc β K) =
            (ordTrunc η₀ K + Ordinal.omega.{u} 1 * ((c₀ + 1 : ℕ) : Ordinal.{u})) +
              ordPoly (ordCoeff β) K := by
          have hsub_β : β - ordTrunc β K = ordPoly (ordCoeff β) K :=
            add_left_cancel
              (by rw [Ordinal.add_sub_cancel_of_le (ordTrunc_le β K), ordTrunc_add_ordPoly])
          rw [hsub_β, hdecomp, ← hγtr_eq, add_assoc (ordTrunc γ K + _),
            add_eq_of_uncountable_cof hasUncountableCofinality_omega1 hr₀]
          simp only [Nat.cast_add, Nat.cast_one, mul_add_one, add_assoc]
        obtain ⟨q₁, hq₁⟩ := ordTrunc_dvd η₀ K
        obtain ⟨q₂, hq₂⟩ := omegaPow_dvd_omega1.{u} (K + 1)
        have hbase : ordTrunc η₀ K + Ordinal.omega.{u} 1 * ((c₀ + 1 : ℕ) : Ordinal.{u}) =
            Ordinal.omega0 ^ ((K + 1 : ℕ) : Ordinal.{u}) *
              (q₁ + q₂ * ((c₀ + 1 : ℕ) : Ordinal.{u})) := by
          rw [mul_add, ← hq₁, ← mul_assoc, ← hq₂]
        have hβ'_lt_α : γ₁' + Ordinal.omega.{u} 1 + (β - ordTrunc β K) < α := by
          have h1 : γ₁' + Ordinal.omega.{u} 1 + (β - ordTrunc β K) ≤
              ordTrunc β K + (β - ordTrunc β K) :=
            add_le_add_left (hγ₁'_add_o1.trans_lt hγtr_K_lt).le _
          rw [Ordinal.add_sub_cancel_of_le (ordTrunc_le β K)] at h1
          exact h1.trans_lt hβ_lt_α
        refine mem_ordNbhdSet_iff.mpr ⟨⟨η₀, hη₀, ?_⟩, hβ'_lt_α⟩
        rw [mem_ordNbhd_iff]
        refine Or.inr (Or.inr ⟨c₀ + 1, Nat.succ_pos _, by omega, ?_, ?_⟩)
        · rw [hβ'_eq, hbase, ordTrunc_add_lt (ordPoly_lt _ K)]
        · intro i hi
          rw [hβ'_eq, hbase, ordCoeff_of_decomp hi]
          exact (hb_small i hi).trans (by omega)
      -- Show `badSet w U ⊆ (badV.erase β).image ψ`, so `|badW| < |badV|`!
      let ψ : Ordinal.{u} → Ordinal.{u} := fun ζ =>
        if ordTrunc β K ≤ ζ ∧ ζ < δ₁' then γ₁' + Ordinal.omega.{u} 1 + (ζ - ordTrunc β K) else ζ
      have hsub : badSet w U ⊆ (badV.erase β).image ψ := by
        intro ξ hξ
        have hξw := (mem_badSet_iff.mp hξ).1
        have hξnotU := (mem_badSet_iff.mp hξ).2
        rcases (mem_supp_spliceGapWord_iff v₁ hγ₁'_lt_βtr.le hβtr_le_δ₁' hδ₁'_lt_δtr.le
          hδtr_le_α hfit_lt.le).mp hξw with ⟨h1, hξv₁⟩ | ⟨ζ, hζv₁, hζ1, hζ2, rfl⟩ | ⟨h4, hξv₁⟩
        · exfalso
          have hξlt : ξ < ordTrunc β K := h1.trans hγ₁'_lt_βtr
          have hnot_bad : ξ ∉ badSet v₁ U := by
            rw [hbad₁]
            intro hm
            exact (mem_badSet_iff.mp hm).2
              (hβ_min ξ (mem_badSet_iff.mp hm).1 (hξlt.trans_le (ordTrunc_le β K)))
          exact hnot_bad (mem_badSet_iff.mpr ⟨hξv₁, hξnotU⟩)
        · have hζnotU : ζ ∉ U := by
            intro hζU
            have hγ_le_γ₁' : ordTrunc γ K ≤ γ₁' + Ordinal.omega.{u} 1 := by
              have hle : γ ≤ γ₁' := by
                dsimp only [γ]; split_ifs with hne
                · have hm := Finset.mem_filter.mp (Finset.max'_mem SγE hne)
                  have hm1 : SγE.max' hne ∈ Sγ₁ :=
                    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hm.1, hm.2⟩
                  have hne1 : Sγ₁.Nonempty := ⟨_, hm1⟩
                  dsimp only [γ₁']; simp only [hne1, ↓reduceDIte]
                  exact add_le_add_left (Finset.le_max' Sγ₁ _ hm1) 1
                · exact zero_le
              exact (ordTrunc_le γ K).trans (hle.trans (ord_le_add_right _ _))
            exact hξnotU (shift_mem_ordNbhdSet_of_ge_betaTrunc hγ_le_γ₁'
              (hγ₁'_add_o1.trans_lt hγtr_K_lt) hβ_ne hE_gap_γ hζU hζ1 (hζ2.trans hδ₁'_lt_δtr)
              hδ_le_α)
          have hζbad : ζ ∈ badV := hbad₁ ▸ mem_badSet_iff.mpr ⟨hζv₁, hζnotU⟩
          have hζne : ζ ≠ β := fun h => hξnotU (h ▸ hβ'_mem_U)
          refine Finset.mem_image.mpr ⟨ζ, Finset.mem_erase.mpr ⟨hζne, hζbad⟩, ?_⟩
          simp [ψ, hζ1, hζ2]
        · have hξbad : ξ ∈ badV := hbad₁ ▸ mem_badSet_iff.mpr ⟨hξv₁, hξnotU⟩
          have hξne : ξ ≠ β := (hβ_lt_δtr.trans_le h4).ne'
          refine Finset.mem_image.mpr ⟨ξ, Finset.mem_erase.mpr ⟨hξne, hξbad⟩, ?_⟩
          have hnot : ¬ (ordTrunc β K ≤ ξ ∧ ξ < δ₁') := fun h =>
            not_lt_of_ge (hδ₁'_lt_δtr.le.trans h4) h.2
          simp [ψ, hnot]
      refine ⟨w, indistinguishable_trans hind₁ hind₂, Or.inl ?_⟩
      calc (badSet w U).card
          ≤ ((badV.erase β).image ψ).card := Finset.card_le_card hsub
        _ ≤ (badV.erase β).card := Finset.card_image_le
        _ < badV.card := Finset.card_erase_lt_of_mem hβ_mem

/-! ### Proposition `prop:RelativeGrowthsOrdinalAutomatic` (`main.tex:686-690`) -/

/-- **Proposition `prop:RelativeGrowthsOrdinalAutomatic` (`main.tex:686-690`)**:
for every ordinal `α`, finite automaton relation family `Φ` on state space `Q`, finite parameter
set `E ⊆ Γ^{(α)}`, and word `v ∈ Γ^{(α)}`, there exists `w ∈ Γ^{(α)}` with
`supp(w) ⊆ U_K(supp(E), α)` and `v ~_E^Φ w` (where `K = growthK Q ι`). -/
theorem exists_indistinguishable_supp_subset_U {α : Ordinal.{u}} {Q : Type w} {Γ : Type v}
    {ι : Type*} [Fintype Q] [Fintype ι] [Inhabited Γ]
    (Φ : AutomatonRelFamily Q Γ ι) (E : Finset (FinOrdinalWord α Γ))
    (v : FinOrdinalWord α Γ) :
    ∃ w : FinOrdinalWord α Γ,
      (w.supp : Set Ordinal.{u}) ⊆ ordNbhdSet (growthK Q ι) (wordSetSupp E : Set Ordinal.{u}) α ∧
      Indistinguishable (Φ.toRelSpecs α) (E : Set _) v w := by
  classical
  by_cases hempty : IsEmpty ι
  · refine ⟨FinOrdinalWord.blank α Γ, by simp [FinOrdinalWord.supp_blank], ?_⟩
    rw [Indistinguishable_iff]; intro i; exact hempty.elim i
  · have _ : Nonempty ι := not_isEmpty_iff.mp hempty
    set K := growthK Q ι
    set U := ordNbhdSet K (wordSetSupp E : Set Ordinal.{u}) α
    suffices h : ∀ (n : ℕ) (v : FinOrdinalWord α Γ),
        (badSet v U).card ≤ n →
        ∃ w : FinOrdinalWord α Γ,
          (w.supp : Set Ordinal.{u}) ⊆ U ∧
          Indistinguishable (Φ.toRelSpecs α) (E : Set _) v w by
      exact h _ v le_rfl
    intro n
    induction n with
    | zero =>
      intro v hv
      have h0 : badSet v U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hv)
      refine ⟨v, fun ξ hξ => ?_, indistinguishable_refl _ _ v⟩
      by_contra hnotU
      have : ξ ∈ badSet v U := mem_badSet_iff.mpr ⟨hξ, hnotU⟩
      rw [h0] at this; exact Finset.notMem_empty _ this
    | succ n ih =>
      -- Inner transfinite induction on `β = min(badSet v U)`.
      suffices hinner : ∀ (β : Ordinal.{u}) (v : FinOrdinalWord α Γ),
          (badSet v U).card ≤ n + 1 →
          (∀ h : (badSet v U).Nonempty, (badSet v U).min' h ≤ β) →
          ∃ w : FinOrdinalWord α Γ,
            (w.supp : Set Ordinal.{u}) ⊆ U ∧
            Indistinguishable (Φ.toRelSpecs α) (E : Set _) v w by
        intro v hv
        by_cases hne : (badSet v U).Nonempty
        · exact hinner ((badSet v U).min' hne) v hv (fun _ => le_rfl)
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          refine ⟨v, fun ξ hξ => ?_, indistinguishable_refl _ _ v⟩
          by_contra hnotU
          have : ξ ∈ badSet v U := mem_badSet_iff.mpr ⟨hξ, hnotU⟩
          rw [hne] at this; exact Finset.notMem_empty _ this
      intro β
      induction β using WellFoundedLT.induction with
      | ind β ihβ =>
        intro v hv hmin
        by_cases hle : (badSet v U).card ≤ n
        · exact ih v hle
        · have hne : (badSet v U).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨v', hind', hstep⟩ := exists_step_down_supp_outside_U Φ E v hne
          rcases hstep with hlt | ⟨heq, hne', hmin'⟩
          · obtain ⟨w, hwU, hind''⟩ := ih v' (Nat.lt_succ_iff.mp (hlt.trans_le hv))
            exact ⟨w, hwU, indistinguishable_trans hind' hind''⟩
          · have hltβ : (badSet v' U).min' hne' < β := hmin'.trans_le (hmin hne)
            obtain ⟨w, hwU, hind''⟩ := ihβ _ hltβ v' (heq.le.trans hv) (fun _ => le_rfl)
            exact ⟨w, hwU, indistinguishable_trans hind' hind''⟩

/-- Corollary (`main.tex:680-683`): every finite parameter set `E ⊆ Γ^{(α)}` admits a maximal
`E`-`Φ`-free set `G` whose elements all have support inside `U_K(supp(E), α)`. -/
theorem exists_maximalFree_supp_subset_U {α : Ordinal.{u}} {Q : Type w} {Γ : Type v}
    {ι : Type*} [Fintype Q] [Fintype ι] [Inhabited Γ]
    (Φ : AutomatonRelFamily Q Γ ι) (E : Finset (FinOrdinalWord α Γ)) :
    ∃ G : Set (FinOrdinalWord α Γ),
      IsMaximalFree (Φ.toRelSpecs α) (E : Set _) G ∧
      ∀ w ∈ G, (w.supp : Set Ordinal.{u}) ⊆
        ordNbhdSet (growthK Q ι) (wordSetSupp E : Set Ordinal.{u}) α := by
  classical
  let s : Setoid (FinOrdinalWord α Γ) :=
    ⟨Indistinguishable (Φ.toRelSpecs α) (E : Set _),
      ⟨indistinguishable_refl _ _, indistinguishable_symm, indistinguishable_trans⟩⟩
  let rep : Quotient s → FinOrdinalWord α Γ := fun q =>
    Classical.choose (exists_indistinguishable_supp_subset_U Φ E (Quotient.out q))
  have hrep_spec : ∀ q : Quotient s,
      ((rep q).supp : Set Ordinal.{u}) ⊆
        ordNbhdSet (growthK Q ι) (wordSetSupp E : Set Ordinal.{u}) α ∧
      Indistinguishable (Φ.toRelSpecs α) (E : Set _) (Quotient.out q) (rep q) := fun q =>
    Classical.choose_spec (exists_indistinguishable_supp_subset_U Φ E (Quotient.out q))
  refine ⟨Set.range rep, ?_, ?_⟩
  · rw [isMaximalFree_iff]
    refine ⟨?_, ?_⟩
    · rw [isFree_iff]
      rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hsim
      apply hne
      congr 1
      have h1 :
          Indistinguishable (Φ.toRelSpecs α) (E : Set _) (Quotient.out q₁) (Quotient.out q₂) :=
        indistinguishable_trans (hrep_spec q₁).2
          (indistinguishable_trans hsim (indistinguishable_symm (hrep_spec q₂).2))
      have hq : Quotient.mk s (Quotient.out q₁) = Quotient.mk s (Quotient.out q₂) :=
        Quotient.sound h1
      rwa [Quotient.out_eq, Quotient.out_eq] at hq
    · intro a
      refine ⟨rep (Quotient.mk s a), ⟨Quotient.mk s a, rfl⟩, ?_⟩
      have h1 :
          Indistinguishable (Φ.toRelSpecs α) (E : Set _) a (Quotient.out (Quotient.mk s a)) :=
        Quotient.exact (Quotient.out_eq (Quotient.mk s a)).symm
      exact indistinguishable_trans h1 (hrep_spec (Quotient.mk s a)).2
  · rintro _ ⟨q, rfl⟩
    exact (hrep_spec q).1

end

end Papers.arxiv_1410_5197
