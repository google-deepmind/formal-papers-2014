module

public import Papers.arxiv_1412_5842.OneIdentVariant

/-!
# Construction and Cardinality of the `n = 2t - 1` Identifying Code (`mpt11Code`)

This module defines the `t`-identifying code `mpt11Code α t` (`B₁ ∪ B₂ ∪ B₃`) from Theorem 3.9
(`\label{MPT11}`, lines 398–409) of Debra Boutin, Victoria Horan Goliber, and Mikko Pelto,
*Identifying Codes on Directed De Bruijn Graphs*, `arXiv:1412.5842v3`, for `n = 2 * t - 1 ≥ 5`
(`t ≥ 3`) and an additive commutative group alphabet `α` with `2 ≤ Fintype.card α`. It
establishes the decidable characterization of the `B₃` clause (`mem_mpt11B3_iff`), the
prefix-extension coverage lemmas for `mpt11B12`, and the exact cardinality
`(mpt11Code α t).card = d ^ (2 * t - 2) * (d - 1) + d ^ t` (`card_mpt11Code`).

## Main declarations

- `instDecidableIsAlmostMinimalPeriodic`
- `mpt11Code`, `mem_mpt11B3_iff`, `mpt11B12`, `mem_mpt11Code_iff_or`, `mem_mpt11B12_iff`
- `not_mem_mpt11B12_of_isMinimalPeriodic_ext`, `exists_mem_mpt11B12_of_shiftAt_ne`,
  `exists_unique_not_mem_mpt11B12_snoc`
- `card_mpt11Code`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Theorem 3.9 (`\label{MPT11}`, lines 398–409): `mpt11Code`, `mem_mpt11B3_iff`, `card_mpt11Code`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set
open scoped Papers.arxiv_1412_5842

/-! ### 1. Shared Decidability and Word-Extension Helpers -/

section Mpt11Helpers

/-- Decidability of `List.IsAlmostMinimalPeriodic` over finite alphabets with decidable equality.
-/
scoped instance instDecidableIsAlmostMinimalPeriodic {α : Type*} [Fintype α] [DecidableEq α]
    (l : ℕ) (w : List α) : Decidable (w.IsAlmostMinimalPeriodic l) :=
  decidable_of_iff _ isAlmostMinimalPeriodic_iff_finFun.symm

private lemma exists_icc_iff_fin' {k : ℕ} (P : ℕ → Prop) :
    (∃ l ∈ Finset.Icc 1 k, P l) ↔ ∃ l : Fin k, P (l.1 + 1) := by
  constructor
  · rintro ⟨l, hl, hP⟩
    rw [Finset.mem_Icc] at hl
    exact ⟨⟨l - 1, by omega⟩, by rwa [show l - 1 + 1 = l by omega]⟩
  · rintro ⟨l, hP⟩
    exact ⟨l.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hP⟩

private lemma forall_icc_iff_fin' {k : ℕ} (P : ℕ → Prop) :
    (∀ l ∈ Finset.Icc 1 k, P l) ↔ ∀ l : Fin k, P (l.1 + 1) := by
  constructor
  · intro h l; exact h (l.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro h l hl
    rw [Finset.mem_Icc] at hl
    simpa [show l - 1 + 1 = l by omega] using h ⟨l - 1, by omega⟩

private lemma isMinimalPeriodic_append_singleton_of_hasWordPeriod {α : Type*} {w : List α}
    {l : ℕ} {a : α} (hmin : w.IsMinimalPeriodic l) (hper : (w ++ [a]).HasWordPeriod l) :
    (w ++ [a]).IsMinimalPeriodic l := by
  refine ⟨⟨hmin.pos, hmin.two_mul_le_length.trans (by simp), hper⟩, fun k hk0 hkl hk_per ↦ ?_⟩
  exact hmin.2 k hk0 hkl (hk_per.of_prefix (List.prefix_append w [a]))

private lemma hasWordPeriod_append_singleton_of_isMinimalPeriodic {α : Type*} {w : List α}
    {l : ℕ} {a : α} (hmin : w.IsMinimalPeriodic l) :
    (w ++ [a]).HasWordPeriod l ↔
      a = w[w.length - l]'(Nat.sub_lt (by have := hmin.pos; have := hmin.two_mul_le_length; omega)
        hmin.pos) := by
  have hl0 := hmin.pos
  have h2l := hmin.two_mul_le_length
  have hsub : w.length - l + l = w.length := Nat.sub_add_cancel (by omega)
  have hlt_sub : w.length - l < w.length := Nat.sub_lt (by omega) hl0
  constructor
  · intro hper
    have heq := (List.hasWordPeriod_iff.mp hper) (w.length - l)
      (by simp only [List.length_append, List.length_singleton]; omega)
    rw [List.getElem_append_left hlt_sub] at heq
    have hright : (w ++ [a])[w.length - l + l]'(by
        simp only [List.length_append, List.length_singleton]; omega) = a := by
      simp only [hsub]
      rw [List.getElem_append_right le_rfl]
      simp
    exact hright.symm.trans heq
  · intro ha
    rw [List.hasWordPeriod_iff]
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i + l < w.length
    · rw [List.getElem_append_left hilt, List.getElem_append_left (by omega)]
      exact (List.hasWordPeriod_iff.mp hmin.hasWordPeriod) i hilt
    · have hi_eq : i = w.length - l := by omega
      subst hi_eq
      rw [List.getElem_append_left hlt_sub]
      have hright : (w ++ [a])[w.length - l + l]'(by
          simp only [List.length_append, List.length_singleton]; omega) = a := by
        simp only [hsub]
        rw [List.getElem_append_right le_rfl]
        simp
      exact hright.trans ha

end Mpt11Helpers

/-! ### 2. Construction `mpt11Code`, `B₁ ∪ B₂` API, and Cardinality -/

section Mpt11Construction

/-- The `t`-identifying code `B₁ ∪ B₂ ∪ B₃` from Theorem 3.9 for
`n = 2 * t - 1 ≥ 5` (`t ≥ 3`). -/
def mpt11Code (α : Type*) [AddCommGroup α] [Fintype α] [DecidableEq α] (t : ℕ) :
    Finset (DeBruijnVertex α (2 * t - 1)) :=
  if ht : 3 ≤ t then
    Finset.univ.filter fun x : DeBruijnVertex α (2 * t - 1) ↦
      (∃ m : α, ∃ l : Fin (t - 2),
        (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - (l.1 + 1)) (2 * t - 3)).IsMinimalPeriodic
          (l.1 + 1) ∧
        ¬ ((wordSlice (deBruijnShiftAt x (t - 1) m).val (t - (l.1 + 1)) (2 * t - 3)) ++
          [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m]).IsMinimalPeriodic
            (l.1 + 1)) ∨
      (x.val[t - 1]'(by rw [x.length_val]; omega) ≠
          x.val[2 * t - 2]'(by rw [x.length_val]; omega) ∧
        ∀ m : α, ∀ l : Fin (t - 2),
          ¬ (wordSlice (deBruijnShiftAt x (t - 1) m).val
            (t - (l.1 + 1)) (2 * t - 3)).IsMinimalPeriodic (l.1 + 1)) ∨
      (∃ m : α,
        ((deBruijnShiftAt x (t - 1) m).val.take (2 * t - 2)).IsAlmostMinimalPeriodic t)
  else ∅

/-- Decidable characterization of the `B₃` clause of `mpt11Code`: when `3 ≤ t` and
`2 ≤ Fintype.card α`,
`∃ m, ((deBruijnShiftAt x (t - 1) m).val.take (2 * t - 2)).IsAlmostMinimalPeriodic t`
holds iff `(deBruijnPrefix x).val.take (t - 2) = (deBruijnPrefix x).val.drop t`. -/
theorem mem_mpt11B3_iff {α : Type*} [AddCommGroup α] [Fintype α] {t : ℕ}
    (ht : 3 ≤ t) (hd : 2 ≤ Fintype.card α) (x : DeBruijnVertex α (2 * t - 1)) :
    (∃ m : α, ((deBruijnShiftAt x (t - 1) m).val.take (2 * t - 2)).IsAlmostMinimalPeriodic t) ↔
      (deBruijnPrefix x).val.take (t - 2) = (deBruijnPrefix x).val.drop t := by
  let w (m : α) := (deBruijnShiftAt x (t - 1) m).val.take (2 * t - 2)
  have hw_len (m : α) : (w m).length = 2 * t - 2 := by
    rw [List.length_take, (deBruijnShiftAt x (t - 1) m).length_val]; omega
  have hper_iff (m : α) :
      (w m).HasWordPeriod t ↔
        (deBruijnPrefix x).val.take (t - 2) = (deBruijnPrefix x).val.drop t := by
    have hplen : (deBruijnPrefix x).val.length = 2 * t - 2 := by
      rw [val_deBruijnPrefix, List.length_take, x.length_val]; omega
    rw [List.hasWordPeriod_iff]
    constructor
    · intro hper
      refine List.ext_getElem (by
        rw [List.length_take, List.length_drop, hplen]; omega) fun i hi1 hi2 ↦ ?_
      rw [List.length_take, hplen, min_eq_left (by omega)] at hi1
      have hi := hper i (by rw [hw_len m]; omega)
      simp only [w, List.getElem_take, val_deBruijnShiftAt] at hi
      rw [getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by omega : i + t ≠ t - 1),
        getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by omega : i ≠ t - 1)] at hi
      simp only [List.getElem_take, List.getElem_drop, val_deBruijnPrefix]
      simpa [Nat.add_comm i t] using hi.symm
    · intro heq i hi
      rw [hw_len m] at hi
      have hi1 : i < ((deBruijnPrefix x).val.take (t - 2)).length := by
        rw [List.length_take, hplen, min_eq_left (by omega)]; omega
      have hi2 : i < ((deBruijnPrefix x).val.drop t).length := by
        rw [List.length_drop, hplen]; omega
      have hget : ((deBruijnPrefix x).val.take (t - 2))[i]'hi1 =
          ((deBruijnPrefix x).val.drop t)[i]'hi2 := by
        have h := congrArg (fun l : List α ↦ l[i]?) heq
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h
        exact Option.some.inj h
      simp only [val_deBruijnPrefix, List.getElem_take, List.getElem_drop] at hget
      simp only [w, List.getElem_take, val_deBruijnShiftAt]
      rw [getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by omega : i + t ≠ t - 1),
        getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by omega : i ≠ t - 1)]
      simpa [Nat.add_comm i t] using hget.symm
  constructor
  · rintro ⟨m, hm⟩
    exact (hper_iff m).mp hm.hasWordPeriod
  · intro heq
    have hper_m (m : α) : (w m).HasWordPeriod t := (hper_iff m).mpr heq
    let W (c : α) : List α :=
      (((deBruijnPrefix x).val.set (t - 1) c) ++ [x.val[t - 2]'(by rw [x.length_val]; omega), c])
    have hW_len (c : α) : (W c).length = 2 * t := by
      simp [W, val_deBruijnPrefix, x.length_val]; omega
    have hW_eq (m : α) :
        (w m) ++ ((w m).take t).drop ((w m).length - t) =
          W (x.val[t - 1]'(by rw [x.length_val]; omega) + m) := by
      have hc_len : ((w m).take t).drop ((w m).length - t) =
          [x.val[t - 2]'(by rw [x.length_val]; omega),
            x.val[t - 1]'(by rw [x.length_val]; omega) + m] := by
        have hdrop_len : (((w m).take t).drop ((w m).length - t)).length = 2 := by
          rw [List.length_drop, List.length_take, hw_len m]; omega
        refine List.ext_getElem (by simpa using hdrop_len) fun i hi1 hi2 ↦ ?_
        rw [hdrop_len] at hi1
        rcases i with _ | _ | i
        · simp only [List.getElem_drop, List.getElem_take, List.getElem_cons_zero]
          have hsub0 : (w m).length - t + 0 = t - 2 := by rw [hw_len m]; omega
          have hlt0 : (w m).length - t + 0 < (w m).length := by rw [hw_len m]; omega
          have heq_idx : (w m)[(w m).length - t + 0]'hlt0 =
              (w m)[t - 2]'(by rw [hw_len m]; omega) := by congr 1
          rw [heq_idx]
          simp only [w, List.getElem_take, val_deBruijnShiftAt]
          exact getElem_listShiftAt_ne (by rw [x.length_val]; omega)
            (by omega : t - 2 ≠ t - 1) m
        · simp only [List.getElem_drop, List.getElem_take, List.getElem_cons_succ,
            List.getElem_cons_zero]
          have hsub1 : (w m).length - t + 1 = t - 1 := by rw [hw_len m]; omega
          have hlt1 : (w m).length - t + 1 < (w m).length := by rw [hw_len m]; omega
          have heq_idx : (w m)[(w m).length - t + 1]'hlt1 =
              (w m)[t - 1]'(by rw [hw_len m]; omega) := by congr 1
          rw [heq_idx]
          simp only [w, List.getElem_take, val_deBruijnShiftAt]
          exact getElem_listShiftAt_self (by rw [x.length_val]; omega) m
        · omega
      rw [hc_len]
      refine congrArg (· ++ _) ?_
      refine List.ext_getElem (by
        rw [hw_len m, List.length_set, val_deBruijnPrefix, List.length_take, x.length_val]
        omega) fun i hi1 hi2 ↦ ?_
      rw [hw_len m] at hi1
      simp only [w, List.getElem_take, val_deBruijnShiftAt, val_deBruijnPrefix]
      by_cases hit : i = t - 1
      · subst hit
        rw [getElem_listShiftAt_self (by rw [x.length_val]; omega),
          List.getElem_set_self (by simp [x.length_val]; omega)]
      · rw [getElem_listShiftAt_ne (by rw [x.length_val]; omega) hit,
          List.getElem_set_ne (Ne.symm hit) (by simp [x.length_val]; omega),
          List.getElem_take]
    have hW_per_t (c : α) : (W c).HasWordPeriod t := by
      have hm := hper_m (c - x.val[t - 1]'(by rw [x.length_val]; omega))
      rw [List.hasWordPeriod_iff]
      intro i hi
      rw [hW_len c] at hi
      have hplen : (deBruijnPrefix x).val.length = 2 * t - 2 := by
        rw [val_deBruijnPrefix, List.length_take, x.length_val]; omega
      have hset_len : ((deBruijnPrefix x).val.set (t - 1) c).length = 2 * t - 2 := by
        rw [List.length_set, hplen]
      by_cases hi_small : i < t - 2
      · rw [List.getElem_append_left (by rw [hset_len]; omega),
          List.getElem_append_left (by rw [hset_len]; omega)]
        rw [List.getElem_set_ne (by omega) (by rw [hset_len]; omega),
          List.getElem_set_ne (by omega) (by rw [hset_len]; omega)]
        have hi1 : i < ((deBruijnPrefix x).val.take (t - 2)).length := by
          rw [List.length_take, hplen, min_eq_left (by omega)]; exact hi_small
        have hi2 : i < ((deBruijnPrefix x).val.drop t).length := by
          rw [List.length_drop, hplen]; omega
        have hget : ((deBruijnPrefix x).val.take (t - 2))[i]'hi1 =
            ((deBruijnPrefix x).val.drop t)[i]'hi2 := by
          have h := congrArg (fun l : List α ↦ l[i]?) heq
          rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h
          exact Option.some.inj h
        simp only [val_deBruijnPrefix, List.getElem_take, List.getElem_drop] at hget
        simpa [Nat.add_comm t i] using hget.symm
      · have hi_cases : i = t - 2 ∨ i = t - 1 := by omega
        rcases hi_cases with rfl | rfl
        · rw [List.getElem_append_right (by rw [hset_len]; omega),
            List.getElem_append_left (by rw [hset_len]; omega),
            List.getElem_set_ne (by omega) (by rw [hset_len]; omega)]
          have hsub0 : t - 2 + t - ((deBruijnPrefix x).val.set (t - 1) c).length = 0 := by
            rw [hset_len]; omega
          simp_rw [hsub0]
          simp [val_deBruijnPrefix, List.getElem_take]
        · rw [List.getElem_append_right (by rw [hset_len]; omega),
            List.getElem_append_left (by rw [hset_len]; omega),
            List.getElem_set_self (by rw [hset_len]; omega)]
          have hsub1 : t - 1 + t - ((deBruijnPrefix x).val.set (t - 1) c).length = 1 := by
            rw [hset_len]; omega
          simp_rw [hsub1]
          rfl
    have hex_min : ∃ c : α, (W c).IsMinimalPeriodic t := by
      classical
      by_contra hnone; push Not at hnone
      have hbad (c : α) : ∃ g : ℕ, 0 < g ∧ g < t ∧ g ∣ t ∧ (W c).HasWordPeriod g := by
        have hnot := hnone c
        rw [List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff, hW_len c] at hnot
        have hnot_k : ¬ ∀ k, 0 < k → k < t → ¬ (W c).HasWordPeriod k :=
          fun hk ↦ hnot ⟨⟨by omega, le_rfl, hW_per_t c⟩, hk⟩
        push Not at hnot_k
        obtain ⟨k, hk0, hkt, hk_per⟩ := hnot_k
        refine ⟨Nat.gcd t k, Nat.gcd_pos_of_pos_left k (by omega), ?_, Nat.gcd_dvd_left t k, ?_⟩
        · exact lt_of_le_of_lt (Nat.le_of_dvd hk0 (Nat.gcd_dvd_right t k)) hkt
        · exact (hW_per_t c).gcd (by omega) hk0 hk_per (by rw [hW_len c]; omega)
      have hc01 : 0 < (Finset.univ.erase (0 : α)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp hc01
      have hc₁_ne : c₁ ≠ 0 := (Finset.mem_erase.mp hc₁).1
      obtain ⟨g₁, hg₁0, hg₁t, hg₁d, hg₁_per⟩ := hbad 0
      obtain ⟨g₂, hg₂0, hg₂t, hg₂d, hg₂_per⟩ := hbad c₁
      have hW_pref (c : α) (j : ℕ) (hj : j < t - 1) :
          (W c)[j]'(by rw [hW_len c]; omega) = x.val[j]'(by rw [x.length_val]; omega) := by
        have hplen : (deBruijnPrefix x).val.length = 2 * t - 2 := by
          rw [val_deBruijnPrefix, List.length_take, x.length_val]; omega
        rw [List.getElem_append_left (by rw [List.length_set, hplen]; omega),
          List.getElem_set_ne (by omega) (by rw [List.length_set, hplen]; omega)]
        simp [val_deBruijnPrefix, List.getElem_take]
      have hW_at (c : α) {g : ℕ} (hg0 : 0 < g) (hgt : g < t) (hgp : (W c).HasWordPeriod g) :
          c = x.val[t - 1 - g]'(by rw [x.length_val]; omega) := by
        have hper := (List.hasWordPeriod_iff.mp hgp) (t - 1 - g) (by rw [hW_len c]; omega)
        have hsub : t - 1 - g + g = t - 1 := Nat.sub_add_cancel (by omega)
        have hplen : (deBruijnPrefix x).val.length = 2 * t - 2 := by
          rw [val_deBruijnPrefix, List.length_take, x.length_val]; omega
        have hleft : (W c)[t - 1 - g + g]'(by rw [hW_len c]; omega) = c := by
          simp only [hsub]
          rw [List.getElem_append_left (by rw [List.length_set, hplen]; omega),
            List.getElem_set_self (by rw [List.length_set, hplen]; omega)]
        have hright : (W c)[t - 1 - g]'(by rw [hW_len c]; omega) =
            x.val[t - 1 - g]'(by rw [x.length_val]; omega) := hW_pref c (t - 1 - g) (by omega)
        exact hleft.symm.trans (hper.trans hright)
      have hc0_eq := hW_at 0 hg₁0 hg₁t hg₁_per
      have hc1_eq := hW_at c₁ hg₂0 hg₂t hg₂_per
      by_cases hg_eq : g₁ = g₂
      · subst hg_eq
        exact hc₁_ne (hc1_eq.trans hc0_eq.symm)
      · let pref := x.val.take (t - 1)
        have hpref_len : pref.length = t - 1 := by
          rw [List.length_take, x.length_val]; omega
        have hpref_per (c : α) {g : ℕ} (hgp : (W c).HasWordPeriod g) : pref.HasWordPeriod g := by
          rw [List.hasWordPeriod_iff]
          intro i hi
          rw [hpref_len] at hi
          have h := (List.hasWordPeriod_iff.mp hgp) i (by rw [hW_len c]; omega)
          simpa [pref, List.getElem_take, hW_pref c (i + g) hi, hW_pref c i (by omega)] using h
        have h2g₁ : 2 * g₁ ≤ t := by
          obtain ⟨q, hq⟩ := hg₁d
          have : 2 ≤ q := by rcases q with _ | _ | q <;> simp_all; omega
          nlinarith
        have h2g₂ : 2 * g₂ ≤ t := by
          obtain ⟨q, hq⟩ := hg₂d
          have : 2 ≤ q := by rcases q with _ | _ | q <;> simp_all; omega
          nlinarith
        have hlen_fw : g₁ + g₂ - Nat.gcd g₁ g₂ ≤ pref.length := by
          have : 1 ≤ Nat.gcd g₁ g₂ := Nat.gcd_pos_of_pos_left g₂ hg₁0
          rw [hpref_len]; omega
        have hpref_gcd : pref.HasWordPeriod (Nat.gcd g₁ g₂) :=
          (hpref_per 0 hg₁_per).gcd hg₁0 hg₂0 (hpref_per c₁ hg₂_per) hlen_fw
        have hg_pos : 0 < Nat.gcd g₁ g₂ := Nat.gcd_pos_of_pos_left g₂ hg₁0
        have hmod1 : (t - 1 - g₁) % Nat.gcd g₁ g₂ = (t - 1 - g₂) % Nat.gcd g₁ g₂ := by
          have hd1 : Nat.ModEq (Nat.gcd g₁ g₂) g₁ 0 :=
            Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left g₁ g₂)
          have hd2 : Nat.ModEq (Nat.gcd g₁ g₂) g₂ 0 :=
            Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right g₁ g₂)
          have he1 : t - 1 = (t - 1 - g₁) + g₁ := (Nat.sub_add_cancel (by omega : g₁ ≤ t - 1)).symm
          have he2 : t - 1 = (t - 1 - g₂) + g₂ := (Nat.sub_add_cancel (by omega : g₂ ≤ t - 1)).symm
          have hm1 : (t - 1) % Nat.gcd g₁ g₂ = (t - 1 - g₁) % Nat.gcd g₁ g₂ := by
            conv_lhs => rw [he1]
            exact Nat.ModEq.add_left (t - 1 - g₁) hd1
          have hm2 : (t - 1) % Nat.gcd g₁ g₂ = (t - 1 - g₂) % Nat.gcd g₁ g₂ := by
            conv_lhs => rw [he2]
            exact Nat.ModEq.add_left (t - 1 - g₂) hd2
          exact hm1.symm.trans hm2
        have h1 := hpref_gcd.getElem_eq_getElem_mod hg_pos (t - 1 - g₁) (by rw [hpref_len]; omega)
        have h2 := hpref_gcd.getElem_eq_getElem_mod hg_pos (t - 1 - g₂) (by rw [hpref_len]; omega)
        have hm_eq : pref[(t - 1 - g₁) % Nat.gcd g₁ g₂]'(lt_of_le_of_lt (Nat.mod_le _ _)
            (by rw [hpref_len]; omega)) =
            pref[(t - 1 - g₂) % Nat.gcd g₁ g₂]'(lt_of_le_of_lt (Nat.mod_le _ _)
            (by rw [hpref_len]; omega)) := by congr 1
        have hvals := h1.trans (hm_eq.trans h2.symm)
        simp only [pref, List.getElem_take] at hvals
        exact hc₁_ne (hc1_eq.trans (hvals.symm.trans hc0_eq.symm))
    obtain ⟨c, hc_min⟩ := hex_min
    let m := c - x.val[t - 1]'(by rw [x.length_val]; omega)
    refine ⟨m, ?_⟩
    rw [List.isAlmostMinimalPeriodic_iff_canonical_of_le (by rw [hw_len m]; omega)
      (by rw [hw_len m]; omega)]
    refine ⟨by omega, hper_m m, ?_⟩
    rw [hW_eq m, add_sub_cancel]
    exact hc_min

/-- The union `B₁ ∪ B₂` of the first two clauses of `mpt11Code α t` (`3 ≤ t`, `n = 2 * t - 1`).
-/
def mpt11B12 (α : Type*) [AddCommGroup α] [Fintype α] [DecidableEq α] (t : ℕ) :
    Finset (DeBruijnVertex α (2 * t - 1)) :=
  if ht : 3 ≤ t then
    Finset.univ.filter fun x : DeBruijnVertex α (2 * t - 1) ↦
      (∃ m : α, ∃ l : Fin (t - 2),
        (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - (l.1 + 1)) (2 * t - 3)).IsMinimalPeriodic
          (l.1 + 1) ∧
        ¬ ((wordSlice (deBruijnShiftAt x (t - 1) m).val (t - (l.1 + 1)) (2 * t - 3)) ++
          [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m]).IsMinimalPeriodic
            (l.1 + 1)) ∨
      (x.val[t - 1]'(by rw [x.length_val]; omega) ≠
          x.val[2 * t - 2]'(by rw [x.length_val]; omega) ∧
        ∀ m : α, ∀ l : Fin (t - 2),
          ¬ (wordSlice (deBruijnShiftAt x (t - 1) m).val
            (t - (l.1 + 1)) (2 * t - 3)).IsMinimalPeriodic (l.1 + 1))
  else ∅

/-- Decomposition of membership in `mpt11Code α t` into `mpt11B12 α t` and the `B₃` condition
`(deBruijnPrefix x).val.take (t - 2) = (deBruijnPrefix x).val.drop t`. -/
theorem mem_mpt11Code_iff_or {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    {t : ℕ} (ht : 3 ≤ t) (hd : 2 ≤ Fintype.card α) (x : DeBruijnVertex α (2 * t - 1)) :
    x ∈ mpt11Code α t ↔
      x ∈ mpt11B12 α t ∨ (deBruijnPrefix x).val.take (t - 2) = (deBruijnPrefix x).val.drop t := by
  simp only [mpt11Code, mpt11B12, ht, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
    or_assoc]
  exact or_congr_right (or_congr_right (mem_mpt11B3_iff ht hd x))

/-- Explicit characterization of membership in `mpt11B12 α t` with `l ∈ Finset.Icc 1 (t - 2)`. -/
theorem mem_mpt11B12_iff {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    {t : ℕ} (ht : 3 ≤ t) (x : DeBruijnVertex α (2 * t - 1)) :
    x ∈ mpt11B12 α t ↔
      (∃ m : α, ∃ l ∈ Finset.Icc 1 (t - 2),
        (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (2 * t - 3)).IsMinimalPeriodic l ∧
        ¬ ((wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (2 * t - 3)) ++
          [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m]).IsMinimalPeriodic l) ∨
      (x.val[t - 1]'(by rw [x.length_val]; omega) ≠
          x.val[2 * t - 2]'(by rw [x.length_val]; omega) ∧
        ∀ m : α, ∀ l ∈ Finset.Icc 1 (t - 2),
          ¬ (wordSlice (deBruijnShiftAt x (t - 1) m).val
            (t - l) (2 * t - 3)).IsMinimalPeriodic l) := by
  simp only [mpt11B12, ht, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
  refine or_congr (exists_congr fun m ↦ (exists_icc_iff_fin' (fun l ↦
    (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (2 * t - 3)).IsMinimalPeriodic l ∧
    ¬ ((wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (2 * t - 3)) ++
      [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m]).IsMinimalPeriodic l)).symm)
    (and_congr_right fun _ ↦ forall_congr' fun m ↦ (forall_icc_iff_fin' (fun l ↦
      ¬ (wordSlice (deBruijnShiftAt x (t - 1) m).val
        (t - l) (2 * t - 3)).IsMinimalPeriodic l)).symm)

private lemma wordSlice_shiftAt_eq_drop_mpt11 {α : Type*} [AddCommGroup α] {t l₁ l₂ : ℕ}
    (hl₁_pos : 1 ≤ l₁) (hl₁_t : l₁ ≤ t - 2) (hl₂_pos : 1 ≤ l₂) (hl₂_le : l₂ ≤ l₁)
    (x : DeBruijnVertex α (2 * t - 1)) (m : α) :
    wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l₂) (2 * t - 3) =
      (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l₁) (2 * t - 3)).drop (l₁ - l₂) := by
  have hlen1 :
      (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l₁) (2 * t - 3)).length = t - 2 + l₁ := by
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  have hlen2 :
      (wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l₂) (2 * t - 3)).length = t - 2 + l₂ := by
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  refine List.ext_getElem (by rw [List.length_drop, hlen1, hlen2]; omega) fun i hi1 hi2 ↦ ?_
  rw [hlen2] at hi1
  rw [List.getElem_drop, getElem_wordSlice, getElem_wordSlice]
  congr 1; omega

private lemma wordSlice_shiftAt_eq_of_le_mpt11 {α : Type*} [AddCommGroup α] {t l₁ l₂ : ℕ}
    (hl₁_pos : 1 ≤ l₁) (hl₁_t : l₁ ≤ t - 2) (hl₂_pos : 1 ≤ l₂) (hl₂_le : l₂ ≤ l₁)
    (x : DeBruijnVertex α (2 * t - 1)) (m₁ m₂ : α) :
    wordSlice (deBruijnShiftAt x (t - 1) m₂).val (t - l₂) (2 * t - 3) =
      wordSlice (listShiftAt
        (wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (2 * t - 3) ++
          [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m₁])
        (l₁ - 1) (m₂ - m₁)) (l₁ - l₂) (t - 3 + l₁) := by
  let sub₁ := wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (2 * t - 3)
  let ext₁ := sub₁ ++ [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m₁]
  have hsub1_len : sub₁.length = t - 2 + l₁ := by
    dsimp only [sub₁]
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  have hext1_len : ext₁.length = t - 1 + l₁ := by
    simp only [ext₁, List.length_append, List.length_singleton]; omega
  have hL_len : (wordSlice (deBruijnShiftAt x (t - 1) m₂).val (t - l₂) (2 * t - 3)).length =
      t - 2 + l₂ := by
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  have hR_len : (wordSlice (listShiftAt ext₁ (l₁ - 1) (m₂ - m₁)) (l₁ - l₂) (t - 3 + l₁)).length =
      t - 2 + l₂ := by
    rw [length_wordSlice (by omega) (by rw [length_listShiftAt, hext1_len]; omega)]; omega
  refine List.ext_getElem (hL_len.trans hR_len.symm) fun i hi1 hi2 ↦ ?_
  rw [hL_len] at hi1
  rw [getElem_wordSlice, getElem_wordSlice]
  have hidx_ext : (l₁ - l₂) + i < sub₁.length := by omega
  have hidx_shift : (l₁ - l₂) + i < ext₁.length := by omega
  by_cases hik : (t - l₂) + i = t - 1
  · have hik' : (l₁ - l₂) + i = l₁ - 1 := by omega
    have hL : (deBruijnShiftAt x (t - 1) m₂).val[(t - l₂) + i]'(by
        rw [(deBruijnShiftAt x _ _).length_val]; omega) =
        x.val[t - 1]'(by rw [x.length_val]; omega) + m₂ := by
      simp only [hik, val_deBruijnShiftAt]
      exact getElem_listShiftAt_self (by rw [x.length_val]; omega) m₂
    have hR : (listShiftAt ext₁ (l₁ - 1) (m₂ - m₁))[(l₁ - l₂) + i]'(by
        rw [length_listShiftAt]; exact hidx_shift) =
        x.val[t - 1]'(by rw [x.length_val]; omega) + m₂ := by
      simp_rw [hik']
      rw [getElem_listShiftAt_self (by omega)]
      simp only [ext₁, sub₁]
      rw [List.getElem_append_left (by rw [← hik']; exact hidx_ext), getElem_wordSlice]
      have hidx_t : t - l₁ + (l₁ - 1) = t - 1 := by omega
      simp only [hidx_t, val_deBruijnShiftAt]
      rw [getElem_listShiftAt_self (by rw [x.length_val]; omega), add_assoc, add_sub_cancel]
    exact hL.trans hR.symm
  · have hL : (deBruijnShiftAt x (t - 1) m₂).val[(t - l₂) + i]'(by
        rw [(deBruijnShiftAt x _ _).length_val]; omega) =
        x.val[(t - l₂) + i]'(by rw [x.length_val]; omega) := by
      simp only [val_deBruijnShiftAt]
      exact getElem_listShiftAt_ne (by rw [x.length_val]; omega) hik m₂
    have hR : (listShiftAt ext₁ (l₁ - 1) (m₂ - m₁))[(l₁ - l₂) + i]'(by
        rw [length_listShiftAt]; exact hidx_shift) =
        x.val[(t - l₂) + i]'(by rw [x.length_val]; omega) := by
      rw [getElem_listShiftAt_ne hidx_shift (by omega)]
      simp only [ext₁, sub₁]
      rw [List.getElem_append_left hidx_ext, getElem_wordSlice]
      simp only [val_deBruijnShiftAt]
      have hidx_eq : t - l₁ + ((l₁ - l₂) + i) = (t - l₂) + i := by omega
      simp only [hidx_eq]
      exact getElem_listShiftAt_ne (by rw [x.length_val]; omega) hik m₁
    exact hL.trans hR.symm

private lemma hasWordPeriod_of_hasWordPeriod_slice_mpt11 {α : Type*} {w : List α} {L g s len : ℕ}
    (hL : 0 < L) (hg : 0 < g) (hdvd : g ∣ L) (hs : s < L) (hsl : s + len ≤ w.length)
    (hL_le : L ≤ len) (hw : w.HasWordPeriod L)
    (hslice : ((w.drop s).take len).HasWordPeriod g) :
    w.HasWordPeriod g := by
  let sub := (w.drop s).take len
  have hsub_len : sub.length = len := by rw [List.length_take, List.length_drop]; omega
  rw [List.hasWordPeriod_iff]
  intro i hi
  have hi_lt : i < w.length := by omega
  let f (a : ℕ) : ℕ := (a + (L - s)) % L
  have hf_lt (a : ℕ) : f a < L := Nat.mod_lt _ hL
  have hf_sub (a : ℕ) : f a < sub.length := by rw [hsub_len]; exact lt_of_lt_of_le (hf_lt a) hL_le
  have hmod_step (a : ℕ) (ha : a < w.length) : w[a]'ha = sub[f a]'(hf_sub a) := by
    have hsf_lt : s + f a < w.length := by have := hf_lt a; omega
    have hmod_eq : (s + f a) % L = a % L := by
      calc (s + (a + (L - s)) % L) % L
          = (s % L + (a + (L - s)) % L % L) % L := Nat.add_mod _ _ _
        _ = (s + (a + (L - s))) % L := by rw [Nat.mod_mod, ← Nat.add_mod]
        _ = (a + L) % L := by congr 1; omega
        _ = a % L := Nat.add_mod_right a L
    have h1 := hw.getElem_eq_getElem_mod hL a ha
    have h2 := hw.getElem_eq_getElem_mod hL (s + f a) hsf_lt
    have hmod_val : w[a % L]'(lt_of_le_of_lt (Nat.mod_le a L) ha) =
        w[(s + f a) % L]'(lt_of_le_of_lt (Nat.mod_le _ L) hsf_lt) := by congr 1; exact hmod_eq.symm
    have hget_sub : sub[f a]'(hf_sub a) = w[s + f a]'hsf_lt := by
      simp only [sub, List.getElem_take, List.getElem_drop]
    exact (h1.trans (hmod_val.trans h2.symm)).trans hget_sub.symm
  have hg_lt (a : ℕ) : (a + (L - s)) % g < sub.length := by
    rw [hsub_len]
    exact lt_of_lt_of_le (Nat.mod_lt _ hg) (le_trans (Nat.le_of_dvd hL hdvd) hL_le)
  have hsub_eq (a : ℕ) : sub[f a]'(hf_sub a) = sub[(a + (L - s)) % g]'(hg_lt a) := by
    have h := hslice.getElem_eq_getElem_mod hg (f a) (hf_sub a)
    have hidx : f a % g = (a + (L - s)) % g := Nat.mod_mod_of_dvd _ hdvd
    exact h.trans (by congr 1)
  have hg_mod_add : (i + g + (L - s)) % g = (i + (L - s)) % g := by
    rw [show i + g + (L - s) = (i + (L - s)) + g by omega, Nat.add_mod_right]
  calc w[i + g]'hi
      = sub[f (i + g)]'(hf_sub (i + g)) := hmod_step (i + g) hi
    _ = sub[(i + g + (L - s)) % g]'(hg_lt (i + g)) := hsub_eq (i + g)
    _ = sub[(i + (L - s)) % g]'(hg_lt i) := by congr 1
    _ = sub[f i]'(hf_sub i) := (hsub_eq i).symm
    _ = w[i]'hi_lt := (hmod_step i hi_lt).symm

/-- If the shifted slice extended by `x[2 * t - 2] + m₁` is minimally `l₁`-periodic for some
`l₁ ∈ [1, t - 2]`, then `x ∉ mpt11B12 α t`. -/
theorem not_mem_mpt11B12_of_isMinimalPeriodic_ext {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {t : ℕ} (ht : 3 ≤ t)
    {x : DeBruijnVertex α (2 * t - 1)} {m₁ : α} {l₁ : ℕ} (hl₁ : l₁ ∈ Finset.Icc 1 (t - 2))
    (hext : ((wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (2 * t - 3)) ++
      [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m₁]).IsMinimalPeriodic l₁) :
    x ∉ mpt11B12 α t := by
  rw [Finset.mem_Icc] at hl₁
  rw [mem_mpt11B12_iff ht]
  let sub (m : α) (l : ℕ) := wordSlice (deBruijnShiftAt x (t - 1) m).val (t - l) (2 * t - 3)
  let ext (m : α) (l : ℕ) := sub m l ++ [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m]
  have hsub_len (m : α) {l : ℕ} (hl_pos : 1 ≤ l) (hl_t : l ≤ t - 2) :
      (sub m l).length = t - 2 + l := by
    dsimp only [sub]
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x _ _).length_val]; omega)]; omega
  have hext_len (m : α) {l : ℕ} (hl_pos : 1 ≤ l) (hl_t : l ≤ t - 2) :
      (ext m l).length = t - 1 + l := by
    simp only [ext, List.length_append, List.length_singleton]
    have := hsub_len m hl_pos hl_t; omega
  rintro (⟨m₂, l₂, hl₂, hsub₂, hnot_ext₂⟩ | ⟨hx_ne, hno_sub⟩)
  · rw [Finset.mem_Icc] at hl₂
    apply hnot_ext₂
    by_cases hm : m₂ = m₁
    · subst hm
      rcases lt_trichotomy l₂ l₁ with hlt | rfl | hgt
      · have hdrop := wordSlice_shiftAt_eq_drop_mpt11 hl₁.1 hl₁.2 hl₂.1 hlt.le x m₂
        have hp_sub₁ : (sub m₂ l₁).HasWordPeriod l₁ :=
          hext.hasWordPeriod.of_prefix (List.prefix_append (sub m₂ l₁) _)
        have hper₁ : (sub m₂ l₂).HasWordPeriod l₁ := by
          dsimp only [sub]; rw [hdrop]; exact hp_sub₁.drop (l₁ - l₂)
        have hg_pos : 0 < Nat.gcd l₁ l₂ := Nat.gcd_pos_of_pos_left l₂ hl₁.1
        have hs2_len := hsub_len m₂ hl₂.1 hl₂.2
        have hgcd : (sub m₂ l₂).HasWordPeriod (Nat.gcd l₁ l₂) :=
          hper₁.gcd hl₁.1 hl₂.1 hsub₂.hasWordPeriod (by
            have : Nat.gcd l₁ l₂ ≥ 1 := hg_pos
            change _ ≤ (sub m₂ l₂).length
            omega)
        have hg_eq : Nat.gcd l₁ l₂ = l₂ := by
          by_contra hne
          exact hsub₂.2 (Nat.gcd l₁ l₂) hg_pos
            (lt_of_le_of_ne (Nat.le_of_dvd hl₂.1 (Nat.gcd_dvd_right l₁ l₂)) hne) hgcd
        have hdvd : l₂ ∣ l₁ := hg_eq ▸ Nat.gcd_dvd_left l₁ l₂
        have hs1_len := hsub_len m₂ hl₁.1 hl₁.2
        have hext_slice : sub m₂ l₂ =
            ((ext m₂ l₁).drop (l₁ - l₂)).take (t - 2 + l₂) := by
          dsimp only [sub, ext]
          have htake : ((wordSlice (deBruijnShiftAt x (t - 1) m₂).val (t - l₁) (2 * t - 3) ++
              [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m₂]).drop (l₁ - l₂)).take
              (t - 2 + l₂) =
              (wordSlice (deBruijnShiftAt x (t - 1) m₂).val
                (t - l₁) (2 * t - 3)).drop (l₁ - l₂) := by
            change ((sub m₂ l₁ ++ _).drop _).take _ = (sub m₂ l₁).drop _
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            exact List.take_of_length_le (by rw [List.length_drop]; omega)
          exact hdrop.trans htake.symm
        have hext_per_l₂ : (ext m₂ l₁).HasWordPeriod l₂ := by
          have hle := hext_len m₂ hl₁.1 hl₁.2
          refine hasWordPeriod_of_hasWordPeriod_slice_mpt11 (s := l₁ - l₂) (len := t - 2 + l₂)
            hl₁.1 hl₂.1 hdvd (by omega) (by rw [hle]; omega) (by omega) hext.hasWordPeriod ?_
          rw [← hext_slice]
          exact hsub₂.hasWordPeriod
        exact False.elim (hext.2 l₂ hl₂.1 hlt hext_per_l₂)
      · exact hext
      · have hdrop := wordSlice_shiftAt_eq_drop_mpt11 hl₂.1 hl₂.2 hl₁.1 hgt.le x m₂
        have hp_sub₁ : (sub m₂ l₁).HasWordPeriod l₁ :=
          hext.hasWordPeriod.of_prefix (List.prefix_append (sub m₂ l₁) _)
        have hp_sub₂_on_1 : (sub m₂ l₁).HasWordPeriod l₂ := by
          dsimp only [sub]; rw [hdrop]; exact hsub₂.hasWordPeriod.drop (l₂ - l₁)
        have hg_pos : 0 < Nat.gcd l₂ l₁ := Nat.gcd_pos_of_pos_left l₁ hl₂.1
        have hs1 := hsub_len m₂ hl₁.1 hl₁.2
        have hs2 := hsub_len m₂ hl₂.1 hl₂.2
        have hgcd : (sub m₂ l₁).HasWordPeriod (Nat.gcd l₂ l₁) :=
          hp_sub₂_on_1.gcd hl₂.1 hl₁.1 hp_sub₁ (by
            have : 1 ≤ Nat.gcd l₂ l₁ := hg_pos
            change _ ≤ (sub m₂ l₁).length
            omega)
        have hsub₁_slice : sub m₂ l₁ =
            ((sub m₂ l₂).drop (l₂ - l₁)).take (t - 2 + l₁) := by
          have htake : ((sub m₂ l₂).drop (l₂ - l₁)).take (t - 2 + l₁) =
              (sub m₂ l₂).drop (l₂ - l₁) :=
            List.take_of_length_le (by rw [List.length_drop]; omega)
          rw [htake]
          exact hdrop
        have hsub₂_gcd : (sub m₂ l₂).HasWordPeriod (Nat.gcd l₂ l₁) := by
          refine hasWordPeriod_of_hasWordPeriod_slice_mpt11 (s := l₂ - l₁) (len := t - 2 + l₁)
            hl₂.1 hg_pos (Nat.gcd_dvd_left l₂ l₁) (by omega) (by rw [hs2]; omega)
            (by have := Nat.le_of_dvd hl₂.1 (Nat.gcd_dvd_left l₂ l₁); omega)
            hsub₂.hasWordPeriod ?_
          rw [← hsub₁_slice]
          exact hgcd
        have hg_lt : Nat.gcd l₂ l₁ < l₂ :=
          lt_of_le_of_lt (Nat.le_of_dvd hl₁.1 (Nat.gcd_dvd_right l₂ l₁)) hgt
        exact False.elim (hsub₂.2 (Nat.gcd l₂ l₁) hg_pos hg_lt hsub₂_gcd)
    · rcases le_or_gt l₂ l₁ with hle | hlt
      · have hslice_eq : sub m₂ l₂ =
            wordSlice (listShiftAt (ext m₁ l₁) (l₁ - 1) (m₂ - m₁)) (l₁ - l₂) (t - 3 + l₁) :=
          wordSlice_shiftAt_eq_of_le_mpt11 hl₁.1 hl₁.2 hl₂.1 hle x m₁ m₂
        have he_len := hext_len m₁ hl₁.1 hl₁.2
        have hnot := not_hasWordPeriod_wordSlice_listShiftAt hext.1
          (i := l₁ - l₂) (j := t - 3 + l₁) (k := l₁ - 1)
          (by omega) (by omega) (by change _ < (ext m₁ l₁).length; omega)
          (Or.inr (by omega)) (sub_ne_zero.mpr hm) hl₂.1 hle (by omega)
        rw [← hslice_eq] at hnot
        exact False.elim (hnot hsub₂.hasWordPeriod)
      · have hslice_eq : sub m₁ l₁ =
            wordSlice (listShiftAt (ext m₂ l₂) (l₂ - 1) (m₁ - m₂)) (l₂ - l₁) (t - 3 + l₂) :=
          wordSlice_shiftAt_eq_of_le_mpt11 hl₂.1 hl₂.2 hl₁.1 hlt.le x m₂ m₁
        let w : List α := (sub m₂ l₂).drop (l₂ - l₁)
        have hs1 := hsub_len m₁ hl₁.1 hl₁.2
        have hs2 := hsub_len m₂ hl₂.1 hl₂.2
        have he2 := hext_len m₂ hl₂.1 hl₂.2
        have hw_len : w.length = t - 2 + l₁ := by
          dsimp only [w]; rw [List.length_drop]; omega
        have hw_per : w.HasWordPeriod l₂ := hsub₂.hasWordPeriod.drop (l₂ - l₁)
        have hsub₁_eq_w : sub m₁ l₁ = listShiftAt w (l₁ - 1) (m₁ - m₂) := by
          refine List.ext_getElem (by rw [length_listShiftAt]; omega) fun i hi1 hi2 ↦ ?_
          have hhi1 : i < t - 2 + l₁ := by
            change i < (sub m₁ l₁).length at hi1; omega
          have hlt_ext : (l₂ - l₁) + i < (ext m₂ l₂).length := by omega
          have hlt_sub₂ : (l₂ - l₁) + i < (sub m₂ l₂).length := by omega
          have hlt_w : i < w.length := by omega
          have hslice_get : (sub m₁ l₁)[i]'hi1 =
              (listShiftAt (ext m₂ l₂) (l₂ - 1) (m₁ - m₂))[(l₂ - l₁) + i]'(by
                rw [length_listShiftAt]; exact hlt_ext) := by
            simp only [hslice_eq, getElem_wordSlice]
          rw [hslice_get]
          by_cases hik : i = l₁ - 1
          · subst hik
            have hidx_eq : l₂ - l₁ + (l₁ - 1) = l₂ - 1 := by omega
            have hL : (listShiftAt (ext m₂ l₂) (l₂ - 1) (m₁ - m₂))[l₂ - l₁ + (l₁ - 1)]'(by
                rw [length_listShiftAt]; exact hlt_ext) =
                (ext m₂ l₂)[l₂ - 1]'(by omega) + (m₁ - m₂) := by
              simp only [hidx_eq]
              exact getElem_listShiftAt_self (by omega) (m₁ - m₂)
            have hR : (listShiftAt w (l₁ - 1) (m₁ - m₂))[l₁ - 1]'hi2 =
                w[l₁ - 1]'hlt_w + (m₁ - m₂) :=
              getElem_listShiftAt_self hlt_w (m₁ - m₂)
            rw [hL, hR]
            simp only [ext, w]
            rw [List.getElem_append_left (by omega), List.getElem_drop]
            congr 2; omega
          · rw [getElem_listShiftAt_ne hlt_ext (by omega), getElem_listShiftAt_ne hlt_w hik]
            simp only [ext, w]
            rw [List.getElem_append_left hlt_sub₂, List.getElem_drop]
        have hw_sa : w.HasStrictPeriod l₂ ∨ w.HasAlmostPeriod l₂ := by
          by_cases hlen2 : 2 * l₂ ≤ w.length
          · exact Or.inl ⟨hl₂.1, hlen2, hw_per⟩
          · exact Or.inr ⟨hl₂.1, Nat.lt_of_not_ge hlen2, hw_per⟩
        have hsub₁_per : (listShiftAt w (l₁ - 1) (m₁ - m₂)).HasStrictPeriod l₁ := by
          rw [← hsub₁_eq_w]
          refine ⟨hl₁.1, ?_, hext.hasWordPeriod.of_prefix (List.prefix_append (sub m₁ l₁) _)⟩
          omega
        have hk_w : l₁ - 1 < w.length := by omega
        obtain ⟨m', hm'⟩ := berstelBoasson_listShiftAt hlt.le (by omega) hw_sa hk_w hsub₁_per
        let g := Nat.gcd l₂ l₁
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left l₁ hl₂.1
        have hlt_kl2 : (l₁ - 1) + l₂ < w.length := by omega
        have hlt_kl1 : (l₁ - 1) + l₁ < w.length := by omega
        have hw_12 : w[(l₁ - 1) + l₂]'hlt_kl2 = w[(l₁ - 1) + l₁]'hlt_kl1 := by
          have hm1 := hm'.2.2.getElem_eq_getElem_mod hg_pos ((l₁ - 1) + l₂)
            (by rw [length_listShiftAt]; exact hlt_kl2)
          have hm2 := hm'.2.2.getElem_eq_getElem_mod hg_pos ((l₁ - 1) + l₁)
            (by rw [length_listShiftAt]; exact hlt_kl1)
          have hmod_g : ((l₁ - 1) + l₂) % g = ((l₁ - 1) + l₁) % g := by
            have hd1 : Nat.ModEq g l₂ 0 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left l₂ l₁)
            have hd2 : Nat.ModEq g l₁ 0 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right l₂ l₁)
            exact Nat.ModEq.add_left (l₁ - 1) (hd1.trans hd2.symm)
          have heq_m' : (listShiftAt w (l₁ - 1) m')[(l₁ - 1) + l₂]'(by
              rw [length_listShiftAt]; exact hlt_kl2) =
              (listShiftAt w (l₁ - 1) m')[(l₁ - 1) + l₁]'(by
              rw [length_listShiftAt]; exact hlt_kl1) := by
            rw [hm1, hm2]; congr 1
          rw [getElem_listShiftAt_ne hlt_kl2 (by omega) m',
            getElem_listShiftAt_ne hlt_kl1 (by omega) m'] at heq_m'
          exact heq_m'
        have hw_k_l2 : w[l₁ - 1]'hk_w = w[(l₁ - 1) + l₂]'hlt_kl2 :=
          ((List.hasWordPeriod_iff.mp hw_per) (l₁ - 1) hlt_kl2).symm
        have hs1_k_l1 : (listShiftAt w (l₁ - 1) (m₁ - m₂))[l₁ - 1]'(by
            rw [length_listShiftAt]; exact hk_w) =
            (listShiftAt w (l₁ - 1) (m₁ - m₂))[(l₁ - 1) + l₁]'(by
            rw [length_listShiftAt]; exact hlt_kl1) :=
          ((List.hasWordPeriod_iff.mp hsub₁_per.2.2) (l₁ - 1)
            (by rw [length_listShiftAt]; exact hlt_kl1)).symm
        rw [getElem_listShiftAt_self hk_w,
          getElem_listShiftAt_ne hlt_kl1 (by omega) (m₁ - m₂), ← hw_12, ← hw_k_l2] at hs1_k_l1
        have hm_zero : m₁ - m₂ = 0 :=
          add_left_cancel (hs1_k_l1.trans (add_zero (w[l₁ - 1]'hk_w)).symm)
        exact False.elim (hm (sub_eq_zero.mp hm_zero).symm)
  · have he_len := hext_len m₁ hl₁.1 hl₁.2
    have hs_len := hsub_len m₁ hl₁.1 hl₁.2
    have hsub_per : (sub m₁ l₁).HasWordPeriod l₁ :=
      hext.hasWordPeriod.of_prefix (List.prefix_append (sub m₁ l₁) _)
    have hsub₁_min : (sub m₁ l₁).IsMinimalPeriodic l₁ := by
      refine ⟨⟨hl₁.1, by omega, hsub_per⟩, fun k hk0 hkl hk_per ↦ ?_⟩
      let g := Nat.gcd l₁ k
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k hl₁.1
      have hg_lt : g < l₁ := lt_of_le_of_lt (Nat.le_of_dvd hk0 (Nat.gcd_dvd_right l₁ k)) hkl
      have hsub_g : (sub m₁ l₁).HasWordPeriod g :=
        hsub_per.gcd hl₁.1 hk0 hk_per (by
          have : 1 ≤ g := hg_pos
          change _ ≤ (sub m₁ l₁).length; omega)
      have hext_g : (ext m₁ l₁).HasWordPeriod g := by
        rw [List.hasWordPeriod_iff]
        intro i hi
        have hi' : i + g < t - 1 + l₁ := by change i + g < (ext m₁ l₁).length at hi; omega
        by_cases hi_sub : i + g < t - 2 + l₁
        · change (sub m₁ l₁ ++ _)[i + g]'(by simp; omega) = (sub m₁ l₁ ++ _)[i]'(by simp; omega)
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact (List.hasWordPeriod_iff.mp hsub_g) i (by omega)
        · have hi_eq : i + g = t - 2 + l₁ := by omega
          have hi_lt_sub : i < (sub m₁ l₁).length := by omega
          have hlast : (ext m₁ l₁)[i + g]'hi =
              x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m₁ := by
            change (sub m₁ l₁ ++ _)[i + g]'(by simp; omega) = _
            rw [List.getElem_append_right (by omega)]
            simp [show i + g - (sub m₁ l₁).length = 0 by omega]
          have hext_i : (ext m₁ l₁)[i]'(by omega) = (sub m₁ l₁)[i]'hi_lt_sub := by
            change (sub m₁ l₁ ++ _)[i]'(by simp; omega) = _
            exact List.getElem_append_left hi_lt_sub
          have hidx_sub_lt : (sub m₁ l₁).length - l₁ < (sub m₁ l₁).length := by omega
          have hext_l := (List.hasWordPeriod_iff.mp hext.hasWordPeriod)
            ((sub m₁ l₁).length - l₁) (by change _ < (ext m₁ l₁).length; omega)
          have hext_l_rhs : (ext m₁ l₁)[(sub m₁ l₁).length - l₁]'(by omega) =
              (sub m₁ l₁)[(sub m₁ l₁).length - l₁]'hidx_sub_lt :=
            List.getElem_append_left hidx_sub_lt
          have hext_l_lhs : (ext m₁ l₁)[(sub m₁ l₁).length - l₁ + l₁]'(by omega) =
              x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m₁ := by
            change (sub m₁ l₁ ++ _)[_]'(by simp; omega) = _
            have hadd_len : (sub m₁ l₁).length - l₁ + l₁ = (sub m₁ l₁).length :=
              Nat.sub_add_cancel (by omega)
            rw [List.getElem_append_right (by omega)]
            simp [hadd_len]
          have ha_eq_sub : x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m₁ =
              (sub m₁ l₁)[(sub m₁ l₁).length - l₁]'hidx_sub_lt :=
            hext_l_lhs.symm.trans (hext_l.trans hext_l_rhs)
          have hmod1 := hsub_g.getElem_eq_getElem_mod hg_pos i hi_lt_sub
          have hmod2 := hsub_g.getElem_eq_getElem_mod hg_pos ((sub m₁ l₁).length - l₁)
            hidx_sub_lt
          have hmod_eq : i % g = ((sub m₁ l₁).length - l₁) % g := by
            have hl₁_mod : Nat.ModEq g l₁ 0 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left l₁ k)
            have hadd_mod : Nat.ModEq g (i + g) ((sub m₁ l₁).length - l₁ + l₁) := by
              have hsum : i + g = (sub m₁ l₁).length - l₁ + l₁ := by omega
              rw [hsum]
            have h1 : Nat.ModEq g i (i + g) := by
              change i % g = (i + g) % g
              exact (Nat.add_mod_right i g).symm
            have h2 : Nat.ModEq g ((sub m₁ l₁).length - l₁ + l₁) ((sub m₁ l₁).length - l₁) := by
              simpa using (Nat.ModEq.refl ((sub m₁ l₁).length - l₁)).add hl₁_mod
            exact h1.trans (hadd_mod.trans h2)
          have hsub_val : (sub m₁ l₁)[i]'hi_lt_sub =
              (sub m₁ l₁)[(sub m₁ l₁).length - l₁]'hidx_sub_lt := by
            rw [hmod1, hmod2]; congr 1
          rw [hlast, hext_i, ha_eq_sub, hsub_val]
      exact hext.2 g hg_pos hg_lt hext_g
    exact hno_sub m₁ l₁ (Finset.mem_Icc.mpr hl₁) hsub₁_min

/-- Any pair differing only at coordinate `t - 1` (`m ≠ 0`) intersects `mpt11B12 α t`. -/
theorem exists_mem_mpt11B12_of_shiftAt_ne {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {t : ℕ} (ht : 3 ≤ t)
    (x : DeBruijnVertex α (2 * t - 1)) {m : α} (hm : m ≠ 0) :
    x ∈ mpt11B12 α t ∨ deBruijnShiftAt x (t - 1) m ∈ mpt11B12 α t := by
  by_contra hnone
  rw [not_or] at hnone
  obtain ⟨hx_not, hy_not⟩ := hnone
  let y := deBruijnShiftAt x (t - 1) m
  have hy_sub (m' : α) (l : ℕ) :
      wordSlice (deBruijnShiftAt y (t - 1) m').val (t - l) (2 * t - 3) =
        wordSlice (deBruijnShiftAt x (t - 1) (m + m')).val (t - l) (2 * t - 3) := by
    simp only [y, val_deBruijnShiftAt, listShiftAt_listShiftAt]
  have hy_last : y.val[2 * t - 2]'(by rw [y.length_val]; omega) =
      x.val[2 * t - 2]'(by rw [x.length_val]; omega) := by
    simp only [y, val_deBruijnShiftAt]
    exact getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by omega) m
  have hy_t : y.val[t - 1]'(by rw [y.length_val]; omega) =
      x.val[t - 1]'(by rw [x.length_val]; omega) + m := by
    simp only [y, val_deBruijnShiftAt]
    exact getElem_listShiftAt_self (by rw [x.length_val]; omega) m
  rw [mem_mpt11B12_iff ht] at hx_not hy_not
  by_cases hex_sub : ∃ m₁ : α, ∃ l₁ ∈ Finset.Icc 1 (t - 2),
      (wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (2 * t - 3)).IsMinimalPeriodic l₁
  · obtain ⟨m₁, l₁, hl₁, hsub₁⟩ := hex_sub
    have hext₁ : ((wordSlice (deBruijnShiftAt x (t - 1) m₁).val (t - l₁) (2 * t - 3)) ++
        [x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m₁]).IsMinimalPeriodic l₁ := by
      by_contra hnot
      exact hx_not (Or.inl ⟨m₁, l₁, hl₁, hsub₁, hnot⟩)
    have hsub₂ :
        (wordSlice (deBruijnShiftAt y (t - 1) (m₁ - m)).val
          (t - l₁) (2 * t - 3)).IsMinimalPeriodic l₁ := by
      rw [hy_sub, add_sub_cancel]; exact hsub₁
    have hext₂ : ((wordSlice (deBruijnShiftAt y (t - 1) (m₁ - m)).val (t - l₁) (2 * t - 3)) ++
        [y.val[2 * t - 2]'(by rw [y.length_val]; omega) + (m₁ - m)]).IsMinimalPeriodic l₁ := by
      by_contra hnot
      exact hy_not (Or.inl ⟨m₁ - m, l₁, hl₁, hsub₂, hnot⟩)
    have hp1 := (hasWordPeriod_append_singleton_of_isMinimalPeriodic hsub₁).mp hext₁.hasWordPeriod
    rw [hy_sub, add_sub_cancel] at hext₂
    have hp2 := (hasWordPeriod_append_singleton_of_isMinimalPeriodic hsub₁).mp hext₂.hasWordPeriod
    rw [hy_last] at hp2
    have hm_zero : x.val[2 * t - 2]'(by rw [x.length_val]; omega) + m₁ =
        x.val[2 * t - 2]'(by rw [x.length_val]; omega) + (m₁ - m) := hp1.trans hp2.symm
    have h0 : m₁ = m₁ - m := add_left_cancel hm_zero
    have h1 : m₁ - m + m = m₁ := sub_add_cancel m₁ m
    rw [← h0] at h1
    exact hm (add_left_cancel (h1.trans (add_zero m₁).symm))
  · push Not at hex_sub
    have hx_eq : x.val[t - 1]'(by rw [x.length_val]; omega) =
        x.val[2 * t - 2]'(by rw [x.length_val]; omega) := by
      by_contra hne; exact hx_not (Or.inr ⟨hne, hex_sub⟩)
    have hy_ne : y.val[t - 1]'(by rw [y.length_val]; omega) ≠
        y.val[2 * t - 2]'(by rw [y.length_val]; omega) := by
      rw [hy_t, hy_last, hx_eq]
      intro hadd
      exact hm (add_left_cancel (hadd.trans (add_zero _).symm))
    refine hy_not (Or.inr ⟨hy_ne, fun m' l' hl' ↦ ?_⟩)
    rw [hy_sub]
    exact hex_sub (m + m') l' hl'

/-- Every length-`(2 * t - 2)` prefix `w` admits a unique extension `w ⊕ j` outside `mpt11B12 α t`.
-/
theorem exists_unique_not_mem_mpt11B12_snoc {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {t : ℕ} (ht : 3 ≤ t)
    (w : DeBruijnVertex α (2 * t - 2)) :
    ∃! j : α,
      DeBruijnVertex.mk (w.val ++ [j]) (by simp [w.length_val]; omega) ∉ mpt11B12 α t := by
  let extW (j : α) : DeBruijnVertex α (2 * t - 1) :=
    DeBruijnVertex.mk (w.val ++ [j]) (by simp [w.length_val]; omega)
  let x₀ : DeBruijnVertex α (2 * t - 1) := extW 0
  have hsub_eq (j r : α) (l : ℕ) (hl_t : l ≤ t - 2) :
      wordSlice (deBruijnShiftAt (extW j) (t - 1) r).val (t - l) (2 * t - 3) =
        wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (2 * t - 3) := by
    have hlen1 : (wordSlice (deBruijnShiftAt (extW j) (t - 1) r).val (t - l) (2 * t - 3)).length =
        t - 2 + l := by
      rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt (extW j) _ _).length_val]; omega)]
      omega
    have hlen2 : (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (2 * t - 3)).length =
        t - 2 + l := by
      rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x₀ _ _).length_val]; omega)]; omega
    refine List.ext_getElem (hlen1.trans hlen2.symm) fun i hi1 hi2 ↦ ?_
    rw [hlen1] at hi1
    rw [getElem_wordSlice, getElem_wordSlice]
    have hi_lt_w : (t - l) + i < w.val.length := by rw [w.length_val]; omega
    have hi_lt_j : (t - l) + i < (extW j).val.length := by rw [(extW j).length_val]; omega
    have hi_lt_x0 : (t - l) + i < x₀.val.length := by rw [x₀.length_val]; omega
    by_cases hik : (t - l) + i = t - 1
    · have hL : (deBruijnShiftAt (extW j) (t - 1) r).val[(t - l) + i]'(by
          rw [(deBruijnShiftAt (extW j) _ _).length_val]; omega) =
          w.val[t - 1]'(by rw [w.length_val]; omega) + r := by
        simp only [hik, val_deBruijnShiftAt]
        rw [getElem_listShiftAt_self (by rw [(extW j).length_val]; omega)]
        simp only [extW, DeBruijnVertex.val_mk]
        rw [List.getElem_append_left (by rw [w.length_val]; omega)]
      have hR : (deBruijnShiftAt x₀ (t - 1) r).val[(t - l) + i]'(by
          rw [(deBruijnShiftAt x₀ _ _).length_val]; omega) =
          w.val[t - 1]'(by rw [w.length_val]; omega) + r := by
        simp only [hik, val_deBruijnShiftAt]
        rw [getElem_listShiftAt_self (by rw [x₀.length_val]; omega)]
        simp only [x₀, extW, DeBruijnVertex.val_mk]
        rw [List.getElem_append_left (by rw [w.length_val]; omega)]
      exact hL.trans hR.symm
    · have hL : (deBruijnShiftAt (extW j) (t - 1) r).val[(t - l) + i]'(by
          rw [(deBruijnShiftAt (extW j) _ _).length_val]; omega) =
          w.val[(t - l) + i]'hi_lt_w := by
        simp only [val_deBruijnShiftAt]
        rw [getElem_listShiftAt_ne hi_lt_j hik r]
        simp only [extW, DeBruijnVertex.val_mk]
        exact List.getElem_append_left hi_lt_w
      have hR : (deBruijnShiftAt x₀ (t - 1) r).val[(t - l) + i]'(by
          rw [(deBruijnShiftAt x₀ _ _).length_val]; omega) =
          w.val[(t - l) + i]'hi_lt_w := by
        simp only [val_deBruijnShiftAt]
        rw [getElem_listShiftAt_ne hi_lt_x0 hik r]
        simp only [x₀, extW, DeBruijnVertex.val_mk]
        exact List.getElem_append_left hi_lt_w
      exact hL.trans hR.symm
  have hlast (j : α) : (extW j).val[2 * t - 2]'(by rw [(extW j).length_val]; omega) = j := by
    simp only [extW, DeBruijnVertex.val_mk]
    rw [List.getElem_append_right (by rw [w.length_val])]
    simp [w.length_val]
  have ht_coord (j : α) :
      (extW j).val[t - 1]'(by rw [(extW j).length_val]; omega) =
        w.val[t - 1]'(by rw [w.length_val]; omega) := by
    simp only [extW, DeBruijnVertex.val_mk]
    exact List.getElem_append_left (by rw [w.length_val]; omega)
  by_cases hex : ∃ r : α, ∃ l ∈ Finset.Icc 1 (t - 2),
      (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (2 * t - 3)).IsMinimalPeriodic l
  · obtain ⟨r, l, hl, hsub⟩ := hex
    have hl_mem := hl
    rw [Finset.mem_Icc] at hl
    have hsub_len : (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (2 * t - 3)).length =
        t - 2 + l := by
      rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x₀ _ _).length_val]; omega)]; omega
    have hidx_lt : (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (2 * t - 3)).length - l <
        (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (2 * t - 3)).length :=
      Nat.sub_lt (by omega) hsub.pos
    let a := (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (2 * t - 3))[
      (wordSlice (deBruijnShiftAt x₀ (t - 1) r).val (t - l) (2 * t - 3)).length - l]'hidx_lt
    let j₀ := a - r
    refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
    · have hext_per : (wordSlice (deBruijnShiftAt (extW j₀) (t - 1) r).val (t - l) (2 * t - 3) ++
          [(extW j₀).val[2 * t - 2]'(by rw [(extW j₀).length_val]; omega) + r]).IsMinimalPeriodic
            l := by
        rw [hsub_eq j₀ r l hl.2, hlast j₀]
        refine isMinimalPeriodic_append_singleton_of_hasWordPeriod hsub ?_
        rw [hasWordPeriod_append_singleton_of_isMinimalPeriodic hsub]
        simp [j₀, a]
      exact not_mem_mpt11B12_of_isMinimalPeriodic_ext ht hl_mem hext_per
    · by_contra hne
      apply hj
      rw [mem_mpt11B12_iff ht]
      refine Or.inl ⟨r, l, hl_mem, ?_, fun hext_j ↦ ?_⟩
      · rw [hsub_eq j r l hl.2]; exact hsub
      · rw [hsub_eq j r l hl.2, hlast j] at hext_j
        have hp := (hasWordPeriod_append_singleton_of_isMinimalPeriodic hsub).mp
          hext_j.hasWordPeriod
        exact hne (eq_sub_of_add_eq hp)
  · push Not at hex
    let j₀ := w.val[t - 1]'(by rw [w.length_val]; omega)
    refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
    · dsimp only
      rw [mem_mpt11B12_iff ht, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, l, hl, hsub, _⟩
        rw [Finset.mem_Icc] at hl
        rw [hsub_eq j₀ r l hl.2] at hsub
        exact hex r l (Finset.mem_Icc.mpr hl) hsub
      · rintro ⟨hne, _⟩
        exact hne ((ht_coord j₀).trans (hlast j₀).symm)
    · by_contra hne
      apply hj
      rw [mem_mpt11B12_iff ht]
      refine Or.inr ⟨?_, fun r l hl ↦ ?_⟩
      · rw [ht_coord j, hlast j]; exact Ne.symm hne
      · rw [Finset.mem_Icc] at hl
        rw [hsub_eq j r l hl.2]
        exact hex r l (Finset.mem_Icc.mpr hl)

/-- **Theorem 3.9 (`\label{MPT11}`, cardinality)**: for `3 ≤ t` and `2 ≤ Fintype.card α`,
`(mpt11Code α t).card = Fintype.card α ^ (2 * t - 2) * (Fintype.card α - 1) + Fintype.card α ^ t`.
-/
theorem card_mpt11Code {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : 3 ≤ t) (hd : 2 ≤ Fintype.card α) :
    (mpt11Code α t).card =
      Fintype.card α ^ (2 * t - 2) * (Fintype.card α - 1) + Fintype.card α ^ t := by
  classical
  let S := mpt11Code α t
  let P3 (w : DeBruijnVertex α (2 * t - 2)) : Prop := w.val.take (t - 2) = w.val.drop t
  let snocT (w : DeBruijnVertex α (2 * t - 2)) (j : α) : DeBruijnVertex α (2 * t - 1) :=
    DeBruijnVertex.mk (w.val ++ [j]) (by simp [w.length_val]; omega)
  have hsnoc_pref (w : DeBruijnVertex α (2 * t - 2)) (j : α) :
      deBruijnPrefix (snocT w j) = w := by
    ext1
    have htake_eq : List.take (2 * t - 1 - 1) (w.val ++ [j]) = w.val := by
      have hlen : w.val.length = 2 * t - 1 - 1 := by rw [w.length_val]; omega
      exact List.take_left' hlen
    simpa [snocT, val_deBruijnPrefix] using htake_eq
  have hpart : S = Finset.univ.biUnion (fun w : DeBruijnVertex α (2 * t - 2) ↦
      (Finset.univ : Finset α).image (snocT w) ∩ S) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, Finset.mem_image, true_and]
    constructor
    · intro hx
      let px : DeBruijnVertex α (2 * t - 2) :=
        DeBruijnVertex.mk (x.val.take (2 * t - 2)) (by rw [List.length_take, x.length_val]; omega)
      refine ⟨px, ⟨x.val[2 * t - 2]'(by rw [x.length_val]; omega), ?_⟩, hx⟩
      ext1
      simp only [snocT, px, DeBruijnVertex.val_mk]
      have hsplit := (List.take_append_drop (2 * t - 2) x.val).symm
      have hdrop : x.val.drop (2 * t - 2) = [x.val[2 * t - 2]'(by rw [x.length_val]; omega)] := by
        rw [List.drop_eq_getElem_cons (by rw [x.length_val]; omega)]
        rw [List.drop_eq_nil_of_le (by rw [x.length_val]; omega)]
      exact (hsplit.trans (congrArg (x.val.take (2 * t - 2) ++ ·) hdrop)).symm
    · rintro ⟨_, ⟨_, rfl⟩, hx⟩; exact hx
  have hdisj : ((Finset.univ : Finset (DeBruijnVertex α (2 * t - 2))) : Set _).PairwiseDisjoint
      (fun w : DeBruijnVertex α (2 * t - 2) ↦
        (Finset.univ : Finset α).image (snocT w) ∩ S) := by
    intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₁).1
    obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu₂).1
    have hp := congrArg deBruijnPrefix h2
    rw [hsnoc_pref, hsnoc_pref] at hp
    exact hp.symm
  have hinj (w : DeBruijnVertex α (2 * t - 2)) : Function.Injective (snocT w) := fun a b hab ↦ by
    have hval := congrArg DeBruijnVertex.val hab
    simpa [snocT] using hval
  have hfiber (w : DeBruijnVertex α (2 * t - 2)) :
      ((Finset.univ : Finset α).image (snocT w) ∩ S).card =
        if P3 w then Fintype.card α else Fintype.card α - 1 := by
    by_cases hP3 : P3 w
    · simp only [hP3, ↓reduceIte]
      have heq : (Finset.univ : Finset α).image (snocT w) ∩ S =
          (Finset.univ : Finset α).image (snocT w) := by
        rw [Finset.inter_eq_left]
        intro u hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        rw [mem_mpt11Code_iff_or ht hd]
        right
        rw [hsnoc_pref]
        exact hP3
      rw [heq, Finset.card_image_of_injective _ (hinj w), Finset.card_univ]
    · simp only [hP3, ↓reduceIte]
      obtain ⟨j₀, hj₀_not, hj₀_uniq⟩ := exists_unique_not_mem_mpt11B12_snoc ht w
      have heq : (Finset.univ : Finset α).image (snocT w) ∩ S =
          (Finset.univ.erase j₀).image (snocT w) := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, Finset.mem_erase]
        constructor
        · rintro ⟨⟨j, _, rfl⟩, hjS⟩
          refine ⟨j, ⟨fun hj_eq ↦ ?_, trivial⟩, rfl⟩
          subst hj_eq
          rw [mem_mpt11Code_iff_or ht hd, hsnoc_pref] at hjS
          exact hjS.elim (by simpa [snocT] using hj₀_not) hP3
        · rintro ⟨j, ⟨hj_ne, _⟩, rfl⟩
          refine ⟨⟨j, trivial, rfl⟩, ?_⟩
          rw [mem_mpt11Code_iff_or ht hd]
          refine Or.inl ?_
          by_contra hj_not
          exact hj_ne (hj₀_uniq j (by simpa [snocT] using hj_not))
      rw [heq, Finset.card_image_of_injective _ (hinj w),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let P3Set := Finset.univ.filter P3
  have hP3_card : P3Set.card = Fintype.card α ^ t := by
    let toW (u : DeBruijnVertex α t) : DeBruijnVertex α (2 * t - 2) :=
      DeBruijnVertex.mk (u.val ++ u.val.take (t - 2))
        (by rw [List.length_append, List.length_take, u.length_val]; omega)
    have hcard_bij : (Finset.univ : Finset (DeBruijnVertex α t)).card = P3Set.card :=
      Finset.card_bij (fun u _ ↦ toW u)
        (fun u _ ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change (u.val ++ u.val.take (t - 2)).take (t - 2) =
            (u.val ++ u.val.take (t - 2)).drop t
          rw [List.take_append_of_le_length (by rw [u.length_val]; omega),
            List.drop_append, List.drop_eq_nil_of_le u.length_val.le, List.nil_append,
            u.length_val, Nat.sub_self, List.drop_zero])
        (fun u₁ _ u₂ _ heq ↦ by
          ext1
          have htake := congrArg (fun z : DeBruijnVertex α (2 * t - 2) ↦ z.val.take t) heq
          simp only [toW, DeBruijnVertex.val_mk] at htake
          have ht1 : (u₁.val ++ u₁.val.take (t - 2)).take t = u₁.val :=
            List.take_left' u₁.length_val
          have ht2 : (u₂.val ++ u₂.val.take (t - 2)).take t = u₂.val :=
            List.take_left' u₂.length_val
          rwa [ht1, ht2] at htake)
        (fun w hw ↦ by
          rw [Finset.mem_filter] at hw
          refine ⟨DeBruijnVertex.mk (w.val.take t) (by rw [List.length_take, w.length_val]; omega),
            Finset.mem_univ _, ?_⟩
          ext1
          have htake_t2 : (w.val.take t).take (t - 2) = w.val.take (t - 2) := by
            rw [List.take_take, min_eq_left (by omega)]
          change w.val.take t ++ (w.val.take t).take (t - 2) = w.val
          rw [htake_t2, hw.2]
          exact List.take_append_drop t w.val)
    rw [← hcard_bij, Finset.card_univ, DeBruijnVertex.card]
  have hsplit_sum :
      ∑ w : DeBruijnVertex α (2 * t - 2), (if P3 w then Fintype.card α else Fintype.card α - 1) =
        ∑ w ∈ P3Set, Fintype.card α + ∑ w ∈ P3Setᶜ, (Fintype.card α - 1) := by
    rw [← Finset.sum_add_sum_compl P3Set]
    congr 1
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Finset.mem_filter] at hw
      simp [hw.2]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Finset.mem_compl, Finset.mem_filter, not_and] at hw
      have hnot : ¬ P3 w := fun h ↦ hw (Finset.mem_univ _) h
      simp [hnot]
  have hcompl_card : P3Setᶜ.card = Fintype.card α ^ (2 * t - 2) - Fintype.card α ^ t := by
    rw [Finset.card_compl, hP3_card, Fintype.card_eq_nat_card]
    simp [DeBruijnVertex.card]
  have hpow_le : Fintype.card α ^ t ≤ Fintype.card α ^ (2 * t - 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  change S.card = _
  rw [hpart, Finset.card_biUnion hdisj]
  simp_rw [hfiber]
  rw [hsplit_sum, Finset.sum_const, Finset.sum_const, hP3_card, hcompl_card, smul_eq_mul,
    smul_eq_mul]
  have hmul :
      Fintype.card α ^ t * Fintype.card α +
        (Fintype.card α ^ (2 * t - 2) - Fintype.card α ^ t) * (Fintype.card α - 1) =
      Fintype.card α ^ (2 * t - 2) * (Fintype.card α - 1) + Fintype.card α ^ t := by
    have hd1 : Fintype.card α = (Fintype.card α - 1) + 1 := by omega
    rw [hd1]
    calc ((Fintype.card α - 1 + 1) ^ t * (Fintype.card α - 1 + 1) +
            ((Fintype.card α - 1 + 1) ^ (2 * t - 2) - (Fintype.card α - 1 + 1) ^ t) *
              (Fintype.card α - 1))
        = (Fintype.card α - 1 + 1) ^ t * (Fintype.card α - 1) + (Fintype.card α - 1 + 1) ^ t +
            ((Fintype.card α - 1 + 1) ^ (2 * t - 2) - (Fintype.card α - 1 + 1) ^ t) *
              (Fintype.card α - 1) := by rw [mul_add, mul_one]
      _ = ((Fintype.card α - 1 + 1) ^ t +
            ((Fintype.card α - 1 + 1) ^ (2 * t - 2) - (Fintype.card α - 1 + 1) ^ t)) *
              (Fintype.card α - 1) + (Fintype.card α - 1 + 1) ^ t := by
            rw [add_right_comm, ← add_mul]
      _ = (Fintype.card α - 1 + 1) ^ (2 * t - 2) * (Fintype.card α - 1) +
            (Fintype.card α - 1 + 1) ^ t := by
            rw [Nat.add_sub_of_le (by rwa [← hd1])]
  exact hmul

end Mpt11Construction

end Papers.arxiv_1412_5842
