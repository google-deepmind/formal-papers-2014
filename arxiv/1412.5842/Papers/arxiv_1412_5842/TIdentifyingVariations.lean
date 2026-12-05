module

public import Papers.arxiv_1412_5842.Mpt11Construction

import Mathlib.Data.ZMod.Basic

/-!
# `t`-Identifying Codes for `n = 2t - 1 ≥ 5` (Theorem 3.9)

This module completes Theorem 3.9 (`\label{MPT11}`, lines 398–409) of Debra Boutin, Victoria
Horan Goliber, and Mikko Pelto, *Identifying Codes on Directed De Bruijn Graphs*,
`arXiv:1412.5842v3`:

- Building on `mpt11Code` and its exact cardinality `card_mpt11Code` from
  `Mpt11Construction.lean`, this module proves that for `3 ≤ t` and an additive commutative group
  alphabet `α` with `2 ≤ Fintype.card α`, `mpt11Code α t` is a `t`-identifying code of
  `deBruijnDigraph α (2 * t - 1)` (`isIdentifyingCode_mpt11Code`), yielding
  `(deBruijnDigraph α (2 * t - 1)).IsIdentifiable t` over every finite alphabet `α` with
  `2 ≤ Fintype.card α` (`isIdentifiable_deBruijn_of_two_mul_sub_one`).

## Main declarations

- `isIdentifyingCode_mpt11Code`
- `isIdentifiable_deBruijn_of_two_mul_sub_one`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Theorem 3.9 (`\label{MPT11}`, lines 398–409): `isIdentifyingCode_mpt11Code`,
    `isIdentifiable_deBruijn_of_two_mul_sub_one`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set
open scoped Papers.arxiv_1412_5842

section Mpt11Verification

private lemma getElem_eq_of_take_eq {α : Type*} {u v : List α} {k i : ℕ}
    (htake : u.take k = v.take k) (hik : i < k) (hiu : i < u.length) (hiv : i < v.length) :
    u[i]'hiu = v[i]'hiv := by
  have h := congrArg (fun l : List α ↦ l[i]?) htake
  simpa [List.getElem?_eq_getElem (by rw [List.length_take]; omega : i < (u.take k).length),
    List.getElem?_eq_getElem (by rw [List.length_take]; omega : i < (v.take k).length),
    List.getElem_take] using h

private lemma getElem_drop_eq_take_at {α : Type*} {n s i : ℕ} {u v : DeBruijnVertex α n}
    (hdrop : u.val.drop s = v.val.take (n - s)) (hi : i < n - s) :
    u.val[s + i]'(by rw [u.length_val]; omega) = v.val[i]'(by rw [v.length_val]; omega) := by
  have h := congrArg (fun l : List α ↦ l[i]?) hdrop
  simpa [List.getElem?_eq_getElem (by rw [List.length_drop, u.length_val]; omega :
      i < (u.val.drop s).length),
    List.getElem?_eq_getElem (by rw [List.length_take, v.length_val]; omega :
      i < (v.val.take (n - s)).length),
    List.getElem_drop, List.getElem_take] using h

private lemma getElem_drop_eq_take_at' {α : Type*} {n s m i : ℕ} {u v : DeBruijnVertex α n}
    (hm : m = n - s) (hdrop : u.val.drop s = v.val.take m) (hi : i < m) :
    u.val[s + i]'(by rw [u.length_val]; omega) = v.val[i]'(by rw [v.length_val]; omega) := by
  subst hm
  exact getElem_drop_eq_take_at hdrop hi

private lemma mem_inBall_of_drop_eq {α : Type*} {n t s : ℕ} (hs : s ≤ t) (ht : t ≤ n)
    {u v : DeBruijnVertex α n} (hdrop : u.val.drop s = v.val.take (n - s)) :
    u ∈ (deBruijnDigraph α n).inBall t v := by
  rw [mem_inBall_deBruijn_iff ht]
  exact ⟨s, hs, hdrop⟩

private lemma drop_shiftAt_replicate {α : Type*} [AddCommGroup α] {n t : ℕ}
    (ht : 2 ≤ t) (htn : t ≤ n) (z : DeBruijnVertex α n) (c₁ c₂ : α) :
    (deBruijnShiftAt (DeBruijnVertex.mk (List.replicate t c₁ ++ z.val.take (n - t))
      (by simp [z.length_val]; omega) : DeBruijnVertex α n) (t - 1) c₂).val.drop t =
      z.val.take (n - t) := by
  let w : DeBruijnVertex α n :=
    DeBruijnVertex.mk (List.replicate t c₁ ++ z.val.take (n - t))
      (by simp [z.length_val]; omega)
  have hlen : ((deBruijnShiftAt w (t - 1) c₂).val.drop t).length = n - t := by
    rw [List.length_drop, (deBruijnShiftAt w _ _).length_val]
  refine List.ext_getElem (by rw [hlen, List.length_take, z.length_val]; omega) fun i hi1 hi2 ↦ ?_
  rw [hlen] at hi1
  rw [List.getElem_drop, List.getElem_take]
  have hti : t + i < w.val.length := by rw [w.length_val]; omega
  change (deBruijnShiftAt w (t - 1) c₂).val[t + i]'
    (by rw [(deBruijnShiftAt w _ _).length_val]; omega) =
    z.val[i]'(by rw [z.length_val]; omega)
  simp only [val_deBruijnShiftAt]
  rw [getElem_listShiftAt_ne hti (by omega : t + i ≠ t - 1)]
  simp only [w, DeBruijnVertex.val_mk]
  rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
  simp only [List.length_replicate, Nat.add_sub_cancel_left, List.getElem_take]

private lemma exists_const_prefix_diff {α : Type*} {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {x y : DeBruijnVertex α n} (htake : x.val.take k = y.val.take k)
    (hk_ne : x.val[k]'(by rw [x.length_val]; exact hkn) ≠
      y.val[k]'(by rw [y.length_val]; exact hkn)) :
    ∃ (u v : DeBruijnVertex α n) (s : ℕ),
      ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
      ∃ (_ : 1 ≤ s) (hs_k : s ≤ k),
        u.val[s]'(by rw [u.length_val]; omega) ≠ v.val[0]'(by rw [v.length_val]; omega) ∧
        ∀ i : ℕ, (hi : i < s) →
          u.val[i]'(by rw [u.length_val]; omega) = u.val[0]'(by rw [u.length_val]; omega) ∧
          v.val[i]'(by rw [v.length_val]; omega) = v.val[0]'(by rw [v.length_val]; omega) := by
  classical
  have hxy_pref (i : ℕ) (hi : i < k) :
      x.val[i]'(by rw [x.length_val]; omega) = y.val[i]'(by rw [y.length_val]; omega) :=
    getElem_eq_of_take_eq htake hi (by rw [x.length_val]; omega) (by rw [y.length_val]; omega)
  by_cases hconst : ∀ i : ℕ, (hi : i < k) →
      x.val[i]'(by rw [x.length_val]; exact hi.trans hkn) =
        x.val[0]'(by rw [x.length_val]; omega)
  · by_cases hx0 : x.val[k]'(by rw [x.length_val]; exact hkn) =
        x.val[0]'(by rw [x.length_val]; omega)
    · refine ⟨y, x, k, Or.inr ⟨rfl, rfl⟩, hk, le_rfl, ?_, fun i hi ↦ ?_⟩
      · rw [← hx0]; exact hk_ne.symm
      · exact ⟨(hxy_pref i hi).symm.trans ((hconst i hi).trans (hxy_pref 0 hk)), hconst i hi⟩
    · refine ⟨x, y, k, Or.inl ⟨rfl, rfl⟩, hk, le_rfl, ?_, fun i hi ↦ ?_⟩
      · rw [← hxy_pref 0 hk]; exact hx0
      · exact ⟨hconst i hi, (hxy_pref i hi).symm.trans ((hconst i hi).trans (hxy_pref 0 hk))⟩
  · push Not at hconst
    let P (i : ℕ) : Prop :=
      ∃ hi : i < k, x.val[i]'(by rw [x.length_val]; exact hi.trans hkn) ≠
        x.val[0]'(by rw [x.length_val]; omega)
    have hexP : ∃ i, P i := hconst
    let s := Nat.find hexP
    obtain ⟨hs_lt, hs_ne⟩ := Nat.find_spec hexP
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hs_eq : s = 0 := by omega
      apply hs_ne
      congr 1
    have hs_all (i : ℕ) (hi : i < s) :
        x.val[i]'(by rw [x.length_val]; omega) = x.val[0]'(by rw [x.length_val]; omega) := by
      by_contra hne
      exact Nat.find_min hexP hi ⟨hi.trans hs_lt, hne⟩
    refine ⟨x, y, s, Or.inl ⟨rfl, rfl⟩, hs_pos, hs_lt.le, ?_, fun i hi ↦ ?_⟩
    · rw [← hxy_pref 0 hk]; exact hs_ne
    · exact ⟨hs_all i hi,
        (hxy_pref i (hi.trans hs_lt)).symm.trans ((hs_all i hi).trans (hxy_pref 0 hk))⟩

private lemma take_succ_isPeriodicOrAlmostMinimal_of_drop_mem_inBall_mpt11 {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {t k : ℕ} (ht : 3 ≤ t)
    (hk_ge : t - 1 ≤ k) (hk_lt : k < 2 * t - 1) {c : α}
    {x y : DeBruijnVertex α (2 * t - 1)} (hc_ne : c ≠ y.val[0]'(by rw [y.length_val]; omega))
    (htake : x.val.take k = y.val.take k)
    (hk_ne : x.val[k]'(by rw [x.length_val]; exact hk_lt) ≠
      y.val[k]'(by rw [y.length_val]; exact hk_lt))
    (hu_in_y : DeBruijnVertex.mk (List.replicate (2 * t - 2 - k) c ++ x.val.take (k + 1))
      (by simp [x.length_val]; omega) ∈ (deBruijnDigraph α (2 * t - 1)).inBall t y) :
    let u := DeBruijnVertex.mk (List.replicate (2 * t - 2 - k) c ++ x.val.take (k + 1))
      (by simp [x.length_val]; omega)
    (∃ l : ℕ, 1 ≤ l ∧ l ≤ k + 2 - t ∧ IsPeriodicOrAlmostMinimal l (x.val.take (k + 1))) ∧
      (∀ l : ℕ, 1 ≤ l → l ≤ k + 2 - t → IsPeriodicOrAlmostMinimal l (x.val.take (k + 1)) →
        l ≤ t - 2 → u ∉ mpt11B12 α t) := by
  classical
  intro u
  have ht_le_n : t ≤ 2 * t - 1 := by omega
  rw [mem_inBall_deBruijn_iff ht_le_n] at hu_in_y
  obtain ⟨s₀, hs₀_t, hs₀_eq⟩ := hu_in_y
  let n := 2 * t - 1
  let Q : Finset ℕ := (Finset.Icc (t - 1) n).filter fun p ↦ u.val.drop (n - p) = y.val.take p
  have hQ_ne : Q.Nonempty := by
    refine ⟨n - s₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    rwa [show n - (n - s₀) = s₀ by omega]
  let p := Q.max' hQ_ne
  have hp_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem Q hQ_ne)).1
  have hp_eq : u.val.drop (n - p) = y.val.take p :=
    (Finset.mem_filter.mp (Finset.max'_mem Q hQ_ne)).2
  have hp_ge : t - 1 ≤ p := hp_mem.1
  have hp_le : p ≤ n := hp_mem.2
  have hp_le_k : p ≤ k := by
    by_contra hp_gt
    have hp_ge' : k + 1 ≤ p := by omega
    by_cases hp_eq_k1 : p = k + 1
    · rw [hp_eq_k1] at hp_eq
      have h0 := getElem_drop_eq_take_at' (by omega) hp_eq (i := k) (by omega)
      have hrep : u.val[(n - (k + 1)) + k]'(by rw [u.length_val]; omega) =
          x.val[k]'(by rw [x.length_val]; exact hk_lt) := by
        simp only [u, DeBruijnVertex.val_mk]
        rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
        simp only [List.length_replicate, show n - (k + 1) + k - (2 * t - 2 - k) = k by omega,
          List.getElem_take]
      exact hk_ne (hrep.symm.trans h0)
    · have h0 := getElem_drop_eq_take_at' (by omega) hp_eq (i := 0) (by omega)
      have hrep : u.val[(n - p) + 0]'(by rw [u.length_val]; omega) = c := by
        simp only [u, DeBruijnVertex.val_mk]
        rw [List.getElem_append_left (by rw [List.length_replicate]; omega), List.getElem_replicate]
      exact hc_ne (hrep.symm.trans h0)
  let l := k + 1 - p
  have hl_pos : 1 ≤ l := by omega
  have hl_bound : l ≤ k + 2 - t := by omega
  have hdrop_x : (x.val.take (k + 1)).drop l = x.val.take p := by
    have hu_drop : u.val.drop (n - p) = (x.val.take (k + 1)).drop l := by
      simp only [u, DeBruijnVertex.val_mk]
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [List.length_replicate]; omega),
        List.nil_append, List.length_replicate]
      congr 1; omega
    have hy_take : y.val.take p = x.val.take p := by
      calc y.val.take p = (y.val.take k).take p := by rw [List.take_take, Nat.min_eq_left hp_le_k]
        _ = (x.val.take k).take p := by rw [htake]
        _ = x.val.take p := by rw [List.take_take, Nat.min_eq_left hp_le_k]
    exact hu_drop.symm.trans (hp_eq.trans hy_take)
  have hper_x : (x.val.take (k + 1)).HasWordPeriod l := by
    rw [List.hasWordPeriod_iff]
    intro i hi
    rw [List.length_take, x.length_val, min_eq_left (by omega)] at hi
    have hidx := congrArg (fun lst : List α ↦ lst[i]?) hdrop_x
    simpa [List.getElem?_eq_getElem (by
        rw [List.length_drop, List.length_take, x.length_val]; omega :
        i < ((x.val.take (k + 1)).drop l).length),
      List.getElem?_eq_getElem (by rw [List.length_take, x.length_val]; omega :
        i < (x.val.take p).length),
      List.getElem_drop, List.getElem_take, Nat.add_comm l i] using hidx
  have hQ_max_not_per : ∀ l' : ℕ, 0 < l' → l' < l →
      ¬ (x.val.take (k + 1)).HasWordPeriod l' := by
    intro l' hl'0 hl'l hl'_per
    let p' := k + 1 - l'
    have hp'_mem : p' ∈ Q := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hu_drop' : u.val.drop (n - p') = (x.val.take (k + 1)).drop l' := by
        simp only [u, DeBruijnVertex.val_mk]
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [List.length_replicate]; omega),
          List.nil_append, List.length_replicate]
        congr 1; omega
      have hdrop_eq : (x.val.take (k + 1)).drop l' = x.val.take p' := by
        refine List.ext_getElem (by
          rw [List.length_drop, List.length_take, List.length_take, x.length_val]; omega)
          fun i hi1 hi2 ↦ ?_
        rw [List.length_take, x.length_val, min_eq_left (by omega)] at hi2
        rw [List.getElem_drop, List.getElem_take, List.getElem_take]
        have hper_i := (List.hasWordPeriod_iff.mp hl'_per) i
          (by rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega)
        rw [List.getElem_take, List.getElem_take] at hper_i
        simpa [Nat.add_comm l' i] using hper_i
      have hy_take' : y.val.take p' = x.val.take p' := by
        calc y.val.take p' = (y.val.take k).take p' := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
          _ = (x.val.take k).take p' := by rw [htake]
          _ = x.val.take p' := by rw [List.take_take, Nat.min_eq_left (by omega)]
      exact hu_drop'.trans (hdrop_eq.trans hy_take'.symm)
    have hp'_le : p' ≤ p := Finset.le_max' Q p' hp'_mem
    have h_l'_ge : l ≤ l' := by
      dsimp only [l, p'] at *
      omega
    exact absurd h_l'_ge (not_le_of_gt hl'l)
  have hlen_x_k1 : (x.val.take (k + 1)).length = k + 1 := by
    rw [List.length_take, x.length_val, min_eq_left (by omega)]
  have hmin_x : IsPeriodicOrAlmostMinimal l (x.val.take (k + 1)) := by
    by_cases h2l : 2 * l ≤ (x.val.take (k + 1)).length
    · exact Or.inl ⟨⟨hl_pos, h2l, hper_x⟩, hQ_max_not_per⟩
    · have h2l_gt : (x.val.take (k + 1)).length < 2 * l := Nat.lt_of_not_ge h2l
      have h_eq : l = t ∧ k = 2 * t - 2 ∧ p = t - 1 := by
        rw [hlen_x_k1] at h2l_gt
        dsimp only [l] at *
        omega
      refine Or.inr ?_
      rw [List.isAlmostMinimalPeriodic_iff_canonical_of_le (by omega) h2l_gt]
      have hext_len_eq :
          (x.val.take (k + 1) ++ ((x.val.take (k + 1)).take l).drop
            ((x.val.take (k + 1)).length - l)).length = 2 * l := by
        rw [List.length_append, List.length_drop, List.length_take, List.length_take,
          List.length_take, x.length_val, min_eq_left (by omega), min_eq_left (by omega)]
        omega
      refine ⟨hl_pos, hper_x, ⟨hl_pos, by rw [hext_len_eq], ?_⟩, fun l' hl'0 hl'l hl'_per ↦ ?_⟩
      · rw [List.hasWordPeriod_iff]
        intro i hi
        rw [hext_len_eq] at hi
        by_cases hil : i + l < k + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact (List.hasWordPeriod_iff.mp hper_x) i (by rw [hlen_x_k1]; exact hil)
        · have hi_ge : k + 1 ≤ i + l := Nat.le_of_not_lt hil
          rw [List.getElem_append_right (by rw [hlen_x_k1]; exact hi_ge),
            List.getElem_append_left (by rw [hlen_x_k1]; omega),
            List.getElem_drop, List.getElem_take]
          congr 1; rw [hlen_x_k1]; omega
      · exact hQ_max_not_per l' hl'0 hl'l (hl'_per.of_prefix (List.prefix_append _ _))
  refine ⟨⟨l, hl_pos, hl_bound, hmin_x⟩, fun l₁ hl₁_pos hl₁_bd hmin₁ hl₁_le ↦ ?_⟩
  have hper₁ : (x.val.take (k + 1)).HasWordPeriod l₁ :=
    hmin₁.elim List.IsMinimalPeriodic.hasWordPeriod List.IsAlmostMinimalPeriodic.hasWordPeriod
  have hu_ext_per : ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₁) (2 * t - 3)) ++
      [u.val[2 * t - 2]'(by rw [u.length_val]; omega) + 0]).HasWordPeriod l₁ := by
    rw [List.hasWordPeriod_iff]
    intro i hi
    have hsub_len :
        (wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₁) (2 * t - 3)).length = t - 2 + l₁ := by
      rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt u _ _).length_val]; omega)]; omega
    rw [List.length_append, List.length_singleton, hsub_len] at hi
    have hget (j : ℕ) (hj : j < t - 1 + l₁) :
        ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₁) (2 * t - 3)) ++
          [u.val[2 * t - 2]'(by rw [u.length_val]; omega) + 0])[j]'(by
          rw [List.length_append, List.length_singleton, hsub_len]; omega) =
          (x.val.take (k + 1))[j + (t - l₁) - (2 * t - 2 - k)]'(by
          rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega) := by
      have hidx_lt : j + (t - l₁) < u.val.length := by rw [u.length_val]; omega
      have hsub_u : u.val[j + (t - l₁)]'hidx_lt =
          (x.val.take (k + 1))[j + (t - l₁) - (2 * t - 2 - k)]'(by
            rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega) := by
        simp only [u, DeBruijnVertex.val_mk]
        rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
        simp only [List.length_replicate]
      rw [← hsub_u]
      by_cases hj_sub : j < t - 2 + l₁
      · rw [List.getElem_append_left (by rw [hsub_len]; exact hj_sub), getElem_wordSlice]
        simp [val_deBruijnShiftAt, listShiftAt_zero, Nat.add_comm]
      · have hj_eq : j = t - 2 + l₁ := by omega
        subst hj_eq
        rw [List.getElem_append_right (by rw [hsub_len])]
        simp [show t - 2 + l₁ + (t - l₁) = 2 * t - 2 by omega]
    rw [hget (i + l₁) (by omega), hget i (by omega)]
    have hper_i := (List.hasWordPeriod_iff.mp hper₁) (i + (t - l₁) - (2 * t - 2 - k))
      (by rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega)
    have hadd_eq : i + (t - l₁) - (2 * t - 2 - k) + l₁ = i + l₁ + (t - l₁) - (2 * t - 2 - k) := by
      omega
    simpa [hadd_eq] using hper_i
  let R (l' : ℕ) : Prop :=
    1 ≤ l' ∧ l' ≤ l₁ ∧
      ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l') (2 * t - 3)) ++
        [u.val[2 * t - 2]'(by rw [u.length_val]; omega) + 0]).HasWordPeriod l'
  have hexR : ∃ l', R l' := ⟨l₁, hl₁_pos, le_rfl, hu_ext_per⟩
  let l₀ := Nat.find hexR
  obtain ⟨hl₀_pos, hl₀_l, hl₀_per⟩ := Nat.find_spec hexR
  have hl₀_mem : l₀ ∈ Finset.Icc 1 (t - 2) := Finset.mem_Icc.mpr ⟨hl₀_pos, hl₀_l.trans hl₁_le⟩
  have hsub₀_len : (wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₀) (2 * t - 3)).length =
      t - 2 + l₀ := by
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt u _ _).length_val]; omega)]; omega
  have hext₀_len : ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₀) (2 * t - 3)) ++
      [u.val[2 * t - 2]'(by rw [u.length_val]; omega) + 0]).length = t - 1 + l₀ := by
    rw [List.length_append, List.length_singleton, hsub₀_len]; omega
  have hl₀_min : ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₀) (2 * t - 3)) ++
      [u.val[2 * t - 2]'(by rw [u.length_val]; omega) + 0]).IsMinimalPeriodic l₀ := by
    refine ⟨⟨hl₀_pos, by rw [hext₀_len]; omega, hl₀_per⟩, fun k' hk'0 hk'l₀ hk'_per ↦ ?_⟩
    have hdrop_ext :
        ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - k') (2 * t - 3)) ++
          [u.val[2 * t - 2]'(by rw [u.length_val]; omega) + 0]) =
        ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₀) (2 * t - 3)) ++
          [u.val[2 * t - 2]'(by rw [u.length_val]; omega) + 0]).drop (l₀ - k') := by
      have hlen_k' : (wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - k') (2 * t - 3)).length =
          t - 2 + k' := by
        rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt u _ _).length_val]; omega)]; omega
      refine List.ext_getElem (by
        rw [List.length_append, List.length_singleton, hlen_k', List.length_drop, hext₀_len]
        omega) fun i hi1 hi2 ↦ ?_
      rw [List.length_append, List.length_singleton, hlen_k'] at hi1
      rw [List.getElem_drop]
      by_cases hi_sub : i < t - 2 + k'
      · rw [List.getElem_append_left (by rw [hlen_k']; exact hi_sub),
          List.getElem_append_left (by rw [hsub₀_len]; omega),
          getElem_wordSlice, getElem_wordSlice]
        congr 1; omega
      · have hi_eq : i = t - 2 + k' := by omega
        subst hi_eq
        rw [List.getElem_append_right (by rw [hlen_k']),
          List.getElem_append_right (by rw [hsub₀_len]; omega)]
        simp
    have hk'_per' : ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - k') (2 * t - 3)) ++
        [u.val[2 * t - 2]'(by rw [u.length_val]; omega) + 0]).HasWordPeriod k' := by
      rw [hdrop_ext]; exact hk'_per.drop (l₀ - k')
    exact Nat.find_min hexR hk'l₀ ⟨hk'0, hk'l₀.le.trans hl₀_l, hk'_per'⟩
  exact not_mem_mpt11B12_of_isMinimalPeriodic_ext ht hl₀_mem hl₀_min

private lemma mem_mpt11B12_of_other_period_t_sub_one {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {t k : ℕ} (ht : 3 ≤ t)
    (hk_ge : 2 * t - 3 ≤ k) (hk_lt : k < 2 * t - 1) {c : α}
    {x y : DeBruijnVertex α (2 * t - 1)}
    (htake : x.val.take k = y.val.take k)
    (hk_ne : x.val[k]'(by rw [x.length_val]; exact hk_lt) ≠
      y.val[k]'(by rw [y.length_val]; exact hk_lt))
    (hper_x : (x.val.take (k + 1)).HasWordPeriod (t - 1)) :
    DeBruijnVertex.mk (List.replicate (2 * t - 2 - k) c ++ y.val.take (k + 1))
      (by simp [y.length_val]; omega) ∈ mpt11B12 α t := by
  let v : DeBruijnVertex α (2 * t - 1) :=
    DeBruijnVertex.mk (List.replicate (2 * t - 2 - k) c ++ y.val.take (k + 1))
      (by simp [y.length_val]; omega)
  have hxy_pref (i : ℕ) (hi : i < k) :
      x.val[i]'(by rw [x.length_val]; omega) = y.val[i]'(by rw [y.length_val]; omega) :=
    getElem_eq_of_take_eq htake hi (by rw [x.length_val]; omega) (by rw [y.length_val]; omega)
  have hv_at (j : ℕ) (hj_ge : 2 * t - 2 - k ≤ j) (hj_lt : j < 2 * t - 1) :
      v.val[j]'(by rw [v.length_val]; exact hj_lt) =
        y.val[j - (2 * t - 2 - k)]'(by rw [y.length_val]; omega) := by
    simp only [v, DeBruijnVertex.val_mk]
    rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
    simp [List.length_replicate]
  have hx_k_eq : x.val[k]'(by rw [x.length_val]; exact hk_lt) =
      x.val[k - (t - 1)]'(by rw [x.length_val]; omega) := by
    have h := (List.hasWordPeriod_iff.mp hper_x) (k - (t - 1))
      (by rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega)
    have hadd : k - (t - 1) + (t - 1) = k := Nat.sub_add_cancel (by omega)
    simp only [List.getElem_take, hadd] at h
    exact h
  have hv_t : v.val[t - 1]'(by rw [v.length_val]; omega) =
      x.val[k]'(by rw [x.length_val]; exact hk_lt) := by
    rw [hv_at (t - 1) (by omega) (by omega), hx_k_eq]
    have hidx : t - 1 - (2 * t - 2 - k) = k - (t - 1) := by omega
    simp_rw [hidx]
    exact (hxy_pref (k - (t - 1)) (by omega)).symm
  have hv_last : v.val[2 * t - 2]'(by rw [v.length_val]; omega) =
      y.val[k]'(by rw [y.length_val]; exact hk_lt) := by
    rw [hv_at (2 * t - 2) (by omega) (by omega)]
    have hidx : 2 * t - 2 - (2 * t - 2 - k) = k := by omega
    simp_rw [hidx]
  have hv_ne : v.val[t - 1]'(by rw [v.length_val]; omega) ≠
      v.val[2 * t - 2]'(by rw [v.length_val]; omega) := by
    rw [hv_t, hv_last]; exact hk_ne
  by_contra hv_not
  rw [mem_mpt11B12_iff ht] at hv_not
  push Not at hv_not
  have hex : ∃ m : α, ∃ l₁ ∈ Finset.Icc 1 (t - 2),
      (wordSlice (deBruijnShiftAt v (t - 1) m).val (t - l₁) (2 * t - 3)).IsMinimalPeriodic l₁ := by
    by_contra hno
    push Not at hno
    obtain ⟨m', l', hl', hsub'⟩ := hv_not.2 hv_ne
    exact hno m' l' hl' hsub'
  obtain ⟨m, l₁, hl₁, hsub_min⟩ := hex
  have hext_min : ((wordSlice (deBruijnShiftAt v (t - 1) m).val (t - l₁) (2 * t - 3)) ++
      [v.val[2 * t - 2]'(by rw [v.length_val]; omega) + m]).IsMinimalPeriodic l₁ :=
    hv_not.1 m l₁ hl₁ hsub_min
  rw [Finset.mem_Icc] at hl₁
  let Z := wordSlice (deBruijnShiftAt v (t - 1) m).val (t - l₁) (2 * t - 3)
  let ext := Z ++ [v.val[2 * t - 2]'(by rw [v.length_val]; omega) + m]
  have hZ_len : Z.length = t - 2 + l₁ := by
    dsimp only [Z]
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt v _ _).length_val]; omega)]; omega
  have hext_len : ext.length = t - 1 + l₁ := by
    simp only [ext, List.length_append, List.length_singleton, hZ_len]; omega
  have hZ_per_l1 : Z.HasWordPeriod l₁ :=
    hext_min.hasWordPeriod.of_prefix (List.prefix_append Z _)
  have hZ_per_t1 : Z.HasWordPeriod (t - 1) := by
    rw [List.hasWordPeriod_iff]
    intro j hj
    rw [hZ_len] at hj
    have hj_lt : j < l₁ - 1 := by omega
    have hj_Z1 : j < Z.length := by omega
    have hj_Z2 : j + (t - 1) < Z.length := by omega
    have hget1 : Z[j]'hj_Z1 =
        x.val[t - l₁ + j - (2 * t - 2 - k)]'(by rw [x.length_val]; omega) := by
      dsimp only [Z]
      rw [getElem_wordSlice]
      simp only [val_deBruijnShiftAt]
      rw [getElem_listShiftAt_ne (by rw [v.length_val]; omega) (by omega)]
      rw [hv_at (t - l₁ + j) (by omega) (by omega)]
      exact (hxy_pref _ (by omega)).symm
    have hget2 : Z[j + (t - 1)]'hj_Z2 =
        x.val[t - l₁ + (j + (t - 1)) - (2 * t - 2 - k)]'(by rw [x.length_val]; omega) := by
      dsimp only [Z]
      rw [getElem_wordSlice]
      simp only [val_deBruijnShiftAt]
      rw [getElem_listShiftAt_ne (by rw [v.length_val]; omega) (by omega)]
      rw [hv_at (t - l₁ + (j + (t - 1))) (by omega) (by omega)]
      exact (hxy_pref _ (by omega)).symm
    rw [hget1, hget2]
    have hper_i := (List.hasWordPeriod_iff.mp hper_x) (t - l₁ + j - (2 * t - 2 - k))
      (by rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega)
    have hadd_eq : t - l₁ + j - (2 * t - 2 - k) + (t - 1) =
        t - l₁ + (j + (t - 1)) - (2 * t - 2 - k) := by omega
    simpa [List.getElem_take, hadd_eq] using hper_i
  let g := Nat.gcd (t - 1) l₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (t - 1) hl₁.1
  have hZ_per_g : Z.HasWordPeriod g := by
    refine hZ_per_t1.gcd (by omega) hl₁.1 hZ_per_l1 ?_
    have : 1 ≤ g := hg_pos
    rw [hZ_len]; omega
  have hmod_eq : (t - 2) % g = (l₁ - 1) % g := by
    have hd1 : Nat.ModEq g (t - 1) 0 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left (t - 1) l₁)
    have hd2 : Nat.ModEq g l₁ 0 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right (t - 1) l₁)
    have hadd : (t - 2) + l₁ = (l₁ - 1) + (t - 1) := by omega
    have hm1 : (t - 2) % g = ((t - 2) + l₁) % g := (Nat.ModEq.add_left (t - 2) hd2).symm
    have hm2 : ((l₁ - 1) + (t - 1)) % g = (l₁ - 1) % g := Nat.ModEq.add_left (l₁ - 1) hd1
    have hmid : ((t - 2) + l₁) % g = ((l₁ - 1) + (t - 1)) % g := by rw [hadd]
    exact hm1.trans (hmid.trans hm2)
  have hZ_t2_eq_l1 : Z[t - 2]'(by rw [hZ_len]; omega) = Z[l₁ - 1]'(by rw [hZ_len]; omega) := by
    have h1 := hZ_per_g.getElem_eq_getElem_mod hg_pos (t - 2) (by rw [hZ_len]; omega)
    have h2 := hZ_per_g.getElem_eq_getElem_mod hg_pos (l₁ - 1) (by rw [hZ_len]; omega)
    exact h1.trans ((by congr 1 : Z[(t - 2) % g]'(lt_of_le_of_lt (Nat.mod_le _ _)
      (by rw [hZ_len]; omega)) = Z[(l₁ - 1) % g]'(lt_of_le_of_lt (Nat.mod_le _ _)
      (by rw [hZ_len]; omega))).trans h2.symm)
  have hZ_l1 : Z[l₁ - 1]'(by rw [hZ_len]; omega) =
      v.val[t - 1]'(by rw [v.length_val]; omega) + m := by
    dsimp only [Z]
    rw [getElem_wordSlice]
    simp only [show t - l₁ + (l₁ - 1) = t - 1 by omega, val_deBruijnShiftAt]
    exact getElem_listShiftAt_self (by rw [v.length_val]; omega) m
  have hext_last : ext[t - 2 + l₁]'(by rw [hext_len]; omega) =
      ext[t - 2]'(by rw [hext_len]; omega) :=
    (List.hasWordPeriod_iff.mp hext_min.hasWordPeriod) (t - 2) (by rw [hext_len]; omega)
  have hext_lhs : ext[t - 2 + l₁]'(by rw [hext_len]; omega) =
      v.val[2 * t - 2]'(by rw [v.length_val]; omega) + m := by
    have hlen_lt : t - 2 + l₁ <
        (Z ++ [v.val[2 * t - 2]'(by rw [v.length_val]; omega) + m]).length := by
      simp only [List.length_append, List.length_singleton, hZ_len]; omega
    change (Z ++ [v.val[2 * t - 2]'(by rw [v.length_val]; omega) + m])[t - 2 + l₁]'hlen_lt = _
    rw [List.getElem_append_right (by rw [hZ_len])]
    simp [hZ_len]
  have hext_rhs : ext[t - 2]'(by rw [hext_len]; omega) = Z[t - 2]'(by rw [hZ_len]; omega) := by
    have hlen_lt : t - 2 <
        (Z ++ [v.val[2 * t - 2]'(by rw [v.length_val]; omega) + m]).length := by
      simp only [List.length_append, List.length_singleton, hZ_len]; omega
    change (Z ++ [v.val[2 * t - 2]'(by rw [v.length_val]; omega) + m])[t - 2]'hlen_lt = _
    exact List.getElem_append_left (by rw [hZ_len]; omega)
  have hsum_eq : v.val[2 * t - 2]'(by rw [v.length_val]; omega) + m =
      v.val[t - 1]'(by rw [v.length_val]; omega) + m :=
    hext_lhs.symm.trans (hext_last.trans (hext_rhs.trans (hZ_t2_eq_l1.trans hZ_l1)))
  exact hv_ne (add_right_cancel hsum_eq.symm)

private lemma mpt11_sep_zero {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    {t : ℕ} (ht : 3 ≤ t) (hd : 2 ≤ Fintype.card α) {x y : DeBruijnVertex α (2 * t - 1)}
    (hx0_ne_y0 : x.val[0]'(by rw [x.length_val]; omega) ≠
      y.val[0]'(by rw [y.length_val]; omega))
    (hiff : ∀ u ∈ mpt11Code α t,
      u ∈ (deBruijnDigraph α (2 * t - 1)).inBall t x ↔
        u ∈ (deBruijnDigraph α (2 * t - 1)).inBall t y) : False := by
  let n := 2 * t - 1
  have ht_le_n : t ≤ n := by omega
  let a := x.val[0]'(by rw [x.length_val]; omega)
  let b := y.val[0]'(by rw [y.length_val]; omega)
  let x' : DeBruijnVertex α n :=
    DeBruijnVertex.mk (List.replicate t a ++ x.val.take (n - t)) (by simp [x.length_val]; omega)
  let x'' : DeBruijnVertex α n := deBruijnShiftAt x' (t - 1) (b - a)
  let y' : DeBruijnVertex α n :=
    DeBruijnVertex.mk (List.replicate t b ++ y.val.take (n - t)) (by simp [y.length_val]; omega)
  let y'' : DeBruijnVertex α n := deBruijnShiftAt y' (t - 1) (a - b)
  have hx'_ball : x' ∈ (deBruijnDigraph α n).inBall t x :=
    mem_inBall_of_drop_eq le_rfl ht_le_n (by simp [x', List.drop_left' List.length_replicate])
  have hy'_ball : y' ∈ (deBruijnDigraph α n).inBall t y :=
    mem_inBall_of_drop_eq le_rfl ht_le_n (by simp [y', List.drop_left' List.length_replicate])
  have hx''_ball : x'' ∈ (deBruijnDigraph α n).inBall t x :=
    mem_inBall_of_drop_eq le_rfl ht_le_n (drop_shiftAt_replicate (by omega) ht_le_n x a (b - a))
  have hy''_ball : y'' ∈ (deBruijnDigraph α n).inBall t y :=
    mem_inBall_of_drop_eq le_rfl ht_le_n (drop_shiftAt_replicate (by omega) ht_le_n y b (a - b))
  have hnot_ball (z w : DeBruijnVertex α n)
      (hzw : z.val[0]'(by rw [z.length_val]; omega) ≠ w.val[0]'(by rw [w.length_val]; omega)) :
      DeBruijnVertex.mk (List.replicate t (z.val[0]'(by rw [z.length_val]; omega)) ++
        z.val.take (n - t)) (by simp [z.length_val]; omega) ∉ (deBruijnDigraph α n).inBall t w := by
    rw [mem_inBall_deBruijn_iff ht_le_n]
    rintro ⟨s, hst, hs_eq⟩
    have h0 := getElem_drop_eq_take_at hs_eq (i := 0) (by omega)
    let z' : DeBruijnVertex α n := DeBruijnVertex.mk
      (List.replicate t (z.val[0]'(by rw [z.length_val]; omega)) ++ z.val.take (n - t))
      (by simp [z.length_val]; omega)
    have hzs : z'.val[s + 0]'(by rw [z'.length_val]; omega) =
        z.val[0]'(by rw [z.length_val]; omega) := by
      simp only [z', DeBruijnVertex.val_mk, add_zero]
      by_cases hst_lt : s < t
      · rw [List.getElem_append_left (by rw [List.length_replicate]; exact hst_lt),
          List.getElem_replicate]
      · have hs_eq_t : s = t := by omega
        subst hs_eq_t
        rw [List.getElem_append_right (by rw [List.length_replicate])]
        simp only [List.length_replicate, Nat.sub_self, List.getElem_take]
    exact hzw (hzs.symm.trans h0)
  have hx'_not_S : x' ∉ mpt11Code α t :=
    fun hS ↦ hnot_ball x y hx0_ne_y0 ((hiff x' hS).mp hx'_ball)
  have hy'_not_S : y' ∉ mpt11Code α t :=
    fun hS ↦ hnot_ball y x hx0_ne_y0.symm ((hiff y' hS).mpr hy'_ball)
  have hx'_not_B12 : x' ∉ mpt11B12 α t :=
    fun h ↦ hx'_not_S ((mem_mpt11Code_iff_or ht hd x').mpr (Or.inl h))
  have hy'_not_B12 : y' ∉ mpt11B12 α t :=
    fun h ↦ hy'_not_S ((mem_mpt11Code_iff_or ht hd y').mpr (Or.inl h))
  have hx'_not_B3 : ¬ ((deBruijnPrefix x').val.take (t - 2) = (deBruijnPrefix x').val.drop t) :=
    fun h ↦ hx'_not_S ((mem_mpt11Code_iff_or ht hd x').mpr (Or.inr h))
  have hx''_B12 : x'' ∈ mpt11B12 α t :=
    (exists_mem_mpt11B12_of_shiftAt_ne ht x' (sub_ne_zero.mpr hx0_ne_y0.symm)).resolve_left
      hx'_not_B12
  have hy''_B12 : y'' ∈ mpt11B12 α t :=
    (exists_mem_mpt11B12_of_shiftAt_ne ht y' (sub_ne_zero.mpr hx0_ne_y0)).resolve_left hy'_not_B12
  have hx''_S : x'' ∈ mpt11Code α t := (mem_mpt11Code_iff_or ht hd x'').mpr (Or.inl hx''_B12)
  have hy''_S : y'' ∈ mpt11Code α t := (mem_mpt11Code_iff_or ht hd y'').mpr (Or.inl hy''_B12)
  rcases eq_or_lt_of_le ht with rfl | ht4
  · apply hx'_not_B3
    refine List.ext_getElem (by
      simp only [val_deBruijnPrefix, List.length_take, List.length_drop, x'.length_val]
      omega)
      fun i hi1 hi2 ↦ ?_
    rw [val_deBruijnPrefix, List.length_take, List.length_take, x'.length_val] at hi1
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [val_deBruijnPrefix, List.getElem_take, List.getElem_drop, x',
      DeBruijnVertex.val_mk]
    rw [List.getElem_append_left (by simp), List.getElem_replicate,
      List.getElem_append_right (by simp)]
    simp [a]
  · have hx''_not_B3 :
        ¬ ((deBruijnPrefix x'').val.take (t - 2) = (deBruijnPrefix x'').val.drop t) := by
      intro heq
      apply hx'_not_B3
      have htk : (deBruijnPrefix x').val.take (t - 2) = (deBruijnPrefix x'').val.take (t - 2) := by
        refine List.ext_getElem (by
          simp [val_deBruijnPrefix, List.length_take, x'.length_val, x''.length_val])
          fun i hi1 hi2 ↦ ?_
        rw [val_deBruijnPrefix, List.length_take, List.length_take, x'.length_val] at hi1
        simp only [val_deBruijnPrefix, List.getElem_take, x'', val_deBruijnShiftAt]
        exact (getElem_listShiftAt_ne (by rw [x'.length_val]; omega) (by omega) _).symm
      have hdrp : (deBruijnPrefix x').val.drop t = (deBruijnPrefix x'').val.drop t := by
        refine List.ext_getElem (by
          simp [val_deBruijnPrefix, List.length_drop, List.length_take, x'.length_val,
            x''.length_val])
          fun i hi1 hi2 ↦ ?_
        rw [val_deBruijnPrefix, List.length_drop, List.length_take, x'.length_val] at hi1
        simp only [val_deBruijnPrefix, List.getElem_drop, List.getElem_take, x'',
          val_deBruijnShiftAt]
        exact (getElem_listShiftAt_ne (by rw [x'.length_val]; omega) (by omega) _).symm
      exact htk.trans (heq.trans hdrp.symm)
    have hstep_eq (z w : DeBruijnVertex α n)
        (hzw : z.val[0]'(by rw [z.length_val]; omega) ≠ w.val[0]'(by rw [w.length_val]; omega))
        (hw_ball : (deBruijnShiftAt (DeBruijnVertex.mk
          (List.replicate t (z.val[0]'(by rw [z.length_val]; omega)) ++
          z.val.take (n - t)) (by simp [z.length_val]; omega)) (t - 1)
          (w.val[0]'(by rw [w.length_val]; omega) - z.val[0]'(by rw [z.length_val]; omega))) ∈
          (deBruijnDigraph α n).inBall t w) :
        z.val.take (n - t) = (w.val.drop 1).take (n - t) := by
      rw [mem_inBall_deBruijn_iff ht_le_n] at hw_ball
      obtain ⟨s, hst, hs_eq⟩ := hw_ball
      let z' : DeBruijnVertex α n := DeBruijnVertex.mk
        (List.replicate t (z.val[0]'(by rw [z.length_val]; omega)) ++ z.val.take (n - t))
        (by simp [z.length_val]; omega)
      let z'' : DeBruijnVertex α n := deBruijnShiftAt z' (t - 1)
        (w.val[0]'(by rw [w.length_val]; omega) - z.val[0]'(by rw [z.length_val]; omega))
      have hs_eq_t1 : s = t - 1 := by
        by_contra hs_ne
        have h0 := getElem_drop_eq_take_at hs_eq (i := 0) (by omega)
        have hzs : z''.val[s + 0]'(by rw [z''.length_val]; omega) =
            z.val[0]'(by rw [z.length_val]; omega) := by
          simp only [z'', add_zero, val_deBruijnShiftAt]
          rw [getElem_listShiftAt_ne (by rw [z'.length_val]; omega) (by omega : s ≠ t - 1)]
          simp only [z', DeBruijnVertex.val_mk]
          by_cases hst_lt : s < t
          · rw [List.getElem_append_left (by rw [List.length_replicate]; exact hst_lt),
              List.getElem_replicate]
          · have hs_eq_t : s = t := by omega
            subst hs_eq_t
            rw [List.getElem_append_right (by rw [List.length_replicate])]
            simp only [List.length_replicate, Nat.sub_self, List.getElem_take]
        exact hzw (hzs.symm.trans h0)
      subst hs_eq_t1
      refine List.ext_getElem (by simp [z.length_val, w.length_val]; omega) fun i hi1 hi2 ↦ ?_
      rw [List.length_take, z.length_val, min_eq_left (by omega)] at hi1
      rw [List.getElem_take, List.getElem_take, List.getElem_drop]
      have hget := getElem_drop_eq_take_at hs_eq (i := i + 1) (by omega)
      have hidx : (t - 1) + (i + 1) = t + i := by omega
      have hget' : z''.val[t + i]'(by rw [z''.length_val]; omega) =
          w.val[i + 1]'(by rw [w.length_val]; omega) := by
        simpa only [hidx] using hget
      simp only [z'', val_deBruijnShiftAt] at hget'
      rw [getElem_listShiftAt_ne (by rw [z'.length_val]; omega) (by omega : t + i ≠ t - 1)]
        at hget'
      have hz'_get : z'.val[t + i]'(by rw [z'.length_val]; omega) =
          z.val[i]'(by rw [z.length_val]; omega) := by
        simp only [z', DeBruijnVertex.val_mk]
        rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
        simp only [List.length_replicate, Nat.add_sub_cancel_left, List.getElem_take]
      simpa only [Nat.add_comm 1 i] using hz'_get.symm.trans hget'
    have hxy_shift := hstep_eq x y hx0_ne_y0 ((hiff x'' hx''_S).mp hx''_ball)
    have hyx_shift := hstep_eq y x hx0_ne_y0.symm ((hiff y'' hy''_S).mpr hy''_ball)
    have halt_xy (i : ℕ) (hi : i < n - t) :
        (Even i → x.val[i]'(by rw [x.length_val]; omega) = a ∧
          y.val[i]'(by rw [y.length_val]; omega) = b) ∧
        (Odd i → x.val[i]'(by rw [x.length_val]; omega) = b ∧
          y.val[i]'(by rw [y.length_val]; omega) = a) := by
      induction i with
      | zero => exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hodd ↦ by rcases hodd with ⟨m, hm⟩; omega⟩
      | succ i ih =>
        obtain ⟨ih_ev, ih_od⟩ := ih (by omega)
        have hxy_i : x.val[i]'(by rw [x.length_val]; omega) =
            y.val[i + 1]'(by rw [y.length_val]; omega) := by
          have h := getElem_eq_of_take_eq hxy_shift (i := i) (by omega)
            (by rw [x.length_val]; omega) (by rw [List.length_drop, y.length_val]; omega)
          simpa [List.getElem_drop, Nat.add_comm 1 i] using h
        have hyx_i : y.val[i]'(by rw [y.length_val]; omega) =
            x.val[i + 1]'(by rw [x.length_val]; omega) := by
          have h := getElem_eq_of_take_eq hyx_shift (i := i) (by omega)
            (by rw [y.length_val]; omega) (by rw [List.length_drop, x.length_val]; omega)
          simpa [List.getElem_drop, Nat.add_comm 1 i] using h
        refine ⟨fun hev ↦ ?_, fun hod ↦ ?_⟩
        · have hi_od : Odd i := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
          exact ⟨hyx_i.symm.trans (ih_od hi_od).2, hxy_i.symm.trans (ih_od hi_od).1⟩
        · have hi_ev : Even i := by rcases hod with ⟨m, hm⟩; exact ⟨m, by omega⟩
          exact ⟨hyx_i.symm.trans (ih_ev hi_ev).2, hxy_i.symm.trans (ih_ev hi_ev).1⟩
    have hsub_len : (wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (2 * t - 3)).length =
        n - t + 1 := by
      rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x'' _ _).length_val]; omega)]; omega
    have hext_len : ((wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (2 * t - 3)) ++
        [x''.val[2 * t - 2]'(by rw [x''.length_val]; omega) + 0]).length = n - t + 2 := by
      rw [List.length_append, List.length_singleton, hsub_len]
    have hx''_get (j : ℕ) (hj : j < n - t + 2) :
        ((wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (2 * t - 3)) ++
          [x''.val[2 * t - 2]'(by rw [x''.length_val]; omega) + 0])[j]'(by omega) =
          if Even j then a else b := by
      have hval_j :
          ((wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (2 * t - 3)) ++
            [x''.val[2 * t - 2]'(by rw [x''.length_val]; omega) + 0])[j]'(by omega) =
            x''.val[t - 2 + j]'(by rw [x''.length_val]; omega) := by
        by_cases hj_sub : j < n - t + 1
        · rw [List.getElem_append_left (by omega), getElem_wordSlice]
          simp [val_deBruijnShiftAt, listShiftAt_zero]
        · have hj_eq : j = n - t + 1 := by omega
          subst hj_eq
          rw [List.getElem_append_right (by omega)]
          simp [show t - 2 + (n - t + 1) = 2 * t - 2 by omega]
      rw [hval_j]
      rcases j with _ | _ | j
      · simp only [Even.zero, ↓reduceIte]
        have hidx0 : t - 2 + 0 = t - 2 := by omega
        have hget0 : x''.val[t - 2 + 0]'(by rw [x''.length_val]; omega) =
            x'.val[t - 2]'(by rw [x'.length_val]; omega) := by
          simp only [x'', hidx0, val_deBruijnShiftAt]
          rw [getElem_listShiftAt_ne (by rw [x'.length_val]; omega) (by omega : t - 2 ≠ t - 1)]
        rw [hget0]
        simp only [x', DeBruijnVertex.val_mk]
        rw [List.getElem_append_left (by rw [List.length_replicate]; omega), List.getElem_replicate]
      · have hod1 : ¬ Even 1 := by decide
        simp only [hod1, ↓reduceIte]
        have hidx1 : t - 2 + (0 + 1) = t - 1 := by omega
        have hget1 : x''.val[t - 2 + (0 + 1)]'(by rw [x''.length_val]; omega) =
            x'.val[t - 1]'(by rw [x'.length_val]; omega) + (b - a) := by
          simp only [x'', hidx1, val_deBruijnShiftAt]
          rw [getElem_listShiftAt_self (by rw [x'.length_val]; omega)]
        rw [hget1]
        have hx'_t1 : x'.val[t - 1]'(by rw [x'.length_val]; omega) = a := by
          simp only [x', DeBruijnVertex.val_mk]
          rw [List.getElem_append_left (by rw [List.length_replicate]; omega),
            List.getElem_replicate]
        rw [hx'_t1, add_sub_cancel]
      · have hidx2 : t - 2 + (j + 1 + 1) = t + j := by omega
        have hget2 : x''.val[t - 2 + (j + 1 + 1)]'(by rw [x''.length_val]; omega) =
            x'.val[t + j]'(by rw [x'.length_val]; omega) := by
          simp only [x'', hidx2, val_deBruijnShiftAt]
          rw [getElem_listShiftAt_ne (by rw [x'.length_val]; omega) (by omega : t + j ≠ t - 1)]
        rw [hget2]
        have hx'_tj : x'.val[t + j]'(by rw [x'.length_val]; omega) =
            x.val[j]'(by rw [x.length_val]; omega) := by
          simp only [x', DeBruijnVertex.val_mk]
          rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
          simp only [List.length_replicate, Nat.add_sub_cancel_left, List.getElem_take]
        rw [hx'_tj]
        have hev_iff : Even (j + 1 + 1) ↔ Even j := by simp [Nat.even_add]
        simp only [hev_iff]
        rcases Nat.even_or_odd j with hev | hod
        · simp [hev, ((halt_xy j (by omega)).1 hev).1]
        · simp [Nat.not_even_iff_odd.mpr hod, ((halt_xy j (by omega)).2 hod).1]
    have hx''_min : ((wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (2 * t - 3)) ++
        [x''.val[2 * t - 2]'(by rw [x''.length_val]; omega) + 0]).IsMinimalPeriodic 2 := by
      refine ⟨⟨by decide, by omega, ?_⟩, fun k' hk'0 hk'2 hk'_per ↦ ?_⟩
      · rw [List.hasWordPeriod_iff]
        intro i hi
        rw [hx''_get (i + 2) (by rw [hext_len] at hi; exact hi), hx''_get i (by omega)]
        simp [Nat.even_add]
      · obtain rfl : k' = 1 := by omega
        have h01 := (List.hasWordPeriod_iff.mp hk'_per) 0 (by omega)
        rw [hx''_get 1 (by omega), hx''_get 0 (by omega)] at h01
        simp only [Even.zero, ↓reduceIte, show ¬ Even 1 by decide] at h01
        exact hx0_ne_y0 h01.symm
    exact not_mem_mpt11B12_of_isMinimalPeriodic_ext ht
      (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) hx''_min hx''_B12

/-- **Theorem 3.9 (`\label{MPT11}`, `t`-identifying code)**: for `3 ≤ t` and an additive
commutative group alphabet `α` with `2 ≤ Fintype.card α`, `mpt11Code α t` is a `t`-identifying
code of `deBruijnDigraph α (2 * t - 1)`. -/
theorem isIdentifyingCode_mpt11Code {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : 3 ≤ t) (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α (2 * t - 1)).IsIdentifyingCode t
      (mpt11Code α t : Set (DeBruijnVertex α (2 * t - 1))) := by
  classical
  let n := 2 * t - 1
  let S := mpt11Code α t
  have ht_le_n : t ≤ n := by omega
  have hex_ne (a : α) : ∃ b : α, b ≠ a := by
    have hc : 0 < (Finset.univ.erase a).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hc
    exact ⟨b, (Finset.mem_erase.mp hb).1⟩
  refine ⟨fun v ↦ ?_, fun x y heq ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hex_ne (0 : α)
    let u₀ : DeBruijnVertex α n :=
      DeBruijnVertex.mk (List.replicate t (0 : α) ++ v.val.take (n - t))
        (by simp [v.length_val]; omega)
    let u₁ : DeBruijnVertex α n := deBruijnShiftAt u₀ (t - 1) c
    have hu₀_ball : u₀ ∈ (deBruijnDigraph α n).inBall t v :=
      mem_inBall_of_drop_eq le_rfl ht_le_n (by simp [u₀, List.drop_left' List.length_replicate])
    have hu₁_ball : u₁ ∈ (deBruijnDigraph α n).inBall t v :=
      mem_inBall_of_drop_eq le_rfl ht_le_n (drop_shiftAt_replicate (by omega) ht_le_n v 0 c)
    rcases exists_mem_mpt11B12_of_shiftAt_ne ht u₀ hc with h0 | h1
    · exact ⟨u₀, hu₀_ball, Finset.mem_coe.mpr ((mem_mpt11Code_iff_or ht hd u₀).mpr (Or.inl h0))⟩
    · exact ⟨u₁, hu₁_ball, Finset.mem_coe.mpr ((mem_mpt11Code_iff_or ht hd u₁).mpr (Or.inl h1))⟩
  · by_contra hxy
    have hiff (u : DeBruijnVertex α n) (huS : u ∈ S) :
        u ∈ (deBruijnDigraph α n).inBall t x ↔ u ∈ (deBruijnDigraph α n).inBall t y := by
      have h := Set.ext_iff.mp heq u
      simp only [Digraph.identifyingSet_def, Set.mem_inter_iff, Finset.mem_coe] at h
      exact ⟨fun hx ↦ (h.mp ⟨hx, huS⟩).1, fun hy ↦ (h.mpr ⟨hy, huS⟩).1⟩
    let P (i : ℕ) : Prop :=
      ∃ hi : i < n, x.val[i]'(by rw [x.length_val]; exact hi) ≠
        y.val[i]'(by rw [y.length_val]; exact hi)
    have hexP : ∃ i, P i := by
      by_contra hnone; push Not at hnone
      apply hxy; ext1
      refine List.ext_getElem (x.length_val.trans y.length_val.symm) fun i hi _ ↦ ?_
      rw [x.length_val] at hi
      by_contra hne
      exact hnone i ⟨hi, hne⟩
    let k := Nat.find hexP
    obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hexP
    have htake_k : x.val.take k = y.val.take k := by
      refine List.ext_getElem (by simp [x.length_val, y.length_val]) fun i hi _ ↦ ?_
      rw [List.length_take, x.length_val, min_eq_left hk_lt.le] at hi
      simp only [List.getElem_take]
      by_contra hne
      exact Nat.find_min hexP hi ⟨hi.trans hk_lt, hne⟩
    rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos
    · have hx0_ne_y0 : x.val[0]'(by rw [x.length_val]; omega) ≠
          y.val[0]'(by rw [y.length_val]; omega) := by
        have hk_zero : k = 0 := hk0.symm
        convert hk_ne using 2
      exact mpt11_sep_zero ht hd hx0_ne_y0 hiff
    · by_cases hk_nmt : k < n - t
      · obtain ⟨u, v, s, huv, hs_pos, hs_k, hus_ne, hconst⟩ :=
          exists_const_prefix_diff hk_pos hk_lt htake_k hk_ne
        have huff : ∀ z ∈ S, z ∈ (deBruijnDigraph α n).inBall t u ↔
            z ∈ (deBruijnDigraph α n).inBall t v := fun z hzS ↦ by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hiff z hzS
          · exact (hiff z hzS).symm
        let a := v.val[0]'(by rw [v.length_val]; omega)
        let b := u.val[s]'(by rw [u.length_val]; omega)
        let v' : DeBruijnVertex α n :=
          DeBruijnVertex.mk (List.replicate t b ++ v.val.take (n - t))
            (by simp [v.length_val]; omega)
        let v'' : DeBruijnVertex α n := deBruijnShiftAt v' (t - 1) (a - b)
        have hv'_ball : v' ∈ (deBruijnDigraph α n).inBall t v :=
          mem_inBall_of_drop_eq le_rfl ht_le_n (by simp [v', List.drop_left' List.length_replicate])
        have hv''_ball : v'' ∈ (deBruijnDigraph α n).inBall t v :=
          mem_inBall_of_drop_eq le_rfl ht_le_n
            (drop_shiftAt_replicate (by omega) ht_le_n v b (a - b))
        have hv'_S_or : v' ∈ S ∨ v'' ∈ S :=
          (exists_mem_mpt11B12_of_shiftAt_ne ht v' (sub_ne_zero.mpr hus_ne.symm)).imp
            (fun h ↦ (mem_mpt11Code_iff_or ht hd v').mpr (Or.inl h))
            (fun h ↦ (mem_mpt11Code_iff_or ht hd v'').mpr (Or.inl h))
        have huv0 : u.val[0]'(by rw [u.length_val]; omega) = a := by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact getElem_eq_of_take_eq htake_k hk_pos (by rw [u.length_val]; omega)
              (by rw [v.length_val]; omega)
          · exact getElem_eq_of_take_eq htake_k.symm hk_pos (by rw [u.length_val]; omega)
              (by rw [v.length_val]; omega)
        have hv_not_u (w : DeBruijnVertex α n) (hw_eq : w = v' ∨ w = v'') :
            w ∉ (deBruijnDigraph α n).inBall t u := by
          rw [mem_inBall_deBruijn_iff ht_le_n]
          rintro ⟨r, hrt, hr_eq⟩
          have hr_eq_t : r = t := by
            by_contra hr_lt
            have h1 := getElem_drop_eq_take_at hr_eq (i := s - 1) (by omega)
            have h2 := getElem_drop_eq_take_at hr_eq (i := s) (by omega)
            have hu_s1 : u.val[s - 1]'(by rw [u.length_val]; omega) = a :=
              ((hconst (s - 1) (by omega)).1).trans huv0
            have hw_at (j : ℕ) (hj : j < t - 1) :
                w.val[j]'(by rw [w.length_val]; omega) = b := by
              rcases hw_eq with rfl | rfl
              · simp only [v', DeBruijnVertex.val_mk]
                rw [List.getElem_append_left (by rw [List.length_replicate]; omega),
                  List.getElem_replicate]
              · simp only [v'', val_deBruijnShiftAt]
                rw [getElem_listShiftAt_ne (by rw [v'.length_val]; omega) (by omega)]
                simp only [v', DeBruijnVertex.val_mk]
                rw [List.getElem_append_left (by rw [List.length_replicate]; omega),
                  List.getElem_replicate]
            have hw_mid (j : ℕ) (hj1 : t ≤ j) (hj2 : j < t + s) :
                w.val[j]'(by rw [w.length_val]; omega) = a := by
              have hjv : w.val[j]'(by rw [w.length_val]; omega) =
                  v.val[j - t]'(by rw [v.length_val]; omega) := by
                rcases hw_eq with rfl | rfl
                · simp only [v', DeBruijnVertex.val_mk]
                  rw [List.getElem_append_right (by rw [List.length_replicate]; exact hj1)]
                  simp only [List.length_replicate, List.getElem_take]
                · simp only [v'', val_deBruijnShiftAt]
                  rw [getElem_listShiftAt_ne (by rw [v'.length_val]; omega) (by omega)]
                  simp only [v', DeBruijnVertex.val_mk]
                  rw [List.getElem_append_right (by rw [List.length_replicate]; exact hj1)]
                  simp only [List.length_replicate, List.getElem_take]
              exact hjv.trans ((hconst (j - t) (by omega)).2)
            by_cases hrs : r + s < t
            · have hidx1 : r + (s - 1) < t - 1 := by omega
              have heq1 : w.val[r + (s - 1)]'(by rw [w.length_val]; omega) = b :=
                hw_at (r + (s - 1)) hidx1
              exact hus_ne (heq1.symm.trans (h1.trans hu_s1))
            · have heq2 : w.val[r + s]'(by rw [w.length_val]; omega) = a :=
                hw_mid (r + s) (by omega) (by omega)
              exact hus_ne (h2.symm.trans heq2)
          rw [hr_eq_t] at hr_eq
          have hdrop_w : w.val.drop t = v.val.take (n - t) := by
            rcases hw_eq with rfl | rfl
            · simp [v']
            · exact drop_shiftAt_replicate (by omega) ht_le_n v b (a - b)
          have htake_uv : v.val.take (n - t) = u.val.take (n - t) := hdrop_w.symm.trans hr_eq
          have hk_eq := getElem_eq_of_take_eq htake_uv hk_nmt (by rw [v.length_val]; omega)
            (by rw [u.length_val]; omega)
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hk_ne hk_eq.symm
          · exact hk_ne hk_eq
        rcases hv'_S_or with hv'S | hv''S
        · exact hv_not_u v' (Or.inl rfl) ((huff v' hv'S).mpr hv'_ball)
        · exact hv_not_u v'' (Or.inr rfl) ((huff v'' hv''S).mpr hv''_ball)
      · have hk_ge : t - 1 ≤ k := by omega
        have hn_sub_k : 2 * t - 2 - k ≤ t := by omega
        have hn_k_eq : k + 1 = n - (2 * t - 2 - k) := by omega
        have hx0_eq_y0 : x.val[0]'(by rw [x.length_val]; omega) =
            y.val[0]'(by rw [y.length_val]; omega) :=
          getElem_eq_of_take_eq htake_k hk_pos (by rw [x.length_val]; omega)
            (by rw [y.length_val]; omega)
        obtain ⟨c, hc⟩ := hex_ne (x.val[0]'(by rw [x.length_val]; omega))
        have hc_y : c ≠ y.val[0]'(by rw [y.length_val]; omega) := hx0_eq_y0 ▸ hc
        let u : DeBruijnVertex α n :=
          DeBruijnVertex.mk (List.replicate (2 * t - 2 - k) c ++ x.val.take (k + 1))
            (by simp [x.length_val]; omega)
        let v : DeBruijnVertex α n :=
          DeBruijnVertex.mk (List.replicate (2 * t - 2 - k) c ++ y.val.take (k + 1))
            (by simp [y.length_val]; omega)
        have hu_ball : u ∈ (deBruijnDigraph α n).inBall t x :=
          mem_inBall_of_drop_eq hn_sub_k ht_le_n (by
            simp only [u, DeBruijnVertex.val_mk, List.drop_left' List.length_replicate, ← hn_k_eq])
        have hv_ball : v ∈ (deBruijnDigraph α n).inBall t y :=
          mem_inBall_of_drop_eq hn_sub_k ht_le_n (by
            simp only [v, DeBruijnVertex.val_mk, List.drop_left' List.length_replicate, ← hn_k_eq])
        have huv_pref : (deBruijnPrefix u) = (deBruijnPrefix v) := by
          ext1
          have hrep_len : (List.replicate (2 * t - 2 - k) c).length = 2 * t - 2 - k :=
            List.length_replicate
          have htake_u : u.val.take (n - 1) =
              List.replicate (2 * t - 2 - k) c ++ x.val.take k := by
            simp only [u, DeBruijnVertex.val_mk, List.take_append]
            rw [List.take_of_length_le (by rw [hrep_len]; omega), hrep_len, List.take_take,
              min_eq_left (by omega)]
            simp [show n - 1 - (2 * t - 2 - k) = k by omega]
          have htake_v : v.val.take (n - 1) =
              List.replicate (2 * t - 2 - k) c ++ y.val.take k := by
            simp only [v, DeBruijnVertex.val_mk, List.take_append]
            rw [List.take_of_length_le (by rw [hrep_len]; omega), hrep_len, List.take_take,
              min_eq_left (by omega)]
            simp [show n - 1 - (2 * t - 2 - k) = k by omega]
          simpa [val_deBruijnPrefix, htake_u, htake_v] using
            congrArg (List.replicate (2 * t - 2 - k) c ++ ·) htake_k
        have hu_ne_v : u ≠ v := by
          intro heq_uv
          have hlast_eq := congrArg (fun z : DeBruijnVertex α n ↦
            z.val[2 * t - 2]'(by rw [z.length_val]; omega)) heq_uv
          have hrep_len : (List.replicate (2 * t - 2 - k) c).length = 2 * t - 2 - k :=
            List.length_replicate
          have hu_last : u.val[2 * t - 2]'(by rw [u.length_val]; omega) =
              x.val[k]'(by rw [x.length_val]; exact hk_lt) := by
            simp only [u, DeBruijnVertex.val_mk]
            rw [List.getElem_append_right (by rw [hrep_len]; omega)]
            simp [hrep_len, show 2 * t - 2 - (2 * t - 2 - k) = k by omega]
          have hv_last : v.val[2 * t - 2]'(by rw [v.length_val]; omega) =
              y.val[k]'(by rw [y.length_val]; exact hk_lt) := by
            simp only [v, DeBruijnVertex.val_mk]
            rw [List.getElem_append_right (by rw [hrep_len]; omega)]
            simp [hrep_len, show 2 * t - 2 - (2 * t - 2 - k) = k by omega]
          exact hk_ne (hu_last.symm.trans (hlast_eq.trans hv_last))
        have hu_or_v_B12 : u ∈ mpt11B12 α t ∨ v ∈ mpt11B12 α t := by
          by_contra hnone
          rw [not_or] at hnone
          have hupref_len : (u.val.take (2 * t - 2)).length = 2 * t - 2 := by
            rw [List.length_take, u.length_val]; omega
          let up : DeBruijnVertex α (2 * t - 2) :=
            DeBruijnVertex.mk (u.val.take (2 * t - 2)) hupref_len
          obtain ⟨j₀, _, hj₀_uniq⟩ := exists_unique_not_mem_mpt11B12_snoc ht up
          have hu_last_lt : 2 * t - 2 < u.val.length := by rw [u.length_val]; omega
          have hv_last_lt : 2 * t - 2 < v.val.length := by rw [v.length_val]; omega
          have hu_mk : u = DeBruijnVertex.mk (up.val ++ [u.val[2 * t - 2]'hu_last_lt])
              (by simp [up.length_val]; omega) := by
            ext1
            simp only [up, DeBruijnVertex.val_mk]
            have hsplit := (List.take_append_drop (2 * t - 2) u.val).symm
            have hdrop : u.val.drop (2 * t - 2) = [u.val[2 * t - 2]'hu_last_lt] := by
              rw [List.drop_eq_getElem_cons hu_last_lt,
                List.drop_eq_nil_of_le (by rw [u.length_val]; omega)]
            exact hsplit.trans (congrArg (u.val.take (2 * t - 2) ++ ·) hdrop)
          have hv_mk : v = DeBruijnVertex.mk (up.val ++ [v.val[2 * t - 2]'hv_last_lt])
              (by simp [up.length_val]; omega) := by
            ext1
            simp only [up, DeBruijnVertex.val_mk]
            have hpref_take : u.val.take (2 * t - 2) = v.val.take (2 * t - 2) := by
              have hp := congrArg DeBruijnVertex.val huv_pref
              have hsub : 2 * t - 1 - 1 = 2 * t - 2 := by omega
              simpa [val_deBruijnPrefix, n, hsub] using hp
            rw [hpref_take]
            have hsplit := (List.take_append_drop (2 * t - 2) v.val).symm
            have hdrop : v.val.drop (2 * t - 2) = [v.val[2 * t - 2]'hv_last_lt] := by
              rw [List.drop_eq_getElem_cons hv_last_lt,
                List.drop_eq_nil_of_le (by rw [v.length_val]; omega)]
            exact hsplit.trans (congrArg (v.val.take (2 * t - 2) ++ ·) hdrop)
          have hu_not_B12 :
              DeBruijnVertex.mk (up.val ++ [u.val[2 * t - 2]'hu_last_lt])
                (by simp [up.length_val]; omega) ∉ mpt11B12 α t := by
            intro hmem
            exact hnone.1 (by rwa [← hu_mk] at hmem)
          have hv_not_B12 :
              DeBruijnVertex.mk (up.val ++ [v.val[2 * t - 2]'hv_last_lt])
                (by simp [up.length_val]; omega) ∉ mpt11B12 α t := by
            intro hmem
            exact hnone.2 (by rwa [← hv_mk] at hmem)
          have hj_u := hj₀_uniq (u.val[2 * t - 2]'hu_last_lt) hu_not_B12
          have hj_v := hj₀_uniq (v.val[2 * t - 2]'hv_last_lt) hv_not_B12
          exact hu_ne_v (hu_mk.trans (by
            rw [hj_u, ← hj_v]
            exact hv_mk.symm))
        have hu_or_v : u ∈ S ∨ v ∈ S :=
          hu_or_v_B12.imp
            (fun h ↦ (mem_mpt11Code_iff_or ht hd u).mpr (Or.inl h))
            (fun h ↦ (mem_mpt11Code_iff_or ht hd v).mpr (Or.inl h))
        have hnot_both (hu_in : u ∈ (deBruijnDigraph α n).inBall t y)
            (hv_in : v ∈ (deBruijnDigraph α n).inBall t x) : False := by
          obtain ⟨⟨l₁, hl₁_pos, hl₁_bd, hmin₁⟩, _⟩ :=
            take_succ_isPeriodicOrAlmostMinimal_of_drop_mem_inBall_mpt11 ht hk_ge hk_lt hc_y htake_k
              hk_ne hu_in
          obtain ⟨⟨l₂, hl₂_pos, hl₂_bd, hmin₂⟩, _⟩ :=
            take_succ_isPeriodicOrAlmostMinimal_of_drop_mem_inBall_mpt11 ht hk_ge hk_lt hc
              htake_k.symm hk_ne.symm hv_in
          let wx := x.val.take (k + 1)
          let wy := y.val.take (k + 1)
          have hwx_len : wx.length = k + 1 := by
            rw [List.length_take, x.length_val, min_eq_left (by omega)]
          have hwy_len : wy.length = k + 1 := by
            rw [List.length_take, y.length_val, min_eq_left (by omega)]
          have hset_y : wy = wx.set k (y.val[k]'(by rw [y.length_val]; exact hk_lt)) := by
            refine List.ext_getElem (by rw [hwy_len, List.length_set, hwx_len]) fun i hi1 hi2 ↦ ?_
            rw [hwy_len] at hi1
            rw [List.getElem_take]
            by_cases hik : i = k
            · subst hik; rw [List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hik)]
              exact (getElem_eq_of_take_eq htake_k.symm (by omega)
                (by rw [y.length_val]; omega) (by rw [x.length_val]; omega)).trans
                (by simp [wx, List.getElem_take])
          have hset_x : wx = wy.set k (x.val[k]'(by rw [x.length_val]; exact hk_lt)) := by
            refine List.ext_getElem (by rw [hwx_len, List.length_set, hwy_len]) fun i hi1 hi2 ↦ ?_
            rw [hwx_len] at hi1
            rw [List.getElem_take]
            by_cases hik : i = k
            · subst hik; rw [List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hik)]
              exact (getElem_eq_of_take_eq htake_k (by omega)
                (by rw [x.length_val]; omega) (by rw [y.length_val]; omega)).trans
                (by simp [wy, List.getElem_take])
          have hk_lt_wx : k < wx.length := by rw [hwx_len]; omega
          have hk_lt_wy : k < wy.length := by rw [hwy_len]; omega
          change IsPeriodicOrAlmostMinimal l₁ wx at hmin₁
          change IsPeriodicOrAlmostMinimal l₂ wy at hmin₂
          rcases lt_trichotomy l₂ l₁ with hlt | rfl | hgt
          · have hmin₂' : wy.IsMinimalPeriodic l₂ :=
              hmin₂.elim id (fun ha ↦ absurd ha.2.1 (by rw [hwy_len]; omega))
            rw [hset_y] at hmin₂'
            have hnot := List.not_isMinimalPeriodic_set_of_ne hmin₁ hk_lt_wx
              (Or.inr (by omega)) (by simp only [wx, List.getElem_take]; exact hk_ne.symm) hl₂_pos
              hlt.le (by rw [hwx_len]; omega)
            exact hnot hmin₂'
          · have hp₁ := hmin₁.elim List.IsMinimalPeriodic.hasWordPeriod
              List.IsAlmostMinimalPeriodic.hasWordPeriod
            have hp₂ := hmin₂.elim List.IsMinimalPeriodic.hasWordPeriod
              List.IsAlmostMinimalPeriodic.hasWordPeriod
            have h1 := (List.hasWordPeriod_iff.mp hp₁) (k - l₂) (by rw [hwx_len]; omega)
            have h2 := (List.hasWordPeriod_iff.mp hp₂) (k - l₂) (by rw [hwy_len]; omega)
            have hsub_add : k - l₂ + l₂ = k := Nat.sub_add_cancel (by omega)
            have heq_kl : wx[k - l₂]'(by rw [hwx_len]; omega) =
                wy[k - l₂]'(by rw [hwy_len]; omega) := by
              have hx_eq_y := getElem_eq_of_take_eq htake_k (i := k - l₂) (by omega)
                (by rw [x.length_val]; omega) (by rw [y.length_val]; omega)
              simpa [wx, wy, List.getElem_take] using hx_eq_y
            simp only [hsub_add] at h1 h2
            exact hk_ne (by simpa [wx, wy, List.getElem_take] using h1.trans (heq_kl.trans h2.symm))
          · have hmin₁' : wx.IsMinimalPeriodic l₁ :=
              hmin₁.elim id (fun ha ↦ absurd ha.2.1 (by rw [hwx_len]; omega))
            rw [hset_x] at hmin₁'
            have hnot := List.not_isMinimalPeriodic_set_of_ne hmin₂ hk_lt_wy
              (Or.inr (by omega)) (by simp only [wy, List.getElem_take]; exact hk_ne) hl₁_pos
              hgt.le (by rw [hwy_len]; omega)
            exact hnot hmin₁'
        have hone_side {z₁ z₂ : DeBruijnVertex α n} {w₁ w₂ : DeBruijnVertex α n}
            (hw₁ : w₁ = DeBruijnVertex.mk (List.replicate (2 * t - 2 - k) c ++ z₁.val.take (k + 1))
              (by simp [z₁.length_val]; omega))
            (hw₂ : w₂ = DeBruijnVertex.mk (List.replicate (2 * t - 2 - k) c ++ z₂.val.take (k + 1))
              (by simp [z₂.length_val]; omega))
            (hc₁ : c ≠ z₂.val[0]'(by rw [z₂.length_val]; omega))
            (hz_take : z₁.val.take k = z₂.val.take k)
            (hz_ne : z₁.val[k]'(by rw [z₁.length_val]; exact hk_lt) ≠
              z₂.val[k]'(by rw [z₂.length_val]; exact hk_lt))
            (hw₁_pref : (deBruijnPrefix w₁) = (deBruijnPrefix w₂))
            (hw₁_in : w₁ ∈ (deBruijnDigraph α n).inBall t z₂)
            (hw₂_not_S : w₂ ∉ S) (hw₁_B12 : w₁ ∈ mpt11B12 α t) : False := by
          subst hw₁ hw₂
          obtain ⟨⟨l₁, hl₁_pos, hl₁_bd, hmin₁⟩, hnot_B12⟩ :=
            take_succ_isPeriodicOrAlmostMinimal_of_drop_mem_inBall_mpt11 ht hk_ge hk_lt hc₁ hz_take
              hz_ne hw₁_in
          have hper₁ : (z₁.val.take (k + 1)).HasWordPeriod l₁ :=
            hmin₁.elim List.IsMinimalPeriodic.hasWordPeriod
              List.IsAlmostMinimalPeriodic.hasWordPeriod
          have hw₂_not_B12 : _ ∉ mpt11B12 α t :=
            fun h ↦ hw₂_not_S ((mem_mpt11Code_iff_or ht hd _).mpr (Or.inl h))
          have hlen_w1 : (List.replicate (2 * t - 2 - k) c ++ z₁.val.take (k + 1)).length =
              2 * t - 1 := by
            rw [List.length_append, List.length_replicate, List.length_take, z₁.length_val,
              min_eq_left (by omega)]
            omega
          have hw₁_not_B3 : ¬ (deBruijnPrefix (DeBruijnVertex.mk
              (List.replicate (2 * t - 2 - k) c ++
              z₁.val.take (k + 1)) hlen_w1)).val.take (t - 2) =
              (deBruijnPrefix (DeBruijnVertex.mk (List.replicate (2 * t - 2 - k) c ++
              z₁.val.take (k + 1)) hlen_w1)).val.drop t := by
            intro hB3
            apply hw₂_not_S
            rw [mem_mpt11Code_iff_or ht hd]
            right
            rw [← hw₁_pref]
            exact hB3
          have hgt : t - 2 < l₁ := by
            by_contra hle
            exact hnot_B12 l₁ hl₁_pos hl₁_bd hmin₁ (by omega) hw₁_B12
          rcases (by omega : l₁ = t - 1 ∨ l₁ = t) with hl₁_eq | hl₁_eq
          · subst hl₁_eq
            exact hw₂_not_B12 (mem_mpt11B12_of_other_period_t_sub_one ht (by omega) hk_lt hz_take
              hz_ne hper₁)
          · have hk_eq : k = 2 * t - 2 := by omega
            have hper_t : (z₁.val.take (k + 1)).HasWordPeriod t := hl₁_eq ▸ hper₁
            apply hw₁_not_B3
            let w₁v := DeBruijnVertex.mk
              (List.replicate (2 * t - 2 - k) c ++ z₁.val.take (k + 1)) hlen_w1
            refine List.ext_getElem (by
              rw [List.length_take, List.length_drop, val_deBruijnPrefix, List.length_take,
                w₁v.length_val]; omega) fun i hi1 hi2 ↦ ?_
            rw [List.length_take, val_deBruijnPrefix, List.length_take, w₁v.length_val]
              at hi1
            have hi_lt : i < t - 2 := by omega
            have htake_z : List.take (2 * t - 2 + 1) z₁.val = List.take (k + 1) z₁.val := by
              rw [hk_eq]
            simp only [val_deBruijnPrefix, List.getElem_take, List.getElem_drop,
              DeBruijnVertex.val_mk, show 2 * t - 2 - k = 0 by omega, List.replicate_zero,
              List.nil_append]
            have hper_i := (List.hasWordPeriod_iff.mp hper_t) i
              (by rw [List.length_take, z₁.length_val, min_eq_left (by omega)]; omega)
            simpa [List.getElem_take, Nat.add_comm i t] using hper_i.symm
        by_cases hu_in_y : u ∈ (deBruijnDigraph α n).inBall t y
        · by_cases hv_in_x : v ∈ (deBruijnDigraph α n).inBall t x
          · exact hnot_both hu_in_y hv_in_x
          · have hv_not_S : v ∉ S := fun hvS ↦ hv_in_x ((hiff v hvS).mpr hv_ball)
            have hu_B12 : u ∈ mpt11B12 α t :=
              hu_or_v_B12.resolve_right
                (fun h ↦ hv_not_S ((mem_mpt11Code_iff_or ht hd v).mpr (Or.inl h)))
            exact hone_side rfl rfl hc_y htake_k hk_ne huv_pref hu_in_y hv_not_S hu_B12
        · have hu_not_S : u ∉ S := fun huS ↦ hu_in_y ((hiff u huS).mp hu_ball)
          have hv_S : v ∈ S := hu_or_v.resolve_left hu_not_S
          have hv_in_x : v ∈ (deBruijnDigraph α n).inBall t x := (hiff v hv_S).mpr hv_ball
          have hv_B12 : v ∈ mpt11B12 α t :=
            hu_or_v_B12.resolve_left
              (fun h ↦ hu_not_S ((mem_mpt11Code_iff_or ht hd u).mpr (Or.inl h)))
          exact hone_side rfl rfl hc htake_k.symm hk_ne.symm huv_pref.symm hv_in_x hu_not_S hv_B12

/-- **Theorem 3.9 (`\label{MPT11}`, `t`-identifiability over any finite alphabet)**: for any
finite alphabet `α` with `2 ≤ Fintype.card α` and `3 ≤ t`, `deBruijnDigraph α (2 * t - 1)` is
`t`-identifiable. -/
theorem isIdentifiable_deBruijn_of_two_mul_sub_one {α : Type*} [Fintype α] {t : ℕ}
    (ht : 3 ≤ t) (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α (2 * t - 1)).IsIdentifiable t := by
  have : NeZero (Fintype.card α) := ⟨by omega⟩
  let d := Fintype.card α
  let e : α ≃ ZMod d := Fintype.equivOfCardEq (ZMod.card d).symm
  let iso := deBruijnIsoOfEquiv e (2 * t - 1)
  have hcode : (deBruijnDigraph (ZMod d) (2 * t - 1)).IsIdentifyingCode t
      (mpt11Code (ZMod d) t : Set (DeBruijnVertex (ZMod d) (2 * t - 1))) :=
    isIdentifyingCode_mpt11Code ht (by simpa [d, ZMod.card] using hd)
  exact (iso.isIdentifiable_iff t).mpr ⟨_, hcode⟩

end Mpt11Verification

end Papers.arxiv_1412_5842
