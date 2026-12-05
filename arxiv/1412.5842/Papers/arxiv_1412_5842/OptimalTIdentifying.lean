module

public import Papers.arxiv_1412_5842.OptimalTIdentConstruction

import Mathlib.Data.ZMod.Basic

/-!
# Optimal `t`-Identifying Codes for `n ≥ 2t` (`n ≥ 5, t ≥ 2`)

This module completes the proof of Theorem 3.6 (`\label{MPMain}`, lines 282–353) of Debra Boutin,
Victoria Horan Goliber, and Mikko Pelto, *Identifying Codes on Directed De Bruijn Graphs*,
`arXiv:1412.5842v3`:

Building on the construction `optimalTIdentCode` and its exact cardinality `card_optimalTIdentCode`
from `OptimalTIdentConstruction.lean`, this module proves that for every finite alphabet `α` with
`2 ≤ Fintype.card α` and `n ≥ 5`, `t ≥ 2`, `2 * t ≤ n`, `optimalTIdentCode` is a `t`-identifying
code of `deBruijnDigraph α n`, yielding `(deBruijnDigraph α n).IsIdentifiable t` and
`(deBruijnDigraph α n).identCodeNum t = Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`.

## Main declarations

- `isIdentifyingCode_optimalTIdentCode`
- `isIdentifiable_deBruijn_of_five_le_of_two_mul_le`
- `identCodeNum_deBruijn_eq_of_five_le_of_two_mul_le`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Theorem 3.6 (`\label{MPMain}`, lines 282–353): `isIdentifyingCode_optimalTIdentCode`,
    `isIdentifiable_deBruijn_of_five_le_of_two_mul_le`,
    `identCodeNum_deBruijn_eq_of_five_le_of_two_mul_le`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set
open scoped Papers.arxiv_1412_5842

section OptimalTIdentifying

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

private lemma take_succ_isMinimalPeriodic_of_drop_mem_inBall {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {n t k : ℕ}
    (hn : 5 ≤ n) (ht : 2 ≤ t) (hnt : 2 * t ≤ n)
    (hk_ge : n - t ≤ k) (hk_lt : k < n) {c : α}
    {x y : DeBruijnVertex α n} (hc_ne : c ≠ y.val[0]'(by rw [y.length_val]; omega))
    (htake : x.val.take k = y.val.take k)
    (hk_ne : x.val[k]'(by rw [x.length_val]; exact hk_lt) ≠
      y.val[k]'(by rw [y.length_val]; exact hk_lt))
    (hu_in_y : DeBruijnVertex.mk (List.replicate (n - 1 - k) c ++ x.val.take (k + 1))
      (by simp [x.length_val]; omega) ∈ (deBruijnDigraph α n).inBall t y) :
    let u := DeBruijnVertex.mk (List.replicate (n - 1 - k) c ++ x.val.take (k + 1))
      (by simp [x.length_val]; omega)
    u ∉ optimalTIdentCode α n t ∧
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ k + t + 1 - n ∧
        (x.val.take (k + 1)).IsMinimalPeriodic l := by
  classical
  intro u
  rw [mem_inBall_deBruijn_iff (by omega : t ≤ n)] at hu_in_y
  obtain ⟨s₀, hs₀_t, hs₀_eq⟩ := hu_in_y
  let Q : Finset ℕ := (Finset.Icc (n - t) n).filter fun p ↦ u.val.drop (n - p) = y.val.take p
  have hQ_ne : Q.Nonempty := by
    refine ⟨n - s₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    rwa [show n - (n - s₀) = s₀ by omega]
  let p := Q.max' hQ_ne
  have hp_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem Q hQ_ne)).1
  have hp_eq : u.val.drop (n - p) = y.val.take p :=
    (Finset.mem_filter.mp (Finset.max'_mem Q hQ_ne)).2
  have hp_ge : n - t ≤ p := hp_mem.1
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
        simp only [List.length_replicate, show n - (k + 1) + k - (n - 1 - k) = k by omega,
          List.getElem_take]
      exact hk_ne (hrep.symm.trans h0)
    · have h0 := getElem_drop_eq_take_at' (by omega) hp_eq (i := 0) (by omega)
      have hrep : u.val[(n - p) + 0]'(by rw [u.length_val]; omega) = c := by
        simp only [u, DeBruijnVertex.val_mk]
        rw [List.getElem_append_left (by rw [List.length_replicate]; omega), List.getElem_replicate]
      exact hc_ne (hrep.symm.trans h0)
  let l := k + 1 - p
  have hl_pos : 1 ≤ l := by omega
  have hl_bound : l ≤ k + t + 1 - n := by omega
  have hl_t : l ≤ t := by omega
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
  have hmin_x : (x.val.take (k + 1)).IsMinimalPeriodic l := by
    refine ⟨⟨hl_pos, by rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega, hper_x⟩,
      fun l' hl'0 hl'l hl'_per ↦ ?_⟩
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
    exact absurd (Finset.le_max' Q p' hp'_mem) (by omega)
  have hu_ext_per : ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l) (n - 2)) ++
      [u.val[n - 1]'(by rw [u.length_val]; omega) + 0]).HasWordPeriod l := by
    rw [List.hasWordPeriod_iff]
    intro i hi
    have hsub_len :
        (wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l) (n - 2)).length = n - t + l - 1 := by
      rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt u _ _).length_val]; omega)]; omega
    rw [List.length_append, List.length_singleton, hsub_len] at hi
    have hget (j : ℕ) (hj : j < n - t + l) :
        ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l) (n - 2)) ++
          [u.val[n - 1]'(by rw [u.length_val]; omega) + 0])[j]'(by
          rw [List.length_append, List.length_singleton, hsub_len]; omega) =
          (x.val.take (k + 1))[j + (t - l) - (n - 1 - k)]'(by
          rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega) := by
      have hidx_lt : j + (t - l) < u.val.length := by rw [u.length_val]; omega
      have hsub_u : u.val[j + (t - l)]'hidx_lt =
          (x.val.take (k + 1))[j + (t - l) - (n - 1 - k)]'(by
            rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega) := by
        simp only [u, DeBruijnVertex.val_mk]
        rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
        simp only [List.length_replicate]
      rw [← hsub_u]
      by_cases hj_sub : j < n - t + l - 1
      · rw [List.getElem_append_left (by rw [hsub_len]; exact hj_sub), getElem_wordSlice]
        simp [val_deBruijnShiftAt, listShiftAt_zero, Nat.add_comm]
      · have hj_eq : j = n - t + l - 1 := by omega
        subst hj_eq
        rw [List.getElem_append_right (by rw [hsub_len])]
        simp [show n - t + l - 1 + (t - l) = n - 1 by omega]
    rw [hget (i + l) (by omega), hget i (by omega)]
    have hper_i := (List.hasWordPeriod_iff.mp hper_x) (i + (t - l) - (n - 1 - k))
      (by rw [List.length_take, x.length_val, min_eq_left (by omega)]; omega)
    have hadd_eq : i + (t - l) - (n - 1 - k) + l = i + l + (t - l) - (n - 1 - k) := by omega
    simpa [hadd_eq] using hper_i
  let R (l' : ℕ) : Prop :=
    1 ≤ l' ∧ l' ≤ l ∧
      ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l') (n - 2)) ++
        [u.val[n - 1]'(by rw [u.length_val]; omega) + 0]).HasWordPeriod l'
  have hexR : ∃ l', R l' := ⟨l, hl_pos, le_rfl, hu_ext_per⟩
  let l₀ := Nat.find hexR
  obtain ⟨hl₀_pos, hl₀_l, hl₀_per⟩ := Nat.find_spec hexR
  have hl₀_mem : l₀ ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨hl₀_pos, hl₀_l.trans hl_t⟩
  have hsub₀_len : (wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₀) (n - 2)).length =
      n - t + l₀ - 1 := by
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt u _ _).length_val]; omega)]; omega
  have hext₀_len : ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₀) (n - 2)) ++
      [u.val[n - 1]'(by rw [u.length_val]; omega) + 0]).length = n - t + l₀ := by
    rw [List.length_append, List.length_singleton, hsub₀_len]; omega
  have hl₀_min : ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₀) (n - 2)) ++
      [u.val[n - 1]'(by rw [u.length_val]; omega) + 0]).IsMinimalPeriodic l₀ := by
    refine ⟨⟨hl₀_pos, by rw [hext₀_len]; omega, hl₀_per⟩, fun k' hk'0 hk'l₀ hk'_per ↦ ?_⟩
    have hdrop_ext :
        ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - k') (n - 2)) ++
          [u.val[n - 1]'(by rw [u.length_val]; omega) + 0]) =
        ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - l₀) (n - 2)) ++
          [u.val[n - 1]'(by rw [u.length_val]; omega) + 0]).drop (l₀ - k') := by
      have hlen_k' : (wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - k') (n - 2)).length =
          n - t + k' - 1 := by
        rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt u _ _).length_val]; omega)]; omega
      refine List.ext_getElem (by
        rw [List.length_append, List.length_singleton, hlen_k', List.length_drop, hext₀_len]
        omega) fun i hi1 hi2 ↦ ?_
      rw [List.length_append, List.length_singleton, hlen_k'] at hi1
      rw [List.getElem_drop]
      by_cases hi_sub : i < n - t + k' - 1
      · rw [List.getElem_append_left (by rw [hlen_k']; exact hi_sub),
          List.getElem_append_left (by rw [hsub₀_len]; omega),
          getElem_wordSlice, getElem_wordSlice]
        congr 1; omega
      · have hi_eq : i = n - t + k' - 1 := by omega
        subst hi_eq
        rw [List.getElem_append_right (by rw [hlen_k']),
          List.getElem_append_right (by rw [hsub₀_len]; omega)]
        simp
    have hk'_per' : ((wordSlice (deBruijnShiftAt u (t - 1) 0).val (t - k') (n - 2)) ++
        [u.val[n - 1]'(by rw [u.length_val]; omega) + 0]).HasWordPeriod k' := by
      rw [hdrop_ext]; exact hk'_per.drop (l₀ - k')
    exact Nat.find_min hexR hk'l₀ ⟨hk'0, hk'l₀.le.trans hl₀_l, hk'_per'⟩
  exact ⟨not_mem_optimalTIdentCode_of_isMinimalPeriodic_ext hn ht hnt hl₀_mem hl₀_min,
    l, hl_pos, hl_bound, hmin_x⟩

private lemma optimalTIdent_sep_zero {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    {n t : ℕ} (hn : 5 ≤ n) (ht : 2 ≤ t) (hnt : 2 * t ≤ n) {x y : DeBruijnVertex α n}
    (hx0_ne_y0 : x.val[0]'(by rw [x.length_val]; omega) ≠
      y.val[0]'(by rw [y.length_val]; omega))
    (hiff : ∀ u ∈ optimalTIdentCode α n t,
      u ∈ (deBruijnDigraph α n).inBall t x ↔ u ∈ (deBruijnDigraph α n).inBall t y) : False := by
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
    mem_inBall_of_drop_eq le_rfl ht_le_n (drop_shiftAt_replicate ht ht_le_n x a (b - a))
  have hy''_ball : y'' ∈ (deBruijnDigraph α n).inBall t y :=
    mem_inBall_of_drop_eq le_rfl ht_le_n (drop_shiftAt_replicate ht ht_le_n y b (a - b))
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
  have hx'_not_S : x' ∉ optimalTIdentCode α n t :=
    fun hS ↦ hnot_ball x y hx0_ne_y0 ((hiff x' hS).mp hx'_ball)
  have hy'_not_S : y' ∉ optimalTIdentCode α n t :=
    fun hS ↦ hnot_ball y x hx0_ne_y0.symm ((hiff y' hS).mpr hy'_ball)
  have hx''_S : x'' ∈ optimalTIdentCode α n t :=
    (exists_mem_optimalTIdentCode_of_shiftAt_ne hn ht hnt x'
      (sub_ne_zero.mpr hx0_ne_y0.symm)).resolve_left hx'_not_S
  have hy''_S : y'' ∈ optimalTIdentCode α n t :=
    (exists_mem_optimalTIdentCode_of_shiftAt_ne hn ht hnt y'
      (sub_ne_zero.mpr hx0_ne_y0)).resolve_left hy'_not_S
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
    rw [getElem_listShiftAt_ne (by rw [z'.length_val]; omega) (by omega : t + i ≠ t - 1)] at hget'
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
  have hsub_len :
      (wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (n - 2)).length = n - t + 1 := by
    rw [length_wordSlice (by omega) (by rw [(deBruijnShiftAt x'' _ _).length_val]; omega)]; omega
  have hext_len : ((wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (n - 2)) ++
      [x''.val[n - 1]'(by rw [x''.length_val]; omega) + 0]).length = n - t + 2 := by
    rw [List.length_append, List.length_singleton, hsub_len]
  have hx''_get (j : ℕ) (hj : j < n - t + 2) :
      ((wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (n - 2)) ++
        [x''.val[n - 1]'(by rw [x''.length_val]; omega) + 0])[j]'(by omega) =
        if Even j then a else b := by
    have hval_j :
        ((wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (n - 2)) ++
          [x''.val[n - 1]'(by rw [x''.length_val]; omega) + 0])[j]'(by omega) =
          x''.val[t - 2 + j]'(by rw [x''.length_val]; omega) := by
      by_cases hj_sub : j < n - t + 1
      · rw [List.getElem_append_left (by omega), getElem_wordSlice]
        simp [val_deBruijnShiftAt, listShiftAt_zero]
      · have hj_eq : j = n - t + 1 := by omega
        subst hj_eq
        rw [List.getElem_append_right (by omega)]
        simp [show t - 2 + (n - t + 1) = n - 1 by omega]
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
        rw [List.getElem_append_left (by rw [List.length_replicate]; omega), List.getElem_replicate]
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
  have hx''_min : ((wordSlice (deBruijnShiftAt x'' (t - 1) 0).val (t - 2) (n - 2)) ++
      [x''.val[n - 1]'(by rw [x''.length_val]; omega) + 0]).IsMinimalPeriodic 2 := by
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
  exact not_mem_optimalTIdentCode_of_isMinimalPeriodic_ext hn ht hnt
    (Finset.mem_Icc.mpr ⟨by decide, ht⟩) hx''_min hx''_S

/-- **Theorem 3.6 (`\label{MPMain}`, `t`-identifying code)**: for `5 ≤ n`, `2 ≤ t`, `2 * t ≤ n`,
and an additive commutative group alphabet `α` with `2 ≤ Fintype.card α`, `optimalTIdentCode α n t`
is a `t`-identifying code of `deBruijnDigraph α n`. -/
theorem isIdentifyingCode_optimalTIdentCode {α : Type*}
    [AddCommGroup α] [Fintype α] [DecidableEq α] {n t : ℕ}
    (hn : 5 ≤ n) (ht : 2 ≤ t) (hnt : 2 * t ≤ n) (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α n).IsIdentifyingCode t
      (optimalTIdentCode α n t : Set (DeBruijnVertex α n)) := by
  classical
  let S := optimalTIdentCode α n t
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
      mem_inBall_of_drop_eq le_rfl ht_le_n (drop_shiftAt_replicate ht ht_le_n v 0 c)
    rcases exists_mem_optimalTIdentCode_of_shiftAt_ne hn ht hnt u₀ hc with h0 | h1
    · exact ⟨u₀, hu₀_ball, Finset.mem_coe.mpr h0⟩
    · exact ⟨u₁, hu₁_ball, Finset.mem_coe.mpr h1⟩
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
      exact optimalTIdent_sep_zero hn ht hnt hx0_ne_y0 hiff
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
          mem_inBall_of_drop_eq le_rfl ht_le_n (drop_shiftAt_replicate ht ht_le_n v b (a - b))
        have hv'_S_or : v' ∈ S ∨ v'' ∈ S :=
          exists_mem_optimalTIdentCode_of_shiftAt_ne hn ht hnt v' (sub_ne_zero.mpr hus_ne.symm)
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
            · exact drop_shiftAt_replicate ht ht_le_n v b (a - b)
          have htake_uv : v.val.take (n - t) = u.val.take (n - t) := hdrop_w.symm.trans hr_eq
          have hk_eq := getElem_eq_of_take_eq htake_uv hk_nmt (by rw [v.length_val]; omega)
            (by rw [u.length_val]; omega)
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hk_ne hk_eq.symm
          · exact hk_ne hk_eq
        rcases hv'_S_or with hv'S | hv''S
        · exact hv_not_u v' (Or.inl rfl) ((huff v' hv'S).mpr hv'_ball)
        · exact hv_not_u v'' (Or.inr rfl) ((huff v'' hv''S).mpr hv''_ball)
      · have hk_ge : n - t ≤ k := Nat.le_of_not_lt hk_nmt
        have hk_le_n : k + 1 ≤ n := hk_lt
        have hn_sub_k : n - 1 - k ≤ t := by omega
        have hn_k_eq : k + 1 = n - (n - 1 - k) := by omega
        have hx0_eq_y0 : x.val[0]'(by rw [x.length_val]; omega) =
            y.val[0]'(by rw [y.length_val]; omega) :=
          getElem_eq_of_take_eq htake_k hk_pos (by rw [x.length_val]; omega)
            (by rw [y.length_val]; omega)
        obtain ⟨c, hc⟩ := hex_ne (x.val[0]'(by rw [x.length_val]; omega))
        have hc_y : c ≠ y.val[0]'(by rw [y.length_val]; omega) := hx0_eq_y0 ▸ hc
        let u : DeBruijnVertex α n :=
          DeBruijnVertex.mk (List.replicate (n - 1 - k) c ++ x.val.take (k + 1))
            (by simp [x.length_val]; omega)
        let v : DeBruijnVertex α n :=
          DeBruijnVertex.mk (List.replicate (n - 1 - k) c ++ y.val.take (k + 1))
            (by simp [y.length_val]; omega)
        have hu_ball : u ∈ (deBruijnDigraph α n).inBall t x :=
          mem_inBall_of_drop_eq hn_sub_k ht_le_n (by
            simp only [u, DeBruijnVertex.val_mk, List.drop_left' List.length_replicate, ← hn_k_eq])
        have hv_ball : v ∈ (deBruijnDigraph α n).inBall t y :=
          mem_inBall_of_drop_eq hn_sub_k ht_le_n (by
            simp only [v, DeBruijnVertex.val_mk, List.drop_left' List.length_replicate, ← hn_k_eq])
        have huv_pref : deBruijnPrefix u = deBruijnPrefix v := by
          ext1
          have hrep_len : (List.replicate (n - 1 - k) c).length = n - 1 - k :=
            List.length_replicate
          have htake_u : u.val.take (n - 1) = List.replicate (n - 1 - k) c ++ x.val.take k := by
            simp only [u, DeBruijnVertex.val_mk, List.take_append]
            rw [List.take_of_length_le (by rw [hrep_len]; omega), hrep_len, List.take_take,
              min_eq_left (by omega)]
            simp [show n - 1 - (n - 1 - k) = k by omega]
          have htake_v : v.val.take (n - 1) = List.replicate (n - 1 - k) c ++ y.val.take k := by
            simp only [v, DeBruijnVertex.val_mk, List.take_append]
            rw [List.take_of_length_le (by rw [hrep_len]; omega), hrep_len, List.take_take,
              min_eq_left (by omega)]
            simp [show n - 1 - (n - 1 - k) = k by omega]
          simpa [val_deBruijnPrefix, htake_u, htake_v] using
            congrArg (List.replicate (n - 1 - k) c ++ ·) htake_k
        have hu_ne_v : u ≠ v := by
          intro heq_uv
          have hlast_eq := congrArg (fun z : DeBruijnVertex α n ↦
            z.val[n - 1]'(by rw [z.length_val]; omega)) heq_uv
          have hrep_len : (List.replicate (n - 1 - k) c).length = n - 1 - k :=
            List.length_replicate
          have hu_last : u.val[n - 1]'(by rw [u.length_val]; omega) =
              x.val[k]'(by rw [x.length_val]; exact hk_lt) := by
            simp only [u, DeBruijnVertex.val_mk]
            rw [List.getElem_append_right (by rw [hrep_len]; omega)]
            simp [hrep_len, show n - 1 - (n - 1 - k) = k by omega]
          have hv_last : v.val[n - 1]'(by rw [v.length_val]; omega) =
              y.val[k]'(by rw [y.length_val]; exact hk_lt) := by
            simp only [v, DeBruijnVertex.val_mk]
            rw [List.getElem_append_right (by rw [hrep_len]; omega)]
            simp [hrep_len, show n - 1 - (n - 1 - k) = k by omega]
          exact hk_ne (hu_last.symm.trans (hlast_eq.trans hv_last))
        have hu_or_v : u ∈ S ∨ v ∈ S := by
          by_contra hnone
          rw [not_or] at hnone
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
          obtain ⟨j₀, _, hj₀_uniq⟩ :=
            exists_unique_not_mem_optimalTIdentCode_snoc (by omega) ht hnt (deBruijnPrefix u)
          have hu_eq :
              u = deBruijnSnoc (deBruijnPrefix u) (u.val[m]'(by rw [u.length_val]; omega)) :=
            deBruijnEq_snoc_prefix u
          have hv_eq :
              v = deBruijnSnoc (deBruijnPrefix u) (v.val[m]'(by rw [v.length_val]; omega)) := by
            rw [huv_pref]; exact deBruijnEq_snoc_prefix v
          have hj_u := hj₀_uniq (u.val[m]'(by rw [u.length_val]; omega))
            (by dsimp only; rw [← hu_eq]; exact hnone.1)
          have hj_v := hj₀_uniq (v.val[m]'(by rw [v.length_val]; omega))
            (by dsimp only; rw [← hv_eq]; exact hnone.2)
          exact hu_ne_v (hu_eq.trans (by rw [hj_u, ← hj_v]; exact hv_eq.symm))
        have hboth_balls : u ∈ (deBruijnDigraph α n).inBall t y ∧
            v ∈ (deBruijnDigraph α n).inBall t x := by
          refine ⟨?_, ?_⟩
          · by_contra hu_not
            rcases hu_or_v with huS | hvS
            · exact hu_not ((hiff u huS).mp hu_ball)
            · have hv_x : v ∈ (deBruijnDigraph α n).inBall t x := (hiff v hvS).mpr hv_ball
              obtain ⟨hv_not_S, _⟩ := take_succ_isMinimalPeriodic_of_drop_mem_inBall hn ht hnt
                hk_ge hk_lt hc htake_k.symm hk_ne.symm hv_x
              exact hv_not_S hvS
          · by_contra hv_not
            rcases hu_or_v with huS | hvS
            · have hu_y : u ∈ (deBruijnDigraph α n).inBall t y := (hiff u huS).mp hu_ball
              obtain ⟨hu_not_S, _⟩ := take_succ_isMinimalPeriodic_of_drop_mem_inBall hn ht hnt
                hk_ge hk_lt hc_y htake_k hk_ne hu_y
              exact hu_not_S huS
            · exact hv_not ((hiff v hvS).mpr hv_ball)
        obtain ⟨_, l₁, hl₁_pos, hl₁_bd, hmin₁⟩ := take_succ_isMinimalPeriodic_of_drop_mem_inBall
          hn ht hnt hk_ge hk_lt hc_y htake_k hk_ne hboth_balls.1
        obtain ⟨_, l₂, hl₂_pos, hl₂_bd, hmin₂⟩ := take_succ_isMinimalPeriodic_of_drop_mem_inBall
          hn ht hnt hk_ge hk_lt hc htake_k.symm hk_ne.symm hboth_balls.2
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
        change wx.IsMinimalPeriodic l₁ at hmin₁
        change wy.IsMinimalPeriodic l₂ at hmin₂
        rcases lt_trichotomy l₂ l₁ with hlt | rfl | hgt
        · rw [hset_y] at hmin₂
          have hnot := List.not_isMinimalPeriodic_set_of_ne (Or.inl hmin₁) hk_lt_wx
            (Or.inr (by omega)) (by simp only [wx, List.getElem_take]; exact hk_ne.symm) hl₂_pos
            hlt.le (by rw [hwx_len]; omega)
          exact hnot hmin₂
        · have h1 := (List.hasWordPeriod_iff.mp hmin₁.hasWordPeriod) (k - l₂)
            (by rw [hwx_len]; omega)
          have h2 := (List.hasWordPeriod_iff.mp hmin₂.hasWordPeriod) (k - l₂)
            (by rw [hwy_len]; omega)
          have hsub_add : k - l₂ + l₂ = k := Nat.sub_add_cancel (by omega)
          have heq_kl : wx[k - l₂]'(by rw [hwx_len]; omega) =
              wy[k - l₂]'(by rw [hwy_len]; omega) := by
            have hx_eq_y := getElem_eq_of_take_eq htake_k (i := k - l₂) (by omega)
              (by rw [x.length_val]; omega) (by rw [y.length_val]; omega)
            simpa [wx, wy, List.getElem_take] using hx_eq_y
          simp only [hsub_add] at h1 h2
          exact hk_ne (by simpa [wx, wy, List.getElem_take] using h1.trans (heq_kl.trans h2.symm))
        · rw [hset_x] at hmin₁
          have hnot := List.not_isMinimalPeriodic_set_of_ne (Or.inl hmin₂) hk_lt_wy
            (Or.inr (by omega)) (by simp only [wy, List.getElem_take]; exact hk_ne) hl₁_pos
            hgt.le (by rw [hwy_len]; omega)
          exact hnot hmin₁

/-- **Theorem 3.6 (`\label{MPMain}`, `t`-identifiability over any finite alphabet)**:
for any finite alphabet `α` with `2 ≤ Fintype.card α`, `5 ≤ n`, `2 ≤ t`, and `2 * t ≤ n`,
`deBruijnDigraph α n` is `t`-identifiable. -/
theorem isIdentifiable_deBruijn_of_five_le_of_two_mul_le {α : Type*} [Fintype α]
    {n t : ℕ} (hn : 5 ≤ n) (ht : 2 ≤ t) (hnt : 2 * t ≤ n) (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α n).IsIdentifiable t := by
  have : NeZero (Fintype.card α) := ⟨by omega⟩
  let d := Fintype.card α
  let e : α ≃ ZMod d := Fintype.equivOfCardEq (ZMod.card d).symm
  let iso := deBruijnIsoOfEquiv e n
  have hcode : (deBruijnDigraph (ZMod d) n).IsIdentifyingCode t
      (optimalTIdentCode (ZMod d) n t : Set (DeBruijnVertex (ZMod d) n)) :=
    isIdentifyingCode_optimalTIdentCode hn ht hnt (by simpa [d, ZMod.card] using hd)
  exact (iso.isIdentifiable_iff t).mpr ⟨_, hcode⟩

/-- **Theorem 3.6 (`\label{MPMain}`, exact optimal cardinality over any finite alphabet)**:
for any finite alphabet `α` with `2 ≤ Fintype.card α`, `5 ≤ n`, `2 ≤ t`, and `2 * t ≤ n`,
`(deBruijnDigraph α n).identCodeNum t = Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`. -/
theorem identCodeNum_deBruijn_eq_of_five_le_of_two_mul_le {α : Type*} [Fintype α]
    {n t : ℕ} (hn : 5 ≤ n) (ht : 2 ≤ t) (hnt : 2 * t ≤ n) (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α n).identCodeNum t = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  have : NeZero (Fintype.card α) := ⟨by omega⟩
  let d := Fintype.card α
  let e : α ≃ ZMod d := Fintype.equivOfCardEq (ZMod.card d).symm
  let iso := deBruijnIsoOfEquiv e n
  have hdZ : 2 ≤ Fintype.card (ZMod d) := by simpa [d, ZMod.card] using hd
  have hcode := isIdentifyingCode_optimalTIdentCode (α := ZMod d) hn ht hnt hdZ
  have hcard := card_optimalTIdentCode (α := ZMod d) hn ht hnt
  rw [ZMod.card] at hcard
  have hle : (deBruijnDigraph α n).identCodeNum t ≤ d ^ (n - 1) * (d - 1) := by
    rw [iso.identCodeNum_eq t]
    exact (Digraph.identCodeNum_le_of_isIdentifyingCode hcode).trans_eq hcard
  have hge := deBruijn_le_identCodeNum (α := α) (n := n) (t := t) (by omega)
    (isIdentifiable_deBruijn_of_five_le_of_two_mul_le hn ht hnt hd)
  exact le_antisymm hle hge

end OptimalTIdentifying

end Papers.arxiv_1412_5842
