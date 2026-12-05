module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v1, https://arxiv.org/abs/1407.3343v1. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.RealStaircaseIdentities

import Mathlib.Tactic

/-!
# Real-Parameter Staircase Recurrences, Addition Formulas, and Generalized $q$-Bell Identities

This module completes the Section 5 extension of Theorem 16, Theorem 18, and Corollary 19 to
arbitrary real parameters $s \in \mathbb{R}$ ($0 < q$), building on the modified pre-weight column
decompositions and shifted-staircase fiber sum of `RealStaircaseIdentities.lean` for Corcino,
Celeste, and Gonzales (`arXiv:1407.3343v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1407_3343.realGenQStirlingSecond_eq_staircase_rookNumber`,
  `Papers.arxiv_1407_3343.realRookNumber_staircase_succ_eq_shifted`,
  `Papers.arxiv_1407_3343.sum_modWeight_staircaseColDecomp_eq`: staircase rook-number bridge,
  shift equivalence between `staircaseBoard (m + 1)` and `shiftedStaircaseBoard m 1`, and the
  modified pre-weight fiber sum over `modStaircaseColDecomp`.
- `Papers.arxiv_1407_3343.realGenQStirlingSecond_ssum`,
  `Papers.arxiv_1407_3343.realGenQBell_bsum`,
  `Papers.arxiv_1407_3343.realGenQBellPoly_bsum`,
  `Papers.arxiv_1407_3343.realGenQBell_one_bsum`: real-parameter staircase recurrences
  (Theorem 16 and Corollary 19) for $1 \le n$ and $0 < q$, plus the $q = 1$ specialization and
  $n = 0$ boundary witness.
- `Papers.arxiv_1407_3343.realRookNumber_staircase_add_eq_sum`,
  `Papers.arxiv_1407_3343.realGenQStirlingSecond_add_left`,
  `Papers.arxiv_1407_3343.realGenQStirlingSecond_add_left_of_le`,
  `Papers.arxiv_1407_3343.realGenQBell_add`,
  `Papers.arxiv_1407_3343.realGenQBell_one_add`,
  `Papers.arxiv_1407_3343.realGenQBellPoly_add`,
  `Papers.arxiv_1407_3343.realGenQBell_zero_one_spivey`,
  `Papers.arxiv_1407_3343.realGenQBell_half_one_add_sanity`: column-split identity on
  $J_{n + m}$, real-parameter addition identities (Theorem 18 and Corollary 19), real $q$-Spivey
  reduction at $(s, h) = (0, 1)$, and an explicit non-integer $s = 1/2$ consistency check.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v1`), Section 5 (lines 552--566),
  extending Section 4 (Theorem 16 Eqs. (35)--(36) at lines 454--478, Theorem 18 Eqs. (37)--(38) at
  lines 511--522, and Corollary 19 at lines 524--535).

## Formalization Notes

- As in Theorem 16 and Corollary 19 (`main.tex:454-460, 529-531`), the staircase recurrences for
  $S_{s,h,q}[n, k]$, $B_{s,h,q}[n]$, and $B_{s,h,q}[n; x]$ require $1 \le n$ (with Eq. (35)
  additionally requiring $1 \le k$ when summing over $k - 1 \le r \le n - 1$); at $n = 0$,
  $B_{s,h,q}[0] = 1 \ne 0$ (`realGenQBell_bsum_zero_counterexample`).
- As in Corollary 19 (`main.tex:525-535`), $B_q$ stands for $B_{s,h,q}$ in the general addition
  recurrence (`realGenQBellPoly_add`), whereas the real $q$-Spivey formula holds at
  $(s, h) = (0, 1)$ (`realGenQBell_zero_one_spivey`).
-/

public section

namespace Papers.arxiv_1407_3343

section RealStaircaseBridge

/-- Pre-weight staircase rook-number representation of `realGenQStirlingSecond s h q n k` for
`k ≤ n`. -/
theorem realGenQStirlingSecond_eq_staircase_rookNumber (s h q : ℝ) {n k : ℕ} (hk : k ≤ n) :
    realGenQStirlingSecond s h q n k = realRookNumber (staircaseBoard n) s h q (n - k) := by
  rw [realGenQStirlingSecond_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot,
    boardOfWord_VU_pow]

private def staircaseSuccEmbCol (m : ℕ) (c : Fin (shiftedStaircaseBoard m 1).numCols) :
    Fin (staircaseBoard (m + 1)).numCols :=
  ⟨c.val, lt_trans (c.isLt : c.val < m) (Nat.lt_succ_self m)⟩

private def staircaseSuccColEquiv (m : ℕ) :
    ColPlacement (staircaseBoard (m + 1)) ≃ ColPlacement (shiftedStaircaseBoard m 1) where
  toFun rc c := (rc (staircaseSuccEmbCol m c)).map (fun r ↦
    ⟨r.val, by
      have hr : r.val < m + 1 - 1 - c.val := r.isLt
      change r.val < m - 1 - c.val + 1
      omega⟩)
  invFun rc' c :=
    if hcm : c.val < m then
      (rc' ⟨c.val, hcm⟩).map (fun r ↦
        ⟨r.val, by
          have hr : r.val < m - 1 - c.val + 1 := r.isLt
          change r.val < m + 1 - 1 - c.val
          omega⟩)
    else none
  left_inv rc := funext fun c ↦ by
    dsimp only [staircaseSuccEmbCol]
    split_ifs with hcm
    · cases rc c <;> rfl
    · have h0 : (staircaseBoard (m + 1)).colHeight c = 0 := by
        change m + 1 - 1 - c.val = 0
        have hc : c.val < m + 1 := c.isLt
        omega
      cases hrc : rc c with
      | none => rfl
      | some r => exact Fin.elim0 (Fin.cast h0 r)
  right_inv rc' := funext fun c ↦ by
    dsimp only [staircaseSuccEmbCol]
    split_ifs with hcm
    · cases rc' c <;> rfl
    · exact absurd (c.isLt : c.val < m) hcm

private lemma staircaseSuccColEquiv_last_none (m : ℕ)
    (rc : ColPlacement (staircaseBoard (m + 1))) :
    rc ⟨m, Nat.lt_succ_self m⟩ = none := by
  have h0 : (staircaseBoard (m + 1)).colHeight ⟨m, Nat.lt_succ_self m⟩ = 0 := by
    change m + 1 - 1 - m = 0
    omega
  cases hrc : rc ⟨m, Nat.lt_succ_self m⟩ with
  | none => rfl
  | some r => exact Fin.elim0 (Fin.cast h0 r)

private lemma staircaseSuccColEquiv_props (m : ℕ) (s h q : ℝ)
    (rc : ColPlacement (staircaseBoard (m + 1))) :
    (staircaseSuccColEquiv m rc).numRooks = rc.numRooks ∧
    modShiftedColDecomp (staircaseSuccColEquiv m rc) = modStaircaseColDecomp rc ∧
    modPreWeightTotalWith 1 s h q (staircaseSuccColEquiv m rc) =
      modPreWeightTotalWith 1 s h q rc ∧
    preWeightTotalWith 1 s h q (staircaseSuccColEquiv m rc) = preWeightTotalWith 1 s h q rc := by
  let ψ := staircaseSuccColEquiv m rc
  have hrow_map : ∀ (c : Fin (shiftedStaircaseBoard m 1).numCols),
      (ψ c).map Fin.val = (rc (staircaseSuccEmbCol m c)).map Fin.val := fun c ↦ by
    cases hrc : rc (staircaseSuccEmbCol m c) <;>
      simp [ψ, staircaseSuccColEquiv, hrc]
  have hisSome : ∀ (c : Fin m),
      (ψ ⟨c.val, c.isLt⟩).isSome = (rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩).isSome := fun c ↦ by
    cases hrc : rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ <;>
      simp [ψ, staircaseSuccColEquiv, staircaseSuccEmbCol, hrc]
  have hnum : ψ.numRooks = rc.numRooks := by
    rw [ColPlacement.numRooks_def, ColPlacement.numRooks_def, Finset.card_filter,
      Finset.card_filter]
    have hs1 : (∑ c : Fin (shiftedStaircaseBoard m 1).numCols, if (ψ c).isSome then 1 else 0) =
        ∑ c : Fin m, if (ψ ⟨c.val, c.isLt⟩).isSome then 1 else 0 :=
      Fintype.sum_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    have hs2 : (∑ c : Fin (staircaseBoard (m + 1)).numCols, if (rc c).isSome then 1 else 0) =
        ∑ c : Fin (m + 1), if (rc ⟨c.val, c.isLt⟩).isSome then 1 else 0 :=
      Fintype.sum_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    rw [hs1, hs2, Fin.sum_univ_castSucc]
    have hlast : (rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩).isSome = false := by
      have hnone : rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩ = none :=
        staircaseSuccColEquiv_last_none m rc
      rw [hnone]
      rfl
    have hsum : (∑ c : Fin m, if (ψ ⟨c.val, c.isLt⟩).isSome then 1 else 0) =
        ∑ c : Fin m, if (rc ⟨c.castSucc.val, c.castSucc.isLt⟩).isSome then 1 else 0 :=
      Finset.sum_congr rfl fun c _ ↦ by rw [hisSome c]; rfl
    rw [hlast]
    simp [hsum]
  have hunc : ∀ c : Fin m,
      uncanceledCells ψ ⟨c.val, c.isLt⟩ =
        uncanceledCells rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ := fun c ↦ by
    rw [uncanceledCells_def, uncanceledCells_def]
    cases hrc : rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ with
    | none =>
      have hψ : ψ ⟨c.val, c.isLt⟩ = none := by
        simp [ψ, staircaseSuccColEquiv, staircaseSuccEmbCol, hrc]
      rw [hψ]
      change m - 1 - c.val + 1 = m + 1 - 1 - c.val
      have := c.isLt
      omega
    | some r₀ =>
      have hψ : ψ ⟨c.val, c.isLt⟩ = some ⟨r₀.val, by
          have hr : r₀.val < m + 1 - 1 - c.val := r₀.isLt
          change r₀.val < m - 1 - c.val + 1
          omega⟩ := by
        simp [ψ, staircaseSuccColEquiv, staircaseSuccEmbCol, hrc]
      rw [hψ]
  have hcrr : ∀ c : Fin m,
      colsRooksRight ψ ⟨c.val, c.isLt⟩ =
        colsRooksRight rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ := fun c ↦ by
    rw [colsRooksRight_def, colsRooksRight_def, Finset.card_filter, Finset.card_filter]
    have hs1 : (∑ c' : Fin (shiftedStaircaseBoard m 1).numCols,
          if (⟨c.val, c.isLt⟩ : Fin (shiftedStaircaseBoard m 1).numCols) < c' ∧
            (ψ c').isSome then 1 else 0) =
        ∑ c' : Fin m, if c < c' ∧ (ψ ⟨c'.val, c'.isLt⟩).isSome then 1 else 0 :=
      Fintype.sum_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    have hs2 : (∑ c' : Fin (staircaseBoard (m + 1)).numCols,
          if (⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ : Fin (staircaseBoard (m + 1)).numCols) < c' ∧
            (rc c').isSome then 1 else 0) =
        ∑ c' : Fin (m + 1), if c.castSucc < c' ∧ (rc ⟨c'.val, c'.isLt⟩).isSome then 1 else 0 :=
      Fintype.sum_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    rw [hs1, hs2, Fin.sum_univ_castSucc]
    have hlast : (rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩).isSome = false := by
      have hnone : rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩ = none :=
        staircaseSuccColEquiv_last_none m rc
      rw [hnone]
      rfl
    simp only [hlast, Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun c' _ ↦ by
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc, hisSome c']
  have hrr : ∀ (c : Fin m) (r : ℕ),
      rooksRight ψ ⟨c.val, c.isLt⟩ r =
        rooksRight rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ r := fun c r ↦ by
    rw [rooksRight_def, rooksRight_def, Finset.card_filter, Finset.card_filter]
    have hs1 : (∑ c' : Fin (shiftedStaircaseBoard m 1).numCols,
          if (⟨c.val, c.isLt⟩ : Fin (shiftedStaircaseBoard m 1).numCols) < c' ∧
            (ψ c').map Fin.val = some r then 1 else 0) =
        ∑ c' : Fin m, if c < c' ∧ (ψ ⟨c'.val, c'.isLt⟩).map Fin.val = some r then 1 else 0 :=
      Fintype.sum_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    have hs2 : (∑ c' : Fin (staircaseBoard (m + 1)).numCols,
          if (⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ : Fin (staircaseBoard (m + 1)).numCols) < c' ∧
            (rc c').map Fin.val = some r then 1 else 0) =
        ∑ c' : Fin (m + 1),
          if c.castSucc < c' ∧ (rc ⟨c'.val, c'.isLt⟩).map Fin.val = some r then 1 else 0 :=
      Fintype.sum_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    rw [hs1, hs2, Fin.sum_univ_castSucc]
    have hlast : (rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩).map Fin.val = none := by
      have hnone : rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩ = none :=
        staircaseSuccColEquiv_last_none m rc
      rw [hnone]
      rfl
    simp only [hlast, reduceCtorEq, and_false, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun c' _ ↦ by
      have hmap := hrow_map ⟨c'.val, c'.isLt⟩
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc]
      rw [hmap]
      rfl
  have hmod_col : ∀ c : Fin m,
      modPreWeightColWith 1 s h q ψ ⟨c.val, c.isLt⟩ =
        modPreWeightColWith 1 s h q rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ := by
    intro c
    have hcell : ∀ r, modPreWeightCellWith 1 s ψ ⟨c.val, c.isLt⟩ r =
        modPreWeightCellWith 1 s rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ r := fun r ↦ by
      rw [modPreWeightCellWith_def, modPreWeightCellWith_def, hcrr c]
    have hht : (shiftedStaircaseBoard m 1).colHeight ⟨c.val, c.isLt⟩ =
        (staircaseBoard (m + 1)).colHeight ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ := by
      change m - 1 - c.val + 1 = m + 1 - 1 - c.val
      have := c.isLt
      omega
    cases hrc : rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ with
    | none =>
      have hψ : ψ ⟨c.val, c.isLt⟩ = none := by
        simp [ψ, staircaseSuccColEquiv, staircaseSuccEmbCol, hrc]
      rw [modPreWeightColWith_none 1 s h q ψ hψ, modPreWeightColWith_none 1 s h q rc hrc]
      exact Fintype.prod_equiv (finCongr hht) _ _ fun r ↦ by simp [hcell]
    | some r₀ =>
      let r₀' : Fin ((shiftedStaircaseBoard m 1).colHeight ⟨c.val, c.isLt⟩) :=
        ⟨r₀.val, hht.symm ▸ r₀.isLt⟩
      have hψ : ψ ⟨c.val, c.isLt⟩ = some r₀' := by
        simp [ψ, staircaseSuccColEquiv, staircaseSuccEmbCol, hrc, r₀']
      rw [modPreWeightColWith_some 1 s h q ψ hψ, modPreWeightColWith_some 1 s h q rc hrc, hcell]
      congr 1
      exact Fintype.prod_equiv (finCongr hht) _ _ fun r ↦ by
        simp only [Fin.lt_def, Fin.val_cast, finCongr_apply, r₀']
        split_ifs <;> simp [hcell]
  have hpre_col : ∀ c : Fin m,
      preWeightColWith 1 s h q ψ ⟨c.val, c.isLt⟩ =
        preWeightColWith 1 s h q rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ := by
    intro c
    have hcell : ∀ r, preWeightCellWith 1 s ψ ⟨c.val, c.isLt⟩ r =
        preWeightCellWith 1 s rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ r := fun r ↦ by
      rw [preWeightCellWith_def, preWeightCellWith_def, hrr c r]
    have hht : (shiftedStaircaseBoard m 1).colHeight ⟨c.val, c.isLt⟩ =
        (staircaseBoard (m + 1)).colHeight ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ := by
      change m - 1 - c.val + 1 = m + 1 - 1 - c.val
      have := c.isLt
      omega
    cases hrc : rc ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩ with
    | none =>
      have hψ : ψ ⟨c.val, c.isLt⟩ = none := by
        simp [ψ, staircaseSuccColEquiv, staircaseSuccEmbCol, hrc]
      rw [preWeightColWith_none 1 s h q ψ hψ, preWeightColWith_none 1 s h q rc hrc]
      exact Fintype.prod_equiv (finCongr hht) _ _ fun r ↦ by simp [hcell]
    | some r₀ =>
      let r₀' : Fin ((shiftedStaircaseBoard m 1).colHeight ⟨c.val, c.isLt⟩) :=
        ⟨r₀.val, hht.symm ▸ r₀.isLt⟩
      have hψ : ψ ⟨c.val, c.isLt⟩ = some r₀' := by
        simp [ψ, staircaseSuccColEquiv, staircaseSuccEmbCol, hrc, r₀']
      rw [preWeightColWith_some 1 s h q ψ hψ, preWeightColWith_some 1 s h q rc hrc, hcell]
      congr 1
      exact Fintype.prod_equiv (finCongr hht) _ _ fun r ↦ by
        simp only [Fin.lt_def, Fin.val_cast, finCongr_apply, r₀']
        split_ifs <;> simp [hcell]
  refine ⟨hnum, ?_, ?_, ?_⟩
  · rw [modShiftedColDecomp_eq_iff, isModShiftedColDecomp_iff]
    have hspec := (isModStaircaseColDecomp_iff rc (modStaircaseColDecomp rc)).mp
      (modStaircaseColDecomp_spec rc)
    exact ⟨fun i hi ↦ by
        rw [hisSome i, hunc i]
        exact hspec.1 ⟨i.val, i.isLt⟩ hi,
      fun i hi ↦ by
        rw [hunc i]
        exact hspec.2 ⟨i.val, i.isLt⟩ hi⟩
  · rw [modPreWeightTotalWith_def, modPreWeightTotalWith_def]
    have hp1 : (∏ c : Fin (shiftedStaircaseBoard m 1).numCols, modPreWeightColWith 1 s h q ψ c) =
        ∏ c : Fin m, modPreWeightColWith 1 s h q ψ ⟨c.val, c.isLt⟩ :=
      Fintype.prod_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    have hp2 : (∏ c : Fin (staircaseBoard (m + 1)).numCols, modPreWeightColWith 1 s h q rc c) =
        ∏ c : Fin (m + 1), modPreWeightColWith 1 s h q rc ⟨c.val, c.isLt⟩ :=
      Fintype.prod_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    rw [hp1, hp2, Fin.prod_univ_castSucc]
    have hlast : modPreWeightColWith 1 s h q rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩ = 1 := by
      have hnone : rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩ = none :=
        staircaseSuccColEquiv_last_none m rc
      have h0 : (staircaseBoard (m + 1)).colHeight ⟨(Fin.last m).val, (Fin.last m).isLt⟩ = 0 := by
        change m + 1 - 1 - m = 0
        omega
      rw [modPreWeightColWith_none 1 s h q rc hnone]
      exact Finset.prod_eq_one fun r _ ↦ Fin.elim0 (Fin.cast h0 r)
    rw [hlast, mul_one]
    exact Finset.prod_congr rfl fun c _ ↦ hmod_col c
  · rw [preWeightTotalWith_def, preWeightTotalWith_def]
    have hp1 : (∏ c : Fin (shiftedStaircaseBoard m 1).numCols, preWeightColWith 1 s h q ψ c) =
        ∏ c : Fin m, preWeightColWith 1 s h q ψ ⟨c.val, c.isLt⟩ :=
      Fintype.prod_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    have hp2 : (∏ c : Fin (staircaseBoard (m + 1)).numCols, preWeightColWith 1 s h q rc c) =
        ∏ c : Fin (m + 1), preWeightColWith 1 s h q rc ⟨c.val, c.isLt⟩ :=
      Fintype.prod_equiv (finCongr rfl) _ _ fun _ ↦ rfl
    rw [hp1, hp2, Fin.prod_univ_castSucc]
    have hlast : preWeightColWith 1 s h q rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩ = 1 := by
      have hnone : rc ⟨(Fin.last m).val, (Fin.last m).isLt⟩ = none :=
        staircaseSuccColEquiv_last_none m rc
      have h0 : (staircaseBoard (m + 1)).colHeight ⟨(Fin.last m).val, (Fin.last m).isLt⟩ = 0 := by
        change m + 1 - 1 - m = 0
        omega
      rw [preWeightColWith_none 1 s h q rc hnone]
      exact Finset.prod_eq_one fun r _ ↦ Fin.elim0 (Fin.cast h0 r)
    rw [hlast, mul_one]
    exact Finset.prod_congr rfl fun c _ ↦ hpre_col c

/-- Equivalence between `realRookNumber (staircaseBoard (m + 1))` and
`realRookNumberWith 1 (shiftedStaircaseBoard m 1)` obtained by dropping the rightmost zero-height
column of `staircaseBoard (m + 1)`. -/
theorem realRookNumber_staircase_succ_eq_shifted (m : ℕ) (s h q : ℝ) (k : ℕ) :
    realRookNumber (staircaseBoard (m + 1)) s h q k =
      realRookNumberWith 1 (shiftedStaircaseBoard m 1) s h q k := by
  rw [realRookNumber_def, realRookNumberWith_def, realRookNumberWith_def, Finset.sum_filter,
    Finset.sum_filter]
  symm
  exact (Fintype.sum_equiv (staircaseSuccColEquiv m) _ _ fun rc ↦ by
    obtain ⟨h1, _, _, h4⟩ := staircaseSuccColEquiv_props m s h q rc
    rw [h1, h4]).symm

/-- Fiber-sum identity for the modified pre-weight staircase column decomposition on
`staircaseBoard n` (`0 < q`, `1 ≤ n`, `1 ≤ k ≤ n`, `r ≤ n - 1`). -/
theorem sum_modWeight_staircaseColDecomp_eq (s h : ℝ) {q : ℝ} (hq : 0 < q)
    {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hr : r ≤ n - 1) :
    (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement (staircaseBoard n) ↦
        rc.numRooks = n - k ∧ (modStaircaseColDecomp rc).card = n - r - 1),
      modPreWeightTotalWith 1 s h q rc) =
      h ^ (n - r - 1) * q ^ (r : ℝ) * QAnalogue.qBinom (q ^ s) (n - 1) r *
        realGenQStirlingSecond s h q r (k - 1) *
        ∏ i ∈ Finset.range (n - r - 1), qIntReal q (1 + s * (i : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel] at hr ⊢
  rw [show m + 1 - r - 1 = m - r by omega, Finset.sum_filter,
    Fintype.sum_equiv (staircaseSuccColEquiv m) _
      (fun ψ ↦ if ψ.numRooks = m + 1 - k ∧ (modShiftedColDecomp ψ).card = m - r
        then modPreWeightTotalWith 1 s h q ψ else 0)
      (fun rc ↦ by
        obtain ⟨h1, h2, h3, _⟩ := staircaseSuccColEquiv_props m s h q rc
        rw [h1, h2, h3]),
    ← Finset.sum_filter, sum_modWeight_shiftedColDecomp_eq m 1 s h hq (m + 1 - k) hr]
  rcases le_or_gt (k - 1) r with hkr | hrk
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - r ≤ m + 1 - k) h, mul_one,
      show m + 1 - k - (m - r) = r - (k - 1) by omega,
      ← realGenQStirlingSecond_eq_staircase_rookNumber s h q hkr]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ (m - r ≤ m + 1 - k)),
      realGenQStirlingSecond_of_lt s h q hrk]
    ring

end RealStaircaseBridge

section RealFirstIdentity

/-- Staircase recurrence for real-parameter generalized $q$-Stirling numbers of the second kind
(Theorem 16, Eq. (35), extended to `s : ℝ` with `0 < q`, `1 ≤ n`, `1 ≤ k`). -/
theorem realGenQStirlingSecond_ssum (s h : ℝ) {q : ℝ} (hq : 0 < q)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    realGenQStirlingSecond s h q n k = ∑ r ∈ Finset.Icc (k - 1) (n - 1),
      h ^ (n - r - 1) * q ^ (r : ℝ) * QAnalogue.qBinom (q ^ s) (n - 1) r *
        realGenQStirlingSecond s h q r (k - 1) *
        ∏ i ∈ Finset.range (n - r - 1), qIntReal q (1 + s * (i : ℝ)) := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [realGenQStirlingSecond_of_lt s h q hnk,
      Finset.Icc_eq_empty (by omega : ¬ (k - 1 ≤ n - 1)), Finset.sum_empty]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [realGenQStirlingSecond_eq_staircase_rookNumber s h q hkn,
      realRookNumber_staircase_succ_eq_shifted,
      realRookNumberWith_shifted_eq_sum m 1 s h hq (m + 1 - k)]
    simp only [Nat.add_sub_cancel, show m - (m + 1 - k) = k - 1 by omega]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
    rw [show m + 1 - r - 1 = m - r by omega, mul_one,
      show m + 1 - k - (m - r) = r - (k - 1) by omega,
      ← realGenQStirlingSecond_eq_staircase_rookNumber s h q hr1]

/-- Staircase recurrence for real-parameter generalized $q$-Bell polynomials
(Corollary 19, second identity, extended to `s : ℝ` with `0 < q` and `1 ≤ n`). -/
theorem realGenQBellPoly_bsum (s h : ℝ) {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    realGenQBellPoly s h q n x = ∑ r ∈ Finset.range n,
      h ^ (n - r - 1) * q ^ (r : ℝ) * QAnalogue.qBinom (q ^ s) (n - 1) r *
        realGenQBellPoly s h q r x * x *
        ∏ i ∈ Finset.range (n - r - 1), qIntReal q (1 + s * (i : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [realGenQBellPoly_succ_eq_sum_Icc]
  have hswap : (∑ k ∈ Finset.Icc 1 (m + 1), realGenQStirlingSecond s h q (m + 1) k * x ^ k) =
      ∑ k ∈ Finset.Icc 1 (m + 1), ∑ r ∈ Finset.range (m + 1),
        (h ^ (m - r) * q ^ (r : ℝ) * QAnalogue.qBinom (q ^ s) m r *
          (realGenQStirlingSecond s h q r (k - 1) * x ^ (k - 1)) * x *
          ∏ i ∈ Finset.range (m - r), qIntReal q (1 + s * (i : ℝ))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [realGenQStirlingSecond_ssum s h hq (Nat.succ_pos m) hk1, Finset.sum_mul]
    simp only [Nat.succ_sub_one, Nat.sub_right_comm _ _ 1]
    have hpow : x ^ k = x ^ (k - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have hmul : (∑ r ∈ Finset.Icc (k - 1) m,
        h ^ (m - r) * q ^ (r : ℝ) * QAnalogue.qBinom (q ^ s) m r *
          realGenQStirlingSecond s h q r (k - 1) *
          (∏ i ∈ Finset.range (m - r), qIntReal q (1 + s * (i : ℝ))) * x ^ k) =
        ∑ r ∈ Finset.Icc (k - 1) m,
          h ^ (m - r) * q ^ (r : ℝ) * QAnalogue.qBinom (q ^ s) m r *
            (realGenQStirlingSecond s h q r (k - 1) * x ^ (k - 1)) * x *
            ∏ i ∈ Finset.range (m - r), qIntReal q (1 + s * (i : ℝ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hpow]
      ring
    rw [hmul]
    exact Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr
        (by have := (Finset.mem_Icc.mp hr).2; omega))
      fun r hr hnot ↦ by
        have := Finset.mem_range.mp hr
        rw [Finset.mem_Icc] at hnot
        rw [realGenQStirlingSecond_of_lt s h q (by omega : r < k - 1)]
        ring
  rw [hswap, Finset.sum_comm]
  simp only [Nat.sub_right_comm _ _ 1, Nat.add_sub_cancel_right]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsum_k : (∑ k ∈ Finset.Icc 1 (m + 1),
      realGenQStirlingSecond s h q r (k - 1) * x ^ (k - 1)) = realGenQBellPoly s h q r x := by
    trans ∑ j ∈ Finset.range (m + 1), realGenQStirlingSecond s h q r j * x ^ j
    · exact Finset.sum_nbij (fun k ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun a ha b hb heq ↦ by
          have := Finset.mem_Icc.mp ha
          have := Finset.mem_Icc.mp hb
          dsimp only at heq
          omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hj; omega⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [realGenQBellPoly_apply]
      symm
      exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrm)) fun j hj hnot ↦ by
        have := Finset.mem_range.mp hj
        have := Finset.mem_range.mpr.mt hnot
        rw [realGenQStirlingSecond_of_lt s h q (by omega : r < j), zero_mul]
  rw [← hsum_k]
  simp only [Finset.sum_mul, Finset.mul_sum]

/-- Staircase recurrence for real-parameter generalized $q$-Bell numbers
(Theorem 16, Eq. (36), extended to `s : ℝ` with `0 < q` and `1 ≤ n`). -/
theorem realGenQBell_bsum (s h : ℝ) {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) :
    realGenQBell s h q n = ∑ r ∈ Finset.range n,
      h ^ (n - r - 1) * q ^ (r : ℝ) * QAnalogue.qBinom (q ^ s) (n - 1) r *
        realGenQBell s h q r *
        ∏ i ∈ Finset.range (n - r - 1), qIntReal q (1 + s * (i : ℝ)) := by
  simpa [realGenQBell_def] using realGenQBellPoly_bsum s h hq hn 1

/-- Specialization of `realGenQBell_bsum` at `q = 1` for arbitrary `s : ℝ` and `1 ≤ n`. -/
theorem realGenQBell_one_bsum (s h : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    realGenQBell s h 1 n = ∑ r ∈ Finset.range n,
      h ^ (n - r - 1) * ((n - 1).choose r : ℝ) * realGenQBell s h 1 r *
        ∏ i ∈ Finset.range (n - r - 1), (1 + s * (i : ℝ)) := by
  rw [realGenQBell_bsum s h zero_lt_one hn]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [QAnalogue.qBinom_one_left]

/-- Sharpness of the `1 ≤ n` hypothesis in `realGenQBell_bsum`: at `n = 0`, `realGenQBell s h q 0 =
1`, whereas the sum over `Finset.range 0` vanishes. -/
theorem realGenQBell_bsum_zero_counterexample (s h q : ℝ) :
    realGenQBell s h q 0 ≠ ∑ r ∈ Finset.range 0,
      h ^ (0 - r - 1) * q ^ (r : ℝ) * QAnalogue.qBinom (q ^ s) (0 - 1) r *
        realGenQBell s h q r *
        ∏ i ∈ Finset.range (0 - r - 1), qIntReal q (1 + s * (i : ℝ)) := by
  simp

end RealFirstIdentity

section RealSecondIdentity

private lemma realRookNumberWith_shifted_zero (α s h : ℝ) {q : ℝ} (hq : 0 < q) (d : ℕ) :
    realRookNumberWith α (shiftedStaircaseBoard 0 1) s h q d = if d = 0 then 1 else 0 := by
  rcases d with _ | d
  · have h0 : realRookNumber (staircaseBoard 0) s h q 0 = 1 := by
      simpa using (realGenQStirlingSecond_eq_staircase_rookNumber s h q (le_refl 0)).symm
    rw [realRookNumberWith_shifted_eq_sum 0 α s h hq 0]
    simp [h0]
  · simp [realRookNumberWith_eq_zero_of_numCols_lt α (shiftedStaircaseBoard 0 1) s h q
      (Nat.succ_pos d)]

private lemma staircaseBoard_succ_eq_cons_real (N : ℕ) :
    staircaseBoard (N + 1) = FerrersBoard.cons N (staircaseBoard N)
      (fun _ ↦ by simp [staircaseBoard]; omega) :=
  FerrersBoard.ext_of_eq rfl (Fin.cases rfl fun c ↦ by
    change N + 1 - 1 - (c.val + 1) = N - 1 - c.val
    omega)

private lemma shiftedStaircaseBoard_one_succ_eq_cons (n : ℕ) :
    shiftedStaircaseBoard (n + 1) 1 = FerrersBoard.cons (n + 1) (shiftedStaircaseBoard n 1)
      (fun _ ↦ by simp [shiftedStaircaseBoard]; omega) :=
  FerrersBoard.ext_of_eq rfl (Fin.cases rfl fun c ↦ by
    change (n + 1 - 1 - (c.val + 1)) + 1 = (n - 1 - c.val) + 1
    omega)

private lemma realRookNumber_staircase_add_eq_sum_range (n m : ℕ) (s h : ℝ) {q : ℝ} (hq : 0 < q)
    (t : ℕ) : realRookNumber (staircaseBoard (n + m)) s h q t =
      ∑ p ∈ Finset.range (m + 1), if p ≤ t then realRookNumber (staircaseBoard m) s h q p *
        realRookNumberWith ((m : ℝ) + (p : ℝ) * (s - 1))
          (shiftedStaircaseBoard n 1) s h q (t - p) else 0 := by
  induction n generalizing t with
  | zero =>
    rw [Nat.zero_add]
    rcases le_or_gt t m with htm | hmt
    · symm
      refine (Finset.sum_eq_single t (fun p _ hne ↦ by
            split_ifs with hpt
            · simp [realRookNumberWith_shifted_zero _ s h hq, show t - p ≠ 0 by omega]
            · rfl)
          (fun ht ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le htm)) ht)).trans ?_
      simp [realRookNumberWith_shifted_zero _ s h hq]
    · rw [realRookNumber_eq_zero_of_numCols_lt (staircaseBoard m) s h q hmt]
      symm
      exact Finset.sum_eq_zero fun p hp ↦ by
        have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        split_ifs with hpt
        · simp [realRookNumberWith_shifted_zero _ s h hq, show t - p ≠ 0 by omega]
        · rfl
  | succ n ih =>
    rw [Nat.succ_add, staircaseBoard_succ_eq_cons_real (n + m)]
    rcases t with _ | k
    · rw [realRookNumber_cons_zero (n + m) _ _ s h hq, ih 0]
      symm
      rw [Finset.sum_eq_single 0 (fun _ _ hp0 ↦ by simp [hp0]) (by simp),
        Finset.sum_eq_single 0 (fun _ _ hp0 ↦ by simp [hp0]) (by simp)]
      simp only [le_refl, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero,
        shiftedStaircaseBoard_one_succ_eq_cons n,
        realRookNumberWith_cons_zero (m : ℝ) (Nat.succ_pos n) _ _ s h hq]
      have hexp : ((n + 1 : ℕ) : ℝ) + (m : ℝ) - 1 = ((n + m : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp]
      ring
    · rw [realRookNumber_cons_succ (n + m) _ _ s h hq, ih (k + 1), ih k,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases lt_trichotomy p (k + 1) with hlt | heq | hgt
      · have hpk : p ≤ k := Nat.lt_succ_iff.mp hlt
        simp only [le_of_lt hlt, hpk, ↓reduceIte, show k + 1 - p = (k - p) + 1 by omega]
        rw [shiftedStaircaseBoard_one_succ_eq_cons n,
          realRookNumberWith_cons_succ _ (Nat.succ_pos n) _ _ s h hq]
        have hexp1 : ((n + m : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) * (s - 1) =
            ((n + 1 : ℕ) : ℝ) + ((m : ℝ) + (p : ℝ) * (s - 1)) - 1 +
              ((k - p + 1 : ℕ) : ℝ) * (s - 1) := by
          push_cast [Nat.cast_sub hpk]
          ring
        have hexp2 : ((n + m : ℕ) : ℝ) + (k : ℝ) * (s - 1) =
            ((n + 1 : ℕ) : ℝ) + ((m : ℝ) + (p : ℝ) * (s - 1)) - 1 +
              ((k - p : ℕ) : ℝ) * (s - 1) := by
          push_cast [Nat.cast_sub hpk]
          ring
        rw [hexp1, hexp2]
        ring
      · subst heq
        simp only [le_refl, ↓reduceIte, show ¬ (k + 1 ≤ k) by omega, mul_zero, add_zero,
          Nat.sub_self, shiftedStaircaseBoard_one_succ_eq_cons n,
          realRookNumberWith_cons_zero _ (Nat.succ_pos n) _ _ s h hq]
        have hexp : ((n + m : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) * (s - 1) =
            ((n + 1 : ℕ) : ℝ) + ((m : ℝ) + ((k + 1 : ℕ) : ℝ) * (s - 1)) - 1 := by
          push_cast
          ring
        rw [hexp]
        ring
      · simp [not_le_of_gt hgt, show ¬ (p ≤ k) by omega]

/-- Column-split identity for pre-weight rook numbers on `staircaseBoard (n + m)` when `0 < q`,
splitting `t` rooks into `p` rooks in the rightmost `m` columns (`staircaseBoard m`) and `t - p`
rooks in the leftmost `n` columns (`shiftedStaircaseBoard n 1` with bottom-cell pre-weight
`m + p * (s - 1)`). -/
theorem realRookNumber_staircase_add_eq_sum (n m : ℕ) (s h : ℝ) {q : ℝ} (hq : 0 < q) (t : ℕ) :
    realRookNumber (staircaseBoard (n + m)) s h q t =
      ∑ p ∈ Finset.range (min m t + 1), realRookNumber (staircaseBoard m) s h q p *
        realRookNumberWith ((m : ℝ) + (p : ℝ) * (s - 1))
          (shiftedStaircaseBoard n 1) s h q (t - p) := by
  rw [realRookNumber_staircase_add_eq_sum_range n m s h hq t]
  symm
  refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans (Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left m t))) fun p hp hnot ↦ ?_)
  · simp [(Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)).trans (Nat.min_le_right m t)]
  · have := Finset.mem_range.mp hp
    have := Finset.mem_range.mpr.mt hnot
    simp [show ¬ p ≤ t by omega]

/-- Addition identity for real-parameter generalized $q$-Stirling numbers of the second kind
(Theorem 18, Eq. (37), extended to `s : ℝ` with `0 < q`). -/
theorem realGenQStirlingSecond_add_left (s h : ℝ) {q : ℝ} (hq : 0 < q) (n m k : ℕ) :
    realGenQStirlingSecond s h q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        h ^ (n - r) * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
          QAnalogue.qBinom (q ^ s) n r * realGenQStirlingSecond s h q m j *
          (if j ≤ k then realGenQStirlingSecond s h q r (k - j) else 0) *
          ∏ i ∈ Finset.range (n - r),
            qIntReal q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ)) := by
  rcases lt_or_ge (n + m) k with hlt | hle
  · rw [realGenQStirlingSecond_of_lt s h q hlt]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have := Finset.mem_range.mp hr
    have := Finset.mem_range.mp hj
    split_ifs with hjk
    · rw [realGenQStirlingSecond_of_lt s h q (by omega : r < k - j)]
      ring
    · ring
  · rw [realGenQStirlingSecond_eq_staircase_rookNumber s h q hle,
      realRookNumber_staircase_add_eq_sum_range n m s h hq, Finset.sum_comm]
    trans ∑ j ∈ Finset.range (m + 1),
      if m - j ≤ n + m - k then realRookNumber (staircaseBoard m) s h q (m - j) *
        realRookNumberWith ((j : ℝ) * (1 - s) + s * (m : ℝ)) (shiftedStaircaseBoard n 1) s h q
          (n + m - k - (m - j))
      else 0
    · refine Finset.sum_nbij (fun p ↦ m - p)
        (fun p hp ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega))
        (fun a ha b hb heq ↦ by
          have := Finset.mem_range.mp ha
          have := Finset.mem_range.mp hb
          dsimp only at heq
          omega)
        (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; dsimp only; omega⟩)
        fun p hp ↦ ?_
      have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hα : (m : ℝ) + (p : ℝ) * (s - 1) =
          ((m - p : ℕ) : ℝ) * (1 - s) + s * (m : ℝ) := by
        rw [Nat.cast_sub hpm]
        ring
      rw [hα, show m - (m - p) = p by omega]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← realGenQStirlingSecond_eq_staircase_rookNumber s h q hjm]
      rcases lt_or_ge k j with hkj | hjk
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - j ≤ n + m - k) h,
          realRookNumberWith_eq_zero_of_numCols_lt _ (shiftedStaircaseBoard n 1) s h q
            (by change n < _; omega), mul_zero]
        symm
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hkj)]
        ring
      · simp only [hjk, ↓reduceIte]
        rcases lt_or_ge n (k - j) with hnkj | hkjn
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ m - j ≤ n + m - k)]
          symm
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          rw [realGenQStirlingSecond_of_lt s h q
            (by have := Finset.mem_range.mp hr; omega : r < k - j)]
          ring
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : m - j ≤ n + m - k) h,
            show n + m - k - (m - j) = n - (k - j) by omega,
            realRookNumberWith_shifted_eq_sum n ((j : ℝ) * (1 - s) + s * (m : ℝ)) s h hq
              (n - (k - j)),
            Finset.mul_sum, show n - (n - (k - j)) = k - j by omega]
          refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans
            (Finset.sum_subset (fun r hr ↦ Finset.mem_range.mpr (by
              have := (Finset.mem_Icc.mp hr).2; omega)) fun r hr hnot ↦ ?_)
          · obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
            rw [show n - (k - j) - (n - r) = r - (k - j) by omega,
              ← realGenQStirlingSecond_eq_staircase_rookNumber s h q hr1]
            ring
          · have := Finset.mem_range.mp hr
            rw [Finset.mem_Icc] at hnot
            rw [realGenQStirlingSecond_of_lt s h q (by omega : r < k - j)]
            ring

/-- Unconditional summand form of `realGenQStirlingSecond_add_left` when `m ≤ k`. -/
theorem realGenQStirlingSecond_add_left_of_le (s h : ℝ) {q : ℝ} (hq : 0 < q) (n : ℕ)
    {m k : ℕ} (hmk : m ≤ k) : realGenQStirlingSecond s h q (n + m) k =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        h ^ (n - r) * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
          QAnalogue.qBinom (q ^ s) n r * realGenQStirlingSecond s h q m j *
          realGenQStirlingSecond s h q r (k - j) *
          ∏ i ∈ Finset.range (n - r),
            qIntReal q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ)) := by
  rw [realGenQStirlingSecond_add_left s h hq]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j hj ↦ by
    simp [(Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hmk]

/-- Addition identity for real-parameter generalized $q$-Bell polynomials
(Corollary 19, first identity, extended to `s : ℝ` with `0 < q`). -/
theorem realGenQBellPoly_add (s h : ℝ) {q : ℝ} (hq : 0 < q) (n m : ℕ) (x : ℝ) :
    realGenQBellPoly s h q (n + m) x =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        h ^ (n - r) * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
          QAnalogue.qBinom (q ^ s) n r * realGenQStirlingSecond s h q m j *
          realGenQBellPoly s h q r x * x ^ j *
          ∏ i ∈ Finset.range (n - r),
            qIntReal q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ)) := by
  rw [realGenQBellPoly_def]
  simp_rw [realGenQStirlingSecond_add_left s h hq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsum_k : (∑ k ∈ Finset.range (n + m + 1),
      (if j ≤ k then realGenQStirlingSecond s h q r (k - j) else 0) * x ^ k) =
      realGenQBellPoly s h q r x * x ^ j := by
    have hshift : (∑ k ∈ Finset.range (n + m + 1),
          (if j ≤ k then realGenQStirlingSecond s h q r (k - j) else 0) * x ^ k) =
        ∑ t ∈ Finset.range (n + m + 1 - j),
          (realGenQStirlingSecond s h q r t * x ^ t) * x ^ j := by
      have hlen : n + m + 1 = j + (n + m + 1 - j) := by omega
      conv_lhs => rw [hlen, Finset.sum_range_add]
      rw [Finset.sum_eq_zero (fun k hk ↦ by
          simp [not_le_of_gt (Finset.mem_range.mp hk)]), zero_add]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, Nat.add_sub_cancel_left, pow_add]
      ring
    rw [hshift, ← Finset.sum_mul, realGenQBellPoly_def]
    congr 1
    symm
    exact Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ n + m + 1 - j)) fun t ht hnot ↦
      by
        have ht1 := Finset.mem_range.mp ht
        have ht2 := Finset.mem_range.mpr.mt hnot
        rw [realGenQStirlingSecond_of_lt s h q (by omega : r < t), zero_mul]
  have hfactor : ∀ k ∈ Finset.range (n + m + 1),
      h ^ (n - r) * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
        QAnalogue.qBinom (q ^ s) n r * realGenQStirlingSecond s h q m j *
        (if j ≤ k then realGenQStirlingSecond s h q r (k - j) else 0) *
        (∏ i ∈ Finset.range (n - r),
          qIntReal q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ))) * x ^ k =
      (h ^ (n - r) * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
        QAnalogue.qBinom (q ^ s) n r * realGenQStirlingSecond s h q m j *
        ∏ i ∈ Finset.range (n - r),
          qIntReal q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ))) *
        ((if j ≤ k then realGenQStirlingSecond s h q r (k - j) else 0) * x ^ k) := by
    intro k _
    ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, hsum_k]
  ring

/-- Addition identity for real-parameter generalized $q$-Bell numbers
(Theorem 18, Eq. (38), extended to `s : ℝ` with `0 < q`). -/
theorem realGenQBell_add (s h : ℝ) {q : ℝ} (hq : 0 < q) (n m : ℕ) :
    realGenQBell s h q (n + m) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        h ^ (n - r) * q ^ ((r : ℝ) * ((j : ℝ) * (1 - s) + s * (m : ℝ))) *
          QAnalogue.qBinom (q ^ s) n r * realGenQStirlingSecond s h q m j *
          realGenQBell s h q r *
          ∏ i ∈ Finset.range (n - r),
            qIntReal q ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ)) := by
  simpa [realGenQBell_def] using realGenQBellPoly_add s h hq n m 1

/-- Specialization of `realGenQBell_add` at `q = 1` for arbitrary `s : ℝ`. -/
theorem realGenQBell_one_add (s h : ℝ) (n m : ℕ) :
    realGenQBell s h 1 (n + m) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        h ^ (n - r) * (n.choose r : ℝ) * realGenQStirlingSecond s h 1 m j *
          realGenQBell s h 1 r *
          ∏ i ∈ Finset.range (n - r), ((j : ℝ) * (1 - s) + s * (m : ℝ) + s * (i : ℝ)) := by
  rw [realGenQBell_add s h zero_lt_one n m]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [QAnalogue.qBinom_one_left]

/-- Repaired real $q$-Spivey polynomial identity at `(s, h) = (0, 1)` for `0 < q`. -/
theorem realGenQBellPoly_zero_one_spivey {q : ℝ} (hq : 0 < q) (n m : ℕ) (x : ℝ) :
    realGenQBellPoly 0 1 q (n + m) x =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        q ^ ((r * j : ℕ) : ℝ) * (n.choose r : ℝ) * QAnalogue.qStirlingSecond q m j *
          realGenQBellPoly 0 1 q r x * x ^ j * qIntReal q (j : ℝ) ^ (n - r) := by
  rw [realGenQBellPoly_add 0 1 hq n m x]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_zero.symm, realGenQStirlingSecond_natCast_eq 0 1 hq m j,
    genQStirlingSecond_zero_left_one_eq_qStirlingSecond]
  simp [mul_assoc]

/-- Repaired real $q$-Spivey Bell-number identity at `(s, h) = (0, 1)` for `0 < q`. -/
theorem realGenQBell_zero_one_spivey {q : ℝ} (hq : 0 < q) (n m : ℕ) :
    realGenQBell 0 1 q (n + m) =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        q ^ ((r * j : ℕ) : ℝ) * (n.choose r : ℝ) * QAnalogue.qStirlingSecond q m j *
          realGenQBell 0 1 q r * qIntReal q (j : ℝ) ^ (n - r) := by
  simpa [realGenQBell_def] using realGenQBellPoly_zero_one_spivey hq n m 1

/-- Concrete non-integer parameter sanity check: at `(s, h, q) = (1/2, 1, 1)` and `(n, m) = (1, 2)`,
both sides of `realGenQBell_one_add` agree and evaluate to `11 / 2`. -/
theorem realGenQBell_half_one_add_sanity :
    realGenQBell (1 / 2 : ℝ) 1 1 (1 + 2) = 11 / 2 ∧
      (∑ r ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (2 + 1),
        (1 : ℝ) ^ (1 - r) * (Nat.choose 1 r : ℝ) *
          realGenQStirlingSecond (1 / 2 : ℝ) 1 1 2 j *
          realGenQBell (1 / 2 : ℝ) 1 1 r *
          ∏ i ∈ Finset.range (1 - r),
            ((j : ℝ) * (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * (2 : ℝ) + (1 / 2 : ℝ) * (i : ℝ))) =
        11 / 2 := by
  have hs10 : realGenQStirlingSecond (1 / 2 : ℝ) 1 1 1 0 = 0 :=
    realGenQStirlingSecond_succ_zero _ _ _ 0
  have hs11 : realGenQStirlingSecond (1 / 2 : ℝ) 1 1 1 1 = 1 := by
    simp
  have hs20 : realGenQStirlingSecond (1 / 2 : ℝ) 1 1 2 0 = 0 :=
    realGenQStirlingSecond_succ_zero _ _ _ 1
  have hs21 : realGenQStirlingSecond (1 / 2 : ℝ) 1 1 2 1 = 1 := by
    rw [realGenQStirlingSecond_succ_succ (1 / 2 : ℝ) 1 zero_lt_one 1 0, hs10, hs11]
    norm_num
  have hs22 : realGenQStirlingSecond (1 / 2 : ℝ) 1 1 2 2 = 1 := by
    simp
  have hs30 : realGenQStirlingSecond (1 / 2 : ℝ) 1 1 3 0 = 0 :=
    realGenQStirlingSecond_succ_zero _ _ _ 2
  have hs31 : realGenQStirlingSecond (1 / 2 : ℝ) 1 1 3 1 = 3 / 2 := by
    rw [realGenQStirlingSecond_succ_succ (1 / 2 : ℝ) 1 zero_lt_one 2 0, hs20, hs21]
    norm_num
  have hs32 : realGenQStirlingSecond (1 / 2 : ℝ) 1 1 3 2 = 3 := by
    rw [realGenQStirlingSecond_succ_succ (1 / 2 : ℝ) 1 zero_lt_one 2 1, hs21, hs22]
    norm_num
  have hs33 : realGenQStirlingSecond (1 / 2 : ℝ) 1 1 3 3 = 1 := by
    simp
  have hb3 : realGenQBell (1 / 2 : ℝ) 1 1 (1 + 2) = 11 / 2 := by
    rw [show (1 + 2 : ℕ) = 3 from rfl, realGenQBell_eq_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hs30, hs31, hs32, hs33]
    norm_num
  exact ⟨hb3, (realGenQBell_one_add (1 / 2 : ℝ) 1 1 2).symm.trans hb3⟩

end RealSecondIdentity

end Papers.arxiv_1407_3343

end
