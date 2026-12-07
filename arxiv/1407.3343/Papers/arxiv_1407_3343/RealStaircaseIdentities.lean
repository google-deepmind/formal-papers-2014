module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto B. Corcino, Richell O. Celeste,
   Ken Joffaniel M. Gonzales, "Generalized $q$-Stirling numbers and normal ordering",
   arXiv:1407.3343v7, https://arxiv.org/abs/1407.3343v7. Original paper copyright (c) 2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1407_3343.RealBellExtension

import Mathlib.Order.Hom.Set
import Mathlib.Tactic

/-!
# Real-Parameter Modified Pre-Weight Column Decompositions and Shifted-Staircase Fiber Sum

This module extends the staircase column decompositions (Lemma 15 and Lemma 17) and
shifted-staircase fiber-sum decomposition to arbitrary real parameters $s \in \mathbb{R}$
($0 < q$) via the modified pre-weight model $C^\#_k$, following Section 5 of Corcino, Celeste, and
Gonzales (`arXiv:1407.3343v7`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1407_3343.uncanceledCells`,
  `Papers.arxiv_1407_3343.IsModStaircaseColDecomp`,
  `Papers.arxiv_1407_3343.existsUnique_modStaircaseColDecomp`,
  `Papers.arxiv_1407_3343.modStaircaseColDecomp`,
  `Papers.arxiv_1407_3343.IsModShiftedColDecomp`,
  `Papers.arxiv_1407_3343.existsUnique_modShiftedColDecomp`,
  `Papers.arxiv_1407_3343.modShiftedColDecomp`: modified pre-weight column decompositions on
  $J_n$ and $J'_{n, \alpha}$.
- `Papers.arxiv_1407_3343.sum_modWeight_shiftedColDecomp_subset`,
  `Papers.arxiv_1407_3343.sum_modWeight_shiftedColDecomp_eq`,
  `Papers.arxiv_1407_3343.modRealRookNumberWith_shifted_eq_sum`,
  `Papers.arxiv_1407_3343.realRookNumberWith_shifted_eq_sum`: fiber-sum decomposition of the
  modified and standard pre-weight rook numbers on $J'_{n, \alpha}$ for all $\alpha, s, h \in
  \mathbb{R}$ and $0 < q$.

## Source correspondence

- `main.tex` (`arXiv:1407.3343v7`), Section 5 (lines 551--566),
  extending Section 4 (Lemma 15 and Lemma 17, lines 451, 508).

## Formalization Notes

None (see `RealBellStaircaseIdentities.lean` for the Section 4--5 $n = 0$ and notation notes).
-/

public section

namespace Papers.arxiv_1407_3343

section ModifiedColumnDecompositions

/-- Number of uncanceled cells not containing a rook in column `c` of a column placement `rc`:
all `B.colHeight c` cells when column `c` is empty, and the `r₀.val` cells strictly below `r₀`
when column `c` has a rook at row `r₀`. -/
def uncanceledCells {B : FerrersBoard} (rc : ColPlacement B) (c : Fin B.numCols) : ℕ :=
  match rc c with
  | none => B.colHeight c
  | some r₀ => r₀.val

/-- Explicit unfolding of `uncanceledCells`. -/
lemma uncanceledCells_def {B : FerrersBoard} (rc : ColPlacement B) (c : Fin B.numCols) :
    uncanceledCells rc c =
      match rc c with
      | none => B.colHeight c
      | some r₀ => r₀.val := by
  rfl

/-- Evaluation of `uncanceledCells` when column `c` has no rook. -/
@[simp, grind =]
lemma uncanceledCells_none {B : FerrersBoard} (rc : ColPlacement B) {c : Fin B.numCols}
    (hrc : rc c = none) : uncanceledCells rc c = B.colHeight c := by
  rw [uncanceledCells_def, hrc]

/-- Evaluation of `uncanceledCells` when column `c` has a rook in row `r₀`. -/
lemma uncanceledCells_some {B : FerrersBoard} (rc : ColPlacement B) {c : Fin B.numCols}
    {r₀ : Fin (B.colHeight c)} (hrc : rc c = some r₀) : uncanceledCells rc c = r₀.val := by
  rw [uncanceledCells_def, hrc]

private def modGreedyColSetAux (m : ℕ) (isRook : Fin m → Bool) (u : Fin m → ℕ) :
    ℕ → Finset (Fin m)
  | 0 => ∅
  | k + 1 =>
      let C := modGreedyColSetAux m isRook u k
      if hk : k < m then
        let i : Fin m := ⟨m - 1 - k, by omega⟩
        if isRook i = true ∧ u i < 1 + (C.filter (i < ·)).card then insert i C else C
      else C

private lemma existsUnique_modGreedyColSet {m : ℕ} (isRook : Fin m → Bool) (u : Fin m → ℕ)
    (hnone : ∀ i : Fin m, isRook i = false →
      ∀ t ≤ (Finset.univ.filter fun j : Fin m ↦ i < j ∧ isRook j = true).card, 1 + t ≤ u i) :
    ∃! C : Finset (Fin m),
      (∀ i ∈ C, isRook i = true ∧ u i < 1 + (C.filter (i < ·)).card) ∧
      (∀ i : Fin m, i ∉ C → 1 + (C.filter (i < ·)).card ≤ u i) := by
  have hstep : ∀ k ≤ m,
      let C := modGreedyColSetAux m isRook u k
      (∀ j ∈ C, m - k ≤ j.val ∧ isRook j = true) ∧
      (∀ i : Fin m, m - k ≤ i.val →
        (i ∈ C → isRook i = true ∧ u i < 1 + (C.filter (i < ·)).card) ∧
        (i ∉ C → 1 + (C.filter (i < ·)).card ≤ u i)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun i hi ↦ absurd hi (not_le_of_gt i.isLt)⟩
    | succ k ih =>
      have hklt : k < m := by omega
      obtain ⟨hsupp, hspec⟩ := ih (Nat.le_of_succ_le hk)
      set C := modGreedyColSetAux m isRook u k
      let i₀ : Fin m := ⟨m - 1 - k, by omega⟩
      have hi₀_val : i₀.val = m - 1 - k := rfl
      have hi₀_notMem : i₀ ∉ C := fun hm ↦ by have := (hsupp i₀ hm).1; omega
      have hfilt_gt : ∀ i : Fin m, m - k ≤ i.val →
          (insert i₀ C).filter (i < ·) = C.filter (i < ·) := fun i hi ↦ by
        rw [Finset.filter_insert, ite_eq_right_iff.mpr fun hlt ↦ by
          have : i.val < i₀.val := hlt; omega]
      have hfilt_eq : (insert i₀ C).filter (i₀ < ·) = C.filter (i₀ < ·) := by
        rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl i₀)]
      have hnext : modGreedyColSetAux m isRook u (k + 1) =
          if isRook i₀ = true ∧ u i₀ < 1 + (C.filter (i₀ < ·)).card
          then insert i₀ C else C := by
        simp only [modGreedyColSetAux, hklt, ↓reduceDIte]; rfl
      dsimp only
      rw [hnext]
      by_cases hcond : isRook i₀ = true ∧ u i₀ < 1 + (C.filter (i₀ < ·)).card
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Finset.mem_insert.mp hj with rfl | hjC
          · exact ⟨by omega, hcond.1⟩
          · exact ⟨by have := (hsupp j hjC).1; omega, (hsupp j hjC).2⟩
        · by_cases heq : i = i₀
          · subst heq
            exact ⟨fun _ ↦ ⟨hcond.1, by rw [hfilt_eq]; exact hcond.2⟩,
              fun hn ↦ absurd (Finset.mem_insert_self i₀ C) hn⟩
          · have hge : m - k ≤ i.val := by
              have : i.val ≠ m - 1 - k := fun hv ↦ heq (Fin.ext (hv.trans hi₀_val.symm))
              omega
            rw [hfilt_gt i hge, show (i ∈ insert i₀ C ↔ i ∈ C) by simp [heq]]
            exact hspec i hge
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        refine ⟨fun j hj ↦ ⟨by have := (hsupp j hj).1; omega, (hsupp j hj).2⟩, fun i hi ↦ ?_⟩
        by_cases heq : i = i₀
        · subst heq
          refine ⟨fun hm ↦ absurd hm hi₀_notMem, fun _ ↦ ?_⟩
          cases hr : isRook i₀ with
          | false =>
            refine hnone i₀ hr _ (Finset.card_le_card fun j hj ↦ ?_)
            obtain ⟨hjC, hlt⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, (hsupp j hjC).2⟩
          | true =>
            have hle : ¬ (u i₀ < 1 + (C.filter (i₀ < ·)).card) := fun hu ↦ hcond ⟨hr, hu⟩
            omega
        · exact hspec i (by
            have : i.val ≠ m - 1 - k := fun hv ↦ heq (Fin.ext (hv.trans hi₀_val.symm))
            omega)
  have hC : (∀ i ∈ modGreedyColSetAux m isRook u m, isRook i = true ∧
        u i < 1 + ((modGreedyColSetAux m isRook u m).filter (i < ·)).card) ∧
      (∀ i : Fin m, i ∉ modGreedyColSetAux m isRook u m →
        1 + ((modGreedyColSetAux m isRook u m).filter (i < ·)).card ≤ u i) := by
    obtain ⟨_, hspec⟩ := hstep m le_rfl
    exact ⟨fun i hi ↦ (hspec i (by omega)).1 hi, fun i hi ↦ (hspec i (by omega)).2 hi⟩
  refine ⟨modGreedyColSetAux m isRook u m, hC, fun C' hC' ↦ ?_⟩
  set C := modGreedyColSetAux m isRook u m
  by_contra hne
  let D := Finset.univ.filter fun i : Fin m ↦ ¬ (i ∈ C' ↔ i ∈ C)
  have hD : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne (Finset.ext fun i ↦ by
    by_contra hiff
    exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiff⟩))
  let imax := D.max' hD
  have himax : ¬ (imax ∈ C' ↔ imax ∈ C) := (Finset.mem_filter.mp (Finset.max'_mem D hD)).2
  have hcard : (C'.filter (imax < ·)).card = (C.filter (imax < ·)).card := by
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨?_, hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨?_, hlt⟩⟩
    · by_contra hjC
      exact absurd (Finset.le_max' D j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, fun h ↦ hjC (h.mp hj)⟩)) (not_le_of_gt hlt)
    · by_contra hjC'
      exact absurd (Finset.le_max' D j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, fun h ↦ hjC' (h.mpr hj)⟩)) (not_le_of_gt hlt)
  by_cases hm1 : imax ∈ C'
  · have hm2 : imax ∉ C := fun hm2 ↦ himax ⟨fun _ ↦ hm2, fun _ ↦ hm1⟩
    have h1 := (hC'.1 imax hm1).2
    have h2 := hC.2 imax hm2
    rw [hcard] at h1
    omega
  · have hm2 : imax ∈ C := by
      by_contra hm2
      exact himax ⟨fun h ↦ absurd h hm1, fun h ↦ absurd h hm2⟩
    have h1 := hC'.2 imax hm1
    have h2 := (hC.1 imax hm2).2
    rw [hcard] at h1
    omega

private lemma card_filter_lt_fin {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (i < ·)).card = m - 1 - i.val := by
  have hbij : (Finset.univ.filter (i < ·)).map ⟨Fin.val, Fin.val_injective⟩ =
      Finset.Ico (i.val + 1) m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_Ico]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hbij, Nat.card_Ico]
  omega

/-- Predicate characterizing the unique column decomposition subset `C ⊆ Fin (n - 1)` of a
column placement `rc` on `staircaseBoard n` under the modified pre-weight rule (`Section 4`):
every column `i ∈ C` has a rook in its bottom `1 + t` cells, and every column `i ∉ C` has at
least `1 + t` uncanceled cells not containing a rook, where `t = (C.filter (i < ·)).card`. -/
def IsModStaircaseColDecomp {n : ℕ} (rc : ColPlacement (staircaseBoard n))
    (C : Finset (Fin (n - 1))) : Prop :=
  (∀ i ∈ C, (rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).isSome ∧
    uncanceledCells rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ <
      1 + (C.filter (i < ·)).card) ∧
  (∀ i : Fin (n - 1), i ∉ C →
    1 + (C.filter (i < ·)).card ≤
      uncanceledCells rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)

/-- Unfolding of `IsModStaircaseColDecomp`. -/
theorem isModStaircaseColDecomp_def {n : ℕ} (rc : ColPlacement (staircaseBoard n))
    (C : Finset (Fin (n - 1))) :
    IsModStaircaseColDecomp rc C =
      ((∀ i ∈ C, (rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).isSome ∧
        uncanceledCells rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ <
          1 + (C.filter (i < ·)).card) ∧
      (∀ i : Fin (n - 1), i ∉ C →
        1 + (C.filter (i < ·)).card ≤
          uncanceledCells rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩)) := by
  rfl

/-- Logical characterization of `IsModStaircaseColDecomp`. -/
@[simp, grind =]
theorem isModStaircaseColDecomp_iff {n : ℕ} (rc : ColPlacement (staircaseBoard n))
    (C : Finset (Fin (n - 1))) :
    IsModStaircaseColDecomp rc C ↔
      (∀ i ∈ C, (rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).isSome ∧
        uncanceledCells rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ <
          1 + (C.filter (i < ·)).card) ∧
      (∀ i : Fin (n - 1), i ∉ C →
        1 + (C.filter (i < ·)).card ≤
          uncanceledCells rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) := by
  rfl

/-- Existence and uniqueness of the modified-rule column decomposition subset `C ⊆ Fin (n - 1)`
for any column placement `rc` on `staircaseBoard n`. -/
theorem existsUnique_modStaircaseColDecomp {n : ℕ}
    (rc : ColPlacement (staircaseBoard n)) :
    ∃! C : Finset (Fin (n - 1)), IsModStaircaseColDecomp rc C := by
  refine existsUnique_modGreedyColSet
    (fun i : Fin (n - 1) ↦ (rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩).isSome)
    (fun i : Fin (n - 1) ↦
      uncanceledCells rc ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) ?_
  intro i hnone t ht
  let c : Fin (staircaseBoard n).numCols := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  have hc_none : rc c = none := Option.not_isSome_iff_eq_none.mp (by simp [c, hnone])
  rw [uncanceledCells_none rc hc_none]
  have ht_le : t ≤ (Finset.univ.filter (i < ·)).card :=
    ht.trans (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩)
  rw [card_filter_lt_fin i] at ht_le
  change 1 + t ≤ n - 1 - c.val
  have hi_lt : i.val < n - 1 := i.isLt
  have hc_val : c.val = i.val := rfl
  omega

/-- Unique modified-rule column decomposition subset `C_rc ⊆ Fin (n - 1)` on `staircaseBoard n`.
-/
noncomputable def modStaircaseColDecomp {n : ℕ}
    (rc : ColPlacement (staircaseBoard n)) : Finset (Fin (n - 1)) :=
  (existsUnique_modStaircaseColDecomp rc).choose

/-- `modStaircaseColDecomp rc` satisfies `IsModStaircaseColDecomp rc`. -/
theorem modStaircaseColDecomp_spec {n : ℕ}
    (rc : ColPlacement (staircaseBoard n)) :
    IsModStaircaseColDecomp rc (modStaircaseColDecomp rc) :=
  (existsUnique_modStaircaseColDecomp rc).choose_spec.1

/-- Uniqueness characterization of `modStaircaseColDecomp rc`. -/
theorem modStaircaseColDecomp_eq_iff {n : ℕ}
    (rc : ColPlacement (staircaseBoard n)) (C : Finset (Fin (n - 1))) :
    modStaircaseColDecomp rc = C ↔ IsModStaircaseColDecomp rc C :=
  ⟨fun h ↦ h ▸ modStaircaseColDecomp_spec rc,
    fun h ↦ ((existsUnique_modStaircaseColDecomp rc).choose_spec.2 C h).symm⟩

/-- Predicate characterizing the unique column decomposition subset `C ⊆ Fin n` of a column
placement `rc` on `shiftedStaircaseBoard n 1` (`J'_{n, α}`, `main.tex:565-566`): every column
`i ∈ C` has a rook in its bottom `1 + t` cells, and every column `i ∉ C` has at least `1 + t`
uncanceled cells not containing a rook, where `t = (C.filter (i < ·)).card`. -/
def IsModShiftedColDecomp {n : ℕ} (rc : ColPlacement (shiftedStaircaseBoard n 1))
    (C : Finset (Fin n)) : Prop :=
  (∀ i ∈ C, (rc ⟨i.val, i.isLt⟩).isSome ∧
    uncanceledCells rc ⟨i.val, i.isLt⟩ < 1 + (C.filter (i < ·)).card) ∧
  (∀ i : Fin n, i ∉ C →
    1 + (C.filter (i < ·)).card ≤ uncanceledCells rc ⟨i.val, i.isLt⟩)

/-- Unfolding of `IsModShiftedColDecomp`. -/
theorem isModShiftedColDecomp_def {n : ℕ} (rc : ColPlacement (shiftedStaircaseBoard n 1))
    (C : Finset (Fin n)) :
    IsModShiftedColDecomp rc C =
      ((∀ i ∈ C, (rc ⟨i.val, i.isLt⟩).isSome ∧
        uncanceledCells rc ⟨i.val, i.isLt⟩ < 1 + (C.filter (i < ·)).card) ∧
      (∀ i : Fin n, i ∉ C →
        1 + (C.filter (i < ·)).card ≤ uncanceledCells rc ⟨i.val, i.isLt⟩)) := by
  rfl

/-- Logical characterization of `IsModShiftedColDecomp`. -/
@[simp, grind =]
theorem isModShiftedColDecomp_iff {n : ℕ} (rc : ColPlacement (shiftedStaircaseBoard n 1))
    (C : Finset (Fin n)) :
    IsModShiftedColDecomp rc C ↔
      (∀ i ∈ C, (rc ⟨i.val, i.isLt⟩).isSome ∧
        uncanceledCells rc ⟨i.val, i.isLt⟩ < 1 + (C.filter (i < ·)).card) ∧
      (∀ i : Fin n, i ∉ C →
        1 + (C.filter (i < ·)).card ≤ uncanceledCells rc ⟨i.val, i.isLt⟩) := by
  rfl

/-- Existence and uniqueness of the modified-rule column decomposition subset `C ⊆ Fin n` for
any column placement `rc` on `shiftedStaircaseBoard n 1`. -/
theorem existsUnique_modShiftedColDecomp {n : ℕ}
    (rc : ColPlacement (shiftedStaircaseBoard n 1)) :
    ∃! C : Finset (Fin n), IsModShiftedColDecomp rc C := by
  refine existsUnique_modGreedyColSet
    (fun i : Fin n ↦ (rc ⟨i.val, i.isLt⟩).isSome)
    (fun i : Fin n ↦ uncanceledCells rc ⟨i.val, i.isLt⟩) ?_
  intro i hnone t ht
  let c : Fin (shiftedStaircaseBoard n 1).numCols := ⟨i.val, i.isLt⟩
  have hc_none : rc c = none := Option.not_isSome_iff_eq_none.mp (by simp [c, hnone])
  rw [uncanceledCells_none rc hc_none]
  have ht_le : t ≤ (Finset.univ.filter (i < ·)).card :=
    ht.trans (Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩)
  rw [card_filter_lt_fin i] at ht_le
  change 1 + t ≤ n - 1 - c.val + 1
  have hc_val : c.val = i.val := rfl
  omega

/-- Unique modified-rule column decomposition subset `C_rc ⊆ Fin n` on
`shiftedStaircaseBoard n 1`. -/
noncomputable def modShiftedColDecomp {n : ℕ}
    (rc : ColPlacement (shiftedStaircaseBoard n 1)) : Finset (Fin n) :=
  (existsUnique_modShiftedColDecomp rc).choose

/-- `modShiftedColDecomp rc` satisfies `IsModShiftedColDecomp rc`. -/
theorem modShiftedColDecomp_spec {n : ℕ}
    (rc : ColPlacement (shiftedStaircaseBoard n 1)) :
    IsModShiftedColDecomp rc (modShiftedColDecomp rc) :=
  (existsUnique_modShiftedColDecomp rc).choose_spec.1

/-- Uniqueness characterization of `modShiftedColDecomp rc`. -/
theorem modShiftedColDecomp_eq_iff {n : ℕ}
    (rc : ColPlacement (shiftedStaircaseBoard n 1)) (C : Finset (Fin n)) :
    modShiftedColDecomp rc = C ↔ IsModShiftedColDecomp rc C :=
  ⟨fun h ↦ h ▸ modShiftedColDecomp_spec rc,
    fun h ↦ ((existsUnique_modShiftedColDecomp rc).choose_spec.2 C h).symm⟩

end ModifiedColumnDecompositions

section ModifiedShiftedStaircaseFiber

private lemma prod_rpow_eq_rpow_sum_mod {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 0 < q)
    (f : ι → ℝ) : (∏ i ∈ s, q ^ f i) = q ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hq]

private lemma sum_qIntReal_mul_prod_lt_mod {q : ℝ} (hq : 0 < q) (H : ℕ) (p : Fin H → ℝ) :
    (∑ r₀ : Fin H, qIntReal q (p r₀) * ∏ r : Fin H, if r < r₀ then q ^ (p r) else 1) =
      qIntReal q (∑ r : Fin H, p r) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (∏ r : Fin (H + 1), if r < (0 : Fin (H + 1)) then q ^ p r else 1) = 1 :=
      Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.not_lt_zero r)
    have hsucc : ∀ r₀' : Fin H,
        (∏ r : Fin (H + 1), if r < r₀'.succ then q ^ p r else 1) =
          q ^ p 0 * ∏ r' : Fin H, if r' < r₀' then q ^ p r'.succ else 1 := fun r₀' ↦ by
      rw [Fin.prod_univ_succ, ite_eq_left_iff.mpr fun h ↦ absurd (Fin.succ_pos r₀') h]
      congr 1
      exact Finset.prod_congr rfl fun r' _ ↦ by simp [Fin.succ_lt_succ_iff]
    simp_rw [h0, mul_one, hsucc]
    have hfac : (∑ r₀' : Fin H, qIntReal q (p r₀'.succ) *
        (q ^ p 0 * ∏ r' : Fin H, if r' < r₀' then q ^ p r'.succ else 1)) =
        q ^ p 0 * ∑ r₀' : Fin H, qIntReal q (p r₀'.succ) *
          ∏ r' : Fin H, if r' < r₀' then q ^ p r'.succ else 1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac, ih (fun r' ↦ p r'.succ), ← qIntReal_add hq (p 0), ← Fin.sum_univ_succ]

private lemma filter_map_emb_mod {α β : Type*} (S : Finset α) (e : α ↪ β) (P : β → Prop)
    (Q : α → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ a, P (e a) ↔ Q a) :
    (S.map e).filter P = (S.filter Q).map e := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_map]
  exact ⟨by rintro ⟨⟨a, ha, rfl⟩, hp⟩; exact ⟨a, ⟨ha, (h a).mp hp⟩, rfl⟩,
    by rintro ⟨a, ⟨ha, hq⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, (h a).mpr hq⟩⟩

private lemma card_filter_gt_fin_mod {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (· < i)).card = i.val := by
  rw [← Finset.card_range i.val]
  exact Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    fun x hx ↦ ⟨⟨x, lt_trans (Finset.mem_range.mp hx) i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩

private lemma map_univ_orderEmbOfFin_mod {α : Type*} [LinearOrder α] (C : Finset α) {m : ℕ}
    (hC : C.card = m) : Finset.univ.map (C.orderEmbOfFin hC).toEmbedding = C := by
  ext x
  have hr := Set.ext_iff.mp (C.range_orderEmbOfFin hC) x
  simp only [Set.mem_range, Finset.mem_coe] at hr
  simp [← hr]

private lemma card_filter_orderEmb_lt_mod {n m : ℕ} (C : Finset (Fin n)) (hC : C.card = m)
    (a : Fin m) : (C.filter (C.orderEmbOfFin hC a < ·)).card = m - 1 - a.val := by
  rw [← congrArg (·.filter (C.orderEmbOfFin hC a < ·)) (map_univ_orderEmbOfFin_mod C hC),
    filter_map_emb_mod _ _ (C.orderEmbOfFin hC a < ·) (a < ·)
      fun _ ↦ (C.orderEmbOfFin hC).lt_iff_lt,
    Finset.card_map, card_filter_lt_fin]

private lemma card_filter_lt_orderEmb_mod {n m : ℕ} (C : Finset (Fin n)) (hC : C.card = m)
    (a : Fin m) : (C.filter (· < C.orderEmbOfFin hC a)).card = a.val := by
  rw [← congrArg (·.filter (· < C.orderEmbOfFin hC a)) (map_univ_orderEmbOfFin_mod C hC),
    filter_map_emb_mod _ _ (· < C.orderEmbOfFin hC a) (· < a)
      fun _ ↦ (C.orderEmbOfFin hC).lt_iff_lt,
    Finset.card_map, card_filter_gt_fin_mod]

private lemma card_filter_sdiff_add_mod {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) (P : α → Prop) [DecidablePred P] :
    (B.filter P).card = (A.filter P).card + ((B \ A).filter P).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)]
  congr 1
  ext x
  by_cases hx : x ∈ A <;> simp [hx, show x ∈ A → x ∈ B from fun h ↦ hAB h]

private lemma prod_qIntReal_colSet (q α s : ℝ) {n m : ℕ} (C : Finset (Fin n)) (hC : C.card = m) :
    (∏ c ∈ C, qIntReal q (α + s * ((C.filter (c < ·)).card : ℝ))) =
      ∏ i ∈ Finset.range m, qIntReal q (α + s * (i : ℝ)) := by
  conv_lhs => arg 1; rw [← map_univ_orderEmbOfFin_mod C hC]
  rw [Finset.prod_map]
  simp_rw [RelEmbedding.coe_toEmbedding, card_filter_orderEmb_lt_mod C hC]
  rw [← Equiv.prod_comp Fin.revPerm
    (fun a : Fin m ↦ qIntReal q (α + s * ((m - 1 - a.val : ℕ) : ℝ)))]
  simp_rw [show ∀ a : Fin m, m - 1 - (Fin.revPerm a).val = a.val from fun a ↦ by
    rw [Fin.revPerm_apply, Fin.val_rev]; omega]
  exact Fin.prod_univ_eq_prod_range (fun i ↦ qIntReal q (α + s * (i : ℝ))) m

private lemma sum_rpow_sdiff_filter_card (q s : ℝ) {n r : ℕ} (hr : r ≤ n) :
    (∑ C ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun C ↦ C.card = n - r),
      (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card)) =
      QAnalogue.qBinom (q ^ s) n r := by
  rw [← genStirlingA_zero_left_pow (q ^ s) n r,
    genStirlingA_eq_sum_strictMono 0 (fun t ↦ (q ^ s) ^ t) hr]
  refine Finset.sum_nbij'
    (fun C ↦ if hC : C.card = n - r then C.orderEmbOfFin hC
      else Fin.castLEOrderEmb (Nat.sub_le n r))
    (fun g ↦ Finset.univ.map g.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun g _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun C hC ↦ by
      have hc := (Finset.mem_filter.mp hC).2
      simp [hc, map_univ_orderEmbOfFin_mod C hc])
    (fun g _ ↦ by
      have hc : (Finset.univ.map g.toEmbedding).card = n - r := by simp
      simp only [hc, ↓reduceDIte]
      exact RelEmbedding.ext fun a ↦ (congrFun (Finset.orderEmbOfFin_unique hc
        (fun x ↦ Finset.mem_map_of_mem g.toEmbedding (Finset.mem_univ x)) g.strictMono) a).symm)
    fun C hC ↦ ?_
  have hc : C.card = n - r := (Finset.mem_filter.mp hC).2
  simp only [hc, ↓reduceDIte, Pi.zero_apply, zero_add]
  have hswap : (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) =
      ∑ a : Fin (n - r), ((Finset.univ \ C).filter (· < C.orderEmbOfFin hc a)).card := by
    rw [show (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) =
        ∑ j ∈ C, ((Finset.univ \ C).filter (· < j)).card from by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm]
    conv_lhs => arg 1; rw [← map_univ_orderEmbOfFin_mod C hc]
    rw [Finset.sum_map]
    rfl
  rw [hswap, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have h1 := card_filter_sdiff_add_mod (Finset.subset_univ C) (· < C.orderEmbOfFin hc a)
  rw [card_filter_gt_fin_mod (C.orderEmbOfFin hc a), card_filter_lt_orderEmb_mod C hc a] at h1
  congr 1
  omega

private def modCellPre (α s : ℝ) (t' : ℕ) (r : ℕ) : ℝ :=
  if r = 0 then α else if r ≤ t' then s else 1

private noncomputable def modColWeightOfOption (α s h q : ℝ) (H t' : ℕ) :
    Option (Fin H) → ℝ
  | none => ∏ r : Fin H, q ^ modCellPre α s t' r.val
  | some r₀ => h * qIntReal q (modCellPre α s t' r₀.val) *
      ∏ r : Fin H, if r < r₀ then q ^ modCellPre α s t' r.val else 1

private noncomputable def shiftedAllowedPred {n : ℕ} (C S : Finset (Fin n)) (c : Fin n)
    (o : Option (Fin ((shiftedStaircaseBoard n 1).colHeight ⟨c.val, c.isLt⟩))) : Prop :=
  if c ∈ C then ∃ r₀, o = some r₀ ∧ r₀.val < (C.filter (c < ·)).card + 1
  else if c ∈ S then ∃ r₀, o = some r₀ ∧ (C.filter (c < ·)).card + 1 ≤ r₀.val
  else o = none

private instance instDecidableShiftedAllowedPred {n : ℕ} (C S : Finset (Fin n)) (c : Fin n)
    (o : Option (Fin ((shiftedStaircaseBoard n 1).colHeight ⟨c.val, c.isLt⟩))) :
    Decidable (shiftedAllowedPred C S c o) := by
  dsimp only [shiftedAllowedPred]
  infer_instance

private lemma shifted_allowed_iff {n : ℕ} (C S : Finset (Fin n)) (hCS : C ⊆ S)
    (rc : ColPlacement (shiftedStaircaseBoard n 1)) :
    (rookColSet rc = S ∧ modShiftedColDecomp rc = C) ↔
      ∀ c : Fin n, shiftedAllowedPred C S c (rc ⟨c.val, c.isLt⟩) := by
  rw [modShiftedColDecomp_eq_iff, isModShiftedColDecomp_iff]
  constructor
  · rintro ⟨hS, h1, h2⟩ c
    let cB : Fin (shiftedStaircaseBoard n 1).numCols := ⟨c.val, c.isLt⟩
    have hcS : (rc cB).isSome = true ↔ c ∈ S := by
      have hm := Finset.ext_iff.mp hS cB
      rw [rookColSet_def, Finset.mem_filter] at hm
      exact (and_iff_right (Finset.mem_univ cB)).symm.trans hm
    dsimp only [shiftedAllowedPred]
    by_cases hcC : c ∈ C
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcC h]
      obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp (h1 c hcC).1
      exact ⟨r₀, hr₀, by
        have hlt := (h1 c hcC).2
        rw [uncanceledCells_some rc hr₀] at hlt
        omega⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcC]
      by_cases hcs : c ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcs h]
        obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp (hcS.mpr hcs)
        exact ⟨r₀, hr₀, by
          have hle := h2 c hcC
          rw [uncanceledCells_some rc hr₀] at hle
          omega⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcs]
        exact Option.not_isSome_iff_eq_none.mp fun hsome ↦ hcs (hcS.mp hsome)
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · let S' : Finset (Fin (shiftedStaircaseBoard n 1).numCols) := S
      change rookColSet rc = S'
      rw [Finset.ext_iff]
      intro cB
      let c : Fin n := ⟨cB.val, cB.isLt⟩
      have hc := hall c
      dsimp only [shiftedAllowedPred] at hc
      rw [rookColSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ cB)]
      change (rc ⟨c.val, c.isLt⟩).isSome = true ↔ c ∈ S
      by_cases hcC : c ∈ C
      · simp only [hcC, ↓reduceIte] at hc
        obtain ⟨r₀, hr₀, _⟩ := hc
        simp [hr₀, hCS hcC]
      · simp only [hcC, ↓reduceIte] at hc
        by_cases hcs : c ∈ S
        · simp only [hcs, ↓reduceIte] at hc
          obtain ⟨r₀, hr₀, _⟩ := hc
          simp [hr₀, hcs]
        · simp only [hcs, ↓reduceIte] at hc
          simp [hc, hcs]
    · intro c hcC
      have hc := hall c
      dsimp only [shiftedAllowedPred] at hc
      simp only [hcC, ↓reduceIte] at hc
      obtain ⟨r₀, hr₀, hlt⟩ := hc
      rw [uncanceledCells_some rc hr₀]
      exact ⟨by simp [hr₀], by omega⟩
    · intro c hcC
      have hc := hall c
      dsimp only [shiftedAllowedPred] at hc
      simp only [hcC, ↓reduceIte] at hc
      by_cases hcs : c ∈ S
      · simp only [hcs, ↓reduceIte] at hc
        obtain ⟨r₀, hr₀, hle⟩ := hc
        rw [uncanceledCells_some rc hr₀]
        omega
      · simp only [hcs, ↓reduceIte] at hc
        rw [uncanceledCells_none rc hc]
        have ht : (C.filter (c < ·)).card ≤ (Finset.univ.filter (c < ·)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ C))
        rw [card_filter_lt_fin c] at ht
        change 1 + (C.filter (c < ·)).card ≤ n - 1 - c.val + 1
        omega

private lemma sum_prefix_modCellPre (α s : ℝ) (t t' : ℕ) (htt' : t ≤ t') :
    (∑ r : Fin (t + 1), modCellPre α s t' r.val) = α + (t : ℝ) * s := by
  rw [Fin.sum_univ_succ]
  have h0 : modCellPre α s t' (0 : Fin (t + 1)).val = α := rfl
  have hsucc : ∀ i : Fin t, modCellPre α s t' i.succ.val = s := fun i ↦ by
    dsimp only [modCellPre]
    have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
    have hle : i.succ.val ≤ t' := Nat.le_trans i.isLt htt'
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  rw [h0]
  simp_rw [hsucc, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma sum_suffix_modCellPre (α s : ℝ) (t t' H' : ℕ) (hd : t' - t ≤ H') :
    (∑ u : Fin H', modCellPre α s t' (t + 1 + u.val)) =
      (H' : ℝ) + ((t' - t : ℕ) : ℝ) * (s - 1) := by
  have hterm : ∀ u : Fin H', modCellPre α s t' (t + 1 + u.val) =
      1 + (if u.val < t' - t then s - 1 else 0) := fun u ↦ by
    dsimp only [modCellPre]
    have hne : t + 1 + u.val ≠ 0 := by omega
    have hiff : (t + 1 + u.val ≤ t') ↔ u.val < t' - t := by omega
    simp only [hne, ↓reduceIte, hiff]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun u : Fin H' ↦ u.val < t' - t).card = t' - t := by
    conv_rhs => rw [← Finset.card_range (t' - t)]
    exact Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
  rw [hcard]

private def prefixOptEquiv (H t : ℕ) (htH : t + 1 ≤ H) :
    Fin (t + 1) ≃ { o : Option (Fin H) // ∃ r, o = some r ∧ r.val < t + 1 } where
  toFun i := ⟨some ⟨i.val, lt_of_lt_of_le i.isLt htH⟩, ⟨_, rfl, i.isLt⟩⟩
  invFun
    | ⟨none, hx⟩ => False.elim (by obtain ⟨_, hr, _⟩ := hx; cases hr)
    | ⟨some r, hx⟩ => ⟨r.val, by obtain ⟨_, hr, hlt⟩ := hx; cases hr; exact hlt⟩
  left_inv _ := Fin.ext rfl
  right_inv
    | ⟨none, hx⟩ => False.elim (by obtain ⟨_, hr, _⟩ := hx; cases hr)
    | ⟨some _, _⟩ => rfl

private lemma sum_modCol_in_C (α s h : ℝ) {q : ℝ} (hq : 0 < q) {H t t' : ℕ}
    (htH : t + 1 ≤ H) (htt' : t ≤ t') :
    (∑ r₀ : { o : Option (Fin H) // ∃ r, o = some r ∧ r.val < t + 1 },
      modColWeightOfOption α s h q H t' r₀.1) =
      h * qIntReal q (α + (t : ℝ) * s) := by
  let e := prefixOptEquiv H t htH
  rw [← Equiv.sum_comp e]
  have hterm : ∀ i : Fin (t + 1),
      modColWeightOfOption α s h q H t' (e i).1 =
        h * (qIntReal q (modCellPre α s t' i.val) *
          ∏ j : Fin (t + 1), if j < i then q ^ modCellPre α s t' j.val else 1) := by
    intro i
    change modColWeightOfOption α s h q H t' (some ⟨i.val, lt_of_lt_of_le i.isLt htH⟩) = _
    dsimp only [modColWeightOfOption]
    rw [mul_assoc h]
    congr 2
    let H_sub := H - (t + 1)
    have hH_eq : t + 1 + H_sub = H := Nat.add_sub_of_le htH
    let castH : Fin (t + 1 + H_sub) ≃ Fin H := finCongr hH_eq
    rw [← Equiv.prod_comp castH, Fin.prod_univ_add]
    have htail : (∏ u : Fin H_sub,
          if castH (Fin.natAdd (t + 1) u) < ⟨i.val, lt_of_lt_of_le i.isLt htH⟩
          then q ^ modCellPre α s t' (castH (Fin.natAdd (t + 1) u)).val else 1) = 1 :=
      Finset.prod_eq_one fun u _ ↦ ite_eq_right_iff.mpr fun hlt ↦ by
        change t + 1 + u.val < i.val at hlt
        omega
    rw [htail, mul_one]
    exact Finset.prod_congr rfl fun j _ ↦ rfl
  simp_rw [hterm, ← Finset.mul_sum, sum_qIntReal_mul_prod_lt_mod hq (t + 1),
    sum_prefix_modCellPre α s t t' htt']

private def suffixOptEquiv (H t : ℕ) (htH : t + 1 ≤ H) :
    Fin (H - (t + 1)) ≃ { o : Option (Fin H) // ∃ r, o = some r ∧ t + 1 ≤ r.val } where
  toFun u := ⟨some ⟨t + 1 + u.val, by have hu := u.isLt; omega⟩, ⟨_, rfl, Nat.le_add_right _ _⟩⟩
  invFun
    | ⟨none, hx⟩ => False.elim (by obtain ⟨_, hr, _⟩ := hx; cases hr)
    | ⟨some r, hx⟩ => ⟨r.val - (t + 1), by
        obtain ⟨_, hr, hle⟩ := hx; cases hr; have := r.isLt; omega⟩
  left_inv u := Fin.ext (by dsimp; omega)
  right_inv
    | ⟨none, hx⟩ => False.elim (by obtain ⟨_, hr, _⟩ := hx; cases hr)
    | ⟨some r, hx⟩ => Subtype.ext (by
        obtain ⟨_, hr, hle⟩ := hx; cases hr
        exact congrArg some (Fin.ext (Nat.add_sub_cancel' hle)))

private lemma sum_modCol_in_S_diff_C (α s h : ℝ) {q : ℝ} (hq : 0 < q) {H t t' : ℕ}
    (htH : t + 1 ≤ H) (htt' : t ≤ t') (hd : t' - t ≤ H - (t + 1)) :
    (∑ r₀ : { o : Option (Fin H) // ∃ r, o = some r ∧ t + 1 ≤ r.val },
      modColWeightOfOption α s h q H t' r₀.1) =
      q ^ (α + (t : ℝ) * s) *
        (h * qIntReal q ((H - (t + 1) : ℕ) + ((t' - t : ℕ) : ℝ) * (s - 1))) := by
  have hH_eq : t + 1 + (H - (t + 1)) = H := Nat.add_sub_of_le htH
  let e := suffixOptEquiv H t htH
  rw [← Equiv.sum_comp e]
  let castH : Fin (t + 1 + (H - (t + 1))) ≃ Fin H := finCongr hH_eq
  have hpref : (∏ r : Fin (t + 1), q ^ modCellPre α s t' r.val) = q ^ (α + (t : ℝ) * s) := by
    rw [prod_rpow_eq_rpow_sum_mod _ hq, sum_prefix_modCellPre α s t t' htt']
  have hterm : ∀ u : Fin (H - (t + 1)),
      modColWeightOfOption α s h q H t' (e u).1 =
        (q ^ (α + (t : ℝ) * s) * h) *
          (qIntReal q (modCellPre α s t' (t + 1 + u.val)) *
            ∏ v : Fin (H - (t + 1)),
              if v < u then q ^ modCellPre α s t' (t + 1 + v.val) else 1) := by
    intro u
    change modColWeightOfOption α s h q H t' (some ⟨t + 1 + u.val, _⟩) = _
    dsimp only [modColWeightOfOption]
    have hsplit : (∏ r : Fin H,
          if r < ⟨t + 1 + u.val, by have hu := u.isLt; omega⟩
          then q ^ modCellPre α s t' r.val else 1) =
        (∏ r : Fin (t + 1), q ^ modCellPre α s t' r.val) *
          (∏ v : Fin (H - (t + 1)),
            if v < u then q ^ modCellPre α s t' (t + 1 + v.val) else 1) := by
      rw [← Equiv.prod_comp castH, Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hlt : castH (Fin.castAdd (H - (t + 1)) j) <
            ⟨t + 1 + u.val, by have hu := u.isLt; omega⟩ := by
          change j.val < t + 1 + u.val
          omega
        exact ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        have hiff : castH (Fin.natAdd (t + 1) v) <
            ⟨t + 1 + u.val, by have hu := u.isLt; omega⟩ ↔ v < u := by
          change t + 1 + v.val < t + 1 + u.val ↔ v.val < u.val
          omega
        change (if castH (Fin.natAdd (t + 1) v) < _ then
            q ^ modCellPre α s t' (castH (Fin.natAdd (t + 1) v)).val else 1) =
          if v < u then q ^ modCellPre α s t' (t + 1 + v.val) else 1
        simp only [hiff]
        rfl
    rw [hsplit, hpref]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_qIntReal_mul_prod_lt_mod hq (H - (t + 1)),
    sum_suffix_modCellPre α s t t' (H - (t + 1)) hd]
  ring

private lemma modCol_none_eq (α s h : ℝ) {q : ℝ} (hq : 0 < q) {H t t' : ℕ}
    (htH : t + 1 ≤ H) (htt' : t ≤ t') (hd : t' - t ≤ H - (t + 1)) :
    modColWeightOfOption α s h q H t' none =
      q ^ (α + (t : ℝ) * s) *
        q ^ ((H - (t + 1) : ℕ) + ((t' - t : ℕ) : ℝ) * (s - 1)) := by
  let H' := H - (t + 1)
  have hH_eq : t + 1 + H' = H := Nat.add_sub_of_le htH
  let castH : Fin (t + 1 + H') ≃ Fin H := finCongr hH_eq
  dsimp only [modColWeightOfOption]
  rw [← Equiv.prod_comp castH, Fin.prod_univ_add, prod_rpow_eq_rpow_sum_mod _ hq,
    prod_rpow_eq_rpow_sum_mod _ hq]
  have h1 : (∑ r : Fin (t + 1), modCellPre α s t' (castH (Fin.castAdd H' r)).val) =
      α + (t : ℝ) * s := by
    simpa [castH] using sum_prefix_modCellPre α s t t' htt'
  have h2 : (∑ u : Fin H', modCellPre α s t' (castH (Fin.natAdd (t + 1) u)).val) =
      (H' : ℝ) + ((t' - t : ℕ) : ℝ) * (s - 1) := by
    simpa [castH] using sum_suffix_modCellPre α s t t' H' hd
  rw [h1, h2]

private def someSubEquiv {H : ℕ} {P : Prop} (hP : P) :
    Fin H ≃ { o : Option (Fin H) // o.isSome = true ↔ P } where
  toFun r₀ := ⟨some r₀, by simp [hP]⟩
  invFun
    | ⟨none, hx⟩ => False.elim (by have hs := hx.mpr hP; simp at hs)
    | ⟨some r₀, _⟩ => r₀
  left_inv _ := rfl
  right_inv
    | ⟨none, hx⟩ => False.elim (by have hs := hx.mpr hP; simp at hs)
    | ⟨some _, _⟩ => rfl

private def noneSubUnique {H : ℕ} {P : Prop} (hP : ¬ P) :
    { o : Option (Fin H) // o.isSome = true ↔ P } ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨none, by simp [hP]⟩
  left_inv
    | ⟨none, _⟩ => rfl
    | ⟨some _, hx⟩ => False.elim (hP (hx.mp (by simp)))
  right_inv _ := rfl

private lemma sum_modCellPre_one (s : ℝ) {H' d : ℕ} (hcap : d < H' ∨ (H' = 0 ∧ d = 0)) :
    (∑ r : Fin H', modCellPre 1 s d r.val) = (H' : ℝ) + (d : ℝ) * (s - 1) := by
  rcases hcap with hd | ⟨rfl, rfl⟩
  · obtain ⟨H₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hd).ne'
    rw [Fin.sum_univ_succ]
    have h0 : modCellPre 1 s d (0 : Fin (H₀ + 1)).val = 1 := rfl
    have hsucc : (∑ r' : Fin H₀, modCellPre 1 s d r'.succ.val) =
        (H₀ : ℝ) + (d : ℝ) * (s - 1) := by
      have hsub := sum_suffix_modCellPre 1 s 0 d H₀ (by omega)
      simpa [Nat.add_comm 1 _] using hsub
    rw [h0, hsucc]
    push_cast
    ring
  · simp

private lemma sum_staircase_fixed_S (s h : ℝ) {q : ℝ} (hq : 0 < q) (r : ℕ)
    (S' : Finset (Fin (staircaseBoard r).numCols)) :
    (∑ rc' ∈ Finset.univ.filter (fun rc' : ColPlacement (staircaseBoard r) ↦
        rookColSet rc' = S'),
      modPreWeightTotalWith 1 s h q rc') =
      ∏ p : Fin (staircaseBoard r).numCols,
        let H' : ℕ := (staircaseBoard r).colHeight p
        let d : ℕ := colsRightIn S' p
        if p ∈ S' then h * qIntReal q ((H' : ℝ) + (d : ℝ) * (s - 1))
        else q ^ ((H' : ℝ) + (d : ℝ) * (s - 1)) := by
  classical
  let R' := staircaseBoard r
  by_cases hpos : ∀ p ∈ S', 0 < R'.colHeight p
  · let F := ∀ p : Fin R'.numCols, { o : Option (Fin (R'.colHeight p)) // o.isSome = true ↔ p ∈ S' }
    have hiff : ∀ rc' : ColPlacement R',
        rookColSet rc' = S' ↔ ∀ p : Fin R'.numCols, (rc' p).isSome = true ↔ p ∈ S' := by
      intro rc'
      simp only [rookColSet_def, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    let e₁ : { rc' : ColPlacement R' // rookColSet rc' = S' } ≃ F :=
      { toFun := fun rc' p ↦ ⟨rc'.1 p, (hiff rc'.1).mp rc'.2 p⟩
        invFun := fun f ↦ ⟨fun p ↦ (f p).1, (hiff _).mpr fun p ↦ (f p).2⟩
        left_inv := fun rc' ↦ Subtype.ext rfl
        right_inv := fun f ↦ rfl }
    rw [Finset.sum_subtype _ (p := fun rc' : ColPlacement R' ↦ rookColSet rc' = S')
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (modPreWeightTotalWith 1 s h q),
      Fintype.sum_equiv e₁ _ (fun f ↦ modPreWeightTotalWith 1 s h q (e₁.symm f).1)
        (fun x ↦ congrArg (fun z ↦ modPreWeightTotalWith 1 s h q z.1) (e₁.symm_apply_apply x).symm)]
    have hterm : ∀ f : F, modPreWeightTotalWith 1 s h q (e₁.symm f).1 =
        ∏ p : Fin R'.numCols,
          modColWeightOfOption 1 s h q (R'.colHeight p) (colsRightIn S' p) (f p).1 := by
      intro f
      rw [modPreWeightTotalWith_def]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hcrr : colsRooksRight (e₁.symm f).1 p = colsRightIn S' p := by
        rw [colsRooksRight_def, colsRightIn_def]
        congr 1
        ext p'
        have hm := Finset.ext_iff.mp (e₁.symm f).2 p'
        rw [rookColSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ p')] at hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hm, and_comm]
      have hcell : ∀ m, modPreWeightCellWith 1 s (e₁.symm f).1 p m =
          modCellPre 1 s (colsRightIn S' p) m := fun m ↦ by
        rw [modPreWeightCellWith_def]
        dsimp only [modCellPre]
        rw [hcrr]
      cases hfp : (f p).1 with
      | none =>
        have hnone : (e₁.symm f).1 p = none := hfp
        rw [modPreWeightColWith_none 1 s h q _ hnone]
        dsimp only [modColWeightOfOption]
        simp_rw [hcell]
      | some r₀ =>
        have hsome : (e₁.symm f).1 p = some r₀ := hfp
        rw [modPreWeightColWith_some 1 s h q _ hsome]
        dsimp only [modColWeightOfOption]
        simp_rw [hcell]
    simp_rw [hterm]
    have hprod_sum := Fintype.prod_sum
      (fun (p : Fin R'.numCols)
          (x : { o : Option (Fin (R'.colHeight p)) // o.isSome = true ↔ p ∈ S' }) ↦
        modColWeightOfOption 1 s h q (R'.colHeight p) (colsRightIn S' p) x.1)
    rw [← hprod_sum]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hcap : colsRightIn S' p < R'.colHeight p ∨
        (R'.colHeight p = 0 ∧ colsRightIn S' p = 0) := by
      have hht : R'.colHeight p = r - 1 - p.val := rfl
      rcases Nat.eq_zero_or_pos (R'.colHeight p) with hz | hposp
      · right
        refine ⟨hz, ?_⟩
        rw [colsRightIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p' _ hlt
        have : p.val < p'.val := hlt
        have : p'.val < r := p'.isLt
        omega
      · left
        rw [colsRightIn_def, hht]
        refine lt_of_le_of_lt (b := (Finset.range (r - 2 - p.val)).card) ?_
          (by rw [Finset.card_range]; omega)
        exact Finset.card_le_card_of_injOn
          (fun p' : Fin R'.numCols ↦ p'.val - (p.val + 1))
          (fun p' hp' ↦ Finset.mem_range.mpr (by
            dsimp only
            obtain ⟨hp'S, hlt⟩ := Finset.mem_filter.mp hp'
            have hpos' : 0 < R'.colHeight p' := hpos p' hp'S
            have hht' : R'.colHeight p' = r - 1 - p'.val := rfl
            have hlt' : p.val < p'.val := hlt
            omega))
          (fun p₁ hp₁ p₂ hp₂ heq ↦ Fin.ext (by
            dsimp only at heq
            have h1 : p.val < p₁.val := (Finset.mem_filter.mp hp₁).2
            have h2 : p.val < p₂.val := (Finset.mem_filter.mp hp₂).2
            omega))
    have hsum_pre := sum_modCellPre_one s hcap
    by_cases hpS : p ∈ S'
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpS hn, ← Equiv.sum_comp (someSubEquiv hpS)]
      have hsome : ∀ r₀ : Fin (R'.colHeight p),
          modColWeightOfOption 1 s h q (R'.colHeight p) (colsRightIn S' p)
              (someSubEquiv hpS r₀).1 =
            h * (qIntReal q (modCellPre 1 s (colsRightIn S' p) r₀.val) *
              ∏ u : Fin (R'.colHeight p),
                if u < r₀ then q ^ modCellPre 1 s (colsRightIn S' p) u.val else 1) := by
        intro r₀
        change modColWeightOfOption 1 s h q (R'.colHeight p) (colsRightIn S' p) (some r₀) = _
        dsimp only [modColWeightOfOption]
        ring
      simp_rw [hsome, ← Finset.mul_sum, sum_qIntReal_mul_prod_lt_mod hq (R'.colHeight p), hsum_pre]
      rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpS, ← Equiv.sum_comp (noneSubUnique hpS).symm,
        Finset.univ_unique, Finset.sum_singleton]
      change modColWeightOfOption 1 s h q (R'.colHeight p) (colsRightIn S' p) none = _
      dsimp only [modColWeightOfOption]
      rw [prod_rpow_eq_rpow_sum_mod _ hq, hsum_pre]
  · push Not at hpos
    obtain ⟨p₀, hp₀S, hp₀0⟩ := hpos
    have h0 : R'.colHeight p₀ = 0 := Nat.eq_zero_of_le_zero hp₀0
    have hemp : Finset.univ.filter (fun rc' : ColPlacement R' ↦ rookColSet rc' = S') = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro rc' _ hrc'
      have hp_some : (rc' p₀).isSome = true := by
        have hm := Finset.ext_iff.mp hrc' p₀
        rw [rookColSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ p₀)] at hm
        exact hm.mpr hp₀S
      cases hrc0 : rc' p₀ with
      | none => simp [hrc0] at hp_some
      | some r₀ => exact Fin.elim0 (Fin.cast h0 r₀)
    rw [hemp, Finset.sum_empty]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
    have hcrr0 : colsRightIn S' p₀ = 0 := by
      rw [colsRightIn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p' _ hlt
      have hp₀_val : R'.colHeight p₀ = r - 1 - p₀.val := rfl
      have hlt_val : p₀.val < p'.val := hlt
      have hp'_lt : p'.val < r := p'.isLt
      omega
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hp₀S hn, h0, hcrr0]
    simp

private lemma sum_modWeight_shifted_fixed_C_S (n : ℕ) (α s h : ℝ) {q : ℝ} (hq : 0 < q)
    {r : ℕ} (hr : r ≤ n) {C : Finset (Fin n)} (hC : C.card = n - r)
    (S : Finset (Fin n)) (hCS : C ⊆ S)
    [DecidablePred (fun rc : ColPlacement (shiftedStaircaseBoard n 1) ↦
      rookColSet rc = S ∧ modShiftedColDecomp rc = C)] :
    (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement (shiftedStaircaseBoard n 1) ↦
        rookColSet rc = S ∧ modShiftedColDecomp rc = C),
      modPreWeightTotalWith α s h q rc) =
      h ^ (n - r) * q ^ ((r : ℝ) * α) *
        (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) *
        (∏ i ∈ Finset.range (n - r), qIntReal q (α + s * (i : ℝ))) *
        (∑ rc' ∈ Finset.univ.filter (fun rc' : ColPlacement (staircaseBoard r) ↦
            rookColSet rc' =
              Finset.univ.filter fun p : Fin (staircaseBoard r).numCols ↦
                ((Finset.univ \ C).orderEmbOfFin (k := r) (by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
                    Fintype.card_fin, hC]; omega))
                  ⟨p.val, p.isLt⟩ ∈ S),
          modPreWeightTotalWith 1 s h q rc') := by
  classical
  let B := shiftedStaircaseBoard n 1
  let EB := Finset.univ \ C
  have hEB_r : EB.card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin, hC]
    omega
  let eB : Fin r ↪o Fin n := EB.orderEmbOfFin hEB_r
  let R' := staircaseBoard r
  let S' : Finset (Fin R'.numCols) := Finset.univ.filter fun p : Fin R'.numCols ↦
    eB ⟨p.val, p.isLt⟩ ∈ S
  let F := ∀ c : Fin n,
    { o : Option (Fin (B.colHeight ⟨c.val, c.isLt⟩)) // shiftedAllowedPred C S c o }
  let e₁ : { rc : ColPlacement B // rookColSet rc = S ∧ modShiftedColDecomp rc = C } ≃ F :=
    { toFun := fun rc c ↦ ⟨rc.1 ⟨c.val, c.isLt⟩, (shifted_allowed_iff C S hCS rc.1).mp rc.2 c⟩
      invFun := fun f ↦
        ⟨fun cB ↦ (f ⟨cB.val, cB.isLt⟩).1,
          (shifted_allowed_iff C S hCS _).mpr fun c ↦ (f c).2⟩
      left_inv := fun rc ↦ Subtype.ext (funext fun cB ↦ rfl)
      right_inv := fun f ↦ rfl }
  rw [Finset.sum_subtype _ (p := fun rc : ColPlacement B ↦
        rookColSet rc = S ∧ modShiftedColDecomp rc = C)
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (modPreWeightTotalWith α s h q),
    Fintype.sum_equiv e₁ _ (fun f ↦ modPreWeightTotalWith α s h q (e₁.symm f).1)
      (fun x ↦ congrArg (fun z ↦ modPreWeightTotalWith α s h q z.1) (e₁.symm_apply_apply x).symm)]
  have hterm : ∀ f : F, modPreWeightTotalWith α s h q (e₁.symm f).1 =
      ∏ c : Fin n, modColWeightOfOption α s h q (B.colHeight ⟨c.val, c.isLt⟩)
        (S.filter (c < ·)).card (f c).1 := by
    intro f
    rw [modPreWeightTotalWith_def]
    trans ∏ c : Fin n, modPreWeightColWith α s h q (e₁.symm f).1 ⟨c.val, c.isLt⟩
    · exact Fintype.prod_equiv (finCongr (rfl : B.numCols = n))
        (fun cB : Fin B.numCols ↦ modPreWeightColWith α s h q (e₁.symm f).1 cB)
        (fun c : Fin n ↦ modPreWeightColWith α s h q (e₁.symm f).1 ⟨c.val, c.isLt⟩)
        (fun _ ↦ rfl)
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    let cB : Fin B.numCols := ⟨c.val, c.isLt⟩
    have hcrr : colsRooksRight (e₁.symm f).1 cB = (S.filter (c < ·)).card := by
      rw [colsRooksRight_def]
      refine Finset.card_bij (fun c' _ ↦ ⟨c'.val, c'.isLt⟩)
        (fun c' hc' ↦ by
          obtain ⟨hlt, hsome⟩ := (Finset.mem_filter.mp hc').2
          have hm := Finset.ext_iff.mp (e₁.symm f).2.1 c'
          rw [rookColSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ c')] at hm
          exact Finset.mem_filter.mpr ⟨hm.mp hsome, hlt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
        fun c' hc' ↦ by
          obtain ⟨hc'S, hlt⟩ := Finset.mem_filter.mp hc'
          let c'B : Fin B.numCols := ⟨c'.val, c'.isLt⟩
          have hm := Finset.ext_iff.mp (e₁.symm f).2.1 c'B
          rw [rookColSet_def, Finset.mem_filter, and_iff_right (Finset.mem_univ c'B)] at hm
          exact ⟨c'B, Finset.mem_filter.mpr ⟨Finset.mem_univ c'B, hlt, hm.mpr hc'S⟩, Fin.ext rfl⟩
    have hcell : ∀ m, modPreWeightCellWith α s (e₁.symm f).1 cB m =
        modCellPre α s (S.filter (c < ·)).card m := fun m ↦ by
      rw [modPreWeightCellWith_def]
      dsimp only [modCellPre]
      rw [hcrr]
    cases hfc : ((f c).1 : Option (Fin (B.colHeight cB))) with
    | none =>
      have hnone : (e₁.symm f).1 cB = none := hfc
      rw [modPreWeightColWith_none α s h q _ hnone]
      dsimp only [modColWeightOfOption]
      simp_rw [hcell]
      rfl
    | some r₀ =>
      have hsome : (e₁.symm f).1 cB = some r₀ := hfc
      rw [modPreWeightColWith_some α s h q _ hsome]
      dsimp only [modColWeightOfOption]
      simp_rw [hcell]
      rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (c : Fin n)
      (x : { o : Option (Fin (B.colHeight ⟨c.val, c.isLt⟩)) // shiftedAllowedPred C S c o }) ↦
    modColWeightOfOption α s h q (B.colHeight ⟨c.val, c.isLt⟩) (S.filter (c < ·)).card x.1),
    ← Finset.prod_sdiff (Finset.subset_univ C)]
  have hprod_C : (∏ c ∈ C, ∑ x : { o // shiftedAllowedPred C S c o },
      modColWeightOfOption α s h q (B.colHeight ⟨c.val, c.isLt⟩) (S.filter (c < ·)).card x.1) =
      h ^ (n - r) * ∏ i ∈ Finset.range (n - r), qIntReal q (α + s * (i : ℝ)) := by
    have hfac : ∀ c ∈ C, (∑ x : { o // shiftedAllowedPred C S c o },
          modColWeightOfOption α s h q (B.colHeight ⟨c.val, c.isLt⟩) (S.filter (c < ·)).card x.1) =
        h * qIntReal q (α + s * ((C.filter (c < ·)).card : ℝ)) := by
      intro c hcC
      let t := (C.filter (c < ·)).card
      let t' := (S.filter (c < ·)).card
      let ec : { o : Option (Fin (B.colHeight ⟨c.val, c.isLt⟩)) // shiftedAllowedPred C S c o } ≃
          { o : Option (Fin (B.colHeight ⟨c.val, c.isLt⟩)) //
            ∃ r₀, o = some r₀ ∧ r₀.val < t + 1 } :=
        Equiv.subtypeEquivRight fun o ↦ by
          dsimp only [shiftedAllowedPred]
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcC hn]
      trans ∑ x : { o : Option (Fin (B.colHeight ⟨c.val, c.isLt⟩)) //
          ∃ r₀, o = some r₀ ∧ r₀.val < t + 1 },
          modColWeightOfOption α s h q (B.colHeight ⟨c.val, c.isLt⟩) t' x.1
      · exact (Equiv.sum_comp ec.symm
          (fun x : { o : Option (Fin (B.colHeight ⟨c.val, c.isLt⟩)) //
            shiftedAllowedPred C S c o } ↦
            modColWeightOfOption α s h q (B.colHeight ⟨c.val, c.isLt⟩) t' x.1)).symm
      have htH : t + 1 ≤ B.colHeight ⟨c.val, c.isLt⟩ := by
        have hle := Finset.card_le_card (Finset.filter_subset_filter (c < ·) (Finset.subset_univ C))
        rw [card_filter_lt_fin c] at hle
        change t + 1 ≤ n - 1 - c.val + 1
        omega
      have htt' : t ≤ t' := Finset.card_le_card (Finset.filter_subset_filter (c < ·) hCS)
      exact (sum_modCol_in_C α s h hq htH htt').trans (by rw [mul_comm ((t : ℝ)) s])
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, hC,
      prod_qIntReal_colSet q α s C hC]
  have hprod_EB : (∏ c ∈ EB, ∑ x : { o // shiftedAllowedPred C S c o },
      modColWeightOfOption α s h q (B.colHeight ⟨c.val, c.isLt⟩) (S.filter (c < ·)).card x.1) =
      q ^ ((r : ℝ) * α) * (q ^ s) ^ (∑ i ∈ EB, (C.filter (i < ·)).card) *
        ∑ rc' ∈ Finset.univ.filter (fun rc' : ColPlacement R' ↦ rookColSet rc' = S'),
          modPreWeightTotalWith 1 s h q rc' := by
    rw [sum_staircase_fixed_S s h hq r S']
    conv_lhs => arg 1; rw [← map_univ_orderEmbOfFin_mod EB hEB_r]
    rw [Finset.prod_map]
    simp_rw [RelEmbedding.coe_toEmbedding]
    have hfac : ∀ p : Fin r,
        (∑ x : { o : Option (Fin (B.colHeight ⟨(eB p).val, (eB p).isLt⟩)) //
              shiftedAllowedPred C S (eB p) o },
            modColWeightOfOption α s h q (B.colHeight ⟨(eB p).val, (eB p).isLt⟩)
              (S.filter (eB p < ·)).card x.1) =
          q ^ (α + ((C.filter (eB p < ·)).card : ℝ) * s) *
            (let p' : Fin R'.numCols := ⟨p.val, p.isLt⟩
             let H' : ℕ := R'.colHeight p'
             let d : ℕ := colsRightIn S' p'
             if p' ∈ S' then h * qIntReal q ((H' : ℝ) + (d : ℝ) * (s - 1))
             else q ^ ((H' : ℝ) + (d : ℝ) * (s - 1))) := by
      intro p
      let c := eB p
      let p' : Fin R'.numCols := ⟨p.val, p.isLt⟩
      have hcC : c ∉ C := (Finset.mem_sdiff.mp (EB.orderEmbOfFin_mem hEB_r p)).2
      let H := B.colHeight ⟨c.val, c.isLt⟩
      let t := (C.filter (c < ·)).card
      let t' := (S.filter (c < ·)).card
      have htH : t + 1 ≤ H := by
        have hle := Finset.card_le_card (Finset.filter_subset_filter (c < ·) (Finset.subset_univ C))
        rw [card_filter_lt_fin c] at hle
        change t + 1 ≤ n - 1 - c.val + 1
        omega
      have htt' : t ≤ t' := Finset.card_le_card (Finset.filter_subset_filter (c < ·) hCS)
      have hHsub : H - (t + 1) = R'.colHeight p' := by
        have h1 := card_filter_sdiff_add_mod (Finset.subset_univ C) (c < ·)
        rw [card_filter_lt_fin c] at h1
        have h2 := card_filter_orderEmb_lt_mod EB hEB_r p
        change (n - 1 - c.val + 1) - (t + 1) = r - 1 - p.val
        change (EB.filter (c < ·)).card = r - 1 - p.val at h2
        change n - 1 - c.val = t + (EB.filter (c < ·)).card at h1
        omega
      have hd_eq : t' - t = colsRightIn S' p' := by
        have h1 := card_filter_sdiff_add_mod hCS (c < ·)
        have hsub : ((S \ C).filter (c < ·)).card = colsRightIn S' p' := by
          rw [colsRightIn_def]
          symm
          refine Finset.card_bij (fun q _ ↦ eB ⟨q.val, q.isLt⟩)
            (fun q hq ↦ by
              obtain ⟨hqS', hlt⟩ := Finset.mem_filter.mp hq
              have hqS : eB ⟨q.val, q.isLt⟩ ∈ S := (Finset.mem_filter.mp hqS').2
              have hqC : eB ⟨q.val, q.isLt⟩ ∉ C :=
                (Finset.mem_sdiff.mp (EB.orderEmbOfFin_mem hEB_r ⟨q.val, q.isLt⟩)).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqS, hqC⟩,
                eB.lt_iff_lt.mpr (by exact hlt)⟩)
            (fun q₁ _ q₂ _ heq ↦ Fin.ext (congrArg Fin.val (eB.injective heq)))
            (fun c' hc' ↦ by
              obtain ⟨hc'SC, hlt⟩ := Finset.mem_filter.mp hc'
              obtain ⟨hc'S, hc'C⟩ := Finset.mem_sdiff.mp hc'SC
              have hc'EB : c' ∈ EB := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c', hc'C⟩
              obtain ⟨q, _, hqe⟩ := Finset.mem_map.mp (map_univ_orderEmbOfFin_mod EB hEB_r ▸ hc'EB)
              change eB q = c' at hqe
              let q' : Fin R'.numCols := ⟨q.val, q.isLt⟩
              refine ⟨q', Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q', ?_⟩, ?_⟩, ?_⟩
              · change eB q ∈ S; rw [hqe]; exact hc'S
              · change p < q; rw [← eB.lt_iff_lt, hqe]; exact hlt
              · exact hqe)
        change t' = t + ((S \ C).filter (c < ·)).card at h1; omega
      have hd : t' - t ≤ H - (t + 1) := by
        have h1 := card_filter_sdiff_add_mod hCS (c < ·)
        have h2 : ((S \ C).filter (c < ·)).card ≤ (EB.filter (c < ·)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ fun x hx ↦
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩)
        have h3 := card_filter_sdiff_add_mod (Finset.subset_univ C) (c < ·)
        rw [card_filter_lt_fin c] at h3
        change t' = t + ((S \ C).filter (c < ·)).card at h1
        change n - 1 - c.val = t + (EB.filter (c < ·)).card at h3
        change t' - t ≤ (n - 1 - c.val + 1) - (t + 1); omega
      by_cases hcS : c ∈ S
      · have hp'S : p' ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ p', hcS⟩
        let ec : { o : Option (Fin H) // shiftedAllowedPred C S c o } ≃
            { o : Option (Fin H) // ∃ r₀, o = some r₀ ∧ t + 1 ≤ r₀.val } :=
          Equiv.subtypeEquivRight fun o ↦ by
            dsimp only [shiftedAllowedPred]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcC,
              ite_eq_left_iff.mpr fun hn ↦ absurd hcS hn]
        trans ∑ x : { o : Option (Fin H) // ∃ r₀, o = some r₀ ∧ t + 1 ≤ r₀.val },
            modColWeightOfOption α s h q H t' x.1
        · exact (Equiv.sum_comp ec.symm
            (fun x : { o : Option (Fin H) // shiftedAllowedPred C S c o } ↦
              modColWeightOfOption α s h q H t' x.1)).symm
        rw [sum_modCol_in_S_diff_C α s h hq htH htt' hd,
          ite_eq_left_iff.mpr fun hn ↦ absurd hp'S hn, hHsub, hd_eq]
      · have hp'S : p' ∉ S' := fun hm ↦ hcS (Finset.mem_filter.mp hm).2
        let ec : { o : Option (Fin H) // shiftedAllowedPred C S c o } ≃ Unit :=
          { toFun := fun _ ↦ ()
            invFun := fun _ ↦ ⟨none, by
              dsimp only [shiftedAllowedPred]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcC,
                ite_eq_right_iff.mpr fun h ↦ absurd h hcS]⟩
            left_inv := fun ⟨o, ho⟩ ↦ Subtype.ext (by
              dsimp only [shiftedAllowedPred] at ho
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcC,
                ite_eq_right_iff.mpr fun h ↦ absurd h hcS] at ho
              exact ho.symm)
            right_inv := fun _ ↦ rfl }
        rw [← Equiv.sum_comp ec.symm, Finset.univ_unique, Finset.sum_singleton]
        change modColWeightOfOption α s h q H t' none = _
        rw [modCol_none_eq α s h hq htH htt' hd,
          ite_eq_right_iff.mpr fun hm ↦ absurd hm hp'S, hHsub, hd_eq]
    have hprod_fac : (∏ p : Fin r,
          ∑ x : { o : Option (Fin (B.colHeight ⟨(eB p).val, (eB p).isLt⟩)) //
            shiftedAllowedPred C S (eB p) o },
          modColWeightOfOption α s h q (B.colHeight ⟨(eB p).val, (eB p).isLt⟩)
            (S.filter (eB p < ·)).card x.1) =
        ∏ p : Fin r,
          q ^ (α + ((C.filter (eB p < ·)).card : ℝ) * s) *
            (let p' : Fin R'.numCols := ⟨p.val, p.isLt⟩
             let H' : ℕ := R'.colHeight p'
             let d : ℕ := colsRightIn S' p'
             if p' ∈ S' then h * qIntReal q ((H' : ℝ) + (d : ℝ) * (s - 1))
             else q ^ ((H' : ℝ) + (d : ℝ) * (s - 1))) :=
      Finset.prod_congr rfl fun p _ ↦ hfac p
    rw [hprod_fac, Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) ?_ (Fintype.prod_equiv (finCongr rfl : Fin r ≃ Fin R'.numCols) _ _
      fun _ ↦ rfl)
    rw [prod_rpow_eq_rpow_sum_mod _ hq]
    have hsum_exp : (∑ p : Fin r, (α + ((C.filter (eB p < ·)).card : ℝ) * s)) =
        (r : ℝ) * α + ((∑ i ∈ EB, (C.filter (i < ·)).card : ℕ) : ℝ) * s := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul]
      congr 1
      conv_rhs => arg 1; arg 1; rw [← map_univ_orderEmbOfFin_mod EB hEB_r]
      rw [Finset.sum_map, Nat.cast_sum]
      rfl
    have hrpow_s : q ^ (((∑ i ∈ EB, (C.filter (i < ·)).card : ℕ) : ℝ) * s) =
        (q ^ s) ^ (∑ i ∈ EB, (C.filter (i < ·)).card) := by
      rw [mul_comm, Real.rpow_mul hq.le, Real.rpow_natCast]
    rw [hsum_exp, Real.rpow_add hq, hrpow_s]
  rw [hprod_EB, hprod_C]
  dsimp only [EB, eB, R', S']
  ring

/-- Fiber-sum identity over all modified pre-weight placements on `shiftedStaircaseBoard n 1`
with `k` rooks and fixed column decomposition subset `C ⊆ Fin n` of cardinality `n - r`. -/
theorem sum_modWeight_shiftedColDecomp_subset (n : ℕ) (α s h : ℝ) {q : ℝ} (hq : 0 < q)
    (k : ℕ) {r : ℕ} (hr : r ≤ n) {C : Finset (Fin n)} (hC : C.card = n - r) :
    (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement (shiftedStaircaseBoard n 1) ↦
        rc.numRooks = k ∧ modShiftedColDecomp rc = C), modPreWeightTotalWith α s h q rc) =
      if n - r ≤ k then
        h ^ (n - r) * q ^ ((r : ℝ) * α) *
          (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) *
          realRookNumber (staircaseBoard r) s h q (k - (n - r)) *
          ∏ i ∈ Finset.range (n - r), qIntReal q (α + s * (i : ℝ))
      else 0 := by
  classical
  let B := shiftedStaircaseBoard n 1
  let EB := Finset.univ \ C
  have hEB_r : EB.card = r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin, hC]
    omega
  let eB : Fin r ↪o Fin n := EB.orderEmbOfFin hEB_r
  let R' := staircaseBoard r
  split_ifs with hk
  · have hpart :
        (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦
            rc.numRooks = k ∧ modShiftedColDecomp rc = C),
          modPreWeightTotalWith α s h q rc) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ C ⊆ S ∧ S.card = k),
          ∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦
            rookColSet rc = S ∧ modShiftedColDecomp rc = C),
          modPreWeightTotalWith α s h q rc := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr (Finset.ext fun rc ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hnum, rfl⟩
          refine ⟨Finset.univ.filter (fun c : Fin n ↦ (rc ⟨c.val, c.isLt⟩).isSome), ⟨?_, ?_⟩,
            ?_, rfl⟩
          · intro c hc
            have his :=
              ((isModShiftedColDecomp_iff rc _).mp (modShiftedColDecomp_spec rc)).1 c hc |>.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, his⟩
          · rw [← hnum, ← card_rookColSet rc, rookColSet_def]
            exact Finset.card_bij (fun c _ ↦ ⟨c.val, c.isLt⟩)
              (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
              fun cB hcB ↦ ⟨⟨cB.val, cB.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcB).2⟩,
                Fin.ext rfl⟩
          · refine Finset.ext fun c : Fin n ↦ ?_
            rw [rookColSet_def]
            have h1 : (⟨c.val, c.isLt⟩ : Fin B.numCols) ∈ Finset.univ.filter
                (fun cB : Fin B.numCols ↦ (rc cB).isSome) ↔
                (rc ⟨c.val, c.isLt⟩).isSome = true := by simp
            have h2 : c ∈ Finset.univ.filter (fun c : Fin n ↦ (rc ⟨c.val, c.isLt⟩).isSome) ↔
                (rc ⟨c.val, c.isLt⟩).isSome = true := by simp
            exact h1.trans h2.symm
        · rintro ⟨S, ⟨_, hSk⟩, hrcS, hdecomp⟩
          refine ⟨?_, hdecomp⟩
          rw [← hSk, ← card_rookColSet rc]
          exact Finset.card_bij (fun cB _ ↦ ⟨cB.val, cB.isLt⟩)
            (fun cB hcB ↦ (Finset.ext_iff.mp hrcS cB).mp hcB)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
            fun c hc ↦ ⟨⟨c.val, c.isLt⟩, (Finset.ext_iff.mp hrcS ⟨c.val, c.isLt⟩).mpr hc,
              Fin.ext rfl⟩
      · intro S₁ _ S₂ _ hne
        exact Finset.disjoint_left.mpr fun rc hm1 hm2 ↦ by
          have h1 := (Finset.mem_filter.mp hm1).2.1
          have h2 := (Finset.mem_filter.mp hm2).2.1
          apply hne; ext c
          exact Finset.ext_iff.mp (h1.symm.trans h2) ⟨c.val, c.isLt⟩
    have hsum_step :
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ C ⊆ S ∧ S.card = k),
            ∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement B ↦
              rookColSet rc = S ∧ modShiftedColDecomp rc = C),
            modPreWeightTotalWith α s h q rc) =
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ C ⊆ S ∧ S.card = k),
            h ^ (n - r) * q ^ ((r : ℝ) * α) *
              (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card) *
              (∏ i ∈ Finset.range (n - r), qIntReal q (α + s * (i : ℝ))) *
              ∑ rc' ∈ Finset.univ.filter (fun rc' : ColPlacement R' ↦
                rookColSet rc' = Finset.univ.filter fun p : Fin R'.numCols ↦
                  eB ⟨p.val, p.isLt⟩ ∈ S),
                modPreWeightTotalWith 1 s h q rc' :=
      Finset.sum_congr rfl fun S hS ↦
        sum_modWeight_shifted_fixed_C_S n α s h hq hr hC S (Finset.mem_filter.mp hS).2.1
    rw [hpart, hsum_step, ← Finset.mul_sum, realRookNumber_staircase_eq_mod r s h hq (k - (n - r)),
      modRealRookNumber_def, modRealRookNumberWith_def]
    let Qk := (Finset.univ : Finset (Finset (Fin R'.numCols))).filter
      (fun S' ↦ S'.card = k - (n - r))
    have hmaps : ∀ rc' ∈ Finset.univ.filter (fun rc' : ColPlacement R' ↦
          rc'.numRooks = k - (n - r)), rookColSet rc' ∈ Qk := fun rc' hrc' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [card_rookColSet]; exact (Finset.mem_filter.mp hrc').2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun rc' ↦ modPreWeightTotalWith 1 s h q rc')]
    have heB_mem : ∀ c ∈ EB, ∃ p, eB p = c := fun c hc ↦
      Finset.mem_map.mp (map_univ_orderEmbOfFin_mod EB hEB_r ▸ hc) |> fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩
    have hmap_S' : ∀ S : Finset (Fin n),
        ((Finset.univ.filter fun p : Fin R'.numCols ↦ eB ⟨p.val, p.isLt⟩ ∈ S).map
          ⟨fun p : Fin R'.numCols ↦ eB ⟨p.val, p.isLt⟩,
            fun _ _ heq ↦ Fin.ext (congrArg Fin.val (eB.injective heq))⟩) = S \ C := fun S ↦ by
      ext c
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨by rintro ⟨p, hpS, rfl⟩; exact ⟨hpS,
          (Finset.mem_sdiff.mp (EB.orderEmbOfFin_mem hEB_r ⟨p.val, p.isLt⟩)).2⟩,
        fun ⟨hcS, hcC⟩ ↦ by
          obtain ⟨p, rfl⟩ := heB_mem c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcC⟩)
          exact ⟨⟨p.val, p.isLt⟩, hcS, rfl⟩⟩
    suffices hsum_S :
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ C ⊆ S ∧ S.card = k),
          ∑ rc' ∈ Finset.univ.filter (fun rc' : ColPlacement R' ↦
            rookColSet rc' = Finset.univ.filter fun p : Fin R'.numCols ↦ eB ⟨p.val, p.isLt⟩ ∈ S),
          modPreWeightTotalWith 1 s h q rc') =
        ∑ S' ∈ Qk, ∑ rc' ∈ Finset.univ.filter (fun rc' : ColPlacement R' ↦ rookColSet rc' = S'),
          modPreWeightTotalWith 1 s h q rc' by
      rw [hsum_S]
      have hcongr : ∀ S' ∈ Qk,
          ((Finset.univ.filter (fun rc' : ColPlacement R' ↦ rc'.numRooks = k - (n - r))).filter
            fun rc' ↦ rookColSet rc' = S') =
          Finset.univ.filter (fun rc' : ColPlacement R' ↦ rookColSet rc' = S') := by
        intro S' hS'; ext rc'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro rfl; rw [← card_rookColSet rc']; exact (Finset.mem_filter.mp hS').2
      have hcongr_sum :
          (∑ S' ∈ Qk,
            ∑ rc' ∈ (Finset.univ.filter (fun rc' : ColPlacement R' ↦
                rc'.numRooks = k - (n - r))).filter (fun rc' ↦ rookColSet rc' = S'),
              modPreWeightTotalWith 1 s h q rc') =
          ∑ S' ∈ Qk, ∑ rc' ∈ Finset.univ.filter (fun rc' : ColPlacement R' ↦ rookColSet rc' = S'),
            modPreWeightTotalWith 1 s h q rc' :=
        Finset.sum_congr rfl fun S' hS' ↦ Finset.sum_congr (hcongr S' hS') fun _ _ ↦ rfl
      rw [hcongr_sum]; ring
    refine Finset.sum_nbij'
      (fun S ↦ Finset.univ.filter fun p : Fin R'.numCols ↦ eB ⟨p.val, p.isLt⟩ ∈ S)
      (fun S' ↦ C ∪ S'.map ⟨fun p : Fin R'.numCols ↦ eB ⟨p.val, p.isLt⟩,
        fun _ _ heq ↦ Fin.ext (congrArg Fin.val (eB.injective heq))⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro S hS; obtain ⟨_, hCS, hSk⟩ := Finset.mem_filter.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← Finset.card_map ⟨fun p : Fin R'.numCols ↦ eB ⟨p.val, p.isLt⟩,
        fun _ _ heq ↦ Fin.ext (congrArg Fin.val (eB.injective heq))⟩, hmap_S' S,
        Finset.card_sdiff_of_subset hCS, hSk, hC]
    · intro S' hS'
      have hdisj : Disjoint C (S'.map ⟨fun p : Fin R'.numCols ↦ eB ⟨p.val, p.isLt⟩,
          fun _ _ heq ↦ Fin.ext (congrArg Fin.val (eB.injective heq))⟩) :=
        Finset.disjoint_left.mpr fun c hcC hcM ↦ by
          obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hcM
          exact (Finset.mem_sdiff.mp (EB.orderEmbOfFin_mem hEB_r ⟨p.val, p.isLt⟩)).2 hcC
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hC, Finset.card_map, (Finset.mem_filter.mp hS').2]
      omega
    · intro S hS; obtain ⟨_, hCS, _⟩ := Finset.mem_filter.mp hS; ext c
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun hc ↦ hCS hc) (by rintro ⟨p, hpS, rfl⟩; exact hpS),
        fun hcS ↦ by
          by_cases hcC : c ∈ C
          · exact Or.inl hcC
          · obtain ⟨p, rfl⟩ := heB_mem c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcC⟩)
            exact Or.inr ⟨⟨p.val, p.isLt⟩, hcS, rfl⟩⟩
    · intro S' _; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
      exact ⟨fun h ↦ h.elim
          (fun hcC ↦ absurd hcC
            (Finset.mem_sdiff.mp (EB.orderEmbOfFin_mem hEB_r ⟨p.val, p.isLt⟩)).2)
          fun ⟨p', hp', heq⟩ ↦ (Fin.ext (congrArg Fin.val (eB.injective heq)) : p' = p) ▸ hp',
        fun hp ↦ Or.inr ⟨p, hp, rfl⟩⟩
    · intro S _; rfl
  · rw [Finset.filter_eq_empty_iff.mpr fun rc _ ⟨hnum_eq, hdecomp⟩ ↦ hk (by
        rw [← hC, ← hnum_eq, ← card_rookColSet rc, rookColSet_def]
        refine Finset.card_le_card_of_injOn (fun c : Fin n ↦ ⟨c.val, c.isLt⟩)
          (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hspec := ((isModShiftedColDecomp_iff rc C).mp
              ((modShiftedColDecomp_eq_iff rc C).mp hdecomp)).1 c hc
            exact hspec.1⟩)
          (fun _ _ _ _ heq ↦ Fin.ext (congrArg Fin.val heq))),
      Finset.sum_empty]

/-- Fiber-sum identity over all modified pre-weight placements on `shiftedStaircaseBoard n 1`
with `k` rooks whose modified column decomposition subset has cardinality `n - r` (`r ≤ n`). -/
theorem sum_modWeight_shiftedColDecomp_eq (n : ℕ) (α s h : ℝ) {q : ℝ} (hq : 0 < q)
    (k : ℕ) {r : ℕ} (hr : r ≤ n) :
    (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement (shiftedStaircaseBoard n 1) ↦
        rc.numRooks = k ∧ (modShiftedColDecomp rc).card = n - r),
      modPreWeightTotalWith α s h q rc) =
      if n - r ≤ k then
        h ^ (n - r) * q ^ ((r : ℝ) * α) * QAnalogue.qBinom (q ^ s) n r *
          realRookNumber (staircaseBoard r) s h q (k - (n - r)) *
          ∏ i ∈ Finset.range (n - r), qIntReal q (α + s * (i : ℝ))
      else 0 := by
  classical
  have hpart :
      (∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement (shiftedStaircaseBoard n 1) ↦
          rc.numRooks = k ∧ (modShiftedColDecomp rc).card = n - r),
        modPreWeightTotalWith α s h q rc) =
      ∑ C ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun C ↦ C.card = n - r),
        ∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement (shiftedStaircaseBoard n 1) ↦
          rc.numRooks = k ∧ modShiftedColDecomp rc = C),
        modPreWeightTotalWith α s h q rc := by
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_congr (by ext rc; simp [and_comm]) fun _ _ ↦ rfl
    · exact fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun rc h1 h2 ↦
        hne (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2)
  rw [hpart]
  split_ifs with hk
  · rw [Finset.sum_congr rfl fun C hC ↦ by
      rw [sum_modWeight_shiftedColDecomp_subset n α s h hq k hr (Finset.mem_filter.mp hC).2,
        ite_eq_left_iff.mpr fun h ↦ absurd hk h]]
    trans (h ^ (n - r) * q ^ ((r : ℝ) * α) *
          realRookNumber (staircaseBoard r) s h q (k - (n - r)) *
          ∏ i ∈ Finset.range (n - r), qIntReal q (α + s * (i : ℝ))) *
        ∑ C ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun C ↦ C.card = n - r),
          (q ^ s) ^ (∑ i ∈ Finset.univ \ C, (C.filter (i < ·)).card)
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [sum_rpow_sdiff_filter_card q s hr]; ring
  · exact Finset.sum_eq_zero fun C hC ↦ by
      rw [sum_modWeight_shiftedColDecomp_subset n α s h hq k hr (Finset.mem_filter.mp hC).2,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- Partition identity for modified pre-weight rook numbers on `shiftedStaircaseBoard n 1`
with bottom-cell default `α` (`0 < q`). -/
theorem modRealRookNumberWith_shifted_eq_sum (n : ℕ) (α s h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    modRealRookNumberWith α (shiftedStaircaseBoard n 1) s h q k =
      ∑ r ∈ Finset.Icc (n - k) n,
        h ^ (n - r) * q ^ ((r : ℝ) * α) * QAnalogue.qBinom (q ^ s) n r *
          realRookNumber (staircaseBoard r) s h q (k - (n - r)) *
          ∏ i ∈ Finset.range (n - r), qIntReal q (α + s * (i : ℝ)) := by
  classical
  rcases lt_or_ge n k with hnk | hkn
  · rw [modRealRookNumberWith_def, Finset.filter_eq_empty_iff.mpr fun rc _ hnum ↦ by
      have hle : rc.numRooks ≤ (shiftedStaircaseBoard n 1).numCols := by
        rw [← card_rookColSet rc]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      change n < k at hnk
      change rc.numRooks ≤ n at hle
      omega, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
    rw [realRookNumber_eq_zero_of_numCols_lt (staircaseBoard r) s h q (by change r < _; omega)]
    ring
  · rw [modRealRookNumberWith_def]
    trans ∑ r ∈ Finset.Icc (n - k) n,
        ∑ rc ∈ Finset.univ.filter (fun rc : ColPlacement (shiftedStaircaseBoard n 1) ↦
          rc.numRooks = k ∧ (modShiftedColDecomp rc).card = n - r),
        modPreWeightTotalWith α s h q rc
    · rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr (Finset.ext fun rc ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
        refine ⟨fun hkrc ↦ ?_, fun ⟨_, _, hkrc, _⟩ ↦ hkrc⟩
        have hle_n : (modShiftedColDecomp rc).card ≤ n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        have hle_k : (modShiftedColDecomp rc).card ≤ k := by
          rw [← hkrc, ← card_rookColSet rc, rookColSet_def]
          exact Finset.card_le_card_of_injOn (fun c : Fin n ↦ ⟨c.val, c.isLt⟩)
            (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ((isModShiftedColDecomp_iff rc _).mp (modShiftedColDecomp_spec rc)).1 c hc |>.1⟩)
            (fun _ _ _ _ heq ↦ Fin.ext (congrArg Fin.val heq))
        exact ⟨n - (modShiftedColDecomp rc).card, ⟨by omega, by omega⟩, hkrc, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ hne
        have h1 : r₁ ≤ n := (Finset.mem_Icc.mp hr₁).2
        have h2 : r₂ ≤ n := (Finset.mem_Icc.mp hr₂).2
        exact Finset.disjoint_left.mpr fun rc hm1 hm2 ↦ hne (by
          have := (Finset.mem_filter.mp hm1).2.2
          have := (Finset.mem_filter.mp hm2).2.2
          omega)
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨_, hr2⟩ := Finset.mem_Icc.mp hr
      rw [sum_modWeight_shiftedColDecomp_eq n α s h hq k hr2,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n - r ≤ k) h]

/-- Partition identity for pre-weight rook numbers on `shiftedStaircaseBoard n 1`
with bottom-cell default `α` (`0 < q`), obtained via modified pre-weight invariance Eq. (39). -/
theorem realRookNumberWith_shifted_eq_sum (n : ℕ) (α s h : ℝ) {q : ℝ} (hq : 0 < q) (k : ℕ) :
    realRookNumberWith α (shiftedStaircaseBoard n 1) s h q k =
      ∑ r ∈ Finset.Icc (n - k) n,
        h ^ (n - r) * q ^ ((r : ℝ) * α) * QAnalogue.qBinom (q ^ s) n r *
          realRookNumber (staircaseBoard r) s h q (k - (n - r)) *
          ∏ i ∈ Finset.range (n - r), qIntReal q (α + s * (i : ℝ)) := by
  rw [realRookNumberWith_shifted_eq_mod α n s h hq k,
    modRealRookNumberWith_shifted_eq_sum n α s h hq k]

end ModifiedShiftedStaircaseFiber

end Papers.arxiv_1407_3343

end
