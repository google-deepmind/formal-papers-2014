module

public import Papers.arxiv_1412_5842.OptimalTIdentifying
public import Papers.arxiv_1412_5842.TwoIdentifying

/-!
# Variant Optimal `1`-Identifying Code (`n ≥ 3`) — Theorem 3.8

This module formalizes Theorem 3.8 (`\label{MPT10}`, lines 387–396) of Debra Boutin, Victoria
Horan Goliber, and Mikko Pelto, *Identifying Codes on Directed De Bruijn Graphs*,
`arXiv:1412.5842v3`:

1. **Counterexample to the literal second branch**
   (`not_card_oneIdentVariantLiteralCode_fin_two_four`):
   The printed second branch omits `"or almost ℓ-periodic"`. At `(d, n) = (2, 4)`, the literal set
     `oneIdentVariantLiteralCode (Fin 2) 4` has cardinality `12 ≠ 8` and contains both
     `[0, 1, 0, 0]` and `[0, 1, 0, 1]`.
2. **Repaired construction (`oneIdentVariantCode`)**:
   - Replacing `IsMinimalPeriodic l` in the second branch by
     `IsPeriodicOrAlmostMinimal l` (`IsMinimalPeriodic l ∨ IsAlmostMinimalPeriodic l`) yields
     a `1`-identifying code for every additive commutative group alphabet `α` with
     `2 ≤ Fintype.card α` and `3 ≤ n` (`isIdentifyingCode_oneIdentVariantCode`) of optimal
     cardinality `d^{n-1}(d - 1)` (`card_oneIdentVariantCode`,
     `identCodeNum_one_deBruijn_eq_of_three_le`).

## Main declarations

- `IsPeriodicOrAlmostMinimal`, `isPeriodicOrAlmostMinimal_iff_of_le`
- `oneIdentVariantLiteralCode`, `not_card_oneIdentVariantLiteralCode_fin_two_four`
- `oneIdentVariantCode`, `card_oneIdentVariantCode`, `isIdentifyingCode_oneIdentVariantCode`,
  `identCodeNum_one_deBruijn_eq_of_three_le`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Theorem 3.8 (`\label{MPT10}`, lines 387–396): `oneIdentVariantLiteralCode`,
    `not_card_oneIdentVariantLiteralCode_fin_two_four`, `oneIdentVariantCode`,
    `card_oneIdentVariantCode`, `isIdentifyingCode_oneIdentVariantCode`,
    `identCodeNum_one_deBruijn_eq_of_three_le`.

## Formalization notes

- Theorem 3.8 (`\label{MPT10}`, lines 387–396) omits `"or almost ℓ-periodic"` in the second
  branch of `S`. At `(d, n) = (2, 4)`, the literal set has cardinality `12 ≠ 8` (`[0, 1, 0, 0]`
  enters the first branch at `m = 0, l = 2`, while `[0, 1, 0, 1]` enters the literal second
  branch). Formalized with `IsMinimalPeriodic l ∨ IsAlmostMinimalPeriodic l` in both branches;
  see `Papers/arxiv_1412_5842/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set
open scoped Papers.arxiv_1412_5842

/-! ### 1. Shared Periodicity & Word Helpers -/

section SharedHelpers

/-- A word `w` is either minimally `l`-periodic or almost minimally `l`-periodic. -/
def IsPeriodicOrAlmostMinimal {α : Type*} (l : ℕ) (w : List α) : Prop :=
  w.IsMinimalPeriodic l ∨ w.IsAlmostMinimalPeriodic l

/-- Decidable canonical characterization of `IsPeriodicOrAlmostMinimal l w` when
`l ≤ w.length`. -/
theorem isPeriodicOrAlmostMinimal_iff_of_le {α : Type*} {l : ℕ} {w : List α}
    (hlw : l ≤ w.length) :
    IsPeriodicOrAlmostMinimal l w ↔
      if 2 * l ≤ w.length then w.IsMinimalPeriodic l
      else 0 < l ∧ w.HasWordPeriod l ∧
        (w ++ (w.take l).drop (w.length - l)).IsMinimalPeriodic l := by
  by_cases h2l : 2 * l ≤ w.length
  · simp only [IsPeriodicOrAlmostMinimal, h2l, ↓reduceIte]
    exact ⟨fun h ↦ h.elim id (fun ha ↦ absurd h2l (not_le_of_gt ha.2.1)), Or.inl⟩
  · have hlt : w.length < 2 * l := Nat.lt_of_not_ge h2l
    simp only [IsPeriodicOrAlmostMinimal, h2l, ↓reduceIte]
    rw [← List.isAlmostMinimalPeriodic_iff_canonical_of_le hlw hlt]
    exact ⟨fun h ↦ h.elim (fun hm ↦ absurd hm.two_mul_le_length h2l) id, Or.inr⟩

lemma isAlmostMinimalPeriodic_iff_finFun {α : Type*} {l : ℕ} {w : List α} :
    w.IsAlmostMinimalPeriodic l ↔
      0 < l ∧ w.length < 2 * l ∧
        ∃ f : Fin (2 * l - w.length) → α, (w ++ List.ofFn f).IsMinimalPeriodic l := by
  constructor
  · rintro ⟨hl, hlt, w', hw', hmin⟩
    refine ⟨hl, hlt, fun i ↦ w'[i.1]'(by omega), ?_⟩
    have : List.ofFn (fun i : Fin (2 * l - w.length) ↦ w'[i.1]'(by omega)) = w' :=
      List.ext_getElem (by simp [hw']) fun i hi1 hi2 ↦ by simp
    rwa [this]
  · rintro ⟨hl, hlt, f, hmin⟩
    exact ⟨hl, hlt, List.ofFn f, by simp, hmin⟩

/-- Decidability of `IsPeriodicOrAlmostMinimal l w` over finite alphabets with decidable equality.
-/
scoped instance instDecidableIsPeriodicOrAlmostMinimal {α : Type*} [Fintype α] [DecidableEq α]
    (l : ℕ) (w : List α) : Decidable (IsPeriodicOrAlmostMinimal l w) :=
  if hlw : l ≤ w.length then
    decidable_of_iff _ (isPeriodicOrAlmostMinimal_iff_of_le hlw).symm
  else
    decidable_of_iff (w.IsMinimalPeriodic l ∨
        (0 < l ∧ w.length < 2 * l ∧
          ∃ f : Fin (2 * l - w.length) → α, (w ++ List.ofFn f).IsMinimalPeriodic l))
      (Iff.or Iff.rfl isAlmostMinimalPeriodic_iff_finFun).symm

private lemma getElem_eq_of_take_eq' {α : Type*} {u v : List α} {k i : ℕ}
    (htake : u.take k = v.take k) (hik : i < k) (hiu : i < u.length) (hiv : i < v.length) :
    u[i]'hiu = v[i]'hiv := by
  have h := congrArg (fun l : List α ↦ l[i]?) htake
  simpa [List.getElem?_eq_getElem (by rw [List.length_take]; omega : i < (u.take k).length),
    List.getElem?_eq_getElem (by rw [List.length_take]; omega : i < (v.take k).length),
    List.getElem_take] using h

end SharedHelpers

/-! ### 2. Theorem 3.8: Repaired `1`-Identifying Code (`n ≥ 3`) -/

section Theorem311

/-- The literal printed code from Theorem 3.8 (`\label{MPT10}`, lines 387–396), which omits
`"or almost ℓ-periodic"` in the second branch (`n ≥ 3`). -/
def oneIdentVariantLiteralCode (α : Type*) [AddCommGroup α] [Fintype α] [DecidableEq α]
    (n : ℕ) : Finset (DeBruijnVertex α n) :=
  if hn : 3 ≤ n then
    Finset.univ.filter fun x : DeBruijnVertex α n ↦
      (∃ m : α, ∃ l : Fin 2,
        IsPeriodicOrAlmostMinimal (l.1 + 1) ((deBruijnShiftAt x 0 m).val.take (n - 1)) ∧
        ¬ IsPeriodicOrAlmostMinimal (l.1 + 1) (((deBruijnShiftAt x 0 m).val.take (n - 1)) ++
          [x.val[n - 1]'(by rw [x.length_val]; omega) + m])) ∨
      (x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[n - 1]'(by rw [x.length_val]; omega) ∧
        ∀ m : α, ∀ l : Fin 2,
          ¬ ((deBruijnShiftAt x 0 m).val.take (n - 1)).IsMinimalPeriodic (l.1 + 1))
  else ∅

/-- **Counterexample to the literal statement of Theorem 3.8**: at
`(d, n) = (2, 4)`, `oneIdentVariantLiteralCode (Fin 2) 4` has cardinality `12 ≠ 8` and contains
both `[0, 1, 0, 0]` and `[0, 1, 0, 1]`. -/
theorem not_card_oneIdentVariantLiteralCode_fin_two_four :
    (oneIdentVariantLiteralCode (Fin 2) 4).card = 12 ∧
      (oneIdentVariantLiteralCode (Fin 2) 4).card ≠ 2 ^ (4 - 1) * (2 - 1) ∧
      DeBruijnVertex.mk [0, 1, 0, 0] rfl ∈ oneIdentVariantLiteralCode (Fin 2) 4 ∧
      DeBruijnVertex.mk [0, 1, 0, 1] rfl ∈ oneIdentVariantLiteralCode (Fin 2) 4 := by
  have hmem_iff (x : DeBruijnVertex (Fin 2) 4) :
      x ∈ oneIdentVariantLiteralCode (Fin 2) 4 ↔
        x.val[1]'(by rw [x.length_val]; omega) ≠ x.val[2]'(by rw [x.length_val]; omega) ∨
          x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[3]'(by rw [x.length_val]; omega) := by
    simp only [oneIdentVariantLiteralCode, show 3 ≤ 4 by decide, ↓reduceDIte, Finset.mem_filter,
      Finset.mem_univ, true_and]
    let x0 := x.val[0]'(by rw [x.length_val]; omega)
    let x1 := x.val[1]'(by rw [x.length_val]; omega)
    let x2 := x.val[2]'(by rw [x.length_val]; omega)
    let x3 := x.val[3]'(by rw [x.length_val]; omega)
    have hsub (m : Fin 2) : (deBruijnShiftAt x 0 m).val.take 3 = [x0 + m, x1, x2] := by
      refine List.ext_getElem (by simp [x.length_val]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_take, val_deBruijnShiftAt]
      rcases i with _ | _ | _ | i
      · exact getElem_listShiftAt_self (by rw [x.length_val]; omega) m
      · exact getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by omega) m
      · exact getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by omega) m
      · simp at hi2; omega
    have hext (m : Fin 2) :
        (deBruijnShiftAt x 0 m).val.take 3 ++ [x3 + m] = [x0 + m, x1, x2, x3 + m] := by
      rw [hsub m]; rfl
    have hp1_sub (m : Fin 2) :
        IsPeriodicOrAlmostMinimal 1 ([x0 + m, x1, x2] : List (Fin 2)) ↔
          x0 + m = x1 ∧ x1 = x2 := by
      rw [isPeriodicOrAlmostMinimal_iff_of_le (by simp)]
      have h2l : 2 * 1 ≤ ([x0 + m, x1, x2] : List (Fin 2)).length := by simp
      simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
        List.hasWordPeriod_iff]
      constructor
      · rintro ⟨⟨_, _, h⟩, _⟩
        exact ⟨(h 0 (by simp)).symm, (h 1 (by simp)).symm⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨by decide, trivial, fun i hi ↦ ?_⟩, fun k hk0 hk1 ↦ by omega⟩
        rcases i with _ | _ | i <;> [exact h1.symm; exact h2.symm; (simp at hi; omega)]
    have hp1_ext (m : Fin 2) :
        IsPeriodicOrAlmostMinimal 1 ([x0 + m, x1, x2, x3 + m] : List (Fin 2)) ↔
          x0 + m = x1 ∧ x1 = x2 ∧ x2 = x3 + m := by
      rw [isPeriodicOrAlmostMinimal_iff_of_le (by simp)]
      have h2l : 2 * 1 ≤ ([x0 + m, x1, x2, x3 + m] : List (Fin 2)).length := by simp
      simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
        List.hasWordPeriod_iff]
      constructor
      · rintro ⟨⟨_, _, h⟩, _⟩
        exact ⟨(h 0 (by simp)).symm, (h 1 (by simp)).symm, (h 2 (by simp)).symm⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨by decide, trivial, fun i hi ↦ ?_⟩, fun k hk0 hk1 ↦ by omega⟩
        rcases i with _ | _ | _ | i <;>
          [exact h1.symm; exact h2.symm; exact h3.symm; (simp at hi; omega)]
    have hp2_sub (m : Fin 2) :
        IsPeriodicOrAlmostMinimal 2 ([x0 + m, x1, x2] : List (Fin 2)) ↔
          x1 ≠ x2 ∧ x0 + m = x2 := by
      rw [isPeriodicOrAlmostMinimal_iff_of_le (by simp)]
      have h2l : ¬ 2 * 2 ≤ ([x0 + m, x1, x2] : List (Fin 2)).length := by simp
      simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
        List.hasWordPeriod_iff]
      constructor
      · rintro ⟨_, hper, _, hmin⟩
        have h02 : x0 + m = x2 := (hper 0 (by simp)).symm
        refine ⟨fun h12 ↦ hmin 1 (by decide) (by decide) fun i hi ↦ ?_, h02⟩
        simp only [List.length_append, List.length_drop, List.length_take, List.length_cons,
          List.length_nil] at hi
        rcases i with _ | _ | _ | i
        · exact (h02.trans h12.symm).symm
        · exact h12.symm
        · exact h12
        · omega
      · rintro ⟨h12, h02⟩
        refine ⟨by decide, fun i hi ↦ ?_, ⟨by decide, by simp, fun i hi ↦ ?_⟩,
          fun k hk0 hk2 hper ↦ ?_⟩
        · rcases i with _ | i <;> [exact h02.symm; (simp at hi; omega)]
        · rcases i with _ | _ | i <;> [exact h02.symm; rfl; (simp at hi; omega)]
        · obtain rfl : k = 1 := by omega
          exact h12 (hper 1 (by simp)).symm
    have hp2_ext (m : Fin 2) :
        IsPeriodicOrAlmostMinimal 2 ([x0 + m, x1, x2, x3 + m] : List (Fin 2)) ↔
          x1 ≠ x2 ∧ x0 + m = x2 ∧ x1 = x3 + m := by
      rw [isPeriodicOrAlmostMinimal_iff_of_le (by simp)]
      have h2l : 2 * 2 ≤ ([x0 + m, x1, x2, x3 + m] : List (Fin 2)).length := by simp
      simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
        List.hasWordPeriod_iff]
      constructor
      · rintro ⟨⟨_, _, hper⟩, hmin⟩
        have h02 : x0 + m = x2 := (hper 0 (by simp)).symm
        have h13 : x1 = x3 + m := (hper 1 (by simp)).symm
        refine ⟨fun h12 ↦ hmin 1 (by decide) (by decide) fun i hi ↦ ?_, h02, h13⟩
        rcases i with _ | _ | _ | i
        · exact (h02.trans h12.symm).symm
        · exact h12.symm
        · exact (h12.symm.trans h13).symm
        · simp at hi; omega
      · rintro ⟨h12, h02, h13⟩
        refine ⟨⟨by decide, trivial, fun i hi ↦ ?_⟩, fun k hk0 hk2 hper ↦ ?_⟩
        · rcases i with _ | _ | i <;> [exact h02.symm; exact h13.symm; (simp at hi; omega)]
        · obtain rfl : k = 1 := by omega
          exact h12 (hper 1 (by simp)).symm
    have hmin2_false (m : Fin 2) :
        ¬ ([x0 + m, x1, x2] : List (Fin 2)).IsMinimalPeriodic 2 := by
      intro h; have := h.two_mul_le_length; simp at this
    have hmin1_iff (m : Fin 2) :
        ([x0 + m, x1, x2] : List (Fin 2)).IsMinimalPeriodic 1 ↔ x0 + m = x1 ∧ x1 = x2 := by
      rw [List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff, List.hasWordPeriod_iff]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
      constructor
      · rintro ⟨⟨_, _, h⟩, _⟩; exact ⟨(h 0 (by simp)).symm, (h 1 (by simp)).symm⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨by decide, by decide, fun i hi ↦ ?_⟩, fun k hk0 hk1 ↦ by omega⟩
        rcases i with _ | _ | i <;> [exact h1.symm; exact h2.symm; omega]
    constructor
    · rintro (⟨m, ⟨_ | l, hl⟩, hsub_p, hnot_ext⟩ | ⟨hne, _⟩)
      · rw [hsub m, hp1_sub] at hsub_p
        rw [hext m, hp1_ext] at hnot_ext
        right
        intro h03
        exact hnot_ext ⟨hsub_p.1, hsub_p.2, by rw [← hsub_p.2, ← hsub_p.1, show x0 = x3 from h03]⟩
      · obtain rfl : l = 0 := by omega
        rw [hsub m, hp2_sub] at hsub_p
        exact Or.inl hsub_p.1
      · exact Or.inr hne
    · rintro (h12 | h03)
      · by_cases h03 : x0 = x3
        · refine Or.inl ⟨x2 - x0, (⟨1, by decide⟩ : Fin 2), ?_, ?_⟩
          · rw [hsub, hp2_sub]; exact ⟨h12, add_sub_cancel _ _⟩
          · rw [hext, hp2_ext]
            rintro ⟨_, _, h13⟩
            have h30 : x3 = x0 := h03.symm
            revert h12 h13
            rw [h30, add_sub_cancel]
            intro h12 h12'; exact h12 h12'
        · refine Or.inr ⟨h03, fun m l ↦ ?_⟩
          rcases l with ⟨_ | l, hl⟩
          · rw [hsub m, hmin1_iff]; rintro ⟨_, h⟩; exact h12 h
          · obtain rfl : l = 0 := by omega
            change ¬ ((deBruijnShiftAt x 0 m).val.take 3).IsMinimalPeriodic 2
            rw [hsub m]; exact hmin2_false m
      · by_cases h12 : x1 = x2
        · refine Or.inl ⟨x1 - x0, (⟨0, by decide⟩ : Fin 2), ?_, ?_⟩
          · rw [hsub, hp1_sub]; exact ⟨add_sub_cancel _ _, h12⟩
          · rw [hext, hp1_ext]
            rintro ⟨_, _, h23⟩
            apply h03
            calc x0 = x1 - (x1 - x0) := by abel
              _ = x2 - (x1 - x0) := by rw [h12]
              _ = x3 := (eq_sub_of_add_eq h23.symm).symm
        · refine Or.inr ⟨h03, fun m l ↦ ?_⟩
          rcases l with ⟨_ | l, hl⟩
          · rw [hsub m, hmin1_iff]; rintro ⟨_, h⟩; exact h12 h
          · obtain rfl : l = 0 := by omega
            change ¬ ((deBruijnShiftAt x 0 m).val.take 3).IsMinimalPeriodic 2
            rw [hsub m]; exact hmin2_false m
  have hcard_eq : (oneIdentVariantLiteralCode (Fin 2) 4).card =
      (Finset.univ.filter fun x : DeBruijnVertex (Fin 2) 4 ↦
        x.val[1]'(by rw [x.length_val]; omega) ≠ x.val[2]'(by rw [x.length_val]; omega) ∨
        x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[3]'(by rw [x.length_val]; omega)).card :=
    congrArg Finset.card (Finset.ext fun x ↦ by
      simpa [Finset.mem_filter, Finset.mem_univ] using hmem_iff x)
  have h12 : (Finset.univ.filter fun x : DeBruijnVertex (Fin 2) 4 ↦
      x.val[1]'(by rw [x.length_val]; omega) ≠ x.val[2]'(by rw [x.length_val]; omega) ∨
      x.val[0]'(by rw [x.length_val]; omega) ≠
        x.val[3]'(by rw [x.length_val]; omega)).card = 12 := by
    decide
  rw [hcard_eq, h12, hmem_iff, hmem_iff]
  exact ⟨rfl, by decide, by decide, by decide⟩

/-- The repaired `1`-identifying code from Theorem 3.8 for `n ≥ 3`, testing
`IsPeriodicOrAlmostMinimal l` (`IsMinimalPeriodic l ∨ IsAlmostMinimalPeriodic l`) in both
branches. -/
def oneIdentVariantCode (α : Type*) [AddCommGroup α] [Fintype α] [DecidableEq α]
    (n : ℕ) : Finset (DeBruijnVertex α n) :=
  if hn : 3 ≤ n then
    Finset.univ.filter fun x : DeBruijnVertex α n ↦
      (∃ m : α, ∃ l : Fin 2,
        IsPeriodicOrAlmostMinimal (l.1 + 1) ((deBruijnShiftAt x 0 m).val.take (n - 1)) ∧
        ¬ IsPeriodicOrAlmostMinimal (l.1 + 1) (((deBruijnShiftAt x 0 m).val.take (n - 1)) ++
          [x.val[n - 1]'(by rw [x.length_val]; omega) + m])) ∨
      (x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[n - 1]'(by rw [x.length_val]; omega) ∧
        ∀ m : α, ∀ l : Fin 2,
          ¬ IsPeriodicOrAlmostMinimal (l.1 + 1) ((deBruijnShiftAt x 0 m).val.take (n - 1)))
  else ∅

private lemma oneIdentVariantCode_three_eq {α : Type*} [AddCommGroup α] [Fintype α]
    [DecidableEq α] : oneIdentVariantCode α 3 = simpleOneIdentCode α 3 := by
  ext x
  dsimp only [oneIdentVariantCode]
  simp only [show 3 ≤ 3 by decide, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_simpleOneIdentCode_iff (by decide : 1 ≤ 3)]
  let x0 := x.val[0]'(by rw [x.length_val]; omega)
  let x1 := x.val[1]'(by rw [x.length_val]; omega)
  let x2 := x.val[2]'(by rw [x.length_val]; omega)
  have hsub (m : α) : ((deBruijnShiftAt x 0 m).val.take 2) = [x0 + m, x1] := by
    refine List.ext_getElem (by simp [x.length_val]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_take, val_deBruijnShiftAt]
    rcases i with _ | _ | i
    · exact getElem_listShiftAt_self (by rw [x.length_val]; omega) m
    · exact getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by decide : 1 ≠ 0) m
    · simp at hi2
  have hext (m : α) : ((deBruijnShiftAt x 0 m).val.take 2) ++ [x2 + m] = [x0 + m, x1, x2 + m] := by
    rw [hsub m]; rfl
  have hp1_sub (m : α) : IsPeriodicOrAlmostMinimal 1 ([x0 + m, x1] : List α) ↔ x0 + m = x1 := by
    rw [isPeriodicOrAlmostMinimal_iff_of_le (by simp)]
    have h2l : 2 * 1 ≤ ([x0 + m, x1] : List α).length := by simp
    simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
      List.hasWordPeriod_iff]
    constructor
    · rintro ⟨⟨_, _, h⟩, _⟩
      exact (h 0 (by simp)).symm
    · intro h
      refine ⟨⟨by decide, trivial, fun i hi ↦ ?_⟩, fun k hk0 hk1 ↦ by omega⟩
      rcases i with _ | i <;> [exact h.symm; simp at hi]
  have hp1_ext (m : α) :
      IsPeriodicOrAlmostMinimal 1 ([x0 + m, x1, x2 + m] : List α) ↔ x0 + m = x1 ∧ x1 = x2 + m := by
    rw [isPeriodicOrAlmostMinimal_iff_of_le (by simp)]
    have h2l : 2 * 1 ≤ ([x0 + m, x1, x2 + m] : List α).length := by simp
    simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
      List.hasWordPeriod_iff]
    constructor
    · rintro ⟨⟨_, _, h⟩, _⟩
      exact ⟨(h 0 (by simp)).symm, (h 1 (by simp)).symm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by decide, trivial, fun i hi ↦ ?_⟩, fun k hk0 hk1 ↦ by omega⟩
      rcases i with _ | _ | i <;> [exact h1.symm; exact h2.symm; (simp at hi; omega)]
  have hp2_sub (m : α) : IsPeriodicOrAlmostMinimal 2 ([x0 + m, x1] : List α) ↔ x0 + m ≠ x1 := by
    rw [isPeriodicOrAlmostMinimal_iff_of_le (by simp)]
    have h2l : ¬ 2 * 2 ≤ ([x0 + m, x1] : List α).length := by simp
    simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
      List.hasWordPeriod_iff]
    constructor
    · rintro ⟨_, _, _, hmin⟩ h01
      apply hmin 1 (by decide) (by decide)
      intro i hi
      simp only [List.length_append, List.length_drop, List.length_take, List.length_cons,
        List.length_nil] at hi
      rcases i with _ | _ | _ | i <;> [exact h01.symm; exact h01; exact h01.symm; omega]
    · intro hne
      refine ⟨by decide, fun i hi ↦ by simp at hi, ⟨by decide, by simp, fun i hi ↦ ?_⟩,
        fun k hk0 hk2 hper ↦ ?_⟩
      · rcases i with _ | _ | i <;> [rfl; rfl; (simp at hi; omega)]
      · obtain rfl : k = 1 := by omega
        exact hne (hper 0 (by simp)).symm
  have hp2_ext (m : α) :
      IsPeriodicOrAlmostMinimal 2 ([x0 + m, x1, x2 + m] : List α) ↔
        x0 + m ≠ x1 ∧ x0 + m = x2 + m := by
    rw [isPeriodicOrAlmostMinimal_iff_of_le (by simp)]
    have h2l : ¬ 2 * 2 ≤ ([x0 + m, x1, x2 + m] : List α).length := by simp
    simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
      List.hasWordPeriod_iff]
    constructor
    · rintro ⟨_, hper, _, hmin⟩
      have h02 : x0 + m = x2 + m := (hper 0 (by simp)).symm
      refine ⟨fun h01 ↦ ?_, h02⟩
      apply hmin 1 (by decide) (by decide)
      intro i hi
      simp only [List.length_append, List.length_drop, List.length_take, List.length_cons,
        List.length_nil] at hi
      rcases i with _ | _ | _ | i
      · exact h01.symm
      · rw [← h02]; exact h01
      · rw [← h02]; exact h01.symm
      · omega
    · rintro ⟨hne, h02⟩
      refine ⟨by decide, fun i hi ↦ ?_, ⟨by decide, by simp, fun i hi ↦ ?_⟩,
        fun k hk0 hk2 hper ↦ ?_⟩
      · rcases i with _ | i <;> [exact h02.symm; (simp at hi; omega)]
      · rcases i with _ | _ | i <;> [exact h02.symm; rfl; (simp at hi; omega)]
      · obtain rfl : k = 1 := by omega
        exact hne (hper 0 (by simp)).symm
  constructor
  · rintro (⟨m, ⟨_ | l, hl⟩, hsub_p, hnot_ext⟩ | ⟨hne, _⟩)
    · rw [hsub m, hp1_sub] at hsub_p
      rw [hext m, hp1_ext] at hnot_ext
      intro h02
      apply hnot_ext
      refine ⟨hsub_p, ?_⟩
      rw [← hsub_p, show x0 = x2 from h02]
    · obtain rfl : l = 0 := by omega
      rw [hsub m, hp2_sub] at hsub_p
      rw [hext m, hp2_ext] at hnot_ext
      intro h02
      exact hnot_ext ⟨hsub_p, congrArg (· + m) h02⟩
    · exact hne
  · intro hne
    by_cases h01 : x0 = x1
    · refine Or.inl ⟨0, (⟨0, by decide⟩ : Fin 2), ?_, ?_⟩
      · rw [hsub 0, hp1_sub]; simpa using h01
      · rw [hext 0, hp1_ext]; rintro ⟨_, h12⟩; exact hne (h01.trans (by simpa using h12))
    · refine Or.inl ⟨0, (⟨1, by decide⟩ : Fin 2), ?_, ?_⟩
      · rw [hsub 0, hp2_sub]; simpa using h01
      · rw [hext 0, hp2_ext]; rintro ⟨_, h02⟩; exact hne (by simpa using h02)

private def isConstTail {α : Type*} {n : ℕ} (hn : 4 ≤ n)
    (x : DeBruijnVertex α n) : Prop :=
  ∀ i : ℕ, 1 ≤ i → (hi : i < n - 1) →
    x.val[i]'(by rw [x.length_val]; omega) = x.val[1]'(by rw [x.length_val]; omega)

private def isAltTail {α : Type*} {n : ℕ} (hn : 4 ≤ n)
    (x : DeBruijnVertex α n) : Prop :=
  x.val[1]'(by rw [x.length_val]; omega) ≠ x.val[2]'(by rw [x.length_val]; omega) ∧
  ∀ i : ℕ, 1 ≤ i → (hi : i + 2 < n - 1) →
    x.val[i]'(by rw [x.length_val]; omega) = x.val[i + 2]'(by rw [x.length_val]; omega)

private lemma isAltTail_iff_fin {α : Type*} {n : ℕ} (hn : 4 ≤ n)
    (x : DeBruijnVertex α n) :
    isAltTail hn x ↔
      x.val[1]'(by rw [x.length_val]; omega) ≠ x.val[2]'(by rw [x.length_val]; omega) ∧
      ∀ i : Fin (n - 3), 1 ≤ i.1 →
        x.val[i.1]'(by rw [x.length_val]; omega) =
          x.val[i.1 + 2]'(by rw [x.length_val]; omega) :=
  and_congr_right fun _ ↦
    ⟨fun h i hi ↦ h i.1 hi (by omega), fun h i hi1 hi2 ↦ h ⟨i, by omega⟩ hi1⟩

private instance instDecidableIsAltTail {α : Type*} [DecidableEq α] {n : ℕ} (hn : 4 ≤ n)
    (x : DeBruijnVertex α n) : Decidable (isAltTail hn x) :=
  decidable_of_iff _ (isAltTail_iff_fin hn x).symm

private lemma mem_oneIdentVariantCode_iff_of_four_le {α : Type*} [AddCommGroup α] [Fintype α]
    [DecidableEq α] {n : ℕ} (hn : 4 ≤ n) {x : DeBruijnVertex α n} :
    x ∈ oneIdentVariantCode α n ↔
      x.val[n - 1]'(by rw [x.length_val]; omega) ≠
        if isAltTail hn x then
          x.val[n - 3]'(by rw [x.length_val]; omega) +
            x.val[0]'(by rw [x.length_val]; omega) -
            x.val[2]'(by rw [x.length_val]; omega)
        else x.val[0]'(by rw [x.length_val]; omega) := by
  let w (m : α) := (deBruijnShiftAt x 0 m).val.take (n - 1)
  let ext (m : α) := w m ++ [x.val[n - 1]'(by rw [x.length_val]; omega) + m]
  have hw_len (m : α) : (w m).length = n - 1 := by
    rw [List.length_take, (deBruijnShiftAt x 0 m).length_val]; omega
  have hext_len (m : α) : (ext m).length = n := by
    rw [List.length_append, List.length_singleton, hw_len m]; omega
  have hw_zero (m : α) : (w m)[0]'(by rw [hw_len m]; omega) =
      x.val[0]'(by rw [x.length_val]; omega) + m := by
    simp only [w, List.getElem_take, val_deBruijnShiftAt]
    exact getElem_listShiftAt_self (by rw [x.length_val]; omega) m
  have hw_pos (m : α) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n - 1) :
      (w m)[i]'(by rw [hw_len m]; exact hi2) = x.val[i]'(by rw [x.length_val]; omega) := by
    simp only [w, List.getElem_take, val_deBruijnShiftAt]
    exact getElem_listShiftAt_ne (by rw [x.length_val]; omega) (by omega) m
  have hw_p1 (m : α) :
      IsPeriodicOrAlmostMinimal 1 (w m) ↔
        isConstTail hn x ∧ m = x.val[1]'(by rw [x.length_val]; omega) -
          x.val[0]'(by rw [x.length_val]; omega) := by
    rw [isPeriodicOrAlmostMinimal_iff_of_le (by rw [hw_len m]; omega)]
    have h2l : 2 * 1 ≤ (w m).length := by rw [hw_len m]; omega
    simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
      List.hasWordPeriod_iff]
    constructor
    · rintro ⟨⟨_, _, hper⟩, _⟩
      have hconst_w : ∀ i : ℕ, (hi : i < n - 1) →
          (w m)[i]'(by rw [hw_len m]; exact hi) = (w m)[0]'(by rw [hw_len m]; omega) := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih =>
          have hstep := hper i (by rw [hw_len m]; omega)
          exact hstep.trans (ih (by omega))
      have h01 : x.val[0]'(by rw [x.length_val]; omega) + m =
          x.val[1]'(by rw [x.length_val]; omega) := by
        have h1 := hconst_w 1 (by omega)
        rw [hw_zero, hw_pos m le_rfl (by omega)] at h1
        exact h1.symm
      refine ⟨fun i hi1 hi2 ↦ ?_, eq_sub_of_add_eq' h01⟩
      have hi_eq := (hconst_w i hi2).trans (hconst_w 1 (by omega)).symm
      rwa [hw_pos m hi1 hi2, hw_pos m le_rfl (by omega)] at hi_eq
    · rintro ⟨hconst, rfl⟩
      refine ⟨⟨by decide, trivial, fun i hi ↦ ?_⟩, fun k hk0 hk1 ↦ by omega⟩
      rw [hw_len _] at hi
      rcases eq_or_lt_of_le (Nat.zero_le i) with hi0 | hi_pos
      · subst hi0
        rw [hw_pos _ le_rfl (by omega), hw_zero, add_sub_cancel]
      · rw [hw_pos _ (by omega) (by omega), hw_pos _ hi_pos (by omega),
          hconst (i + 1) (by omega) (by omega), hconst i hi_pos (by omega)]
  have hext_p1 (m : α) (hw1 : IsPeriodicOrAlmostMinimal 1 (w m)) :
      IsPeriodicOrAlmostMinimal 1 (ext m) ↔
        x.val[n - 1]'(by rw [x.length_val]; omega) = x.val[0]'(by rw [x.length_val]; omega) := by
    obtain ⟨hconst, hm_eq⟩ := (hw_p1 m).mp hw1
    subst hm_eq
    let m₀ := x.val[1]'(by rw [x.length_val]; omega) - x.val[0]'(by rw [x.length_val]; omega)
    change IsPeriodicOrAlmostMinimal 1 (ext m₀) ↔ _
    rw [isPeriodicOrAlmostMinimal_iff_of_le (by rw [hext_len]; omega)]
    have h2l : 2 * 1 ≤ (ext m₀).length := by rw [hext_len]; omega
    simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff,
      List.hasWordPeriod_iff]
    have hper_w := ((hw_p1 m₀).mpr ⟨hconst, rfl⟩).elim
      List.IsMinimalPeriodic.hasWordPeriod List.IsAlmostMinimalPeriodic.hasWordPeriod
    constructor
    · rintro ⟨⟨_, _, hper⟩, _⟩
      have hlast := hper (n - 2) (by rw [hext_len]; omega)
      have hleft : (ext m₀)[n - 2 + 1]'(by rw [hext_len]; omega) =
          x.val[n - 1]'(by rw [x.length_val]; omega) + m₀ := by
        simp only [ext, show n - 2 + 1 = n - 1 by omega]
        simp only [List.getElem_append_right (by rw [hw_len]; omega), hw_len, Nat.sub_self,
          List.getElem_cons_zero]
      have hright : (ext m₀)[n - 2]'(by rw [hext_len]; omega) =
          x.val[1]'(by rw [x.length_val]; omega) := by
        simp only [ext]
        rw [List.getElem_append_left (by rw [hw_len]; omega), hw_pos _ (by omega) (by omega)]
        exact hconst (n - 2) (by omega) (by omega)
      rw [hleft, hright] at hlast
      have := eq_sub_of_add_eq hlast
      dsimp only [m₀] at this
      rw [sub_sub_cancel] at this
      exact this
    · intro heq
      refine ⟨⟨by decide, trivial, fun i hi ↦ ?_⟩, fun k hk0 hk1 ↦ by omega⟩
      rw [hext_len] at hi
      by_cases hi_last : i + 1 < n - 1
      · simp only [ext]
        rw [List.getElem_append_left (by rw [hw_len]; exact hi_last),
          List.getElem_append_left (by rw [hw_len]; omega)]
        exact (List.hasWordPeriod_iff.mp hper_w) i (by rw [hw_len]; exact hi_last)
      · have hi_eq : i = n - 2 := by omega
        subst hi_eq
        simp only [ext]
        rw [List.getElem_append_right (by rw [hw_len]; omega),
          List.getElem_append_left (by rw [hw_len]; omega)]
        simp only [hw_len, show n - 2 + 1 - (n - 1) = 0 by omega, List.getElem_cons_zero]
        rw [hw_pos m₀ (by omega) (by omega), hconst (n - 2) (by omega) (by omega), heq]
        dsimp only [m₀]
        rw [add_sub_cancel]
  have hw_p2 (m : α) :
      IsPeriodicOrAlmostMinimal 2 (w m) ↔
        isAltTail hn x ∧ m = x.val[2]'(by rw [x.length_val]; omega) -
          x.val[0]'(by rw [x.length_val]; omega) := by
    have hm_per2 : (w m).HasWordPeriod 2 ↔
        x.val[0]'(by rw [x.length_val]; omega) + m = x.val[2]'(by rw [x.length_val]; omega) ∧
        ∀ i : ℕ, 1 ≤ i → (hi : i + 2 < n - 1) →
          x.val[i]'(by rw [x.length_val]; omega) = x.val[i + 2]'(by rw [x.length_val]; omega) := by
      rw [List.hasWordPeriod_iff]
      constructor
      · intro hper
        have h0 := hper 0 (by rw [hw_len]; omega)
        rw [hw_pos m (by omega) (by omega), hw_zero m] at h0
        refine ⟨h0.symm, fun i hi1 hi2 ↦ ?_⟩
        have hi := hper i (by rw [hw_len]; exact hi2)
        rw [hw_pos m (by omega) hi2, hw_pos m hi1 (by omega)] at hi
        exact hi.symm
      · rintro ⟨h02, hall⟩ i hi
        rw [hw_len] at hi
        rcases eq_or_lt_of_le (Nat.zero_le i) with hi0 | hi_pos
        · subst hi0
          rw [hw_pos m (by omega) (by omega), hw_zero m]
          exact h02.symm
        · rw [hw_pos m (by omega) hi, hw_pos m hi_pos (by omega)]
          exact (hall i hi_pos hi).symm
    have hnot1 : (w m).HasWordPeriod 2 →
        (¬ (w m).HasWordPeriod 1 ↔
          x.val[1]'(by rw [x.length_val]; omega) ≠
            x.val[2]'(by rw [x.length_val]; omega)) := by
      intro hper2
      obtain ⟨h02, hall⟩ := hm_per2.mp hper2
      constructor
      · intro hn1 h12
        apply hn1
        rw [List.hasWordPeriod_iff]
        intro i hi
        rw [hw_len] at hi
        have h01 : (w m)[0]'(by rw [hw_len m]; omega) = (w m)[1]'(by rw [hw_len m]; omega) := by
          rw [hw_zero, hw_pos m le_rfl (by omega), h02, h12]
        have heven : ∀ j : ℕ, (hj : j < n - 1) →
            (w m)[j]'(by rw [hw_len m]; exact hj) = (w m)[0]'(by rw [hw_len m]; omega) := by
          intro j hj
          rcases j with _ | _ | j
          · rfl
          · exact h01.symm
          · induction j using Nat.strong_induction_on with
            | ind j ih =>
              have hstep := (List.hasWordPeriod_iff.mp hper2) j (by rw [hw_len m]; exact hj)
              rcases j with _ | _ | j
              · exact hstep
              · exact hstep.trans h01.symm
              · exact hstep.trans (ih j (by omega) (by omega))
        exact (heven (i + 1) hi).trans (heven i (by omega)).symm
      · intro h12 hper1
        have h12' := (List.hasWordPeriod_iff.mp hper1) 1 (by rw [hw_len m]; omega)
        rw [hw_pos m (by omega) (by omega), hw_pos m le_rfl (by omega)] at h12'
        exact h12 h12'.symm
    by_cases h4 : 4 ≤ n - 1
    · rw [isPeriodicOrAlmostMinimal_iff_of_le (by rw [hw_len m]; omega)]
      have h2l : 2 * 2 ≤ (w m).length := by rw [hw_len m]; omega
      simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff]
      constructor
      · rintro ⟨⟨_, _, hper2⟩, hmin⟩
        have h12 : x.val[1]'(by rw [x.length_val]; omega) ≠
            x.val[2]'(by rw [x.length_val]; omega) :=
          (hnot1 hper2).mp (hmin 1 (by decide) (by decide))
        obtain ⟨h02, hall⟩ := hm_per2.mp hper2
        exact ⟨⟨h12, hall⟩, eq_sub_of_add_eq' h02⟩
      · rintro ⟨⟨h12, hall⟩, rfl⟩
        have hper2 : (w _).HasWordPeriod 2 := hm_per2.mpr ⟨add_sub_cancel _ _, hall⟩
        refine ⟨⟨by decide, trivial, hper2⟩, fun k hk0 hk2 ↦ ?_⟩
        obtain rfl : k = 1 := by omega
        exact (hnot1 hper2).mpr h12
    · have hn4 : n = 4 := by omega
      subst hn4
      rw [isPeriodicOrAlmostMinimal_iff_of_le (by rw [hw_len m]; omega)]
      have h2l : ¬ 2 * 2 ≤ (w m).length := by rw [hw_len m]; decide
      simp only [h2l, ↓reduceIte]
      constructor
      · rintro ⟨_, hper2, hmin⟩
        obtain ⟨h02, hall⟩ := hm_per2.mp hper2
        have h12 : x.val[1]'(by rw [x.length_val]; omega) ≠
            x.val[2]'(by rw [x.length_val]; omega) := by
          intro h12_eq
          apply hmin.2 1 (by decide) (by decide)
          rw [List.hasWordPeriod_iff]
          intro i hi
          have hlen4 : ((w m) ++ ((w m).take 2).drop ((w m).length - 2)).length = 4 := by
            simp [hw_len m]
          rw [hlen4] at hi
          have heq01 : (w m)[0]'(by rw [hw_len m]; omega) =
              (w m)[1]'(by rw [hw_len m]; omega) := by
            rw [hw_zero, hw_pos m le_rfl (by omega), h02, h12_eq]
          have heq12 : (w m)[1]'(by rw [hw_len m]; omega) =
              (w m)[2]'(by rw [hw_len m]; omega) := by
            rw [hw_pos m le_rfl (by omega), hw_pos m (by omega) (by omega), h12_eq]
          have hget (j : ℕ) (hj : j < 4) :
              ((w m) ++ ((w m).take 2).drop ((w m).length - 2))[j]'(by rw [hlen4]; exact hj) =
                (w m)[1]'(by rw [hw_len m]; omega) := by
            rcases j with _ | _ | _ | _ | j
            · rw [List.getElem_append_left (by rw [hw_len m]; omega)]; exact heq01
            · rw [List.getElem_append_left (by rw [hw_len m]; omega)]
            · rw [List.getElem_append_left (by rw [hw_len m]; omega)]; exact heq12.symm
            · rw [List.getElem_append_right (by rw [hw_len m])]
              simp [hw_len m]
            · omega
          exact (hget (i + 1) hi).trans (hget i (by omega)).symm
        exact ⟨⟨h12, hall⟩, eq_sub_of_add_eq' h02⟩
      · rintro ⟨⟨h12, hall⟩, rfl⟩
        let m₀ := x.val[2]'(by rw [x.length_val]; omega) - x.val[0]'(by rw [x.length_val]; omega)
        have hper2 : (w m₀).HasWordPeriod 2 := hm_per2.mpr ⟨add_sub_cancel _ _, hall⟩
        have hlen4 : ((w m₀) ++ ((w m₀).take 2).drop ((w m₀).length - 2)).length = 4 := by
          simp [hw_len]
        refine ⟨by decide, hper2, ⟨by decide, by rw [hlen4], ?_⟩, fun k hk0 hk2 hper1 ↦ ?_⟩
        · rw [List.hasWordPeriod_iff]
          intro i hi
          rw [hlen4] at hi
          rcases i with _ | _ | i
          · rw [List.getElem_append_left (by rw [hw_len]; omega),
              List.getElem_append_left (by rw [hw_len]; omega)]
            exact (List.hasWordPeriod_iff.mp hper2) 0 (by rw [hw_len]; omega)
          · rw [List.getElem_append_right (by rw [hw_len]),
              List.getElem_append_left (by rw [hw_len]; omega)]
            simp [hw_len]
          · omega
        · obtain rfl : k = 1 := by omega
          have h1 := (List.hasWordPeriod_iff.mp hper1) 1 (by rw [hlen4]; omega)
          rw [List.getElem_append_left (by rw [hw_len]; omega),
            List.getElem_append_left (by rw [hw_len]; omega),
            hw_pos _ (by omega) (by omega), hw_pos _ le_rfl (by omega)] at h1
          exact h12 h1.symm
  have hext_p2 (m : α) (hw2 : IsPeriodicOrAlmostMinimal 2 (w m)) :
      IsPeriodicOrAlmostMinimal 2 (ext m) ↔
        x.val[n - 1]'(by rw [x.length_val]; omega) =
          x.val[n - 3]'(by rw [x.length_val]; omega) + x.val[0]'(by rw [x.length_val]; omega) -
            x.val[2]'(by rw [x.length_val]; omega) := by
    obtain ⟨halt, hm_eq⟩ := (hw_p2 m).mp hw2
    subst hm_eq
    let m₀ := x.val[2]'(by rw [x.length_val]; omega) - x.val[0]'(by rw [x.length_val]; omega)
    change IsPeriodicOrAlmostMinimal 2 (ext m₀) ↔ _
    have hhw2 := (hw_p2 m₀).mpr ⟨halt, rfl⟩
    rw [isPeriodicOrAlmostMinimal_iff_of_le (by rw [hext_len]; omega)]
    have h2l : 2 * 2 ≤ (ext m₀).length := by rw [hext_len]; omega
    simp only [h2l, ↓reduceIte, List.isMinimalPeriodic_iff, List.hasStrictPeriod_iff]
    have hper_w := hhw2.elim
      List.IsMinimalPeriodic.hasWordPeriod List.IsAlmostMinimalPeriodic.hasWordPeriod
    have hnot1_ext : ¬ (ext m₀).HasWordPeriod 1 := by
      intro hper1
      have h12 := (List.hasWordPeriod_iff.mp hper1) 1 (by rw [hext_len]; omega)
      simp only [ext] at h12
      rw [List.getElem_append_left (by rw [hw_len]; omega),
        List.getElem_append_left (by rw [hw_len]; omega),
        hw_pos _ (by omega) (by omega), hw_pos _ le_rfl (by omega)] at h12
      exact halt.1 h12.symm
    constructor
    · rintro ⟨⟨_, _, hper⟩, _⟩
      have hlast := (List.hasWordPeriod_iff.mp hper) (n - 3) (by rw [hext_len]; omega)
      have hleft : (ext m₀)[n - 3 + 2]'(by rw [hext_len]; omega) =
          x.val[n - 1]'(by rw [x.length_val]; omega) + m₀ := by
        simp only [ext, show n - 3 + 2 = n - 1 by omega]
        simp only [List.getElem_append_right (by rw [hw_len]; omega), hw_len, Nat.sub_self,
          List.getElem_cons_zero]
      have hright : (ext m₀)[n - 3]'(by rw [hext_len]; omega) =
          x.val[n - 3]'(by rw [x.length_val]; omega) := by
        simp only [ext]
        rw [List.getElem_append_left (by rw [hw_len]; omega), hw_pos _ (by omega) (by omega)]
      rw [hleft, hright] at hlast
      have hsub := eq_sub_of_add_eq hlast
      rw [hsub]
      dsimp only [m₀]
      abel
    · intro heq
      refine ⟨⟨by decide, trivial, ?_⟩, fun k hk0 hk2 ↦ ?_⟩
      · rw [List.hasWordPeriod_iff]
        intro i hi
        rw [hext_len] at hi
        by_cases hi_last : i + 2 < n - 1
        · simp only [ext]
          rw [List.getElem_append_left (by rw [hw_len]; exact hi_last),
            List.getElem_append_left (by rw [hw_len]; omega)]
          exact (List.hasWordPeriod_iff.mp hper_w) i (by rw [hw_len]; exact hi_last)
        · have hi_eq : i = n - 3 := by omega
          subst hi_eq
          simp only [ext]
          rw [List.getElem_append_right (by rw [hw_len]; omega),
            List.getElem_append_left (by rw [hw_len]; omega)]
          simp only [hw_len, show n - 3 + 2 - (n - 1) = 0 by omega, List.getElem_cons_zero]
          rw [hw_pos m₀ (by omega) (by omega), heq]
          dsimp only [m₀]
          abel
      · obtain rfl : k = 1 := by omega
        exact hnot1_ext
  dsimp only [oneIdentVariantCode]
  have h3n : 3 ≤ n := by omega
  simp only [h3n, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases halt : isAltTail hn x
  · simp only [halt, ↓reduceIte]
    have hnot1 : ∀ m, ¬ IsPeriodicOrAlmostMinimal 1 (w m) := by
      intro m hm
      have hc := ((hw_p1 m).mp hm).1
      exact halt.1 (hc 2 (by omega) (by omega)).symm
    constructor
    · rintro (⟨m, ⟨_ | l, hl⟩, hsub_p, hnot_ext⟩ | ⟨_, hno⟩)
      · exact absurd hsub_p (hnot1 m)
      · obtain rfl : l = 0 := by omega
        intro heq
        exact hnot_ext ((hext_p2 m hsub_p).mpr heq)
      · exact absurd ((hw_p2 _).mpr ⟨halt, rfl⟩) (hno _ (⟨1, by decide⟩ : Fin 2))
    · intro hne
      refine Or.inl ⟨_, (⟨1, by decide⟩ : Fin 2), (hw_p2 _).mpr ⟨halt, rfl⟩,
        fun h ↦ hne ((hext_p2 _ ((hw_p2 _).mpr ⟨halt, rfl⟩)).mp h)⟩
  · simp only [halt, ↓reduceIte]
    have hnot2 : ∀ m, ¬ IsPeriodicOrAlmostMinimal 2 (w m) := fun m hm ↦
      halt ((hw_p2 m).mp hm).1
    by_cases hconst : isConstTail hn x
    · constructor
      · rintro (⟨m, ⟨_ | l, hl⟩, hsub_p, hnot_ext⟩ | ⟨_, hno⟩)
        · intro heq
          exact hnot_ext ((hext_p1 m hsub_p).mpr heq)
        · obtain rfl : l = 0 := by omega
          exact absurd hsub_p (hnot2 m)
        · exact absurd ((hw_p1 _).mpr ⟨hconst, rfl⟩) (hno _ (⟨0, by decide⟩ : Fin 2))
      · intro hne
        refine Or.inl ⟨_, (⟨0, by decide⟩ : Fin 2), (hw_p1 _).mpr ⟨hconst, rfl⟩,
          fun h ↦ hne ((hext_p1 _ ((hw_p1 _).mpr ⟨hconst, rfl⟩)).mp h)⟩
    · have hnot1 : ∀ m, ¬ IsPeriodicOrAlmostMinimal 1 (w m) := fun m hm ↦
        hconst ((hw_p1 m).mp hm).1
      constructor
      · rintro (⟨m, ⟨_ | l, hl⟩, hsub_p, _⟩ | ⟨hne, _⟩)
        · exact absurd hsub_p (hnot1 m)
        · obtain rfl : l = 0 := by omega
          exact absurd hsub_p (hnot2 m)
        · exact hne.symm
      · intro hne
        refine Or.inr ⟨hne.symm, fun m l ↦ ?_⟩
        rcases l with ⟨_ | l, hl⟩
        · exact hnot1 m
        · obtain rfl : l = 0 := by omega
          exact hnot2 m

/-- **Theorem 3.8 (`\label{MPT10}`, cardinality)**: for `3 ≤ n`,
`(oneIdentVariantCode α n).card = Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`. -/
theorem card_oneIdentVariantCode {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 3 ≤ n) :
    (oneIdentVariantCode α n).card = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [oneIdentVariantCode_three_eq, card_simpleOneIdentCode (by omega)]
  · let S := oneIdentVariantCode α n
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
    let bad (w : DeBruijnVertex α m) : α :=
      let w0 := DeBruijnVertex.mk (w.val ++ [0]) (by simp [w.length_val])
      if isAltTail hn4 w0 then
        w.val[m - 2]'(by rw [w.length_val]; omega) +
          w.val[0]'(by rw [w.length_val]; omega) -
          w.val[2]'(by rw [w.length_val]; omega)
      else w.val[0]'(by rw [w.length_val]; omega)
    have hsnoc_iff (w : DeBruijnVertex α m) (a : α) : deBruijnSnoc w a ∈ S ↔ a ≠ bad w := by
      dsimp only [S]
      rw [mem_oneIdentVariantCode_iff_of_four_le hn4]
      have hlast :
          (deBruijnSnoc w a).val[m]'(by rw [(deBruijnSnoc w a).length_val]; omega) = a := by
        simp [val_deBruijnSnoc, w.length_val]
      have hlt_eq (i : ℕ) (hi : i < m) :
          (deBruijnSnoc w a).val[i]'(by rw [(deBruijnSnoc w a).length_val]; omega) =
            w.val[i]'(by rw [w.length_val]; exact hi) := by
        simp only [val_deBruijnSnoc]
        exact List.getElem_append_left (by rw [w.length_val]; exact hi)
      have halt_iff :
          isAltTail hn4 (deBruijnSnoc w a) ↔
            isAltTail hn4 (DeBruijnVertex.mk (w.val ++ [0]) (by simp [w.length_val])) := by
        refine and_congr ?_
          (forall_congr' fun i ↦ forall_congr' fun hi1 ↦ forall_congr' fun hi2 ↦ ?_)
        · simp only [val_deBruijnSnoc, DeBruijnVertex.val_mk,
            List.getElem_append_left (by rw [w.length_val]; omega : 1 < w.val.length),
            List.getElem_append_left (by rw [w.length_val]; omega : 2 < w.val.length)]
        · simp only [val_deBruijnSnoc, DeBruijnVertex.val_mk,
            List.getElem_append_left (by rw [w.length_val]; omega : i < w.val.length),
            List.getElem_append_left (by rw [w.length_val]; omega : i + 2 < w.val.length)]
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, hlast, bad]
      by_cases h : isAltTail hn4 (DeBruijnVertex.mk (w.val ++ [0]) (by simp [w.length_val]))
      · simp only [halt_iff.mpr h, h, ↓reduceIte, hlt_eq 0 (by omega), hlt_eq 2 (by omega),
          hlt_eq (m - 2) (by omega)]
      · simp only [halt_iff.not.mpr h, h, ↓reduceIte, hlt_eq 0 (by omega)]
    have hpart : S = Finset.univ.biUnion (fun w : DeBruijnVertex α m ↦
        (Finset.univ.erase (bad w)).image (deBruijnSnoc w)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_erase, true_and]
      constructor
      · intro hx
        refine ⟨deBruijnPrefix x, x.val[m]'(by rw [x.length_val]; omega), ⟨?_, trivial⟩,
          (deBruijnEq_snoc_prefix x).symm⟩
        intro hbad
        apply (hsnoc_iff (deBruijnPrefix x) (x.val[m]'(by rw [x.length_val]; omega))).mp
        · rwa [← deBruijnEq_snoc_prefix x]
        · exact hbad
      · rintro ⟨w, a, ⟨hne, _⟩, rfl⟩
        exact (hsnoc_iff w a).mpr hne
    have hdisj : ((Finset.univ : Finset (DeBruijnVertex α m)) : Set _).PairwiseDisjoint
        (fun w : DeBruijnVertex α m ↦ (Finset.univ.erase (bad w)).image (deBruijnSnoc w)) := by
      intro w₁ _ w₂ _ hne
      refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hu₂
      simpa [deBruijnPrefix_snoc] using (congrArg deBruijnPrefix h2).symm
    have hcard_fiber (w : DeBruijnVertex α m) :
        ((Finset.univ.erase (bad w)).image (deBruijnSnoc w)).card = Fintype.card α - 1 := by
      have hinj : Function.Injective (deBruijnSnoc w) := fun a b hab ↦ by
        simpa [val_deBruijnSnoc] using congrArg DeBruijnVertex.val hab
      rw [Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    change S.card = _
    rw [hpart, Finset.card_biUnion hdisj]
    simp [hcard_fiber, DeBruijnVertex.card]

/-- **Theorem 3.8 (`\label{MPT10}`, repaired `1`-identifying code)**: for `3 ≤ n` and an
additive commutative group alphabet `α` with `2 ≤ Fintype.card α`, `oneIdentVariantCode α n` is
a `1`-identifying code of `deBruijnDigraph α n`. -/
theorem isIdentifyingCode_oneIdentVariantCode {α : Type*} [AddCommGroup α] [Fintype α]
    [DecidableEq α] {n : ℕ} (hn : 3 ≤ n) (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α n).IsIdentifyingCode 1
      (oneIdentVariantCode α n : Set (DeBruijnVertex α n)) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [oneIdentVariantCode_three_eq]
    exact isIdentifyingCode_simpleOneIdentCode (by decide) hd (Or.inl ⟨1, rfl⟩)
  · let S := oneIdentVariantCode α n
    let mkPred (c : α) (z : DeBruijnVertex α n) : DeBruijnVertex α n :=
      DeBruijnVertex.mk (c :: z.val.take (n - 1))
        (by rw [List.length_cons, List.length_take, z.length_val]; omega)
    have hpred_mem_iff (c : α) (z : DeBruijnVertex α n) :
        DeBruijnAdj (mkPred c z) z ∧
          (mkPred c z ∈ S ↔
            c ≠ if isAltTail hn4 (mkPred 0 z) then
              z.val[n - 2]'(by rw [z.length_val]; omega) +
                z.val[1]'(by rw [z.length_val]; omega) -
                z.val[n - 4]'(by rw [z.length_val]; omega)
            else z.val[n - 2]'(by rw [z.length_val]; omega)) := by
      refine ⟨(deBruijnAdj_iff_drop_eq_take (by omega)).mpr (by simp [mkPred]), ?_⟩
      dsimp only [S]
      rw [mem_oneIdentVariantCode_iff_of_four_le hn4]
      have h0 (a : α) : (mkPred a z).val[0]'(by rw [(mkPred a z).length_val]; omega) = a := rfl
      have hsucc (a : α) {i : ℕ} (hi : i < n - 1) :
          (mkPred a z).val[i + 1]'(by rw [(mkPred a z).length_val]; omega) =
            z.val[i]'(by rw [z.length_val]; omega) := by
        simp [mkPred]
      have hlast : (mkPred c z).val[n - 1]'(by rw [(mkPred c z).length_val]; omega) =
          z.val[n - 2]'(by rw [z.length_val]; omega) := by
        convert hsucc c (i := n - 2) (by omega) using 2
        omega
      have halt_iff : isAltTail hn4 (mkPred c z) ↔ isAltTail hn4 (mkPred 0 z) := by
        refine and_congr ?_
          (forall_congr' fun i ↦ forall_congr' fun hi1 ↦ forall_congr' fun hi2 ↦ ?_)
        · simp only [mkPred, DeBruijnVertex.val_mk, List.getElem_cons_succ, List.getElem_take]
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨i', rfl⟩
          simp only [mkPred, DeBruijnVertex.val_mk, List.getElem_cons_succ, List.getElem_take]
      by_cases halt : isAltTail hn4 (mkPred 0 z)
      · have hm3 : (mkPred c z).val[n - 3]'(by rw [(mkPred c z).length_val]; omega) =
            z.val[n - 4]'(by rw [z.length_val]; omega) := by
          convert hsucc c (i := n - 4) (by omega) using 2
          omega
        have h2 : (mkPred c z).val[2]'(by rw [(mkPred c z).length_val]; omega) =
            z.val[1]'(by rw [z.length_val]; omega) := hsucc c (i := 1) (by omega)
        simp only [halt_iff.mpr halt, halt, ↓reduceIte, h0, hlast, hm3, h2]
        constructor <;> intro hne heq
        · apply hne; rw [heq]; abel
        · apply hne; rw [heq]; abel
      · simp only [halt_iff.not.mpr halt, halt, ↓reduceIte, h0, hlast, ne_comm]
    have hex_ne (a : α) : ∃ b : α, b ≠ a := by
      have hc : 0 < (Finset.univ.erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hc
      exact ⟨b, (Finset.mem_erase.mp hb).1⟩
    have hin_ball (u z : DeBruijnVertex α n) :
        u ∈ (deBruijnDigraph α n).identifyingSet 1 (S : Set _) z ↔
          (u = z ∨ DeBruijnAdj u z) ∧ u ∈ S := by
      rw [Digraph.identifyingSet_def, Set.mem_inter_iff, Digraph.inBall_one,
        Digraph.mem_closedInNeighborhood_iff, deBruijnDigraph_adj, Finset.mem_coe]
    refine ⟨fun z ↦ ?_, fun x y heq ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hex_ne (if isAltTail hn4 (mkPred 0 z) then
        z.val[n - 2]'(by rw [z.length_val]; omega) + z.val[1]'(by rw [z.length_val]; omega) -
          z.val[n - 4]'(by rw [z.length_val]; omega)
        else z.val[n - 2]'(by rw [z.length_val]; omega))
      exact ⟨mkPred c z, (hin_ball _ z).mpr ⟨Or.inr (hpred_mem_iff c z).1,
        (hpred_mem_iff c z).2.mpr hc⟩⟩
    · by_contra hxy
      have hiff (u : DeBruijnVertex α n) (huS : u ∈ S) :
          (u = x ∨ DeBruijnAdj u x) ↔ (u = y ∨ DeBruijnAdj u y) := by
        have h := Set.ext_iff.mp heq u
        rw [hin_ball, hin_ball] at h
        exact ⟨fun hx ↦ (h.mp ⟨hx, huS⟩).1, fun hy ↦ (h.mpr ⟨hy, huS⟩).1⟩
      by_cases htake_pref : x.val.take (n - 1) = y.val.take (n - 1)
      · have hx_or_y : x ∈ S ∨ y ∈ S := by
          by_contra hnone
          rw [not_or] at hnone
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
          have hn1 : x.val.take m = y.val.take m := htake_pref
          dsimp only [S] at hnone
          simp only [mem_oneIdentVariantCode_iff_of_four_le hn4, not_not] at hnone
          have h0 : x.val[0]'(by rw [x.length_val]; omega) =
              y.val[0]'(by rw [y.length_val]; omega) :=
            getElem_eq_of_take_eq' hn1 (by omega) (by rw [x.length_val]; omega)
              (by rw [y.length_val]; omega)
          have h2 : x.val[2]'(by rw [x.length_val]; omega) =
              y.val[2]'(by rw [y.length_val]; omega) :=
            getElem_eq_of_take_eq' hn1 (by omega) (by rw [x.length_val]; omega)
              (by rw [y.length_val]; omega)
          have hm2 : x.val[m - 2]'(by rw [x.length_val]; omega) =
              y.val[m - 2]'(by rw [y.length_val]; omega) :=
            getElem_eq_of_take_eq' hn1 (by omega) (by rw [x.length_val]; omega)
              (by rw [y.length_val]; omega)
          have halt_eq : isAltTail hn4 x ↔ isAltTail hn4 y := by
            refine and_congr ?_ (forall_congr' fun i ↦ forall_congr' fun _ ↦
              forall_congr' fun hi2 ↦ ?_)
            · rw [getElem_eq_of_take_eq' hn1 (by omega) (by rw [x.length_val]; omega)
                (by rw [y.length_val]; omega), h2]
            · rw [getElem_eq_of_take_eq' hn1 (by omega) (by rw [x.length_val]; omega)
                (by rw [y.length_val]; omega),
                getElem_eq_of_take_eq' hn1 (by omega) (by rw [x.length_val]; omega)
                (by rw [y.length_val]; omega)]
          have hlast_eq : x.val[m]'(by rw [x.length_val]; omega) =
              y.val[m]'(by rw [y.length_val]; omega) := by
            simp only [Nat.succ_sub_succ_eq_sub, tsub_zero] at hnone
            by_cases hx_alt : isAltTail hn4 x
            · simp only [hx_alt, halt_eq.mp hx_alt, ↓reduceIte] at hnone
              rw [hnone.1, hnone.2, hm2, h0, h2]
            · simp only [hx_alt, halt_eq.not.mp hx_alt, ↓reduceIte] at hnone
              rw [hnone.1, hnone.2, h0]
          apply hxy
          ext1
          refine List.ext_getElem (x.length_val.trans y.length_val.symm) fun i hi _ ↦ ?_
          rw [x.length_val] at hi
          by_cases him : i < m
          · exact getElem_eq_of_take_eq' hn1 him (by rw [x.length_val]; omega)
              (by rw [y.length_val]; omega)
          · obtain rfl : i = m := by omega
            exact hlast_eq
        have hconst_of_pref_adj {u v : DeBruijnVertex α n} (huS : u ∈ S)
            (hp : u.val.take (n - 1) = v.val.take (n - 1)) (huv : u ≠ v)
            (hmem : u = v ∨ DeBruijnAdj u v) : False := by
          have hadj := hmem.resolve_left huv
          rw [deBruijnAdj_iff_drop_eq_take (by omega)] at hadj
          have hconst : ∀ i : ℕ, (hi : i < n) →
              u.val[i]'(by rw [u.length_val]; exact hi) =
                u.val[0]'(by rw [u.length_val]; omega) := by
            intro i hi
            induction i with
            | zero => rfl
            | succ i ih =>
              have hdrop := congrArg (fun l : List α ↦ l[i]?) (hadj.trans hp.symm)
              simp only [List.getElem?_eq_getElem (by rw [List.length_drop, u.length_val]; omega :
                  i < (u.val.drop 1).length),
                List.getElem?_eq_getElem (by rw [List.length_take, u.length_val]; omega :
                  i < (u.val.take (n - 1)).length),
                List.getElem_drop, List.getElem_take, Option.some.injEq,
                Nat.add_comm 1 i] at hdrop
              exact hdrop.trans (ih (by omega))
          have hnot_alt : ¬ isAltTail hn4 u := by
            rintro ⟨h12, _⟩
            exact h12 ((hconst 1 (by omega)).trans (hconst 2 (by omega)).symm)
          dsimp only [S] at huS
          rw [mem_oneIdentVariantCode_iff_of_four_le hn4] at huS
          simp only [hnot_alt, ↓reduceIte] at huS
          exact huS (hconst (n - 1) (by omega))
        rcases hx_or_y with hxS | hyS
        · exact hconst_of_pref_adj hxS htake_pref hxy ((hiff x hxS).mp (Or.inl rfl))
        · exact hconst_of_pref_adj hyS htake_pref.symm (Ne.symm hxy)
            ((hiff y hyS).mpr (Or.inl rfl))
      · have hpred_eq_y (z w : DeBruijnVertex α n)
            (htk : z.val.take (n - 1) ≠ w.val.take (n - 1)) (c : α) (hcS : mkPred c z ∈ S)
            (hzw : ∀ u ∈ S, (u = z ∨ DeBruijnAdj u z) ↔ (u = w ∨ DeBruijnAdj u w)) :
            mkPred c z = w := by
          have hmem := (hzw _ hcS).mp (Or.inr (hpred_mem_iff c z).1)
          refine hmem.resolve_right fun hadj ↦ htk ?_
          rw [deBruijnAdj_iff_drop_eq_take (by omega)] at hadj
          simpa [mkPred] using hadj
        let badPred (z : DeBruijnVertex α n) : α :=
          if isAltTail hn4 (mkPred 0 z) then
            z.val[n - 2]'(by rw [z.length_val]; omega) +
              z.val[1]'(by rw [z.length_val]; omega) -
              z.val[n - 4]'(by rw [z.length_val]; omega)
          else z.val[n - 2]'(by rw [z.length_val]; omega)
        obtain ⟨cx, hcx⟩ := hex_ne (badPred x)
        obtain ⟨cy, hcy⟩ := hex_ne (badPred y)
        have hiff' : ∀ u ∈ S, (u = y ∨ DeBruijnAdj u y) ↔ (u = x ∨ DeBruijnAdj u x) :=
          fun u hu ↦ (hiff u hu).symm
        have hy_eq := hpred_eq_y x y htake_pref cx ((hpred_mem_iff cx x).2.mpr hcx) hiff
        have hx_eq := hpred_eq_y y x (Ne.symm htake_pref) cy ((hpred_mem_iff cy y).2.mpr hcy) hiff'
        have h0_ne : cy ≠ cx := by
          intro h
          subst h
          have hconst_xy : ∀ i : ℕ, (hi : i < n) →
              x.val[i]'(by rw [x.length_val]; exact hi) = cy ∧
              y.val[i]'(by rw [y.length_val]; exact hi) = cy := by
            intro i hi
            induction i with
            | zero =>
              have h0x := congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; omega)) hx_eq
              have h0y := congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; omega)) hy_eq
              simpa [mkPred] using And.intro h0x.symm h0y.symm
            | succ i ih =>
              obtain ⟨ihx, ihy⟩ := ih (by omega)
              have hix := congrArg (fun z ↦ z.val[i + 1]'(by rw [z.length_val]; omega)) hx_eq
              have hiy := congrArg (fun z ↦ z.val[i + 1]'(by rw [z.length_val]; omega)) hy_eq
              simp only [mkPred, DeBruijnVertex.val_mk, List.getElem_cons_succ,
                List.getElem_take] at hix hiy
              exact ⟨hix.symm.trans ihy, hiy.symm.trans ihx⟩
          apply hxy
          ext1
          refine List.ext_getElem (x.length_val.trans y.length_val.symm) fun i hi _ ↦ ?_
          rw [x.length_val] at hi
          exact (hconst_xy i hi).1.trans (hconst_xy i hi).2.symm
        have halt_x : ∀ i : ℕ, (hi : i < n) →
            x.val[i]'(by rw [x.length_val]; exact hi) = if Even i then cy else cx := by
          intro i hi
          induction i using Nat.strong_induction_on with
          | ind i ih =>
            rcases i with _ | _ | i
            · have h0 := congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; omega)) hx_eq
              simpa [mkPred] using h0.symm
            · have h1 := congrArg (fun z ↦ z.val[1]'(by rw [z.length_val]; omega)) hx_eq
              have hy0 := congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; omega)) hy_eq
              simp only [mkPred, DeBruijnVertex.val_mk, List.getElem_cons_zero,
                List.getElem_cons_succ, List.getElem_take] at h1 hy0
              have hod1 : ¬ Even 1 := by decide
              simp only [hod1, ↓reduceIte]
              exact h1.symm.trans hy0.symm
            · have hi1 := congrArg (fun z ↦ z.val[i + 2]'(by rw [z.length_val]; omega)) hx_eq
              have hi2 := congrArg (fun z ↦ z.val[i + 1]'(by rw [z.length_val]; omega)) hy_eq
              simp only [mkPred, DeBruijnVertex.val_mk, List.getElem_cons_succ,
                List.getElem_take] at hi1 hi2
              have hev_iff : Even (i + 2) ↔ Even i := by simp [Nat.even_add]
              simp only [hev_iff]
              exact hi1.symm.trans (hi2.symm.trans (ih i (by omega) (by omega)))
        have h_alt0 : isAltTail hn4 (mkPred 0 x) := by
          refine ⟨?_, fun i hi1 hi2 ↦ ?_⟩
          · simp only [mkPred, DeBruijnVertex.val_mk, List.getElem_cons_succ, List.getElem_take]
            rw [halt_x 0 (by omega), halt_x 1 (by omega)]
            simp only [Even.zero, ↓reduceIte, show ¬ Even 1 by decide]
            exact h0_ne
          · rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨i', rfl⟩
            simp only [mkPred, DeBruijnVertex.val_mk, List.getElem_cons_succ, List.getElem_take]
            rw [halt_x i' (by omega), halt_x (i' + 2) (by omega)]
            simp [Nat.even_add]
        have hbad_eq : badPred x = cx := by
          simp only [badPred, h_alt0, ↓reduceIte]
          rw [halt_x (n - 2) (by omega), halt_x 1 (by omega), halt_x (n - 4) (by omega)]
          have hev_iff : Even (n - 2) ↔ Even (n - 4) := by
            rw [show n - 2 = (n - 4) + 2 by omega]; simp [Nat.even_add]
          simp only [hev_iff, show ¬ Even 1 by decide, ↓reduceIte]
          split_ifs <;> abel
        exact hcx hbad_eq.symm

/-- **Theorem 3.8 (`\label{MPT10}`, optimality)**: for `3 ≤ n` and `2 ≤ Fintype.card α`,
`(deBruijnDigraph α n).identCodeNum 1 = Fintype.card α ^ (n - 1) * (Fintype.card α - 1)`. -/
theorem identCodeNum_one_deBruijn_eq_of_three_le {α : Type*} [Fintype α] {n : ℕ}
    (hn : 3 ≤ n) (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α n).identCodeNum 1 = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  have : NeZero (Fintype.card α) := ⟨by omega⟩
  let d := Fintype.card α
  let e : α ≃ ZMod d := Fintype.equivOfCardEq (ZMod.card d).symm
  let iso := deBruijnIsoOfEquiv e n
  have hdZ : 2 ≤ Fintype.card (ZMod d) := by simpa [d, ZMod.card] using hd
  have hcode := isIdentifyingCode_oneIdentVariantCode (α := ZMod d) hn hdZ
  have hcard := card_oneIdentVariantCode (α := ZMod d) hn
  rw [ZMod.card] at hcard
  have hle : (deBruijnDigraph α n).identCodeNum 1 ≤ d ^ (n - 1) * (d - 1) := by
    rw [iso.identCodeNum_eq 1]
    exact (Digraph.identCodeNum_le_of_isIdentifyingCode hcode).trans_eq hcard
  have hge := deBruijn_le_identCodeNum (α := α) (n := n) (t := 1) (by omega)
    ((iso.isIdentifiable_iff 1).mpr ⟨_, hcode⟩)
  exact le_antisymm hle hge

end Theorem311

end Papers.arxiv_1412_5842
