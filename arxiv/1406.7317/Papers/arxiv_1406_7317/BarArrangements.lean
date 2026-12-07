module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, Jonathan I. Hall, Hung-ping
   Tsao, "Combinatorial Interpretation of General Eulerian Numbers", arXiv:1406.7317 (v1),
   https://arxiv.org/abs/1406.7317v1, DOI: https://doi.org/10.1155/2014/870596. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1406_7317.FundamentalBijection

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Bar-and-Compartment Arrangements and Gap-Bar Equivalence

This module formalizes the bars-and-compartments model, extraneous bars, and the bijection
between compartment assignments with first-`j` avoidance and valid `(w, g)` gap-bar
presentations from Section 2 of *Combinatorial Interpretation of General Eulerian Numbers*
(`arXiv:1406.7317v1`).

## Main declarations

* `compElements`, `compWord`, `permOfComp`, `barSequence`: the decreasing-compartment word and
  bar-and-integer arrangement associated with an assignment `c : Fin n → Fin (k + 1)`.
* `IsExtraneousBar`: literal wording of Definition 2.3 (`main.tex:114-120`), where clause (b) merges
  only the two adjacent compartments `b.castSucc` and `b.succ`.
* `barPos`, `gapBarsOfComp`, `isAscentGap`, `IsValidGapBars`: gap positions, multiplicities,
  ascent gaps, and avoidance predicates.
* `IsGapExtraneousBar`: Bóna's gap-consistent extraneous-bar predicate (`b` is immediately
  followed by another bar, or `b` sits at a non-ascent gap of `permOfComp c`), agreeing with
  `IsExtraneousBar` whenever `b` is not immediately preceded by another bar
  (`isGapExtraneousBar_iff_isExtraneousBar_of_not_preceded`) and matching the PIE gap condition
  (`exists_isGapExtraneousBar_at_gap_iff`).
* `example_bars_fin7`, `example_bars_fin7_literal_discrepancy`: verification of Example 2
  (`32 | 1 || 7654 |`, where bars `0, 1, 3` satisfy `IsGapExtraneousBar` and bar `2` does not)
  together with the literal clause (b) discrepancy showing `IsExtraneousBar c 2`.
* `compAvoidEquivGapBars`: explicit equivalence between first-`j`-avoiding compartment
  assignments and valid `(w, g)` gap-bar pairs with `permOfComp c = w`.

## Source correspondence

- `main.tex` (`arXiv:1406.7317v1`):
  - Bars-and-compartments construction (`main.tex:112`).
  - Definition 2.3 (`main.tex:114-120`): `IsExtraneousBar`, `IsGapExtraneousBar`.
  - Example 2 (`main.tex:122-128`): `example_bars_fin7`, `example_bars_fin7_literal_discrepancy`.
  - Bar-to-gap correspondence for Theorem 2.4 (`main.tex:189-205`):
    `compAvoidEquivGapBars`, `exists_isGapExtraneousBar_at_gap_iff`.

## Formalization notes

Under the literal condition (b) of Definition 2.3 (`main.tex:114-120`), removing the 3rd bar in
Example 2 (`main.tex:122-128`, `32 | 1 || 7654 |`) merges the empty 3rd compartment with `7654`, so
bar `2` satisfies `IsExtraneousBar c 2` (`example_bars_fin7_literal_discrepancy`), whereas Example 2
(`main.tex:127`) states that only the 1st, 2nd, and 4th bars are extraneous (matching Bóna p. 8
and `IsGapExtraneousBar`, verified in `example_bars_fin7`). See `Papers/arxiv_1406_7317/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1406_7317

open Equiv (Perm)
open Equiv.Perm

/-! ### Bars, compartments, and extraneous bars -/

/-- The strictly decreasing list of elements of `Fin n` placed in compartment `r : Fin (k + 1)`
under the compartment assignment `c : Fin n → Fin (k + 1)`. -/
def compElements {n k : ℕ} (c : Fin n → Fin (k + 1)) (r : Fin (k + 1)) : List (Fin n) :=
  ((Finset.univ.filter fun x : Fin n ↦ c x = r).sort (· ≤ ·)).reverse

/-- Definitional expansion of `compElements`. -/
theorem compElements_def {n k : ℕ} (c : Fin n → Fin (k + 1)) (r : Fin (k + 1)) :
    compElements c r =
      ((Finset.univ.filter fun x : Fin n ↦ c x = r).sort (· ≤ ·)).reverse := by
  rw [compElements]

private lemma mem_compElements_iff {n k : ℕ} (c : Fin n → Fin (k + 1)) (r : Fin (k + 1))
    (x : Fin n) : x ∈ compElements c r ↔ c x = r := by
  rw [compElements_def, List.mem_reverse, Finset.mem_sort, Finset.mem_filter]
  simp

private lemma nodup_compElements {n k : ℕ} (c : Fin n → Fin (k + 1)) (r : Fin (k + 1)) :
    (compElements c r).Nodup := by
  rw [compElements_def, List.nodup_reverse]
  exact Finset.sort_nodup _ _

private lemma pairwise_gt_compElements {n k : ℕ} (c : Fin n → Fin (k + 1)) (r : Fin (k + 1)) :
    (compElements c r).Pairwise (· > ·) := by
  rw [compElements_def, List.pairwise_reverse]
  have hnd : ((Finset.univ.filter fun x : Fin n ↦ c x = r).sort (· ≤ ·)).Pairwise (· ≠ ·) :=
    Finset.sort_nodup _ _
  have hle : ((Finset.univ.filter fun x : Fin n ↦ c x = r).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort _ _
  rw [List.pairwise_iff_getElem] at hnd hle ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private lemma list_eq_of_pairwise_gt {α : Type*} [LinearOrder α] :
    ∀ (l₁ l₂ : List α), l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ hmem
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a l₁' ih =>
    intro l₂ hl₁ hl₂ hmem
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b l₂' =>
      have ha_gt : ∀ x ∈ l₁', x < a := (List.pairwise_cons.mp hl₁).1
      have hb_gt : ∀ x ∈ l₂', x < b := (List.pairwise_cons.mp hl₂).1
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have hb1 : b ∈ a :: l₁' := (hmem b).mpr List.mem_cons_self
          rcases List.mem_cons.mp hb1 with rfl | hb'
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (ha_gt b hb') (not_lt_of_gt hlt)
        · rfl
        · have ha2 : a ∈ b :: l₂' := (hmem a).mp List.mem_cons_self
          rcases List.mem_cons.mp ha2 with rfl | ha'
          · exact absurd hgt (lt_irrefl _)
          · exact absurd (hb_gt a ha') (not_lt_of_gt hgt)
      subst hab
      congr 1
      refine ih l₂' (List.pairwise_cons.mp hl₁).2 (List.pairwise_cons.mp hl₂).2 fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hx1
        rcases hx.mp (Or.inr hx1) with rfl | hx2
        · exact absurd (ha_gt x hx1) (lt_irrefl _)
        · exact hx2
      · intro hx2
        rcases hx.mpr (Or.inr hx2) with rfl | hx1
        · exact absurd (hb_gt x hx2) (lt_irrefl _)
        · exact hx1

private lemma compElements_eq_of_pairwise {n k : ℕ} (c : Fin n → Fin (k + 1)) (r : Fin (k + 1))
    (L : List (Fin n)) (hL : L.Pairwise (· > ·)) (hmem : ∀ x : Fin n, x ∈ L ↔ c x = r) :
    compElements c r = L :=
  list_eq_of_pairwise_gt (compElements c r) L (pairwise_gt_compElements c r) hL fun x ↦
    (mem_compElements_iff c r x).trans (hmem x).symm

/-- The permutation word obtained by concatenating all decreasing compartments `compElements c r`
for `r = 0, ..., k`. -/
def compWord {n k : ℕ} (c : Fin n → Fin (k + 1)) : List (Fin n) :=
  (List.finRange (k + 1)).flatMap (compElements c)

/-- Definitional expansion of `compWord`. -/
theorem compWord_def {n k : ℕ} (c : Fin n → Fin (k + 1)) :
    compWord c = (List.finRange (k + 1)).flatMap (compElements c) := by
  rw [compWord]

private lemma nodup_compWord {n k : ℕ} (c : Fin n → Fin (k + 1)) : (compWord c).Nodup := by
  rw [compWord_def, List.nodup_flatMap]
  refine ⟨fun r _ ↦ nodup_compElements c r, ?_⟩
  have hnd : (List.finRange (k + 1)).Pairwise (· ≠ ·) := List.nodup_finRange (k + 1)
  refine hnd.imp ?_
  intro r₁ r₂ hne x hx₁ hx₂
  rw [mem_compElements_iff] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

private lemma mem_compWord {n k : ℕ} (c : Fin n → Fin (k + 1)) (x : Fin n) : x ∈ compWord c := by
  rw [compWord_def, List.mem_flatMap]
  exact ⟨c x, List.mem_finRange (c x), (mem_compElements_iff c (c x) x).mpr rfl⟩

private lemma perm_compWord {n k : ℕ} (c : Fin n → Fin (k + 1)) :
    (compWord c).Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup (nodup_compWord c) (List.nodup_finRange n)).mpr
    fun x ↦ by simp [mem_compWord]

/-- The permutation in `Perm (Fin n)` whose one-line word is obtained by removing all bars from
the compartment arrangement `c : Fin n → Fin (k + 1)`. -/
def permOfComp {n k : ℕ} (c : Fin n → Fin (k + 1)) : Perm (Fin n) :=
  ofWord (compWord c) (perm_compWord c)

@[simp, grind =]
theorem toWord_permOfComp {n k : ℕ} (c : Fin n → Fin (k + 1)) :
    (permOfComp c).toWord = compWord c := by
  rw [permOfComp, toWord_ofWord]

/-- The explicit sequence of numbers (`some x`) and `k` vertical bars (`none`) representing the
compartment arrangement `c : Fin n → Fin (k + 1)`. -/
def barSequence {n k : ℕ} (c : Fin n → Fin (k + 1)) : List (Option (Fin n)) :=
  List.intercalate [none] ((List.finRange (k + 1)).map fun r ↦ (compElements c r).map some)

/-- Definitional expansion of `barSequence`. -/
theorem barSequence_def {n k : ℕ} (c : Fin n → Fin (k + 1)) :
    barSequence c =
      List.intercalate [none]
        ((List.finRange (k + 1)).map fun r ↦ (compElements c r).map some) := by
  rw [barSequence]

/-- Definition 2.3 (`main.tex:114-120`): a bar `b : Fin k` (separating compartment
`b.castSucc` from `b.succ`) is extraneous if either (a) it is immediately followed by another bar
(`b.val + 1 < k` and compartment `b.succ` is empty), or (b) removing it leaves the merged
compartment decreasing or empty. -/
def IsExtraneousBar {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k) : Prop :=
  (b.val + 1 < k ∧ compElements c b.succ = []) ∨
    (compElements c b.castSucc ++ compElements c b.succ).Pairwise (· > ·)

/-- Characterization of `IsExtraneousBar` matching clauses (a) and (b). -/
@[simp, grind =]
theorem isExtraneousBar_iff {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k) :
    IsExtraneousBar c b ↔
      (b.val + 1 < k ∧ compElements c b.succ = []) ∨
        (compElements c b.castSucc ++ compElements c b.succ).Pairwise (· > ·) := by
  rw [IsExtraneousBar]

/-- Equivalent elementwise characterization of `IsExtraneousBar`: every element in compartment
`b.succ` is strictly smaller than every element in compartment `b.castSucc`. -/
theorem isExtraneousBar_iff_forall {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k) :
    IsExtraneousBar c b ↔
      ∀ x ∈ compElements c b.castSucc, ∀ y ∈ compElements c b.succ, y < x := by
  rw [isExtraneousBar_iff, List.pairwise_append]
  have h1 := pairwise_gt_compElements c b.castSucc
  have h2 := pairwise_gt_compElements c b.succ
  constructor
  · rintro (⟨_, hemp⟩ | ⟨_, _, hall⟩) x hx y hy
    · simp [hemp] at hy
    · exact hall x hx y hy
  · intro hall
    exact Or.inr ⟨h1, h2, hall⟩

/-- Under the literal adjacent-compartment criterion `IsExtraneousBar`, clause (a) implies clause
(b), and on the `n = 7, k = 4` arrangement `32 | 1 || 7654 |` all four bars (`0, 1, 2, 3`) satisfy
`IsExtraneousBar`, including bar `2` which is non-extraneous under `IsGapExtraneousBar`. -/
theorem example_bars_fin7_literal_discrepancy :
    let c : Fin 7 → Fin 5 := ![1, 0, 0, 3, 3, 3, 3]
    barSequence c =
      [some 2, some 1, none, some 0, none, none, some 6, some 5, some 4, some 3, none] ∧
      IsExtraneousBar c 0 ∧ IsExtraneousBar c 1 ∧ IsExtraneousBar c 2 ∧ IsExtraneousBar c 3 ∧
      (∀ (n k : ℕ) (d : Fin n → Fin (k + 1)) (b : Fin k),
        (b.val + 1 < k ∧ compElements d b.succ = []) →
          (compElements d b.castSucc ++ compElements d b.succ).Pairwise (· > ·)) := by
  intro c
  have hc0 : compElements c 0 = [2, 1] :=
    compElements_eq_of_pairwise c 0 [2, 1] (by decide) (by decide)
  have hc1 : compElements c 1 = [0] :=
    compElements_eq_of_pairwise c 1 [0] (by decide) (by decide)
  have hc2 : compElements c 2 = [] :=
    compElements_eq_of_pairwise c 2 [] (by decide) (by decide)
  have hc3 : compElements c 3 = [6, 5, 4, 3] :=
    compElements_eq_of_pairwise c 3 [6, 5, 4, 3] (by decide) (by decide)
  have hc4 : compElements c 4 = [] :=
    compElements_eq_of_pairwise c 4 [] (by decide) (by decide)
  have hrange : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  have hbar : barSequence c =
      [some 2, some 1, none, some 0, none, none, some 6, some 5, some 4, some 3, none] := by
    rw [barSequence_def, hrange]
    simp only [List.map_cons, List.map_nil, hc0, hc1, hc2, hc3, hc4]
    decide
  have h0 : IsExtraneousBar c 0 := by
    rw [isExtraneousBar_iff, show (0 : Fin 4).castSucc = 0 from rfl,
      show (0 : Fin 4).succ = 1 from rfl, hc0, hc1]
    decide
  have h1 : IsExtraneousBar c 1 := by
    rw [isExtraneousBar_iff, show (1 : Fin 4).castSucc = 1 from rfl,
      show (1 : Fin 4).succ = 2 from rfl, hc1, hc2]
    decide
  have h2 : IsExtraneousBar c 2 := by
    rw [isExtraneousBar_iff, show (2 : Fin 4).castSucc = 2 from rfl,
      show (2 : Fin 4).succ = 3 from rfl, hc2, hc3]
    decide
  have h3 : IsExtraneousBar c 3 := by
    rw [isExtraneousBar_iff, show (3 : Fin 4).castSucc = 3 from rfl,
      show (3 : Fin 4).succ = 4 from rfl, hc3, hc4]
    decide
  have himp : ∀ (n k : ℕ) (d : Fin n → Fin (k + 1)) (b : Fin k),
      (b.val + 1 < k ∧ compElements d b.succ = []) →
        (compElements d b.castSucc ++ compElements d b.succ).Pairwise (· > ·) := by
    intro n k d b ⟨_, hemp⟩
    rw [hemp, List.append_nil]
    exact pairwise_gt_compElements d b.castSucc
  exact ⟨hbar, h0, h1, h2, h3, himp⟩

/-! ### Gap-bar coordinates and bijection with compartment arrangements -/

/-- Gap `p : Fin (n + 1)` is an ascent gap of `w : Perm (Fin n)` if `0 < p.val < n` and `p.val - 1`
is an ascent of `w`. -/
def isAscentGap {n : ℕ} (w : Perm (Fin n)) (p : Fin (n + 1)) : Prop :=
  ∃ (h1 : 0 < p.val) (h2 : p.val < n),
    (⟨p.val - 1, Nat.lt_trans (Nat.sub_lt h1 Nat.zero_lt_one) h2⟩ : Fin n) ∈ w.ascentSet

/-- Definitional characterization of `isAscentGap`. -/
theorem isAscentGap_def {n : ℕ} (w : Perm (Fin n)) (p : Fin (n + 1)) :
    isAscentGap w p ↔
      ∃ (h1 : 0 < p.val) (h2 : p.val < n),
        (⟨p.val - 1, Nat.lt_trans (Nat.sub_lt h1 Nat.zero_lt_one) h2⟩ : Fin n) ∈ w.ascentSet := by
  rw [isAscentGap]

/-- Decidability of `isAscentGap`. -/
instance instDecidablePredIsAscentGap {n : ℕ} (w : Perm (Fin n)) :
    DecidablePred (isAscentGap w) := fun p ↦
  let d : Decidable (∃ (h1 : 0 < p.val) (h2 : p.val < n),
      (⟨p.val - 1, Nat.lt_trans (Nat.sub_lt h1 Nat.zero_lt_one) h2⟩ : Fin n) ∈ w.ascentSet) :=
    if h1 : 0 < p.val then
      if h2 : p.val < n then
        if hm : (⟨p.val - 1, Nat.lt_trans (Nat.sub_lt h1 Nat.zero_lt_one) h2⟩ : Fin n) ∈
            w.ascentSet then
          isTrue ⟨h1, h2, hm⟩
        else isFalse (fun h ↦ hm h.2.2)
      else isFalse (fun h ↦ h2 h.2.1)
    else isFalse (fun h ↦ h1 h.1)
  @decidable_of_iff _ _ (isAscentGap_def w p).symm d

/-- Order characterization of `isAscentGap` for interior gaps `0 < p.val < n`. -/
theorem isAscentGap_iff_lt {n : ℕ} (w : Perm (Fin n)) {p : Fin (n + 1)}
    (h1 : 0 < p.val) (h2 : p.val < n) :
    isAscentGap w p ↔
      w ⟨p.val - 1, Nat.lt_trans (Nat.sub_lt h1 Nat.zero_lt_one) h2⟩ < w ⟨p.val, h2⟩ := by
  have hsub : p.val - 1 < n - 1 := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let idx : Fin m := ⟨p.val - 1, by omega⟩
  have hcast : (⟨p.val - 1, Nat.lt_trans (Nat.sub_lt h1 Nat.zero_lt_one) h2⟩ : Fin (m + 1)) =
      idx.castSucc := Fin.ext rfl
  have hsucc : (⟨p.val, h2⟩ : Fin (m + 1)) = idx.succ := Fin.ext (by simp [idx]; omega)
  rw [isAscentGap_def]
  constructor
  · rintro ⟨_, _, hm⟩
    rw [hcast, castSucc_mem_ascentSet_iff] at hm
    rwa [hcast, hsucc]
  · intro hlt
    refine ⟨h1, h2, ?_⟩
    rw [hcast, castSucc_mem_ascentSet_iff]
    rwa [← hcast, ← hsucc]

/-- Interior gap `⟨i.val + 1, _⟩` is an ascent gap iff `i ∈ w.ascentSet`. -/
@[simp, grind =]
theorem isAscentGap_succ {n : ℕ} (w : Perm (Fin n)) (i : Fin n) (hi : i.val + 1 < n) :
    isAscentGap w ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ ↔ i ∈ w.ascentSet := by
  have h1 : 0 < (⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ : Fin (n + 1)).val := by simp
  have h2 : (⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ : Fin (n + 1)).val < n := hi
  rw [isAscentGap_def]
  constructor
  · rintro ⟨_, _, hm⟩
    convert hm using 1
    exact Fin.ext (by simp)
  · intro hm
    refine ⟨h1, h2, ?_⟩
    convert hm using 1
    exact Fin.ext (by simp)

/-- Gap `0` and gap `Fin.last n` are never ascent gaps. -/
theorem not_isAscentGap_of_zero_or_last {n : ℕ} (w : Perm (Fin n)) {p : Fin (n + 1)}
    (hp : p.val = 0 ∨ p.val = n) : ¬ isAscentGap w p := by
  rw [isAscentGap_def]
  rintro ⟨h1, h2, _⟩
  omega

/-- A gap-bar multiplicity vector `g : Fin (n + 1) → Fin (k + 1)` is valid for `(w, j)` if `k`
total bars are placed, every ascent gap of `w` receives at least one bar, and every element `x < j`
has at least one bar strictly to the right of its position `w⁻¹ x`. -/
def IsValidGapBars (n k j : ℕ) (w : Perm (Fin n)) (g : Fin (n + 1) → Fin (k + 1)) : Prop :=
  (∑ p : Fin (n + 1), (g p).val = k) ∧
  (∀ p : Fin (n + 1), isAscentGap w p → 1 ≤ (g p).val) ∧
  (∀ x : Fin n, x.val < j →
    1 ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ (w⁻¹ x).val < p.val), (g p).val)

/-- Expansion lemma for `IsValidGapBars`. -/
theorem isValidGapBars_iff (n k j : ℕ) (w : Perm (Fin n))
    (g : Fin (n + 1) → Fin (k + 1)) :
    IsValidGapBars n k j w g ↔
      (∑ p : Fin (n + 1), (g p).val = k) ∧
      (∀ p : Fin (n + 1), isAscentGap w p → 1 ≤ (g p).val) ∧
      (∀ x : Fin n, x.val < j →
        1 ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ (w⁻¹ x).val < p.val), (g p).val) := by
  rw [IsValidGapBars]

/-- Decidability of `IsValidGapBars`. -/
instance instDecidableIsValidGapBars (n k j : ℕ) (w : Perm (Fin n))
    (g : Fin (n + 1) → Fin (k + 1)) : Decidable (IsValidGapBars n k j w g) :=
  @decidable_of_iff _ _ (isValidGapBars_iff n k j w g).symm inferInstance

private lemma flatMap_compElements_lt_of_idx_lt {n k : ℕ} (c : Fin n → Fin (k + 1))
    (L : List (Fin (k + 1))) (hL : L.Pairwise (· < ·)) :
    ∀ {t₁ t₂ : ℕ} (ht₁ : t₁ < t₂) (ht₂ : t₂ < (L.flatMap (compElements c)).length),
      c ((L.flatMap (compElements c))[t₁]'(lt_trans ht₁ ht₂)) <
          c ((L.flatMap (compElements c))[t₂]'ht₂) ∨
        (c ((L.flatMap (compElements c))[t₁]'(lt_trans ht₁ ht₂)) =
            c ((L.flatMap (compElements c))[t₂]'ht₂) ∧
          (L.flatMap (compElements c))[t₂]'ht₂ <
            (L.flatMap (compElements c))[t₁]'(lt_trans ht₁ ht₂)) := by
  induction L with
  | nil =>
    intro t₁ t₂ _ ht₂
    simp at ht₂
  | cons r L' ih =>
    have hL' : L'.Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
    have hr_lt : ∀ r' ∈ L', r < r' := (List.pairwise_cons.mp hL).1
    intro t₁ t₂ ht₁ ht₂
    let a := compElements c r
    let b := L'.flatMap (compElements c)
    have hcons : (r :: L').flatMap (compElements c) = a ++ b := List.flatMap_cons
    have hlen : ((r :: L').flatMap (compElements c)).length = a.length + b.length := by
      rw [hcons, List.length_append]
    by_cases ht₂a : t₂ < a.length
    · have ht₁a : t₁ < a.length := lt_trans ht₁ ht₂a
      have hget₁ : ((r :: L').flatMap (compElements c))[t₁]'(lt_trans ht₁ ht₂) = a[t₁]'ht₁a := by
        simpa only [hcons] using List.getElem_append_left ht₁a
      have hget₂ : ((r :: L').flatMap (compElements c))[t₂]'ht₂ = a[t₂]'ht₂a := by
        simpa only [hcons] using List.getElem_append_left ht₂a
      rw [hget₁, hget₂]
      have hmem₁ : a[t₁]'ht₁a ∈ compElements c r := List.getElem_mem ht₁a
      have hmem₂ : a[t₂]'ht₂a ∈ compElements c r := List.getElem_mem ht₂a
      rw [mem_compElements_iff] at hmem₁ hmem₂
      refine Or.inr ⟨hmem₁.trans hmem₂.symm, ?_⟩
      exact (List.pairwise_iff_getElem.mp (pairwise_gt_compElements c r)) t₁ t₂ ht₁a ht₂a ht₁
    · have hge₂ : a.length ≤ t₂ := Nat.le_of_not_lt ht₂a
      have ht₂b : t₂ - a.length < b.length := by omega
      have hget₂ : ((r :: L').flatMap (compElements c))[t₂]'ht₂ = b[t₂ - a.length]'ht₂b := by
        simpa only [hcons] using List.getElem_append_right hge₂
      by_cases ht₁a : t₁ < a.length
      · have hget₁ : ((r :: L').flatMap (compElements c))[t₁]'(lt_trans ht₁ ht₂) =
            a[t₁]'ht₁a := by
          simpa only [hcons] using List.getElem_append_left ht₁a
        rw [hget₁, hget₂]
        have hmem₁ : a[t₁]'ht₁a ∈ compElements c r := List.getElem_mem ht₁a
        rw [mem_compElements_iff] at hmem₁
        have hmem₂ : b[t₂ - a.length]'ht₂b ∈ b := List.getElem_mem ht₂b
        obtain ⟨r', hr'L, hr'mem⟩ := List.mem_flatMap.mp hmem₂
        rw [mem_compElements_iff] at hr'mem
        exact Or.inl (hmem₁.symm ▸ hr'mem.symm ▸ hr_lt r' hr'L)
      · have hge₁ : a.length ≤ t₁ := Nat.le_of_not_lt ht₁a
        have ht₁b : t₁ - a.length < t₂ - a.length := by omega
        have hget₁ : ((r :: L').flatMap (compElements c))[t₁]'(lt_trans ht₁ ht₂) =
            b[t₁ - a.length]'(lt_trans ht₁b ht₂b) := by
          simpa only [hcons] using List.getElem_append_right hge₁
        rw [hget₁, hget₂]
        exact ih hL' ht₁b ht₂b

private lemma permOfComp_order {n k : ℕ} (c : Fin n → Fin (k + 1)) {i₁ i₂ : Fin n}
    (hi : i₁ < i₂) :
    c (permOfComp c i₁) < c (permOfComp c i₂) ∨
      (c (permOfComp c i₁) = c (permOfComp c i₂) ∧ permOfComp c i₂ < permOfComp c i₁) := by
  have hword := toWord_permOfComp c
  have hlen : (compWord c).length = n := by rw [← hword, length_toWord]
  have hlen_flat : ((List.finRange (k + 1)).flatMap (compElements c)).length = n := by
    rwa [← compWord_def]
  have hi₁ : permOfComp c i₁ =
      ((List.finRange (k + 1)).flatMap (compElements c))[i₁.val]'(hlen_flat.symm ▸ i₁.isLt) := by
    have h1 := getElem_toWord (permOfComp c) i₁.val (by rw [length_toWord]; exact i₁.isLt)
    simp only [Fin.eta] at h1
    rw [← h1]
    have hlist : (permOfComp c).toWord = (List.finRange (k + 1)).flatMap (compElements c) := by
      rw [hword, compWord_def]
    exact List.getElem_of_eq hlist _
  have hi₂ : permOfComp c i₂ =
      ((List.finRange (k + 1)).flatMap (compElements c))[i₂.val]'(hlen_flat.symm ▸ i₂.isLt) := by
    have h1 := getElem_toWord (permOfComp c) i₂.val (by rw [length_toWord]; exact i₂.isLt)
    simp only [Fin.eta] at h1
    rw [← h1]
    have hlist : (permOfComp c).toWord = (List.finRange (k + 1)).flatMap (compElements c) := by
      rw [hword, compWord_def]
    exact List.getElem_of_eq hlist _
  rw [hi₁, hi₂]
  have hnd : (List.finRange (k + 1)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa using hab
  exact flatMap_compElements_lt_of_idx_lt c (List.finRange (k + 1)) hnd
    (Fin.lt_def.mp hi) (hlen_flat.symm ▸ i₂.isLt)

private lemma permOfComp_mono {n k : ℕ} (c : Fin n → Fin (k + 1)) {i₁ i₂ : Fin n}
    (hi : i₁ ≤ i₂) : c (permOfComp c i₁) ≤ c (permOfComp c i₂) := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · rcases permOfComp_order c hlt with h | ⟨heq, _⟩
    · exact h.le
    · exact heq.le
  · exact le_rfl

/-- The gap index (`0 ≤ barPos c b ≤ n`) at which bar `b : Fin k` sits in `barSequence c`, equal
to the number of elements in compartments `≤ b.castSucc`. -/
def barPos {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k) : ℕ :=
  (Finset.univ.filter fun x : Fin n ↦ c x ≤ b.castSucc).card

/-- Definitional expansion of `barPos`. -/
theorem barPos_def {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k) :
    barPos c b = (Finset.univ.filter fun x : Fin n ↦ c x ≤ b.castSucc).card := by
  rw [barPos]

/-- Every bar gap position satisfies `barPos c b ≤ n`. -/
theorem barPos_le {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k) : barPos c b ≤ n := by
  simpa [barPos] using Finset.card_le_univ (Finset.univ.filter fun x : Fin n ↦ c x ≤ b.castSucc)

private lemma barPos_le_iff {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k) (x : Fin n) :
    barPos c b ≤ ((permOfComp c)⁻¹ x).val ↔ b.val < (c x).val := by
  let w := permOfComp c
  let t := w⁻¹ x
  have htx : w t = x := by
    change w (w⁻¹ x) = x
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  constructor
  · intro hle
    by_contra hnot
    have hcx : c x ≤ b.castSucc := Fin.le_def.mpr (not_lt.mp hnot)
    have hsub : (Finset.univ.filter fun i : Fin n ↦ i ≤ t).image w ⊆
        Finset.univ.filter fun y : Fin n ↦ c y ≤ b.castSucc := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, (permOfComp_mono c hi.2).trans (htx.symm ▸ hcx)⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ w.injective] at hcard_le
    have hcard_t : (Finset.univ.filter fun i : Fin n ↦ i ≤ t).card = t.val + 1 := by
      have hmap : (Finset.univ.filter fun i : Fin n ↦ i ≤ t) =
          Finset.univ.map ⟨fun u : Fin (t.val + 1) ↦ ⟨u.val, lt_of_lt_of_le u.isLt t.isLt⟩,
            fun u v h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi
          exact ⟨⟨i.val, Nat.lt_succ_of_le (Fin.le_def.mp hi)⟩, Fin.ext rfl⟩
        · rintro ⟨u, rfl⟩
          exact Fin.le_def.mpr (Nat.lt_succ_iff.mp u.isLt)
      rw [hmap, Finset.card_map, Finset.card_fin]
    have hlt_le : t.val + 1 ≤ barPos c b := hcard_t.symm.trans_le hcard_le
    change barPos c b ≤ t.val at hle
    omega
  · intro hlt
    have hsub : Finset.univ.filter (fun y : Fin n ↦ c y ≤ b.castSucc) ⊆
        (Finset.univ.filter fun i : Fin n ↦ i < t).image w := by
      intro y hy
      rw [Finset.mem_filter] at hy
      refine Finset.mem_image.mpr ⟨w⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · by_contra hnot
        have hti : t ≤ w⁻¹ y := not_lt.mp hnot
        have hmono := permOfComp_mono c hti
        change c (w t) ≤ c (w (w⁻¹ y)) at hmono
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, htx] at hmono
        have hlt' : b.castSucc < c x := Fin.lt_def.mpr hlt
        exact (lt_of_le_of_lt hy.2 hlt').not_ge hmono
      · rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ w.injective] at hcard_le
    have hcard_t : (Finset.univ.filter fun i : Fin n ↦ i < t).card = t.val := by
      have hmap : (Finset.univ.filter fun i : Fin n ↦ i < t) =
          Finset.univ.map ⟨fun u : Fin t.val ↦ ⟨u.val, lt_trans u.isLt t.isLt⟩,
            fun u v h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi
          exact ⟨⟨i.val, Fin.lt_def.mp hi⟩, Fin.ext rfl⟩
        · rintro ⟨u, rfl⟩
          exact Fin.lt_def.mpr u.isLt
      rw [hmap, Finset.card_map, Finset.card_fin]
    exact hcard_le.trans_eq hcard_t

/-- The multiplicity vector `Fin (n + 1) → Fin (k + 1)` counting how many bars of `c` sit at each
gap `p : Fin (n + 1)`. -/
def gapBarsOfComp {n k : ℕ} (c : Fin n → Fin (k + 1)) : Fin (n + 1) → Fin (k + 1) :=
  fun p ↦
    ⟨(Finset.univ.filter fun b : Fin k ↦ barPos c b = p.val).card,
      Nat.lt_succ_of_le
        ((Finset.card_le_univ (Finset.univ.filter fun b : Fin k ↦ barPos c b = p.val)).trans_eq
          (Fintype.card_fin k))⟩

/-- Value expansion of `gapBarsOfComp`. -/
theorem gapBarsOfComp_val {n k : ℕ} (c : Fin n → Fin (k + 1)) (p : Fin (n + 1)) :
    (gapBarsOfComp c p).val = (Finset.univ.filter fun b : Fin k ↦ barPos c b = p.val).card := by
  rw [gapBarsOfComp]

private lemma sum_gapBarsOfComp_filter_le {n k : ℕ} (c : Fin n → Fin (k + 1)) (t : ℕ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val ≤ t), (gapBarsOfComp c p).val =
      (Finset.univ.filter fun b : Fin k ↦ barPos c b ≤ t).card := by
  simp only [gapBarsOfComp, Finset.card_eq_sum_ones]
  have hinner : ∀ p : Fin (n + 1),
      (∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ barPos c b = p.val), 1) =
        ∑ b : Fin k, if barPos c b = p.val then 1 else 0 := by
    intro p
    rw [Finset.sum_filter]
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let q : Fin (n + 1) := ⟨barPos c b, Nat.lt_succ_of_le (barPos_le c b)⟩
  rw [Finset.sum_filter, Finset.sum_eq_single q]
  · simp [q]
  · intro p _ hne
    have hval : barPos c b ≠ p.val := fun h ↦ hne (Fin.ext h.symm)
    simp [hval]
  · intro hnot
    exact absurd (Finset.mem_univ q) hnot

private lemma sum_gapBarsOfComp_eq {n k : ℕ} (c : Fin n → Fin (k + 1)) :
    ∑ p : Fin (n + 1), (gapBarsOfComp c p).val = k := by
  have h := sum_gapBarsOfComp_filter_le c n
  have h1 : Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val ≤ n) = Finset.univ := by
    ext p
    simp [Nat.lt_succ_iff.mp p.isLt]
  have h2 : Finset.univ.filter (fun b : Fin k ↦ barPos c b ≤ n) = Finset.univ := by
    ext b
    simp [barPos_le c b]
  rw [h1, h2, Finset.card_fin] at h
  exact h

private lemma isValidGapBars_of_comp {n k j : ℕ} (c : Fin n → Fin (k + 1))
    (hc : ∀ x : Fin n, x.val < j → (c x).val < k) :
    IsValidGapBars n k j (permOfComp c) (gapBarsOfComp c) := by
  let w := permOfComp c
  refine ⟨sum_gapBarsOfComp_eq c, ?_, ?_⟩
  · intro p hp
    rw [isAscentGap_def] at hp
    rcases hp with ⟨h1, h2, hmem⟩
    have hlt := (isAscentGap_iff_lt w h1 h2).mp ⟨h1, h2, hmem⟩
    let i₁ : Fin n := ⟨p.val - 1, Nat.lt_trans (Nat.sub_lt h1 Nat.zero_lt_one) h2⟩
    let i₂ : Fin n := ⟨p.val, h2⟩
    have hi : i₁ < i₂ := Fin.lt_def.mpr (by change p.val - 1 < p.val; omega)
    have hc_lt : c (w i₁) < c (w i₂) := by
      rcases permOfComp_order c hi with h | ⟨_, hgt⟩
      · exact h
      · exact absurd hgt (not_lt_of_gt hlt)
    let b : Fin k := ⟨(c (w i₁)).val, lt_of_lt_of_le (Fin.lt_def.mp hc_lt)
      (Nat.lt_succ_iff.mp (c (w i₂)).isLt)⟩
    have hb_ge : p.val ≤ barPos c b := by
      have hge' := mt (barPos_le_iff c b (w i₁)).mp
      have hnot : ¬ b.val < (c (w i₁)).val := by simp [b]
      have hlt' : ((permOfComp c)⁻¹ (permOfComp c i₁)).val < barPos c b :=
        lt_of_not_ge (hge' hnot)
      rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at hlt'
      have hi₁_val : i₁.val = p.val - 1 := rfl
      omega
    have hb_le : barPos c b ≤ p.val := by
      have hle' := (barPos_le_iff c b (w i₂)).mpr (Fin.lt_def.mp hc_lt)
      change barPos c b ≤ ((permOfComp c)⁻¹ (permOfComp c i₂)).val at hle'
      rwa [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at hle'
    have hbeq : barPos c b = p.val := le_antisymm hb_le hb_ge
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbeq⟩⟩
  · intro x hx
    have hcx : (c x).val < k := hc x hx
    let b : Fin k := ⟨(c x).val, hcx⟩
    have hb_gt : (w⁻¹ x).val < barPos c b := by
      by_contra hnot
      have hle := (barPos_le_iff c b x).mp (not_lt.mp hnot)
      simp [b] at hle
    let q : Fin (n + 1) := ⟨barPos c b, Nat.lt_succ_of_le (barPos_le c b)⟩
    have hq_mem : q ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ (w⁻¹ x).val < p.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hb_gt⟩
    have h1 : 1 ≤ (gapBarsOfComp c q).val :=
      show 1 ≤ (Finset.univ.filter fun b' : Fin k ↦ barPos c b' = q.val).card from
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩
    exact h1.trans (Finset.single_le_sum (f := fun p : Fin (n + 1) ↦ (gapBarsOfComp c p).val)
      (fun _ _ ↦ Nat.zero_le _) hq_mem)

private def compOfWG {n k : ℕ} (w : Perm (Fin n)) (g : Fin (n + 1) → Fin (k + 1))
    (hsum : ∑ p : Fin (n + 1), (g p).val = k) (x : Fin n) : Fin (k + 1) :=
  ⟨∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val ≤ (w⁻¹ x).val), (g p).val,
    Nat.lt_succ_of_le ((Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)).trans_eq hsum)⟩

private lemma compOfWG_avoid {n k j : ℕ} {w : Perm (Fin n)} {g : Fin (n + 1) → Fin (k + 1)}
    (hval : IsValidGapBars n k j w g) (x : Fin n) (hx : x.val < j) :
    (compOfWG w g hval.1 x).val < k := by
  have h1 := hval.2.2 x hx
  have hsplit : (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val ≤ (w⁻¹ x).val), (g p).val) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ (w⁻¹ x).val < p.val), (g p).val) = k := by
    have hcomp : Finset.univ.filter (fun p : Fin (n + 1) ↦ ¬ p.val ≤ (w⁻¹ x).val) =
        Finset.univ.filter (fun p : Fin (n + 1) ↦ (w⁻¹ x).val < p.val) := by
      ext p; simp [not_le]
    rw [← hcomp, Finset.sum_filter_add_sum_filter_not, hval.1]
  change (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val ≤ (w⁻¹ x).val), (g p).val) < k
  omega

private lemma permOfComp_compOfWG {n k j : ℕ} {w : Perm (Fin n)} {g : Fin (n + 1) → Fin (k + 1)}
    (hval : IsValidGapBars n k j w g) : permOfComp (compOfWG w g hval.1) = w := by
  let c := compOfWG w g hval.1
  have horder : ∀ {i₁ i₂ : Fin n}, i₁ < i₂ →
      c (w i₁) < c (w i₂) ∨ (c (w i₁) = c (w i₂) ∧ w i₂ < w i₁) := by
    intro i₁ i₂ hi
    have hle : c (w i₁) ≤ c (w i₂) := by
      refine Fin.le_def.mpr ?_
      simp only [c, compOfWG, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ p, hp.2.trans (Fin.le_def.mp hi.le)⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hsum_eq :
          (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val ≤ i₁.val), (g p).val) =
            ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val ≤ i₂.val), (g p).val := by
        simpa only [c, compOfWG, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using
          congrArg Fin.val heq
      have hzero : ∀ p : Fin (n + 1), i₁.val < p.val → p.val ≤ i₂.val → (g p).val = 0 := by
        intro p hp1 hp2
        have hsub : Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val ≤ i₁.val) ⊆
            Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val ≤ i₂.val) := by
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨Finset.mem_univ q, hq.2.trans (Fin.le_def.mp hi.le)⟩
        have hdiff := Finset.sum_sdiff hsub (f := fun q : Fin (n + 1) ↦ (g q).val)
        have hsum0 : ∑ x ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val ≤ i₂.val) \
            Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val ≤ i₁.val), (g x).val = 0 := by
          omega
        have hmem : p ∈ Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val ≤ i₂.val) \
            Finset.univ.filter (fun q : Fin (n + 1) ↦ q.val ≤ i₁.val) := by
          simp [hp1, hp2]
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem).trans
          hsum0.le)
      have hstep_dec : ∀ d : ℕ, i₁.val + d ≤ i₂.val →
          ∀ hlt_d : i₁.val + d < n, w ⟨i₁.val + d, hlt_d⟩ ≤ w i₁ := by
        intro d
        induction d with
        | zero =>
          intro _ hlt_d
          have heq' : (⟨i₁.val + 0, hlt_d⟩ : Fin n) = i₁ := Fin.ext (by simp)
          rw [heq']
        | succ d ih =>
          intro hd hlt_d
          have hlt_prev : i₁.val + d < n := by omega
          let q : Fin (n + 1) := ⟨i₁.val + d + 1, by omega⟩
          have hq0 : (g q).val = 0 := hzero q (by simp [q]) (by simp [q]; omega)
          have hnot_asc : ¬ isAscentGap w q := fun hasc ↦ by
            have := hval.2.1 q hasc
            omega
          have hlt_step : w ⟨i₁.val + d + 1, hlt_d⟩ < w ⟨i₁.val + d, hlt_prev⟩ := by
            by_contra hnot
            have hle_step := not_lt.mp hnot
            have hne_step : (⟨i₁.val + d, hlt_prev⟩ : Fin n) ≠ ⟨i₁.val + d + 1, hlt_d⟩ := by
              intro he
              have := congrArg Fin.val he
              simp at this
            have hlt_w : w ⟨i₁.val + d, hlt_prev⟩ < w ⟨i₁.val + d + 1, hlt_d⟩ :=
              lt_of_le_of_ne hle_step (fun he ↦ hne_step (w.injective he))
            apply hnot_asc
            have hq_lt : q.val < n := hlt_d
            exact (isAscentGap_iff_lt w (Nat.succ_pos _) hq_lt).mpr
              (by convert hlt_w using 2; exact Fin.ext (Nat.add_sub_cancel _ 1))
          have hfin : (⟨i₁.val + (d + 1), hlt_d⟩ : Fin n) = ⟨i₁.val + d + 1, hlt_d⟩ :=
            Fin.ext (Nat.add_assoc _ _ _).symm
          rw [hfin]
          exact hlt_step.le.trans (ih (by omega) hlt_prev)
      have hdiff : i₁.val + (i₂.val - i₁.val) = i₂.val := Nat.add_sub_cancel' (Fin.le_def.mp hi.le)
      have hle_w := hstep_dec (i₂.val - i₁.val) hdiff.le (by omega)
      have heq₂ : (⟨i₁.val + (i₂.val - i₁.val), by omega⟩ : Fin n) = i₂ := Fin.ext hdiff
      rw [heq₂] at hle_w
      exact lt_of_le_of_ne hle_w (fun he ↦ hi.ne' (w.injective he))
  have hinv_le : ∀ i₁ i₂ : Fin n, i₁ < i₂ → (permOfComp c)⁻¹ (w i₁) < (permOfComp c)⁻¹ (w i₂) := by
    intro i₁ i₂ hi
    by_contra hnot
    have hge : (permOfComp c)⁻¹ (w i₂) ≤ (permOfComp c)⁻¹ (w i₁) := not_lt.mp hnot
    have hlt_inv : (permOfComp c)⁻¹ (w i₂) < (permOfComp c)⁻¹ (w i₁) :=
      lt_of_le_of_ne hge (fun he ↦ hi.ne' (w.injective ((permOfComp c)⁻¹.injective he)))
    rcases permOfComp_order c hlt_inv with hc_lt | ⟨hc_eq, hw_lt⟩
    · rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hc_lt
      rcases horder hi with hc_lt' | ⟨hc_eq', _⟩
      · exact (lt_trans hc_lt hc_lt').false
      · exact hc_lt.ne hc_eq'.symm
    · rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hc_eq hw_lt
      rcases horder hi with hc_lt' | ⟨_, hw_lt'⟩
      · exact hc_lt'.ne hc_eq.symm
      · exact (lt_trans hw_lt hw_lt').false
  have hstrict : StrictMono ((permOfComp c)⁻¹ * w) := fun a b hab ↦ hinv_le a b hab
  have hbij : ((permOfComp c)⁻¹ * w) = 1 := by
    rcases n with _ | m
    · ext y; exact Fin.elim0 y
    · let f : Perm (Fin (m + 1)) := (permOfComp c)⁻¹ * w
      have hge : ∀ y : Fin (m + 1), y.val ≤ (f y).val := by
        intro y
        induction y using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ y ih =>
          have hlt : (f y.castSucc).val < (f y.succ).val :=
            Fin.lt_def.mp (hstrict (Fin.castSucc_lt_succ (i := y)))
          have ih' : y.val ≤ (f y.castSucc).val := ih
          simp only [Fin.val_succ]
          omega
      have hle : ∀ d : ℕ, ∀ y : Fin (m + 1), m - y.val ≤ d → (f y).val ≤ y.val := by
        intro d
        induction d with
        | zero =>
          intro y hy
          have h2 : (f y).val < m + 1 := (f y).isLt
          omega
        | succ d ih =>
          intro y hy
          by_cases hy_last : m - y.val ≤ d
          · exact ih y hy_last
          · have hlt_n : y.val + 1 < m + 1 := by omega
            let y' : Fin (m + 1) := ⟨y.val + 1, hlt_n⟩
            have hy' : m - y'.val ≤ d := by
              change m - (y.val + 1) ≤ d
              omega
            have ih' := ih y' hy'
            have hlt_f : (f y).val < (f y').val :=
              Fin.lt_def.mp (hstrict (Fin.lt_def.mpr (by change y.val < y.val + 1; omega)))
            have hy'val : y'.val = y.val + 1 := rfl
            omega
      ext y
      exact le_antisymm (hle m y (Nat.sub_le _ _)) (hge y)
  have heq : w = permOfComp c := by
    calc w = permOfComp c * ((permOfComp c)⁻¹ * w) := by simp
      _ = permOfComp c := by rw [hbij, mul_one]
  exact heq.symm

private def prefLt {n k : ℕ} (g : Fin (n + 1) → Fin (k + 1)) (m : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val < m), (g p).val

private lemma prefLt_zero {n k : ℕ} (g : Fin (n + 1) → Fin (k + 1)) : prefLt g 0 = 0 := by
  simp [prefLt]

private lemma prefLt_succ {n k : ℕ} (g : Fin (n + 1) → Fin (k + 1)) (q : Fin (n + 1)) :
    prefLt g (q.val + 1) = prefLt g q.val + (g q).val := by
  have hfilt : Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val < q.val + 1) =
      insert q (Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val < q.val)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : q ∉ Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val < q.val) := by
    simp
  rw [prefLt, hfilt, Finset.sum_insert hnot, add_comm]
  rfl

private lemma prefLt_last_succ {n k : ℕ} (g : Fin (n + 1) → Fin (k + 1)) :
    prefLt g (n + 1) = ∑ p : Fin (n + 1), (g p).val := by
  have hfilt : Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val < n + 1) = Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact p.isLt
  rw [prefLt, hfilt]

private lemma barPos_compOfWG_iff {n k j : ℕ} {w : Perm (Fin n)} {g : Fin (n + 1) → Fin (k + 1)}
    (hval : IsValidGapBars n k j w g) (b : Fin k) (q : Fin (n + 1)) :
    barPos (compOfWG w g hval.1) b = q.val ↔
      prefLt g q.val ≤ b.val ∧ b.val < prefLt g q.val + (g q).val := by
  let c := compOfWG w g hval.1
  have hperm : permOfComp c = w := permOfComp_compOfWG hval
  have hpref : ∀ i : Fin n, (c (w i)).val = prefLt g (i.val + 1) := by
    intro i
    simp only [c, compOfWG, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, prefLt]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hle_i : ∀ i : Fin n, barPos c b ≤ i.val ↔ b.val < prefLt g (i.val + 1) := by
    intro i
    have hbp := barPos_le_iff c b (w i)
    rw [hperm, Equiv.Perm.coe_inv, Equiv.symm_apply_apply, hpref i] at hbp
    exact hbp
  have hlt_i : ∀ i : Fin n, i.val < barPos c b ↔ prefLt g (i.val + 1) ≤ b.val := by
    intro i
    rw [← not_le, hle_i i, not_lt]
  have hlast : prefLt g q.val + (g q).val = prefLt g (q.val + 1) := (prefLt_succ g q).symm
  rw [hlast]
  constructor
  · intro hbp
    refine ⟨?_, ?_⟩
    · cases hq : q.val with
      | zero => rw [prefLt_zero]; exact Nat.zero_le _
      | succ m =>
        have hm : m < n := by have := q.isLt; omega
        let i : Fin n := ⟨m, hm⟩
        have hilt : i.val < barPos c b := by rw [hbp, hq]; simp [i]
        simpa [i, hq] using (hlt_i i).mp hilt
    · by_cases hqn : q.val < n
      · let i : Fin n := ⟨q.val, hqn⟩
        have hile : barPos c b ≤ i.val := by rw [hbp]
        exact (hle_i i).mp hile
      · have hqeq : q.val = n := by have := q.isLt; omega
        rw [hqeq, prefLt_last_succ, hval.1]
        exact b.isLt
  · rintro ⟨h1, h2⟩
    have hge : q.val ≤ barPos c b := by
      cases hq : q.val with
      | zero => exact Nat.zero_le _
      | succ m =>
        have hm : m < n := by have := q.isLt; omega
        let i : Fin n := ⟨m, hm⟩
        have hi_le : prefLt g (i.val + 1) ≤ b.val := by simpa [i, hq] using h1
        have hilt := (hlt_i i).mpr hi_le
        change m < barPos c b at hilt
        omega
    have hle : barPos c b ≤ q.val := by
      by_cases hqn : q.val < n
      · let i : Fin n := ⟨q.val, hqn⟩
        exact (hle_i i).mpr h2
      · have hqeq : q.val = n := by have := q.isLt; omega
        rw [hqeq]
        exact barPos_le c b
    exact le_antisymm hle hge

private lemma gapBarsOfComp_compOfWG {n k j : ℕ} {w : Perm (Fin n)} {g : Fin (n + 1) → Fin (k + 1)}
    (hval : IsValidGapBars n k j w g) : gapBarsOfComp (compOfWG w g hval.1) = g := by
  let c := compOfWG w g hval.1
  ext q
  simp only [gapBarsOfComp]
  have hfilt : (Finset.univ.filter fun b : Fin k ↦ barPos c b = q.val) =
      Finset.univ.filter fun b : Fin k ↦
        prefLt g q.val ≤ b.val ∧ b.val < prefLt g q.val + (g q).val := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact barPos_compOfWG_iff hval b q
  rw [hfilt]
  have hle_k : prefLt g q.val + (g q).val ≤ k := by
    rw [← prefLt_succ g q]
    have hsub : Finset.univ.filter (fun p : Fin (n + 1) ↦ p.val < q.val + 1) ⊆ Finset.univ :=
      Finset.subset_univ _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)).trans_eq
      hval.1
  let e : Fin (g q).val ≃
      { b : Fin k // prefLt g q.val ≤ b.val ∧ b.val < prefLt g q.val + (g q).val } :=
    { toFun := fun u ↦ ⟨⟨prefLt g q.val + u.val, lt_of_lt_of_le (Nat.add_lt_add_left u.isLt _)
        hle_k⟩, Nat.le_add_right _ _, Nat.add_lt_add_left u.isLt _⟩
      invFun := fun b ↦ ⟨b.1.val - prefLt g q.val, by have := b.2.1; have := b.2.2; omega⟩
      left_inv := fun u ↦ Fin.ext (by simp)
      right_inv := fun b ↦ Subtype.ext (Fin.ext (by have := b.2.1; simp; omega)) }
  exact (Fintype.card_subtype
      (fun b : Fin k ↦ prefLt g q.val ≤ b.val ∧ b.val < prefLt g q.val + (g q).val)).symm ▸
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin _))

private lemma compOfWG_gapBarsOfComp {n k j : ℕ} (c : Fin n → Fin (k + 1))
    (hc : ∀ x : Fin n, x.val < j → (c x).val < k) :
    compOfWG (permOfComp c) (gapBarsOfComp c) (isValidGapBars_of_comp c hc).1 = c := by
  ext x
  simp only [compOfWG]
  rw [sum_gapBarsOfComp_filter_le c ((permOfComp c)⁻¹ x).val]
  have hfilt : (Finset.univ.filter fun b : Fin k ↦ barPos c b ≤ ((permOfComp c)⁻¹ x).val) =
      Finset.univ.filter fun b : Fin k ↦ b.val < (c x).val := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact barPos_le_iff c b x
  rw [hfilt]
  have hcx : (c x).val ≤ k := Nat.lt_succ_iff.mp (c x).isLt
  let e : Fin (c x).val ≃ { b : Fin k // b.val < (c x).val } :=
    { toFun := fun u ↦ ⟨⟨u.val, lt_of_lt_of_le u.isLt hcx⟩, u.isLt⟩
      invFun := fun b ↦ ⟨b.1.val, b.2⟩
      left_inv := fun u ↦ Fin.ext rfl
      right_inv := fun b ↦ Subtype.ext (Fin.ext rfl) }
  exact (Fintype.card_subtype (fun b : Fin k ↦ b.val < (c x).val)).symm ▸
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin _))

/-- Explicit equivalence between compartment assignments avoiding the last compartment on
`{x | x.val < j}` and valid `(w, g)` gap-bar configurations. -/
def compAvoidEquivGapBars (n k j : ℕ) :
    { c : Fin n → Fin (k + 1) // ∀ x : Fin n, x.val < j → (c x).val < k } ≃
      { p : Perm (Fin n) × (Fin (n + 1) → Fin (k + 1)) // IsValidGapBars n k j p.1 p.2 } where
  toFun := fun c ↦ ⟨(permOfComp c.1, gapBarsOfComp c.1), isValidGapBars_of_comp c.1 c.2⟩
  invFun := fun p ↦ ⟨compOfWG p.1.1 p.1.2 p.2.1, compOfWG_avoid p.2⟩
  left_inv := fun c ↦ Subtype.ext (compOfWG_gapBarsOfComp c.1 c.2)
  right_inv := fun p ↦ Subtype.ext (Prod.ext (permOfComp_compOfWG p.2) (gapBarsOfComp_compOfWG p.2))

/-- The permutation component of `compAvoidEquivGapBars` is `permOfComp`. -/
@[simp, grind =]
theorem compAvoidEquivGapBars_fst {n k j : ℕ}
    (c : { c : Fin n → Fin (k + 1) // ∀ x : Fin n, x.val < j → (c x).val < k }) :
    (compAvoidEquivGapBars n k j c).1.1 = permOfComp c.1 := by
  rw [compAvoidEquivGapBars]
  rfl

/-- The gap-multiplicity component of `compAvoidEquivGapBars` is `gapBarsOfComp`. -/
@[simp, grind =]
theorem compAvoidEquivGapBars_snd {n k j : ℕ}
    (c : { c : Fin n → Fin (k + 1) // ∀ x : Fin n, x.val < j → (c x).val < k }) :
    (compAvoidEquivGapBars n k j c).1.2 = gapBarsOfComp c.1 := by
  rw [compAvoidEquivGapBars]
  rfl

/-! ### Gap-consistent extraneous bars (Bóna p. 8) and Example 2 -/

/-- Definition 2.3 (`main.tex:114-120`, gap-consistent repair): Bóna's gap-consistent
extraneous-bar predicate: a bar `b : Fin k` is extraneous if either (a) it is immediately followed
by another bar (`b.val + 1 < k` and `compElements c b.succ = []`), or (b') it sits at a non-ascent
gap of the underlying permutation `permOfComp c`. -/
def IsGapExtraneousBar {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k) : Prop :=
  (b.val + 1 < k ∧ compElements c b.succ = []) ∨
    ¬ isAscentGap (permOfComp c) ⟨barPos c b, Nat.lt_succ_of_le (barPos_le c b)⟩

/-- Definitional characterization of `IsGapExtraneousBar`. -/
@[simp, grind =]
theorem isGapExtraneousBar_iff {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k) :
    IsGapExtraneousBar c b ↔
      (b.val + 1 < k ∧ compElements c b.succ = []) ∨
        ¬ isAscentGap (permOfComp c) ⟨barPos c b, Nat.lt_succ_of_le (barPos_le c b)⟩ := by
  rw [IsGapExtraneousBar]

private lemma barPos_mono {n k : ℕ} (c : Fin n → Fin (k + 1)) {b₁ b₂ : Fin k} (hb : b₁ ≤ b₂) :
    barPos c b₁ ≤ barPos c b₂ := by
  rw [barPos_def, barPos_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨Finset.mem_univ _, hx.2.trans (Fin.castSucc_le_castSucc_iff.mpr hb)⟩

private lemma compElements_succ_eq_nil_iff_barPos_eq {n k : ℕ} (c : Fin n → Fin (k + 1))
    {b : Fin k} (hb : b.val + 1 < k) :
    compElements c b.succ = [] ↔ barPos c ⟨b.val + 1, hb⟩ = barPos c b := by
  let b' : Fin k := ⟨b.val + 1, hb⟩
  have hcast : b'.castSucc = b.succ := Fin.ext rfl
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin n ↦ c x ≤ b.castSucc)
      (Finset.univ.filter fun x : Fin n ↦ c x = b.succ) := by
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    rw [Finset.mem_filter] at h1 h2
    have hlt : b.castSucc < b.succ := Fin.castSucc_lt_succ
    exact (not_le_of_gt hlt) (h2.2 ▸ h1.2)
  have hunion : (Finset.univ.filter fun x : Fin n ↦ c x ≤ b'.castSucc) =
      (Finset.univ.filter fun x : Fin n ↦ c x ≤ b.castSucc) ∪
        (Finset.univ.filter fun x : Fin n ↦ c x = b.succ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hcast,
      Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  have hcard :
      barPos c b' = barPos c b + (Finset.univ.filter fun x : Fin n ↦ c x = b.succ).card := by
    rw [barPos_def, barPos_def, hunion, Finset.card_union_of_disjoint hdisj]
  have hnil : compElements c b.succ = [] ↔
      (Finset.univ.filter fun x : Fin n ↦ c x = b.succ).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, List.eq_nil_iff_forall_not_mem]
    refine forall_congr' fun x ↦ ?_
    rw [mem_compElements_iff, Finset.mem_filter]
    simp
  rw [hnil]
  change _ ↔ barPos c b' = barPos c b
  omega

/-- Every gap-extraneous bar satisfies the literal `IsExtraneousBar` condition. -/
theorem isExtraneousBar_of_isGapExtraneousBar {n k : ℕ} (c : Fin n → Fin (k + 1)) (b : Fin k)
    (h : IsGapExtraneousBar c b) : IsExtraneousBar c b := by
  rw [isGapExtraneousBar_iff] at h
  rw [isExtraneousBar_iff_forall]
  intro x hx y hy
  rcases h with ⟨_, hemp⟩ | hnot
  · simp [hemp] at hy
  · rw [mem_compElements_iff] at hx hy
    let w := permOfComp c
    have hpos : 0 < barPos c b := by
      rw [barPos_def]
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.le⟩⟩
    have hlt_n : barPos c b < n := by
      have hnot_lt : ¬ (w⁻¹ y).val < barPos c b := by
        rw [not_lt, barPos_le_iff, hy]
        simp
      have hylt := (w⁻¹ y).isLt
      omega
    let i₁ : Fin n := ⟨barPos c b - 1, by omega⟩
    let i₂ : Fin n := ⟨barPos c b, hlt_n⟩
    have hnot_lt_w : ¬ w i₁ < w i₂ := by
      intro hlt
      exact hnot ((isAscentGap_iff_lt w hpos hlt_n).mpr hlt)
    have hwi_gt : w i₂ < w i₁ := by
      have hle := not_lt.mp hnot_lt_w
      have hne : i₁ ≠ i₂ := by
        intro he
        have hv := congrArg Fin.val he
        simp [i₁, i₂] at hv
        omega
      exact lt_of_le_of_ne hle (fun he ↦ hne (w.injective he.symm))
    have hix : w⁻¹ x ≤ i₁ := by
      have hnot_ge : ¬ barPos c b ≤ (w⁻¹ x).val := by
        rw [barPos_le_iff, hx]
        simp
      exact Fin.le_def.mpr (by change (w⁻¹ x).val ≤ barPos c b - 1; omega)
    have hiy : i₂ ≤ w⁻¹ y := by
      have hle := (barPos_le_iff c b y).mpr (by rw [hy]; simp)
      exact Fin.le_def.mpr hle
    have hcx1 : c (w i₁) = b.castSucc := by
      have h1 : c (w i₁) ≤ b.castSucc := by
        by_contra hgt
        have hlt' : b.val < (c (w i₁)).val := Fin.lt_def.mp (lt_of_not_ge hgt)
        have hbp := (barPos_le_iff c b (w i₁)).mpr hlt'
        change barPos c b ≤ (w⁻¹ (w i₁)).val at hbp
        rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at hbp
        have hi1v : i₁.val = barPos c b - 1 := rfl
        omega
      have h2 : b.castSucc ≤ c (w i₁) := by
        have hm := permOfComp_mono c hix
        change c (w (w⁻¹ x)) ≤ c (w i₁) at hm
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hx] at hm
        exact hm
      exact le_antisymm h1 h2
    have hcy2 : c (w i₂) = b.succ := by
      have h1 : b.castSucc < c (w i₂) := by
        have hbp : barPos c b ≤ (w⁻¹ (w i₂)).val := by
          rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact Fin.lt_def.mpr ((barPos_le_iff c b (w i₂)).mp hbp)
      have h2 : c (w i₂) ≤ b.succ := by
        have hm := permOfComp_mono c hiy
        change c (w i₂) ≤ c (w (w⁻¹ y)) at hm
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hy] at hm
        exact hm
      exact le_antisymm h2 (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp h1)))
    have hle_x : w i₁ ≤ x := by
      rcases lt_or_eq_of_le hix with hlt | heq
      · rcases permOfComp_order c hlt with hc_lt | ⟨_, hgt⟩
        · change c (w (w⁻¹ x)) < c (w i₁) at hc_lt
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hx, hcx1] at hc_lt
          exact absurd hc_lt (lt_irrefl _)
        · change w i₁ < w (w⁻¹ x) at hgt
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hgt
          exact hgt.le
      · rw [← heq, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    have hle_y : y ≤ w i₂ := by
      rcases lt_or_eq_of_le hiy with hlt | heq
      · rcases permOfComp_order c hlt with hc_lt | ⟨_, hgt⟩
        · change c (w i₂) < c (w (w⁻¹ y)) at hc_lt
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hy, hcy2] at hc_lt
          exact absurd hc_lt (lt_irrefl _)
        · change w (w⁻¹ y) < w i₂ at hgt
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hgt
          exact hgt.le
      · rw [heq, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    exact lt_of_le_of_lt hle_y (lt_of_lt_of_le hwi_gt hle_x)

/-- Whenever bar `b` is not immediately preceded by another bar (`b.val = 0` or its left
compartment `b.castSucc` is nonempty), `IsGapExtraneousBar c b` agrees with the literal
`IsExtraneousBar c b`. -/
theorem isGapExtraneousBar_iff_isExtraneousBar_of_not_preceded {n k : ℕ}
    (c : Fin n → Fin (k + 1)) (b : Fin k)
    (hpre : b.val = 0 ∨ compElements c b.castSucc ≠ []) :
    IsGapExtraneousBar c b ↔ IsExtraneousBar c b := by
  refine ⟨isExtraneousBar_of_isGapExtraneousBar c b, fun hex ↦ ?_⟩
  rw [isGapExtraneousBar_iff]
  by_cases hasc : isAscentGap (permOfComp c) ⟨barPos c b, Nat.lt_succ_of_le (barPos_le c b)⟩
  · left
    have hpos : 0 < barPos c b := by
      rw [isAscentGap_def] at hasc; exact hasc.1
    have hlt_n : barPos c b < n := by
      rw [isAscentGap_def] at hasc; exact hasc.2.1
    let w := permOfComp c
    let i₁ : Fin n := ⟨barPos c b - 1, by omega⟩
    let i₂ : Fin n := ⟨barPos c b, hlt_n⟩
    have hw_lt : w i₁ < w i₂ := (isAscentGap_iff_lt w hpos hlt_n).mp hasc
    have hcx1 : c (w i₁) = b.castSucc := by
      have h1 : c (w i₁) ≤ b.castSucc := by
        by_contra hgt
        have hbp := (barPos_le_iff c b (w i₁)).mpr (Fin.lt_def.mp (lt_of_not_ge hgt))
        change barPos c b ≤ (w⁻¹ (w i₁)).val at hbp
        rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at hbp
        have hi1v : i₁.val = barPos c b - 1 := rfl
        omega
      rcases hpre with hb0 | hne
      · exact le_antisymm h1 (Fin.le_def.mpr (by simp [hb0]))
      · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
        rw [mem_compElements_iff] at hz
        have hiz : w⁻¹ z ≤ i₁ := by
          have hnot : ¬ barPos c b ≤ (w⁻¹ z).val := by rw [barPos_le_iff, hz]; simp
          exact Fin.le_def.mpr (by change (w⁻¹ z).val ≤ barPos c b - 1; omega)
        have h2 := permOfComp_mono c hiz
        change c (w (w⁻¹ z)) ≤ c (w i₁) at h2
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hz] at h2
        exact le_antisymm h1 h2
    have hcy2_gt : b.castSucc < c (w i₂) := by
      have hbp : barPos c b ≤ (w⁻¹ (w i₂)).val := by
        rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
      exact Fin.lt_def.mpr ((barPos_le_iff c b (w i₂)).mp hbp)
    by_cases hsucc_nil : compElements c b.succ = []
    · refine ⟨?_, hsucc_nil⟩
      by_contra hlast
      have hbeq : b.val + 1 = k := by have := b.isLt; omega
      have hcy2_eq : c (w i₂) = b.succ := Fin.ext (by
        have h1 := Fin.lt_def.mp hcy2_gt
        have h2 := (c (w i₂)).isLt
        simp only [Fin.val_castSucc] at h1
        simp only [Fin.val_succ]
        omega)
      have hmem : w i₂ ∈ compElements c b.succ := (mem_compElements_iff c b.succ (w i₂)).mpr hcy2_eq
      simp [hsucc_nil] at hmem
    · exfalso
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hsucc_nil
      rw [mem_compElements_iff] at hz
      have hiz : i₂ ≤ w⁻¹ z := Fin.le_def.mpr ((barPos_le_iff c b z).mpr (by rw [hz]; simp))
      have hcy2_le : c (w i₂) ≤ b.succ := by
        have hm := permOfComp_mono c hiz
        change c (w i₂) ≤ c (w (w⁻¹ z)) at hm
        rwa [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hz] at hm
      have hcy2_eq : c (w i₂) = b.succ :=
        le_antisymm hcy2_le (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hcy2_gt)))
      have hlt' := (isExtraneousBar_iff_forall c b).mp hex (w i₁)
        ((mem_compElements_iff c b.castSucc (w i₁)).mpr hcx1) (w i₂)
        ((mem_compElements_iff c b.succ (w i₂)).mpr hcy2_eq)
      exact (lt_asymm hw_lt) hlt'
  · exact Or.inr hasc

/-- Exact gap-level characterization of `IsGapExtraneousBar`: gap `p` contains a gap-extraneous bar
iff either `p` is an ascent gap with at least `2` bars, or `p` is a non-ascent gap with at least
`1` bar. -/
theorem exists_isGapExtraneousBar_at_gap_iff {n k : ℕ} (c : Fin n → Fin (k + 1))
    (p : Fin (n + 1)) :
    (∃ b : Fin k, barPos c b = p.val ∧ IsGapExtraneousBar c b) ↔
      if isAscentGap (permOfComp c) p then 2 ≤ (gapBarsOfComp c p).val
      else 1 ≤ (gapBarsOfComp c p).val := by
  let F := Finset.univ.filter fun b : Fin k ↦ barPos c b = p.val
  have hcard : (gapBarsOfComp c p).val = F.card := gapBarsOfComp_val c p
  rw [hcard]
  split_ifs with hasc
  · constructor
    · rintro ⟨b, hbp, hex⟩
      rw [isGapExtraneousBar_iff] at hex
      have hfin : (⟨barPos c b, Nat.lt_succ_of_le (barPos_le c b)⟩ : Fin (n + 1)) = p :=
        Fin.ext hbp
      rw [hfin] at hex
      rcases hex with ⟨hblt, hnil⟩ | hnot
      · have hbp' : barPos c ⟨b.val + 1, hblt⟩ = p.val :=
          ((compElements_succ_eq_nil_iff_barPos_eq c hblt).mp hnil).trans hbp
        let b' : Fin k := ⟨b.val + 1, hblt⟩
        have hbF : b ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp⟩
        have hb'F : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp'⟩
        have hne : b ≠ b' := by
          intro h
          have hv := congrArg Fin.val h
          simp [b'] at hv
        exact Finset.one_lt_card.mpr ⟨b, hbF, b', hb'F, hne⟩
      · exact absurd hasc hnot
    · intro h2
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp h2
      have hbp₁ : barPos c b₁ = p.val := (Finset.mem_filter.mp hb₁).2
      have hbp₂ : barPos c b₂ = p.val := (Finset.mem_filter.mp hb₂).2
      have hpair : ∀ {a b : Fin k}, a < b → barPos c a = p.val → barPos c b = p.val →
          ∃ d : Fin k, barPos c d = p.val ∧ IsGapExtraneousBar c d := by
        intro a b hab ha hb
        have halt : a.val + 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hab)) b.isLt
        let a' : Fin k := ⟨a.val + 1, halt⟩
        have hle1 : barPos c a ≤ barPos c a' :=
          barPos_mono c (Fin.le_def.mpr (Nat.le_succ a.val))
        have hle2 : barPos c a' ≤ barPos c b :=
          barPos_mono c (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hab)))
        have ha'_eq : barPos c a' = barPos c a := by omega
        refine ⟨a, ha, (isGapExtraneousBar_iff c a).mpr (Or.inl ⟨halt, ?_⟩)⟩
        exact (compElements_succ_eq_nil_iff_barPos_eq c halt).mpr ha'_eq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair hlt hbp₁ hbp₂
      · exact hpair hgt hbp₂ hbp₁
  · constructor
    · rintro ⟨b, hbp, _⟩
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbp⟩⟩
    · intro h1
      obtain ⟨b, hb⟩ := Finset.card_pos.mp h1
      have hbp : barPos c b = p.val := (Finset.mem_filter.mp hb).2
      have hfin : (⟨barPos c b, Nat.lt_succ_of_le (barPos_le c b)⟩ : Fin (n + 1)) = p :=
        Fin.ext hbp
      exact ⟨b, hbp, (isGapExtraneousBar_iff c b).mpr (Or.inr (hfin ▸ hasc))⟩

/-- Example 2 (`main.tex:122-128`): concrete verification on the `n = 7, k = 4` bar-and-integer
arrangement `32 | 1 || 7654 |`: `barSequence c` equals
`[3, 2, |, 1, |, |, 7, 6, 5, 4, |]`, and under `IsGapExtraneousBar` the 1st, 2nd, and 4th bars
(`0, 1, 3`) are extraneous while the 3rd bar (`2`) is not. -/
theorem example_bars_fin7 :
    let c : Fin 7 → Fin 5 := ![1, 0, 0, 3, 3, 3, 3]
    barSequence c =
      [some 2, some 1, none, some 0, none, none, some 6, some 5, some 4, some 3, none] ∧
      IsGapExtraneousBar c 0 ∧ IsGapExtraneousBar c 1 ∧
      ¬ IsGapExtraneousBar c 2 ∧ IsGapExtraneousBar c 3 := by
  intro c
  have hc0 : compElements c 0 = [2, 1] :=
    compElements_eq_of_pairwise c 0 [2, 1] (by decide) (by decide)
  have hc1 : compElements c 1 = [0] :=
    compElements_eq_of_pairwise c 1 [0] (by decide) (by decide)
  have hc2 : compElements c 2 = [] :=
    compElements_eq_of_pairwise c 2 [] (by decide) (by decide)
  have hc3 : compElements c 3 = [6, 5, 4, 3] :=
    compElements_eq_of_pairwise c 3 [6, 5, 4, 3] (by decide) (by decide)
  have hc4 : compElements c 4 = [] :=
    compElements_eq_of_pairwise c 4 [] (by decide) (by decide)
  have hrange : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  have hbar : barSequence c =
      [some 2, some 1, none, some 0, none, none, some 6, some 5, some 4, some 3, none] := by
    rw [barSequence_def, hrange]
    simp only [List.map_cons, List.map_nil, hc0, hc1, hc2, hc3, hc4]
    decide
  have hword : compWord c = [2, 1, 0, 6, 5, 4, 3] := by
    rw [compWord_def, hrange]
    simp only [List.flatMap_cons, List.flatMap_nil, hc0, hc1, hc2, hc3, hc4]
    rfl
  have hperm : permOfComp c = ofWord ([2, 1, 0, 6, 5, 4, 3] : List (Fin 7)) (by decide) := by
    apply toWord_injective
    rw [toWord_permOfComp, toWord_ofWord, hword]
  have hp0 : barPos c 0 = 2 := by rw [barPos_def]; decide
  have hp2 : barPos c 2 = 3 := by rw [barPos_def]; decide
  have hp3 : barPos c 3 = 7 := by rw [barPos_def]; decide
  have h0 : IsGapExtraneousBar c 0 := by
    rw [isGapExtraneousBar_iff]
    right
    rw [hperm, isAscentGap_iff_lt _ (show 0 < barPos c 0 by omega) (show barPos c 0 < 7 by omega)]
    simp [hp0, ofWord_apply]
  have h1 : IsGapExtraneousBar c 1 := by
    rw [isGapExtraneousBar_iff]
    left
    exact ⟨by decide, hc2⟩
  have h2 : ¬ IsGapExtraneousBar c 2 := by
    rw [isGapExtraneousBar_iff]
    push Not
    refine ⟨fun _ ↦ by simp [hc3], ?_⟩
    rw [hperm, isAscentGap_iff_lt _ (show 0 < barPos c 2 by omega) (show barPos c 2 < 7 by omega)]
    simp [hp2, ofWord_apply]
  have h3 : IsGapExtraneousBar c 3 := by
    rw [isGapExtraneousBar_iff]
    right
    exact not_isAscentGap_of_zero_or_last _ (Or.inr hp3)
  exact ⟨hbar, h0, h1, h2, h3⟩

end Papers.arxiv_1406_7317
