module

public import Papers.arxiv_1412_5842.SimpleOneIdent

/-!
# Radius-2 Identifying Code Constructions (Theorem 3.7)

This module formalizes Theorem 3.7 (`\label{thm:2ident}`, lines 357–383) of Debra Boutin,
Victoria Horan Goliber, and Mikko Pelto, *Identifying Codes on Directed De Bruijn Graphs*,
`arXiv:1412.5842v3`, together with compiling counterexamples and sharp repaired statements:

1. **Even `n ≥ 4`, `2 ≤ Fintype.card α`**:
   - `evenTwoIdentCode α n = {x | x[1] ≠ x[n - 1]}` is an optimal `2`-identifying code of size
     `d^{n-1}(d - 1)` (`isIdentifyingCode_evenTwoIdentCode`, `identCodeNum_two_eq_of_even`).
2. **Odd `n ≥ 5`**:
   - Counterexample 1 (`not_isIdentifyingCode_oddTwoIdentCode_binary_fin_three_five`): the literal
     `S'` swapping `(ab)^{(n-1)/2}a` and `(ab)^{(n-1)/2}b` only over `A_2 = {0, 1}` fails for
     `d = 3, n = 5` at `x = 02020`, `y = 02022`.
   - Counterexample 2 (`not_isIdentifyingCode_oddTwoIdentCode_full_fin_two_five`): even swapping
     over all `a ≠ b ∈ A_d` fails for `d = 2, n = 5` because `01010` and `10101` share the same
     `2`-identifying set `{00101, 11010}`.
   - Sharp repaired theorem (`isIdentifyingCode_oddTwoIdentCode`,
     `identCodeNum_two_eq_of_odd_of_card_ge_three`): for odd `n ≥ 5` and `3 ≤ Fintype.card α`,
     `oddTwoIdentCode α n` (swapping `(ab)^{(n-1)/2}a` for `(ab)^{(n-1)/2}b` across all
     `a ≠ b ∈ α`) is an optimal `2`-identifying code of size `d^{n-1}(d - 1)`.

## Main declarations

- `evenTwoIdentCode`, `mem_evenTwoIdentCode_iff`, `card_evenTwoIdentCode`,
  `isIdentifyingCode_evenTwoIdentCode`, `identCodeNum_two_eq_of_even`
- `IsAltWordA`, `IsAltWordB`, `oddTwoIdentCode`, `mem_oddTwoIdentCode_iff`,
  `card_oddTwoIdentCode`, `isIdentifyingCode_oddTwoIdentCode`,
  `identCodeNum_two_eq_of_odd_of_card_ge_three`
- `not_isIdentifyingCode_oddTwoIdentCode_binary_fin_three_five`,
  `not_isIdentifyingCode_oddTwoIdentCode_full_fin_two_five`

## Source correspondence

- `DirIDCodes_VHG_20170612.tex`:
  - Theorem 3.7 (`\label{thm:2ident}`, lines 357–383): `evenTwoIdentCode`,
    `isIdentifyingCode_evenTwoIdentCode`, `identCodeNum_two_eq_of_even`, `oddTwoIdentCode`,
    `isIdentifyingCode_oddTwoIdentCode`, `identCodeNum_two_eq_of_odd_of_card_ge_three`,
    `not_isIdentifyingCode_oddTwoIdentCode_binary_fin_three_five`,
    `not_isIdentifyingCode_oddTwoIdentCode_full_fin_two_five`.

## Formalization notes

- Theorem 3.7 (`\label{thm:2ident}`, line 357), odd `n > 3` branch: the printed adjustment uses
  `a ≠ b ∈ A_2` (which fails for `d ≥ 3` on letters outside `{0, 1}`), and even over `A_d` requires
  `d ≥ 3` (at `d = 2, n = 5`, `01010` and `10101` share the `2`-identifying set `{00101, 11010}`;
  note Theorem 3.6 independently constructs an optimal `2`-identifying code for `d = 2, n ≥ 5`).
  Holds for odd `n ≥ 5, d ≥ 3` when replacing `A_2` with `A_d`; see
  `Papers/arxiv_1412_5842/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1412_5842

open Finset Function Set

section TwoIdent

/-- The base set `S = A_d^n \ {x | x[1] = x[n - 1]}` from Theorem 3.7:
vertices whose second letter and last letter differ (`n ≥ 2`). -/
def evenTwoIdentCode (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Finset (DeBruijnVertex α n) :=
  if hn : 2 ≤ n then
    Finset.univ.filter fun x : DeBruijnVertex α n ↦
      x.val[1]'(by rw [x.length_val]; omega) ≠ x.val[n - 1]'(by rw [x.length_val]; omega)
  else ∅

@[simp]
theorem mem_evenTwoIdentCode_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 2 ≤ n)
    {x : DeBruijnVertex α n} :
    x ∈ evenTwoIdentCode α n ↔
      x.val[1]'(by rw [x.length_val]; omega) ≠ x.val[n - 1]'(by rw [x.length_val]; omega) := by
  simp [evenTwoIdentCode, hn]

/-- For `n ≥ 3`, `evenTwoIdentCode α n` has cardinality `d^{n-1}(d - 1)`. -/
theorem card_evenTwoIdentCode {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 3 ≤ n) :
    (evenTwoIdentCode α n).card = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  have hn2 : 2 ≤ n := by omega
  let swap01 (x : DeBruijnVertex α n) : DeBruijnVertex α n :=
    (DeBruijnVertex.equivTuple α n).symm fun i ↦
      if i.1 = 0 then DeBruijnVertex.equivTuple α n x ⟨1, by omega⟩
      else if i.1 = 1 then DeBruijnVertex.equivTuple α n x ⟨0, by omega⟩
      else DeBruijnVertex.equivTuple α n x i
  have hswap_at (x : DeBruijnVertex α n) (i : ℕ) (hi : i < n) :
      (swap01 x).val[i]'(by rw [(swap01 x).length_val]; exact hi) =
        if i = 0 then x.val[1]'(by rw [x.length_val]; omega)
        else if i = 1 then x.val[0]'(by rw [x.length_val]; omega)
        else x.val[i]'(by rw [x.length_val]; exact hi) := by
    have h := (DeBruijnVertex.equivTuple α n).apply_symm_apply fun j : Fin n ↦
      if j.1 = 0 then DeBruijnVertex.equivTuple α n x ⟨1, by omega⟩
      else if j.1 = 1 then DeBruijnVertex.equivTuple α n x ⟨0, by omega⟩
      else DeBruijnVertex.equivTuple α n x j
    have hi_eq := congrFun h ⟨i, hi⟩
    simpa only [swap01, DeBruijnVertex.equivTuple_apply] using hi_eq
  have hswap_inv (x : DeBruijnVertex α n) : swap01 (swap01 x) = x := by
    ext1
    refine List.ext_getElem (by simp [(swap01 _).length_val, x.length_val]) fun i hi1 hi2 ↦ ?_
    rw [x.length_val] at hi2
    rw [hswap_at (swap01 x) i hi2]
    rcases i with _ | _ | i
    · simp [hswap_at x 1 (by omega)]
    · simp [hswap_at x 0 (by omega)]
    · simp [hswap_at x (i + 2) hi2]
  have hcard : (evenTwoIdentCode α n).card = (simpleOneIdentCode α n).card := by
    refine Finset.card_bij (fun x _ ↦ swap01 x) ?_ ?_ ?_
    · intro x hx
      rw [mem_evenTwoIdentCode_iff hn2] at hx
      rw [mem_simpleOneIdentCode_iff (by omega), hswap_at x 0 (by omega),
        hswap_at x (n - 1) (by omega)]
      have hgt0 : n - 1 ≠ 0 := by omega
      have hgt1 : n - 1 ≠ 1 := by omega
      simp only [↓reduceIte, hgt0, hgt1]
      exact hx
    · intro x₁ _ x₂ _ h
      exact (hswap_inv x₁).symm.trans ((congrArg swap01 h).trans (hswap_inv x₂))
    · intro y hy
      refine ⟨swap01 y, ?_, hswap_inv y⟩
      rw [mem_simpleOneIdentCode_iff (by omega)] at hy
      rw [mem_evenTwoIdentCode_iff hn2, hswap_at y 1 (by omega), hswap_at y (n - 1) (by omega)]
      have hgt0 : n - 1 ≠ 0 := by omega
      have hgt1 : n - 1 ≠ 1 := by omega
      simp only [Nat.one_ne_zero, ↓reduceIte, hgt0, hgt1]
      exact hy
  rw [hcard, card_simpleOneIdentCode hn2]

/-- Alternating word `(ab)^m a`: `x` alternates `a, b, a, b, ...` with `a ≠ b` (`n ≥ 2`). -/
def IsAltWordA {α : Type*} (n : ℕ) (x : DeBruijnVertex α n) : Prop :=
  ∃ hn : 2 ≤ n,
    x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[1]'(by rw [x.length_val]; omega) ∧
    ∀ i : ℕ, (hi : i < n) →
      x.val[i]'(by rw [x.length_val]; exact hi) =
        if Even i then x.val[0]'(by rw [x.length_val]; omega)
        else x.val[1]'(by rw [x.length_val]; omega)

/-- Adjusted word `(ab)^m b`: `x[0..n-2]` alternates `a, b, ...` (`a ≠ b`) and `x[n - 1] = b`
(`n ≥ 3`). -/
def IsAltWordB {α : Type*} (n : ℕ) (x : DeBruijnVertex α n) : Prop :=
  ∃ hn : 3 ≤ n,
    x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[1]'(by rw [x.length_val]; omega) ∧
    (∀ i : ℕ, (hi : i + 1 < n) →
      x.val[i]'(by rw [x.length_val]; omega) =
        if Even i then x.val[0]'(by rw [x.length_val]; omega)
        else x.val[1]'(by rw [x.length_val]; omega)) ∧
    x.val[n - 1]'(by rw [x.length_val]; omega) = x.val[1]'(by rw [x.length_val]; omega)

/-- Decidability of `IsAltWordA n` over alphabets with decidable equality. -/
scoped instance instDecidablePredIsAltWordA {α : Type*} [DecidableEq α] (n : ℕ) :
    DecidablePred (IsAltWordA (α := α) n) := fun x ↦
  if hn : 2 ≤ n then
    decidable_of_iff
      (x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[1]'(by rw [x.length_val]; omega) ∧
        ∀ i : Fin n, x.val[i.1]'(by rw [x.length_val]; exact i.2) =
          if Even i.1 then x.val[0]'(by rw [x.length_val]; omega)
          else x.val[1]'(by rw [x.length_val]; omega))
      ⟨fun h ↦ ⟨hn, h.1, fun i hi ↦ h.2 ⟨i, hi⟩⟩,
       fun ⟨_, hne, hall⟩ ↦ ⟨hne, fun i ↦ hall i.1 i.2⟩⟩
  else isFalse fun ⟨h, _⟩ ↦ hn h

/-- Decidability of `IsAltWordB n` over alphabets with decidable equality. -/
scoped instance instDecidablePredIsAltWordB {α : Type*} [DecidableEq α] (n : ℕ) :
    DecidablePred (IsAltWordB (α := α) n) := fun x ↦
  if hn : 3 ≤ n then
    decidable_of_iff
      (x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[1]'(by rw [x.length_val]; omega) ∧
        (∀ i : Fin (n - 1), x.val[i.1]'(by rw [x.length_val]; omega) =
          if Even i.1 then x.val[0]'(by rw [x.length_val]; omega)
          else x.val[1]'(by rw [x.length_val]; omega)) ∧
        x.val[n - 1]'(by rw [x.length_val]; omega) = x.val[1]'(by rw [x.length_val]; omega))
      ⟨fun h ↦ ⟨hn, h.1, fun i hi ↦ h.2.1 ⟨i, by omega⟩, h.2.2⟩,
       fun ⟨_, hne, hall, hend⟩ ↦ ⟨hne, fun i ↦ hall i.1 (by omega), hend⟩⟩
  else isFalse fun ⟨h, _⟩ ↦ hn h

/-- The adjusted `2`-identifying code `S'` from Theorem 3.7 for odd
`n ≥ 3`: `(evenTwoIdentCode α n ∪ {x | IsAltWordB n x}) \ {x | IsAltWordA n x}`. -/
def oddTwoIdentCode (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Finset (DeBruijnVertex α n) :=
  if 3 ≤ n ∧ Odd n then
    (evenTwoIdentCode α n ∪ Finset.univ.filter (IsAltWordB n)) \
      Finset.univ.filter (IsAltWordA n)
  else ∅

/-- Membership characterization for `oddTwoIdentCode α n` when `3 ≤ n` and `Odd n`. -/
@[simp]
theorem mem_oddTwoIdentCode_iff {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) {x : DeBruijnVertex α n} :
    x ∈ oddTwoIdentCode α n ↔
      (x ∈ evenTwoIdentCode α n ∨ IsAltWordB n x) ∧ ¬ IsAltWordA n x := by
  simp [oddTwoIdentCode, hn, hodd]

/-- **Counterexample 1 to the literal odd-`n` statement of Theorem 3.7**:
in `deBruijnDigraph (Fin 3) 5` (`d = 3, n = 5 > 3`), modifying `evenTwoIdentCode` only on binary
strings over `A_2 = {0, 1}` fails to separate `x = [0, 2, 0, 2, 0]` and `y = [0, 2, 0, 2, 2]`. -/
theorem not_isIdentifyingCode_oddTwoIdentCode_binary_fin_three_five :
    let S := evenTwoIdentCode (Fin 3) 5
    let A2 : Finset (Fin 3) := {0, 1}
    let addB := Finset.univ.filter fun x : DeBruijnVertex (Fin 3) 5 ↦
      ∃ a ∈ A2, ∃ b ∈ A2, a ≠ b ∧ x.val = [a, b, a, b, b]
    let remA := Finset.univ.filter fun x : DeBruijnVertex (Fin 3) 5 ↦
      ∃ a ∈ A2, ∃ b ∈ A2, a ≠ b ∧ x.val = [a, b, a, b, a]
    ¬ (deBruijnDigraph (Fin 3) 5).IsIdentifyingCode 2 (((S ∪ addB) \ remA : Finset _) : Set _) := by
  intro S A2 addB remA hcode
  let S' : Finset (DeBruijnVertex (Fin 3) 5) := (S ∪ addB) \ remA
  let x : DeBruijnVertex (Fin 3) 5 := DeBruijnVertex.mk [0, 2, 0, 2, 0] rfl
  let y : DeBruijnVertex (Fin 3) 5 := DeBruijnVertex.mk [0, 2, 0, 2, 2] rfl
  have hsdiff := deBruijn_inBall_sdiff_pair_eq_of_prefix_eq (x := x) (y := y) (by decide) 2
  have hy_not_S' : y ∉ S' := by
    intro hyS'
    rw [Finset.mem_sdiff] at hyS'
    rcases Finset.mem_union.mp hyS'.1 with hyS | hyB
    · rw [mem_evenTwoIdentCode_iff (by decide)] at hyS
      exact hyS rfl
    · simp only [addB, Finset.mem_filter, Finset.mem_univ, true_and, A2] at hyB
      rcases hyB with ⟨_, _, b, hb, _, hval⟩
      have h2 : (2 : Fin 3) = b := by simpa [y] using (List.cons.inj (List.cons.inj hval).2).1
      rw [← h2] at hb
      exact absurd hb (by decide)
  have hx_mem_y : x ∈ (deBruijnDigraph (Fin 3) 5).inBall 2 y := by
    rw [mem_inBall_deBruijn_iff (by decide : 2 ≤ 5)]
    exact ⟨2, le_rfl, rfl⟩
  have heq : (deBruijnDigraph (Fin 3) 5).identifyingSet 2 (S' : Set _) x =
      (deBruijnDigraph (Fin 3) 5).identifyingSet 2 (S' : Set _) y := by
    ext u
    simp only [Digraph.identifyingSet_def, Set.mem_inter_iff, Finset.mem_coe]
    constructor <;> rintro ⟨hd, huS⟩
    · by_cases hux : u = x
      · subst hux; exact ⟨hx_mem_y, huS⟩
      · have huy : u ≠ y := fun h ↦ hy_not_S' (h ▸ huS)
        have hmem : u ∈ (deBruijnDigraph (Fin 3) 5).inBall 2 x \ ({x, y} : Set _) :=
          ⟨hd, by simp [hux, huy]⟩
        rw [hsdiff] at hmem
        exact ⟨hmem.1, huS⟩
    · by_cases hux : u = x
      · subst hux; exact ⟨(deBruijnDigraph (Fin 3) 5).self_mem_inBall 2 x, huS⟩
      · have huy : u ≠ y := fun h ↦ hy_not_S' (h ▸ huS)
        have hmem : u ∈ (deBruijnDigraph (Fin 3) 5).inBall 2 y \ ({x, y} : Set _) :=
          ⟨hd, by simp [hux, huy]⟩
        rw [← hsdiff] at hmem
        exact ⟨hmem.1, huS⟩
  exact absurd (hcode.2 heq) (by decide)

/-! #### General Helper Lemmas for `evenTwoIdentCode` and `oddTwoIdentCode` -/

/-- One-step predecessor `c :: x.val.take (n - 1)` in `DeBruijnVertex α n` (`n ≥ 1`). -/
private def mkPred1 {α : Type*} {n : ℕ} (hn : 1 ≤ n) (c : α) (x : DeBruijnVertex α n) :
    DeBruijnVertex α n :=
  DeBruijnVertex.mk (c :: x.val.take (n - 1))
    (by rw [List.length_cons, List.length_take, x.length_val]; omega)

/-- Two-step predecessor `c₀ :: c₁ :: x.val.take (n - 2)` in `DeBruijnVertex α n` (`n ≥ 2`). -/
private def mkPred2 {α : Type*} {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : α) (x : DeBruijnVertex α n) :
    DeBruijnVertex α n :=
  DeBruijnVertex.mk (c₀ :: c₁ :: x.val.take (n - 2))
    (by rw [List.length_cons, List.length_cons, List.length_take, x.length_val]; omega)

/-- Exact characterization of `inBall 2 x` in `deBruijnDigraph α n` (`3 ≤ n`) via `0`-, `1`-, and
`2`-step predecessors. -/
private lemma mem_inBall_two_iff_mkPred {α : Type*} {n : ℕ} (hn : 3 ≤ n)
    {u x : DeBruijnVertex α n} :
    u ∈ (deBruijnDigraph α n).inBall 2 x ↔
      u = x ∨ (∃ c : α, u = mkPred1 (by omega) c x) ∨
        (∃ c₀ c₁ : α, u = mkPred2 (by omega) c₀ c₁ x) := by
  rw [mem_inBall_deBruijn_iff (by omega : 2 ≤ n)]
  constructor
  · rintro ⟨s, hs, hdrop⟩
    interval_cases s
    · left
      apply DeBruijnVertex.ext
      simpa [List.take_of_length_le (by rw [x.length_val])] using hdrop
    · right; left
      refine ⟨u.val[0]'(by rw [u.length_val]; omega), ?_⟩
      apply DeBruijnVertex.ext
      simp only [mkPred1, DeBruijnVertex.val_mk, ← hdrop]
      exact List.drop_eq_getElem_cons (l := u.val) (i := 0) (by rw [u.length_val]; omega)
    · right; right
      refine ⟨u.val[0]'(by rw [u.length_val]; omega), u.val[1]'(by rw [u.length_val]; omega), ?_⟩
      apply DeBruijnVertex.ext
      simp only [mkPred2, DeBruijnVertex.val_mk, ← hdrop]
      have h0 := List.drop_eq_getElem_cons (l := u.val) (i := 0) (by rw [u.length_val]; omega)
      have h1 := List.drop_eq_getElem_cons (l := u.val) (i := 1) (by rw [u.length_val]; omega)
      exact h0.trans (congrArg (u.val[0]'(by rw [u.length_val]; omega) :: ·) h1)
  · rintro (hu | ⟨a, rfl⟩ | ⟨c₀, c₁, rfl⟩)
    · subst hu; exact ⟨0, by omega, by simp [u.length_val]⟩
    · exact ⟨1, by omega, by simp [mkPred1]⟩
    · exact ⟨2, by omega, by simp [mkPred2]⟩

/-- **Counterexample 2 to the odd-`n` branch of Theorem 3.7 at `d = 2`**:
in `deBruijnDigraph (Fin 2) 5` (`d = 2, n = 5 > 3`), `oddTwoIdentCode (Fin 2) 5` fails to separate
`x = [0, 1, 0, 1, 0]` and `y = [1, 0, 1, 0, 1]` (both have `2`-identifying set
`{[0, 0, 1, 0, 1], [1, 1, 0, 1, 0]}`). -/
theorem not_isIdentifyingCode_oddTwoIdentCode_full_fin_two_five :
    ¬ (deBruijnDigraph (Fin 2) 5).IsIdentifyingCode 2
      (oddTwoIdentCode (Fin 2) 5 : Set (DeBruijnVertex (Fin 2) 5)) := by
  intro hcode
  let x : DeBruijnVertex (Fin 2) 5 := DeBruijnVertex.mk [0, 1, 0, 1, 0] rfl
  let y : DeBruijnVertex (Fin 2) 5 := DeBruijnVertex.mk [1, 0, 1, 0, 1] rfl
  let w0 : DeBruijnVertex (Fin 2) 5 := DeBruijnVertex.mk [0, 0, 1, 0, 1] rfl
  let w1 : DeBruijnVertex (Fin 2) 5 := DeBruijnVertex.mk [1, 1, 0, 1, 0] rfl
  have hodd5 : Odd 5 := ⟨2, rfl⟩
  have hw0_S : w0 ∈ oddTwoIdentCode (Fin 2) 5 := by
    rw [mem_oddTwoIdentCode_iff (by decide) hodd5, mem_evenTwoIdentCode_iff (by decide)]
    exact ⟨Or.inl (by decide), fun ⟨_, hne, _⟩ ↦ hne rfl⟩
  have hw1_S : w1 ∈ oddTwoIdentCode (Fin 2) 5 := by
    rw [mem_oddTwoIdentCode_iff (by decide) hodd5, mem_evenTwoIdentCode_iff (by decide)]
    exact ⟨Or.inl (by decide), fun ⟨_, hne, _⟩ ↦ hne rfl⟩
  have hx_not_S : x ∉ oddTwoIdentCode (Fin 2) 5 := by
    rw [mem_oddTwoIdentCode_iff (by decide) hodd5]
    intro ⟨_, hnotA⟩
    refine hnotA ⟨by decide, by decide, fun i hi ↦ ?_⟩
    interval_cases i <;> rfl
  have hy_not_S : y ∉ oddTwoIdentCode (Fin 2) 5 := by
    rw [mem_oddTwoIdentCode_iff (by decide) hodd5]
    intro ⟨_, hnotA⟩
    refine hnotA ⟨by decide, by decide, fun i hi ↦ ?_⟩
    interval_cases i <;> rfl
  have hnot_S_of_eq (u : DeBruijnVertex (Fin 2) 5)
      (h : u.val = [0, 0, 0, 1, 0] ∨ u.val = [1, 0, 0, 1, 0] ∨
           u.val = [0, 1, 1, 0, 1] ∨ u.val = [1, 1, 1, 0, 1]) :
      u ∉ oddTwoIdentCode (Fin 2) 5 := by
    rw [mem_oddTwoIdentCode_iff (by decide) hodd5, mem_evenTwoIdentCode_iff (by decide)]
    rintro ⟨h1 | ⟨_, hne, hall, hend⟩, _⟩
    · rcases h with h | h | h | h <;> simp [h] at h1
    · rcases h with h | h | h | h
      · exact hne (by simp [h])
      · have h2 := hall 2 (by decide)
        simp [h, show Even 2 by decide] at h2
      · have h2 := hall 2 (by decide)
        simp [h, show Even 2 by decide] at h2
      · exact hne (by simp [h])
  have hid_x (u : DeBruijnVertex (Fin 2) 5) :
      u ∈ (deBruijnDigraph (Fin 2) 5).identifyingSet 2 (oddTwoIdentCode (Fin 2) 5 : Set _) x ↔
        u = w0 ∨ u = w1 := by
    rw [Digraph.identifyingSet_def, Set.mem_inter_iff, mem_inBall_two_iff_mkPred (by decide),
      Finset.mem_coe]
    constructor
    · rintro ⟨rfl | ⟨c, rfl⟩ | ⟨c₀, c₁, rfl⟩, huS⟩
      · exact absurd huS hx_not_S
      · fin_cases c
        · exact Or.inl rfl
        · exact absurd huS hy_not_S
      · fin_cases c₀ <;> fin_cases c₁
        · exact absurd huS (hnot_S_of_eq _ (Or.inl rfl))
        · exact absurd huS hx_not_S
        · exact absurd huS (hnot_S_of_eq _ (Or.inr (Or.inl rfl)))
        · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl ⟨0, rfl⟩), hw0_S⟩
      · exact ⟨Or.inr (Or.inr ⟨1, 1, rfl⟩), hw1_S⟩
  have hid_y (u : DeBruijnVertex (Fin 2) 5) :
      u ∈ (deBruijnDigraph (Fin 2) 5).identifyingSet 2 (oddTwoIdentCode (Fin 2) 5 : Set _) y ↔
        u = w0 ∨ u = w1 := by
    rw [Digraph.identifyingSet_def, Set.mem_inter_iff, mem_inBall_two_iff_mkPred (by decide),
      Finset.mem_coe]
    constructor
    · rintro ⟨rfl | ⟨c, rfl⟩ | ⟨c₀, c₁, rfl⟩, huS⟩
      · exact absurd huS hy_not_S
      · fin_cases c
        · exact absurd huS hx_not_S
        · exact Or.inr rfl
      · fin_cases c₀ <;> fin_cases c₁
        · exact Or.inl rfl
        · exact absurd huS (hnot_S_of_eq _ (Or.inr (Or.inr (Or.inl rfl))))
        · exact absurd huS hy_not_S
        · exact absurd huS (hnot_S_of_eq _ (Or.inr (Or.inr (Or.inr rfl))))
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr ⟨0, 0, rfl⟩), hw0_S⟩
      · exact ⟨Or.inr (Or.inl ⟨1, rfl⟩), hw1_S⟩
  have heq : (deBruijnDigraph (Fin 2) 5).identifyingSet 2 (oddTwoIdentCode (Fin 2) 5 : Set _) x =
      (deBruijnDigraph (Fin 2) 5).identifyingSet 2 (oddTwoIdentCode (Fin 2) 5 : Set _) y := by
    ext u; rw [hid_x, hid_y]
  exact absurd (hcode.2 heq) (by decide)

/-- Membership of `1`-step and `2`-step predecessors in `evenTwoIdentCode α n` (`4 ≤ n`). -/
private lemma mkPred_mem_evenTwoIdentCode {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 4 ≤ n) (x : DeBruijnVertex α n) :
    (∀ a : α,
      mkPred1 (by omega) a x ∈ evenTwoIdentCode α n ↔
      x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[n - 2]'(by rw [x.length_val]; omega)) ∧
    (∀ c₀ c₁ : α,
      mkPred2 (by omega) c₀ c₁ x ∈ evenTwoIdentCode α n ↔
      c₁ ≠ x.val[n - 3]'(by rw [x.length_val]; omega)) := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨fun a ↦ ?_, fun c₀ c₁ ↦ ?_⟩
  · rw [mem_evenTwoIdentCode_iff hn2]
    have h1 : (a :: x.val.take (n - 1))[1]'(by
        rw [List.length_cons, List.length_take, x.length_val]; omega) =
        x.val[0]'(by rw [x.length_val]; omega) := by
      simp
    have hlast : (a :: x.val.take (n - 1))[n - 1]'(by
        rw [List.length_cons, List.length_take, x.length_val]; omega) =
        x.val[n - 2]'(by rw [x.length_val]; omega) := by
      have hidx : n - 1 = (n - 2) + 1 := by omega
      simp [hidx]
    simp only [mkPred1, DeBruijnVertex.val_mk, h1, hlast]
  · rw [mem_evenTwoIdentCode_iff hn2]
    have h1 : (c₀ :: c₁ :: x.val.take (n - 2))[1]'(by
        rw [List.length_cons, List.length_cons, List.length_take, x.length_val]; omega) = c₁ := rfl
    have hlast : (c₀ :: c₁ :: x.val.take (n - 2))[n - 1]'(by
        rw [List.length_cons, List.length_cons, List.length_take, x.length_val]; omega) =
        x.val[n - 3]'(by rw [x.length_val]; omega) := by
      have hidx : n - 1 = (n - 3) + 2 := by omega
      simp [hidx]
    simp only [mkPred2, DeBruijnVertex.val_mk, h1, hlast]

/-- If `z = mkPred1 _ a z'` with `z.take (n - 1) = z'.take (n - 1)`, then `z` is constant; if
`z = mkPred2 _ c₀ c₁ z'` with `z.take (n - 2) = z'.take (n - 2)`, then `z` is `2`-periodic. -/
private lemma self_eq_mkPred_const_or_two_per {α : Type*} {n : ℕ} (hn : 4 ≤ n)
    {z z' : DeBruijnVertex α n} :
    (∀ a : α, z.val.take (n - 1) = z'.val.take (n - 1) → z = mkPred1 (by omega) a z' →
      ∀ i : ℕ, (hi : i < n) → z.val[i]'(by rw [z.length_val]; exact hi) = a) ∧
    (∀ c₀ c₁ : α, z.val.take (n - 2) = z'.val.take (n - 2) → z = mkPred2 (by omega) c₀ c₁ z' →
      ∀ i : ℕ, (hi : i < n) → z.val[i]'(by rw [z.length_val]; exact hi) =
        if Even i then z.val[0]'(by rw [z.length_val]; omega)
        else z.val[1]'(by rw [z.length_val]; omega)) := by
  refine ⟨fun a htk1 hz1 i hi ↦ ?_, fun c₀ c₁ htk2 hz2 i hi ↦ ?_⟩
  · have hv := congrArg DeBruijnVertex.val hz1
    simp only [mkPred1, DeBruijnVertex.val_mk, ← htk1] at hv
    induction i with
    | zero =>
      have h0 := congrArg (fun l ↦ l[0]?) hv
      simpa [List.getElem?_eq_getElem (by rw [z.length_val]; omega : 0 < z.val.length)] using h0
    | succ i ih =>
      have hstep := congrArg (fun l ↦ l[i + 1]?) hv
      simp only [List.getElem?_eq_getElem (by rw [z.length_val]; exact hi),
        List.getElem?_eq_getElem (by simp [z.length_val]; omega :
          i + 1 < (a :: z.val.take (n - 1)).length),
        List.getElem_cons_succ, List.getElem_take, Option.some.injEq] at hstep
      exact hstep.trans (ih (by omega))
  · have hv := congrArg DeBruijnVertex.val hz2
    simp only [mkPred2, DeBruijnVertex.val_mk, ← htk2] at hv
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rcases i with _ | _ | i
      · simp
      · simp
      · have hstep := congrArg (fun l ↦ l[i + 2]?) hv
        simp only [List.getElem?_eq_getElem (by rw [z.length_val]; exact hi),
          List.getElem?_eq_getElem (by simp [z.length_val]; omega :
            i + 2 < (c₀ :: c₁ :: z.val.take (n - 2)).length),
          List.getElem_cons_succ, List.getElem_take, Option.some.injEq] at hstep
        have hev_iff : Even (i + 2) ↔ Even i :=
          ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
        rw [hstep, ih i (by omega) (by omega)]
        simp [hev_iff]

/-- If `mkPred1 _ c z = mkPred2 _ a₀ a₁ z'` and `z.take (n - 2) = z'.take (n - 2)` (`4 ≤ n`), then
`z[0] = z[n - 2]`. -/
private lemma eq_n_sub_two_of_mkPred1_eq_mkPred2 {α : Type*} {n : ℕ} (hn : 4 ≤ n)
    {z z' : DeBruijnVertex α n} {c a₀ a₁ : α}
    (htk2 : z.val.take (n - 2) = z'.val.take (n - 2))
    (hu : mkPred1 (by omega) c z = mkPred2 (by omega) a₀ a₁ z') :
    z.val[0]'(by rw [z.length_val]; omega) = z.val[n - 2]'(by rw [z.length_val]; omega) := by
  have hv := congrArg (fun w ↦ w.val.drop 2) hu
  simp only [mkPred1, mkPred2, DeBruijnVertex.val_mk, List.drop_succ_cons, List.drop_zero,
    ← htk2] at hv
  have hconst : ∀ i : ℕ, (hi : i < n - 1) →
      z.val[i]'(by rw [z.length_val]; omega) = z.val[0]'(by rw [z.length_val]; omega) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hstep := congrArg (fun l ↦ l[i]?) hv
      simp only [List.getElem?_eq_getElem (by simp [z.length_val]; omega :
          i < ((z.val.take (n - 1)).drop 1).length),
        List.getElem?_eq_getElem (by simp [z.length_val]; omega :
          i < (z.val.take (n - 2)).length),
        List.getElem_drop, List.getElem_take, Option.some.injEq, Nat.add_comm 1 i] at hstep
      exact hstep.trans (ih (by omega))
  exact (hconst (n - 2) (by omega)).symm

/-- **Theorem 3.7 (`\label{thm:2ident}`, even `n ≥ 4`)**: for `4 ≤ n` even and
`2 ≤ Fintype.card α`, `evenTwoIdentCode α n` is a `2`-identifying code of `deBruijnDigraph α n`. -/
theorem isIdentifyingCode_evenTwoIdentCode {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 4 ≤ n) (hev : Even n) (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α n).IsIdentifyingCode 2
      (evenTwoIdentCode α n : Set (DeBruijnVertex α n)) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  let S := evenTwoIdentCode α n
  have hpred1 (x : DeBruijnVertex α n) := (mkPred_mem_evenTwoIdentCode (α := α) hn x).1
  have hpred2 (x : DeBruijnVertex α n) := (mkPred_mem_evenTwoIdentCode (α := α) hn x).2
  have hex_ne (a : α) : ∃ c : α, c ≠ a := by
    have hc : 0 < (Finset.univ.erase a).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    obtain ⟨c, hcm⟩ := Finset.card_pos.mp hc
    exact ⟨c, (Finset.mem_erase.mp hcm).1⟩
  refine ⟨fun x ↦ ?_, fun x y heq ↦ ?_⟩
  · obtain ⟨c₁, hc₁_ne⟩ := hex_ne (x.val[n - 3]'(by rw [x.length_val]; omega))
    refine ⟨mkPred2 hn2 c₁ c₁ x, ?_, Finset.mem_coe.mpr ((hpred2 x c₁ c₁).mpr hc₁_ne)⟩
    rw [mem_inBall_two_iff_mkPred hn3]; exact Or.inr (Or.inr ⟨c₁, c₁, rfl⟩)
  · by_contra hxy
    have hiff (u : DeBruijnVertex α n) (huS : u ∈ S) :
        u ∈ (deBruijnDigraph α n).inBall 2 x ↔ u ∈ (deBruijnDigraph α n).inBall 2 y := by
      have h := Set.ext_iff.mp heq u
      simp only [Digraph.identifyingSet_def, Set.mem_inter_iff, Finset.mem_coe] at h
      exact ⟨fun hx ↦ (h.mp ⟨hx, huS⟩).1, fun hy ↦ (h.mpr ⟨hy, huS⟩).1⟩
    have htake2 : x.val.take (n - 2) = y.val.take (n - 2) := by
      by_contra hne2
      obtain ⟨c₁, hc₁_ne⟩ := hex_ne (x.val[n - 3]'(by rw [x.length_val]; omega))
      obtain ⟨c₀, hc₀_ne⟩ := hex_ne (y.val[0]'(by rw [y.length_val]; omega))
      by_cases hcross_x : c₁ :: x.val.take (n - 2) = y.val.take (n - 1)
      · obtain ⟨d₁, hd₁_ne⟩ := hex_ne (y.val[n - 3]'(by rw [y.length_val]; omega))
        obtain ⟨d₀, hd₀_ne⟩ := hex_ne (x.val[0]'(by rw [x.length_val]; omega))
        have hv_in_x := (hiff _ ((hpred2 y d₀ d₁).mpr hd₁_ne)).mpr
          (by rw [mem_inBall_two_iff_mkPred hn3]; exact Or.inr (Or.inr ⟨d₀, d₁, rfl⟩))
        rw [mem_inBall_two_iff_mkPred hn3] at hv_in_x
        rcases hv_in_x with hv_eq_x | ⟨a, hv_eq_1⟩ | ⟨a₀, a₁, hv_eq_2⟩
        · exact hd₀_ne (congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; omega)) hv_eq_x)
        · have hcross_y : d₁ :: y.val.take (n - 2) = x.val.take (n - 1) := by
            simpa [mkPred2, mkPred1] using congrArg (fun z ↦ z.val.drop 1) hv_eq_1
          have hper : ∀ i : ℕ, (hi : i < n - 1) →
              (x.val[i]'(by rw [x.length_val]; omega) = if Even i then d₁ else c₁) ∧
              (y.val[i]'(by rw [y.length_val]; omega) = if Even i then c₁ else d₁) := by
            intro i hi
            induction i with
            | zero =>
              have hx0 := congrArg (fun l ↦ l[0]?) hcross_y
              have hy0 := congrArg (fun l ↦ l[0]?) hcross_x
              simp only [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
                  0 < (x.val.take (n - 1)).length),
                List.getElem?_eq_getElem (by simp [y.length_val]; omega :
                  0 < (y.val.take (n - 1)).length),
                List.getElem?_cons_zero, List.getElem_take, Option.some.injEq] at hx0 hy0
              simp [hx0.symm, hy0.symm]
            | succ i ih =>
              obtain ⟨ihx, ihy⟩ := ih (by omega)
              have hxi := congrArg (fun l ↦ l[i + 1]?) hcross_y
              have hyi := congrArg (fun l ↦ l[i + 1]?) hcross_x
              simp only [List.getElem?_eq_getElem (by simp [y.length_val]; omega :
                  i + 1 < (d₁ :: y.val.take (n - 2)).length),
                List.getElem?_eq_getElem (by simp [x.length_val]; omega :
                  i + 1 < (x.val.take (n - 1)).length),
                List.getElem?_eq_getElem (by simp [x.length_val]; omega :
                  i + 1 < (c₁ :: x.val.take (n - 2)).length),
                List.getElem?_eq_getElem (by simp [y.length_val]; omega :
                  i + 1 < (y.val.take (n - 1)).length),
                List.getElem_cons_succ, List.getElem_take, Option.some.injEq] at hxi hyi
              rw [← hxi, ← hyi, ihx, ihy]
              rcases Nat.even_or_odd i with hev_i | hod_i
              · have hod_s : ¬ Even (i + 1) := by rcases hev_i with ⟨m, hm⟩; rintro ⟨q, hq⟩; omega
                simp [hev_i, hod_s]
              · have hev_s : Even (i + 1) := by rcases hod_i with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
                have hnev_i : ¬ Even i := by rcases hod_i with ⟨m, hm⟩; rintro ⟨q, hq⟩; omega
                simp [hev_s, hnev_i]
          have hod_n3 : ¬ Even (n - 3) := by rcases hev with ⟨m, hm⟩; rintro ⟨q, hq⟩; omega
          have hxn3 := (hper (n - 3) (by omega)).1
          simp only [hod_n3, ↓reduceIte] at hxn3
          exact hc₁_ne hxn3.symm
        · exact hne2 (by simpa [mkPred2] using (congrArg (fun z ↦ z.val.drop 2) hv_eq_2).symm)
      · have hu_in_y := (hiff _ ((hpred2 x c₀ c₁).mpr hc₁_ne)).mp
          (by rw [mem_inBall_two_iff_mkPred hn3]; exact Or.inr (Or.inr ⟨c₀, c₁, rfl⟩))
        rw [mem_inBall_two_iff_mkPred hn3] at hu_in_y
        rcases hu_in_y with hu_eq_y | ⟨a, hu_eq_1⟩ | ⟨a₀, a₁, hu_eq_2⟩
        · exact hc₀_ne (congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; omega)) hu_eq_y)
        · exact hcross_x (by simpa [mkPred2, mkPred1] using congrArg (fun z ↦ z.val.drop 1) hu_eq_1)
        · exact hne2 (by simpa [mkPred2] using congrArg (fun z ↦ z.val.drop 2) hu_eq_2)
    have htake1 : x.val.take (n - 1) = y.val.take (n - 1) := by
      by_contra hne1
      have hxn2_ne : x.val[n - 2]'(by rw [x.length_val]; omega) ≠
          y.val[n - 2]'(by rw [y.length_val]; omega) := by
        intro heq_n2
        apply hne1
        refine List.ext_getElem (by simp [x.length_val, y.length_val]) fun i hi1 _ ↦ ?_
        rw [List.length_take, x.length_val] at hi1
        simp only [List.getElem_take]
        by_cases hi_lt : i < n - 2
        · have h := congrArg (fun l ↦ l[i]?) htake2
          simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
              i < (x.val.take (n - 2)).length),
            List.getElem?_eq_getElem (by simp [y.length_val]; omega :
              i < (y.val.take (n - 2)).length)] using h
        · have hi_eq : i = n - 2 := by omega
          subst hi_eq; exact heq_n2
      have hx0_eq_y0 : x.val[0]'(by rw [x.length_val]; omega) =
          y.val[0]'(by rw [y.length_val]; omega) := by
        have h := congrArg (fun l ↦ l[0]?) htake2
        simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
            0 < (x.val.take (n - 2)).length),
          List.getElem?_eq_getElem (by simp [y.length_val]; omega :
            0 < (y.val.take (n - 2)).length)] using h
      have hsep1 : ∀ (z z' : DeBruijnVertex α n),
          z.val.take (n - 2) = z'.val.take (n - 2) →
          z.val[n - 2]'(by rw [z.length_val]; omega) ≠
            z'.val[n - 2]'(by rw [z'.length_val]; omega) →
          z.val[0]'(by rw [z.length_val]; omega) ≠
            z.val[n - 2]'(by rw [z.length_val]; omega) →
          (∀ u ∈ S, u ∈ (deBruijnDigraph α n).inBall 2 z ↔
            u ∈ (deBruijnDigraph α n).inBall 2 z') → False := by
        intro z z' htk2 hzn2_ne hz0_ne hball_iff
        obtain ⟨c, hc_ne⟩ := hex_ne (z'.val[0]'(by rw [z'.length_val]; omega))
        have hu_z' := (hball_iff _ ((hpred1 z c).mpr hz0_ne)).mp
          (by rw [mem_inBall_two_iff_mkPred hn3]; exact Or.inr (Or.inl ⟨c, rfl⟩))
        rw [mem_inBall_two_iff_mkPred hn3] at hu_z'
        rcases hu_z' with hu_eq | ⟨a, hu_1⟩ | ⟨a₀, a₁, hu_2⟩
        · exact hc_ne (congrArg (fun w ↦ w.val[0]'(by rw [w.length_val]; omega)) hu_eq)
        · have hv := congrArg (fun w ↦ w.val[n - 1]'(by rw [w.length_val]; omega)) hu_1
          have hidx : n - 1 = (n - 2) + 1 := by omega
          simp only [mkPred1, DeBruijnVertex.val_mk, hidx, List.getElem_cons_succ,
            List.getElem_take] at hv
          exact hzn2_ne hv
        · exact hz0_ne (eq_n_sub_two_of_mkPred1_eq_mkPred2 hn htk2 hu_2)
      by_cases hx0_ne : x.val[0]'(by rw [x.length_val]; omega) ≠
          x.val[n - 2]'(by rw [x.length_val]; omega)
      · exact hsep1 x y htake2 hxn2_ne hx0_ne hiff
      · rw [not_ne_iff] at hx0_ne
        exact hsep1 y x htake2.symm hxn2_ne.symm (by rw [← hx0_eq_y0, hx0_ne]; exact hxn2_ne)
          fun u hu ↦ (hiff u hu).symm
    have hxn1_ne : x.val[n - 1]'(by rw [x.length_val]; omega) ≠
        y.val[n - 1]'(by rw [y.length_val]; omega) := by
      intro heq_last
      apply hxy; ext1
      refine List.ext_getElem (by rw [x.length_val, y.length_val]) fun i hi _ ↦ ?_
      rw [x.length_val] at hi
      by_cases hi_lt : i < n - 1
      · have h := congrArg (fun l ↦ l[i]?) htake1
        simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
            i < (x.val.take (n - 1)).length),
          List.getElem?_eq_getElem (by simp [y.length_val]; omega :
            i < (y.val.take (n - 1)).length)] using h
      · have hi_eq : i = n - 1 := by omega
        subst hi_eq; exact heq_last
    have hx1_eq_y1 : x.val[1]'(by rw [x.length_val]; omega) =
        y.val[1]'(by rw [y.length_val]; omega) := by
      have h := congrArg (fun l ↦ l[1]?) htake1
      simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
          1 < (x.val.take (n - 1)).length),
        List.getElem?_eq_getElem (by simp [y.length_val]; omega :
          1 < (y.val.take (n - 1)).length)] using h
    have hnot_in_other : ∀ (z z' : DeBruijnVertex α n),
        z ≠ z' → z.val.take (n - 1) = z'.val.take (n - 1) → z ∈ S →
        z ∉ (deBruijnDigraph α n).inBall 2 z' := by
      intro z z' hzz' htk1 hzS hmem
      rw [mem_evenTwoIdentCode_iff hn2] at hzS
      rw [mem_inBall_two_iff_mkPred hn3] at hmem
      rcases hmem with rfl | ⟨a, hz1⟩ | ⟨c₀, c₁, hz2⟩
      · exact hzz' rfl
      · have hconst := (self_eq_mkPred_const_or_two_per hn).1 a htk1 hz1
        exact hzS ((hconst 1 (by omega)).trans (hconst (n - 1) (by omega)).symm)
      · have htk2 : z.val.take (n - 2) = z'.val.take (n - 2) := by
          simpa [List.take_take, show min (n - 2) (n - 1) = n - 2 by omega] using
            congrArg (List.take (n - 2)) htk1
        have hper := (self_eq_mkPred_const_or_two_per hn).2 c₀ c₁ htk2 hz2
        have hod_last : ¬ Even (n - 1) := by rcases hev with ⟨m, hm⟩; rintro ⟨q, hq⟩; omega
        have hz_last := hper (n - 1) (by omega)
        simp only [hod_last, ↓reduceIte] at hz_last
        exact hzS hz_last.symm
    by_cases hxS : x ∈ S
    · exact hnot_in_other x y hxy htake1 hxS
        ((hiff x hxS).mp ((deBruijnDigraph α n).self_mem_inBall 2 x))
    · rw [mem_evenTwoIdentCode_iff hn2, not_ne_iff] at hxS
      have hyS : y ∈ S := by rw [mem_evenTwoIdentCode_iff hn2, ← hx1_eq_y1, hxS]; exact hxn1_ne
      exact hnot_in_other y x (Ne.symm hxy) htake1.symm hyS
        ((hiff y hyS).mpr ((deBruijnDigraph α n).self_mem_inBall 2 y))

/-- Optimality of `evenTwoIdentCode` for even `n ≥ 4`:
`(deBruijnDigraph α n).identCodeNum 2 = d^{n-1}(d - 1)`. -/
theorem identCodeNum_two_eq_of_even {α : Type*} [Fintype α] {n : ℕ} (hn : 4 ≤ n) (hev : Even n)
    (hd : 2 ≤ Fintype.card α) :
    (deBruijnDigraph α n).identCodeNum 2 = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  classical
  have hcode := isIdentifyingCode_evenTwoIdentCode (α := α) hn hev hd
  have hle := (Digraph.identCodeNum_le_of_isIdentifyingCode hcode).trans_eq
    (card_evenTwoIdentCode (α := α) (by omega))
  have hge := deBruijn_le_identCodeNum (α := α) (n := n) (t := 2) (by omega) ⟨_, hcode⟩
  exact le_antisymm hle hge

/-! #### Odd `n ≥ 5`, `d ≥ 3`: Cardinality and `2`-Identifying Property of `oddTwoIdentCode` -/

/-- For odd `n ≥ 3`, `oddTwoIdentCode α n` has exact cardinality `d^{n-1}(d - 1)`. -/
theorem card_oddTwoIdentCode {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) :
    (oddTwoIdentCode α n).card = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  have hn2 : 2 ≤ n := by omega
  let S := evenTwoIdentCode α n
  let A := Finset.univ.filter (IsAltWordA (α := α) n)
  let B := Finset.univ.filter (IsAltWordB (α := α) n)
  have hodd_def : oddTwoIdentCode α n = (S ∪ B) \ A := by
    simp [oddTwoIdentCode, hn, hodd, S, A, B]
  have hA_sub : A ⊆ S := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, h01, hper⟩ := hx.2
    rw [mem_evenTwoIdentCode_iff hn2]
    have hev_last : Even (n - 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hlast := hper (n - 1) (by omega)
    simp only [hev_last, ↓reduceIte] at hlast
    rw [hlast]; exact h01.symm
  have hB_disj_S : Disjoint S B := by
    refine Finset.disjoint_left.mpr fun x hxS hxB ↦ ?_
    rw [mem_evenTwoIdentCode_iff hn2] at hxS
    rw [Finset.mem_filter] at hxB
    rcases hxB.2 with ⟨_, _, _, hend⟩
    exact hxS hend.symm
  let toB (x : DeBruijnVertex α n) : DeBruijnVertex α n :=
    DeBruijnVertex.mk (x.val.take (n - 1) ++ [x.val[1]'(by rw [x.length_val]; omega)])
      (by simp [x.length_val]; omega)
  let toA (y : DeBruijnVertex α n) : DeBruijnVertex α n :=
    DeBruijnVertex.mk (y.val.take (n - 1) ++ [y.val[0]'(by rw [y.length_val]; omega)])
      (by simp [y.length_val]; omega)
  have htoB_lt (x : DeBruijnVertex α n) (i : ℕ) (hi : i < n - 1) :
      (toB x).val[i]'(by rw [(toB x).length_val]; omega) =
        x.val[i]'(by rw [x.length_val]; omega) := by
    simp only [toB, DeBruijnVertex.val_mk]
    rw [List.getElem_append_left (by simp [x.length_val]; omega)]
    simp
  have htoA_lt (y : DeBruijnVertex α n) (i : ℕ) (hi : i < n - 1) :
      (toA y).val[i]'(by rw [(toA y).length_val]; omega) =
        y.val[i]'(by rw [y.length_val]; omega) := by
    simp only [toA, DeBruijnVertex.val_mk]
    rw [List.getElem_append_left (by simp [y.length_val]; omega)]
    simp
  have hAB_card : A.card = B.card := by
    refine Finset.card_bij (fun x _ ↦ toB x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨_, h01, hper⟩ := hx.2
      refine ⟨Finset.mem_univ _, hn, ?_⟩
      refine ⟨by rw [htoB_lt x 0 (by omega), htoB_lt x 1 (by omega)]; exact h01, ?_, ?_⟩
      · intro i hi
        rw [htoB_lt x i (by omega), htoB_lt x 0 (by omega), htoB_lt x 1 (by omega)]
        exact hper i (by omega)
      · rw [htoB_lt x 1 (by omega)]
        simp only [toB, DeBruijnVertex.val_mk]
        rw [List.getElem_append_right (by simp [x.length_val])]
        simp [x.length_val]
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      have hv := congrArg (fun z ↦ z.val.take (n - 1)) heq
      simp only [toB, DeBruijnVertex.val_mk,
        List.take_left' (by simp [x₁.length_val] : (x₁.val.take (n - 1)).length = n - 1),
        List.take_left' (by simp [x₂.length_val] : (x₂.val.take (n - 1)).length = n - 1)] at hv
      have h0 : x₁.val[0]'(by rw [x₁.length_val]; omega) =
          x₂.val[0]'(by rw [x₂.length_val]; omega) := by
        have h := congrArg (fun l ↦ l[0]?) hv
        simpa [List.getElem?_eq_getElem (by simp [x₁.length_val]; omega :
            0 < (x₁.val.take (n - 1)).length),
          List.getElem?_eq_getElem (by simp [x₂.length_val]; omega :
            0 < (x₂.val.take (n - 1)).length)] using h
      ext1
      refine List.ext_getElem (by rw [x₁.length_val, x₂.length_val]) fun i hi _ ↦ ?_
      rw [x₁.length_val] at hi
      by_cases hi_lt : i < n - 1
      · have h := congrArg (fun l ↦ l[i]?) hv
        simpa [List.getElem?_eq_getElem (by simp [x₁.length_val]; omega :
            i < (x₁.val.take (n - 1)).length),
          List.getElem?_eq_getElem (by simp [x₂.length_val]; omega :
            i < (x₂.val.take (n - 1)).length)] using h
      · have hi_eq : i = n - 1 := by omega
        subst hi_eq
        have hev_last : Even (n - 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
        obtain ⟨_, _, hper1⟩ := hx₁.2
        obtain ⟨_, _, hper2⟩ := hx₂.2
        have hlast1 := hper1 (n - 1) (by omega)
        have hlast2 := hper2 (n - 1) (by omega)
        simp only [hev_last, ↓reduceIte] at hlast1 hlast2
        exact hlast1.trans (h0.trans hlast2.symm)
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨_, h01, hper, hend⟩ := hy.2
      refine ⟨toA y, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hn2, ?_⟩
        refine ⟨by rw [htoA_lt y 0 (by omega), htoA_lt y 1 (by omega)]; exact h01, fun i hi ↦ ?_⟩
        rw [htoA_lt y 0 (by omega), htoA_lt y 1 (by omega)]
        by_cases hi_lt : i < n - 1
        · rw [htoA_lt y i hi_lt]; exact hper i (by omega)
        · have hi_eq : i = n - 1 := by omega
          subst hi_eq
          have hev_last : Even (n - 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
          simp only [hev_last, ↓reduceIte, toA, DeBruijnVertex.val_mk]
          rw [List.getElem_append_right (by simp [y.length_val])]
          simp [y.length_val]
      · ext1
        refine List.ext_getElem (by simp [(toB (toA y)).length_val, y.length_val])
          fun i _ hi2 ↦ ?_
        rw [y.length_val] at hi2
        by_cases hi_lt : i < n - 1
        · rw [htoB_lt (toA y) i hi_lt, htoA_lt y i hi_lt]
        · have hi_eq : i = n - 1 := by omega
          subst hi_eq
          have h1 := htoA_lt y 1 (by omega)
          have hsub : ((toA y).val.take (n - 1)).length = n - 1 := by simp [(toA y).length_val]
          simp only [toB, DeBruijnVertex.val_mk]
          rw [List.getElem_append_right (by omega)]
          simp only [hsub, Nat.sub_self, List.getElem_cons_zero, h1, hend]
  rw [hodd_def]
  have hsub_union : A ⊆ S ∪ B := hA_sub.trans Finset.subset_union_left
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub_union
  rw [Finset.card_union_of_disjoint hB_disj_S, ← hAB_card] at hcard_sdiff
  have hS_eq : ((S ∪ B) \ A).card = S.card := by omega
  rw [hS_eq, card_evenTwoIdentCode hn]

/-- **Theorem 3.7 (`\label{thm:2ident}`, odd `n ≥ 5`, repaired for `3 ≤ Fintype.card α`)**:
for odd `n ≥ 5` and `3 ≤ Fintype.card α`, `oddTwoIdentCode α n` is a `2`-identifying code of
`deBruijnDigraph α n`. -/
theorem isIdentifyingCode_oddTwoIdentCode {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (hd : 3 ≤ Fintype.card α) :
    (deBruijnDigraph α n).IsIdentifyingCode 2
      (oddTwoIdentCode α n : Set (DeBruijnVertex α n)) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  let S' := oddTwoIdentCode α n
  have hpred1 (x : DeBruijnVertex α n) := (mkPred_mem_evenTwoIdentCode (α := α) hn4 x).1
  have hpred2 (x : DeBruijnVertex α n) := (mkPred_mem_evenTwoIdentCode (α := α) hn4 x).2
  have hmkPred2_mem_S' (x : DeBruijnVertex α n) (c₀ c₁ : α)
      (hc₁ : c₁ ≠ x.val[n - 3]'(by rw [x.length_val]; omega))
      (hc₀ : c₀ ≠ x.val[0]'(by rw [x.length_val]; omega)) :
      mkPred2 hn2 c₀ c₁ x ∈ S' := by
    rw [mem_oddTwoIdentCode_iff hn3 hodd]
    refine ⟨Or.inl ((hpred2 x c₀ c₁).mpr hc₁), fun ⟨_, _, hper⟩ ↦ ?_⟩
    have h2 := hper 2 (by omega)
    have hev2 : Even 2 := ⟨1, rfl⟩
    simp only [hev2, ↓reduceIte, mkPred2, DeBruijnVertex.val_mk, List.getElem_cons_succ,
      List.getElem_cons_zero, List.getElem_take] at h2
    exact hc₀ h2.symm
  have hmkPred1_mem_S' (x : DeBruijnVertex α n) (c : α)
      (hx0 : x.val[0]'(by rw [x.length_val]; omega) ≠ x.val[n - 2]'(by rw [x.length_val]; omega))
      (hc : c ≠ x.val[1]'(by rw [x.length_val]; omega)) :
      mkPred1 hn1 c x ∈ S' := by
    rw [mem_oddTwoIdentCode_iff hn3 hodd]
    refine ⟨Or.inl ((hpred1 x c).mpr hx0), fun ⟨_, _, hper⟩ ↦ ?_⟩
    have h2 := hper 2 (by omega)
    have hev2 : Even 2 := ⟨1, rfl⟩
    simp only [hev2, ↓reduceIte, mkPred1, DeBruijnVertex.val_mk, List.getElem_cons_succ,
      List.getElem_cons_zero, List.getElem_take] at h2
    exact hc h2.symm
  have hex_ne2 (a b : α) : ∃ c : α, c ≠ a ∧ c ≠ b := by
    have hc : 0 < ((Finset.univ.erase a).erase b).card := by
      have h1 : (Finset.univ.erase a).card = Fintype.card α - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      by_cases hb : b ∈ Finset.univ.erase a
      · rw [Finset.card_erase_of_mem hb, h1]; omega
      · rw [Finset.erase_eq_of_notMem hb, h1]; omega
    obtain ⟨c, hcm⟩ := Finset.card_pos.mp hc
    exact ⟨c, (Finset.mem_erase.mp (Finset.mem_erase.mp hcm).2).1, (Finset.mem_erase.mp hcm).1⟩
  refine ⟨fun x ↦ ?_, fun x y heq ↦ ?_⟩
  · obtain ⟨c₁, hc₁, _⟩ := hex_ne2 (x.val[n - 3]'(by rw [x.length_val]; omega))
      (x.val[0]'(by rw [x.length_val]; omega))
    obtain ⟨c₀, hc₀, _⟩ := hex_ne2 (x.val[0]'(by rw [x.length_val]; omega)) c₁
    refine ⟨mkPred2 hn2 c₀ c₁ x, ?_, Finset.mem_coe.mpr (hmkPred2_mem_S' x c₀ c₁ hc₁ hc₀)⟩
    rw [mem_inBall_two_iff_mkPred hn3]; exact Or.inr (Or.inr ⟨c₀, c₁, rfl⟩)
  · by_contra hxy
    have hiff (u : DeBruijnVertex α n) (huS : u ∈ S') :
        u ∈ (deBruijnDigraph α n).inBall 2 x ↔ u ∈ (deBruijnDigraph α n).inBall 2 y := by
      have h := Set.ext_iff.mp heq u
      simp only [Digraph.identifyingSet_def, Set.mem_inter_iff, Finset.mem_coe] at h
      exact ⟨fun hx ↦ (h.mp ⟨hx, huS⟩).1, fun hy ↦ (h.mpr ⟨hy, huS⟩).1⟩
    have htake2 : x.val.take (n - 2) = y.val.take (n - 2) := by
      obtain ⟨c₁, hc₁_xn3, hc₁_y0⟩ := hex_ne2
        (x.val[n - 3]'(by rw [x.length_val]; omega)) (y.val[0]'(by rw [y.length_val]; omega))
      obtain ⟨c₀, hc₀_x0, hc₀_y0⟩ := hex_ne2
        (x.val[0]'(by rw [x.length_val]; omega)) (y.val[0]'(by rw [y.length_val]; omega))
      have hu_S' : mkPred2 hn2 c₀ c₁ x ∈ S' := hmkPred2_mem_S' x c₀ c₁ hc₁_xn3 hc₀_x0
      have hu_in_y : mkPred2 hn2 c₀ c₁ x ∈ (deBruijnDigraph α n).inBall 2 y :=
        (hiff _ hu_S').mp
          (by rw [mem_inBall_two_iff_mkPred hn3]; exact Or.inr (Or.inr ⟨c₀, c₁, rfl⟩))
      rw [mem_inBall_two_iff_mkPred hn3] at hu_in_y
      rcases hu_in_y with hu_eq | ⟨a, hu_1⟩ | ⟨a₀, a₁, hu_2⟩
      · exact absurd (congrArg (fun z ↦ z.val[0]'(by rw [z.length_val]; omega)) hu_eq) hc₀_y0
      · have h1 := congrArg (fun z ↦ z.val[1]'(by rw [z.length_val]; omega)) hu_1
        simp only [mkPred2, mkPred1, DeBruijnVertex.val_mk, List.getElem_cons_succ,
          List.getElem_cons_zero, List.getElem_take] at h1
        exact absurd h1 hc₁_y0
      · have hv := congrArg (fun z ↦ z.val.drop 2) hu_2
        simpa [mkPred2] using hv
    have htake1 : x.val.take (n - 1) = y.val.take (n - 1) := by
      by_contra hne1
      have hxn2_ne : x.val[n - 2]'(by rw [x.length_val]; omega) ≠
          y.val[n - 2]'(by rw [y.length_val]; omega) := by
        intro heq_n2
        apply hne1
        refine List.ext_getElem (by simp [x.length_val, y.length_val]) fun i hi1 _ ↦ ?_
        rw [List.length_take, x.length_val] at hi1
        simp only [List.getElem_take]
        by_cases hi_lt : i < n - 2
        · have h := congrArg (fun l ↦ l[i]?) htake2
          simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
              i < (x.val.take (n - 2)).length),
            List.getElem?_eq_getElem (by simp [y.length_val]; omega :
              i < (y.val.take (n - 2)).length)] using h
        · have hi_eq : i = n - 2 := by omega
          subst hi_eq; exact heq_n2
      have hx0_eq_y0 : x.val[0]'(by rw [x.length_val]; omega) =
          y.val[0]'(by rw [y.length_val]; omega) := by
        have h := congrArg (fun l ↦ l[0]?) htake2
        simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
            0 < (x.val.take (n - 2)).length),
          List.getElem?_eq_getElem (by simp [y.length_val]; omega :
            0 < (y.val.take (n - 2)).length)] using h
      have hsep1 : ∀ (z z' : DeBruijnVertex α n),
          z.val.take (n - 2) = z'.val.take (n - 2) →
          z.val[n - 2]'(by rw [z.length_val]; omega) ≠
            z'.val[n - 2]'(by rw [z'.length_val]; omega) →
          z.val[0]'(by rw [z.length_val]; omega) ≠
            z.val[n - 2]'(by rw [z.length_val]; omega) →
          (∀ u ∈ S', u ∈ (deBruijnDigraph α n).inBall 2 z ↔
            u ∈ (deBruijnDigraph α n).inBall 2 z') → False := by
        intro z z' htk2 hzn2_ne hz0_ne hball_iff
        obtain ⟨c, hc_z1, hc_z0⟩ := hex_ne2
          (z.val[1]'(by rw [z.length_val]; omega)) (z'.val[0]'(by rw [z'.length_val]; omega))
        have hu_z' : mkPred1 hn1 c z ∈ (deBruijnDigraph α n).inBall 2 z' :=
          (hball_iff _ (hmkPred1_mem_S' z c hz0_ne hc_z1)).mp
            (by rw [mem_inBall_two_iff_mkPred hn3]; exact Or.inr (Or.inl ⟨c, rfl⟩))
        rw [mem_inBall_two_iff_mkPred hn3] at hu_z'
        rcases hu_z' with hu_eq | ⟨a, hu_1⟩ | ⟨a₀, a₁, hu_2⟩
        · exact hc_z0 (congrArg (fun w ↦ w.val[0]'(by rw [w.length_val]; omega)) hu_eq)
        · have hv := congrArg (fun w ↦ w.val[n - 1]'(by rw [w.length_val]; omega)) hu_1
          have hidx : n - 1 = (n - 2) + 1 := by omega
          simp only [mkPred1, DeBruijnVertex.val_mk, hidx, List.getElem_cons_succ,
            List.getElem_take] at hv
          exact hzn2_ne hv
        · exact hz0_ne (eq_n_sub_two_of_mkPred1_eq_mkPred2 hn4 htk2 hu_2)
      by_cases hx0_ne : x.val[0]'(by rw [x.length_val]; omega) ≠
          x.val[n - 2]'(by rw [x.length_val]; omega)
      · exact hsep1 x y htake2 hxn2_ne hx0_ne hiff
      · rw [not_ne_iff] at hx0_ne
        exact hsep1 y x htake2.symm hxn2_ne.symm (by rw [← hx0_eq_y0, hx0_ne]; exact hxn2_ne)
          fun u hu ↦ (hiff u hu).symm
    have hxn1_ne : x.val[n - 1]'(by rw [x.length_val]; omega) ≠
        y.val[n - 1]'(by rw [y.length_val]; omega) := by
      intro heq_last
      apply hxy; ext1
      refine List.ext_getElem (by rw [x.length_val, y.length_val]) fun i hi _ ↦ ?_
      rw [x.length_val] at hi
      by_cases hi_lt : i < n - 1
      · have h := congrArg (fun l ↦ l[i]?) htake1
        simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
            i < (x.val.take (n - 1)).length),
          List.getElem?_eq_getElem (by simp [y.length_val]; omega :
            i < (y.val.take (n - 1)).length)] using h
      · have hi_eq : i = n - 1 := by omega
        subst hi_eq; exact heq_last
    have hnot_in_other : ∀ (z z' : DeBruijnVertex α n),
        z ≠ z' → z.val.take (n - 1) = z'.val.take (n - 1) → z ∈ S' →
        z ∉ (deBruijnDigraph α n).inBall 2 z' := by
      intro z z' hzz' htk1 hzS' hmem
      rw [mem_oddTwoIdentCode_iff hn3 hodd] at hzS'
      obtain ⟨hz_or, hz_notA⟩ := hzS'
      rw [mem_inBall_two_iff_mkPred hn3] at hmem
      rcases hmem with rfl | ⟨a, hz1⟩ | ⟨c₀, c₁, hz2⟩
      · exact hzz' rfl
      · have hconst := (self_eq_mkPred_const_or_two_per hn4).1 a htk1 hz1
        rcases hz_or with hz_ev | ⟨_, h01, _, _⟩
        · rw [mem_evenTwoIdentCode_iff hn2] at hz_ev
          exact hz_ev ((hconst 1 (by omega)).trans (hconst (n - 1) (by omega)).symm)
        · exact h01 ((hconst 0 (by omega)).trans (hconst 1 (by omega)).symm)
      · have htk2 : z.val.take (n - 2) = z'.val.take (n - 2) := by
          simpa [List.take_take, show min (n - 2) (n - 1) = n - 2 by omega] using
            congrArg (List.take (n - 2)) htk1
        have hper := (self_eq_mkPred_const_or_two_per hn4).2 c₀ c₁ htk2 hz2
        by_cases h01 : z.val[0]'(by rw [z.length_val]; omega) =
            z.val[1]'(by rw [z.length_val]; omega)
        · have hev_last : Even (n - 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
          have hz_last := hper (n - 1) (by omega)
          simp only [hev_last, ↓reduceIte] at hz_last
          rcases hz_or with hz_ev | ⟨_, h01_ne, _, _⟩
          · rw [mem_evenTwoIdentCode_iff hn2] at hz_ev
            exact hz_ev (h01.symm.trans hz_last.symm)
          · exact h01_ne h01
        · exact hz_notA ⟨hn2, h01, hper⟩
    have hx_or_y_S' : x ∈ S' ∨ y ∈ S' := by
      by_contra hnone
      rw [not_or] at hnone
      obtain ⟨hx_not, hy_not⟩ := hnone
      rw [mem_oddTwoIdentCode_iff hn3 hodd] at hx_not hy_not
      have hx0_eq_y0 : x.val[0]'(by rw [x.length_val]; omega) =
          y.val[0]'(by rw [y.length_val]; omega) := by
        have h := congrArg (fun l ↦ l[0]?) htake1
        simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
            0 < (x.val.take (n - 1)).length),
          List.getElem?_eq_getElem (by simp [y.length_val]; omega :
            0 < (y.val.take (n - 1)).length)] using h
      have hx1_eq_y1 : x.val[1]'(by rw [x.length_val]; omega) =
          y.val[1]'(by rw [y.length_val]; omega) := by
        have h := congrArg (fun l ↦ l[1]?) htake1
        simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
            1 < (x.val.take (n - 1)).length),
          List.getElem?_eq_getElem (by simp [y.length_val]; omega :
            1 < (y.val.take (n - 1)).length)] using h
      by_cases hxA : IsAltWordA n x
      · obtain ⟨_, hx_01, hx_per⟩ := hxA
        have hev_last : Even (n - 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
        have hxn1 : x.val[n - 1]'(by rw [x.length_val]; omega) =
            x.val[0]'(by rw [x.length_val]; omega) := by
          simpa [hev_last] using hx_per (n - 1) (by omega)
        have hy_notA : ¬ IsAltWordA n y := by
          rintro ⟨_, _, hy_per⟩
          have hyn1 : y.val[n - 1]'(by rw [y.length_val]; omega) =
              y.val[0]'(by rw [y.length_val]; omega) := by
            simpa [hev_last] using hy_per (n - 1) (by omega)
          exact hxn1_ne (hxn1.trans (hx0_eq_y0.trans hyn1.symm))
        have hy_not_or : ¬ (y ∈ evenTwoIdentCode α n ∨ IsAltWordB n y) :=
          fun hor ↦ hy_not ⟨hor, hy_notA⟩
        rw [not_or, mem_evenTwoIdentCode_iff hn2, not_ne_iff] at hy_not_or
        refine hy_not_or.2 ⟨hn3, by rw [← hx0_eq_y0, ← hx1_eq_y1]; exact hx_01, ?_,
          hy_not_or.1.symm⟩
        intro i hi
        have hi_eq : y.val[i]'(by rw [y.length_val]; omega) =
            x.val[i]'(by rw [x.length_val]; omega) := by
          have h := congrArg (fun l ↦ l[i]?) htake1.symm
          simpa [List.getElem?_eq_getElem (by simp [y.length_val]; omega :
              i < (y.val.take (n - 1)).length),
            List.getElem?_eq_getElem (by simp [x.length_val]; omega :
              i < (x.val.take (n - 1)).length)] using h
        rw [hi_eq, ← hx0_eq_y0, ← hx1_eq_y1]
        exact hx_per i (by omega)
      · by_cases hyA : IsAltWordA n y
        · obtain ⟨_, hy_01, hy_per⟩ := hyA
          have hx_not_or : ¬ (x ∈ evenTwoIdentCode α n ∨ IsAltWordB n x) :=
            fun hor ↦ hx_not ⟨hor, hxA⟩
          rw [not_or, mem_evenTwoIdentCode_iff hn2, not_ne_iff] at hx_not_or
          refine hx_not_or.2 ⟨hn3, by rw [hx0_eq_y0, hx1_eq_y1]; exact hy_01, ?_,
            hx_not_or.1.symm⟩
          intro i hi
          have hi_eq : x.val[i]'(by rw [x.length_val]; omega) =
              y.val[i]'(by rw [y.length_val]; omega) := by
            have h := congrArg (fun l ↦ l[i]?) htake1
            simpa [List.getElem?_eq_getElem (by simp [x.length_val]; omega :
                i < (x.val.take (n - 1)).length),
              List.getElem?_eq_getElem (by simp [y.length_val]; omega :
                i < (y.val.take (n - 1)).length)] using h
          rw [hi_eq, hx0_eq_y0, hx1_eq_y1]
          exact hy_per i (by omega)
        · have hx_not_ev : x ∉ evenTwoIdentCode α n := fun h ↦ hx_not ⟨Or.inl h, hxA⟩
          have hy_not_ev : y ∉ evenTwoIdentCode α n := fun h ↦ hy_not ⟨Or.inl h, hyA⟩
          rw [mem_evenTwoIdentCode_iff hn2, not_ne_iff] at hx_not_ev hy_not_ev
          exact hxn1_ne (hx_not_ev.symm.trans (hx1_eq_y1.trans hy_not_ev))
    rcases hx_or_y_S' with hxS' | hyS'
    · exact hnot_in_other x y hxy htake1 hxS'
        ((hiff x hxS').mp ((deBruijnDigraph α n).self_mem_inBall 2 x))
    · exact hnot_in_other y x (Ne.symm hxy) htake1.symm hyS'
        ((hiff y hyS').mpr ((deBruijnDigraph α n).self_mem_inBall 2 y))

/-- Optimality of `oddTwoIdentCode` for odd `n ≥ 5` and `3 ≤ Fintype.card α`:
`(deBruijnDigraph α n).identCodeNum 2 = d^{n-1}(d - 1)`. -/
theorem identCodeNum_two_eq_of_odd_of_card_ge_three {α : Type*} [Fintype α] {n : ℕ}
    (hn : 5 ≤ n) (hodd : Odd n) (hd : 3 ≤ Fintype.card α) :
    (deBruijnDigraph α n).identCodeNum 2 = Fintype.card α ^ (n - 1) * (Fintype.card α - 1) := by
  classical
  have hcode := isIdentifyingCode_oddTwoIdentCode (α := α) hn hodd hd
  have hle := (Digraph.identCodeNum_le_of_isIdentifyingCode hcode).trans_eq
    (card_oddTwoIdentCode (α := α) (by omega) hodd)
  have hge := deBruijn_le_identCodeNum (α := α) (n := n) (t := 2) (by omega) ⟨_, hcode⟩
  exact le_antisymm hle hge

end TwoIdent

end Papers.arxiv_1412_5842
