module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Houston, "Tackling the Minimal
   Superpermutation Problem", arXiv:1408.5108, https://arxiv.org/abs/1408.5108v1. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_1408_5108.Defs

/-!
# Suffix–Prefix Overlap Elimination, First-Occurrence Order, and Overlap-Tightness

Suffix–prefix overlap elimination, first-occurrence permutation ordering, and overlap-tight
superpermutations for Robin Houston, *Tackling the Minimal Superpermutation Problem*
(`arXiv:1408.5108v1`, `866.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `maxOverlap`, `mergeOverlap`, `collapseOverlap`: maximum suffix–prefix overlap and sequential
  left-to-right overlap elimination, with reversal and injective-map covariance.
- `firstPos`, `countSubword`: first contiguous occurrence index and subword multiplicity.
- `windowsOfLen`, `orderedPerms`: permutations of `Fin n` in `w` ordered by first occurrence.
- `IsOverlapTight`, `length_collapseOverlap_orderedPerms_le`,
  `collapseOverlap_orderedPerms_eq_of_isOverlapTight`: characterization of superpermutations
  reconstructed without slack by collapsing `orderedPerms`.

## Source correspondence

- `866.tex` Section 1 (`section:msp`), L33–36 and Section 2 (`section:tsp`), L46: `maxOverlap`,
  `mergeOverlap`, `collapseOverlap`, `firstPos`, `orderedPerms`, `IsOverlapTight`,
  `length_collapseOverlap_orderedPerms_le`, `collapseOverlap_orderedPerms_eq_of_isOverlapTight`.
-/

public section

namespace Papers.arxiv_1408_5108

open scoped List Nat

/-! ### 1. Suffix–Prefix Overlap and Pairwise Merging -/

/-- Bounded search for the largest suffix–prefix overlap `≤ m` between `a` and `b`. -/
@[expose] def maxOverlapAux {α : Type*} [DecidableEq α] (a b : List α) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if a.drop (a.length - (k + 1)) = b.take (k + 1) then k + 1 else maxOverlapAux a b k

/-- Largest `k ≤ min a.length b.length` with `a.drop (a.length - k) = b.take k`. -/
@[expose] def maxOverlap {α : Type*} [DecidableEq α] (a b : List α) : ℕ :=
  maxOverlapAux a b (min a.length b.length)

theorem maxOverlap_def {α : Type*} [DecidableEq α] :
    (maxOverlap (α := α)) = fun a b ↦ maxOverlapAux a b (min a.length b.length) := rfl

private theorem maxOverlapAux_le {α : Type*} [DecidableEq α] (a b : List α) (m : ℕ) :
    maxOverlapAux a b m ≤ m := by
  induction m with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [maxOverlapAux]; split_ifs; exacts [le_refl _, ih.trans (Nat.le_succ k)]

private theorem drop_sub_maxOverlapAux_eq_take {α : Type*} [DecidableEq α] (a b : List α)
    (m : ℕ) : a.drop (a.length - maxOverlapAux a b m) = b.take (maxOverlapAux a b m) := by
  induction m with
  | zero => simp [maxOverlapAux]
  | succ _ ih => simp only [maxOverlapAux]; split_ifs with h; exacts [h, ih]

private theorem le_maxOverlapAux {α : Type*} [DecidableEq α] {a b : List α} {k m : ℕ}
    (hkm : k ≤ m) (h : a.drop (a.length - k) = b.take k) : k ≤ maxOverlapAux a b m := by
  induction m with
  | zero => simp [Nat.le_zero.mp hkm]
  | succ _ ih =>
    simp only [maxOverlapAux]; split_ifs with hj
    · exact hkm
    · exact (Nat.lt_or_eq_of_le hkm).elim (fun hlt ↦ ih (Nat.lt_succ_iff.mp hlt))
        (fun he ↦ absurd (he ▸ h) hj)

/-- The maximum overlap of `a` and `b` is at most `min a.length b.length`. -/
theorem maxOverlap_le_min {α : Type*} [DecidableEq α] (a b : List α) :
    maxOverlap a b ≤ min a.length b.length := maxOverlapAux_le a b (min a.length b.length)

/-- The maximum overlap of `a` and `b` is at most `a.length`. -/
theorem maxOverlap_le_left {α : Type*} [DecidableEq α] (a b : List α) :
    maxOverlap a b ≤ a.length := (maxOverlap_le_min a b).trans (min_le_left _ _)

/-- The maximum overlap of `a` and `b` is at most `b.length`. -/
theorem maxOverlap_le_right {α : Type*} [DecidableEq α] (a b : List α) :
    maxOverlap a b ≤ b.length := (maxOverlap_le_min a b).trans (min_le_right _ _)

/-- The `(maxOverlap a b)`-suffix of `a` equals the `(maxOverlap a b)`-prefix of `b`. -/
theorem drop_sub_maxOverlap_eq_take {α : Type*} [DecidableEq α] (a b : List α) :
    a.drop (a.length - maxOverlap a b) = b.take (maxOverlap a b) :=
  drop_sub_maxOverlapAux_eq_take a b (min a.length b.length)

/-- Any suffix–prefix match of length `k ≤ min a.length b.length` has `k ≤ maxOverlap a b`. -/
theorem le_maxOverlap {α : Type*} [DecidableEq α] {a b : List α} {k : ℕ}
    (hk : k ≤ min a.length b.length) (h : a.drop (a.length - k) = b.take k) :
    k ≤ maxOverlap a b := le_maxOverlapAux hk h

/-- Distinct equal-length lists have overlap strictly smaller than their common length. -/
theorem maxOverlap_lt_of_ne {α : Type*} [DecidableEq α] {a b : List α}
    (hlen : a.length = b.length) (hne : a ≠ b) : maxOverlap a b < a.length := by
  refine lt_of_le_of_ne (maxOverlap_le_left a b) fun heq ↦ hne ?_
  have hdrop := drop_sub_maxOverlap_eq_take a b
  rwa [heq, Nat.sub_self, List.drop_zero, hlen, List.take_length] at hdrop

/-- Reversing both lists swaps the order of `maxOverlap` arguments. -/
theorem maxOverlap_reverse {α : Type*} [DecidableEq α] (a b : List α) :
    maxOverlap b.reverse a.reverse = maxOverlap a b := by
  have aux : ∀ u v : List α, maxOverlap u v ≤ maxOverlap v.reverse u.reverse := fun u v ↦ by
    refine le_maxOverlap (by simpa [List.length_reverse, min_comm] using maxOverlap_le_min u v) ?_
    have h1 := congrArg List.reverse (drop_sub_maxOverlap_eq_take u v)
    rw [List.reverse_drop, List.reverse_take] at h1
    simpa [List.length_reverse, Nat.sub_sub_self (maxOverlap_le_left u v)] using h1.symm
  exact le_antisymm (by simpa using aux b.reverse a.reverse) (aux a b)

/-- Mapping two lists through an injective function preserves `maxOverlap`. -/
theorem maxOverlap_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (a b : List α) :
    maxOverlap (a.map f) (b.map f) = maxOverlap a b := by
  refine le_antisymm (le_maxOverlap
      (by simpa [List.length_map] using maxOverlap_le_min (a.map f) (b.map f)) ?_)
    (le_maxOverlap (by simpa [List.length_map] using maxOverlap_le_min a b) ?_)
  · have h := drop_sub_maxOverlap_eq_take (a.map f) (b.map f)
    rw [List.length_map, ← List.map_drop, ← List.map_take] at h
    exact (List.map_injective_iff.mpr hf) h
  · rw [List.length_map, ← List.map_drop, ← List.map_take, drop_sub_maxOverlap_eq_take]

/-- Merge two words by eliminating the maximum suffix–prefix overlap between `a` and `b`. -/
@[expose] def mergeOverlap {α : Type*} [DecidableEq α] (a b : List α) : List α :=
  a ++ b.drop (maxOverlap a b)

theorem mergeOverlap_def {α : Type*} [DecidableEq α] :
    (mergeOverlap (α := α)) = fun a b ↦ a ++ b.drop (maxOverlap a b) := rfl

@[simp] theorem mergeOverlap_apply {α : Type*} [DecidableEq α] (a b : List α) :
    mergeOverlap a b = a ++ b.drop (maxOverlap a b) := rfl

/-- Equivalent presentation of `mergeOverlap a b` as a prefix of `a` followed by `b`. -/
theorem mergeOverlap_eq_take_append {α : Type*} [DecidableEq α] (a b : List α) :
    mergeOverlap a b = a.take (a.length - maxOverlap a b) ++ b := by
  rw [mergeOverlap_apply]
  conv_lhs => arg 1; rw [← List.take_append_drop (a.length - maxOverlap a b) a]
  rw [drop_sub_maxOverlap_eq_take, List.append_assoc, List.take_append_drop]

/-- Length of `mergeOverlap a b` in terms of `maxOverlap a b`. -/
theorem length_mergeOverlap {α : Type*} [DecidableEq α] (a b : List α) :
    (mergeOverlap a b).length = a.length + b.length - maxOverlap a b := by
  have := maxOverlap_le_right a b; rw [mergeOverlap_apply, List.length_append, List.length_drop]
  omega

/-- The left operand `a` is a prefix of `mergeOverlap a b`. -/
theorem prefix_mergeOverlap {α : Type*} [DecidableEq α] (a b : List α) :
    a <+: mergeOverlap a b := List.prefix_append a _

/-- The right operand `b` is a suffix of `mergeOverlap a b`. -/
theorem suffix_mergeOverlap {α : Type*} [DecidableEq α] (a b : List α) :
    b <:+ mergeOverlap a b := by rw [mergeOverlap_eq_take_append]; exact List.suffix_append _ b

/-- Reversing `mergeOverlap a b` merges `b.reverse` and `a.reverse`. -/
theorem mergeOverlap_reverse {α : Type*} [DecidableEq α] (a b : List α) :
    (mergeOverlap a b).reverse = mergeOverlap b.reverse a.reverse := by
  rw [mergeOverlap_apply, List.reverse_append, mergeOverlap_eq_take_append, maxOverlap_reverse,
    List.length_reverse, List.take_reverse, Nat.sub_sub_self (maxOverlap_le_right a b)]

/-- Merging commutes with mapping along an injective function. -/
theorem mergeOverlap_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (a b : List α) :
    mergeOverlap (a.map f) (b.map f) = (mergeOverlap a b).map f := by
  rw [mergeOverlap_apply, mergeOverlap_apply, maxOverlap_map_injective hf, List.map_append,
    List.map_drop]

/-! ### 2. Sequential Overlap Collapse (`collapseOverlap`) -/

/-- Collapse a sequence of words from left to right by iteratively merging adjacent overlaps. -/
@[expose] def collapseOverlap {α : Type*} [DecidableEq α] : List (List α) → List α
  | [] => []
  | x :: xs => xs.foldl mergeOverlap x

theorem collapseOverlap_def {α : Type*} [DecidableEq α] :
    (collapseOverlap (α := α)) =
      fun l ↦ match l with | [] => [] | x :: xs => xs.foldl mergeOverlap x := rfl

@[simp] theorem collapseOverlap_nil {α : Type*} [DecidableEq α] :
    collapseOverlap ([] : List (List α)) = [] := rfl

@[simp] theorem collapseOverlap_singleton {α : Type*} [DecidableEq α] (x : List α) :
    collapseOverlap [x] = x := rfl

private theorem maxOverlap_eq_of_suffix {α : Type*} [DecidableEq α] {a acc y : List α} {n : ℕ}
    (hsuf : a <:+ acc) (ha : a.length = n) (hy : y.length = n) :
    maxOverlap acc y = maxOverlap a y := by
  rcases hsuf with ⟨u, rfl⟩
  have hdrop : ∀ k ≤ n, (u ++ a).drop ((u ++ a).length - k) = a.drop (a.length - k) :=
    fun k hk ↦ by
      rw [List.length_append, show u.length + a.length - k = u.length + (a.length - k) by omega,
        List.drop_append]; simp
  have h1 := maxOverlap_le_min (u ++ a) y; have h2 := maxOverlap_le_min a y
  simp only [List.length_append, ha, hy] at h1 h2
  refine le_antisymm (le_maxOverlap (by simp [ha, hy]; omega) ?_)
    (le_maxOverlap (by simp [ha, hy]; omega) ?_)
  · rw [← hdrop _ (by omega)]; exact drop_sub_maxOverlap_eq_take _ _
  · rw [hdrop _ (by omega)]; exact drop_sub_maxOverlap_eq_take a y

private theorem foldl_mergeOverlap_append {α : Type*} [DecidableEq α] {n : ℕ}
    (L : List (List α)) (u : List α) {a acc : List α}
    (hsuf : a <:+ acc) (ha : a.length = n) (hL : ∀ z ∈ L, z.length = n) :
    L.foldl mergeOverlap (u ++ acc) = u ++ L.foldl mergeOverlap acc := by
  induction L generalizing a acc with
  | nil => rfl
  | cons z zs ih =>
    have hz := hL z (by simp)
    have hmo : maxOverlap (u ++ acc) z = maxOverlap acc z := by
      rw [maxOverlap_eq_of_suffix (hsuf.trans (List.suffix_append u acc)) ha hz,
        maxOverlap_eq_of_suffix hsuf ha hz]
    simp only [List.foldl_cons, mergeOverlap_apply, hmo, List.append_assoc]
    exact ih (suffix_mergeOverlap acc z) hz fun w hw ↦ hL w (by simp [hw])

/-- Right-associative unfolding of `collapseOverlap (x :: y :: xs)` on uniform-length words. -/
theorem collapseOverlap_cons_cons {α : Type*} [DecidableEq α] {n : ℕ}
    (x y : List α) (xs : List (List α)) (hy : y.length = n) (hxs : ∀ z ∈ xs, z.length = n) :
    collapseOverlap (x :: y :: xs) =
      x.take (x.length - maxOverlap x y) ++ collapseOverlap (y :: xs) := by
  change (y :: xs).foldl mergeOverlap x = _
  rw [List.foldl_cons, mergeOverlap_eq_take_append]
  exact foldl_mergeOverlap_append xs _ (List.suffix_refl y) hy hxs

/-- Length recurrence for `collapseOverlap (x :: y :: xs)` on uniform-length words. -/
theorem length_collapseOverlap_cons_cons {α : Type*} [DecidableEq α] {n : ℕ}
    (x y : List α) (xs : List (List α)) (hy : y.length = n) (hxs : ∀ z ∈ xs, z.length = n) :
    (collapseOverlap (x :: y :: xs)).length =
      x.length + (collapseOverlap (y :: xs)).length - maxOverlap x y := by
  have := maxOverlap_le_left x y
  rw [collapseOverlap_cons_cons x y xs hy hxs, List.length_append, List.length_take]; omega

/-- Length of `collapseOverlap L` on uniform-length words as `n` plus adjacent step weights. -/
theorem length_collapseOverlap_uniform {α : Type*} [DecidableEq α] {n : ℕ}
    {L : List (List α)} (hL : L ≠ []) (hunif : ∀ x ∈ L, x.length = n) :
    (collapseOverlap L).length =
      n + (L.zipWith (fun a b ↦ n - maxOverlap a b) L.tail).sum := by
  induction L with
  | nil => exact absurd rfl hL
  | cons x xs ih =>
    cases xs with
    | nil => simp [hunif x (by simp)]
    | cons y ys =>
      have hx := hunif x (by simp); have := maxOverlap_le_left x y
      rw [length_collapseOverlap_cons_cons x y ys (hunif y (by simp))
        (fun z hz ↦ hunif z (by simp [hz])), ih (by simp) (fun z hz ↦ hunif z (by simp [hz]))]
      simp only [List.tail_cons, List.zipWith_cons_cons, List.sum_cons, hx]; omega

/-- Every word in `L` appears as a contiguous infix of `collapseOverlap L`. -/
theorem mem_infix_collapseOverlap {α : Type*} [DecidableEq α] {L : List (List α)}
    {x : List α} (hx : x ∈ L) : x <:+: collapseOverlap L := by
  have aux : ∀ (acc : List α) (M : List (List α)),
      acc <:+: M.foldl mergeOverlap acc ∧ ∀ z ∈ M, z <:+: M.foldl mergeOverlap acc := by
    intro acc M; induction M generalizing acc with
    | nil => simp
    | cons y ys ih =>
      have ⟨h1, h2⟩ := ih (mergeOverlap acc y)
      refine ⟨(prefix_mergeOverlap acc y).isInfix.trans h1, fun z hz ↦ ?_⟩
      exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ (suffix_mergeOverlap acc y).isInfix.trans h1)
        (h2 z)
  match L with
  | y :: ys => exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ (aux y ys).1) ((aux y ys).2 x)

/-- The first word of a nonempty list `L` is a prefix of `collapseOverlap L`. -/
theorem head_prefix_collapseOverlap {α : Type*} [DecidableEq α] {L : List (List α)}
    (hL : L ≠ []) : L.head hL <+: collapseOverlap L := by
  have aux : ∀ (acc : List α) (M : List (List α)), acc <+: M.foldl mergeOverlap acc := by
    intro acc M; induction M generalizing acc with
    | nil => exact List.prefix_refl acc
    | cons y _ ih => exact (prefix_mergeOverlap acc y).trans (ih _)
  match L with | x :: xs => exact aux x xs

/-- The last word of a nonempty list `L` is a suffix of `collapseOverlap L`. -/
theorem getLast_suffix_collapseOverlap {α : Type*} [DecidableEq α] {L : List (List α)}
    (hL : L ≠ []) : L.getLast hL <:+ collapseOverlap L := by
  have aux : ∀ (M : List (List α)) (acc : List α) (hM : M ≠ []),
      M.getLast hM <:+ M.foldl mergeOverlap acc := by
    intro M; induction M with
    | nil => intro _ hM; exact absurd rfl hM
    | cons y ys ih =>
      intro acc _; cases ys with
      | nil => exact suffix_mergeOverlap acc y
      | cons _ _ => simpa using ih (mergeOverlap acc y) (by simp)
  match L with
  | [x] => exact List.suffix_refl x
  | x :: y :: ys => exact aux (y :: ys) x (by simp)

/-- Collapsing `A ++ B` on uniform-length lists merges along `maxOverlap A.getLast B.head`. -/
theorem collapseOverlap_append {α : Type*} [DecidableEq α] {n : ℕ}
    {A B : List (List α)} (hA : A ≠ []) (hB : B ≠ [])
    (hunifA : ∀ x ∈ A, x.length = n) (hunifB : ∀ x ∈ B, x.length = n) :
    collapseOverlap (A ++ B) =
      (collapseOverlap A).take ((collapseOverlap A).length -
        maxOverlap (A.getLast hA) (B.head hB)) ++ collapseOverlap B := by
  match A, B with
  | a :: as, b :: bs =>
    change (as ++ b :: bs).foldl mergeOverlap a = _
    rw [List.foldl_append, List.foldl_cons]
    change bs.foldl mergeOverlap (mergeOverlap (collapseOverlap (a :: as)) b) = _
    rw [mergeOverlap_eq_take_append, maxOverlap_eq_of_suffix (getLast_suffix_collapseOverlap hA)
      (hunifA _ (List.getLast_mem hA)) (hunifB b (by simp))]
    exact foldl_mergeOverlap_append bs _ (List.suffix_refl b) (hunifB b (by simp))
      (fun z hz ↦ hunifB z (by simp [hz]))

/-- Reversing `collapseOverlap L` on uniform-length words reverses the list and each word. -/
theorem collapseOverlap_reverse {α : Type*} [DecidableEq α] {n : ℕ}
    {L : List (List α)} (hunif : ∀ x ∈ L, x.length = n) :
    (collapseOverlap L).reverse = collapseOverlap (L.map List.reverse).reverse := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hx := hunif x (by simp); have hy := hunif y (by simp)
      rw [collapseOverlap_cons_cons x y ys hy (fun z hz ↦ hunif z (by simp [hz])),
        List.reverse_append, ih (fun z hz ↦ hunif z (by simp [hz]))]
      have hrev_cons : ((x :: y :: ys).map List.reverse).reverse =
          ((y :: ys).map List.reverse).reverse ++ [x.reverse] := by
        rw [List.map_cons, List.reverse_cons]
      have hsnoc : ∀ (A : List (List α)) (r : List α), A ≠ [] →
          collapseOverlap (A ++ [r]) = mergeOverlap (collapseOverlap A) r
        | a :: as, r, _ => by simp [collapseOverlap]
      rw [hrev_cons, hsnoc (((y :: ys).map List.reverse).reverse) x.reverse (by simp)]
      have hsuf : y.reverse <:+ collapseOverlap ((y :: ys).map List.reverse).reverse := by
        simpa [List.getLast_reverse] using
          getLast_suffix_collapseOverlap (L := ((y :: ys).map List.reverse).reverse) (by simp)
      rw [mergeOverlap_apply, maxOverlap_eq_of_suffix hsuf (by simpa using hy) (by simpa using hx),
        maxOverlap_reverse, List.reverse_take, hx, Nat.sub_sub_self (hx ▸ maxOverlap_le_left x y)]

/-- Collapsing overlaps commutes with mapping every word along an injective function. -/
theorem collapseOverlap_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (L : List (List α)) :
    collapseOverlap (L.map (List.map f)) = (collapseOverlap L).map f := by
  have aux : ∀ (acc : List α) (M : List (List α)),
      (M.map (List.map f)).foldl mergeOverlap (acc.map f) = (M.foldl mergeOverlap acc).map f := by
    intro acc M; induction M generalizing acc with
    | nil => rfl
    | cons y _ ih => simp only [List.map_cons, List.foldl_cons, mergeOverlap_map_injective hf, ih]
  cases L with | nil => rfl | cons x xs => exact aux x xs

/-! ### 3. Subword First Positions and Occurrence Counts -/

/-- Index of the first contiguous occurrence of `p` in `w` (or `w.length` when absent). -/
@[expose] def firstPos {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | x :: xs, p => if p <+: x :: xs then 0 else 1 + firstPos xs p

theorem firstPos_def {α : Type*} [DecidableEq α] :
    (firstPos (α := α)) = fun w p ↦ match w with
      | [] => 0
      | x :: xs => if p <+: x :: xs then 0 else 1 + firstPos xs p := by
  funext w p; cases w <;> rfl

@[simp] theorem firstPos_nil {α : Type*} [DecidableEq α] (p : List α) : firstPos [] p = 0 := rfl

theorem firstPos_cons {α : Type*} [DecidableEq α] (x : α) (xs p : List α) :
    firstPos (x :: xs) p = if p <+: x :: xs then 0 else 1 + firstPos xs p := rfl

private theorem take_eq_of_prefix {α : Type*} {p l : List α} (h : p <+: l) :
    l.take p.length = p := by rcases h with ⟨_, rfl⟩; simp

/-- `firstPos w p` never exceeds `w.length`. -/
theorem firstPos_le_length {α : Type*} [DecidableEq α] (w p : List α) :
    firstPos w p ≤ w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [firstPos_cons]; split_ifs
    · exact Nat.zero_le _
    · simp only [List.length_cons]; omega

/-- Any index `i` at which `p` occurs as a prefix of `w.drop i` satisfies `firstPos w p ≤ i`. -/
theorem firstPos_le_of_prefix_drop {α : Type*} [DecidableEq α] {w p : List α} {i : ℕ}
    (h : p <+: w.drop i) : firstPos w p ≤ i := by
  induction w generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [firstPos_cons]; split_ifs with hp
    · exact Nat.zero_le _
    · cases i with
      | zero => exact absurd (by simpa using h) hp
      | succ _ => have := ih (by simpa using h); omega

/-- Whenever `p` is an infix of `w`, `p` appears as a prefix of `w.drop (firstPos w p)`. -/
theorem prefix_drop_firstPos {α : Type*} [DecidableEq α] {w p : List α} (h : p <:+: w) :
    p <+: w.drop (firstPos w p) := by
  induction w with
  | nil => simpa [List.infix_nil] using h
  | cons x xs ih =>
    rw [firstPos_cons]; split_ifs with hp
    · simpa using hp
    · rcases h with ⟨u, v, huv⟩; cases u with
      | nil => exact absurd ⟨v, by simpa using huv⟩ hp
      | cons _ ys => rw [Nat.add_comm]; exact ih ⟨ys, v, (List.cons.inj (by simpa using huv)).2⟩

/-- For any infix `p <:+: w`, `firstPos w p + p.length ≤ w.length`. -/
theorem firstPos_add_length_le {α : Type*} [DecidableEq α] {w p : List α} (h : p <:+: w) :
    firstPos w p + p.length ≤ w.length := by
  have hp := (prefix_drop_firstPos h).length_le
  have := firstPos_le_length w p; rw [List.length_drop] at hp; omega

/-- Two equal-length infixes of `w` sharing the same `firstPos` are equal. -/
theorem firstPos_inj_of_infix {α : Type*} [DecidableEq α] {w p q : List α}
    (hp : p <:+: w) (hq : q <:+: w) (hlen : p.length = q.length)
    (hpos : firstPos w p = firstPos w q) : p = q := by
  rw [← take_eq_of_prefix (prefix_drop_firstPos hp),
    ← take_eq_of_prefix (prefix_drop_firstPos hq), hpos, hlen]

/-- Distinct length-`n` infixes ordered by `firstPos` advance by at least `n - maxOverlap`. -/
theorem firstPos_lt_sub_maxOverlap {α : Type*} [DecidableEq α] {w p q : List α} {n : ℕ}
    (hp : p <:+: w) (hq : q <:+: w) (hpn : p.length = n) (hqn : q.length = n)
    (hlt : firstPos w p < firstPos w q) : n - maxOverlap p q ≤ firstPos w q - firstPos w p := by
  by_cases hd : n ≤ firstPos w q - firstPos w p
  · omega
  · set d := firstPos w q - firstPos w p; set k := n - d
    rcases prefix_drop_firstPos hp with ⟨r₁, hr₁⟩; rcases prefix_drop_firstPos hq with ⟨r₂, hr₂⟩
    have hdrop : w.drop (firstPos w q) = (w.drop (firstPos w p)).drop d := by
      rw [List.drop_drop, show firstPos w p + d = firstPos w q by omega]
    rw [← hr₁, List.drop_append_of_le_length (by omega), ← hr₂] at hdrop
    have htake := congrArg (·.take k) hdrop
    have hplen : (p.drop d).length = k := by rw [List.length_drop, hpn]
    rw [List.take_left' hplen, List.take_append_of_le_length (by rw [hqn]; omega)] at htake
    have := le_maxOverlap (a := p) (b := q) (k := k) (by rw [hpn, hqn, min_self]; omega)
      (by rw [hpn, show n - k = d by omega]; exact htake.symm)
    omega

/-- Number of starting indices `i ≤ w.length` at which `p` occurs as a prefix of `w.drop i`. -/
@[expose] def countSubword {α : Type*} [DecidableEq α] (w p : List α) : ℕ :=
  (List.range (w.length + 1)).countP (fun i ↦ decide (p <+: w.drop i))

theorem countSubword_def {α : Type*} [DecidableEq α] :
    (countSubword (α := α)) = fun w p ↦
      (List.range (w.length + 1)).countP (fun i ↦ decide (p <+: w.drop i)) := rfl

@[simp] theorem countSubword_nil_nil {α : Type*} [DecidableEq α] :
    countSubword ([] : List α) [] = 1 := rfl

/-- `countSubword w p = 1` iff `p <:+: w` and `firstPos w p` is its unique starting index. -/
theorem countSubword_eq_one_iff {α : Type*} [DecidableEq α] (w p : List α) :
    countSubword w p = 1 ↔ p <:+: w ∧ ∀ j ≤ w.length, p <+: w.drop j → j = firstPos w p := by
  rw [countSubword, List.countP_eq_length_filter, List.length_eq_one_iff]
  set f := (List.range (w.length + 1)).filter (fun i ↦ decide (p <+: w.drop i))
  have hmem : ∀ j, j ∈ f ↔ j ≤ w.length ∧ p <+: w.drop j := fun j ↦ by simp [f]
  refine ⟨?_, fun ⟨hinf, huniq⟩ ↦ ⟨firstPos w p, ?_⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨_, hip⟩ := (hmem i).mp (by rw [hi]; simp)
    have hinf : p <:+: w := hip.isInfix.trans (List.drop_suffix i w).isInfix
    have hfp : firstPos w p = i := by
      simpa [hi] using (hmem _).mpr ⟨firstPos_le_length w p, prefix_drop_firstPos hinf⟩
    refine ⟨hinf, fun j hj hjp ↦ ?_⟩
    have hji : j = i := by simpa [hi] using (hmem j).mpr ⟨hj, hjp⟩
    exact hji.trans hfp.symm
  · have hnd : f.Nodup := List.nodup_range.filter _
    have hfp : firstPos w p ∈ f := (hmem _).mpr ⟨firstPos_le_length w p, prefix_drop_firstPos hinf⟩
    have hall : ∀ x ∈ f, x = firstPos w p :=
      fun x hx ↦ huniq x ((hmem x).mp hx).1 ((hmem x).mp hx).2
    cases hf : f with
    | nil => simp [hf] at hfp
    | cons a as =>
      cases as with
      | nil => simp [hall a (by simp [hf])]
      | cons b _ =>
        have hnd' := hf ▸ hnd
        simp [hall a (by simp [hf]), hall b (by simp [hf])] at hnd'

/-- Establish `countSubword w p = 1` from an occurrence at `i₀` and starting-index uniqueness. -/
theorem countSubword_eq_one_of_unique {α : Type*} [DecidableEq α] {w p : List α} {i₀ : ℕ}
    (hpref : p <+: w.drop i₀) (huniq : ∀ i ≤ w.length, p <+: w.drop i → i = i₀) :
    countSubword w p = 1 := by
  have hinf : p <:+: w := hpref.isInfix.trans (List.drop_suffix i₀ w).isInfix
  have hfp : firstPos w p = i₀ := huniq _ (firstPos_le_length w p) (prefix_drop_firstPos hinf)
  exact (countSubword_eq_one_iff w p).mpr ⟨hinf, fun j hj hjp ↦ (huniq j hj hjp).trans hfp.symm⟩

/-- Unique subword occurrences satisfy `firstPos w.reverse p.reverse = w.length - p.length - i`. -/
theorem firstPos_reverse_of_count_eq_one {α : Type*} [DecidableEq α] {w p : List α}
    (h : countSubword w p = 1) :
    firstPos w.reverse p.reverse = w.length - p.length - firstPos w p := by
  have rev_drop : ∀ {u q : List α}, q <:+: u →
      q.reverse <+: u.reverse.drop (u.length - q.length - firstPos u q) := fun {u q} hq ↦ by
    rcases prefix_drop_firstPos hq with ⟨r, hr⟩
    have hu : u = u.take (firstPos u q) ++ q ++ r := by
      rw [List.append_assoc, hr, List.take_append_drop]
    have hrlen : r.reverse.length = u.length - q.length - firstPos u q := by
      have hl := congrArg List.length hu
      simp only [List.length_append, List.length_take_of_le (firstPos_le_length u q)] at hl
      rw [List.length_reverse]; omega
    have hurev : u.reverse = r.reverse ++ (q.reverse ++ (u.take (firstPos u q)).reverse) := by
      conv_lhs => rw [hu]
      simp [List.append_assoc]
    rw [← hrlen, hurev, List.drop_left]; exact List.prefix_append _ _
  obtain ⟨hinf, huniq⟩ := (countSubword_eq_one_iff w p).mp h
  have h1 := firstPos_le_of_prefix_drop (rev_drop hinf)
  have h2 : firstPos w.reverse p.reverse + p.length ≤ w.length := by
    simpa [List.length_reverse] using firstPos_add_length_le hinf.reverse
  have h3 := huniq (w.length - p.length - firstPos w.reverse p.reverse) (by omega)
    (by simpa [List.length_reverse] using rev_drop hinf.reverse)
  omega

/-! ### 4. First-Occurrence Ordering of Permutations (`orderedPerms`) -/

/-- Tail-recursive helper keeping the first occurrence of each element of a list. -/
@[expose] def dedupFirstAux {α : Type*} [DecidableEq α] : List α → List α → List α
  | [], acc => acc.reverse
  | x :: xs, acc => if x ∈ acc then dedupFirstAux xs acc else dedupFirstAux xs (x :: acc)

private def dedupFirst {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (dedupFirst xs).filter (· ≠ x)

private theorem dedupFirstAux_eq {α : Type*} [DecidableEq α] (L acc : List α) :
    dedupFirstAux L acc = acc.reverse ++ (dedupFirst L).filter (fun y ↦ decide (y ∉ acc)) := by
  induction L generalizing acc with
  | nil => simp [dedupFirstAux, dedupFirst]
  | cons x xs ih =>
    simp only [dedupFirstAux, dedupFirst]; split_ifs with hx
    · rw [ih acc]; congr 1
      simp only [List.filter_cons, hx, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.filter_filter]
      refine List.filter_congr fun y _ ↦ ?_
      by_cases hya : y ∈ acc
      · simp [hya]
      · simp [hya, show y ≠ x from fun e ↦ hya (e ▸ hx)]
    · rw [ih (x :: acc)]; simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, List.mem_cons, not_or, ↓reduceIte, hx, not_false_eq_true, decide_true,
        List.filter_filter]
      congr 2; exact List.filter_congr fun y _ ↦ by by_cases y = x <;> by_cases y ∈ acc <;> simp [*]

private theorem dedupFirst_nodup {α : Type*} [DecidableEq α] (L : List α) :
    (dedupFirst L).Nodup := by
  induction L with
  | nil => simp [dedupFirst]
  | cons _ _ ih => simp [dedupFirst, List.nodup_cons, ih.filter _]

private theorem mem_dedupFirst {α : Type*} [DecidableEq α] {L : List α} {x : α} :
    x ∈ dedupFirst L ↔ x ∈ L := by
  induction L with
  | nil => simp [dedupFirst]
  | cons y _ ih =>
    simp only [dedupFirst, List.mem_cons, List.mem_filter, decide_eq_true_eq, ih]
    exact ⟨fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr h1.1,
      fun h ↦ h.elim Or.inl fun h1 ↦ by by_cases hxy : x = y <;> simp [hxy, h1]⟩

private theorem dedupFirst_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (L : List α) :
    dedupFirst (L.map g) = (dedupFirst L).map g := by
  induction L with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, dedupFirst, ih, List.filter_map]
    congr 2; exact List.filter_congr fun _ _ ↦ by simp [Function.comp, hg.ne_iff]

/-- Extract all contiguous length-`n` windows of `w` in left-to-right order. -/
@[expose] def windowsOfLen {α : Type*} (n : ℕ) (w : List α) : List (List α) :=
  (w.tails.map (·.take n)).filter (fun l ↦ decide (l.length = n))

theorem windowsOfLen_def {α : Type*} (n : ℕ) :
    (windowsOfLen n : List α → List (List α)) =
      fun w ↦ (w.tails.map (·.take n)).filter (fun l ↦ decide (l.length = n)) := rfl

/-- Membership in `windowsOfLen n w` characterizes contiguous infixes of `w` of length `n`. -/
theorem mem_windowsOfLen_iff {α : Type*} {n : ℕ} {w l : List α} :
    l ∈ windowsOfLen n w ↔ l.length = n ∧ l <:+: w := by
  simp only [windowsOfLen, List.mem_filter, List.mem_map, List.mem_tails, decide_eq_true_eq]
  refine ⟨?_, fun ⟨hl, u, v, huv⟩ ↦ ⟨⟨l ++ v, ⟨u, by simpa [List.append_assoc] using huv⟩,
    List.take_left' hl⟩, hl⟩⟩
  rintro ⟨⟨t, ht, rfl⟩, hl⟩
  exact ⟨hl, (List.take_prefix n t).isInfix.trans ht.isInfix⟩

private theorem windowsOfLen_map {α β : Type*} (f : α → β) (n : ℕ) (w : List α) :
    windowsOfLen n (w.map f) = (windowsOfLen n w).map (List.map f) := by
  induction w with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    have hd : (f x :: xs.map f).take n = ((x :: xs).take n).map f := by
      rw [← List.map_cons, List.map_take]
    simp only [windowsOfLen, List.tails_cons, List.map_cons, List.filter_cons, hd, List.length_map]
    split_ifs <;> simp only [windowsOfLen] at ih <;> simp [ih]

/-- Permutations of `Fin n` appearing in `w`, ordered by their first occurrence in `w`. -/
@[expose] def orderedPerms (n : ℕ) (w : List (Fin n)) : List (List (Fin n)) :=
  dedupFirstAux ((windowsOfLen n w).filter (fun p ↦ decide p.Nodup)) []

theorem orderedPerms_def (n : ℕ) :
    orderedPerms n =
      fun w ↦ dedupFirstAux ((windowsOfLen n w).filter (fun p ↦ decide p.Nodup)) [] := rfl

private theorem orderedPerms_eq_dedupFirst (n : ℕ) (w : List (Fin n)) :
    orderedPerms n w = dedupFirst ((windowsOfLen n w).filter (fun p ↦ decide p.Nodup)) := by
  simpa [orderedPerms] using
    dedupFirstAux_eq ((windowsOfLen n w).filter (fun p ↦ decide p.Nodup)) []

/-- `orderedPerms n w` contains no duplicate permutation lists. -/
theorem orderedPerms_nodup (n : ℕ) (w : List (Fin n)) : (orderedPerms n w).Nodup := by
  rw [orderedPerms_eq_dedupFirst]; exact dedupFirst_nodup _

/-- Membership in `orderedPerms n w` characterizes permutation lists occurring in `w`. -/
theorem mem_orderedPerms_iff {n : ℕ} {w p : List (Fin n)} :
    p ∈ orderedPerms n w ↔ IsPermList p ∧ p <:+: w := by
  rw [orderedPerms_eq_dedupFirst, mem_dedupFirst, List.mem_filter, mem_windowsOfLen_iff]
  simp only [decide_eq_true_eq, isPermList_iff, Fintype.card_fin]; tauto

/-- For a superpermutation `w`, `orderedPerms n w` permutes `(List.finRange n).permutations`. -/
theorem orderedPerms_perm_of_isSuperpermutation {n : ℕ} {w : List (Fin n)}
    (hw : IsSuperpermutation w) : orderedPerms n w ~ (List.finRange n).permutations := by
  refine (List.perm_ext_iff_of_nodup (orderedPerms_nodup n w)
    (List.nodup_permutations _ (List.nodup_finRange n))).2 fun p ↦ ?_
  rw [mem_orderedPerms_iff, List.mem_permutations, ← isPermList_fin_iff_perm]
  exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, hw.infix hp⟩⟩

/-- Every superpermutation `w` on `Fin n` visits all `n !` permutations in `orderedPerms n w`. -/
theorem length_orderedPerms {n : ℕ} {w : List (Fin n)} (hw : IsSuperpermutation w) :
    (orderedPerms n w).length = n ! := by
  rw [(orderedPerms_perm_of_isSuperpermutation hw).length_eq, List.length_permutations,
    List.length_finRange]

/-- For any superpermutation `w`, `orderedPerms n w` is nonempty. -/
theorem orderedPerms_ne_nil {n : ℕ} {w : List (Fin n)} (hw : IsSuperpermutation w) :
    orderedPerms n w ≠ [] := fun h ↦ by
  have := length_orderedPerms hw; rw [h, List.length_nil] at this
  exact absurd this (Nat.ne_of_lt (Nat.factorial_pos n))

private theorem pairwise_imp_of_mem {α : Type*} {R S : α → α → Prop} {l : List α}
    (h : l.Pairwise R) (himp : ∀ a ∈ l, ∀ b ∈ l, R a b → S a b) : l.Pairwise S := by
  induction l with
  | nil => exact .nil
  | cons a as ih =>
    exact List.pairwise_cons.mpr ⟨fun b hb ↦ himp a (by simp) b (by simp [hb])
      ((List.pairwise_cons.mp h).1 b hb),
      ih (List.pairwise_cons.mp h).2 fun u hu v hv ↦ himp u (by simp [hu]) v (by simp [hv])⟩

/-- Elements of `orderedPerms n w` appear in strictly increasing order of `firstPos w`. -/
theorem orderedPerms_pairwise_firstPos (n : ℕ) (w : List (Fin n)) :
    (orderedPerms n w).Pairwise (fun a b ↦ firstPos w a < firstPos w b) := by
  induction w with
  | nil => cases n <;> simp [orderedPerms_eq_dedupFirst, windowsOfLen, dedupFirst]
  | cons x xs ih =>
    have hcons : orderedPerms n (x :: xs) =
        if ((x :: xs).take n).length = n ∧ ((x :: xs).take n).Nodup then
          (x :: xs).take n :: (orderedPerms n xs).filter (· ≠ (x :: xs).take n)
        else orderedPerms n xs := by
      simp only [orderedPerms_eq_dedupFirst, windowsOfLen, List.tails_cons, List.map_cons,
        List.filter_cons, decide_eq_true_eq]; split_ifs <;> simp_all [dedupFirst]
    have hnot_pref : ∀ p ∈ orderedPerms n xs, p ≠ (x :: xs).take n → ¬ (p <+: x :: xs) :=
      fun p hp hne hpref ↦ hne (by
        rw [← take_eq_of_prefix hpref, (mem_orderedPerms_iff.mp hp).1.length_fin])
    rw [hcons]; split_ifs with hcond
    · refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_,
        pairwise_imp_of_mem (ih.filter _) fun a ha b hb _ ↦ ?_⟩
      · simp only [List.mem_filter, decide_eq_true_eq] at hq
        rw [firstPos_cons, ite_eq_left_iff.mpr (fun h ↦ absurd (List.take_prefix _ _) h),
          firstPos_cons, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (hnot_pref q hq.1 hq.2))]; omega
      · simp only [List.mem_filter, decide_eq_true_eq] at ha hb
        rw [firstPos_cons, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (hnot_pref a ha.1 ha.2)),
          firstPos_cons, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (hnot_pref b hb.1 hb.2))]; omega
    · refine pairwise_imp_of_mem ih fun a ha b hb _ ↦ ?_
      have hna : ∀ c ∈ orderedPerms n xs, ¬ (c <+: x :: xs) := fun c hc hpref ↦ hcond (by
        have hp := (mem_orderedPerms_iff.mp hc).1
        rw [show (x :: xs).take n = c by simpa [hp.length_fin] using take_eq_of_prefix hpref]
        exact ⟨hp.length_fin, hp.nodup⟩)
      rw [firstPos_cons, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (hna a ha)),
        firstPos_cons, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (hna b hb))]; omega

private theorem eq_of_perm_of_pairwise_lt {α : Type*} {f : α → ℕ} {l₁ l₂ : List α}
    (hp : l₁ ~ l₂) (h₁ : l₁.Pairwise (fun a b ↦ f a < f b))
    (h₂ : l₂.Pairwise (fun a b ↦ f a < f b)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hp
    | cons b bs =>
      have hab : a = b := by
        by_contra hne
        have hlt1 := (List.pairwise_cons.mp h₁).1 b
          (by simpa [Ne.symm hne] using hp.symm.subset (a := b) (by simp))
        have hlt2 := (List.pairwise_cons.mp h₂).1 a
          (by simpa [hne] using hp.subset (a := a) (by simp))
        omega
      subst hab; congr 1
      exact ih ((List.perm_cons a).mp hp) (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2

/-- Under unique permutation occurrences, `orderedPerms` commutes with list reversal. -/
theorem orderedPerms_reverse_of_unique {n : ℕ} {w : List (Fin n)}
    (hw : ∀ p : List (Fin n), IsPermList p → countSubword w p = 1) :
    orderedPerms n w.reverse = ((orderedPerms n w).map List.reverse).reverse := by
  have hsuper : IsSuperpermutation w :=
    (isSuperpermutation_iff w).mpr fun p hp ↦ ((countSubword_eq_one_iff w p).mp (hw p hp)).1
  refine eq_of_perm_of_pairwise_lt (f := firstPos w.reverse) ?_
    (orderedPerms_pairwise_firstPos n w.reverse) ?_
  · refine (orderedPerms_perm_of_isSuperpermutation
      (IsSuperpermutation.reverse_iff.mpr hsuper)).trans ?_
    refine (List.perm_ext_iff_of_nodup (List.nodup_permutations _ (List.nodup_finRange n))
      (List.nodup_reverse.mpr ((orderedPerms_nodup n w).map List.reverse_injective))).2 fun p ↦ ?_
    simp only [List.mem_reverse, List.mem_map, mem_orderedPerms_iff, List.mem_permutations,
      ← isPermList_fin_iff_perm]
    exact ⟨fun hp ↦ ⟨p.reverse, ⟨hp.reverse, hsuper.infix hp.reverse⟩, by simp⟩,
      fun ⟨q, ⟨hq, _⟩, hqp⟩ ↦ hqp ▸ hq.reverse⟩
  · have hpw : (((orderedPerms n w).map List.reverse).reverse).Pairwise
        (fun a b ↦ firstPos w b.reverse < firstPos w a.reverse) := by
      rw [List.pairwise_reverse, List.pairwise_map]
      exact (orderedPerms_pairwise_firstPos n w).imp fun hab ↦ by simpa using hab
    refine pairwise_imp_of_mem hpw fun a ha b hb _ ↦ ?_
    have hperm_rev : ∀ x ∈ ((orderedPerms n w).map List.reverse).reverse, IsPermList x.reverse := by
      intro x hx; simp only [List.mem_reverse, List.mem_map, mem_orderedPerms_iff] at hx
      rcases hx with ⟨q, ⟨hq, _⟩, rfl⟩; simpa using hq
    have ha_rev := hperm_rev a ha; have hb_rev := hperm_rev b hb
    rw [← List.reverse_reverse a, firstPos_reverse_of_count_eq_one (hw a.reverse ha_rev),
      ← List.reverse_reverse b, firstPos_reverse_of_count_eq_one (hw b.reverse hb_rev)]
    have hle_a := firstPos_add_length_le
      ((countSubword_eq_one_iff w a.reverse).mp (hw a.reverse ha_rev)).1
    rw [ha_rev.length_fin] at hle_a ⊢; rw [hb_rev.length_fin]; omega

/-- Relabelling `w` by `e : Equiv.Perm (Fin n)` maps `orderedPerms n w` by `List.map e`. -/
theorem orderedPerms_map_equiv {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n)) :
    orderedPerms n (w.map e) = (orderedPerms n w).map (List.map e) := by
  rw [orderedPerms_eq_dedupFirst, orderedPerms_eq_dedupFirst, windowsOfLen_map, List.filter_map,
    ← dedupFirst_map_injective (List.map_injective_iff.mpr e.injective)]
  congr 2; exact List.filter_congr fun p _ ↦ decide_eq_decide.mpr (List.nodup_map_iff e.injective)

/-! ### 5. Overlap-Tight Superpermutations -/

/-- A superpermutation `w` on `Fin n` is overlap-tight if its first permutation starts at index
`0`, its last starts at `w.length - n`, and adjacent steps advance by `n - maxOverlap`. -/
def IsOverlapTight {n : ℕ} (w : List (Fin n)) : Prop :=
  IsSuperpermutation w ∧ ∀ h : orderedPerms n w ≠ [],
    firstPos w ((orderedPerms n w).head h) = 0 ∧
    firstPos w ((orderedPerms n w).getLast h) = w.length - n ∧
    (orderedPerms n w).IsChain (fun a b ↦ firstPos w b - firstPos w a = n - maxOverlap a b)

theorem isOverlapTight_def {n : ℕ} :
    (IsOverlapTight (n := n)) = fun w ↦ IsSuperpermutation w ∧ ∀ h : orderedPerms n w ≠ [],
      firstPos w ((orderedPerms n w).head h) = 0 ∧
      firstPos w ((orderedPerms n w).getLast h) = w.length - n ∧
      (orderedPerms n w).IsChain
        (fun a b ↦ firstPos w b - firstPos w a = n - maxOverlap a b) := by rfl

@[simp] theorem isOverlapTight_iff {n : ℕ} (w : List (Fin n)) :
    IsOverlapTight w ↔ IsSuperpermutation w ∧ ∀ h : orderedPerms n w ≠ [],
      firstPos w ((orderedPerms n w).head h) = 0 ∧
      firstPos w ((orderedPerms n w).getLast h) = w.length - n ∧
      (orderedPerms n w).IsChain
        (fun a b ↦ firstPos w b - firstPos w a = n - maxOverlap a b) := Iff.rfl

/-- Every overlap-tight word is a superpermutation. -/
theorem IsOverlapTight.isSuperpermutation {n : ℕ} {w : List (Fin n)} (hw : IsOverlapTight w) :
    IsSuperpermutation w := hw.1

private theorem length_collapseOverlap_pos {n : ℕ} {w : List (Fin n)}
    (P : List (List (Fin n))) (hP : P ≠ []) (hinf : ∀ s ∈ P, s.length = n ∧ s <:+: w)
    (hpw : P.Pairwise (fun a b ↦ firstPos w a < firstPos w b)) :
    (collapseOverlap P).length + firstPos w (P.head hP) ≤ firstPos w (P.getLast hP) + n := by
  induction P with
  | nil => exact absurd rfl hP
  | cons x xs ih =>
    cases xs with
    | nil => simp only [collapseOverlap_singleton, List.head_cons, List.getLast_singleton,
        (hinf x (by simp)).1]; omega
    | cons y ys =>
      have hx := hinf x (by simp); have hy := hinf y (by simp)
      have ih_le := ih (by simp) (fun z hz ↦ hinf z (by simp [hz])) (List.pairwise_cons.mp hpw).2
      have hlt := (List.pairwise_cons.mp hpw).1 y (by simp)
      have hsub := firstPos_lt_sub_maxOverlap hx.2 hy.2 hx.1 hy.1 hlt
      have hmo := maxOverlap_le_left x y; rw [hx.1] at hmo
      rw [length_collapseOverlap_cons_cons x y ys hy.1 (fun z hz ↦ (hinf z (by simp [hz])).1)]
      simp only [List.head_cons, List.getLast_cons (by simp : y :: ys ≠ []), hx.1] at ih_le ⊢
      omega

/-- Collapsing `orderedPerms n w` for a superpermutation `w` has length at most `w.length`. -/
theorem length_collapseOverlap_orderedPerms_le {n : ℕ} {w : List (Fin n)}
    (hw : IsSuperpermutation w) :
    (collapseOverlap (orderedPerms n w)).length ≤ w.length := by
  have hP := orderedPerms_ne_nil hw
  have hinf : ∀ s ∈ orderedPerms n w, s.length = n ∧ s <:+: w := fun s hs ↦
    ⟨(mem_orderedPerms_iff.mp hs).1.length_fin, (mem_orderedPerms_iff.mp hs).2⟩
  have hle := length_collapseOverlap_pos (orderedPerms n w) hP hinf
    (orderedPerms_pairwise_firstPos n w)
  have hlast := firstPos_add_length_le (hinf _ (List.getLast_mem hP)).2
  rw [(hinf _ (List.getLast_mem hP)).1] at hlast; omega

private theorem collapseOverlap_eq_take_drop_of_isChain {n : ℕ} {w : List (Fin n)}
    (P : List (List (Fin n))) (hP : P ≠ []) (hinf : ∀ s ∈ P, s.length = n ∧ s <:+: w)
    (hpw : P.Pairwise (fun a b ↦ firstPos w a < firstPos w b))
    (hch : P.IsChain (fun a b ↦ firstPos w b - firstPos w a = n - maxOverlap a b)) :
    collapseOverlap P =
      (w.drop (firstPos w (P.head hP))).take
        (firstPos w (P.getLast hP) + n - firstPos w (P.head hP)) := by
  induction P with
  | nil => exact absurd rfl hP
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hx := hinf x (by simp)
      simpa [hx.1] using (take_eq_of_prefix (prefix_drop_firstPos hx.2)).symm
    | cons y ys =>
      have hx := hinf x (by simp); have hy := hinf y (by simp)
      have hpw' := (List.pairwise_cons.mp hpw).2; have hch' := List.isChain_cons_cons.mp hch
      have hlt : firstPos w x < firstPos w y := (List.pairwise_cons.mp hpw).1 y (by simp)
      have hy_last : firstPos w y ≤ firstPos w ((y :: ys).getLast (by simp)) := by
        cases ys with
        | nil => exact le_refl _
        | cons _ _ =>
          exact Nat.le_of_lt ((List.pairwise_cons.mp hpw').1 _ (List.getLast_mem (by simp)))
      rw [collapseOverlap_cons_cons x y ys hy.1 (fun z hz ↦ (hinf z (by simp [hz])).1),
        ih (by simp) (fun z hz ↦ hinf z (by simp [hz])) hpw' hch'.2]
      simp only [List.head_cons, List.getLast_cons (by simp : y :: ys ≠ []), hx.1]
      set d := n - maxOverlap x y
      have hd_le : d ≤ n := Nat.sub_le n _
      have hj_eq : firstPos w y = firstPos w x + d := by have := hch'.1; omega
      have hxtake : x.take d = (w.drop (firstPos w x)).take d := by
        rcases prefix_drop_firstPos hx.2 with ⟨_, hr⟩
        rw [← hr, List.take_append_of_le_length (by omega)]
      rw [hxtake, hj_eq, ← List.drop_drop,
        show firstPos w ((y :: ys).getLast (by simp)) + n - firstPos w x =
          d + (firstPos w ((y :: ys).getLast (by simp)) + n - (firstPos w x + d)) by omega,
        List.take_add]

/-- Collapsing `orderedPerms n w` reconstructs an overlap-tight superpermutation `w` identically. -/
theorem collapseOverlap_orderedPerms_eq_of_isOverlapTight {n : ℕ} {w : List (Fin n)}
    (hw : IsOverlapTight w) : collapseOverlap (orderedPerms n w) = w := by
  rcases (isOverlapTight_iff w).mp hw with ⟨hsuper, htight⟩
  have hP := orderedPerms_ne_nil hsuper
  obtain ⟨hhead, hlast, hchain⟩ := htight hP
  have hinf : ∀ s ∈ orderedPerms n w, s.length = n ∧ s <:+: w := fun s hs ↦
    ⟨(mem_orderedPerms_iff.mp hs).1.length_fin, (mem_orderedPerms_iff.mp hs).2⟩
  have hlast_le := firstPos_add_length_le (hinf _ (List.getLast_mem hP)).2
  rw [(hinf _ (List.getLast_mem hP)).1] at hlast_le
  rw [collapseOverlap_eq_take_drop_of_isChain (orderedPerms n w) hP hinf
    (orderedPerms_pairwise_firstPos n w) hchain, hhead, hlast, List.drop_zero,
    show w.length - n + n - 0 = w.length by omega, List.take_length]

/-! ### 6. Divide-and-Conquer Certified Overlap-Tightness and Multiplicity Scanner -/

/-- Scan the first `k` positions of `w` starting from base index `i`, recording `(index, window)`
for every duplicate-free contiguous window of length `n`. -/
@[expose] def scanPrefix (n : ℕ) : ℕ → ℕ → List (Fin n) → List (ℕ × List (Fin n))
  | 0, _, _ => []
  | _, _, [] => []
  | k + 1, i, x :: xs =>
    let win := (x :: xs).take n
    if win.length = n ∧ win.Nodup then
      (i, win) :: scanPrefix n k (i + 1) xs
    else
      scanPrefix n k (i + 1) xs

theorem scanPrefix_def (n k i : ℕ) (w : List (Fin n)) :
    scanPrefix n k i w = match k, w with
      | 0, _ => []
      | _ + 1, [] => []
      | k' + 1, x :: xs =>
        let win := (x :: xs).take n
        if win.length = n ∧ win.Nodup then (i, win) :: scanPrefix n k' (i + 1) xs
        else scanPrefix n k' (i + 1) xs := by
  cases k <;> cases w <;> rfl

/-- Scan all permutation windows of `w` paired with their starting indices. -/
@[expose] def scanPermPos (n : ℕ) (w : List (Fin n)) : List (ℕ × List (Fin n)) :=
  scanPrefix n w.length 0 w

theorem scanPermPos_def (n : ℕ) (w : List (Fin n)) :
    scanPermPos n w = scanPrefix n w.length 0 w := rfl

/-- Combine two optional segment summaries `(tightChain, count, first, last)`. -/
@[expose] def combineScan (n : ℕ) :
    Option (Bool × ℕ × (ℕ × List (Fin n)) × (ℕ × List (Fin n))) →
    Option (Bool × ℕ × (ℕ × List (Fin n)) × (ℕ × List (Fin n))) →
    Option (Bool × ℕ × (ℕ × List (Fin n)) × (ℕ × List (Fin n)))
  | none, s => s
  | s, none => s
  | some (v₁, c₁, f₁, l₁), some (v₂, c₂, f₂, l₂) =>
    some (v₁ && v₂ && decide (f₂.1 - l₁.1 = n - maxOverlap l₁.2 f₂.2), c₁ + c₂, f₁, l₂)

theorem combineScan_def (n : ℕ)
    (s₁ s₂ : Option (Bool × ℕ × (ℕ × List (Fin n)) × (ℕ × List (Fin n)))) :
    combineScan n s₁ s₂ = match s₁, s₂ with
      | none, s => s
      | s, none => s
      | some (v₁, c₁, f₁, l₁), some (v₂, c₂, f₂, l₂) =>
        some (v₁ && v₂ && decide (f₂.1 - l₁.1 = n - maxOverlap l₁.2 f₂.2), c₁ + c₂, f₁, l₂) := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Summarize a list of `(index, perm)` pairs into `(tightChain, count, head, last)`. -/
@[expose] def summarizeScan (n : ℕ) :
    List (ℕ × List (Fin n)) → Option (Bool × ℕ × (ℕ × List (Fin n)) × (ℕ × List (Fin n)))
  | [] => none
  | x :: xs => combineScan n (some (true, 1, x, x)) (summarizeScan n xs)

theorem summarizeScan_def (n : ℕ) (L : List (ℕ × List (Fin n))) :
    summarizeScan n L = match L with
      | [] => none
      | x :: xs => combineScan n (some (true, 1, x, x)) (summarizeScan n xs) := by
  cases L <;> rfl

/-- Boolean check that adjacent `(index, perm)` pairs advance by `n - maxOverlap`. -/
@[expose] def checkChainTight (n : ℕ) : List (ℕ × List (Fin n)) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    decide (b.1 - a.1 = n - maxOverlap a.2 b.2) && checkChainTight n (b :: rest)

theorem checkChainTight_def (n : ℕ) (L : List (ℕ × List (Fin n))) :
    checkChainTight n L = match L with
      | [] => true
      | [_] => true
      | a :: b :: rest =>
        decide (b.1 - a.1 = n - maxOverlap a.2 b.2) && checkChainTight n (b :: rest) := by
  rcases L with _ | ⟨_, _ | _⟩ <;> rfl

/-- Divide-and-conquer scanner computing `summarizeScan` across block-decomposed words `B`. -/
@[expose] def treeScanBlocks (n : ℕ) :
    ℕ → ℕ → List (List (Fin n)) → List (Fin n) →
    Option (Bool × ℕ × (ℕ × List (Fin n)) × (ℕ × List (Fin n)))
  | _, _, [], _ => none
  | 0, i, B, look =>
    let flat := B.flatten
    summarizeScan n (scanPrefix n flat.length i (flat ++ look.take (n - 1)))
  | d + 1, i, B, look =>
    if B.length ≤ 1 then
      let flat := B.flatten
      summarizeScan n (scanPrefix n flat.length i (flat ++ look.take (n - 1)))
    else
      let m := B.length / 2
      let B₁ := B.take m
      let B₂ := B.drop m
      combineScan n
        (treeScanBlocks n d i B₁ ((B₂.flatten ++ look.take (n - 1)).take (n - 1)))
        (treeScanBlocks n d (i + (B₁.map List.length).sum) B₂ look)

theorem treeScanBlocks_def (n d i : ℕ) (B : List (List (Fin n))) (look : List (Fin n)) :
    treeScanBlocks n d i B look = match d, B with
      | _, [] => none
      | 0, _ :: _ =>
        let flat := B.flatten
        summarizeScan n (scanPrefix n flat.length i (flat ++ look.take (n - 1)))
      | d' + 1, _ :: _ =>
        if B.length ≤ 1 then
          let flat := B.flatten
          summarizeScan n (scanPrefix n flat.length i (flat ++ look.take (n - 1)))
        else
          let m := B.length / 2
          let B₁ := B.take m
          let B₂ := B.drop m
          combineScan n
            (treeScanBlocks n d' i B₁ ((B₂.flatten ++ look.take (n - 1)).take (n - 1)))
            (treeScanBlocks n d' (i + (B₁.map List.length).sum) B₂ look) := by
  cases d <;> cases B <;> rfl

private theorem combineScan_assoc (n : ℕ)
    (s₁ s₂ s₃ : Option (Bool × ℕ × (ℕ × List (Fin n)) × (ℕ × List (Fin n)))) :
    combineScan n (combineScan n s₁ s₂) s₃ = combineScan n s₁ (combineScan n s₂ s₃) := by
  rcases s₁ with _ | ⟨v₁, c₁, f₁, l₁⟩ <;> rcases s₂ with _ | ⟨v₂, c₂, f₂, l₂⟩ <;>
    rcases s₃ with _ | ⟨v₃, c₃, f₃, l₃⟩ <;> try rfl
  simp only [combineScan, Nat.add_assoc, Option.some.injEq, Prod.mk.injEq, and_true]
  cases (decide (f₂.1 - l₁.1 = n - maxOverlap l₁.2 f₂.2)) <;>
    cases (decide (f₃.1 - l₂.1 = n - maxOverlap l₂.2 f₃.2)) <;>
    cases v₁ <;> cases v₂ <;> cases v₃ <;> rfl

private theorem summarizeScan_append (n : ℕ) (L₁ L₂ : List (ℕ × List (Fin n))) :
    summarizeScan n (L₁ ++ L₂) = combineScan n (summarizeScan n L₁) (summarizeScan n L₂) := by
  induction L₁ with
  | nil => rfl
  | cons x xs ih => simp [summarizeScan, ih, combineScan_assoc]

private theorem summarizeScan_eq_some_of_ne_nil (n : ℕ) :
    ∀ {L : List (ℕ × List (Fin n))} (hL : L ≠ []),
      summarizeScan n L = some (checkChainTight n L, L.length, L.head hL, L.getLast hL)
  | [], hL => absurd rfl hL
  | [_], _ => rfl
  | x :: y :: ys, _ => by
    rw [summarizeScan, summarizeScan_eq_some_of_ne_nil n (by simp : y :: ys ≠ [])]
    simp only [combineScan, checkChainTight, Bool.true_and, List.length_cons, List.head_cons,
      List.getLast_cons (by simp : y :: ys ≠ []), Option.some.injEq, Prod.mk.injEq, and_true]
    exact ⟨Bool.and_comm _ _, Nat.add_comm _ _⟩

private theorem take_append_take_of_le {α : Type*} {m r : ℕ} (hmr : m ≤ r) (a b : List α) :
    (a ++ b).take m = (a ++ b.take r).take m := by
  induction a generalizing m with
  | nil => simp [List.take_take, Nat.min_eq_left hmr]
  | cons _ _ ih =>
    cases m with
    | zero => rfl
    | succ k => simp [ih (by omega : k ≤ r)]

private theorem take_cons_append_take {α : Type*} (n : ℕ) (x : α) (a b : List α) :
    (x :: (a ++ b)).take n = (x :: (a ++ b.take (n - 1))).take n := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [List.take_succ_cons, Nat.add_sub_cancel]
    exact congrArg (x :: ·) (take_append_take_of_le (le_refl m) a b)

private theorem scanPrefix_append {n : ℕ} (u v look : List (Fin n)) (i : ℕ) :
    scanPrefix n (u ++ v).length i (u ++ v ++ look) =
      scanPrefix n u.length i (u ++ (v ++ look).take (n - 1)) ++
        scanPrefix n v.length (i + u.length) (v ++ look) := by
  induction u generalizing i with
  | nil => simp [scanPrefix]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, scanPrefix,
      show i + (xs.length + 1) = (i + 1) + xs.length by omega]
    have hwin : (x :: (xs ++ (v ++ look))).take n =
        (x :: (xs ++ (v ++ look).take (n - 1))).take n :=
      take_cons_append_take n x xs (v ++ look)
    simp only [List.append_assoc] at ih ⊢
    rw [hwin, ih (i + 1)]
    split_ifs <;> rfl

private theorem treeScanBlocks_eq (n : ℕ) :
    ∀ (d i : ℕ) (B : List (List (Fin n))) (look : List (Fin n)),
      treeScanBlocks n d i B look =
        summarizeScan n (scanPrefix n B.flatten.length i (B.flatten ++ look.take (n - 1)))
  | _, _, [], _ => by simp [treeScanBlocks, scanPrefix, summarizeScan]
  | 0, _, _ :: _, _ => rfl
  | d + 1, i, b :: bs, look => by
    simp only [treeScanBlocks]; split_ifs with hle
    · rfl
    · set B := b :: bs
      set m := B.length / 2
      have hcat : B.flatten = (B.take m).flatten ++ (B.drop m).flatten := by
        rw [← List.flatten_append, List.take_append_drop]
      rw [treeScanBlocks_eq n d i (B.take m), treeScanBlocks_eq n d _ (B.drop m),
        List.take_take, Nat.min_self, ← List.length_flatten, ← summarizeScan_append,
        ← scanPrefix_append, ← hcat]

private theorem mem_scanPrefix_self {n : ℕ} (i : ℕ) (u : List (Fin n)) (pair : ℕ × List (Fin n)) :
    pair ∈ scanPrefix n u.length i u ↔
      ∃ k < u.length, pair.1 = i + k ∧ pair.2 = (u.drop k).take n ∧
        pair.2.length = n ∧ pair.2.Nodup := by
  induction u generalizing i with
  | nil => simp [scanPrefix]
  | cons x xs ih =>
    simp only [List.length_cons, scanPrefix]; split_ifs with hwin
    · rw [List.mem_cons, ih (i + 1)]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨k, hk, h1, h2, h3, h4⟩)
        · exact ⟨0, by simp, by omega, rfl, hwin.1, hwin.2⟩
        · exact ⟨k + 1, by simp [hk], by omega, h2, h3, h4⟩
      · rintro ⟨_ | k, hk, h1, h2, h3, h4⟩
        · exact Or.inl (Prod.ext (by omega) h2)
        · exact Or.inr ⟨k, by simpa using hk, by omega, h2, h3, h4⟩
    · rw [ih (i + 1)]
      refine ⟨fun ⟨k, hk, h1, h2, h3, h4⟩ ↦ ⟨k + 1, by simp [hk], by omega, h2, h3, h4⟩, ?_⟩
      rintro ⟨_ | k, hk, h1, h2, h3, h4⟩
      · exact absurd ⟨h2 ▸ h3, h2 ▸ h4⟩ hwin
      · exact ⟨k, by simpa using hk, by omega, h2, h3, h4⟩

private theorem scanPrefix_fst_ge_and_pairwise {n : ℕ} (i : ℕ) (u : List (Fin n)) :
    (∀ a ∈ scanPrefix n u.length i u, i ≤ a.1) ∧
    (scanPrefix n u.length i u).Pairwise (fun a b ↦ a.1 < b.1) := by
  induction u generalizing i with
  | nil => simp [scanPrefix]
  | cons _ _ ih =>
    obtain ⟨hge, hpw⟩ := ih (i + 1)
    simp only [List.length_cons, scanPrefix]; split_ifs
    · refine ⟨fun a ha ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ by have := hge b hb; omega, hpw⟩⟩
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_refl i
      · have := hge a hmem; omega
    · exact ⟨fun a ha ↦ by have := hge a ha; omega, hpw⟩

private theorem mem_scanPermPos_iff {n : ℕ} (hn : 0 < n) {w : List (Fin n)} {j : ℕ}
    {p : List (Fin n)} :
    (j, p) ∈ scanPermPos n w ↔ j ≤ w.length ∧ p <+: w.drop j ∧ IsPermList p := by
  rw [scanPermPos, mem_scanPrefix_self]
  refine ⟨?_, fun ⟨_, hpref, hp⟩ ↦ ?_⟩
  · rintro ⟨k, hk, rfl, rfl, hlen, hnd⟩
    simp only [Nat.zero_add]
    exact ⟨Nat.le_of_lt hk, List.take_prefix _ _,
      (isPermList_iff _).mpr ⟨hnd, hlen.trans (Fintype.card_fin n).symm⟩⟩
  · have hplen := hp.length_fin
    have hj_lt : j < w.length := by
      have hle := hpref.length_le; rw [List.length_drop, hplen] at hle; omega
    have htake : (w.drop j).take n = p := by
      rcases hpref with ⟨_, ht⟩; rw [← ht]; simp [hplen]
    exact ⟨j, hj_lt, by omega, htake.symm, hplen, hp.nodup⟩

private theorem orderedPerms_map_firstPos_eq_scanPermPos {n : ℕ} (hn : 0 < n) {w : List (Fin n)}
    (hw : IsSuperpermutation w) (hlen : (scanPermPos n w).length = n !) :
    (orderedPerms n w).map (fun p ↦ (firstPos w p, p)) = scanPermPos n w := by
  set M := (orderedPerms n w).map (fun p ↦ (firstPos w p, p))
  set L := scanPermPos n w
  have hM_nd : M.Nodup := (orderedPerms_nodup n w).map fun _ _ h ↦ (Prod.mk.inj h).2
  have hL_pw : L.Pairwise (fun a b ↦ a.1 < b.1) := (scanPrefix_fst_ge_and_pairwise 0 w).2
  have hL_nd : L.Nodup := hL_pw.imp fun h he ↦ Nat.ne_of_lt h (congrArg Prod.fst he)
  have hsub : ∀ x ∈ M, x ∈ L := by
    intro x hx; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    obtain ⟨hperm, hinf⟩ := mem_orderedPerms_iff.mp hp
    exact (mem_scanPermPos_iff hn).mpr ⟨firstPos_le_length w p, prefix_drop_firstPos hinf, hperm⟩
  have hfin : M.toFinset = L.toFinset := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
    (by rw [List.toFinset_card_of_nodup hL_nd, List.toFinset_card_of_nodup hM_nd,
      List.length_map, length_orderedPerms hw, hlen])
  have hperm : M ~ L := (List.perm_ext_iff_of_nodup hM_nd hL_nd).mpr fun x ↦ by
    rw [← List.mem_toFinset, hfin, List.mem_toFinset]
  exact eq_of_perm_of_pairwise_lt (f := Prod.fst) hperm
    (List.pairwise_map.mpr (orderedPerms_pairwise_firstPos n w)) hL_pw

private theorem isChain_of_checkChainTight {n : ℕ} {w : List (Fin n)} :
    ∀ {P : List (List (Fin n))},
      checkChainTight n (P.map fun p ↦ (firstPos w p, p)) = true →
      P.IsChain (fun a b ↦ firstPos w b - firstPos w a = n - maxOverlap a b)
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h => by
    simp only [List.map_cons, checkChainTight, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons_cons h.1 (isChain_of_checkChainTight h.2)

/-- Soundness of `treeScanBlocks`: if `treeScanBlocks n d 0 B []` returns
`some (true, n !, (0, firstPerm), (B.flatten.length - n, lastPerm))` for a superpermutation
`B.flatten` (`0 < n`), then every permutation of `Fin n` occurs with multiplicity `1`, `B.flatten`
is overlap-tight, and `orderedPerms n B.flatten` starts at `firstPerm` and ends at `lastPerm`. -/
theorem treeScanBlocks_sound {n d : ℕ} (hn : 0 < n) {B : List (List (Fin n))}
    {firstPerm lastPerm : List (Fin n)} (hw : IsSuperpermutation B.flatten)
    (hscan : treeScanBlocks n d 0 B [] =
      some (true, n !, (0, firstPerm), (B.flatten.length - n, lastPerm))) :
    (∀ p : List (Fin n), IsPermList p → countSubword B.flatten p = 1) ∧
    IsOverlapTight B.flatten ∧
    (∀ h : orderedPerms n B.flatten ≠ [], (orderedPerms n B.flatten).head h = firstPerm) ∧
    (∀ h : orderedPerms n B.flatten ≠ [], (orderedPerms n B.flatten).getLast h = lastPerm) := by
  set w := B.flatten
  have hsum : summarizeScan n (scanPermPos n w) =
      some (true, n !, (0, firstPerm), (w.length - n, lastPerm)) := by
    have h0 := hscan; rw [treeScanBlocks_eq] at h0
    simpa [scanPermPos, w] using h0
  have hL_ne : scanPermPos n w ≠ [] := fun hnil ↦ by simp [hnil, summarizeScan] at hsum
  rw [summarizeScan_eq_some_of_ne_nil n hL_ne] at hsum
  simp only [Option.some.injEq, Prod.mk.injEq] at hsum
  obtain ⟨hch, hlen, hhead, hlast⟩ := hsum
  have hML := orderedPerms_map_firstPos_eq_scanPermPos hn hw hlen
  have hcnt : ∀ p : List (Fin n), IsPermList p → countSubword w p = 1 := fun p hp ↦
    (countSubword_eq_one_iff w p).mpr ⟨hw.infix hp, fun j hj hjp ↦ by
      have hm : (j, p) ∈ (orderedPerms n w).map (fun q ↦ (firstPos w q, q)) := by
        rw [hML]; exact (mem_scanPermPos_iff hn).mpr ⟨hj, hjp, hp⟩
      rcases List.mem_map.mp hm with ⟨_, _, hq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq; rfl⟩
  have hhd_pair : ∀ h : orderedPerms n w ≠ [],
      (firstPos w ((orderedPerms n w).head h), (orderedPerms n w).head h) = (0, firstPerm) :=
    fun h ↦ Option.some.inj <| by
      have h0 := congrArg List.head? hML
      rwa [List.head?_map, List.head?_eq_some_head h, Option.map_some,
        List.head?_eq_some_head hL_ne, hhead] at h0
  have hlast_pair : ∀ h : orderedPerms n w ≠ [],
      (firstPos w ((orderedPerms n w).getLast h), (orderedPerms n w).getLast h) =
        (w.length - n, lastPerm) :=
    fun h ↦ Option.some.inj <| by
      have h0 := congrArg List.getLast? hML
      rwa [List.getLast?_map, List.getLast?_eq_some_getLast h, Option.map_some,
        List.getLast?_eq_some_getLast hL_ne, hlast] at h0
  refine ⟨hcnt, (isOverlapTight_iff w).mpr ⟨hw, fun h ↦ ⟨(Prod.mk.inj (hhd_pair h)).1,
      (Prod.mk.inj (hlast_pair h)).1, isChain_of_checkChainTight (hML ▸ hch)⟩⟩,
    fun h ↦ (Prod.mk.inj (hhd_pair h)).2, fun h ↦ (Prod.mk.inj (hlast_pair h)).2⟩

end Papers.arxiv_1408_5108
