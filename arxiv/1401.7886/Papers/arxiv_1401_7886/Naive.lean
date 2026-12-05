module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guyslain Naves, Arnaud Spiwack, "Balancing
   lists: a proof pearl", arXiv:1401.7886, https://arxiv.org/abs/1401.7886. Original paper
   copyright (c) 2014 Guyslain Naves and Arnaud Spiwack, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_7886.Tree

/-!
# Section 2: The Initial Balancing Algorithm with Explicit Invariants

Formalization of the initial OCaml algorithm of Guyslain Naves and Arnaud Spiwack,
*Balancing lists: a proof pearl* (`arXiv:1401.7886`, Section 2, lines 66–145).

In Section 2, trees and labels are stored in a single list of `TreeOrElt α` values, and `pass`
uses a partial match (`assert false`) relying on the invariants that the list has length
`2 ^ k - 1` and alternates trees of uniform full-tree height index with single elements. We model
the partiality explicitly via `Option` (`none` for `assert false`) and prove that `balance`
never fails, preserves infix order, and constructs a full binary tree of optimal height.

## Main definitions

- `Papers.arxiv_1401_7886.TreeOrElt`: sum of elements and binary trees (`tree_or_elt`).
- `Papers.arxiv_1401_7886.Naive.join`, `Naive.pass`, `Naive.loop`: alternating-list pairing
  and iteration (Section 2, lines 99–108).
- `Papers.arxiv_1401_7886.Naive.pow2`, `Naive.pad`, `Naive.complete`, `Naive.balance`:
  padding an arbitrary list to length `2 ^ k - 1` and balancing it (Section 2, lines 122–140).
- `Papers.arxiv_1401_7886.Naive.flatten` and `Naive.IsAltNonempty`: infix traversal and
  alternation invariant for alternating lists.

## Main results

- `Papers.arxiv_1401_7886.Naive.pass_spec`: `pass` maps an alternating list of length
  `2 ^ (k + 2) - 1` and tree height index `h` to one of length `2 ^ (k + 1) - 1` and height
  index `h + 1`, preserving `flatten`.
- `Papers.arxiv_1401_7886.Naive.loop_spec_succ`: `loop` reduces any alternating list of length
  `2 ^ (k + 1) - 1` to a single full tree without failing.
- `Papers.arxiv_1401_7886.Naive.complete_spec_of_ne_nil`: `complete l` produces an alternating
  list of length `2 ^ (Nat.log 2 l.length + 1) - 1` on nonempty lists with trees of height index
  `1` and `flatten (complete l) = l`.
- `Papers.arxiv_1401_7886.Naive.balance_spec`: `Naive.balance l` always succeeds with a full
  binary tree of optimal height whose infix traversal is `l`.
-/

public section

namespace Papers.arxiv_1401_7886

universe u

/-- Sum type holding either a single label or a binary tree (`type α tree_or_elt`, Section 2,
lines 79–81). -/
inductive TreeOrElt (α : Type u) where
  /-- A single label (`Elt of α`). -/
  | elt : α → TreeOrElt α
  /-- A binary tree (`Tree of α tree`). -/
  | tree : BinaryTree α → TreeOrElt α

namespace Naive

variable {α : Type u}

/-- Combine two trees and a root label into a `TreeOrElt.tree` (`join`, Section 2, line 99). -/
def join (left : BinaryTree α) (node : α) (right : BinaryTree α) : TreeOrElt α :=
  .tree (.node node left right)

/-- Single pairing pass over an alternating list (`pass`, Section 2, lines 100–104).

Returns `none` on inputs where the OCaml implementation raises `assert false`. -/
def pass : List (TreeOrElt α) → Option (List (TreeOrElt α))
  | .tree left :: .elt root :: .tree right :: .elt e :: others =>
      (pass others).map fun rest ↦ join left root right :: .elt e :: rest
  | [.tree left, .elt root, .tree right] =>
      some [join left root right]
  | _ => none

/-- Every successful call `pass xs = some ys` satisfies `2 * ys.length + 1 = xs.length`. -/
theorem two_mul_length_add_one_of_pass_eq_some :
    ∀ {xs ys : List (TreeOrElt α)}, pass xs = some ys → 2 * ys.length + 1 = xs.length
  | .tree l :: .elt r :: .tree r' :: .elt e :: others, ys, h => by
      simp only [pass, Option.map_eq_some_iff] at h
      rcases h with ⟨rest, hrest, rfl⟩
      have ih := two_mul_length_add_one_of_pass_eq_some hrest
      simp only [List.length_cons]
      omega
  | [.tree l, .elt r, .tree r'], ys, h => by
      simp only [pass, Option.some.injEq] at h
      subst h
      rfl
  | [], _, h => by simp [pass] at h
  | [_], _, h => by simp [pass] at h
  | [_, _], _, h => by simp [pass] at h
  | [.elt _, _, _], _, h => by simp [pass] at h
  | [.tree _, .tree _, _], _, h => by simp [pass] at h
  | [.tree _, .elt _, .elt _], _, h => by simp [pass] at h
  | .elt _ :: _ :: _ :: _ :: _, _, h => by simp [pass] at h
  | .tree _ :: .tree _ :: _ :: _ :: _, _, h => by simp [pass] at h
  | .tree _ :: .elt _ :: .elt _ :: _ :: _, _, h => by simp [pass] at h
  | .tree _ :: .elt _ :: .tree _ :: .tree _ :: _, _, h => by simp [pass] at h

/-- Every successful call `pass xs = some ys` strictly decreases list length. -/
theorem length_lt_of_pass_eq_some {xs ys : List (TreeOrElt α)} (h : pass xs = some ys) :
    ys.length < xs.length := by
  have hlen := two_mul_length_add_one_of_pass_eq_some h
  omega

/-- Iteratively pair trees in an alternating list until a single tree remains (`loop`,
Section 2, lines 105–108). -/
def loop : List (TreeOrElt α) → Option (BinaryTree α)
  | [] => some .nil
  | [.tree t] => some t
  | xs =>
      match h : pass xs with
      | none => none
      | some ys =>
          have : ys.length < xs.length := length_lt_of_pass_eq_some h
          loop ys
termination_by xs => xs.length

/-- `loop` returns `some .nil` on the empty list. -/
@[simp] theorem loop_nil : loop ([] : List (TreeOrElt α)) = some .nil := by
  rw [loop]

/-- `loop` returns `some t` on a singleton tree list. -/
@[simp] theorem loop_singleton_tree (t : BinaryTree α) : loop [.tree t] = some t := by
  rw [loop]

/-- Helper computing the least `2 ^ r * i > n` (`pow2`, Section 2, line 124). -/
def pow2 (n i : ℕ) : ℕ :=
  if 0 < i ∧ i ≤ n then pow2 n (2 * i) else i
termination_by n + 1 - i
decreasing_by omega

/-- Evaluating `pow2 n (2 ^ r)` gives `2 ^ r` if `n < 2 ^ r`, and `2 ^ (Nat.log 2 n + 1)`
otherwise. -/
theorem pow2_two_pow (n r : ℕ) :
    pow2 n (2 ^ r) = if n < 2 ^ r then 2 ^ r else 2 ^ (Nat.log 2 n + 1) := by
  rw [pow2]
  have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
  split_ifs with hcond hlt
  · omega
  · have hmul : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]
    rw [hmul, pow2_two_pow n (r + 1)]
    split_ifs with hlt'
    · have hne : n ≠ 0 := by omega
      have hlog_ge : r ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hcond.2
      have hlog_lt : Nat.log 2 n < r + 1 := Nat.log_lt_of_lt_pow hne hlt'
      have hlog : Nat.log 2 n = r := by omega
      rw [hlog]
    · rfl
  · rfl
  · omega
termination_by n + 1 - 2 ^ r
decreasing_by
  have : 0 < 2 ^ r := Nat.two_pow_pos r
  have : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]
  omega

/-- `pow2 n 1` computes `1` for `n = 0` and `2 ^ (Nat.log 2 n + 1)` for `n ≥ 1`. -/
theorem pow2_one (n : ℕ) :
    pow2 n 1 = if n = 0 then 1 else 2 ^ (Nat.log 2 n + 1) := by
  have h := pow2_two_pow n 0
  simp only [pow_zero] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · have hnot : ¬n < 1 := by omega
    simp only [hnot, hn, ↓reduceIte]

/-- Pad a list of labels into an alternating list by inserting `missing` leaves before promoting
remaining odd-position labels into singleton trees (`pad`, Section 2, lines 126–131). -/
def pad : ℕ → List α → List (TreeOrElt α)
  | m + 1, head :: tail => .tree .nil :: .elt head :: pad m tail
  | 0, odd :: even :: others => join .nil odd .nil :: .elt even :: pad 0 others
  | 0, [single] => [join .nil single .nil]
  | _, [] => []

/-- Turn an arbitrary list of labels into an alternating list of length `2 ^ k - 1` (`complete`,
Section 2, lines 122–133). -/
def complete (l : List α) : List (TreeOrElt α) :=
  let n := l.length
  let missing := pow2 n 1 - n - 1
  pad missing l

/-- Initial balancing algorithm (`balance`, Section 2, line 140). -/
def balance (l : List α) : Option (BinaryTree α) :=
  loop (complete l)

/-- Infix flattening of a `List (TreeOrElt α)` into its underlying list of labels. -/
def flatten : List (TreeOrElt α) → List α
  | [] => []
  | .elt x :: xs => x :: flatten xs
  | .tree t :: xs => toList t ++ flatten xs

/-- `flatten` of the empty list is empty. -/
@[simp] theorem flatten_nil : flatten ([] : List (TreeOrElt α)) = [] := by rfl

/-- `flatten` prepends an `elt` label. -/
@[simp] theorem flatten_cons_elt (x : α) (xs : List (TreeOrElt α)) :
    flatten (.elt x :: xs) = x :: flatten xs := by rfl

/-- `flatten` prepends the infix traversal of a `tree`. -/
@[simp] theorem flatten_cons_tree (t : BinaryTree α) (xs : List (TreeOrElt α)) :
    flatten (.tree t :: xs) = toList t ++ flatten xs := by rfl

/-- Invariant for a nonempty alternating list of trees (each satisfying `IsFullAt h`) at odd
1-based positions and labels at even 1-based positions (Section 2, line 70). -/
inductive IsAltNonempty (h : ℕ) : List (TreeOrElt α) → Prop where
  /-- A singleton alternating list consists of a single tree full at height index `h`. -/
  | single {t : BinaryTree α} : IsFullAt h t → IsAltNonempty h [.tree t]
  /-- Prepending a tree full at height index `h` and a label preserves alternation. -/
  | cons {t : BinaryTree α} {x : α} {xs : List (TreeOrElt α)} :
      IsFullAt h t → IsAltNonempty h xs → IsAltNonempty h (.tree t :: .elt x :: xs)

/-- Length-4-step specification of `pass`: on any alternating list of length `4 * m + 3` and
height index `h`, `pass` succeeds and produces an alternating list of length `2 * m + 1` and
height index `h + 1` with the same `flatten`. -/
theorem pass_spec_aux (h : ℕ) :
    ∀ (m : ℕ) {xs : List (TreeOrElt α)},
      IsAltNonempty h xs → xs.length = 4 * m + 3 →
      ∃ ys, pass xs = some ys ∧ IsAltNonempty (h + 1) ys ∧
        ys.length = 2 * m + 1 ∧ flatten ys = flatten xs
  | 0, xs, halt, hlen => by
      cases halt with
      | single _ => simp at hlen
      | @cons t₁ x _ ht₁ halt₁ =>
        cases halt₁ with
        | @single t₂ ht₂ =>
          refine ⟨[join t₁ x t₂], rfl, .single (.node ht₁ ht₂), rfl, ?_⟩
          simp [join, List.append_assoc]
        | cons _ halt₂ =>
          cases halt₂ <;> simp at hlen
  | m + 1, xs, halt, hlen => by
      cases halt with
      | single _ => simp at hlen
      | @cons t₁ x _ ht₁ halt₁ =>
        cases halt₁ with
        | single _ => simp at hlen
        | @cons t₂ e rest ht₂ halt₂ =>
          have hlen' : rest.length = 4 * m + 3 := by
            simp only [List.length_cons] at hlen
            omega
          rcases pass_spec_aux h m halt₂ hlen' with ⟨ys, hpass, hys_alt, hys_len, hys_flat⟩
          refine ⟨join t₁ x t₂ :: .elt e :: ys, ?_, .cons (.node ht₁ ht₂) hys_alt, ?_, ?_⟩
          · simp [pass, hpass]
          · simp only [List.length_cons, hys_len]
            omega
          · simp [join, hys_flat, List.append_assoc]

/-- Arithmetic identity from Section 2 (line 113): `2 ^ (k + 2) - 1 = 4 * (2 ^ k - 1) + 3`. -/
theorem two_pow_add_two_sub_one (k : ℕ) :
    2 ^ (k + 2) - 1 = 4 * (2 ^ k - 1) + 3 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [pow_succ, pow_succ]
  omega

/-- Specification of `pass` (Section 2, lines 94 and 113): an alternating list of length
`2 ^ (k + 2) - 1` and height index `h` is reduced to one of length `2 ^ (k + 1) - 1` and
height index `h + 1`, preserving `flatten`. -/
theorem pass_spec {h k : ℕ} {xs : List (TreeOrElt α)}
    (halt : IsAltNonempty h xs) (hlen : xs.length = 2 ^ (k + 2) - 1) :
    ∃ ys, pass xs = some ys ∧ IsAltNonempty (h + 1) ys ∧
      ys.length = 2 ^ (k + 1) - 1 ∧ flatten ys = flatten xs := by
  have hlen' : xs.length = 4 * (2 ^ k - 1) + 3 := by
    rw [hlen, two_pow_add_two_sub_one]
  rcases pass_spec_aux h (2 ^ k - 1) halt hlen' with ⟨ys, hpass, hys_alt, hys_len, hys_flat⟩
  refine ⟨ys, hpass, hys_alt, ?_, hys_flat⟩
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [hys_len, pow_succ]
  omega

/-- Specification of `loop` on nonempty alternating lists of length `2 ^ (k + 1) - 1`
(Section 2, line 94). -/
theorem loop_spec_succ :
    ∀ (k h : ℕ) {xs : List (TreeOrElt α)},
      IsAltNonempty h xs → xs.length = 2 ^ (k + 1) - 1 →
      ∃ t, loop xs = some t ∧ IsFullAt (k + h) t ∧ toList t = flatten xs
  | 0, h, xs, halt, hlen => by
      cases halt with
      | single ht =>
        refine ⟨_, loop_singleton_tree _, ?_, ?_⟩
        · simpa using ht
        · simp
      | cons _ halt' =>
        cases halt' <;> simp at hlen
  | k + 1, h, xs, halt, hlen => by
      rcases pass_spec halt hlen with ⟨ys, hpass, hys_alt, hys_len, hys_flat⟩
      rcases loop_spec_succ k (h + 1) hys_alt hys_len with ⟨t, hloop, ht_full, ht_flat⟩
      have hloop_xs : loop xs = some t := by
        cases xs with
        | nil => simp [pass] at hpass
        | cons x rest =>
          cases rest with
          | nil =>
            cases x <;> simp [pass] at hpass
          | cons y rest' =>
            rw [loop]
            · split
              · next hnone => rw [hpass] at hnone; cases hnone
              · next ys' hsome =>
                  rw [hpass, Option.some.injEq] at hsome
                  subst hsome
                  exact hloop
            · intro hnil; cases hnil
            · intro t' hsing; cases hsing
      refine ⟨t, hloop_xs, ?_, ?_⟩
      · have heq : k + (h + 1) = k + 1 + h := by omega
        exact heq ▸ ht_full
      · rw [ht_flat, hys_flat]

private theorem pad_zero_spec :
    ∀ (q : ℕ) {l : List α}, l.length = 2 * q + 1 →
      IsAltNonempty 1 (pad 0 l) ∧ (pad 0 l).length = l.length ∧ flatten (pad 0 l) = l
  | 0, l, hlen => by
      cases l with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil =>
          refine ⟨.single (isFullAt_singleton a), rfl, ?_⟩
          simp [pad, join]
        | cons _ _ => simp at hlen
  | q + 1, l, hlen => by
      cases l with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hlen
        | cons b others =>
          have hlen' : others.length = 2 * q + 1 := by
            simp only [List.length_cons] at hlen
            omega
          rcases pad_zero_spec q hlen' with ⟨halt, hplen, hflat⟩
          refine ⟨.cons (isFullAt_singleton a) halt, ?_, ?_⟩
          · simp [pad, hplen]
          · simp [pad, join, hflat]

private theorem pad_spec :
    ∀ (m : ℕ) {l : List α}, m < l.length → (l.length - m) % 2 = 1 →
      IsAltNonempty 1 (pad m l) ∧ (pad m l).length = l.length + m ∧ flatten (pad m l) = l
  | 0, l, hlt, hodd => by
      have hlen : l.length = 2 * (l.length / 2) + 1 := by omega
      rcases pad_zero_spec (l.length / 2) hlen with ⟨halt, hplen, hflat⟩
      exact ⟨halt, by simpa using hplen, hflat⟩
  | m + 1, l, hlt, hodd => by
      cases l with
      | nil => simp at hlt
      | cons head tail =>
        have hlt' : m < tail.length := by
          simp only [List.length_cons] at hlt
          omega
        have hodd' : (tail.length - m) % 2 = 1 := by
          simp only [List.length_cons] at hodd
          omega
        rcases pad_spec m hlt' hodd' with ⟨halt, hplen, hflat⟩
        refine ⟨.cons .leaf1 halt, ?_, ?_⟩
        · simp only [pad, List.length_cons, hplen]
          omega
        · simp [pad, hflat]

/-- Specification of `complete` on nonempty lists (Section 2, lines 117–133): `complete l` is
an alternating list of length `2 ^ (Nat.log 2 l.length + 1) - 1`, all trees satisfy
`IsFullAt 1`, and `flatten (complete l) = l`. -/
theorem complete_spec_of_ne_nil {l : List α} (hne : l ≠ []) :
    IsAltNonempty 1 (complete l) ∧
      (complete l).length = 2 ^ (Nat.log 2 l.length + 1) - 1 ∧
      flatten (complete l) = l := by
  have hn_pos : 0 < l.length := List.length_pos_iff.mpr hne
  have hn_ne : l.length ≠ 0 := by omega
  set k := Nat.log 2 l.length
  have hlo : 2 ^ k ≤ l.length := Nat.pow_log_le_self 2 hn_ne
  have hhi : l.length < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) l.length
  have hpow2 : pow2 l.length 1 = 2 ^ (k + 1) := by
    rw [pow2_one]
    simp only [hn_ne, ↓reduceIte]
    rfl
  have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hm_lt : 2 ^ (k + 1) - l.length - 1 < l.length := by omega
  have hodd : (l.length - (2 ^ (k + 1) - l.length - 1)) % 2 = 1 := by omega
  have hspec := pad_spec (2 ^ (k + 1) - l.length - 1) hm_lt hodd
  dsimp only [complete]
  rw [hpow2]
  refine ⟨hspec.1, ?_, hspec.2.2⟩
  rw [hspec.2.1]
  omega

/-- `complete` maps the empty list to the empty alternating list. -/
@[simp] theorem complete_nil : complete ([] : List α) = [] := by
  simp [complete, pow2_one, pad]

/-- Full correctness of the Section 2 balancing algorithm (`Naive.balance`): it never hits
`assert false`, preserves the infix order `toList t = l`, and produces a full binary tree of
optimal height `0` (for `l = []`) or `Nat.log 2 l.length + 1` (for `l ≠ []`). -/
theorem balance_spec (l : List α) :
    ∃ t, balance l = some t ∧ toList t = l ∧
      IsFullAt (if l = [] then 0 else Nat.log 2 l.length + 1) t ∧
      t.height = if l = [] then 0 else Nat.log 2 l.length + 1 := by
  by_cases hne : l = []
  · subst hne
    refine ⟨.nil, ?_, toList_nil, .leaf0, rfl⟩
    simp [balance]
  · rcases complete_spec_of_ne_nil hne with ⟨halt, hlen, hflat⟩
    rcases loop_spec_succ (Nat.log 2 l.length) 1 halt hlen with ⟨t, hloop, hfull, hto⟩
    rw [hflat] at hto
    have hnum : t.numNodes = l.length := by
      rw [← length_toList, hto]
    have hnum_ne : t.numNodes ≠ 0 := by
      rw [hnum]
      exact (List.length_pos_iff.mpr hne).ne'
    have hfull' : IsFullAt (Nat.log 2 t.numNodes + 1) t := by
      rw [hnum]
      exact hfull
    have hht : t.height = Nat.log 2 l.length + 1 := by
      rw [← hnum]
      exact height_eq_of_isFullAt_log_add_one hnum_ne hfull'
    refine ⟨t, hloop, hto, ?_, ?_⟩
    · simp only [hne, ↓reduceIte]
      exact hfull
    · simp only [hne, ↓reduceIte]
      exact hht

end Naive

end Papers.arxiv_1401_7886

end
