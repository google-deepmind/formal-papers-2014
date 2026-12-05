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

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Superpermutation Definitions, Ashlock–Tillotson Bound, and Certified Subword Checker

Core definitions for Robin Houston, *Tackling the Minimal Superpermutation Problem*
(`arXiv:1408.5108v1`, `866.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `IsPermList`, `permEquivPermList`: duplicate-free lists of length `Fintype.card α` representing
  permutations of a finite alphabet `α`, and their equivalence with `Equiv.Perm (Fin n)`.
- `IsSuperpermutation`: strings containing every permutation list of `α` as a contiguous infix,
  together with relabelling and reversal invariance.
- `ashlockTillotsonBound`, `AshlockTillotsonConjecture`: the factorial sum
  `∑ i ∈ Finset.Icc 1 n, i !` and the Ashlock–Tillotson minimal-length conjecture.
- `encodeFinList`, `NatBST`, `buildWindowBST`, `allPermsInBSTAux`,
  `isSuperpermutation_of_allPermsInBST`, `BitTrie`, `buildBitTrieBlocks`,
  `isSuperpermutation_of_allPermsBitTrie`: certified base-`n` binary search tree and fixed-depth
  binary radix trie verifiers for superpermutations on `Fin n`.

## Source correspondence

- `866.tex` Section 1 (`section:msp`), L20: `IsPermList`, `permEquivPermList`,
  `IsSuperpermutation`, `ashlockTillotsonBound`, `AshlockTillotsonConjecture`.
- `866.tex` Section 1 (`section:msp`) and Section 3 (`section:short`), L20, L67–70:
  `isSuperpermutation_of_allPermsInBST`, `isSuperpermutation_of_allPermsBitTrie` (certified
  finite-alphabet superpermutation verification).
-/

public section

namespace Papers.arxiv_1408_5108

open scoped List Nat

/-! ### 1. Permutations and Superpermutations -/

/-- A list `p : List α` represents a permutation of a finite alphabet `α` when it is
duplicate-free and has length `Fintype.card α`. -/
def IsPermList {α : Type*} [Fintype α] (p : List α) : Prop :=
  p.Nodup ∧ p.length = Fintype.card α

theorem isPermList_def {α : Type*} [Fintype α] :
    (IsPermList : List α → Prop) = fun p ↦ p.Nodup ∧ p.length = Fintype.card α := by rfl

@[simp] theorem isPermList_iff {α : Type*} [Fintype α] (p : List α) :
    IsPermList p ↔ p.Nodup ∧ p.length = Fintype.card α := Iff.rfl

/-- Every permutation list is duplicate-free. -/
theorem IsPermList.nodup {α : Type*} [Fintype α] {p : List α} (hp : IsPermList p) : p.Nodup :=
  hp.1

/-- Every permutation list on `α` has length `Fintype.card α`. -/
theorem IsPermList.length_eq {α : Type*} [Fintype α] {p : List α} (hp : IsPermList p) :
    p.length = Fintype.card α := hp.2

/-- Every permutation list on `Fin n` has length `n`. -/
theorem IsPermList.length_fin {n : ℕ} {p : List (Fin n)} (hp : IsPermList p) : p.length = n := by
  simpa [Fintype.card_fin] using hp.2

/-- On `Fin n`, permutation lists are precisely permutations of `List.finRange n`. -/
theorem isPermList_fin_iff_perm {n : ℕ} {p : List (Fin n)} :
    IsPermList p ↔ p ~ List.finRange n := by
  refine ⟨fun ⟨hn, hl⟩ ↦ ?_, fun hp ↦ ⟨hp.nodup_iff.mpr (List.nodup_finRange n),
    by rw [hp.length_eq, List.length_finRange, Fintype.card_fin]⟩⟩
  have hcard : p.toFinset.card = Fintype.card (Fin n) := by
    rw [List.toFinset_card_of_nodup hn, hl, Fintype.card_fin]
  refine (List.perm_ext_iff_of_nodup hn (List.nodup_finRange n)).2 fun x ↦ ?_
  simp [← List.mem_toFinset, Finset.eq_univ_of_card p.toFinset hcard]

/-- Mapping a permutation list along an equivalence of finite alphabets yields a permutation
list. -/
theorem IsPermList.map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {p : List α} (hp : IsPermList p) : IsPermList (p.map e) :=
  ⟨hp.1.map e.injective, by simp [hp.2, Fintype.card_congr e]⟩

/-- Mapping along an equivalence of finite alphabets preserves `IsPermList`. -/
theorem isPermList_map_equiv_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {p : List α} : IsPermList (p.map e) ↔ IsPermList p :=
  ⟨fun h ↦ by simpa [List.map_map] using h.map_equiv e.symm, fun h ↦ h.map_equiv e⟩

/-- Reversing a permutation list yields a permutation list. -/
theorem IsPermList.reverse {α : Type*} [Fintype α] {p : List α}
    (hp : IsPermList p) : IsPermList p.reverse :=
  ⟨List.nodup_reverse.mpr hp.1, by simp [hp.2]⟩

/-- List reversal preserves `IsPermList`. -/
theorem isPermList_reverse_iff {α : Type*} [Fintype α] {p : List α} :
    IsPermList p.reverse ↔ IsPermList p :=
  ⟨fun h ↦ by simpa using h.reverse, IsPermList.reverse⟩

/-- Equivalence between permutations `Equiv.Perm (Fin n)` and permutation lists on `Fin n`. -/
noncomputable def permEquivPermList (n : ℕ) :
    Equiv.Perm (Fin n) ≃ { p : List (Fin n) // IsPermList p } where
  toFun σ := ⟨List.ofFn σ, List.nodup_ofFn.mpr σ.injective, by simp⟩
  invFun p :=
    have hinj : Function.Injective (fun i : Fin n ↦ p.1[i.val]'(i.isLt.trans_eq
        (p.2.2.trans (Fintype.card_fin n)).symm)) :=
      fun i j hij ↦ Fin.ext (p.2.1.getElem_inj_iff.mp hij)
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  left_inv σ := by ext i; simp
  right_inv p := Subtype.ext (List.ext_getElem (by simp [p.2.2]) fun _ _ _ ↦ by simp)

@[simp] theorem permEquivPermList_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permEquivPermList n σ).1 = List.ofFn σ := by rfl

@[simp] theorem permEquivPermList_symm_apply (n : ℕ)
    (p : { p : List (Fin n) // IsPermList p }) (i : Fin n) :
    (permEquivPermList n).symm p i =
      p.1[i.val]'(i.isLt.trans_eq
        (((isPermList_iff p.1).mp p.2).2.trans (Fintype.card_fin n)).symm) := by rfl

/-- A word `w : List α` is a superpermutation of `α` if every permutation list of `α` occurs as a
contiguous infix of `w`. -/
def IsSuperpermutation {α : Type*} [Fintype α] (w : List α) : Prop :=
  ∀ p : List α, IsPermList p → p <:+: w

theorem isSuperpermutation_def {α : Type*} [Fintype α] :
    (IsSuperpermutation : List α → Prop) = fun w ↦ ∀ p : List α, IsPermList p → p <:+: w := by rfl

@[simp] theorem isSuperpermutation_iff {α : Type*} [Fintype α] (w : List α) :
    IsSuperpermutation w ↔ ∀ p : List α, IsPermList p → p <:+: w := Iff.rfl

/-- Every permutation list occurs as a contiguous infix of a superpermutation. -/
theorem IsSuperpermutation.infix {α : Type*} [Fintype α] {w p : List α}
    (hw : IsSuperpermutation w) (hp : IsPermList p) : p <:+: w := hw p hp

/-- On `Fin n`, a word is a superpermutation if and only if it contains every permutation of
`List.finRange n` as a contiguous infix. -/
theorem isSuperpermutation_fin_iff {n : ℕ} {w : List (Fin n)} :
    IsSuperpermutation w ↔ ∀ p : List (Fin n), p ~ List.finRange n → p <:+: w := by
  simp only [isSuperpermutation_iff, isPermList_fin_iff_perm]

/-- Relabelling a superpermutation along an equivalence of finite alphabets yields a
superpermutation. -/
theorem IsSuperpermutation.map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {w : List α} (hw : IsSuperpermutation w) : IsSuperpermutation (w.map e) :=
  fun p hp ↦ by simpa [List.map_map] using (hw (p.map e.symm) (hp.map_equiv e.symm)).map e

/-- Reversal preserves the superpermutation property. -/
theorem IsSuperpermutation.reverse_iff {α : Type*} [Fintype α] {w : List α} :
    IsSuperpermutation w.reverse ↔ IsSuperpermutation w := by
  have aux : ∀ {u : List α}, IsSuperpermutation u → IsSuperpermutation u.reverse :=
    fun hu p hp ↦ by simpa using (hu p.reverse hp.reverse).reverse
  exact ⟨fun h ↦ by simpa using aux h, aux⟩

/-! ### 2. The Ashlock–Tillotson Bound and Conjecture -/

/-- The Ashlock–Tillotson factorial-sum bound `∑ i ∈ Finset.Icc 1 n, i !`. -/
@[expose] def ashlockTillotsonBound (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, i !

theorem ashlockTillotsonBound_def :
    ashlockTillotsonBound = fun n ↦ ∑ i ∈ Finset.Icc 1 n, i ! := rfl

@[simp] theorem ashlockTillotsonBound_zero : ashlockTillotsonBound 0 = 0 := by
  simp [ashlockTillotsonBound]

@[simp] theorem ashlockTillotsonBound_succ (n : ℕ) :
    ashlockTillotsonBound (n + 1) = ashlockTillotsonBound n + (n + 1)! := by
  simp [ashlockTillotsonBound, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

@[simp] theorem ashlockTillotsonBound_one : ashlockTillotsonBound 1 = 1 := rfl

@[simp] theorem ashlockTillotsonBound_two : ashlockTillotsonBound 2 = 3 := rfl

@[simp] theorem ashlockTillotsonBound_three : ashlockTillotsonBound 3 = 9 := rfl

@[simp] theorem ashlockTillotsonBound_four : ashlockTillotsonBound 4 = 33 := rfl

@[simp] theorem ashlockTillotsonBound_five : ashlockTillotsonBound 5 = 153 := rfl

@[simp] theorem ashlockTillotsonBound_six : ashlockTillotsonBound 6 = 873 := rfl

/-- The Ashlock–Tillotson conjecture for alphabet size `n`, asserting that every superpermutation
on `Fin n` has length at least `ashlockTillotsonBound n`. -/
def AshlockTillotsonConjecture (n : ℕ) : Prop :=
  ∀ w : List (Fin n), IsSuperpermutation w → ashlockTillotsonBound n ≤ w.length

theorem ashlockTillotsonConjecture_def :
    AshlockTillotsonConjecture =
      fun n ↦ ∀ w : List (Fin n), IsSuperpermutation w → ashlockTillotsonBound n ≤ w.length := by
  rfl

@[simp] theorem ashlockTillotsonConjecture_iff (n : ℕ) :
    AshlockTillotsonConjecture n ↔
      ∀ w : List (Fin n), IsSuperpermutation w → ashlockTillotsonBound n ≤ w.length := Iff.rfl

/-! ### 3. Certified Fast Subword-Permutation Checker -/

/-- Base-`n` natural-number encoding of a list of `Fin n` symbols. -/
@[expose] def encodeFinList {n : ℕ} (l : List (Fin n)) : ℕ :=
  l.foldl (fun acc x ↦ n * acc + x.val) 0

theorem encodeFinList_def {n : ℕ} :
    (encodeFinList (n := n)) = fun l ↦ l.foldl (fun acc x ↦ n * acc + x.val) 0 := rfl

private theorem encodeFinList_foldl_eq {n : ℕ} (a : ℕ) (l : List (Fin n)) :
    l.foldl (fun acc x ↦ n * acc + x.val) a = a * n ^ l.length + encodeFinList l := by
  induction l generalizing a with
  | nil => simp [encodeFinList]
  | cons x xs ih =>
    simp only [encodeFinList, List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [ih (n * a + x.val), ih x.val, pow_succ', Nat.add_mul, Nat.mul_comm n a, Nat.mul_assoc,
      Nat.add_assoc]

@[simp] theorem encodeFinList_nil {n : ℕ} : encodeFinList ([] : List (Fin n)) = 0 := rfl

@[simp] theorem encodeFinList_cons {n : ℕ} (x : Fin n) (xs : List (Fin n)) :
    encodeFinList (x :: xs) = x.val * n ^ xs.length + encodeFinList xs := by
  simpa [encodeFinList] using encodeFinList_foldl_eq x.val xs

/-- The base-`n` encoding of `l : List (Fin n)` is strictly bounded by `n ^ l.length`. -/
theorem encodeFinList_lt {n : ℕ} (l : List (Fin n)) : encodeFinList l < n ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [encodeFinList_cons, List.length_cons, pow_succ']
    calc x.val * n ^ xs.length + encodeFinList xs
        < x.val * n ^ xs.length + n ^ xs.length := Nat.add_lt_add_left ih _
      _ = (x.val + 1) * n ^ xs.length := (Nat.add_one_mul x.val _).symm
      _ ≤ n * n ^ xs.length := Nat.mul_le_mul_right _ x.isLt

/-- Lists of `Fin n` of equal length with equal base-`n` encodings are equal. -/
theorem encodeFinList_inj {n : ℕ} {l₁ l₂ : List (Fin n)}
    (hlen : l₁.length = l₂.length) (h : encodeFinList l₁ = encodeFinList l₂) : l₁ = l₂ := by
  have hlt : ∀ (a b r₁ r₂ m : ℕ), a < b → r₁ < m → a * m + r₁ < b * m + r₂ :=
    fun a b r₁ r₂ m hab hr₁ ↦ calc a * m + r₁ < a * m + m := Nat.add_lt_add_left hr₁ _
      _ = (a + 1) * m := (Nat.add_one_mul a m).symm
      _ ≤ b * m := Nat.mul_le_mul_right m hab
      _ ≤ b * m + r₂ := Nat.le_add_right _ _
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [encodeFinList_cons, hlen] at h
      have hxy : x.val = y.val := by
        rcases lt_trichotomy x.val y.val with h1 | h1 | h1
        · exact absurd h (Nat.ne_of_lt (hlt _ _ _ _ _ h1 (hlen ▸ encodeFinList_lt xs)))
        · exact h1
        · exact absurd h.symm (Nat.ne_of_lt (hlt _ _ _ _ _ h1 (encodeFinList_lt ys)))
      rw [Fin.ext hxy, ih hlen (by rw [hxy] at h; omega)]

/-- Unbalanced binary search tree over `ℕ` for subword-key membership queries. -/
inductive NatBST where
  /-- Empty binary search tree. -/
  | empty : NatBST
  /-- Node storing a key together with left and right subtrees. -/
  | node : ℕ → NatBST → NatBST → NatBST
  deriving DecidableEq

/-- Insert a natural-number key into a `NatBST`. -/
@[expose] def insertBST (v : ℕ) : NatBST → NatBST
  | .empty => .node v .empty .empty
  | .node x l r =>
    if v < x then .node x (insertBST v l) r
    else if x < v then .node x l (insertBST v r)
    else .node x l r

theorem insertBST_def :
    insertBST = fun v t ↦ NatBST.rec (.node v .empty .empty)
      (fun x l r il ir ↦ if v < x then .node x il r else if x < v then .node x l ir
        else .node x l r) t := by
  funext v t; induction t <;> simp [insertBST, *]

@[simp] theorem insertBST_empty (v : ℕ) : insertBST v .empty = .node v .empty .empty := rfl

@[simp] theorem insertBST_node (v x : ℕ) (l r : NatBST) :
    insertBST v (.node x l r) =
      if v < x then .node x (insertBST v l) r
      else if x < v then .node x l (insertBST v r)
      else .node x l r := rfl

/-- Query boolean membership of a natural-number key in a `NatBST`. -/
@[expose] def memBST (v : ℕ) : NatBST → Bool
  | .empty => false
  | .node x l r => if v < x then memBST v l else if x < v then memBST v r else true

theorem memBST_def :
    memBST = fun v t ↦ NatBST.rec false
      (fun x _ _ il ir ↦ if v < x then il else if x < v then ir else true) t := by
  funext v t; induction t <;> simp [memBST, *]

@[simp] theorem memBST_empty (v : ℕ) : memBST v .empty = false := rfl

@[simp] theorem memBST_node (v x : ℕ) (l r : NatBST) :
    memBST v (.node x l r) =
      if v < x then memBST v l else if x < v then memBST v r else true := rfl

/-- Tail-recursive accumulator inserting encoded length-`n` contiguous windows into a `NatBST`. -/
@[expose] def buildWindowBSTAux (n : ℕ) : List (Fin n) → NatBST → NatBST
  | [], t => if n = 0 then insertBST (encodeFinList ([] : List (Fin n))) t else t
  | x :: xs, t =>
    let win := (x :: xs).take n
    buildWindowBSTAux n xs (if win.length = n then insertBST (encodeFinList win) t else t)

/-- Build a `NatBST` storing the `encodeFinList` keys of all length-`n` windows of `w`. -/
@[expose] def buildWindowBST {n : ℕ} (w : List (Fin n)) : NatBST :=
  buildWindowBSTAux n w .empty

theorem buildWindowBST_def {n : ℕ} :
    (buildWindowBST (n := n)) = fun w ↦ buildWindowBSTAux n w .empty := rfl

@[simp] theorem buildWindowBST_apply {n : ℕ} (w : List (Fin n)) :
    buildWindowBST w = buildWindowBSTAux n w .empty := rfl

/-- Step combinator iterating over choices of the next symbol to prepend to `pref`. -/
@[expose] def allPermsInBSTStep (n : ℕ) (t : NatBST) (go : List (Fin n) → List (Fin n) → Bool)
    (pref : List (Fin n)) : List (Fin n) → List (Fin n) → Bool
  | _, [] => true
  | acc, x :: xs =>
    go (x :: pref) (acc ++ xs) && allPermsInBSTStep n t go pref (x :: acc) xs

/-- Fuel-indexed recursive checker testing whether all permutations extending `pref` lie in `t`. -/
@[expose] def allPermsInBSTFuel (n : ℕ) (t : NatBST) :
    ℕ → List (Fin n) → List (Fin n) → Bool
  | 0, pref, _ => memBST (encodeFinList pref) t
  | k + 1, pref, rem => allPermsInBSTStep n t (allPermsInBSTFuel n t k) pref [] rem

/-- Check whether every permutation of `rem` prepended to `pref` has its key stored in `t`. -/
@[expose] def allPermsInBSTAux (n : ℕ) (t : NatBST) (pref rem : List (Fin n)) : Bool :=
  allPermsInBSTFuel n t rem.length pref rem

theorem allPermsInBSTAux_def (n : ℕ) (t : NatBST) :
    allPermsInBSTAux n t = fun pref rem ↦ allPermsInBSTFuel n t rem.length pref rem := rfl

@[simp] theorem allPermsInBSTAux_apply (n : ℕ) (t : NatBST) (pref rem : List (Fin n)) :
    allPermsInBSTAux n t pref rem = allPermsInBSTFuel n t rem.length pref rem := rfl

private def inBST (v : ℕ) : NatBST → Prop
  | .empty => False
  | .node x l r => v = x ∨ inBST v l ∨ inBST v r

private theorem inBST_of_memBST {v : ℕ} {t : NatBST} (h : memBST v t = true) : inBST v t := by
  induction t with
  | empty => simp at h
  | node x l r ihl ihr =>
    simp only [memBST_node] at h; split_ifs at h with h1 h2
    · exact Or.inr (Or.inl (ihl h))
    · exact Or.inr (Or.inr (ihr h))
    · exact Or.inl (by omega)

private theorem inBST_insertBST {v u : ℕ} {t : NatBST} (h : inBST v (insertBST u t)) :
    v = u ∨ inBST v t := by
  induction t with
  | empty => simp only [insertBST_empty, inBST] at h; tauto
  | node x l r _ _ =>
    simp only [insertBST_node] at h
    split_ifs at h <;> simp only [inBST] at h ⊢ <;> tauto

private theorem inBST_buildWindowBSTAux {n v : ℕ} {w : List (Fin n)} {t : NatBST}
    (h : inBST v (buildWindowBSTAux n w t)) :
    inBST v t ∨ ∃ q : List (Fin n), q <:+: w ∧ q.length = n ∧ encodeFinList q = v := by
  induction w generalizing t with
  | nil =>
    simp only [buildWindowBSTAux] at h; split_ifs at h with hn
    · rcases inBST_insertBST h with rfl | ht
      · exact Or.inr ⟨[], List.infix_refl _, hn.symm, rfl⟩
      · exact Or.inl ht
    · exact Or.inl h
  | cons x xs ih =>
    simp only [buildWindowBSTAux] at h
    rcases ih h with ht' | ⟨q, hq, hlen, henc⟩
    · split_ifs at ht' with hwin
      · rcases inBST_insertBST ht' with rfl | ht
        · exact Or.inr ⟨(x :: xs).take n, (List.take_prefix n (x :: xs)).isInfix, hwin, rfl⟩
        · exact Or.inl ht
      · exact Or.inl ht'
    · exact Or.inr ⟨q, hq.trans (List.suffix_cons x xs).isInfix, hlen, henc⟩

private theorem memBST_of_allPermsInBSTFuel {n : ℕ} {t : NatBST} {k : ℕ}
    {pref rem : List (Fin n)} (hlen : rem.length = k)
    (h : allPermsInBSTFuel n t k pref rem = true) :
    ∀ q : List (Fin n), q ~ rem → memBST (encodeFinList (q ++ pref)) t = true := by
  induction k generalizing pref rem with
  | zero =>
    intro q hq; have hrem := List.eq_nil_of_length_eq_zero hlen; subst hrem
    simpa [allPermsInBSTFuel, hq.eq_nil] using h
  | succ k ih =>
    intro q hq
    have hqne : q ≠ [] := fun hnil ↦ by have := hq.length_eq; simp [hnil, hlen] at this
    have hdrop := List.dropLast_append_getLast hqne
    have hq' : q.getLast hqne :: q.dropLast ~ [] ++ rem := by
      simpa using (List.perm_append_singleton (q.getLast hqne) q.dropLast).symm.trans
        (by simpa [hdrop] using hq)
    have step : ∀ (acc ys : List (Fin n)), acc.length + ys.length = k + 1 →
        allPermsInBSTStep n t (allPermsInBSTFuel n t k) pref acc ys = true →
        ∀ a ∈ ys, ∀ r : List (Fin n), a :: r ~ acc ++ ys →
        memBST (encodeFinList (r ++ (a :: pref))) t = true := by
      intro acc ys; induction ys generalizing acc with
      | nil => intro _ _ a ha; simp at ha
      | cons z zs ihys =>
        intro hlen' hs a ha r hr
        simp only [allPermsInBSTStep, Bool.and_eq_true] at hs
        rcases List.mem_cons.mp ha with rfl | haz
        · exact ih (by simp at hlen' ⊢; omega) hs.1 r
            ((List.perm_cons a).mp (hr.trans List.perm_middle))
        · exact ihys (z :: acc) (by simp at hlen' ⊢; omega) hs.2 a haz r
            (hr.trans List.perm_middle)
    have hmem := step [] rem (by simpa using hlen) h _ (hq.subset (List.getLast_mem hqne)) _ hq'
    rwa [← List.singleton_append, ← List.append_assoc, hdrop] at hmem

/-- Soundness of the `NatBST`-backed checker: if `allPermsInBSTAux` accepts `buildWindowBST w` on
`List.finRange n`, then `w` is a superpermutation on `Fin n`. -/
theorem isSuperpermutation_of_allPermsInBST {n : ℕ} {w : List (Fin n)}
    (h : allPermsInBSTAux n (buildWindowBST w) [] (List.finRange n) = true) :
    IsSuperpermutation w := by
  rw [isSuperpermutation_fin_iff]; intro p hp
  have hmem := memBST_of_allPermsInBSTFuel List.length_finRange
    (by simpa [allPermsInBSTAux_apply] using h) p hp
  simp only [List.append_nil] at hmem
  rcases inBST_buildWindowBSTAux (inBST_of_memBST hmem) with hbot | ⟨q, hqw, hqlen, henc⟩
  · cases hbot
  · have hplen : p.length = n := by rw [hp.length_eq, List.length_finRange]
    rwa [← encodeFinList_inj (hqlen.trans hplen.symm) henc]

/-! ### 4. Divide-and-Conquer Binary Radix Trie Verifier -/

/-- Binary radix trie of fixed bit-depth for bounded natural-number window keys. -/
inductive BitTrie where
  /-- Empty radix trie. -/
  | empty : BitTrie
  /-- Leaf node at bit-depth `0` recording presence of a key. -/
  | leaf : BitTrie
  /-- Internal branch splitting on the least significant bit (`% 2 = 0` left, `% 2 = 1` right). -/
  | branch : BitTrie → BitTrie → BitTrie
  deriving DecidableEq

/-- Insert key `v` into a `BitTrie` at remaining bit-depth `b`. -/
@[expose] def insertBitTrie : ℕ → ℕ → BitTrie → BitTrie
  | 0, _, _ => .leaf
  | b + 1, v, t =>
    let l := match t with | .branch l _ => l | _ => .empty
    let r := match t with | .branch _ r => r | _ => .empty
    if v % 2 = 0 then .branch (insertBitTrie b (v / 2) l) r
    else .branch l (insertBitTrie b (v / 2) r)

theorem insertBitTrie_def (b v : ℕ) (t : BitTrie) :
    insertBitTrie b v t = match b with
      | 0 => .leaf
      | b' + 1 =>
        let l := match t with | .branch l _ => l | _ => .empty
        let r := match t with | .branch _ r => r | _ => .empty
        if v % 2 = 0 then .branch (insertBitTrie b' (v / 2) l) r
        else .branch l (insertBitTrie b' (v / 2) r) := by
  cases b <;> rfl

/-- Query boolean membership of key `v` in a `BitTrie` at remaining bit-depth `b`. -/
@[expose] def memBitTrie : ℕ → ℕ → BitTrie → Bool
  | 0, _, .leaf => true
  | 0, _, _ => false
  | b + 1, v, .branch l r =>
    if v % 2 = 0 then memBitTrie b (v / 2) l else memBitTrie b (v / 2) r
  | _ + 1, _, _ => false

theorem memBitTrie_def (b v : ℕ) (t : BitTrie) :
    memBitTrie b v t = match b, t with
      | 0, .leaf => true
      | 0, _ => false
      | b' + 1, .branch l r =>
        if v % 2 = 0 then memBitTrie b' (v / 2) l else memBitTrie b' (v / 2) r
      | _ + 1, _ => false := by
  cases b <;> cases t <;> rfl

/-- Merge two `BitTrie`s by set union of stored keys. -/
@[expose] def mergeBitTrie : BitTrie → BitTrie → BitTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf, _ => .leaf
  | _, .leaf => .leaf
  | .branch l₁ r₁, .branch l₂ r₂ => .branch (mergeBitTrie l₁ l₂) (mergeBitTrie r₁ r₂)

theorem mergeBitTrie_def (t₁ t₂ : BitTrie) :
    mergeBitTrie t₁ t₂ = match t₁, t₂ with
      | .empty, t => t
      | t, .empty => t
      | .leaf, _ => .leaf
      | _, .leaf => .leaf
      | .branch l₁ r₁, .branch l₂ r₂ => .branch (mergeBitTrie l₁ l₂) (mergeBitTrie r₁ r₂) := by
  cases t₁ <;> cases t₂ <;> rfl

/-- Tail-recursive accumulator inserting encoded length-`n` windows into a `BitTrie` of depth `b`.
-/
@[expose] def insertWindowsBitTrie (n b : ℕ) : List (Fin n) → BitTrie → BitTrie
  | [], t => if n = 0 then insertBitTrie b 0 t else t
  | x :: xs, t =>
    let win := (x :: xs).take n
    insertWindowsBitTrie n b xs
      (if win.length = n then insertBitTrie b (encodeFinList win) t else t)

theorem insertWindowsBitTrie_def (n b : ℕ) (w : List (Fin n)) (t : BitTrie) :
    insertWindowsBitTrie n b w t = match w with
      | [] => if n = 0 then insertBitTrie b 0 t else t
      | x :: xs =>
        let win := (x :: xs).take n
        insertWindowsBitTrie n b xs
          (if win.length = n then insertBitTrie b (encodeFinList win) t else t) := by
  cases w <;> rfl

/-- Build a `BitTrie` of depth `b` over a block list `B` using a binary divide-and-conquer tree of
recursion depth `d` with `(n - 1)`-symbol boundary lookahead. -/
@[expose] def buildBitTrieBlocks (n b : ℕ) : ℕ → List (List (Fin n)) → List (Fin n) → BitTrie
  | _, [], _ => .empty
  | 0, B, look => insertWindowsBitTrie n b (B.flatten ++ look.take (n - 1)) .empty
  | d + 1, B, look =>
    if B.length ≤ 1 then insertWindowsBitTrie n b (B.flatten ++ look.take (n - 1)) .empty
    else
      let m := B.length / 2
      let B₁ := B.take m
      let B₂ := B.drop m
      mergeBitTrie (buildBitTrieBlocks n b d B₁ ((B₂.flatten ++ look).take (n - 1)))
        (buildBitTrieBlocks n b d B₂ look)

theorem buildBitTrieBlocks_def (n b d : ℕ) (B : List (List (Fin n))) (look : List (Fin n)) :
    buildBitTrieBlocks n b d B look = match d, B with
      | _, [] => .empty
      | 0, _ :: _ => insertWindowsBitTrie n b (B.flatten ++ look.take (n - 1)) .empty
      | d' + 1, _ :: _ =>
        if B.length ≤ 1 then insertWindowsBitTrie n b (B.flatten ++ look.take (n - 1)) .empty
        else
          let m := B.length / 2
          mergeBitTrie (buildBitTrieBlocks n b d' (B.take m)
              (((B.drop m).flatten ++ look).take (n - 1)))
            (buildBitTrieBlocks n b d' (B.drop m) look) := by
  cases d <;> cases B <;> rfl

/-- Fuel-indexed recursive checker testing whether all permutations extending `pref` have keys in a
`BitTrie` `t` of bit-depth `b`. -/
@[expose] def allPermsBitTrieFuel (n b : ℕ) (t : BitTrie) :
    ℕ → List (Fin n) → List (Fin n) → Bool
  | 0, pref, _ => memBitTrie b (encodeFinList pref) t
  | k + 1, pref, rem => allPermsInBSTStep n .empty (allPermsBitTrieFuel n b t k) pref [] rem

theorem allPermsBitTrieFuel_def (n b k : ℕ) (t : BitTrie) (pref rem : List (Fin n)) :
    allPermsBitTrieFuel n b t k pref rem = match k with
      | 0 => memBitTrie b (encodeFinList pref) t
      | k' + 1 => allPermsInBSTStep n .empty (allPermsBitTrieFuel n b t k') pref [] rem := by
  cases k <;> rfl

private theorem memBitTrie_empty (b v : ℕ) : memBitTrie b v .empty = false := by
  cases b <;> rfl

private theorem memBitTrie_succ_eq (b u : ℕ) (t : BitTrie) :
    memBitTrie (b + 1) u t =
      if u % 2 = 0 then memBitTrie b (u / 2) (match t with | .branch l _ => l | _ => .empty)
      else memBitTrie b (u / 2) (match t with | .branch _ r => r | _ => .empty) := by
  cases t <;> simp [memBitTrie, memBitTrie_empty]

private theorem memBitTrie_insertBitTrie : ∀ {b u v : ℕ} {t : BitTrie},
    u < 2 ^ b → v < 2 ^ b → memBitTrie b u (insertBitTrie b v t) = true →
    u = v ∨ memBitTrie b u t = true
  | 0, u, v, _, hu, hv, _ => Or.inl (by simp at hu hv; omega)
  | b + 1, u, v, t, hu, hv, h => by
    have hu' : u / 2 < 2 ^ b := by rw [pow_succ'] at hu; omega
    have hv' : v / 2 < 2 ^ b := by rw [pow_succ'] at hv; omega
    simp only [insertBitTrie] at h; rw [memBitTrie_succ_eq]
    by_cases hv2 : v % 2 = 0 <;> by_cases hu2 : u % 2 = 0 <;>
      simp only [hv2, hu2, ↓reduceIte, memBitTrie] at h ⊢
    · exact (memBitTrie_insertBitTrie hu' hv' h).imp (by omega) id
    · exact Or.inr h
    · exact Or.inr h
    · exact (memBitTrie_insertBitTrie hu' hv' h).imp (by omega) id

private theorem memBitTrie_mergeBitTrie (b : ℕ) : ∀ {u : ℕ} {t₁ t₂ : BitTrie},
    memBitTrie b u (mergeBitTrie t₁ t₂) = true →
    memBitTrie b u t₁ = true ∨ memBitTrie b u t₂ = true := by
  induction b with
  | zero => intro u t₁ t₂ h; cases t₁ <;> cases t₂ <;> simp [mergeBitTrie, memBitTrie] at h ⊢
  | succ b ih =>
    intro u t₁ t₂ h
    rcases t₁ with _ | _ | ⟨l₁, r₁⟩
    · exact Or.inr h
    · cases t₂ <;> simp [mergeBitTrie, memBitTrie] at h
    · rcases t₂ with _ | _ | ⟨l₂, r₂⟩
      · exact Or.inl h
      · simp [mergeBitTrie, memBitTrie] at h
      · simp only [mergeBitTrie, memBitTrie] at h ⊢
        split_ifs at h ⊢ <;> exact ih h

private theorem memBitTrie_insertWindowsBitTrie {n b u : ℕ} (hb : n ^ n ≤ 2 ^ b) (hu : u < 2 ^ b) :
    ∀ {w : List (Fin n)} {t : BitTrie},
      memBitTrie b u (insertWindowsBitTrie n b w t) = true →
      memBitTrie b u t = true ∨ ∃ q : List (Fin n), q <:+: w ∧ q.length = n ∧ encodeFinList q = u
  | [], t, h => by
    simp only [insertWindowsBitTrie] at h; split_ifs at h with hn
    · rcases memBitTrie_insertBitTrie hu (Nat.two_pow_pos b) h with rfl | ht
      · exact Or.inr ⟨[], List.infix_refl [], hn.symm, rfl⟩
      · exact Or.inl ht
    · exact Or.inl h
  | x :: xs, t, h => by
    simp only [insertWindowsBitTrie] at h
    rcases memBitTrie_insertWindowsBitTrie hb hu h with ht' | ⟨q, hq, hlen, henc⟩
    · split_ifs at ht' with hwin
      · have hlt : encodeFinList ((x :: xs).take n) < 2 ^ b :=
          (hwin ▸ encodeFinList_lt ((x :: xs).take n)).trans_le hb
        rcases memBitTrie_insertBitTrie hu hlt ht' with rfl | ht
        · exact Or.inr ⟨(x :: xs).take n, (List.take_prefix n (x :: xs)).isInfix, hwin, rfl⟩
        · exact Or.inl ht
      · exact Or.inl ht'
    · exact Or.inr ⟨q, hq.trans (List.suffix_cons x xs).isInfix, hlen, henc⟩

private theorem memBitTrie_buildBitTrieBlocks {n b u : ℕ} (hb : n ^ n ≤ 2 ^ b) (hu : u < 2 ^ b) :
    ∀ (d : ℕ) (B : List (List (Fin n))) (look : List (Fin n)),
      memBitTrie b u (buildBitTrieBlocks n b d B look) = true →
      ∃ q : List (Fin n), q <:+: B.flatten ++ look ∧ q.length = n ∧ encodeFinList q = u
  | _, [], _, h => by simp [buildBitTrieBlocks, memBitTrie_empty] at h
  | 0, _ :: _, look, h => by
    rcases memBitTrie_insertWindowsBitTrie hb hu h with hemp | ⟨q, hinf, hlen, henc⟩
    · simp [memBitTrie_empty] at hemp
    · exact ⟨q, hinf.trans ⟨[], look.drop (n - 1),
        by simp [List.append_assoc, List.take_append_drop]⟩, hlen, henc⟩
  | d + 1, b₀ :: bs, look, h => by
    simp only [buildBitTrieBlocks] at h; split_ifs at h with hle
    · rcases memBitTrie_insertWindowsBitTrie hb hu h with hemp | ⟨q, hinf, hlen, henc⟩
      · simp [memBitTrie_empty] at hemp
      · exact ⟨q, hinf.trans ⟨[], look.drop (n - 1),
          by simp [List.append_assoc, List.take_append_drop]⟩, hlen, henc⟩
    · set B := b₀ :: bs
      have hcat : B.flatten ++ look = (B.take (B.length / 2)).flatten ++
          ((B.drop (B.length / 2)).flatten ++ look) := by
        rw [← List.append_assoc, ← List.flatten_append, List.take_append_drop]
      rcases memBitTrie_mergeBitTrie b h with h₁ | h₂
      · obtain ⟨q, hi₁, hlen, henc⟩ :=
          memBitTrie_buildBitTrieBlocks hb hu d (B.take (B.length / 2)) _ h₁
        rw [hcat]
        exact ⟨q, hi₁.trans ⟨[], ((B.drop (B.length / 2)).flatten ++ look).drop (n - 1),
          by simp [List.append_assoc, List.take_append_drop]⟩, hlen, henc⟩
      · obtain ⟨q, hi₂, hlen, henc⟩ :=
          memBitTrie_buildBitTrieBlocks hb hu d (B.drop (B.length / 2)) look h₂
        rw [hcat]; exact ⟨q, hi₂.trans (List.suffix_append _ _).isInfix, hlen, henc⟩

private theorem memBitTrie_of_allPermsBitTrieFuel {n b : ℕ} {t : BitTrie} :
    ∀ {k : ℕ} {pref rem : List (Fin n)}, rem.length = k →
      allPermsBitTrieFuel n b t k pref rem = true →
      ∀ q : List (Fin n), q ~ rem → memBitTrie b (encodeFinList (q ++ pref)) t = true
  | 0, pref, rem, hlen, h, q, hq => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simpa [allPermsBitTrieFuel, hq.eq_nil] using h
  | k + 1, pref, rem, hlen, h, q, hq => by
    have hqne : q ≠ [] := fun hnil ↦ by have := hq.length_eq; simp [hnil, hlen] at this
    have hdrop := List.dropLast_append_getLast hqne
    have hq' : q.getLast hqne :: q.dropLast ~ [] ++ rem := by
      simpa using (List.perm_append_singleton (q.getLast hqne) q.dropLast).symm.trans
        (by simpa [hdrop] using hq)
    have step : ∀ (acc ys : List (Fin n)), acc.length + ys.length = k + 1 →
        allPermsInBSTStep n .empty (allPermsBitTrieFuel n b t k) pref acc ys = true →
        ∀ a ∈ ys, ∀ r : List (Fin n), a :: r ~ acc ++ ys →
        memBitTrie b (encodeFinList (r ++ (a :: pref))) t = true := by
      intro acc ys; induction ys generalizing acc with
      | nil => intro _ _ a ha; simp at ha
      | cons z zs ihys =>
        intro hlen' hs a ha r hr
        simp only [allPermsInBSTStep, Bool.and_eq_true] at hs
        rcases List.mem_cons.mp ha with rfl | haz
        · exact memBitTrie_of_allPermsBitTrieFuel (by simp at hlen' ⊢; omega) hs.1 r
            ((List.perm_cons a).mp (hr.trans List.perm_middle))
        · exact ihys (z :: acc) (by simp at hlen' ⊢; omega) hs.2 a haz r
            (hr.trans List.perm_middle)
    have hmem := step [] rem (by simpa using hlen) h _ (hq.subset (List.getLast_mem hqne)) _ hq'
    rwa [← List.singleton_append, ← List.append_assoc, hdrop] at hmem

/-- Soundness of the divide-and-conquer `BitTrie` verifier: when `n ^ n ≤ 2 ^ b` and
`allPermsBitTrieFuel` accepts `buildBitTrieBlocks n b d B []` on `List.finRange n`, `B.flatten` is a
superpermutation on `Fin n`. -/
theorem isSuperpermutation_of_allPermsBitTrie {n b d : ℕ} {B : List (List (Fin n))}
    (hb : n ^ n ≤ 2 ^ b)
    (h : allPermsBitTrieFuel n b (buildBitTrieBlocks n b d B []) n [] (List.finRange n) = true) :
    IsSuperpermutation B.flatten := by
  rw [isSuperpermutation_fin_iff]; intro p hp
  have hplen : p.length = n := by rw [hp.length_eq, List.length_finRange]
  have hmem := memBitTrie_of_allPermsBitTrieFuel List.length_finRange h p hp
  simp only [List.append_nil] at hmem
  have hlt : encodeFinList p < 2 ^ b := (hplen ▸ encodeFinList_lt p).trans_le hb
  obtain ⟨q, hq, hqlen, henc⟩ := memBitTrie_buildBitTrieBlocks hb hlt d B [] hmem
  rw [List.append_nil] at hq
  rwa [← encodeFinList_inj (hqlen.trans hplen.symm) henc]

end Papers.arxiv_1408_5108
