module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guyslain Naves, Arnaud Spiwack, "Balancing
   lists: a proof pearl", arXiv:1401.7886, https://arxiv.org/abs/1401.7886. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1401_7886.Tree

/-!
# Section 3: Removing Partial Functions via Non-Uniform Power Lists

Formalization of Section 3 of Guyslain Naves and Arnaud Spiwack, *Balancing lists: a proof
pearl* (`arXiv:1401.7886`, lines 146–356).

We encode both the length invariant (`2 ^ k - 1`) and the tree/label alternation invariant in
the non-uniform inductive types `PowerList` and `AlternatingPowerList`, eliminating the partial
`assert false` branch from `pass` and `loop`, and define the `Parity`-view padding algorithm
`PowerList.ofList` / `AlternatingPowerList.ofList` / `Total.balance`.

## Main definitions

- `Papers.arxiv_1401_7886.PowerList`: non-uniform inductive type of lists of length
  `2 ^ k - 1` (Section 3.1, lines 193–197), with `PowerList.map` (lines 219–226), `depth`, and
  `toList`.
- `Papers.arxiv_1401_7886.AlternatingPowerList`: alternating power lists of odd-position `ω`
  and even-position `η` elements (Section 3.2, lines 245–249), with total `pass` and `loop`
  (lines 265–274).
- `Papers.arxiv_1401_7886.Parity` and `Papers.arxiv_1401_7886.pairUp`: list parity view
  splitting even/odd lists into pairs (Section 3.3, lines 293–303).
- `Papers.arxiv_1401_7886.PowerList.ofList`,
  `Papers.arxiv_1401_7886.AlternatingPowerList.ofList`, `Total.singleton`, and
  `Total.balance`: total list balancing without partial functions (Section 3.3, lines 324–354).

## Main results

- `Papers.arxiv_1401_7886.PowerList.length_toList`: every `p : PowerList α` has exactly
  `2 ^ p.depth - 1` elements.
- `Papers.arxiv_1401_7886.PowerList.depth_ofList`: `(PowerList.ofList pad coerce bits).depth
  = Nat.log 2 (bits.length + 1)`.
- `Papers.arxiv_1401_7886.Total.toList_balance`: `toList (Total.balance l) = l`.
- `Papers.arxiv_1401_7886.Total.isFullAt_balance` and `Total.height_balance`: `Total.balance l`
  builds a full binary tree of optimal height.
-/

public section

namespace Papers.arxiv_1401_7886

universe u v w

/-- Non-uniform inductive type of lists of length `2 ^ k - 1` (`PowerList.t`, Section 3.1,
lines 193–197).

Because Lean 4 requires varying type arguments of an inductive family to be indices, `α` is an
index `Type u → Type (u + 1)`. -/
inductive PowerList : Type u → Type (u + 1) where
  /-- Empty power list (`Zero`, length `2 ^ 0 - 1 = 0`). -/
  | zero {α : Type u} : PowerList α
  /-- Nonempty power list (`TwicePlusOne`, length `2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1`). -/
  | twicePlusOne {α : Type u} : α → PowerList (α × α) → PowerList α

namespace PowerList

/-- Number of `twicePlusOne` constructors (`k` such that the length is `2 ^ k - 1`). -/
def depth : ∀ {α : Type u}, PowerList α → ℕ
  | _, .zero => 0
  | _, .twicePlusOne _ xs => depth xs + 1

/-- The empty power list has depth `0`. -/
@[simp] theorem depth_zero {α : Type u} : (PowerList.zero : PowerList α).depth = 0 := by rfl

/-- `twicePlusOne` increments the depth by `1`. -/
@[simp] theorem depth_twicePlusOne {α : Type u} (x : α) (xs : PowerList (α × α)) :
    (PowerList.twicePlusOne x xs).depth = xs.depth + 1 := by rfl

/-- Non-uniform map over a power list (`PowerList.map`, Section 3.1, lines 219–226). -/
def map : ∀ {α : Type u} {β : Type v}, (α → β) → PowerList α → PowerList β
  | _, _, _, .zero => .zero
  | _, _, f, .twicePlusOne elt lst =>
      .twicePlusOne (f elt) (map (Prod.map f f) lst)

/-- Mapping over `zero` returns `zero`. -/
@[simp] theorem map_zero {α : Type u} {β : Type v} (f : α → β) :
    map f (.zero : PowerList α) = .zero := by rfl

/-- Mapping over `twicePlusOne` applies `f` to the head and `Prod.map f f` to the tail. -/
@[simp] theorem map_twicePlusOne {α : Type u} {β : Type v} (f : α → β) (x : α)
    (xs : PowerList (α × α)) :
    map f (.twicePlusOne x xs) = .twicePlusOne (f x) (map (Prod.map f f) xs) := by rfl

/-- `PowerList.map` preserves composition of functions. -/
theorem map_map :
    ∀ {α : Type u} {β : Type v} {γ : Type w} (f : α → β) (g : β → γ) (p : PowerList α),
      (p.map f).map g = p.map (g ∘ f)
  | _, _, _, _, _, .zero => rfl
  | _, _, _, f, g, .twicePlusOne x xs => by
      simp only [map_twicePlusOne]
      congr 1
      have hpm : Prod.map (g ∘ f) (g ∘ f) = Prod.map g g ∘ Prod.map f f := by
        funext ⟨u, v⟩; rfl
      rw [hpm]
      exact map_map (Prod.map f f) (Prod.map g g) xs

/-- `PowerList.map` preserves depth. -/
@[simp] theorem depth_map :
    ∀ {α : Type u} {β : Type v} (f : α → β) (p : PowerList α), (p.map f).depth = p.depth
  | _, _, _, .zero => rfl
  | _, _, f, .twicePlusOne x xs => by
      simp only [map_twicePlusOne, depth_twicePlusOne, depth_map (Prod.map f f) xs]

/-- In-order flattening of a power list into a regular `List`. -/
def toList : ∀ {α : Type u}, PowerList α → List α
  | _, .zero => []
  | _, .twicePlusOne elt lst => elt :: (toList lst).flatMap (fun p ↦ [p.1, p.2])

/-- The traversal of `zero` is empty. -/
@[simp] theorem toList_zero {α : Type u} : (PowerList.zero : PowerList α).toList = [] := by rfl

/-- The traversal of `twicePlusOne` prepends the head and unpacks each pair in the tail. -/
@[simp] theorem toList_twicePlusOne {α : Type u} (x : α) (xs : PowerList (α × α)) :
    (PowerList.twicePlusOne x xs).toList =
      x :: xs.toList.flatMap (fun p ↦ [p.1, p.2]) := by rfl

private theorem length_flatMap_pair {α : Type u} (l : List (α × α)) :
    (l.flatMap (fun p ↦ [p.1, p.2])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Every `p : PowerList α` has length `2 ^ p.depth - 1` (Section 3.1, line 164). -/
theorem length_toList : ∀ {α : Type u} (p : PowerList α), p.toList.length = 2 ^ p.depth - 1
  | _, .zero => by simp
  | _, .twicePlusOne x xs => by
      have ih := length_toList xs
      have hpos : 1 ≤ 2 ^ xs.depth := Nat.one_le_two_pow
      simp only [toList_twicePlusOne, depth_twicePlusOne, List.length_cons,
        length_flatMap_pair, ih, pow_succ]
      omega

private theorem flatMap_pair_map {α : Type u} {β : Type v} (f : α → β) (l : List (α × α)) :
    (l.map (Prod.map f f)).flatMap (fun p ↦ [p.1, p.2]) =
      (l.flatMap (fun p ↦ [p.1, p.2])).map f := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
    rfl

/-- `PowerList.map` commutes with `PowerList.toList`. -/
theorem toList_map :
    ∀ {α : Type u} {β : Type v} (f : α → β) (p : PowerList α),
      (p.map f).toList = p.toList.map f
  | _, _, _, .zero => by simp
  | _, _, f, .twicePlusOne x xs => by
      simp only [map_twicePlusOne, toList_twicePlusOne, List.map_cons,
        toList_map (Prod.map f f) xs, flatMap_pair_map]

end PowerList

/-- Alternating power list with odd-position elements of type `ω` and even-position elements of
type `η` (`AlternatingPowerList.t`, Section 3.2, lines 245–249). -/
inductive AlternatingPowerList (ω : Type u) (η : Type v) : Type (max u v + 1) where
  /-- Empty alternating power list (`Zero`). -/
  | zero : AlternatingPowerList ω η
  /-- Nonempty alternating power list (`TwicePlusOne`), starting with an `ω` element followed by
  a `PowerList (η × ω)`. -/
  | twicePlusOne : ω → PowerList (η × ω) → AlternatingPowerList ω η

/-- Parity view of a list used to recursively pair up elements (`type α parity`, Section 3.3,
lines 293–296). -/
inductive Parity (α : Type u) : Type u where
  /-- Empty list. -/
  | empty : Parity α
  /-- Odd-length list: leading element and list of consecutive pairs. -/
  | odd : α → List (α × α) → Parity α
  /-- Nonempty even-length list: leading pair and list of remaining pairs. -/
  | even : α × α → List (α × α) → Parity α

namespace Parity

variable {α : Type u}

/-- Step function prepending an element to a `Parity` view (`succ`, Section 3.3, lines 298–301).
-/
def succ (elt : α) : Parity α → Parity α
  | .empty => .odd elt []
  | .odd b pairs => .even (elt, b) pairs
  | .even bc pairs => .odd elt (bc :: pairs)

/-- `Parity.succ` on `empty` produces `odd elt []`. -/
@[simp] theorem succ_empty (elt : α) : succ elt .empty = .odd elt [] := by rfl

/-- `Parity.succ` on `odd b pairs` produces `even (elt, b) pairs`. -/
@[simp] theorem succ_odd (elt b : α) (pairs : List (α × α)) :
    succ elt (.odd b pairs) = .even (elt, b) pairs := by rfl

/-- `Parity.succ` on `even bc pairs` produces `odd elt (bc :: pairs)`. -/
@[simp] theorem succ_even (elt : α) (bc : α × α) (pairs : List (α × α)) :
    succ elt (.even bc pairs) = .odd elt (bc :: pairs) := by rfl

/-- Flatten a `Parity` view back to a regular list. -/
def toList : Parity α → List α
  | .empty => []
  | .odd a pairs => a :: pairs.flatMap (fun p ↦ [p.1, p.2])
  | .even ab pairs => ab.1 :: ab.2 :: pairs.flatMap (fun p ↦ [p.1, p.2])

/-- `Parity.succ` corresponds to `List.cons` under `Parity.toList`. -/
@[simp] theorem toList_succ (elt : α) : ∀ p : Parity α, (succ elt p).toList = elt :: p.toList
  | .empty => rfl
  | .odd _ _ => rfl
  | .even _ _ => rfl

end Parity

/-- Split a list into its `Parity` view (`pair_up`, Section 3.3, lines 297–303). -/
def pairUp {α : Type u} (lst : List α) : Parity α :=
  lst.foldr Parity.succ .empty

/-- `pairUp` of the empty list is `Parity.empty`. -/
@[simp] theorem pairUp_nil {α : Type u} : pairUp ([] : List α) = .empty := by rfl

/-- `pairUp` of `x :: xs` applies `Parity.succ x` to `pairUp xs`. -/
@[simp] theorem pairUp_cons {α : Type u} (x : α) (xs : List α) :
    pairUp (x :: xs) = Parity.succ x (pairUp xs) := by rfl

/-- `pairUp` preserves all list elements in order. -/
theorem toList_pairUp {α : Type u} (lst : List α) : (pairUp lst).toList = lst := by
  induction lst with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairUp, List.foldr_cons, Parity.toList_succ] at ih ⊢
    exact congrArg (x :: ·) ih

private theorem length_flatMap_pair' {α : Type u} (l : List (α × α)) :
    (l.flatMap (fun p ↦ [p.1, p.2])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- If `pairUp lst = .empty`, then `lst = []`. -/
theorem eq_nil_of_pairUp_empty {α : Type u} {lst : List α} (h : pairUp lst = .empty) :
    lst = [] := by
  have hto := toList_pairUp lst
  rw [h] at hto
  exact hto.symm

/-- If `pairUp lst = .odd a pures`, then `lst.length = 2 * pures.length + 1`. -/
theorem length_eq_of_pairUp_odd {α : Type u} {lst : List α} {a : α} {pures : List (α × α)}
    (h : pairUp lst = .odd a pures) : lst.length = 2 * pures.length + 1 := by
  have hto := congrArg List.length (toList_pairUp lst)
  rw [h] at hto
  simp only [Parity.toList, List.length_cons, length_flatMap_pair'] at hto
  omega

/-- If `pairUp lst = .even ab pures`, then `lst.length = 2 * pures.length + 2`. -/
theorem length_eq_of_pairUp_even {α : Type u} {lst : List α} {ab : α × α}
    {pures : List (α × α)} (h : pairUp lst = .even ab pures) :
    lst.length = 2 * pures.length + 2 := by
  have hto := congrArg List.length (toList_pairUp lst)
  rw [h] at hto
  simp only [Parity.toList, List.length_cons, length_flatMap_pair'] at hto
  omega

namespace PowerList

/-- Convert an arbitrary list into a `PowerList` by padding odd levels and coercing even levels
(`PowerList.of_list`, Section 3.3, lines 324–333). -/
def ofList : ∀ {α : Type u} {β : Type v}, (α → β) → (α × α → β) → List α → PowerList β
  | _, _, pad, coerce, bits =>
      let pad' := Prod.map pad pad
      let coerce' := Prod.map coerce coerce
      match h : pairUp bits with
      | .empty => .zero
      | .odd a pures =>
          have : pures.length < bits.length := by
            have := length_eq_of_pairUp_odd h
            omega
          .twicePlusOne (pad a) (ofList pad' coerce' pures)
      | .even ab pures =>
          have : pures.length < bits.length := by
            have := length_eq_of_pairUp_even h
            omega
          .twicePlusOne (coerce ab) (ofList pad' coerce' pures)
termination_by _ _ _ _ bits => bits.length

/-- Equation lemma for `PowerList.ofList` when `pairUp bits = .empty`. -/
theorem ofList_of_pairUp_empty {α : Type u} {β : Type v} (pad : α → β) (coerce : α × α → β)
    {bits : List α} (h : pairUp bits = .empty) : ofList pad coerce bits = .zero := by
  rw [ofList]
  split
  · rfl
  · next h' => rw [h] at h'; cases h'
  · next h' => rw [h] at h'; cases h'

/-- Equation lemma for `PowerList.ofList` when `pairUp bits = .odd a pures`. -/
theorem ofList_of_pairUp_odd {α : Type u} {β : Type v} (pad : α → β) (coerce : α × α → β)
    {bits : List α} {a : α} {pures : List (α × α)} (h : pairUp bits = .odd a pures) :
    ofList pad coerce bits =
      .twicePlusOne (pad a) (ofList (Prod.map pad pad) (Prod.map coerce coerce) pures) := by
  rw [ofList]
  split
  · next h' => rw [h] at h'; cases h'
  · next a' pures' h' =>
      rw [h] at h'
      injection h' with ha hp
      subst ha; subst hp; rfl
  · next h' => rw [h] at h'; cases h'

/-- Equation lemma for `PowerList.ofList` when `pairUp bits = .even ab pures`. -/
theorem ofList_of_pairUp_even {α : Type u} {β : Type v} (pad : α → β) (coerce : α × α → β)
    {bits : List α} {ab : α × α} {pures : List (α × α)} (h : pairUp bits = .even ab pures) :
    ofList pad coerce bits =
      .twicePlusOne (coerce ab) (ofList (Prod.map pad pad) (Prod.map coerce coerce) pures) := by
  rw [ofList]
  split
  · next h' => rw [h] at h'; cases h'
  · next h' => rw [h] at h'; cases h'
  · next ab' pures' h' =>
      rw [h] at h'
      injection h' with hab hp
      subst hab; subst hp; rfl

/-- The depth of `PowerList.ofList pad coerce bits` is `Nat.log 2 (bits.length + 1)`. -/
theorem depth_ofList :
    ∀ {α : Type u} {β : Type v} (pad : α → β) (coerce : α × α → β) (bits : List α),
      (ofList pad coerce bits).depth = Nat.log 2 (bits.length + 1)
  | _, _, pad, coerce, bits => by
      rw [ofList]
      split
      · next h =>
          have hnil := eq_nil_of_pairUp_empty h
          subst hnil
          simp
      · next a pures h =>
          have hlen := length_eq_of_pairUp_odd h
          have : pures.length < bits.length := by omega
          have ih := depth_ofList (Prod.map pad pad) (Prod.map coerce coerce) pures
          simp only [depth_twicePlusOne, ih]
          symm
          rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
          have hlo : 2 ^ Nat.log 2 (pures.length + 1) ≤ pures.length + 1 :=
            Nat.pow_log_le_self 2 (by omega)
          have hhi : pures.length + 1 < 2 ^ (Nat.log 2 (pures.length + 1) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) (pures.length + 1)
          rw [pow_succ, pow_succ]
          omega
      · next ab pures h =>
          have hlen := length_eq_of_pairUp_even h
          have : pures.length < bits.length := by omega
          have ih := depth_ofList (Prod.map pad pad) (Prod.map coerce coerce) pures
          simp only [depth_twicePlusOne, ih]
          symm
          rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
          have hlo : 2 ^ Nat.log 2 (pures.length + 1) ≤ pures.length + 1 :=
            Nat.pow_log_le_self 2 (by omega)
          have hhi : pures.length + 1 < 2 ^ (Nat.log 2 (pures.length + 1) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) (pures.length + 1)
          rw [pow_succ, pow_succ]
          omega
termination_by _ _ _ _ bits => bits.length

private theorem flatMap_flatMap_pair {α : Type u} {γ : Type w} (f : α → List γ)
    (l : List (α × α)) :
    (l.flatMap (fun p ↦ [p.1, p.2])).flatMap f = l.flatMap (fun p ↦ f p.1 ++ f p.2) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
      List.append_assoc, ih]

/-- General traversal-preservation invariant for `PowerList.ofList` (Section 3.3). -/
theorem flatMap_toList_ofList :
    ∀ {α : Type u} {β : Type v} {γ : Type w} (pad : α → β) (coerce : α × α → β)
      (evalA : α → List γ) (evalB : β → List γ),
      (∀ x, evalB (pad x) = evalA x) →
      (∀ p, evalB (coerce p) = evalA p.1 ++ evalA p.2) →
      ∀ bits : List α,
        (ofList pad coerce bits).toList.flatMap evalB = bits.flatMap evalA
  | α, β, _, pad, coerce, evalA, evalB, hpad, hcoerce, bits => by
      rw [ofList]
      have hpad' : ∀ p : α × α,
          (fun q : β × β ↦ evalB q.1 ++ evalB q.2) (Prod.map pad pad p) =
            evalA p.1 ++ evalA p.2 := fun ⟨x, y⟩ ↦ by
        simp only [Prod.map_apply, hpad]
      have hcoerce' : ∀ p : (α × α) × (α × α),
          (fun q : β × β ↦ evalB q.1 ++ evalB q.2) (Prod.map coerce coerce p) =
            (evalA p.1.1 ++ evalA p.1.2) ++ (evalA p.2.1 ++ evalA p.2.2) := fun ⟨p₁, p₂⟩ ↦ by
        simp only [Prod.map_apply, hcoerce]
      split
      · next h =>
          have hnil := eq_nil_of_pairUp_empty h
          subst hnil
          simp
      · next a pures h =>
          have hlen := length_eq_of_pairUp_odd h
          have : pures.length < bits.length := by omega
          have ih := flatMap_toList_ofList (Prod.map pad pad) (Prod.map coerce coerce)
            (fun p ↦ evalA p.1 ++ evalA p.2) (fun q ↦ evalB q.1 ++ evalB q.2)
            hpad' hcoerce' pures
          have hbits : bits = a :: pures.flatMap (fun p ↦ [p.1, p.2]) := by
            have hto := toList_pairUp bits
            rw [h] at hto
            exact hto.symm
          rw [toList_twicePlusOne, List.flatMap_cons, flatMap_flatMap_pair, ih, hpad, hbits,
            List.flatMap_cons, flatMap_flatMap_pair]
      · next ab pures h =>
          have hlen := length_eq_of_pairUp_even h
          have : pures.length < bits.length := by omega
          have ih := flatMap_toList_ofList (Prod.map pad pad) (Prod.map coerce coerce)
            (fun p ↦ evalA p.1 ++ evalA p.2) (fun q ↦ evalB q.1 ++ evalB q.2)
            hpad' hcoerce' pures
          have hbits : bits = ab.1 :: ab.2 :: pures.flatMap (fun p ↦ [p.1, p.2]) := by
            have hto := toList_pairUp bits
            rw [h] at hto
            exact hto.symm
          rw [toList_twicePlusOne, List.flatMap_cons, flatMap_flatMap_pair, ih, hcoerce, hbits,
            List.flatMap_cons, List.flatMap_cons, flatMap_flatMap_pair, List.append_assoc]
termination_by _ _ _ _ _ _ _ _ _ bits => bits.length

/-- If `pad` and `coerce` always produce values satisfying `P`, then every element of
`(PowerList.ofList pad coerce bits).toList` satisfies `P`. -/
theorem mem_toList_ofList :
    ∀ {α : Type u} {β : Type v} (pad : α → β) (coerce : α × α → β) (P : β → Prop),
      (∀ x, P (pad x)) → (∀ p, P (coerce p)) →
      ∀ (bits : List α) {y : β}, y ∈ (ofList pad coerce bits).toList → P y
  | α, β, pad, coerce, P, hpad, hcoerce, bits, y, hy => by
      rw [ofList] at hy
      have hpad' : ∀ p : α × α, (fun q : β × β ↦ P q.1 ∧ P q.2) (Prod.map pad pad p) :=
        fun p ↦ ⟨hpad p.1, hpad p.2⟩
      have hcoerce' : ∀ p : (α × α) × (α × α),
          (fun q : β × β ↦ P q.1 ∧ P q.2) (Prod.map coerce coerce p) :=
        fun p ↦ ⟨hcoerce p.1, hcoerce p.2⟩
      split at hy
      · simp at hy
      · next a pures h =>
          have hlen := length_eq_of_pairUp_odd h
          have : pures.length < bits.length := by omega
          rw [toList_twicePlusOne, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact hpad a
          · rw [List.mem_flatMap] at hy'
            rcases hy' with ⟨q, hq, hyq⟩
            have hPq := mem_toList_ofList (Prod.map pad pad) (Prod.map coerce coerce)
              (fun q ↦ P q.1 ∧ P q.2) hpad' hcoerce' pures hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hyq
            rcases hyq with rfl | rfl
            · exact hPq.1
            · exact hPq.2
      · next ab pures h =>
          have hlen := length_eq_of_pairUp_even h
          have : pures.length < bits.length := by omega
          rw [toList_twicePlusOne, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact hcoerce ab
          · rw [List.mem_flatMap] at hy'
            rcases hy' with ⟨q, hq, hyq⟩
            have hPq := mem_toList_ofList (Prod.map pad pad) (Prod.map coerce coerce)
              (fun q ↦ P q.1 ∧ P q.2) hpad' hcoerce' pures hq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hyq
            rcases hyq with rfl | rfl
            · exact hPq.1
            · exact hPq.2
termination_by _ _ _ _ _ _ _ bits _ _ => bits.length

end PowerList

namespace AlternatingPowerList

/-- Depth of an alternating power list (`0` for `zero`, `rest.depth + 1` for
`twicePlusOne _ rest`). -/
def depth {ω : Type u} {η : Type v} : AlternatingPowerList ω η → ℕ
  | .zero => 0
  | .twicePlusOne _ rest => rest.depth + 1

/-- Infix traversal of an alternating power list parameterized by element traversals `f` and `g`.
-/
def toList {ω : Type u} {η : Type v} {γ : Type w} (f : ω → List γ) (g : η → List γ) :
    AlternatingPowerList ω η → List γ
  | .zero => []
  | .twicePlusOne w rest => f w ++ rest.toList.flatMap (fun p ↦ g p.1 ++ f p.2)

/-- Total pairing pass on an alternating power list of length at least `3` (`pass`, Section 3.2,
lines 265–269). -/
def pass {α : Type u} (left : BinaryTree α) (pair : α × BinaryTree α)
    (apl : PowerList ((α × BinaryTree α) × (α × BinaryTree α))) :
    AlternatingPowerList (BinaryTree α) α :=
  let joinUp : (α × BinaryTree α) × (α × BinaryTree α) → α × BinaryTree α
    | ((single, l), (root, r)) => (single, .node root l r)
  .twicePlusOne (.node pair.1 left pair.2) (apl.map joinUp)

/-- `pass` preserves the infix traversal of an alternating power list of trees and labels. -/
theorem toList_pass {α : Type u} (left : BinaryTree α) (pair : α × BinaryTree α)
    (apl : PowerList ((α × BinaryTree α) × (α × BinaryTree α))) :
    (pass left pair apl).toList Papers.arxiv_1401_7886.toList (fun x ↦ [x]) =
      (AlternatingPowerList.twicePlusOne left (.twicePlusOne pair apl)).toList
        Papers.arxiv_1401_7886.toList (fun x ↦ [x]) := by
  simp only [pass, toList, PowerList.toList_twicePlusOne, PowerList.toList_map,
    List.flatMap_cons, List.flatMap_map, List.append_assoc, toList_node]
  congr 1
  congr 1
  congr 1
  induction apl.toList with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
      List.append_assoc, ih]

/-- Total iterative pairing loop on alternating power lists (`loop`, Section 3.2, lines 270–274).
-/
def loop {α : Type u} : AlternatingPowerList (BinaryTree α) α → BinaryTree α
  | .zero => .nil
  | .twicePlusOne tree .zero => tree
  | .twicePlusOne tree (.twicePlusOne pair apl) => loop (pass tree pair apl)
termination_by apl => apl.depth
decreasing_by
  simp [depth, pass, PowerList.depth_map]

/-- `loop` returns `.nil` on the empty alternating power list. -/
@[simp] theorem loop_zero {α : Type u} :
    loop (.zero : AlternatingPowerList (BinaryTree α) α) = .nil := by
  rw [loop]

/-- `loop` returns `tree` on a singleton alternating power list. -/
@[simp] theorem loop_twicePlusOne_zero {α : Type u} (tree : BinaryTree α) :
    loop (.twicePlusOne tree .zero) = tree := by
  rw [loop]

/-- `loop` steps via `pass` on an alternating power list of length at least `3`. -/
@[simp] theorem loop_twicePlusOne_twicePlusOne {α : Type u} (tree : BinaryTree α)
    (pair : α × BinaryTree α) (apl : PowerList ((α × BinaryTree α) × (α × BinaryTree α))) :
    loop (.twicePlusOne tree (.twicePlusOne pair apl)) = loop (pass tree pair apl) := by
  rw [loop]

/-- Explicit unfolding of `pass` in terms of `PowerList.map`. -/
theorem pass_eq {α : Type u} (left : BinaryTree α) (pair : α × BinaryTree α)
    (apl : PowerList ((α × BinaryTree α) × (α × BinaryTree α))) :
    pass left pair apl =
      .twicePlusOne (.node pair.1 left pair.2)
        (apl.map fun ((single, l), (root, r)) ↦ (single, .node root l r)) := by
  rfl

/-- `loop` preserves the infix traversal of any alternating power list of trees and labels. -/
theorem toList_loop {α : Type u} (apl : AlternatingPowerList (BinaryTree α) α) :
    Papers.arxiv_1401_7886.toList (loop apl) = apl.toList Papers.arxiv_1401_7886.toList
      (fun x ↦ [x]) := by
  match apl with
  | .zero =>
    rw [loop]
    simp [toList]
  | .twicePlusOne tree .zero =>
    rw [loop]
    simp [toList]
  | .twicePlusOne tree (.twicePlusOne pair rest) =>
    rw [loop]
    have ih := toList_loop (pass tree pair rest)
    rw [ih, toList_pass]
termination_by apl.depth
decreasing_by
  simp [depth, pass, PowerList.depth_map]

/-- If every tree stored in a nonempty alternating power list `apl` satisfies `IsFullAt h`, then
`loop apl` satisfies `IsFullAt (rest.depth + h)`. -/
theorem isFullAt_loop {α : Type u} :
    ∀ (h : ℕ) (tree : BinaryTree α) (rest : PowerList (α × BinaryTree α)),
      IsFullAt h tree → (∀ p ∈ rest.toList, IsFullAt h p.2) →
      IsFullAt (rest.depth + h) (loop (.twicePlusOne tree rest))
  | h, tree, .zero, htree, _ => by
      rw [loop]
      simpa using htree
  | h, tree, .twicePlusOne pair apl, htree, hrest => by
      rw [loop]
      dsimp only [pass]
      have hpair : IsFullAt h pair.2 := hrest pair (by simp)
      let joinUp : (α × BinaryTree α) × (α × BinaryTree α) → α × BinaryTree α :=
        fun ((single, l), (root, r)) ↦ (single, BinaryTree.node root l r)
      have hap : ∀ q ∈ (apl.map joinUp).toList, IsFullAt (h + 1) q.2 := by
        intro q hq
        rw [PowerList.toList_map, List.mem_map] at hq
        rcases hq with ⟨⟨⟨s, l⟩, ⟨r, r'⟩⟩, hmem, rfl⟩
        have hl : IsFullAt h l := hrest (s, l) (by
          rw [PowerList.toList_twicePlusOne, List.mem_cons]
          right
          exact List.mem_flatMap.mpr ⟨((s, l), (r, r')), hmem, by simp⟩)
        have hr : IsFullAt h r' := hrest (r, r') (by
          rw [PowerList.toList_twicePlusOne, List.mem_cons]
          right
          exact List.mem_flatMap.mpr ⟨((s, l), (r, r')), hmem, by simp⟩)
        exact .node hl hr
      have ih := isFullAt_loop (h + 1) (.node pair.1 tree pair.2) (apl.map joinUp)
        (.node htree hpair) hap
      have hdepth : (apl.map joinUp).depth + (h + 1) =
          (PowerList.twicePlusOne pair apl).depth + h := by
        rw [PowerList.depth_map, PowerList.depth_twicePlusOne]
        omega
      exact hdepth ▸ ih
termination_by _ _ rest _ _ => rest.depth
decreasing_by
  simp [PowerList.depth_map]

/-- Build an alternating power list from a regular list (`AlternatingPowerList.of_list`,
Section 3.3, lines 345–350). -/
def ofList {α : Type u} {ω : Type v} {η : Type w}
    (leaf : ω) (up : α → ω) (idFn : α → η) : List α → AlternatingPowerList ω η
  | [] => .zero
  | a :: l =>
      let pad x := (idFn x, leaf)
      let coerce (p : α × α) := (idFn p.1, up p.2)
      .twicePlusOne (up a) (PowerList.ofList pad coerce l)

end AlternatingPowerList

namespace Total

variable {α : Type u}

/-- Singleton binary tree (`singleton`, Section 3.3, line 352). -/
def singleton (x : α) : BinaryTree α :=
  .node x .nil .nil

/-- `Total.singleton x` is `.node x .nil .nil`. -/
theorem singleton_eq (x : α) : singleton x = .node x .nil .nil := by rfl

/-- Total balancing algorithm without partial functions (`balance`, Section 3.3, lines 353–354).
-/
def balance (l : List α) : BinaryTree α :=
  AlternatingPowerList.loop (AlternatingPowerList.ofList .nil singleton id l)

/-- `Total.balance` maps `[]` to `.nil`. -/
@[simp] theorem balance_nil : balance ([] : List α) = .nil := by
  simp [balance, AlternatingPowerList.ofList]

/-- `Total.balance` on `a :: tail` loops over `twicePlusOne (singleton a) (PowerList.ofList ...)`.
-/
theorem balance_cons (a : α) (tail : List α) :
    balance (a :: tail) =
      AlternatingPowerList.loop
        (.twicePlusOne (singleton a)
          (PowerList.ofList (fun x ↦ (x, .nil)) (fun p : α × α ↦ (p.1, singleton p.2)) tail)) := by
  rfl

/-- The total Section 3 balancing algorithm preserves the infix traversal of every list. -/
theorem toList_balance (l : List α) : toList (balance l) = l := by
  cases l with
  | nil =>
    simp [balance, AlternatingPowerList.ofList]
  | cons a tail =>
    unfold balance AlternatingPowerList.ofList
    rw [AlternatingPowerList.toList_loop]
    simp only [AlternatingPowerList.toList]
    have hhead : toList (singleton a) = [a] := by simp [singleton]
    rw [hhead, List.singleton_append]
    congr 1
    have hflat := PowerList.flatMap_toList_ofList
      (fun x ↦ (x, (.nil : BinaryTree α)))
      (fun p : α × α ↦ (p.1, singleton p.2))
      (fun x ↦ [x])
      (fun p : α × BinaryTree α ↦ [p.1] ++ toList p.2)
      (fun x ↦ by simp)
      (fun p ↦ by simp [singleton])
      tail
    simpa using hflat

/-- The total Section 3 balancing algorithm constructs a full binary tree at height index
`0` (for `l = []`) or `Nat.log 2 l.length + 1` (for `l ≠ []`). -/
theorem isFullAt_balance (l : List α) :
    IsFullAt (if l = [] then 0 else Nat.log 2 l.length + 1) (balance l) := by
  cases l with
  | nil =>
    simp only [↓reduceIte, balance, AlternatingPowerList.ofList, AlternatingPowerList.loop]
    exact .leaf0
  | cons a tail =>
    simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons]
    unfold balance AlternatingPowerList.ofList
    have hmem : ∀ p ∈ (PowerList.ofList (fun x ↦ (x, (.nil : BinaryTree α)))
        (fun p : α × α ↦ (p.1, singleton p.2)) tail).toList, IsFullAt 1 p.2 :=
      fun p hp ↦ PowerList.mem_toList_ofList
        (fun x ↦ (x, (.nil : BinaryTree α)))
        (fun p : α × α ↦ (p.1, singleton p.2))
        (fun q : α × BinaryTree α ↦ IsFullAt 1 q.2)
        (fun _ ↦ .leaf1)
        (fun q ↦ isFullAt_singleton q.2)
        tail hp
    have hfull := AlternatingPowerList.isFullAt_loop 1 (singleton a)
      (PowerList.ofList (fun x ↦ (x, (.nil : BinaryTree α)))
        (fun p : α × α ↦ (p.1, singleton p.2)) tail)
      (isFullAt_singleton a) hmem
    rw [PowerList.depth_ofList] at hfull
    exact hfull

/-- The total Section 3 balancing algorithm produces a tree of optimal height. -/
theorem height_balance (l : List α) :
    (balance l).height = if l = [] then 0 else Nat.log 2 l.length + 1 := by
  by_cases hne : l = []
  · subst hne
    simp [balance, AlternatingPowerList.ofList, BinaryTree.height]
  · simp only [hne, ↓reduceIte]
    have hfull := isFullAt_balance l
    simp only [hne, ↓reduceIte] at hfull
    have hnum : (balance l).numNodes = l.length := by
      rw [← length_toList, toList_balance]
    have hnum_ne : (balance l).numNodes ≠ 0 := by
      rw [hnum]
      exact (List.length_pos_iff.mpr hne).ne'
    rw [← hnum] at hfull ⊢
    exact height_eq_of_isFullAt_log_add_one hnum_ne hfull

end Total

end Papers.arxiv_1401_7886

end
