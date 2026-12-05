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

public import Papers.arxiv_1401_7886.PowerList

/-!
# Sections 4–5: Structural Coq Implementation and Order-Preservation Theorem

Formalization of Sections 4 and 5 of Guyslain Naves and Arnaud Spiwack, *Balancing lists: a
proof pearl* (`arXiv:1401.7886`, lines 365–567).

We define the height-indexed recursive power lists `IndexedPowerList.T`/`U` and alternating
power lists `IndexedAPL.T`/`U`, the structurally recursive `pass` and `loop` producing
`FullTree α k` (Section 4.1), the `{1, 2}`-digit non-uniform `BinaryList` with `cons`,
`ofList`, and `twice`, and the structurally recursive initialization `balance` (Section 4.2).
Following Section 5, we define traversal functions for every intermediate structure, prove
order preservation for each intermediate step, and establish the main theorem
`balance_preserves_order`, together with exact height optimality, equivalence with the Section 3
algorithm, and balanced binary-search-tree preservation on sorted lists.

## Main definitions

- `Papers.arxiv_1401_7886.IndexedPowerList.T` / `U` / `zero` / `tpo` / `mapT` /
  `ofBinaryList`: height-indexed recursive power lists (Section 4, lines 379–396, 495–503).
- `Papers.arxiv_1401_7886.IndexedAPL.T` / `U` / `zero` / `tpo` / `ofBinaryList` / `ofList`:
  height-indexed alternating power lists (Section 4, lines 398, 513–527).
- `Papers.arxiv_1401_7886.BinaryList`, `BinaryList.cons`, `BinaryList.ofList`,
  `BinaryList.twice`: `{1, 2}`-digit non-uniform binary lists (Section 4.2, lines 438–486).
- `Papers.arxiv_1401_7886.pass`, `loop`, `singleton`, `balance`: structurally recursive full
  tree balancing (Sections 4.1–4.2, lines 419–422, 528–535).

## Main results

- `Papers.arxiv_1401_7886.balance_preserves_order`: `listOfFullTree (balance l) = l`
  (Section 5, lines 559–560).
- `Papers.arxiv_1401_7886.balance_height` and `height_toBinaryTree_balance`: exact height
  `0` for `[]` and `Nat.log 2 l.length + 1` for nonempty lists.
- `Papers.arxiv_1401_7886.BinaryList.twice_cons` and `toBinaryTree_balance_eq_total_balance`:
  exact structural equivalence between the Section 3 OCaml algorithm and the Section 4 Coq
  algorithm.
- `Papers.arxiv_1401_7886.ordered_toBinaryTree_balance`: sorted lists become balanced ordered
  binary search trees (Section 1 remark, line 57).
-/

public section

namespace Papers.arxiv_1401_7886

universe u v w

namespace IndexedPowerList

/-- Recursively defined height-indexed power list (`PowerList.T`, Section 4, lines 380–384).

Exposed so that `T α 0 = PUnit` and `T α (k + 1) = α × T (α × α) k` reduce definitionally in
dependent signatures such as `pass` and `loop`. -/
@[expose] def T (α : Type u) : ℕ → Type u
  | 0 => PUnit
  | k + 1 => α × T (α × α) k

/-- Existentially height-indexed power list (`PowerList.U`, Section 4, line 391). -/
abbrev U (α : Type u) : Type u :=
  Σ k : ℕ, T α k

/-- Empty existentially indexed power list (`PowerList.zero`, Section 4, line 392). -/
def zero {α : Type u} : U α :=
  ⟨0, PUnit.unit⟩

/-- Constructor prepending an element to an existentially indexed power list (`PowerList.tpo`,
Section 4, lines 393–395). -/
def tpo {α : Type u} (a : α) (l : U (α × α)) : U α :=
  ⟨l.1 + 1, (a, l.2)⟩

/-- Non-uniform map over an indexed power list of depth `k`. -/
def mapT {α : Type u} {β : Type v} : ∀ {k : ℕ}, (α → β) → T α k → T β k
  | 0, _, _ => PUnit.unit
  | _ + 1, f, (x, xs) => (f x, mapT (Prod.map f f) xs)

/-- In-order traversal of `IndexedPowerList.T`. -/
def toListT {α : Type u} : ∀ {k : ℕ}, T α k → List α
  | 0, _ => []
  | _ + 1, (x, xs) => x :: (toListT xs).flatMap (fun p ↦ [p.1, p.2])

/-- In-order traversal of `IndexedPowerList.U`. -/
def toListU {α : Type u} (u : U α) : List α :=
  toListT u.2

/-- Traversal of `IndexedPowerList.zero` is empty. -/
@[simp] theorem toListU_zero {α : Type u} : toListU (zero : U α) = [] := by rfl

/-- Traversal of `IndexedPowerList.tpo` prepends the head and unpacks tail pairs. -/
@[simp] theorem toListU_tpo {α : Type u} (a : α) (l : U (α × α)) :
    toListU (tpo a l) = a :: (toListU l).flatMap (fun p ↦ [p.1, p.2]) := by rfl

private theorem length_flatMap_pair {α : Type u} (l : List (α × α)) :
    (l.flatMap (fun p ↦ [p.1, p.2])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Every `xs : IndexedPowerList.T α k` has length `2 ^ k - 1`. -/
theorem length_toListT : ∀ {α : Type u} {k : ℕ} (xs : T α k), (toListT xs).length = 2 ^ k - 1
  | _, 0, _ => rfl
  | _, k + 1, (_, xs) => by
      have ih := length_toListT xs
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      simp only [toListT, List.length_cons, length_flatMap_pair, ih, pow_succ]
      omega

private theorem flatMap_pair_map {α : Type u} {β : Type v} (f : α → β) (l : List (α × α)) :
    (l.map (Prod.map f f)).flatMap (fun p ↦ [p.1, p.2]) =
      (l.flatMap (fun p ↦ [p.1, p.2])).map f := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
    rfl

/-- `IndexedPowerList.mapT` commutes with `IndexedPowerList.toListT`. -/
theorem toListT_mapT :
    ∀ {α : Type u} {β : Type v} {k : ℕ} (f : α → β) (xs : T α k),
      toListT (mapT f xs) = (toListT xs).map f
  | _, _, 0, _, _ => rfl
  | _, _, _ + 1, f, (_, xs) => by
      simp only [mapT, toListT, List.map_cons, toListT_mapT (Prod.map f f) xs, flatMap_pair_map]

/-- Erase the index `k` of `IndexedPowerList.T α k` to obtain a Section 3 `PowerList α`. -/
def toPowerListT {α : Type u} : ∀ {k : ℕ}, T α k → PowerList α
  | 0, _ => .zero
  | _ + 1, (x, xs) => .twicePlusOne x (toPowerListT xs)

/-- Erase the index of `IndexedPowerList.U α` to obtain a Section 3 `PowerList α`. -/
def toPowerListU {α : Type u} (u : U α) : PowerList α :=
  toPowerListT u.2

/-- Erasing `IndexedPowerList.zero` gives `PowerList.zero`. -/
@[simp] theorem toPowerListU_zero {α : Type u} :
    toPowerListU (zero : U α) = .zero := by rfl

/-- Erasing `IndexedPowerList.tpo` gives `PowerList.twicePlusOne`. -/
@[simp] theorem toPowerListU_tpo {α : Type u} (a : α) (l : U (α × α)) :
    toPowerListU (tpo a l) = .twicePlusOne a (toPowerListU l) := by rfl

/-- Erasing `IndexedPowerList.mapT` commutes with `PowerList.map`. -/
theorem toPowerListT_mapT :
    ∀ {α : Type u} {β : Type v} {k : ℕ} (f : α → β) (xs : T α k),
      toPowerListT (mapT f xs) = (toPowerListT xs).map f
  | _, _, 0, _, _ => by simp [toPowerListT]
  | _, _, _ + 1, f, (_, xs) => by
      simp only [mapT, toPowerListT, PowerList.map_twicePlusOne,
        toPowerListT_mapT (Prod.map f f) xs]

end IndexedPowerList

namespace IndexedAPL

/-- Recursively defined height-indexed alternating power list (`AlternatingPowerList.T`,
Section 4, line 398). -/
@[expose] def T (ω : Type u) (η : Type v) : ℕ → Type (max u v)
  | 0 => PUnit
  | k + 1 => ω × IndexedPowerList.T (η × ω) k

/-- Existentially height-indexed alternating power list (`AlternatingPowerList.U`, Section 4,
line 398). -/
abbrev U (ω : Type u) (η : Type v) : Type (max u v) :=
  Σ k : ℕ, T ω η k

/-- Empty existentially indexed alternating power list (`AlternatingPowerList.zero`). -/
def zero {ω : Type u} {η : Type v} : U ω η :=
  ⟨0, PUnit.unit⟩

/-- Prepend an odd-position element and an indexed power list of pairs
(`AlternatingPowerList.tpo`). -/
def tpo {ω : Type u} {η : Type v} (a : ω) (l : IndexedPowerList.U (η × ω)) : U ω η :=
  ⟨l.1 + 1, (a, l.2)⟩

/-- In-order traversal of `IndexedAPL.T` parameterized by element traversals `f` and `g`. -/
def toListT {ω : Type u} {η : Type v} {γ : Type w} (f : ω → List γ) (g : η → List γ) :
    ∀ {k : ℕ}, T ω η k → List γ
  | 0, _ => []
  | _ + 1, (w, rest) => f w ++ (IndexedPowerList.toListT rest).flatMap (fun p ↦ g p.1 ++ f p.2)

/-- In-order traversal of `IndexedAPL.U`. -/
def toListU {ω : Type u} {η : Type v} {γ : Type w} (f : ω → List γ) (g : η → List γ)
    (u : U ω η) : List γ :=
  toListT f g u.2

/-- Traversal of `IndexedAPL.zero` is empty. -/
@[simp] theorem toListU_zero {ω : Type u} {η : Type v} {γ : Type w}
    (f : ω → List γ) (g : η → List γ) : toListU f g (zero : U ω η) = [] := by rfl

/-- Traversal of `IndexedAPL.tpo`. -/
@[simp] theorem toListU_tpo {ω : Type u} {η : Type v} {γ : Type w}
    (f : ω → List γ) (g : η → List γ) (a : ω) (l : IndexedPowerList.U (η × ω)) :
    toListU f g (tpo a l) =
      f a ++ (IndexedPowerList.toListU l).flatMap (fun p ↦ g p.1 ++ f p.2) := by rfl

/-- Erase the height index of `IndexedAPL.T` to obtain a Section 3 `AlternatingPowerList`. -/
def toAPLT {ω : Type u} {η : Type v} : ∀ {k : ℕ}, T ω η k → AlternatingPowerList ω η
  | 0, _ => .zero
  | _ + 1, (w, rest) => .twicePlusOne w (IndexedPowerList.toPowerListT rest)

/-- Erase the height index of `IndexedAPL.U` to obtain a Section 3 `AlternatingPowerList`. -/
def toAPLU {ω : Type u} {η : Type v} (u : U ω η) : AlternatingPowerList ω η :=
  toAPLT u.2

end IndexedAPL

/-- Height-preserving pairing pass on indexed alternating power lists of `FullTree`s (`pass`,
Section 4.1, lines 419–420). -/
def pass {α : Type u} {k p : ℕ} :
    IndexedAPL.T (FullTree α (p + 1)) α (k + 2) →
      IndexedAPL.T (FullTree α (p + 2)) α (k + 1)
  | (left, ((root, right), apl)) =>
      let joinUp :
          (α × FullTree α (p + 1)) × (α × FullTree α (p + 1)) → α × FullTree α (p + 2)
        | ((single, l), (r, r')) => (single, .node l r r')
      (.node left root right, IndexedPowerList.mapT joinUp apl)

/-- `pass` preserves the infix traversal of an indexed alternating power list of `FullTree`s. -/
theorem toListT_pass {α : Type u} {k p : ℕ}
    (l : IndexedAPL.T (FullTree α (p + 1)) α (k + 2)) :
    IndexedAPL.toListT listOfFullTreeN (fun x ↦ [x]) (pass l) =
      IndexedAPL.toListT listOfFullTreeN (fun x ↦ [x]) l := by
  rcases l with ⟨left, ⟨⟨root, right⟩, apl⟩⟩
  simp only [pass, IndexedAPL.toListT, IndexedPowerList.toListT, IndexedPowerList.toListT_mapT,
    List.flatMap_cons, List.flatMap_map, List.append_assoc, listOfFullTreeN_node]
  congr 1
  congr 1
  congr 1
  induction IndexedPowerList.toListT apl with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
      List.append_assoc, ih]

/-- Structurally recursive loop turning a nonempty indexed alternating power list of `FullTree`s
into a single `FullTree` (`loop`, Section 4.1, lines 421–422). -/
def loop {α : Type u} :
    ∀ {k p : ℕ}, IndexedAPL.T (FullTree α (p + 1)) α (k + 1) → FullTree α (k + (p + 1))
  | 0, p, (t, _) => t.cast (Nat.zero_add (p + 1)).symm
  | k + 1, p, l => (loop (pass l)).cast (Nat.succ_add_eq_add_succ k (p + 1)).symm

/-- `loop` preserves the infix traversal of a nonempty indexed alternating power list of
`FullTree`s. -/
theorem listOfFullTreeN_loop {α : Type u} :
    ∀ {k p : ℕ} (l : IndexedAPL.T (FullTree α (p + 1)) α (k + 1)),
      listOfFullTreeN (loop l) = IndexedAPL.toListT listOfFullTreeN (fun x ↦ [x]) l
  | 0, _, (t, _) => by
      simp [loop, IndexedAPL.toListT, IndexedPowerList.toListT]
  | k + 1, _, l => by
      simp only [loop, listOfFullTreeN_cast, listOfFullTreeN_loop (pass l), toListT_pass]

/-- Non-uniform inductive type of lists structured by bijective base-2 (`{1, 2}`-digit)
representation (`BinaryList.T`, Section 4.2, lines 438–443). -/
inductive BinaryList : Type u → Type (u + 1) where
  /-- Empty binary list (`zero`, empty digit string). -/
  | zero {α : Type u} : BinaryList α
  /-- Digit `1` (`tpo`, "twice plus one"): one element plus a tail of pairs. -/
  | tpo {α : Type u} : α → BinaryList (α × α) → BinaryList α
  /-- Digit `2` (`tpt`, "twice plus two"): two elements plus a tail of pairs. -/
  | tpt {α : Type u} : α → α → BinaryList (α × α) → BinaryList α

namespace BinaryList

/-- Number of `{1, 2}` digits in a `BinaryList`. -/
def depth : ∀ {α : Type u}, BinaryList α → ℕ
  | _, .zero => 0
  | _, .tpo _ l => depth l + 1
  | _, .tpt _ _ l => depth l + 1

/-- The empty binary list has depth `0`. -/
@[simp] theorem depth_zero {α : Type u} : (BinaryList.zero : BinaryList α).depth = 0 := by rfl

/-- `tpo` increments depth by `1`. -/
@[simp] theorem depth_tpo {α : Type u} (a : α) (l : BinaryList (α × α)) :
    (BinaryList.tpo a l).depth = l.depth + 1 := by rfl

/-- `tpt` increments depth by `1`. -/
@[simp] theorem depth_tpt {α : Type u} (a b : α) (l : BinaryList (α × α)) :
    (BinaryList.tpt a b l).depth = l.depth + 1 := by rfl

/-- In-order traversal of a `BinaryList`. -/
def toList : ∀ {α : Type u}, BinaryList α → List α
  | _, .zero => []
  | _, .tpo a l => a :: (toList l).flatMap (fun p ↦ [p.1, p.2])
  | _, .tpt a b l => a :: b :: (toList l).flatMap (fun p ↦ [p.1, p.2])

/-- Traversal of `BinaryList.zero` is empty. -/
@[simp] theorem toList_zero {α : Type u} : (BinaryList.zero : BinaryList α).toList = [] := by rfl

/-- Traversal of `BinaryList.tpo`. -/
@[simp] theorem toList_tpo {α : Type u} (a : α) (l : BinaryList (α × α)) :
    (BinaryList.tpo a l).toList = a :: l.toList.flatMap (fun p ↦ [p.1, p.2]) := by rfl

/-- Traversal of `BinaryList.tpt`. -/
@[simp] theorem toList_tpt {α : Type u} (a b : α) (l : BinaryList (α × α)) :
    (BinaryList.tpt a b l).toList = a :: b :: l.toList.flatMap (fun p ↦ [p.1, p.2]) := by rfl

private theorem length_flatMap_pair {α : Type u} (l : List (α × α)) :
    (l.flatMap (fun p ↦ [p.1, p.2])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Every `BinaryList` has depth `Nat.log 2 (l.toList.length + 1)` (bijective base-2 length). -/
theorem depth_eq_log :
    ∀ {α : Type u} (l : BinaryList α), l.depth = Nat.log 2 (l.toList.length + 1)
  | _, .zero => rfl
  | _, .tpo _ l => by
      have ih := depth_eq_log l
      simp only [depth_tpo, toList_tpo, List.length_cons, length_flatMap_pair, ih]
      symm
      rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
      have hlo : 2 ^ Nat.log 2 (l.toList.length + 1) ≤ l.toList.length + 1 :=
        Nat.pow_log_le_self 2 (by omega)
      have hhi : l.toList.length + 1 < 2 ^ (Nat.log 2 (l.toList.length + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (l.toList.length + 1)
      rw [pow_succ, pow_succ]
      omega
  | _, .tpt _ _ l => by
      have ih := depth_eq_log l
      simp only [depth_tpt, toList_tpt, List.length_cons, length_flatMap_pair, ih]
      symm
      rw [Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)]
      have hlo : 2 ^ Nat.log 2 (l.toList.length + 1) ≤ l.toList.length + 1 :=
        Nat.pow_log_le_self 2 (by omega)
      have hhi : l.toList.length + 1 < 2 ^ (Nat.log 2 (l.toList.length + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (l.toList.length + 1)
      rw [pow_succ, pow_succ]
      omega

/-- Prepend an element to a `BinaryList` (`BinaryList.cons`, Section 4.2, lines 452–457). -/
def cons : ∀ {α : Type u}, α → BinaryList α → BinaryList α
  | _, a, .zero => .tpo a .zero
  | _, a, .tpo b l => .tpt a b l
  | _, a, .tpt b c l => .tpo a (cons (b, c) l)

/-- `cons` on `zero` yields `tpo a zero`. -/
@[simp] theorem cons_zero {α : Type u} (a : α) : cons a .zero = .tpo a .zero := by rfl

/-- `cons` on `tpo b l` yields `tpt a b l`. -/
@[simp] theorem cons_tpo {α : Type u} (a b : α) (l : BinaryList (α × α)) :
    cons a (.tpo b l) = .tpt a b l := by rfl

/-- `cons` on `tpt b c l` propagates a carry via `cons (b, c) l`. -/
@[simp] theorem cons_tpt {α : Type u} (a b c : α) (l : BinaryList (α × α)) :
    cons a (.tpt b c l) = .tpo a (cons (b, c) l) := by rfl

/-- `BinaryList.cons` prepends `a` to the underlying list. -/
theorem toList_cons :
    ∀ {α : Type u} (a : α) (l : BinaryList α), (cons a l).toList = a :: l.toList
  | _, _, .zero => rfl
  | _, _, .tpo _ _ => rfl
  | _, a, .tpt b c l => by
      simp only [cons, toList_tpo, toList_tpt, toList_cons (b, c) l, List.flatMap_cons,
        List.cons_append, List.nil_append]

/-- Build a `BinaryList` from a regular `List` (`BinaryList.of_list`, Section 4.2,
lines 458–459). -/
def ofList {α : Type u} (l : List α) : BinaryList α :=
  l.foldr cons .zero

/-- `BinaryList.ofList` maps `[]` to `zero`. -/
@[simp] theorem ofList_nil {α : Type u} : ofList ([] : List α) = .zero := by rfl

/-- `BinaryList.ofList` on `a :: tail` applies `cons a` to `ofList tail`. -/
@[simp] theorem ofList_cons {α : Type u} (a : α) (tail : List α) :
    ofList (a :: tail) = cons a (ofList tail) := by rfl

/-- `BinaryList.ofList` preserves the elements of any list in order. -/
theorem toList_ofList {α : Type u} (l : List α) : (ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a tail ih =>
    simp only [ofList, List.foldr_cons, toList_cons] at ih ⊢
    exact congrArg (a :: ·) ih

/-- Flatten a `BinaryList (α × α)` into a `BinaryList α`, implementing multiplication by `2` in
bijective base-2 (`BinaryList.twice`, Section 4.2, lines 480–485). -/
def twice : ∀ {α : Type u}, BinaryList (α × α) → BinaryList α
  | _, .zero => .zero
  | _, .tpo (a, b) l => .tpt a b (twice l)
  | _, .tpt (a, b) cd l => .tpt a b (.tpo cd l)

private theorem flatMap_flatMap_pair {α : Type u} {γ : Type w} (f : α → List γ)
    (l : List (α × α)) :
    (l.flatMap (fun p ↦ [p.1, p.2])).flatMap f = l.flatMap (fun p ↦ f p.1 ++ f p.2) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
      List.append_assoc, ih]

/-- `BinaryList.twice` flattens every pair `(a, b)` into `[a, b]` in order. -/
theorem toList_twice :
    ∀ {α : Type u} (l : BinaryList (α × α)),
      l.twice.toList = l.toList.flatMap (fun p ↦ [p.1, p.2])
  | _, .zero => by simp [twice]
  | _, .tpo (a, b) l => by
      simp only [twice, toList_tpt, toList_tpo, toList_twice l, flatMap_flatMap_pair,
        List.flatMap_cons, List.cons_append, List.nil_append]
  | _, .tpt (a, b) (c, d) l => by
      simp only [twice, toList_tpt, toList_tpo, flatMap_flatMap_pair, List.flatMap_cons,
        List.cons_append, List.nil_append]

/-- Key structural identity: doubling `cons (b, c) l` recovers `tpt b c l`. -/
theorem twice_cons :
    ∀ {α : Type u} (b c : α) (l : BinaryList (α × α)),
      (cons (b, c) l).twice = .tpt b c l
  | _, _, _, .zero => by simp [cons, twice]
  | _, _, _, .tpo _ _ => by simp [cons, twice]
  | _, b, c, .tpt d e l => by
      simp only [cons, twice, twice_cons d e l]

/-- `BinaryList.ofList` matches the `Parity` view computed by `pairUp` (Section 4.2,
line 432). -/
theorem ofList_eq_of_pairUp {α : Type u} (l : List α) :
    match pairUp l with
    | .empty => ofList l = .zero
    | .odd a pures => ofList l = .tpo a (ofList pures)
    | .even ab pures => ofList l = .tpt ab.1 ab.2 (ofList pures) := by
  induction l with
  | nil => simp [ofList]
  | cons x xs ih =>
    simp only [pairUp_cons, ofList, List.foldr_cons] at ih ⊢
    cases hxs : pairUp xs with
    | empty =>
      rw [hxs] at ih
      simp only [Parity.succ_empty, ih, cons]
      rfl
    | odd b pures =>
      rw [hxs] at ih
      simp only [Parity.succ_odd, ih, cons]
    | even bc pures =>
      rw [hxs] at ih
      simp only [Parity.succ_even, ih, cons]
      rfl

end BinaryList

namespace IndexedPowerList

/-- Structurally recursive conversion from `BinaryList α` to `IndexedPowerList.U β`
(`PowerList.of_binary_list`, Section 4.2, lines 495–503). -/
def ofBinaryList :
    ∀ {α : Type u} {β : Type v}, (α → β) → (α × α → β) → BinaryList α → U β
  | _, _, _, _, .zero => zero
  | _, _, d, f, .tpo a l =>
      tpo (d a) (ofBinaryList (Prod.map d d) (Prod.map f f) l)
  | _, _, d, f, .tpt a b l =>
      tpo (f (a, b)) (ofBinaryList (Prod.map d d) (Prod.map f f) l)

/-- The index of `IndexedPowerList.ofBinaryList d f l` equals `l.depth`. -/
theorem fst_ofBinaryList :
    ∀ {α : Type u} {β : Type v} (d : α → β) (f : α × α → β) (l : BinaryList α),
      (ofBinaryList d f l).1 = l.depth
  | _, _, _, _, .zero => rfl
  | _, _, d, f, .tpo _ l => by
      simp only [ofBinaryList, tpo, BinaryList.depth_tpo,
        fst_ofBinaryList (Prod.map d d) (Prod.map f f) l]
  | _, _, d, f, .tpt _ _ l => by
      simp only [ofBinaryList, tpo, BinaryList.depth_tpt,
        fst_ofBinaryList (Prod.map d d) (Prod.map f f) l]

private theorem flatMap_flatMap_pair {α : Type u} {γ : Type w} (f : α → List γ)
    (l : List (α × α)) :
    (l.flatMap (fun p ↦ [p.1, p.2])).flatMap f = l.flatMap (fun p ↦ f p.1 ++ f p.2) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
      List.append_assoc, ih]

/-- General traversal-preservation invariant for `IndexedPowerList.ofBinaryList`. -/
theorem flatMap_toListU_ofBinaryList :
    ∀ {α : Type u} {β : Type v} {γ : Type w} (d : α → β) (f : α × α → β)
      (evalA : α → List γ) (evalB : β → List γ),
      (∀ x, evalB (d x) = evalA x) →
      (∀ p, evalB (f p) = evalA p.1 ++ evalA p.2) →
      ∀ l : BinaryList α,
        (toListU (ofBinaryList d f l)).flatMap evalB = l.toList.flatMap evalA
  | _, _, _, _, _, _, _, _, _, .zero => rfl
  | α, β, _, d, f, evalA, evalB, hd, hf, .tpo a l => by
      have hd' : ∀ p : α × α,
          (fun q : β × β ↦ evalB q.1 ++ evalB q.2) (Prod.map d d p) =
            evalA p.1 ++ evalA p.2 := fun ⟨x, y⟩ ↦ by
        simp only [Prod.map_apply, hd]
      have hf' : ∀ p : (α × α) × (α × α),
          (fun q : β × β ↦ evalB q.1 ++ evalB q.2) (Prod.map f f p) =
            (evalA p.1.1 ++ evalA p.1.2) ++ (evalA p.2.1 ++ evalA p.2.2) := fun ⟨p₁, p₂⟩ ↦ by
        simp only [Prod.map_apply, hf]
      have ih := flatMap_toListU_ofBinaryList (Prod.map d d) (Prod.map f f)
        (fun p ↦ evalA p.1 ++ evalA p.2) (fun q ↦ evalB q.1 ++ evalB q.2) hd' hf' l
      simp only [ofBinaryList, toListU_tpo, BinaryList.toList_tpo, List.flatMap_cons,
        flatMap_flatMap_pair, ih, hd]
  | α, β, _, d, f, evalA, evalB, hd, hf, .tpt a b l => by
      have hd' : ∀ p : α × α,
          (fun q : β × β ↦ evalB q.1 ++ evalB q.2) (Prod.map d d p) =
            evalA p.1 ++ evalA p.2 := fun ⟨x, y⟩ ↦ by
        simp only [Prod.map_apply, hd]
      have hf' : ∀ p : (α × α) × (α × α),
          (fun q : β × β ↦ evalB q.1 ++ evalB q.2) (Prod.map f f p) =
            (evalA p.1.1 ++ evalA p.1.2) ++ (evalA p.2.1 ++ evalA p.2.2) := fun ⟨p₁, p₂⟩ ↦ by
        simp only [Prod.map_apply, hf]
      have ih := flatMap_toListU_ofBinaryList (Prod.map d d) (Prod.map f f)
        (fun p ↦ evalA p.1 ++ evalA p.2) (fun q ↦ evalB q.1 ++ evalB q.2) hd' hf' l
      simp only [ofBinaryList, toListU_tpo, BinaryList.toList_tpt, List.flatMap_cons,
        flatMap_flatMap_pair, ih, hf, List.append_assoc]

/-- Naturality of `IndexedPowerList.ofBinaryList` under a post-composition map `m : β → γ`. -/
theorem map_toPowerListU_ofBinaryList :
    ∀ {α : Type u} {β : Type v} {γ : Type w} (d : α → β) (f : α × α → β) (m : β → γ)
      (l : BinaryList α),
      (toPowerListU (ofBinaryList d f l)).map m =
        toPowerListU (ofBinaryList (m ∘ d) (m ∘ f) l)
  | _, _, _, _, _, _, .zero => by simp [ofBinaryList]
  | _, _, _, d, f, m, .tpo a l => by
      simp only [ofBinaryList, toPowerListU_tpo, PowerList.map_twicePlusOne,
        map_toPowerListU_ofBinaryList (Prod.map d d) (Prod.map f f) (Prod.map m m) l]
      rfl
  | _, _, _, d, f, m, .tpt a b l => by
      simp only [ofBinaryList, toPowerListU_tpo, PowerList.map_twicePlusOne,
        map_toPowerListU_ofBinaryList (Prod.map d d) (Prod.map f f) (Prod.map m m) l]
      rfl

/-- Under index erasure, `IndexedPowerList.ofBinaryList d f (BinaryList.ofList l)` agrees
identically with Section 3's `PowerList.ofList d f l`. -/
theorem toPowerListU_ofBinaryList_ofList :
    ∀ {α : Type u} {β : Type v} (d : α → β) (f : α × α → β) (l : List α),
      toPowerListU (ofBinaryList d f (BinaryList.ofList l)) = PowerList.ofList d f l
  | _, _, d, f, l => by
      have hp := BinaryList.ofList_eq_of_pairUp l
      cases h : pairUp l with
      | empty =>
          rw [h] at hp
          rw [hp, PowerList.ofList_of_pairUp_empty d f h]
          rfl
      | odd a pures =>
          have hlen := length_eq_of_pairUp_odd h
          have : pures.length < l.length := by omega
          rw [h] at hp
          rw [hp, PowerList.ofList_of_pairUp_odd d f h]
          simp only [ofBinaryList, toPowerListU_tpo,
            toPowerListU_ofBinaryList_ofList (Prod.map d d) (Prod.map f f) pures]
      | even ab pures =>
          have hlen := length_eq_of_pairUp_even h
          have : pures.length < l.length := by omega
          rw [h] at hp
          rw [hp, PowerList.ofList_of_pairUp_even d f h]
          simp only [ofBinaryList, toPowerListU_tpo,
            toPowerListU_ofBinaryList_ofList (Prod.map d d) (Prod.map f f) pures]
termination_by _ _ _ _ l => l.length

end IndexedPowerList

namespace IndexedAPL

/-- Structurally recursive conversion from `BinaryList α` to `IndexedAPL.U ω η`
(`AlternatingPowerList.of_binary_list`, Section 4.2, lines 513–523). -/
def ofBinaryList {α : Type u} {ω : Type v} {η : Type w}
    (d : ω) (f : α → ω) (g : α → η) : BinaryList α → U ω η
  | .zero => zero
  | .tpo a l =>
      let d' x := (g x, d)
      tpo (f a) (IndexedPowerList.ofBinaryList d' (Prod.map g f) l.twice)
  | .tpt a b l =>
      let d' x := (g x, d)
      tpo (f a) (IndexedPowerList.ofBinaryList d' (Prod.map g f) (.tpo b l))

/-- Convert a regular list to an indexed alternating power list via `BinaryList.ofList`
(`AlternatingPowerList.of_list`, Section 4.2, lines 524–526). -/
def ofList {α : Type u} {ω : Type v} {η : Type w}
    (d : ω) (f : α → ω) (g : α → η) (l : List α) : U ω η :=
  ofBinaryList d f g (BinaryList.ofList l)

/-- Exact simplification of `IndexedAPL.ofList` on `a :: l`, using `BinaryList.twice_cons`. -/
theorem ofList_cons {α : Type u} {ω : Type v} {η : Type w}
    (d : ω) (f : α → ω) (g : α → η) (a : α) (l : List α) :
    ofList d f g (a :: l) =
      tpo (f a) (IndexedPowerList.ofBinaryList (fun x ↦ (g x, d)) (Prod.map g f)
        (BinaryList.ofList l)) := by
  simp only [ofList, BinaryList.ofList, List.foldr_cons]
  cases h : l.foldr BinaryList.cons .zero with
  | zero =>
    simp [BinaryList.cons, ofBinaryList, BinaryList.twice]
  | tpo b rest =>
    simp [BinaryList.cons, ofBinaryList]
  | tpt b c rest =>
    simp [BinaryList.cons, ofBinaryList, BinaryList.twice_cons]

/-- Traversal preservation for `IndexedAPL.ofBinaryList`. -/
theorem toListU_ofBinaryList {α : Type u} {ω : Type v} {η : Type w}
    (d : ω) (f : α → ω) (g : α → η)
    (evalO : ω → List α) (evalE : η → List α)
    (hd : evalO d = []) (hf : ∀ x, evalO (f x) = [x]) (hg : ∀ x, evalE (g x) = [x])
    (l : BinaryList α) :
    toListU evalO evalE (ofBinaryList d f g l) = l.toList := by
  cases l with
  | zero => rfl
  | tpo a rest =>
    simp only [ofBinaryList, toListU_tpo, hf, List.singleton_append, BinaryList.toList_tpo]
    congr 1
    have hflat := IndexedPowerList.flatMap_toListU_ofBinaryList
      (fun x ↦ (g x, d)) (Prod.map g f) (fun x ↦ [x]) (fun p ↦ evalE p.1 ++ evalO p.2)
      (fun x ↦ by simp [hg, hd]) (fun ⟨x, y⟩ ↦ by simp [hg, hf]) rest.twice
    rw [BinaryList.toList_twice] at hflat
    simpa [List.flatMap_id'] using hflat
  | tpt a b rest =>
    simp only [ofBinaryList, toListU_tpo, hf, List.singleton_append, BinaryList.toList_tpt]
    congr 1
    have hflat := IndexedPowerList.flatMap_toListU_ofBinaryList
      (fun x ↦ (g x, d)) (Prod.map g f) (fun x ↦ [x]) (fun p ↦ evalE p.1 ++ evalO p.2)
      (fun x ↦ by simp [hg, hd]) (fun ⟨x, y⟩ ↦ by simp [hg, hf]) (.tpo b rest)
    simpa [BinaryList.toList_tpo, List.flatMap_id'] using hflat

/-- Traversal preservation for `IndexedAPL.ofList`. -/
theorem toListU_ofList {α : Type u} {ω : Type v} {η : Type w}
    (d : ω) (f : α → ω) (g : α → η)
    (evalO : ω → List α) (evalE : η → List α)
    (hd : evalO d = []) (hf : ∀ x, evalO (f x) = [x]) (hg : ∀ x, evalE (g x) = [x])
    (l : List α) :
    toListU evalO evalE (ofList d f g l) = l := by
  rw [ofList, toListU_ofBinaryList d f g evalO evalE hd hf hg, BinaryList.toList_ofList]

/-- Height index of `IndexedAPL.ofList d f g l`: `0` on `[]`, and `Nat.log 2 l.length + 1` on
nonempty lists. -/
theorem fst_ofList {α : Type u} {ω : Type v} {η : Type w}
    (d : ω) (f : α → ω) (g : α → η) (l : List α) :
    (ofList d f g l).1 = if l = [] then 0 else Nat.log 2 l.length + 1 := by
  cases l with
  | nil => rfl
  | cons a tail =>
    simp only [ofList_cons, tpo, IndexedPowerList.fst_ofBinaryList, BinaryList.depth_eq_log,
      BinaryList.toList_ofList, List.cons_ne_nil, ↓reduceIte, List.length_cons]

end IndexedAPL

section MainBalance

variable {α : Type u}

/-- Singleton full tree of height `1` (`singleton`, Section 4.2, lines 528–529). -/
def singleton (x : α) : FullTree α 1 :=
  .node .leaf0 x .leaf0

/-- Infix traversal of `singleton x` is `[x]`. -/
@[simp] theorem listOfFullTreeN_singleton (x : α) : listOfFullTreeN (singleton x) = [x] := by
  simp [singleton]

/-- Erasing `singleton x` gives `Total.singleton x`. -/
@[simp] theorem toBinaryTree_singleton (x : α) :
    (singleton x).toBinaryTree = Total.singleton x := by
  simp [singleton, Total.singleton_eq]

/-- Total, structurally recursive list-balancing algorithm returning a height-indexed `FullTree`
(`balance`, Section 4.2, lines 530–535). -/
def balance (l : List α) : Σ k : ℕ, FullTree α k :=
  match IndexedAPL.ofList .leaf1 singleton id l with
  | ⟨0, _⟩ => ⟨0, .leaf0⟩
  | ⟨k + 1, apl⟩ => ⟨k + 1, loop apl⟩

/-- Main theorem of the paper (`Theorem balance_preserves_order`, Section 5, lines 559–560):
the infix traversal of `balance l` equals `l`. -/
theorem balance_preserves_order (α : Type u) (l : List α) :
    listOfFullTree (balance l) = l := by
  have hto := IndexedAPL.toListU_ofList
    (FullTree.leaf1 : FullTree α 1) singleton id listOfFullTreeN (fun x ↦ [x])
    listOfFullTreeN_leaf1 listOfFullTreeN_singleton (fun _ ↦ rfl) l
  unfold balance
  cases h : IndexedAPL.ofList FullTree.leaf1 singleton id l with
  | mk k apl =>
    rw [h] at hto
    cases k with
    | zero =>
      simp only [listOfFullTree_mk, listOfFullTreeN_leaf0]
      simpa [IndexedAPL.toListU, IndexedAPL.toListT] using hto
    | succ k' =>
      simp only [listOfFullTree_mk, listOfFullTreeN_loop]
      exact hto

/-- The height index returned by `balance l` is `0` for `l = []` and `Nat.log 2 l.length + 1`
for nonempty lists. -/
theorem balance_height (l : List α) :
    (balance l).1 = if l = [] then 0 else Nat.log 2 l.length + 1 := by
  have hfst := IndexedAPL.fst_ofList (FullTree.leaf1 : FullTree α 1) singleton id l
  unfold balance
  cases h : IndexedAPL.ofList FullTree.leaf1 singleton id l with
  | mk k apl =>
    rw [h] at hfst
    cases k with
    | zero => exact hfst
    | succ k' => exact hfst

/-- The erased `BinaryTree` produced by `balance l` has exact height `(balance l).1`. -/
theorem height_toBinaryTree_balance (l : List α) :
    (balance l).2.toBinaryTree.height = (balance l).1 := by
  set t := (balance l).2.toBinaryTree with ht_def
  have hfull : IsFullAt (balance l).1 t := isFullAt_toBinaryTree (balance l).2
  have hht := balance_height l
  by_cases hne : l = []
  · subst hne
    have h0 : (balance ([] : List α)).1 = 0 := by simpa using hht
    rw [h0] at hfull ⊢
    exact Nat.le_zero.mp (height_le_of_isFullAt hfull)
  · simp only [hne, ↓reduceIte] at hht
    have hto : toList t = l := by
      have hbal := balance_preserves_order α l
      rcases h : balance l with ⟨k, ft⟩
      rw [h] at ht_def hbal
      rw [ht_def, toList_toBinaryTree]
      simpa using hbal
    have hnum : t.numNodes = l.length := by
      rw [← length_toList, hto]
    have hnum_ne : t.numNodes ≠ 0 := by
      rw [hnum]
      exact (List.length_pos_iff.mpr hne).ne'
    rw [hht] at hfull ⊢
    rw [← hnum] at hfull ⊢
    exact height_eq_of_isFullAt_log_add_one hnum_ne hfull

private theorem toBinaryTree_loop_eq_total_loop :
    ∀ {k p : ℕ} (apl : IndexedAPL.T (FullTree α (p + 1)) α (k + 1)),
      (loop apl).toBinaryTree =
        AlternatingPowerList.loop
          (.twicePlusOne apl.1.toBinaryTree
            ((IndexedPowerList.toPowerListT apl.2).map
              (Prod.map id FullTree.toBinaryTree)))
  | 0, _, (t, _) => by
      simp [loop, IndexedPowerList.toPowerListT]
  | k + 1, p, (left, ((root, right), rest)) => by
      simp only [loop, FullTree.toBinaryTree_cast]
      rw [toBinaryTree_loop_eq_total_loop (pass (left, ((root, right), rest)))]
      simp only [pass, FullTree.toBinaryTree_node, IndexedPowerList.toPowerListT,
        PowerList.map_twicePlusOne, AlternatingPowerList.loop_twicePlusOne_twicePlusOne,
        AlternatingPowerList.pass_eq, IndexedPowerList.toPowerListT_mapT,
        PowerList.map_map]
      congr 2
      congr 1
      funext ⟨⟨s, l⟩, ⟨r, r'⟩⟩
      simp [FullTree.toBinaryTree_node]

/-- Exact algorithmic equivalence between Section 3 (`Total.balance`) and Section 4 (`balance`):
erasing the `FullTree` height index from `balance l` yields the identical `BinaryTree` built
by `Total.balance l`. -/
theorem toBinaryTree_balance_eq_total_balance (l : List α) :
    (balance l).2.toBinaryTree = Total.balance l := by
  cases l with
  | nil =>
    simp [balance, IndexedAPL.ofList, BinaryList.ofList, IndexedAPL.ofBinaryList,
      IndexedAPL.zero]
  | cons a tail =>
    rw [Total.balance_cons]
    unfold balance
    rw [IndexedAPL.ofList_cons]
    simp only [IndexedAPL.tpo]
    have hloop := toBinaryTree_loop_eq_total_loop (p := 0)
      (singleton a,
        (IndexedPowerList.ofBinaryList (fun x ↦ (id x, FullTree.leaf1))
          (Prod.map id singleton) (BinaryList.ofList tail)).2)
    rw [hloop]
    simp only [toBinaryTree_singleton]
    change AlternatingPowerList.loop
      (.twicePlusOne (Total.singleton a)
        ((IndexedPowerList.toPowerListU
          (IndexedPowerList.ofBinaryList (fun x ↦ (id x, FullTree.leaf1))
            (Prod.map id singleton) (BinaryList.ofList tail))).map
          (Prod.map id FullTree.toBinaryTree))) = _
    rw [IndexedPowerList.map_toPowerListU_ofBinaryList]
    have hcomp1 : Prod.map id FullTree.toBinaryTree ∘
        (fun x : α ↦ (id x, (FullTree.leaf1 : FullTree α 1))) =
        fun x : α ↦ (x, (BinaryTree.nil : BinaryTree α)) := by
      funext x; simp
    have hcomp2 : Prod.map id FullTree.toBinaryTree ∘ Prod.map (id : α → α) singleton =
        fun p : α × α ↦ (p.1, Total.singleton p.2) := by
      funext ⟨x, y⟩; simp
    rw [hcomp1, hcomp2, IndexedPowerList.toPowerListU_ofBinaryList_ofList]

/-- Section 1 remark (line 57): `balance` turns any strictly sorted list (`l.Pairwise (· < ·)`)
into a full, optimal-height, ordered binary search tree
(`Cslib.DataStructure.SearchTree.Ordered`). -/
theorem ordered_toBinaryTree_balance [LinearOrder α] {l : List α} (hl : l.Pairwise (· < ·)) :
    Cslib.DataStructure.SearchTree.Ordered (balance l).2.toBinaryTree := by
  apply ordered_of_pairwise_lt
  have hbal := balance_preserves_order α l
  rcases h : balance l with ⟨k, ft⟩
  rw [h, listOfFullTree_mk] at hbal
  rw [toList_toBinaryTree, hbal]
  exact hl

/-- Concrete non-degenerate witness on `[1, 2, 3, 4, 5] : List ℕ` demonstrating that `balance`
simultaneously preserves order, produces a full tree of optimal height `3`, matches
`Total.balance`, and yields a `Cslib.DataStructure.SearchTree.Ordered` binary search tree. -/
theorem balance_witness_five :
    let l : List ℕ := [1, 2, 3, 4, 5]
    listOfFullTree (balance l) = l ∧
      (balance l).1 = 3 ∧
      (balance l).2.toBinaryTree.height = 3 ∧
      IsFullAt 3 (balance l).2.toBinaryTree ∧
      Cslib.DataStructure.SearchTree.Ordered (balance l).2.toBinaryTree := by
  have hlog : Nat.log 2 5 = 2 := by decide
  have h3 : (balance [1, 2, 3, 4, 5]).1 = 3 := by
    have h := balance_height [1, 2, 3, 4, 5]
    simpa [hlog] using h
  refine ⟨balance_preserves_order ℕ [1, 2, 3, 4, 5], h3, ?_, ?_, ?_⟩
  · rw [height_toBinaryTree_balance, h3]
  · set t := (balance [1, 2, 3, 4, 5]).2.toBinaryTree
    have hfull : IsFullAt (balance [1, 2, 3, 4, 5]).1 t :=
      isFullAt_toBinaryTree (balance [1, 2, 3, 4, 5]).2
    rw [h3] at hfull
    exact hfull
  · exact ordered_toBinaryTree_balance (by decide)

end MainBalance

end Papers.arxiv_1401_7886

end
