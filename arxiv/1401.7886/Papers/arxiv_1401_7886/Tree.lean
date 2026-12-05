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

public import CslibFrontier.DataStructure.SearchTree.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Tree.Basic

/-!
# Binary Trees and Full Height-Indexed Trees

Shared binary-tree and full-tree carriers for the formalization of Guyslain Naves and
Arnaud Spiwack, *Balancing lists: a proof pearl* (`arXiv:1401.7886`, Sections 1, 4.1, and 5).

## Main definitions

- `Papers.arxiv_1401_7886.toList`: infix traversal of Mathlib's `BinaryTree α` (Section 1).
- `Papers.arxiv_1401_7886.minDepth` and `Papers.arxiv_1401_7886.levelNodes`: minimum leaf
  depth and per-level internal-node count of a `BinaryTree α`.
- `Papers.arxiv_1401_7886.IsFullAt` and `Papers.arxiv_1401_7886.IsFull`: fullness predicates
  on `BinaryTree α` stating that every level except the last is completely filled.
- `Papers.arxiv_1401_7886.FullTree`: height-indexed full binary trees (`Leaf₀`, `Leaf₁`, `Node`,
  Section 4.1).
- `Papers.arxiv_1401_7886.listOfFullTreeN` and `Papers.arxiv_1401_7886.listOfFullTree`:
  infix traversals of `FullTree` (Section 5).

## Main results

- `Papers.arxiv_1401_7886.isFullAt_iff_height_minDepth`: a binary tree satisfies `IsFullAt k`
  if and only if `t.height ≤ k` and `k - 1 ≤ minDepth t`.
- `Papers.arxiv_1401_7886.levelNodes_eq_two_pow_of_isFullAt`: every level `d < k - 1` of a
  tree satisfying `IsFullAt k` contains all `2 ^ d` internal nodes.
- `Papers.arxiv_1401_7886.exists_fullTree_iff_isFullAt`: `FullTree α k` is the exact
  proof-carrying counterpart of `IsFullAt k` on `BinaryTree α`.
- `Papers.arxiv_1401_7886.ordered_of_pairwise_lt`: a tree whose infix traversal is strictly
  sorted is an ordered binary search tree (`Cslib.DataStructure.SearchTree.Ordered`).
-/

public section

namespace Papers.arxiv_1401_7886

universe u

section BinaryTreeAPI

variable {α : Type u}

/-- Infix traversal of a binary tree (`Mathlib`'s `BinaryTree α`, matching Section 1). -/
def toList : BinaryTree α → List α
  | .nil => []
  | .node x l r => toList l ++ [x] ++ toList r

/-- The infix traversal of the empty binary tree is empty. -/
@[simp] theorem toList_nil : toList (.nil : BinaryTree α) = [] := by rfl

/-- The infix traversal of a node visits the left subtree, the root label, and the right
subtree. -/
@[simp] theorem toList_node (x : α) (l r : BinaryTree α) :
    toList (.node x l r) = toList l ++ [x] ++ toList r := by rfl

/-- The length of the infix traversal equals the number of internal nodes. -/
theorem length_toList : ∀ t : BinaryTree α, (toList t).length = t.numNodes
  | .nil => by rfl
  | .node _ l r => by
    simp only [toList_node, List.length_append, List.length_singleton, BinaryTree.numNodes,
      length_toList l, length_toList r]
    omega

/-- Minimum depth of a leaf in a `BinaryTree α`. -/
def minDepth : BinaryTree α → ℕ
  | .nil => 0
  | .node _ l r => 1 + min (minDepth l) (minDepth r)

/-- The minimum leaf depth of the empty tree is `0`. -/
@[simp] theorem minDepth_nil : minDepth (.nil : BinaryTree α) = 0 := by rfl

/-- The minimum leaf depth of a node is `1 + min (minDepth l) (minDepth r)`. -/
@[simp] theorem minDepth_node (x : α) (l r : BinaryTree α) :
    minDepth (.node x l r) = 1 + min (minDepth l) (minDepth r) := by rfl

/-- The minimum leaf depth never exceeds the height of a binary tree. -/
theorem minDepth_le_height : ∀ t : BinaryTree α, minDepth t ≤ t.height
  | .nil => Nat.le_refl 0
  | .node _ l r => by
    have hl := minDepth_le_height l
    have hr := minDepth_le_height r
    simp only [minDepth_node, BinaryTree.height]
    omega

/-- Number of internal nodes at depth `d` (with the root at depth `0`). -/
def levelNodes : BinaryTree α → ℕ → ℕ
  | .nil, _ => 0
  | .node _ _ _, 0 => 1
  | .node _ l r, d + 1 => levelNodes l d + levelNodes r d

/-- The empty tree has no internal nodes at any depth. -/
@[simp] theorem levelNodes_nil (d : ℕ) : levelNodes (.nil : BinaryTree α) d = 0 := by rfl

/-- A node contributes one internal node at depth `0`. -/
@[simp] theorem levelNodes_node_zero (x : α) (l r : BinaryTree α) :
    levelNodes (.node x l r) 0 = 1 := by rfl

/-- Internal nodes at depth `d + 1` split across the left and right subtrees. -/
@[simp] theorem levelNodes_node_succ (x : α) (l r : BinaryTree α) (d : ℕ) :
    levelNodes (.node x l r) (d + 1) = levelNodes l d + levelNodes r d := by rfl

/-- A binary tree is full at height index `k` when every leaf lies at depth `k` or `k - 1`,
matching the shape invariant of `FullTree α k` in Section 4.1. -/
inductive IsFullAt : ℕ → BinaryTree α → Prop where
  /-- An empty tree has height index `0`. -/
  | leaf0 : IsFullAt 0 .nil
  /-- An empty tree may also occur on the last level at height index `1`. -/
  | leaf1 : IsFullAt 1 .nil
  /-- A node with two full subtrees of height index `k` is full at height index `k + 1`. -/
  | node {k : ℕ} {x : α} {l r : BinaryTree α} :
      IsFullAt k l → IsFullAt k r → IsFullAt (k + 1) (.node x l r)

/-- A binary tree is *full* (Section 1) if it is full at some height index `k`. -/
def IsFull (t : BinaryTree α) : Prop := ∃ k, IsFullAt k t

/-- A singleton binary tree is full at height index `1`. -/
theorem isFullAt_singleton (x : α) : IsFullAt 1 (.node x .nil .nil) :=
  .node .leaf0 .leaf0

/-- If `IsFullAt k t`, then `t.height ≤ k`. -/
theorem height_le_of_isFullAt {k : ℕ} {t : BinaryTree α} (h : IsFullAt k t) : t.height ≤ k := by
  induction h with
  | leaf0 => exact Nat.le_refl 0
  | leaf1 => exact Nat.zero_le 1
  | node _ _ ihl ihr =>
    simp only [BinaryTree.height]
    omega

/-- If `IsFullAt k t`, then every leaf has depth at least `k - 1`. -/
theorem pred_le_minDepth_of_isFullAt {k : ℕ} {t : BinaryTree α} (h : IsFullAt k t) :
    k - 1 ≤ minDepth t := by
  induction h with
  | leaf0 => exact Nat.le_refl 0
  | leaf1 => exact Nat.le_refl 0
  | node _ _ ihl ihr =>
    simp only [minDepth_node]
    omega

/-- Exact characterization of `IsFullAt k t` by height and minimum leaf depth. -/
theorem isFullAt_iff_height_minDepth {k : ℕ} {t : BinaryTree α} :
    IsFullAt k t ↔ t.height ≤ k ∧ k - 1 ≤ minDepth t := by
  constructor
  · intro h
    exact ⟨height_le_of_isFullAt h, pred_le_minDepth_of_isFullAt h⟩
  · induction t generalizing k with
    | nil =>
      rintro ⟨_, hmin⟩
      simp only [minDepth_nil] at hmin
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · exact .leaf0
      · exact .leaf1
    | node x l r ihl ihr =>
      rintro ⟨hmax, hmin⟩
      simp only [BinaryTree.height, minDepth_node] at hmax hmin
      cases k with
      | zero => omega
      | succ k' =>
        exact .node (ihl ⟨by omega, by omega⟩) (ihr ⟨by omega, by omega⟩)

/-- A binary tree is full if and only if its maximum and minimum leaf depths differ by at
most `1`. -/
theorem isFull_iff_height_sub_minDepth_le_one {t : BinaryTree α} :
    IsFull t ↔ t.height - minDepth t ≤ 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have hmax := height_le_of_isFullAt hk
    have hmin := pred_le_minDepth_of_isFullAt hk
    omega
  · intro h
    refine ⟨t.height, isFullAt_iff_height_minDepth.mpr ⟨Nat.le_refl _, ?_⟩⟩
    omega

/-- In a tree satisfying `IsFullAt k t`, every level `d < k - 1` is completely filled with
`2 ^ d` internal nodes (Section 1). -/
theorem levelNodes_eq_two_pow_of_isFullAt {k d : ℕ} {t : BinaryTree α}
    (h : IsFullAt k t) (hd : d + 1 < k) : levelNodes t d = 2 ^ d := by
  induction h generalizing d with
  | leaf0 => omega
  | leaf1 => omega
  | @node k' _ _ _ _ _ ihl ihr =>
    cases d with
    | zero => simp only [levelNodes_node_zero, pow_zero]
    | succ d' =>
      have hd' : d' + 1 < k' := by omega
      simp only [levelNodes_node_succ, ihl hd', ihr hd', pow_succ]
      omega

/-- Every binary tree has strictly fewer than `2 ^ t.height` internal nodes. -/
theorem numNodes_lt_two_pow_height : ∀ t : BinaryTree α, t.numNodes < 2 ^ t.height
  | .nil => by simp [BinaryTree.numNodes, BinaryTree.height]
  | .node _ l r => by
    have hl := numNodes_lt_two_pow_height l
    have hr := numNodes_lt_two_pow_height r
    have h1 : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have h2 : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    simp only [BinaryTree.numNodes, BinaryTree.height]
    rw [pow_succ]
    omega

/-- A nonempty binary tree satisfying `IsFullAt (Nat.log 2 t.numNodes + 1) t` has exact height
`Nat.log 2 t.numNodes + 1`. -/
theorem height_eq_of_isFullAt_log_add_one {t : BinaryTree α} (hne : t.numNodes ≠ 0)
    (h : IsFullAt (Nat.log 2 t.numNodes + 1) t) :
    t.height = Nat.log 2 t.numNodes + 1 := by
  have hle : t.height ≤ Nat.log 2 t.numNodes + 1 := height_le_of_isFullAt h
  have hpow : 2 ^ Nat.log 2 t.numNodes ≤ t.numNodes := Nat.pow_log_le_self 2 hne
  have hlt : t.numNodes < 2 ^ t.height := numNodes_lt_two_pow_height t
  by_contra hne_ht
  have hlt' : t.height ≤ Nat.log 2 t.numNodes := by omega
  have hpow' : 2 ^ t.height ≤ 2 ^ Nat.log 2 t.numNodes :=
    Nat.pow_le_pow_right (by decide) hlt'
  omega

/-- A tree satisfying `IsFullAt k t` has strictly fewer than `2 ^ k` internal nodes. -/
theorem numNodes_lt_two_pow_of_isFullAt {k : ℕ} {t : BinaryTree α} (h : IsFullAt k t) :
    t.numNodes < 2 ^ k := by
  induction h with
  | leaf0 => simp [BinaryTree.numNodes]
  | leaf1 => simp [BinaryTree.numNodes]
  | node _ _ ihl ihr =>
    simp only [BinaryTree.numNodes, pow_succ]
    omega

/-- A tree satisfying `IsFullAt k t` has at least `2 ^ (k - 1) - 1` internal nodes (the first
`k - 1` completely filled levels, Section 2). -/
theorem two_pow_pred_sub_one_le_numNodes_of_isFullAt {k : ℕ} {t : BinaryTree α}
    (h : IsFullAt k t) : 2 ^ (k - 1) - 1 ≤ t.numNodes := by
  induction h with
  | leaf0 => simp [BinaryTree.numNodes]
  | leaf1 => simp [BinaryTree.numNodes]
  | @node k' _ l r hl hr ihl ihr =>
    cases k' with
    | zero => simp [BinaryTree.numNodes]
    | succ m =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      simp only [BinaryTree.numNodes, Nat.add_sub_cancel] at ihl ihr ⊢
      rw [pow_succ]
      omega

/-- If `IsFullAt k t` and `t` actually achieves height `k` (`k ≥ 1`), then `t` has at least
`2 ^ (k - 1)` internal nodes. -/
theorem two_pow_pred_le_numNodes_of_height_eq {k : ℕ} {t : BinaryTree α}
    (h : IsFullAt k t) (ht : t.height = k) (hk : 1 ≤ k) : 2 ^ (k - 1) ≤ t.numNodes := by
  induction h with
  | leaf0 => omega
  | leaf1 =>
    simp [BinaryTree.height] at ht
  | @node k' _ l r hl hr ihl ihr =>
    cases k' with
    | zero => simp [BinaryTree.numNodes]
    | succ m =>
      have hl_max := height_le_of_isFullAt hl
      have hr_max := height_le_of_isFullAt hr
      simp only [BinaryTree.height] at ht
      have hlr : l.height = m + 1 ∨ r.height = m + 1 := by omega
      simp only [BinaryTree.numNodes, Nat.add_sub_cancel] at ihl ihr ⊢
      rw [pow_succ]
      rcases hlr with hl_eq | hr_eq
      · have h1 := ihl hl_eq (Nat.succ_pos m)
        have h2 := two_pow_pred_sub_one_le_numNodes_of_isFullAt hr
        simp only [Nat.add_sub_cancel] at h1 h2
        omega
      · have h1 := two_pow_pred_sub_one_le_numNodes_of_isFullAt hl
        have h2 := ihr hr_eq (Nat.succ_pos m)
        simp only [Nat.add_sub_cancel] at h1 h2
        omega

/-- A nonempty binary tree satisfying `IsFullAt k t` with actual height `k` has optimal
height `k = Nat.log 2 t.numNodes + 1`. -/
theorem height_eq_log_add_one_of_isFullAt {k : ℕ} {t : BinaryTree α}
    (h : IsFullAt k t) (ht : t.height = k) (hk : 1 ≤ k) :
    k = Nat.log 2 t.numNodes + 1 := by
  have hlo : 2 ^ (k - 1) ≤ t.numNodes := two_pow_pred_le_numNodes_of_height_eq h ht hk
  have hhi : t.numNodes < 2 ^ k := numNodes_lt_two_pow_of_isFullAt h
  have hne : t.numNodes ≠ 0 := by
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega
  have hlog_ge : k - 1 ≤ Nat.log 2 t.numNodes :=
    Nat.le_log_of_pow_le (by decide) hlo
  have hlog_lt : Nat.log 2 t.numNodes < k :=
    Nat.log_lt_of_lt_pow hne hhi
  omega

/-- Membership in `toList t` coincides with membership in `Cslib.DataStructure.SearchTree.elements`
for any linearly ordered key type. -/
theorem mem_toList_iff_mem_elements [LinearOrder α] {t : BinaryTree α} {x : α} :
    x ∈ toList t ↔ x ∈ Cslib.DataStructure.SearchTree.elements t := by
  induction t with
  | nil =>
    simp [Cslib.DataStructure.SearchTree.elements]
  | node a l r ihl ihr =>
    simp only [toList_node, List.mem_append, List.mem_singleton,
      Cslib.DataStructure.SearchTree.mem_elements_node, ihl, ihr]
    tauto

/-- A binary tree whose infix traversal is strictly increasing is an ordered binary search tree
in the sense of `Cslib.DataStructure.SearchTree.Ordered` (Section 1 remark). -/
theorem ordered_of_pairwise_lt [LinearOrder α] {t : BinaryTree α}
    (h : (toList t).Pairwise (· < ·)) : Cslib.DataStructure.SearchTree.Ordered t := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
    rw [toList_node, List.append_assoc, List.pairwise_append] at h
    rcases h with ⟨hl, har, hcross⟩
    rw [List.singleton_append, List.pairwise_cons] at har
    rcases har with ⟨ha_lt_r, hr⟩
    refine ⟨ihl hl, ihr hr, ?_, ?_⟩
    · intro x hx
      have hxl : x ∈ toList l := mem_toList_iff_mem_elements.mpr hx
      exact hcross x hxl a (by simp)
    · intro x hx
      have hxr : x ∈ toList r := mem_toList_iff_mem_elements.mpr hx
      exact ha_lt_r x hxr

end BinaryTreeAPI

section FullTreeAPI

variable {α : Type u}

/-- Height-indexed full binary trees (`FullTree`, Section 4.1, lines 408–411).

Omitting `leaf1` yields complete binary trees; allowing `leaf1` at height `1` permits the
bottom level to contain both leaves and nodes while forcing all earlier levels to be
completely filled. -/
inductive FullTree (α : Type u) : ℕ → Type u where
  /-- Leaf at height `0` (`Leaf₀`). -/
  | leaf0 : FullTree α 0
  /-- Leaf at height `1` (`Leaf₁`), taking the place of a missing node on the last level. -/
  | leaf1 : FullTree α 1
  /-- Internal node combining two full subtrees of equal height index `k`. -/
  | node {k : ℕ} : FullTree α k → α → FullTree α k → FullTree α (k + 1)

/-- Transport a `FullTree` along an equality of height indices. -/
def FullTree.cast {k m : ℕ} (h : k = m) (t : FullTree α k) : FullTree α m :=
  h ▸ t

/-- Casting along `rfl` is the identity. -/
@[simp] theorem FullTree.cast_rfl {k : ℕ} (t : FullTree α k) : t.cast rfl = t := by rfl

/-- Erase the height index of a `FullTree α k` to obtain a `Mathlib` `BinaryTree α`. -/
def FullTree.toBinaryTree : ∀ {k : ℕ}, FullTree α k → BinaryTree α
  | _, .leaf0 => .nil
  | _, .leaf1 => .nil
  | _, .node l x r => .node x l.toBinaryTree r.toBinaryTree

/-- `FullTree.leaf0` erases to `BinaryTree.nil`. -/
@[simp] theorem FullTree.toBinaryTree_leaf0 :
    (FullTree.leaf0 : FullTree α 0).toBinaryTree = .nil := by rfl

/-- `FullTree.leaf1` erases to `BinaryTree.nil`. -/
@[simp] theorem FullTree.toBinaryTree_leaf1 :
    (FullTree.leaf1 : FullTree α 1).toBinaryTree = .nil := by rfl

/-- `FullTree.node` erases to `BinaryTree.node`. -/
@[simp] theorem FullTree.toBinaryTree_node {k : ℕ} (l : FullTree α k) (x : α)
    (r : FullTree α k) :
    (FullTree.node l x r).toBinaryTree = .node x l.toBinaryTree r.toBinaryTree := by rfl

/-- Height-index casts do not change the underlying `BinaryTree`. -/
@[simp] theorem FullTree.toBinaryTree_cast {k m : ℕ} (h : k = m) (t : FullTree α k) :
    (t.cast h).toBinaryTree = t.toBinaryTree := by
  subst h
  rfl

/-- Infix traversal of a height-indexed full tree (`list_of_full_tree_n`, Section 5,
lines 547–553). -/
def listOfFullTreeN : ∀ {n : ℕ}, FullTree α n → List α
  | _, .leaf0 => []
  | _, .leaf1 => []
  | _, .node t₁ x t₂ => listOfFullTreeN t₁ ++ [x] ++ listOfFullTreeN t₂

/-- The infix traversal of `Leaf₀` is empty. -/
@[simp] theorem listOfFullTreeN_leaf0 : listOfFullTreeN (FullTree.leaf0 : FullTree α 0) = [] := by
  rfl

/-- The infix traversal of `Leaf₁` is empty. -/
@[simp] theorem listOfFullTreeN_leaf1 : listOfFullTreeN (FullTree.leaf1 : FullTree α 1) = [] := by
  rfl

/-- The infix traversal of a `FullTree.node` concatenates left, root, and right. -/
@[simp] theorem listOfFullTreeN_node {k : ℕ} (t₁ : FullTree α k) (x : α) (t₂ : FullTree α k) :
    listOfFullTreeN (FullTree.node t₁ x t₂) =
      listOfFullTreeN t₁ ++ [x] ++ listOfFullTreeN t₂ := by rfl

/-- Height-index casts preserve the infix traversal of a `FullTree`. -/
@[simp] theorem listOfFullTreeN_cast {k m : ℕ} (h : k = m) (t : FullTree α k) :
    listOfFullTreeN (t.cast h) = listOfFullTreeN t := by
  subst h
  rfl

/-- Infix traversal of an existentially height-indexed full tree (`list_of_full_tree`,
Section 5, lines 554–555). -/
def listOfFullTree (t : Σ k : ℕ, FullTree α k) : List α :=
  listOfFullTreeN t.2

/-- Evaluating `listOfFullTree` on a dependent pair applies `listOfFullTreeN` to the tree. -/
@[simp] theorem listOfFullTree_mk {k : ℕ} (t : FullTree α k) :
    listOfFullTree ⟨k, t⟩ = listOfFullTreeN t := by rfl

/-- Erasing a `FullTree` to `BinaryTree` preserves the infix traversal. -/
theorem toList_toBinaryTree :
    ∀ {k : ℕ} (t : FullTree α k), toList t.toBinaryTree = listOfFullTreeN t
  | _, .leaf0 => by rfl
  | _, .leaf1 => by rfl
  | _, .node l x r => by
    simp only [FullTree.toBinaryTree_node, toList_node, listOfFullTreeN_node,
      toList_toBinaryTree l, toList_toBinaryTree r]

/-- Every `FullTree α k` erases to a binary tree satisfying `IsFullAt k`. -/
theorem isFullAt_toBinaryTree :
    ∀ {k : ℕ} (t : FullTree α k), IsFullAt k t.toBinaryTree
  | _, .leaf0 => .leaf0
  | _, .leaf1 => .leaf1
  | _, .node l _ r => .node (isFullAt_toBinaryTree l) (isFullAt_toBinaryTree r)

/-- Every `FullTree α k` erases to a full binary tree. -/
theorem isFull_toBinaryTree {k : ℕ} (t : FullTree α k) : IsFull t.toBinaryTree :=
  ⟨k, isFullAt_toBinaryTree t⟩

/-- `FullTree α k` characterizes exactly the `BinaryTree α` values satisfying `IsFullAt k`. -/
theorem exists_fullTree_iff_isFullAt (k : ℕ) (t : BinaryTree α) :
    (∃ ft : FullTree α k, ft.toBinaryTree = t) ↔ IsFullAt k t := by
  constructor
  · rintro ⟨ft, rfl⟩
    exact isFullAt_toBinaryTree ft
  · intro h
    induction h with
    | leaf0 => exact ⟨.leaf0, rfl⟩
    | leaf1 => exact ⟨.leaf1, rfl⟩
    | @node k' x l r _ _ ihl ihr =>
      rcases ihl with ⟨fl, rfl⟩
      rcases ihr with ⟨fr, rfl⟩
      exact ⟨.node fl x fr, rfl⟩

/-- A `FullTree α k` has height at most `k` after erasure. -/
theorem height_toBinaryTree_le {k : ℕ} (t : FullTree α k) : t.toBinaryTree.height ≤ k :=
  height_le_of_isFullAt (isFullAt_toBinaryTree t)

/-- Any `FullTree α k` with nonempty infix traversal has height index at least `1`. -/
theorem pos_of_listOfFullTreeN_ne_nil {k : ℕ} {t : FullTree α k}
    (h : listOfFullTreeN t ≠ []) : 1 ≤ k := by
  cases t with
  | leaf0 => exact absurd rfl h
  | leaf1 => exact absurd rfl h
  | node _ _ _ => exact Nat.succ_pos _

end FullTreeAPI

end Papers.arxiv_1401_7886

end
