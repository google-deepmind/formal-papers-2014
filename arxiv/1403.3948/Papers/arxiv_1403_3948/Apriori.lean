module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Maolegi, Bassam Arkok, "An
   Improved Apriori Algorithm for Association Rules", arXiv:1403.3948,
   https://arxiv.org/abs/1403.3948. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_1403_3948.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Original and Improved Apriori Algorithms in `Cslib.Algorithms.Lean.TimeM`

This module formalizes both the Original Apriori algorithm (Section 4) and the Improved Apriori
algorithm (Sections 6.1–6.2) of Mohammed Al-Maolegi and Bassam Arkok, *An Improved Apriori
Algorithm for Association Rules* (`arXiv:1403.3948`), using `Cslib.Algorithms.Lean.TimeM ℕ` to
track exact transaction-scan counts alongside computed outputs, under standard Lean axioms.

## Main definitions

- `TransactionDB.minSupportCount`, `TransactionDB.candidateMinSupport`,
  `TransactionDB.minSupportItem`, `TransactionDB.minSupportItemLinear`: Minimum single-item
  support count and selector (`Get_item_min_sup`, Section 6.2, Step (4)).
- `TransactionDB.originalCountM`, `TransactionDB.improvedCountWithM`,
  `TransactionDB.improvedCountM`: Instrumented single-candidate support counting in `TimeM ℕ`.
- `aprioriCandidates` and `unprunedCandidates`: Standard Apriori join-and-prune candidate
  generation (Section 4) and the unpruned `L₁`-subset candidate generation used in Section 6.3
  (Tables 4–6).
- `TransactionDB.originalAprioriM`, `TransactionDB.improvedAprioriM`,
  `TransactionDB.originalUnprunedAprioriM`, `TransactionDB.improvedUnprunedAprioriM`: Full
  multi-level iterative algorithms with early termination when `L_{k-1} = ∅` (Section 6.2).

## Main results

- `TransactionDB.improvedCountWithM_ret_eq_supportCount`: Scanning only `get_Transaction_ID(x)`
  for any `x ∈ c` computes the exact support count `σ(c)`.
- `TransactionDB.improvedCountM_time_le_any_item`: Selecting a minimum-support item minimizes
  the transaction scan count among all single-item TID lookups for `c`.
- `TransactionDB.improvedAprioriM_ret_eq_originalAprioriM_ret` and
  `TransactionDB.improvedAprioriM_ret_eq_frequentItemsets`: Exact output equivalence, soundness,
  and completeness of the Improved Apriori algorithm (and the Section 6.3 unpruned variant).
- `TransactionDB.improvedAprioriM_time_le_originalAprioriM_time`: Universal scan-count dominance
  of Improved Apriori over Original Apriori.
- `TransactionDB.improvedAprioriM_strongRules_eq_groundTruth`: Phase 2 strong association rule
  generation from Improved Apriori matches Original Apriori and ground truth.
-/

public section

namespace Papers.arxiv_1403_3948

open Cslib.Algorithms.Lean

universe u v

section Algorithms

variable {Tid : Type u} {Item : Type v} [DecidableEq Item]

/-! ### Minimum-support item selection (`Get_item_min_sup`) -/

/-- The minimum single-item support count `min_{i ∈ c} σ({i})` over a nonempty candidate
itemset `c` (Section 6.1 and Section 6.2, Step (4) of `arXiv:1403.3948`). -/
public def TransactionDB.minSupportCount (db : TransactionDB Tid Item) (c : Finset Item)
    (hc : c.Nonempty) : ℕ :=
  c.inf' hc db.itemSupport

/-- Expression of `TransactionDB.minSupportCount` via `Finset.inf'`. -/
public theorem TransactionDB.minSupportCount_eq_inf' (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    db.minSupportCount c hc = c.inf' hc db.itemSupport := by
  rfl

/-- `minSupportCount` is at most the support of every item in `c`. -/
public theorem TransactionDB.minSupportCount_le_itemSupport {db : TransactionDB Tid Item}
    {c : Finset Item} (hc : c.Nonempty) {i : Item} (hi : i ∈ c) :
    db.minSupportCount c hc ≤ db.itemSupport i :=
  Finset.inf'_le db.itemSupport hi

/-- Lower-bound characterization of `TransactionDB.minSupportCount`. -/
public theorem TransactionDB.le_minSupportCount_iff {db : TransactionDB Tid Item}
    {c : Finset Item} {hc : c.Nonempty} {n : ℕ} :
    n ≤ db.minSupportCount c hc ↔ ∀ i ∈ c, n ≤ db.itemSupport i :=
  Finset.le_inf'_iff hc db.itemSupport

/-- There exists an item `x ∈ c` attaining `db.minSupportCount c hc`. -/
public theorem TransactionDB.exists_itemSupport_eq_minSupportCount
    (db : TransactionDB Tid Item) (c : Finset Item) (hc : c.Nonempty) :
    ∃ x ∈ c, db.itemSupport x = db.minSupportCount c hc := by
  obtain ⟨x, hx, hEq⟩ := Finset.exists_mem_eq_inf' hc db.itemSupport
  exact ⟨x, hx, hEq.symm⟩

/-- The minimum single-item support of a nonempty candidate is at most `|T|`. -/
public theorem TransactionDB.minSupportCount_le_card_tids (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    db.minSupportCount c hc ≤ db.tids.card := by
  obtain ⟨i, hi⟩ := hc
  exact (db.minSupportCount_le_itemSupport ⟨i, hi⟩ hi).trans (db.itemSupport_le_card_tids i)

/-- The support of `c` is at most `db.minSupportCount c hc`. -/
public theorem TransactionDB.supportCount_le_minSupportCount (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    db.supportCount c ≤ db.minSupportCount c hc := by
  rw [TransactionDB.minSupportCount_eq_inf', Finset.le_inf'_iff]
  exact fun _ hi ↦ db.supportCount_le_itemSupport hi

/-- Enlarging a candidate itemset never increases its minimum single-item support count. -/
public theorem TransactionDB.minSupportCount_anti {db : TransactionDB Tid Item}
    {c₁ c₂ : Finset Item} (hc₁ : c₁.Nonempty) (hc₂ : c₂.Nonempty) (hsub : c₁ ⊆ c₂) :
    db.minSupportCount c₂ hc₂ ≤ db.minSupportCount c₁ hc₁ := by
  rw [db.minSupportCount_eq_inf' c₁ hc₁, Finset.le_inf'_iff]
  exact fun _ hi ↦ db.minSupportCount_le_itemSupport hc₂ (hsub hi)

/-- On a singleton `{i}`, `minSupportCount` equals `db.itemSupport i`. -/
@[simp]
public theorem TransactionDB.minSupportCount_singleton (db : TransactionDB Tid Item) (i : Item) :
    db.minSupportCount {i} (Finset.singleton_nonempty i) = db.itemSupport i := by
  rw [TransactionDB.minSupportCount_eq_inf', Finset.inf'_singleton]

/-- Inserting an item takes the `min` with its single-item support. -/
public theorem TransactionDB.minSupportCount_insert (db : TransactionDB Tid Item) (i : Item)
    {s : Finset Item} (hs : s.Nonempty) :
    db.minSupportCount (insert i s) (Finset.insert_nonempty i s) =
      min (db.itemSupport i) (db.minSupportCount s hs) := by
  rw [TransactionDB.minSupportCount_eq_inf', TransactionDB.minSupportCount_eq_inf',
    Finset.inf'_insert]

/-- Totalized per-candidate scan count returning `db.minSupportCount c hc` on nonempty
candidates and `db.tids.card` on `∅` (matching `db.supportCount ∅ = db.tids.card`). -/
public def TransactionDB.candidateMinSupport (db : TransactionDB Tid Item)
    (c : Finset Item) : ℕ :=
  if hc : c.Nonempty then db.minSupportCount c hc else db.tids.card

/-- On a nonempty candidate, `candidateMinSupport` equals `minSupportCount`. -/
public theorem TransactionDB.candidateMinSupport_of_nonempty (db : TransactionDB Tid Item)
    {c : Finset Item} (hc : c.Nonempty) :
    db.candidateMinSupport c = db.minSupportCount c hc := by
  change (if h : c.Nonempty then db.minSupportCount c h else db.tids.card) = _
  simp only [hc, ↓reduceDIte]

/-- On the empty itemset, `candidateMinSupport` equals `db.tids.card`. -/
@[simp]
public theorem TransactionDB.candidateMinSupport_empty (db : TransactionDB Tid Item) :
    db.candidateMinSupport ∅ = db.tids.card := by
  change (if h : (∅ : Finset Item).Nonempty then db.minSupportCount ∅ h else db.tids.card) = _
  simp

/-- On a singleton `{i}`, `candidateMinSupport` equals `db.itemSupport i`. -/
@[simp]
public theorem TransactionDB.candidateMinSupport_singleton (db : TransactionDB Tid Item)
    (i : Item) :
    db.candidateMinSupport {i} = db.itemSupport i := by
  rw [db.candidateMinSupport_of_nonempty (Finset.singleton_nonempty i),
    db.minSupportCount_singleton]

/-- `candidateMinSupport` is at most the support of any item `i ∈ c`. -/
public theorem TransactionDB.candidateMinSupport_le_itemSupport {db : TransactionDB Tid Item}
    {c : Finset Item} {i : Item} (hi : i ∈ c) :
    db.candidateMinSupport c ≤ db.itemSupport i := by
  have hc : c.Nonempty := ⟨i, hi⟩
  rw [db.candidateMinSupport_of_nonempty hc]
  exact db.minSupportCount_le_itemSupport hc hi

/-- `candidateMinSupport` is always at most `|T|`. -/
public theorem TransactionDB.candidateMinSupport_le_card_tids (db : TransactionDB Tid Item)
    (c : Finset Item) :
    db.candidateMinSupport c ≤ db.tids.card := by
  by_cases hc : c.Nonempty
  · rw [db.candidateMinSupport_of_nonempty hc]
    exact db.minSupportCount_le_card_tids c hc
  · rw [Finset.not_nonempty_iff_eq_empty.mp hc, db.candidateMinSupport_empty]

/-- `supportCount` is always at most `candidateMinSupport`. -/
public theorem TransactionDB.supportCount_le_candidateMinSupport (db : TransactionDB Tid Item)
    (c : Finset Item) :
    db.supportCount c ≤ db.candidateMinSupport c := by
  by_cases hc : c.Nonempty
  · rw [db.candidateMinSupport_of_nonempty hc]
    exact db.supportCount_le_minSupportCount c hc
  · rw [Finset.not_nonempty_iff_eq_empty.mp hc, db.supportCount_empty,
      db.candidateMinSupport_empty]

/-- `candidateMinSupport` is unconditionally anti-monotone under set inclusion. -/
@[gcongr]
public theorem TransactionDB.candidateMinSupport_anti {db : TransactionDB Tid Item}
    {c₁ c₂ : Finset Item} (hsub : c₁ ⊆ c₂) :
    db.candidateMinSupport c₂ ≤ db.candidateMinSupport c₁ := by
  by_cases hc₁ : c₁.Nonempty
  · have hc₂ : c₂.Nonempty := hc₁.mono hsub
    rw [db.candidateMinSupport_of_nonempty hc₁, db.candidateMinSupport_of_nonempty hc₂]
    exact db.minSupportCount_anti hc₁ hc₂ hsub
  · rw [Finset.not_nonempty_iff_eq_empty.mp hc₁, db.candidateMinSupport_empty]
    exact db.candidateMinSupport_le_card_tids c₂

/-- An item in `c` achieving `db.minSupportCount c hc` (Section 6.2, Step (4),
`Get_item_min_sup`). -/
public noncomputable def TransactionDB.minSupportItem (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) : Item :=
  Classical.choose (db.exists_itemSupport_eq_minSupportCount c hc)

/-- `db.minSupportItem c hc` belongs to `c`. -/
public theorem TransactionDB.minSupportItem_mem (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    db.minSupportItem c hc ∈ c :=
  (Classical.choose_spec (db.exists_itemSupport_eq_minSupportCount c hc)).1

/-- `db.minSupportItem c hc` attains the minimum single-item support in `c`. -/
public theorem TransactionDB.itemSupport_minSupportItem (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    db.itemSupport (db.minSupportItem c hc) = db.minSupportCount c hc :=
  (Classical.choose_spec (db.exists_itemSupport_eq_minSupportCount c hc)).2

/-- `db.minSupportItem c hc` has support at most that of every item in `c`. -/
public theorem TransactionDB.itemSupport_minSupportItem_le (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) {i : Item} (hi : i ∈ c) :
    db.itemSupport (db.minSupportItem c hc) ≤ db.itemSupport i := by
  rw [db.itemSupport_minSupportItem c hc]
  exact db.minSupportCount_le_itemSupport hc hi

/-- Computable deterministic tie-breaking selector for `Get_item_min_sup` when `Item` carries
a linear order (choosing the smallest item in `c` attaining `db.minSupportCount c hc`). -/
public def TransactionDB.minSupportItemLinear [LinearOrder Item] (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) : Item :=
  (c.filter (fun i ↦ db.itemSupport i = db.minSupportCount c hc)).min' (by
    obtain ⟨x, hx, hEq⟩ := db.exists_itemSupport_eq_minSupportCount c hc
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hEq⟩⟩)

/-- `db.minSupportItemLinear c hc` belongs to `c`. -/
public theorem TransactionDB.minSupportItemLinear_mem [LinearOrder Item]
    (db : TransactionDB Tid Item) (c : Finset Item) (hc : c.Nonempty) :
    db.minSupportItemLinear c hc ∈ c := by
  have hmem := Finset.min'_mem (c.filter (fun i ↦ db.itemSupport i = db.minSupportCount c hc))
    (by
      obtain ⟨x, hx, hEq⟩ := db.exists_itemSupport_eq_minSupportCount c hc
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hEq⟩⟩)
  exact (Finset.mem_filter.mp hmem).1

/-- `db.minSupportItemLinear c hc` attains `db.minSupportCount c hc`. -/
public theorem TransactionDB.itemSupport_minSupportItemLinear [LinearOrder Item]
    (db : TransactionDB Tid Item) (c : Finset Item) (hc : c.Nonempty) :
    db.itemSupport (db.minSupportItemLinear c hc) = db.minSupportCount c hc := by
  have hmem := Finset.min'_mem (c.filter (fun i ↦ db.itemSupport i = db.minSupportCount c hc))
    (by
      obtain ⟨x, hx, hEq⟩ := db.exists_itemSupport_eq_minSupportCount c hc
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hEq⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Uniqueness characterization: if `x ∈ c` has strictly smaller support than every other
item in `c`, then `db.minSupportItemLinear c hc = x`. -/
public theorem TransactionDB.minSupportItemLinear_eq_of_strict_min [LinearOrder Item]
    (db : TransactionDB Tid Item) {c : Finset Item} (hc : c.Nonempty) {x : Item} (hx : x ∈ c)
    (hstrict : ∀ y ∈ c, y ≠ x → db.itemSupport x < db.itemSupport y) :
    db.minSupportItemLinear c hc = x := by
  have hmem := db.minSupportItemLinear_mem c hc
  have hsup := db.itemSupport_minSupportItemLinear c hc
  have hle : db.minSupportCount c hc ≤ db.itemSupport x :=
    db.minSupportCount_le_itemSupport hc hx
  by_contra hne
  have hlt := hstrict (db.minSupportItemLinear c hc) hmem hne
  omega

/-! ### Single-candidate support counting in `TimeM ℕ` -/

/-- Original Apriori support counting for a single candidate itemset `c`: scans all `|T|`
transactions in `db.tids` (Section 4 of `arXiv:1403.3948`). -/
public def TransactionDB.originalCountM (db : TransactionDB Tid Item) (c : Finset Item) :
    TimeM ℕ ℕ := do
  TimeM.tick db.tids.card
  return (db.tids.filter (fun t ↦ c ⊆ db.txn t)).card

/-- `originalCountM` returns the exact support count `σ(c)`. -/
@[simp]
public theorem TransactionDB.originalCountM_ret (db : TransactionDB Tid Item) (c : Finset Item) :
    (db.originalCountM c).ret = db.supportCount c := by
  change (TimeM.tick db.tids.card >>= fun _ ↦
    pure (db.tids.filter (fun t ↦ c ⊆ db.txn t)).card).ret = db.supportCount c
  rw [TimeM.ret_bind, TimeM.ret_pure, db.supportCount_eq_card_tidSet, db.tidSet_eq_filter]

/-- `originalCountM` scans all `db.tids.card` transactions. -/
@[simp]
public theorem TransactionDB.originalCountM_time (db : TransactionDB Tid Item) (c : Finset Item) :
    (db.originalCountM c).time = db.tids.card := by
  change (TimeM.tick db.tids.card >>= fun _ ↦
    pure (db.tids.filter (fun t ↦ c ⊆ db.txn t)).card).time = db.tids.card
  rw [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]

/-- Improved Apriori support counting using a specified pivot item `x`: retrieves
`Tgt = get_Transaction_ID(x)` and scans only transactions `t ∈ Tgt`
(Section 6.2, Steps (5)–(7) of `arXiv:1403.3948`). -/
public def TransactionDB.improvedCountWithM (db : TransactionDB Tid Item) (c : Finset Item)
    (x : Item) : TimeM ℕ ℕ :=
  let tgt := db.itemTidSet x
  do
    TimeM.tick tgt.card
    return (tgt.filter (fun t ↦ c ⊆ db.txn t)).card

/-- Filtered-TID formula for the return value of `improvedCountWithM`. -/
public theorem TransactionDB.improvedCountWithM_ret_eq (db : TransactionDB Tid Item)
    (c : Finset Item) (x : Item) :
    (db.improvedCountWithM c x).ret = ((db.itemTidSet x).filter (fun t ↦ c ⊆ db.txn t)).card := by
  change (TimeM.tick (db.itemTidSet x).card >>= fun _ ↦
    pure ((db.itemTidSet x).filter (fun t ↦ c ⊆ db.txn t)).card).ret = _
  rw [TimeM.ret_bind, TimeM.ret_pure]

/-- `improvedCountWithM` scans exactly `σ({x})` transactions. -/
@[simp]
public theorem TransactionDB.improvedCountWithM_time (db : TransactionDB Tid Item)
    (c : Finset Item) (x : Item) :
    (db.improvedCountWithM c x).time = db.itemSupport x := by
  change (TimeM.tick (db.itemTidSet x).card >>= fun _ ↦
    pure ((db.itemTidSet x).filter (fun t ↦ c ⊆ db.txn t)).card).time = db.itemSupport x
  rw [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
    db.itemSupport_eq_card_itemTidSet]

/-- **Core Exactness Theorem** (Sections 6.1–6.2 of `arXiv:1403.3948`): for any candidate
itemset `c` and any item `x ∈ c`, scanning only the transaction IDs `get_Transaction_ID(x)`
computes the exact support count `σ(c)`. -/
public theorem TransactionDB.improvedCountWithM_ret_eq_supportCount
    (db : TransactionDB Tid Item) {c : Finset Item} {x : Item} (hx : x ∈ c) :
    (db.improvedCountWithM c x).ret = db.supportCount c := by
  rw [db.improvedCountWithM_ret_eq, db.supportCount_eq_card_tidSet]
  congr 1
  ext t
  rw [Finset.mem_filter, TransactionDB.mem_itemTidSet, TransactionDB.mem_tidSet]
  exact ⟨fun ⟨⟨ht, _⟩, hsub⟩ ↦ ⟨ht, hsub⟩, fun ⟨ht, hsub⟩ ↦ ⟨⟨ht, hsub hx⟩, hsub⟩⟩

/-- Improved Apriori support counting for a nonempty candidate itemset `c`: selects a
minimum-support item `x = Get_item_min_sup(c, L₁)` and scans only `get_Transaction_ID(x)`. -/
public noncomputable def TransactionDB.improvedCountM (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) : TimeM ℕ ℕ :=
  db.improvedCountWithM c (db.minSupportItem c hc)

/-- `improvedCountM` returns the exact support count `σ(c)`. -/
@[simp]
public theorem TransactionDB.improvedCountM_ret (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    (db.improvedCountM c hc).ret = db.supportCount c :=
  db.improvedCountWithM_ret_eq_supportCount (db.minSupportItem_mem c hc)

/-- `improvedCountM` returns the exact same support count as `originalCountM`. -/
public theorem TransactionDB.improvedCountM_ret_eq_original (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    (db.improvedCountM c hc).ret = (db.originalCountM c).ret := by
  rw [db.improvedCountM_ret, db.originalCountM_ret]

/-- `improvedCountM` scans exactly `db.minSupportCount c hc` transactions. -/
@[simp]
public theorem TransactionDB.improvedCountM_time (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    (db.improvedCountM c hc).time = db.minSupportCount c hc := by
  change (db.improvedCountWithM c (db.minSupportItem c hc)).time = db.minSupportCount c hc
  rw [db.improvedCountWithM_time, db.itemSupport_minSupportItem]

/-- **Single-Item Pivot Optimality**: selecting a minimum-support item minimizes the number
of scanned transactions among all single-item TID lookups `y ∈ c`. -/
public theorem TransactionDB.improvedCountM_time_le_any_item (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) {y : Item} (hy : y ∈ c) :
    (db.improvedCountM c hc).time ≤ (db.improvedCountWithM c y).time := by
  rw [db.improvedCountM_time, db.improvedCountWithM_time]
  exact db.minSupportCount_le_itemSupport hc hy

/-- Per-candidate scan-count dominance: Improved Apriori never scans more transactions than
Original Apriori. -/
public theorem TransactionDB.improvedCountM_time_le_original (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    (db.improvedCountM c hc).time ≤ (db.originalCountM c).time := by
  rw [db.improvedCountM_time, db.originalCountM_time]
  exact db.minSupportCount_le_card_tids c hc

/-- Improved Apriori strictly reduces scanned transactions for `c` iff some item in `c` is
absent from at least one transaction in `db`. -/
public theorem TransactionDB.improvedCountM_time_lt_original_iff (db : TransactionDB Tid Item)
    (c : Finset Item) (hc : c.Nonempty) :
    (db.improvedCountM c hc).time < (db.originalCountM c).time ↔
      ∃ x ∈ c, ∃ t ∈ db.tids, x ∉ db.txn t := by
  rw [db.improvedCountM_time, db.originalCountM_time]
  constructor
  · intro hlt
    obtain ⟨x, hx, hEq⟩ := db.exists_itemSupport_eq_minSupportCount c hc
    have hlt' : (db.itemTidSet x).card < db.tids.card := by
      rwa [← db.itemSupport_eq_card_itemTidSet, hEq]
    have hssub : db.itemTidSet x ⊂ db.tids :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨db.itemTidSet_subset_tids x, fun h ↦ by rw [h] at hlt'; exact lt_irrefl _ hlt'⟩
    obtain ⟨t, ht, hnot⟩ := Finset.exists_of_ssubset hssub
    refine ⟨x, hx, t, ht, fun hmem ↦ hnot (TransactionDB.mem_itemTidSet.mpr ⟨ht, hmem⟩)⟩
  · rintro ⟨x, hx, t, ht, hnot⟩
    have hssub : db.itemTidSet x ⊂ db.tids :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨db.itemTidSet_subset_tids x, fun h ↦ by
          have hmem : t ∈ db.itemTidSet x := h ▸ ht
          exact hnot (TransactionDB.mem_itemTidSet.mp hmem).2⟩
    have hlt : db.itemSupport x < db.tids.card := by
      rw [db.itemSupport_eq_card_itemTidSet]
      exact Finset.card_lt_card hssub
    exact lt_of_le_of_lt (db.minSupportCount_le_itemSupport hc hx) hlt

/-! ### Candidate itemset generation -/

/-- Standard Apriori candidate generation `C_k` from `L_{k-1}` (Section 4 and Section 6.2,
Step (3)): all `k`-subsets of `⋃ L` whose every `(k-1)`-subset belongs to `L`. -/
public def aprioriCandidates (L : Finset (Finset Item)) (k : ℕ) : Finset (Finset Item) :=
  ((L.biUnion id).powersetCard k).filter (fun c ↦ c.powersetCard (k - 1) ⊆ L)

/-- Membership characterization of `aprioriCandidates L k`. -/
public theorem mem_aprioriCandidates {L : Finset (Finset Item)} {k : ℕ} {c : Finset Item} :
    c ∈ aprioriCandidates L k ↔
      c ⊆ L.biUnion id ∧ c.card = k ∧ c.powersetCard (k - 1) ⊆ L := by
  simp only [aprioriCandidates, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- No candidates of size `k ≥ 1` are generated from an empty family `L = ∅`. -/
public theorem aprioriCandidates_empty {k : ℕ} (hk : 1 ≤ k) :
    aprioriCandidates (∅ : Finset (Finset Item)) k = ∅ := by
  ext c
  rw [mem_aprioriCandidates]
  simp only [Finset.biUnion_empty, Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
  rintro rfl hcard
  simp only [Finset.card_empty] at hcard
  omega

/-- `aprioriCandidates` is monotone in `L`. -/
@[gcongr]
public theorem aprioriCandidates_mono {L₁ L₂ : Finset (Finset Item)} {k : ℕ} (hL : L₁ ⊆ L₂) :
    aprioriCandidates L₁ k ⊆ aprioriCandidates L₂ k := by
  intro c hc
  rw [mem_aprioriCandidates] at hc ⊢
  refine ⟨hc.1.trans (Finset.biUnion_subset_biUnion_of_subset_left id hL), hc.2.1, ?_⟩
  exact hc.2.2.trans hL

/-- Join-and-prune equivalence for `aprioriCandidates L k` (`k ≥ 2`): `c ∈ aprioriCandidates L k`
iff `|c| = k`, `c` is the union of two distinct sets in `L`, and every `(k-1)`-subset of `c`
belongs to `L`. -/
public theorem mem_aprioriCandidates_iff_join_prune {L : Finset (Finset Item)} {k : ℕ}
    (hk : 2 ≤ k) {c : Finset Item} :
    c ∈ aprioriCandidates L k ↔
      c.card = k ∧ (∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ c = a ∪ b) ∧
        c.powersetCard (k - 1) ⊆ L := by
  rw [mem_aprioriCandidates]
  constructor
  · rintro ⟨_, hcard, hall⟩
    have h2 : 1 < c.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    have hcx : c.erase x ∈ L := hall (Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset x c, by rw [Finset.card_erase_of_mem hx, hcard]⟩)
    have hcy : c.erase y ∈ L := hall (Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset y c, by rw [Finset.card_erase_of_mem hy, hcard]⟩)
    refine ⟨hcard, ⟨c.erase x, hcx, c.erase y, hcy, ?_, ?_⟩, hall⟩
    · intro hEq
      have hy_in : y ∈ c.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      rw [hEq] at hy_in
      exact (Finset.mem_erase.mp hy_in).1 rfl
    · ext z
      simp only [Finset.mem_union, Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx
        exact ⟨fun hz ↦ Or.inr ⟨hxy, hz⟩,
          fun h ↦ by rcases h with ⟨_, hz⟩ | ⟨_, hz⟩ <;> exact hz⟩
      · exact ⟨fun hz ↦ Or.inl ⟨hzx, hz⟩,
          fun h ↦ by rcases h with ⟨_, hz⟩ | ⟨_, hz⟩ <;> exact hz⟩
  · rintro ⟨hcard, ⟨a, ha, b, hb, _, rfl⟩, hall⟩
    refine ⟨?_, hcard, hall⟩
    intro z hz
    rw [Finset.mem_biUnion]
    rcases Finset.mem_union.mp hz with hza | hzb
    · exact ⟨a, ha, hza⟩
    · exact ⟨b, hb, hzb⟩

/-- Every frequent `k`-itemset (`k ≥ 2`) is generated by `aprioriCandidates` from `L_{k-1}`. -/
public theorem TransactionDB.frequentKItemsets_subset_aprioriCandidates
    (db : TransactionDB Tid Item) (minSup : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    db.frequentKItemsets minSup k ⊆
      aprioriCandidates (db.frequentKItemsets minSup (k - 1)) k := by
  intro c hc
  rw [TransactionDB.mem_frequentKItemsets] at hc
  rw [mem_aprioriCandidates]
  have hall : c.powersetCard (k - 1) ⊆ db.frequentKItemsets minSup (k - 1) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    exact TransactionDB.mem_frequentKItemsets.mpr
      ⟨hs.1.trans hc.1, hs.2, hc.2.2.trans (db.supportCount_anti hs.1)⟩
  refine ⟨?_, hc.2.1, hall⟩
  intro x hx
  have hcard : 1 < c.card := by omega
  obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne hcard x
  have hsub : c.erase y ∈ c.powersetCard (k - 1) := Finset.mem_powersetCard.mpr
    ⟨Finset.erase_subset y c, by rw [Finset.card_erase_of_mem hy, hc.2.1]⟩
  exact Finset.mem_biUnion.mpr ⟨c.erase y, hall hsub, Finset.mem_erase.mpr ⟨hxy.symm, hx⟩⟩

/-- Every item in a candidate of `aprioriCandidates (L_{k-1}) k` is a frequent item, and hence
`aprioriCandidates (L_{k-1}) k ⊆ (frequentItems).powersetCard k`. -/
public theorem TransactionDB.aprioriCandidates_subset_powersetCard_frequentItems
    (db : TransactionDB Tid Item) (minSup k : ℕ) :
    aprioriCandidates (db.frequentKItemsets minSup (k - 1)) k ⊆
      (db.frequentItems minSup).powersetCard k := by
  intro c hc
  rw [mem_aprioriCandidates] at hc
  rw [Finset.mem_powersetCard]
  refine ⟨fun x hx ↦ ?_, hc.2.1⟩
  obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (hc.1 hx)
  rw [TransactionDB.mem_frequentKItemsets] at hs
  refine TransactionDB.mem_frequentItems.mpr ⟨hs.1 hxs, ?_⟩
  exact hs.2.2.trans (db.supportCount_le_itemSupport hxs)

omit [DecidableEq Item] in
/-- Unpruned `k`-itemset candidate generator: all `k`-subsets of `S` (used for `S = L₁` in
Section 6.3, Tables 4–6 of `arXiv:1403.3948`). -/
public def unprunedCandidates (S : Finset Item) (k : ℕ) : Finset (Finset Item) :=
  S.powersetCard k

omit [DecidableEq Item] in
/-- Equality unfolding `unprunedCandidates`. -/
public theorem unprunedCandidates_eq (S : Finset Item) (k : ℕ) :
    unprunedCandidates S k = S.powersetCard k := by
  rfl

/-- Every frequent `k`-itemset belongs to `unprunedCandidates (db.frequentItems minSup) k`. -/
public theorem TransactionDB.frequentKItemsets_subset_unprunedCandidates
    (db : TransactionDB Tid Item) (minSup k : ℕ) :
    db.frequentKItemsets minSup k ⊆ unprunedCandidates (db.frequentItems minSup) k := by
  intro c hc
  rw [TransactionDB.mem_frequentKItemsets] at hc
  rw [unprunedCandidates_eq, Finset.mem_powersetCard]
  refine ⟨fun x hx ↦ ?_, hc.2.1⟩
  exact TransactionDB.mem_frequentItems.mpr
    ⟨hc.1 hx, hc.2.2.trans (db.supportCount_le_itemSupport hx)⟩

/-! ### Level-by-level scanning in `TimeM ℕ` -/

/-- Level-1 scan `find_frequent_1_itemsets(T)` (Section 4 and Section 6.2, Step (1)):
scans all `db.tids` for each item in `db.items` (identical for Original and Improved Apriori,
matching Table 6: `5 × 9 = 45`). -/
public def TransactionDB.level1M (db : TransactionDB Tid Item) (minSup : ℕ) :
    TimeM ℕ (Finset (Finset Item)) := do
  TimeM.tick (db.items.card * db.tids.card)
  return (db.frequentItems minSup).image singleton

/-- `level1M` returns the exact set of frequent 1-itemsets `L₁`. -/
@[simp]
public theorem TransactionDB.level1M_ret (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.level1M minSup).ret = db.frequentKItemsets minSup 1 := by
  change (TimeM.tick (db.items.card * db.tids.card) >>= fun _ ↦
    pure ((db.frequentItems minSup).image singleton)).ret = _
  rw [TimeM.ret_bind, TimeM.ret_pure, db.frequentKItemsets_one_eq_image_frequentItems]

/-- `level1M` scans `|I| * |T|` transactions. -/
@[simp]
public theorem TransactionDB.level1M_time (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.level1M minSup).time = db.items.card * db.tids.card := by
  change (TimeM.tick (db.items.card * db.tids.card) >>= fun _ ↦
    pure ((db.frequentItems minSup).image singleton)).time = _
  rw [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]

/-- Original Apriori level scan over candidate set `C`: scans all `|T|` transactions for each
candidate `c ∈ C` and retains those with `σ(c) ≥ minSup`. -/
public def TransactionDB.originalLevelM (db : TransactionDB Tid Item) (minSup : ℕ)
    (C : Finset (Finset Item)) : TimeM ℕ (Finset (Finset Item)) := do
  TimeM.tick (∑ c ∈ C, (db.originalCountM c).time)
  return C.filter (fun c ↦ minSup ≤ (db.originalCountM c).ret)

/-- Return value of `originalLevelM`. -/
@[simp]
public theorem TransactionDB.originalLevelM_ret (db : TransactionDB Tid Item) (minSup : ℕ)
    (C : Finset (Finset Item)) :
    (db.originalLevelM minSup C).ret = C.filter (fun c ↦ minSup ≤ db.supportCount c) := by
  change (TimeM.tick _ >>= fun _ ↦
    pure (C.filter (fun c ↦ minSup ≤ (db.originalCountM c).ret))).ret = _
  rw [TimeM.ret_bind, TimeM.ret_pure]
  simp only [TransactionDB.originalCountM_ret]

/-- Total transaction scans of `originalLevelM`: `|C| * |T|`. -/
@[simp]
public theorem TransactionDB.originalLevelM_time (db : TransactionDB Tid Item) (minSup : ℕ)
    (C : Finset (Finset Item)) :
    (db.originalLevelM minSup C).time = C.card * db.tids.card := by
  change (TimeM.tick (∑ c ∈ C, (db.originalCountM c).time) >>= fun _ ↦
    pure (C.filter (fun c ↦ minSup ≤ (db.originalCountM c).ret))).time = _
  rw [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  exact Finset.sum_const_nat (fun c _ ↦ db.originalCountM_time c)

/-- Improved Apriori level scan over candidate set `C` (Sections 6.1–6.3): for each candidate
`c ∈ C`, looks up `Tgt = get_Transaction_ID(x)` for a minimum-support item `x ∈ c`, scans
only `Tgt`, and retains `c` if its count is at least `minSup`. -/
public noncomputable def TransactionDB.improvedLevelM (db : TransactionDB Tid Item) (minSup : ℕ)
    (C : Finset (Finset Item)) : TimeM ℕ (Finset (Finset Item)) := do
  TimeM.tick (∑ c ∈ C, if hc : c.Nonempty then (db.improvedCountM c hc).time else db.tids.card)
  return C.filter (fun c ↦
    minSup ≤ if hc : c.Nonempty then (db.improvedCountM c hc).ret else db.tids.card)

/-- Return value of `improvedLevelM`: identical filtering by `minSup ≤ db.supportCount c`. -/
@[simp]
public theorem TransactionDB.improvedLevelM_ret (db : TransactionDB Tid Item) (minSup : ℕ)
    (C : Finset (Finset Item)) :
    (db.improvedLevelM minSup C).ret = C.filter (fun c ↦ minSup ≤ db.supportCount c) := by
  change (TimeM.tick _ >>= fun _ ↦ pure (C.filter _)).ret = _
  rw [TimeM.ret_bind, TimeM.ret_pure]
  congr 1
  funext c
  by_cases hc : c.Nonempty
  · simp only [hc, ↓reduceDIte, db.improvedCountM_ret]
  · have h0 : c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
    subst h0
    simp

/-- At every level, `improvedLevelM` computes the exact same frequent itemsets as
`originalLevelM`. -/
public theorem TransactionDB.improvedLevelM_ret_eq_originalLevelM_ret
    (db : TransactionDB Tid Item) (minSup : ℕ) (C : Finset (Finset Item)) :
    (db.improvedLevelM minSup C).ret = (db.originalLevelM minSup C).ret := by
  rw [db.improvedLevelM_ret, db.originalLevelM_ret]

/-- Total transaction scans of `improvedLevelM`: `∑ c ∈ C, db.candidateMinSupport c`. -/
@[simp]
public theorem TransactionDB.improvedLevelM_time (db : TransactionDB Tid Item) (minSup : ℕ)
    (C : Finset (Finset Item)) :
    (db.improvedLevelM minSup C).time = ∑ c ∈ C, db.candidateMinSupport c := by
  change (TimeM.tick _ >>= fun _ ↦ pure _).time = _
  rw [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  by_cases hc : c.Nonempty
  · simp only [hc, ↓reduceDIte, db.improvedCountM_time, db.candidateMinSupport_of_nonempty hc]
  · have h0 : c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
    subst h0
    simp

/-- At every level, Improved Apriori never scans more transactions than Original Apriori. -/
public theorem TransactionDB.improvedLevelM_time_le_originalLevelM_time
    (db : TransactionDB Tid Item) (minSup : ℕ) (C : Finset (Finset Item)) :
    (db.improvedLevelM minSup C).time ≤ (db.originalLevelM minSup C).time := by
  rw [db.improvedLevelM_time, db.originalLevelM_time,
    ← Finset.sum_const_nat (s := C) (f := fun _ ↦ db.tids.card) (fun _ _ ↦ rfl)]
  exact Finset.sum_le_sum (fun c _ ↦ db.candidateMinSupport_le_card_tids c)

/-- Strict level-wise scan reduction characterization: on a family `C` of nonempty candidates,
Improved Apriori scans strictly fewer transactions than Original Apriori iff some candidate
in `C` contains an item absent from at least one transaction in `db`. -/
public theorem TransactionDB.improvedLevelM_time_lt_originalLevelM_time_iff
    (db : TransactionDB Tid Item) (minSup : ℕ) {C : Finset (Finset Item)}
    (hC : ∀ c ∈ C, c.Nonempty) :
    (db.improvedLevelM minSup C).time < (db.originalLevelM minSup C).time ↔
      ∃ c ∈ C, ∃ x ∈ c, ∃ t ∈ db.tids, x ∉ db.txn t := by
  rw [db.improvedLevelM_time, db.originalLevelM_time,
    ← Finset.sum_const_nat (s := C) (f := fun _ ↦ db.tids.card) (fun _ _ ↦ rfl)]
  constructor
  · intro hlt
    by_contra hnone
    push Not at hnone
    have hge : ∑ _ ∈ C, db.tids.card ≤ ∑ c ∈ C, db.candidateMinSupport c := by
      refine Finset.sum_le_sum (fun c hc ↦ ?_)
      have hne := hC c hc
      have hnotlt : ¬ (db.improvedCountM c hne).time < (db.originalCountM c).time := by
        rw [db.improvedCountM_time_lt_original_iff]
        rintro ⟨x, hx, t, ht, hnot⟩
        exact hnot (hnone c hc x hx t ht)
      rw [db.improvedCountM_time, db.originalCountM_time] at hnotlt
      rw [db.candidateMinSupport_of_nonempty hne]
      omega
    omega
  · rintro ⟨c₀, hc₀, x, hx, t, ht, hnot⟩
    refine Finset.sum_lt_sum (fun c _ ↦ db.candidateMinSupport_le_card_tids c) ⟨c₀, hc₀, ?_⟩
    have hne := hC c₀ hc₀
    have hlt := (db.improvedCountM_time_lt_original_iff c₀ hne).mpr ⟨x, hx, t, ht, hnot⟩
    rwa [db.improvedCountM_time, db.originalCountM_time,
      ← db.candidateMinSupport_of_nonempty hne] at hlt

/-- Shrinking the candidate set never increases the Original Apriori scan count. -/
public theorem TransactionDB.originalLevelM_time_mono_candidates {db : TransactionDB Tid Item}
    {minSup : ℕ} {C₁ C₂ : Finset (Finset Item)} (hC : C₁ ⊆ C₂) :
    (db.originalLevelM minSup C₁).time ≤ (db.originalLevelM minSup C₂).time := by
  rw [db.originalLevelM_time, db.originalLevelM_time]
  exact Nat.mul_le_mul_right _ (Finset.card_le_card hC)

/-- Shrinking the candidate set never increases the Improved Apriori scan count. -/
public theorem TransactionDB.improvedLevelM_time_mono_candidates {db : TransactionDB Tid Item}
    {minSup : ℕ} {C₁ C₂ : Finset (Finset Item)} (hC : C₁ ⊆ C₂) :
    (db.improvedLevelM minSup C₁).time ≤ (db.improvedLevelM minSup C₂).time := by
  rw [db.improvedLevelM_time, db.improvedLevelM_time]
  exact Finset.sum_le_sum_of_subset hC

/-! ### Full iterative Original and Improved Apriori algorithms -/

/-- Recursive multi-level loop `For (k = 2; L_{k-1} ≠ ∅; k++)` for Original Apriori,
parameterized by a candidate generator `candGen k L_{k-1}` and bounded by fuel. -/
public def TransactionDB.originalAprioriLoopM (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item)) :
    ℕ → ℕ → Finset (Finset Item) → TimeM ℕ (Finset (Finset Item))
  | _, 0, _ => pure ∅
  | k, fuel + 1, prevL =>
    if prevL = ∅ then
      pure ∅
    else do
      let L_k ← db.originalLevelM minSup (candGen k prevL)
      let rest ← db.originalAprioriLoopM minSup candGen (k + 1) fuel L_k
      return L_k ∪ rest

/-- Recursive multi-level loop `For (k = 2; L_{k-1} ≠ ∅; k++)` for Improved Apriori
(Section 6.2, Steps (2)–(10)), parameterized by `candGen k L_{k-1}`. -/
public noncomputable def TransactionDB.improvedAprioriLoopM (db : TransactionDB Tid Item)
    (minSup : ℕ) (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item)) :
    ℕ → ℕ → Finset (Finset Item) → TimeM ℕ (Finset (Finset Item))
  | _, 0, _ => pure ∅
  | k, fuel + 1, prevL =>
    if prevL = ∅ then
      pure ∅
    else do
      let L_k ← db.improvedLevelM minSup (candGen k prevL)
      let rest ← db.improvedAprioriLoopM minSup candGen (k + 1) fuel L_k
      return L_k ∪ rest

/-- Zero-fuel time of `originalAprioriLoopM`. -/
@[simp]
public theorem TransactionDB.originalAprioriLoopM_zero_time (db : TransactionDB Tid Item)
    (minSup : ℕ) (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (k : ℕ) (prevL : Finset (Finset Item)) :
    (db.originalAprioriLoopM minSup candGen k 0 prevL).time = 0 := by
  simp [TransactionDB.originalAprioriLoopM]

/-- Early-termination time of `originalAprioriLoopM` when `prevL = ∅`. -/
@[simp]
public theorem TransactionDB.originalAprioriLoopM_empty_time (db : TransactionDB Tid Item)
    (minSup : ℕ) (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (k fuel : ℕ) :
    (db.originalAprioriLoopM minSup candGen k (fuel + 1) ∅).time = 0 := by
  simp [TransactionDB.originalAprioriLoopM]

/-- Step time equation for `originalAprioriLoopM` when `prevL ≠ ∅`. -/
public theorem TransactionDB.originalAprioriLoopM_succ_time_of_ne_empty
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (k fuel : ℕ) {prevL : Finset (Finset Item)} (hne : prevL ≠ ∅) :
    (db.originalAprioriLoopM minSup candGen k (fuel + 1) prevL).time =
      (db.originalLevelM minSup (candGen k prevL)).time +
        (db.originalAprioriLoopM minSup candGen (k + 1) fuel
          (db.originalLevelM minSup (candGen k prevL)).ret).time := by
  simp [TransactionDB.originalAprioriLoopM, hne]

/-- Zero-fuel time of `improvedAprioriLoopM`. -/
@[simp]
public theorem TransactionDB.improvedAprioriLoopM_zero_time (db : TransactionDB Tid Item)
    (minSup : ℕ) (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (k : ℕ) (prevL : Finset (Finset Item)) :
    (db.improvedAprioriLoopM minSup candGen k 0 prevL).time = 0 := by
  simp [TransactionDB.improvedAprioriLoopM]

/-- Early-termination time of `improvedAprioriLoopM` when `prevL = ∅`. -/
@[simp]
public theorem TransactionDB.improvedAprioriLoopM_empty_time (db : TransactionDB Tid Item)
    (minSup : ℕ) (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (k fuel : ℕ) :
    (db.improvedAprioriLoopM minSup candGen k (fuel + 1) ∅).time = 0 := by
  simp [TransactionDB.improvedAprioriLoopM]

/-- Step time equation for `improvedAprioriLoopM` when `prevL ≠ ∅`. -/
public theorem TransactionDB.improvedAprioriLoopM_succ_time_of_ne_empty
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (k fuel : ℕ) {prevL : Finset (Finset Item)} (hne : prevL ≠ ∅) :
    (db.improvedAprioriLoopM minSup candGen k (fuel + 1) prevL).time =
      (db.improvedLevelM minSup (candGen k prevL)).time +
        (db.improvedAprioriLoopM minSup candGen (k + 1) fuel
          (db.improvedLevelM minSup (candGen k prevL)).ret).time := by
  simp [TransactionDB.improvedAprioriLoopM, hne]

/-- Exact output equivalence of the multi-level loops for any candidate generator `candGen`. -/
public theorem TransactionDB.improvedAprioriLoopM_ret_eq_original
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (k fuel : ℕ) (prevL : Finset (Finset Item)) :
    (db.improvedAprioriLoopM minSup candGen k fuel prevL).ret =
      (db.originalAprioriLoopM minSup candGen k fuel prevL).ret := by
  induction fuel generalizing k prevL with
  | zero =>
    rfl
  | succ fuel ih =>
    simp only [TransactionDB.improvedAprioriLoopM, TransactionDB.originalAprioriLoopM]
    split_ifs
    · rfl
    · simp only [TimeM.ret_bind, TimeM.ret_pure, db.improvedLevelM_ret_eq_originalLevelM_ret]
      rw [ih (k + 1) (db.originalLevelM minSup (candGen k prevL)).ret]

/-- Universal scan-count dominance of `improvedAprioriLoopM` over `originalAprioriLoopM`. -/
public theorem TransactionDB.improvedAprioriLoopM_time_le_original
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (k fuel : ℕ) (prevL : Finset (Finset Item)) :
    (db.improvedAprioriLoopM minSup candGen k fuel prevL).time ≤
      (db.originalAprioriLoopM minSup candGen k fuel prevL).time := by
  induction fuel generalizing k prevL with
  | zero =>
    exact le_rfl
  | succ fuel ih =>
    simp only [TransactionDB.improvedAprioriLoopM, TransactionDB.originalAprioriLoopM]
    split_ifs
    · exact le_rfl
    · simp only [TimeM.time_bind, TimeM.time_pure, add_zero,
        db.improvedLevelM_ret_eq_originalLevelM_ret]
      exact add_le_add
        (db.improvedLevelM_time_le_originalLevelM_time minSup (candGen k prevL))
        (ih (k + 1) (db.originalLevelM minSup (candGen k prevL)).ret)

/-- Helper computing `originalLevelM.ret = frequentKItemsets minSup k` from sound and complete
candidate generation at level `k`. -/
private theorem originalLevelM_ret_eq_frequentKItemsets
    (db : TransactionDB Tid Item) (minSup k : ℕ) {C : Finset (Finset Item)}
    (hsound : C ⊆ db.items.powersetCard k)
    (hcomp : db.frequentKItemsets minSup k ⊆ C) :
    (db.originalLevelM minSup C).ret = db.frequentKItemsets minSup k := by
  rw [db.originalLevelM_ret]
  ext c
  rw [Finset.mem_filter, TransactionDB.mem_frequentKItemsets]
  constructor
  · rintro ⟨hcand, hsup⟩
    have hmem := Finset.mem_powersetCard.mp (hsound hcand)
    exact ⟨hmem.1, hmem.2, hsup⟩
  · rintro ⟨hsub, hcard, hsup⟩
    exact ⟨hcomp (TransactionDB.mem_frequentKItemsets.mpr ⟨hsub, hcard, hsup⟩), hsup⟩

/-- Correctness of the multi-level loop: whenever `candGen` is sound (`⊆ powersetCard k items`)
and complete (`frequentKItemsets minSup k ⊆ candGen k (frequentKItemsets minSup (k - 1))`) for
all `k ≥ 2`, the loop returns the exact union of `L_j` for `k ≤ j < k + fuel`. -/
public theorem TransactionDB.originalAprioriLoopM_ret_eq_biUnion
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (hsound : ∀ j ≥ 2, candGen j (db.frequentKItemsets minSup (j - 1)) ⊆ db.items.powersetCard j)
    (hcomp : ∀ j ≥ 2, db.frequentKItemsets minSup j ⊆
      candGen j (db.frequentKItemsets minSup (j - 1))) :
    ∀ (fuel k : ℕ), 2 ≤ k →
      (db.originalAprioriLoopM minSup candGen k fuel (db.frequentKItemsets minSup (k - 1))).ret =
        (Finset.Ico k (k + fuel)).biUnion (db.frequentKItemsets minSup)
  | 0, k, _ => by
    simp [TransactionDB.originalAprioriLoopM]
  | fuel + 1, k, hk => by
    simp only [TransactionDB.originalAprioriLoopM]
    by_cases hEmpty : db.frequentKItemsets minSup (k - 1) = ∅
    · simp only [hEmpty, ↓reduceIte, TimeM.ret_pure]
      ext c
      simp only [Finset.notMem_empty, Finset.mem_biUnion, Finset.mem_Ico, false_iff, not_exists,
        not_and]
      intro j hj hcj
      rw [db.frequentKItemsets_empty_of_le (by omega) hEmpty] at hcj
      exact Finset.notMem_empty c hcj
    · simp only [hEmpty, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      have hlevel := originalLevelM_ret_eq_frequentKItemsets db minSup k (hsound k hk) (hcomp k hk)
      rw [hlevel]
      have hnext := db.originalAprioriLoopM_ret_eq_biUnion minSup candGen hsound hcomp fuel
        (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hnext
      rw [hnext]
      ext c
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro (hc | ⟨j, hj, hcj⟩)
        · exact ⟨k, ⟨le_rfl, by omega⟩, hc⟩
        · exact ⟨j, ⟨by omega, by omega⟩, hcj⟩
      · rintro ⟨j, hj, hcj⟩
        by_cases hjk : j = k
        · exact Or.inl (hjk ▸ hcj)
        · exact Or.inr ⟨j, ⟨by omega, by omega⟩, hcj⟩

/-- Full Original Apriori algorithm parameterized by candidate generator `candGen`. -/
public def TransactionDB.originalAprioriWithM (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item)) :
    TimeM ℕ (Finset (Finset Item)) := do
  let L₁ ← db.level1M minSup
  let rest ← db.originalAprioriLoopM minSup candGen 2 db.items.card L₁
  return L₁ ∪ rest

/-- Full Improved Apriori algorithm parameterized by candidate generator `candGen`. -/
public noncomputable def TransactionDB.improvedAprioriWithM (db : TransactionDB Tid Item)
    (minSup : ℕ) (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item)) :
    TimeM ℕ (Finset (Finset Item)) := do
  let L₁ ← db.level1M minSup
  let rest ← db.improvedAprioriLoopM minSup candGen 2 db.items.card L₁
  return L₁ ∪ rest

/-- Time decomposition of `originalAprioriWithM` into level 1 plus the level `k ≥ 2` loop. -/
public theorem TransactionDB.originalAprioriWithM_time_eq (db : TransactionDB Tid Item)
    (minSup : ℕ) (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item)) :
    (db.originalAprioriWithM minSup candGen).time =
      db.items.card * db.tids.card +
        (db.originalAprioriLoopM minSup candGen 2 db.items.card
          (db.frequentKItemsets minSup 1)).time := by
  simp [TransactionDB.originalAprioriWithM]

/-- Time decomposition of `improvedAprioriWithM` into level 1 plus the level `k ≥ 2` loop. -/
public theorem TransactionDB.improvedAprioriWithM_time_eq (db : TransactionDB Tid Item)
    (minSup : ℕ) (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item)) :
    (db.improvedAprioriWithM minSup candGen).time =
      db.items.card * db.tids.card +
        (db.improvedAprioriLoopM minSup candGen 2 db.items.card
          (db.frequentKItemsets minSup 1)).time := by
  simp [TransactionDB.improvedAprioriWithM]

/-- Exact output equivalence of full Original and Improved Apriori for any `candGen`. -/
public theorem TransactionDB.improvedAprioriWithM_ret_eq_original
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item)) :
    (db.improvedAprioriWithM minSup candGen).ret =
      (db.originalAprioriWithM minSup candGen).ret := by
  simp only [TransactionDB.improvedAprioriWithM, TransactionDB.originalAprioriWithM,
    TimeM.ret_bind, TimeM.ret_pure, db.improvedAprioriLoopM_ret_eq_original]

/-- Universal scan-count dominance of full Improved Apriori over Original Apriori for any
`candGen`. -/
public theorem TransactionDB.improvedAprioriWithM_time_le_original
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item)) :
    (db.improvedAprioriWithM minSup candGen).time ≤
      (db.originalAprioriWithM minSup candGen).time := by
  rw [db.improvedAprioriWithM_time_eq, db.originalAprioriWithM_time_eq]
  exact Nat.add_le_add_left
    (db.improvedAprioriLoopM_time_le_original minSup candGen 2 db.items.card
      (db.frequentKItemsets minSup 1)) _

/-- Soundness and completeness of `originalAprioriWithM` for any sound and complete `candGen`. -/
public theorem TransactionDB.originalAprioriWithM_ret_eq_frequentItemsets
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (hsound : ∀ j ≥ 2, candGen j (db.frequentKItemsets minSup (j - 1)) ⊆ db.items.powersetCard j)
    (hcomp : ∀ j ≥ 2, db.frequentKItemsets minSup j ⊆
      candGen j (db.frequentKItemsets minSup (j - 1))) :
    (db.originalAprioriWithM minSup candGen).ret = db.frequentItemsets minSup := by
  simp only [TransactionDB.originalAprioriWithM, TimeM.ret_bind, TimeM.ret_pure,
    TransactionDB.level1M_ret]
  have hloop := db.originalAprioriLoopM_ret_eq_biUnion minSup candGen hsound hcomp
    db.items.card 2 (le_refl 2)
  rw [hloop, db.frequentItemsets_eq_biUnion_frequentKItemsets]
  ext c
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro (hc1 | ⟨j, hj, hcj⟩)
    · rw [TransactionDB.mem_frequentKItemsets] at hc1
      have hpos : 1 ≤ db.items.card := by
        have hle := Finset.card_le_card hc1.1
        omega
      exact ⟨1, ⟨le_rfl, hpos⟩, TransactionDB.mem_frequentKItemsets.mpr hc1⟩
    · by_cases hle : j ≤ db.items.card
      · exact ⟨j, ⟨by omega, hle⟩, hcj⟩
      · rw [db.frequentKItemsets_empty_of_card_lt (by omega)] at hcj
        exact (Finset.notMem_empty c hcj).elim
  · rintro ⟨j, hj, hcj⟩
    by_cases hj1 : j = 1
    · exact Or.inl (hj1 ▸ hcj)
    · exact Or.inr ⟨j, ⟨by omega, by omega⟩, hcj⟩

/-- Soundness and completeness of `improvedAprioriWithM` for any sound and complete `candGen`. -/
public theorem TransactionDB.improvedAprioriWithM_ret_eq_frequentItemsets
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (candGen : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (hsound : ∀ j ≥ 2, candGen j (db.frequentKItemsets minSup (j - 1)) ⊆ db.items.powersetCard j)
    (hcomp : ∀ j ≥ 2, db.frequentKItemsets minSup j ⊆
      candGen j (db.frequentKItemsets minSup (j - 1))) :
    (db.improvedAprioriWithM minSup candGen).ret = db.frequentItemsets minSup := by
  rw [db.improvedAprioriWithM_ret_eq_original,
    db.originalAprioriWithM_ret_eq_frequentItemsets minSup candGen hsound hcomp]

/-- Monotonicity of loop scan cost when comparing two sound & complete candidate generators
satisfying `candGen₁ k L_{k-1} ⊆ candGen₂ k L_{k-1}` at every level `k ≥ 2`. -/
private theorem originalAprioriLoopM_time_le_of_candGen_subset
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (cg₁ cg₂ : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (hsound₁ : ∀ j ≥ 2, cg₁ j (db.frequentKItemsets minSup (j - 1)) ⊆ db.items.powersetCard j)
    (hcomp₁ : ∀ j ≥ 2, db.frequentKItemsets minSup j ⊆
      cg₁ j (db.frequentKItemsets minSup (j - 1)))
    (hsound₂ : ∀ j ≥ 2, cg₂ j (db.frequentKItemsets minSup (j - 1)) ⊆ db.items.powersetCard j)
    (hcomp₂ : ∀ j ≥ 2, db.frequentKItemsets minSup j ⊆
      cg₂ j (db.frequentKItemsets minSup (j - 1)))
    (hsub : ∀ j ≥ 2, cg₁ j (db.frequentKItemsets minSup (j - 1)) ⊆
      cg₂ j (db.frequentKItemsets minSup (j - 1))) :
    ∀ (fuel k : ℕ), 2 ≤ k →
      (db.originalAprioriLoopM minSup cg₁ k fuel (db.frequentKItemsets minSup (k - 1))).time ≤
        (db.originalAprioriLoopM minSup cg₂ k fuel (db.frequentKItemsets minSup (k - 1))).time
  | 0, _, _ => le_rfl
  | fuel + 1, k, hk => by
    by_cases hEmpty : db.frequentKItemsets minSup (k - 1) = ∅
    · rw [hEmpty, db.originalAprioriLoopM_empty_time, db.originalAprioriLoopM_empty_time]
    · rw [db.originalAprioriLoopM_succ_time_of_ne_empty _ _ _ _ hEmpty,
        db.originalAprioriLoopM_succ_time_of_ne_empty _ _ _ _ hEmpty]
      rw [originalLevelM_ret_eq_frequentKItemsets db minSup k (hsound₁ k hk) (hcomp₁ k hk),
        originalLevelM_ret_eq_frequentKItemsets db minSup k (hsound₂ k hk) (hcomp₂ k hk)]
      have hnext := originalAprioriLoopM_time_le_of_candGen_subset db minSup cg₁ cg₂
        hsound₁ hcomp₁ hsound₂ hcomp₂ hsub fuel (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hnext
      exact add_le_add (db.originalLevelM_time_mono_candidates (hsub k hk)) hnext

/-- Same candidate-set dominance for `improvedAprioriLoopM`. -/
private theorem improvedAprioriLoopM_time_le_of_candGen_subset
    (db : TransactionDB Tid Item) (minSup : ℕ)
    (cg₁ cg₂ : ℕ → Finset (Finset Item) → Finset (Finset Item))
    (hsound₁ : ∀ j ≥ 2, cg₁ j (db.frequentKItemsets minSup (j - 1)) ⊆ db.items.powersetCard j)
    (hcomp₁ : ∀ j ≥ 2, db.frequentKItemsets minSup j ⊆
      cg₁ j (db.frequentKItemsets minSup (j - 1)))
    (hsound₂ : ∀ j ≥ 2, cg₂ j (db.frequentKItemsets minSup (j - 1)) ⊆ db.items.powersetCard j)
    (hcomp₂ : ∀ j ≥ 2, db.frequentKItemsets minSup j ⊆
      cg₂ j (db.frequentKItemsets minSup (j - 1)))
    (hsub : ∀ j ≥ 2, cg₁ j (db.frequentKItemsets minSup (j - 1)) ⊆
      cg₂ j (db.frequentKItemsets minSup (j - 1))) :
    ∀ (fuel k : ℕ), 2 ≤ k →
      (db.improvedAprioriLoopM minSup cg₁ k fuel (db.frequentKItemsets minSup (k - 1))).time ≤
        (db.improvedAprioriLoopM minSup cg₂ k fuel (db.frequentKItemsets minSup (k - 1))).time
  | 0, _, _ => le_rfl
  | fuel + 1, k, hk => by
    by_cases hEmpty : db.frequentKItemsets minSup (k - 1) = ∅
    · rw [hEmpty, db.improvedAprioriLoopM_empty_time, db.improvedAprioriLoopM_empty_time]
    · rw [db.improvedAprioriLoopM_succ_time_of_ne_empty _ _ _ _ hEmpty,
        db.improvedAprioriLoopM_succ_time_of_ne_empty _ _ _ _ hEmpty,
        db.improvedLevelM_ret_eq_originalLevelM_ret, db.improvedLevelM_ret_eq_originalLevelM_ret]
      rw [originalLevelM_ret_eq_frequentKItemsets db minSup k (hsound₁ k hk) (hcomp₁ k hk),
        originalLevelM_ret_eq_frequentKItemsets db minSup k (hsound₂ k hk) (hcomp₂ k hk)]
      have hnext := improvedAprioriLoopM_time_le_of_candGen_subset db minSup cg₁ cg₂
        hsound₁ hcomp₁ hsound₂ hcomp₂ hsub fuel (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hnext
      exact add_le_add (db.improvedLevelM_time_mono_candidates (hsub k hk)) hnext

/-- **Standard Original Apriori Algorithm** (Section 4 of `arXiv:1403.3948`):
uses join-and-prune candidate generation `aprioriCandidates` and scans all `|T|` transactions
per candidate. -/
public def TransactionDB.originalAprioriM (db : TransactionDB Tid Item) (minSup : ℕ) :
    TimeM ℕ (Finset (Finset Item)) :=
  db.originalAprioriWithM minSup (fun k prevL ↦ aprioriCandidates prevL k)

/-- **Improved Apriori Algorithm** (Sections 6.1–6.2 of `arXiv:1403.3948`):
uses join-and-prune candidate generation `aprioriCandidates` and scans only the TID list of a
minimum-support item per candidate. -/
public noncomputable def TransactionDB.improvedAprioriM (db : TransactionDB Tid Item)
    (minSup : ℕ) : TimeM ℕ (Finset (Finset Item)) :=
  db.improvedAprioriWithM minSup (fun k prevL ↦ aprioriCandidates prevL k)

/-- **Original Apriori (Section 6.3 unpruned `L₁`-subset candidate variant)**:
evaluates all `k`-subsets of `L₁` at each level `k ≥ 2` until `L_{k-1} = ∅` (matching Tables
4–6 of `arXiv:1403.3948`). -/
public def TransactionDB.originalUnprunedAprioriM (db : TransactionDB Tid Item) (minSup : ℕ) :
    TimeM ℕ (Finset (Finset Item)) :=
  db.originalAprioriWithM minSup (fun k _ ↦ unprunedCandidates (db.frequentItems minSup) k)

/-- **Improved Apriori (Section 6.3 unpruned `L₁`-subset candidate variant)**:
evaluates all `k`-subsets of `L₁` at each level `k ≥ 2` until `L_{k-1} = ∅` using minimum-support
TID lists (matching Tables 4–6 of `arXiv:1403.3948`). -/
public noncomputable def TransactionDB.improvedUnprunedAprioriM (db : TransactionDB Tid Item)
    (minSup : ℕ) : TimeM ℕ (Finset (Finset Item)) :=
  db.improvedAprioriWithM minSup (fun k _ ↦ unprunedCandidates (db.frequentItems minSup) k)

/-- Time decomposition of `originalAprioriM`. -/
public theorem TransactionDB.originalAprioriM_time_eq (db : TransactionDB Tid Item)
    (minSup : ℕ) :
    (db.originalAprioriM minSup).time =
      db.items.card * db.tids.card +
        (db.originalAprioriLoopM minSup (fun k prevL ↦ aprioriCandidates prevL k) 2
          db.items.card (db.frequentKItemsets minSup 1)).time :=
  db.originalAprioriWithM_time_eq minSup _

/-- Time decomposition of `improvedAprioriM`. -/
public theorem TransactionDB.improvedAprioriM_time_eq (db : TransactionDB Tid Item)
    (minSup : ℕ) :
    (db.improvedAprioriM minSup).time =
      db.items.card * db.tids.card +
        (db.improvedAprioriLoopM minSup (fun k prevL ↦ aprioriCandidates prevL k) 2
          db.items.card (db.frequentKItemsets minSup 1)).time :=
  db.improvedAprioriWithM_time_eq minSup _

/-- Time decomposition of `originalUnprunedAprioriM`. -/
public theorem TransactionDB.originalUnprunedAprioriM_time_eq (db : TransactionDB Tid Item)
    (minSup : ℕ) :
    (db.originalUnprunedAprioriM minSup).time =
      db.items.card * db.tids.card +
        (db.originalAprioriLoopM minSup
          (fun k _ ↦ unprunedCandidates (db.frequentItems minSup) k) 2
          db.items.card (db.frequentKItemsets minSup 1)).time :=
  db.originalAprioriWithM_time_eq minSup _

/-- Time decomposition of `improvedUnprunedAprioriM`. -/
public theorem TransactionDB.improvedUnprunedAprioriM_time_eq (db : TransactionDB Tid Item)
    (minSup : ℕ) :
    (db.improvedUnprunedAprioriM minSup).time =
      db.items.card * db.tids.card +
        (db.improvedAprioriLoopM minSup
          (fun k _ ↦ unprunedCandidates (db.frequentItems minSup) k) 2
          db.items.card (db.frequentKItemsets minSup 1)).time :=
  db.improvedAprioriWithM_time_eq minSup _

/-- Exact output equivalence of Improved Apriori and Original Apriori. -/
public theorem TransactionDB.improvedAprioriM_ret_eq_originalAprioriM_ret
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.improvedAprioriM minSup).ret = (db.originalAprioriM minSup).ret :=
  db.improvedAprioriWithM_ret_eq_original minSup _

/-- Soundness and completeness of Original Apriori: it discovers the exact set of all nonempty
frequent itemsets. -/
public theorem TransactionDB.originalAprioriM_ret_eq_frequentItemsets
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.originalAprioriM minSup).ret = db.frequentItemsets minSup :=
  db.originalAprioriWithM_ret_eq_frequentItemsets minSup _
    (fun j _ ↦ (db.aprioriCandidates_subset_powersetCard_frequentItems minSup j).trans
      (Finset.powersetCard_mono (db.frequentItems_subset_items minSup)))
    (fun _ hj ↦ db.frequentKItemsets_subset_aprioriCandidates minSup hj)

/-- **Main Correctness Theorem (Improved Apriori)**: Improved Apriori discovers the exact set
of all nonempty frequent itemsets. -/
public theorem TransactionDB.improvedAprioriM_ret_eq_frequentItemsets
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.improvedAprioriM minSup).ret = db.frequentItemsets minSup := by
  rw [db.improvedAprioriM_ret_eq_originalAprioriM_ret,
    db.originalAprioriM_ret_eq_frequentItemsets]

/-- **Main Scan-Cost Dominance Theorem**: Improved Apriori scans at most as many transactions
as Original Apriori on every database and every threshold `minSup`. -/
public theorem TransactionDB.improvedAprioriM_time_le_originalAprioriM_time
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.improvedAprioriM minSup).time ≤ (db.originalAprioriM minSup).time :=
  db.improvedAprioriWithM_time_le_original minSup _

/-- Exact output equivalence for the Section 6.3 unpruned variant. -/
public theorem TransactionDB.improvedUnprunedAprioriM_ret_eq_original
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.improvedUnprunedAprioriM minSup).ret = (db.originalUnprunedAprioriM minSup).ret :=
  db.improvedAprioriWithM_ret_eq_original minSup _

/-- Soundness and completeness of the Section 6.3 unpruned Improved Apriori variant. -/
public theorem TransactionDB.improvedUnprunedAprioriM_ret_eq_frequentItemsets
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.improvedUnprunedAprioriM minSup).ret = db.frequentItemsets minSup :=
  db.improvedAprioriWithM_ret_eq_frequentItemsets minSup _
    (fun _ _ ↦ Finset.powersetCard_mono (db.frequentItems_subset_items minSup))
    (fun j _ ↦ db.frequentKItemsets_subset_unprunedCandidates minSup j)

/-- Both Apriori-pruned and Section 6.3 unpruned Improved Apriori compute the exact same
frequent itemsets. -/
public theorem TransactionDB.improvedUnprunedAprioriM_ret_eq_improvedAprioriM_ret
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.improvedUnprunedAprioriM minSup).ret = (db.improvedAprioriM minSup).ret := by
  rw [db.improvedUnprunedAprioriM_ret_eq_frequentItemsets,
    db.improvedAprioriM_ret_eq_frequentItemsets]

/-- Scan-count dominance for the Section 6.3 unpruned variant. -/
public theorem TransactionDB.improvedUnprunedAprioriM_time_le_original
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.improvedUnprunedAprioriM minSup).time ≤ (db.originalUnprunedAprioriM minSup).time :=
  db.improvedAprioriWithM_time_le_original minSup _

/-- Combining Apriori downward-closure pruning with the Improved Apriori TID scan never
increases total transaction scans compared to the unpruned variant. -/
public theorem TransactionDB.improvedAprioriM_time_le_improvedUnprunedAprioriM_time
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.improvedAprioriM minSup).time ≤ (db.improvedUnprunedAprioriM minSup).time := by
  rw [db.improvedAprioriM_time_eq, db.improvedUnprunedAprioriM_time_eq]
  exact Nat.add_le_add_left
    (improvedAprioriLoopM_time_le_of_candGen_subset db minSup
      (fun k prevL ↦ aprioriCandidates prevL k)
      (fun k _ ↦ unprunedCandidates (db.frequentItems minSup) k)
      (fun j _ ↦ (db.aprioriCandidates_subset_powersetCard_frequentItems minSup j).trans
        (Finset.powersetCard_mono (db.frequentItems_subset_items minSup)))
      (fun _ hj ↦ db.frequentKItemsets_subset_aprioriCandidates minSup hj)
      (fun _ _ ↦ Finset.powersetCard_mono (db.frequentItems_subset_items minSup))
      (fun j _ ↦ db.frequentKItemsets_subset_unprunedCandidates minSup j)
      (fun j _ ↦ db.aprioriCandidates_subset_powersetCard_frequentItems minSup j)
      db.items.card 2 (le_refl 2)) _

/-- Apriori downward-closure pruning never increases Original Apriori transaction scans. -/
public theorem TransactionDB.originalAprioriM_time_le_originalUnprunedAprioriM_time
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    (db.originalAprioriM minSup).time ≤ (db.originalUnprunedAprioriM minSup).time := by
  rw [db.originalAprioriM_time_eq, db.originalUnprunedAprioriM_time_eq]
  exact Nat.add_le_add_left
    (originalAprioriLoopM_time_le_of_candGen_subset db minSup
      (fun k prevL ↦ aprioriCandidates prevL k)
      (fun k _ ↦ unprunedCandidates (db.frequentItems minSup) k)
      (fun j _ ↦ (db.aprioriCandidates_subset_powersetCard_frequentItems minSup j).trans
        (Finset.powersetCard_mono (db.frequentItems_subset_items minSup)))
      (fun _ hj ↦ db.frequentKItemsets_subset_aprioriCandidates minSup hj)
      (fun _ _ ↦ Finset.powersetCard_mono (db.frequentItems_subset_items minSup))
      (fun j _ ↦ db.frequentKItemsets_subset_unprunedCandidates minSup j)
      (fun j _ ↦ db.aprioriCandidates_subset_powersetCard_frequentItems minSup j)
      db.items.card 2 (le_refl 2)) _

/-- **Phase 2 Association Rule Soundness & Completeness** (Section 2 and Section 6.3):
generating strong association rules from Improved Apriori's output yields the exact same strong
rules as Original Apriori and equals the ground-truth strong rules of `db`. -/
public theorem TransactionDB.improvedAprioriM_strongRules_eq_groundTruth
    (db : TransactionDB Tid Item) (minSup : ℕ) (minConf : ℚ) :
    db.strongRulesFrom minConf (db.improvedAprioriM minSup).ret =
      db.strongRulesFrom minConf (db.frequentItemsets minSup) := by
  rw [db.improvedAprioriM_ret_eq_frequentItemsets]

/-- Strong association rules generated from Improved Apriori match those from Original Apriori. -/
public theorem TransactionDB.improvedAprioriM_strongRules_eq_original
    (db : TransactionDB Tid Item) (minSup : ℕ) (minConf : ℚ) :
    db.strongRulesFrom minConf (db.improvedAprioriM minSup).ret =
      db.strongRulesFrom minConf (db.originalAprioriM minSup).ret := by
  rw [db.improvedAprioriM_ret_eq_originalAprioriM_ret]

end Algorithms

end Papers.arxiv_1403_3948
