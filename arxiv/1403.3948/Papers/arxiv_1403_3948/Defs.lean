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

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Association Rule Mining and the Improved Apriori Algorithm

This module formalizes the foundational definitions and basic properties from Sections 2, 4, and
6.1 of Mohammed Al-Maolegi and Bassam Arkok, *An Improved Apriori Algorithm for Association Rules*
(`arXiv:1403.3948`), working under standard Lean axioms.

## Main definitions

- `TransactionDB`: A finite transaction database `T = {T₁, ..., Tₘ}` over an item universe `I`
  (Section 6.1, Definition 1), indexed by transaction identifiers so distinct transactions may
  contain identical itemsets (as in Table 1, where `T₂ = T₃ = {I₂, I₄}`).
- `TransactionDB.tidSet` and `TransactionDB.itemTidSet`: Transaction-ID sets for itemsets and
  single items (`get_Transaction_ID`, Section 6.2).
- `TransactionDB.supportCount` and `TransactionDB.itemSupport`: Support count `σ(X)` of an
  itemset `X` (Section 6.1, Definition 2).
- `TransactionDB.IsKItemset`, `TransactionDB.IsFrequent`, `TransactionDB.frequentKItemsets`,
  and `TransactionDB.frequentItemsets`: `k`-itemsets and frequent itemsets `L_k`
  (Section 6.1, Definitions 1 and 3).
- `AssociationRule`, `TransactionDB.confidence`, `TransactionDB.IsStrongRule`, and
  `partitionRules`: Association rules `X → Y`, confidence, and partition-rule generation
  (Section 2 and Section 6.3).

## Main results

- `TransactionDB.tidSet_eq_biInter_itemTidSet`: Exact representation of itemset TID sets as
  intersections of single-item TID sets.
- `TransactionDB.isFrequent_of_subset` and `TransactionDB.not_isFrequent_of_superset`: The
  Apriori downward-closure (anti-monotonicity) property (Section 4).
- `TransactionDB.frequentItemsets_eq_biUnion_frequentKItemsets`: Decomposition of all nonempty
  frequent itemsets into level-`k` families `L_k` (`1 ≤ k ≤ |I|`).
- `card_partitionRules`: Exact count `2^n - 2` of partition association rules `X → S \ X`
  generated from an `n`-itemset `S` (`1 ≤ n`).
-/

public section

namespace Papers.arxiv_1403_3948

universe u v

/-- A finite transaction database `T = {T₁, ..., Tₘ}` over an item universe `I`
(Section 6.1, Definition 1 of `arXiv:1403.3948`). Transactions are indexed by distinct
transaction identifiers `Tid` so that multiple transactions may contain the same set of items. -/
@[ext]
public structure TransactionDB (Tid : Type u) (Item : Type v) where
  /-- The finite universe `I` of items. -/
  items : Finset Item
  /-- The finite set of transaction identifiers (`T_ID`). -/
  tids : Finset Tid
  /-- The itemset purchased in each transaction. -/
  txn : Tid → Finset Item
  /-- Every recorded transaction is a subset of the item universe `I`. -/
  txn_subset : ∀ t ∈ tids, txn t ⊆ items

/-- An association rule `X → Y` between two nonempty disjoint itemsets `X` and `Y`
(Section 2 of `arXiv:1403.3948`). -/
@[ext]
public structure AssociationRule (Item : Type v) where
  /-- The antecedent itemset `X` of the rule `X → Y`. -/
  antecedent : Finset Item
  /-- The consequent itemset `Y` of the rule `X → Y`. -/
  consequent : Finset Item
  /-- The antecedent is nonempty. -/
  antecedent_nonempty : antecedent.Nonempty
  /-- The consequent is nonempty. -/
  consequent_nonempty : consequent.Nonempty
  /-- The antecedent and consequent share no items. -/
  disjoint : Disjoint antecedent consequent

section TransactionDB

variable {Tid : Type u} {Item : Type v}

/-- `db.IsKItemset k X` asserts that `X ⊆ I` is a `k`-itemset
(Section 6.1, Definition 1 of `arXiv:1403.3948`). -/
public def TransactionDB.IsKItemset (db : TransactionDB Tid Item) (k : ℕ)
    (X : Finset Item) : Prop :=
  X ⊆ db.items ∧ X.card = k

/-- Semantic characterization of `TransactionDB.IsKItemset`. -/
public theorem TransactionDB.isKItemset_iff {db : TransactionDB Tid Item} {k : ℕ}
    {X : Finset Item} :
    db.IsKItemset k X ↔ X ⊆ db.items ∧ X.card = k :=
  Iff.rfl

/-- An itemset is a `k`-itemset iff it lies in `db.items.powersetCard k`. -/
public theorem TransactionDB.isKItemset_iff_mem_powersetCard {db : TransactionDB Tid Item} {k : ℕ}
    {X : Finset Item} :
    db.IsKItemset k X ↔ X ∈ db.items.powersetCard k := by
  rw [TransactionDB.isKItemset_iff, Finset.mem_powersetCard]

section DecidableItem

variable [DecidableEq Item]

/-- The set of transaction IDs in `db` whose transaction contains every item of `X`. -/
public def TransactionDB.tidSet (db : TransactionDB Tid Item) (X : Finset Item) : Finset Tid :=
  db.tids.filter (fun t ↦ X ⊆ db.txn t)

/-- Filter expression for `TransactionDB.tidSet`. -/
public theorem TransactionDB.tidSet_eq_filter (db : TransactionDB Tid Item) (X : Finset Item) :
    db.tidSet X = db.tids.filter (fun t ↦ X ⊆ db.txn t) := by
  rfl

/-- Membership in `db.tidSet X`. -/
public theorem TransactionDB.mem_tidSet {db : TransactionDB Tid Item} {X : Finset Item} {t : Tid} :
    t ∈ db.tidSet X ↔ t ∈ db.tids ∧ X ⊆ db.txn t := by
  rw [TransactionDB.tidSet_eq_filter, Finset.mem_filter]

/-- Every transaction ID in `db.tidSet X` belongs to `db.tids`. -/
public theorem TransactionDB.tidSet_subset_tids (db : TransactionDB Tid Item) (X : Finset Item) :
    db.tidSet X ⊆ db.tids :=
  Finset.filter_subset _ _

/-- The TID set of the empty itemset is all transaction IDs. -/
@[simp]
public theorem TransactionDB.tidSet_empty (db : TransactionDB Tid Item) :
    db.tidSet ∅ = db.tids := by
  ext t
  simp [TransactionDB.mem_tidSet]

/-- Enlarging an itemset shrinks its TID set (anti-monotonicity). -/
@[gcongr]
public theorem TransactionDB.tidSet_anti {db : TransactionDB Tid Item} {X Y : Finset Item}
    (hXY : X ⊆ Y) : db.tidSet Y ⊆ db.tidSet X := by
  intro t ht
  rw [TransactionDB.mem_tidSet] at ht ⊢
  exact ⟨ht.1, hXY.trans ht.2⟩

/-- The TID set of a union `X ∪ Y` is the intersection of the TID sets of `X` and `Y`. -/
public theorem TransactionDB.tidSet_union [DecidableEq Tid] (db : TransactionDB Tid Item)
    (X Y : Finset Item) :
    db.tidSet (X ∪ Y) = db.tidSet X ∩ db.tidSet Y := by
  ext t
  simp only [TransactionDB.mem_tidSet, Finset.mem_inter, Finset.union_subset_iff]
  tauto

/-- The set of transaction IDs containing a single item `i` (`get_Transaction_ID(i)`,
Section 6.2 of `arXiv:1403.3948`). -/
public def TransactionDB.itemTidSet (db : TransactionDB Tid Item) (i : Item) : Finset Tid :=
  db.tids.filter (fun t ↦ i ∈ db.txn t)

/-- Filter expression for `TransactionDB.itemTidSet`. -/
public theorem TransactionDB.itemTidSet_eq_filter (db : TransactionDB Tid Item) (i : Item) :
    db.itemTidSet i = db.tids.filter (fun t ↦ i ∈ db.txn t) := by
  rfl

/-- Membership in `db.itemTidSet i`. -/
public theorem TransactionDB.mem_itemTidSet {db : TransactionDB Tid Item} {i : Item} {t : Tid} :
    t ∈ db.itemTidSet i ↔ t ∈ db.tids ∧ i ∈ db.txn t := by
  rw [TransactionDB.itemTidSet_eq_filter, Finset.mem_filter]

/-- `db.itemTidSet i` equals `db.tidSet {i}`. -/
public theorem TransactionDB.itemTidSet_eq_tidSet_singleton (db : TransactionDB Tid Item)
    (i : Item) :
    db.itemTidSet i = db.tidSet {i} := by
  ext t
  simp [TransactionDB.mem_itemTidSet, TransactionDB.mem_tidSet]

/-- Every transaction ID in `db.itemTidSet i` belongs to `db.tids`. -/
public theorem TransactionDB.itemTidSet_subset_tids (db : TransactionDB Tid Item) (i : Item) :
    db.itemTidSet i ⊆ db.tids :=
  Finset.filter_subset _ _

/-- For any item `i ∈ X`, every transaction containing `X` lies in `db.itemTidSet i`. -/
public theorem TransactionDB.tidSet_subset_itemTidSet {db : TransactionDB Tid Item}
    {X : Finset Item} {i : Item} (hi : i ∈ X) :
    db.tidSet X ⊆ db.itemTidSet i := by
  rw [TransactionDB.itemTidSet_eq_tidSet_singleton]
  exact db.tidSet_anti (Finset.singleton_subset_iff.mpr hi)

/-- For any nonempty itemset `X`, `db.tidSet X` is the intersection of `db.itemTidSet i`
over all `i ∈ X`. -/
public theorem TransactionDB.tidSet_eq_biInter_itemTidSet [DecidableEq Tid]
    (db : TransactionDB Tid Item) {X : Finset Item} (hX : X.Nonempty) :
    db.tidSet X = X.inf' hX db.itemTidSet := by
  ext t
  rw [TransactionDB.mem_tidSet, Finset.mem_inf']
  constructor
  · intro ⟨ht, hsub⟩ i hi
    exact TransactionDB.mem_itemTidSet.mpr ⟨ht, hsub hi⟩
  · intro h
    obtain ⟨i₀, hi₀⟩ := hX
    have ht : t ∈ db.tids := (TransactionDB.mem_itemTidSet.mp (h i₀ hi₀)).1
    refine ⟨ht, fun i hi ↦ ?_⟩
    exact (TransactionDB.mem_itemTidSet.mp (h i hi)).2

/-- The support count `σ(X)` of an itemset `X` in `db`
(Section 6.1, Definition 2 of `arXiv:1403.3948`). -/
public def TransactionDB.supportCount (db : TransactionDB Tid Item) (X : Finset Item) : ℕ :=
  (db.tidSet X).card

/-- `db.supportCount X` is the cardinality of `db.tidSet X`. -/
public theorem TransactionDB.supportCount_eq_card_tidSet (db : TransactionDB Tid Item)
    (X : Finset Item) :
    db.supportCount X = (db.tidSet X).card := by
  rfl

/-- The support count `σ({i})` of a single item `i` in `db`. -/
public def TransactionDB.itemSupport (db : TransactionDB Tid Item) (i : Item) : ℕ :=
  (db.itemTidSet i).card

/-- `db.itemSupport i` is the cardinality of `db.itemTidSet i`. -/
public theorem TransactionDB.itemSupport_eq_card_itemTidSet (db : TransactionDB Tid Item)
    (i : Item) :
    db.itemSupport i = (db.itemTidSet i).card := by
  rfl

/-- Single-item support equals the support count of the singleton itemset `{i}`. -/
public theorem TransactionDB.itemSupport_eq_supportCount_singleton (db : TransactionDB Tid Item)
    (i : Item) :
    db.itemSupport i = db.supportCount {i} := by
  rw [TransactionDB.itemSupport_eq_card_itemTidSet, TransactionDB.supportCount_eq_card_tidSet,
    TransactionDB.itemTidSet_eq_tidSet_singleton]

/-- The support count of the empty itemset is the total number of transactions `|T|`. -/
@[simp]
public theorem TransactionDB.supportCount_empty (db : TransactionDB Tid Item) :
    db.supportCount ∅ = db.tids.card := by
  rw [TransactionDB.supportCount_eq_card_tidSet, TransactionDB.tidSet_empty]

/-- Every itemset has support count at most the number of transactions `|T|`. -/
public theorem TransactionDB.supportCount_le_card_tids (db : TransactionDB Tid Item)
    (X : Finset Item) :
    db.supportCount X ≤ db.tids.card :=
  Finset.card_le_card (db.tidSet_subset_tids X)

/-- Every single item has support count at most `|T|`. -/
public theorem TransactionDB.itemSupport_le_card_tids (db : TransactionDB Tid Item) (i : Item) :
    db.itemSupport i ≤ db.tids.card :=
  Finset.card_le_card (db.itemTidSet_subset_tids i)

/-- Support count is anti-monotone under set inclusion: `X ⊆ Y → σ(Y) ≤ σ(X)`. -/
@[gcongr]
public theorem TransactionDB.supportCount_anti {db : TransactionDB Tid Item} {X Y : Finset Item}
    (hXY : X ⊆ Y) : db.supportCount Y ≤ db.supportCount X :=
  Finset.card_le_card (db.tidSet_anti hXY)

/-- The support count of `X` is bounded above by the support of any constituent item `i ∈ X`. -/
public theorem TransactionDB.supportCount_le_itemSupport {db : TransactionDB Tid Item}
    {X : Finset Item} {i : Item} (hi : i ∈ X) :
    db.supportCount X ≤ db.itemSupport i :=
  Finset.card_le_card (db.tidSet_subset_itemTidSet hi)

/-- An itemset `X ⊆ I` is frequent at threshold `minSup` if `minSup ≤ σ(X)`
(Sections 4 and 6.1–6.2 of `arXiv:1403.3948`). -/
public def TransactionDB.IsFrequent (db : TransactionDB Tid Item) (minSup : ℕ)
    (X : Finset Item) : Prop :=
  X ⊆ db.items ∧ minSup ≤ db.supportCount X

/-- Semantic characterization of `TransactionDB.IsFrequent`. -/
public theorem TransactionDB.isFrequent_iff {db : TransactionDB Tid Item} {minSup : ℕ}
    {X : Finset Item} :
    db.IsFrequent minSup X ↔ X ⊆ db.items ∧ minSup ≤ db.supportCount X :=
  Iff.rfl

/-- **Apriori Property (Downward Closure, positive form)** (Section 4 of `arXiv:1403.3948`):
every subset of a frequent itemset is frequent. -/
public theorem TransactionDB.isFrequent_of_subset {db : TransactionDB Tid Item} {minSup : ℕ}
    {X Y : Finset Item} (hY : db.IsFrequent minSup Y) (hXY : X ⊆ Y) :
    db.IsFrequent minSup X :=
  ⟨hXY.trans hY.1, hY.2.trans (db.supportCount_anti hXY)⟩

/-- **Apriori Property (Anti-monotonicity, contrapositive form)** (Section 4 of `arXiv:1403.3948`):
if an itemset `X` is not frequent, then every superset `Y ⊇ X` is also not frequent. -/
public theorem TransactionDB.not_isFrequent_of_superset {db : TransactionDB Tid Item} {minSup : ℕ}
    {X Y : Finset Item} (hX : ¬ db.IsFrequent minSup X) (hXY : X ⊆ Y) :
    ¬ db.IsFrequent minSup Y :=
  fun hY ↦ hX (db.isFrequent_of_subset hY hXY)

/-- If `σ(X) < minSup`, then `σ(Y) < minSup` for every superset `Y ⊇ X`. -/
public theorem TransactionDB.supportCount_lt_of_superset {db : TransactionDB Tid Item} {minSup : ℕ}
    {X Y : Finset Item} (hX : db.supportCount X < minSup) (hXY : X ⊆ Y) :
    db.supportCount Y < minSup :=
  lt_of_le_of_lt (db.supportCount_anti hXY) hX

/-- Increasing the minimum support threshold preserves infrequency (anti-monotonicity in
`minSup`). -/
public theorem TransactionDB.isFrequent_of_le_minSup {db : TransactionDB Tid Item}
    {θ₁ θ₂ : ℕ} {X : Finset Item} (hθ : θ₁ ≤ θ₂) (hX : db.IsFrequent θ₂ X) :
    db.IsFrequent θ₁ X :=
  ⟨hX.1, hθ.trans hX.2⟩

/-- The set of frequent single items `{i ∈ I | σ({i}) ≥ minSup}`. -/
public def TransactionDB.frequentItems (db : TransactionDB Tid Item) (minSup : ℕ) :
    Finset Item :=
  db.items.filter (fun i ↦ minSup ≤ db.itemSupport i)

/-- Filter expression for `TransactionDB.frequentItems`. -/
public theorem TransactionDB.frequentItems_eq_filter (db : TransactionDB Tid Item) (minSup : ℕ) :
    db.frequentItems minSup = db.items.filter (fun i ↦ minSup ≤ db.itemSupport i) := by
  rfl

/-- Membership in `db.frequentItems minSup`. -/
public theorem TransactionDB.mem_frequentItems {db : TransactionDB Tid Item} {minSup : ℕ}
    {i : Item} :
    i ∈ db.frequentItems minSup ↔ i ∈ db.items ∧ minSup ≤ db.itemSupport i := by
  rw [TransactionDB.frequentItems_eq_filter, Finset.mem_filter]

/-- `db.frequentItems minSup` is a subset of `db.items`. -/
public theorem TransactionDB.frequentItems_subset_items (db : TransactionDB Tid Item)
    (minSup : ℕ) :
    db.frequentItems minSup ⊆ db.items :=
  Finset.filter_subset _ _

/-- `db.frequentItems` is anti-monotone in `minSup`. -/
@[gcongr]
public theorem TransactionDB.frequentItems_anti_minSup {db : TransactionDB Tid Item} {θ₁ θ₂ : ℕ}
    (hθ : θ₁ ≤ θ₂) : db.frequentItems θ₂ ⊆ db.frequentItems θ₁ := by
  intro i hi
  rw [TransactionDB.mem_frequentItems] at hi ⊢
  exact ⟨hi.1, hθ.trans hi.2⟩

/-- The ground-truth family `L_k` of all frequent `k`-itemsets in `db`
(Section 6.1, Definition 3 of `arXiv:1403.3948`). -/
public def TransactionDB.frequentKItemsets (db : TransactionDB Tid Item) (minSup k : ℕ) :
    Finset (Finset Item) :=
  (db.items.powersetCard k).filter (fun X ↦ minSup ≤ db.supportCount X)

/-- Filter expression for `TransactionDB.frequentKItemsets`. -/
public theorem TransactionDB.frequentKItemsets_eq_filter (db : TransactionDB Tid Item)
    (minSup k : ℕ) :
    db.frequentKItemsets minSup k =
      (db.items.powersetCard k).filter (fun X ↦ minSup ≤ db.supportCount X) := by
  rfl

/-- Membership in `db.frequentKItemsets minSup k`. -/
public theorem TransactionDB.mem_frequentKItemsets {db : TransactionDB Tid Item} {minSup k : ℕ}
    {X : Finset Item} :
    X ∈ db.frequentKItemsets minSup k ↔ X ⊆ db.items ∧ X.card = k ∧ minSup ≤ db.supportCount X := by
  rw [TransactionDB.frequentKItemsets_eq_filter, Finset.mem_filter, Finset.mem_powersetCard,
    and_assoc]

/-- Characterization of `L_k` in terms of `IsKItemset` and `IsFrequent`. -/
public theorem TransactionDB.mem_frequentKItemsets_iff {db : TransactionDB Tid Item} {minSup k : ℕ}
    {X : Finset Item} :
    X ∈ db.frequentKItemsets minSup k ↔ db.IsKItemset k X ∧ db.IsFrequent minSup X := by
  rw [TransactionDB.mem_frequentKItemsets, TransactionDB.isKItemset_iff,
    TransactionDB.isFrequent_iff]
  tauto

/-- Frequent 1-itemsets `L₁` are exactly the singletons of `db.frequentItems minSup`. -/
public theorem TransactionDB.frequentKItemsets_one_eq_image_frequentItems
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    db.frequentKItemsets minSup 1 = (db.frequentItems minSup).image singleton := by
  ext X
  rw [TransactionDB.mem_frequentKItemsets, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hcard, hsup⟩
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, TransactionDB.mem_frequentItems.mpr ⟨Finset.singleton_subset_iff.mp hsub, ?_⟩, rfl⟩
    rwa [TransactionDB.itemSupport_eq_supportCount_singleton]
  · rintro ⟨i, hi, rfl⟩
    rw [TransactionDB.mem_frequentItems] at hi
    refine ⟨Finset.singleton_subset_iff.mpr hi.1, Finset.card_singleton i, ?_⟩
    rw [← TransactionDB.itemSupport_eq_supportCount_singleton]
    exact hi.2

/-- No `k`-itemsets exist when `k > |I|`. -/
public theorem TransactionDB.frequentKItemsets_empty_of_card_lt {db : TransactionDB Tid Item}
    {minSup k : ℕ} (hk : db.items.card < k) :
    db.frequentKItemsets minSup k = ∅ := by
  rw [TransactionDB.frequentKItemsets_eq_filter, Finset.powersetCard_eq_empty.mpr hk,
    Finset.filter_empty]

/-- `L_k` is anti-monotone in `minSup`. -/
@[gcongr]
public theorem TransactionDB.frequentKItemsets_anti_minSup {db : TransactionDB Tid Item}
    {θ₁ θ₂ k : ℕ} (hθ : θ₁ ≤ θ₂) :
    db.frequentKItemsets θ₂ k ⊆ db.frequentKItemsets θ₁ k := by
  intro X hX
  rw [TransactionDB.mem_frequentKItemsets] at hX ⊢
  exact ⟨hX.1, hX.2.1, hθ.trans hX.2.2⟩

/-- If `L_k` is empty, then `L_m` is empty for every `m ≥ k` (justifying early termination
of the Apriori main loop in Section 6.2, Step (2)). -/
public theorem TransactionDB.frequentKItemsets_empty_of_le {db : TransactionDB Tid Item}
    {minSup k m : ℕ} (hkm : k ≤ m) (hEmpty : db.frequentKItemsets minSup k = ∅) :
    db.frequentKItemsets minSup m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem] at hEmpty ⊢
  intro Y hY
  rw [TransactionDB.mem_frequentKItemsets] at hY
  obtain ⟨X, hXY, hXcard⟩ := Finset.exists_subset_card_eq (hY.2.1 ▸ hkm)
  exact hEmpty X (TransactionDB.mem_frequentKItemsets.mpr
    ⟨hXY.trans hY.1, hXcard, hY.2.2.trans (db.supportCount_anti hXY)⟩)

/-- The set of all nonempty frequent itemsets in `db` at threshold `minSup`. -/
public def TransactionDB.frequentItemsets (db : TransactionDB Tid Item) (minSup : ℕ) :
    Finset (Finset Item) :=
  (db.items.powerset.filter Finset.Nonempty).filter (fun X ↦ minSup ≤ db.supportCount X)

/-- Membership in `db.frequentItemsets minSup`. -/
public theorem TransactionDB.mem_frequentItemsets {db : TransactionDB Tid Item} {minSup : ℕ}
    {X : Finset Item} :
    X ∈ db.frequentItemsets minSup ↔
      X ⊆ db.items ∧ X.Nonempty ∧ minSup ≤ db.supportCount X := by
  simp only [TransactionDB.frequentItemsets, Finset.mem_filter, Finset.mem_powerset, and_assoc]

/-- `db.frequentItemsets` is anti-monotone in `minSup`. -/
@[gcongr]
public theorem TransactionDB.frequentItemsets_anti_minSup {db : TransactionDB Tid Item}
    {θ₁ θ₂ : ℕ} (hθ : θ₁ ≤ θ₂) :
    db.frequentItemsets θ₂ ⊆ db.frequentItemsets θ₁ := by
  intro X hX
  rw [TransactionDB.mem_frequentItemsets] at hX ⊢
  exact ⟨hX.1, hX.2.1, hθ.trans hX.2.2⟩

/-- The nonempty frequent itemsets are the union of `L_k` over `1 ≤ k ≤ |I|`. -/
public theorem TransactionDB.frequentItemsets_eq_biUnion_frequentKItemsets
    (db : TransactionDB Tid Item) (minSup : ℕ) :
    db.frequentItemsets minSup =
      (Finset.Icc 1 db.items.card).biUnion (db.frequentKItemsets minSup) := by
  ext X
  rw [TransactionDB.mem_frequentItemsets, Finset.mem_biUnion]
  constructor
  · rintro ⟨hsub, hne, hsup⟩
    refine ⟨X.card, Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr hne, Finset.card_le_card hsub⟩, ?_⟩
    exact TransactionDB.mem_frequentKItemsets.mpr ⟨hsub, rfl, hsup⟩
  · rintro ⟨k, hk, hX⟩
    rw [Finset.mem_Icc] at hk
    rw [TransactionDB.mem_frequentKItemsets] at hX
    exact ⟨hX.1, Finset.card_pos.mp (by omega), hX.2.2⟩

/-- The support count `σ(X ∪ Y)` of an association rule `X → Y`. -/
public def TransactionDB.ruleSupport (db : TransactionDB Tid Item)
    (r : AssociationRule Item) : ℕ :=
  db.supportCount (r.antecedent ∪ r.consequent)

/-- Equality unfolding `TransactionDB.ruleSupport`. -/
public theorem TransactionDB.ruleSupport_eq (db : TransactionDB Tid Item)
    (r : AssociationRule Item) :
    db.ruleSupport r = db.supportCount (r.antecedent ∪ r.consequent) := by
  rfl

/-- The confidence `σ(X ∪ Y) / σ(X)` of an association rule `X → Y`
(Section 2 of `arXiv:1403.3948`). -/
public def TransactionDB.confidence (db : TransactionDB Tid Item)
    (r : AssociationRule Item) : ℚ :=
  (db.ruleSupport r : ℚ) / (db.supportCount r.antecedent : ℚ)

/-- Formula for `TransactionDB.confidence`. -/
public theorem TransactionDB.confidence_eq (db : TransactionDB Tid Item)
    (r : AssociationRule Item) :
    db.confidence r = (db.supportCount (r.antecedent ∪ r.consequent) : ℚ) /
      (db.supportCount r.antecedent : ℚ) := by
  rfl

/-- Confidence is always nonnegative. -/
public theorem TransactionDB.confidence_nonneg (db : TransactionDB Tid Item)
    (r : AssociationRule Item) :
    0 ≤ db.confidence r := by
  rw [TransactionDB.confidence_eq]
  positivity

/-- When the antecedent occurs in at least one transaction (`0 < σ(X)`), confidence lies in
`[0, 1]`. -/
public theorem TransactionDB.confidence_le_one {db : TransactionDB Tid Item}
    {r : AssociationRule Item} (hpos : 0 < db.supportCount r.antecedent) :
    db.confidence r ≤ 1 := by
  rw [TransactionDB.confidence_eq]
  have hle : (db.supportCount (r.antecedent ∪ r.consequent) : ℚ) ≤
      (db.supportCount r.antecedent : ℚ) := by
    exact_mod_cast db.supportCount_anti Finset.subset_union_left
  have hposQ : (0 : ℚ) < (db.supportCount r.antecedent : ℚ) := by exact_mod_cast hpos
  exact (div_le_one hposQ).mpr hle

/-- An association rule `X → Y` is strong with respect to `(minSup, minConf)` if `X ∪ Y` is
frequent, `σ(X) > 0`, and `confidence(X → Y) ≥ minConf` (Section 2 and Section 6.3). -/
public def TransactionDB.IsStrongRule (db : TransactionDB Tid Item) (minSup : ℕ) (minConf : ℚ)
    (r : AssociationRule Item) : Prop :=
  db.IsFrequent minSup (r.antecedent ∪ r.consequent) ∧
    0 < db.supportCount r.antecedent ∧
    minConf ≤ db.confidence r

/-- Semantic characterization of `TransactionDB.IsStrongRule`. -/
public theorem TransactionDB.isStrongRule_iff {db : TransactionDB Tid Item} {minSup : ℕ}
    {minConf : ℚ} {r : AssociationRule Item} :
    db.IsStrongRule minSup minConf r ↔
      db.IsFrequent minSup (r.antecedent ∪ r.consequent) ∧
        0 < db.supportCount r.antecedent ∧
        minConf ≤ db.confidence r :=
  Iff.rfl

/-- All partition association rules `(X, S \ X)` generated from an itemset `S` by choosing a
nonempty proper subset `X ⊂ S` (Section 2 and Section 6.3 of `arXiv:1403.3948`). -/
public def partitionRules (S : Finset Item) : Finset (Finset Item × Finset Item) :=
  (S.powerset.filter (fun X ↦ X.Nonempty ∧ X ≠ S)).image (fun X ↦ (X, S \ X))

/-- Membership in `partitionRules S`. -/
public theorem mem_partitionRules {S X Y : Finset Item} :
    (X, Y) ∈ partitionRules S ↔ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = S := by
  simp only [partitionRules, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
    Prod.mk.injEq]
  constructor
  · rintro ⟨A, ⟨hAS, hAne, hAneS⟩, rfl, rfl⟩
    refine ⟨hAne, ?_, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAS⟩
    exact Finset.sdiff_nonempty.mpr (fun hSA ↦ hAneS (Finset.Subset.antisymm hAS hSA))
  · rintro ⟨hXne, hYne, hdisj, rfl⟩
    refine ⟨X, ⟨Finset.subset_union_left, hXne, ?_⟩, rfl, ?_⟩
    · intro hEq
      have hYX : Y ⊆ X := by
        rw [hEq]
        exact Finset.subset_union_right
      obtain ⟨y, hy⟩ := hYne
      exact Finset.disjoint_left.mp hdisj (hYX hy) hy
    · exact Finset.union_sdiff_cancel_left hdisj

/-- Every pair in `partitionRules S` induces a valid `AssociationRule`. -/
public def associationRuleOfPartition {S X Y : Finset Item}
    (h : (X, Y) ∈ partitionRules S) : AssociationRule Item :=
  let h' := mem_partitionRules.mp h
  ⟨X, Y, h'.1, h'.2.1, h'.2.2.1⟩

/-- For any nonempty itemset `S`, adding 2 (corresponding to `∅` and `S`) to the number of
partition association rules yields `2 ^ |S|`. -/
public theorem card_partitionRules_add_two {S : Finset Item} (hS : S.Nonempty) :
    (partitionRules S).card + 2 = 2 ^ S.card := by
  have hinj : Set.InjOn (fun X ↦ (X, S \ X))
      (S.powerset.filter (fun X ↦ X.Nonempty ∧ X ≠ S) : Set (Finset Item)) := by
    intro A _ B _ hEq
    exact (Prod.mk.inj hEq).1
  rw [partitionRules, Finset.card_image_of_injOn hinj]
  have hpair : ({∅, S} : Finset (Finset Item)) ⊆ S.powerset := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact Finset.empty_mem_powerset S
    · exact Finset.mem_powerset_self A
  have hfilt : S.powerset.filter (fun X ↦ X.Nonempty ∧ X ≠ S) = S.powerset \ {∅, S} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.nonempty_iff_ne_empty, not_or]
  have h2 : ({∅, S} : Finset (Finset Item)).card = 2 := Finset.card_pair hS.ne_empty.symm
  have hsum := Finset.card_sdiff_add_card_eq_card hpair
  rw [h2, Finset.card_powerset] at hsum
  rw [hfilt]
  exact hsum

/-- Exact count of partition association rules generated from an `n`-itemset (`1 ≤ n`):
there are `2 ^ n - 2` rules `X → S \ X` with `∅ ⊂ X ⊂ S`. -/
public theorem card_partitionRules {S : Finset Item} (hS : 1 ≤ S.card) :
    (partitionRules S).card = 2 ^ S.card - 2 := by
  have hpos : 0 < S.card := by omega
  have h := card_partitionRules_add_two (Finset.card_pos.mp hpos)
  omega

/-- Strong partition rules generated from a family `L` of frequent itemsets at confidence
threshold `minConf` (Phase 2 of Association Rule Mining, Sections 2 and 6.3). -/
public def TransactionDB.strongRulesFrom (db : TransactionDB Tid Item) (minConf : ℚ)
    (L : Finset (Finset Item)) : Finset (Finset Item × Finset Item) :=
  (L.biUnion partitionRules).filter (fun p ↦
    0 < db.supportCount p.1 ∧
      minConf ≤ (db.supportCount (p.1 ∪ p.2) : ℚ) / (db.supportCount p.1 : ℚ))

/-- Membership characterization for `TransactionDB.strongRulesFrom`. -/
public theorem TransactionDB.mem_strongRulesFrom {db : TransactionDB Tid Item} {minConf : ℚ}
    {L : Finset (Finset Item)} {X Y : Finset Item} :
    (X, Y) ∈ db.strongRulesFrom minConf L ↔
      (∃ S ∈ L, (X, Y) ∈ partitionRules S) ∧
        0 < db.supportCount X ∧
        minConf ≤ (db.supportCount (X ∪ Y) : ℚ) / (db.supportCount X : ℚ) := by
  simp only [TransactionDB.strongRulesFrom, Finset.mem_filter, Finset.mem_biUnion]

/-- A pair `(X, Y)` belongs to `db.strongRulesFrom minConf (db.frequentItemsets minSup)` iff
it defines a strong association rule in `db`. -/
public theorem TransactionDB.mem_strongRulesFrom_frequentItemsets_iff
    {db : TransactionDB Tid Item} {minSup : ℕ} {minConf : ℚ} {X Y : Finset Item} :
    (X, Y) ∈ db.strongRulesFrom minConf (db.frequentItemsets minSup) ↔
      ∃ h : X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y,
        db.IsStrongRule minSup minConf ⟨X, Y, h.1, h.2.1, h.2.2⟩ := by
  rw [TransactionDB.mem_strongRulesFrom]
  constructor
  · rintro ⟨⟨S, hS, hpart⟩, hpos, hconf⟩
    obtain ⟨hXne, hYne, hdisj, hXY⟩ := mem_partitionRules.mp hpart
    rw [TransactionDB.mem_frequentItemsets] at hS
    refine ⟨⟨hXne, hYne, hdisj⟩, ?_⟩
    rw [TransactionDB.isStrongRule_iff, TransactionDB.isFrequent_iff, TransactionDB.confidence_eq]
    rw [hXY]
    exact ⟨⟨hS.1, hS.2.2⟩, hpos, by simpa [hXY] using hconf⟩
  · rintro ⟨⟨hXne, hYne, hdisj⟩, hstrong⟩
    rw [TransactionDB.isStrongRule_iff, TransactionDB.isFrequent_iff,
      TransactionDB.confidence_eq] at hstrong
    refine ⟨⟨X ∪ Y, ?_, ?_⟩, hstrong.2.1, hstrong.2.2⟩
    · exact TransactionDB.mem_frequentItemsets.mpr
        ⟨hstrong.1.1, hXne.mono Finset.subset_union_left, hstrong.1.2⟩
    · exact mem_partitionRules.mpr ⟨hXne, hYne, hdisj, rfl⟩

end DecidableItem

end TransactionDB

end Papers.arxiv_1403_3948
