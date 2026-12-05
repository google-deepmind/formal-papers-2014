module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Kok, "The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking
Functions", arXiv:1409.4163 (v1), https://arxiv.org/abs/1409.4163. Original paper copyright (c)
2014 Johan Kok, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.Basic

/-!
# Relaxed Parking Functions and Streaming Simulation

This module formalizes Section 1 of Johan Kok's preprint *The Derivative Degree Sequences of Finite
Simple Connected Graphs are Parking Functions* (`arXiv:1409.4163v1`,
`main.tex`), developing zero-allowed (relaxed) parking functions on
arbitrary finite domains `V`, their relation to classical `Combinatorics.IsParkingFunction`, sorting
and permutation characterizations, a faithful greedy parking stream simulator, and reusable
combinatorial closure lemmas (zero-prepending, disjoint unions, and leaf insertion).

## Main declarations

* `Combinatorics.IsZeroParkingFunction`, `Combinatorics.isZeroParkingFunction_def`,
  `Combinatorics.isZeroParkingFunction_iff`, `Combinatorics.instDecidableIsZeroParkingFunction`,
  `Combinatorics.isZeroParkingFunction_comp_equiv`, `Combinatorics.isZeroParkingFunction_of_le`,
  `Combinatorics.le_card_of_isZeroParkingFunction`, `Combinatorics.isZeroParkingFunction_const_one`,
  `Combinatorics.isZeroParkingFunction_iff_isParkingFunction`:
  zero-allowed parking functions, API lemmas, upper bound by domain cardinality, constant-`1`
  parking function, and bridge to `Combinatorics.IsParkingFunction`.
* `Combinatorics.isZeroParkingFunction_iff_sort_le`,
  `Combinatorics.isZeroParkingFunction_iff_exists_perm_le`:
  sorting and permutation characterizations.
* `Combinatorics.parkStep`, `Combinatorics.parkStep_def`, `Combinatorics.parkStream`,
  `Combinatorics.parkStream_def`, `Combinatorics.parkStream_nil`,
  `Combinatorics.parkStream_append_singleton`, `Combinatorics.parkStream_rem_subset`,
  `Combinatorics.parkStream_union_eq`, `Combinatorics.parkStream_disjoint`,
  `Combinatorics.parkStream_card_eq`, `Combinatorics.parkStream_card_parked_add_cliffed`,
  `Combinatorics.parkStream_lt_of_mem_cliffed`:
  faithful greedy parking stream simulation and structural invariants.
* `Combinatorics.isZeroParkingFunction_iff_forall_parkStream`,
  `Combinatorics.isZeroParkingFunction_iff_exists_parkStream`:
  equivalence between zero-allowed parking functions and cliff-free streaming across all or some
  arrival permutations.
* `Combinatorics.isZeroParkingFunction_option_add_one`,
  `Combinatorics.isZeroParkingFunction_option_zero`,
  `Combinatorics.zero_prepend_converse_counterexample`,
  `Combinatorics.isZeroParkingFunction_sigma`, `Combinatorics.isZeroParkingFunction_sum`,
  `Combinatorics.isZeroParkingFunction_insert_leaf`,
  `Combinatorics.isZeroParkingFunction_witness_fin3`,
  `Combinatorics.not_isZeroParkingFunction_witness_fin3`:
  zero-prepending, counterexample to the converse remark, sigma/sum closure, leaf insertion, and
  concrete witnesses on `Fin 3`.

## Source correspondence

* `main.tex` (`arXiv:1409.4163v1`), Section 1:
  * Relaxed parking preference model allowing `0` and greedy streaming rule:
    `Combinatorics.IsZeroParkingFunction`, `Combinatorics.parkStep`, `Combinatorics.parkStream`.
  * Corollary 1.1 (increasing rearrangement characterization and permutation invariance):
    `Combinatorics.isZeroParkingFunction_iff_sort_le`,
    `Combinatorics.isZeroParkingFunction_iff_exists_perm_le`,
    `Combinatorics.isZeroParkingFunction_iff_forall_parkStream`,
    `Combinatorics.isZeroParkingFunction_iff_exists_parkStream`.
  * Zero-prepending remark: `Combinatorics.isZeroParkingFunction_option_zero`.

## Formalization notes

* After Theorem 2.1 (`main.tex`), the prose restates the Section 1
  zero-prepending remark as an "if and only if" equivalence (`(0, a₁, ..., aₙ)` is a parking
  function on `n + 1` spaces iff `(a₁, ..., aₙ)` is a parking function on `n` spaces). Only the
  forward implication holds in general; the converse fails for `(2, 2)` and `(0, 2, 2)`,
  formalized in `Combinatorics.zero_prepend_converse_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_1409_4163

namespace Combinatorics

/-! ### Zero-allowed parking functions and basic API -/

/-- A preference assignment `a : V → ℕ` on a finite type `V` is a *zero-allowed parking function*
(relaxed parking function) if for every prefix threshold `j : Fin (Fintype.card V)`, at least
`j.1 + 1` elements `v : V` satisfy `a v ≤ j.1 + 1`. -/
def IsZeroParkingFunction {V : Type*} [Fintype V] (a : V → ℕ) : Prop :=
  ∀ j : Fin (Fintype.card V),
    j.1 + 1 ≤ (Finset.univ.filter fun v : V ↦ a v ≤ j.1 + 1).card

/-- Definitional unfolding of `Combinatorics.IsZeroParkingFunction`. -/
theorem isZeroParkingFunction_def {V : Type*} [Fintype V] (a : V → ℕ) :
    IsZeroParkingFunction a =
      ∀ j : Fin (Fintype.card V),
        j.1 + 1 ≤ (Finset.univ.filter fun v : V ↦ a v ≤ j.1 + 1).card :=
  rfl

/-- Characterization of `Combinatorics.IsZeroParkingFunction` by prefix counts. -/
theorem isZeroParkingFunction_iff {V : Type*} [Fintype V] {a : V → ℕ} :
    IsZeroParkingFunction a ↔
      ∀ j : Fin (Fintype.card V),
        j.1 + 1 ≤ (Finset.univ.filter fun v : V ↦ a v ≤ j.1 + 1).card :=
  Iff.rfl

/-- Decidability instance for `Combinatorics.IsZeroParkingFunction`. -/
scoped instance instDecidableIsZeroParkingFunction {V : Type*} [Fintype V] (a : V → ℕ) :
    Decidable (IsZeroParkingFunction a) :=
  decidable_of_iff
    (∀ j : Fin (Fintype.card V),
      j.1 + 1 ≤ (Finset.univ.filter fun v : V ↦ a v ≤ j.1 + 1).card)
    isZeroParkingFunction_iff.symm

/-- Zero-allowed parking functions are invariant under reindexing by an equivalence. -/
@[simp, grind =]
theorem isZeroParkingFunction_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (a : V → ℕ) (e : W ≃ V) :
    IsZeroParkingFunction (a ∘ e) ↔ IsZeroParkingFunction a := by
  have hcard : ∀ k : ℕ,
      (Finset.univ.filter fun w : W ↦ a (e w) ≤ k).card =
        (Finset.univ.filter fun v : V ↦ a v ≤ k).card := fun k ↦ by
    refine Finset.card_bij (fun w _ ↦ e w)
      (fun w hw ↦ by simpa using hw)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun v hv ↦ ⟨e.symm v, by simpa using hv, by simp⟩)
  have hcardVW : Fintype.card W = Fintype.card V := Fintype.card_congr e
  simp only [isZeroParkingFunction_iff, Function.comp_apply, hcard]
  constructor
  · intro h j
    simpa using h (j.cast hcardVW.symm)
  · intro h j
    simpa using h (j.cast hcardVW)

/-- Decreasing entries pointwise preserves the zero-allowed parking function property. -/
theorem isZeroParkingFunction_of_le {V : Type*} [Fintype V] {a b : V → ℕ}
    (ha : IsZeroParkingFunction a) (hba : ∀ v, b v ≤ a v) : IsZeroParkingFunction b := by
  intro j
  refine (ha j).trans (Finset.card_le_card fun v hv ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact (hba v).trans hv

/-- Every entry of a zero-allowed parking function is bounded above by the domain cardinality. -/
theorem le_card_of_isZeroParkingFunction {V : Type*} [Fintype V] {a : V → ℕ}
    (ha : IsZeroParkingFunction a) (v : V) : a v ≤ Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hj := ha ⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hsub : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  rw [hsub] at hj
  have heq : Finset.univ.filter (fun u : V ↦ a u ≤ Fintype.card V) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_filter_le _ _)
      (by simpa [Finset.card_univ] using hj))
  have hv : v ∈ Finset.univ.filter (fun u : V ↦ a u ≤ Fintype.card V) := by
    rw [heq]
    exact Finset.mem_univ v
  exact (Finset.mem_filter.mp hv).2

/-- The constant-`1` assignment is a zero-allowed parking function on any finite type. -/
theorem isZeroParkingFunction_const_one {V : Type*} [Fintype V] :
    IsZeroParkingFunction (fun _ : V ↦ 1) := by
  intro j
  have heq : (Finset.univ.filter fun _ : V ↦ 1 ≤ j.1 + 1) = Finset.univ := by
    ext v
    simp
  rw [heq, Finset.card_univ]
  exact j.isLt

/-- Bridge between `Combinatorics.IsZeroParkingFunction` on an `n`-element type `V` with entries
bounded by `n` and `Combinatorics.IsParkingFunction` on `Fin n`, shifting entries down by `1`
(clamping `0` to `0`). -/
theorem isZeroParkingFunction_iff_isParkingFunction {V : Type*} [Fintype V] {n : ℕ}
    (a : V → ℕ) (e : Fin n ≃ V) (ha : ∀ v, a v ≤ n) :
    IsZeroParkingFunction a ↔
      _root_.Combinatorics.IsParkingFunction fun i : Fin n ↦
        ⟨a (e i) - 1, by have hi := i.isLt; have hle := ha (e i); omega⟩ := by
  rw [← isZeroParkingFunction_comp_equiv a e, isZeroParkingFunction_iff,
    _root_.Combinatorics.isParkingFunction_iff]
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hflt : ∀ j : Fin n,
      (Finset.univ.filter fun i : Fin n ↦ a (e i) ≤ j.1 + 1).card =
        (Finset.univ.filter fun i : Fin n ↦
          (⟨a (e i) - 1, by have hi := i.isLt; have hle := ha (e i); omega⟩ : Fin n) ≤ j).card :=
    fun j ↦ by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      exact Nat.sub_le_iff_le_add.symm
  constructor
  · intro h j
    rw [← hflt j]
    simpa using h (j.cast hcard.symm)
  · intro h j
    have h1 := h (j.cast hcard)
    rw [← hflt (j.cast hcard)] at h1
    simpa using h1

/-! ### Sorting and permutation characterizations -/

private lemma card_filter_le_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ≤ j).card = j.1 + 1 := by
  rw [← Finset.card_range (j.1 + 1)]
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) j.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩)

private lemma card_filter_lt_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.1 := by
  rw [← Finset.card_range j.1]
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans j.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)

/-- A sequence `a : Fin n → ℕ` is a zero-allowed parking function if and only if its nondecreasing
rearrangement `a ∘ Tuple.sort a` satisfies `a (Tuple.sort a i) ≤ i.1 + 1` for every `i : Fin n`. -/
theorem isZeroParkingFunction_iff_sort_le {n : ℕ} (a : Fin n → ℕ) :
    IsZeroParkingFunction a ↔ ∀ i : Fin n, a (Tuple.sort a i) ≤ i.1 + 1 := by
  constructor
  · intro ha i
    have hsort : IsZeroParkingFunction (a ∘ Tuple.sort a) :=
      (isZeroParkingFunction_comp_equiv a (Tuple.sort a)).mpr ha
    have hmono : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
    by_contra hnot
    have hlt : i.1 + 1 < a (Tuple.sort a i) := lt_of_not_ge hnot
    have hsub : (Finset.univ.filter fun k : Fin n ↦ (a ∘ Tuple.sort a) k ≤ i.1 + 1) ⊆
        Finset.univ.filter fun k : Fin n ↦ k < i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hkge
      have hle : i ≤ k := le_of_not_gt hkge
      have hcomp : a (Tuple.sort a i) ≤ (a ∘ Tuple.sort a) k := hmono hle
      omega
    have hcard := (hsort (i.cast (Fintype.card_fin n).symm)).trans (Finset.card_le_card hsub)
    rw [card_filter_lt_fin] at hcard
    simp only [Fin.val_cast] at hcard
    omega
  · intro h
    rw [← isZeroParkingFunction_comp_equiv a (Tuple.sort a)]
    intro j
    let j' : Fin n := j.cast (Fintype.card_fin n)
    calc j.1 + 1 = (Finset.univ.filter fun i : Fin n ↦ i ≤ j').card := by
          rw [card_filter_le_fin]
          rfl
      _ ≤ (Finset.univ.filter fun i : Fin n ↦ (a ∘ Tuple.sort a) i ≤ j.1 + 1).card := by
          refine Finset.card_le_card fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
          exact (h i).trans (Nat.succ_le_succ hi)

/-- A preference assignment `a : V → ℕ` on a finite type `V` is a zero-allowed parking function
if and only if some enumeration `e : Fin (Fintype.card V) ≃ V` satisfies `a (e i) ≤ i.1 + 1` for
every `i`. -/
theorem isZeroParkingFunction_iff_exists_perm_le {V : Type*} [Fintype V] (a : V → ℕ) :
    IsZeroParkingFunction a ↔
      ∃ e : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V), a (e i) ≤ i.1 + 1 := by
  classical
  constructor
  · intro ha
    refine Trunc.induction_on (Fintype.truncEquivFin V) fun e₀ ↦ ?_
    have ha' : IsZeroParkingFunction (a ∘ e₀.symm) :=
      (isZeroParkingFunction_comp_equiv a e₀.symm).mpr ha
    have hsort := (isZeroParkingFunction_iff_sort_le (a ∘ e₀.symm)).mp ha'
    refine ⟨(Tuple.sort (a ∘ e₀.symm)).trans e₀.symm, fun i ↦ ?_⟩
    simpa using hsort i
  · rintro ⟨e, he⟩
    rw [← isZeroParkingFunction_comp_equiv a e]
    intro j
    let j' : Fin (Fintype.card V) := j.cast (Fintype.card_fin (Fintype.card V))
    calc j.1 + 1 = (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i ≤ j').card := by
          rw [card_filter_le_fin]
          rfl
      _ ≤ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (a ∘ e) i ≤ j.1 + 1).card := by
          refine Finset.card_le_card fun i hi ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
          exact (he i).trans (Nat.succ_le_succ hi)

/-! ### Faithful greedy parking stream -/

/-- One greedy parking step for a vertex `v` with preference `pref v` and state
`(remaining, parked, cliffed)`: if some slot `s ∈ remaining` satisfies `pref v ≤ s.1 + 1`, the
smallest such slot is removed from `remaining` and `v` is inserted into `parked`; otherwise `v` is
inserted into `cliffed`. -/
def parkStep {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (state : Finset (Fin n) × Finset V × Finset V) (v : V) :
    Finset (Fin n) × Finset V × Finset V :=
  let avail := state.1.filter fun s ↦ pref v ≤ s.1 + 1
  if h : avail.Nonempty then
    let s := avail.min' h
    (state.1.erase s, insert v state.2.1, state.2.2)
  else
    (state.1, state.2.1, insert v state.2.2)

/-- Definitional unfolding of `Combinatorics.parkStep`. -/
theorem parkStep_def {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (state : Finset (Fin n) × Finset V × Finset V) (v : V) :
    parkStep pref state v =
      let avail := state.1.filter fun s ↦ pref v ≤ s.1 + 1
      if h : avail.Nonempty then
        (state.1.erase (avail.min' h), insert v state.2.1, state.2.2)
      else
        (state.1, state.2.1, insert v state.2.2) :=
  rfl

/-- Simulates greedy streaming of the vertex list `L` across the initial set `S` of vacant
parking slots, returning `(remaining, parked, cliffed)`. -/
def parkStream {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) (L : List V) :
    Finset (Fin n) × Finset V × Finset V :=
  L.foldl (parkStep pref) (S, ∅, ∅)

/-- Definitional unfolding of `Combinatorics.parkStream`. -/
theorem parkStream_def {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) (L : List V) :
    parkStream pref S L = L.foldl (parkStep pref) (S, ∅, ∅) :=
  rfl

/-- Streaming an empty list leaves the initial vacant slot set unchanged with empty parked and
cliffed sets. -/
@[simp]
theorem parkStream_nil {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) :
    parkStream pref S [] = (S, ∅, ∅) :=
  rfl

/-- Appending a single vertex `v` to a stream applies one `parkStep` to the accumulated state. -/
theorem parkStream_append_singleton {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) (L : List V) (v : V) :
    parkStream pref S (L ++ [v]) = parkStep pref (parkStream pref S L) v := by
  simp [parkStream_def, List.foldl_append]

private lemma parkStep_of_nonempty {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (state : Finset (Fin n) × Finset V × Finset V) (v : V)
    (h : (state.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty) :
    parkStep pref state v =
      (state.1.erase ((state.1.filter fun s ↦ pref v ≤ s.1 + 1).min' h),
        insert v state.2.1, state.2.2) := by
  rw [parkStep_def]
  dsimp only
  split_ifs
  rfl

private lemma parkStep_of_not_nonempty {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (state : Finset (Fin n) × Finset V × Finset V) (v : V)
    (h : ¬ (state.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty) :
    parkStep pref state v = (state.1, state.2.1, insert v state.2.2) := by
  rw [parkStep_def]
  dsimp only
  split_ifs
  rfl

private lemma parkStep_rem_subset {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (state : Finset (Fin n) × Finset V × Finset V) (v : V) :
    (parkStep pref state v).1 ⊆ state.1 := by
  by_cases h : (state.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty
  · rw [parkStep_of_nonempty pref state v h]
    exact Finset.erase_subset _ _
  · rw [parkStep_of_not_nonempty pref state v h]

private lemma foldl_parkStep_rem_subset {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (L : List V) (state : Finset (Fin n) × Finset V × Finset V) :
    (L.foldl (parkStep pref) state).1 ⊆ state.1 := by
  induction L generalizing state with
  | nil => exact Finset.Subset.rfl
  | cons v L ih => exact (ih _).trans (parkStep_rem_subset pref state v)

/-- The remaining vacant slots after `parkStream` form a subset of the initial slot set `S`. -/
theorem parkStream_rem_subset {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) (L : List V) :
    (parkStream pref S L).1 ⊆ S :=
  foldl_parkStep_rem_subset pref L (S, ∅, ∅)

private lemma foldl_parkStep_union_eq {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (L : List V) (state : Finset (Fin n) × Finset V × Finset V) :
    (L.foldl (parkStep pref) state).2.1 ∪ (L.foldl (parkStep pref) state).2.2 =
      state.2.1 ∪ state.2.2 ∪ L.toFinset := by
  induction L generalizing state with
  | nil => simp
  | cons v L ih =>
    rw [List.foldl_cons, ih]
    have hstep : (parkStep pref state v).2.1 ∪ (parkStep pref state v).2.2 =
        insert v (state.2.1 ∪ state.2.2) := by
      by_cases h : (state.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty
      · rw [parkStep_of_nonempty pref state v h]
        exact Finset.insert_union _ _ _
      · rw [parkStep_of_not_nonempty pref state v h]
        exact Finset.union_insert _ _ _
    rw [hstep, List.toFinset_cons]
    ext x
    simp

/-- The parked and cliffed vertices returned by `parkStream` together cover `L.toFinset`. -/
theorem parkStream_union_eq {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) (L : List V) :
    (parkStream pref S L).2.1 ∪ (parkStream pref S L).2.2 = L.toFinset := by
  simpa [parkStream_def] using foldl_parkStep_union_eq pref L (S, ∅, ∅)

private lemma parkStep_notMem_parked {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (state : Finset (Fin n) × Finset V × Finset V) {u v : V}
    (huv : u ≠ v) (hu : u ∉ state.2.1) :
    u ∉ (parkStep pref state v).2.1 := by
  by_cases h : (state.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty
  · rw [parkStep_of_nonempty pref state v h]
    simp [huv, hu]
  · rw [parkStep_of_not_nonempty pref state v h]
    exact hu

private lemma parkStep_notMem_cliffed {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (state : Finset (Fin n) × Finset V × Finset V) {u v : V}
    (huv : u ≠ v) (hu : u ∉ state.2.2) :
    u ∉ (parkStep pref state v).2.2 := by
  by_cases h : (state.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty
  · rw [parkStep_of_nonempty pref state v h]
    exact hu
  · rw [parkStep_of_not_nonempty pref state v h]
    simp [huv, hu]

private lemma foldl_parkStep_disjoint {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (L : List V) (state : Finset (Fin n) × Finset V × Finset V)
    (hL : L.Nodup) (hdisj : Disjoint state.2.1 state.2.2)
    (hfresh : ∀ u ∈ L, u ∉ state.2.1 ∧ u ∉ state.2.2) :
    Disjoint (L.foldl (parkStep pref) state).2.1 (L.foldl (parkStep pref) state).2.2 := by
  induction L generalizing state with
  | nil => exact hdisj
  | cons v L ih =>
    rw [List.nodup_cons] at hL
    have hv : v ∉ state.2.1 ∧ v ∉ state.2.2 := hfresh v List.mem_cons_self
    have hdisj' : Disjoint (parkStep pref state v).2.1 (parkStep pref state v).2.2 := by
      by_cases h : (state.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty
      · rw [parkStep_of_nonempty pref state v h]
        exact Finset.disjoint_insert_left.mpr ⟨hv.2, hdisj⟩
      · rw [parkStep_of_not_nonempty pref state v h]
        exact Finset.disjoint_insert_right.mpr ⟨hv.1, hdisj⟩
    have hfresh' : ∀ u ∈ L,
        u ∉ (parkStep pref state v).2.1 ∧ u ∉ (parkStep pref state v).2.2 := by
      intro u hu
      have huv : u ≠ v := fun h ↦ hL.1 (h ▸ hu)
      have hu0 := hfresh u (List.mem_cons_of_mem v hu)
      exact ⟨parkStep_notMem_parked pref state huv hu0.1,
        parkStep_notMem_cliffed pref state huv hu0.2⟩
    exact ih (parkStep pref state v) hL.2 hdisj' hfresh'

/-- For a duplicate-free input list `L`, the parked and cliffed vertex sets are disjoint. -/
theorem parkStream_disjoint {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) {L : List V} (hL : L.Nodup) :
    Disjoint (parkStream pref S L).2.1 (parkStream pref S L).2.2 :=
  foldl_parkStep_disjoint pref L (S, ∅, ∅) hL (Finset.disjoint_empty_left _) (by simp)

private lemma foldl_parkStep_card_eq {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (L : List V) (state : Finset (Fin n) × Finset V × Finset V)
    (hL : L.Nodup) (hfresh : ∀ u ∈ L, u ∉ state.2.1) :
    (L.foldl (parkStep pref) state).1.card + (L.foldl (parkStep pref) state).2.1.card =
      state.1.card + state.2.1.card := by
  induction L generalizing state with
  | nil => rfl
  | cons v L ih =>
    rw [List.nodup_cons] at hL
    have hv : v ∉ state.2.1 := hfresh v List.mem_cons_self
    have hfresh' : ∀ u ∈ L, u ∉ (parkStep pref state v).2.1 := fun u hu ↦
      parkStep_notMem_parked pref state (fun h ↦ hL.1 (h ▸ hu))
        (hfresh u (List.mem_cons_of_mem v hu))
    have hstep : (parkStep pref state v).1.card + (parkStep pref state v).2.1.card =
        state.1.card + state.2.1.card := by
      by_cases h : (state.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty
      · rw [parkStep_of_nonempty pref state v h]
        dsimp only
        have hmem : (state.1.filter fun s ↦ pref v ≤ s.1 + 1).min' h ∈ state.1 :=
          (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
        have h1 := Finset.card_erase_add_one hmem
        have h2 := Finset.card_insert_of_notMem hv
        omega
      · rw [parkStep_of_not_nonempty pref state v h]
    rw [List.foldl_cons, ih (parkStep pref state v) hL.2 hfresh', hstep]

/-- For a duplicate-free list `L`, the number of remaining slots plus the number of parked vertices
equals the initial slot count `S.card`. -/
theorem parkStream_card_eq {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) {L : List V} (hL : L.Nodup) :
    (parkStream pref S L).1.card + (parkStream pref S L).2.1.card = S.card := by
  simpa [parkStream_def] using foldl_parkStep_card_eq pref L (S, ∅, ∅) hL (by simp)

/-- For a duplicate-free list `L`, the numbers of parked and cliffed vertices sum to `L.length`. -/
theorem parkStream_card_parked_add_cliffed {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) {L : List V} (hL : L.Nodup) :
    (parkStream pref S L).2.1.card + (parkStream pref S L).2.2.card = L.length := by
  rw [← Finset.card_union_of_disjoint (parkStream_disjoint pref S hL), parkStream_union_eq,
    List.toFinset_card_of_nodup hL]

private lemma foldl_parkStep_lt_of_mem_cliffed {V : Type*} [DecidableEq V] {n : ℕ}
    (pref : V → ℕ) (L : List V) (state : Finset (Fin n) × Finset V × Finset V)
    (hinv : ∀ v ∈ state.2.2, ∀ s ∈ state.1, s.1 + 1 < pref v) :
    ∀ v ∈ (L.foldl (parkStep pref) state).2.2,
      ∀ s ∈ (L.foldl (parkStep pref) state).1, s.1 + 1 < pref v := by
  induction L generalizing state with
  | nil => exact hinv
  | cons u L ih =>
    apply ih
    intro v hv s hs
    by_cases h : (state.1.filter fun t ↦ pref u ≤ t.1 + 1).Nonempty
    · rw [parkStep_of_nonempty pref state u h] at hv hs
      exact hinv v hv s (Finset.erase_subset _ _ hs)
    · rw [parkStep_of_not_nonempty pref state u h] at hv hs
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · by_contra hnot
        exact h ⟨s, Finset.mem_filter.mpr ⟨hs, le_of_not_gt hnot⟩⟩
      · exact hinv v hv s hs

/-- Any vertex `v` that cliffed during `parkStream` satisfies `s.1 + 1 < pref v` for every slot `s`
remaining vacant at the end of the stream. -/
theorem parkStream_lt_of_mem_cliffed {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (S : Finset (Fin n)) (L : List V) {v : V} {s : Fin n}
    (hv : v ∈ (parkStream pref S L).2.2) (hs : s ∈ (parkStream pref S L).1) :
    s.1 + 1 < pref v :=
  foldl_parkStep_lt_of_mem_cliffed pref L (S, ∅, ∅) (by simp) v hv s hs

private lemma foldl_parkStep_prefix_card_le {V : Type*} [DecidableEq V] {n : ℕ}
    (pref : V → ℕ) (k : ℕ) (L : List V) (state : Finset (Fin n) × Finset V × Finset V)
    (hL : L.Nodup) (hfresh : ∀ u ∈ L, u ∉ state.2.1) :
    (state.1.filter fun s ↦ s.1 ≤ k).card + (state.2.1.filter fun u ↦ pref u ≤ k + 1).card ≤
      ((L.foldl (parkStep pref) state).1.filter fun s ↦ s.1 ≤ k).card +
        ((L.foldl (parkStep pref) state).2.1.filter fun u ↦ pref u ≤ k + 1).card := by
  induction L generalizing state with
  | nil => exact le_rfl
  | cons u L ih =>
    rw [List.nodup_cons] at hL
    have hu : u ∉ state.2.1 := hfresh u List.mem_cons_self
    have hfresh' : ∀ w ∈ L, w ∉ (parkStep pref state u).2.1 := fun w hw ↦
      parkStep_notMem_parked pref state (fun h ↦ hL.1 (h ▸ hw))
        (hfresh w (List.mem_cons_of_mem u hw))
    have hstep :
        (state.1.filter fun s ↦ s.1 ≤ k).card +
          (state.2.1.filter fun w ↦ pref w ≤ k + 1).card ≤
          ((parkStep pref state u).1.filter fun s ↦ s.1 ≤ k).card +
            ((parkStep pref state u).2.1.filter fun w ↦ pref w ≤ k + 1).card := by
      by_cases h : (state.1.filter fun s ↦ pref u ≤ s.1 + 1).Nonempty
      · rw [parkStep_of_nonempty pref state u h]
        dsimp only
        set avail := state.1.filter fun s ↦ pref u ≤ s.1 + 1
        set s := avail.min' h
        have hs_avail : s ∈ avail := Finset.min'_mem avail h
        have hs_mem : s ∈ state.1 := (Finset.mem_filter.mp hs_avail).1
        have hs_pref : pref u ≤ s.1 + 1 := (Finset.mem_filter.mp hs_avail).2
        by_cases hsk : s.1 ≤ k
        · have hu_pref : pref u ≤ k + 1 := by omega
          have hs_flt : s ∈ state.1.filter fun t ↦ t.1 ≤ k := Finset.mem_filter.mpr ⟨hs_mem, hsk⟩
          have h1 : ((state.1.erase s).filter fun t ↦ t.1 ≤ k).card + 1 =
              (state.1.filter fun t ↦ t.1 ≤ k).card := by
            rw [Finset.filter_erase]
            exact Finset.card_erase_add_one hs_flt
          have h2 : ((insert u state.2.1).filter fun w ↦ pref w ≤ k + 1).card =
              (state.2.1.filter fun w ↦ pref w ≤ k + 1).card + 1 := by
            simp only [Finset.filter_insert, hu_pref, ↓reduceIte]
            rw [Finset.card_insert_of_notMem]
            intro hmem
            exact hu (Finset.mem_filter.mp hmem).1
          omega
        · have heq : (state.1.erase s).filter (fun t ↦ t.1 ≤ k) =
              state.1.filter (fun t ↦ t.1 ≤ k) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, ht⟩, htk⟩
              exact ⟨ht, htk⟩
            · rintro ⟨ht, htk⟩
              exact ⟨⟨fun hts ↦ hsk (hts ▸ htk), ht⟩, htk⟩
          have hsub : state.2.1.filter (fun w ↦ pref w ≤ k + 1) ⊆
              (insert u state.2.1).filter (fun w ↦ pref w ≤ k + 1) :=
            Finset.filter_subset_filter _ (Finset.subset_insert _ _)
          have hcard := Finset.card_le_card hsub
          rw [heq]
          omega
      · rw [parkStep_of_not_nonempty pref state u h]
    exact hstep.trans (ih (parkStep pref state u) hL.2 hfresh')

private lemma foldl_parkStep_suffix_card_le {V : Type*} [DecidableEq V] {n : ℕ}
    (pref : V → ℕ) (s₀ : Fin n) (L : List V) (state : Finset (Fin n) × Finset V × Finset V)
    (hL : L.Nodup) (hfresh : ∀ u ∈ L, u ∉ state.2.1)
    (hs₀ : s₀ ∈ (L.foldl (parkStep pref) state).1) :
    (state.1.filter fun s ↦ s₀ < s).card + (state.2.1.filter fun u ↦ s₀.1 + 1 < pref u).card ≤
      ((L.foldl (parkStep pref) state).1.filter fun s ↦ s₀ < s).card +
        ((L.foldl (parkStep pref) state).2.1.filter fun u ↦ s₀.1 + 1 < pref u).card := by
  induction L generalizing state with
  | nil => exact le_rfl
  | cons u L ih =>
    rw [List.nodup_cons] at hL
    have hu : u ∉ state.2.1 := hfresh u List.mem_cons_self
    have hfresh' : ∀ w ∈ L, w ∉ (parkStep pref state u).2.1 := fun w hw ↦
      parkStep_notMem_parked pref state (fun h ↦ hL.1 (h ▸ hw))
        (hfresh w (List.mem_cons_of_mem u hw))
    have hs₀' : s₀ ∈ (parkStep pref state u).1 :=
      foldl_parkStep_rem_subset pref L (parkStep pref state u) hs₀
    have hstep :
        (state.1.filter fun s ↦ s₀ < s).card +
          (state.2.1.filter fun w ↦ s₀.1 + 1 < pref w).card ≤
          ((parkStep pref state u).1.filter fun s ↦ s₀ < s).card +
            ((parkStep pref state u).2.1.filter fun w ↦ s₀.1 + 1 < pref w).card := by
      by_cases h : (state.1.filter fun s ↦ pref u ≤ s.1 + 1).Nonempty
      · have hs₀_step := hs₀'
        rw [parkStep_of_nonempty pref state u h] at hs₀_step ⊢
        dsimp only at hs₀_step ⊢
        set avail := state.1.filter fun s ↦ pref u ≤ s.1 + 1
        set s := avail.min' h
        have hs₀_mem : s₀ ∈ state.1 := (Finset.mem_erase.mp hs₀_step).2
        have hs_mem : s ∈ state.1 := (Finset.mem_filter.mp (Finset.min'_mem avail h)).1
        by_cases hlt : s₀ < s
        · have hu_pref : s₀.1 + 1 < pref u := by
            by_contra hnot
            have hs₀_avail : s₀ ∈ avail := Finset.mem_filter.mpr ⟨hs₀_mem, le_of_not_gt hnot⟩
            exact not_lt_of_ge (Finset.min'_le avail s₀ hs₀_avail) hlt
          have hs_flt : s ∈ state.1.filter fun t ↦ s₀ < t := Finset.mem_filter.mpr ⟨hs_mem, hlt⟩
          have h1 : ((state.1.erase s).filter fun t ↦ s₀ < t).card + 1 =
              (state.1.filter fun t ↦ s₀ < t).card := by
            rw [Finset.filter_erase]
            exact Finset.card_erase_add_one hs_flt
          have h2 : ((insert u state.2.1).filter fun w ↦ s₀.1 + 1 < pref w).card =
              (state.2.1.filter fun w ↦ s₀.1 + 1 < pref w).card + 1 := by
            simp only [Finset.filter_insert, hu_pref, ↓reduceIte]
            rw [Finset.card_insert_of_notMem]
            intro hmem
            exact hu (Finset.mem_filter.mp hmem).1
          omega
        · have heq : (state.1.erase s).filter (fun t ↦ s₀ < t) =
              state.1.filter (fun t ↦ s₀ < t) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, ht⟩, hlt_t⟩
              exact ⟨ht, hlt_t⟩
            · rintro ⟨ht, hlt_t⟩
              exact ⟨⟨fun hts ↦ hlt (hts ▸ hlt_t), ht⟩, hlt_t⟩
          have hsub : state.2.1.filter (fun w ↦ s₀.1 + 1 < pref w) ⊆
              (insert u state.2.1).filter (fun w ↦ s₀.1 + 1 < pref w) :=
            Finset.filter_subset_filter _ (Finset.subset_insert _ _)
          have hcard := Finset.card_le_card hsub
          rw [heq]
          omega
      · rw [parkStep_of_not_nonempty pref state u h]
    exact hstep.trans (ih (parkStep pref state u) hL.2 hfresh' hs₀)

private lemma isZeroParkingFunction_of_parkStream_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {a : V → ℕ} {L : List V} (hperm : L.Perm Finset.univ.toList)
    (hempty : (parkStream a (Finset.univ : Finset (Fin (Fintype.card V))) L).2.2 = ∅) :
    IsZeroParkingFunction a := by
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  set res := parkStream a (Finset.univ : Finset (Fin (Fintype.card V))) L
  have hcard1 := parkStream_card_eq a (Finset.univ : Finset (Fin (Fintype.card V))) hnodup
  have hcard2 := parkStream_card_parked_add_cliffed a
    (Finset.univ : Finset (Fin (Fintype.card V))) hnodup
  change res.1.card + res.2.1.card = (Finset.univ : Finset (Fin (Fintype.card V))).card at hcard1
  change res.2.1.card + res.2.2.card = L.length at hcard2
  rw [Finset.card_univ, Fintype.card_fin] at hcard1
  rw [hempty, Finset.card_empty, hlen] at hcard2
  have hrem_empty : res.1 = ∅ := Finset.card_eq_zero.mp (by omega)
  intro j
  have hpre := foldl_parkStep_prefix_card_le a j.1 L
    ((Finset.univ : Finset (Fin (Fintype.card V))), ∅, ∅) hnodup (by simp)
  change ((Finset.univ : Finset (Fin (Fintype.card V))).filter fun s ↦ s.1 ≤ j.1).card +
      ((∅ : Finset V).filter fun u ↦ a u ≤ j.1 + 1).card ≤
    (res.1.filter fun s ↦ s.1 ≤ j.1).card + (res.2.1.filter fun u ↦ a u ≤ j.1 + 1).card at hpre
  have hleft :
      ((Finset.univ : Finset (Fin (Fintype.card V))).filter fun s ↦ s.1 ≤ j.1).card = j.1 + 1 := by
    rw [← card_filter_le_fin j]
    rfl
  have hsub : res.2.1.filter (fun u ↦ a u ≤ j.1 + 1) ⊆
      Finset.univ.filter (fun u ↦ a u ≤ j.1 + 1) :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hright := Finset.card_le_card hsub
  rw [hleft, Finset.filter_empty, Finset.card_empty, hrem_empty, Finset.filter_empty,
    Finset.card_empty] at hpre
  omega

private lemma parkStream_eq_empty_of_isZeroParkingFunction {V : Type*} [Fintype V] [DecidableEq V]
    {a : V → ℕ} (ha : IsZeroParkingFunction a) {L : List V} (hperm : L.Perm Finset.univ.toList) :
    (parkStream a (Finset.univ : Finset (Fin (Fintype.card V))) L).2.2 = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  set res := parkStream a (Finset.univ : Finset (Fin (Fintype.card V))) L
  have hcard1 := parkStream_card_eq a (Finset.univ : Finset (Fin (Fintype.card V))) hnodup
  have hcard2 := parkStream_card_parked_add_cliffed a
    (Finset.univ : Finset (Fin (Fintype.card V))) hnodup
  change res.1.card + res.2.1.card = (Finset.univ : Finset (Fin (Fintype.card V))).card at hcard1
  change res.2.1.card + res.2.2.card = L.length at hcard2
  rw [Finset.card_univ, Fintype.card_fin] at hcard1
  rw [hlen] at hcard2
  have hpos2 : 0 < res.2.2.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hrem_ne : res.1.Nonempty := Finset.card_pos.mp (by omega)
  set s₀ := res.1.max' hrem_ne
  have hs₀_mem : s₀ ∈ res.1 := Finset.max'_mem res.1 hrem_ne
  have hv_lt : s₀.1 + 1 < a v := parkStream_lt_of_mem_cliffed a Finset.univ L hv hs₀_mem
  have hv_not_parked : v ∉ res.2.1 :=
    Finset.disjoint_right.mp (parkStream_disjoint a Finset.univ hnodup) hv
  have hsuf := foldl_parkStep_suffix_card_le a s₀ L
    ((Finset.univ : Finset (Fin (Fintype.card V))), ∅, ∅) hnodup (by simp) hs₀_mem
  change ((Finset.univ : Finset (Fin (Fintype.card V))).filter fun s ↦ s₀ < s).card +
      ((∅ : Finset V).filter fun u ↦ s₀.1 + 1 < a u).card ≤
    (res.1.filter fun s ↦ s₀ < s).card + (res.2.1.filter fun u ↦ s₀.1 + 1 < a u).card at hsuf
  have hres_empty : res.1.filter (fun s ↦ s₀ < s) = ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hs
    exact not_lt_of_ge (Finset.le_max' res.1 s hs)
  rw [Finset.filter_empty, Finset.card_empty, hres_empty, Finset.card_empty, add_zero,
    zero_add] at hsuf
  have hsub_gt : insert v (res.2.1.filter fun u ↦ s₀.1 + 1 < a u) ⊆
      Finset.univ.filter fun u ↦ s₀.1 + 1 < a u := by
    intro u hu
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  have hgt_card : (res.2.1.filter fun u ↦ s₀.1 + 1 < a u).card + 1 ≤
      (Finset.univ.filter fun u ↦ s₀.1 + 1 < a u).card := by
    have hnot : v ∉ res.2.1.filter fun u ↦ s₀.1 + 1 < a u := fun hmem ↦
      hv_not_parked (Finset.mem_filter.mp hmem).1
    rw [← Finset.card_insert_of_notMem hnot]
    exact Finset.card_le_card hsub_gt
  have hsplit_s :
      ((Finset.univ : Finset (Fin (Fintype.card V))).filter fun s ↦ s ≤ s₀).card +
        ((Finset.univ : Finset (Fin (Fintype.card V))).filter fun s ↦ s₀ < s).card =
          Fintype.card V := by
    have heq : (Finset.univ.filter fun s : Fin (Fintype.card V) ↦ s₀ < s) =
        Finset.univ.filter fun s : Fin (Fintype.card V) ↦ ¬ s ≤ s₀ := by
      ext s
      simp [not_le]
    rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hsplit_v :
      (Finset.univ.filter fun u : V ↦ a u ≤ s₀.1 + 1).card +
        (Finset.univ.filter fun u : V ↦ s₀.1 + 1 < a u).card = Fintype.card V := by
    have heq : (Finset.univ.filter fun u : V ↦ s₀.1 + 1 < a u) =
        Finset.univ.filter fun u : V ↦ ¬ a u ≤ s₀.1 + 1 := by
      ext u
      simp [not_le]
    rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hle_fin := card_filter_le_fin s₀
  have hpf := ha s₀
  omega

/-- A preference assignment `a : V → ℕ` is a zero-allowed parking function if and only if every
arrival order permutation of `V` leaves zero cliffed vertices under `parkStream`. -/
theorem isZeroParkingFunction_iff_forall_parkStream {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → ℕ) :
    IsZeroParkingFunction a ↔
      ∀ L : List V, L.Perm Finset.univ.toList →
        (parkStream a (Finset.univ : Finset (Fin (Fintype.card V))) L).2.2 = ∅ := by
  constructor
  · intro ha L hperm
    exact parkStream_eq_empty_of_isZeroParkingFunction ha hperm
  · intro h
    exact isZeroParkingFunction_of_parkStream_eq_empty (List.Perm.refl _) (h _ (List.Perm.refl _))

/-- A preference assignment `a : V → ℕ` is a zero-allowed parking function if and only if some
arrival order permutation of `V` leaves zero cliffed vertices under `parkStream`. -/
theorem isZeroParkingFunction_iff_exists_parkStream {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → ℕ) :
    IsZeroParkingFunction a ↔
      ∃ L : List V, L.Perm Finset.univ.toList ∧
        (parkStream a (Finset.univ : Finset (Fin (Fintype.card V))) L).2.2 = ∅ := by
  constructor
  · intro ha
    exact ⟨Finset.univ.toList, List.Perm.refl _,
      parkStream_eq_empty_of_isZeroParkingFunction ha (List.Perm.refl _)⟩
  · rintro ⟨L, hperm, hempty⟩
    exact isZeroParkingFunction_of_parkStream_eq_empty hperm hempty

/-! ### Zero-prepending, disjoint unions, leaf insertion, and witnesses -/

/-- Extending a zero-allowed parking function on `V` to `Option V` by setting `none ↦ 1` and
shifting existing entries up by `1` yields a zero-allowed parking function. -/
theorem isZeroParkingFunction_option_add_one {V : Type*} [Fintype V] {a : V → ℕ}
    (ha : IsZeroParkingFunction a) :
    IsZeroParkingFunction (Option.elim · 1 fun v ↦ a v + 1) := by
  classical
  intro j
  have hcard : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · rw [hj0]
    refine Finset.card_pos.mpr ⟨none, ?_⟩
    simp
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
    have hklt : k < Fintype.card V := by
      have := j.isLt
      omega
    have hkpf : k + 1 ≤ (Finset.univ.filter fun v : V ↦ a v ≤ k + 1).card := ha ⟨k, hklt⟩
    let S : Finset (Option V) :=
      insert none ((Finset.univ.filter fun v : V ↦ a v ≤ k + 1).image some)
    have hnone : none ∉ (Finset.univ.filter fun v : V ↦ a v ≤ k + 1).image some := by
      simp
    have hScard : S.card = (Finset.univ.filter fun v : V ↦ a v ≤ k + 1).card + 1 := by
      rw [Finset.card_insert_of_notMem hnone,
        Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj h)]
    have hSsub : S ⊆
        Finset.univ.filter fun x : Option V ↦ (Option.elim · 1 fun v ↦ a v + 1) x ≤ j.1 + 1 := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp [hk]
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        have hvle := (Finset.mem_filter.mp hv).2
        simp only [Finset.mem_filter, Finset.mem_univ, Option.elim_some, true_and]
        omega
    have hcard_le := Finset.card_le_card hSsub
    change S.card ≤ (Finset.univ.filter fun x : Option V ↦
      (Option.elim · 1 fun v ↦ a v + 1) x ≤ j.1 + 1).card at hcard_le
    omega

/-- Prepending `0` to a zero-allowed parking function yields a zero-allowed parking function on
`Option V`. -/
theorem isZeroParkingFunction_option_zero {V : Type*} [Fintype V] {a : V → ℕ}
    (ha : IsZeroParkingFunction a) :
    IsZeroParkingFunction (Option.elim · 0 a) := by
  refine isZeroParkingFunction_of_le (isZeroParkingFunction_option_add_one ha) fun x ↦ ?_
  cases x with
  | none => simp
  | some v => simp

/-- Counterexample showing that the converse of zero-prepending fails: `(0, 2, 2)` is a
zero-allowed parking function on `Fin 3`, whereas `(2, 2)` is not a zero-allowed parking function
on `Fin 2`. -/
theorem zero_prepend_converse_counterexample :
    IsZeroParkingFunction (![0, 2, 2] : Fin 3 → ℕ) ∧
      ¬ IsZeroParkingFunction (![2, 2] : Fin 2 → ℕ) := by
  decide

/-- The indexed disjoint union (`Sigma`) of zero-allowed parking functions is a zero-allowed
parking function. -/
theorem isZeroParkingFunction_sigma {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] {a : ∀ i, W i → ℕ} (ha : ∀ i, IsZeroParkingFunction (a i)) :
    IsZeroParkingFunction (fun x : Σ i, W i ↦ a x.1 x.2) := by
  intro j
  by_cases h : ∃ i : ι, j.1 < Fintype.card (W i)
  · obtain ⟨i, hi⟩ := h
    have hcard := ha i ⟨j.1, hi⟩
    refine hcard.trans (Finset.card_le_card_of_injOn (fun w ↦ ⟨i, w⟩) ?_ ?_)
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ hw
      exact Sigma.ext_iff.mp hw |>.2 |> eq_of_heq
  · push Not at h
    have heq : (Finset.univ.filter fun x : Σ i, W i ↦ a x.1 x.2 ≤ j.1 + 1) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (le_card_of_isZeroParkingFunction (ha x.1) x.2).trans ((h x.1).trans (Nat.le_succ _))
    rw [heq, Finset.card_univ]
    exact j.isLt

/-- The binary disjoint union (`Sum.elim`) of two zero-allowed parking functions is a zero-allowed
parking function. -/
theorem isZeroParkingFunction_sum {V W : Type*} [Fintype V] [Fintype W]
    {a : V → ℕ} {b : W → ℕ} (ha : IsZeroParkingFunction a) (hb : IsZeroParkingFunction b) :
    IsZeroParkingFunction (Sum.elim a b) := by
  intro j
  by_cases hV : j.1 < Fintype.card V
  · refine (ha ⟨j.1, hV⟩).trans (Finset.card_le_card_of_injOn Sum.inl ?_ ?_)
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Sum.elim_inl, true_and] at hv ⊢
      exact hv
    · intro v₁ _ v₂ _ hv
      exact Sum.inl.inj hv
  · by_cases hW : j.1 < Fintype.card W
    · refine (hb ⟨j.1, hW⟩).trans (Finset.card_le_card_of_injOn Sum.inr ?_ ?_)
      · intro w hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Sum.elim_inr,
          true_and] at hw ⊢
        exact hw
      · intro w₁ _ w₂ _ hw
        exact Sum.inr.inj hw
    · have hVle : Fintype.card V ≤ j.1 := le_of_not_gt hV
      have hWle : Fintype.card W ≤ j.1 := le_of_not_gt hW
      have heq : (Finset.univ.filter fun x : V ⊕ W ↦ Sum.elim a b x ≤ j.1 + 1) = Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases x with
        | inl v => exact (le_card_of_isZeroParkingFunction ha v).trans (hVle.trans (Nat.le_succ _))
        | inr w => exact (le_card_of_isZeroParkingFunction hb w).trans (hWle.trans (Nat.le_succ _))
      rw [heq, Finset.card_univ]
      exact j.isLt

/-- Inserting a vertex `v` of preference `≤ 1` while increasing existing preferences by at most `1`
preserves the zero-allowed parking function property. -/
theorem isZeroParkingFunction_insert_leaf {V V' : Type*} [Fintype V] [Fintype V']
    {v : V} {a : V → ℕ} {a' : V' → ℕ} (e : V' ≃ {w : V // w ≠ v})
    (ha' : IsZeroParkingFunction a') (hv : a v ≤ 1) (hle : ∀ w, a (e w).1 ≤ a' w + 1) :
    IsZeroParkingFunction a := by
  classical
  let eOpt : Option V' ≃ V :=
    { toFun := fun x ↦ Option.elim x v fun w ↦ (e w).1
      invFun := fun x ↦ if hx : x = v then none else some (e.symm ⟨x, hx⟩)
      left_inv := fun x ↦ by
        cases x with
        | none => simp
        | some w => simp [(e w).2]
      right_inv := fun x ↦ by
        by_cases hx : x = v
        · simp [hx]
        · simp [hx] }
  rw [← isZeroParkingFunction_comp_equiv a eOpt]
  refine isZeroParkingFunction_of_le (isZeroParkingFunction_option_add_one ha') fun x ↦ ?_
  cases x with
  | none => exact hv
  | some w => exact hle w

/-- Positive witness on `Fin 3`: `(1, 2, 2)` is a zero-allowed parking function. -/
theorem isZeroParkingFunction_witness_fin3 :
    IsZeroParkingFunction (![1, 2, 2] : Fin 3 → ℕ) := by
  decide

/-- Negative witness on `Fin 3`: `(2, 2, 2)` is not a zero-allowed parking function. -/
theorem not_isZeroParkingFunction_witness_fin3 :
    ¬ IsZeroParkingFunction (![2, 2, 2] : Fin 3 → ℕ) := by
  decide

end Combinatorics

end Papers.arxiv_1409_4163
