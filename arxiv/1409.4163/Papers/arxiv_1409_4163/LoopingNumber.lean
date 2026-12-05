module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Kok, "The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking
Functions", arXiv:1409.4163 (v1), https://arxiv.org/abs/1409.4163. Original paper copyright (c)
2014 Johan Kok, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_1409_4163.ParkingSeq

/-!
# Looping Degree Sequences and the Looping Number of Finite Graphs

This module formalizes Sections 2.1 and 2.2 of Johan Kok's preprint *The Derivative Degree
Sequences of Finite Simple Connected Graphs are Parking Functions* (`arXiv:1409.4163v1`,
`main.tex`), developing induced vertex degrees, single-round greedy
parking streams (`parkRound`), recursive looping traces (`LoopingTrace`), the recursive parking
set `recursiveParkingSet` ($\mathbb{R}_d$), and the looping number `loopingNumber` ($\xi(G)$).

## Main declarations

* `SimpleGraph.inducedDeg`, `SimpleGraph.inducedDeg_def`, `SimpleGraph.inducedDeg_univ`,
  `SimpleGraph.inducedDeg_lt_card`, `SimpleGraph.inducedDeg_map_iso`:
  induced vertex degrees inside a vertex finset.
* `SimpleGraph.parkRound`, `SimpleGraph.parkRound_def`,
  `SimpleGraph.parkRound_rem_card_eq_cliffed`, `SimpleGraph.parkRound_cliffed_subset`,
  `SimpleGraph.parkRound_rem_subset`, `SimpleGraph.parkRound_parked_nonempty`,
  `SimpleGraph.parkRound_cliffed_card_lt`, `SimpleGraph.two_le_card_parked_of_two_le_card`,
  `SimpleGraph.parkRound_cliffed_card_le_sub_two`:
  single-round greedy streaming and structural progress invariants.
* `SimpleGraph.LoopingTrace`, `SimpleGraph.LoopingTrace.length`, `SimpleGraph.LoopingTrace.loops`,
  `SimpleGraph.LoopingTrace.degreeSeqs`, `SimpleGraph.recursiveParkingSet`,
  `SimpleGraph.recursiveParkingSet_def`, `SimpleGraph.mem_recursiveParkingSet`,
  `SimpleGraph.loopingNumber`, `SimpleGraph.loopingNumber_def`,
  `SimpleGraph.le_loopingNumber_of_trace`, `SimpleGraph.loopingNumber_le_of_forall_trace`,
  `SimpleGraph.loopingNumber_eq_zero_iff`, `SimpleGraph.loopingNumber_congr`:
  recursive looping traces, recursive parking sets, and looping number API.
* `SimpleGraph.exists_loopingTrace`, `SimpleGraph.LoopingTrace.nonempty_of_card_eq`,
  `SimpleGraph.recursiveParkingSet_finite`, `SimpleGraph.LoopingTrace.loops_le`,
  `SimpleGraph.loopingNumber_le`:
  finiteness of the recursive parking set and general upper bound `\lfloor (n - 1) / 2 \rfloor`.
* `SimpleGraph.loopingNumber_completeGraph_eq`, `SimpleGraph.completeGraph_five_loopingNumber`,
  `SimpleGraph.loopingNumber_cycleGraph_eq_one`, `SimpleGraph.loopingNumber_pathGraph_eq_zero`,
  `SimpleGraph.instDecidableRelDisjointUnionAdj`,
  `SimpleGraph.loopingNumber_disjointUnion_pathGraph`:
  exact values for complete graphs, cycle graphs, path graphs, and disjoint unions of paths.
* `SimpleGraph.theorem_2_14_a_counterexample`, `SimpleGraph.theorem_2_14_b_counterexample`,
  `SimpleGraph.loopingNumber_join_le`:
  explicit join counterexamples to Theorem 2.14(a) and (b) and the repaired general join bound.

## Source correspondence

* `main.tex` (`arXiv:1409.4163v1`), Sections 2.1 and 2.2:
  * Section 2.1 (`\mathbb{R}_d`, Theorem 2.11): `SimpleGraph.LoopingTrace`,
    `SimpleGraph.recursiveParkingSet`, `SimpleGraph.exists_loopingTrace`,
    `SimpleGraph.recursiveParkingSet_finite`.
  * Section 2.2 (`\xi(G)`, Lemma 2.12): `SimpleGraph.loopingNumber`,
    `SimpleGraph.loopingNumber_eq_zero_iff`, `SimpleGraph.LoopingTrace.loops_le`,
    `SimpleGraph.loopingNumber_le`, `SimpleGraph.loopingNumber_completeGraph_eq`.
  * Section 2.2 (Corollary 2.13): `SimpleGraph.loopingNumber_disjointUnion_pathGraph`.
  * Section 2.2 (Theorem 2.14): `SimpleGraph.completeGraph_five_loopingNumber`,
    `SimpleGraph.theorem_2_14_a_counterexample`, `SimpleGraph.theorem_2_14_b_counterexample`,
    `SimpleGraph.loopingNumber_join_le`.

## Formalization notes

* In Section 2.2 (`main.tex`, `arXiv:1409.4163v1`), Theorem 2.14
  contains three statement discrepancies:
  1. The proof of Theorem 2.14(b) states `\xi(K_n) = 1` for all `n`, contradicting the paper's
     own proof of Lemma 2.12, which establishes `\xi(K_n) = \lfloor (n - 1) / 2 \rfloor`
     (`SimpleGraph.loopingNumber_completeGraph_eq`, `SimpleGraph.completeGraph_five_loopingNumber`).
  2. Theorem 2.14(a) asserts `\xi(G_1 + G_2) \le 1` whenever both `d(G_1)` and `d(G_2)` are
     parking functions. This fails for `P_4 + P_4`, where `\xi(P_4 + P_4) \ge 2`
     (`SimpleGraph.theorem_2_14_a_counterexample`).
  3. Theorem 2.14(b) asserts `\xi(G_1 + G_2) \le \xi(G_1) + \xi(G_2) + 1` whenever at least one
     of `d(G_1), d(G_2)` is not a parking function. This fails for `C_{20} + C_{20}`, where
     `\xi(C_{20}) = 1` yet `\xi(C_{20} + C_{20}) \ge 4 > 3`
     (`SimpleGraph.theorem_2_14_b_counterexample`). The sharp general upper bound is
     `\xi(G_1 + G_2) \le \lfloor (|V_1| + |V_2| - 1) / 2 \rfloor`
     (`SimpleGraph.loopingNumber_join_le`).
-/

@[expose] public section

namespace Papers.arxiv_1409_4163

open _root_.SimpleGraph

namespace SimpleGraph

open _root_.Papers.arxiv_1409_4163.Combinatorics

universe u v

/-! ### 1. Induced Degrees and Single-Round Streaming -/

section InducedDegAndRound

/-- The induced degree of vertex `v` inside a vertex finset `U` of `G`. -/
def inducedDeg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : ℕ :=
  (U.filter fun w ↦ G.Adj v w).card

/-- Definitional unfolding of `SimpleGraph.inducedDeg`. -/
theorem inducedDeg_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) :
    inducedDeg G U v = (U.filter fun w ↦ G.Adj v w).card := rfl

/-- On `Finset.univ`, `SimpleGraph.inducedDeg` coincides with `SimpleGraph.degree`. -/
@[simp, grind =]
theorem inducedDeg_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    inducedDeg G Finset.univ v = G.degree v := by
  rw [inducedDeg_def, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

/-- For `v ∈ U`, the induced degree of `v` in `U` is strictly less than `U.card`. -/
theorem inducedDeg_lt_card {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {v : V} (hv : v ∈ U) :
    inducedDeg G U v < U.card := by
  rw [inducedDeg_def]
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, hv, G.loopless.irrefl v⟩)

/-- The induced degree of `v` inside `U` is invariant under graph isomorphism. -/
theorem inducedDeg_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (U : Finset V) (v : V) :
    inducedDeg H (U.map e.toEquiv.toEmbedding) (e v) = inducedDeg G U v := by
  rw [inducedDeg_def, Finset.filter_map, Finset.card_map, inducedDeg_def]
  congr 1; ext w; simp [e.map_adj_iff]

/-- One round of greedy streaming over `U` with available slot set `S` using induced degrees in
`U` as preferences, returning `(remaining, parked, cliffed)`. -/
def parkRound {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (U : Finset V) (S : Finset (Fin (Fintype.card V)))
    (L : List V) : Finset (Fin (Fintype.card V)) × Finset V × Finset V :=
  parkStream (inducedDeg G U) S L

/-- Definitional unfolding of `SimpleGraph.parkRound`. -/
theorem parkRound_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (U : Finset V) (S : Finset (Fin (Fintype.card V)))
    (L : List V) :
    parkRound G U S L = parkStream (inducedDeg G U) S L := rfl

private lemma parkStep_of_nonempty {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (st : Finset (Fin n) × Finset V × Finset V) (v : V)
    (h : (st.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty) :
    parkStep pref st v =
      (st.1.erase ((st.1.filter fun s ↦ pref v ≤ s.1 + 1).min' h),
        insert v st.2.1, st.2.2) := by
  rw [parkStep_def]; dsimp only; split_ifs; rfl

private lemma parkStep_of_not_nonempty {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (st : Finset (Fin n) × Finset V × Finset V) (v : V)
    (h : ¬ (st.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty) :
    parkStep pref st v = (st.1, st.2.1, insert v st.2.2) := by
  rw [parkStep_def]; dsimp only; split_ifs; rfl

private lemma foldl_parkStep_parked_subset {V : Type*} [DecidableEq V] {n : ℕ}
    (pref : V → ℕ) (L : List V) (st : Finset (Fin n) × Finset V × Finset V) :
    st.2.1 ⊆ (L.foldl (parkStep pref) st).2.1 := by
  induction L generalizing st with
  | nil => exact Finset.Subset.rfl
  | cons v L ih =>
    refine Finset.Subset.trans ?_ (ih _)
    by_cases h : (st.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty
    · rw [parkStep_of_nonempty pref st v h]; exact Finset.subset_insert _ _
    · rw [parkStep_of_not_nonempty pref st v h]

private lemma parkStep_parked_mem_of_nonempty {V : Type*} [DecidableEq V] {n : ℕ}
    (pref : V → ℕ) (st : Finset (Fin n) × Finset V × Finset V) {v : V} {s : Fin n}
    (hs : s ∈ st.1) (hpref : pref v ≤ s.1 + 1) :
    v ∈ (parkStep pref st v).2.1 := by
  have h : (st.1.filter fun t ↦ pref v ≤ t.1 + 1).Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs, hpref⟩⟩
  rw [parkStep_of_nonempty pref st v h]; exact Finset.mem_insert_self _ _

private lemma parkStep_pair_rem {V : Type*} [DecidableEq V] {n : ℕ}
    (pref : V → ℕ) (st : Finset (Fin n) × Finset V × Finset V) (v : V)
    {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂) (hs₁ : s₁ ∈ st.1) (hs₂ : s₂ ∈ st.1) :
    s₁ ∈ (parkStep pref st v).1 ∨ s₂ ∈ (parkStep pref st v).1 := by
  by_cases h : (st.1.filter fun t ↦ pref v ≤ t.1 + 1).Nonempty
  · rw [parkStep_of_nonempty pref st v h]; dsimp only
    by_cases heq : (st.1.filter fun t ↦ pref v ≤ t.1 + 1).min' h = s₁
    · exact Or.inr (Finset.mem_erase.mpr ⟨fun h2 ↦ hne (heq ▸ h2).symm, hs₂⟩)
    · exact Or.inl (Finset.mem_erase.mpr ⟨Ne.symm heq, hs₁⟩)
  · rw [parkStep_of_not_nonempty pref st v h]; exact Or.inl hs₁

private lemma card_le_val_max_add_one {n : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty) :
    T.card ≤ (T.max' hT).1 + 1 := by
  have hsub : T.image Fin.val ⊆ Finset.range ((T.max' hT).1 + 1) := fun x hx ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T s hs))
  calc T.card = (T.image Fin.val).card := (Finset.card_image_of_injective T Fin.val_injective).symm
    _ ≤ (Finset.range ((T.max' hT).1 + 1)).card := Finset.card_le_card hsub
    _ = (T.max' hT).1 + 1 := Finset.card_range _

/-- The slots remaining after `parkRound` form a subset of the initial slot set `S`. -/
theorem parkRound_rem_subset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (U : Finset V) (S : Finset (Fin (Fintype.card V))) (L : List V) :
    (parkRound G U S L).1 ⊆ S :=
  parkStream_rem_subset (inducedDeg G U) S L

/-- The vertices cliffing during `parkRound` form a subset of `U` whenever `L.Perm U.toList`. -/
theorem parkRound_cliffed_subset {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))} {L : List V}
    (hL : L.Perm U.toList) :
    (parkRound G U S L).2.2 ⊆ U := by
  rw [parkRound_def]
  have hunion := parkStream_union_eq (inducedDeg G U) S L
  intro v hv; have hvL : v ∈ L.toFinset := hunion ▸ Finset.mem_union_right _ hv
  rwa [List.mem_toFinset, hL.mem_iff, Finset.mem_toList] at hvL

/-- When `S.card = U.card` and `L.Perm U.toList`, the numbers of remaining slots and cliffed
vertices after `parkRound` are equal. -/
theorem parkRound_rem_card_eq_cliffed {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))} {L : List V}
    (hcard : S.card = U.card) (hL : L.Perm U.toList) :
    (parkRound G U S L).1.card = (parkRound G U S L).2.2.card := by
  rw [parkRound_def]
  have hnodup : L.Nodup := hL.nodup_iff.mpr (Finset.nodup_toList U)
  have h1 := parkStream_card_eq (inducedDeg G U) S hnodup
  have h2 := parkStream_card_parked_add_cliffed (inducedDeg G U) S hnodup
  have hlen : L.length = U.card := by rw [hL.length_eq, Finset.length_toList]
  omega

/-- When `U.Nonempty`, `S.card = U.card`, and `L.Perm U.toList`, at least one vertex parks during
`parkRound`. -/
theorem parkRound_parked_nonempty {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))} {L : List V}
    (hU : U.Nonempty) (hcard : S.card = U.card) (hL : L.Perm U.toList) :
    (parkRound G U S L).2.1.Nonempty := by
  have hpos : 0 < L.length := by
    rw [hL.length_eq, Finset.length_toList]; exact Finset.card_pos.mpr hU
  rcases List.exists_cons_of_length_pos hpos with ⟨v, L', rfl⟩
  have hvU : v ∈ U := by rw [← Finset.mem_toList, ← hL.mem_iff]; exact List.mem_cons_self
  have hdeg : inducedDeg G U v ≤ U.card - 1 := Nat.le_pred_of_lt (inducedDeg_lt_card G hvU)
  have hS : S.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hU)
  have hs_le : U.card ≤ (S.max' hS).1 + 1 := by simpa [hcard] using card_le_val_max_add_one hS
  have hv_step := parkStep_parked_mem_of_nonempty (inducedDeg G U) (S, ∅, ∅)
    (Finset.max'_mem S hS) (le_trans hdeg (le_trans (Nat.sub_le _ _) hs_le))
  refine ⟨v, ?_⟩
  rw [parkRound_def, parkStream_def, List.foldl_cons]
  exact foldl_parkStep_parked_subset (inducedDeg G U) L' _ hv_step

/-- When `U.Nonempty`, `S.card = U.card`, and `L.Perm U.toList`, strictly fewer than `U.card`
vertices cliff during `parkRound`. -/
theorem parkRound_cliffed_card_lt {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))} {L : List V}
    (hU : U.Nonempty) (hcard : S.card = U.card) (hL : L.Perm U.toList) :
    (parkRound G U S L).2.2.card < U.card := by
  have hnodup : L.Nodup := hL.nodup_iff.mpr (Finset.nodup_toList U)
  have hsum := parkStream_card_parked_add_cliffed (inducedDeg G U) S hnodup
  have hlen : L.length = U.card := by rw [hL.length_eq, Finset.length_toList]
  have hpark := Finset.card_pos.mpr (parkRound_parked_nonempty G hU hcard hL)
  rw [parkRound_def] at hpark ⊢; omega

/-- Two-car pigeonhole progress lemma: when `2 ≤ U.card`, `S.card = U.card`, and
`L.Perm U.toList`, at least two vertices park during `parkRound`. -/
theorem two_le_card_parked_of_two_le_card {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    {L : List V} (hU2 : 2 ≤ U.card) (hcard : S.card = U.card) (hL : L.Perm U.toList) :
    2 ≤ (parkRound G U S L).2.1.card := by
  have hlen : 2 ≤ L.length := by rw [hL.length_eq, Finset.length_toList]; exact hU2
  rcases List.exists_cons_of_length_pos (by omega : 0 < L.length) with ⟨v₁, L₁, rfl⟩
  have hlen₁ : 0 < L₁.length := by simp only [List.length_cons] at hlen; omega
  rcases List.exists_cons_of_length_pos hlen₁ with ⟨v₂, L', rfl⟩
  have hnodup : (v₁ :: v₂ :: L').Nodup := hL.nodup_iff.mpr (Finset.nodup_toList U)
  have hv₁₂ : v₁ ≠ v₂ := fun heq ↦ (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_cons_self)
  have hv₁U : v₁ ∈ U := by rw [← Finset.mem_toList, ← hL.mem_iff]; exact List.mem_cons_self
  have hv₂U : v₂ ∈ U := by
    rw [← Finset.mem_toList, ← hL.mem_iff]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hdeg₁ : inducedDeg G U v₁ ≤ U.card - 1 := Nat.le_pred_of_lt (inducedDeg_lt_card G hv₁U)
  have hdeg₂ : inducedDeg G U v₂ ≤ U.card - 1 := Nat.le_pred_of_lt (inducedDeg_lt_card G hv₂U)
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let s₂ := S.max' hS; let S' := S.erase s₂
  have hS'_card : S'.card = U.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.max'_mem S hS), hcard]
  have hS' : S'.Nonempty := Finset.card_pos.mp (by omega)
  let s₁ := S'.max' hS'
  have hs₁_mem : s₁ ∈ S := (Finset.mem_erase.mp (Finset.max'_mem S' hS')).2
  have hs₁₂_ne : s₁ ≠ s₂ := (Finset.mem_erase.mp (Finset.max'_mem S' hS')).1
  have hs₁_bound : U.card - 1 ≤ s₁.1 + 1 := by
    simpa [hS'_card] using card_le_val_max_add_one hS'
  have hpref₁_s₁ : inducedDeg G U v₁ ≤ s₁.1 + 1 := hdeg₁.trans hs₁_bound
  have hpref₂_s₁ : inducedDeg G U v₂ ≤ s₁.1 + 1 := hdeg₂.trans hs₁_bound
  have hpref₂_s₂ : inducedDeg G U v₂ ≤ s₂.1 + 1 :=
    hpref₂_s₁.trans (Nat.succ_le_succ (Finset.le_max' S s₁ hs₁_mem))
  let st₁ := parkStep (inducedDeg G U) (S, ∅, ∅) v₁
  have hv₁_st₁ := parkStep_parked_mem_of_nonempty (inducedDeg G U) (S, ∅, ∅) hs₁_mem hpref₁_s₁
  have hs_rem := parkStep_pair_rem (inducedDeg G U) (S, ∅, ∅) v₁ hs₁₂_ne hs₁_mem
    (Finset.max'_mem S hS)
  let st₂ := parkStep (inducedDeg G U) st₁ v₂
  have hv₁_st₂ : v₁ ∈ st₂.2.1 := by
    simpa [List.foldl_cons, List.foldl_nil] using
      foldl_parkStep_parked_subset (inducedDeg G U) [v₂] st₁ hv₁_st₁
  have hv₂_st₂ : v₂ ∈ st₂.2.1 := by
    rcases hs_rem with h1 | h2
    · exact parkStep_parked_mem_of_nonempty (inducedDeg G U) st₁ h1 hpref₂_s₁
    · exact parkStep_parked_mem_of_nonempty (inducedDeg G U) st₁ h2 hpref₂_s₂
  have hsub_end : ({v₁, v₂} : Finset V) ⊆ (parkRound G U S (v₁ :: v₂ :: L')).2.1 := by
    intro x hx; rw [parkRound_def, parkStream_def, List.foldl_cons, List.foldl_cons]
    refine foldl_parkStep_parked_subset (inducedDeg G U) L' st₂ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hv₁_st₂
    · exact (Finset.mem_singleton.mp hx2) ▸ hv₂_st₂
  calc 2 = ({v₁, v₂} : Finset V).card := (Finset.card_pair hv₁₂).symm
    _ ≤ (parkRound G U S (v₁ :: v₂ :: L')).2.1.card := Finset.card_le_card hsub_end

/-- When `2 ≤ U.card`, `S.card = U.card`, and `L.Perm U.toList`, at most `U.card - 2` vertices
cliff during `parkRound`. -/
theorem parkRound_cliffed_card_le_sub_two {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    {L : List V} (hU2 : 2 ≤ U.card) (hcard : S.card = U.card) (hL : L.Perm U.toList) :
    (parkRound G U S L).2.2.card ≤ U.card - 2 := by
  have hnodup : L.Nodup := hL.nodup_iff.mpr (Finset.nodup_toList U)
  have hsum := parkStream_card_parked_add_cliffed (inducedDeg G U) S hnodup
  have hlen : L.length = U.card := by rw [hL.length_eq, Finset.length_toList]
  have hpark := two_le_card_parked_of_two_le_card G hU2 hcard hL
  rw [parkRound_def] at hpark ⊢; omega

end InducedDegAndRound

/-! ### 2. Looping Traces, Recursive Parking Set, and Looping Number -/

section LoopingTracesAndNumber

/-- Valid recursive parking execution trace for `G` starting from unparked vertex set `U` and
vacant parking slots `S`. -/
inductive LoopingTrace {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Finset V → Finset (Fin (Fintype.card V)) → Type u
  | done : LoopingTrace G ∅ ∅
  | step {U : Finset V} {S : Finset (Fin (Fintype.card V))}
      (hU : U.Nonempty) (hcard : S.card = U.card) (L : List V) (hL : L.Perm U.toList) :
      LoopingTrace G (parkRound G U S L).2.2 (parkRound G U S L).1 → LoopingTrace G U S

/-- Total number of streaming rounds in a `LoopingTrace` (initial stream plus all loops). -/
def LoopingTrace.length {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    ∀ {U : Finset V} {S : Finset (Fin (Fintype.card V))}, LoopingTrace G U S → ℕ
  | _, _, .done => 0
  | _, _, .step _ _ _ _ t => t.length + 1

@[simp] theorem LoopingTrace.length_done {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (LoopingTrace.done : LoopingTrace G ∅ ∅).length = 0 := rfl

@[simp] theorem LoopingTrace.length_step {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (hU : U.Nonempty) (hcard : S.card = U.card) (L : List V) (hL : L.Perm U.toList)
    (t : LoopingTrace G (parkRound G U S L).2.2 (parkRound G U S L).1) :
    (LoopingTrace.step hU hcard L hL t).length = t.length + 1 := rfl

/-- Number of recursive loops (rounds strictly after the initial stream) in a `LoopingTrace`. -/
def LoopingTrace.loops {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (t : LoopingTrace G U S) : ℕ :=
  t.length - 1

/-- Definitional unfolding of `SimpleGraph.LoopingTrace.loops`. -/
theorem LoopingTrace.loops_def {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (t : LoopingTrace G U S) : t.loops = t.length - 1 := rfl

private lemma LoopingTrace.length_eq_zero_iff {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (t : LoopingTrace G U S) : t.length = 0 ↔ U = ∅ := by
  cases t with
  | done => simp
  | step hU _ _ _ _ => simp [hU.ne_empty]

private lemma LoopingTrace.loops_step_of_eq_empty {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (hU : U.Nonempty) (hcard : S.card = U.card) (L : List V) (hL : L.Perm U.toList)
    (t : LoopingTrace G (parkRound G U S L).2.2 (parkRound G U S L).1)
    (he : (parkRound G U S L).2.2 = ∅) :
    (LoopingTrace.step hU hcard L hL t).loops = 0 := by
  simp [LoopingTrace.loops_def, (LoopingTrace.length_eq_zero_iff t).mpr he]

private lemma LoopingTrace.loops_step_of_nonempty {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (hU : U.Nonempty) (hcard : S.card = U.card) (L : List V) (hL : L.Perm U.toList)
    (t : LoopingTrace G (parkRound G U S L).2.2 (parkRound G U S L).1)
    (hne : (parkRound G U S L).2.2.Nonempty) :
    (LoopingTrace.step hU hcard L hL t).loops = t.loops + 1 := by
  have ht0 : t.length ≠ 0 := fun h0 ↦ hne.ne_empty ((LoopingTrace.length_eq_zero_iff t).mp h0)
  rw [LoopingTrace.loops_def, LoopingTrace.loops_def, LoopingTrace.length_step]; omega

/-- Sequence of induced-degree lists recorded at each round of a `LoopingTrace`. -/
def LoopingTrace.degreeSeqs {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    ∀ {U : Finset V} {S : Finset (Fin (Fintype.card V))}, LoopingTrace G U S → List (List ℕ)
  | _, _, .done => []
  | U, _, .step _ _ L _ t => L.map (inducedDeg G U) :: t.degreeSeqs

@[simp] theorem LoopingTrace.degreeSeqs_done {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    (LoopingTrace.done : LoopingTrace G ∅ ∅).degreeSeqs = [] := rfl

@[simp] theorem LoopingTrace.degreeSeqs_step {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (hU : U.Nonempty) (hcard : S.card = U.card) (L : List V) (hL : L.Perm U.toList)
    (t : LoopingTrace G (parkRound G U S L).2.2 (parkRound G U S L).1) :
    (LoopingTrace.step hU hcard L hL t).degreeSeqs = L.map (inducedDeg G U) :: t.degreeSeqs := rfl

/-- The recursive parking set `\mathbb{R}_d(G)` collecting the degree-sequence histories of all
valid `LoopingTrace` executions of `G` starting from the full vertex and slot sets. -/
def recursiveParkingSet {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Set (List (List ℕ)) :=
  {seqs : List (List ℕ) | ∃ t : LoopingTrace G Finset.univ Finset.univ, t.degreeSeqs = seqs}

/-- Definitional unfolding of `SimpleGraph.recursiveParkingSet`. -/
theorem recursiveParkingSet_def {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    recursiveParkingSet G =
      {seqs : List (List ℕ) | ∃ t : LoopingTrace G Finset.univ Finset.univ, t.degreeSeqs = seqs} :=
  rfl

/-- Membership characterization for `SimpleGraph.recursiveParkingSet`. -/
@[simp, grind =]
theorem mem_recursiveParkingSet {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {seqs : List (List ℕ)} :
    seqs ∈ recursiveParkingSet G ↔
      ∃ t : LoopingTrace G Finset.univ Finset.univ, t.degreeSeqs = seqs :=
  Iff.rfl

/-- The looping number `\xi(G)` of a finite simple graph `G`: the supremum of loop counts across
all valid recursive parking traces starting from the full vertex and slot sets. -/
noncomputable def loopingNumber {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : ℕ :=
  sSup {k : ℕ | ∃ t : LoopingTrace G Finset.univ Finset.univ, t.loops = k}

/-- Definitional unfolding of `SimpleGraph.loopingNumber`. -/
theorem loopingNumber_def {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    loopingNumber G = sSup {k : ℕ | ∃ t : LoopingTrace G Finset.univ Finset.univ, t.loops = k} :=
  rfl

/-- Every `LoopingTrace` starting from a nonempty vertex set `U` performs at most
`(U.card - 1) / 2` loops. -/
theorem LoopingTrace.loops_le {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (hU : U.Nonempty) (t : LoopingTrace G U S) : t.loops ≤ (U.card - 1) / 2 := by
  induction t with
  | done => simp at hU
  | step hU0 hcard L hL t ih =>
    rename_i U0 S0
    rcases (parkRound G U0 S0 L).2.2.eq_empty_or_nonempty with he | hne
    · rw [LoopingTrace.loops_step_of_eq_empty hU0 hcard L hL t he]; exact Nat.zero_le _
    · have hlt := parkRound_cliffed_card_lt G hU0 hcard hL
      have hpos : 0 < (parkRound G U0 S0 L).2.2.card := Finset.card_pos.mpr hne
      have hle2 := parkRound_cliffed_card_le_sub_two G (by omega) hcard hL
      have hih := ih hne
      rw [LoopingTrace.loops_step_of_nonempty hU0 hcard L hL t hne]
      have hdiv : (U0.card - 3) / 2 + 1 = (U0.card - 1) / 2 := by omega
      have hmono := Nat.div_le_div_right (c := 2) (by omega :
        (parkRound G U0 S0 L).2.2.card - 1 ≤ U0.card - 3)
      omega

/-- Existence of a valid `LoopingTrace` from any `(U, S)` with `S.card = U.card`. -/
theorem LoopingTrace.nonempty_of_card_eq {V : Type u} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    ∀ (n : ℕ) (U : Finset V) (S : Finset (Fin (Fintype.card V))),
      U.card = n → S.card = U.card → Nonempty (LoopingTrace G U S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U S hn hcard
    rcases U.eq_empty_or_nonempty with rfl | hU
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
      subst hS0; exact ⟨.done⟩
    · let L := U.toList; have hL : L.Perm U.toList := List.Perm.refl _
      have hlt : (parkRound G U S L).2.2.card < n := hn ▸ parkRound_cliffed_card_lt G hU hcard hL
      obtain ⟨t'⟩ := ih _ hlt (parkRound G U S L).2.2 (parkRound G U S L).1 rfl
        (parkRound_rem_card_eq_cliffed G hcard hL)
      exact ⟨.step hU hcard L hL t'⟩

/-- Every finite simple graph admits at least one valid `LoopingTrace`. -/
theorem exists_loopingTrace {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    Nonempty (LoopingTrace G Finset.univ Finset.univ) :=
  LoopingTrace.nonempty_of_card_eq G (Fintype.card V) Finset.univ Finset.univ
    Finset.card_univ (by simp)

private lemma bddAbove_loops {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    BddAbove {k : ℕ | ∃ t : LoopingTrace G Finset.univ Finset.univ, t.loops = k} := by
  refine ⟨(Fintype.card V - 1) / 2, ?_⟩
  rintro k ⟨t, rfl⟩
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    simp [LoopingTrace.loops_def,
      (LoopingTrace.length_eq_zero_iff t).mpr (Finset.univ_eq_empty (α := V))]
  | inr hne => simpa using LoopingTrace.loops_le (Finset.univ_nonempty (α := V)) t

/-- Any valid `LoopingTrace` of `G` witnesses a lower bound on `loopingNumber G`. -/
theorem le_loopingNumber_of_trace {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (t : LoopingTrace G Finset.univ Finset.univ) :
    t.loops ≤ loopingNumber G :=
  le_csSup (bddAbove_loops G) ⟨t, rfl⟩

/-- If every valid `LoopingTrace` of `G` performs at most `m` loops, then `loopingNumber G ≤ m`. -/
theorem loopingNumber_le_of_forall_trace {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {m : ℕ}
    (hm : ∀ t : LoopingTrace G Finset.univ Finset.univ, t.loops ≤ m) :
    loopingNumber G ≤ m := by
  obtain ⟨t₀⟩ := exists_loopingTrace G
  exact csSup_le ⟨t₀.loops, t₀, rfl⟩ fun _ ⟨t, ht⟩ ↦ ht ▸ hm t

/-- General upper and lower bounds on `loopingNumber G`:
`0 ≤ loopingNumber G ≤ (Fintype.card V - 1) / 2`. -/
theorem loopingNumber_le {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    0 ≤ loopingNumber G ∧ loopingNumber G ≤ (Fintype.card V - 1) / 2 := by
  refine ⟨Nat.zero_le _, loopingNumber_le_of_forall_trace fun t ↦ ?_⟩
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    simp [LoopingTrace.loops_def,
      (LoopingTrace.length_eq_zero_iff t).mpr (Finset.univ_eq_empty (α := V))]
  | inr hne => simpa using LoopingTrace.loops_le (Finset.univ_nonempty (α := V)) t

private lemma finite_list_length_le_mem {α : Type*} {B : Set α} (hB : B.Finite) :
    ∀ m : ℕ, {l : List α | l.length ≤ m ∧ ∀ x ∈ l, x ∈ B}.Finite
  | 0 => (Set.finite_singleton ([] : List α)).subset fun l ⟨hl0, _⟩ ↦
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl0)
  | m + 1 => by
    have hprev := finite_list_length_le_mem hB m
    refine ((Set.finite_singleton ([] : List α)).union
      (hB.biUnion fun x _ ↦ hprev.image (List.cons x))).subset ?_
    rintro (_ | ⟨x, l⟩) ⟨hlen, hmem⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion (hmem x List.mem_cons_self)
        ⟨l, ⟨Nat.succ_le_succ_iff.mp hlen, fun y hy ↦ hmem y (List.mem_cons_of_mem x hy)⟩, rfl⟩)

private lemma LoopingTrace.degreeSeqs_bounds {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (t : LoopingTrace G U S) :
    t.degreeSeqs.length ≤ U.card ∧
      ∀ seq ∈ t.degreeSeqs, seq.length ≤ U.card ∧ ∀ d ∈ seq, d < Fintype.card V := by
  induction t with
  | done => simp
  | step hU hcard L hL t ih =>
    rename_i U0 S0
    have hlt := parkRound_cliffed_card_lt G hU hcard hL
    refine ⟨by simp only [LoopingTrace.degreeSeqs_step, List.length_cons]; omega, fun seq hseq ↦ ?_⟩
    rw [LoopingTrace.degreeSeqs_step, List.mem_cons] at hseq
    rcases hseq with rfl | hseq'
    · refine ⟨by rw [List.length_map, hL.length_eq, Finset.length_toList], fun d hd ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
      have hvU : v ∈ U0 := by rwa [← Finset.mem_toList, ← hL.mem_iff]
      exact (inducedDeg_lt_card G hvU).trans_le U0.card_le_univ
    · exact ⟨(ih.2 seq hseq').1.trans (Nat.le_of_lt hlt), (ih.2 seq hseq').2⟩

/-- The recursive parking set `recursiveParkingSet G` of any finite simple graph `G` is finite. -/
theorem recursiveParkingSet_finite {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : (recursiveParkingSet G).Finite := by
  let n := Fintype.card V
  let S₁ : Set (List ℕ) := {l : List ℕ | l.length ≤ n ∧ ∀ d ∈ l, d < n}
  have hS₁ : S₁.Finite := finite_list_length_le_mem (Set.finite_lt_nat n) n
  refine (finite_list_length_le_mem hS₁ n).subset ?_
  rintro seqs ⟨t, rfl⟩; have hb := t.degreeSeqs_bounds; simp only [Finset.card_univ] at hb; exact hb

private lemma LoopingTrace.loops_le_of_step {V : Type u} {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {U : Finset V} {S : Finset (Fin (Fintype.card V))}
    (hUne : U.Nonempty) (t : LoopingTrace G U S) {m : ℕ}
    (hm : ∀ (hU : U.Nonempty) (hcard : S.card = U.card) (L : List V) (hL : L.Perm U.toList)
      (t' : LoopingTrace G (parkRound G U S L).2.2 (parkRound G U S L).1),
      (LoopingTrace.step hU hcard L hL t').loops ≤ m) :
    t.loops ≤ m := by
  cases t with | done => simp at hUne | step hU hcard L hL t' => exact hm hU hcard L hL t'

/-- For a nonempty finite simple graph `G`, `loopingNumber G = 0` if and only if the degree
sequence `fun v ↦ G.degree v` is a zero-allowed parking function. -/
@[simp, grind =]
theorem loopingNumber_eq_zero_iff {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    loopingNumber G = 0 ↔ IsZeroParkingFunction (fun v ↦ G.degree v) := by
  have huniv_ne : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  have hround_eq : ∀ L : List V,
      parkRound G Finset.univ Finset.univ L = parkStream (fun v ↦ G.degree v) Finset.univ L :=
    fun L ↦ by rw [parkRound_def]; congr 1; funext v; exact inducedDeg_univ G v
  constructor
  · intro hzero
    rw [isZeroParkingFunction_iff_exists_parkStream]
    let L := (Finset.univ : Finset V).toList
    have hL : L.Perm Finset.univ.toList := List.Perm.refl _
    have hcard_univ : (Finset.univ : Finset (Fin (Fintype.card V))).card =
        (Finset.univ : Finset V).card := by simp
    have hcard := parkRound_rem_card_eq_cliffed G hcard_univ hL
    obtain ⟨t'⟩ := LoopingTrace.nonempty_of_card_eq G _ _ _ rfl hcard
    let t : LoopingTrace G Finset.univ Finset.univ := LoopingTrace.step huniv_ne hcard_univ L hL t'
    have htle : t.loops ≤ loopingNumber G := le_loopingNumber_of_trace t
    have htl0 : t.loops = 0 := by omega
    have ht'0 : t'.length = 0 := by
      simp only [t, LoopingTrace.loops_def, LoopingTrace.length_step] at htl0; omega
    exact ⟨L, hL, by rw [← hround_eq L, (LoopingTrace.length_eq_zero_iff t').mp ht'0]⟩
  · intro hpf
    refine Nat.eq_zero_of_le_zero (loopingNumber_le_of_forall_trace fun t ↦ ?_)
    refine LoopingTrace.loops_le_of_step huniv_ne t fun hU hcard L hL t' ↦ ?_
    have he : (parkRound G Finset.univ Finset.univ L).2.2 = ∅ := by
      rw [hround_eq]
      exact (isZeroParkingFunction_iff_forall_parkStream (fun v ↦ G.degree v)).mp hpf L hL
    rw [LoopingTrace.loops_step_of_eq_empty hU hcard L hL t' he]

private lemma parkStep_map_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (e : G ≃g H) (U : Finset V)
    (st : Finset (Fin (Fintype.card V)) × Finset V × Finset V) (v : V) :
    let c := finCongr (Fintype.card_congr e.toEquiv)
    ((parkStep (inducedDeg G U) st v).1.map c.toEmbedding,
      (parkStep (inducedDeg G U) st v).2.1.map e.toEquiv.toEmbedding,
      (parkStep (inducedDeg G U) st v).2.2.map e.toEquiv.toEmbedding) =
    parkStep (inducedDeg H (U.map e.toEquiv.toEmbedding))
      (st.1.map c.toEmbedding, st.2.1.map e.toEquiv.toEmbedding, st.2.2.map e.toEquiv.toEmbedding)
      (e v) := by
  intro c
  have hdeg := inducedDeg_map_iso e U v
  have hc_val : ∀ s : Fin (Fintype.card V), (c s).1 = s.1 := fun _ ↦ rfl
  have hav : (st.1.map c.toEmbedding).filter (fun s' ↦
        inducedDeg H (U.map e.toEquiv.toEmbedding) (e v) ≤ s'.1 + 1) =
      (st.1.filter (fun s ↦ inducedDeg G U v ≤ s.1 + 1)).map c.toEmbedding := by
    ext s'; simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply, hdeg]
    exact ⟨by rintro ⟨⟨s, hs, rfl⟩, hle⟩; exact ⟨s, ⟨hs, by simpa [hc_val] using hle⟩, rfl⟩,
      by rintro ⟨s, ⟨hs, hle⟩, rfl⟩; exact ⟨⟨s, hs, rfl⟩, by simpa [hc_val] using hle⟩⟩
  by_cases h : (st.1.filter fun s ↦ inducedDeg G U v ≤ s.1 + 1).Nonempty
  · have h' : ((st.1.map c.toEmbedding).filter fun s' ↦
        inducedDeg H (U.map e.toEquiv.toEmbedding) (e v) ≤ s'.1 + 1).Nonempty := by
      rw [hav]; exact Finset.map_nonempty.mpr h
    rw [parkStep_of_nonempty _ _ _ h, parkStep_of_nonempty _ _ _ h']
    have hmin : ((st.1.map c.toEmbedding).filter fun s' ↦
          inducedDeg H (U.map e.toEquiv.toEmbedding) (e v) ≤ s'.1 + 1).min' h' =
        c ((st.1.filter fun s ↦ inducedDeg G U v ≤ s.1 + 1).min' h) := by
      refine le_antisymm (Finset.min'_le _ _ (hav ▸ Finset.mem_map_of_mem _ (Finset.min'_mem _ h)))
        (Finset.le_min' _ _ _ fun s' hs' ↦ ?_)
      rw [hav] at hs'; obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hs'; exact Finset.min'_le _ _ hs
    rw [hmin]; ext x
    · simp only [Finset.mem_map, Finset.mem_erase, Equiv.toEmbedding_apply]
      exact ⟨by rintro ⟨s, ⟨hne, hs⟩, rfl⟩; exact ⟨c.injective.ne hne, ⟨s, hs, rfl⟩⟩,
        by rintro ⟨hne, ⟨s, hs, rfl⟩⟩; exact ⟨s, ⟨fun hcs ↦ hne (congrArg c hcs), hs⟩, rfl⟩⟩
    · simp [Finset.map_insert]
    · rfl
  · have h' : ¬ ((st.1.map c.toEmbedding).filter fun s' ↦
        inducedDeg H (U.map e.toEquiv.toEmbedding) (e v) ≤ s'.1 + 1).Nonempty := by
      rw [hav, Finset.map_nonempty]; exact h
    rw [parkStep_of_not_nonempty _ _ _ h, parkStep_of_not_nonempty _ _ _ h']
    simp [Finset.map_insert]

private lemma parkRound_map_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (e : G ≃g H) (U : Finset V) (S : Finset (Fin (Fintype.card V))) (L : List V) :
    let c := finCongr (Fintype.card_congr e.toEquiv)
    let pr := parkRound G U S L
    (pr.1.map c.toEmbedding, pr.2.1.map e.toEquiv.toEmbedding, pr.2.2.map e.toEquiv.toEmbedding) =
      parkRound H (U.map e.toEquiv.toEmbedding) (S.map c.toEmbedding) (L.map e) := by
  intro c
  have hfold : ∀ (L : List V) (st : Finset (Fin (Fintype.card V)) × Finset V × Finset V),
      ((L.foldl (parkStep (inducedDeg G U)) st).1.map c.toEmbedding,
        (L.foldl (parkStep (inducedDeg G U)) st).2.1.map e.toEquiv.toEmbedding,
        (L.foldl (parkStep (inducedDeg G U)) st).2.2.map e.toEquiv.toEmbedding) =
        (L.map e).foldl (parkStep (inducedDeg H (U.map e.toEquiv.toEmbedding)))
          (st.1.map c.toEmbedding, st.2.1.map e.toEquiv.toEmbedding,
            st.2.2.map e.toEquiv.toEmbedding) := by
    intro L st; induction L generalizing st with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih, parkStep_map_iso]
  simpa [parkRound_def, parkStream_def] using hfold L (S, ∅, ∅)

private def loopingTraceCast {W : Type v} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {U₁ U₂ : Finset W} {S₁ S₂ : Finset (Fin (Fintype.card W))}
    (hU : U₁ = U₂) (hS : S₁ = S₂) (t : LoopingTrace H U₁ S₁) : LoopingTrace H U₂ S₂ :=
  hU ▸ hS ▸ t

private lemma length_loopingTraceCast {W : Type v} {H : SimpleGraph W} [Fintype W] [DecidableEq W]
    [DecidableRel H.Adj] {U₁ U₂ : Finset W} {S₁ S₂ : Finset (Fin (Fintype.card W))}
    (hU : U₁ = U₂) (hS : S₁ = S₂) (t : LoopingTrace H U₁ S₁) :
    (loopingTraceCast hU hS t).length = t.length := by subst hU hS; rfl

private def LoopingTrace.mapIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj] (e : G ≃g H) :
    ∀ {U : Finset V} {S : Finset (Fin (Fintype.card V))},
      LoopingTrace G U S → LoopingTrace H (U.map e.toEquiv.toEmbedding)
        (S.map (finCongr (Fintype.card_congr e.toEquiv)).toEmbedding)
  | _, _, .done => loopingTraceCast (Finset.map_empty _).symm (Finset.map_empty _).symm .done
  | U, S, .step hU hcard L hL t => by
    let U' := U.map e.toEquiv.toEmbedding
    have hL' : (L.map e).Perm U'.toList := by
      refine (hL.map e).trans ((List.perm_ext_iff_of_nodup
        (U.nodup_toList.map e.injective) U'.nodup_toList).mpr fun y ↦ ?_)
      simp only [List.mem_map, Finset.mem_toList, U', Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
    have hpr := parkRound_map_iso e U S L
    exact .step (Finset.map_nonempty.mpr hU) (by simp [hcard]) (L.map e) hL'
      (loopingTraceCast (congrArg (fun x ↦ x.2.2) hpr) (congrArg (fun x ↦ x.1) hpr)
        (LoopingTrace.mapIso e t))

private lemma length_mapIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    (e : G ≃g H) {U : Finset V} {S : Finset (Fin (Fintype.card V))} (t : LoopingTrace G U S) :
    (LoopingTrace.mapIso e t).length = t.length := by
  induction t with
  | done => simp only [LoopingTrace.mapIso, length_loopingTraceCast, LoopingTrace.length_done]
  | step _ _ _ _ _ ih =>
    simp only [LoopingTrace.mapIso, LoopingTrace.length_step, length_loopingTraceCast, ih]

private lemma loopingNumber_le_of_iso {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj] (e : G ≃g H) :
    loopingNumber G ≤ loopingNumber H := by
  refine loopingNumber_le_of_forall_trace fun t ↦ ?_
  let c := finCongr (Fintype.card_congr e.toEquiv)
  have hU : Finset.univ.map e.toEquiv.toEmbedding = (Finset.univ : Finset W) := by
    ext y; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  have hS : (Finset.univ : Finset (Fin (Fintype.card V))).map c.toEmbedding =
      (Finset.univ : Finset (Fin (Fintype.card W))) := by
    ext s; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨c.symm s, c.apply_symm_apply s⟩
  let t' : LoopingTrace H Finset.univ Finset.univ :=
    loopingTraceCast hU hS (LoopingTrace.mapIso e t)
  have hloops : t'.loops = t.loops := by
    simp only [t', LoopingTrace.loops_def, length_loopingTraceCast, length_mapIso]
  exact hloops ▸ le_loopingNumber_of_trace t'

/-- Graph isomorphisms preserve the looping number. -/
theorem loopingNumber_congr {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel H.Adj] (e : G ≃g H) :
    loopingNumber G = loopingNumber H :=
  le_antisymm (loopingNumber_le_of_iso e) (loopingNumber_le_of_iso e.symm)

end LoopingTracesAndNumber

/-! ### 3. Staircase Streaming, Exact Values, and Corollary 2.13 -/

section ExactValues

private def prefixSlots (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun s : Fin n ↦ s.1 < k

private lemma card_prefixSlots {n k : ℕ} (hk : k ≤ n) : (prefixSlots n k).card = k := by
  symm
  calc k = (Finset.range k).card := (Finset.card_range k).symm
    _ = (prefixSlots n k).card := Finset.card_bij
        (fun i _ ↦ ⟨i, lt_of_lt_of_le (Finset.mem_range.mp ‹_›) hk⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun s hs ↦ ⟨s.1, Finset.mem_range.mpr (Finset.mem_filter.mp hs).2, Fin.ext rfl⟩)

private lemma prefixSlots_self (n : ℕ) : prefixSlots n n = Finset.univ := by
  ext s; simp [prefixSlots]

private lemma foldl_parkStep_all_cliff {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (k : ℕ) (L : List V) (st : Finset (Fin n) × Finset V × Finset V)
    (hrem : ∀ s ∈ st.1, s.1 + 1 < k) (hL : ∀ w ∈ L, k ≤ pref w) :
    (L.foldl (parkStep pref) st).1 = st.1 ∧
      (L.foldl (parkStep pref) st).2.2 = st.2.2 ∪ L.toFinset := by
  induction L generalizing st with
  | nil => simp
  | cons w l ih =>
    have hnot : ¬ (st.1.filter fun s ↦ pref w ≤ s.1 + 1).Nonempty := by
      rintro ⟨s, hs⟩; rw [Finset.mem_filter] at hs
      have h1 := hrem s hs.1; have h2 := hL w List.mem_cons_self; omega
    rw [List.foldl_cons, parkStep_of_not_nonempty pref st w hnot]
    have hih := ih (st.1, st.2.1, insert w st.2.2) hrem fun u hu ↦ hL u (List.mem_cons_of_mem w hu)
    refine ⟨hih.1, ?_⟩
    rw [hih.2, List.toFinset_cons]; ext x; simp

private def slotRange (n k₀ t m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun s : Fin n ↦ s.1 < k₀ ∨ (t ≤ s.1 ∧ s.1 < m)

private lemma slotRange_start (n k₀ m : ℕ) (hk : k₀ ≤ m) :
    slotRange n k₀ k₀ m = prefixSlots n m := by
  ext s; simp only [slotRange, prefixSlots, Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma slotRange_end (n k₀ m : ℕ) :
    slotRange n k₀ m m = prefixSlots n k₀ := by
  ext s; simp only [slotRange, prefixSlots, Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma foldl_parkStep_staircase {V : Type*} [DecidableEq V] {n : ℕ} (pref : V → ℕ)
    (k₀ m : ℕ) (hm : m ≤ n) :
    ∀ (t : ℕ) (A : List V) (parked cliffed : Finset V),
      t + A.length = m → k₀ ≤ t →
      (∀ i : Fin A.length, k₀ + 1 ≤ pref A[i] ∧ pref A[i] ≤ t + i.1 + 1) →
      (A.foldl (parkStep pref) (slotRange n k₀ t m, parked, cliffed)).1 = prefixSlots n k₀ ∧
      (A.foldl (parkStep pref) (slotRange n k₀ t m, parked, cliffed)).2.2 = cliffed := by
  intro t A
  induction A generalizing t with
  | nil =>
    intro parked cliffed hlen _ _; simp only [List.length_nil, add_zero] at hlen; subst hlen
    exact ⟨slotRange_end n k₀ t, rfl⟩
  | cons v l ih =>
    intro parked cliffed hlen hkt hpref
    have hv : k₀ + 1 ≤ pref v ∧ pref v ≤ t + 0 + 1 := hpref ⟨0, Nat.zero_lt_succ _⟩
    have htm : t < m := by simp only [List.length_cons] at hlen; omega
    let s₀ : Fin n := ⟨t, lt_of_lt_of_le htm hm⟩
    have hav : ((slotRange n k₀ t m).filter fun s ↦ pref v ≤ s.1 + 1).Nonempty :=
      ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr ⟨le_rfl, htm⟩⟩, by simp [s₀]; omega⟩⟩
    have hmin : ((slotRange n k₀ t m).filter fun s ↦ pref v ≤ s.1 + 1).min' hav = s₀ := by
      refine le_antisymm (Finset.min'_le _ s₀ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨le_rfl, htm⟩⟩, by simp [s₀]; omega⟩))
        (Finset.le_min' _ _ _ fun s hs ↦ ?_)
      rw [Finset.mem_filter, slotRange, Finset.mem_filter] at hs
      rcases hs.1.2 with hlt | ⟨hle, _⟩ <;> [omega; exact hle]
    have herase : (slotRange n k₀ t m).erase s₀ = slotRange n k₀ (t + 1) m := by
      ext s; simp only [Finset.mem_erase, slotRange, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hlt | ⟨hle, hltm⟩⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨by
            have hne' : s.1 ≠ t := fun h ↦ hne (Fin.ext (by simp [s₀, h]))
            omega, hltm⟩
      · rintro (hlt | ⟨hle, hltm⟩)
        · exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [s₀] at this; omega, Or.inl hlt⟩
        · exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [s₀] at this; omega,
            Or.inr ⟨by omega, hltm⟩⟩
    rw [List.foldl_cons, parkStep_of_nonempty pref _ v hav, hmin, herase]
    refine ih (t + 1) (insert v parked) cliffed (by simp only [List.length_cons] at hlen; omega)
      (by omega) fun i ↦ ?_
    have h : k₀ + 1 ≤ pref l[i] ∧ pref l[i] ≤ t + (i.1 + 1) + 1 := hpref i.succ
    exact ⟨h.1, by omega⟩

private lemma parkRound_staircase {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (U : Finset V) (k₀ m : ℕ) (hm : m ≤ Fintype.card V)
    (A B : List V) (hlen : k₀ + A.length = m)
    (hA : ∀ i : Fin A.length,
      k₀ + 1 ≤ inducedDeg G U A[i] ∧ inducedDeg G U A[i] ≤ k₀ + i.1 + 1)
    (hB : ∀ w ∈ B, k₀ < inducedDeg G U w) :
    (parkRound G U (prefixSlots (Fintype.card V) m) (A ++ B)).1 =
        prefixSlots (Fintype.card V) k₀ ∧
      (parkRound G U (prefixSlots (Fintype.card V) m) (A ++ B)).2.2 = B.toFinset := by
  rw [parkRound_def, parkStream_def, List.foldl_append,
    ← slotRange_start (Fintype.card V) k₀ m (by omega)]
  have h1 := foldl_parkStep_staircase (inducedDeg G U) k₀ m hm k₀ A ∅ ∅ hlen le_rfl hA
  set st := A.foldl (parkStep (inducedDeg G U)) (slotRange (Fintype.card V) k₀ k₀ m, ∅, ∅)
  have h2 := foldl_parkStep_all_cliff (inducedDeg G U) (k₀ + 1) B st
    (fun s hs ↦ by rw [h1.1, prefixSlots, Finset.mem_filter] at hs; omega) hB
  rw [h1.1, h1.2, Finset.empty_union] at h2; exact h2

private lemma inducedDeg_top {V : Type*} [DecidableEq V] {U : Finset V} {v : V} (hv : v ∈ U) :
    inducedDeg (⊤ : SimpleGraph V) U v = U.card - 1 := by
  rw [inducedDeg_def]
  have heq : U.filter (fun w ↦ (⊤ : SimpleGraph V).Adj v w) = U.erase v := by
    ext w; simp only [Finset.mem_filter, top_adj, Finset.mem_erase, ne_comm]; exact and_comm
  rw [heq, Finset.card_erase_of_mem hv]

private lemma exists_top_trace_ge {n : ℕ} :
    ∀ (m : ℕ) (U : Finset (Fin n)), U.card = m → U.Nonempty →
      ∃ t : LoopingTrace (⊤ : SimpleGraph (Fin n)) U (prefixSlots (Fintype.card (Fin n)) m),
        (m - 1) / 2 ≤ t.loops := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hm hU
    have hm_le : m ≤ Fintype.card (Fin n) := hm ▸ U.card_le_univ
    have hcard : (prefixSlots (Fintype.card (Fin n)) m).card = U.card := by
      rw [card_prefixSlots hm_le, hm]
    by_cases hm3 : m < 3
    · obtain ⟨t⟩ := LoopingTrace.nonempty_of_card_eq (⊤ : SimpleGraph (Fin n)) m U
        (prefixSlots (Fintype.card (Fin n)) m) hm hcard
      exact ⟨t, by omega⟩
    · have hLlen : 3 ≤ U.toList.length := by rw [Finset.length_toList, hm]; omega
      rcases List.exists_cons_of_length_pos (by omega : 0 < U.toList.length) with ⟨v₁, L₁, hlist₁⟩
      have hL₁len : 0 < L₁.length := by
        have := congrArg List.length hlist₁; simp only [List.length_cons] at this; omega
      rcases List.exists_cons_of_length_pos hL₁len with ⟨v₂, L', hlist₂⟩
      let L := U.toList; have hL : L.Perm U.toList := List.Perm.refl _
      have hLeq : L = [v₁, v₂] ++ L' := by dsimp [L]; rw [hlist₁, hlist₂]
      have hLnodup : ([v₁, v₂] ++ L').Nodup := hLeq ▸ U.nodup_toList
      have hmem : ∀ w ∈ L, w ∈ U := fun w hw ↦ by rwa [← Finset.mem_toList]
      have hst := parkRound_staircase (⊤ : SimpleGraph (Fin n)) U (m - 2) m hm_le
        [v₁, v₂] L' (by simp; omega)
        (fun i ↦ by
          have hwi : [v₁, v₂][i] ∈ U :=
            hmem _ (hLeq ▸ List.mem_append_left _ (List.getElem_mem i.isLt))
          rw [inducedDeg_top hwi, hm]; omega)
        (fun w hw ↦ by
          have hwU : w ∈ U := hmem w (hLeq ▸ List.mem_append_right _ hw)
          rw [inducedDeg_top hwU, hm]; omega)
      rw [← hLeq] at hst
      have hU'card : L'.toFinset.card = m - 2 := by
        rw [List.toFinset_card_of_nodup (List.nodup_append.mp hLnodup).2.1]
        have hlen := congrArg List.length hLeq
        simp only [L, Finset.length_toList, hm, List.length_append, List.length_cons,
          List.length_nil] at hlen; omega
      have hU'ne : (parkRound (⊤ : SimpleGraph (Fin n)) U
          (prefixSlots (Fintype.card (Fin n)) m) L).2.2.Nonempty := by
        rw [hst.2]; exact Finset.card_pos.mp (by omega)
      obtain ⟨t', ht'⟩ := ih (m - 2) (by omega) L'.toFinset hU'card (Finset.card_pos.mp (by omega))
      let t_tail := loopingTraceCast hst.2.symm hst.1.symm t'
      refine ⟨.step hU hcard L hL t_tail, ?_⟩
      rw [LoopingTrace.loops_step_of_nonempty hU hcard L hL t_tail hU'ne]
      have hlt_tail : t_tail.loops = t'.loops := by
        simp [t_tail, LoopingTrace.loops_def, length_loopingTraceCast]
      omega

/-- Exact looping number of the complete graph `K_n`: `\xi(K_n) = \lfloor (n - 1) / 2 \rfloor`
for all `n \ge 1`. -/
theorem loopingNumber_completeGraph_eq {n : ℕ} (hn : 1 ≤ n) :
    loopingNumber (⊤ : SimpleGraph (Fin n)) = (n - 1) / 2 := by
  refine le_antisymm ?_ ?_
  · simpa using (loopingNumber_le (⊤ : SimpleGraph (Fin n))).2
  · obtain ⟨t, ht⟩ := exists_top_trace_ge (Fintype.card (Fin n)) Finset.univ Finset.card_univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    let t0 : LoopingTrace (⊤ : SimpleGraph (Fin n)) Finset.univ Finset.univ :=
      loopingTraceCast rfl (prefixSlots_self (Fintype.card (Fin n))) t
    have ht0 : t0.loops = t.loops := by
      simp [t0, LoopingTrace.loops_def, length_loopingTraceCast]
    simpa [Fintype.card_fin] using ht.trans (ht0 ▸ le_loopingNumber_of_trace t0)

/-- Counterexample refuting `\xi(K_n) = 1` in general: `\xi(K_5) = 2 \ne 1`. -/
theorem completeGraph_five_loopingNumber :
    loopingNumber (⊤ : SimpleGraph (Fin 5)) = 2 ∧
      loopingNumber (⊤ : SimpleGraph (Fin 5)) ≠ 1 := by
  have h := loopingNumber_completeGraph_eq (n := 5) (by omega)
  norm_num at h; exact ⟨h, by omega⟩

private lemma foldl_parkStep_zero_mem {n : ℕ} (hn : 0 < n) (m : ℕ) (pref : Fin m → ℕ)
    (hpref : ∀ v, pref v = 2) (l : List (Fin m))
    (st : Finset (Fin n) × Finset (Fin m) × Finset (Fin m)) (h0 : ⟨0, hn⟩ ∈ st.1) :
    ⟨0, hn⟩ ∈ (l.foldl (parkStep pref) st).1 := by
  induction l generalizing st with
  | nil => exact h0
  | cons v l ih =>
    rw [List.foldl_cons]; apply ih
    by_cases h : (st.1.filter fun s ↦ pref v ≤ s.1 + 1).Nonempty
    · rw [parkStep_of_nonempty _ _ _ h]
      refine Finset.mem_erase.mpr ⟨fun hmin ↦ ?_, h0⟩
      have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      rw [← hmin, hpref v] at hmem; simp at hmem
    · rw [parkStep_of_not_nonempty _ _ _ h]; exact h0

/-- Exact looping number of the cycle graph `C_n`: `\xi(C_n) = 1` for all `n \ge 3`. -/
theorem loopingNumber_cycleGraph_eq_one {n : ℕ} (hn : 3 ≤ n) :
    loopingNumber (cycleGraph n) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hnz : NeZero (m + 3) := ⟨by omega⟩
  have hnot_pf : ¬ IsZeroParkingFunction (fun v ↦ (cycleGraph (m + 3)).degree v) := by
    intro hpf; have h0 := hpf ⟨0, by simp only [Fintype.card_fin]; omega⟩
    have hempty : (Finset.univ.filter fun v : Fin (m + 3) ↦
        (cycleGraph (m + 3)).degree v ≤ 0 + 1) = ∅ := by ext v; simp [cycleGraph_degree_three_le]
    rw [hempty, Finset.card_empty] at h0; omega
  have hge1 : 1 ≤ loopingNumber (cycleGraph (m + 3)) := by
    by_contra hlt
    have h0 : loopingNumber (cycleGraph (m + 3)) = 0 := by omega
    exact hnot_pf ((loopingNumber_eq_zero_iff (cycleGraph (m + 3))).mp h0)
  refine le_antisymm (loopingNumber_le_of_forall_trace fun t ↦ ?_) hge1
  refine LoopingTrace.loops_le_of_step Finset.univ_nonempty t fun hU hcard L hL t' ↦ ?_
  have h0mem : (0 : Fin (Fintype.card (Fin (m + 3)))) ∈
      (parkRound (cycleGraph (m + 3)) Finset.univ Finset.univ L).1 := by
    rw [parkRound_def, parkStream_def]
    exact foldl_parkStep_zero_mem (by simp) (m + 3)
      (inducedDeg (cycleGraph (m + 3)) Finset.univ)
      (fun v ↦ by rw [inducedDeg_univ, cycleGraph_degree_three_le]) L
      (Finset.univ, ∅, ∅) (Finset.mem_univ _)
  have hcliff_le : (parkRound (cycleGraph (m + 3)) Finset.univ Finset.univ L).2.2.card ≤ 1 := by
    by_contra hgt
    have hrem_ge2 : 2 ≤ (parkRound (cycleGraph (m + 3)) Finset.univ Finset.univ L).1.card := by
      rw [parkRound_rem_card_eq_cliffed (cycleGraph (m + 3)) hcard hL]; omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem h0mem]; omega :
      0 < ((parkRound (cycleGraph (m + 3)) Finset.univ Finset.univ L).1.erase 0).card)
    rw [Finset.mem_erase] at hs
    have hs_pos : 1 ≤ s.1 := by
      by_contra hs0; exact hs.1 (Fin.ext (by change s.1 = 0; omega))
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega :
      0 < (parkRound (cycleGraph (m + 3)) Finset.univ Finset.univ L).2.2.card)
    have hlt := parkStream_lt_of_mem_cliffed (inducedDeg (cycleGraph (m + 3)) Finset.univ)
      Finset.univ L hv hs.2
    rw [inducedDeg_univ, cycleGraph_degree_three_le] at hlt; omega
  rcases (parkRound (cycleGraph (m + 3)) Finset.univ Finset.univ L).2.2.eq_empty_or_nonempty with
    he | hne
  · rw [LoopingTrace.loops_step_of_eq_empty hU hcard L hL t' he]; exact Nat.zero_le 1
  · have hih := LoopingTrace.loops_le hne t'
    rw [LoopingTrace.loops_step_of_nonempty hU hcard L hL t' hne]; omega

private lemma isZeroParkingFunction_pathGraph_degree (n : ℕ) [NeZero n] :
    IsZeroParkingFunction (fun v ↦ (pathGraph n).degree v) := by
  have hdeg_le : ∀ v : Fin n, (pathGraph n).degree v ≤ 2 := fun v ↦ by
    have hsub : (pathGraph n).neighborFinset v ⊆
        Finset.univ.filter (fun w : Fin n ↦ w.1 = v.1 + 1) ∪
          Finset.univ.filter (fun w : Fin n ↦ w.1 + 1 = v.1) := fun w hw ↦ by
      rw [mem_neighborFinset, pathGraph_adj] at hw
      rcases hw with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 : (Finset.univ.filter fun w : Fin n ↦ w.1 = v.1 + 1).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext (by simp at ha hb; omega)
    have h2 : (Finset.univ.filter fun w : Fin n ↦ w.1 + 1 = v.1).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext (by simp at ha hb; omega)
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
  have hdeg0 : (pathGraph n).degree ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ ≤ 1 := by
    have hsub : (pathGraph n).neighborFinset ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ ⊆
        Finset.univ.filter (fun w : Fin n ↦ w.1 = 1) := fun w hw ↦ by
      rw [mem_neighborFinset, pathGraph_adj] at hw; simp only [zero_add] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have h1 : (Finset.univ.filter fun w : Fin n ↦ w.1 = 1).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext (by simp at ha hb; omega)
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans h1
  intro j
  by_cases hj : j.1 = 0
  · rw [hj]; exact Finset.card_pos.mpr ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg0⟩⟩
  · have heq : (Finset.univ.filter fun v : Fin n ↦ (pathGraph n).degree v ≤ j.1 + 1) =
        Finset.univ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hdeg_le v).trans (by omega)
    rw [heq, Finset.card_univ]; exact j.isLt

/-- Exact looping number of the path graph `P_n`: `\xi(P_n) = 0` for all `n \ge 1`. -/
theorem loopingNumber_pathGraph_eq_zero {n : ℕ} [NeZero n] :
    loopingNumber (pathGraph n) = 0 :=
  (loopingNumber_eq_zero_iff (pathGraph n)).mpr (isZeroParkingFunction_pathGraph_degree n)

/-- Decidable adjacency for an indexed disjoint union of simple graphs. -/
scoped instance instDecidableRelDisjointUnionAdj {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (disjointUnion G).Adj :=
  fun ⟨i, u⟩ ⟨j, v⟩ ↦
    if h : i = j then decidable_of_iff' ((G i).Adj u (h ▸ v)) (by cases h; simp)
    else isFalse (by simp [h])

/-- The looping number of a nonempty finite disjoint union of nonempty path graphs equals the
looping number of the single path graph on the sum of their vertex counts. -/
theorem loopingNumber_disjointUnion_pathGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (n : ι → ℕ) [∀ i, NeZero (n i)] :
    loopingNumber (disjointUnion fun i ↦ pathGraph (n i)) =
      loopingNumber (pathGraph (∑ i, n i)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsum_ne : ∑ i, n i ≠ 0 := by
    have hpos : 0 < n i₀ := Nat.pos_of_ne_zero (NeZero.ne (n i₀))
    have hle : n i₀ ≤ ∑ i, n i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  have hnz : NeZero (∑ i, n i) := ⟨hsum_ne⟩
  have hne : Nonempty (Σ i, Fin (n i)) :=
    ⟨⟨i₀, ⟨0, Nat.pos_of_ne_zero (NeZero.ne (n i₀))⟩⟩⟩
  have hdeg_eq : (fun x : Σ i, Fin (n i) ↦ (disjointUnion fun i ↦ pathGraph (n i)).degree x) =
      fun x : Σ i, Fin (n i) ↦ (pathGraph (n x.1)).degree x.2 := by
    funext ⟨i, u⟩
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun x _ ↦ (⟨i, x⟩ : Σ j, Fin (n j))) ?_ ?_ ?_
    · intro w hw; rw [mem_neighborFinset] at hw ⊢
      exact (disjointUnion_adj_mk_mk (fun j ↦ pathGraph (n j)) i u w).mpr hw
    · intro w₁ _ w₂ _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    · rintro ⟨j, w⟩ hw; rw [mem_neighborFinset, disjointUnion_adj] at hw
      obtain ⟨hji, hadj⟩ := hw; cases hji
      exact ⟨w, by rw [mem_neighborFinset]; exact hadj, rfl⟩
  have hpf : IsZeroParkingFunction
      (fun x : Σ i, Fin (n i) ↦ (disjointUnion fun i ↦ pathGraph (n i)).degree x) := by
    rw [hdeg_eq]
    exact isZeroParkingFunction_sigma fun i ↦ isZeroParkingFunction_pathGraph_degree (n i)
  rw [(loopingNumber_eq_zero_iff _).mpr hpf, loopingNumber_pathGraph_eq_zero]

end ExactValues

/-! ### 4. Theorem 2.14 Counterexamples and Repaired Join Bound -/

section JoinCounterexamples

private lemma inducedDeg_join_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (U₁ : Finset V₁) (U₂ : Finset V₂) (u : V₁) :
    inducedDeg (G₁.join G₂) (U₁.disjSum U₂) (.inl u) = inducedDeg G₁ U₁ u + U₂.card := by
  classical
  rw [inducedDeg_def, inducedDeg_def]
  have heq : (U₁.disjSum U₂).filter (fun w ↦ (G₁.join G₂).Adj (.inl u) w) =
      (U₁.filter fun w ↦ G₁.Adj u w).disjSum U₂ := by ext (w | w) <;> simp
  rw [heq, Finset.card_disjSum]

private lemma inducedDeg_join_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (U₁ : Finset V₁) (U₂ : Finset V₂) (w : V₂) :
    inducedDeg (G₁.join G₂) (U₁.disjSum U₂) (.inr w) = inducedDeg G₂ U₂ w + U₁.card := by
  classical
  rw [inducedDeg_def, inducedDeg_def]
  have heq : (U₁.disjSum U₂).filter (fun u ↦ (G₁.join G₂).Adj (.inr w) u) =
      U₁.disjSum (U₂.filter fun u ↦ G₂.Adj w u) := by ext (u | u) <;> simp
  rw [heq, Finset.card_disjSum, add_comm]

private lemma perm_disjSum_of_nodup {V₁ V₂ : Type*} {L : List (V₁ ⊕ V₂)}
    {U₁ : Finset V₁} {U₂ : Finset V₂} (hL : L.Nodup)
    (h1 : ∀ u : V₁, Sum.inl u ∈ L ↔ u ∈ U₁) (h2 : ∀ w : V₂, Sum.inr w ∈ L ↔ w ∈ U₂) :
    L.Perm (U₁.disjSum U₂).toList := by
  refine (List.perm_ext_iff_of_nodup hL (Finset.nodup_toList _)).mpr ?_
  rintro (u | w) <;> simp [h1, h2]

private lemma list_toFinset_eq_disjSum {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (B : List (V₁ ⊕ V₂)) (U₁ : Finset V₁) (U₂ : Finset V₂)
    (h1 : ∀ u : V₁, Sum.inl u ∈ B ↔ u ∈ U₁) (h2 : ∀ w : V₂, Sum.inr w ∈ B ↔ w ∈ U₂) :
    B.toFinset = U₁.disjSum U₂ := by
  ext (u | w) <;> simp [h1, h2]

/-- Counterexample showing that the complete join of two connected graphs whose degree sequences
are zero-allowed parking functions need not have looping number at most `1`: `pathGraph 4` is
connected and `IsZeroParkingFunction (fun v ↦ (pathGraph 4).degree v)`, yet
`2 ≤ loopingNumber ((pathGraph 4).join (pathGraph 4))`. -/
theorem theorem_2_14_a_counterexample :
    (pathGraph 4).Connected ∧
      IsZeroParkingFunction (fun v ↦ (pathGraph 4).degree v) ∧
      2 ≤ loopingNumber ((pathGraph 4).join (pathGraph 4)) := by
  refine ⟨connected_pathGraph.mpr (by decide), isZeroParkingFunction_pathGraph_degree 4, ?_⟩
  let P := pathGraph 4; let G := P.join P
  let N := Fintype.card (Fin 4 ⊕ Fin 4); have hN : N = 8 := by decide
  let U₀L : Finset (Fin 4) := Finset.univ; let U₁L : Finset (Fin 4) := {1, 2}
  let U₀ := U₀L.disjSum U₀L; let U₁ := U₁L.disjSum U₁L
  let U₂ := (∅ : Finset (Fin 4)).disjSum U₁L
  let A₀ : List (Fin 4 ⊕ Fin 4) := [.inl 0, .inl 3, .inr 0, .inr 3]
  let B₀ : List (Fin 4 ⊕ Fin 4) := [.inl 1, .inl 2, .inr 1, .inr 2]
  let A₁ : List (Fin 4 ⊕ Fin 4) := [.inl 1, .inl 2]
  let B₁ : List (Fin 4 ⊕ Fin 4) := [.inr 1, .inr 2]
  let A₂ : List (Fin 4 ⊕ Fin 4) := [.inr 1, .inr 2]
  have hU₀_univ : U₀ = Finset.univ := by ext (x | x) <;> simp [U₀, U₀L]
  have hP0 : inducedDeg P U₀L 0 = 1 := by decide
  have hP3 : inducedDeg P U₀L 3 = 1 := by decide
  have hP1 : inducedDeg P U₀L 1 = 2 := by decide
  have hP2 : inducedDeg P U₀L 2 = 2 := by decide
  have hQ1 : inducedDeg P U₁L 1 = 1 := by decide
  have hQ2 : inducedDeg P U₁L 2 = 1 := by decide
  have hc0 : U₀L.card = 4 := by decide
  have hc1 : U₁L.card = 2 := by decide
  have hr₀ : (parkRound G U₀ (prefixSlots N 8) (A₀ ++ B₀)).1 = prefixSlots N 4 ∧
      (parkRound G U₀ (prefixSlots N 8) (A₀ ++ B₀)).2.2 = U₁ := by
    have h := parkRound_staircase G U₀ 4 8 (by omega) A₀ B₀ (by decide)
      (fun i ↦ by
        fin_cases i
        · dsimp [A₀]; rw [inducedDeg_join_inl, hP0, hc0]; omega
        · dsimp [A₀]; rw [inducedDeg_join_inl, hP3, hc0]; omega
        · dsimp [A₀]; rw [inducedDeg_join_inr, hP0, hc0]; omega
        · dsimp [A₀]; rw [inducedDeg_join_inr, hP3, hc0]; omega)
      (fun w hw ↦ by
        rcases List.mem_cons.mp hw with rfl | hw; · rw [inducedDeg_join_inl, hP1, hc0]; omega
        rcases List.mem_cons.mp hw with rfl | hw; · rw [inducedDeg_join_inl, hP2, hc0]; omega
        rcases List.mem_cons.mp hw with rfl | hw; · rw [inducedDeg_join_inr, hP1, hc0]; omega
        rcases List.mem_cons.mp hw with rfl | hw; · rw [inducedDeg_join_inr, hP2, hc0]; omega
        cases hw)
    have hB : B₀.toFinset = U₁ := list_toFinset_eq_disjSum B₀ U₁L U₁L
      (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
    exact ⟨h.1, by rw [h.2, hB]⟩
  have hr₁ : (parkRound G U₁ (prefixSlots N 4) (A₁ ++ B₁)).1 = prefixSlots N 2 ∧
      (parkRound G U₁ (prefixSlots N 4) (A₁ ++ B₁)).2.2 = U₂ := by
    have h := parkRound_staircase G U₁ 2 4 (by omega) A₁ B₁ (by decide)
      (fun i ↦ by
        fin_cases i
        · dsimp [A₁]; rw [inducedDeg_join_inl, hQ1, hc1]; omega
        · dsimp [A₁]; rw [inducedDeg_join_inl, hQ2, hc1]; omega)
      (fun w hw ↦ by
        rcases List.mem_cons.mp hw with rfl | hw; · rw [inducedDeg_join_inr, hQ1, hc1]; omega
        rcases List.mem_cons.mp hw with rfl | hw; · rw [inducedDeg_join_inr, hQ2, hc1]; omega
        cases hw)
    have hB : B₁.toFinset = U₂ := list_toFinset_eq_disjSum B₁ ∅ U₁L
      (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
    exact ⟨h.1, by rw [h.2, hB]⟩
  have hr₂ : (parkRound G U₂ (prefixSlots N 2) (A₂ ++ [])).1 = prefixSlots N 0 ∧
      (parkRound G U₂ (prefixSlots N 2) (A₂ ++ [])).2.2 = ∅ := by
    have h := parkRound_staircase G U₂ 0 2 (by omega) A₂ [] (by decide)
      (fun i ↦ by
        fin_cases i
        · dsimp [A₂]; rw [inducedDeg_join_inr, hQ1]; simp
        · dsimp [A₂]; rw [inducedDeg_join_inr, hQ2]; simp)
      (fun _ hw ↦ nomatch hw)
    exact ⟨h.1, by rw [h.2]; simp⟩
  have hperm₀ : (A₀ ++ B₀).Perm U₀.toList := perm_disjSum_of_nodup (by decide)
    (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
  have hperm₁ : (A₁ ++ B₁).Perm U₁.toList := perm_disjSum_of_nodup (by decide)
    (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
  have hperm₂ : (A₂ ++ []).Perm U₂.toList := perm_disjSum_of_nodup (by decide)
    (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
  have hS₀ : prefixSlots N 8 = Finset.univ := by rw [← hN]; exact prefixSlots_self N
  have hS₃ : prefixSlots N 0 = ∅ := by ext s; simp [prefixSlots]
  let t₂ : LoopingTrace G U₂ (prefixSlots N 2) := .step (by decide)
    (by rw [card_prefixSlots (by omega)]; decide) (A₂ ++ []) hperm₂
    (loopingTraceCast hr₂.2.symm (hr₂.1.trans hS₃).symm .done)
  let t₁ : LoopingTrace G U₁ (prefixSlots N 4) := .step (by decide)
    (by rw [card_prefixSlots (by omega)]; decide) (A₁ ++ B₁) hperm₁
    (loopingTraceCast hr₁.2.symm hr₁.1.symm t₂)
  let t₀ : LoopingTrace G Finset.univ Finset.univ := loopingTraceCast hU₀_univ hS₀
    (.step (by decide) (by rw [card_prefixSlots (by omega)]; decide) (A₀ ++ B₀) hperm₀
      (loopingTraceCast hr₀.2.symm hr₀.1.symm t₁))
  have hlen : t₀.loops = 2 := by simp [t₀, t₁, t₂, LoopingTrace.loops_def, length_loopingTraceCast]
  exact hlen ▸ le_loopingNumber_of_trace t₀

private def finInterval (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ a ≤ x.1 ∧ x.1 ≤ b

private def finListRange (n a b : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun x : Fin n ↦ decide (a ≤ x.1 ∧ x.1 ≤ b)

private lemma mem_finListRange {n a b : ℕ} {x : Fin n} :
    x ∈ finListRange n a b ↔ a ≤ x.1 ∧ x.1 ≤ b := by simp [finListRange]

private lemma card_finInterval {n a b : ℕ} (hb : b < n) :
    (finInterval n a b).card = b + 1 - a := by
  rw [← Nat.card_Ico a (b + 1)]
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2.1,
      Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2.2⟩) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (Nat.succ_le_of_lt hb)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1,
        Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2⟩, rfl⟩)


/-- Counterexample showing that the looping number of a complete join `G₁.join G₂` can exceed
`loopingNumber G₁ + loopingNumber G₂ + 1`: `cycleGraph 20` is connected, its degree sequence is not
a zero-allowed parking function, and `loopingNumber (cycleGraph 20) = 1`, yet
`4 ≤ loopingNumber ((cycleGraph 20).join (cycleGraph 20))`. -/
theorem theorem_2_14_b_counterexample :
    (cycleGraph 20).Connected ∧
      ¬ IsZeroParkingFunction (fun v ↦ (cycleGraph 20).degree v) ∧
      loopingNumber (cycleGraph 20) = 1 ∧
      4 ≤ loopingNumber ((cycleGraph 20).join (cycleGraph 20)) := by
  have hnot_pf : ¬ IsZeroParkingFunction (fun v ↦ (cycleGraph 20).degree v) := fun hpf ↦ by
    have h0 := (loopingNumber_eq_zero_iff (cycleGraph 20)).mpr hpf
    have h1 := loopingNumber_cycleGraph_eq_one (n := 20) (by decide); omega
  refine ⟨⟨preconnected_cycleGraph⟩, hnot_pf, loopingNumber_cycleGraph_eq_one (by decide), ?_⟩
  let C := cycleGraph 20; let G := C.join C
  let N := Fintype.card (Fin 20 ⊕ Fin 20); have hN : N = 40 := by decide
  let U₀L : Finset (Fin 20) := Finset.univ; let U₀R : Finset (Fin 20) := Finset.univ
  let U₁L := finInterval 20 10 19; let U₁R := finInterval 20 9 19
  let U₂L := finInterval 20 16 19; let U₂R := finInterval 20 14 19
  let U₃L := finInterval 20 18 19; let U₃R := finInterval 20 18 19
  let U₄L : Finset (Fin 20) := ∅; let U₄R := finInterval 20 18 19
  let U₀ := U₀L.disjSum U₀R; let U₁ := U₁L.disjSum U₁R; let U₂ := U₂L.disjSum U₂R
  let U₃ := U₃L.disjSum U₃R; let U₄ := U₄L.disjSum U₄R
  have hU₀_univ : U₀ = Finset.univ := by ext (x | x) <;> simp [U₀, U₀L, U₀R]
  let A₀ := (finListRange 20 0 9).map Sum.inl ++ (finListRange 20 0 8).map Sum.inr
  let B₀ := (finListRange 20 10 19).map Sum.inl ++ (finListRange 20 9 19).map Sum.inr
  let A₁ : List (Fin 20 ⊕ Fin 20) := [.inr 9, .inl 10, .inr 10, .inr 11, .inr 12, .inr 13,
    .inl 11, .inl 12, .inl 13, .inl 14, .inl 15]
  let B₁ := (finListRange 20 16 19).map Sum.inl ++ (finListRange 20 14 19).map Sum.inr
  let A₂ : List (Fin 20 ⊕ Fin 20) := [.inr 14, .inr 15, .inr 16, .inr 17, .inl 16, .inl 17]
  let B₂ : List (Fin 20 ⊕ Fin 20) := [.inl 18, .inl 19, .inr 18, .inr 19]
  let A₃ : List (Fin 20 ⊕ Fin 20) := [.inl 18, .inl 19]
  let B₃ : List (Fin 20 ⊕ Fin 20) := [.inr 18, .inr 19]
  let A₄ : List (Fin 20 ⊕ Fin 20) := [.inr 18, .inr 19]
  have hdeg₀ : ∀ u : Fin 20, inducedDeg C U₀L u = 2 ∧ inducedDeg C U₀R u = 2 := by decide
  have hc₁L : U₁L.card = 10 := by
    simpa [U₁L] using card_finInterval (n := 20) (a := 10) (b := 19) (by decide)
  have hc₁R : U₁R.card = 11 := by
    simpa [U₁R] using card_finInterval (n := 20) (a := 9) (b := 19) (by decide)
  have hc₂L : U₂L.card = 4 := by
    simpa [U₂L] using card_finInterval (n := 20) (a := 16) (b := 19) (by decide)
  have hc₂R : U₂R.card = 6 := by
    simpa [U₂R] using card_finInterval (n := 20) (a := 14) (b := 19) (by decide)
  have hc₃L : U₃L.card = 2 := by
    simpa [U₃L] using card_finInterval (n := 20) (a := 18) (b := 19) (by decide)
  have hc₃R : U₃R.card = 2 := by
    simpa [U₃R] using card_finInterval (n := 20) (a := 18) (b := 19) (by decide)
  have hr₀ : (parkRound G U₀ (prefixSlots N 40) (A₀ ++ B₀)).1 = prefixSlots N 21 ∧
      (parkRound G U₀ (prefixSlots N 40) (A₀ ++ B₀)).2.2 = U₁ := by
    have hst := parkRound_staircase G U₀ 21 40 (by omega) A₀ B₀ (by decide)
      (fun i ↦ by
        rcases hmem : A₀[i.1] with u | w
        · rw [inducedDeg_join_inl, (hdeg₀ u).1]; simp [U₀R]
        · rw [inducedDeg_join_inr, (hdeg₀ w).2]; simp [U₀L])
      (fun x _ ↦ by
        rcases x with u | w
        · rw [inducedDeg_join_inl, (hdeg₀ u).1]; simp [U₀R]
        · rw [inducedDeg_join_inr, (hdeg₀ w).2]; simp [U₀L])
    have hB := list_toFinset_eq_disjSum B₀ U₁L U₁R
      (fun u ↦ by simp [B₀, U₁L, finInterval, mem_finListRange])
      (fun w ↦ by simp [B₀, U₁R, finInterval, mem_finListRange])
    exact ⟨hst.1, by rw [hst.2, hB]⟩
  have hdeg₁L_lb : ∀ u ∈ U₁L, 1 ≤ inducedDeg C U₁L u := by decide
  have hdeg₁L_ub : ∀ u, inducedDeg C U₁L u ≤ 2 := by decide
  have hdeg₁R_lb : ∀ w ∈ U₁R, 1 ≤ inducedDeg C U₁R w := by decide
  have hdeg₁R_ub : ∀ w, inducedDeg C U₁R w ≤ 2 := by decide
  have hr₁ : (parkRound G U₁ (prefixSlots N 21) (A₁ ++ B₁)).1 = prefixSlots N 10 ∧
      (parkRound G U₁ (prefixSlots N 21) (A₁ ++ B₁)).2.2 = U₂ := by
    have hst := parkRound_staircase G U₁ 10 21 (by omega) A₁ B₁ (by decide)
      (fun i ↦ by
        rcases i with ⟨i, hi⟩
        rcases Nat.eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
        · dsimp [A₁]; rw [inducedDeg_join_inr, show inducedDeg C U₁R 9 = 1 by decide, hc₁L]; omega
        rcases Nat.eq_or_lt_of_le hi0 with rfl | hi1
        · dsimp [A₁]; rw [inducedDeg_join_inl, show inducedDeg C U₁L 10 = 1 by decide, hc₁R]; omega
        rcases hmem : A₁[i] with u | w
        · rw [inducedDeg_join_inl, hc₁R]
          have hall : ∀ x ∈ A₁, ∀ a : Fin 20, x = .inl a → a ∈ U₁L := by decide
          have h1 := hdeg₁L_lb u (hall _ (hmem ▸ List.getElem_mem hi) u rfl)
          have h2 := hdeg₁L_ub u; dsimp only; omega
        · rw [inducedDeg_join_inr, hc₁L]
          have hall : ∀ x ∈ A₁, ∀ a : Fin 20, x = .inr a → a ∈ U₁R := by decide
          have h1 := hdeg₁R_lb w (hall _ (hmem ▸ List.getElem_mem hi) w rfl)
          have h2 := hdeg₁R_ub w; dsimp only; omega)
      (fun x hx ↦ by
        rcases x with u | w
        · rw [inducedDeg_join_inl, hc₁R]; omega
        · rw [inducedDeg_join_inr, hc₁L]
          have hw : w ∈ U₁R := by
            simp only [B₁, List.mem_append, List.mem_map, mem_finListRange] at hx
            rcases hx with ⟨_, _, h⟩ | ⟨b, hb, hb'⟩
            · exact absurd h Sum.inl_ne_inr
            · rw [← Sum.inr.inj hb']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hb.2⟩
          exact Nat.lt_add_of_pos_left (hdeg₁R_lb w hw))
    have hB := list_toFinset_eq_disjSum B₁ U₂L U₂R
      (fun u ↦ by simp [B₁, U₂L, finInterval, mem_finListRange])
      (fun w ↦ by simp [B₁, U₂R, finInterval, mem_finListRange])
    exact ⟨hst.1, by rw [hst.2, hB]⟩
  have hdeg₂R_lb : ∀ w ∈ U₂R, 1 ≤ inducedDeg C U₂R w := by decide
  have hr₂ : (parkRound G U₂ (prefixSlots N 10) (A₂ ++ B₂)).1 = prefixSlots N 4 ∧
      (parkRound G U₂ (prefixSlots N 10) (A₂ ++ B₂)).2.2 = U₃ := by
    have hst := parkRound_staircase G U₂ 4 10 (by omega) A₂ B₂ (by decide)
      (fun i ↦ by
        fin_cases i
        · dsimp [A₂]; rw [inducedDeg_join_inr, show inducedDeg C U₂R 14 = 1 by decide, hc₂L]; omega
        · dsimp [A₂]; rw [inducedDeg_join_inr, show inducedDeg C U₂R 15 = 2 by decide, hc₂L]; omega
        · dsimp [A₂]; rw [inducedDeg_join_inr, show inducedDeg C U₂R 16 = 2 by decide, hc₂L]; omega
        · dsimp [A₂]; rw [inducedDeg_join_inr, show inducedDeg C U₂R 17 = 2 by decide, hc₂L]; omega
        · dsimp [A₂]; rw [inducedDeg_join_inl, show inducedDeg C U₂L 16 = 1 by decide, hc₂R]; omega
        · dsimp [A₂]; rw [inducedDeg_join_inl, show inducedDeg C U₂L 17 = 2 by decide, hc₂R]; omega)
      (fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx; · rw [inducedDeg_join_inl, hc₂R]; omega
        rcases List.mem_cons.mp hx with rfl | hx; · rw [inducedDeg_join_inl, hc₂R]; omega
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [inducedDeg_join_inr, hc₂L]; exact Nat.lt_add_of_pos_left (hdeg₂R_lb 18 (by decide))
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [inducedDeg_join_inr, hc₂L]; exact Nat.lt_add_of_pos_left (hdeg₂R_lb 19 (by decide))
        cases hx)
    have hB := list_toFinset_eq_disjSum B₂ U₃L U₃R
      (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
    exact ⟨hst.1, by rw [hst.2, hB]⟩
  have hr₃ : (parkRound G U₃ (prefixSlots N 4) (A₃ ++ B₃)).1 = prefixSlots N 2 ∧
      (parkRound G U₃ (prefixSlots N 4) (A₃ ++ B₃)).2.2 = U₄ := by
    have hst := parkRound_staircase G U₃ 2 4 (by omega) A₃ B₃ (by decide)
      (fun i ↦ by
        fin_cases i
        · dsimp [A₃]; rw [inducedDeg_join_inl, show inducedDeg C U₃L 18 = 1 by decide, hc₃R]; omega
        · dsimp [A₃]; rw [inducedDeg_join_inl, show inducedDeg C U₃L 19 = 1 by decide, hc₃R]; omega)
      (fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [inducedDeg_join_inr, hc₃L, show inducedDeg C U₃R 18 = 1 by decide]; omega
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [inducedDeg_join_inr, hc₃L, show inducedDeg C U₃R 19 = 1 by decide]; omega
        cases hx)
    have hB := list_toFinset_eq_disjSum B₃ U₄L U₄R
      (fun u ↦ by simp [B₃, U₄L]) (fun w ↦ by fin_cases w <;> decide)
    exact ⟨hst.1, by rw [hst.2, hB]⟩
  have hr₄ : (parkRound G U₄ (prefixSlots N 2) (A₄ ++ [])).1 = prefixSlots N 0 ∧
      (parkRound G U₄ (prefixSlots N 2) (A₄ ++ [])).2.2 = ∅ := by
    have hst := parkRound_staircase G U₄ 0 2 (by omega) A₄ [] (by decide)
      (fun i ↦ by
        fin_cases i
        · dsimp [A₄]; rw [inducedDeg_join_inr, show inducedDeg C U₄R 18 = 1 by decide]; simp [U₄L]
        · dsimp [A₄]; rw [inducedDeg_join_inr, show inducedDeg C U₄R 19 = 1 by decide]; simp [U₄L])
      (fun _ hw ↦ nomatch hw)
    exact ⟨hst.1, by rw [hst.2]; simp⟩
  have hperm₀ : (A₀ ++ B₀).Perm U₀.toList := perm_disjSum_of_nodup (by decide)
    (fun u ↦ by simp [A₀, B₀, mem_finListRange, U₀L]; omega)
    (fun w ↦ by simp [A₀, B₀, mem_finListRange, U₀R]; omega)
  have hperm₁ : (A₁ ++ B₁).Perm U₁.toList := perm_disjSum_of_nodup (by decide)
    (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
  have hperm₂ : (A₂ ++ B₂).Perm U₂.toList := perm_disjSum_of_nodup (by decide)
    (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
  have hperm₃ : (A₃ ++ B₃).Perm U₃.toList := perm_disjSum_of_nodup (by decide)
    (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
  have hperm₄ : (A₄ ++ []).Perm U₄.toList := perm_disjSum_of_nodup (by decide)
    (fun u ↦ by fin_cases u <;> decide) (fun w ↦ by fin_cases w <;> decide)
  have hU₀_card : (prefixSlots N 40).card = U₀.card := by
    rw [card_prefixSlots (by omega), hU₀_univ]; simp
  have hU₁_card : (prefixSlots N 21).card = U₁.card := by
    rw [card_prefixSlots (by omega), Finset.card_disjSum, hc₁L, hc₁R]
  have hU₂_card : (prefixSlots N 10).card = U₂.card := by
    rw [card_prefixSlots (by omega), Finset.card_disjSum, hc₂L, hc₂R]
  have hU₃_card : (prefixSlots N 4).card = U₃.card := by
    rw [card_prefixSlots (by omega), Finset.card_disjSum, hc₃L]
  have hU₄_card : (prefixSlots N 2).card = U₄.card := by
    rw [card_prefixSlots (by omega), Finset.card_disjSum]
    simpa [U₄L, U₄R] using (card_finInterval (n := 20) (a := 18) (b := 19) (by decide)).symm
  have hS₀ : prefixSlots N 40 = Finset.univ := by rw [← hN]; exact prefixSlots_self N
  have hS₅ : prefixSlots N 0 = ∅ := by ext s; simp [prefixSlots]
  have hne₄ : U₄.Nonempty := ⟨.inr 18, Finset.inr_mem_disjSum.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)⟩
  have hne₃ : U₃.Nonempty := ⟨.inl 18, Finset.inl_mem_disjSum.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)⟩
  have hne₂ : U₂.Nonempty := ⟨.inl 16, Finset.inl_mem_disjSum.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)⟩
  have hne₁ : U₁.Nonempty := ⟨.inl 10, Finset.inl_mem_disjSum.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)⟩
  have hne₀ : U₀.Nonempty := ⟨.inl 0, Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)⟩
  let t₄ : LoopingTrace G U₄ (prefixSlots N 2) := .step hne₄ hU₄_card
    (A₄ ++ []) hperm₄ (loopingTraceCast hr₄.2.symm (hr₄.1.trans hS₅).symm .done)
  let t₃ : LoopingTrace G U₃ (prefixSlots N 4) := .step hne₃ hU₃_card
    (A₃ ++ B₃) hperm₃ (loopingTraceCast hr₃.2.symm hr₃.1.symm t₄)
  let t₂ : LoopingTrace G U₂ (prefixSlots N 10) := .step hne₂ hU₂_card
    (A₂ ++ B₂) hperm₂ (loopingTraceCast hr₂.2.symm hr₂.1.symm t₃)
  let t₁ : LoopingTrace G U₁ (prefixSlots N 21) := .step hne₁ hU₁_card
    (A₁ ++ B₁) hperm₁ (loopingTraceCast hr₁.2.symm hr₁.1.symm t₂)
  let t₀ : LoopingTrace G Finset.univ Finset.univ := loopingTraceCast hU₀_univ hS₀
    (.step hne₀ hU₀_card (A₀ ++ B₀) hperm₀
      (loopingTraceCast hr₀.2.symm hr₀.1.symm t₁))
  have hloops : t₀.loops = 4 := by
    simp [t₀, t₁, t₂, t₃, t₄, LoopingTrace.loops_def, length_loopingTraceCast]
  exact hloops ▸ le_loopingNumber_of_trace t₀

/-- Sharp general upper bound for the looping number of a complete graph join:
`\xi(G_1 + G_2) \le \lfloor (|V_1| + |V_2| - 1) / 2 \rfloor`. -/
theorem loopingNumber_join_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] :
    loopingNumber (G₁.join G₂) ≤ (Fintype.card V₁ + Fintype.card V₂ - 1) / 2 := by
  simpa [Fintype.card_sum] using (loopingNumber_le (G₁.join G₂)).2

end JoinCounterexamples

end SimpleGraph

end Papers.arxiv_1409_4163
