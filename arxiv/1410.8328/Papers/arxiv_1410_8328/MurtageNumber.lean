module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok and Susanth C, "Contemplating some
   invariants of the Jaco Graph, $J_n(1), n \in \Bbb N$", arXiv:1410.8328 (v1),
   https://arxiv.org/abs/1410.8328. Original paper copyright (c) 2014 Johan Kok and Susanth C,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Domination Stability, Bondage Number, and the Murtage Number

This module formalizes domination stability (`domMinusStability`, `domPlusStability`,
`domStability`), the bondage number (`bondageNumber`), the murtage number (`murtageNumber`),
the uncovered-vertex characterization of the murtage number, and the equality
$m(G) = \gamma^-(G)$ for $m(G) \ge 1$ from Section 1 and Subsection 2.3 of Johan Kok and
Susanth C, *"Contemplating some invariants of the Jaco Graph, $J_n(1), n \in \mathbb{N}$"*,
`arXiv:1410.8328v1` (`main.tex`, line 55, line 94, lines 98–101,
and lines 117–125).

## Main declarations

- **Domination monotonicity, stability, and bondage**:
  `Papers.arxiv_1410_8328.dominationNumber_anti`,
  `Papers.arxiv_1410_8328.dominationNumber_sup_edge_le`,
  `Papers.arxiv_1410_8328.dominationNumber_induce_lt_and_gt_witness`,
  `Papers.arxiv_1410_8328.domMinusStability`,
  `Papers.arxiv_1410_8328.exists_finset_card_eq_domMinusStability`,
  `Papers.arxiv_1410_8328.one_le_domMinusStability`,
  `Papers.arxiv_1410_8328.domPlusStability`,
  `Papers.arxiv_1410_8328.domStability`,
  `Papers.arxiv_1410_8328.domStability_le_domMinusStability`,
  `Papers.arxiv_1410_8328.bondageNumber`,
  `Papers.arxiv_1410_8328.bondageNumber_eq_sInf_deleteEdges`,
  `Papers.arxiv_1410_8328.exists_le_ncard_sdiff_eq_bondageNumber`,
  `Papers.arxiv_1410_8328.one_le_bondageNumber_of_edgeSet_nonempty`.
- **Murtage number, uncovered-vertex formula, and minus-stability identity**:
  `Papers.arxiv_1410_8328.murtageNumber`,
  `Papers.arxiv_1410_8328.exists_ge_ncard_sdiff_eq_murtageNumber`,
  `Papers.arxiv_1410_8328.murtageNumber_eq_zero_iff_le_one`,
  `Papers.arxiv_1410_8328.murtageNumber_eq_zero_iff`,
  `Papers.arxiv_1410_8328.one_le_murtageNumber_iff`,
  `Papers.arxiv_1410_8328.exists_finset_card_sub_one_uncovered_eq_murtageNumber`,
  `Papers.arxiv_1410_8328.murtageNumber_eq_sInf_uncovered`,
  `Papers.arxiv_1410_8328.murtageNumber_eq_of_iso`,
  `Papers.arxiv_1410_8328.murtageNumber_le_of_le_of_dominationNumber_eq`,
  `Papers.arxiv_1410_8328.murtageNumber_eq_domMinusStability`.

## Source correspondence

- `main.tex` (`arXiv:1410.8328v1`):
  - Section 1, line 55 (domination under vertex/edge removal, $\gamma^-$, $\gamma^+$, $\gamma^0$,
    and bondage number $b(G)$): `Papers.arxiv_1410_8328.dominationNumber_anti`,
    `Papers.arxiv_1410_8328.dominationNumber_induce_lt_and_gt_witness`,
    `Papers.arxiv_1410_8328.domMinusStability`, `Papers.arxiv_1410_8328.domPlusStability`,
    `Papers.arxiv_1410_8328.domStability`, `Papers.arxiv_1410_8328.bondageNumber`.
  - Subsection 2.3, line 94 and Definition 2.1, lines 98–101 ($m(G)$ and
    $m(G) = 0 \iff \gamma(G) = 1$):
    `Papers.arxiv_1410_8328.dominationNumber_sup_edge_le`,
    `Papers.arxiv_1410_8328.murtageNumber`,
    `Papers.arxiv_1410_8328.murtageNumber_eq_zero_iff`.
  - Subsection 2.3, Proposition 2.5, lines 117–125 ($m(G) = \gamma^-(G)$ for $m(G) \ge 1$):
    `Papers.arxiv_1410_8328.murtageNumber_eq_domMinusStability`.

## Formalization notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_1410_8328

open SimpleGraph

/-! ### 1. Monotonicity, Domination Stability, and Bondage Number -/

section StabilityAndBondage

variable {V : Type*}

/-- Spanning monotonicity of the domination number: removing edges from a finite graph can only
increase or preserve $\gamma$. -/
theorem dominationNumber_anti [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    H.dominationNumber ≤ G.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  exact (H.dominationNumber_le_of_isDominatingSet (hS.of_le h)).trans_eq hcard

/-- Adding a single edge between `u` and `v` cannot increase the domination number. -/
theorem dominationNumber_sup_edge_le [Fintype V] (G : SimpleGraph V) (u v : V) :
    (G ⊔ edge u v).dominationNumber ≤ G.dominationNumber :=
  dominationNumber_anti le_sup_left

private lemma exists_mem_eq_of_card_le_one {α : Type*} {D : Finset α} (hle : D.card ≤ 1)
    (hne : D.Nonempty) : ∃ v, D = {v} := by
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨⟨v, hv⟩, fun x hx ↦ Finset.card_le_one.mp hle x hx v hv⟩⟩

/-- Induced-subgraph domination numbers can be either strictly smaller or strictly larger than the
domination number of the ambient graph: deleting `{0, 1}` from $P_4$ strictly decreases $\gamma$,
while deleting the center `{1}` from $P_3$ strictly increases $\gamma$. -/
theorem dominationNumber_induce_lt_and_gt_witness :
    ((pathGraph 4).induce ((Finset.univ \ ({0, 1} : Finset (Fin 4)) : Finset (Fin 4)) :
      Set (Fin 4))).dominationNumber < (pathGraph 4).dominationNumber ∧
    (pathGraph 3).dominationNumber <
      ((pathGraph 3).induce ((Finset.univ \ ({1} : Finset (Fin 3)) : Finset (Fin 3)) :
        Set (Fin 3))).dominationNumber := by
  have hp4_le : ((pathGraph 4).induce ((Finset.univ \ ({0, 1} : Finset (Fin 4)) :
      Finset (Fin 4)) : Set (Fin 4))).dominationNumber ≤ 1 := by
    refine (((pathGraph 4).induce _).dominationNumber_le_of_isDominatingSet
      (S := {⟨2, by decide⟩}) ?_).trans_eq (by simp)
    rintro ⟨u, hu⟩ hnot
    have hu' : u ∈ (Finset.univ \ ({0, 1} : Finset (Fin 4))) := hu
    fin_cases u
    · exact absurd hu' (by decide)
    · exact absurd hu' (by decide)
    · exact absurd (by simp) hnot
    · exact ⟨⟨2, by decide⟩, by simp, show (pathGraph 4).Adj 3 2 by decide⟩
  have hp4_ge : 2 ≤ (pathGraph 4).dominationNumber := by
    obtain ⟨D, hD, hcard⟩ := (pathGraph 4).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]; by_contra hlt
    rcases D.eq_empty_or_nonempty with rfl | hne
    · simp at hD
    · obtain ⟨v, rfl⟩ := exists_mem_eq_of_card_le_one (by omega) hne
      have hbad : ∃ u : Fin 4, u ≠ v ∧ ¬ (pathGraph 4).Adj u v := by fin_cases v <;> decide
      obtain ⟨u, huv, hnadj⟩ := hbad
      obtain ⟨w, hw, hadj⟩ := hD u (by simpa using huv)
      exact hnadj ((Finset.mem_singleton.mp hw) ▸ hadj)
  have hp3_le : (pathGraph 3).dominationNumber ≤ 1 := by
    refine ((pathGraph 3).dominationNumber_le_of_isDominatingSet (S := {1}) ?_).trans_eq (by simp)
    intro u hu; fin_cases u
    · exact ⟨1, by simp, by decide⟩
    · exact absurd (by simp) hu
    · exact ⟨1, by simp, by decide⟩
  have hp3_ind : 2 ≤ ((pathGraph 3).induce ((Finset.univ \ ({1} : Finset (Fin 3)) :
      Finset (Fin 3)) : Set (Fin 3))).dominationNumber := by
    obtain ⟨D, hD, hcard⟩ := ((pathGraph 3).induce ((Finset.univ \ ({1} : Finset (Fin 3)) :
      Finset (Fin 3)) : Set (Fin 3))).exists_isDominatingSet_card_eq_dominationNumber
    have huniv : D = Finset.univ := Finset.eq_univ_iff_forall.mpr fun ⟨u, hu⟩ ↦ by
      by_contra hnot
      obtain ⟨⟨v, hv⟩, _, hadj⟩ := hD ⟨u, hu⟩ hnot
      have hu' : u ∈ (Finset.univ \ ({1} : Finset (Fin 3))) := hu
      have hv' : v ∈ (Finset.univ \ ({1} : Finset (Fin 3))) := hv
      change (pathGraph 3).Adj u v at hadj
      revert hu' hv' hadj; fin_cases u <;> fin_cases v <;> decide
    have hc : Fintype.card ↑((Finset.univ \ ({1} : Finset (Fin 3)) : Finset (Fin 3)) :
        Set (Fin 3)) = 2 := by decide
    rw [← hcard, huniv, Finset.card_univ, hc]
  exact ⟨by omega, by omega⟩

private def induceSdiffComplIso [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    G.induce ((Finset.univ \ S : Finset V) : Set V) ≃g G.induce (S : Set V)ᶜ where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ by simp
  map_rel_iff' := Iff.rfl

/-- The **minus domination stability number** $\gamma^-(G)$: the minimum cardinality of a vertex
set `S` whose removal strictly decreases the domination number, $\gamma(G - S) < \gamma(G)$. -/
noncomputable def domMinusStability [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧
    (G.induce ((Finset.univ \ S : Finset V) : Set V)).dominationNumber < G.dominationNumber}

/-- Unfolding characterization of `domMinusStability` via complement induced subgraphs. -/
lemma domMinusStability_def [Fintype V] (G : SimpleGraph V) :
    domMinusStability G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
        (G.induce (S : Set V)ᶜ).dominationNumber < G.dominationNumber} := by
  classical
  rw [domMinusStability]; congr 1; ext k
  constructor
  · rintro ⟨S, hS, hlt⟩
    exact ⟨S, hS, fun [Fintype ↑(S : Set V)ᶜ] ↦
      (induceSdiffComplIso G S).dominationNumber_eq ▸ hlt⟩
  · rintro ⟨S, hS, hlt⟩
    exact ⟨S, hS, (induceSdiffComplIso G S).dominationNumber_eq.symm ▸ hlt⟩

/-- Upper bound on `domMinusStability` from any vertex set `S` whose removal strictly decreases
`G.dominationNumber`. -/
lemma domMinusStability_le_of_lt [Fintype V] {G : SimpleGraph V} {S : Finset V}
    [Fintype ↑(S : Set V)ᶜ]
    (h : (G.induce (S : Set V)ᶜ).dominationNumber < G.dominationNumber) :
    domMinusStability G ≤ S.card := by
  rw [domMinusStability_def]; exact Nat.sInf_le ⟨S, rfl, fun [Fintype ↑(S : Set V)ᶜ] ↦ by convert h⟩

/-- On any nonempty finite graph, removing all vertices leaves an empty graph with domination
number `0 < γ(G)`, so `domMinusStability` is always attained by a vertex subset. -/
theorem exists_finset_card_eq_domMinusStability [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = domMinusStability G ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
      (G.induce (S : Set V)ᶜ).dominationNumber < G.dominationNumber := by
  rw [domMinusStability_def]
  have hne : ({k : ℕ | ∃ S : Finset V, S.card = k ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
      (G.induce (S : Set V)ᶜ).dominationNumber < G.dominationNumber}).Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, Finset.card_univ,
      fun [Fintype ↑((Finset.univ : Finset V) : Set V)ᶜ] ↦ ?_⟩
    have : IsEmpty ↑((Finset.univ : Finset V) : Set V)ᶜ := by simp
    rw [(G.induce _).dominationNumber_of_isEmpty]; exact G.one_le_dominationNumber_of_nonempty
  exact Nat.sInf_mem hne

/-- On any nonempty finite graph, `1 ≤ domMinusStability G`. -/
theorem one_le_domMinusStability [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ domMinusStability G := by
  classical
  obtain ⟨S, hcard, hlt⟩ := exists_finset_card_eq_domMinusStability G
  rw [← hcard]; refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [Finset.card_eq_zero.mp h0] at hlt
  have hlt' := @hlt inferInstance
  have hiso : G.induce ((∅ : Finset V) : Set V)ᶜ ≃g G :=
    { toEquiv := ⟨Subtype.val, fun v ↦ ⟨v, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      map_rel_iff' := Iff.rfl }
  exact lt_irrefl _ (hiso.dominationNumber_eq ▸ hlt')

@[simp]
lemma domMinusStability_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    domMinusStability G = 0 := by
  rw [domMinusStability_def]
  have hempty : {k : ℕ | ∃ S : Finset V, S.card = k ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
      (G.induce (S : Set V)ᶜ).dominationNumber < G.dominationNumber} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hlt⟩; classical have hlt' := @hlt inferInstance; simp at hlt'
  rw [hempty, Nat.sInf_empty]

/-- The **plus domination stability number** $\gamma^+(G)$: the minimum cardinality of a vertex
set `S` whose removal strictly increases the domination number, $\gamma(G) < \gamma(G - S)$
(or `0` when no such `S` exists). -/
noncomputable def domPlusStability [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧
    G.dominationNumber < (G.induce ((Finset.univ \ S : Finset V) : Set V)).dominationNumber}

/-- Unfolding characterization of `domPlusStability` via complement induced subgraphs. -/
lemma domPlusStability_def [Fintype V] (G : SimpleGraph V) :
    domPlusStability G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
        G.dominationNumber < (G.induce (S : Set V)ᶜ).dominationNumber} := by
  classical
  rw [domPlusStability]; congr 1; ext k
  constructor
  · rintro ⟨S, hS, hlt⟩
    exact ⟨S, hS, fun [Fintype ↑(S : Set V)ᶜ] ↦
      (induceSdiffComplIso G S).dominationNumber_eq ▸ hlt⟩
  · rintro ⟨S, hS, hlt⟩
    exact ⟨S, hS, (induceSdiffComplIso G S).dominationNumber_eq.symm ▸ hlt⟩

/-- Upper bound on `domPlusStability` from any vertex set `S` whose removal strictly increases
`G.dominationNumber`. -/
lemma domPlusStability_le_of_lt [Fintype V] {G : SimpleGraph V} {S : Finset V}
    [Fintype ↑(S : Set V)ᶜ]
    (h : G.dominationNumber < (G.induce (S : Set V)ᶜ).dominationNumber) :
    domPlusStability G ≤ S.card := by
  rw [domPlusStability_def]; exact Nat.sInf_le ⟨S, rfl, fun [Fintype ↑(S : Set V)ᶜ] ↦ by convert h⟩

/-- Whenever some vertex removal strictly increases $\gamma(G)$, `domPlusStability` is attained. -/
theorem exists_finset_card_eq_domPlusStability [Fintype V] {G : SimpleGraph V} {S₀ : Finset V}
    [Fintype ↑(S₀ : Set V)ᶜ]
    (h : G.dominationNumber < (G.induce (S₀ : Set V)ᶜ).dominationNumber) :
    ∃ S : Finset V, S.card = domPlusStability G ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
      G.dominationNumber < (G.induce (S : Set V)ᶜ).dominationNumber := by
  rw [domPlusStability_def]
  have hne : ({k : ℕ | ∃ S : Finset V, S.card = k ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
      G.dominationNumber < (G.induce (S : Set V)ᶜ).dominationNumber}).Nonempty :=
    ⟨S₀.card, S₀, rfl, fun [Fintype ↑(S₀ : Set V)ᶜ] ↦ by convert h⟩
  exact Nat.sInf_mem hne

/-- The **domination stability number** of `G`: the minimum cardinality of a vertex set `S` whose
removal changes the domination number, $\gamma(G - S) \ne \gamma(G)$. -/
noncomputable def domStability [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧
    (G.induce ((Finset.univ \ S : Finset V) : Set V)).dominationNumber ≠ G.dominationNumber}

/-- Unfolding characterization of `domStability` via complement induced subgraphs. -/
lemma domStability_def [Fintype V] (G : SimpleGraph V) :
    domStability G =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
        (G.induce (S : Set V)ᶜ).dominationNumber ≠ G.dominationNumber} := by
  classical
  rw [domStability]; congr 1; ext k
  constructor
  · rintro ⟨S, hS, hne⟩
    exact ⟨S, hS, fun [Fintype ↑(S : Set V)ᶜ] ↦
      (induceSdiffComplIso G S).dominationNumber_eq ▸ hne⟩
  · rintro ⟨S, hS, hne⟩
    exact ⟨S, hS, (induceSdiffComplIso G S).dominationNumber_eq.symm ▸ hne⟩

/-- Upper bound on `domStability` from any vertex set `S` whose removal changes
`G.dominationNumber`. -/
lemma domStability_le_of_ne [Fintype V] {G : SimpleGraph V} {S : Finset V}
    [Fintype ↑(S : Set V)ᶜ]
    (h : (G.induce (S : Set V)ᶜ).dominationNumber ≠ G.dominationNumber) :
    domStability G ≤ S.card := by
  rw [domStability_def]; exact Nat.sInf_le ⟨S, rfl, fun [Fintype ↑(S : Set V)ᶜ] ↦ by convert h⟩

/-- On any nonempty finite graph, `domStability` is attained by a vertex subset. -/
theorem exists_finset_card_eq_domStability [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = domStability G ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
      (G.induce (S : Set V)ᶜ).dominationNumber ≠ G.dominationNumber := by
  obtain ⟨S, _, hlt⟩ := exists_finset_card_eq_domMinusStability G
  rw [domStability_def]
  have hne : ({k : ℕ | ∃ S : Finset V, S.card = k ∧ ∀ [Fintype ↑(S : Set V)ᶜ],
      (G.induce (S : Set V)ᶜ).dominationNumber ≠ G.dominationNumber}).Nonempty :=
    ⟨S.card, S, rfl, fun [Fintype ↑(S : Set V)ᶜ] ↦ ne_of_lt hlt⟩
  exact Nat.sInf_mem hne

/-- On any nonempty finite graph, `domStability G ≤ domMinusStability G`. -/
theorem domStability_le_domMinusStability [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    domStability G ≤ domMinusStability G := by
  classical
  obtain ⟨S, hcard, hlt⟩ := exists_finset_card_eq_domMinusStability G
  exact (domStability_le_of_ne (ne_of_lt (@hlt inferInstance))).trans_eq hcard

/-- The **bondage number** $b(G)$ of a finite graph `G`: the minimum number of edges whose removal
from `G` yields a spanning subgraph `H ≤ G` with $\gamma(G) < \gamma(H)$ (or `0` if `G` is
edgeless). -/
noncomputable def bondageNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ (G.edgeFinset \ H.edgeFinset).card = k ∧
    G.dominationNumber < H.dominationNumber}

/-- Unfolding characterization of `bondageNumber` via `edgeSet.ncard`. -/
lemma bondageNumber_def [Fintype V] (G : SimpleGraph V) :
    bondageNumber G = sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧
      (G.edgeSet \ H.edgeSet).ncard = k ∧ G.dominationNumber < H.dominationNumber} := by
  classical
  rw [bondageNumber]; congr 1; ext k
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [← coe_edgeFinset, ← coe_edgeFinset, ← Finset.coe_sdiff, Set.ncard_coe_finset]

/-- Upper bound on `bondageNumber G` from any spanning subgraph `H ≤ G` with strictly larger
domination number. -/
lemma bondageNumber_le_card_sdiff_of_lt [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : H ≤ G)
    (hlt : G.dominationNumber < H.dominationNumber) :
    bondageNumber G ≤ (G.edgeFinset \ H.edgeFinset).card := by
  rw [bondageNumber_def]; refine Nat.sInf_le ⟨H, hle, ?_, hlt⟩
  rw [← coe_edgeFinset, ← coe_edgeFinset, ← Finset.coe_sdiff, Set.ncard_coe_finset]

/-- Equivalent `deleteEdges` characterization of the bondage number. -/
theorem bondageNumber_eq_sInf_deleteEdges [Fintype V] (G : SimpleGraph V) :
    bondageNumber G = sInf {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧
      G.dominationNumber < (G.deleteEdges (E : Set (Sym2 V))).dominationNumber} := by
  classical
  rw [bondageNumber_def]
  set A := {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ (G.edgeSet \ H.edgeSet).ncard = k ∧
    G.dominationNumber < H.dominationNumber}
  set B := {k : ℕ | ∃ E : Finset (Sym2 V), E.card = k ∧
    G.dominationNumber < (G.deleteEdges (E : Set (Sym2 V))).dominationNumber}
  have hAB : A ⊆ B := by
    rintro k ⟨H, hle, rfl, hlt⟩
    refine ⟨G.edgeFinset \ H.edgeFinset, ?_, ?_⟩
    · rw [← Set.ncard_coe_finset, Finset.coe_sdiff, coe_edgeFinset, coe_edgeFinset]
    · rwa [Finset.coe_sdiff, coe_edgeFinset, coe_edgeFinset, deleteEdges_sdiff_eq_of_le hle]
  rcases B.eq_empty_or_nonempty with hB | hB
  · rw [Set.eq_empty_of_subset hAB hB, hB]
  · obtain ⟨E, hcard, hlt⟩ := Nat.sInf_mem hB
    have hsdiff_sub :
        G.edgeSet \ (G.deleteEdges (E : Set (Sym2 V))).edgeSet ⊆ (E : Set (Sym2 V)) := by
      intro e he
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_sdiff, not_and, not_not] at he
      exact he.2 he.1
    have hA_mem : (G.edgeSet \ (G.deleteEdges (E : Set (Sym2 V))).edgeSet).ncard ∈ A :=
      ⟨G.deleteEdges (E : Set (Sym2 V)), G.deleteEdges_le _, rfl, hlt⟩
    exact le_antisymm
      ((Nat.sInf_le hA_mem).trans
        ((Set.ncard_le_ncard hsdiff_sub E.finite_toSet).trans_eq (by simpa using hcard)))
      (Nat.sInf_le (hAB (Nat.sInf_mem ⟨_, hA_mem⟩)))

/-- Upper bound on `bondageNumber G` from deleting an edge finset `E` that strictly increases
`G.dominationNumber`. -/
lemma bondageNumber_le_card_of_deleteEdges_lt [Fintype V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)}
    (hlt : G.dominationNumber < (G.deleteEdges (E : Set (Sym2 V))).dominationNumber) :
    bondageNumber G ≤ E.card := by
  rw [bondageNumber_eq_sInf_deleteEdges]; exact Nat.sInf_le ⟨E, rfl, hlt⟩

private lemma dominationNumber_lt_card_of_edgeSet_nonempty [Fintype V] {G : SimpleGraph V}
    (hne : G.edgeSet.Nonempty) : G.dominationNumber < Fintype.card V := by
  classical
  obtain ⟨e, he⟩ := hne; induction e with | h u v =>
  have hadj : G.Adj u v := G.mem_edgeSet.mp he
  have hdom : G.IsDominatingSet ((Finset.univ.erase u : Finset V) : Set V) := fun w hw ↦ by
    have hwu : w = u := by_contra fun hne' ↦
      hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ w⟩))
    subst hwu
    exact ⟨v, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ v⟩), hadj⟩
  exact (G.dominationNumber_le_of_isDominatingSet hdom).trans_lt
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨u⟩) zero_lt_one)

/-- Every finite graph with at least one edge admits a spanning subgraph realizing its bondage
number. -/
theorem exists_le_ncard_sdiff_eq_bondageNumber [Fintype V] {G : SimpleGraph V}
    (hne : G.edgeSet.Nonempty) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (G.edgeSet \ H.edgeSet).ncard = bondageNumber G ∧
      G.dominationNumber < H.dominationNumber := by
  rw [bondageNumber_def]
  have hbot : (⊥ : SimpleGraph V).dominationNumber = Fintype.card V := by
    refine le_antisymm (⊥ : SimpleGraph V).dominationNumber_le_card ?_
    obtain ⟨D, hD, hc⟩ := (⊥ : SimpleGraph V).exists_isDominatingSet_card_eq_dominationNumber
    have huniv : D = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
      by_contra fun hx ↦ let ⟨y, _, hadj⟩ := hD x hx; (bot_adj x y).mp hadj
    rw [← hc, huniv, Finset.card_univ]
  have hne : ({k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ (G.edgeSet \ H.edgeSet).ncard = k ∧
      G.dominationNumber < H.dominationNumber}).Nonempty :=
    ⟨_, ⊥, bot_le, rfl, (dominationNumber_lt_card_of_edgeSet_nonempty hne).trans_eq hbot.symm⟩
  exact Nat.sInf_mem hne

/-- Every finite graph with at least one edge has positive bondage number `1 ≤ b(G)`. -/
theorem one_le_bondageNumber_of_edgeSet_nonempty [Fintype V] {G : SimpleGraph V}
    (hne : G.edgeSet.Nonempty) : 1 ≤ bondageNumber G := by
  obtain ⟨H, _, hcard, hlt⟩ := exists_le_ncard_sdiff_eq_bondageNumber hne
  rw [← hcard]; refine (Set.ncard_pos (G.edgeSet \ H.edgeSet).toFinite).mpr ?_
  by_contra hempty
  have hGH : G ≤ H := fun u v hadj ↦ by_contra fun hnadj ↦
    hempty ⟨s(u, v), G.mem_edgeSet.mpr hadj, fun h ↦ hnadj (H.mem_edgeSet.mp h)⟩
  exact lt_irrefl _ (hlt.trans_le (dominationNumber_anti hGH))

@[simp]
lemma bondageNumber_bot [Fintype V] : bondageNumber (⊥ : SimpleGraph V) = 0 := by
  rw [bondageNumber_def]
  have hempty : {k : ℕ | ∃ H : SimpleGraph V, H ≤ ⊥ ∧
      ((⊥ : SimpleGraph V).edgeSet \ H.edgeSet).ncard = k ∧
      (⊥ : SimpleGraph V).dominationNumber < H.dominationNumber} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, le_bot_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, rfl, _, hlt⟩; exact lt_irrefl _ hlt
  rw [hempty, Nat.sInf_empty]

end StabilityAndBondage

/-! ### 2. Murtage Number, Uncovered-Vertex Formula, and Minus Stability -/

section MurtageNumber

variable {V W : Type*}

/-- The **murtage number** $m(G)$ of a finite graph `G`: `0` when $\gamma(G) \le 1$, and otherwise
the minimum number of edges that must be added to `G` so that the resulting supergraph `H ≥ G`
satisfies $\gamma(H) < \gamma(G)$. -/
noncomputable def murtageNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact if G.dominationNumber ≤ 1 then 0 else
    sInf {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧ (H.edgeFinset \ G.edgeFinset).card = k ∧
      H.dominationNumber < G.dominationNumber}

/-- Unfolding characterization of `murtageNumber` via `edgeSet.ncard`. -/
lemma murtageNumber_def [Fintype V] (G : SimpleGraph V) :
    murtageNumber G = if G.dominationNumber ≤ 1 then 0 else
      sInf {k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧
        (H.edgeSet \ G.edgeSet).ncard = k ∧ H.dominationNumber < G.dominationNumber} := by
  classical
  rw [murtageNumber]; split_ifs
  · rfl
  · congr 1; ext k
    refine exists_congr fun H ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
    rw [← coe_edgeFinset, ← coe_edgeFinset, ← Finset.coe_sdiff, Set.ncard_coe_finset]

/-- Any finite graph with `G.dominationNumber ≤ 1` has `murtageNumber G = 0`. -/
lemma murtageNumber_of_dominationNumber_le_one [Fintype V] {G : SimpleGraph V}
    (h : G.dominationNumber ≤ 1) : murtageNumber G = 0 := by
  simp [murtageNumber_def, h]

@[simp]
lemma murtageNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    murtageNumber G = 0 :=
  murtageNumber_of_dominationNumber_le_one (by simp)

/-- Every finite graph with `2 ≤ G.dominationNumber` admits a supergraph `H ≥ G` realizing its
murtage number. -/
theorem exists_ge_ncard_sdiff_eq_murtageNumber [Fintype V] {G : SimpleGraph V}
    (hγ : 2 ≤ G.dominationNumber) :
    ∃ H : SimpleGraph V, G ≤ H ∧ (H.edgeSet \ G.edgeSet).ncard = murtageNumber G ∧
      H.dominationNumber < G.dominationNumber := by
  have hnot : ¬ G.dominationNumber ≤ 1 := by omega
  have hneV : Nonempty V := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have := G.dominationNumber_of_isEmpty; omega
  have htop : (⊤ : SimpleGraph V).dominationNumber = 1 := by
    refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_dominationNumber_of_nonempty
    obtain ⟨v₀⟩ := hneV
    exact (⊤ : SimpleGraph V).dominationNumber_le_of_isDominatingSet (S := {v₀}) fun u hu ↦
      ⟨v₀, Finset.mem_singleton_self v₀, by simpa using (show u ≠ v₀ from by simpa using hu)⟩
  rw [murtageNumber_def]; simp only [hnot, ↓reduceIte]
  have hne : ({k : ℕ | ∃ H : SimpleGraph V, G ≤ H ∧ (H.edgeSet \ G.edgeSet).ncard = k ∧
      H.dominationNumber < G.dominationNumber}).Nonempty :=
    ⟨_, ⊤, le_top, rfl, htop.trans_lt hγ⟩
  exact Nat.sInf_mem hne

/-- Upper bound on `murtageNumber G` via `edgeSet.ncard` from any supergraph `H ≥ G` with strictly
smaller domination number. -/
lemma murtageNumber_le_ncard_sdiff_of_lt [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hlt : H.dominationNumber < G.dominationNumber) :
    murtageNumber G ≤ (H.edgeSet \ G.edgeSet).ncard := by
  rw [murtageNumber_def]; split_ifs
  · exact Nat.zero_le _
  · exact Nat.sInf_le ⟨H, hle, rfl, hlt⟩

/-- Upper bound on `murtageNumber G` via `edgeFinset.card` from any supergraph `H ≥ G` with
strictly smaller domination number. -/
lemma murtageNumber_le_card_sdiff_of_lt [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : G ≤ H)
    (hlt : H.dominationNumber < G.dominationNumber) :
    murtageNumber G ≤ (H.edgeFinset \ G.edgeFinset).card := by
  refine (murtageNumber_le_ncard_sdiff_of_lt hle hlt).trans_eq ?_
  rw [← coe_edgeFinset, ← coe_edgeFinset, ← Finset.coe_sdiff, Set.ncard_coe_finset]

/-- The murtage number is zero if and only if the domination number is at most `1`. -/
theorem murtageNumber_eq_zero_iff_le_one [Fintype V] (G : SimpleGraph V) :
    murtageNumber G = 0 ↔ G.dominationNumber ≤ 1 := by
  refine ⟨fun h0 ↦ ?_, murtageNumber_of_dominationNumber_le_one⟩
  by_contra hgt
  obtain ⟨H, _, hcard, hlt⟩ := exists_ge_ncard_sdiff_eq_murtageNumber (G := G) (by omega)
  rw [h0] at hcard
  have hsub : H ≤ G := fun u v hadj ↦ by_contra fun hnadj ↦ by
    have hpos : 0 < (H.edgeSet \ G.edgeSet).ncard :=
      (Set.ncard_pos (H.edgeSet \ G.edgeSet).toFinite).mpr
        ⟨s(u, v), H.mem_edgeSet.mpr hadj, fun h ↦ hnadj (G.mem_edgeSet.mp h)⟩
    omega
  exact lt_irrefl _ (hlt.trans_le (dominationNumber_anti hsub))

/-- On a nonempty finite graph, $m(G) = 0$ if and only if $\gamma(G) = 1$. -/
@[simp]
theorem murtageNumber_eq_zero_iff [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    murtageNumber G = 0 ↔ G.dominationNumber = 1 := by
  rw [murtageNumber_eq_zero_iff_le_one]; have := G.one_le_dominationNumber_of_nonempty; omega

/-- The murtage number is positive (`1 ≤ m(G)`) if and only if `2 ≤ γ(G)`. -/
theorem one_le_murtageNumber_iff [Fintype V] (G : SimpleGraph V) :
    1 ≤ murtageNumber G ↔ 2 ≤ G.dominationNumber := by
  have := murtageNumber_eq_zero_iff_le_one G; omega

/-- Bridge between `(G.setClosedNeighborSet S)ᶜ.ncard` and
`(Finset.univ \ G.finsetClosedNeighborFinset S).card`. -/
lemma ncard_compl_setClosedNeighborSet_eq_card_sdiff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.setClosedNeighborSet (S : Set V))ᶜ.ncard =
      (Finset.univ \ G.finsetClosedNeighborFinset S).card := by
  have hcoe : ((Finset.univ \ G.finsetClosedNeighborFinset S : Finset V) : Set V) =
      (G.setClosedNeighborSet (S : Set V))ᶜ := by
    rw [Finset.coe_sdiff, Finset.coe_univ, coe_finsetClosedNeighborFinset, Set.compl_eq_univ_sdiff]
  rw [← hcoe, Set.ncard_coe_finset]

/-- Upper bound via uncovered vertices: if `S` is a nonempty vertex finset of cardinality strictly
less than $\gamma(G)$, joining one vertex of `S` to every vertex outside $N_G[S]$ shows that
$m(G) \le |V \setminus N_G[S]|$. -/
theorem murtageNumber_le_card_sdiff_closedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hne : S.Nonempty) (hcard : S.card < G.dominationNumber) :
    murtageNumber G ≤ (Finset.univ \ G.finsetClosedNeighborFinset S).card := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  let U : Finset V := Finset.univ \ G.finsetClosedNeighborFinset S
  let E : Finset (Sym2 V) := U.image (fun u ↦ s(s₀, u))
  let H : SimpleGraph V := G ⊔ fromEdgeSet (E : Set (Sym2 V))
  have hdomH : H.IsDominatingSet (S : Set V) := fun u hu ↦ by
    by_cases hcov : u ∈ G.finsetClosedNeighborFinset S
    · rcases (mem_finsetClosedNeighborFinset G S u).mp hcov with huS | ⟨v, hvS, hadj⟩
      · exact absurd huS hu
      · exact ⟨v, hvS, Or.inl hadj.symm⟩
    · refine ⟨s₀, hs₀, Or.inr ?_⟩
      rw [fromEdgeSet_adj, Sym2.eq_swap]
      exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hcov⟩)), fun h ↦ hu (h ▸ hs₀)⟩
  have hlt : H.dominationNumber < G.dominationNumber :=
    (H.dominationNumber_le_of_isDominatingSet hdomH).trans_lt hcard
  have hsdiff_sub : H.edgeSet \ G.edgeSet ⊆ (E : Set (Sym2 V)) := by
    rintro e ⟨heH, heG⟩
    rw [edgeSet_sup, edgeSet_fromEdgeSet] at heH
    exact heH.elim (fun h ↦ absurd h heG) And.left
  exact (murtageNumber_le_ncard_sdiff_of_lt le_sup_left hlt).trans
    (((Set.ncard_le_ncard hsdiff_sub E.finite_toSet).trans_eq (Set.ncard_coe_finset E)).trans
      Finset.card_image_le)

/-- Lower bound via uncovered vertices: whenever $\gamma(H) < \gamma(G)$ with
`2 ≤ G.dominationNumber`, there exists a finset `S` of cardinality $\gamma(G) - 1$ whose uncovered
set $V \setminus N_G[S]$ has size at most `|E(H) \ E(G)|`. -/
theorem exists_finset_card_sub_one_uncovered_le_of_lt [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (hγ : 2 ≤ G.dominationNumber)
    (hlt : H.dominationNumber < G.dominationNumber) :
    ∃ S : Finset V, S.card = G.dominationNumber - 1 ∧
      (Finset.univ \ G.finsetClosedNeighborFinset S).card ≤ (H.edgeSet \ G.edgeSet).ncard := by
  classical
  obtain ⟨T, hTdom, hTcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
  have hsub_card : G.dominationNumber - 1 ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; have := G.dominationNumber_le_card; omega
  obtain ⟨S, hTS, _, hScard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ T) (by omega) hsub_card
  refine ⟨S, hScard, ?_⟩
  let U : Finset V := Finset.univ \ G.finsetClosedNeighborFinset S
  have hex : ∀ u ∈ U, ∃ t ∈ S, s(t, u) ∈ H.edgeSet \ G.edgeSet := fun u hu ↦ by
    have hunotcov : u ∉ G.finsetClosedNeighborFinset S := (Finset.mem_sdiff.mp hu).2
    rw [mem_finsetClosedNeighborFinset, not_or, not_exists] at hunotcov
    obtain ⟨t, htT, hadjH⟩ := hTdom u fun huT ↦ hunotcov.1 (hTS huT)
    exact ⟨t, hTS htT, H.mem_edgeSet.mpr hadjH.symm,
      fun hG ↦ hunotcov.2 t ⟨hTS htT, G.mem_edgeSet.mp hG⟩⟩
  choose f hfS hfEdge using hex
  let g : V → Sym2 V := fun u ↦ if hu : u ∈ U then s(f u hu, u) else s(u, u)
  have hmaps : Set.MapsTo g (U : Set V) (H.edgeSet \ G.edgeSet) := fun u hu ↦ by
    have hu' : u ∈ U := hu; simpa [g, hu'] using hfEdge u hu'
  have hinj : Set.InjOn g (U : Set V) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hu₁' : u₁ ∈ U := hu₁; have hu₂' : u₂ ∈ U := hu₂
    simp only [g, hu₁', hu₂', ↓reduceDIte, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨hfu, _⟩
    · rfl
    · exact absurd (hfu ▸ hfS u₁ hu₁') fun h ↦
        (Finset.mem_sdiff.mp hu₂').2 ((G.mem_finsetClosedNeighborFinset S u₂).mpr (Or.inl h))
  simpa [Set.ncard_coe_finset] using
    Set.ncard_le_ncard_of_injOn g hmaps hinj (H.edgeSet \ G.edgeSet).toFinite

/-- Exact uncovered-vertex formula for the murtage number: when `2 ≤ G.dominationNumber`,
$m(G)$ is achieved as $|V \setminus N_G[S]|$ for some vertex set `S` of cardinality
$\gamma(G) - 1$. -/
theorem exists_finset_card_sub_one_uncovered_eq_murtageNumber [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hγ : 2 ≤ G.dominationNumber) :
    ∃ S : Finset V, S.card = G.dominationNumber - 1 ∧
      (Finset.univ \ G.finsetClosedNeighborFinset S).card = murtageNumber G := by
  obtain ⟨_, _, hcard, hlt⟩ := exists_ge_ncard_sdiff_eq_murtageNumber hγ
  obtain ⟨S, hScard, hUle⟩ := exists_finset_card_sub_one_uncovered_le_of_lt hγ hlt
  exact ⟨S, hScard, le_antisymm (hUle.trans_eq hcard)
    (murtageNumber_le_card_sdiff_closedNeighborFinset (Finset.card_pos.mp (by omega)) (by omega))⟩

/-- Combinatorial formula for the murtage number when `2 ≤ G.dominationNumber`:
$m(G) = \min_{|S| = \gamma(G) - 1} |V \setminus N_G[S]|$. -/
theorem murtageNumber_eq_sInf_uncovered [Fintype V] {G : SimpleGraph V}
    (hγ : 2 ≤ G.dominationNumber) :
    murtageNumber G = sInf {k : ℕ | ∃ S : Finset V, S.card = G.dominationNumber - 1 ∧
      (G.setClosedNeighborSet (S : Set V))ᶜ.ncard = k} := by
  classical
  obtain ⟨S₀, hS₀card, hS₀eq⟩ := exists_finset_card_sub_one_uncovered_eq_murtageNumber hγ
  have hS₀eq' : (G.setClosedNeighborSet (S₀ : Set V))ᶜ.ncard = murtageNumber G :=
    (ncard_compl_setClosedNeighborSet_eq_card_sdiff G S₀).trans hS₀eq
  refine le_antisymm ?_ (Nat.sInf_le ⟨S₀, hS₀card, hS₀eq'⟩)
  have hne : ({k : ℕ | ∃ S : Finset V, S.card = G.dominationNumber - 1 ∧
      (G.setClosedNeighborSet (S : Set V))ᶜ.ncard = k}).Nonempty :=
    ⟨murtageNumber G, S₀, hS₀card, hS₀eq'⟩
  obtain ⟨S, hScard, hSeq⟩ := Nat.sInf_mem hne
  rw [ncard_compl_setClosedNeighborSet_eq_card_sdiff] at hSeq
  exact hSeq ▸ murtageNumber_le_card_sdiff_closedNeighborFinset
    (Finset.card_pos.mp (by omega)) (by omega)

private lemma card_sdiff_closedNeighborFinset_map [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (S : Finset V) :
    (Finset.univ \ H.finsetClosedNeighborFinset (S.map f.toEquiv.toEmbedding)).card =
      (Finset.univ \ G.finsetClosedNeighborFinset S).card := by
  have himg : (Finset.univ \ G.finsetClosedNeighborFinset S).map f.toEquiv.toEmbedding =
      Finset.univ \ H.finsetClosedNeighborFinset (S.map f.toEquiv.toEmbedding) := by
    ext y
    simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk,
      Finset.mem_sdiff, Finset.mem_univ, true_and, mem_finsetClosedNeighborFinset]
    refine ⟨?_, fun hnot ↦ ⟨f.symm y, fun hcov ↦ hnot ?_, f.apply_symm_apply y⟩⟩
    · rintro ⟨x, hnot, rfl⟩ hcov
      refine hnot ?_
      rcases hcov with ⟨a, ha, hax⟩ | ⟨_, ⟨a, ha, rfl⟩, hadj⟩
      · exact Or.inl (f.injective hax ▸ ha)
      · exact Or.inr ⟨a, ha, f.map_adj_iff.mp hadj⟩
    · rcases hcov with hyS | ⟨a, ha, hadj⟩
      · exact Or.inl ⟨f.symm y, hyS, f.apply_symm_apply y⟩
      · exact Or.inr ⟨f a, ⟨a, ha, rfl⟩,
          by simpa [f.apply_symm_apply] using f.map_adj_iff.mpr hadj⟩
  rw [← himg, Finset.card_map]

/-- Graph isomorphisms preserve the murtage number. -/
theorem murtageNumber_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : murtageNumber G = murtageNumber H := by
  classical
  have hγ := e.dominationNumber_eq
  by_cases h1 : G.dominationNumber ≤ 1
  · rw [murtageNumber_of_dominationNumber_le_one h1,
      murtageNumber_of_dominationNumber_le_one (hγ ▸ h1)]
  · rw [murtageNumber_eq_sInf_uncovered (by omega),
      murtageNumber_eq_sInf_uncovered (by omega), hγ]
    congr 1; ext k
    exact ⟨fun ⟨S, hSc, hSu⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, by simpa using hSc, by
      rw [ncard_compl_setClosedNeighborSet_eq_card_sdiff] at hSu ⊢
      exact (card_sdiff_closedNeighborFinset_map e S).trans hSu⟩,
      fun ⟨T, hTc, hTu⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, by simpa using hTc, by
        rw [ncard_compl_setClosedNeighborSet_eq_card_sdiff] at hTu ⊢
        exact (card_sdiff_closedNeighborFinset_map e.symm T).trans hTu⟩⟩

/-- If `G ≤ H` and $\gamma(G) = \gamma(H)$, then $m(H) \le m(G)$: adding edges without decreasing
$\gamma$ can only enlarge closed neighborhoods and hence shrink or preserve the murtage number. -/
theorem murtageNumber_le_of_le_of_dominationNumber_eq [Fintype V] {G H : SimpleGraph V}
    (hle : G ≤ H) (hγ : G.dominationNumber = H.dominationNumber) :
    murtageNumber H ≤ murtageNumber G := by
  classical
  by_cases h1 : G.dominationNumber ≤ 1
  · simp [murtageNumber_of_dominationNumber_le_one (hγ ▸ h1)]
  · obtain ⟨S, hScard, hSeq⟩ :=
      exists_finset_card_sub_one_uncovered_eq_murtageNumber (G := G) (by omega)
    have hcov : G.finsetClosedNeighborFinset S ⊆ H.finsetClosedNeighborFinset S := fun u hu ↦ by
      rw [mem_finsetClosedNeighborFinset] at hu ⊢
      exact hu.imp id fun ⟨v, hv, hadj⟩ ↦ ⟨v, hv, hle hadj⟩
    exact (murtageNumber_le_card_sdiff_closedNeighborFinset
      (Finset.card_pos.mp (by omega)) (by omega)).trans
      ((Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hcov)).trans_eq hSeq)

/-- For every finite graph with $1 \le m(G)$, the murtage number equals the minus domination
stability number: $m(G) = \gamma^-(G)$. -/
theorem murtageNumber_eq_domMinusStability [Fintype V] {G : SimpleGraph V}
    (hm : 1 ≤ murtageNumber G) : murtageNumber G = domMinusStability G := by
  classical
  have hγ : 2 ≤ G.dominationNumber := (one_le_murtageNumber_iff G).mp hm
  have hneV : Nonempty V := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have := G.dominationNumber_of_isEmpty; omega
  refine le_antisymm ?_ ?_
  · obtain ⟨Y, hYcard, hYlt⟩ := exists_finset_card_eq_domMinusStability G
    have hYlt' : (G.induce (Y : Set V)ᶜ).dominationNumber < G.dominationNumber := hYlt
    obtain ⟨T, hTdom, hTcard⟩ :=
      (G.induce (Y : Set V)ᶜ).exists_isDominatingSet_card_eq_dominationNumber
    let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hsub_card : G.dominationNumber - 1 ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; have := G.dominationNumber_le_card; omega
    obtain ⟨S, hT'S, _, hScard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ T') (by rw [Finset.card_map]; omega) hsub_card
    have hsubY : Finset.univ \ G.finsetClosedNeighborFinset S ⊆ Y := fun u hu ↦ by
      by_contra huY
      have hu_compl : u ∈ (Y : Set V)ᶜ := by simpa using huY
      have hunotcov : u ∉ G.finsetClosedNeighborFinset S := (Finset.mem_sdiff.mp hu).2
      rw [mem_finsetClosedNeighborFinset, not_or, not_exists] at hunotcov
      obtain ⟨⟨v, hv_compl⟩, hvT, hadj⟩ := hTdom ⟨u, hu_compl⟩ fun huT ↦
        hunotcov.1 (hT'S (Finset.mem_map.mpr ⟨⟨u, hu_compl⟩, huT, rfl⟩))
      exact hunotcov.2 v ⟨hT'S (Finset.mem_map.mpr ⟨⟨v, hv_compl⟩, hvT, rfl⟩), hadj.symm⟩
    exact (murtageNumber_le_card_sdiff_closedNeighborFinset
      (Finset.card_pos.mp (by omega)) (by omega)).trans
      ((Finset.card_le_card hsubY).trans_eq hYcard)
  · obtain ⟨S, hScard, hSeq⟩ := exists_finset_card_sub_one_uncovered_eq_murtageNumber hγ
    let U : Finset V := Finset.univ \ G.finsetClosedNeighborFinset S
    have hSsub : ∀ s ∈ S, s ∈ (U : Set V)ᶜ := fun s hs huU ↦
      (Finset.mem_sdiff.mp huU).2 ((G.mem_finsetClosedNeighborFinset S s).mpr (Or.inl hs))
    let S' : Finset ↑(U : Set V)ᶜ := Finset.univ.filter fun x : ↑(U : Set V)ᶜ ↦ x.1 ∈ S
    have hdomS' : (G.induce (U : Set V)ᶜ).IsDominatingSet (S' : Set ↑(U : Set V)ᶜ) := by
      rintro ⟨u, hu_compl⟩ hunotS'
      have huU : u ∉ U := by simpa using hu_compl
      have hcov : u ∈ G.finsetClosedNeighborFinset S :=
        by_contra fun hnc ↦ huU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnc⟩)
      rcases (mem_finsetClosedNeighborFinset G S u).mp hcov with huS | ⟨v, hvS, hadj⟩
      · exact absurd (by simp [S', huS]) hunotS'
      · exact ⟨⟨v, hSsub v hvS⟩, by simp [S', hvS], hadj.symm⟩
    have himg : S'.image Subtype.val = S := by
      ext x; simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists]
      exact ⟨fun ⟨a, _, haS, hax⟩ ↦ hax ▸ haS, fun hxS ↦ ⟨x, hSsub x hxS, hxS, rfl⟩⟩
    have hS'card : S'.card = G.dominationNumber - 1 := by
      rw [← Finset.card_image_of_injective S' Subtype.val_injective, himg, hScard]
    exact (domMinusStability_le_of_lt
      (((G.induce (U : Set V)ᶜ).dominationNumber_le_of_isDominatingSet hdomS').trans_lt
        (by omega))).trans_eq hSeq

end MurtageNumber

end Papers.arxiv_1410_8328
