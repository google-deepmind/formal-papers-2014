module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Naduvath Sudev, "A Study on
   Sprout Graphs", arXiv:1403.8109v2, https://arxiv.org/abs/1403.8109. Original paper copyright
   (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1403_8109.CompleteBipartite
public import Papers.arxiv_1403_8109.Wheels
public import Papers.arxiv_1403_8109.Ladders

/-!
# Errata Counterexamples and Joint Intended-Domain Witnesses

This module compiles machine-checked counterexamples on genuine connected, finite, simple,
non-trivial graphs (`2 ≤ n` vertices) for every repaired or disproved claim in Johan Kok and
Naduvath Sudev, *A Study on Sprout Graphs* (`arXiv:1403.8109v2`), together with joint
intended-domain connectivity and optimality witnesses.

## Main declarations

In `Papers.arxiv_1403_8109`:
- **Counterexamples**: `prop_3_1_middle_sum_erratum`, `paperPathMaxFormula`,
  `prop_3_4_path_two_erratum`, `prop_3_4_path_four_erratum`, `prop_3_4_path_five_erratum`,
  `prop_4_7_cycle_four_erratum`, `cor_4_8_cycle_three_sprouting_one_erratum`,
  `witness_completeBipartiteGraph_two_two`, `witness_completeBipartiteGraph_two_three`,
  `witness_ladderGraph_five`, `not_patternConjecture_connected`.
- **Joint intended-domain witnesses**: `connected_completeBipartiteGraph`,
  `connected_bridgeJoin`, `witness_bridgeJoin_path_three_cycle_three`,
  `zane_witness_path_four_vs_star_three`.

## Source correspondence

`main.tex`:
- Proposition 4.1 (`prop_3_1_middle_sum_erratum`), Proposition 4.4
  (`prop_3_4_path_two_erratum`, `prop_3_4_path_four_erratum`, `prop_3_4_path_five_erratum`),
  Proposition 4.7 (`prop_4_7_cycle_four_erratum`), Corollary 4.8
  (`cor_4_8_cycle_three_sprouting_one_erratum`), Proposition 4.11
  (`witness_completeBipartiteGraph_two_two`, `witness_completeBipartiteGraph_two_three`),
  Proposition 5.2 (`witness_ladderGraph_five`), Open Problem 6.1
  (`not_patternConjecture_connected`), Theorem 4.13 (`connected_bridgeJoin`,
  `witness_bridgeJoin_path_three_cycle_three`), and Theorem 4.6
  (`zane_witness_path_four_vs_star_three`).

## Formalization Notes

See `README.md` (`## Formalization Notes`) for full narrative notes on each verified discrepancy.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_1403_8109

section ErrataWitnesses

/-- The middle summation `∑ j ∈ [1, n-1], ∑ i ∈ [1, n-j], (n - i)` in Proposition 4.1 gives
`5` on the connected graph `K_3`, whereas the actual maturity weight (and third summation) is `4`.
-/
theorem prop_3_1_middle_sum_erratum :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (∑ j ∈ Finset.Ico 1 3, ∑ i ∈ Finset.Icc 1 (3 - j), (3 - i)) = 5 ∧
      minMaturityWeight (⊤ : SimpleGraph (Fin 3)) = 4 ∧
      (∑ j ∈ Finset.Ico 1 3, ∑ i ∈ Finset.Icc 1 (3 - j), i) = 4 := by
  refine ⟨SimpleGraph.connected_top, by decide, ?_, by decide⟩
  rw [minMaturityWeight_completeGraph]; decide

/-- The summation expression `∑ i=0^{⌈n/2⌉ - 2} (2n - 3 - 4i)` stated for `max(mw(P_n))` in
Proposition 4.4(ii) (and extended by `+ 1` to `C_n` in Proposition 4.7(ii)). -/
def paperPathMaxFormula (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range ((n + 1) / 2 - 1), (2 * n - 3 - 4 * i)

/-- Definitional unfolding of `paperPathMaxFormula`. -/
lemma paperPathMaxFormula_def (n : ℕ) :
    paperPathMaxFormula n = ∑ i ∈ Finset.range ((n + 1) / 2 - 1), (2 * n - 3 - 4 * i) := rfl

/-- On `P_2` (connected, `2` vertices), `paperPathMaxFormula 2 = 0 ≠ 1 = maxMaturityWeight P_2`. -/
theorem prop_3_4_path_two_erratum :
    (SimpleGraph.pathGraph 2).Connected ∧
      paperPathMaxFormula 2 = 0 ∧
      maxMaturityWeight (SimpleGraph.pathGraph 2) = 1 := by
  refine ⟨SimpleGraph.connected_pathGraph_add_one 1, by decide, ?_⟩
  rw [maxMaturityWeight_pathGraph (by decide)]; decide

/-- On `P_4` (connected, `4` vertices), `paperPathMaxFormula 4 = 5 ≠ 7 = maxMaturityWeight P_4`. -/
theorem prop_3_4_path_four_erratum :
    (SimpleGraph.pathGraph 4).Connected ∧
      paperPathMaxFormula 4 = 5 ∧
      maxMaturityWeight (SimpleGraph.pathGraph 4) = 7 := by
  refine ⟨SimpleGraph.connected_pathGraph_add_one 3, by decide, ?_⟩
  rw [maxMaturityWeight_pathGraph (by decide)]; decide

/-- On `P_5` (connected, `5` vertices), `paperPathMaxFormula 5 = 10 ≠ 11 = maxMaturityWeight P_5`.
-/
theorem prop_3_4_path_five_erratum :
    (SimpleGraph.pathGraph 5).Connected ∧
      paperPathMaxFormula 5 = 10 ∧
      maxMaturityWeight (SimpleGraph.pathGraph 5) = 11 := by
  refine ⟨SimpleGraph.connected_pathGraph_add_one 4, by decide, ?_⟩
  rw [maxMaturityWeight_pathGraph (by decide)]; decide

/-- On `C_4` (connected, `4` vertices), `paperPathMaxFormula 4 + 1 = 6 ≠ 8 = maxMaturityWeight C_4`.
-/
theorem prop_4_7_cycle_four_erratum :
    (SimpleGraph.cycleGraph 4).Connected ∧
      paperPathMaxFormula 4 + 1 = 6 ∧
      maxMaturityWeight (SimpleGraph.cycleGraph 4) = 8 := by
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, by decide, ?_⟩
  rw [(maxMaturityWeight_cycleGraph (by decide)).1]; decide

/-- On `C_3`, the sprouting digraph at `t = 1` has at most `2` arcs (all of weight `1`) for
every index pattern, so it never equals the matured sprout digraph (which has maturity weight
`4`). -/
theorem cor_4_8_cycle_three_sprouting_one_erratum (f : Fin 3 ≃ Fin (Fintype.card (Fin 3))) :
    (SimpleGraph.cycleGraph 3).Connected ∧
      (sproutingDigraph (SimpleGraph.cycleGraph 3) (toIndexPattern f) 1).arcCount ≤ 2 ∧
      sproutingDigraph (SimpleGraph.cycleGraph 3) (toIndexPattern f) 1 ≠
        sproutDigraph (SimpleGraph.cycleGraph 3) (toIndexPattern f) ∧
      minMaturityWeight (SimpleGraph.cycleGraph 3) = 4 ∧
      maxMaturityWeight (SimpleGraph.cycleGraph 3) = 4 := by
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, ?_, ?_, ?_, ?_⟩
  · classical
    rw [Digraph.arcCount_eq_card_filter]
    have hsub : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
          (sproutingDigraph (SimpleGraph.cycleGraph 3) (toIndexPattern f) 1).Adj p.1 p.2) ⊆
        ({(f.symm ⟨0, by decide⟩, f.symm ⟨1, by decide⟩),
          (f.symm ⟨1, by decide⟩, f.symm ⟨2, by decide⟩)} : Finset (Fin 3 × Fin 3)) := by
      rintro ⟨u, v⟩ huv
      rw [Finset.mem_filter] at huv
      have hadj := huv.2
      rw [sproutingDigraph_adj] at hadj
      have hu := (f u).isLt; have hv := (f v).isLt
      simp only [Fintype.card_fin, toIndexPattern_apply] at hu hv hadj
      have heq : (f v : ℕ) = (f u : ℕ) + 1 := by omega
      have hfu : (f u : ℕ) = 0 ∨ (f u : ℕ) = 1 := by omega
      rcases hfu with h0 | h1
      · have huf : u = f.symm ⟨0, by decide⟩ := f.injective (Fin.ext (by simp [h0]))
        have hvf : v = f.symm ⟨1, by decide⟩ := f.injective (Fin.ext (by simp; omega))
        simp [huf, hvf]
      · have huf : u = f.symm ⟨1, by decide⟩ := f.injective (Fin.ext (by simp [h1]))
        have hvf : v = f.symm ⟨2, by decide⟩ := f.injective (Fin.ext (by simp; omega))
        simp [huf, hvf]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · intro heq
    let a := f.symm ⟨0, by decide⟩
    let c := f.symm ⟨2, by decide⟩
    have hne : a ≠ c := fun h ↦ by
      have hval := congrArg Fin.val (f.symm.injective h); simp at hval
    have hadj : (SimpleGraph.cycleGraph 3).Adj a c := by
      rw [SimpleGraph.cycleGraph_three_eq_top]; exact hne
    have hsprout : (sproutDigraph (SimpleGraph.cycleGraph 3) (toIndexPattern f)).Adj a c := by
      refine ⟨hadj, ?_⟩; simp [a, c, toIndexPattern_apply]
    rw [← heq, sproutingDigraph_adj] at hsprout
    simp [a, c, toIndexPattern_apply] at hsprout
  · rw [minMaturityWeight_cycleGraph (by decide)]
  · rw [(maxMaturityWeight_cycleGraph (by decide)).1]; decide

/-- Connectivity of complete bipartite graphs `completeBipartiteGraph (Fin n) (Fin m)` when
both parts are nonempty. -/
theorem connected_completeBipartiteGraph {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin n) (Fin m)).Connected := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin m := ⟨0, by omega⟩
  have hbridge : ∀ (i : Fin n) (j : Fin m),
      (completeBipartiteGraph (Fin n) (Fin m)).Adj (.inl i) (.inr j) := fun _ _ ↦ Or.inl ⟨rfl, rfl⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨.inl i₀⟩ }
  rcases u with i | j <;> rcases v with i' | j'
  · exact (hbridge i j₀).reachable.trans (hbridge i' j₀).symm.reachable
  · exact (hbridge i j').reachable
  · exact (hbridge i' j).symm.reachable
  · exact (hbridge i₀ j).symm.reachable.trans (hbridge i₀ j').reachable

/-- Discrepancy witness for `K_{2,2}` (`Proposition 4.11`): the true minimum and maximum
maturity weights are `6` and `8`, refuting the paper's `8` (minimum) and `10`/`16` (maximum). -/
theorem witness_completeBipartiteGraph_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Connected ∧
      minMaturityWeight (completeBipartiteGraph (Fin 2) (Fin 2)) = 6 ∧
      (2 * 2 / 2) * (2 + 2) = 8 ∧
      maxMaturityWeight (completeBipartiteGraph (Fin 2) (Fin 2)) = 8 ∧
      (2 * (2 - 1) + 2 * 2 / 2 * (2 + 2)) = 10 ∧
      (2 * (2 - 1) + 2 * 2 / 2) * (2 + 2) = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact connected_completeBipartiteGraph (by decide) (by decide)
  · rw [minMaturityWeight_completeBipartiteGraph]; decide
  · decide
  · rw [maxMaturityWeight_completeBipartiteGraph]
  · decide
  · decide

/-- Discrepancy witness for `K_{2,3}` and `K_{3,2}` (`Proposition 4.11`): the true minimum and
maximum maturity weights are `10` and `15`, refuting the paper's `18`/`15` (minimum) and `25`/`45`
(maximum). -/
theorem witness_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
      minMaturityWeight (completeBipartiteGraph (Fin 2) (Fin 3)) = 10 ∧
      (2 * 3 * (2 + 3 - 1) / 2 + 3 * (3 + 1) / 2) = 18 ∧
      (3 * 2 * (3 + 2 - 1) / 2 + 2 * (2 + 1) / 2) = 15 ∧
      maxMaturityWeight (completeBipartiteGraph (Fin 2) (Fin 3)) = 15 ∧
      (2 * ((2 + 3) / 2 - 1) + 2 * (2 + 1) / 2) * (2 + 3) = 25 ∧
      (3 * ((3 + 2) / 2 - 1) + 3 * (3 + 1) / 2) * (3 + 2) = 45 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact connected_completeBipartiteGraph (by decide) (by decide)
  · rw [minMaturityWeight_completeBipartiteGraph]; decide
  · decide
  · decide
  · rw [maxMaturityWeight_completeBipartiteGraph]
  · decide
  · decide

/-- Discrepancy witness for `L_5` (`Proposition 5.2`): `ladderGraph 5` is connected on `10`
vertices and has minimum maturity weight `19`, refuting `2 * (5 - 1) + 5 * (5 - 2) = 23`. -/
theorem witness_ladderGraph_five :
    (ladderGraph 5).Connected ∧
      minMaturityWeight (ladderGraph 5) = 19 ∧
      2 * (5 - 1) + 5 * (5 - 2) = 23 := by
  refine ⟨connected_ladderGraph (by decide), ?_, rfl⟩
  rw [minMaturityWeight_ladderGraph (by decide)]

/-- Stronger refutation of Open Problem 6.1 (pattern conjecture) in any universe `u`: false
even when restricted to finite, simple, connected graphs on at least two vertices. -/
theorem not_patternConjecture_connected.{u} :
    ¬ (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → 2 ≤ Fintype.card V →
      ∀ (f₁ f₂ : V ≃ Fin (Fintype.card V)), f₁ ≠ f₂ →
      sproutTimeLine G (toIndexPattern f₁) ⊂ sproutTimeLine G (toIndexPattern f₂) →
      maturityWeight G (toIndexPattern f₁) < maturityWeight G (toIndexPattern f₂)) := by
  intro h
  obtain ⟨f₁, f₂, hne, hsub, _⟩ :=
    exists_same_min_pattern_strict_subset_sproutTimeLine_greater_maturityWeight
  let G : SimpleGraph (ULift.{u} (Fin 6)) := (SimpleGraph.pathGraph 6).comap ULift.down
  let φ : G ≃g SimpleGraph.pathGraph 6 :=
    { toEquiv := Equiv.ulift, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  let c : Fin (Fintype.card (Fin 6)) ≃ Fin (Fintype.card (ULift.{u} (Fin 6))) :=
    finCongr (by simp)
  let mk (f : Fin 6 ≃ Fin (Fintype.card (Fin 6))) :
      ULift.{u} (Fin 6) ≃ Fin (Fintype.card (ULift.{u} (Fin 6))) :=
    ((Equiv.ulift : ULift.{u} (Fin 6) ≃ Fin 6).trans f).trans c
  have hto (f) : toIndexPattern (mk f) = φ.toEquiv.toEmbedding.trans (toIndexPattern f) := by
    ext v; simp [mk, φ, c, toIndexPattern_apply]
  have hgne : mk f₁ ≠ mk f₂ := fun heq ↦ hne <| Equiv.ext fun x ↦ by
    simpa [mk] using congrArg (fun e : _ ↦ c.symm (e (ULift.up x))) heq
  have hbad := h G (φ.symm.connected_iff.mp (SimpleGraph.connected_pathGraph_add_one 5))
    (by simp) (mk f₁) (mk f₂) hgne
    (by rwa [hto f₁, hto f₂, sproutTimeLine_comp_iso, sproutTimeLine_comp_iso])
  rw [hto f₁, hto f₂, maturityWeight_comp_iso, maturityWeight_comp_iso] at hbad; omega

end ErrataWitnesses

section IntendedDomainWitnesses

/-- The edge-joint graph `SimpleGraph.bridgeJoin G H v₀ u₀` is connected whenever both `G` and
`H` are connected. -/
theorem connected_bridgeJoin {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (v₀ : V) (u₀ : W) :
    (SimpleGraph.bridgeJoin G H v₀ u₀).Connected := by
  have hbridge : (SimpleGraph.bridgeJoin G H v₀ u₀).Adj (.inl v₀) (.inr u₀) :=
    (SimpleGraph.bridgeJoin_adj_inl_inr G H v₀ u₀ v₀ u₀).mpr ⟨rfl, rfl⟩
  have hL : ∀ a b : V, (SimpleGraph.bridgeJoin G H v₀ u₀).Reachable (.inl a) (.inl b) :=
    fun a b ↦ (hG.preconnected a b).map
      (⟨Sum.inl, fun h ↦ (SimpleGraph.bridgeJoin_adj_inl_inl G H v₀ u₀ _ _).mpr h⟩ :
        G →g SimpleGraph.bridgeJoin G H v₀ u₀)
  have hR : ∀ a b : W, (SimpleGraph.bridgeJoin G H v₀ u₀).Reachable (.inr a) (.inr b) :=
    fun a b ↦ (hH.preconnected a b).map
      (⟨Sum.inr, fun h ↦ (SimpleGraph.bridgeJoin_adj_inr_inr G H v₀ u₀ _ _).mpr h⟩ :
        H →g SimpleGraph.bridgeJoin G H v₀ u₀)
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨.inl v₀⟩ }
  rcases x with a | a <;> rcases y with b | b
  · exact hL a b
  · exact (hL a v₀).trans (hbridge.reachable.trans (hR u₀ b))
  · exact (hR a u₀).trans (hbridge.symm.reachable.trans (hL v₀ b))
  · exact hR a b

/-- Intended-domain witness for `SimpleGraph.bridgeJoin` (`Theorem 4.13`): joining connected
`P_3` and `C_3` across `v₀ = 2`, `u₀ = 0` produces a connected graph whose maturity weight under
concatenated identity patterns equals `2 + 4 + 1 = 7`, with initiator `inl 0` and adult `inr 2`.
-/
theorem witness_bridgeJoin_path_three_cycle_three :
    let G := SimpleGraph.pathGraph 3
    let H := SimpleGraph.cycleGraph 3
    let J := SimpleGraph.bridgeJoin G H 2 0
    let f₁ : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
    let f := (ofEquivFinSum f₁ f₁).trans (finCongr Fintype.card_sum.symm)
    J.Connected ∧
      maturityWeight J (toIndexPattern f) = 7 ∧
      IsInitiatorVertex (sproutDigraph J (toIndexPattern f)) (.inl 0) ∧
      IsAdultVertex (sproutDigraph J (toIndexPattern f)) (.inr 2) := by
  intro G H J f₁ f
  refine ⟨connected_bridgeJoin (SimpleGraph.connected_pathGraph_add_one 2)
      SimpleGraph.connected_cycleGraph_add_one 2 0, ?_, ?_, ?_⟩
  · rw [maturityWeight_bridgeJoin G H 2 0 f₁ f₁]
    have hG : maturityWeight G (toIndexPattern f₁) = 2 := by
      have hmw := maturityWeight_eq_card_edgeFinset_of_sproutMaxTime_le_one G
        (f := toIndexPattern f₁)
        (sproutMaxTime_le_iff.mpr fun u v huv ↦ by
          rw [SimpleGraph.pathGraph_adj] at huv
          rw [arcWeight_def, toIndexPattern_apply, toIndexPattern_apply]
          have h1 : (f₁ u : ℕ) = u.val := rfl
          have h2 : (f₁ v : ℕ) = v.val := rfl
          rw [h1, h2]; rcases huv with h | h <;> omega)
      rw [pathGraph_card_edgeFinset] at hmw; exact hmw
    have hH : maturityWeight H (toIndexPattern f₁) = 4 := maturityWeight_cycleGraph_three f₁
    rw [hG, hH]
    simp [f₁]
  · have h0 : (Sum.inl 0 : Fin 3 ⊕ Fin 3) = f.symm ⟨0, by decide⟩ :=
      (f.symm_apply_eq.mpr (Fin.ext (by simp [f, f₁]))).symm
    rw [h0]; exact isInitiatorVertex_toIndexPattern_zero (by decide) J f
  · have h5 : (Sum.inr 2 : Fin 3 ⊕ Fin 3) = f.symm ⟨Fintype.card (Fin 3 ⊕ Fin 3) - 1, by decide⟩ :=
      (f.symm_apply_eq.mpr (Fin.ext (by simp [f, f₁]))).symm
    rw [h5]; exact isAdultVertex_toIndexPattern_last (by decide) J f

/-- Intended-domain witness for Zan'e's theorem (`Theorem 4.6`): `P_4` and `K_{1,3}` are both
connected graphs with `3` edges, where `P_4` attains the global infimum `3` while `K_{1,3}` has
minimum maturity weight `4` and is not isomorphic to `P_4`. -/
theorem zane_witness_path_four_vs_star_three :
    (SimpleGraph.pathGraph 4).Connected ∧
      (SimpleGraph.pathGraph 4).edgeSet.ncard = 3 ∧
      minMaturityWeight (SimpleGraph.pathGraph 4) = 3 ∧
      (completeBipartiteGraph Unit (Fin 3)).Connected ∧
      (completeBipartiteGraph Unit (Fin 3)).edgeSet.ncard = 3 ∧
      minMaturityWeight (completeBipartiteGraph Unit (Fin 3)) = 4 ∧
      IsEmpty (completeBipartiteGraph Unit (Fin 3) ≃g SimpleGraph.pathGraph 4) := by
  have hb : ∀ j : Fin 3, (completeBipartiteGraph Unit (Fin 3)).Adj (.inl ()) (.inr j) :=
    fun _ ↦ Or.inl ⟨rfl, rfl⟩
  have hstar_conn : (completeBipartiteGraph Unit (Fin 3)).Connected := by
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨.inl ()⟩ }
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
    · exact SimpleGraph.Reachable.refl _
    · exact (hb j).reachable
    · exact (hb i).symm.reachable
    · exact (hb i).symm.reachable.trans (hb j).reachable
  have hpath_edges : (SimpleGraph.pathGraph 4).edgeSet.ncard = 3 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, pathGraph_card_edgeFinset]
  have hstar_edges : (completeBipartiteGraph Unit (Fin 3)).edgeSet.ncard = 3 := by
    let instDec : DecidableRel (completeBipartiteGraph Unit (Fin 3)).Adj := Classical.decRel _
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.Iso.card_edgeFinset_eq (starGraphOptionIsoCompleteBipartite 3).symm]
    decide
  refine ⟨SimpleGraph.connected_pathGraph_add_one 3, hpath_edges,
    minMaturityWeight_pathGraph 4, hstar_conn, hstar_edges,
    by rw [minMaturityWeight_completeBipartite_one]; decide, ⟨fun φ ↦ ?_⟩⟩
  have hmin := Iso.minMaturityWeight_eq φ
  rw [minMaturityWeight_completeBipartite_one, minMaturityWeight_pathGraph] at hmin
  simp at hmin

end IntendedDomainWitnesses

end Papers.arxiv_1403_8109
