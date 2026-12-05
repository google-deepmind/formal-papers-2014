module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxue Zhu, Lihua You, and Jieshan Yang,
   "The Minimal Total Irregularity of Graphs", arXiv:1404.0931v1 (2014-04-03),
   https://arxiv.org/abs/1404.0931. Original paper copyright (c) 2014 the authors, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1404_0931.OpenProblem

/-!
# Source-Boundary Witnesses and Counterexamples (`arXiv:1404.0931v1`)

Machine-checked counterexample witnesses accompanying `Papers/arxiv-1404.0931/README.md`
(`## Formalization Notes`) for Yingxue Zhu, Lihua You, and Jieshan Yang, *The Minimal Total
Irregularity of Graphs* (`main.tex`, `arXiv:1404.0931v1`, dated
2014-04-03):

1. **Remark 3 (`\label{rem3}`, lines 247--252)**: let $G'$ be obtained from $G$ by
   branch-transformation from $u$ to $v$. Repeating branch-transformation on $G'$ *from the same
   vertex $u$* requires that some hanging tree of $G'$ connecting to $u$ omits at least one pendent
   vertex of $G'$ (`remark3_same_vertex_counterexample`: a minimal 7-vertex connected unicyclic pair
   `remark3InitialGraph` and `remark3SameVertexGraph := branchTransform remark3InitialGraph 0 4 6`
   on `Fin 7` satisfying `IsBranchTransformation remark3InitialGraph remark3SameVertexGraph 0 4`,
   $d_{G'}(0) = 3 \ge 3$, `2 ≤ pendantCount G'`, and existence of a hanging tree `{3, 4, 5, 6}`
   connecting to `0`, yet admitting no branch-transformation *from `0`* because `{3, 4, 5, 6}` is
   the unique hanging tree at `0` in $G'$ and contains both pendent vertices `5, 6`; re-selecting
   the source vertex as in `exists_isBranchTransformation_iff` restores unrestricted
   applicability).
2. **Theorem 5 (`\label{thm5}`, lines 275--278)**: at the degenerate $n = 1$ boundary, `pathGraph 1`
   on `Fin 1` is a 1-vertex tree isomorphic to $P_1$ whose integer total irregularity is
   $(\mathrm{irr}_t(P_1) : \mathbb{Z}) = 0 \ne -2 = 2 \cdot 1 - 4$
   (`theorem5_n_eq_one_equality_counterexample`; line 283 of the proof uses $h \ge 2$, which holds
   for $n \ge 2$).
3. **Conjecture 16 (`\label{cor16}`, lines 730--732)**: on `Fin 5`, the 4-wheel
   `oddConjecture16Counterexample 2` ($K_5$ minus two independent edges) is a simple connected
   non-regular graph with $\mathrm{irr}_t = 4 < 6 = 2 \cdot 5 - 4$
   (`conjecture16_counterexample_wheel4`, together with `not_conjecture16_of_odd` for all odd
   $n \ge 5$ in `OpenProblem.lean`).

## Main declarations

* `Papers.«arxiv-1404.0931».remark3InitialGraph`,
  `Papers.«arxiv-1404.0931».remark3SameVertexGraph`
* `Papers.«arxiv-1404.0931».remark3_same_vertex_counterexample`
* `Papers.«arxiv-1404.0931».theorem5_n_eq_one_equality_counterexample`
* `Papers.«arxiv-1404.0931».conjecture16_counterexample_wheel4`

## Source correspondence

* Section 2, Remark 3 (`\label{rem3}`, lines 247--252): `remark3InitialGraph`,
  `remark3SameVertexGraph`, `remark3_same_vertex_counterexample`.
* Section 3, Theorem 5 (`\label{thm5}`, lines 275--278):
  `theorem5_n_eq_one_equality_counterexample`.
* Section 6, Conjecture 16 (`\label{cor16}`, lines 730--732):
  `conjecture16_counterexample_wheel4`.

## Formalization notes

* Summarizes and verifies the three boundary refinements and counterexamples documented in
  `Papers/arxiv-1404.0931/README.md` (`## Formalization Notes`) for `arXiv:1404.0931v1`:
  same-vertex repetition after a branch-transformation in Remark 3
  (`remark3_same_vertex_counterexample`), the $n = 1$ tree equality boundary in Theorem 5
  (`theorem5_n_eq_one_equality_counterexample`), and the disproof of Conjecture 16 on `Fin 5`
  (`conjecture16_counterexample_wheel4`).
-/

@[expose] public section

namespace Papers.arxiv_1404_0931

open SimpleGraph

/-! ### 1. Same-Vertex Repetition Counterexample on `Fin 7` -/

/-- Initial connected 7-vertex unicyclic graph $G$ on `Fin 7`: vertices `0, 1, 2` form a triangle
$C_3$, `0` has a hanging tree `{3, 4, 5}` (`0 -- 3`, `3 -- 4`, `3 -- 5`) and a single-vertex
hanging tree `{6}` (`0 -- 6`). Here $d_G(0) = 4$ and `pendantCount G = 3` (leaves `4, 5, 6`). -/
def remark3InitialGraph : SimpleGraph (Fin 7) where
  Adj i j :=
    ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6)) ∨
      (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6))) ∨
    ((i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2)) ∨
    ((i = 3 ∧ (j = 4 ∨ j = 5)) ∨ (j = 3 ∧ (i = 4 ∨ i = 5)))
  symm := ⟨fun _ _ h ↦ by grind⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =]
theorem adj_remark3InitialGraph_iff {i j : Fin 7} :
    remark3InitialGraph.Adj i j ↔
      (((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6)) ∨
        (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6))) ∨
      ((i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2)) ∨
      ((i = 3 ∧ (j = 4 ∨ j = 5)) ∨ (j = 3 ∧ (i = 4 ∨ i = 5)))) :=
  Iff.rfl

/-- Decidable adjacency relation on `remark3InitialGraph`. -/
instance instDecidableRelRemark3InitialGraph : DecidableRel remark3InitialGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (
    ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6)) ∨
      (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6))) ∨
    ((i = 1 ∧ j = 2) ∨ (j = 1 ∧ i = 2)) ∨
    ((i = 3 ∧ (j = 4 ∨ j = 5)) ∨ (j = 3 ∧ (i = 4 ∨ i = 5)))))

/-- Graph $G'$ on `Fin 7` obtained from `remark3InitialGraph` by branch-transformation from $u = 0$
to $v = 4$ (moving the hanging leaf `{6}` from `0` onto `4`): triangle `{0, 1, 2}` plus hanging
tree `{3, 4, 5, 6}` attached at `0` via `0 -- 3`, `3 -- 4`, `4 -- 6`, `3 -- 5`. -/
def remark3SameVertexGraph : SimpleGraph (Fin 7) :=
  branchTransform remark3InitialGraph 0 4 6

theorem remark3SameVertexGraph_def :
    remark3SameVertexGraph = branchTransform remark3InitialGraph 0 4 6 :=
  rfl

@[simp, grind =]
theorem adj_remark3SameVertexGraph_iff {i j : Fin 7} :
    remark3SameVertexGraph.Adj i j ↔
      (branchTransform remark3InitialGraph 0 4 6).Adj i j :=
  Iff.rfl

/-- Decidable adjacency relation on `remark3SameVertexGraph`. -/
instance instDecidableRelRemark3SameVertexGraph : DecidableRel remark3SameVertexGraph.Adj :=
  fun i j ↦ decidable_of_iff _ (branchTransform_adj remark3InitialGraph 0 4 6 i j).symm

private lemma isUnicyclic_remark3InitialGraph : remark3InitialGraph.IsUnicyclic := by
  let G := remark3InitialGraph
  have hConn : G.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 7, G.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.rfl
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact (Adj.reachable (by decide : G.Adj 0 3)).trans (Adj.reachable (by decide))
      · exact (Adj.reachable (by decide : G.Adj 0 3)).trans (Adj.reachable (by decide))
      · exact Adj.reachable (by decide)
    exact (h0 u).symm.trans (h0 v)
  exact ⟨hConn, by decide⟩

private lemma isBranchTransformation_remark3 :
    IsBranchTransformation remark3InitialGraph remark3SameVertexGraph 0 4 := by
  let G := remark3InitialGraph
  have hdeg : ∀ x : Fin 7, G.degree x = ![4, 2, 2, 3, 1, 1, 1] x := by decide
  have hp2 : 2 ≤ pendantCount G := by
    rw [pendantCount_eq_card_filter]; simp only [hdeg]; decide
  have hd0 : 3 ≤ (G.neighborSet 0).ncard := by
    rw [G.ncard_neighborSet, hdeg 0]; decide
  have hv4 : (G.neighborSet 4).ncard = 1 := by
    rw [G.ncard_neighborSet, hdeg 4]; decide
  let S₆ : Set (Fin 7) := {6}
  have hT₆ : (G.induce S₆).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ?_⟩
    · simp only [S₆, Set.mem_singleton_iff] at ha hb
      subst ha; subst hb; exact Reachable.rfl
    · have hcS : Nat.card S₆ = 1 := by rw [Nat.card_eq_fintype_card]; decide
      have hcE : Nat.card (G.induce S₆).edgeSet = 0 := by
        rw [Nat.card_eq_fintype_card, ← (G.induce S₆).edgeFinset_card]; decide
      omega
  have hHT₆ : IsHangingTreeAt G S₆ 0 6 := by
    refine ⟨hT₆, by simp [S₆], by simp [S₆], by decide, fun x hx y hy hxy ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> simp [S₆] at hx hy <;> revert hxy <;> decide
  exact ⟨hp2, hd0, hv4, S₆, 6, hHT₆, by simp [S₆], rfl⟩

private lemma isHangingTree_remark3SameVertexGraph :
    IsHangingTreeConnectingTo remark3SameVertexGraph ({3, 4, 5, 6} : Set (Fin 7)) 0 := by
  let G' := remark3SameVertexGraph
  let S₀ : Set (Fin 7) := {3, 4, 5, 6}
  refine ⟨3, ?_, by simp, by simp, by decide, fun x hx y hy hxy ↦ ?_⟩
  · rw [isTree_iff_connected_and_card]
    refine ⟨Connected.mk fun a b ↦ ?_, ?_⟩
    · have h3 : ∀ z : S₀, (G'.induce S₀).Reachable ⟨3, by simp [S₀]⟩ z := by
        rintro ⟨z, hz⟩
        fin_cases z <;> simp [S₀] at hz
        · exact Reachable.rfl
        · exact Adj.reachable (by decide : G'.Adj 3 4)
        · exact Adj.reachable (by decide : G'.Adj 3 5)
        · exact (Adj.reachable (by decide : (G'.induce S₀).Adj ⟨3, by simp [S₀]⟩
            ⟨4, by simp [S₀]⟩)).trans
            (Adj.reachable (show G'.Adj 4 6 by decide))
      exact (h3 a).symm.trans (h3 b)
    · have hcS : Nat.card S₀ = 4 := by rw [Nat.card_eq_fintype_card]; decide
      have hcE : Nat.card (G'.induce S₀).edgeSet = 3 := by
        rw [Nat.card_eq_fintype_card, ← (G'.induce S₀).edgeFinset_card]; decide
      change Nat.card (G'.induce S₀).edgeSet + 1 = Nat.card S₀
      rw [hcE, hcS]
  · fin_cases x <;> fin_cases y <;> simp at hx hy <;> revert hxy <;> decide

/-- Same-vertex branch-transformation boundary witness on `Fin 7`: `remark3InitialGraph` ($G$) and
`remark3SameVertexGraph` ($G'$) are connected unicyclic graphs satisfying
`IsBranchTransformation G G' 0 4`, $d_{G'}(0) = 3 \ge 3$, `2 ≤ pendantCount G'`, and existence of a
hanging tree of $G'$ connecting to `0`, yet $G'$ admits no further branch-transformation from
$u = 0$ (because `{3, 4, 5, 6}` is the unique hanging tree at `0` and contains all pendent vertices
of $G'$, whereas a branch-transformation from $u' = 3$ exists by
`exists_isBranchTransformation_iff`). -/
theorem remark3_same_vertex_counterexample :
    remark3InitialGraph.IsUnicyclic ∧
    remark3SameVertexGraph.IsUnicyclic ∧
    IsBranchTransformation remark3InitialGraph remark3SameVertexGraph 0 4 ∧
    3 ≤ (remark3SameVertexGraph.neighborSet 0).ncard ∧
    2 ≤ pendantCount remark3SameVertexGraph ∧
    (∃ S : Set (Fin 7), IsHangingTreeConnectingTo remark3SameVertexGraph S 0) ∧
    ¬(∃ G'' : SimpleGraph (Fin 7), ∃ v' : Fin 7,
      IsBranchTransformation remark3SameVertexGraph G'' 0 v') := by
  let G' := remark3SameVertexGraph
  have hUG := isUnicyclic_remark3InitialGraph
  have hBT := isBranchTransformation_remark3
  have hUG' : G'.IsUnicyclic := ⟨hBT.connected hUG.1, (hBT.card_edgeFinset_eq).trans hUG.2⟩
  have hdeg' : ∀ x : Fin 7, G'.degree x = ![3, 2, 2, 3, 2, 1, 1] x := by decide
  have hd0' : 3 ≤ (G'.neighborSet 0).ncard := by
    rw [G'.ncard_neighborSet, hdeg' 0]; decide
  have hp2' : 2 ≤ pendantCount G' := by
    rw [pendantCount_eq_card_filter]; simp only [hdeg']; decide
  refine ⟨hUG, hUG', hBT, hd0', hp2', ⟨{3, 4, 5, 6}, isHangingTree_remark3SameVertexGraph⟩, ?_⟩
  rintro ⟨G'', v', _, _, hv1, S, w, hHT, hvS, _⟩
  have hv_leaf : v' = 5 ∨ v' = 6 := by
    rw [G'.ncard_neighborSet, hdeg' v'] at hv1
    fin_cases v' <;> simp at hv1 ⊢
  have huw : G'.Adj 0 w := hHT.2.2.2.1
  have hw_cases : w = 1 ∨ w = 2 ∨ w = 3 := by
    fin_cases w <;> revert huw <;> decide
  have hcut := hHT.2.2.2.2
  have hu_not_S : (0 : Fin 7) ∉ S := hHT.2.1
  rcases hw_cases with rfl | rfl | rfl
  · have h1S : (1 : Fin 7) ∈ S := hHT.2.2.1
    have h2S : (2 : Fin 7) ∈ S := by
      by_contra h2nS; have := (hcut 2 h2nS 1 h1S (by decide)).1; omega
    have := (hcut 0 hu_not_S 2 h2S (by decide)).2; omega
  · have h2S : (2 : Fin 7) ∈ S := hHT.2.2.1
    have h1S : (1 : Fin 7) ∈ S := by
      by_contra h1nS; have := (hcut 1 h1nS 2 h2S (by decide)).1; omega
    have := (hcut 0 hu_not_S 1 h1S (by decide)).2; omega
  · have h3S : (3 : Fin 7) ∈ S := hHT.2.2.1
    have h4S : (4 : Fin 7) ∈ S := by
      by_contra h4nS; have := (hcut 4 h4nS 3 h3S (by decide)).1; omega
    have h5S : (5 : Fin 7) ∈ S := by
      by_contra h5nS; have := (hcut 5 h5nS 3 h3S (by decide)).1; omega
    have h6S : (6 : Fin 7) ∈ S := by
      by_contra h6nS; have := (hcut 6 h6nS 4 h4S (by decide)).1; omega
    rcases hv_leaf with rfl | rfl <;> exact hvS ‹_›

/-! ### 2. Degenerate `n = 1` Tree Equality Witness on `Fin 1` -/

/-- Degenerate `n = 1` tree equality witness: `pathGraph 1` on `Fin 1` is a 1-vertex tree
isomorphic to $P_1$, yet over $\mathbb{Z}$ its total irregularity satisfies
`0 ≠ 2 * 1 - 4 = -2`. -/
theorem theorem5_n_eq_one_equality_counterexample :
    Fintype.card (Fin 1) = 1 ∧
    (pathGraph 1).IsTree ∧
    Nonempty (pathGraph 1 ≃g pathGraph (Fintype.card (Fin 1))) ∧
    (totalIrregularity (pathGraph 1) : ℤ) ≠ 2 * (Fintype.card (Fin 1) : ℤ) - 4 := by
  have hT1 : (pathGraph 1).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨Connected.mk fun u v ↦ by fin_cases u; fin_cases v; exact Reachable.rfl, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← (pathGraph 1).edgeFinset_card]
    decide
  refine ⟨Fintype.card_fin 1, hT1, ⟨Iso.refl⟩, ?_⟩
  have h0 : totalIrregularity (pathGraph 1) = 0 := by
    rw [totalIrregularity_eq_zero_iff]
    exact ⟨0, fun v ↦ by fin_cases v; decide⟩
  rw [h0, Fintype.card_fin]
  decide

/-! ### 3. Explicit 5-Vertex 4-Wheel Counterexample to `Conjecture16 5` -/

/-- Explicit 5-vertex counterexample to `Conjecture16 5`: on `Fin 5`, the 4-wheel
`oddConjecture16Counterexample 2` is a simple connected non-regular graph with
`totalIrregularity = 4 < 6 = 2 * 5 - 4`. -/
theorem conjecture16_counterexample_wheel4 :
    let G := oddConjecture16Counterexample 2
    Fintype.card (Fin 5) = 5 ∧
    G.Connected ∧
    (¬∃ d : ℕ, G.IsRegularOfDegree d) ∧
    totalIrregularity G = 4 ∧
    totalIrregularity G < 2 * Fintype.card (Fin 5) - 4 := by
  refine ⟨Fintype.card_fin 5,
    connected_oddConjecture16Counterexample 2,
    not_regular_oddConjecture16Counterexample (k := 2) (by decide),
    totalIrregularity_oddConjecture16Counterexample (k := 2) (by decide), ?_⟩
  rw [totalIrregularity_oddConjecture16Counterexample (k := 2) (by decide), Fintype.card_fin]
  decide

end Papers.arxiv_1404_0931
