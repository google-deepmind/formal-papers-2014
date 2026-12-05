module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fern Y. Hunt, "Optimal Spread in Network
   Consensus Models", arXiv:1401.6963, https://arxiv.org/abs/1401.6963. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1401_6963.Curvature

import Mathlib.Tactic.FinCases

/-!
# Concrete Intended-Domain Witnesses and Section 4 Formalization-Note Counterexamples

This module provides non-degenerate intended-domain witnesses verifying joint satisfiability of
the hypotheses of all main definitions and theorems in `Papers.«arxiv-1401.6963»`, together with
compiling counterexamples documenting two subtle edge-case remarks in Section 4 of
`arXiv:1401.6963`:

1. **Non-matroid greedoid witness (`finThreeGreedoid`)**: `{∅, {0}, {0, 1}, {0, 2}, {0, 1, 2}}`
   on `Fin 3`, satisfying **G1**–**G3** while `{1}` is infeasible.
2. **Complete graph `K_3` (`completeGraph (Fin 3)`)**: exact hitting times (`h(i, {v}) = 2`,
   `F({v}) = 4`, `F({0, 1}) = 1`, `F_{\max} = 4`, `F_{\min} = 1`), yielding:
   * `not_isSubmodular_rankFn_completeGraph_fin_three`: with normalization `\rho(\emptyset) = 0`,
     `\rho` is not submodular on disjoint pairs `{0}, {1}` (clarifying Section 4, line 428).
   * `exists_nonempty_marginalRank_eq_one_completeGraph_fin_three`: `S = {0} \ne \emptyset`
     still has `\rho_1(S) = 1`, showing `S \ne \emptyset` alone does not guarantee `\gamma < 1`
     (clarifying Section 4, line 454; `\rho(S) > 0` suffices by
     `marginalRank_rankFn_lt_one_of_pos`).
3. **Paw graph on `Fin 4` (`pawGraph`)**: a connected, non-bipartite (irreducible and aperiodic),
   non-vertex-transitive graph witnessing all main theorems simultaneously, including exact
   hitting times (`F({2}) = 5`, `F({0}) = F({1}) = 31/3`, `F({3}) = 25`, `F({0, 2}) = 2`),
   vertex-cover optimality, sharp 2-approximation by a maximal matching (`|M.verts| = 4 = 2 * 2`),
   nontrivial near-optimal class `L_{1/2, 2}` satisfying **G3** and failing **G2**, and strict
   elemental-curvature rank lower bounds.

All proofs rely solely on standard Lean axioms.
-/

public section

open Finset SimpleGraph
open Cslib.Probability Cslib.Probability.MarkovChain
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_1401_6963

/-! ### 1. Non-Matroid Greedoid Witness on `Fin 3` -/

section GreedoidWitness

/-- A concrete non-matroid greedoid on `Fin 3` with feasible family
`{∅, {0}, {0, 1}, {0, 2}, {0, 1, 2}}` (`{0, 1}` is feasible while `{1}` is not). -/
def finThreeGreedoid : Greedoid (Fin 3) where
  feasible := {∅, {0}, {0, 1}, {0, 2}, {0, 1, 2}}
  empty_mem := hasGreedoidG1_iff.mpr (by simp)
  accessible := by
    intro A hA hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA ⊢
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact absurd hne (by simp)
    · exact ⟨0, by decide, Or.inl (by decide)⟩
    · exact ⟨1, by decide, Or.inr (Or.inl (by decide))⟩
    · exact ⟨2, by decide, Or.inr (Or.inl (by decide))⟩
    · exact ⟨2, by decide, Or.inr (Or.inr (Or.inl (by decide)))⟩
  augment := by
    intro X Y hX hY hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY ⊢
    rcases hX with rfl | rfl | rfl | rfl | rfl <;>
    rcases hY with rfl | rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; revert hlt; decide)
    | exact ⟨0, by decide, by right; left; decide⟩
    | exact ⟨1, by decide, by right; right; left; decide⟩
    | exact ⟨2, by decide, by right; right; right; left; decide⟩
    | exact ⟨1, by decide, by right; right; right; right; decide⟩
    | exact ⟨2, by decide, by right; right; right; right; decide⟩

/-- `finThreeGreedoid` is genuinely non-hereditary: `{0, 1}` is feasible while `{1}` is not. -/
theorem finThreeGreedoid_not_hereditary :
    ({0, 1} : Finset (Fin 3)) ∈ finThreeGreedoid.feasible ∧
      ({1} : Finset (Fin 3)) ∉ finThreeGreedoid.feasible := by
  refine ⟨by simp [finThreeGreedoid], ?_⟩
  simp only [finThreeGreedoid, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

end GreedoidWitness

/-! ### 2. Complete Graph `K_3` and Section 4 Clarifying Counterexamples -/

section CompleteGraphThree

private lemma sum_subtype_notMem_eq {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    (f : V → ℝ) :
    (∑ j : {y : V // y ∉ A}, f j.1) = ∑ y : V, if y ∉ A then f y else 0 := by
  have h1 : (∑ j : {y : V // y ∉ A}, f j.1) = ∑ y ∈ Finset.univ \ A, f y :=
    (Finset.sum_subtype (Finset.univ \ A) (by simp) f).symm
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext y
  simp

private lemma completeGraph_fin_three_connected : (completeGraph (Fin 3)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases h : u = v
  · subst h; exact Reachable.refl u
  · exact SimpleGraph.Adj.reachable h

private lemma completeGraph_fin_three_deg (v : Fin 3) : (completeGraph (Fin 3)).degree v = 2 := by
  fin_cases v <;> decide

/-- On `K_3`, the simple random walk from `i ≠ v` has mean hitting time `h(i, {v}) = 2`. -/
theorem meanHittingTime_completeGraph_fin_three_singleton (v : Fin 3) {i : Fin 3} (hi : i ≠ v) :
    meanHittingTime (randomWalk (completeGraph (Fin 3))) {v} i = 2 := by
  have hirr : IsIrreducible (randomWalk (completeGraph (Fin 3))) :=
    isIrreducible_randomWalk_of_connected completeGraph_fin_three_connected
  have hH : (fun _ : {x : Fin 3 // x ∉ ({v} : Finset (Fin 3))} ↦ (2 : ℝ)) =
      (fun _ ↦ (1 : ℝ)) + subTransitionMatrix (randomWalk (completeGraph (Fin 3))) {v} *ᵥ
        (fun _ ↦ (2 : ℝ)) := by
    ext ⟨x, hx⟩
    have hxv : x ≠ v := Finset.notMem_singleton.mp hx
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, subTransitionMatrix_apply]
    have hsub : ∀ y : Fin 3,
        (randomWalk (completeGraph (Fin 3)) x y).toReal = if x = y then 0 else (2 : ℝ)⁻¹ := by
      intro y
      have hpos : 0 < (completeGraph (Fin 3)).degree x := by
        rw [completeGraph_fin_three_deg]; omega
      rw [randomWalk_apply hpos]
      by_cases hxy : x = y
      · simp [hxy]
      · have hadj : (completeGraph (Fin 3)).Adj x y := hxy
        rw [ite_eq_left hadj, completeGraph_fin_three_deg]
        simp [hxy]
    have hsum : ∑ j : {y : Fin 3 // y ∉ ({v} : Finset (Fin 3))},
        (randomWalk (completeGraph (Fin 3)) x j.1).toReal * 2 = 1 := by
      rw [sum_subtype_notMem_eq ({v} : Finset (Fin 3))
        (fun y ↦ (randomWalk (completeGraph (Fin 3)) x y).toReal * 2)]
      simp_rw [hsub]
      rw [Fin.sum_univ_three]
      fin_cases v <;> fin_cases x <;> simp_all
    linarith
  have huniq := hittingVec_unique hirr (Finset.singleton_nonempty v) hH
  simpa only [hittingVec_apply] using (congrFun huniq ⟨i, Finset.notMem_singleton.mpr hi⟩).symm

/-- On `K_3`, every singleton `{v}` has spread objective `F({v}) = 4`. -/
theorem spreadObjective_completeGraph_fin_three_singleton (v : Fin 3) :
    spreadObjective (randomWalk (completeGraph (Fin 3))) {v} = 4 := by
  rw [spreadObjective_eq_sum_sdiff]
  have hsum : ∑ i ∈ Finset.univ \ ({v} : Finset (Fin 3)),
      meanHittingTime (randomWalk (completeGraph (Fin 3))) {v} i =
      ∑ _i ∈ Finset.univ \ ({v} : Finset (Fin 3)), (2 : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦
      meanHittingTime_completeGraph_fin_three_singleton v
        (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi).2)
  rw [hsum, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_singleton]
  norm_num

/-- On `K_3`, `{0, 1}` is a vertex cover with `F({0, 1}) = 1`. -/
theorem spreadObjective_completeGraph_fin_three_pair :
    spreadObjective (randomWalk (completeGraph (Fin 3))) ({0, 1} : Finset (Fin 3)) = 1 := by
  have hsupp : IsSupportedOn (randomWalk (completeGraph (Fin 3))) (completeGraph (Fin 3)) :=
    isSupportedOn_randomWalk fun v ↦ by rw [completeGraph_fin_three_deg]; omega
  have hvc : (completeGraph (Fin 3)).IsVertexCover (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u w huw
    fin_cases u <;> fin_cases w <;> simp_all
  rw [spreadObjective_eq_card_compl_of_isVertexCover hsupp hvc]
  norm_num

/-- On `K_3` with `C = 2`, `F_{\max} = 4` and `F_{\min} = 1`. -/
theorem fMax_fMin_completeGraph_fin_three :
    fMax (randomWalk (completeGraph (Fin 3))) 2 = 4 ∧
      fMin (randomWalk (completeGraph (Fin 3))) 2 = 1 := by
  have hirr : IsIrreducible (randomWalk (completeGraph (Fin 3))) :=
    isIrreducible_randomWalk_of_connected completeGraph_fin_three_connected
  have hsupp : IsSupportedOn (randomWalk (completeGraph (Fin 3))) (completeGraph (Fin 3)) :=
    isSupportedOn_randomWalk fun v ↦ by rw [completeGraph_fin_three_deg]; omega
  have hvc : (completeGraph (Fin 3)).IsVertexCover (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u w huw
    fin_cases u <;> fin_cases w <;> simp_all
  refine ⟨?_, ?_⟩
  · rw [fMax_eq_sup_singletons hirr (by omega)]
    have heq : (fun v : Fin 3 ↦ spreadObjective (randomWalk (completeGraph (Fin 3))) {v}) =
        fun _ ↦ (4 : ℝ) := funext spreadObjective_completeGraph_fin_three_singleton
    rw [heq]
    exact Finset.sup'_const Finset.univ_nonempty (4 : ℝ)
  · have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hmin := fMin_eq_of_isVertexCover hirr hsupp hvc (by simp : ({0,
      1} : Finset (Fin 3)).Nonempty)
    rw [hcard, spreadObjective_completeGraph_fin_three_pair] at hmin
    exact hmin

/-- **Formalization-note counterexample (Section 4, line 428)**: with the normalization
`\rho(\emptyset) = 0`, the rank function `rankFn` on `K_3` (`C = 2`) is NOT globally submodular
on `Finset (Fin 3)`: at disjoint singletons `{0}` and `{1}`,
`\rho({0, 1}) + \rho(\emptyset) = 1 > 0 = \rho({0}) + \rho({1})`. -/
theorem not_isSubmodular_rankFn_completeGraph_fin_three :
    ¬ TauCeti.IsSubmodular (rankFn (randomWalk (completeGraph (Fin 3))) 2) := by
  intro hsub
  have h01 := hsub.apply ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3))
  have ⟨hmax, hmin⟩ := fMax_fMin_completeGraph_fin_three
  have hu : ({0} : Finset (Fin 3)) ⊔ ({1} : Finset (Fin 3)) = {0, 1} := by decide
  have hi : ({0} : Finset (Fin 3)) ⊓ ({1} : Finset (Fin 3)) = ∅ := by decide
  rw [hu, hi, rankFn_empty,
    rankFn_of_nonempty _ _ (by simp : ({0, 1} : Finset (Fin 3)).Nonempty),
    rankFn_of_nonempty _ _ (Finset.singleton_nonempty 0),
    rankFn_of_nonempty _ _ (Finset.singleton_nonempty 1),
    hmax, hmin, spreadObjective_completeGraph_fin_three_pair,
    spreadObjective_completeGraph_fin_three_singleton 0,
    spreadObjective_completeGraph_fin_three_singleton 1] at h01
  norm_num at h01

/-- **Formalization-note counterexample (Section 4, line 454)**: on `K_3` with `C = 2` and optimal
vertex cover `T = {0, 1}`, the nonempty subset `S = {0} \subset T` still has marginal increase
`\rho_1(S) = 1` (not `< 1`), showing `S \ne \emptyset` alone does not guarantee `\gamma < 1`. -/
theorem exists_nonempty_marginalRank_eq_one_completeGraph_fin_three :
    let P := randomWalk (completeGraph (Fin 3))
    ({0} : Finset (Fin 3)).Nonempty ∧ ({0} : Finset (Fin 3)) ⊂ {0, 1} ∧
      rankFn P 2 {0, 1} = 1 ∧ marginalRank (rankFn P 2) 1 {0} = 1 := by
  have ⟨hmax, hmin⟩ := fMax_fMin_completeGraph_fin_three
  have h1 : rankFn (randomWalk (completeGraph (Fin 3))) 2 {0, 1} = 1 := by
    rw [rankFn_of_nonempty _ _ (by simp : ({0, 1} : Finset (Fin 3)).Nonempty), hmax, hmin,
      spreadObjective_completeGraph_fin_three_pair]
    norm_num
  have h0 : rankFn (randomWalk (completeGraph (Fin 3))) 2 {0} = 0 := by
    rw [rankFn_of_nonempty _ _ (Finset.singleton_nonempty 0), hmax, hmin,
      spreadObjective_completeGraph_fin_three_singleton 0]
    norm_num
  refine ⟨Finset.singleton_nonempty 0, by decide, h1, ?_⟩
  have hins : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
  rw [marginalRank_apply, hins, h1, h0]
  norm_num

end CompleteGraphThree

/-! ### 3. Joint Intended-Domain Witness: The Paw Graph on `Fin 4` -/

section PawGraphWitness

/-- The paw graph on `Fin 4`: triangle `{0, 1, 2}` plus pendant edge `{2, 3}`. It is connected,
non-bipartite (so its simple random walk is irreducible and aperiodic),
  and non-vertex-transitive. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨
    (u = 3 ∧ v = 2)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Decidable adjacency instance for `pawGraph`. -/
scoped instance instDecidableRelPawGraph : DecidableRel pawGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨ (u = 3 ∧ v = 2)))

/-- `pawGraph` is connected. -/
theorem pawGraph_connected : pawGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h02 : pawGraph.Adj 0 2 := by simp [pawGraph]
  have h12 : pawGraph.Adj 1 2 := by simp [pawGraph]
  have h32 : pawGraph.Adj 3 2 := by simp [pawGraph]
  have to2 : ∀ x : Fin 4, pawGraph.Reachable x 2 := fun x ↦ by
    fin_cases x
    · exact h02.reachable
    · exact h12.reachable
    · exact Reachable.refl 2
    · exact h32.reachable
  exact (to2 u).trans (to2 v).symm

private lemma pawGraph_neighborFinset (v : Fin 4) :
    pawGraph.neighborFinset v =
      match v with | 0 => {1, 2} | 1 => {0, 2} | 2 => {0, 1, 3} | 3 => {2} := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  fin_cases v <;> fin_cases w <;> simp [pawGraph]

private lemma pawGraph_deg (v : Fin 4) :
    pawGraph.degree v = match v with | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pawGraph_neighborFinset]
  fin_cases v <;> decide

private lemma pawGraph_deg_pos (v : Fin 4) : 0 < pawGraph.degree v := by
  fin_cases v <;> simp [pawGraph_deg]

private lemma pawGraph_rw_toReal (u v : Fin 4) :
    (randomWalk pawGraph u v).toReal =
      if pawGraph.Adj u v then
        ((match u with | 0 => (2 : ℕ) | 1 => 2 | 2 => 3 | 3 => 1) : ℝ)⁻¹
      else 0 := by
  rw [randomWalk_apply (pawGraph_deg_pos u), pawGraph_deg]
  split_ifs
  · fin_cases u <;> simp
  · simp

/-- Exact spread objective of `{2}` on `pawGraph`: `F({2}) = 5`. -/
theorem spreadObjective_pawGraph_two :
    spreadObjective (randomWalk pawGraph) ({2} : Finset (Fin 4)) = 5 := by
  have hirr := isIrreducible_randomWalk_of_connected pawGraph_connected
  let f : Fin 4 → ℝ := fun x ↦ if x = 3 then 1 else 2
  let H : {x : Fin 4 // x ∉ ({2} : Finset (Fin 4))} → ℝ := fun x ↦ f x.1
  have hH : H = (fun _ ↦ (1 : ℝ)) + subTransitionMatrix (randomWalk pawGraph) {2} *ᵥ H := by
    ext ⟨x, hx⟩
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, subTransitionMatrix_apply, H]
    rw [sum_subtype_notMem_eq ({2} : Finset (Fin 4))
      (fun y ↦ (randomWalk pawGraph x y).toReal * f y), Fin.sum_univ_four]
    simp only [pawGraph_rw_toReal, f]
    fin_cases x
    · simp [pawGraph]; norm_num
    · simp [pawGraph]; norm_num
    · exact absurd (Finset.mem_singleton_self 2) hx
    · simp [pawGraph]
  have huniq := hittingVec_unique hirr (Finset.singleton_nonempty 2) hH
  have h0 : meanHittingTime (randomWalk pawGraph) {2} 0 = 2 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨0, by decide⟩).symm
  have h1 : meanHittingTime (randomWalk pawGraph) {2} 1 = 2 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨1, by decide⟩).symm
  have h3 : meanHittingTime (randomWalk pawGraph) {2} 3 = 1 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨3, by decide⟩).symm
  rw [spreadObjective_eq_sum_univ, Fin.sum_univ_four, h0, h1, h3,
    meanHittingTime_of_mem _ (Finset.mem_singleton_self 2)]
  norm_num

/-- Exact spread objective of `{0}` on `pawGraph`: `F({0}) = 31 / 3`. -/
theorem spreadObjective_pawGraph_zero :
    spreadObjective (randomWalk pawGraph) ({0} : Finset (Fin 4)) = 31 / 3 := by
  have hirr := isIrreducible_randomWalk_of_connected pawGraph_connected
  let f : Fin 4 → ℝ := fun x ↦ match x with | 0 => 0 | 1 => 8 / 3 | 2 => 10 / 3 | 3 => 13 / 3
  let H : {x : Fin 4 // x ∉ ({0} : Finset (Fin 4))} → ℝ := fun x ↦ f x.1
  have hH : H = (fun _ ↦ (1 : ℝ)) + subTransitionMatrix (randomWalk pawGraph) {0} *ᵥ H := by
    ext ⟨x, hx⟩
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, subTransitionMatrix_apply, H]
    rw [sum_subtype_notMem_eq ({0} : Finset (Fin 4))
      (fun y ↦ (randomWalk pawGraph x y).toReal * f y), Fin.sum_univ_four]
    simp only [pawGraph_rw_toReal, f]
    fin_cases x
    · exact absurd (Finset.mem_singleton_self 0) hx
    · simp [pawGraph]; norm_num
    · simp [pawGraph]; norm_num
    · simp [pawGraph]; norm_num
  have huniq := hittingVec_unique hirr (Finset.singleton_nonempty 0) hH
  have h1 : meanHittingTime (randomWalk pawGraph) {0} 1 = 8 / 3 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨1, by decide⟩).symm
  have h2 : meanHittingTime (randomWalk pawGraph) {0} 2 = 10 / 3 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨2, by decide⟩).symm
  have h3 : meanHittingTime (randomWalk pawGraph) {0} 3 = 13 / 3 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨3, by decide⟩).symm
  rw [spreadObjective_eq_sum_univ, Fin.sum_univ_four, h1, h2, h3,
    meanHittingTime_of_mem _ (Finset.mem_singleton_self 0)]
  norm_num

/-- Exact spread objective of `{1}` on `pawGraph`: `F({1}) = 31 / 3`. -/
theorem spreadObjective_pawGraph_one :
    spreadObjective (randomWalk pawGraph) ({1} : Finset (Fin 4)) = 31 / 3 := by
  have hirr := isIrreducible_randomWalk_of_connected pawGraph_connected
  let f : Fin 4 → ℝ := fun x ↦ match x with | 0 => 8 / 3 | 1 => 0 | 2 => 10 / 3 | 3 => 13 / 3
  let H : {x : Fin 4 // x ∉ ({1} : Finset (Fin 4))} → ℝ := fun x ↦ f x.1
  have hH : H = (fun _ ↦ (1 : ℝ)) + subTransitionMatrix (randomWalk pawGraph) {1} *ᵥ H := by
    ext ⟨x, hx⟩
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, subTransitionMatrix_apply, H]
    rw [sum_subtype_notMem_eq ({1} : Finset (Fin 4))
      (fun y ↦ (randomWalk pawGraph x y).toReal * f y), Fin.sum_univ_four]
    simp only [pawGraph_rw_toReal, f]
    fin_cases x
    · simp [pawGraph]; norm_num
    · exact absurd (Finset.mem_singleton_self 1) hx
    · simp [pawGraph]; norm_num
    · simp [pawGraph]; norm_num
  have huniq := hittingVec_unique hirr (Finset.singleton_nonempty 1) hH
  have h0 : meanHittingTime (randomWalk pawGraph) {1} 0 = 8 / 3 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨0, by decide⟩).symm
  have h2 : meanHittingTime (randomWalk pawGraph) {1} 2 = 10 / 3 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨2, by decide⟩).symm
  have h3 : meanHittingTime (randomWalk pawGraph) {1} 3 = 13 / 3 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨3, by decide⟩).symm
  rw [spreadObjective_eq_sum_univ, Fin.sum_univ_four, h0, h2, h3,
    meanHittingTime_of_mem _ (Finset.mem_singleton_self 1)]
  norm_num

/-- Exact spread objective of `{3}` on `pawGraph`: `F({3}) = 25`. -/
theorem spreadObjective_pawGraph_three :
    spreadObjective (randomWalk pawGraph) ({3} : Finset (Fin 4)) = 25 := by
  have hirr := isIrreducible_randomWalk_of_connected pawGraph_connected
  let f : Fin 4 → ℝ := fun x ↦ match x with | 0 => 9 | 1 => 9 | 2 => 7 | 3 => 0
  let H : {x : Fin 4 // x ∉ ({3} : Finset (Fin 4))} → ℝ := fun x ↦ f x.1
  have hH : H = (fun _ ↦ (1 : ℝ)) + subTransitionMatrix (randomWalk pawGraph) {3} *ᵥ H := by
    ext ⟨x, hx⟩
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, subTransitionMatrix_apply, H]
    rw [sum_subtype_notMem_eq ({3} : Finset (Fin 4))
      (fun y ↦ (randomWalk pawGraph x y).toReal * f y), Fin.sum_univ_four]
    simp only [pawGraph_rw_toReal, f]
    fin_cases x
    · simp [pawGraph]; norm_num
    · simp [pawGraph]; norm_num
    · simp [pawGraph]; norm_num
    · exact absurd (Finset.mem_singleton_self 3) hx
  have huniq := hittingVec_unique hirr (Finset.singleton_nonempty 3) hH
  have h0 : meanHittingTime (randomWalk pawGraph) {3} 0 = 9 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨0, by decide⟩).symm
  have h1 : meanHittingTime (randomWalk pawGraph) {3} 1 = 9 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨1, by decide⟩).symm
  have h2 : meanHittingTime (randomWalk pawGraph) {3} 2 = 7 := by
    simpa [H, f, hittingVec_apply] using (congrFun huniq ⟨2, by decide⟩).symm
  rw [spreadObjective_eq_sum_univ, Fin.sum_univ_four, h0, h1, h2,
    meanHittingTime_of_mem _ (Finset.mem_singleton_self 3)]
  norm_num

/-- A perfect (hence maximal) matching `{{0, 1}, {2, 3}}` in `pawGraph`. -/
def pawMatching : pawGraph.Subgraph where
  verts := Set.univ
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  adj_sub := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [pawGraph]
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩

/-- Joint intended-domain non-vacuity witness on `pawGraph` (`N = 4`, `C = 2`, `\nu = 1/2`):
verifies irreducibility, graph support, vertex-cover optimality (`F({0, 2}) = 2`), sharp
maximal-matching 2-approximation (`|pawMatching.verts| = 4 = 2 * |{0, 2}|`), exact extrema
(`F_{\min} = 2 < 25 = F_{\max}`), intermediate rank `\rho({2}) = 20/23`, strict marginal bound
`\rho_0({2}) = 3/23 < 1`, **G3** satisfaction, and **G2** failure for `L_{1/2, 2}`. -/
theorem pawGraph_joint_witness :
    let P := randomWalk pawGraph
    IsIrreducible P ∧
      IsSupportedOn P pawGraph ∧
      pawGraph.IsVertexCover (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      IsMaximalMatching pawMatching ∧
      fMin P 2 = 2 ∧
      fMax P 2 = 25 ∧
      rankFn P 2 {2} = 20 / 23 ∧
      marginalRank (rankFn P 2) 0 {2} = 3 / 23 ∧
      HasGreedoidG3 (nearOptimalClass P (1 / 2) 2 : Set (Finset (Fin 4))) ∧
      ¬ HasGreedoidG2 (nearOptimalClass P (1 / 2) 2 : Set (Finset (Fin 4))) := by
  have hirr := isIrreducible_randomWalk_of_connected pawGraph_connected
  have hsupp := isSupportedOn_randomWalk pawGraph_deg_pos
  have hvc : pawGraph.IsVertexCover (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [pawGraph]
  have hM : IsMaximalMatching pawMatching := by
    refine ⟨fun v _ ↦ ?_, fun u _ _ ↦ Or.inl (Set.mem_univ u)⟩
    fin_cases v
    · exact ⟨1, by simp [pawMatching], fun y hy ↦ by fin_cases y <;> simp_all [pawMatching]⟩
    · exact ⟨0, by simp [pawMatching], fun y hy ↦ by fin_cases y <;> simp_all [pawMatching]⟩
    · exact ⟨3, by simp [pawMatching], fun y hy ↦ by fin_cases y <;> simp_all [pawMatching]⟩
    · exact ⟨2, by simp [pawMatching], fun y hy ↦ by fin_cases y <;> simp_all [pawMatching]⟩
  have hF02 : spreadObjective (randomWalk pawGraph) ({0, 2} : Finset (Fin 4)) = 2 := by
    rw [spreadObjective_eq_card_compl_of_isVertexCover hsupp hvc]
    norm_num
  have hmin : fMin (randomWalk pawGraph) 2 = 2 := by
    have hcard : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    have h := fMin_eq_of_isVertexCover hirr hsupp hvc (by simp : ({0, 2} : Finset (Fin 4)).Nonempty)
    rw [hcard, hF02] at h
    exact h
  have hmax : fMax (randomWalk pawGraph) 2 = 25 := by
    rw [fMax_eq_sup_singletons hirr (by omega)]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
      match v with
      | 0 => rw [spreadObjective_pawGraph_zero]; norm_num
      | 1 => rw [spreadObjective_pawGraph_one]; norm_num
      | 2 => rw [spreadObjective_pawGraph_two]; norm_num
      | 3 => rw [spreadObjective_pawGraph_three]
    · rw [← spreadObjective_pawGraph_three]
      exact Finset.le_sup' (fun v : Fin 4 ↦ spreadObjective (randomWalk pawGraph) {v})
        (Finset.mem_univ 3)
  have hgap : fMin (randomWalk pawGraph) 2 < fMax (randomWalk pawGraph) 2 := by
    rw [hmin, hmax]; norm_num
  have hrank2 : rankFn (randomWalk pawGraph) 2 {2} = 20 / 23 := by
    rw [rankFn_of_nonempty _ _ (Finset.singleton_nonempty 2), hmax, hmin,
      spreadObjective_pawGraph_two]
    norm_num
  have hrank02 : rankFn (randomWalk pawGraph) 2 {0, 2} = 1 := by
    rw [rankFn_of_nonempty _ _ (by simp : ({0, 2} : Finset (Fin 4)).Nonempty), hmax, hmin, hF02]
    norm_num
  have hmarg : marginalRank (rankFn (randomWalk pawGraph) 2) 0 {2} = 3 / 23 := by
    have hins : insert (0 : Fin 4) ({2} : Finset (Fin 4)) = {0, 2} := by decide
    rw [marginalRank_apply, hins, hrank02, hrank2]
    norm_num
  exact ⟨hirr, hsupp, hvc, hM, hmin, hmax, hrank2, hmarg,
    hasGreedoidG3_nearOptimalClass hirr hgap,
    not_hasGreedoidG2_nearOptimalClass (randomWalk pawGraph) (by omega) hgap (by norm_num)⟩

end PawGraphWitness

end Papers.arxiv_1401_6963
